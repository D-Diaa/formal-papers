module

public import PaperLib.NumberTheory.GaloisDeformation.TangentCohomology
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace-Zero Matrix Pairing, Scalar-Traceless Splitting, and $\mathrm{GL}_n$ Self-Duality

In Taylor--Wiles patching and Thorne's theory of adequate subgroups of $\mathrm{GL}_n(k)$, local
Tate duality pairs the adjoint deformation tangent space $H^1(G_{F_v}, \mathrm{ad}^0 \bar{\rho})$
with the dual Selmer group $H^1(G_{F_v}, (\mathrm{ad}^0 \bar{\rho})^*(1))$. Identifying
$(\mathrm{ad}^0 \bar{\rho})^*$ equivariantly with $\mathrm{ad}^0 \bar{\rho}$ requires the invariant
trace bilinear form $B(X, Y) = \mathrm{tr}(XY)$ on $\mathfrak{sl}_n(k) = \mathrm{ad}^0_n(k)$ to be
non-degenerate and the scalar subalgebra $k \cdot I_n$ to split $\mathrm{GL}_n(k)$-equivariantly
from $\mathfrak{sl}_n(k)$, both of which hold if and only if $(n : k) \neq 0$.

This module develops the linear-algebraic and representation-theoretic foundations of the
trace-zero matrix subspace $\mathfrak{sl}_n(R)$, the scalar-traceless direct sum decomposition,
the invariant trace pairing, its exact characteristic non-degeneracy criterion, the resulting
contragredient self-duality isomorphism, the Chevalley basis and Gram determinant of
$\mathfrak{sl}_2(R)$, and explicit sharpness counterexamples when $\mathrm{char}(k) \mid n$.

## Main declarations

* `TraceZeroPairing.traceZeroSubmodule`, `TraceZeroPairing.mem_traceZeroSubmodule_iff`,
  `TraceZeroPairing.mul_sub_mul_mem_traceZeroSubmodule`, `TraceZeroPairing.traceZeroCommutator`,
  `TraceZeroPairing.conjAct`, `TraceZeroPairing.conjActLinearEquiv`,
  `TraceZeroPairing.traceZeroConjLinearEquiv`, `TraceZeroPairing.tracelessAdjointLinearEquiv`,
  `TraceZeroPairing.finrank_traceZeroSubmodule`: $\mathfrak{sl}_n(R)$ Lie bracket and
  $\mathrm{GL}_n(R)$-conjugation, bridge to `GaloisDeformation.tracelessAdjointSubmodule`, and
  exact dimension $n^2 - 1$ ($n \ge 1$).
* `TraceZeroPairing.scalarMatrixSubmodule`,
  `TraceZeroPairing.scalarMatrixSubmodule_inf_traceZeroSubmodule_eq_bot_iff`,
  `TraceZeroPairing.traceZeroProj`, `TraceZeroPairing.trace_traceZeroProj`,
  `TraceZeroPairing.traceZeroProj_idem`, `TraceZeroPairing.ker_traceZeroProj_eq_scalar`,
  `TraceZeroPairing.range_traceZeroProj_eq_traceZero`, `TraceZeroPairing.traceZeroProj_conjAct`,
  `TraceZeroPairing.isCompl_scalarMatrixSubmodule_traceZeroSubmodule_iff`:
  $\mathrm{GL}_n(k)$-equivariant projector $\pi^0$ and splitting $M_n(k) = k \cdot I_n \oplus
  \mathfrak{sl}_n(k)$ iff $(n : k) \neq 0$.
* `TraceZeroPairing.matrixTraceBilin`, `TraceZeroPairing.matrixTraceBilin_nondegenerate`,
  `TraceZeroPairing.adZeroTraceBilin`, `TraceZeroPairing.separatingLeft_adZeroTraceBilin_iff`,
  `TraceZeroPairing.adZeroSelfDualEquiv`, `TraceZeroPairing.tracelessAdjointSelfDualEquiv`:
  invariant trace pairing, non-degeneracy iff $(n : k) \neq 0$ ($n \ge 2$), and contragredient
  self-duality $\mathfrak{sl}_n(k) \simeq_k \mathfrak{sl}_n(k)^*$.
* `TraceZeroPairing.chevalleyBasis`,
  `TraceZeroPairing.det_toMatrix_chevalleyBasis_adZeroTraceBilin`,
  `TraceZeroPairing.not_separatingLeft_adZeroTraceBilin_of_natCast_eq_zero`,
  `TraceZeroPairing.not_separatingLeft_adZeroTraceBilin_zmod_two`:
  Chevalley basis $(e, f, h)$ of $\mathfrak{sl}_2(R)$ with Gram determinant $-2$, witnesses over
  $\mathbb{Q}$, $\mathbb{Z}/3\mathbb{Z}$, $\mathbb{Z}/5\mathbb{Z}$, and characteristic-$p \mid n$
  sharpness counterexamples.

## References

* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu 11 (2012), no. 4, 855--920, Section 2.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  141 (1995), no. 3, 553--572.
* F. Diamond, *The Taylor--Wiles construction and multiplicity one*, Invent. Math. 128 (1997),
  no. 2, 379--391.
-/

@[expose] public section

open scoped Matrix
open LinearMap (BilinForm)
open Matrix (GeneralLinearGroup)
namespace NumberTheory.ModularityLifting.TraceZeroPairing

/-! ### 1. Trace-Zero Matrix Subspace $\mathfrak{sl}_n(R)$, Conjugation, and Dimension -/

section CommRingBasic
variable {R : Type*} [CommRing R] {n : ℕ}
variable (R n) in
/-- The trace-zero $R$-submodule $\mathfrak{sl}_n(R) = \mathrm{ad}^0_n(R) := \ker(\mathrm{tr})$ of
$n \times n$ matrices over a commutative ring $R$. -/
def traceZeroSubmodule : Submodule R (Matrix (Fin n) (Fin n) R) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) R R)

variable (R n) in
/-- Unfolding identity for `traceZeroSubmodule`. -/
theorem traceZeroSubmodule_def :
    traceZeroSubmodule R n = LinearMap.ker (Matrix.traceLinearMap (Fin n) R R) := rfl

/-- A matrix belongs to `traceZeroSubmodule R n` if and only if its trace vanishes. -/
@[simp] theorem mem_traceZeroSubmodule_iff {X : Matrix (Fin n) (Fin n) R} :
    X ∈ traceZeroSubmodule R n ↔ X.trace = 0 := Iff.rfl

/-- Matrix transposition preserves `traceZeroSubmodule R n`. -/
theorem transpose_mem_traceZeroSubmodule {X : Matrix (Fin n) (Fin n) R}
    (hX : X ∈ traceZeroSubmodule R n) : Xᵀ ∈ traceZeroSubmodule R n := by
  rw [mem_traceZeroSubmodule_iff, Matrix.trace_transpose]
  exact hX

/-- Every off-diagonal elementary matrix `Matrix.single i j r` ($i \neq j$) lies in
`traceZeroSubmodule R n`. -/
theorem single_mem_traceZeroSubmodule_of_ne {i j : Fin n} (hij : i ≠ j) (r : R) :
    Matrix.single i j r ∈ traceZeroSubmodule R n := by
  rw [mem_traceZeroSubmodule_iff, Matrix.trace_single_eq_of_ne i j r hij]

/-- Every diagonal-difference matrix `Matrix.single i i r - Matrix.single j j r` lies in
`traceZeroSubmodule R n`. -/
theorem single_sub_single_mem_traceZeroSubmodule (i j : Fin n) (r : R) :
    Matrix.single i i r - Matrix.single j j r ∈ traceZeroSubmodule R n := by
  rw [mem_traceZeroSubmodule_iff, Matrix.trace_sub, Matrix.trace_single_eq_same,
    Matrix.trace_single_eq_same, sub_self]

private theorem trace_mul_sub_mul (X Y : Matrix (Fin n) (Fin n) R) :
    (X * Y - Y * X).trace = 0 := by rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

/-- The subspace `traceZeroSubmodule R n` contains every matrix commutator $XY - YX$. -/
theorem mul_sub_mul_mem_traceZeroSubmodule (X Y : Matrix (Fin n) (Fin n) R) :
    X * Y - Y * X ∈ traceZeroSubmodule R n := trace_mul_sub_mul X Y

/-- The Lie commutator $[X, Y] = XY - YX$ as a binary operation on `traceZeroSubmodule R n`. -/
def traceZeroCommutator (X Y : traceZeroSubmodule R n) : traceZeroSubmodule R n :=
  ⟨X.1 * Y.1 - Y.1 * X.1, mul_sub_mul_mem_traceZeroSubmodule X.1 Y.1⟩

@[simp] theorem coe_traceZeroCommutator (X Y : traceZeroSubmodule R n) :
    (traceZeroCommutator X Y : Matrix (Fin n) (Fin n) R) = X.1 * Y.1 - Y.1 * X.1 := rfl

/-- Alternating property $[X, X] = 0$ of `traceZeroCommutator`. -/
@[simp] theorem traceZeroCommutator_self (X : traceZeroSubmodule R n) :
    traceZeroCommutator X X = 0 := by
  ext i j
  simp [traceZeroCommutator]

/-- Skew-symmetry $[X, Y] = -[Y, X]$ of `traceZeroCommutator`. -/
theorem traceZeroCommutator_swap (X Y : traceZeroSubmodule R n) :
    traceZeroCommutator X Y = -traceZeroCommutator Y X := by
  apply Subtype.ext
  change X.1 * Y.1 - Y.1 * X.1 = -(Y.1 * X.1 - X.1 * Y.1)
  rw [neg_sub]

/-- The Jacobi identity $[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0$ on
`traceZeroSubmodule R n`. -/
theorem traceZeroCommutator_jacobi (X Y Z : traceZeroSubmodule R n) :
    traceZeroCommutator X (traceZeroCommutator Y Z) +
      traceZeroCommutator Y (traceZeroCommutator Z X) +
      traceZeroCommutator Z (traceZeroCommutator X Y) = 0 := by
  apply Subtype.ext
  change (X.1 * (Y.1 * Z.1 - Z.1 * Y.1) - (Y.1 * Z.1 - Z.1 * Y.1) * X.1) +
    (Y.1 * (Z.1 * X.1 - X.1 * Z.1) - (Z.1 * X.1 - X.1 * Z.1) * Y.1) +
    (Z.1 * (X.1 * Y.1 - Y.1 * X.1) - (X.1 * Y.1 - Y.1 * X.1) * Z.1) = 0
  noncomm_ring

/-- Left conjugation $g \cdot X := g X g^{-1}$ of $\mathrm{GL}_n(R)$ on $M_n(R)$. -/
def conjAct (g : GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R := g.val * X * g⁻¹.val

/-- Unfolding formula for `conjAct`. -/
theorem conjAct_def (g : GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    conjAct g X = g.val * X * g⁻¹.val := rfl

/-- Conjugation by $1 \in \mathrm{GL}_n(R)$ acts as the identity on $M_n(R)$. -/
@[simp] theorem conjAct_one (X : Matrix (Fin n) (Fin n) R) :
    conjAct (1 : GeneralLinearGroup (Fin n) R) X = X := by simp [conjAct]

/-- Associativity $(gh) \cdot X = g \cdot (h \cdot X)$ of $\mathrm{GL}_n(R)$-conjugation. -/
theorem conjAct_mul (g h : GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    conjAct (g * h) X = conjAct g (conjAct h X) := by
  simp only [conjAct, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

@[simp] theorem conjAct_zero (g : GeneralLinearGroup (Fin n) R) :
    conjAct g (0 : Matrix (Fin n) (Fin n) R) = 0 := by simp [conjAct]

@[simp] theorem conjAct_one_matrix (g : GeneralLinearGroup (Fin n) R) :
    conjAct g (1 : Matrix (Fin n) (Fin n) R) = 1 := by simp [conjAct]

theorem conjAct_add (g : GeneralLinearGroup (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    conjAct g (X + Y) = conjAct g X + conjAct g Y := by
  simp only [conjAct, Matrix.mul_add, Matrix.add_mul]

theorem conjAct_neg (g : GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    conjAct g (-X) = -conjAct g X := by simp only [conjAct, Matrix.mul_neg, Matrix.neg_mul]

theorem conjAct_sub (g : GeneralLinearGroup (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    conjAct g (X - Y) = conjAct g X - conjAct g Y := by
  simp only [conjAct, Matrix.mul_sub, Matrix.sub_mul]

theorem conjAct_smul (g : GeneralLinearGroup (Fin n) R) (c : R) (X : Matrix (Fin n) (Fin n) R) :
    conjAct g (c • X) = c • conjAct g X := by
  simp only [conjAct, Matrix.mul_smul, Matrix.smul_mul]

/-- $\mathrm{GL}_n(R)$-conjugation is multiplicative: $g \cdot (XY) = (g \cdot X)(g \cdot Y)$. -/
theorem conjAct_mul_matrix (g : GeneralLinearGroup (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    conjAct g (X * Y) = conjAct g X * conjAct g Y := by
  have hinv : g⁻¹.val * g.val = (1 : Matrix (Fin n) (Fin n) R) := Units.inv_mul g
  symm
  calc
    conjAct g X * conjAct g Y
      = g.val * X * (g⁻¹.val * g.val) * Y * g⁻¹.val := by simp only [conjAct, Matrix.mul_assoc]
    _ = conjAct g (X * Y) := by simp only [hinv, Matrix.mul_one, conjAct, Matrix.mul_assoc]

@[simp] theorem conjAct_inv_conjAct (g : GeneralLinearGroup (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) : conjAct g⁻¹ (conjAct g X) = X := by
  rw [← conjAct_mul, inv_mul_cancel, conjAct_one]

@[simp] theorem conjAct_conjAct_inv (g : GeneralLinearGroup (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) : conjAct g (conjAct g⁻¹ X) = X := by
  rw [← conjAct_mul, mul_inv_cancel, conjAct_one]

/-- Matrix trace is invariant under $\mathrm{GL}_n(R)$-conjugation. -/
@[simp] theorem trace_conjAct (g : GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (conjAct g X).trace = X.trace := Matrix.trace_units_conj g X

/-- $\mathrm{GL}_n(R)$-conjugation on $M_n(R)$ packaged as an $R$-linear automorphism. -/
def conjActLinearEquiv (g : GeneralLinearGroup (Fin n) R) :
    Matrix (Fin n) (Fin n) R ≃ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := conjAct g
  map_add' := conjAct_add g
  map_smul' := conjAct_smul g
  invFun := conjAct g⁻¹
  left_inv := conjAct_inv_conjAct g
  right_inv := conjAct_conjAct_inv g

@[simp] theorem conjActLinearEquiv_apply (g : GeneralLinearGroup (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) : conjActLinearEquiv g X = conjAct g X := rfl

@[simp] theorem conjActLinearEquiv_symm (g : GeneralLinearGroup (Fin n) R) :
    (conjActLinearEquiv g).symm = conjActLinearEquiv g⁻¹ := rfl

@[simp] theorem conjActLinearEquiv_one : conjActLinearEquiv (1 : GeneralLinearGroup (Fin n) R) =
      LinearEquiv.refl R (Matrix (Fin n) (Fin n) R) := by
  ext X i j
  simp

/-- Functoriality of `conjActLinearEquiv` under multiplication in $\mathrm{GL}_n(R)$. -/
theorem conjActLinearEquiv_mul (g h : GeneralLinearGroup (Fin n) R) :
    conjActLinearEquiv (g * h) = (conjActLinearEquiv h).trans (conjActLinearEquiv g) := by
  ext X i j
  simp [conjAct_mul]

/-- $\mathrm{GL}_n(R)$-conjugation preserves `traceZeroSubmodule R n`. -/
theorem conjAct_mem_traceZeroSubmodule (g : GeneralLinearGroup (Fin n) R)
    {X : Matrix (Fin n) (Fin n) R} (hX : X ∈ traceZeroSubmodule R n) :
    conjAct g X ∈ traceZeroSubmodule R n := by
  rw [mem_traceZeroSubmodule_iff, trace_conjAct]
  exact hX

theorem conjAct_mem_traceZeroSubmodule_iff (g : GeneralLinearGroup (Fin n) R)
    {X : Matrix (Fin n) (Fin n) R} :
    conjAct g X ∈ traceZeroSubmodule R n ↔ X ∈ traceZeroSubmodule R n := by
  rw [mem_traceZeroSubmodule_iff, mem_traceZeroSubmodule_iff, trace_conjAct]

/-- Restricted $\mathrm{GL}_n(R)$-conjugation on `traceZeroSubmodule R n` as an $R$-linear
automorphism. -/
def traceZeroConjLinearEquiv (g : GeneralLinearGroup (Fin n) R) :
    traceZeroSubmodule R n ≃ₗ[R] traceZeroSubmodule R n where
  toFun x := ⟨conjAct g x.1, conjAct_mem_traceZeroSubmodule g x.2⟩
  map_add' x y := Subtype.ext (conjAct_add g x.1 y.1)
  map_smul' c x := Subtype.ext (conjAct_smul g c x.1)
  invFun x := ⟨conjAct g⁻¹ x.1, conjAct_mem_traceZeroSubmodule g⁻¹ x.2⟩
  left_inv x := Subtype.ext (conjAct_inv_conjAct g x.1)
  right_inv x := Subtype.ext (conjAct_conjAct_inv g x.1)

@[simp] theorem coe_traceZeroConjLinearEquiv_apply (g : GeneralLinearGroup (Fin n) R)
    (x : traceZeroSubmodule R n) :
    (traceZeroConjLinearEquiv g x : Matrix (Fin n) (Fin n) R) = conjAct g x.1 := rfl

@[simp] theorem traceZeroConjLinearEquiv_symm (g : GeneralLinearGroup (Fin n) R) :
    (traceZeroConjLinearEquiv g).symm = traceZeroConjLinearEquiv g⁻¹ := rfl

@[simp] theorem traceZeroConjLinearEquiv_inv_apply (g : GeneralLinearGroup (Fin n) R)
    (x : traceZeroSubmodule R n) :
    traceZeroConjLinearEquiv g⁻¹ (traceZeroConjLinearEquiv g x) = x :=
  Subtype.ext (conjAct_inv_conjAct g x.1)

@[simp] theorem traceZeroConjLinearEquiv_apply_inv (g : GeneralLinearGroup (Fin n) R)
    (x : traceZeroSubmodule R n) :
    traceZeroConjLinearEquiv g (traceZeroConjLinearEquiv g⁻¹ x) = x :=
  Subtype.ext (conjAct_conjAct_inv g x.1)

@[simp] theorem traceZeroConjLinearEquiv_one :
    traceZeroConjLinearEquiv (1 : GeneralLinearGroup (Fin n) R) =
      LinearEquiv.refl R (traceZeroSubmodule R n) := by
  ext x i j
  simp

theorem traceZeroConjLinearEquiv_mul (g h : GeneralLinearGroup (Fin n) R) :
    traceZeroConjLinearEquiv (g * h) =
      (traceZeroConjLinearEquiv h).trans (traceZeroConjLinearEquiv g) := by
  ext x i j
  simp [conjAct_mul]

/-- $\mathrm{GL}_n(R)$-conjugation respects `traceZeroCommutator` as a Lie algebra automorphism. -/
theorem traceZeroConjLinearEquiv_commutator (g : GeneralLinearGroup (Fin n) R)
    (x y : traceZeroSubmodule R n) : traceZeroConjLinearEquiv g (traceZeroCommutator x y) =
      traceZeroCommutator (traceZeroConjLinearEquiv g x) (traceZeroConjLinearEquiv g y) := by
  apply Subtype.ext
  change conjAct g (x.1 * y.1 - y.1 * x.1) =
    conjAct g x.1 * conjAct g y.1 - conjAct g y.1 * conjAct g x.1
  rw [conjAct_sub, conjAct_mul_matrix, conjAct_mul_matrix]

variable (R n) in
/-- The trace-zero adjoint representation $\mathrm{Ad}^0 : \mathrm{GL}_n(R) \to^*
\mathrm{End}_R(\mathfrak{sl}_n(R))$ as a monoid homomorphism. -/
def adZeroEndMonoidHom :
    GeneralLinearGroup (Fin n) R →* Module.End R (traceZeroSubmodule R n) where
  toFun g := (traceZeroConjLinearEquiv g).toLinearMap
  map_one' := by
    ext x i j
    simp
  map_mul' g h := by
    ext x i j
    simp [conjAct_mul]

@[simp] theorem adZeroEndMonoidHom_apply (g : GeneralLinearGroup (Fin n) R)
    (x : traceZeroSubmodule R n) :
    adZeroEndMonoidHom R n g x = traceZeroConjLinearEquiv g x := rfl

end CommRingBasic

section AdjointBridge
variable {R : Type*} [CommRing R] {G : Type*} [Monoid G] {n : ℕ}
/-- Canonical $R$-linear isomorphism between `GaloisDeformation.AdjointModule ρ₀` and $M_n(R)$. -/
def adjointModuleLinearEquiv (ρ₀ : G →* GeneralLinearGroup (Fin n) R) :
    GaloisDeformation.AdjointModule ρ₀ ≃ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := GaloisDeformation.AdjointModule.toMatrix
  map_add' := GaloisDeformation.AdjointModule.toMatrix_add
  map_smul' := GaloisDeformation.AdjointModule.toMatrix_smul
  invFun := GaloisDeformation.AdjointModule.ofMatrix
  left_inv := GaloisDeformation.AdjointModule.ofMatrix_toMatrix
  right_inv := GaloisDeformation.AdjointModule.toMatrix_ofMatrix

@[simp] theorem adjointModuleLinearEquiv_apply (ρ₀ : G →* GeneralLinearGroup (Fin n) R)
    (x : GaloisDeformation.AdjointModule ρ₀) : adjointModuleLinearEquiv ρ₀ x = x.toMatrix := rfl

@[simp] theorem adjointModuleLinearEquiv_symm_apply (ρ₀ : G →* GeneralLinearGroup (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) :
    (adjointModuleLinearEquiv ρ₀).symm X = GaloisDeformation.AdjointModule.ofMatrix X := rfl

/-- Equivariance of `adjointModuleLinearEquiv` intertwining the $G$-action on `AdjointModule ρ₀`
with `conjAct (ρ₀ g)`. -/
theorem adjointModuleLinearEquiv_smul (ρ₀ : G →* GeneralLinearGroup (Fin n) R)
    (g : G) (x : GaloisDeformation.AdjointModule ρ₀) :
    adjointModuleLinearEquiv ρ₀ (g • x) = conjAct (ρ₀ g) (adjointModuleLinearEquiv ρ₀ x) :=
  GaloisDeformation.AdjointModule.smul_toMatrix g x

/-- Membership in `GaloisDeformation.tracelessAdjointSubmodule ρ₀` agrees with membership of the
underlying matrix in `traceZeroSubmodule R n`. -/
theorem mem_tracelessAdjointSubmodule_iff_mem_traceZeroSubmodule
    {ρ₀ : G →* GeneralLinearGroup (Fin n) R} {x : GaloisDeformation.AdjointModule ρ₀} :
    x ∈ GaloisDeformation.tracelessAdjointSubmodule ρ₀ ↔ x.toMatrix ∈ traceZeroSubmodule R n := by
  rw [GaloisDeformation.mem_tracelessAdjointSubmodule_iff, mem_traceZeroSubmodule_iff]

/-- Canonical $R$-linear isomorphism identifying `GaloisDeformation.tracelessAdjointSubmodule ρ₀`
with `traceZeroSubmodule R n`. -/
def tracelessAdjointLinearEquiv (ρ₀ : G →* GeneralLinearGroup (Fin n) R) :
    GaloisDeformation.tracelessAdjointSubmodule ρ₀ ≃ₗ[R] traceZeroSubmodule R n where
  toFun x := ⟨x.1.toMatrix, mem_tracelessAdjointSubmodule_iff_mem_traceZeroSubmodule.mp x.2⟩
  map_add' x y := Subtype.ext (GaloisDeformation.AdjointModule.toMatrix_add x.1 y.1)
  map_smul' c x := Subtype.ext (GaloisDeformation.AdjointModule.toMatrix_smul c x.1)
  invFun X := ⟨GaloisDeformation.AdjointModule.ofMatrix (ρ₀ := ρ₀) X.1, by
    rw [GaloisDeformation.mem_tracelessAdjointSubmodule_iff]
    exact X.2⟩
  left_inv x := Subtype.ext (GaloisDeformation.AdjointModule.ofMatrix_toMatrix x.1)
  right_inv X := Subtype.ext (GaloisDeformation.AdjointModule.toMatrix_ofMatrix (ρ₀ := ρ₀) X.1)

@[simp] theorem coe_tracelessAdjointLinearEquiv_apply (ρ₀ : G →* GeneralLinearGroup (Fin n) R)
    (x : GaloisDeformation.tracelessAdjointSubmodule ρ₀) :
    (tracelessAdjointLinearEquiv ρ₀ x : Matrix (Fin n) (Fin n) R) = x.1.toMatrix := rfl

@[simp] theorem toMatrix_tracelessAdjointLinearEquiv_symm_apply
    (ρ₀ : G →* GeneralLinearGroup (Fin n) R) (X : traceZeroSubmodule R n) :
    ((tracelessAdjointLinearEquiv ρ₀).symm X).1.toMatrix = X.1 := rfl

/-- $G$-equivariance of `tracelessAdjointLinearEquiv` intertwining $g \cdot x$ with
`traceZeroConjLinearEquiv (ρ₀ g)`. -/
theorem tracelessAdjointLinearEquiv_smul (ρ₀ : G →* GeneralLinearGroup (Fin n) R)
    (g : G) (x : GaloisDeformation.tracelessAdjointSubmodule ρ₀) :
    tracelessAdjointLinearEquiv ρ₀ (g • x) =
      traceZeroConjLinearEquiv (ρ₀ g) (tracelessAdjointLinearEquiv ρ₀ x) :=
  Subtype.ext (GaloisDeformation.AdjointModule.smul_toMatrix g x.1)

end AdjointBridge

section Dimension
variable (R : Type*) [CommRing R]
/-- Matrix trace `Matrix.traceLinearMap (Fin n) R R` is surjective whenever $n \ge 1$. -/
theorem traceLinearMap_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (Matrix.traceLinearMap (Fin n) R R) := by
  intro r
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
  exact ⟨Matrix.single i₀ i₀ r, Matrix.trace_single_eq_same i₀ r⟩

/-- The range of `Matrix.traceLinearMap (Fin n) R R` is the whole ring $\top$ whenever $n \ge 1$. -/
theorem range_traceLinearMap_eq_top {n : ℕ} (hn : 1 ≤ n) :
    LinearMap.range (Matrix.traceLinearMap (Fin n) R R) = ⊤ :=
  LinearMap.range_eq_top.mpr (traceLinearMap_surjective R hn)

end Dimension

section FieldDimension
variable (k : Type*) [Field k]
/-- Rank-nullity identity $\dim_k \mathfrak{sl}_n(k) + 1 = n^2$ over any field $k$ for $n \ge 1$. -/
theorem finrank_traceZeroSubmodule_add_one {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank k (traceZeroSubmodule k n) + 1 = n ^ 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) k k)
  rw [range_traceLinearMap_eq_top k hn, finrank_top, Module.finrank_self,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq, add_comm] at hrn
  exact hrn

/-- Exact vector-space dimension $\dim_k \mathfrak{sl}_n(k) = n^2 - 1$ over any field $k$ for
$n \ge 1$. -/
theorem finrank_traceZeroSubmodule {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank k (traceZeroSubmodule k n) = n ^ 2 - 1 := by
  have hadd := finrank_traceZeroSubmodule_add_one k hn
  omega

/-- For $n = 0$, the matrix space is trivial and $\dim_k \mathfrak{sl}_0(k) = 0$. -/
@[simp] theorem finrank_traceZeroSubmodule_zero :
    Module.finrank k (traceZeroSubmodule k 0) = 0 := by
  have hsub : Subsingleton (traceZeroSubmodule k 0) := inferInstance
  exact Module.finrank_zero_of_subsingleton

end FieldDimension

/-! ### 2. Scalar-Traceless Direct Sum Decomposition & Equivariant Projection -/

section ScalarSubmoduleCommRing
variable {R : Type*} [CommRing R] {n : ℕ}
variable (R n) in
/-- The $R$-submodule $R \cdot I_n \subseteq M_n(R)$ of scalar $n \times n$ matrices, defined as
the range of the algebra structure map $R \to_R M_n(R)$. -/
def scalarMatrixSubmodule : Submodule R (Matrix (Fin n) (Fin n) R) :=
  LinearMap.range (Algebra.linearMap R (Matrix (Fin n) (Fin n) R))

variable (R n) in
/-- Unfolding identity for `scalarMatrixSubmodule`. -/
theorem scalarMatrixSubmodule_def :
    scalarMatrixSubmodule R n = LinearMap.range (Algebra.linearMap R (Matrix (Fin n) (Fin n) R)) :=
  rfl

/-- A matrix lies in `scalarMatrixSubmodule R n` if and only if it has the form $c \cdot I_n$ for
some scalar $c \in R$. -/
theorem mem_scalarMatrixSubmodule_iff {X : Matrix (Fin n) (Fin n) R} :
    X ∈ scalarMatrixSubmodule R n ↔ ∃ c : R, c • (1 : Matrix (Fin n) (Fin n) R) = X := by
  rw [scalarMatrixSubmodule, LinearMap.mem_range]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · rwa [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] at hc
  · rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    exact hc

/-- Every scalar multiple $c \cdot I_n$ of the identity matrix belongs to
`scalarMatrixSubmodule R n`. -/
theorem smul_one_mem_scalarMatrixSubmodule (c : R) :
    c • (1 : Matrix (Fin n) (Fin n) R) ∈ scalarMatrixSubmodule R n :=
  mem_scalarMatrixSubmodule_iff.mpr ⟨c, rfl⟩

/-- The identity matrix $I_n$ belongs to `scalarMatrixSubmodule R n`. -/
theorem one_mem_scalarMatrixSubmodule :
    (1 : Matrix (Fin n) (Fin n) R) ∈ scalarMatrixSubmodule R n := by
  simpa using smul_one_mem_scalarMatrixSubmodule (R := R) (n := n) 1

/-- Every scalar matrix is fixed pointwise by $\mathrm{GL}_n(R)$-conjugation. -/
theorem conjAct_eq_self_of_mem_scalarMatrixSubmodule (g : GeneralLinearGroup (Fin n) R)
    {X : Matrix (Fin n) (Fin n) R} (hX : X ∈ scalarMatrixSubmodule R n) : conjAct g X = X := by
  obtain ⟨c, rfl⟩ := mem_scalarMatrixSubmodule_iff.mp hX
  rw [conjAct_smul, conjAct_one_matrix]

/-- $\mathrm{GL}_n(R)$-conjugation preserves `scalarMatrixSubmodule R n`. -/
theorem conjAct_mem_scalarMatrixSubmodule (g : GeneralLinearGroup (Fin n) R)
    {X : Matrix (Fin n) (Fin n) R} (hX : X ∈ scalarMatrixSubmodule R n) :
    conjAct g X ∈ scalarMatrixSubmodule R n := by
  rw [conjAct_eq_self_of_mem_scalarMatrixSubmodule g hX]
  exact hX

private theorem trace_smul_one (c : R) :
    (c • (1 : Matrix (Fin n) (Fin n) R)).trace = c * (n : R) := by
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]

end ScalarSubmoduleCommRing

section ScalarTracelessSplitting
variable {k : Type*} [Field k] {n : ℕ}
private theorem one_matrix_ne_zero_of_one_le {R : Type*} [CommRing R] [Nontrivial R]
    {m : ℕ} (hm : 1 ≤ m) : (1 : Matrix (Fin m) (Fin m) R) ≠ 0 := by
  intro hzero
  let i₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
  have hentry : (1 : Matrix (Fin m) (Fin m) R) i₀ i₀ = (0 : Matrix (Fin m) (Fin m) R) i₀ i₀ :=
    congrFun (congrFun hzero i₀) i₀
  simp at hentry

/-- Over a field $k$ with $n \ge 1$, the scalar matrices $k \cdot I_n$ and the trace-zero matrices
$\mathfrak{sl}_n(k)$ intersect trivially if and only if $(n : k) \neq 0$. -/
theorem scalarMatrixSubmodule_inf_traceZeroSubmodule_eq_bot_iff (hn : 1 ≤ n) :
    scalarMatrixSubmodule k n ⊓ traceZeroSubmodule k n = ⊥ ↔ (n : k) ≠ 0 := by
  constructor
  · intro hbot hn_zero
    have hone_mem :
        (1 : Matrix (Fin n) (Fin n) k) ∈ scalarMatrixSubmodule k n ⊓ traceZeroSubmodule k n := by
      refine ⟨one_mem_scalarMatrixSubmodule, ?_⟩
      change (1 : Matrix (Fin n) (Fin n) k).trace = 0
      rw [Matrix.trace_one, Fintype.card_fin]
      exact hn_zero
    rw [hbot, Submodule.mem_bot] at hone_mem
    exact one_matrix_ne_zero_of_one_le hn hone_mem
  · intro hn_ne
    rw [Submodule.eq_bot_iff]
    rintro X ⟨hscal, htr⟩
    obtain ⟨c, rfl⟩ := mem_scalarMatrixSubmodule_iff.mp hscal
    change (c • (1 : Matrix (Fin n) (Fin n) k)).trace = 0 at htr
    rw [trace_smul_one] at htr
    have hc : c = 0 := (mul_eq_zero.mp htr).resolve_right hn_ne
    rw [hc, zero_smul]

/-- Disjointness formulation of `scalarMatrixSubmodule_inf_traceZeroSubmodule_eq_bot_iff`. -/
theorem disjoint_scalarMatrixSubmodule_traceZeroSubmodule_iff (hn : 1 ≤ n) :
    Disjoint (scalarMatrixSubmodule k n) (traceZeroSubmodule k n) ↔ (n : k) ≠ 0 := by
  rw [disjoint_iff]
  exact scalarMatrixSubmodule_inf_traceZeroSubmodule_eq_bot_iff hn

variable (k n) in
/-- The explicit $k$-linear trace-zero projection $\pi^0 : M_n(k) \to_k M_n(k)$ defined by
$\pi^0(X) = X - (n : k)^{-1} \cdot (\mathrm{tr}(X) \cdot I_n)$. -/
def traceZeroProj : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun X := X - (n : k)⁻¹ • (X.trace • (1 : Matrix (Fin n) (Fin n) k))
  map_add' X Y := by
    rw [Matrix.trace_add, add_smul, smul_add]
    abel
  map_smul' c X := by
    rw [Matrix.trace_smul, RingHom.id_apply, smul_sub, smul_comm c (n : k)⁻¹, smul_assoc]

/-- Explicit evaluation formula for `traceZeroProj`. -/
theorem traceZeroProj_apply (X : Matrix (Fin n) (Fin n) k) :
    traceZeroProj k n X = X - (n : k)⁻¹ • (X.trace • (1 : Matrix (Fin n) (Fin n) k)) := rfl

/-- When $(n : k) \neq 0$, the projection $\pi^0(X)$ has trace zero for every $X \in M_n(k)$. -/
@[simp] theorem trace_traceZeroProj (hn : (n : k) ≠ 0) (X : Matrix (Fin n) (Fin n) k) :
    (traceZeroProj k n X).trace = 0 := by
  rw [traceZeroProj_apply, Matrix.trace_sub, smul_smul, trace_smul_one, mul_assoc,
    mul_comm X.trace (n : k), ← mul_assoc, inv_mul_cancel₀ hn, one_mul, sub_self]

/-- When $(n : k) \neq 0$, `traceZeroProj k n X` lies in `traceZeroSubmodule k n`. -/
theorem traceZeroProj_mem_traceZeroSubmodule (hn : (n : k) ≠ 0) (X : Matrix (Fin n) (Fin n) k) :
    traceZeroProj k n X ∈ traceZeroSubmodule k n := trace_traceZeroProj hn X

/-- Every trace-zero matrix $X \in \mathfrak{sl}_n(k)$ is fixed by `traceZeroProj k n`. -/
theorem traceZeroProj_eq_self_of_mem {X : Matrix (Fin n) (Fin n) k}
    (hX : X ∈ traceZeroSubmodule k n) : traceZeroProj k n X = X := by
  rw [mem_traceZeroSubmodule_iff] at hX
  rw [traceZeroProj_apply, hX, zero_smul, smul_zero, sub_zero]

/-- When $(n : k) \neq 0$, `traceZeroProj k n` annihilates the identity matrix $I_n$. -/
@[simp] theorem traceZeroProj_one (hn : (n : k) ≠ 0) :
    traceZeroProj k n (1 : Matrix (Fin n) (Fin n) k) = 0 := by
  rw [traceZeroProj_apply, Matrix.trace_one, Fintype.card_fin, smul_smul, inv_mul_cancel₀ hn,
    one_smul, sub_self]

/-- Idempotence $\pi^0(\pi^0(X)) = \pi^0(X)$ of `traceZeroProj` when $(n : k) \neq 0$. -/
@[simp] theorem traceZeroProj_traceZeroProj (hn : (n : k) ≠ 0) (X : Matrix (Fin n) (Fin n) k) :
    traceZeroProj k n (traceZeroProj k n X) = traceZeroProj k n X :=
  traceZeroProj_eq_self_of_mem (traceZeroProj_mem_traceZeroSubmodule hn X)

/-- Operator idempotence $\pi^0 \circ \pi^0 = \pi^0$ when $(n : k) \neq 0$. -/
theorem traceZeroProj_idem (hn : (n : k) ≠ 0) :
    (traceZeroProj k n).comp (traceZeroProj k n) = traceZeroProj k n := by
  ext X i j
  rw [LinearMap.comp_apply, traceZeroProj_traceZeroProj hn X]

/-- When $(n : k) \neq 0$, the kernel of `traceZeroProj k n` is precisely
`scalarMatrixSubmodule k n`. -/
theorem ker_traceZeroProj_eq_scalar (hn : (n : k) ≠ 0) :
    LinearMap.ker (traceZeroProj k n) = scalarMatrixSubmodule k n := by
  ext X
  rw [LinearMap.mem_ker, mem_scalarMatrixSubmodule_iff]
  constructor
  · intro hker
    rw [traceZeroProj_apply, sub_eq_zero] at hker
    refine ⟨(n : k)⁻¹ * X.trace, ?_⟩
    rw [← smul_smul]
    exact hker.symm
  · rintro ⟨c, rfl⟩
    rw [map_smul, traceZeroProj_one hn, smul_zero]

/-- When $(n : k) \neq 0$, the range of `traceZeroProj k n` is precisely
`traceZeroSubmodule k n`. -/
theorem range_traceZeroProj_eq_traceZero (hn : (n : k) ≠ 0) :
    LinearMap.range (traceZeroProj k n) = traceZeroSubmodule k n := by
  ext X
  rw [LinearMap.mem_range]
  exact ⟨fun ⟨Y, hY⟩ ↦ hY ▸ traceZeroProj_mem_traceZeroSubmodule hn Y,
    fun hX ↦ ⟨X, traceZeroProj_eq_self_of_mem hX⟩⟩

/-- $\mathrm{GL}_n(k)$-equivariance $\pi^0(g \cdot X) = g \cdot \pi^0(X)$ of `traceZeroProj`. -/
theorem traceZeroProj_conjAct (g : GeneralLinearGroup (Fin n) k) (X : Matrix (Fin n) (Fin n) k) :
    traceZeroProj k n (conjAct g X) = conjAct g (traceZeroProj k n X) := by
  rw [traceZeroProj_apply, traceZeroProj_apply, trace_conjAct, conjAct_sub, conjAct_smul,
    conjAct_smul, conjAct_one_matrix]

private theorem one_le_of_natCast_ne_zero {R : Type*} [AddGroupWithOne R] {m : ℕ}
    (hm : (m : R) ≠ 0) : 1 ≤ m := by
  by_contra hlt
  have hzero : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
  subst hzero
  exact hm Nat.cast_zero

/-- When $(n : k) \neq 0$, the full matrix algebra splits as the internal direct sum
$M_n(k) = (k \cdot I_n) \oplus \mathfrak{sl}_n(k)$. -/
theorem isCompl_scalarMatrixSubmodule_traceZeroSubmodule (hn : (n : k) ≠ 0) :
    IsCompl (scalarMatrixSubmodule k n) (traceZeroSubmodule k n) := by
  refine ⟨(disjoint_scalarMatrixSubmodule_traceZeroSubmodule_iff
    (one_le_of_natCast_ne_zero hn)).mpr hn, ?_⟩
  rw [Submodule.codisjoint_iff_exists_add_eq]
  intro X
  refine ⟨((n : k)⁻¹ * X.trace) • (1 : Matrix (Fin n) (Fin n) k), traceZeroProj k n X,
    smul_one_mem_scalarMatrixSubmodule _, traceZeroProj_mem_traceZeroSubmodule hn X, ?_⟩
  rw [traceZeroProj_apply, smul_smul, add_sub_cancel]

/-- Over a field $k$ with $n \ge 1$, the submodules `scalarMatrixSubmodule k n` and
`traceZeroSubmodule k n` are complementary in $M_n(k)$ if and only if $(n : k) \neq 0$. -/
theorem isCompl_scalarMatrixSubmodule_traceZeroSubmodule_iff (hn : 1 ≤ n) :
    IsCompl (scalarMatrixSubmodule k n) (traceZeroSubmodule k n) ↔ (n : k) ≠ 0 :=
  ⟨fun hcompl ↦ (disjoint_scalarMatrixSubmodule_traceZeroSubmodule_iff hn).mp hcompl.disjoint,
    isCompl_scalarMatrixSubmodule_traceZeroSubmodule⟩

end ScalarTracelessSplitting

/-! ### 3. Invariant Trace Bilinear Form & Exact Non-Degeneracy Criterion -/

section TraceBilinCommRing
variable {R : Type*} [CommRing R] {n : ℕ}
variable (R n) in
/-- The invariant trace bilinear form $B(X, Y) = \mathrm{tr}(X Y)$ on $M_n(R)$. -/
def matrixTraceBilin : BilinForm R (Matrix (Fin n) (Fin n) R) :=
  LinearMap.mk₂ R (fun X Y ↦ (X * Y).trace)
    (fun X₁ X₂ Y ↦ by rw [Matrix.add_mul, Matrix.trace_add])
    (fun c X Y ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun X Y₁ Y₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add])
    (fun c X Y ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

@[simp] theorem matrixTraceBilin_apply (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTraceBilin R n X Y = (X * Y).trace := rfl

variable (R n) in
/-- The matrix trace bilinear form $B(X, Y) = \mathrm{tr}(XY)$ is symmetric. -/
theorem isSymm_matrixTraceBilin : (matrixTraceBilin R n).IsSymm :=
  ⟨fun X Y ↦ Matrix.trace_mul_comm X Y⟩

theorem matrixTraceBilin_symm (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTraceBilin R n X Y = matrixTraceBilin R n Y X := Matrix.trace_mul_comm X Y

/-- Associativity $\mathrm{tr}([Z, X] Y) + \mathrm{tr}(X [Z, Y]) = 0$ of `matrixTraceBilin` with
respect to the matrix commutator. -/
theorem matrixTraceBilin_commutator_add (Z X Y : Matrix (Fin n) (Fin n) R) :
    matrixTraceBilin R n (Z * X - X * Z) Y + matrixTraceBilin R n X (Z * Y - Y * Z) = 0 := by
  simp only [matrixTraceBilin_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  rw [← Matrix.mul_assoc X Z Y, Matrix.trace_mul_cycle' X Y Z, ← Matrix.mul_assoc Z X Y]
  ring

/-- $\mathrm{GL}_n(R)$-invariance $B(g \cdot X, g \cdot Y) = B(X, Y)$ of `matrixTraceBilin`. -/
theorem matrixTraceBilin_conjAct (g : GeneralLinearGroup (Fin n) R)
    (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTraceBilin R n (conjAct g X) (conjAct g Y) = matrixTraceBilin R n X Y := by
  rw [matrixTraceBilin_apply, matrixTraceBilin_apply, ← conjAct_mul_matrix, trace_conjAct]

/-- Pairing $X \in M_n(R)$ on the right with the elementary matrix $E_{j,i}$ extracts $X_{i,j}$. -/
theorem matrixTraceBilin_single_right (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    matrixTraceBilin R n X (Matrix.single j i 1) = X i j := by
  rw [matrixTraceBilin_apply, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]

/-- Pairing $Y \in M_n(R)$ on the left with the elementary matrix $E_{i,j}$ extracts $Y_{j,i}$. -/
theorem matrixTraceBilin_single_left (i j : Fin n) (Y : Matrix (Fin n) (Fin n) R) :
    matrixTraceBilin R n (Matrix.single i j 1) Y = Y j i := by
  rw [matrixTraceBilin_apply, Matrix.trace_single_mul, one_smul]

variable (R n) in
/-- Over any commutative ring $R$, the full matrix trace pairing `matrixTraceBilin R n` is
left-separating. -/
theorem separatingLeft_matrixTraceBilin : (matrixTraceBilin R n).SeparatingLeft := by
  intro X hX
  ext i j
  rw [← matrixTraceBilin_single_right X i j, hX (Matrix.single j i 1)]
  rfl

variable (R n) in
/-- Over any commutative ring $R$, the full matrix trace pairing `matrixTraceBilin R n` is
right-separating. -/
theorem separatingRight_matrixTraceBilin : (matrixTraceBilin R n).SeparatingRight := by
  intro Y hY
  ext i j
  rw [← matrixTraceBilin_single_left j i Y, hY (Matrix.single j i 1)]
  rfl

variable (R n) in
/-- Over any commutative ring $R$, the full matrix trace pairing `matrixTraceBilin R n` is
non-degenerate (both left- and right-separating). -/
theorem matrixTraceBilin_nondegenerate : (matrixTraceBilin R n).Nondegenerate :=
  ⟨separatingLeft_matrixTraceBilin R n, separatingRight_matrixTraceBilin R n⟩

variable (R n) in
/-- Over any commutative ring $R$, the orthogonal complement of `scalarMatrixSubmodule R n` under
`matrixTraceBilin R n` is `traceZeroSubmodule R n`. -/
theorem orthogonal_scalarMatrixSubmodule_eq_traceZeroSubmodule :
    (matrixTraceBilin R n).orthogonal (scalarMatrixSubmodule R n) = traceZeroSubmodule R n := by
  ext X
  rw [BilinForm.mem_orthogonal_iff, mem_traceZeroSubmodule_iff]
  refine ⟨fun horth ↦ by simpa using horth 1 one_mem_scalarMatrixSubmodule, fun htr Y hY ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mem_scalarMatrixSubmodule_iff.mp hY
  rw [matrixTraceBilin_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr, smul_zero]

variable (R n) in
/-- Over any commutative ring $R$, the orthogonal complement of `traceZeroSubmodule R n` under
`matrixTraceBilin R n` is `scalarMatrixSubmodule R n`. -/
theorem orthogonal_traceZeroSubmodule_eq_scalarMatrixSubmodule :
    (matrixTraceBilin R n).orthogonal (traceZeroSubmodule R n) = scalarMatrixSubmodule R n := by
  ext X
  rw [BilinForm.mem_orthogonal_iff]
  constructor
  · intro horth
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [Subsingleton.elim X 0]
      exact Submodule.zero_mem _
    · let i₀ : Fin n := ⟨0, hn_pos⟩
      rw [mem_scalarMatrixSubmodule_iff]
      refine ⟨X i₀ i₀, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        have hdiag := horth (Matrix.single i₀ i₀ 1 - Matrix.single i i 1)
          (single_sub_single_mem_traceZeroSubmodule i₀ i 1)
        rw [BilinForm.sub_left, matrixTraceBilin_single_left, matrixTraceBilin_single_left,
          sub_eq_zero] at hdiag
        simp [hdiag]
      · have hoff := horth (Matrix.single j i 1)
          (single_mem_traceZeroSubmodule_of_ne (Ne.symm hij) 1)
        rw [matrixTraceBilin_single_left] at hoff
        simp [hij, hoff]
  · intro hscal Y hY
    obtain ⟨c, rfl⟩ := mem_scalarMatrixSubmodule_iff.mp hscal
    rw [matrixTraceBilin_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      mem_traceZeroSubmodule_iff.mp hY, smul_zero]

variable (R n) in
/-- Restriction $B_0$ of `matrixTraceBilin R n` to `traceZeroSubmodule R n`. -/
def adZeroTraceBilin : BilinForm R (traceZeroSubmodule R n) :=
  (matrixTraceBilin R n).restrict (traceZeroSubmodule R n)

@[simp] theorem adZeroTraceBilin_apply (x y : traceZeroSubmodule R n) :
    adZeroTraceBilin R n x y = (x.1 * y.1).trace := rfl

variable (R n) in
/-- The restricted trace form `adZeroTraceBilin R n` is symmetric. -/
theorem isSymm_adZeroTraceBilin : (adZeroTraceBilin R n).IsSymm :=
  (isSymm_matrixTraceBilin R n).restrict (traceZeroSubmodule R n)

/-- $\mathrm{GL}_n(R)$-invariance of `adZeroTraceBilin R n` under `traceZeroConjLinearEquiv`. -/
theorem adZeroTraceBilin_conjAct (g : GeneralLinearGroup (Fin n) R)
    (x y : traceZeroSubmodule R n) :
    adZeroTraceBilin R n (traceZeroConjLinearEquiv g x) (traceZeroConjLinearEquiv g y) =
      adZeroTraceBilin R n x y := matrixTraceBilin_conjAct g x.1 y.1

/-- An element $x \in \mathfrak{sl}_n(R)$ lies in the radical of `adZeroTraceBilin R n` if and only
if its underlying matrix is scalar. -/
theorem forall_adZeroTraceBilin_eq_zero_iff_mem_scalar (x : traceZeroSubmodule R n) :
    (∀ y : traceZeroSubmodule R n, adZeroTraceBilin R n x y = 0) ↔
      x.1 ∈ scalarMatrixSubmodule R n := by
  rw [← orthogonal_traceZeroSubmodule_eq_scalarMatrixSubmodule R n, BilinForm.mem_orthogonal_iff]
  refine ⟨fun hx Y hY ↦ ?_, fun hx y ↦ ?_⟩
  · rw [matrixTraceBilin_symm]
    exact hx ⟨Y, hY⟩
  · rw [adZeroTraceBilin_apply, Matrix.trace_mul_comm]
    exact hx y.1 y.2

/-- Contragredient $\mathrm{GL}_n(R)$-action $(g \cdot \varphi)(y) = \varphi(g^{-1} \cdot y)$ on
the linear dual $\mathrm{Hom}_R(\mathfrak{sl}_n(R), R)$. -/
def adZeroContragredientLinearEquiv (g : GeneralLinearGroup (Fin n) R) :
    Module.Dual R (traceZeroSubmodule R n) ≃ₗ[R] Module.Dual R (traceZeroSubmodule R n) where
  toFun φ := φ.comp (traceZeroConjLinearEquiv g⁻¹).toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl
  invFun φ := φ.comp (traceZeroConjLinearEquiv g).toLinearMap
  left_inv φ := by
    ext y
    simp
  right_inv φ := by
    ext y
    simp

@[simp] theorem adZeroContragredientLinearEquiv_apply (g : GeneralLinearGroup (Fin n) R)
    (φ : Module.Dual R (traceZeroSubmodule R n)) (y : traceZeroSubmodule R n) :
    adZeroContragredientLinearEquiv g φ y = φ (traceZeroConjLinearEquiv g⁻¹ y) := rfl

@[simp] theorem adZeroContragredientLinearEquiv_one :
    adZeroContragredientLinearEquiv (1 : GeneralLinearGroup (Fin n) R) =
      LinearEquiv.refl R (Module.Dual R (traceZeroSubmodule R n)) := by
  ext φ y
  simp

/-- Covariant group-action law $(gh) \cdot \varphi = g \cdot (h \cdot \varphi)$ for
`adZeroContragredientLinearEquiv`. -/
theorem adZeroContragredientLinearEquiv_mul (g h : GeneralLinearGroup (Fin n) R) :
    adZeroContragredientLinearEquiv (g * h) =
      (adZeroContragredientLinearEquiv h).trans (adZeroContragredientLinearEquiv g) := by
  ext φ y
  simp [mul_inv_rev, traceZeroConjLinearEquiv_mul]

end TraceBilinCommRing

section NondegeneracyAndSelfDuality
variable {k : Type*} [Field k] {n : ℕ}
/-- Whenever $(n : k) \neq 0$, the restricted trace form `adZeroTraceBilin k n` is
left-separating. -/
theorem separatingLeft_adZeroTraceBilin_of_ne_zero (hn : (n : k) ≠ 0) :
    (adZeroTraceBilin k n).SeparatingLeft := by
  intro x hx
  have hscal : x.1 ∈ scalarMatrixSubmodule k n :=
    (forall_adZeroTraceBilin_eq_zero_iff_mem_scalar x).mp hx
  have hinf : x.1 ∈ scalarMatrixSubmodule k n ⊓ traceZeroSubmodule k n := ⟨hscal, x.2⟩
  rw [(scalarMatrixSubmodule_inf_traceZeroSubmodule_eq_bot_iff
    (one_le_of_natCast_ne_zero hn)).mpr hn, Submodule.mem_bot] at hinf
  exact Subtype.ext hinf

/-- Whenever $(n : k) \neq 0$, the restricted trace form `adZeroTraceBilin k n` is
non-degenerate. -/
theorem nondegenerate_adZeroTraceBilin_of_ne_zero (hn : (n : k) ≠ 0) :
    (adZeroTraceBilin k n).Nondegenerate :=
  BilinForm.Nondegenerate.ofSeparatingLeft (separatingLeft_adZeroTraceBilin_of_ne_zero hn)

variable (k) in
/-- **Thorne's trace-zero non-degeneracy criterion** (`SeparatingLeft` form): for $n \ge 2$ over a
field $k$, the restricted trace bilinear form `adZeroTraceBilin k n` on $\mathfrak{sl}_n(k)$ is
left-separating if and only if $(n : k) \neq 0$. -/
theorem separatingLeft_adZeroTraceBilin_iff (hn : 2 ≤ n) :
    (adZeroTraceBilin k n).SeparatingLeft ↔ (n : k) ≠ 0 := by
  refine ⟨fun hsep hn_zero ↦ ?_, separatingLeft_adZeroTraceBilin_of_ne_zero⟩
  have hone_tr : (1 : Matrix (Fin n) (Fin n) k) ∈ traceZeroSubmodule k n := by
    rw [mem_traceZeroSubmodule_iff, Matrix.trace_one, Fintype.card_fin]
    exact hn_zero
  have hzero_sub : (⟨1, hone_tr⟩ : traceZeroSubmodule k n) = 0 := by
    refine hsep ⟨1, hone_tr⟩ fun y ↦ ?_
    rw [adZeroTraceBilin_apply, Matrix.one_mul]
    exact y.2
  exact one_matrix_ne_zero_of_one_le (le_trans (by decide : 1 ≤ 2) hn)
    (congrArg Subtype.val hzero_sub)

variable (k) in
/-- **Thorne's trace-zero non-degeneracy criterion** (`Nondegenerate` form): for $n \ge 2$ over a
field $k$, `adZeroTraceBilin k n` is non-degenerate if and only if $(n : k) \neq 0$. -/
theorem nondegenerate_adZeroTraceBilin_iff (hn : 2 ≤ n) :
    (adZeroTraceBilin k n).Nondegenerate ↔ (n : k) ≠ 0 :=
  ⟨fun hnd ↦ (separatingLeft_adZeroTraceBilin_iff k hn).mp hnd.1,
    nondegenerate_adZeroTraceBilin_of_ne_zero⟩

variable (k n) in
/-- Explicit $\mathrm{GL}_n(k)$-equivariant self-duality isomorphism
$\mathfrak{sl}_n(k) \simeq_k \mathrm{Hom}_k(\mathfrak{sl}_n(k), k)$ induced by
`adZeroTraceBilin k n` whenever $(n : k) \neq 0$. -/
noncomputable def adZeroSelfDualEquiv (hn : (n : k) ≠ 0) :
    traceZeroSubmodule k n ≃ₗ[k] Module.Dual k (traceZeroSubmodule k n) :=
  (adZeroTraceBilin k n).toDual (nondegenerate_adZeroTraceBilin_of_ne_zero hn)

@[simp] theorem adZeroSelfDualEquiv_apply (hn : (n : k) ≠ 0) (x y : traceZeroSubmodule k n) :
    adZeroSelfDualEquiv k n hn x y = (x.1 * y.1).trace := rfl

theorem adZeroTraceBilin_symm_adZeroSelfDualEquiv (hn : (n : k) ≠ 0)
    (φ : Module.Dual k (traceZeroSubmodule k n)) (y : traceZeroSubmodule k n) :
    adZeroTraceBilin k n ((adZeroSelfDualEquiv k n hn).symm φ) y = φ y :=
  BilinForm.apply_toDual_symm_apply φ y

/-- Applied contragredient $\mathrm{GL}_n(k)$-equivariance of `adZeroSelfDualEquiv`:
$\Phi(g \cdot x)(y) = \Phi(x)(g^{-1} \cdot y)$. -/
theorem adZeroSelfDualEquiv_conjAct_apply (hn : (n : k) ≠ 0) (g : GeneralLinearGroup (Fin n) k)
    (x y : traceZeroSubmodule k n) : adZeroSelfDualEquiv k n hn (traceZeroConjLinearEquiv g x) y =
      adZeroSelfDualEquiv k n hn x (traceZeroConjLinearEquiv g⁻¹ y) := by
  have hinv : traceZeroConjLinearEquiv g (traceZeroConjLinearEquiv g⁻¹ y) = y :=
    Subtype.ext (conjAct_conjAct_inv g y.1)
  calc
    adZeroTraceBilin k n (traceZeroConjLinearEquiv g x) y
      = adZeroTraceBilin k n (traceZeroConjLinearEquiv g x)
          (traceZeroConjLinearEquiv g (traceZeroConjLinearEquiv g⁻¹ y)) := by rw [hinv]
    _ = adZeroTraceBilin k n x (traceZeroConjLinearEquiv g⁻¹ y) :=
          adZeroTraceBilin_conjAct g x (traceZeroConjLinearEquiv g⁻¹ y)

/-- Operator-level contragredient $\mathrm{GL}_n(k)$-equivariance of `adZeroSelfDualEquiv`:
$\Phi(g \cdot x) = g \cdot \Phi(x)$. -/
theorem adZeroSelfDualEquiv_traceZeroConjLinearEquiv (hn : (n : k) ≠ 0)
    (g : GeneralLinearGroup (Fin n) k) (x : traceZeroSubmodule k n) :
    adZeroSelfDualEquiv k n hn (traceZeroConjLinearEquiv g x) =
      adZeroContragredientLinearEquiv g (adZeroSelfDualEquiv k n hn x) :=
  LinearMap.ext fun y ↦ adZeroSelfDualEquiv_conjAct_apply hn g x y

/-- Contragredient $\mathrm{GL}_n(k)$-equivariance of `(adZeroSelfDualEquiv k n hn).symm`. -/
theorem adZeroSelfDualEquiv_symm_contragredient (hn : (n : k) ≠ 0)
    (g : GeneralLinearGroup (Fin n) k) (φ : Module.Dual k (traceZeroSubmodule k n)) :
    (adZeroSelfDualEquiv k n hn).symm (adZeroContragredientLinearEquiv g φ) =
      traceZeroConjLinearEquiv g ((adZeroSelfDualEquiv k n hn).symm φ) := by
  apply (adZeroSelfDualEquiv k n hn).injective
  rw [LinearEquiv.apply_symm_apply, adZeroSelfDualEquiv_traceZeroConjLinearEquiv,
    LinearEquiv.apply_symm_apply]

/-- Induced $k$-linear self-duality isomorphism on `GaloisDeformation.tracelessAdjointSubmodule ρ₀`
for any representation $\rho_0 : G \to^* \mathrm{GL}_n(k)$ when $(n : k) \neq 0$. -/
noncomputable def tracelessAdjointSelfDualEquiv {G : Type*} [Monoid G] (hn : (n : k) ≠ 0)
    (ρ₀ : G →* GeneralLinearGroup (Fin n) k) :
    GaloisDeformation.tracelessAdjointSubmodule ρ₀ ≃ₗ[k]
      Module.Dual k (GaloisDeformation.tracelessAdjointSubmodule ρ₀) :=
  (tracelessAdjointLinearEquiv ρ₀).trans <|
    (adZeroSelfDualEquiv k n hn).trans (tracelessAdjointLinearEquiv ρ₀).dualMap

@[simp] theorem tracelessAdjointSelfDualEquiv_apply {G : Type*} [Monoid G] (hn : (n : k) ≠ 0)
    (ρ₀ : G →* GeneralLinearGroup (Fin n) k)
    (x y : GaloisDeformation.tracelessAdjointSubmodule ρ₀) :
    tracelessAdjointSelfDualEquiv hn ρ₀ x y = (x.1.toMatrix * y.1.toMatrix).trace := rfl

/-- $G$-equivariance of `tracelessAdjointSelfDualEquiv` for any group representation
$\rho_0 : G \to^* \mathrm{GL}_n(k)$ when $(n : k) \neq 0$. -/
theorem tracelessAdjointSelfDualEquiv_smul_apply {G : Type*} [Group G] (hn : (n : k) ≠ 0)
    (ρ₀ : G →* GeneralLinearGroup (Fin n) k) (g : G)
    (x y : GaloisDeformation.tracelessAdjointSubmodule ρ₀) :
    tracelessAdjointSelfDualEquiv hn ρ₀ (g • x) y =
      tracelessAdjointSelfDualEquiv hn ρ₀ x (g⁻¹ • y) := by
  have h1 := tracelessAdjointLinearEquiv_smul ρ₀ g x
  have h2 := tracelessAdjointLinearEquiv_smul ρ₀ g⁻¹ y
  rw [map_inv] at h2
  have key := adZeroSelfDualEquiv_conjAct_apply hn (ρ₀ g)
    (tracelessAdjointLinearEquiv ρ₀ x) (tracelessAdjointLinearEquiv ρ₀ y)
  rw [← h1, ← h2] at key
  exact key

end NondegeneracyAndSelfDuality

/-! ### 4. Chevalley Basis of $\mathfrak{sl}_2$, Witnesses & Characteristic Counterexamples -/

section ChevalleyBasis
variable (R : Type*) [CommRing R]
/-- The upper nilpotent Chevalley generator $e = E_{0,1} \in \mathfrak{sl}_2(R)$. -/
def chevalleyE : traceZeroSubmodule R 2 :=
  ⟨Matrix.single 0 1 1, single_mem_traceZeroSubmodule_of_ne (by decide) 1⟩

/-- The lower nilpotent Chevalley generator $f = E_{1,0} \in \mathfrak{sl}_2(R)$. -/
def chevalleyF : traceZeroSubmodule R 2 :=
  ⟨Matrix.single 1 0 1, single_mem_traceZeroSubmodule_of_ne (by decide) 1⟩

/-- The semisimple Cartan generator $h = E_{0,0} - E_{1,1} \in \mathfrak{sl}_2(R)$. -/
def chevalleyH : traceZeroSubmodule R 2 :=
  ⟨Matrix.single 0 0 1 - Matrix.single 1 1 1, single_sub_single_mem_traceZeroSubmodule 0 1 1⟩

@[simp] theorem coe_chevalleyE :
    (chevalleyE R : Matrix (Fin 2) (Fin 2) R) = Matrix.single 0 1 1 := rfl

@[simp] theorem coe_chevalleyF :
    (chevalleyF R : Matrix (Fin 2) (Fin 2) R) = Matrix.single 1 0 1 := rfl

@[simp] theorem coe_chevalleyH :
    (chevalleyH R : Matrix (Fin 2) (Fin 2) R) = Matrix.single 0 0 1 - Matrix.single 1 1 1 := rfl

private theorem ext_traceZero_fin_two {x y : traceZeroSubmodule R 2}
    (h00 : x.1 0 0 = y.1 0 0) (h01 : x.1 0 1 = y.1 0 1)
    (h10 : x.1 1 0 = y.1 1 0) (h11 : x.1 1 1 = y.1 1 1) : x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Chevalley commutator relation $[e, f] = h$ in $\mathfrak{sl}_2(R)$. -/
theorem traceZeroCommutator_chevalleyE_chevalleyF :
    traceZeroCommutator (chevalleyE R) (chevalleyF R) = chevalleyH R := by
  refine ext_traceZero_fin_two R ?_ ?_ ?_ ?_
  · simp [chevalleyE, chevalleyF, chevalleyH]
  · simp [chevalleyE, chevalleyF, chevalleyH]
  · simp [chevalleyE, chevalleyF, chevalleyH]
  · simp [chevalleyE, chevalleyF, chevalleyH]

/-- Chevalley commutator relation $[h, e] = 2e$ in $\mathfrak{sl}_2(R)$. -/
theorem traceZeroCommutator_chevalleyH_chevalleyE :
    traceZeroCommutator (chevalleyH R) (chevalleyE R) = (2 : R) • chevalleyE R := by
  refine ext_traceZero_fin_two R ?_ ?_ ?_ ?_
  · simp [chevalleyH, chevalleyE, Matrix.mul_apply]
  · simp only [coe_traceZeroCommutator, coe_chevalleyH, coe_chevalleyE, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.single, Matrix.of_apply,
      Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul]
    norm_num
  · simp [chevalleyH, chevalleyE, Matrix.mul_apply]
  · simp [chevalleyH, chevalleyE, Matrix.mul_apply]

/-- Chevalley commutator relation $[h, f] = -2f$ in $\mathfrak{sl}_2(R)$. -/
theorem traceZeroCommutator_chevalleyH_chevalleyF :
    traceZeroCommutator (chevalleyH R) (chevalleyF R) = -((2 : R) • chevalleyF R) := by
  refine ext_traceZero_fin_two R ?_ ?_ ?_ ?_
  · simp [chevalleyH, chevalleyF, Matrix.mul_apply]
  · simp [chevalleyH, chevalleyF, Matrix.mul_apply]
  · simp only [coe_traceZeroCommutator, coe_chevalleyH, coe_chevalleyF, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.single, Matrix.of_apply,
      Submodule.coe_neg, Submodule.coe_smul_of_tower, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    norm_num
  · simp [chevalleyH, chevalleyF, Matrix.mul_apply]

/-- Coordinate equivalence $\mathfrak{sl}_2(R) \simeq_R R^3$ in the Chevalley basis $(e, f, h)$,
sending $X \mapsto (X_{0,1}, X_{1,0}, X_{0,0})$. -/
def chevalleyCoordEquiv : traceZeroSubmodule R 2 ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.1 0 1, x.1 1 0, x.1 0 0]
  map_add' x y := by
    ext k
    fin_cases k
    · rfl
    · rfl
    · rfl
  map_smul' c x := by
    ext k
    fin_cases k
    · rfl
    · rfl
    · rfl
  invFun v := v 0 • chevalleyE R + v 1 • chevalleyF R + v 2 • chevalleyH R
  left_inv x := by
    have htr : x.1 0 0 + x.1 1 1 = 0 := by
      rw [← Matrix.trace_fin_two]
      exact x.2
    have h11 : x.1 1 1 = -x.1 0 0 := eq_neg_of_add_eq_zero_right htr
    refine ext_traceZero_fin_two R ?_ ?_ ?_ ?_
    · simp [chevalleyE, chevalleyF, chevalleyH]
    · simp [chevalleyE, chevalleyF, chevalleyH]
    · simp [chevalleyE, chevalleyF, chevalleyH]
    · simp [chevalleyE, chevalleyF, chevalleyH, h11]
  right_inv v := by
    ext k
    fin_cases k
    · simp [chevalleyE, chevalleyF, chevalleyH]
    · simp [chevalleyE, chevalleyF, chevalleyH]
    · simp [chevalleyE, chevalleyF, chevalleyH]

/-- The explicit $R$-module Chevalley basis $(e, f, h)$ of $\mathfrak{sl}_2(R)$ over any
commutative ring $R$. -/
noncomputable def chevalleyBasis : Module.Basis (Fin 3) R (traceZeroSubmodule R 2) :=
  Module.Basis.ofEquivFun (chevalleyCoordEquiv R)

@[simp] theorem chevalleyBasis_zero : chevalleyBasis R 0 = chevalleyE R := by
  simp [chevalleyBasis, Module.Basis.coe_ofEquivFun, chevalleyCoordEquiv]

@[simp] theorem chevalleyBasis_one : chevalleyBasis R 1 = chevalleyF R := by
  simp [chevalleyBasis, Module.Basis.coe_ofEquivFun, chevalleyCoordEquiv]

@[simp] theorem chevalleyBasis_two : chevalleyBasis R 2 = chevalleyH R := by
  simp [chevalleyBasis, Module.Basis.coe_ofEquivFun, chevalleyCoordEquiv]

private theorem adZeroTraceBilin_chevalleyE_self :
    adZeroTraceBilin R 2 (chevalleyE R) (chevalleyE R) = 0 := by
  simp [adZeroTraceBilin_apply, chevalleyE]

private theorem adZeroTraceBilin_chevalleyF_self :
    adZeroTraceBilin R 2 (chevalleyF R) (chevalleyF R) = 0 := by
  simp [adZeroTraceBilin_apply, chevalleyF]

private theorem adZeroTraceBilin_chevalleyE_chevalleyF :
    adZeroTraceBilin R 2 (chevalleyE R) (chevalleyF R) = 1 := by
  simp [adZeroTraceBilin_apply, chevalleyE, chevalleyF]

private theorem adZeroTraceBilin_chevalleyF_chevalleyE :
    adZeroTraceBilin R 2 (chevalleyF R) (chevalleyE R) = 1 := by
  simp [adZeroTraceBilin_apply, chevalleyE, chevalleyF]

private theorem adZeroTraceBilin_chevalleyE_chevalleyH :
    adZeroTraceBilin R 2 (chevalleyE R) (chevalleyH R) = 0 := by
  simp [adZeroTraceBilin_apply, chevalleyE, chevalleyH, Matrix.trace_fin_two, Matrix.mul_apply]

private theorem adZeroTraceBilin_chevalleyH_chevalleyE :
    adZeroTraceBilin R 2 (chevalleyH R) (chevalleyE R) = 0 := by
  simp [adZeroTraceBilin_apply, chevalleyE, chevalleyH, Matrix.trace_fin_two, Matrix.mul_apply]

private theorem adZeroTraceBilin_chevalleyF_chevalleyH :
    adZeroTraceBilin R 2 (chevalleyF R) (chevalleyH R) = 0 := by
  simp [adZeroTraceBilin_apply, chevalleyF, chevalleyH, Matrix.trace_fin_two, Matrix.mul_apply]

private theorem adZeroTraceBilin_chevalleyH_chevalleyF :
    adZeroTraceBilin R 2 (chevalleyH R) (chevalleyF R) = 0 := by
  simp [adZeroTraceBilin_apply, chevalleyF, chevalleyH, Matrix.trace_fin_two, Matrix.mul_apply]

private theorem adZeroTraceBilin_chevalleyH_self :
    adZeroTraceBilin R 2 (chevalleyH R) (chevalleyH R) = 2 := by
  simp only [adZeroTraceBilin_apply, coe_chevalleyH, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
  norm_num

/-- Over any commutative ring $R$, the Gram determinant of `adZeroTraceBilin R 2` in the Chevalley
basis $(e, f, h)$ equals $-2$. -/
theorem det_toMatrix_chevalleyBasis_adZeroTraceBilin :
    (BilinForm.toMatrix (chevalleyBasis R) (adZeroTraceBilin R 2)).det = -2 := by
  rw [Matrix.det_fin_three]
  simp only [BilinForm.toMatrix_apply, Fin.isValue, chevalleyBasis_zero, chevalleyBasis_one,
    chevalleyBasis_two, adZeroTraceBilin_chevalleyE_self, adZeroTraceBilin_chevalleyF_self,
    adZeroTraceBilin_chevalleyE_chevalleyF, adZeroTraceBilin_chevalleyF_chevalleyE,
    adZeroTraceBilin_chevalleyE_chevalleyH, adZeroTraceBilin_chevalleyH_chevalleyE,
    adZeroTraceBilin_chevalleyF_chevalleyH, adZeroTraceBilin_chevalleyH_chevalleyF,
    adZeroTraceBilin_chevalleyH_self]
  ring

end ChevalleyBasis

section ConcreteWitnesses
private theorem instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
attribute [local instance] instFactPrimeFive
/-- Concrete dimension witness $\dim_{\mathbb{Q}} \mathfrak{sl}_2(\mathbb{Q}) = 3$. -/
theorem finrank_traceZeroSubmodule_rat_two : Module.finrank ℚ (traceZeroSubmodule ℚ 2) = 3 := by
  rw [finrank_traceZeroSubmodule ℚ (by decide : 1 ≤ 2)]
  rfl

/-- Concrete dimension witness $\dim_{\mathbb{Q}} \mathfrak{sl}_3(\mathbb{Q}) = 8$. -/
theorem finrank_traceZeroSubmodule_rat_three : Module.finrank ℚ (traceZeroSubmodule ℚ 3) = 8 := by
  rw [finrank_traceZeroSubmodule ℚ (by decide : 1 ≤ 3)]
  rfl

/-- Unconditional non-degeneracy witness for `adZeroTraceBilin ℚ 2` and direct sum complement
$M_2(\mathbb{Q}) = \mathbb{Q} \cdot I_2 \oplus \mathfrak{sl}_2(\mathbb{Q})$. -/
theorem nondegenerate_adZeroTraceBilin_rat_two : (adZeroTraceBilin ℚ 2).Nondegenerate ∧
      IsCompl (scalarMatrixSubmodule ℚ 2) (traceZeroSubmodule ℚ 2) ∧
      (BilinForm.toMatrix (chevalleyBasis ℚ) (adZeroTraceBilin ℚ 2)).det ≠ 0 := by
  have h2 : ((2 : ℕ) : ℚ) ≠ 0 := by norm_num
  refine ⟨nondegenerate_adZeroTraceBilin_of_ne_zero h2,
    isCompl_scalarMatrixSubmodule_traceZeroSubmodule h2, ?_⟩
  rw [det_toMatrix_chevalleyBasis_adZeroTraceBilin]
  norm_num

/-- Unconditional non-degeneracy and projection witness for $\mathfrak{sl}_3(\mathbb{Q})$. -/
theorem nondegenerate_adZeroTraceBilin_rat_three : (adZeroTraceBilin ℚ 3).Nondegenerate ∧
      IsCompl (scalarMatrixSubmodule ℚ 3) (traceZeroSubmodule ℚ 3) ∧
      traceZeroProj ℚ 3 (Matrix.single 0 0 3) = Matrix.single 0 0 3 - 1 := by
  have h3 : ((3 : ℕ) : ℚ) ≠ 0 := by norm_num
  refine ⟨nondegenerate_adZeroTraceBilin_of_ne_zero h3,
    isCompl_scalarMatrixSubmodule_traceZeroSubmodule h3, ?_⟩
  rw [traceZeroProj_apply, Matrix.trace_single_eq_same, smul_smul]
  norm_num

/-- Over $\mathbb{Z}/3\mathbb{Z}$ for $n = 2$ ($3 \nmid 2$), `adZeroTraceBilin` is non-degenerate,
the scalar-traceless splitting holds, and the Chevalley Gram determinant equals $1 \neq 0$. -/
theorem nondegenerate_adZeroTraceBilin_zmod_three_two :
    (adZeroTraceBilin (ZMod 3) 2).Nondegenerate ∧
      IsCompl (scalarMatrixSubmodule (ZMod 3) 2) (traceZeroSubmodule (ZMod 3) 2) ∧
      Module.finrank (ZMod 3) (traceZeroSubmodule (ZMod 3) 2) = 3 ∧
      (BilinForm.toMatrix (chevalleyBasis (ZMod 3)) (adZeroTraceBilin (ZMod 3) 2)).det = 1 := by
  have h2 : ((2 : ℕ) : ZMod 3) ≠ 0 := by decide
  refine ⟨nondegenerate_adZeroTraceBilin_of_ne_zero h2,
    isCompl_scalarMatrixSubmodule_traceZeroSubmodule h2,
    finrank_traceZeroSubmodule (ZMod 3) (by decide : 1 ≤ 2), ?_⟩
  rw [det_toMatrix_chevalleyBasis_adZeroTraceBilin]
  decide

/-- Over $\mathbb{Z}/5\mathbb{Z}$ for $n = 2$ ($5 \nmid 2$), `adZeroTraceBilin` is non-degenerate
with $\dim_{\mathbb{F}_5} \mathfrak{sl}_2(\mathbb{F}_5) = 3$ and Gram determinant $3 \neq 0$. -/
theorem nondegenerate_adZeroTraceBilin_zmod_five_two :
    (adZeroTraceBilin (ZMod 5) 2).Nondegenerate ∧
      IsCompl (scalarMatrixSubmodule (ZMod 5) 2) (traceZeroSubmodule (ZMod 5) 2) ∧
      Module.finrank (ZMod 5) (traceZeroSubmodule (ZMod 5) 2) = 3 ∧
      (BilinForm.toMatrix (chevalleyBasis (ZMod 5)) (adZeroTraceBilin (ZMod 5) 2)).det = 3 := by
  have h2 : ((2 : ℕ) : ZMod 5) ≠ 0 := by decide
  refine ⟨nondegenerate_adZeroTraceBilin_of_ne_zero h2,
    isCompl_scalarMatrixSubmodule_traceZeroSubmodule h2,
    finrank_traceZeroSubmodule (ZMod 5) (by decide : 1 ≤ 2), ?_⟩
  rw [det_toMatrix_chevalleyBasis_adZeroTraceBilin]
  decide

/-- Over $\mathbb{Z}/5\mathbb{Z}$ for $n = 3$ ($5 \nmid 3$), `adZeroTraceBilin` is non-degenerate,
the scalar-traceless splitting holds, and $\mathfrak{sl}_3(\mathbb{F}_5)$ has dimension $8$. -/
theorem nondegenerate_adZeroTraceBilin_zmod_five_three :
    (adZeroTraceBilin (ZMod 5) 3).Nondegenerate ∧
      IsCompl (scalarMatrixSubmodule (ZMod 5) 3) (traceZeroSubmodule (ZMod 5) 3) ∧
      Module.finrank (ZMod 5) (traceZeroSubmodule (ZMod 5) 3) = 8 := by
  have h3 : ((3 : ℕ) : ZMod 5) ≠ 0 := by decide
  exact ⟨nondegenerate_adZeroTraceBilin_of_ne_zero h3,
    isCompl_scalarMatrixSubmodule_traceZeroSubmodule h3,
    finrank_traceZeroSubmodule (ZMod 5) (by decide : 1 ≤ 3)⟩

end ConcreteWitnesses

section CharacteristicCounterexamples

/-- Whenever $(n : R) = 0$ in a commutative ring $R$, the identity matrix $I_n$ lies inside
`traceZeroSubmodule R n`. -/
theorem one_mem_traceZeroSubmodule_of_natCast_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (hn_zero : (n : R) = 0) : (1 : Matrix (Fin n) (Fin n) R) ∈ traceZeroSubmodule R n := by
  rw [mem_traceZeroSubmodule_iff, Matrix.trace_one, Fintype.card_fin]
  exact hn_zero

/-- Whenever $(n : R) = 0$, the trace-zero element $I_n \in \mathfrak{sl}_n(R)$ pairs to zero with
every $y \in \mathfrak{sl}_n(R)$ under `adZeroTraceBilin R n`. -/
theorem adZeroTraceBilin_one_left_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (hn_zero : (n : R) = 0) (y : traceZeroSubmodule R n) :
    adZeroTraceBilin R n ⟨1, one_mem_traceZeroSubmodule_of_natCast_eq_zero hn_zero⟩ y = 0 := by
  rw [adZeroTraceBilin_apply, Matrix.one_mul]
  exact y.2

/-- Over any nontrivial commutative ring $R$ with $n \ge 2$ and $(n : R) = 0$, the identity matrix
$I_n$ furnishes a nonzero element in the radical of `adZeroTraceBilin R n`. -/
theorem exists_ne_zero_mem_radical_adZeroTraceBilin_of_natCast_eq_zero
    {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) (hn_zero : (n : R) = 0) :
    ∃ x : traceZeroSubmodule R n,
      x ≠ 0 ∧ ∀ y : traceZeroSubmodule R n, adZeroTraceBilin R n x y = 0 := by
  refine ⟨⟨1, one_mem_traceZeroSubmodule_of_natCast_eq_zero hn_zero⟩, ?_,
    adZeroTraceBilin_one_left_eq_zero hn_zero⟩
  intro hzero
  exact one_matrix_ne_zero_of_one_le (le_trans (by decide : 1 ≤ 2) hn) (congrArg Subtype.val hzero)

/-- General characteristic-$p \mid n$ sharpness: over any nontrivial commutative ring $R$ with
$n \ge 2$ and $(n : R) = 0$, `adZeroTraceBilin R n` is not left-separating. -/
theorem not_separatingLeft_adZeroTraceBilin_of_natCast_eq_zero
    {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) (hn_zero : (n : R) = 0) :
    ¬ (adZeroTraceBilin R n).SeparatingLeft := by
  obtain ⟨x, hx_ne, hx_rad⟩ :=
    exists_ne_zero_mem_radical_adZeroTraceBilin_of_natCast_eq_zero hn hn_zero
  exact fun hsep ↦ hx_ne (hsep x hx_rad)

/-- General characteristic-$p \mid n$ sharpness: over any nontrivial commutative ring $R$ with
$n \ge 2$ and $(n : R) = 0$, `adZeroTraceBilin R n` is degenerate. -/
theorem not_nondegenerate_adZeroTraceBilin_of_natCast_eq_zero
    {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) (hn_zero : (n : R) = 0) :
    ¬ (adZeroTraceBilin R n).Nondegenerate :=
  fun hnd ↦ not_separatingLeft_adZeroTraceBilin_of_natCast_eq_zero hn hn_zero hnd.1

/-- General characteristic-$p \mid n$ failure of scalar-traceless splitting: over a field $k$ with
$n \ge 2$ and $(n : k) = 0$, `scalarMatrixSubmodule k n` and `traceZeroSubmodule k n` are not
complementary. -/
theorem not_isCompl_scalarMatrixSubmodule_traceZeroSubmodule_of_natCast_eq_zero
    {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (hn_zero : (n : k) = 0) :
    ¬ IsCompl (scalarMatrixSubmodule k n) (traceZeroSubmodule k n) := by
  rw [isCompl_scalarMatrixSubmodule_traceZeroSubmodule_iff (le_trans (by decide : 1 ≤ 2) hn)]
  exact not_not.mpr hn_zero

/-- Explicit characteristic-$2$ sharpness counterexample: in $\mathfrak{sl}_2(\mathbb{F}_2)$, the
restricted trace form `adZeroTraceBilin (ZMod 2) 2` is not left-separating because $I_2 \neq 0$
lies in $\mathfrak{sl}_2(\mathbb{F}_2)$ and pairs to zero with all of
$\mathfrak{sl}_2(\mathbb{F}_2)$. -/
theorem not_separatingLeft_adZeroTraceBilin_zmod_two :
    ¬ (adZeroTraceBilin (ZMod 2) 2).SeparatingLeft :=
  not_separatingLeft_adZeroTraceBilin_of_natCast_eq_zero (by decide : 2 ≤ 2) (by decide)

/-- Explicit characteristic-$2$ failure of non-degeneracy of `adZeroTraceBilin (ZMod 2) 2`. -/
theorem not_nondegenerate_adZeroTraceBilin_zmod_two :
    ¬ (adZeroTraceBilin (ZMod 2) 2).Nondegenerate :=
  not_nondegenerate_adZeroTraceBilin_of_natCast_eq_zero (by decide : 2 ≤ 2) (by decide)

/-- Explicit characteristic-$2$ failure of `IsCompl` between scalar and trace-zero $2 \times 2$
matrices over $\mathbb{F}_2$. -/
theorem not_isCompl_scalarMatrixSubmodule_traceZeroSubmodule_zmod_two :
    ¬ IsCompl (scalarMatrixSubmodule (ZMod 2) 2) (traceZeroSubmodule (ZMod 2) 2) :=
  not_isCompl_scalarMatrixSubmodule_traceZeroSubmodule_of_natCast_eq_zero
    (by decide : 2 ≤ 2) (by decide)

/-- Explicit characteristic-$3$ sharpness counterexample for $n = 3$: in
$\mathfrak{sl}_3(\mathbb{F}_3)$, `adZeroTraceBilin (ZMod 3) 3` is not left-separating. -/
theorem not_separatingLeft_adZeroTraceBilin_zmod_three :
    ¬ (adZeroTraceBilin (ZMod 3) 3).SeparatingLeft :=
  not_separatingLeft_adZeroTraceBilin_of_natCast_eq_zero (by decide : 2 ≤ 3) (by decide)

end CharacteristicCounterexamples

end NumberTheory.ModularityLifting.TraceZeroPairing

end
