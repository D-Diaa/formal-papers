module

public import PaperLib.Geometry.Building.UnitaryTree
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.RingTheory.WeilRestriction.Basic

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Pinned Outer Automorphism and Quasi-Split Unitary Groups

This module develops the pinned outer automorphism and dual $L$-group for the quasi-split unitary
group $U_{E/F}(n)$ under standard Lean axioms:

1. **Longest Weyl element and pinned antidiagonal matrix**: constructs `longestWeylMatrix`
   ($w_n$) and the sign-alternating matrix `pinnedAntidiagMatrix`
   ($\Phi_n = \mathrm{diag}(1, -1, \dots, (-1)^{n-1}) w_n$), together with its `GL (Fin n) R` lift
   `pinnedAntidiagGL` (reusing `TauCeti.permutationGL` for `longestWeylGL`), transpose/square
   formulas $\Phi_n^{\mathsf{T}} = (-1)^{n-1}\Phi_n = \Phi_n^{-1}$, and $\sigma$-Hermitian
   scalings `scaledHermitianMatrix`.
2. **Pinned outer automorphism $\theta$ on $\mathrm{GL}_n(E)$ and
   $\mathrm{Res}_{E/F}\mathrm{GL}_n$**:
   defines `pinnedTheta σ n g = Φ_n (σ(g)ᵀ)⁻¹ Φ_n⁻¹` using `BruhatTits.sigmaTransposeGL` (together
   with `antidiagTheta` and `galoisPinnedThetaAction`), proves involutivity
   `pinnedTheta_involutive`, determinant identity $\det(\theta(g)) = \sigma(\det g)^{-1}$,
   outer automorphism non-innerness `pinnedTheta_isOuter`, and the universe-polymorphic
   Weil-restriction coordinate bridge `weilResGLAlgebra` / `weilResGLPointsEquiv` via
   `TauCeti.Algebra.WeilRestriction`.
3. **Preservation of the standard pinning $(B_n, T_n, \{X_\alpha\})$**: specializes
   `TauCeti.upperTriangularGroup` (`upperBorelSubgroup`), `TauCeti.diagonalTorus`
   (`diagTorusSubgroup`), and `TauCeti.transvectionUnit` (`simpleRootUnipotent`), proving
   $\theta$-stability of $B_n$ and $T_n$, diagonal formula via `TauCeti.diagGL`, and the exact
   pinning permutation $\theta(X_{\alpha_i}(t)) = X_{\alpha_{n-2-i}}(\sigma(t))$.
4. **Fixed-point quasi-split unitary group and dual $L$-action**: identifies the fixed-point
   subgroup of `pinnedTheta` with `BruhatTits.unitaryGroup σ (pinnedAntidiagMatrix E n)`
   (`quasiSplitUnitaryGroup`), constructs the dual group action `unitaryDualGaloisAction` on
   $\mathrm{GL}_n(\mathbb{C})$ and semidirect $L$-group `UnitaryLGroup`, and proves pinning
   preservation on the dual side.

## Main declarations

* `UnitaryEndoscopy.longestWeylMatrix`, `UnitaryEndoscopy.longestWeylGL`,
  `UnitaryEndoscopy.pinnedAntidiagMatrix`, `UnitaryEndoscopy.pinnedAntidiagGL`,
  `UnitaryEndoscopy.scaledHermitianMatrix`.
* `UnitaryEndoscopy.pinnedTheta`, `UnitaryEndoscopy.antidiagTheta`,
  `UnitaryEndoscopy.pinnedThetaMulEquiv`, `UnitaryEndoscopy.pinnedTheta_involutive`,
  `UnitaryEndoscopy.det_pinnedTheta`, `UnitaryEndoscopy.pinnedTheta_isOuter`,
  `UnitaryEndoscopy.galoisPinnedThetaAction`, `UnitaryEndoscopy.weilResGLAlgebra`,
  `UnitaryEndoscopy.weilResGLPointsEquiv`.
* `UnitaryEndoscopy.upperBorelSubgroup`, `UnitaryEndoscopy.diagTorusSubgroup`,
  `UnitaryEndoscopy.simpleRootUnipotent`, `UnitaryEndoscopy.pinnedTheta_mem_upperBorelSubgroup_iff`,
  `UnitaryEndoscopy.pinnedTheta_mem_diagTorusSubgroup_iff`, `UnitaryEndoscopy.pinnedTheta_diagGL`,
  `UnitaryEndoscopy.pinnedTheta_simpleRootUnipotent`.
* `UnitaryEndoscopy.quasiSplitUnitaryGroup`,
  `UnitaryEndoscopy.mem_quasiSplitUnitaryGroup_iff_pinnedTheta_eq`,
  `UnitaryEndoscopy.unitaryDualGaloisAction`, `UnitaryEndoscopy.UnitaryLGroup`.
-/

public section

open Matrix
open scoped BigOperators

namespace UnitaryEndoscopy

/-! ### 1. Longest Weyl Element and Pinned Antidiagonal Matrix -/

section PinnedMatrix

private lemma neg_one_pow_sub {R : Type*} [Ring R] {m k : ℕ} (hk : k ≤ m) :
    (-1 : R) ^ (m - k) = (-1 : R) ^ m * (-1 : R) ^ k := by
  have hm : m = (m - k) + k := (Nat.sub_add_cancel hk).symm
  conv_rhs =>
    rw [hm, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_add_rev {R : Type*} [Ring R] {n : ℕ} (i : Fin n) :
    (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (Fin.rev i : ℕ) = (-1 : R) ^ (n - 1) := by
  rw [Fin.val_rev, show n - ((i : ℕ) + 1) = (n - 1) - (i : ℕ) from by omega,
    neg_one_pow_sub (by omega : (i : ℕ) ≤ n - 1)]
  have hcomm : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (n - 1) =
      (-1 : R) ^ (n - 1) * (-1 : R) ^ (i : ℕ) := by
    rw [← pow_add, ← pow_add, add_comm]
  rw [← mul_assoc, hcomm, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_two_mul_add_one {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ (2 * k + 1) = -1 := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The longest Weyl permutation matrix $w_n \in M_n(R)$ with $(w_n)_{i, j} = 1$ if
$j = n - 1 - i$ and $0$ otherwise. -/
@[expose] def longestWeylMatrix : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0

/-- Defining formula for `longestWeylMatrix`. -/
theorem longestWeylMatrix_def :
    longestWeylMatrix R n = Matrix.of fun i j ↦ if j = Fin.rev i then (1 : R) else 0 := rfl

/-- Entrywise evaluation of `longestWeylMatrix`. -/
@[simp, grind =]
theorem longestWeylMatrix_apply (i j : Fin n) :
    longestWeylMatrix R n i j = if j = Fin.rev i then 1 else 0 := rfl

/-- Symmetry of `longestWeylMatrix`: $w_n^{\mathsf{T}} = w_n$. -/
@[simp, grind =]
theorem longestWeylMatrix_transpose :
    (longestWeylMatrix R n)ᵀ = longestWeylMatrix R n := by
  ext i j
  simp only [Matrix.transpose_apply, longestWeylMatrix_apply]
  have hiff : i = Fin.rev j ↔ j = Fin.rev i := by rw [eq_comm, Fin.rev_eq_iff]
  simp only [hiff]

/-- Involution property of `longestWeylMatrix`: $w_n^2 = I_n$. -/
@[simp, grind =]
theorem longestWeylMatrix_mul_self :
    longestWeylMatrix R n * longestWeylMatrix R n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · by_cases hik : k = i
    · subst hik; simp
    · simp [hik, Matrix.one_apply_ne (Ne.symm hik)]
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact absurd (Finset.mem_univ (Fin.rev i)) hmem

/-- The longest Weyl matrix $w_n$ as an element of $\mathrm{GL}_n(R)$ via `TauCeti.permutationGL`.
-/
abbrev longestWeylGL : GL (Fin n) R :=
  TauCeti.permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin n))

@[grind =]
theorem coe_longestWeylGL :
    (longestWeylGL R n : Matrix (Fin n) (Fin n) R) = longestWeylMatrix R n := by
  ext i j
  have h := TauCeti.coe_mul_permutationGL_apply (k := R) 1 Fin.revPerm i j
  rw [one_mul, Units.val_one, Matrix.one_apply] at h
  rw [longestWeylGL, h, longestWeylMatrix_apply]
  simp only [Fin.revPerm]
  by_cases hji : j = Fin.rev i
  · subst hji
    simp
  · have hij : i ≠ Fin.rev j := fun e ↦ hji (Fin.rev_eq_iff.mp e.symm)
    simp [hji, hij]

@[grind =]
theorem coe_longestWeylGL_inv :
    (((longestWeylGL R n)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      longestWeylMatrix R n := by
  have hinv : (longestWeylGL R n)⁻¹ = longestWeylGL R n := by
    rw [longestWeylGL, ← map_inv]
    exact congrArg (TauCeti.permutationGL (k := R))
      (by ext x; rfl : (Fin.revPerm (n := n))⁻¹ = Fin.revPerm)
  rw [hinv, coe_longestWeylGL]

/-- The pinned antidiagonal sign-alternating matrix
$\Phi_n = \mathrm{diag}(1, -1, \dots, (-1)^{n-1}) w_n \in M_n(R)$. -/
@[expose] def pinnedAntidiagMatrix : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j = Fin.rev i then (-1 : R) ^ (i : ℕ) else 0

/-- Defining formula for `pinnedAntidiagMatrix`. -/
theorem pinnedAntidiagMatrix_def :
    pinnedAntidiagMatrix R n =
      Matrix.of fun i j ↦ if j = Fin.rev i then (-1 : R) ^ (i : ℕ) else 0 := rfl

/-- Entrywise evaluation of `pinnedAntidiagMatrix`. -/
@[simp, grind =]
theorem pinnedAntidiagMatrix_apply (i j : Fin n) :
    pinnedAntidiagMatrix R n i j = if j = Fin.rev i then (-1 : R) ^ (i : ℕ) else 0 := rfl

/-- Transpose identity $\Phi_n^{\mathsf{T}} = (-1)^{n-1} \Phi_n$. -/
@[simp, grind =]
theorem pinnedAntidiagMatrix_transpose :
    (pinnedAntidiagMatrix R n)ᵀ = (-1 : R) ^ (n - 1) • pinnedAntidiagMatrix R n := by
  ext i j
  simp only [Matrix.transpose_apply, pinnedAntidiagMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : j = Fin.rev i
  · subst hij
    simp only [Fin.rev_rev, ↓reduceIte, Fin.val_rev]
    rw [show n - ((i : ℕ) + 1) = (n - 1) - (i : ℕ) from by omega,
      neg_one_pow_sub (by omega : (i : ℕ) ≤ n - 1)]
  · have hji : i ≠ Fin.rev j := fun h ↦ hij (Fin.rev_eq_iff.mp h.symm)
    simp [hij, hji]

/-- Functoriality of `pinnedAntidiagMatrix` under ring homomorphisms. -/
@[simp, grind =]
theorem pinnedAntidiagMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (pinnedAntidiagMatrix R n).map φ = pinnedAntidiagMatrix S n := by
  ext i j
  simp only [Matrix.map_apply, pinnedAntidiagMatrix_apply]
  split_ifs <;> simp

/-- Square identity $\Phi_n^2 = (-1)^{n-1} I_n$. -/
@[simp, grind =]
theorem pinnedAntidiagMatrix_mul_self :
    pinnedAntidiagMatrix R n * pinnedAntidiagMatrix R n = (-1 : R) ^ (n - 1) • 1 := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · by_cases hik : k = i
    · subst hik
      simp only [pinnedAntidiagMatrix_apply, ↓reduceIte, Fin.rev_rev, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact neg_one_pow_add_rev (R := R) _
    · simp [pinnedAntidiagMatrix_apply, hik, Matrix.one_apply_ne (Ne.symm hik)]
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact absurd (Finset.mem_univ (Fin.rev i)) hmem

/-- The pinned antidiagonal matrix $\Phi_n$ as an invertible element in $\mathrm{GL}_n(R)$, with
inverse $(-1)^{n-1}\Phi_n$. -/
@[expose] def pinnedAntidiagGL : GL (Fin n) R where
  val := pinnedAntidiagMatrix R n
  inv := (-1 : R) ^ (n - 1) • pinnedAntidiagMatrix R n
  val_inv := by
    rw [Matrix.mul_smul, pinnedAntidiagMatrix_mul_self, smul_smul, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_smul]
  inv_val := by
    rw [Matrix.smul_mul, pinnedAntidiagMatrix_mul_self, smul_smul, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_smul]

@[simp, grind =]
theorem coe_pinnedAntidiagGL :
    (pinnedAntidiagGL R n : Matrix (Fin n) (Fin n) R) = pinnedAntidiagMatrix R n := rfl

@[simp, grind =]
theorem coe_pinnedAntidiagGL_inv :
    (((pinnedAntidiagGL R n)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (-1 : R) ^ (n - 1) • pinnedAntidiagMatrix R n := rfl

/-- Scaled Hermitian matrix $J_n(\tau) = \tau^{n-1} \Phi_n \in M_n(E)$, which is strictly
$\sigma$-Hermitian whenever $\sigma(\tau) = -\tau$. -/
@[expose] def scaledHermitianMatrix (τ : R) : Matrix (Fin n) (Fin n) R :=
  τ ^ (n - 1) • pinnedAntidiagMatrix R n

theorem scaledHermitianMatrix_def (τ : R) :
    scaledHermitianMatrix R n τ = τ ^ (n - 1) • pinnedAntidiagMatrix R n := rfl

@[simp, grind =]
theorem scaledHermitianMatrix_apply (τ : R) (i j : Fin n) :
    scaledHermitianMatrix R n τ i j =
      if j = Fin.rev i then τ ^ (n - 1) * (-1 : R) ^ (i : ℕ) else 0 := by
  simp only [scaledHermitianMatrix_def, Matrix.smul_apply, pinnedAntidiagMatrix_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Whenever $\sigma(\tau) = -\tau$, the scaled matrix $\tau^{n-1}\Phi_n$ is $\sigma$-Hermitian:
$(\sigma(J_n(\tau)))^{\mathsf{T}} = J_n(\tau)$. -/
theorem isHermitian_scaledHermitianMatrix {σ : R →+* R} {τ : R} (hτ : σ τ = -τ) :
    ((scaledHermitianMatrix R n τ).map σ)ᵀ = scaledHermitianMatrix R n τ := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.map_apply, scaledHermitianMatrix_apply]
  by_cases hij : j = Fin.rev i
  · subst hij
    rw [ite_eq_left (Fin.rev_rev i).symm, ite_eq_left rfl,
      map_mul, map_pow, map_pow, map_neg, map_one, hτ, Fin.val_rev,
      show n - ((i : ℕ) + 1) = (n - 1) - (i : ℕ) from by omega,
      neg_one_pow_sub (by omega : (i : ℕ) ≤ n - 1), neg_eq_neg_one_mul, mul_pow]
    calc ((-1 : R) ^ (n - 1) * τ ^ (n - 1)) * ((-1 : R) ^ (n - 1) * (-1 : R) ^ (i : ℕ))
        = ((-1 : R) ^ (n - 1) * (-1 : R) ^ (n - 1)) * (τ ^ (n - 1) * (-1 : R) ^ (i : ℕ)) := by
          ring
      _ = τ ^ (n - 1) * (-1 : R) ^ (i : ℕ) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · have hji : i ≠ Fin.rev j := fun h ↦ hij (Fin.rev_eq_iff.mp h.symm)
    rw [ite_eq_right hji, ite_eq_right hij, map_zero]

end PinnedMatrix

/-! ### 2. Pinned Outer Automorphism `pinnedTheta` and Weil Restriction -/

section OuterTheta

variable {E : Type*} [CommRing E]

/-- Entrywise formula for conjugation by $\Phi_n$:
$(\Phi_n M \Phi_n^{-1})_{a, b} = (-1)^{a + b} M_{n-1-a,\, n-1-b}$. -/
theorem conj_pinnedAntidiagMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) E) (a b : Fin n) :
    (pinnedAntidiagMatrix E n * M *
        (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) a b =
      (-1 : E) ^ ((a : ℕ) + (b : ℕ)) * M (Fin.rev a) (Fin.rev b) := by
  rw [coe_pinnedAntidiagGL_inv, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_assoc,
    Matrix.mul_apply, Finset.sum_eq_single (Fin.rev a)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev b)]
    · simp only [pinnedAntidiagMatrix_apply, ↓reduceIte, ite_eq_left (Fin.rev_rev b).symm,
        smul_eq_mul]
      rw [Fin.val_rev, show n - ((b : ℕ) + 1) = (n - 1) - (b : ℕ) from by omega,
        neg_one_pow_sub (by omega : (b : ℕ) ≤ n - 1)]
      calc (-1 : E) ^ (n - 1) * ((-1 : E) ^ (a : ℕ) *
            (M (Fin.rev a) (Fin.rev b) * ((-1 : E) ^ (n - 1) * (-1 : E) ^ (b : ℕ))))
          = ((-1 : E) ^ (n - 1) * (-1 : E) ^ (n - 1)) *
              ((-1 : E) ^ (a : ℕ) * (-1 : E) ^ (b : ℕ)) * M (Fin.rev a) (Fin.rev b) := by ring
        _ = (-1 : E) ^ ((a : ℕ) + (b : ℕ)) * M (Fin.rev a) (Fin.rev b) := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_add]
    · intro c _ hc
      have hc' : b ≠ Fin.rev c := fun h ↦ hc (Fin.rev_eq_iff.mp h.symm)
      simp only [pinnedAntidiagMatrix_apply, ite_eq_right hc', mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ (Fin.rev b)) hmem
  · intro c _ hc
    simp only [pinnedAntidiagMatrix_apply, ite_eq_right hc, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ (Fin.rev a)) hmem

/-- The pinned conjugate-inverse-transpose outer automorphism
$\theta(g) = \Phi_n (\sigma(g)^{\mathsf{T}})^{-1} \Phi_n^{-1}$ on $\mathrm{GL}_n(E)$. -/
@[expose] def pinnedTheta (σ : E →+* E) (n : ℕ) : GL (Fin n) E →* GL (Fin n) E where
  toFun g :=
    pinnedAntidiagGL E n * (BruhatTits.sigmaTransposeGL σ g)⁻¹ * (pinnedAntidiagGL E n)⁻¹
  map_one' := by
    simp [BruhatTits.sigmaTransposeGL_one]
  map_mul' g h := by
    simp only [BruhatTits.sigmaTransposeGL_mul, _root_.mul_inv_rev]
    group

/-- Unfolding formula for `pinnedTheta`. -/
theorem pinnedTheta_def (σ : E →+* E) (n : ℕ) (g : GL (Fin n) E) :
    pinnedTheta σ n g =
      pinnedAntidiagGL E n * (BruhatTits.sigmaTransposeGL σ g)⁻¹ * (pinnedAntidiagGL E n)⁻¹ :=
  rfl

/-- Explicit entrywise formula for `pinnedTheta σ n g`:
$\theta(g)_{a, b} = (-1)^{a + b} \sigma\bigl((g^{-1})_{n-1-b,\, n-1-a}\bigr)$. -/
@[simp, grind =]
theorem pinnedTheta_apply (σ : E →+* E) (n : ℕ) (g : GL (Fin n) E) (a b : Fin n) :
    (pinnedTheta σ n g : Matrix (Fin n) (Fin n) E) a b =
      (-1 : E) ^ ((a : ℕ) + (b : ℕ)) *
        σ (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) (Fin.rev b) (Fin.rev a)) := by
  have hinv : (((BruhatTits.sigmaTransposeGL σ g)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ := by
    rw [← BruhatTits.sigmaTransposeGL_inv, BruhatTits.coe_sigmaTransposeGL]
  have hval : (pinnedTheta σ n g : Matrix (Fin n) (Fin n) E) =
      pinnedAntidiagMatrix E n *
        (((BruhatTits.sigmaTransposeGL σ g)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *
        (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
    simp only [pinnedTheta_def, Units.val_mul, coe_pinnedAntidiagGL]
  rw [hval, hinv, conj_pinnedAntidiagMatrix_apply, Matrix.transpose_apply, Matrix.map_apply]

/-- The pure antidiagonal automorphism $g \mapsto w_n (\sigma(g)^{\mathsf{T}})^{-1} w_n^{-1}$. -/
@[expose] def antidiagTheta (σ : E →+* E) (n : ℕ) : GL (Fin n) E →* GL (Fin n) E where
  toFun g :=
    longestWeylGL E n * (BruhatTits.sigmaTransposeGL σ g)⁻¹ * (longestWeylGL E n)⁻¹
  map_one' := by
    simp [BruhatTits.sigmaTransposeGL_one]
  map_mul' g h := by
    simp only [BruhatTits.sigmaTransposeGL_mul, _root_.mul_inv_rev]
    group

@[simp, grind =]
theorem antidiagTheta_apply (σ : E →+* E) (n : ℕ) (g : GL (Fin n) E) (a b : Fin n) :
    (antidiagTheta σ n g : Matrix (Fin n) (Fin n) E) a b =
      σ (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) (Fin.rev b) (Fin.rev a)) := by
  have hinv : (((BruhatTits.sigmaTransposeGL σ g)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ := by
    rw [← BruhatTits.sigmaTransposeGL_inv, BruhatTits.coe_sigmaTransposeGL]
  have hval : (antidiagTheta σ n g : Matrix (Fin n) (Fin n) E) =
      longestWeylMatrix E n *
        (((BruhatTits.sigmaTransposeGL σ g)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *
        longestWeylMatrix E n := by
    simp only [antidiagTheta, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
      coe_longestWeylGL, coe_longestWeylGL_inv]
  rw [hval, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev a)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev b)]
    · simp only [longestWeylMatrix_apply, ↓reduceIte, ite_eq_left (Fin.rev_rev b).symm,
        mul_one, one_mul, hinv, Matrix.transpose_apply, Matrix.map_apply]
    · intro c _ hc
      have hc' : b ≠ Fin.rev c := fun h ↦ hc (Fin.rev_eq_iff.mp h.symm)
      simp only [longestWeylMatrix_apply, ite_eq_right hc', mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ (Fin.rev b)) hmem
  · intro c _ hc
    simp only [longestWeylMatrix_apply, ite_eq_right hc, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ (Fin.rev a)) hmem

private lemma sigmaTransposeGL_pinnedAntidiagGL (σ : E →+* E) (n : ℕ) :
    BruhatTits.sigmaTransposeGL σ (pinnedAntidiagGL E n) = (pinnedAntidiagGL E n)⁻¹ := by
  apply Units.ext
  rw [BruhatTits.coe_sigmaTransposeGL, coe_pinnedAntidiagGL, pinnedAntidiagMatrix_map,
    pinnedAntidiagMatrix_transpose, coe_pinnedAntidiagGL_inv]

private lemma pinnedAntidiagGL_sq_mul_comm (n : ℕ) (g : GL (Fin n) E) :
    pinnedAntidiagGL E n * pinnedAntidiagGL E n * g =
      g * (pinnedAntidiagGL E n * pinnedAntidiagGL E n) := by
  apply Units.ext
  simp only [Units.val_mul, coe_pinnedAntidiagGL, pinnedAntidiagMatrix_mul_self,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- Whenever $\sigma^2 = \mathrm{id}$, `pinnedTheta σ n` is an involution:
$\theta(\theta(g)) = g$ for all $g \in \mathrm{GL}_n(E)$. -/
theorem pinnedTheta_involutive {σ : E →+* E} (hσ : Function.Involutive σ) (n : ℕ) :
    Function.Involutive (pinnedTheta σ n) := by
  intro g
  let Φ := pinnedAntidiagGL E n
  have hsΦ : BruhatTits.sigmaTransposeGL (n := n) σ Φ = Φ⁻¹ :=
    sigmaTransposeGL_pinnedAntidiagGL σ n
  have hsΦinv : BruhatTits.sigmaTransposeGL (n := n) σ Φ⁻¹ = Φ := by
    rw [BruhatTits.sigmaTransposeGL_inv, hsΦ, inv_inv]
  have hsg : BruhatTits.sigmaTransposeGL (n := n) σ
      (BruhatTits.sigmaTransposeGL (n := n) σ g) = g :=
    BruhatTits.sigmaTransposeGL_sigmaTransposeGL hσ g
  have hinner : BruhatTits.sigmaTransposeGL (n := n) σ (pinnedTheta σ n g) = Φ * g⁻¹ * Φ⁻¹ := by
    change BruhatTits.sigmaTransposeGL (n := n) σ
      (Φ * (BruhatTits.sigmaTransposeGL (n := n) σ g)⁻¹ * Φ⁻¹) = Φ * g⁻¹ * Φ⁻¹
    rw [BruhatTits.sigmaTransposeGL_mul, BruhatTits.sigmaTransposeGL_mul,
      hsΦ, hsΦinv, BruhatTits.sigmaTransposeGL_inv, hsg, ← mul_assoc]
  change Φ * (BruhatTits.sigmaTransposeGL (n := n) σ (pinnedTheta σ n g))⁻¹ * Φ⁻¹ = g
  rw [hinner, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, inv_inv,
    ← mul_assoc, ← mul_assoc]
  have hcomm : Φ * Φ * g = g * (Φ * Φ) := pinnedAntidiagGL_sq_mul_comm n g
  rw [hcomm]
  group

/-- Bundled group automorphism `GL (Fin n) E ≃* GL (Fin n) E` induced by `pinnedTheta σ n`
when $\sigma$ is involutive. -/
@[expose] def pinnedThetaMulEquiv {σ : E →+* E} (hσ : Function.Involutive σ) (n : ℕ) :
    GL (Fin n) E ≃* GL (Fin n) E where
  toFun := pinnedTheta σ n
  invFun := pinnedTheta σ n
  left_inv := pinnedTheta_involutive hσ n
  right_inv := pinnedTheta_involutive hσ n
  map_mul' := (pinnedTheta σ n).map_mul

@[simp, grind =]
theorem pinnedThetaMulEquiv_apply {σ : E →+* E} (hσ : Function.Involutive σ) (n : ℕ)
    (g : GL (Fin n) E) :
    pinnedThetaMulEquiv hσ n g = pinnedTheta σ n g := rfl

@[simp, grind =]
theorem coe_pinnedThetaMulEquiv {σ : E →+* E} (hσ : Function.Involutive σ) (n : ℕ) :
    (pinnedThetaMulEquiv hσ n : GL (Fin n) E →* GL (Fin n) E) = pinnedTheta σ n := rfl

@[simp, grind =]
theorem pinnedThetaMulEquiv_symm {σ : E →+* E} (hσ : Function.Involutive σ) (n : ℕ) :
    (pinnedThetaMulEquiv hσ n).symm = pinnedThetaMulEquiv hσ n := rfl

/-- Determinant formula $\det(\theta(g)) = \sigma(\det g)^{-1}$. -/
@[simp, grind =]
theorem det_pinnedTheta (σ : E →+* E) (n : ℕ) (g : GL (Fin n) E) :
    ((pinnedTheta σ n g : Matrix (Fin n) (Fin n) E)).det =
      σ (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det) := by
  have h1 : (pinnedTheta σ n g : Matrix (Fin n) (Fin n) E) =
      pinnedAntidiagMatrix E n *
        (((BruhatTits.sigmaTransposeGL σ g)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *
        (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
    simp only [pinnedTheta_def, Units.val_mul, coe_pinnedAntidiagGL]
  rw [h1, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    ← coe_pinnedAntidiagGL, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.det_one, one_mul]
  have hinv : (((BruhatTits.sigmaTransposeGL σ g)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ := by
    rw [← BruhatTits.sigmaTransposeGL_inv, BruhatTits.coe_sigmaTransposeGL]
  rw [hinv, Matrix.det_transpose, ← RingHom.mapMatrix_apply, RingHom.map_det]

/-- `pinnedTheta σ n` is an **outer** automorphism of $\mathrm{GL}_n(E)$ (not inner conjugation by
any $h \in \mathrm{GL}_n(E)$) whenever there exists a unit $u \in E^\times$ with
$\sigma(u) u \ne 1$ and $1 \le n$. -/
theorem pinnedTheta_isOuter (σ : E →+* E) {n : ℕ} (hn : 1 ≤ n)
    {u : Eˣ} (hu : σ (u : E) * (u : E) ≠ 1) :
    ¬ ∃ h : GL (Fin n) E, ∀ g : GL (Fin n) E, pinnedTheta σ n g = h * g * h⁻¹ := by
  rintro ⟨h, hh⟩
  let d : Fin n → Eˣ := fun i ↦ if (i : ℕ) = 0 then u else 1
  let g : GL (Fin n) E := TauCeti.diagGL d
  have hg_det : (g : Matrix (Fin n) (Fin n) E).det = (u : E) := by
    rw [TauCeti.diagGL_coe, Matrix.det_diagonal]
    have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.prod_eq_single ⟨0, hn⟩]
    · simp [d]
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h0' ↦ hb (Fin.ext h0')
      simp [d, hb0]
    · intro hmem; exact absurd h0 hmem
  have hconj_det : ((h * g * h⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det = (u : E) := by
    simp only [Units.val_mul, Matrix.det_mul, hg_det]
    have hhh : (h : Matrix (Fin n) (Fin n) E).det *
        ((h⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    calc (h : Matrix (Fin n) (Fin n) E).det * (u : E) *
          ((h⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det
        = (u : E) * ((h : Matrix (Fin n) (Fin n) E).det *
            ((h⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det) := by ring
      _ = (u : E) := by rw [hhh, mul_one]
  have htheta_det : ((pinnedTheta σ n g : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det =
      σ ((u⁻¹ : Eˣ) : E) := by
    rw [det_pinnedTheta]
    congr 1
    dsimp only [g]
    rw [← map_inv, TauCeti.diagGL_coe, Matrix.det_diagonal]
    have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.prod_eq_single ⟨0, hn⟩]
    · simp [d]
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h0' ↦ hb (Fin.ext h0')
      simp [d, hb0]
    · intro hmem; exact absurd h0 hmem
  have heq := congrArg (fun x : GL (Fin n) E ↦ (x : Matrix (Fin n) (Fin n) E).det) (hh g)
  rw [htheta_det, hconj_det] at heq
  apply hu
  calc σ (u : E) * (u : E)
      = σ (u : E) * σ ((u⁻¹ : Eˣ) : E) := by rw [heq]
    _ = σ ((u : E) * ((u⁻¹ : Eˣ) : E)) := (map_mul σ _ _).symm
    _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

end OuterTheta

section GaloisAction

/-- Galois action of $\mathrm{Gal}(E/F)$ on $\mathrm{GL}_n(E)$ for a separable quadratic
extension $E/F$, sending $1 \mapsto \mathrm{id}$ and the nontrivial automorphism $\sigma \ne 1$
to `pinnedTheta σ n`. -/
noncomputable def galoisPinnedThetaAction (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (n : ℕ) :
    (E ≃ₐ[F] E) →* MulAut (GL (Fin n) E) where
  toFun τ := by
    classical
    exact if τ = 1 then 1
      else pinnedThetaMulEquiv (σ := τ.toRingHom) (fun x ↦ by
        change τ (τ x) = x
        simpa only [AlgEquiv.mul_apply, AlgEquiv.one_apply] using DFunLike.congr_fun
          (Algebra.IsQuadraticExtension.algEquiv_mul_self F E τ) x) n
  map_one' := by
    classical
    simp
  map_mul' τ₁ τ₂ := by
    classical
    by_cases h1 : τ₁ = 1
    · subst h1; simp
    · by_cases h2 : τ₂ = 1
      · subst h2; simp
      · have h12 : τ₁ * τ₂ = 1 := by
          rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F E h1 τ₂ with rfl | h
          · exact absurd rfl h2
          · rw [h]; exact Algebra.IsQuadraticExtension.algEquiv_mul_self F E τ₁
        have hτ : τ₁ = τ₂ := by
          rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F E h1 τ₂ with rfl | h
          · exact absurd rfl h2
          · exact h.symm
        subst hτ
        simp only [h1, h12, ↓reduceIte]
        apply DFunLike.ext
        intro g
        simp only [MulAut.one_apply, MulAut.mul_apply]
        change g = (pinnedThetaMulEquiv _ n) ((pinnedThetaMulEquiv _ n) g)
        exact (pinnedTheta_involutive (σ := τ₁.toRingHom) (fun x ↦ by
          change τ₁ (τ₁ x) = x
          simpa only [AlgEquiv.mul_apply, AlgEquiv.one_apply] using DFunLike.congr_fun
            (Algebra.IsQuadraticExtension.algEquiv_mul_self F E τ₁) x) n g).symm

@[grind =]
theorem galoisPinnedThetaAction_apply_one (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (n : ℕ) (g : GL (Fin n) E) :
    galoisPinnedThetaAction F E n 1 g = g := by
  classical
  simp [galoisPinnedThetaAction]

@[simp, grind =]
theorem galoisPinnedThetaAction_apply_of_ne_one (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (n : ℕ) {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (g : GL (Fin n) E) :
    galoisPinnedThetaAction F E n σ g = pinnedTheta σ.toRingHom n g := by
  classical
  simp [galoisPinnedThetaAction, hσ]

end GaloisAction

section WeilRestrictionBridge

open scoped TensorProduct

/-- Polynomial relation $Y \det X - 1$ cutting out $\mathrm{GL}_n$ inside
$\mathbb{A}^{n^2 + 1}$. -/
@[expose] noncomputable def glCoordRel (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Option (Fin n × Fin n)) R :=
  MvPolynomial.X none *
    (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (some (i, j))).det - 1

/-- Coordinate $R$-algebra $\mathcal{O}(\mathrm{GL}_n) = R[X_{ij}, Y]/(Y \det X - 1)$
of $\mathrm{GL}_n$ over a commutative ring $R$. -/
noncomputable abbrev glCoordAlgebra (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  MvPolynomial (Option (Fin n × Fin n)) R ⧸ Ideal.span {glCoordRel R n}

/-- Weil restriction coordinate $F$-algebra $\mathcal{O}(\mathrm{Res}_{E/F}\mathrm{GL}_n)$
built via `TauCeti.Algebra.WeilRestriction`. -/
@[expose] noncomputable def weilResGLAlgebra (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [Module.Finite F E] [Module.Projective F E] (n : ℕ) : Type _ :=
  TauCeti.Algebra.WeilRestriction F E (glCoordAlgebra E n)

noncomputable instance instCommRingWeilResGLAlgebra (F E : Type*) [CommRing F] [CommRing E]
    [Algebra F E] [Module.Finite F E] [Module.Projective F E] (n : ℕ) :
    CommRing (weilResGLAlgebra F E n) :=
  inferInstanceAs (CommRing (TauCeti.Algebra.WeilRestriction F E (glCoordAlgebra E n)))

noncomputable instance instAlgebraWeilResGLAlgebra (F E : Type*) [CommRing F] [CommRing E]
    [Algebra F E] [Module.Finite F E] [Module.Projective F E] (n : ℕ) :
    Algebra F (weilResGLAlgebra F E n) :=
  inferInstanceAs (Algebra F (TauCeti.Algebra.WeilRestriction F E (glCoordAlgebra E n)))

private noncomputable def weilResGLToFun (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [Module.Finite F E] [Module.Projective F E] (n : ℕ)
    (f : weilResGLAlgebra F E n →ₐ[F] F) : GL (Fin n) E :=
  let φ : glCoordAlgebra E n →ₐ[E] E ⊗[F] F :=
    TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F f
  let ψ : MvPolynomial (Option (Fin n × Fin n)) E →ₐ[E] E ⊗[F] F :=
    φ.comp (Ideal.Quotient.mkₐ E (Ideal.span {glCoordRel E n}))
  let e := Algebra.TensorProduct.rid F E E
  let M : Matrix (Fin n) (Fin n) E := Matrix.of fun i j ↦ e (ψ (MvPolynomial.X (some (i, j))))
  let d : E := e (ψ (MvPolynomial.X none))
  have hdet : d * M.det = 1 := by
    have h0 : ψ (glCoordRel E n) = 0 := by
      dsimp only [ψ]
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    have h1 : e (ψ (glCoordRel E n)) = 0 := by rw [h0, map_zero]
    have hMdet : e (ψ (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (some (i, j))).det) =
        M.det := by
      change (e.toAlgHom.comp ψ).toRingHom
          (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (some (i, j))).det = M.det
      rw [RingHom.map_det]
      congr 1
    rw [glCoordRel, map_sub, map_mul, map_one, map_sub, map_mul, map_one, hMdet] at h1
    exact sub_eq_zero.mp h1
  { val := M
    inv := d • M.adjugate
    val_inv := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdet, one_smul]
    inv_val := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet, one_smul] }

private lemma weilResGLToFun_inv_det (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [Module.Finite F E] [Module.Projective F E] (n : ℕ)
    (f : weilResGLAlgebra F E n →ₐ[F] F) :
    (((weilResGLToFun F E n f)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det =
      Algebra.TensorProduct.rid F E E
        ((TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F f)
          (Ideal.Quotient.mk (Ideal.span {glCoordRel E n}) (MvPolynomial.X none))) := by
  let g := weilResGLToFun F E n f
  let φ := TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F f
  let ψ := φ.comp (Ideal.Quotient.mkₐ E (Ideal.span {glCoordRel E n}))
  let e := Algebra.TensorProduct.rid F E E
  let d : E := e (ψ (MvPolynomial.X none))
  have hgdet : g.1.det * (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have hMdet : e (ψ (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (some (i, j))).det) =
      g.1.det := by
    change (e.toAlgHom.comp ψ).toRingHom
        (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (some (i, j))).det = g.1.det
    rw [RingHom.map_det]
    congr 1
  have h0 : ψ (glCoordRel E n) = 0 := by
    dsimp only [ψ]
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
  have h1 : e (ψ (glCoordRel E n)) = 0 := by rw [h0, map_zero]
  rw [glCoordRel, map_sub, map_mul, map_one, map_sub, map_mul, map_one, hMdet] at h1
  have hd : d * g.1.det = 1 := sub_eq_zero.mp h1
  change (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)).det = d
  calc (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)).det
      = (d * g.1.det) * (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)).det := by
        rw [hd, one_mul]
    _ = d * (g.1.det * (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)).det) := mul_assoc _ _ _
    _ = d := by rw [hgdet, mul_one]

private noncomputable def weilResGLInvFun (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [Module.Finite F E] [Module.Projective F E] (n : ℕ) (g : GL (Fin n) E) :
    weilResGLAlgebra F E n →ₐ[F] F :=
  let e := (Algebra.TensorProduct.rid F E E).symm
  let ev : MvPolynomial (Option (Fin n × Fin n)) E →ₐ[E] E ⊗[F] F :=
    MvPolynomial.aeval fun o ↦ match o with
      | none => e (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det)
      | some (i, j) => e (g.1 i j)
  have hker : Ideal.span {glCoordRel E n} ≤ RingHom.ker ev.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, glCoordRel, map_sub, map_mul, map_one]
    have hdet : ev ((Matrix.of fun i j : Fin n ↦ MvPolynomial.X (some (i, j))).det) =
        e (g.1.det) := by
      change ev.toRingHom (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (some (i, j))).det =
        e.toAlgHom.toRingHom g.1.det
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      simp [ev]
    rw [hdet]
    simp only [ev, MvPolynomial.aeval_X, ← map_mul, ← Matrix.det_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.det_one, map_one, sub_self]
  (TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F).symm
    (Ideal.Quotient.liftₐ _ ev fun _ ha ↦ hker ha)

private lemma homEquiv_weilResGLInvFun_some (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [Module.Finite F E] [Module.Projective F E] (n : ℕ) (g : GL (Fin n) E) (i j : Fin n) :
    (TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F)
        (weilResGLInvFun F E n g)
        (Ideal.Quotient.mk (Ideal.span {glCoordRel E n}) (MvPolynomial.X (some (i, j)))) =
      (Algebra.TensorProduct.rid F E E).symm (g.val i j) := by
  dsimp only [weilResGLInvFun]
  rw [Equiv.apply_symm_apply]
  change MvPolynomial.aeval _ (MvPolynomial.X (some (i, j))) = _
  rw [MvPolynomial.aeval_X]

private lemma homEquiv_weilResGLInvFun_none (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [Module.Finite F E] [Module.Projective F E] (n : ℕ) (g : GL (Fin n) E) :
    (TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F)
        (weilResGLInvFun F E n g)
        (Ideal.Quotient.mk (Ideal.span {glCoordRel E n}) (MvPolynomial.X none)) =
      (Algebra.TensorProduct.rid F E E).symm
        (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det) := by
  dsimp only [weilResGLInvFun]
  rw [Equiv.apply_symm_apply]
  change MvPolynomial.aeval _ (MvPolynomial.X none) = _
  rw [MvPolynomial.aeval_X]

/-- Canonical bijection between $F$-points of $\mathrm{Res}_{E/F}\mathrm{GL}_n$ (via
`TauCeti.Algebra.WeilRestriction.homEquiv`) and $\mathrm{GL}_n(E)$ for a finite projective
extension $E/F$. -/
noncomputable def weilResGLPointsEquiv (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [Module.Finite F E] [Module.Projective F E] (n : ℕ) :
    (weilResGLAlgebra F E n →ₐ[F] F) ≃ GL (Fin n) E where
  toFun := weilResGLToFun F E n
  invFun := weilResGLInvFun F E n
  left_inv f := by
    apply (TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F).injective
    apply Ideal.Quotient.algHom_ext E
    apply MvPolynomial.algHom_ext
    intro o
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rcases o with _ | ⟨i, j⟩
    · rw [homEquiv_weilResGLInvFun_none, weilResGLToFun_inv_det, AlgEquiv.symm_apply_apply]
    · rw [homEquiv_weilResGLInvFun_some]
      exact (Algebra.TensorProduct.rid F E E).symm_apply_apply _
  right_inv g := by
    apply Units.ext
    ext i j
    change Algebra.TensorProduct.rid F E E
        ((TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F)
          (weilResGLInvFun F E n g)
          (Ideal.Quotient.mk (Ideal.span {glCoordRel E n}) (MvPolynomial.X (some (i, j))))) =
      g.val i j
    rw [homEquiv_weilResGLInvFun_some, AlgEquiv.apply_symm_apply]

/-- Matrix-entry evaluation formula for `weilResGLPointsEquiv`. -/
@[simp, grind =]
theorem coe_weilResGLPointsEquiv_apply (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [Module.Finite F E] [Module.Projective F E] (n : ℕ)
    (f : weilResGLAlgebra F E n →ₐ[F] F) (a b : Fin n) :
    (weilResGLPointsEquiv F E n f : Matrix (Fin n) (Fin n) E) a b =
      Algebra.TensorProduct.rid F E E
        (TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F f
          (Ideal.Quotient.mk (Ideal.span {glCoordRel E n}) (MvPolynomial.X (some (a, b))))) := by
  unfold weilResGLPointsEquiv; rfl

/-- Evaluation of `(weilResGLPointsEquiv F E n).symm` on the $(i, j)$ matrix coordinate generator.
-/
@[simp, grind =]
theorem homEquiv_weilResGLPointsEquiv_symm_some (F E : Type*) [CommRing F] [CommRing E]
    [Algebra F E] [Module.Finite F E] [Module.Projective F E] (n : ℕ) (g : GL (Fin n) E)
    (i j : Fin n) :
    TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F
        ((weilResGLPointsEquiv F E n).symm g)
        (Ideal.Quotient.mk (Ideal.span {glCoordRel E n}) (MvPolynomial.X (some (i, j)))) =
      (Algebra.TensorProduct.rid F E E).symm ((g : Matrix (Fin n) (Fin n) E) i j) :=
  homEquiv_weilResGLInvFun_some F E n g i j

/-- Evaluation of `(weilResGLPointsEquiv F E n).symm` on the determinant-inverse coordinate
generator `MvPolynomial.X none`. -/
@[simp, grind =]
theorem homEquiv_weilResGLPointsEquiv_symm_none (F E : Type*) [CommRing F] [CommRing E]
    [Algebra F E] [Module.Finite F E] [Module.Projective F E] (n : ℕ) (g : GL (Fin n) E) :
    TauCeti.Algebra.WeilRestriction.homEquiv F E (glCoordAlgebra E n) F
        ((weilResGLPointsEquiv F E n).symm g)
        (Ideal.Quotient.mk (Ideal.span {glCoordRel E n}) (MvPolynomial.X none)) =
      (Algebra.TensorProduct.rid F E E).symm
        (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det) :=
  homEquiv_weilResGLInvFun_none F E n g

end WeilRestrictionBridge

/-! ### 3. Preservation of the Standard Pinning $(B_n, T_n, \{X_\alpha\})$ -/

section PinningPreservation

variable {E : Type*} [CommRing E]

variable (E) in
/-- The standard upper-triangular Borel subgroup $B_n \le \mathrm{GL}_n(E)$ specialized from
`TauCeti.upperTriangularGroup`. -/
abbrev upperBorelSubgroup (n : ℕ) : Subgroup (GL (Fin n) E) :=
  TauCeti.upperTriangularGroup (Fin n) E

theorem upperBorelSubgroup_def (n : ℕ) :
    (upperBorelSubgroup E n : Set (GL (Fin n) E)) =
      {g : GL (Fin n) E | ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) E) i j = 0} := by
  ext g
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, upperBorelSubgroup,
    TauCeti.UpperTriangularGroup.mem_iff, Matrix.IsUpperTriangular, Matrix.BlockTriangular, id_eq]

@[grind =]
theorem mem_upperBorelSubgroup_iff (n : ℕ) (g : GL (Fin n) E) :
    g ∈ upperBorelSubgroup E n ↔
      ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) E) i j = 0 := by
  rw [upperBorelSubgroup, TauCeti.UpperTriangularGroup.mem_iff]
  simp only [Matrix.IsUpperTriangular, Matrix.BlockTriangular, id_eq]

variable (E) in
/-- The standard diagonal maximal torus $T_n \le \mathrm{GL}_n(E)$ specialized from
`TauCeti.diagonalTorus`. -/
abbrev diagTorusSubgroup (n : ℕ) : Subgroup (GL (Fin n) E) :=
  TauCeti.diagonalTorus E n

theorem diagTorusSubgroup_def (n : ℕ) :
    (diagTorusSubgroup E n : Set (GL (Fin n) E)) =
      {g : GL (Fin n) E | ∀ i j : Fin n, i ≠ j → (g : Matrix (Fin n) (Fin n) E) i j = 0} := by
  ext g
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, diagTorusSubgroup,
    TauCeti.mem_diagonalTorus_iff, Matrix.IsDiag]
  exact ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩

@[grind =]
theorem mem_diagTorusSubgroup_iff (n : ℕ) (g : GL (Fin n) E) :
    g ∈ diagTorusSubgroup E n ↔
      ∀ i j : Fin n, i ≠ j → (g : Matrix (Fin n) (Fin n) E) i j = 0 := by
  rw [diagTorusSubgroup, TauCeti.mem_diagonalTorus_iff]
  simp only [Matrix.IsDiag]
  exact ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩

/-- `diagTorusSubgroup E n` is a subgroup of `upperBorelSubgroup E n`. -/
theorem diagTorusSubgroup_le_upperBorelSubgroup (n : ℕ) :
    diagTorusSubgroup E n ≤ upperBorelSubgroup E n := fun g hg ↦ by
  rw [mem_diagTorusSubgroup_iff] at hg
  rw [mem_upperBorelSubgroup_iff]
  exact fun i j hji ↦ hg i j (ne_of_gt hji)

/-- `pinnedTheta σ n` preserves the upper-triangular Borel subgroup $B_n$:
$\theta(g) \in B_n \iff g \in B_n$. -/
theorem pinnedTheta_mem_upperBorelSubgroup_iff {σ : E →+* E} (hσ : Function.Involutive σ)
    (n : ℕ) (g : GL (Fin n) E) :
    pinnedTheta σ n g ∈ upperBorelSubgroup E n ↔ g ∈ upperBorelSubgroup E n := by
  have hfwd : ∀ x : GL (Fin n) E,
      x ∈ upperBorelSubgroup E n → pinnedTheta σ n x ∈ upperBorelSubgroup E n := by
    intro x hx
    rw [mem_upperBorelSubgroup_iff]
    intro a b hba
    rw [pinnedTheta_apply]
    have hinv : x⁻¹ ∈ upperBorelSubgroup E n := (upperBorelSubgroup E n).inv_mem hx
    rw [mem_upperBorelSubgroup_iff] at hinv
    have hrev : Fin.rev a < Fin.rev b := Fin.rev_lt_rev.mpr hba
    rw [hinv (Fin.rev b) (Fin.rev a) hrev, map_zero, mul_zero]
  refine ⟨fun h ↦ ?_, hfwd g⟩
  rw [← pinnedTheta_involutive hσ n g]
  exact hfwd (pinnedTheta σ n g) h

/-- `pinnedTheta σ n` preserves the diagonal maximal torus $T_n$:
$\theta(g) \in T_n \iff g \in T_n$. -/
theorem pinnedTheta_mem_diagTorusSubgroup_iff {σ : E →+* E} (hσ : Function.Involutive σ)
    (n : ℕ) (g : GL (Fin n) E) :
    pinnedTheta σ n g ∈ diagTorusSubgroup E n ↔ g ∈ diagTorusSubgroup E n := by
  have hfwd : ∀ x : GL (Fin n) E,
      x ∈ diagTorusSubgroup E n → pinnedTheta σ n x ∈ diagTorusSubgroup E n := by
    intro x hx
    rw [mem_diagTorusSubgroup_iff]
    intro a b hab
    rw [pinnedTheta_apply]
    have hinv : x⁻¹ ∈ diagTorusSubgroup E n := (diagTorusSubgroup E n).inv_mem hx
    rw [mem_diagTorusSubgroup_iff] at hinv
    have hrev : Fin.rev b ≠ Fin.rev a := fun h ↦ hab (Fin.rev_injective h).symm
    rw [hinv (Fin.rev b) (Fin.rev a) hrev, map_zero, mul_zero]
  refine ⟨fun h ↦ ?_, hfwd g⟩
  rw [← pinnedTheta_involutive hσ n g]
  exact hfwd (pinnedTheta σ n g) h

/-- Explicit action of `pinnedTheta σ n` on a diagonal torus element
$\mathrm{diag}(d_0, \dots, d_{n-1})$ (`TauCeti.diagGL d`): it sends $\mathrm{diag}(d_i)$ to
$\mathrm{diag}(\sigma(d_{n-1-i})^{-1})$. -/
@[simp, grind =]
theorem pinnedTheta_diagGL (σ : E →+* E) (n : ℕ) (d : Fin n → Eˣ) :
    pinnedTheta σ n (TauCeti.diagGL d) =
      TauCeti.diagGL (fun i : Fin n ↦ Units.map σ.toMonoidHom (d (Fin.rev i))⁻¹) := by
  apply Units.ext
  ext a b
  rw [pinnedTheta_apply, ← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, Units.coe_map]
    rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    rfl
  · have hrev : Fin.rev b ≠ Fin.rev a := fun h ↦ hab (Fin.rev_injective h).symm
    simp [hab, hrev]

variable (E) in
/-- Simple root nilpotent matrix $E_{i, i+1} \in M_n(E)$ for $i \in \mathrm{Fin}(n - 1)$. -/
@[expose] def simpleRootMatrix (n : ℕ) (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) E :=
  Matrix.single ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
    ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ 1

theorem simpleRootMatrix_def (n : ℕ) (i : Fin (n - 1)) :
    simpleRootMatrix E n i =
      Matrix.single ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
        ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ 1 := rfl

@[simp, grind =]
theorem simpleRootMatrix_apply (n : ℕ) (i : Fin (n - 1)) (a b : Fin n) :
    simpleRootMatrix E n i a b =
      if (a : ℕ) = i.val ∧ (b : ℕ) = i.val + 1 then 1 else 0 := by
  simp only [simpleRootMatrix_def, Matrix.single_apply, Fin.ext_iff]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
  · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
  · rfl

variable (E) in
/-- Simple root unipotent element $u_{\alpha_i}(t) = I_n + t E_{i, i+1} \in \mathrm{GL}_n(E)$
for $i \in \mathrm{Fin}(n - 1)$ and $t \in E$, specialized from `TauCeti.transvectionUnit`. -/
abbrev simpleRootUnipotent (n : ℕ) (i : Fin (n - 1)) (t : E) : GL (Fin n) E :=
  TauCeti.transvectionUnit (i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)
    (j := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
    (Fin.ext_iff.not.mpr (Nat.ne_of_lt (Nat.lt_succ_self i.val))) t

@[grind =]
theorem coe_simpleRootUnipotent (n : ℕ) (i : Fin (n - 1)) (t : E) :
    (simpleRootUnipotent E n i t : Matrix (Fin n) (Fin n) E) =
      1 + t • simpleRootMatrix E n i := by
  rw [simpleRootUnipotent, TauCeti.coe_transvectionUnit_eq_one_add_single, simpleRootMatrix_def,
    Matrix.smul_single, smul_eq_mul, mul_one]

@[grind =]
theorem coe_simpleRootUnipotent_inv (n : ℕ) (i : Fin (n - 1)) (t : E) :
    (((simpleRootUnipotent E n i t)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      1 - t • simpleRootMatrix E n i := by
  rw [simpleRootUnipotent, TauCeti.transvectionUnit_inv,
    TauCeti.coe_transvectionUnit_eq_one_add_single, simpleRootMatrix_def]
  ext a b
  simp [Matrix.single_apply, sub_eq_add_neg]
  split_ifs <;> ring

/-- **Pinning preservation on simple root unipotents**: for every $i \in \mathrm{Fin}(n - 1)$
and $t \in E$,
$\theta\bigl(u_{\alpha_i}(t)\bigr) = u_{\alpha_{n - 2 - i}}(\sigma(t))$.
In particular, at $t = 1$, $\theta$ permutes the pinning $\{u_{\alpha_i}(1)\}$ via
$i \mapsto \mathrm{Fin.rev}\ i$. -/
@[simp, grind =]
theorem pinnedTheta_simpleRootUnipotent (σ : E →+* E) (n : ℕ) (i : Fin (n - 1)) (t : E) :
    pinnedTheta σ n (simpleRootUnipotent E n i t) =
      simpleRootUnipotent E n (Fin.rev i) (σ t) := by
  have hi_lt : i.val < n - 1 := i.isLt
  have hn1 : 1 ≤ n := by omega
  apply Units.ext
  ext a b
  rw [pinnedTheta_apply]
  rw [coe_simpleRootUnipotent_inv, coe_simpleRootUnipotent,
    Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    simpleRootMatrix_apply, simpleRootMatrix_apply, map_sub]
  have hrev_eq : (Fin.rev b = Fin.rev a) ↔ (a = b) := by
    rw [Fin.rev_eq_iff, Fin.rev_rev, eq_comm]
  have hcond : ((Fin.rev b : ℕ) = i.val ∧ (Fin.rev a : ℕ) = i.val + 1) ↔
      ((a : ℕ) = (Fin.rev i).val ∧ (b : ℕ) = (Fin.rev i).val + 1) := by
    simp only [Fin.val_rev]
    omega
  by_cases h : (Fin.rev b : ℕ) = i.val ∧ (Fin.rev a : ℕ) = i.val + 1
  · have h' := hcond.mp h
    have hab_ne : a ≠ b := by
      intro hab
      subst hab
      omega
    have hrev_ne : Fin.rev b ≠ Fin.rev a := fun hh ↦ hab_ne (hrev_eq.mp hh)
    have hpow : (-1 : E) ^ ((a : ℕ) + (b : ℕ)) = -1 := by
      have hab_sum : (a : ℕ) + (b : ℕ) = 2 * (Fin.rev i).val + 1 := by omega
      rw [hab_sum]
      exact neg_one_pow_two_mul_add_one _
    rw [ite_eq_right hrev_ne, ite_eq_right hab_ne, ite_eq_left h, ite_eq_left h',
      map_zero, zero_sub, mul_one, mul_one, hpow]
    ring
  · have h' : ¬ ((a : ℕ) = (Fin.rev i).val ∧ (b : ℕ) = (Fin.rev i).val + 1) :=
      fun hh ↦ h (hcond.mpr hh)
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, h, h', map_zero, map_one, mul_zero, sub_zero, add_zero]
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · have hrev_ne : Fin.rev b ≠ Fin.rev a := fun hh ↦ hab (hrev_eq.mp hh)
      rw [ite_eq_right hrev_ne, ite_eq_right hab, ite_eq_right h, ite_eq_right h']
      simp only [map_zero, mul_zero, sub_zero, add_zero]

end PinningPreservation

/-! ### 4. Fixed-Point Quasi-Split Unitary Group and Dual $L$-Action -/

section FixedPointsAndLGroup

variable {E : Type*} [CommRing E]

/-- The **quasi-split unitary group** $U_{E/F}(n) \le \mathrm{GL}_n(E)$ defined as
`BruhatTits.unitaryGroup σ (pinnedAntidiagMatrix E n)`. -/
@[expose] def quasiSplitUnitaryGroup (σ : E →+* E) (n : ℕ) : Subgroup (GL (Fin n) E) :=
  BruhatTits.unitaryGroup σ (pinnedAntidiagMatrix E n)

theorem quasiSplitUnitaryGroup_def (σ : E →+* E) (n : ℕ) :
    quasiSplitUnitaryGroup σ n = BruhatTits.unitaryGroup σ (pinnedAntidiagMatrix E n) := rfl

@[simp, grind =]
theorem mem_quasiSplitUnitaryGroup_iff (σ : E →+* E) (n : ℕ) (g : GL (Fin n) E) :
    g ∈ quasiSplitUnitaryGroup σ n ↔
      ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ * pinnedAntidiagMatrix E n *
        (g : Matrix (Fin n) (Fin n) E) = pinnedAntidiagMatrix E n :=
  BruhatTits.mem_unitaryGroup_iff

/-- **Fixed-point characterization of $U_{E/F}(n)$**: an element $g \in \mathrm{GL}_n(E)$ lies in
`quasiSplitUnitaryGroup σ n` if and only if $\theta(g) = g$. -/
theorem mem_quasiSplitUnitaryGroup_iff_pinnedTheta_eq (σ : E →+* E) (n : ℕ) (g : GL (Fin n) E) :
    g ∈ quasiSplitUnitaryGroup σ n ↔ pinnedTheta σ n g = g := by
  rw [mem_quasiSplitUnitaryGroup_iff]
  let Φ := pinnedAntidiagGL E n
  let s : GL (Fin n) E → GL (Fin n) E := BruhatTits.sigmaTransposeGL (n := n) σ
  have hs_coe : (s g : Matrix (Fin n) (Fin n) E) =
      ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ := BruhatTits.coe_sigmaTransposeGL σ g
  constructor
  · intro hg
    have hGL : s g * Φ * g = Φ := Units.ext (by simpa [Φ, hs_coe] using hg)
    have hs_inv : (s g)⁻¹ = Φ * g * Φ⁻¹ := by
      calc (s g)⁻¹ = (s g)⁻¹ * Φ * Φ⁻¹ := by group
        _ = (s g)⁻¹ * (s g * Φ * g) * Φ⁻¹ := by rw [hGL]
        _ = Φ * g * Φ⁻¹ := by group
    change Φ * (s g)⁻¹ * Φ⁻¹ = g
    rw [hs_inv]
    calc Φ * (Φ * g * Φ⁻¹) * Φ⁻¹
        = (Φ * Φ * g) * (Φ⁻¹ * Φ⁻¹) := by simp only [mul_assoc]
      _ = (g * (Φ * Φ)) * (Φ⁻¹ * Φ⁻¹) := by rw [pinnedAntidiagGL_sq_mul_comm]
      _ = g := by group
  · intro htheta
    have hGL : Φ⁻¹ = s g * Φ⁻¹ * g := by
      have h1 : Φ * (s g)⁻¹ * Φ⁻¹ = g := htheta
      have h2 : (s g)⁻¹ * Φ⁻¹ = Φ⁻¹ * g := by
        calc (s g)⁻¹ * Φ⁻¹
            = Φ⁻¹ * (Φ * (s g)⁻¹ * Φ⁻¹) := by group
          _ = Φ⁻¹ * g := by rw [h1]
      calc Φ⁻¹ = s g * ((s g)⁻¹ * Φ⁻¹) := by group
        _ = s g * (Φ⁻¹ * g) := by rw [h2]
        _ = s g * Φ⁻¹ * g := by group
    have hmat := congrArg (fun x : GL (Fin n) E ↦
      (-1 : E) ^ (n - 1) • (x : Matrix (Fin n) (Fin n) E)) hGL
    have hphi : (-1 : E) ^ (n - 1) •
        (((Φ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) =
        pinnedAntidiagMatrix E n := by
      dsimp only [Φ]
      rw [coe_pinnedAntidiagGL_inv, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
        one_pow, one_smul]
    calc ((g : Matrix (Fin n) (Fin n) E).map σ)ᵀ * pinnedAntidiagMatrix E n *
          (g : Matrix (Fin n) (Fin n) E)
        = (-1 : E) ^ (n - 1) • ((s g : Matrix (Fin n) (Fin n) E) *
            (((Φ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) *
            (g : Matrix (Fin n) (Fin n) E)) := by
          rw [← hs_coe, ← hphi, Matrix.mul_smul, Matrix.smul_mul]
      _ = (-1 : E) ^ (n - 1) • (((Φ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) := by
          rw [← Units.val_mul, ← Units.val_mul, ← hGL]
      _ = pinnedAntidiagMatrix E n := hphi

/-- For any unit $\tau \in E^\times$, the unitary group of `scaledHermitianMatrix E n (τ : E)`
equals `quasiSplitUnitaryGroup σ n`. -/
theorem unitaryGroup_scaledHermitianMatrix_eq {σ : E →+* E} (n : ℕ) (τ : Eˣ) :
    BruhatTits.unitaryGroup σ (scaledHermitianMatrix E n (τ : E)) =
      quasiSplitUnitaryGroup σ n := by
  ext g
  simp only [BruhatTits.mem_unitaryGroup_iff, mem_quasiSplitUnitaryGroup_iff,
    scaledHermitianMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · intro h
    have hinv := congrArg (fun M : Matrix (Fin n) (Fin n) E ↦
      ((τ⁻¹ : Eˣ) : E) ^ (n - 1) • M) h
    simpa only [smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul] using hinv
  · intro h
    rw [h]

end FixedPointsAndLGroup

/-! ### 5. Dual $L$-Action -/

section DualLAction

/-- Dual Galois action of $\Gamma$ (via a quadratic character $\chi : \Gamma \to \mathbb{Z}^\times$)
on $\widehat{G^*} = \mathrm{GL}_n(\mathbb{C})$: trivial when $\chi(\gamma) = 1$, and
$g \mapsto \Phi_n (g^{\mathsf{T}})^{-1} \Phi_n^{-1}$ when $\chi(\gamma) = -1$. -/
noncomputable def unitaryDualGaloisAction (Γ : Type*) [Group Γ] (χ : Γ →* ℤˣ) (n : ℕ) :
    Γ →* MulAut (GL (Fin n) ℂ) where
  toFun γ := by
    classical
    exact if χ γ = 1 then 1 else pinnedThetaMulEquiv (σ := RingHom.id ℂ) (fun _ ↦ rfl) n
  map_one' := by
    classical
    simp
  map_mul' γ₁ γ₂ := by
    classical
    rcases Int.units_eq_one_or (χ γ₁) with h1 | h1 <;>
      rcases Int.units_eq_one_or (χ γ₂) with h2 | h2
    · simp [h1, h2]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [h1, h2, hne]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [h1, h2, hne]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      have hmul : χ (γ₁ * γ₂) = 1 := by rw [map_mul, h1, h2]; decide
      simp only [hmul, ↓reduceIte, h1, hne, h2]
      apply DFunLike.ext
      intro g
      simp only [MulAut.one_apply, MulAut.mul_apply]
      exact (pinnedTheta_involutive (σ := RingHom.id ℂ) (fun _ ↦ rfl) n g).symm

@[simp, grind =]
theorem unitaryDualGaloisAction_apply_of_eq_one {Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ} (n : ℕ)
    {γ : Γ} (hγ : χ γ = 1) (g : GL (Fin n) ℂ) :
    unitaryDualGaloisAction Γ χ n γ g = g := by
  classical
  simp [unitaryDualGaloisAction, hγ]

@[simp, grind =]
theorem unitaryDualGaloisAction_apply_of_ne_one {Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ} (n : ℕ)
    {γ : Γ} (hγ : χ γ ≠ 1) (g : GL (Fin n) ℂ) :
    unitaryDualGaloisAction Γ χ n γ g = pinnedTheta (RingHom.id ℂ) n g := by
  classical
  simp [unitaryDualGaloisAction, hγ]
  rfl

/-- The Langlands dual group ${}^L U_{E/F}(n) = \mathrm{GL}_n(\mathbb{C}) \rtimes \Gamma$. -/
abbrev UnitaryLGroup (Γ : Type*) [Group Γ] (χ : Γ →* ℤˣ) (n : ℕ) : Type _ :=
  GL (Fin n) ℂ ⋊[unitaryDualGaloisAction Γ χ n] Γ

/-- `unitaryDualGaloisAction` preserves the standard pinning $(B_n, T_n, \{u_{\alpha_i}(t)\})$
of $\widehat{G^*} = \mathrm{GL}_n(\mathbb{C})$. -/
theorem unitaryDualGaloisAction_preserves_pinning {Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ) (n : ℕ)
    (γ : Γ) :
    (∀ g, unitaryDualGaloisAction Γ χ n γ g ∈ upperBorelSubgroup ℂ n ↔
      g ∈ upperBorelSubgroup ℂ n) ∧
    (∀ g, unitaryDualGaloisAction Γ χ n γ g ∈ diagTorusSubgroup ℂ n ↔
      g ∈ diagTorusSubgroup ℂ n) ∧
    (∀ (i : Fin (n - 1)) (t : ℂ),
      unitaryDualGaloisAction Γ χ n γ (simpleRootUnipotent ℂ n i t) =
        simpleRootUnipotent ℂ n (if χ γ = 1 then i else Fin.rev i) t) := by
  by_cases hγ : χ γ = 1
  · refine ⟨fun g ↦ ?_, fun g ↦ ?_, fun i t ↦ ?_⟩ <;> simp [hγ]
  · refine ⟨fun g ↦ ?_, fun g ↦ ?_, fun i t ↦ ?_⟩
    · rw [unitaryDualGaloisAction_apply_of_ne_one n hγ]
      exact pinnedTheta_mem_upperBorelSubgroup_iff (fun _ ↦ rfl) n g
    · rw [unitaryDualGaloisAction_apply_of_ne_one n hγ]
      exact pinnedTheta_mem_diagTorusSubgroup_iff (fun _ ↦ rfl) n g
    · simp [hγ]

end DualLAction

end UnitaryEndoscopy

