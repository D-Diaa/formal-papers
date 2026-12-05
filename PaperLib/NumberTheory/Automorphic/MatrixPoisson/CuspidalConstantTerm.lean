module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Parabolic Unipotent Radicals, Singular Stabilizers, and Cuspidal Constant-Term Cancellation

In the Godement–Jacquet method for $\mathrm{GL}_n$ ($n \ge 2$), the standard zeta integral of an
irreducible cuspidal automorphic representation is analytically continued without polar boundary
residues by applying matrix Poisson summation over the ambient algebra $\mathrm{M}_n$ rather than
over $\mathrm{GL}_n$. Whereas at $n = 1$ the boundary $\mathrm{M}_1 \setminus \mathrm{GL}_1 = \{0\}$
contributes polar residues for trivial characters, for $n \ge 2$ every singular matrix
$\gamma \in \mathrm{M}_n(F)$ ($\det \gamma = 0$, including both $1 \le \mathrm{rk}(\gamma) < n$ and
$\gamma = 0$) is stabilized on the right by a conjugate of $U_{1, n - 1}(F)$ and on the left by a
conjugate of $U_{n - 1, 1}(F)$. Vanishing of all proper parabolic unipotent constant terms therefore
collapses the full $\mathrm{M}_n(F)$ zeta sum identically onto $\mathrm{GL}_n(F)$.

## Main declarations

- `upperParabolicNilpotent`, `upperParabolicMatrix`, `upperParabolicGL`, `upperUnipotentGL`,
  `cornerUnipotentGL`, `parabolicUnipotentSubgroup`, `lastColUnipotentSubgroup`,
  `parabolicUnipotentBlockEquiv`, `card_parabolicUnipotentSubgroup`,
  `mul_parabolicUnipotent_eq_self`, `parabolicUnipotent_mul_eq_self`
- `exists_col_eq_of_ne_zero`, `exists_col_eq_zero_of_det_eq_zero`,
  `exists_conj_unipotent_stabilizer_of_det_eq_zero`,
  `exists_left_conj_unipotent_stabilizer_of_det_eq_zero`
- `IsParabolicCuspidal`, `cuspidalSubmodule`, `sum_quotient_conj_stabilizer`,
  `sum_mul_eq_zero_of_unipotent_stabilizer`, `sum_mul_eq_zero_of_det_eq_zero_of_cuspidal`,
  `sum_singular_matrices_eq_zero_of_cuspidal`, `sum_matrix_eq_sum_gl_of_cuspidal`,
  `sum_gl_sum_matrix_eq_sum_gl_of_cuspidal`
- `glTwoF3CuspidalCoeff`, `isParabolicCuspidal_glTwoF3CuspidalCoeff`, `glThreeF2CuspidalCoeff`,
  `isParabolicCuspidal_glThreeF2CuspidalCoeff`, `sum_matrix_ne_sum_gl_fin_one_zmod_three`,
  `not_isParabolicCuspidal_const_one`, `not_exists_right_conj_lastCol_stabilizer_rankTwoDiagMat`

## Source correspondence

- R. Godement and H. Jacquet (1972), *Zeta Functions of Simple Algebras*, Springer LNM 260, §3.3
  and §12.1, paired with `CuspidalConstantTerm.tex` (`\label{sec:gj-cuspidal-constant-term}`):
  - `\label{def:gj-cct-parabolic-unipotent}`: `upperParabolicNilpotent` (`_def`, `_apply`),
    `upperParabolicMatrix` (`_def`, `_apply`), `upperParabolicGL` (`_def`, `coe_`, `coe_inv_`),
    `upperUnipotentGL` (`_def`, `coe_`), `cornerUnipotentGL` (`_def`),
    `parabolicUnipotentSubgroup` (`_def`, `mem_..._iff`), `lastColUnipotentSubgroup` (`_def`,
    `mem_..._iff`).
  - `\label{prop:gj-cct-parabolic-algebra}`: algebraic laws of `upperParabolicNilpotent`,
    `upperParabolicMatrix`, and `upperParabolicGL`, `parabolicUnipotentBlockEquiv`,
    `instFintypeParabolicUnipotentSubgroup`, `card_parabolicUnipotentSubgroup`, and
    `exists_ne_one_mem_parabolicUnipotentSubgroup`.
  - `\label{lem:gj-cct-annihilation}`, `\label{lem:gj-cct-kernel-col-gl}`,
    `\label{thm:gj-cct-singular-stabilizer}`: column/row annihilation and right/left conjugate
    parabolic stabilizers for singular matrices.
  - `\label{def:gj-cct-cuspidal}`, `\label{prop:gj-cct-cuspidal-invariance}`,
    `\label{lem:gj-cct-coset-collapse}`, `\label{thm:gj-cct-singular-annihilation}`:
    `IsParabolicCuspidal`, `cuspidalSubmodule`, coset-fiber factorization, and singular matrix
    cancellation over `M_n(F) \ GL_n(F)`.
  - `\label{thm:gj-cct-gl2-f3-witness}`, `\label{thm:gj-cct-gl3-f2-witness}`,
    `\label{prop:gj-cct-sharpness}`: `glTwoF3CuspidalCoeff` on `GL_2(F_3)`,
    `glThreeF2CuspidalCoeff` on `GL_3(F_2)`, and `n = 1` / non-cuspidal / left-right sharpness.
-/

@[expose] public section

open Matrix Finset

namespace Automorphic.AdelicMatrixZeta

/-! ### 1. Standard Upper-Block Parabolic Unipotent Radicals in $\mathrm{GL}_n(R)$ -/

section ParabolicNilpotent
variable {n : ℕ} {R : Type*}

/-- The `(r, n - r)`-upper-block nilpotent matrix retaining entries `B i j` with `i < r ≤ j`. -/
def upperParabolicNilpotent [Zero R] (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.1 < r ∧ r ≤ j.1 then B i j else 0

/-- Definitional unfolding of `upperParabolicNilpotent`. -/
theorem upperParabolicNilpotent_def [Zero R] (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    upperParabolicNilpotent r B =
      Matrix.of fun i j ↦ if i.1 < r ∧ r ≤ j.1 then B i j else 0 := rfl

/-- Entrywise evaluation of `upperParabolicNilpotent`. -/
@[scoped simp]
theorem upperParabolicNilpotent_apply [Zero R] (r : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    upperParabolicNilpotent r B i j = if i.1 < r ∧ r ≤ j.1 then B i j else 0 := rfl

/-- At `B = 0`, the upper-block nilpotent matrix vanishes identically. -/
@[scoped simp]
theorem upperParabolicNilpotent_zero [Zero R] (r : ℕ) :
    upperParabolicNilpotent r (0 : Matrix (Fin n) (Fin n) R) = 0 := Matrix.ext fun _ _ ↦ by simp

/-- Additivity of `upperParabolicNilpotent` in the block matrix parameter `B`. -/
theorem upperParabolicNilpotent_add [AddZeroClass R] (r : ℕ) (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    upperParabolicNilpotent r (B₁ + B₂) =
      upperParabolicNilpotent r B₁ + upperParabolicNilpotent r B₂ := Matrix.ext fun i j ↦ by
  by_cases h : i.1 < r ∧ r ≤ j.1
  · simp [h]
  · simp [h]

/-- Negation equivariance of `upperParabolicNilpotent`. -/
theorem upperParabolicNilpotent_neg [NegZeroClass R] (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    upperParabolicNilpotent r (-B) = -upperParabolicNilpotent r B := Matrix.ext fun i j ↦ by
  by_cases h : i.1 < r ∧ r ≤ j.1
  · simp [h]
  · simp [h]

/-- Any two `(r, n - r)`-upper-block nilpotent matrices multiply to `0`. -/
theorem upperParabolicNilpotent_mul_eq_zero [NonUnitalNonAssocSemiring R] (r : ℕ)
    (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    upperParabolicNilpotent r B₁ * upperParabolicNilpotent r B₂ = 0 := Matrix.ext fun i j ↦ by
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 < r
  · simp [show ¬(i.1 < r ∧ r ≤ k.1) from fun h ↦ Nat.not_lt.mpr h.2 hk]
  · simp [hk]

/-- The standard `(r, n - r)`-upper-block unipotent matrix `I_n + N_r(B)` in `M_n(R)`. -/
def upperParabolicMatrix [AddMonoidWithOne R] (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    (1 : Matrix (Fin n) (Fin n) R) i j + if i.1 < r ∧ r ≤ j.1 then B i j else 0

/-- Definitional unfolding of `upperParabolicMatrix`. -/
theorem upperParabolicMatrix_def [AddMonoidWithOne R] (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    upperParabolicMatrix r B =
      Matrix.of fun i j ↦
        (1 : Matrix (Fin n) (Fin n) R) i j + if i.1 < r ∧ r ≤ j.1 then B i j else 0 := rfl

/-- Entrywise evaluation of `upperParabolicMatrix`. -/
@[scoped simp]
theorem upperParabolicMatrix_apply [AddMonoidWithOne R] (r : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    upperParabolicMatrix r B i j =
      (1 : Matrix (Fin n) (Fin n) R) i j + if i.1 < r ∧ r ≤ j.1 then B i j else 0 := rfl

/-- Decomposition `upperParabolicMatrix r B = 1 + upperParabolicNilpotent r B`. -/
theorem upperParabolicMatrix_eq_one_add_nilpotent [AddMonoidWithOne R] (r : ℕ)
    (B : Matrix (Fin n) (Fin n) R) :
    upperParabolicMatrix r B = 1 + upperParabolicNilpotent r B := Matrix.ext fun _ _ ↦ rfl

/-- At `B = 0`, `upperParabolicMatrix r 0` is the identity matrix. -/
@[scoped simp]
theorem upperParabolicMatrix_zero [AddMonoidWithOne R] (r : ℕ) :
    upperParabolicMatrix r (0 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [upperParabolicMatrix_eq_one_add_nilpotent, upperParabolicNilpotent_zero, add_zero]

/-- Every diagonal entry of `upperParabolicMatrix r B` equals `1`. -/
@[scoped simp]
theorem upperParabolicMatrix_diag [AddMonoidWithOne R] (r : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (i : Fin n) : upperParabolicMatrix r B i i = 1 := by
  simp [show ¬(i.1 < r ∧ r ≤ i.1) from fun h ↦ Nat.lt_irrefl i.1 (Nat.lt_of_lt_of_le h.1 h.2)]

/-- Every `upperParabolicMatrix r B` is upper triangular (`j < i → M i j = 0`). -/
theorem upperParabolicMatrix_isUpperTriangular [AddMonoidWithOne R] (r : ℕ)
    (B : Matrix (Fin n) (Fin n) R) : (upperParabolicMatrix r B).IsUpperTriangular :=
  fun i j hij ↦ by
    have hlt : j < i := hij
    rw [upperParabolicMatrix_apply, Matrix.one_apply_ne (ne_of_gt hlt)]
    simp [show ¬(i.1 < r ∧ r ≤ j.1) by omega]

/-- Group law `u_r(B₁) * u_r(B₂) = u_r(B₁ + B₂)` for upper-block parabolic unipotent matrices. -/
theorem upperParabolicMatrix_mul [Semiring R] (r : ℕ) (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    upperParabolicMatrix r B₁ * upperParabolicMatrix r B₂ = upperParabolicMatrix r (B₁ + B₂) := by
  rw [upperParabolicMatrix_eq_one_add_nilpotent r B₁,
    upperParabolicMatrix_eq_one_add_nilpotent r B₂,
    upperParabolicMatrix_eq_one_add_nilpotent r (B₁ + B₂),
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    upperParabolicNilpotent_mul_eq_zero, add_zero, add_assoc,
    add_comm (upperParabolicNilpotent r B₂), upperParabolicNilpotent_add]

/-- Right inverse identity `u_r(B) * u_r(-B) = 1`. -/
theorem upperParabolicMatrix_mul_neg [Ring R] (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    upperParabolicMatrix r B * upperParabolicMatrix r (-B) = 1 := by
  rw [upperParabolicMatrix_mul, add_neg_cancel, upperParabolicMatrix_zero]

/-- Left inverse identity `u_r(-B) * u_r(B) = 1`. -/
theorem upperParabolicMatrix_neg_mul [Ring R] (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    upperParabolicMatrix r (-B) * upperParabolicMatrix r B = 1 := by
  rw [upperParabolicMatrix_mul, neg_add_cancel, upperParabolicMatrix_zero]

/-- Right-column annihilation: if columns `j < r` of `γ` vanish,
`γ * upperParabolicMatrix r B = γ`. -/
theorem mul_upperParabolicMatrix_eq_self [Semiring R] (r : ℕ) (γ B : Matrix (Fin n) (Fin n) R)
    (hγ : ∀ i (j : Fin n), j.1 < r → γ i j = 0) : γ * upperParabolicMatrix r B = γ := by
  rw [upperParabolicMatrix_eq_one_add_nilpotent, Matrix.mul_add, Matrix.mul_one]
  suffices hnil : γ * upperParabolicNilpotent r B = 0 by rw [hnil, add_zero]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 < r
  · rw [hγ i k hk, zero_mul]
  · simp [hk]

/-- Left-row annihilation: if rows `r ≤ i` of `γ` vanish, `upperParabolicMatrix r B * γ = γ`. -/
theorem upperParabolicMatrix_mul_eq_self [Semiring R] (r : ℕ) (γ B : Matrix (Fin n) (Fin n) R)
    (hγ : ∀ (i : Fin n) j, r ≤ i.1 → γ i j = 0) : upperParabolicMatrix r B * γ = γ := by
  rw [upperParabolicMatrix_eq_one_add_nilpotent, Matrix.add_mul, Matrix.one_mul]
  suffices hnil : upperParabolicNilpotent r B * γ = 0 by rw [hnil, add_zero]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : r ≤ k.1
  · rw [hγ k j hk, mul_zero]
  · simp [hk]

end ParabolicNilpotent

section ParabolicSubgroup
variable {n r : ℕ} {R : Type*} [CommRing R]

/-- Every `upperParabolicMatrix r B` over a commutative ring has determinant `1`. -/
theorem det_upperParabolicMatrix (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    (upperParabolicMatrix r B).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (upperParabolicMatrix_isUpperTriangular r B)]
  exact Finset.prod_eq_one fun i _ ↦ upperParabolicMatrix_diag r B i

/-- Bundled element `u_r(B)` in `GL (Fin n) R` with explicit inverse `u_r(-B)`. -/
def upperParabolicGL (r : ℕ) (B : Matrix (Fin n) (Fin n) R) : GL (Fin n) R :=
  ⟨upperParabolicMatrix r B, upperParabolicMatrix r (-B),
    upperParabolicMatrix_mul_neg r B, upperParabolicMatrix_neg_mul r B⟩

/-- Definitional unfolding of the underlying matrix of `upperParabolicGL`. -/
theorem upperParabolicGL_def (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    (upperParabolicGL r B).val = upperParabolicMatrix r B := rfl

/-- Coercion from `upperParabolicGL r B` to `Matrix (Fin n) (Fin n) R`. -/
theorem coe_upperParabolicGL (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    (upperParabolicGL r B : Matrix (Fin n) (Fin n) R) = upperParabolicMatrix r B := rfl

/-- Underlying matrix of the group inverse `(upperParabolicGL r B)⁻¹`. -/
theorem coe_inv_upperParabolicGL (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    ((upperParabolicGL r B)⁻¹ : GL (Fin n) R).val = upperParabolicMatrix r (-B) := rfl

/-- At `B = 0`, `upperParabolicGL r 0 = 1`. -/
@[scoped simp]
theorem upperParabolicGL_zero (r : ℕ) : upperParabolicGL r (0 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp [coe_upperParabolicGL]

/-- Homomorphism law for `upperParabolicGL` on matrix addition. -/
theorem upperParabolicGL_add (r : ℕ) (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    upperParabolicGL r (B₁ + B₂) = upperParabolicGL r B₁ * upperParabolicGL r B₂ :=
  Units.ext <| by
    rw [Units.val_mul, coe_upperParabolicGL, coe_upperParabolicGL, coe_upperParabolicGL,
      upperParabolicMatrix_mul]

/-- Inversion law `upperParabolicGL r (-B) = (upperParabolicGL r B)⁻¹`. -/
theorem upperParabolicGL_neg (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    upperParabolicGL r (-B) = (upperParabolicGL r B)⁻¹ := Units.ext rfl

/-- Any two `(r, n - r)`-upper-block unipotent elements in `GL (Fin n) R` commute. -/
theorem upperParabolicGL_comm (r : ℕ) (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    upperParabolicGL r B₁ * upperParabolicGL r B₂ =
      upperParabolicGL r B₂ * upperParabolicGL r B₁ := by
  rw [← upperParabolicGL_add, ← upperParabolicGL_add, add_comm]

/-- Vector-parameterized `(n - 1, 1)` last-column upper unipotent element in `GL (Fin n) R`. -/
def upperUnipotentGL (v : Fin n → R) : GL (Fin n) R :=
  upperParabolicGL (n - 1) (Matrix.of fun i _ ↦ v i)

/-- Definitional unfolding of `upperUnipotentGL`. -/
theorem upperUnipotentGL_def (v : Fin n → R) :
    upperUnipotentGL v = upperParabolicGL (n - 1) (Matrix.of fun i _ ↦ v i) := rfl

/-- Underlying matrix of `upperUnipotentGL v`. -/
theorem coe_upperUnipotentGL (v : Fin n → R) :
    (upperUnipotentGL v : Matrix (Fin n) (Fin n) R) =
      upperParabolicMatrix (n - 1) (Matrix.of fun i _ ↦ v i) := rfl

/-- The `(0, n - 1)` corner root transvection `I_n + t E_{0, n - 1}` in `GL (Fin n) R`. -/
def cornerUnipotentGL (hn : 2 ≤ n) (t : R) : GL (Fin n) R :=
  upperParabolicGL 1
    (Matrix.of fun i j ↦ if i = ⟨0, by omega⟩ ∧ j = ⟨n - 1, by omega⟩ then t else 0)

/-- Definitional unfolding of `cornerUnipotentGL`. -/
theorem cornerUnipotentGL_def (hn : 2 ≤ n) (t : R) :
    cornerUnipotentGL hn t =
      upperParabolicGL 1
        (Matrix.of fun i j ↦ if i = ⟨0, by omega⟩ ∧ j = ⟨n - 1, by omega⟩ then t else 0) := rfl

end ParabolicSubgroup

/-- The `(r, n - r)`-upper-block parabolic unipotent radical subgroup $U_{r, n - r}(R)$. -/
def parabolicUnipotentSubgroup (n r : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {u : GL (Fin n) R | ∃ B : Matrix (Fin n) (Fin n) R, u = upperParabolicGL r B}
  one_mem' := ⟨0, (upperParabolicGL_zero r).symm⟩
  mul_mem' := by
    rintro _ _ ⟨B₁, rfl⟩ ⟨B₂, rfl⟩
    exact ⟨B₁ + B₂, (upperParabolicGL_add r B₁ B₂).symm⟩
  inv_mem' := by
    rintro _ ⟨B, rfl⟩
    exact ⟨-B, (upperParabolicGL_neg r B).symm⟩

/-- Definitional unfolding of the carrier of `parabolicUnipotentSubgroup`. -/
theorem parabolicUnipotentSubgroup_def (n r : ℕ) (R : Type*) [CommRing R] :
    (parabolicUnipotentSubgroup n r R : Set (GL (Fin n) R)) =
      {u : GL (Fin n) R | ∃ B : Matrix (Fin n) (Fin n) R, u = upperParabolicGL r B} := rfl

/-- The `(n - 1, 1)` last-column upper unipotent subgroup $U_{n - 1, 1}(R) \le \mathrm{GL}_n(R)$. -/
def lastColUnipotentSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) :=
  parabolicUnipotentSubgroup n (n - 1) R

/-- Definitional unfolding of `lastColUnipotentSubgroup`. -/
theorem lastColUnipotentSubgroup_def (n : ℕ) (R : Type*) [CommRing R] :
    lastColUnipotentSubgroup n R = parabolicUnipotentSubgroup n (n - 1) R := rfl

section ParabolicSubgroupProps
variable {n r : ℕ} {R : Type*} [CommRing R]

/-- Membership characterization for `parabolicUnipotentSubgroup`. -/
theorem mem_parabolicUnipotentSubgroup_iff {u : GL (Fin n) R} :
    u ∈ parabolicUnipotentSubgroup n r R ↔
      ∃ B : Matrix (Fin n) (Fin n) R, u = upperParabolicGL r B := Iff.rfl

/-- Every `upperParabolicGL r B` belongs to `parabolicUnipotentSubgroup n r R`. -/
theorem upperParabolicGL_mem_parabolicUnipotentSubgroup (r : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    upperParabolicGL r B ∈ parabolicUnipotentSubgroup n r R := ⟨B, rfl⟩

/-- Membership characterization for `lastColUnipotentSubgroup`. -/
theorem mem_lastColUnipotentSubgroup_iff {u : GL (Fin n) R} :
    u ∈ lastColUnipotentSubgroup n R ↔
      ∃ B : Matrix (Fin n) (Fin n) R, u = upperParabolicGL (n - 1) B := Iff.rfl

/-- Entrywise characterization of `parabolicUnipotentSubgroup n r R`. -/
theorem mem_parabolicUnipotentSubgroup_iff_entries {u : GL (Fin n) R} :
    u ∈ parabolicUnipotentSubgroup n r R ↔
      ∀ i j : Fin n, ¬(i.1 < r ∧ r ≤ j.1) → u.1 i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  constructor
  · rintro ⟨B, rfl⟩ i j hij
    simp [coe_upperParabolicGL, hij]
  · intro h
    refine ⟨u.1, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    rw [coe_upperParabolicGL, upperParabolicMatrix_apply]
    by_cases hij : i.1 < r ∧ r ≤ j.1
    · have hne : i ≠ j := fun heq ↦ by
        have hv := congrArg Fin.val heq
        omega
      rw [Matrix.one_apply_ne hne]
      simp [hij.1, hij.2]
    · simp [hij, h i j hij]

end ParabolicSubgroupProps

/-- Explicit bijection between the `r × (n - r)` upper-right block of entries over `R` and
`parabolicUnipotentSubgroup n r R`. -/
def parabolicUnipotentBlockEquiv (n r : ℕ) (R : Type*) [CommRing R] :
    ({i : Fin n // i.1 < r} → {j : Fin n // r ≤ j.1} → R) ≃
      parabolicUnipotentSubgroup n r R where
  toFun M := ⟨upperParabolicGL r (Matrix.of fun i j ↦
      if hi : i.1 < r then if hj : r ≤ j.1 then M ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0),
    upperParabolicGL_mem_parabolicUnipotentSubgroup r _⟩
  invFun u i j := u.1.1 i.1 j.1
  left_inv M := funext fun i ↦ funext fun j ↦ by
    have hne : i.1 ≠ j.1 := fun heq ↦ by
      have hv := congrArg Fin.val heq
      have hi := i.2
      have hj := j.2
      omega
    simp [coe_upperParabolicGL, Matrix.one_apply_ne hne, i.2, j.2]
  right_inv u := Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
    have hu := (mem_parabolicUnipotentSubgroup_iff_entries.mp u.2) i j
    rw [coe_upperParabolicGL, upperParabolicMatrix_apply]
    by_cases hij : i.1 < r ∧ r ≤ j.1
    · have hne : i ≠ j := fun heq ↦ by
        have hv := congrArg Fin.val heq
        omega
      rw [Matrix.one_apply_ne hne]
      simp [hij.1, hij.2]
    · simp [hij, hu hij]

/-- Computable `Fintype` structure on `parabolicUnipotentSubgroup n r R` from its block
bijection. -/
scoped instance instFintypeParabolicUnipotentSubgroup (n r : ℕ) (R : Type*) [CommRing R]
    [Fintype R] : Fintype (parabolicUnipotentSubgroup n r R) :=
  Fintype.ofEquiv _ (parabolicUnipotentBlockEquiv n r R)

/-- Over a finite commutative ring `R`, for `r ≤ n`, `parabolicUnipotentSubgroup n r R` has
cardinality `|R| ^ (r * (n - r))`. -/
theorem card_parabolicUnipotentSubgroup {n r : ℕ} (R : Type*) [CommRing R] [Fintype R]
    (hr : r ≤ n) :
    Fintype.card (parabolicUnipotentSubgroup n r R) = Fintype.card R ^ (r * (n - r)) := by
  have hleft : Fintype.card {i : Fin n // i.1 < r} = r :=
    (Fintype.card_congr {
      toFun := fun k : Fin r ↦ ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩, k.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).symm.trans (Fintype.card_fin r)
  have hright : Fintype.card {j : Fin n // r ≤ j.1} = n - r :=
    (Fintype.card_congr {
      toFun := fun k : Fin (n - r) ↦ ⟨⟨r + k.1, by omega⟩, Nat.le_add_right _ _⟩
      invFun := fun j ↦ ⟨j.1.1 - r, by omega⟩
      left_inv := fun k ↦ Fin.ext (Nat.add_sub_cancel_left r k.1)
      right_inv := fun j ↦ Subtype.ext (Fin.ext (Nat.add_sub_of_le j.2)) }).symm.trans
      (Fintype.card_fin (n - r))
  rw [← Fintype.card_congr (parabolicUnipotentBlockEquiv n r R), Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, hleft, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, hright, ← pow_mul, mul_comm]

section ParabolicSubgroupAnnihilate
variable {n r : ℕ} {R : Type*} [CommRing R]

/-- For `2 ≤ n` and `1 ≤ r < n`, `cornerUnipotentGL hn t ∈ parabolicUnipotentSubgroup n r R`. -/
theorem cornerUnipotentGL_mem_parabolicUnipotentSubgroup (hn : 2 ≤ n) (hr₁ : 1 ≤ r) (hr₂ : r < n)
    (t : R) : cornerUnipotentGL hn t ∈ parabolicUnipotentSubgroup n r R := by
  rw [mem_parabolicUnipotentSubgroup_iff_entries]
  intro i j hij
  rw [cornerUnipotentGL_def, coe_upperParabolicGL, upperParabolicMatrix_apply]
  by_cases h1 : i.1 < 1 ∧ 1 ≤ j.1
  · have hnot : ¬(i = ⟨0, by omega⟩ ∧ j = ⟨n - 1, by omega⟩) := by
      rintro ⟨hi0, hjn⟩
      have hi_val : i.1 = 0 := congrArg Fin.val hi0
      have hj_val : j.1 = n - 1 := congrArg Fin.val hjn
      exact hij ⟨by omega, by omega⟩
    simp only [h1.1, h1.2, and_self, ↓reduceIte, Matrix.of_apply, hnot, add_zero]
  · simp only [h1, ↓reduceIte, add_zero]

/-- Whenever `t ≠ 0` and `2 ≤ n`, `cornerUnipotentGL hn t ≠ 1`. -/
theorem cornerUnipotentGL_ne_one (hn : 2 ≤ n) {t : R} (ht : t ≠ 0) :
    cornerUnipotentGL hn t ≠ 1 := by
  intro heq
  have hentry := congrArg (fun g : GL (Fin n) R ↦ g.val ⟨0, by omega⟩ ⟨n - 1, by omega⟩) heq
  change (cornerUnipotentGL hn t).val ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
    (1 : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ at hentry
  rw [cornerUnipotentGL_def, upperParabolicGL_def, upperParabolicMatrix_apply] at hentry
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hcond : (0 : ℕ) < 1 ∧ 1 ≤ n - 1 := ⟨by omega, by omega⟩
  simp only [Matrix.one_apply_ne hne, hcond.1, hcond.2, and_self, ↓reduceIte, Matrix.of_apply,
    zero_add] at hentry
  exact ht hentry

/-- Over any nontrivial commutative ring `R`, every proper `parabolicUnipotentSubgroup n r R`
(`1 ≤ r < n`) contains a non-identity element. -/
theorem exists_ne_one_mem_parabolicUnipotentSubgroup [Nontrivial R] (hr₁ : 1 ≤ r) (hr₂ : r < n) :
    ∃ u ∈ parabolicUnipotentSubgroup n r R, u ≠ 1 :=
  ⟨cornerUnipotentGL (by omega) 1,
    cornerUnipotentGL_mem_parabolicUnipotentSubgroup (by omega) hr₁ hr₂ 1,
    cornerUnipotentGL_ne_one (by omega) one_ne_zero⟩

/-- Right-column annihilation for `parabolicUnipotentSubgroup`. -/
theorem mul_parabolicUnipotent_eq_self (γ : Matrix (Fin n) (Fin n) R)
    (hγ : ∀ i (j : Fin n), j.1 < r → γ i j = 0) {u : GL (Fin n) R}
    (hu : u ∈ parabolicUnipotentSubgroup n r R) : γ * u.1 = γ := by
  rcases hu with ⟨B, rfl⟩
  exact mul_upperParabolicMatrix_eq_self r γ B hγ

/-- Left-row annihilation for `parabolicUnipotentSubgroup`. -/
theorem parabolicUnipotent_mul_eq_self (γ : Matrix (Fin n) (Fin n) R)
    (hγ : ∀ (i : Fin n) j, r ≤ i.1 → γ i j = 0) {u : GL (Fin n) R}
    (hu : u ∈ parabolicUnipotentSubgroup n r R) : u.1 * γ = γ := by
  rcases hu with ⟨B, rfl⟩
  exact upperParabolicMatrix_mul_eq_self r γ B hγ

/-- Right annihilation of `0` by `parabolicUnipotentSubgroup n r R`. -/
theorem zero_mul_parabolicUnipotent {u : GL (Fin n) R}
    (hu : u ∈ parabolicUnipotentSubgroup n r R) : (0 : Matrix (Fin n) (Fin n) R) * u.1 = 0 :=
  mul_parabolicUnipotent_eq_self 0 (fun _ _ _ ↦ rfl) hu

/-- Left annihilation of `0` by `parabolicUnipotentSubgroup n r R`. -/
theorem parabolicUnipotent_mul_zero {u : GL (Fin n) R}
    (hu : u ∈ parabolicUnipotentSubgroup n r R) : u.1 * (0 : Matrix (Fin n) (Fin n) R) = 0 :=
  parabolicUnipotent_mul_eq_self 0 (fun _ _ _ ↦ rfl) hu

end ParabolicSubgroupAnnihilate

/-! ### 2. Godement–Jacquet Singular Stabilizer Theorem Over an Arbitrary Field -/

section SingularStabilizer
variable {n : ℕ} {F : Type*} [Field F]

private def colPivotMat (i₀ : Fin n) (v : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ if j = i₀ then v i else (1 : Matrix (Fin n) (Fin n) F) i j

private def colPivotInvMat (i₀ : Fin n) (v : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if j = i₀ then if i = i₀ then (v i₀)⁻¹ else -(v i * (v i₀)⁻¹)
    else (1 : Matrix (Fin n) (Fin n) F) i j

private lemma colPivotMat_mul_inv (i₀ : Fin n) (v : Fin n → F) (hv : v i₀ ≠ 0) :
    colPivotMat i₀ v * colPivotInvMat i₀ v = 1 := Matrix.ext fun i k ↦ by
  rw [Matrix.mul_apply]
  by_cases hk : k = i₀
  · subst hk
    by_cases hi : i = k
    · subst hi
      rw [Finset.sum_eq_single i]
      · simp [colPivotMat, colPivotInvMat, hv]
      · exact fun j _ hj ↦ by simp [colPivotMat, hj, Matrix.one_apply_ne (Ne.symm hj)]
      · exact fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
        Finset.sum_eq_zero fun x hx ↦ by
          have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
          have hxk : x ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [colPivotMat, hxk, Matrix.one_apply_ne (Ne.symm hxi)], add_zero]
      simp [colPivotMat, colPivotInvMat, hi]
  · rw [Finset.sum_eq_single k]
    · simp [colPivotMat, colPivotInvMat, hk]
    · exact fun j _ hj ↦ by simp [colPivotInvMat, hk, Matrix.one_apply_ne hj]
    · exact fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem

private lemma colPivotInvMat_mul (i₀ : Fin n) (v : Fin n → F) (hv : v i₀ ≠ 0) :
    colPivotInvMat i₀ v * colPivotMat i₀ v = 1 := Matrix.ext fun i k ↦ by
  rw [Matrix.mul_apply]
  by_cases hk : k = i₀
  · subst hk
    by_cases hi : i = k
    · subst hi
      rw [Finset.sum_eq_single i]
      · simp [colPivotMat, colPivotInvMat, hv]
      · exact fun j _ hj ↦ by simp [colPivotInvMat, hj, Matrix.one_apply_ne (Ne.symm hj)]
      · exact fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
        Finset.sum_eq_zero fun x hx ↦ by
          have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
          have hxk : x ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [colPivotInvMat, hxk, Matrix.one_apply_ne (Ne.symm hxi)], add_zero]
      simp only [colPivotMat, colPivotInvMat, hi, ↓reduceIte, Matrix.of_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne hi, one_mul, neg_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]
      exact neg_add_cancel (v i)
  · rw [Finset.sum_eq_single k]
    · simp [colPivotMat, colPivotInvMat, hk]
    · exact fun j _ hj ↦ by simp [colPivotMat, hk, Matrix.one_apply_ne hj]
    · exact fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem

/-- Over any field `F`, any nonzero vector `v : Fin n → F` can be placed in column `c` of some
`h : GL (Fin n) F`. -/
theorem exists_col_eq_of_ne_zero {v : Fin n → F} (hv : v ≠ 0) (c : Fin n) :
    ∃ h : GL (Fin n) F, ∀ i : Fin n, h.1 i c = v i := by
  classical
  have hex : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hv (funext hzero)
  rcases hex with ⟨i₀, hi₀⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ c
  have hmul₁ : (colPivotMat i₀ v).submatrix id σ * (colPivotInvMat i₀ v).submatrix σ id = 1 :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.mul_apply]
      change ∑ k : Fin n, colPivotMat i₀ v i (σ k) * colPivotInvMat i₀ v (σ k) j = _
      rw [Equiv.sum_comp σ fun k ↦ colPivotMat i₀ v i k * colPivotInvMat i₀ v k j,
        ← Matrix.mul_apply, colPivotMat_mul_inv i₀ v hi₀]
  have hmul₂ : (colPivotInvMat i₀ v).submatrix σ id * (colPivotMat i₀ v).submatrix id σ = 1 :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.mul_apply]
      change ∑ k : Fin n, colPivotInvMat i₀ v (σ i) k * colPivotMat i₀ v k (σ j) = _
      rw [← Matrix.mul_apply, colPivotInvMat_mul i₀ v hi₀]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [Matrix.one_apply_ne (σ.injective.ne hij), Matrix.one_apply_ne hij]
  refine ⟨⟨_, _, hmul₁, hmul₂⟩, fun i ↦ ?_⟩
  change colPivotMat i₀ v i (Equiv.swap i₀ c c) = v i
  simp [colPivotMat]

/-- Over any field `F`, if `γ.det = 0`, then for every column index `c : Fin n` there exists
`h : GL (Fin n) F` annihilating column `c` of `γ * h.1`. -/
theorem exists_col_eq_zero_of_det_eq_zero {γ : Matrix (Fin n) (Fin n) F} (hdet : γ.det = 0)
    (c : Fin n) : ∃ h : GL (Fin n) F, ∀ i : Fin n, (γ * h.1) i c = 0 := by
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨h, hh⟩ := exists_col_eq_of_ne_zero hv_ne c
  refine ⟨h, fun i ↦ ?_⟩
  rw [Matrix.mul_apply, show (∑ k : Fin n, γ i k * h.1 k c) = (γ *ᵥ v) i by
    simp [Matrix.mulVec, dotProduct, hh], hv_ker, Pi.zero_apply]

/-- For `1 ≤ n` and `γ.det = 0`, some `h : GL (Fin n) F` annihilates column `0` of `γ * h.1`. -/
theorem exists_first_col_eq_zero_of_det_eq_zero (hn : 1 ≤ n) {γ : Matrix (Fin n) (Fin n) F}
    (hdet : γ.det = 0) : ∃ h : GL (Fin n) F, ∀ i : Fin n, (γ * h.1) i ⟨0, by omega⟩ = 0 :=
  exists_col_eq_zero_of_det_eq_zero hdet ⟨0, by omega⟩

/-- For `1 ≤ n` and `γ.det = 0`, some `h : GL (Fin n) F` annihilates column `n - 1` of `γ * h.1`. -/
theorem exists_last_col_eq_zero_of_det_eq_zero (hn : 1 ≤ n) {γ : Matrix (Fin n) (Fin n) F}
    (hdet : γ.det = 0) : ∃ h : GL (Fin n) F, ∀ i : Fin n, (γ * h.1) i ⟨n - 1, by omega⟩ = 0 :=
  exists_col_eq_zero_of_det_eq_zero hdet ⟨n - 1, by omega⟩

/-- For `1 ≤ n` and `γ.det = 0`, some `h : GL (Fin n) F` annihilates row `n - 1` of `h.1 * γ`. -/
theorem exists_last_row_eq_zero_of_det_eq_zero (hn : 1 ≤ n) {γ : Matrix (Fin n) (Fin n) F}
    (hdet : γ.det = 0) : ∃ h : GL (Fin n) F, ∀ j : Fin n, (h.1 * γ) ⟨n - 1, by omega⟩ j = 0 := by
  obtain ⟨k, hk⟩ := exists_last_col_eq_zero_of_det_eq_zero hn (γ.det_transpose.trans hdet)
  refine ⟨⟨k.1ᵀ, (k⁻¹ : GL (Fin n) F).valᵀ,
    by rw [← Matrix.transpose_mul, k.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, k.mul_inv, Matrix.transpose_one]⟩, fun j ↦ ?_⟩
  change (k.1ᵀ * γ) ⟨n - 1, by omega⟩ j = 0
  rw [show k.1ᵀ * γ = (γᵀ * k.1)ᵀ by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
    Matrix.transpose_apply]
  exact hk j

/-- **Godement–Jacquet Right Singular Stabilizer Theorem**: for `2 ≤ n` over any field `F`, every
singular matrix `γ` (`γ.det = 0`) is right-fixed by a nontrivial conjugate of $U_{1, n - 1}(F)$. -/
theorem exists_conj_unipotent_stabilizer_of_det_eq_zero (hn : 2 ≤ n)
    {γ : Matrix (Fin n) (Fin n) F} (hdet : γ.det = 0) :
    ∃ h : GL (Fin n) F,
      (∀ u ∈ parabolicUnipotentSubgroup n 1 F, γ * (h * u * h⁻¹).1 = γ) ∧
      ∃ w ∈ Subgroup.map (MulAut.conj h).toMonoidHom (parabolicUnipotentSubgroup n 1 F),
        w ≠ 1 := by
  obtain ⟨h, hh⟩ := exists_first_col_eq_zero_of_det_eq_zero (by omega) hdet
  refine ⟨h, fun u hu ↦ ?_, ?_⟩
  · have hcol : ∀ i (j : Fin n), j.1 < 1 → (γ * h.1) i j = 0 := fun i j hj ↦ by
      have hj_eq : j = ⟨0, by omega⟩ := Fin.ext <| by
        change j.1 = 0
        omega
      exact hj_eq ▸ hh i
    calc
      γ * (h * u * h⁻¹).1 = ((γ * h.1) * u.1) * (h⁻¹ : GL (Fin n) F).val := by
        simp [Units.val_mul, Matrix.mul_assoc]
      _ = (γ * h.1) * (h⁻¹ : GL (Fin n) F).val := by
        rw [mul_parabolicUnipotent_eq_self (γ * h.1) hcol hu]
      _ = γ := by rw [Matrix.mul_assoc, h.mul_inv, Matrix.mul_one]
  · obtain ⟨u₀, hu₀, hne⟩ :=
      exists_ne_one_mem_parabolicUnipotentSubgroup (R := F) (Nat.le_refl 1) hn
    exact ⟨MulAut.conj h u₀, Subgroup.mem_map_of_mem _ hu₀,
      fun hconj ↦ hne ((MulAut.conj h).injective (hconj.trans (map_one _).symm))⟩

/-- **Godement–Jacquet Left Singular Stabilizer Theorem**: for `2 ≤ n` over any field `F`, every
singular matrix `γ` (`γ.det = 0`) is left-fixed by a nontrivial conjugate of $U_{n - 1, 1}(F)$. -/
theorem exists_left_conj_unipotent_stabilizer_of_det_eq_zero (hn : 2 ≤ n)
    {γ : Matrix (Fin n) (Fin n) F} (hdet : γ.det = 0) :
    ∃ h : GL (Fin n) F,
      (∀ u ∈ parabolicUnipotentSubgroup n (n - 1) F, (h * u * h⁻¹).1 * γ = γ) ∧
      ∃ w ∈ Subgroup.map (MulAut.conj h).toMonoidHom (parabolicUnipotentSubgroup n (n - 1) F),
        w ≠ 1 := by
  obtain ⟨k, hk⟩ := exists_last_row_eq_zero_of_det_eq_zero (by omega) hdet
  refine ⟨k⁻¹, fun u hu ↦ ?_, ?_⟩
  · have hrow : ∀ (i : Fin n) j, n - 1 ≤ i.1 → (k.1 * γ) i j = 0 := fun i j hi ↦ by
      have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext <| by
        change i.1 = n - 1
        omega
      exact hi_eq ▸ hk j
    calc
      (k⁻¹ * u * k⁻¹⁻¹).1 * γ = (k⁻¹ : GL (Fin n) F).val * (u.1 * (k.1 * γ)) := by
        simp [Units.val_mul, Matrix.mul_assoc]
      _ = (k⁻¹ : GL (Fin n) F).val * (k.1 * γ) := by
        rw [parabolicUnipotent_mul_eq_self (k.1 * γ) hrow hu]
      _ = γ := by rw [← Matrix.mul_assoc, k.inv_mul, Matrix.one_mul]
  · obtain ⟨u₀, hu₀, hne⟩ :=
      exists_ne_one_mem_parabolicUnipotentSubgroup (n := n) (r := n - 1) (R := F)
        (by omega) (by omega)
    exact ⟨MulAut.conj k⁻¹ u₀, Subgroup.mem_map_of_mem _ hu₀,
      fun hconj ↦ hne ((MulAut.conj k⁻¹).injective (hconj.trans (map_one _).symm))⟩

end SingularStabilizer

/-! ### 3. Cuspidal Constant Terms, Coset Collapse, and Singular Boundary Annihilation -/

section CuspidalPredicate
variable {n : ℕ} {F : Type*} [Field F] [Fintype F]

/-- A function `β : GL (Fin n) F → ℂ` over a finite field `F` is *parabolic cuspidal* if its
unipotent constant term vanishes for every proper cut `1 ≤ r < n` and all `g₁, g₂`. -/
def IsParabolicCuspidal (β : GL (Fin n) F → ℂ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < n → ∀ g₁ g₂ : GL (Fin n) F,
    ∑ u : parabolicUnipotentSubgroup n r F, β (g₁ * u.1 * g₂) = 0

/-- Definitional unfolding of `IsParabolicCuspidal`. -/
theorem isParabolicCuspidal_def (β : GL (Fin n) F → ℂ) :
    IsParabolicCuspidal β =
      (∀ r : ℕ, 1 ≤ r → r < n → ∀ g₁ g₂ : GL (Fin n) F,
        ∑ u : parabolicUnipotentSubgroup n r F, β (g₁ * u.1 * g₂) = 0) := rfl

/-- Logical characterization of `IsParabolicCuspidal`. -/
@[scoped simp]
theorem isParabolicCuspidal_iff {β : GL (Fin n) F → ℂ} :
    IsParabolicCuspidal β ↔
      ∀ r : ℕ, 1 ≤ r → r < n → ∀ g₁ g₂ : GL (Fin n) F,
        ∑ u : parabolicUnipotentSubgroup n r F, β (g₁ * u.1 * g₂) = 0 := Iff.rfl

/-- The zero function on `GL (Fin n) F` is parabolic cuspidal. -/
theorem isParabolicCuspidal_zero : IsParabolicCuspidal (0 : GL (Fin n) F → ℂ) :=
  fun _ _ _ _ _ ↦ by simp

/-- Parabolic cuspidal functions are closed under pointwise addition. -/
theorem IsParabolicCuspidal.add {β₁ β₂ : GL (Fin n) F → ℂ} (h₁ : IsParabolicCuspidal β₁)
    (h₂ : IsParabolicCuspidal β₂) : IsParabolicCuspidal (β₁ + β₂) := fun r hr₁ hr₂ g₁ g₂ ↦ by
  simp [Pi.add_apply, Finset.sum_add_distrib, h₁ r hr₁ hr₂ g₁ g₂, h₂ r hr₁ hr₂ g₁ g₂]

/-- Parabolic cuspidal functions are closed under pointwise negation. -/
theorem IsParabolicCuspidal.neg {β : GL (Fin n) F → ℂ} (hβ : IsParabolicCuspidal β) :
    IsParabolicCuspidal (-β) := fun r hr₁ hr₂ g₁ g₂ ↦ by
  simp [Pi.neg_apply, Finset.sum_neg_distrib, hβ r hr₁ hr₂ g₁ g₂]

/-- Parabolic cuspidal functions are closed under pointwise subtraction. -/
theorem IsParabolicCuspidal.sub {β₁ β₂ : GL (Fin n) F → ℂ} (h₁ : IsParabolicCuspidal β₁)
    (h₂ : IsParabolicCuspidal β₂) : IsParabolicCuspidal (β₁ - β₂) :=
  sub_eq_add_neg β₁ β₂ ▸ h₁.add h₂.neg

/-- Parabolic cuspidal functions are closed under complex scalar multiplication. -/
theorem IsParabolicCuspidal.smul (c : ℂ) {β : GL (Fin n) F → ℂ} (hβ : IsParabolicCuspidal β) :
    IsParabolicCuspidal (c • β) := fun r hr₁ hr₂ g₁ g₂ ↦ by
  simp [Pi.smul_apply, ← Finset.mul_sum, hβ r hr₁ hr₂ g₁ g₂]

/-- Two-sided `GL (Fin n) F`-translation invariance of `IsParabolicCuspidal`. -/
theorem IsParabolicCuspidal.translate {β : GL (Fin n) F → ℂ} (hβ : IsParabolicCuspidal β)
    (a b : GL (Fin n) F) : IsParabolicCuspidal (fun g ↦ β (a * g * b)) := fun r hr₁ hr₂ g₁ g₂ ↦ by
  simp_rw [show ∀ u : parabolicUnipotentSubgroup n r F,
    a * (g₁ * u.1 * g₂) * b = (a * g₁) * u.1 * (g₂ * b) from fun _ ↦ by group]
  exact hβ r hr₁ hr₂ (a * g₁) (g₂ * b)

/-- Harish-Chandra representation criterion for matrix coefficients. -/
theorem isParabolicCuspidal_matrixCoeff_of_sum_eq_zero {d : ℕ} (ρ : GL (Fin n) F →* GL (Fin d) ℂ)
    (hρ : ∀ r : ℕ, 1 ≤ r → r < n → ∑ u : parabolicUnipotentSubgroup n r F, (ρ u.1).val = 0)
    (i₀ j₀ : Fin d) : IsParabolicCuspidal (fun g ↦ (ρ g).val i₀ j₀) := fun r hr₁ hr₂ g₁ g₂ ↦ by
  have hmat : ∑ u : parabolicUnipotentSubgroup n r F, (ρ (g₁ * u.1 * g₂)).val = 0 := by
    simp_rw [map_mul, Units.val_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hρ r hr₁ hr₂, Matrix.mul_zero, Matrix.zero_mul]
  have hentry := Matrix.sum_apply i₀ j₀ Finset.univ
    (fun u : parabolicUnipotentSubgroup n r F ↦ (ρ (g₁ * u.1 * g₂)).val)
  rw [hmat, Matrix.zero_apply] at hentry
  exact hentry.symm

/-- Harish-Chandra representation criterion for characters `g ↦ (ρ g).val.trace`. -/
theorem isParabolicCuspidal_trace_of_sum_eq_zero {d : ℕ} (ρ : GL (Fin n) F →* GL (Fin d) ℂ)
    (hρ : ∀ r : ℕ, 1 ≤ r → r < n → ∑ u : parabolicUnipotentSubgroup n r F, (ρ u.1).val = 0) :
    IsParabolicCuspidal (fun g ↦ (ρ g).val.trace) := fun r hr₁ hr₂ g₁ g₂ ↦ by
  simp only [Matrix.trace, Matrix.diag]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦
    isParabolicCuspidal_matrixCoeff_of_sum_eq_zero ρ hρ i i r hr₁ hr₂ g₁ g₂

end CuspidalPredicate

/-- The `ℂ`-submodule $\mathcal{A}_0(\mathrm{GL}_n(F))$ of parabolic cuspidal functions. -/
def cuspidalSubmodule (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Submodule ℂ (GL (Fin n) F → ℂ) where
  carrier := {β | IsParabolicCuspidal β}
  zero_mem' := isParabolicCuspidal_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hβ := hβ.smul c

/-- Definitional unfolding of the carrier of `cuspidalSubmodule`. -/
theorem cuspidalSubmodule_def (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (cuspidalSubmodule n F : Set (GL (Fin n) F → ℂ)) = {β | IsParabolicCuspidal β} := rfl

/-- Membership characterization for `cuspidalSubmodule`. -/
theorem mem_cuspidalSubmodule_iff {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {β : GL (Fin n) F → ℂ} : β ∈ cuspidalSubmodule n F ↔ IsParabolicCuspidal β := Iff.rfl

section CosetCollapse

/-- **Coset-Fiber Factorization Lemma** over `G ⧸ (h * U * h⁻¹)` for left-invariant `α`. -/
theorem sum_quotient_conj_stabilizer {G A : Type*} [Group G] [Fintype G] [CommRing A]
    (U : Subgroup G) (h : G)
    [Fintype (G ⧸ Subgroup.map (MulAut.conj h).toMonoidHom U)] [Fintype U]
    (α η : G → A) (hα : ∀ u : U, ∀ g : G, α ((h * u.1 * h⁻¹) * g) = α g) :
    ∑ g : G, α g * η g =
      ∑ q : G ⧸ Subgroup.map (MulAut.conj h).toMonoidHom U,
        α (Quotient.out q)⁻¹ *
          ∑ u : U, η ((h * u.1 * h⁻¹) * (Quotient.out q)⁻¹) := by
  let V : Subgroup G := Subgroup.map (MulAut.conj h).toMonoidHom U
  let φ : (G ⧸ V) × U → G := fun p ↦ (h * p.2.1 * h⁻¹) * (Quotient.out p.1)⁻¹
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ heq
      dsimp [φ] at heq
      have hinv : Quotient.out q₁ * (h * u₁.1⁻¹ * h⁻¹) =
          Quotient.out q₂ * (h * u₂.1⁻¹ * h⁻¹) := by
        simpa [mul_assoc] using congrArg Inv.inv heq
      have hv₁ : h * u₁.1⁻¹ * h⁻¹ ∈ V := ⟨u₁.1⁻¹, U.inv_mem u₁.2, by simp [MulAut.conj_apply]⟩
      have hv₂ : h * u₂.1⁻¹ * h⁻¹ ∈ V := ⟨u₂.1⁻¹, U.inv_mem u₂.2, by simp [MulAut.conj_apply]⟩
      have hq₁ : ((Quotient.out q₁ * (h * u₁.1⁻¹ * h⁻¹) : G) : G ⧸ V) = q₁ :=
        (QuotientGroup.eq.mpr (by simpa [mul_assoc] using V.inv_mem hv₁)).trans
          (Quotient.out_eq' q₁)
      have hq₂ : ((Quotient.out q₂ * (h * u₂.1⁻¹ * h⁻¹) : G) : G ⧸ V) = q₂ :=
        (QuotientGroup.eq.mpr (by simpa [mul_assoc] using V.inv_mem hv₂)).trans
          (Quotient.out_eq' q₂)
      have hqq : q₁ = q₂ := by rw [← hq₁, ← hq₂, hinv]
      subst hqq
      exact Prod.ext rfl
        (Subtype.ext (mul_left_cancel (mul_right_cancel (b := h⁻¹) (mul_right_cancel heq))))
    · intro g
      let q : G ⧸ V := ((g⁻¹ : G) : G ⧸ V)
      have hmem : g * Quotient.out q ∈ V := by
        simpa [_root_.mul_inv_rev] using V.inv_mem (QuotientGroup.eq.mp (Quotient.out_eq' q))
      rcases Subgroup.mem_map.mp hmem with ⟨u, hu, hu_eq⟩
      have hconj_eq : h * u * h⁻¹ = g * Quotient.out q := hu_eq
      refine ⟨⟨q, ⟨u, hu⟩⟩, ?_⟩
      dsimp [φ]
      rw [hconj_eq, mul_assoc, mul_inv_cancel, mul_one]
  rw [← Fintype.sum_bijective φ hbij (fun p ↦ α (φ p) * η (φ p)) (fun g ↦ α g * η g)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change α ((h * u.1 * h⁻¹) * (Quotient.out q)⁻¹) *
      η ((h * u.1 * h⁻¹) * (Quotient.out q)⁻¹) = _
  rw [hα u (Quotient.out q)⁻¹]

variable {n r : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Right Unipotent Stabilizer Collapse Lemma**. -/
theorem sum_mul_eq_zero_of_unipotent_stabilizer (hr₁ : 1 ≤ r) (hr₂ : r < n)
    {β : GL (Fin n) F → ℂ} (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ)
    (x h : GL (Fin n) F) (γ : Matrix (Fin n) (Fin n) F)
    (hstab : ∀ u ∈ parabolicUnipotentSubgroup n r F, γ * (h * u * h⁻¹).1 = γ) :
    ∑ g : GL (Fin n) F, Φ (γ * g.1) * β (g * x) = 0 := by
  classical
  rw [sum_quotient_conj_stabilizer (parabolicUnipotentSubgroup n r F) h
    (fun g ↦ Φ (γ * g.1)) (fun g ↦ β (g * x))]
  · refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hinner :
        ∑ u : parabolicUnipotentSubgroup n r F,
          β ((h * u.1 * h⁻¹) * (Quotient.out q)⁻¹ * x) = 0 := by
      simp_rw [show ∀ u : parabolicUnipotentSubgroup n r F,
        (h * u.1 * h⁻¹) * (Quotient.out q)⁻¹ * x =
          h * u.1 * (h⁻¹ * (Quotient.out q)⁻¹ * x) from fun _ ↦ by group]
      exact hβ r hr₁ hr₂ h (h⁻¹ * (Quotient.out q)⁻¹ * x)
    rw [hinner, mul_zero]
  · intro u g
    rw [Units.val_mul, ← Matrix.mul_assoc, hstab u.1 u.2]

/-- **Left Unipotent Stabilizer Collapse Lemma**. -/
theorem sum_left_mul_eq_zero_of_unipotent_stabilizer (hr₁ : 1 ≤ r) (hr₂ : r < n)
    {β : GL (Fin n) F → ℂ} (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ)
    (x h : GL (Fin n) F) (γ : Matrix (Fin n) (Fin n) F)
    (hstab : ∀ u ∈ parabolicUnipotentSubgroup n r F, (h * u * h⁻¹).1 * γ = γ) :
    ∑ g : GL (Fin n) F, Φ (g.1 * γ) * β (x * g) = 0 := by
  classical
  rw [← Equiv.sum_comp (Equiv.inv (GL (Fin n) F))]
  simp_rw [Equiv.inv_apply]
  have hinv_stab :
      ∀ u : parabolicUnipotentSubgroup n r F, ∀ g : GL (Fin n) F,
        Φ (((h * u.1 * h⁻¹ * g)⁻¹ : GL (Fin n) F).val * γ) =
          Φ ((g⁻¹ : GL (Fin n) F).val * γ) := fun u g ↦ by
    have hgroup : (h * u.1 * h⁻¹ * g)⁻¹ =
        g⁻¹ * (h * (u⁻¹ : parabolicUnipotentSubgroup n r F).1 * h⁻¹) := by
      rw [Subgroup.coe_inv]
      group
    rw [hgroup, Units.val_mul, Matrix.mul_assoc, hstab (u⁻¹).1 (Subgroup.inv_mem _ u.2)]
  rw [sum_quotient_conj_stabilizer (parabolicUnipotentSubgroup n r F) h
    (fun g ↦ Φ ((g⁻¹ : GL (Fin n) F).val * γ)) (fun g ↦ β (x * g⁻¹)) hinv_stab]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hinner :
      ∑ u : parabolicUnipotentSubgroup n r F,
        β (x * ((h * u.1 * h⁻¹) * (Quotient.out q)⁻¹)⁻¹) = 0 := by
    rw [← Equiv.sum_comp (Equiv.inv (parabolicUnipotentSubgroup n r F))]
    simp_rw [show ∀ u : parabolicUnipotentSubgroup n r F,
      x * ((h * ((Equiv.inv _) u).1 * h⁻¹) * (Quotient.out q)⁻¹)⁻¹ =
        (x * Quotient.out q * h) * u.1 * h⁻¹ from fun u ↦ by
          rw [Equiv.inv_apply, Subgroup.coe_inv]
          group]
    exact hβ r hr₁ hr₂ (x * Quotient.out q * h) h⁻¹
  rw [hinner, mul_zero]

/-- **Godement–Jacquet Right Singular Matrix Annihilation** for `γ.det = 0` (`2 ≤ n`). -/
theorem sum_mul_eq_zero_of_det_eq_zero_of_cuspidal (hn : 2 ≤ n) {β : GL (Fin n) F → ℂ}
    (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ) (x : GL (Fin n) F)
    {γ : Matrix (Fin n) (Fin n) F} (hdet : γ.det = 0) :
    ∑ g : GL (Fin n) F, Φ (γ * g.1) * β (g * x) = 0 := by
  obtain ⟨h, hstab, _⟩ := exists_conj_unipotent_stabilizer_of_det_eq_zero hn hdet
  exact sum_mul_eq_zero_of_unipotent_stabilizer (Nat.le_refl 1) hn hβ Φ x h γ hstab

/-- **Godement–Jacquet Left Singular Matrix Annihilation** for `γ.det = 0` (`2 ≤ n`). -/
theorem sum_left_mul_eq_zero_of_det_eq_zero_of_cuspidal (hn : 2 ≤ n) {β : GL (Fin n) F → ℂ}
    (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ) (x : GL (Fin n) F)
    {γ : Matrix (Fin n) (Fin n) F} (hdet : γ.det = 0) :
    ∑ g : GL (Fin n) F, Φ (g.1 * γ) * β (x * g) = 0 := by
  obtain ⟨h, hstab, _⟩ := exists_left_conj_unipotent_stabilizer_of_det_eq_zero hn hdet
  exact sum_left_mul_eq_zero_of_unipotent_stabilizer (by omega) (by omega) hβ Φ x h γ hstab

/-- At `γ = 0` for `2 ≤ n`, the origin boundary term `Φ 0 * ∑ g, β (g * x)` vanishes. -/
theorem sum_zero_matrix_eq_zero_of_cuspidal (hn : 2 ≤ n) {β : GL (Fin n) F → ℂ}
    (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ) (x : GL (Fin n) F) :
    Φ 0 * ∑ g : GL (Fin n) F, β (g * x) = 0 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simpa [Matrix.zero_mul, ← Finset.mul_sum] using
    sum_mul_eq_zero_of_det_eq_zero_of_cuspidal hn hβ Φ x Matrix.det_zero

/-- For `2 ≤ n`, every parabolic cuspidal `β` has total sum `0` over `GL (Fin n) F`. -/
theorem sum_gl_eq_zero_of_cuspidal (hn : 2 ≤ n) {β : GL (Fin n) F → ℂ}
    (hβ : IsParabolicCuspidal β) : ∑ g : GL (Fin n) F, β g = 0 := by
  simpa using sum_zero_matrix_eq_zero_of_cuspidal hn hβ (fun _ ↦ 1) 1

/-- Summing over `{γ ∈ M_n(F) | γ.det = 0}` yields `0` for `2 ≤ n` and cuspidal `β`. -/
theorem sum_singular_matrices_eq_zero_of_cuspidal (hn : 2 ≤ n) {β : GL (Fin n) F → ℂ}
    (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ) (x : GL (Fin n) F) :
    ∑ γ ∈ Finset.univ.filter (fun γ : Matrix (Fin n) (Fin n) F ↦ γ.det = 0),
      (∑ g : GL (Fin n) F, Φ (γ * g.1) * β (g * x)) = 0 :=
  Finset.sum_eq_zero fun _ hγ ↦
    sum_mul_eq_zero_of_det_eq_zero_of_cuspidal hn hβ Φ x (Finset.mem_filter.mp hγ).2

/-- Dual left singular-locus vanishing over `{γ ∈ M_n(F) | γ.det = 0}` for `2 ≤ n`. -/
theorem sum_left_singular_matrices_eq_zero_of_cuspidal (hn : 2 ≤ n) {β : GL (Fin n) F → ℂ}
    (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ) (x : GL (Fin n) F) :
    ∑ γ ∈ Finset.univ.filter (fun γ : Matrix (Fin n) (Fin n) F ↦ γ.det = 0),
      (∑ g : GL (Fin n) F, Φ (g.1 * γ) * β (x * g)) = 0 :=
  Finset.sum_eq_zero fun _ hγ ↦
    sum_left_mul_eq_zero_of_det_eq_zero_of_cuspidal hn hβ Φ x (Finset.mem_filter.mp hγ).2

private lemma sum_matrix_eq_sum_gl_of_det_zero (f : Matrix (Fin n) (Fin n) F → ℂ)
    (hsing : ∑ γ ∈ Finset.univ.filter (fun γ : Matrix (Fin n) (Fin n) F ↦ γ.det = 0), f γ = 0) :
    ∑ γ : Matrix (Fin n) (Fin n) F, f γ = ∑ γ : GL (Fin n) F, f γ.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun γ : Matrix (Fin n) (Fin n) F ↦ γ.det = 0) f, hsing, zero_add]
  refine Finset.sum_bij (fun (γ : Matrix (Fin n) (Fin n) F) hγ ↦
    Matrix.GeneralLinearGroup.mkOfDetNeZero γ (Finset.mem_filter.mp hγ).2) ?_ ?_ ?_ ?_
  · exact fun _ _ ↦ Finset.mem_univ _
  · exact fun _ _ _ _ heq ↦ congrArg Units.val heq
  · exact fun g _ ↦ ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.det.ne_zero⟩, Units.ext rfl⟩
  · exact fun _ _ ↦ rfl

/-- **Godement–Jacquet Full Matrix-to-$\mathrm{GL}_n$ Collapse Theorem** (`2 ≤ n`). -/
theorem sum_matrix_eq_sum_gl_of_cuspidal (hn : 2 ≤ n) {β : GL (Fin n) F → ℂ}
    (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ) (x : GL (Fin n) F) :
    ∑ γ : Matrix (Fin n) (Fin n) F, (∑ g : GL (Fin n) F, Φ (γ * g.1) * β (g * x)) =
      ∑ γ : GL (Fin n) F, (∑ g : GL (Fin n) F, Φ (γ.1 * g.1) * β (g * x)) :=
  sum_matrix_eq_sum_gl_of_det_zero _ (sum_singular_matrices_eq_zero_of_cuspidal hn hβ Φ x)

/-- Dual left-action full matrix-to-`GL (Fin n) F` collapse theorem (`2 ≤ n`). -/
theorem sum_left_matrix_eq_sum_gl_of_cuspidal (hn : 2 ≤ n) {β : GL (Fin n) F → ℂ}
    (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ) (x : GL (Fin n) F) :
    ∑ γ : Matrix (Fin n) (Fin n) F, (∑ g : GL (Fin n) F, Φ (g.1 * γ) * β (x * g)) =
      ∑ γ : GL (Fin n) F, (∑ g : GL (Fin n) F, Φ (g.1 * γ.1) * β (x * g)) :=
  sum_matrix_eq_sum_gl_of_det_zero _ (sum_left_singular_matrices_eq_zero_of_cuspidal hn hβ Φ x)

/-- Fubini-interchanged Godement–Jacquet Poisson-summation collapse form on `GL (Fin n) F`. -/
theorem sum_gl_sum_matrix_eq_sum_gl_of_cuspidal (hn : 2 ≤ n) {β : GL (Fin n) F → ℂ}
    (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ) (x : GL (Fin n) F) :
    ∑ g : GL (Fin n) F, (∑ γ : Matrix (Fin n) (Fin n) F, Φ (γ * g.1)) * β (g * x) =
      ∑ g : GL (Fin n) F, (∑ γ : GL (Fin n) F, Φ (γ.1 * g.1)) * β (g * x) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, sum_matrix_eq_sum_gl_of_cuspidal hn hβ Φ x, Finset.sum_comm]

/-- Left-action Fubini-interchanged Godement–Jacquet Poisson-summation collapse form. -/
theorem sum_left_gl_sum_matrix_eq_sum_gl_of_cuspidal (hn : 2 ≤ n) {β : GL (Fin n) F → ℂ}
    (hβ : IsParabolicCuspidal β) (Φ : Matrix (Fin n) (Fin n) F → ℂ) (x : GL (Fin n) F) :
    ∑ g : GL (Fin n) F, (∑ γ : Matrix (Fin n) (Fin n) F, Φ (g.1 * γ)) * β (x * g) =
      ∑ g : GL (Fin n) F, (∑ γ : GL (Fin n) F, Φ (g.1 * γ.1)) * β (x * g) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, sum_left_matrix_eq_sum_gl_of_cuspidal hn hβ Φ x, Finset.sum_comm]

end CosetCollapse

/-! ### 4. Concrete Non-Abelian `n = 2` and `n = 3` Cuspidal Witnesses and Sharpness -/

section ConcreteWitnesses

private lemma fin2_ind {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i
  · exact h0
  · exact h1

private lemma fin3_ind {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private def mulTwo (A B : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ A i 0 * B 0 j + A i 1 * B 1 j

private lemma mulTwo_eq (A B : Matrix (Fin 2) (Fin 2) (ZMod 3)) : mulTwo A B = A * B :=
  Matrix.ext fun i j ↦ (Fin.sum_univ_two fun k ↦ A i k * B k j).symm

private def detTwo (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : ZMod 3 :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

private lemma detTwo_eq (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : detTwo M = M.det :=
  (Matrix.det_fin_two M).symm

private def glTwoF3FastInt (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : ℤ :=
  if detTwo M = 1 then (if mulTwo (mulTwo M M) (mulTwo M M) = 1 then 2 else -1) else 0

/-- Integer-valued degree-`2` cuspidal character on `GL (Fin 2) (ZMod 3)` (order `48`). -/
def glTwoF3CuspidalInt (g : GL (Fin 2) (ZMod 3)) : ℤ :=
  if g.1.det = 1 then if g ^ 4 = 1 then 2 else -1 else 0

/-- Definitional unfolding of `glTwoF3CuspidalInt`. -/
theorem glTwoF3CuspidalInt_def (g : GL (Fin 2) (ZMod 3)) :
    glTwoF3CuspidalInt g = if g.1.det = 1 then (if g ^ 4 = 1 then 2 else -1) else 0 := rfl

private lemma glTwoF3CuspidalInt_eq_fast (g : GL (Fin 2) (ZMod 3)) :
    glTwoF3CuspidalInt g = glTwoF3FastInt g.1 := by
  have hpow : g ^ 4 = 1 ↔ mulTwo (mulTwo g.1 g.1) (mulTwo g.1 g.1) = 1 := by
    rw [mulTwo_eq, mulTwo_eq, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      show g.1 ^ 4 = (g.1 * g.1) * (g.1 * g.1) by simp [pow_succ, pow_zero, Matrix.mul_assoc]]
  simp only [glTwoF3CuspidalInt, glTwoF3FastInt, detTwo_eq, hpow]

/-- Complex-valued degree-`2` cuspidal character on the non-abelian group `GL (Fin 2) (ZMod 3)`. -/
def glTwoF3CuspidalCoeff (g : GL (Fin 2) (ZMod 3)) : ℂ := (glTwoF3CuspidalInt g : ℂ)

/-- Definitional unfolding of `glTwoF3CuspidalCoeff`. -/
theorem glTwoF3CuspidalCoeff_def (g : GL (Fin 2) (ZMod 3)) :
    glTwoF3CuspidalCoeff g = (glTwoF3CuspidalInt g : ℂ) := rfl

/-- At `1 ∈ GL (Fin 2) (ZMod 3)`, `glTwoF3CuspidalCoeff 1 = 2`. -/
@[scoped simp]
theorem glTwoF3CuspidalCoeff_one : glTwoF3CuspidalCoeff 1 = 2 := by
  simp [glTwoF3CuspidalCoeff, glTwoF3CuspidalInt]

/-- Non-vanishing at `1`: `glTwoF3CuspidalCoeff 1 ≠ 0`. -/
theorem glTwoF3CuspidalCoeff_one_ne_zero : glTwoF3CuspidalCoeff 1 ≠ 0 := by
  rw [glTwoF3CuspidalCoeff_one]
  norm_num

/-- `glTwoF3CuspidalCoeff` is nonzero on `GL (Fin 2) (ZMod 3)`. -/
theorem glTwoF3CuspidalCoeff_ne_zero : glTwoF3CuspidalCoeff ≠ 0 :=
  fun h ↦ glTwoF3CuspidalCoeff_one_ne_zero (congrFun h 1)

/-- Conjugation invariance of `glTwoF3CuspidalCoeff` on `GL (Fin 2) (ZMod 3)`. -/
theorem glTwoF3CuspidalCoeff_conj (x g : GL (Fin 2) (ZMod 3)) :
    glTwoF3CuspidalCoeff (x * g * x⁻¹) = glTwoF3CuspidalCoeff g := by
  have hdet : (x * g * x⁻¹).1.det = g.1.det := by
    change ((Matrix.GeneralLinearGroup.det (x * g * x⁻¹) : (ZMod 3)ˣ) : ZMod 3) =
      ((Matrix.GeneralLinearGroup.det g : (ZMod 3)ˣ) : ZMod 3)
    congr 1
    rw [map_mul, map_mul, map_inv, mul_comm (Matrix.GeneralLinearGroup.det x),
      mul_assoc, mul_inv_cancel, mul_one]
  have hpow : (x * g * x⁻¹) ^ 4 = 1 ↔ g ^ 4 = 1 := by
    rw [← MulAut.conj_apply, ← map_pow]
    exact ⟨fun h ↦ (MulAut.conj x).injective (h.trans (map_one _).symm),
      fun h ↦ by rw [h, map_one]⟩
  simp only [glTwoF3CuspidalCoeff, glTwoF3CuspidalInt, hdet, hpow]

/-- Explicit non-commuting elements witnessing that `GL (Fin 2) (ZMod 3)` is non-abelian. -/
theorem exists_mul_ne_comm_gl_two_zmod_three :
    ∃ x y : GL (Fin 2) (ZMod 3), x * y ≠ y * x := by
  let x : GL (Fin 2) (ZMod 3) := upperParabolicGL 1 (Matrix.of fun _ _ ↦ 1)
  let A : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    Matrix.of fun i j ↦ if i = j then 1 else if i.1 = 1 ∧ j.1 = 0 then 1 else 0
  let Ainv : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    Matrix.of fun i j ↦ if i = j then 1 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0
  have hmul₁ : mulTwo A Ainv = 1 := by decide
  have hmul₂ : mulTwo Ainv A = 1 := by decide
  rw [mulTwo_eq] at hmul₁ hmul₂
  refine ⟨x, ⟨A, Ainv, hmul₁, hmul₂⟩, fun hcomm ↦ ?_⟩
  have hentry : (mulTwo x.1 A) 0 0 = (mulTwo A x.1) 0 0 := by
    rw [mulTwo_eq, mulTwo_eq]
    exact congrArg (fun g : GL (Fin 2) (ZMod 3) ↦ g.1 0 0) hcomm
  revert hentry
  decide

private lemma sum_glTwoF3FastInt_eq_zero :
    ∀ a b c d : ZMod 3,
      let M : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
        Matrix.of fun i j ↦
          if i.1 = 0 then (if j.1 = 0 then a else b) else (if j.1 = 0 then c else d)
      detTwo M ≠ 0 →
        glTwoF3FastInt (mulTwo (upperParabolicMatrix 1 (Matrix.of fun _ _ ↦ 0)) M) +
          glTwoF3FastInt (mulTwo (upperParabolicMatrix 1 (Matrix.of fun _ _ ↦ 1)) M) +
          glTwoF3FastInt (mulTwo (upperParabolicMatrix 1 (Matrix.of fun _ _ ↦ 2)) M) = 0 := by
  decide

/-- `glTwoF3CuspidalCoeff` satisfies `IsParabolicCuspidal` on `GL (Fin 2) (ZMod 3)`. -/
theorem isParabolicCuspidal_glTwoF3CuspidalCoeff :
    IsParabolicCuspidal glTwoF3CuspidalCoeff := by
  intro r hr₁ hr₂ g₁ g₂
  have hr : r = 1 := by omega
  subst hr
  simp_rw [show ∀ u : parabolicUnipotentSubgroup 2 1 (ZMod 3),
    glTwoF3CuspidalCoeff (g₁ * u.1 * g₂) = glTwoF3CuspidalCoeff (u.1 * (g₂ * g₁)) from fun u ↦ by
      rw [show g₁ * u.1 * g₂ = g₁ * (u.1 * (g₂ * g₁)) * g₁⁻¹ by group, glTwoF3CuspidalCoeff_conj]]
  let e₀ : Fin 3 ≃ ({i : Fin 2 // i.1 < 1} → {j : Fin 2 // 1 ≤ j.1} → ZMod 3) :=
    { toFun := fun t _ _ ↦ (t.1 : ZMod 3)
      invFun := fun M ↦ ⟨(M ⟨0, by decide⟩ ⟨1, by decide⟩).val,
        (M ⟨0, by decide⟩ ⟨1, by decide⟩).val_lt⟩
      left_inv := fin3_ind (by decide) (by decide) (by decide)
      right_inv := fun M ↦ funext fun ⟨i, hi⟩ ↦ funext fun ⟨j, hj⟩ ↦ by
        have hi0 : i = 0 := Fin.ext (by omega)
        have hj1 : j = 1 := Fin.ext (by omega)
        subst hi0 hj1
        exact ZMod.natCast_zmod_val (M ⟨0, hi⟩ ⟨1, hj⟩) }
  let e := e₀.trans (parabolicUnipotentBlockEquiv 2 1 (ZMod 3))
  rw [← Equiv.sum_comp e, Fin.sum_univ_three]
  let y : GL (Fin 2) (ZMod 3) := g₂ * g₁
  have hy_eq : y.1 = Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then y.1 0 0 else y.1 0 1)
      else (if j.1 = 0 then y.1 1 0 else y.1 1 1) :=
    Matrix.ext <| fin2_ind (fin2_ind rfl rfl) (fin2_ind rfl rfl)
  have hterm : ∀ t : Fin 3, glTwoF3CuspidalCoeff ((e t).1 * y) =
      (glTwoF3FastInt
        (mulTwo (upperParabolicMatrix 1 (Matrix.of fun _ _ ↦ (t.1 : ZMod 3))) y.1) : ℂ) := by
    intro t
    have he_mat : (e t).1.1 = upperParabolicMatrix 1 (Matrix.of fun _ _ ↦ (t.1 : ZMod 3)) := by
      revert t
      decide
    rw [glTwoF3CuspidalCoeff_def, glTwoF3CuspidalInt_eq_fast, mulTwo_eq, Units.val_mul, he_mat]
  rw [hterm 0, hterm 1, hterm 2, ← Int.cast_add, ← Int.cast_add]
  have hspec := sum_glTwoF3FastInt_eq_zero (y.1 0 0) (y.1 0 1) (y.1 1 0) (y.1 1 1)
  dsimp only at hspec
  rw [← hy_eq] at hspec
  have hz := hspec (detTwo_eq y.1 ▸ y.det.ne_zero)
  change ((glTwoF3FastInt (mulTwo (upperParabolicMatrix 1 (Matrix.of fun _ _ ↦ 0)) y.1) +
      glTwoF3FastInt (mulTwo (upperParabolicMatrix 1 (Matrix.of fun _ _ ↦ 1)) y.1) +
      glTwoF3FastInt (mulTwo (upperParabolicMatrix 1 (Matrix.of fun _ _ ↦ 2)) y.1) : ℤ) : ℂ) = 0
  rw [hz, Int.cast_zero]

/-- Concrete instantiation of the `M_2 → GL_2` collapse theorem for `glTwoF3CuspidalCoeff`. -/
theorem sum_matrix_eq_sum_gl_glTwoF3CuspidalCoeff
    (Φ : Matrix (Fin 2) (Fin 2) (ZMod 3) → ℂ) (x : GL (Fin 2) (ZMod 3)) :
    ∑ γ : Matrix (Fin 2) (Fin 2) (ZMod 3),
      (∑ g : GL (Fin 2) (ZMod 3), Φ (γ * g.1) * glTwoF3CuspidalCoeff (g * x)) =
    ∑ γ : GL (Fin 2) (ZMod 3),
      (∑ g : GL (Fin 2) (ZMod 3), Φ (γ.1 * g.1) * glTwoF3CuspidalCoeff (g * x)) :=
  sum_matrix_eq_sum_gl_of_cuspidal (Nat.le_refl 2) isParabolicCuspidal_glTwoF3CuspidalCoeff Φ x

private def mulThree (A B : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

private lemma mulThree_eq (A B : Matrix (Fin 3) (Fin 3) (ZMod 2)) : mulThree A B = A * B :=
  Matrix.ext fun i j ↦ (Fin.sum_univ_three fun k ↦ A i k * B k j).symm

private def detThree (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : ZMod 2 :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
    M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private lemma detThree_eq (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : detThree M = M.det := by
  rw [Matrix.det_fin_three]
  dsimp [detThree]
  ring

private def glThreeF2FastInt (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : ℤ :=
  if M = 1 then 6
  else
    let M2 := mulThree M M
    if M2 = 1 then -2 else if mulThree M2 M = 1 then 0 else if mulThree M2 M2 = 1 then 2 else -1

/-- Integer-valued sum $\chi_{\mathrm{cusp}} + \overline{\chi_{\mathrm{cusp}}}$ of the conjugate
degree-`3` cuspidal characters on `GL (Fin 3) (ZMod 2)` (order `168`). -/
def glThreeF2CuspidalTwoInt (g : GL (Fin 3) (ZMod 2)) : ℤ :=
  if g = 1 then 6 else if g ^ 2 = 1 then -2 else if g ^ 3 = 1 then 0
  else if g ^ 4 = 1 then 2 else -1

/-- Definitional unfolding of `glThreeF2CuspidalTwoInt`. -/
theorem glThreeF2CuspidalTwoInt_def (g : GL (Fin 3) (ZMod 2)) :
    glThreeF2CuspidalTwoInt g =
      if g = 1 then 6 else if g ^ 2 = 1 then -2 else if g ^ 3 = 1 then 0
      else if g ^ 4 = 1 then 2 else -1 := rfl

private lemma glThreeF2CuspidalTwoInt_eq_fast (g : GL (Fin 3) (ZMod 2)) :
    glThreeF2CuspidalTwoInt g = glThreeF2FastInt g.1 := by
  have h1 : g = 1 ↔ g.1 = 1 := Units.ext_iff
  have h2 : g ^ 2 = 1 ↔ mulThree g.1 g.1 = 1 := by
    rw [mulThree_eq, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, sq]
  have h3 : g ^ 3 = 1 ↔ mulThree (mulThree g.1 g.1) g.1 = 1 := by
    rw [mulThree_eq, mulThree_eq, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      show g.1 ^ 3 = (g.1 * g.1) * g.1 by simp [pow_succ, pow_zero, Matrix.mul_assoc]]
  have h4 : g ^ 4 = 1 ↔ mulThree (mulThree g.1 g.1) (mulThree g.1 g.1) = 1 := by
    rw [mulThree_eq, mulThree_eq, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      show g.1 ^ 4 = (g.1 * g.1) * (g.1 * g.1) by simp [pow_succ, pow_zero, Matrix.mul_assoc]]
  simp only [glThreeF2CuspidalTwoInt, glThreeF2FastInt, h1, h2, h3, h4]

/-- Real part $\frac{1}{2}(\chi_{\mathrm{cusp}} + \overline{\chi_{\mathrm{cusp}}})$ of the
degree-`3` cuspidal character on the simple group `GL (Fin 3) (ZMod 2)` (order `168`). -/
noncomputable def glThreeF2CuspidalCoeff (g : GL (Fin 3) (ZMod 2)) : ℂ :=
  (glThreeF2CuspidalTwoInt g : ℂ) / 2

/-- Definitional unfolding of `glThreeF2CuspidalCoeff`. -/
theorem glThreeF2CuspidalCoeff_def (g : GL (Fin 3) (ZMod 2)) :
    glThreeF2CuspidalCoeff g = (glThreeF2CuspidalTwoInt g : ℂ) / 2 := rfl

/-- At `1 ∈ GL (Fin 3) (ZMod 2)`, `glThreeF2CuspidalCoeff 1 = 3`. -/
@[scoped simp]
theorem glThreeF2CuspidalCoeff_one : glThreeF2CuspidalCoeff 1 = 3 := by
  rw [glThreeF2CuspidalCoeff_def]
  simp [glThreeF2CuspidalTwoInt]
  norm_num

/-- Non-vanishing at `1`: `glThreeF2CuspidalCoeff 1 ≠ 0`. -/
theorem glThreeF2CuspidalCoeff_one_ne_zero : glThreeF2CuspidalCoeff 1 ≠ 0 := by
  rw [glThreeF2CuspidalCoeff_one]
  norm_num

/-- `glThreeF2CuspidalCoeff` is nonzero on `GL (Fin 3) (ZMod 2)`. -/
theorem glThreeF2CuspidalCoeff_ne_zero : glThreeF2CuspidalCoeff ≠ 0 :=
  fun h ↦ glThreeF2CuspidalCoeff_one_ne_zero (congrFun h 1)

/-- Conjugation invariance of `glThreeF2CuspidalCoeff` on `GL (Fin 3) (ZMod 2)`. -/
theorem glThreeF2CuspidalCoeff_conj (x g : GL (Fin 3) (ZMod 2)) :
    glThreeF2CuspidalCoeff (x * g * x⁻¹) = glThreeF2CuspidalCoeff g := by
  have hpow : ∀ k : ℕ, (x * g * x⁻¹) ^ k = 1 ↔ g ^ k = 1 := fun k ↦ by
    rw [← MulAut.conj_apply, ← map_pow]
    exact ⟨fun h ↦ (MulAut.conj x).injective (h.trans (map_one _).symm),
      fun h ↦ by rw [h, map_one]⟩
  have h1 : x * g * x⁻¹ = 1 ↔ g = 1 := by
    have hp := hpow 1
    rwa [pow_one, pow_one] at hp
  simp only [glThreeF2CuspidalCoeff, glThreeF2CuspidalTwoInt, h1, hpow 2, hpow 3, hpow 4]

/-- Explicit non-commuting elements witnessing that `GL (Fin 3) (ZMod 2)` is non-abelian. -/
theorem exists_mul_ne_comm_gl_three_zmod_two :
    ∃ x y : GL (Fin 3) (ZMod 2), x * y ≠ y * x := by
  let x : GL (Fin 3) (ZMod 2) :=
    upperParabolicGL 1 (Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0)
  let y : GL (Fin 3) (ZMod 2) :=
    upperParabolicGL 2 (Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 2 then 1 else 0)
  refine ⟨x, y, fun hcomm ↦ ?_⟩
  have hentry : (mulThree x.1 y.1) 0 2 = (mulThree y.1 x.1) 0 2 := by
    rw [mulThree_eq, mulThree_eq]
    exact congrArg (fun g : GL (Fin 3) (ZMod 2) ↦ g.1 0 2) hcomm
  revert hentry
  decide

private def u12Mat (b₁ b₂ : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  upperParabolicMatrix 1
    (Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then b₁ else if i.1 = 0 ∧ j.1 = 2 then b₂ else 0)

private def u21Mat (c₀ c₁ : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  upperParabolicMatrix 2
    (Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 2 then c₀ else if i.1 = 1 ∧ j.1 = 2 then c₁ else 0)

private def u21GL (c₀ c₁ : ZMod 2) : GL (Fin 3) (ZMod 2) :=
  upperParabolicGL 2
    (Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 2 then c₀ else if i.1 = 1 ∧ j.1 = 2 then c₁ else 0)

private def mkThreeMat (a₀ a₁ x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => a₀ | 1, 0 => a₁ | _, 0 => x₀
    | 0, 1 => x₁ | 1, 1 => x₂ | _, 1 => x₃
    | 0, _ => x₄ | 1, _ => x₅ | _, _ => x₆

private def sumFastU12 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : ℤ :=
  glThreeF2FastInt (mulThree (u12Mat 0 0) M) + glThreeF2FastInt (mulThree (u12Mat 0 1) M) +
    glThreeF2FastInt (mulThree (u12Mat 1 0) M) + glThreeF2FastInt (mulThree (u12Mat 1 1) M)

private def sumFastU21 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) : ℤ :=
  glThreeF2FastInt (mulThree (u21Mat 0 0) M) + glThreeF2FastInt (mulThree (u21Mat 0 1) M) +
    glThreeF2FastInt (mulThree (u21Mat 1 0) M) + glThreeF2FastInt (mulThree (u21Mat 1 1) M)

private lemma sum_u12_00 : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2,
    detThree (mkThreeMat 0 0 x₀ x₁ x₂ x₃ x₄ x₅ x₆) ≠ 0 →
      sumFastU12 (mkThreeMat 0 0 x₀ x₁ x₂ x₃ x₄ x₅ x₆) = 0 := by decide

private lemma sum_u12_01 : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2,
    detThree (mkThreeMat 0 1 x₀ x₁ x₂ x₃ x₄ x₅ x₆) ≠ 0 →
      sumFastU12 (mkThreeMat 0 1 x₀ x₁ x₂ x₃ x₄ x₅ x₆) = 0 := by decide

private lemma sum_u12_10 : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2,
    detThree (mkThreeMat 1 0 x₀ x₁ x₂ x₃ x₄ x₅ x₆) ≠ 0 →
      sumFastU12 (mkThreeMat 1 0 x₀ x₁ x₂ x₃ x₄ x₅ x₆) = 0 := by decide

private lemma sum_u12_11 : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2,
    detThree (mkThreeMat 1 1 x₀ x₁ x₂ x₃ x₄ x₅ x₆) ≠ 0 →
      sumFastU12 (mkThreeMat 1 1 x₀ x₁ x₂ x₃ x₄ x₅ x₆) = 0 := by decide

private lemma sum_u21_00 : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2,
    detThree (mkThreeMat 0 0 x₀ x₁ x₂ x₃ x₄ x₅ x₆) ≠ 0 →
      sumFastU21 (mkThreeMat 0 0 x₀ x₁ x₂ x₃ x₄ x₅ x₆) = 0 := by decide

private lemma sum_u21_01 : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2,
    detThree (mkThreeMat 0 1 x₀ x₁ x₂ x₃ x₄ x₅ x₆) ≠ 0 →
      sumFastU21 (mkThreeMat 0 1 x₀ x₁ x₂ x₃ x₄ x₅ x₆) = 0 := by decide

private lemma sum_u21_10 : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2,
    detThree (mkThreeMat 1 0 x₀ x₁ x₂ x₃ x₄ x₅ x₆) ≠ 0 →
      sumFastU21 (mkThreeMat 1 0 x₀ x₁ x₂ x₃ x₄ x₅ x₆) = 0 := by decide

private lemma sum_u21_11 : ∀ x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2,
    detThree (mkThreeMat 1 1 x₀ x₁ x₂ x₃ x₄ x₅ x₆) ≠ 0 →
      sumFastU21 (mkThreeMat 1 1 x₀ x₁ x₂ x₃ x₄ x₅ x₆) = 0 := by decide

private lemma mkThreeMat_self (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    mkThreeMat (M 0 0) (M 1 0) (M 2 0) (M 0 1) (M 1 1) (M 2 1) (M 0 2) (M 1 2) (M 2 2) = M :=
  Matrix.ext <| fin3_ind (fin3_ind rfl rfl rfl) (fin3_ind rfl rfl rfl) (fin3_ind rfl rfl rfl)

private lemma four_half_sum_eq_zero {a b c d : ℤ} (h : a + b + c + d = 0) :
    (a : ℂ) / 2 + ((b : ℂ) / 2 + ((c : ℂ) / 2 + (d : ℂ) / 2)) = 0 := by
  have hcast : ((a + b + c + d : ℤ) : ℂ) / 2 =
      (a : ℂ) / 2 + ((b : ℂ) / 2 + ((c : ℂ) / 2 + (d : ℂ) / 2)) := by
    push_cast
    ring
  rw [← hcast, h, Int.cast_zero, zero_div]

/-- `glThreeF2CuspidalCoeff` satisfies `IsParabolicCuspidal` across both maximal parabolics `r = 1`
and `r = 2` of the simple group `GL (Fin 3) (ZMod 2)`. -/
theorem isParabolicCuspidal_glThreeF2CuspidalCoeff :
    IsParabolicCuspidal glThreeF2CuspidalCoeff := by
  intro r hr₁ hr₂ g₁ g₂
  simp_rw [show ∀ u : parabolicUnipotentSubgroup 3 r (ZMod 2),
    glThreeF2CuspidalCoeff (g₁ * u.1 * g₂) =
      glThreeF2CuspidalCoeff (u.1 * (g₂ * g₁)) from fun u ↦ by
        rw [show g₁ * u.1 * g₂ = g₁ * (u.1 * (g₂ * g₁)) * g₁⁻¹ by group,
          glThreeF2CuspidalCoeff_conj]]
  let y : GL (Fin 3) (ZMod 2) := g₂ * g₁
  have hy_mk := mkThreeMat_self y.1
  have hdet : detThree y.1 ≠ 0 := detThree_eq y.1 ▸ y.det.ne_zero
  rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
  · let e₀ : Fin 2 × Fin 2 ≃ ({i : Fin 3 // i.1 < 1} → {j : Fin 3 // 1 ≤ j.1} → ZMod 2) :=
      { toFun := fun p _ j ↦ if j.1.1 = 1 then (p.1.1 : ZMod 2) else (p.2.1 : ZMod 2)
        invFun := fun M ↦ (⟨(M ⟨0, by decide⟩ ⟨1, by decide⟩).val,
            (M ⟨0, by decide⟩ ⟨1, by decide⟩).val_lt⟩,
          ⟨(M ⟨0, by decide⟩ ⟨2, by decide⟩).val, (M ⟨0, by decide⟩ ⟨2, by decide⟩).val_lt⟩)
        left_inv := by decide
        right_inv := fun M ↦ funext fun ⟨i, hi⟩ ↦ funext fun ⟨j, hj⟩ ↦ by
          have hi0 : i = 0 := Fin.ext (by omega)
          subst hi0
          fin_cases j
          · exact absurd hj (by decide)
          · exact ZMod.natCast_zmod_val (M ⟨0, hi⟩ ⟨1, hj⟩)
          · exact ZMod.natCast_zmod_val (M ⟨0, hi⟩ ⟨2, hj⟩) }
    let e12 := e₀.trans (parabolicUnipotentBlockEquiv 3 1 (ZMod 2))
    rw [← Equiv.sum_comp e12, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have ht : ∀ a b : Fin 2, glThreeF2CuspidalCoeff ((e12 (a, b)).1 * y) =
        (glThreeF2FastInt (mulThree (u12Mat (a.1 : ZMod 2) (b.1 : ZMod 2)) y.1) : ℂ) / 2 := by
      intro a b
      have he_mat : (e12 (a, b)).1.1 = u12Mat (a.1 : ZMod 2) (b.1 : ZMod 2) := by
        revert a b
        decide
      rw [glThreeF2CuspidalCoeff_def, glThreeF2CuspidalTwoInt_eq_fast, mulThree_eq, Units.val_mul,
        he_mat]
    rw [ht 0 0, ht 0 1, ht 1 0, ht 1 1, add_assoc]
    refine four_half_sum_eq_zero ?_
    change sumFastU12 y.1 = 0
    rw [← hy_mk] at hdet ⊢
    generalize y.1 0 0 = a₀ at hdet ⊢
    generalize y.1 1 0 = a₁ at hdet ⊢
    fin_cases a₀
    · fin_cases a₁
      · exact sum_u12_00 _ _ _ _ _ _ _ hdet
      · exact sum_u12_01 _ _ _ _ _ _ _ hdet
    · fin_cases a₁
      · exact sum_u12_10 _ _ _ _ _ _ _ hdet
      · exact sum_u12_11 _ _ _ _ _ _ _ hdet
  · let e₀ : Fin 2 × Fin 2 ≃ ({i : Fin 3 // i.1 < 2} → {j : Fin 3 // 2 ≤ j.1} → ZMod 2) :=
      { toFun := fun p i _ ↦ if i.1.1 = 0 then (p.1.1 : ZMod 2) else (p.2.1 : ZMod 2)
        invFun := fun M ↦ (⟨(M ⟨0, by decide⟩ ⟨2, by decide⟩).val,
            (M ⟨0, by decide⟩ ⟨2, by decide⟩).val_lt⟩,
          ⟨(M ⟨1, by decide⟩ ⟨2, by decide⟩).val, (M ⟨1, by decide⟩ ⟨2, by decide⟩).val_lt⟩)
        left_inv := by decide
        right_inv := fun M ↦ funext fun ⟨i, hi⟩ ↦ funext fun ⟨j, hj⟩ ↦ by
          have hj2 : j = 2 := Fin.ext (by omega)
          subst hj2
          fin_cases i
          · exact ZMod.natCast_zmod_val (M ⟨0, hi⟩ ⟨2, hj⟩)
          · exact ZMod.natCast_zmod_val (M ⟨1, hi⟩ ⟨2, hj⟩)
          · exact absurd hi (by decide) }
    let e21 := e₀.trans (parabolicUnipotentBlockEquiv 3 2 (ZMod 2))
    rw [← Equiv.sum_comp e21, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have ht : ∀ a b : Fin 2, glThreeF2CuspidalCoeff ((e21 (a, b)).1 * y) =
        (glThreeF2FastInt (mulThree (u21Mat (a.1 : ZMod 2) (b.1 : ZMod 2)) y.1) : ℂ) / 2 := by
      intro a b
      have he_mat : (e21 (a, b)).1.1 = u21Mat (a.1 : ZMod 2) (b.1 : ZMod 2) := by
        revert a b
        decide
      rw [glThreeF2CuspidalCoeff_def, glThreeF2CuspidalTwoInt_eq_fast, mulThree_eq, Units.val_mul,
        he_mat]
    rw [ht 0 0, ht 0 1, ht 1 0, ht 1 1, add_assoc]
    refine four_half_sum_eq_zero ?_
    change sumFastU21 y.1 = 0
    rw [← hy_mk] at hdet ⊢
    generalize y.1 0 0 = a₀ at hdet ⊢
    generalize y.1 1 0 = a₁ at hdet ⊢
    fin_cases a₀
    · fin_cases a₁
      · exact sum_u21_00 _ _ _ _ _ _ _ hdet
      · exact sum_u21_01 _ _ _ _ _ _ _ hdet
    · fin_cases a₁
      · exact sum_u21_10 _ _ _ _ _ _ _ hdet
      · exact sum_u21_11 _ _ _ _ _ _ _ hdet

/-- Concrete instantiation of the `M_3 → GL_3` collapse theorem for `glThreeF2CuspidalCoeff`. -/
theorem sum_matrix_eq_sum_gl_glThreeF2CuspidalCoeff
    (Φ : Matrix (Fin 3) (Fin 3) (ZMod 2) → ℂ) (x : GL (Fin 3) (ZMod 2)) :
    ∑ γ : Matrix (Fin 3) (Fin 3) (ZMod 2),
      (∑ g : GL (Fin 3) (ZMod 2), Φ (γ * g.1) * glThreeF2CuspidalCoeff (g * x)) =
    ∑ γ : GL (Fin 3) (ZMod 2),
      (∑ g : GL (Fin 3) (ZMod 2), Φ (γ.1 * g.1) * glThreeF2CuspidalCoeff (g * x)) :=
  sum_matrix_eq_sum_gl_of_cuspidal (by omega) isParabolicCuspidal_glThreeF2CuspidalCoeff Φ x

/-- At `n = 1`, every `β : GL (Fin 1) F → ℂ` vacuously satisfies `IsParabolicCuspidal`. -/
theorem isParabolicCuspidal_fin_one {F : Type*} [Field F] [Fintype F]
    (β : GL (Fin 1) F → ℂ) : IsParabolicCuspidal β := fun _ _ _ ↦ by omega

/-- At `n = 1` over `ZMod 3`, `∑ g : GL (Fin 1) (ZMod 3), 1 = 2`. -/
theorem sum_gl_one_zmod_three_const_one :
    ∑ _g : GL (Fin 1) (ZMod 3), (1 : ℂ) = 2 := by
  have hcard : Fintype.card (GL (Fin 1) (ZMod 3)) = 2 := by decide
  simp [hcard]

/-- Sharpness of `2 ≤ n`: at `n = 1` over `ZMod 3` with `Φ = 1`, `β = 1`, the `M_1` sum (`6`)
differs from the `GL_1` sum (`4`). -/
theorem sum_matrix_ne_sum_gl_fin_one_zmod_three :
    (∑ _γ : Matrix (Fin 1) (Fin 1) (ZMod 3),
      ∑ _g : GL (Fin 1) (ZMod 3), (1 : ℂ) * (1 : ℂ)) ≠
    (∑ _γ : GL (Fin 1) (ZMod 3),
      ∑ _g : GL (Fin 1) (ZMod 3), (1 : ℂ) * (1 : ℂ)) := by
  have hmat : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 3)) = 3 := by decide
  have hgl : Fintype.card (GL (Fin 1) (ZMod 3)) = 2 := by decide
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmat, hgl]
  norm_num

/-- Sharpness of `IsParabolicCuspidal`: for `2 ≤ n`, constant `1` is not parabolic cuspidal. -/
theorem not_isParabolicCuspidal_const_one {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ n) : ¬IsParabolicCuspidal (fun _ : GL (Fin n) F ↦ (1 : ℂ)) := by
  intro hcusp
  have hsum := hcusp 1 (Nat.le_refl 1) hn 1 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hsum
  have hcard : (Finset.univ : Finset (parabolicUnipotentSubgroup n 1 F)).card =
      Fintype.card (parabolicUnipotentSubgroup n 1 F) := rfl
  rw [hcard] at hsum
  have hpos := Fintype.card_pos (α := parabolicUnipotentSubgroup n 1 F)
  omega

/-- At `n = 2` over `ZMod 3`, dropping `IsParabolicCuspidal` leaves a nonzero `γ = 0` sum. -/
theorem sum_zero_matrix_gl_two_zmod_three_const_one_ne_zero :
    ∑ _g : GL (Fin 2) (ZMod 3), (1 : ℂ) * (1 : ℂ) ≠ 0 := by
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.cast_ne_zero]
  exact Nat.pos_iff_ne_zero.mp (Fintype.card_pos (α := GL (Fin 2) (ZMod 3)))

/-- Rank-`2` singular diagonal matrix `diag(1, 1, 0)` in `M_3(ZMod 2)`. -/
def rankTwoDiagMat : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j ∧ i.1 < 2 then 1 else 0

/-- `rankTwoDiagMat` is singular (`det = 0`). -/
theorem det_rankTwoDiagMat : rankTwoDiagMat.det = 0 := by
  rw [← detThree_eq]
  decide

private lemma eq_of_ne_zero_zmod_two : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide

/-- Left–right parabolic duality witness at `n = 3`: `rankTwoDiagMat` has `det = 0`, yet no
conjugate of `parabolicUnipotentSubgroup 3 2 (ZMod 2)` fixes `rankTwoDiagMat` on the right. -/
theorem not_exists_right_conj_lastCol_stabilizer_rankTwoDiagMat :
    ¬∃ h : GL (Fin 3) (ZMod 2),
      ∀ u ∈ parabolicUnipotentSubgroup 3 2 (ZMod 2),
        rankTwoDiagMat * (h * u * h⁻¹).1 = rankTwoDiagMat := by
  rintro ⟨h, hstab⟩
  have hfixed : ∀ c₀ c₁ : ZMod 2,
      mulThree (mulThree rankTwoDiagMat h.1) (u21Mat c₀ c₁) = mulThree rankTwoDiagMat h.1 := by
    intro c₀ c₁
    rw [mulThree_eq, mulThree_eq]
    calc
      (rankTwoDiagMat * h.1) * u21Mat c₀ c₁
        = (rankTwoDiagMat * (h * u21GL c₀ c₁ * h⁻¹).1) * h.1 := by
            simp [u21GL, coe_upperParabolicGL, u21Mat, Units.val_mul, Matrix.mul_assoc]
      _ = rankTwoDiagMat * h.1 := by
            rw [hstab (u21GL c₀ c₁) (upperParabolicGL_mem_parabolicUnipotentSubgroup 2 _)]
  have h00 : h.1 0 0 = 0 := by
    simpa [mulThree, rankTwoDiagMat, u21Mat] using congrArg (fun M ↦ M 0 2) (hfixed 1 0)
  have h10 : h.1 1 0 = 0 := by
    simpa [mulThree, rankTwoDiagMat, u21Mat] using congrArg (fun M ↦ M 1 2) (hfixed 1 0)
  have h01 : h.1 0 1 = 0 := by
    simpa [mulThree, rankTwoDiagMat, u21Mat] using congrArg (fun M ↦ M 0 2) (hfixed 0 1)
  have h11 : h.1 1 1 = 0 := by
    simpa [mulThree, rankTwoDiagMat, u21Mat] using congrArg (fun M ↦ M 1 2) (hfixed 0 1)
  have h20 : h.1 2 0 ≠ 0 := fun hz ↦ h.det.ne_zero <|
    Matrix.det_eq_zero_of_column_eq_zero 0 (fin3_ind h00 h10 hz)
  have h21 : h.1 2 1 ≠ 0 := fun hz ↦ h.det.ne_zero <|
    Matrix.det_eq_zero_of_column_eq_zero 1 (fin3_ind h01 h11 hz)
  exact h.det.ne_zero <| Matrix.det_zero_of_column_eq (i := 0) (j := 1) (by decide)
    (fin3_ind (h00.trans h01.symm) (h10.trans h11.symm) (eq_of_ne_zero_zmod_two _ _ h20 h21))
end ConcreteWitnesses
end Automorphic.AdelicMatrixZeta
