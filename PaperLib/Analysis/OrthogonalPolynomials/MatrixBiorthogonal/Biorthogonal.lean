module

public import PaperLib.Analysis.OrthogonalPolynomials.MatrixBiorthogonal.GaussBorel
public import PaperLib.Analysis.OrthogonalPolynomials.MatrixBiorthogonal.MatrixPolynomials
public import PaperLib.Analysis.OrthogonalPolynomials.MatrixBiorthogonal.Sesquilinear
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Canonical Monic Biorthogonal Matrix Polynomials and Christoffel--Darboux Kernels

Biorthogonal matrix polynomial families associated with a quasidefinite matrix sesquilinear form
via block Gauss--Borel factorization: canonical monic families `biorthogonalPoly₁`,
`biorthogonalPoly₂`, invertible norm matrices `biorthogonalNorm`, biorthogonality and monomial
orthogonality, unique left-linear basis expansions, uniqueness of monic biorthogonal pairs, and
Christoffel--Darboux reproducing kernels.

All results are proved under standard Lean axioms.

## Main declarations

* `MatrixBiorthogonal.IsBiorthogonal`, `MatrixBiorthogonal.IsMonicBiorthogonal`,
  `MatrixBiorthogonal.biorthogonalPoly₁`, `MatrixBiorthogonal.biorthogonalPoly₂`,
  `MatrixBiorthogonal.biorthogonalNorm`, `MatrixBiorthogonal.biorthogonal_pair`,
  `MatrixBiorthogonal.expansion_biorthogonalPoly₁`,
  `MatrixBiorthogonal.expansion_biorthogonalPoly₂`,
  `MatrixBiorthogonal.eq_biorthogonalPoly_of_isMonicBiorthogonal`: canonical monic biorthogonal
  families, monomial orthogonality, unique left-linear basis expansions, and uniqueness.
* `MatrixBiorthogonal.cdKernelX`, `MatrixBiorthogonal.cdKernelYTranspose`,
  `MatrixBiorthogonal.cdKernelEval`, `MatrixBiorthogonal.reproducing_cdKernelX_sum`,
  `MatrixBiorthogonal.reproducing_cdKernelYTranspose_sum`,
  `MatrixBiorthogonal.reproducing_cdKernelX`,
  `MatrixBiorthogonal.reproducing_cdKernelYTranspose`: Christoffel--Darboux kernels and
  reproducing kernel projection identities.
-/

public section

noncomputable section

open Finset
open scoped Matrix

namespace MatrixBiorthogonal

/-! ### Biorthogonal matrix polynomials and canonical monic families -/

section Biorthogonal

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- A pair of matrix polynomial sequences `(P₁, P₂)` is biorthogonal with respect to `u` with
invertible norm matrices `H` if each `P₁ n, P₂ n` has degree `n` with invertible leading
coefficient and `u (P₁ n) (P₂ m) = δ_{n,m} H n`. -/
def IsBiorthogonal (u : MatrixSesquilinearForm ι K)
    (P₁ P₂ : ℕ → Polynomial (Matrix ι ι K)) (H : ℕ → Matrix ι ι K) : Prop :=
  (∀ n, (P₁ n).natDegree = n ∧ IsUnit (P₁ n).leadingCoeff) ∧
  (∀ n, (P₂ n).natDegree = n ∧ IsUnit (P₂ n).leadingCoeff) ∧
  (∀ n, IsUnit (H n)) ∧
  (∀ n m, u (P₁ n) (P₂ m) = if n = m then H n else 0)

/-- Defining formula for `IsBiorthogonal`. -/
theorem isBiorthogonal_def (u : MatrixSesquilinearForm ι K)
    (P₁ P₂ : ℕ → Polynomial (Matrix ι ι K)) (H : ℕ → Matrix ι ι K) :
    IsBiorthogonal u P₁ P₂ H =
      ((∀ n, (P₁ n).natDegree = n ∧ IsUnit (P₁ n).leadingCoeff) ∧
        (∀ n, (P₂ n).natDegree = n ∧ IsUnit (P₂ n).leadingCoeff) ∧
        (∀ n, IsUnit (H n)) ∧
        (∀ n m, u (P₁ n) (P₂ m) = if n = m then H n else 0)) := by
  rfl

/-- A pair of matrix polynomial sequences `(P₁, P₂)` is monic biorthogonal with respect to `u`
with invertible norm matrices `H` if each `P₁ n, P₂ n` is monic of degree `n` and
`u (P₁ n) (P₂ m) = δ_{n,m} H n`. -/
def IsMonicBiorthogonal (u : MatrixSesquilinearForm ι K)
    (P₁ P₂ : ℕ → Polynomial (Matrix ι ι K)) (H : ℕ → Matrix ι ι K) : Prop :=
  (∀ n, (P₁ n).Monic ∧ (P₁ n).natDegree = n) ∧
  (∀ n, (P₂ n).Monic ∧ (P₂ n).natDegree = n) ∧
  (∀ n, IsUnit (H n)) ∧
  (∀ n m, u (P₁ n) (P₂ m) = if n = m then H n else 0)

/-- Defining formula for `IsMonicBiorthogonal`. -/
theorem isMonicBiorthogonal_def (u : MatrixSesquilinearForm ι K)
    (P₁ P₂ : ℕ → Polynomial (Matrix ι ι K)) (H : ℕ → Matrix ι ι K) :
    IsMonicBiorthogonal u P₁ P₂ H =
      ((∀ n, (P₁ n).Monic ∧ (P₁ n).natDegree = n) ∧
        (∀ n, (P₂ n).Monic ∧ (P₂ n).natDegree = n) ∧
        (∀ n, IsUnit (H n)) ∧
        (∀ n m, u (P₁ n) (P₂ m) = if n = m then H n else 0)) := by
  rfl

/-- Every monic biorthogonal pair is biorthogonal. -/
theorem IsMonicBiorthogonal.isBiorthogonal {u : MatrixSesquilinearForm ι K}
    {P₁ P₂ : ℕ → Polynomial (Matrix ι ι K)} {H : ℕ → Matrix ι ι K}
    (h : IsMonicBiorthogonal u P₁ P₂ H) :
    IsBiorthogonal u P₁ P₂ H := by
  rcases h with ⟨h₁, h₂, hH, hpair⟩
  exact ⟨fun n ↦ ⟨(h₁ n).2, (h₁ n).1.leadingCoeff ▸ isUnit_one⟩,
    fun n ↦ ⟨(h₂ n).2, (h₂ n).1.leadingCoeff ▸ isUnit_one⟩, hH, hpair⟩

/-- First canonical monic biorthogonal matrix polynomial family `P_n^{[1]}` associated with a
quasidefinite matrix sesquilinear form `u`. -/
def biorthogonalPoly₁ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (n : ℕ) :
    Polynomial (Matrix ι ι K) :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (Matrix.gaussBorelS₁ u.gram hu.gram n k)

/-- Second canonical monic biorthogonal matrix polynomial family `P_n^{[2]}` associated with a
quasidefinite matrix sesquilinear form `u`. -/
def biorthogonalPoly₂ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (n : ℕ) :
    Polynomial (Matrix ι ι K) :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (Matrix.gaussBorelS₂ u.gram hu.gram n k)

/-- Invertible diagonal norm matrix `H_n` associated with a quasidefinite matrix sesquilinear
form `u`. -/
def biorthogonalNorm (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (n : ℕ) :
    Matrix ι ι K :=
  Matrix.gaussBorelH u.gram hu.gram n

/-- Defining formula for `biorthogonalPoly₁`. -/
theorem biorthogonalPoly₁_def (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (n : ℕ) :
    biorthogonalPoly₁ u hu n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial k (Matrix.gaussBorelS₁ u.gram hu.gram n k) := by
  rfl

/-- Defining formula for `biorthogonalPoly₂`. -/
theorem biorthogonalPoly₂_def (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (n : ℕ) :
    biorthogonalPoly₂ u hu n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial k (Matrix.gaussBorelS₂ u.gram hu.gram n k) := by
  rfl

/-- Defining formula for `biorthogonalNorm`. -/
theorem biorthogonalNorm_def (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (n : ℕ) :
    biorthogonalNorm u hu n = Matrix.gaussBorelH u.gram hu.gram n := by
  rfl

@[simp]
theorem coeff_biorthogonalPoly₁ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (n k : ℕ) :
    (biorthogonalPoly₁ u hu n).coeff k = Matrix.gaussBorelS₁ u.gram hu.gram n k := by
  rw [biorthogonalPoly₁_def, Polynomial.finsetSum_coeff]
  by_cases hkn : k < n + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Polynomial.coeff_monomial, hbk]
    · intro h
      exact (h (Finset.mem_range.mpr hkn)).elim
  · rw [Finset.sum_eq_zero]
    · exact ((Matrix.isBlockLowerUnitriangular_gaussBorelS₁ u.gram hu.gram).above_diag
        (by omega)).symm
    · intro b hb
      have hbk : b ≠ k := by
        have := Finset.mem_range.mp hb
        omega
      simp [Polynomial.coeff_monomial, hbk]

@[simp]
theorem coeff_biorthogonalPoly₂ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (n k : ℕ) :
    (biorthogonalPoly₂ u hu n).coeff k = Matrix.gaussBorelS₂ u.gram hu.gram n k := by
  rw [biorthogonalPoly₂_def, Polynomial.finsetSum_coeff]
  by_cases hkn : k < n + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Polynomial.coeff_monomial, hbk]
    · intro h
      exact (h (Finset.mem_range.mpr hkn)).elim
  · rw [Finset.sum_eq_zero]
    · exact ((Matrix.isBlockLowerUnitriangular_gaussBorelS₂ u.gram hu.gram).above_diag
        (by omega)).symm
    · intro b hb
      have hbk : b ≠ k := by
        have := Finset.mem_range.mp hb
        omega
      simp [Polynomial.coeff_monomial, hbk]

theorem coeff_biorthogonalPoly₁_self (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (n : ℕ) : (biorthogonalPoly₁ u hu n).coeff n = 1 := by
  rw [coeff_biorthogonalPoly₁,
    (Matrix.isBlockLowerUnitriangular_gaussBorelS₁ u.gram hu.gram).diag n]

theorem coeff_biorthogonalPoly₂_self (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (n : ℕ) : (biorthogonalPoly₂ u hu n).coeff n = 1 := by
  rw [coeff_biorthogonalPoly₂,
    (Matrix.isBlockLowerUnitriangular_gaussBorelS₂ u.gram hu.gram).diag n]

theorem coeff_biorthogonalPoly₁_of_gt (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    {n k : ℕ} (h : n < k) : (biorthogonalPoly₁ u hu n).coeff k = 0 := by
  rw [coeff_biorthogonalPoly₁,
    (Matrix.isBlockLowerUnitriangular_gaussBorelS₁ u.gram hu.gram).above_diag h]

theorem coeff_biorthogonalPoly₂_of_gt (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    {n k : ℕ} (h : n < k) : (biorthogonalPoly₂ u hu n).coeff k = 0 := by
  rw [coeff_biorthogonalPoly₂,
    (Matrix.isBlockLowerUnitriangular_gaussBorelS₂ u.gram hu.gram).above_diag h]

@[simp]
theorem biorthogonalPoly₁_zero (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) :
    biorthogonalPoly₁ u hu 0 = 1 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_biorthogonalPoly₁]
  cases k with
  | zero =>
    rw [(Matrix.isBlockLowerUnitriangular_gaussBorelS₁ u.gram hu.gram).diag 0,
      AddMonoidAlgebra.coeff_one_zero]
  | succ k =>
    rw [(Matrix.isBlockLowerUnitriangular_gaussBorelS₁ u.gram hu.gram).above_diag (Nat.succ_pos k),
      Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]

@[simp]
theorem biorthogonalPoly₂_zero (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) :
    biorthogonalPoly₂ u hu 0 = 1 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_biorthogonalPoly₂]
  cases k with
  | zero =>
    rw [(Matrix.isBlockLowerUnitriangular_gaussBorelS₂ u.gram hu.gram).diag 0,
      AddMonoidAlgebra.coeff_one_zero]
  | succ k =>
    rw [(Matrix.isBlockLowerUnitriangular_gaussBorelS₂ u.gram hu.gram).above_diag (Nat.succ_pos k),
      Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]

theorem natDegree_biorthogonalPoly₁_le (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (n : ℕ) : (biorthogonalPoly₁ u hu n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ h ↦
    coeff_biorthogonalPoly₁_of_gt u hu h

theorem natDegree_biorthogonalPoly₂_le (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (n : ℕ) : (biorthogonalPoly₂ u hu n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ h ↦
    coeff_biorthogonalPoly₂_of_gt u hu h

theorem natDegree_biorthogonalPoly₁ [Nonempty ι] (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) (n : ℕ) :
    (biorthogonalPoly₁ u hu n).natDegree = n := by
  refine le_antisymm (natDegree_biorthogonalPoly₁_le u hu n) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [coeff_biorthogonalPoly₁_self]
  exact one_ne_zero

theorem natDegree_biorthogonalPoly₂ [Nonempty ι] (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) (n : ℕ) :
    (biorthogonalPoly₂ u hu n).natDegree = n := by
  refine le_antisymm (natDegree_biorthogonalPoly₂_le u hu n) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [coeff_biorthogonalPoly₂_self]
  exact one_ne_zero

theorem monic_biorthogonalPoly₁ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (n : ℕ) : (biorthogonalPoly₁ u hu n).Monic := by
  by_cases hne : Nonempty ι
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_biorthogonalPoly₁ u hu n,
      coeff_biorthogonalPoly₁_self]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact Subsingleton.elim _ _

theorem monic_biorthogonalPoly₂ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (n : ℕ) : (biorthogonalPoly₂ u hu n).Monic := by
  by_cases hne : Nonempty ι
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_biorthogonalPoly₂ u hu n,
      coeff_biorthogonalPoly₂_self]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact Subsingleton.elim _ _

theorem isUnit_biorthogonalNorm (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (n : ℕ) : IsUnit (biorthogonalNorm u hu n) :=
  Matrix.isUnit_gaussBorelH u.gram hu.gram n

/-- Biorthogonality of the canonical monic families `P_n^{[1]}` and `P_m^{[2]}`. -/
theorem biorthogonal_pair (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (n m : ℕ) :
    u (biorthogonalPoly₁ u hu n) (biorthogonalPoly₂ u hu m) =
      if n = m then biorthogonalNorm u hu n else 0 := by
  rw [biorthogonalPoly₁_def, biorthogonalPoly₂_def, u.map_sum_left]
  calc
    ∑ k ∈ Finset.range (n + 1),
        u (Polynomial.monomial k (Matrix.gaussBorelS₁ u.gram hu.gram n k))
          (∑ l ∈ Finset.range (m + 1),
            Polynomial.monomial l (Matrix.gaussBorelS₂ u.gram hu.gram m l))
      = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
          Matrix.gaussBorelS₁ u.gram hu.gram n k * u.gram k l *
            (Matrix.gaussBorelS₂ u.gram hu.gram m l)ᵀ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [u.map_sum_right]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [u.map_monomial_left, u.map_monomial_right, ← mul_assoc, u.gram_def]
    _ = Matrix.blockLeftRightMul (Matrix.gaussBorelS₁ u.gram hu.gram) u.gram
          (Matrix.gaussBorelS₂ u.gram hu.gram) n m := by
        rw [Matrix.blockLeftRightMul_def]
    _ = if n = m then biorthogonalNorm u hu n else 0 := by
        rw [Matrix.blockLeftRightMul_gaussBorel, biorthogonalNorm_def]

/-- The canonical monic families form a monic biorthogonal pair. -/
theorem isMonicBiorthogonal_biorthogonalPoly [Nonempty ι] (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) :
    IsMonicBiorthogonal u (biorthogonalPoly₁ u hu) (biorthogonalPoly₂ u hu)
      (biorthogonalNorm u hu) :=
  ⟨fun n ↦ ⟨monic_biorthogonalPoly₁ u hu n, natDegree_biorthogonalPoly₁ u hu n⟩,
    fun n ↦ ⟨monic_biorthogonalPoly₂ u hu n, natDegree_biorthogonalPoly₂ u hu n⟩,
    isUnit_biorthogonalNorm u hu, biorthogonal_pair u hu⟩

/-- The canonical monic families form a biorthogonal pair. -/
theorem isBiorthogonal_biorthogonalPoly [Nonempty ι] (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) :
    IsBiorthogonal u (biorthogonalPoly₁ u hu) (biorthogonalPoly₂ u hu)
      (biorthogonalNorm u hu) :=
  (isMonicBiorthogonal_biorthogonalPoly u hu).isBiorthogonal

private theorem monomial_eq_sum_of_isBlockLowerUnitriangular
    {S : ℕ → ℕ → Matrix ι ι K} (hS : Matrix.IsBlockLowerUnitriangular S) (m : ℕ) :
    Polynomial.monomial m (1 : Matrix ι ι K) =
      ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (Matrix.blockLowerInv S m r) *
          (∑ k ∈ Finset.range (r + 1), Polynomial.monomial k (S r k)) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ r ∈ Finset.range (m + 1),
      (Polynomial.C (Matrix.blockLowerInv S m r) *
          ∑ k ∈ Finset.range (r + 1), Polynomial.monomial k (S r k)).coeff d =
        Matrix.blockLowerInv S m r * S r d := by
    intro r _
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hdr : d < r + 1
    · rw [Finset.sum_eq_single d]
      · simp
      · intro k _ hkd
        simp [Polynomial.coeff_monomial, hkd]
      · intro h
        exact (h (Finset.mem_range.mpr hdr)).elim
    · rw [Finset.sum_eq_zero, hS.above_diag (by omega), mul_zero]
      intro k hk
      have hkd : k ≠ d := by
        have := Finset.mem_range.mp hk
        omega
      simp [Polynomial.coeff_monomial, hkd]
  rw [Finset.sum_congr rfl hterm, ← Matrix.blockLowerMul_def,
    Matrix.blockLowerInv_blockLowerMul_self hS m d, Polynomial.coeff_monomial_apply]

/-- Expression of the basis monomial `I x^m` as a left-linear combination of
`biorthogonalPoly₁ u hu r` (`r ≤ m`). -/
theorem monomial_eq_sum_biorthogonalPoly₁ (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) (m : ℕ) :
    Polynomial.monomial m (1 : Matrix ι ι K) =
      ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (Matrix.blockLowerInv (Matrix.gaussBorelS₁ u.gram hu.gram) m r) *
          biorthogonalPoly₁ u hu r :=
  monomial_eq_sum_of_isBlockLowerUnitriangular
    (Matrix.isBlockLowerUnitriangular_gaussBorelS₁ u.gram hu.gram) m

/-- Expression of the basis monomial `I y^m` as a left-linear combination of
`biorthogonalPoly₂ u hu r` (`r ≤ m`). -/
theorem monomial_eq_sum_biorthogonalPoly₂ (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) (m : ℕ) :
    Polynomial.monomial m (1 : Matrix ι ι K) =
      ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (Matrix.blockLowerInv (Matrix.gaussBorelS₂ u.gram hu.gram) m r) *
          biorthogonalPoly₂ u hu r :=
  monomial_eq_sum_of_isBlockLowerUnitriangular
    (Matrix.isBlockLowerUnitriangular_gaussBorelS₂ u.gram hu.gram) m

/-- Monomial orthogonality of `P_n^{[1]}` against all strictly lower-degree monomials `I y^m`. -/
theorem orthogonality₁_lt (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    {n m : ℕ} (h : m < n) :
    u (biorthogonalPoly₁ u hu n) (Polynomial.monomial m 1) = 0 := by
  rw [monomial_eq_sum_biorthogonalPoly₂ u hu m, u.map_sum_right]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [u.map_C_mul_right, biorthogonal_pair,
    ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hr; omega), zero_mul]

/-- Monomial orthogonality of `P_n^{[2]}` against all strictly lower-degree monomials `I x^m`. -/
theorem orthogonality₂_lt (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    {n m : ℕ} (h : m < n) :
    u (Polynomial.monomial m 1) (biorthogonalPoly₂ u hu n) = 0 := by
  rw [monomial_eq_sum_biorthogonalPoly₁ u hu m, u.map_sum_left]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [u.map_C_mul_left, biorthogonal_pair,
    ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hr; omega), mul_zero]

/-- Pairing `P_n^{[1]}` with the matching monomial `I y^n` yields the norm matrix `H_n`. -/
theorem orthogonality₁_eq (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (n : ℕ) :
    u (biorthogonalPoly₁ u hu n) (Polynomial.monomial n 1) = biorthogonalNorm u hu n := by
  rw [monomial_eq_sum_biorthogonalPoly₂ u hu n, u.map_sum_right,
    Finset.sum_eq_single n]
  · rw [u.map_C_mul_right, biorthogonal_pair, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      Matrix.blockLowerInv_diag, Matrix.transpose_one, mul_one]
  · intro r _ hrn
    rw [u.map_C_mul_right, biorthogonal_pair,
      ite_eq_right_iff.mpr (fun h ↦ (hrn h.symm).elim), zero_mul]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Pairing the matching monomial `I x^n` with `P_n^{[2]}` yields the norm matrix `H_n`. -/
theorem orthogonality₂_eq (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (n : ℕ) :
    u (Polynomial.monomial n 1) (biorthogonalPoly₂ u hu n) = biorthogonalNorm u hu n := by
  rw [monomial_eq_sum_biorthogonalPoly₁ u hu n, u.map_sum_left,
    Finset.sum_eq_single n]
  · rw [u.map_C_mul_left, biorthogonal_pair, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      Matrix.blockLowerInv_diag, one_mul]
  · intro r _ hrn
    rw [u.map_C_mul_left, biorthogonal_pair,
      ite_eq_right_iff.mpr (fun h ↦ (hrn h).elim), mul_zero]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- `P_n^{[1]}` is right-orthogonal to every polynomial with no coefficients of degree `≥ n`. -/
theorem orthogonality₁_of_coeff_eq_zero (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    {n : ℕ} {Q : Polynomial (Matrix ι ι K)} (hQ : ∀ k ≥ n, Q.coeff k = 0) :
    u (biorthogonalPoly₁ u hu n) Q = 0 := by
  conv_lhs => rw [Q.as_sum_support]
  rw [u.map_sum_right]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k < n := by
    by_contra hge
    exact Polynomial.mem_support_iff.mp hk (hQ k (Nat.le_of_not_lt hge))
  rw [u.map_monomial_right, orthogonality₁_lt u hu hkn, zero_mul]

/-- `P_n^{[2]}` is left-orthogonal to every polynomial with no coefficients of degree `≥ n`. -/
theorem orthogonality₂_of_coeff_eq_zero (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    {n : ℕ} {P : Polynomial (Matrix ι ι K)} (hP : ∀ k ≥ n, P.coeff k = 0) :
    u P (biorthogonalPoly₂ u hu n) = 0 := by
  conv_lhs => rw [P.as_sum_support]
  rw [u.map_sum_left]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k < n := by
    by_contra hge
    exact Polynomial.mem_support_iff.mp hk (hP k (Nat.le_of_not_lt hge))
  rw [u.map_monomial_left, orthogonality₂_lt u hu hkn, mul_zero]

private theorem exists_expansion_range_biorthogonalPoly₁ (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) {n : ℕ} {Q : Polynomial (Matrix ι ι K)}
    (hQ : ∀ k > n, Q.coeff k = 0) :
    ∃ C : ℕ → Matrix ι ι K,
      Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (C j) * biorthogonalPoly₁ u hu j := by
  refine ⟨fun j ↦ ∑ m ∈ Finset.range (n + 1),
    Q.coeff m * Matrix.blockLowerInv (Matrix.gaussBorelS₁ u.gram hu.gram) m j, ?_⟩
  have hQsum : Q = ∑ m ∈ Finset.range (n + 1),
      Polynomial.C (Q.coeff m) * Polynomial.monomial m (1 : Matrix ι ι K) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [Polynomial.finsetSum_coeff]
    by_cases hkn : k < n + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        simp [Polynomial.coeff_monomial, hmk]
      · intro h
        exact (h (Finset.mem_range.mpr hkn)).elim
    · rw [Finset.sum_eq_zero]
      · exact hQ k (by omega)
      · intro m hm
        have hmk : m ≠ k := by
          have := Finset.mem_range.mp hm
          omega
        simp [Polynomial.coeff_monomial, hmk]
  conv_lhs => rw [hQsum]
  calc
    ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (Q.coeff m) * Polynomial.monomial m (1 : Matrix ι ι K)
      = ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (Q.coeff m *
            Matrix.blockLowerInv (Matrix.gaussBorelS₁ u.gram hu.gram) m j) *
            biorthogonalPoly₁ u hu j := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [monomial_eq_sum_biorthogonalPoly₁ u hu m, Finset.mul_sum]
        have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) :=
          Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, map_mul]
        · intro j _ hj
          have hmj : m < j := by
            rw [Finset.mem_range] at hj
            omega
          rw [Matrix.blockLowerInv_of_lt _ hmj, map_zero, zero_mul, mul_zero]
    _ = ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (∑ m ∈ Finset.range (n + 1),
            Q.coeff m * Matrix.blockLowerInv (Matrix.gaussBorelS₁ u.gram hu.gram) m j) *
            biorthogonalPoly₁ u hu j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum, Finset.sum_mul]

private theorem exists_expansion_range_biorthogonalPoly₂ (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) {n : ℕ} {Q : Polynomial (Matrix ι ι K)}
    (hQ : ∀ k > n, Q.coeff k = 0) :
    ∃ D : ℕ → Matrix ι ι K,
      Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (D j) * biorthogonalPoly₂ u hu j := by
  refine ⟨fun j ↦ ∑ m ∈ Finset.range (n + 1),
    Q.coeff m * Matrix.blockLowerInv (Matrix.gaussBorelS₂ u.gram hu.gram) m j, ?_⟩
  have hQsum : Q = ∑ m ∈ Finset.range (n + 1),
      Polynomial.C (Q.coeff m) * Polynomial.monomial m (1 : Matrix ι ι K) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [Polynomial.finsetSum_coeff]
    by_cases hkn : k < n + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        simp [Polynomial.coeff_monomial, hmk]
      · intro h
        exact (h (Finset.mem_range.mpr hkn)).elim
    · rw [Finset.sum_eq_zero]
      · exact hQ k (by omega)
      · intro m hm
        have hmk : m ≠ k := by
          have := Finset.mem_range.mp hm
          omega
        simp [Polynomial.coeff_monomial, hmk]
  conv_lhs => rw [hQsum]
  calc
    ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (Q.coeff m) * Polynomial.monomial m (1 : Matrix ι ι K)
      = ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (Q.coeff m *
            Matrix.blockLowerInv (Matrix.gaussBorelS₂ u.gram hu.gram) m j) *
            biorthogonalPoly₂ u hu j := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [monomial_eq_sum_biorthogonalPoly₂ u hu m, Finset.mul_sum]
        have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) :=
          Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, map_mul]
        · intro j _ hj
          have hmj : m < j := by
            rw [Finset.mem_range] at hj
            omega
          rw [Matrix.blockLowerInv_of_lt _ hmj, map_zero, zero_mul, mul_zero]
    _ = ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (∑ m ∈ Finset.range (n + 1),
            Q.coeff m * Matrix.blockLowerInv (Matrix.gaussBorelS₂ u.gram hu.gram) m j) *
            biorthogonalPoly₂ u hu j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum, Finset.sum_mul]

/-- Explicit left-linear basis expansion of a matrix polynomial of degree `≤ n` in the first
canonical monic biorthogonal family `P_j^{[1]}`. -/
theorem expansion_biorthogonalPoly₁ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    {n : ℕ} {Q : Polynomial (Matrix ι ι K)} (hQ : ∀ k > n, Q.coeff k = 0) :
    Q = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (u Q (biorthogonalPoly₂ u hu j) * (biorthogonalNorm u hu j)⁻¹) *
        biorthogonalPoly₁ u hu j := by
  obtain ⟨C, hC⟩ := exists_expansion_range_biorthogonalPoly₁ u hu hQ
  conv_lhs => rw [hC]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 2
  rw [hC, u.map_sum_left, Finset.sum_eq_single j]
  · rw [u.map_C_mul_left, biorthogonal_pair, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      mul_assoc,
      Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_biorthogonalNorm u hu j)),
      mul_one]
  · intro r _ hrj
    rw [u.map_C_mul_left, biorthogonal_pair,
      ite_eq_right_iff.mpr (fun h ↦ (hrj h).elim), mul_zero]
  · intro h
    exact (h hj).elim

/-- Explicit left-linear basis expansion of a matrix polynomial of degree `≤ n` in the second
canonical monic biorthogonal family `P_j^{[2]}`. -/
theorem expansion_biorthogonalPoly₂ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    {n : ℕ} {Q : Polynomial (Matrix ι ι K)} (hQ : ∀ k > n, Q.coeff k = 0) :
    Q = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (((biorthogonalNorm u hu j)⁻¹ * u (biorthogonalPoly₁ u hu j) Q)ᵀ) *
        biorthogonalPoly₂ u hu j := by
  obtain ⟨D, hD⟩ := exists_expansion_range_biorthogonalPoly₂ u hu hQ
  conv_lhs => rw [hD]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 2
  rw [hD, u.map_sum_right, Finset.sum_eq_single j]
  · rw [u.map_C_mul_right, biorthogonal_pair, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ← mul_assoc,
      Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_biorthogonalNorm u hu j)),
      one_mul, Matrix.transpose_transpose]
  · intro r _ hrj
    rw [u.map_C_mul_right, biorthogonal_pair,
      ite_eq_right_iff.mpr (fun h ↦ (hrj h.symm).elim), zero_mul]
  · intro h
    exact (h hj).elim

/-- Existence of a left-linear basis expansion in `biorthogonalPoly₁` indexed by `Fin (n + 1)`. -/
theorem exists_expansion_biorthogonalPoly₁ (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) {n : ℕ} {Q : Polynomial (Matrix ι ι K)}
    (hQ : ∀ k > n, Q.coeff k = 0) :
    ∃ C : Fin (n + 1) → Matrix ι ι K,
      Q = ∑ j : Fin (n + 1), Polynomial.C (C j) * biorthogonalPoly₁ u hu j.1 := by
  refine ⟨fun j ↦ u Q (biorthogonalPoly₂ u hu j.1) * (biorthogonalNorm u hu j.1)⁻¹, ?_⟩
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ Polynomial.C (u Q (biorthogonalPoly₂ u hu j) * (biorthogonalNorm u hu j)⁻¹) *
      biorthogonalPoly₁ u hu j)]
  exact expansion_biorthogonalPoly₁ u hu hQ

/-- Existence of a left-linear basis expansion in `biorthogonalPoly₂` indexed by `Fin (n + 1)`. -/
theorem exists_expansion_biorthogonalPoly₂ (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) {n : ℕ} {Q : Polynomial (Matrix ι ι K)}
    (hQ : ∀ k > n, Q.coeff k = 0) :
    ∃ C : Fin (n + 1) → Matrix ι ι K,
      Q = ∑ j : Fin (n + 1), Polynomial.C (C j) * biorthogonalPoly₂ u hu j.1 := by
  refine ⟨fun j ↦ ((biorthogonalNorm u hu j.1)⁻¹ * u (biorthogonalPoly₁ u hu j.1) Q)ᵀ, ?_⟩
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ Polynomial.C (((biorthogonalNorm u hu j)⁻¹ * u (biorthogonalPoly₁ u hu j) Q)ᵀ) *
      biorthogonalPoly₂ u hu j)]
  exact expansion_biorthogonalPoly₂ u hu hQ

/-- Uniqueness of left-linear expansion coefficients in `biorthogonalPoly₁`. -/
theorem unique_expansion_biorthogonalPoly₁ (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) {n : ℕ} {C D : Fin (n + 1) → Matrix ι ι K}
    (h : ∑ j : Fin (n + 1), Polynomial.C (C j) * biorthogonalPoly₁ u hu j.1 =
      ∑ j : Fin (n + 1), Polynomial.C (D j) * biorthogonalPoly₁ u hu j.1) :
    C = D := by
  funext j
  have hpair := congrArg (fun P ↦ u P (biorthogonalPoly₂ u hu j.1)) h
  simp only [u.map_sum_left, u.map_C_mul_left, biorthogonal_pair] at hpair
  have hsimp : ∀ F : Fin (n + 1) → Matrix ι ι K,
      ∑ k : Fin (n + 1), F k * (if k.1 = j.1 then biorthogonalNorm u hu k.1 else 0) =
        F j * biorthogonalNorm u hu j.1 := by
    intro F
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [ite_eq_right_iff.mpr (fun hk ↦ (hkj (Fin.ext hk)).elim), mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  rw [hsimp C, hsimp D] at hpair
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_biorthogonalNorm u hu j.1)
  have hmul := congrArg (fun M ↦ M * (biorthogonalNorm u hu j.1)⁻¹) hpair
  simpa [mul_assoc, Matrix.mul_nonsing_inv _ hunit] using hmul

/-- Uniqueness of left-linear expansion coefficients in `biorthogonalPoly₂`. -/
theorem unique_expansion_biorthogonalPoly₂ (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) {n : ℕ} {C D : Fin (n + 1) → Matrix ι ι K}
    (h : ∑ j : Fin (n + 1), Polynomial.C (C j) * biorthogonalPoly₂ u hu j.1 =
      ∑ j : Fin (n + 1), Polynomial.C (D j) * biorthogonalPoly₂ u hu j.1) :
    C = D := by
  funext j
  have hpair := congrArg (fun Q ↦ u (biorthogonalPoly₁ u hu j.1) Q) h
  simp only [u.map_sum_right, u.map_C_mul_right, biorthogonal_pair] at hpair
  have hsimp : ∀ F : Fin (n + 1) → Matrix ι ι K,
      ∑ k : Fin (n + 1), (if j.1 = k.1 then biorthogonalNorm u hu j.1 else 0) * (F k)ᵀ =
        biorthogonalNorm u hu j.1 * (F j)ᵀ := by
    intro F
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [ite_eq_right_iff.mpr (fun hk ↦ (hkj (Fin.ext hk.symm)).elim), zero_mul]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  rw [hsimp C, hsimp D] at hpair
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_biorthogonalNorm u hu j.1)
  have hmul := congrArg (fun M ↦ (biorthogonalNorm u hu j.1)⁻¹ * M) hpair
  simp only [← mul_assoc, Matrix.nonsing_inv_mul _ hunit, one_mul] at hmul
  have ht := congrArg Matrix.transpose hmul
  simpa using ht

/-- Nondegeneracy on the right: if `u` is quasidefinite and `Q` pairs to `0` with all monomials
on the left, then `Q = 0`. -/
theorem eq_zero_of_pair_monomial_left (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    {Q : Polynomial (Matrix ι ι K)} (h : ∀ k, u (Polynomial.monomial k 1) Q = 0) :
    Q = 0 := by
  rw [expansion_biorthogonalPoly₂ u hu (n := Q.natDegree) (fun k hk ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt hk)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hpair : u (biorthogonalPoly₁ u hu j) Q = 0 := by
    rw [biorthogonalPoly₁_def, u.map_sum_left]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [u.map_monomial_left, h k, mul_zero]
  simp [hpair]

/-- Nondegeneracy on the left: if `u` is quasidefinite and `P` pairs to `0` with all monomials
on the right, then `P = 0`. -/
theorem eq_zero_of_pair_monomial_right (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    {P : Polynomial (Matrix ι ι K)} (h : ∀ k, u P (Polynomial.monomial k 1) = 0) :
    P = 0 := by
  rw [expansion_biorthogonalPoly₁ u hu (n := P.natDegree) (fun k hk ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt hk)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hpair : u P (biorthogonalPoly₂ u hu j) = 0 := by
    rw [biorthogonalPoly₂_def, u.map_sum_right]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [u.map_monomial_right, h k, zero_mul]
  simp [hpair]

/-- Uniqueness of monic biorthogonal pairs for a quasidefinite matrix sesquilinear form. -/
theorem eq_biorthogonalPoly_of_isMonicBiorthogonal (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) {P₁ P₂ : ℕ → Polynomial (Matrix ι ι K)} {H : ℕ → Matrix ι ι K}
    (h : IsMonicBiorthogonal u P₁ P₂ H) :
    P₁ = biorthogonalPoly₁ u hu ∧ P₂ = biorthogonalPoly₂ u hu ∧ H = biorthogonalNorm u hu := by
  rcases h with ⟨h₁, h₂, hH, hpair⟩
  have hgb : Matrix.IsGaussBorelFactorization u.gram
      (fun n k ↦ (P₁ n).coeff k) (fun n k ↦ (P₂ n).coeff k) H := by
    rw [Matrix.isGaussBorelFactorization_iff_blockLeftRightMul]
    refine ⟨?_, ?_, hH, ?_⟩
    · rw [Matrix.isBlockLowerUnitriangular_iff]
      refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩
      · simpa [Polynomial.leadingCoeff, (h₁ n).2] using (h₁ n).1.leadingCoeff
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h₁ n).2.symm ▸ hnm)
    · rw [Matrix.isBlockLowerUnitriangular_iff]
      refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩
      · simpa [Polynomial.leadingCoeff, (h₂ n).2] using (h₂ n).1.leadingCoeff
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h₂ n).2.symm ▸ hnm)
    · intro n m
      rw [Matrix.blockLeftRightMul_def, ← hpair n m, u.pair_eq_sum_gram]
      have hsub₁ : (P₁ n).support ⊆ Finset.range (n + 1) := by
        intro k hk
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans_eq (h₁ n).2)
      have hsub₂ : (P₂ m).support ⊆ Finset.range (m + 1) := by
        intro l hl
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp l hl).trans_eq (h₂ m).2)
      symm
      rw [Finset.sum_subset hsub₁ (fun k _ hk ↦ by
            simp [Polynomial.notMem_support_iff.mp hk])]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_subset hsub₂ (fun l _ hl ↦ by
            simp [Polynomial.notMem_support_iff.mp hl])]
  obtain ⟨hS₁, hS₂, hHeq⟩ := Matrix.gaussBorel_eq_of_isGaussBorelFactorization hu.gram hgb
  refine ⟨?_, ?_, hHeq⟩
  · funext n
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [coeff_biorthogonalPoly₁, ← hS₁]
  · funext n
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [coeff_biorthogonalPoly₂, ← hS₂]

/-! ### Christoffel--Darboux kernels and reproducing identities -/

/-- Strictly truncated Christoffel--Darboux kernel `K_{<m}(·, z)` viewed as a matrix polynomial
in the first variable `x` with parameter `z : K`. -/
def cdKernelX (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (m : ℕ) (z : K) :
    Polynomial (Matrix ι ι K) :=
  ∑ k ∈ Finset.range m,
    Polynomial.C
      ((evalScalar (biorthogonalPoly₂ u hu k) z)ᵀ * (biorthogonalNorm u hu k)⁻¹) *
      biorthogonalPoly₁ u hu k

/-- Transposed strictly truncated Christoffel--Darboux kernel `(K_{<m}(z, ·))ᵀ` viewed as a
matrix polynomial in the second variable `y` with parameter `z : K`. -/
def cdKernelYTranspose (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (m : ℕ)
    (z : K) : Polynomial (Matrix ι ι K) :=
  ∑ k ∈ Finset.range m,
    Polynomial.C
      ((evalScalar (biorthogonalPoly₁ u hu k) z)ᵀ * ((biorthogonalNorm u hu k)⁻¹)ᵀ) *
      biorthogonalPoly₂ u hu k

/-- Pointwise evaluation `K_{<m}(x, y)` of the strictly truncated Christoffel--Darboux kernel. -/
def cdKernelEval (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (m : ℕ) (x y : K) :
    Matrix ι ι K :=
  ∑ k ∈ Finset.range m,
    (evalScalar (biorthogonalPoly₂ u hu k) y)ᵀ * (biorthogonalNorm u hu k)⁻¹ *
      evalScalar (biorthogonalPoly₁ u hu k) x

/-- Defining formula for `cdKernelX`. -/
theorem cdKernelX_def (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (m : ℕ) (z : K) :
    cdKernelX u hu m z =
      ∑ k ∈ Finset.range m,
        Polynomial.C
          ((evalScalar (biorthogonalPoly₂ u hu k) z)ᵀ * (biorthogonalNorm u hu k)⁻¹) *
          biorthogonalPoly₁ u hu k := by
  rfl

/-- Defining formula for `cdKernelYTranspose`. -/
theorem cdKernelYTranspose_def (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (m : ℕ) (z : K) :
    cdKernelYTranspose u hu m z =
      ∑ k ∈ Finset.range m,
        Polynomial.C
          ((evalScalar (biorthogonalPoly₁ u hu k) z)ᵀ * ((biorthogonalNorm u hu k)⁻¹)ᵀ) *
          biorthogonalPoly₂ u hu k := by
  rfl

/-- Defining formula for `cdKernelEval`. -/
theorem cdKernelEval_def (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (m : ℕ) (x y : K) :
    cdKernelEval u hu m x y =
      ∑ k ∈ Finset.range m,
        (evalScalar (biorthogonalPoly₂ u hu k) y)ᵀ * (biorthogonalNorm u hu k)⁻¹ *
          evalScalar (biorthogonalPoly₁ u hu k) x := by
  rfl

@[simp]
theorem cdKernelX_zero (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (z : K) :
    cdKernelX u hu 0 z = 0 := by
  simp [cdKernelX_def]

@[simp]
theorem cdKernelYTranspose_zero (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (z : K) : cdKernelYTranspose u hu 0 z = 0 := by
  simp [cdKernelYTranspose_def]

@[simp]
theorem cdKernelEval_zero (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (x y : K) :
    cdKernelEval u hu 0 x y = 0 := by
  simp [cdKernelEval_def]

theorem cdKernelX_succ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite) (m : ℕ)
    (z : K) :
    cdKernelX u hu (m + 1) z =
      cdKernelX u hu m z +
        Polynomial.C
          ((evalScalar (biorthogonalPoly₂ u hu m) z)ᵀ * (biorthogonalNorm u hu m)⁻¹) *
          biorthogonalPoly₁ u hu m := by
  rw [cdKernelX_def, Finset.sum_range_succ, ← cdKernelX_def]

theorem cdKernelYTranspose_succ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (m : ℕ) (z : K) :
    cdKernelYTranspose u hu (m + 1) z =
      cdKernelYTranspose u hu m z +
        Polynomial.C
          ((evalScalar (biorthogonalPoly₁ u hu m) z)ᵀ * ((biorthogonalNorm u hu m)⁻¹)ᵀ) *
          biorthogonalPoly₂ u hu m := by
  rw [cdKernelYTranspose_def, Finset.sum_range_succ, ← cdKernelYTranspose_def]

theorem cdKernelEval_succ (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (m : ℕ) (x y : K) :
    cdKernelEval u hu (m + 1) x y =
      cdKernelEval u hu m x y +
        (evalScalar (biorthogonalPoly₂ u hu m) y)ᵀ * (biorthogonalNorm u hu m)⁻¹ *
          evalScalar (biorthogonalPoly₁ u hu m) x := by
  rw [cdKernelEval_def, Finset.sum_range_succ, ← cdKernelEval_def]

@[simp]
theorem evalScalar_cdKernelX (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (m : ℕ) (x z : K) :
    evalScalar (cdKernelX u hu m z) x = cdKernelEval u hu m x z := by
  rw [cdKernelX_def, evalScalar_sum, cdKernelEval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

@[simp]
theorem evalScalar_cdKernelYTranspose (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (m : ℕ) (z y : K) :
    evalScalar (cdKernelYTranspose u hu m z) y = (cdKernelEval u hu m z y)ᵀ := by
  rw [cdKernelYTranspose_def, evalScalar_sum, cdKernelEval_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.transpose_mul, mul_assoc]

/-- Reproducing projection identity for `cdKernelX` on finite left-linear combinations of
`biorthogonalPoly₂`. -/
theorem reproducing_cdKernelX_sum (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (m N : ℕ) (C : ℕ → Matrix ι ι K) (z : K) :
    u (cdKernelX u hu m z)
        (∑ j ∈ Finset.range N, Polynomial.C (C j) * biorthogonalPoly₂ u hu j) =
      (∑ j ∈ Finset.range (min m N), C j * evalScalar (biorthogonalPoly₂ u hu j) z)ᵀ := by
  rw [cdKernelX_def, u.map_sum_left, Matrix.transpose_sum]
  have hinner : ∀ k ∈ Finset.range m,
      u (Polynomial.C ((evalScalar (biorthogonalPoly₂ u hu k) z)ᵀ * (biorthogonalNorm u hu k)⁻¹) *
          biorthogonalPoly₁ u hu k)
        (∑ j ∈ Finset.range N, Polynomial.C (C j) * biorthogonalPoly₂ u hu j) =
        if k < N then (C k * evalScalar (biorthogonalPoly₂ u hu k) z)ᵀ else 0 := by
    intro k _
    rw [u.map_sum_right]
    by_cases hkN : k < N
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hkN).elim), Finset.sum_eq_single k]
      · have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_biorthogonalNorm u hu k)
        rw [u.map_C_mul_left, u.map_C_mul_right, biorthogonal_pair,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          mul_assoc _ (biorthogonalNorm u hu k)⁻¹,
          ← mul_assoc (biorthogonalNorm u hu k)⁻¹ (biorthogonalNorm u hu k),
          Matrix.nonsing_inv_mul _ hunit, one_mul, Matrix.transpose_mul]
      · intro j _ hjk
        rw [u.map_C_mul_left, u.map_C_mul_right, biorthogonal_pair,
          ite_eq_right_iff.mpr (fun h ↦ (hjk h.symm).elim), zero_mul, mul_zero]
      · intro hk
        exact (hk (Finset.mem_range.mpr hkN)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hkN h).elim)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hkj : k ≠ j := by
        have := Finset.mem_range.mp hj
        omega
      rw [u.map_C_mul_left, u.map_C_mul_right, biorthogonal_pair,
        ite_eq_right_iff.mpr (fun h ↦ (hkj h).elim), zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  have hsub : Finset.range (min m N) ⊆ Finset.range m := Finset.range_mono (min_le_left m N)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := lt_of_lt_of_le (Finset.mem_range.mp hk) (min_le_right m N)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hkN).elim)]
  · intro k hkm hkmin
    rw [Finset.mem_range] at hkm hkmin
    rw [ite_eq_right_iff.mpr (by omega)]

/-- Reproducing projection identity for `cdKernelYTranspose` on finite left-linear combinations
of `biorthogonalPoly₁`. -/
theorem reproducing_cdKernelYTranspose_sum (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) (m N : ℕ) (C : ℕ → Matrix ι ι K) (z : K) :
    u (∑ j ∈ Finset.range N, Polynomial.C (C j) * biorthogonalPoly₁ u hu j)
        (cdKernelYTranspose u hu m z) =
      ∑ j ∈ Finset.range (min m N), C j * evalScalar (biorthogonalPoly₁ u hu j) z := by
  rw [cdKernelYTranspose_def, u.map_sum_left]
  have hinner : ∀ j ∈ Finset.range N,
      u (Polynomial.C (C j) * biorthogonalPoly₁ u hu j)
        (∑ k ∈ Finset.range m,
          Polynomial.C
            ((evalScalar (biorthogonalPoly₁ u hu k) z)ᵀ * ((biorthogonalNorm u hu k)⁻¹)ᵀ) *
            biorthogonalPoly₂ u hu k) =
        if j < m then C j * evalScalar (biorthogonalPoly₁ u hu j) z else 0 := by
    intro j _
    rw [u.map_sum_right]
    by_cases hjm : j < m
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hjm).elim), Finset.sum_eq_single j]
      · have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_biorthogonalNorm u hu j)
        rw [u.map_C_mul_left, u.map_C_mul_right, biorthogonal_pair,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
          ← mul_assoc (biorthogonalNorm u hu j), Matrix.mul_nonsing_inv _ hunit, one_mul]
      · intro k _ hkj
        rw [u.map_C_mul_left, u.map_C_mul_right, biorthogonal_pair,
          ite_eq_right_iff.mpr (fun h ↦ (hkj h.symm).elim), zero_mul, mul_zero]
      · intro hj
        exact (hj (Finset.mem_range.mpr hjm)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hjm h).elim)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hjk : j ≠ k := by
        have := Finset.mem_range.mp hk
        omega
      rw [u.map_C_mul_left, u.map_C_mul_right, biorthogonal_pair,
        ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim), zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  have hsub : Finset.range (min m N) ⊆ Finset.range N := Finset.range_mono (min_le_right m N)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_left m N)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hjm).elim)]
  · intro j hjN hjmin
    rw [Finset.mem_range] at hjN hjmin
    rw [ite_eq_right_iff.mpr (by omega)]

/-- Reproducing property of `cdKernelX` on every matrix polynomial with no coefficients of
degree `≥ m`. -/
theorem reproducing_cdKernelX (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (m : ℕ) {Q : Polynomial (Matrix ι ι K)} (hQ : ∀ k ≥ m, Q.coeff k = 0) (z : K) :
    u (cdKernelX u hu m z) Q = (evalScalar Q z)ᵀ := by
  cases m with
  | zero =>
    have hQ0 : Q = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      simp [hQ k (Nat.zero_le k)]
    subst hQ0
    simp
  | succ m =>
    have hQ' : ∀ k > m, Q.coeff k = 0 := fun k hk ↦ hQ k hk
    obtain ⟨D, hD⟩ := exists_expansion_range_biorthogonalPoly₂ u hu hQ'
    conv_lhs => rw [hD]
    rw [reproducing_cdKernelX_sum, min_self]
    congr 1
    conv_rhs => rw [hD]
    rw [evalScalar_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

/-- Reproducing property of `cdKernelYTranspose` on every matrix polynomial with no coefficients
of degree `≥ m`. -/
theorem reproducing_cdKernelYTranspose (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (m : ℕ) {P : Polynomial (Matrix ι ι K)} (hP : ∀ k ≥ m, P.coeff k = 0) (z : K) :
    u P (cdKernelYTranspose u hu m z) = evalScalar P z := by
  cases m with
  | zero =>
    have hP0 : P = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      simp [hP k (Nat.zero_le k)]
    subst hP0
    simp
  | succ m =>
    have hP' : ∀ k > m, P.coeff k = 0 := fun k hk ↦ hP k hk
    obtain ⟨C, hC⟩ := exists_expansion_range_biorthogonalPoly₁ u hu hP'
    conv_lhs => rw [hC]
    rw [reproducing_cdKernelYTranspose_sum, min_self]
    conv_rhs => rw [hC]
    rw [evalScalar_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

/-- Reproducing property of `cdKernelX` on basis monomials `I y^l` (`l < m`). -/
theorem reproducing_cdKernelX_monomial (u : MatrixSesquilinearForm ι K) (hu : u.IsQuasidefinite)
    (m l : ℕ) (hl : l < m) (z : K) :
    u (cdKernelX u hu m z) (Polynomial.monomial l 1) = Matrix.scalar ι (z ^ l) := by
  rw [reproducing_cdKernelX u hu m (fun k hk ↦ by
        rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff.mpr (by omega)]),
    evalScalar_monomial, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul, mul_one]

/-- Reproducing property of `cdKernelYTranspose` on basis monomials `I x^l` (`l < m`). -/
theorem reproducing_cdKernelYTranspose_monomial (u : MatrixSesquilinearForm ι K)
    (hu : u.IsQuasidefinite) (m l : ℕ) (hl : l < m) (z : K) :
    u (Polynomial.monomial l 1) (cdKernelYTranspose u hu m z) = Matrix.scalar ι (z ^ l) := by
  rw [reproducing_cdKernelYTranspose u hu m (fun k hk ↦ by
        rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff.mpr (by omega)]),
    evalScalar_monomial, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul, mul_one]

end Biorthogonal

end MatrixBiorthogonal
