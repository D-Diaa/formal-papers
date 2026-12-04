/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa

/-!
# Exterior-Power Multivector Norms and the Real Iwasawa Decomposition

Given a real $d \times d$ matrix $g$ and $k \le d$, the $k$-th *basis multivector norm*
$$E_k(g) := \| (g e_0) \wedge \cdots \wedge (g e_{k-1}) \|$$
measures the Euclidean $k$-volume of the parallelepiped spanned by the first $k$ columns of $g$
inside `⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))`. Its square equals the $k$-th leading principal
minor $\det((g^{\mathsf{T}} g)_{[k],[k]})$ of the column Gram matrix $g^{\mathsf{T}} g$.

Left multiplication by an orthogonal matrix preserves the Gram matrix and hence leaves every
$E_k(g)$ invariant, while for an upper-triangular matrix $B$ the lower-triangular transpose
identity for leading principal Gram blocks evaluates $E_k(B)$ to the absolute product of the
first $k$ diagonal entries. Combining these facts with the real Iwasawa decomposition
`TauCeti.iwasawaHomeomorph ℝ d` ($g = R D Z$ with $R \in \mathrm{O}(d)$, $D$ positive diagonal,
and $Z$ upper unitriangular) yields $E_k(g) = \prod_{j < k} D_j$, the diagonal ratio
$D_k = E_{k+1}(g) / E_k(g)$, and the generalized Lyapunov exponent (GLE) telescoping identity
$$\prod_{k=0}^{d-1} D_k^{\eta_k}
  = \left(\prod_{k=0}^{d-2} E_{k+1}(g)^{\eta_k - \eta_{k+1}}\right) E_d(g)^{\eta_{d-1}}.$$

## Main declarations

* `Matrix.basisMultivectorNorm`: Euclidean norm of the wedge product of the first `k` columns of
  a real `d × d` matrix, with `Matrix.basisMultivectorNorm_def`, `basisMultivectorNorm_nonneg`,
  `basisMultivectorNorm_sq`, `basisMultivectorNorm_zero`, `basisMultivectorNorm_one`,
  `basisMultivectorNorm_one_eq_sqrt`, `basisMultivectorNorm_one_matrix`, and
  `basisMultivectorNorm_self`.
* `Matrix.basisMultivectorNorm_mul_left_orthogonal`: left-invariance of `basisMultivectorNorm`
  under `Matrix.orthogonalGroup (Fin d) ℝ`.
* `Matrix.basisMultivectorNorm_upperTriangular`: evaluation of `basisMultivectorNorm` on upper
  triangular matrices.
* `Matrix.GeneralLinearGroup.basisMultivectorNorm_iwasawa`, `basisMultivectorNorm_pos`,
  `basisMultivectorNorm_succ_eq`, `iwasawaDiag_eq_basisMultivectorNorm_div`: Iwasawa diagonal
  product and ratio formulas.
* `Matrix.GeneralLinearGroup.prod_iwasawaDiag_rpow_eq_prod_basisMultivectorNorm_rpow_succ`,
  `Matrix.GeneralLinearGroup.prod_iwasawaDiag_rpow_eq_prod_basisMultivectorNorm_rpow`:
  telescoping exponent bridge for generalized Lyapunov exponents.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace Matrix

section Basic

/-- The Euclidean norm of the `k`-fold exterior product of the first `k` columns of a real
`d × d` matrix `g`, viewed as vectors in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] public def basisMultivectorNorm {d : ℕ} (k : ℕ) (hk : k ≤ d)
    (g : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖exteriorPower.ιMulti ℝ k
    (fun i : Fin k ↦
      (EuclideanSpace.equiv (Fin d) ℝ).symm (g.col (Fin.castLE hk i)))‖

/-- Definitional expansion of `Matrix.basisMultivectorNorm`. -/
public theorem basisMultivectorNorm_def {d : ℕ} (k : ℕ) (hk : k ≤ d)
    (g : Matrix (Fin d) (Fin d) ℝ) :
    basisMultivectorNorm k hk g =
      ‖exteriorPower.ιMulti ℝ k
        (fun i : Fin k ↦
          (EuclideanSpace.equiv (Fin d) ℝ).symm (g.col (Fin.castLE hk i)))‖ :=
  rfl

/-- Every basis multivector norm is nonnegative. -/
public theorem basisMultivectorNorm_nonneg {d : ℕ} (k : ℕ) (hk : k ≤ d)
    (g : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ basisMultivectorNorm k hk g :=
  norm_nonneg _

private lemma gram_col_castLE {d : ℕ} (k : ℕ) (hk : k ≤ d)
    (g : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.gram ℝ
        (fun i : Fin k ↦
          (EuclideanSpace.equiv (Fin d) ℝ).symm (g.col (Fin.castLE hk i))) =
      (gᵀ * g).submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  simp [Matrix.gram_apply, PiLp.inner_apply, Matrix.mul_apply, Matrix.col_apply,
    mul_comm]

/-- The squared `k`-th basis multivector norm of `g` equals the determinant of the leading
`k × k` principal submatrix of the column Gram matrix `gᵀ * g`. -/
public theorem basisMultivectorNorm_sq {d : ℕ} (k : ℕ) (hk : k ≤ d)
    (g : Matrix (Fin d) (Fin d) ℝ) :
    basisMultivectorNorm k hk g ^ 2 =
      ((gᵀ * g).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  rw [basisMultivectorNorm_def, ← real_inner_self_eq_norm_sq,
    exteriorPower.inner_ιMulti_self, gram_col_castLE]

/-- The `0`-th basis multivector norm of any square real matrix is `1`. -/
@[simp, grind =]
public theorem basisMultivectorNorm_zero {d : ℕ} (h0 : 0 ≤ d)
    (g : Matrix (Fin d) (Fin d) ℝ) :
    basisMultivectorNorm 0 h0 g = 1 := by
  have hsq : basisMultivectorNorm 0 h0 g ^ 2 = 1 := by
    rw [basisMultivectorNorm_sq, Matrix.det_isEmpty]
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact h
  · linarith [basisMultivectorNorm_nonneg 0 h0 g]

/-- The `1`-st basis multivector norm of `g` is the Euclidean norm of its zeroth column. -/
public theorem basisMultivectorNorm_one {d : ℕ} (h1 : 1 ≤ d)
    (g : Matrix (Fin d) (Fin d) ℝ) :
    basisMultivectorNorm 1 h1 g =
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (g.col ⟨0, h1⟩)‖ := by
  let v : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (g.col ⟨0, h1⟩)
  have hsq : basisMultivectorNorm 1 h1 g ^ 2 = ‖v‖ ^ 2 := by
    rw [basisMultivectorNorm_def, ← real_inner_self_eq_norm_sq,
      exteriorPower.inner_ιMulti_self, Matrix.det_unique, Matrix.gram_apply,
      real_inner_self_eq_norm_sq]
    rfl
  exact (sq_eq_sq₀ (basisMultivectorNorm_nonneg 1 h1 g) (norm_nonneg v)).mp hsq

/-- Coordinate formula for the `1`-st basis multivector norm of `g`. -/
public theorem basisMultivectorNorm_one_eq_sqrt {d : ℕ} (h1 : 1 ≤ d)
    (g : Matrix (Fin d) (Fin d) ℝ) :
    basisMultivectorNorm 1 h1 g = √(∑ i : Fin d, g i ⟨0, h1⟩ ^ 2) := by
  rw [basisMultivectorNorm_one, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [Matrix.col_apply]

private lemma basisMultivectorNorm_mul_left_of_transpose_mul_self {d k : ℕ}
    {hk : k ≤ d} {R g : Matrix (Fin d) (Fin d) ℝ} (hRtR : Rᵀ * R = 1) :
    basisMultivectorNorm k hk (R * g) = basisMultivectorNorm k hk g := by
  have hgram : (R * g)ᵀ * (R * g) = gᵀ * g := by
    calc
      (R * g)ᵀ * (R * g) = gᵀ * (Rᵀ * R) * g := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = gᵀ * g := by rw [hRtR, Matrix.mul_one]
  refine (sq_eq_sq₀ (basisMultivectorNorm_nonneg k hk (R * g))
    (basisMultivectorNorm_nonneg k hk g)).mp ?_
  rw [basisMultivectorNorm_sq, basisMultivectorNorm_sq, hgram]

/-- Left multiplication by an orthogonal matrix preserves every basis multivector norm. -/
public theorem basisMultivectorNorm_mul_left_orthogonal {d k : ℕ} {hk : k ≤ d}
    {R g : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    basisMultivectorNorm k hk (R * g) = basisMultivectorNorm k hk g :=
  basisMultivectorNorm_mul_left_of_transpose_mul_self
    ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR)

/-- Left multiplication by a real unitary matrix preserves every basis multivector norm. -/
public theorem basisMultivectorNorm_mul_left_unitary {d k : ℕ} {hk : k ≤ d}
    {R g : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.unitaryGroup (Fin d) ℝ) :
    basisMultivectorNorm k hk (R * g) = basisMultivectorNorm k hk g := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hR
  exact basisMultivectorNorm_mul_left_of_transpose_mul_self hR

/-- For an upper-triangular real matrix `B`, the `k`-th basis multivector norm equals the
absolute value of the product of its first `k` diagonal entries. -/
public theorem basisMultivectorNorm_upperTriangular {d k : ℕ} {hk : k ≤ d}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsUpperTriangular) :
    basisMultivectorNorm k hk B =
      |∏ j : Fin k, B (Fin.castLE hk j) (Fin.castLE hk j)| := by
  have hL : Bᵀ.IsLowerTriangular := hB.transpose
  have hsub : (Bᵀ * B).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      Bᵀ.submatrix (Fin.castLE hk) (Fin.castLE hk) *
        (Bᵀ.submatrix (Fin.castLE hk) (Fin.castLE hk))ᵀ := by
    simpa only [Matrix.transpose_transpose] using
      hL.submatrix_castLE_mul_transpose hk
  have hBsub : (B.submatrix (Fin.castLE hk) (Fin.castLE hk)).IsUpperTriangular :=
    hB.submatrix_of_strictMono (Fin.strictMono_castLE hk)
  have hdet : ((Bᵀ * B).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      (∏ j : Fin k, B (Fin.castLE hk j) (Fin.castLE hk j)) ^ 2 := by
    rw [hsub, Matrix.det_mul, Matrix.det_transpose, ← pow_two,
      ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose,
      Matrix.det_of_isUpperTriangular hBsub]
    simp only [Matrix.submatrix_apply]
  have hsq : basisMultivectorNorm k hk B ^ 2 =
      (∏ j : Fin k, B (Fin.castLE hk j) (Fin.castLE hk j)) ^ 2 := by
    rw [basisMultivectorNorm_sq, hdet]
  rw [← Real.sqrt_sq (basisMultivectorNorm_nonneg k hk B), hsq,
    Real.sqrt_sq_eq_abs]

/-- Every basis multivector norm of the identity matrix is `1`. -/
@[simp, grind =]
public theorem basisMultivectorNorm_one_matrix {d : ℕ} (k : ℕ) (hk : k ≤ d) :
    basisMultivectorNorm k hk (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  rw [basisMultivectorNorm_upperTriangular
    (Matrix.blockTriangular_one : (1 : Matrix (Fin d) (Fin d) ℝ).IsUpperTriangular)]
  simp

/-- The full `d`-th basis multivector norm of a `d × d` real matrix equals `|g.det|`. -/
public theorem basisMultivectorNorm_self {d : ℕ} {hd : d ≤ d}
    (g : Matrix (Fin d) (Fin d) ℝ) :
    basisMultivectorNorm d hd g = |g.det| := by
  have hcast : Fin.castLE hd = id := funext fun i ↦ Fin.ext rfl
  have hsq : basisMultivectorNorm d hd g ^ 2 = g.det ^ 2 := by
    rw [basisMultivectorNorm_sq, hcast, Matrix.submatrix_id_id,
      Matrix.det_mul, Matrix.det_transpose, pow_two]
  rw [← Real.sqrt_sq (basisMultivectorNorm_nonneg d hd g), hsq,
    Real.sqrt_sq_eq_abs]

end Basic

namespace GeneralLinearGroup

/-- For an invertible real matrix `g`, its `k`-th basis multivector norm equals the product of
the first `k` diagonal entries of its Iwasawa positive-diagonal factor `D`. -/
public theorem basisMultivectorNorm_iwasawa {d k : ℕ} (hk : k ≤ d)
    (g : GL (Fin d) ℝ) :
    basisMultivectorNorm k hk (g : Matrix (Fin d) (Fin d) ℝ) =
      ∏ j : Fin k,
        ((((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.1 : GL (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hk j) (Fin.castLE hk j) := by
  set f := (TauCeti.iwasawaHomeomorph ℝ d).symm g
  let R : Matrix (Fin d) (Fin d) ℝ := (f.1 : GL (Fin d) ℝ)
  let D : Matrix (Fin d) (Fin d) ℝ := (f.2.1 : GL (Fin d) ℝ)
  let Z : Matrix (Fin d) (Fin d) ℝ := (f.2.2 : GL (Fin d) ℝ)
  have hg : (g : Matrix (Fin d) (Fin d) ℝ) = R * (D * Z) := by
    have h := congrArg (fun x : GL (Fin d) ℝ ↦ (x : Matrix (Fin d) (Fin d) ℝ))
      ((TauCeti.iwasawaHomeomorph ℝ d).apply_symm_apply g)
    rw [TauCeti.iwasawaHomeomorph_apply, Algebra.algebraMap_self,
      Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply] at h
    simpa only [R, D, Z, Units.val_mul, Matrix.mul_assoc] using h.symm
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mpr
      (TauCeti.transpose_mul_self_of_mem_unitarySubgroup f.1.2)
  have hD_diag : D = Matrix.diagonal fun i ↦ D i i :=
    TauCeti.coe_eq_diagonal_of_mem_posDiagonalSubgroup f.2.1.2
  have hD_tri : D.IsUpperTriangular := by
    rw [hD_diag]
    exact Matrix.blockTriangular_diagonal _
  have hZ_tri : Z.IsUpperTriangular :=
    TauCeti.UpperUnitriangularGroup.isUpperTriangular f.2.2
  have hDZ_tri : (D * Z).IsUpperTriangular := hD_tri.mul hZ_tri
  have hDZ_diag (i : Fin d) : (D * Z) i i = D i i := by
    rw [Matrix.mul_apply_diag_of_isUpperTriangular hD_tri hZ_tri i]
    change D i i * ((f.2.2 : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) i i = D i i
    rw [TauCeti.UpperUnitriangularGroup.apply_diag f.2.2 i, mul_one]
  have hD_pos (i : Fin d) : 0 < D i i :=
    TauCeti.apply_diag_pos_of_mem_posDiagonalSubgroup f.2.1.2 i
  rw [hg, basisMultivectorNorm_mul_left_orthogonal hR_orth,
    basisMultivectorNorm_upperTriangular hDZ_tri]
  have hprod_eq : (∏ j : Fin k, (D * Z) (Fin.castLE hk j) (Fin.castLE hk j)) =
      ∏ j : Fin k, D (Fin.castLE hk j) (Fin.castLE hk j) :=
    Finset.prod_congr rfl fun j _ ↦ hDZ_diag (Fin.castLE hk j)
  rw [hprod_eq, abs_of_pos (Finset.prod_pos fun j _ ↦ hD_pos (Fin.castLE hk j))]

/-- Every basis multivector norm of an invertible real matrix is strictly positive. -/
theorem basisMultivectorNorm_pos {d : ℕ} (k : ℕ) (hk : k ≤ d)
    (g : GL (Fin d) ℝ) :
    0 < basisMultivectorNorm k hk (g : Matrix (Fin d) (Fin d) ℝ) := by
  rw [basisMultivectorNorm_iwasawa hk g]
  exact Finset.prod_pos fun j _ ↦
    TauCeti.apply_diag_pos_of_mem_posDiagonalSubgroup
      ((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.1.2 (Fin.castLE hk j)

/-- Step recurrence relating consecutive basis multivector norms through the Iwasawa
diagonal factor: $E_{k+1}(g) = E_k(g) D_k$. -/
theorem basisMultivectorNorm_succ_eq {d : ℕ} (k : ℕ) (hk : k + 1 ≤ d)
    (g : GL (Fin d) ℝ) :
    basisMultivectorNorm (k + 1) hk (g : Matrix (Fin d) (Fin d) ℝ) =
      basisMultivectorNorm k (Nat.le_of_succ_le hk)
          (g : Matrix (Fin d) (Fin d) ℝ) *
        ((((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.1 : GL (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ) ⟨k, hk⟩ ⟨k, hk⟩ := by
  rw [basisMultivectorNorm_iwasawa hk g,
    basisMultivectorNorm_iwasawa (Nat.le_of_succ_le hk) g,
    Fin.prod_univ_castSucc]
  rfl

/-- Every Iwasawa diagonal entry is the ratio of consecutive basis multivector norms:
$D_k = E_{k+1}(g) / E_k(g)$. -/
theorem iwasawaDiag_eq_basisMultivectorNorm_div {d : ℕ} (g : GL (Fin d) ℝ)
    (k : Fin d) :
    ((((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.1 : GL (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ) k k =
        basisMultivectorNorm (k.1 + 1) k.isLt (g : Matrix (Fin d) (Fin d) ℝ) /
          basisMultivectorNorm k.1 k.isLt.le (g : Matrix (Fin d) (Fin d) ℝ) := by
  have hsucc := basisMultivectorNorm_succ_eq k.1 k.isLt g
  have hpos := basisMultivectorNorm_pos k.1 k.isLt.le g
  have hk_eta : (⟨k.1, k.isLt⟩ : Fin d) = k := Fin.eta k k.isLt
  rw [hk_eta] at hsucc
  exact (eq_div_iff hpos.ne').mpr (by linarith)

private lemma prod_rpow_eq_prod_prefix_rpow :
    ∀ (n : ℕ) (D : Fin (n + 1) → ℝ) (_ : ∀ k, 0 < D k) (η : Fin (n + 1) → ℝ),
      ∏ k : Fin (n + 1), D k ^ η k =
        (∏ k : Fin n,
          (∏ j : Fin (k.1 + 1), D (Fin.castLE (Nat.succ_le_succ k.isLt.le) j)) ^
            (η k.castSucc - η k.succ)) *
          (∏ j : Fin (n + 1), D j) ^ η (Fin.last n)
  | 0, D, _, η => by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul, Fin.last_zero]
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul, Fin.last_zero]
      rw [Fin.prod_univ_zero, one_mul]
  | n + 1, D, hD, η => by
      let D' : Fin (n + 1) → ℝ := fun k ↦ D k.castSucc
      let η' : Fin (n + 1) → ℝ := fun k ↦ η k.castSucc
      have ih := prod_rpow_eq_prod_prefix_rpow n D' (fun k ↦ hD k.castSucc) η'
      let P : ℝ := ∏ j : Fin (n + 1), D' j
      have hPpos : 0 < P := Finset.prod_pos fun j _ ↦ hD j.castSucc
      have hDlast : 0 < D (Fin.last (n + 1)) := hD (Fin.last (n + 1))
      have hPlast : ∏ j : Fin (n + 2), D j = P * D (Fin.last (n + 1)) :=
        Fin.prod_univ_castSucc D
      have hsub :
          (∏ k : Fin n,
            (∏ j : Fin (k.1 + 1), D' (Fin.castLE (Nat.succ_le_succ k.isLt.le) j)) ^
              (η' k.castSucc - η' k.succ)) =
            ∏ k : Fin n,
              (∏ j : Fin (k.1 + 1),
                D (Fin.castLE (Nat.succ_le_succ k.castSucc.isLt.le) j)) ^
                (η k.castSucc.castSucc - η k.castSucc.succ) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hprod :
            (∏ j : Fin (k.1 + 1), D' (Fin.castLE (Nat.succ_le_succ k.isLt.le) j)) =
              ∏ j : Fin (k.1 + 1),
                D (Fin.castLE (Nat.succ_le_succ k.castSucc.isLt.le) j) :=
          Finset.prod_congr rfl fun j _ ↦ by simp only [D']; congr 1
        have hexp : η' k.castSucc - η' k.succ =
            η k.castSucc.castSucc - η k.castSucc.succ := by
          simp only [η']
          rfl
        rw [hprod, hexp]
      have htail_exp : η' (Fin.last n) = η (Fin.last n).castSucc := rfl
      have htail :
          P ^ η (Fin.last n).castSucc * D (Fin.last (n + 1)) ^ η (Fin.last (n + 1)) =
            P ^ (η (Fin.last n).castSucc - η (Fin.last n).succ) *
              (P * D (Fin.last (n + 1))) ^ η (Fin.last (n + 1)) := by
        have hsucc_last : (Fin.last n).succ = Fin.last (n + 1) := rfl
        rw [hsucc_last, Real.mul_rpow hPpos.le hDlast.le, ← mul_assoc,
          ← Real.rpow_add hPpos, sub_add_cancel]
      rw [Fin.prod_univ_castSucc, ih, hsub, htail_exp, mul_assoc, htail,
        ← mul_assoc, ← hPlast]
      congr 1
      rw [Fin.prod_univ_castSucc]
      congr 1

/-- Successor-dimension form of the generalized Lyapunov exponent telescoping identity:
$\prod_{k=0}^{d} D_k^{\eta_k}
  = \left(\prod_{k=0}^{d-1} E_{k+1}(g)^{\eta_k - \eta_{k+1}}\right) E_{d+1}(g)^{\eta_d}$. -/
theorem prod_iwasawaDiag_rpow_eq_prod_basisMultivectorNorm_rpow_succ {d : ℕ}
    (g : GL (Fin (d + 1)) ℝ) (η : Fin (d + 1) → ℝ) :
    ∏ k : Fin (d + 1),
        ((((TauCeti.iwasawaHomeomorph ℝ (d + 1)).symm g).2.1 :
          GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) k k ^ η k =
      (∏ k : Fin d,
        basisMultivectorNorm (k.1 + 1) (Nat.succ_le_succ k.isLt.le)
            (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ^
          (η k.castSucc - η k.succ)) *
        basisMultivectorNorm (d + 1) le_rfl
          (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ^ η (Fin.last d) := by
  let D : Fin (d + 1) → ℝ := fun k ↦
    ((((TauCeti.iwasawaHomeomorph ℝ (d + 1)).symm g).2.1 :
      GL (Fin (d + 1)) ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) k k
  have hD : ∀ k, 0 < D k := fun k ↦
    TauCeti.apply_diag_pos_of_mem_posDiagonalSubgroup
      ((TauCeti.iwasawaHomeomorph ℝ (d + 1)).symm g).2.1.2 k
  rw [prod_rpow_eq_prod_prefix_rpow d D hD η]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [basisMultivectorNorm_iwasawa (Nat.succ_le_succ k.isLt.le) g]
  · rw [basisMultivectorNorm_iwasawa le_rfl g]
    rfl

/-- Generalized Lyapunov exponent (GLE) telescoping identity for `d ≥ 1`:
$\prod_{k=0}^{d-1} D_k^{\eta_k}
  = \left(\prod_{k=0}^{d-2} E_{k+1}(g)^{\eta_k - \eta_{k+1}}\right) E_d(g)^{\eta_{d-1}}$. -/
theorem prod_iwasawaDiag_rpow_eq_prod_basisMultivectorNorm_rpow {d : ℕ}
    (hd : 1 ≤ d) (g : GL (Fin d) ℝ) (η : Fin d → ℝ) :
    ∏ k : Fin d,
        ((((TauCeti.iwasawaHomeomorph ℝ d).symm g).2.1 : GL (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ) k k ^ η k =
      (∏ k : Fin (d - 1),
        basisMultivectorNorm (k.1 + 1) (Nat.lt_sub_iff_add_lt.mp k.isLt).le
            (g : Matrix (Fin d) (Fin d) ℝ) ^
          (η (Fin.cast (Nat.sub_add_cancel hd) k.castSucc) -
            η (Fin.cast (Nat.sub_add_cancel hd) k.succ))) *
        basisMultivectorNorm d le_rfl (g : Matrix (Fin d) (Fin d) ℝ) ^
          η ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simpa [Fin.last] using
    prod_iwasawaDiag_rpow_eq_prod_basisMultivectorNorm_rpow_succ g η

section WitnessFin2

/-- Concrete non-diagonal `2 × 2` invertible real matrix with columns `(3, 4)` and `(1, 2)` and
determinant `2`, used as a non-vacuity witness for the exterior-norm Iwasawa identities. -/
def witnessFin2 : GL (Fin 2) ℝ :=
  mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 3
      | 0, 1 => 1
      | 1, 0 => 4
      | 1, 1 => 2)
    (by
      rw [Matrix.det_fin_two]
      norm_num)

/-- Entry formula for `Matrix.GeneralLinearGroup.witnessFin2`. -/
theorem witnessFin2_def :
    (witnessFin2 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 3
        | 0, 1 => 1
        | 1, 0 => 4
        | 1, 1 => 2 :=
  rfl

/-- `witnessFin2` is not a diagonal matrix. -/
theorem witnessFin2_not_isDiag :
    ¬ (witnessFin2 : Matrix (Fin 2) (Fin 2) ℝ).IsDiag := by
  intro h
  have h10 : (witnessFin2 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 :=
    h (by decide)
  rw [witnessFin2_def, Matrix.of_apply] at h10
  norm_num at h10

/-- On `witnessFin2`, the first basis multivector norm is `√(3² + 4²) = 5`. -/
theorem basisMultivectorNorm_one_witnessFin2 :
    basisMultivectorNorm 1 (Nat.le_succ 1)
      (witnessFin2 : Matrix (Fin 2) (Fin 2) ℝ) = 5 := by
  rw [basisMultivectorNorm_one_eq_sqrt, witnessFin2_def]
  have hsum : ∑ i : Fin 2, (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (3 : ℝ)
      | 0, 1 => 1
      | 1, 0 => 4
      | 1, 1 => 2) i ⟨0, Nat.le_succ 1⟩ ^ 2 = 5 ^ 2 := by
    rw [Fin.sum_univ_two]
    norm_num
  rw [hsum, Real.sqrt_sq (by norm_num)]

/-- On `witnessFin2`, the second basis multivector norm equals `|det witnessFin2| = 2`. -/
theorem basisMultivectorNorm_two_witnessFin2 :
    basisMultivectorNorm 2 le_rfl (witnessFin2 : Matrix (Fin 2) (Fin 2) ℝ) =
      |(witnessFin2 : Matrix (Fin 2) (Fin 2) ℝ).det| :=
  basisMultivectorNorm_self (witnessFin2 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Concrete evaluation of the second basis multivector norm of `witnessFin2`. -/
theorem basisMultivectorNorm_two_witnessFin2_eq_two :
    basisMultivectorNorm 2 le_rfl
      (witnessFin2 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  rw [basisMultivectorNorm_two_witnessFin2, witnessFin2_def,
    Matrix.det_fin_two]
  norm_num

/-- The Iwasawa diagonal entries of `witnessFin2` are `D₀ = 5` and `D₁ = 2 / 5`. -/
theorem iwasawaDiag_witnessFin2 :
    ((((TauCeti.iwasawaHomeomorph ℝ 2).symm witnessFin2).2.1 : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 5 ∧
      ((((TauCeti.iwasawaHomeomorph ℝ 2).symm witnessFin2).2.1 : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 2 / 5 := by
  refine ⟨?_, ?_⟩
  · rw [iwasawaDiag_eq_basisMultivectorNorm_div witnessFin2 0]
    simp only [Fin.val_zero, zero_add]
    rw [basisMultivectorNorm_zero, div_one]
    exact basisMultivectorNorm_one_witnessFin2
  · rw [iwasawaDiag_eq_basisMultivectorNorm_div witnessFin2 1]
    simp only [Fin.val_one]
    rw [basisMultivectorNorm_two_witnessFin2_eq_two,
      basisMultivectorNorm_one_witnessFin2]

end WitnessFin2

end GeneralLinearGroup

end Matrix

