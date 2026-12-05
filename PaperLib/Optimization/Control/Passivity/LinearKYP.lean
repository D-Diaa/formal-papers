module

public import PaperLib.Optimization.Control.Passivity.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kalman–Yakubovich–Popov Linear Matrix Inequalities and Lead–Lag Transfer Functions

LTI quadratic storage certificates, Scherer–Weiland KYP block matrices on `n ⊕ Unit`, universal
feedthrough obstructions at `η = d`, exact `H∞` and bounded-real storage characterizations of
second-order lead–lag systems, and first-order lag box-invariance lemmas.

## Main declarations

- **Affine LTI & storage**: `affineLTIDrift`, `affineLTIOutput`, `quadraticStorage`,
  `hasFDerivAt_quadraticStorage`, `fderiv_quadraticStorage`, `contDiff_quadraticStorage`.
- **KYP block matrices & LMI sufficiency**: `kypLyapunovBlock`, `kypSupplyBlock`, `kypMatrix`,
  `kypLyapunovBlock_eq_transpose_mul`, `kypSupplyBlock_eq_neg_transpose_mul`,
  `dotProduct_kypMatrix_mulVec`, `dotProduct_kypMatrix_passivity`,
  `dotProduct_kypMatrix_boundedReal`, `finSumUnitEquiv`, `finTwoSumUnitEquiv`,
  `posSemidef_neg_kypMatrix_iff`, `posSemidef_neg_kypMatrix_iff_submatrix`,
  `hasLocalInputStrictPassivityStorage_affineLTI_of_kyp`,
  `hasLocalInputStrictPassivityStorage_affineLTI_of_neg_kyp_posSemidef`,
  `hasBoundedRealStorage_affineLTI_of_kyp`.
- **Feedthrough obstructions**: `not_posSemidef_neg_of_exists_pos`,
  `dotProduct_kypMatrix_passivity_zero_one`, `exists_pos_kypMatrix_of_gt_feedthrough`,
  `exists_pos_kypMatrix_at_feedthrough_of_ne`,
  `mulVec_eq_half_smul_of_kypMatrix_at_feedthrough_nonpos`,
  `exists_pos_kypMatrix_at_feedthrough_of_output_zero`,
  `exists_pos_kypMatrix_at_feedthrough_of_relDeg_ge_two`.
- **Lead–lag `H∞` & realization**: `leadLagTransfer`, `norm_sq_leadLagTransfer_I_mul`,
  `bddAbove_norm_leadLagTransfer_range`, `forall_norm_leadLagTransfer_le_iff`,
  `sSup_norm_leadLagTransfer_eq_iff`, `iSup_norm_leadLagTransfer_eq_iff`, `leadLagDrift`,
  `leadLagOutput`, `leadLagStorageMatrix`, `det_leadLagStorageMatrix`,
  `posDef_leadLagStorageMatrix`, `leadLagStorage`, `leadLagStorage_dissipation_eq`,
  `hasBoundedRealStorage_leadLag`.
- **Box invariance**: `scalarLag_le_of_input_le`, `scalarLag_ge_of_input_ge`,
  `scalarLag_mem_Icc_of_input_mem_Icc`, `leadLag_fst_mem_Icc`, `leadLag_snd_mem_Icc`,
  `leadLag_mem_Icc`.
-/

public section

open Matrix Set

namespace PaperLib.Dynamics

/-! ### 1. Affine LTI dynamics and quadratic storage -/

section AffineLTI
variable {n : Type*} [Fintype n]

/-- Affine linear time-invariant drift `A *ᵥ x + u • B + b₀` on `n → ℝ`. -/
@[expose]
def affineLTIDrift (A : Matrix n n ℝ) (B b₀ x : n → ℝ) (u : ℝ) : n → ℝ := A *ᵥ x + u • B + b₀

@[simp, grind =] theorem affineLTIDrift_apply (A : Matrix n n ℝ) (B b₀ x : n → ℝ) (u : ℝ) :
    affineLTIDrift A B b₀ x u = A *ᵥ x + u • B + b₀ := rfl

/-- Difference of two evaluations of `affineLTIDrift` eliminates `b₀`. -/
theorem affineLTIDrift_sub_eq (A : Matrix n n ℝ) (B b₀ x xStar : n → ℝ) (u uStar : ℝ) :
    affineLTIDrift A B b₀ x u - affineLTIDrift A B b₀ xStar uStar =
      A *ᵥ (x - xStar) + (u - uStar) • B := by
  simp only [affineLTIDrift_apply, mulVec_sub, sub_smul]; abel

/-- Around an equilibrium `affineLTIDrift A B b₀ xStar uStar = 0`, the drift is linear. -/
theorem affineLTIDrift_eq_of_eq_zero {A : Matrix n n ℝ} {B b₀ xStar : n → ℝ} {uStar : ℝ}
    (heq : affineLTIDrift A B b₀ xStar uStar = 0) (x : n → ℝ) (u : ℝ) :
    affineLTIDrift A B b₀ x u = A *ᵥ (x - xStar) + (u - uStar) • B := by
  rw [← sub_zero (affineLTIDrift A B b₀ x u), ← heq, affineLTIDrift_sub_eq]

/-- Affine linear time-invariant scalar output `dotProduct C x + d * u + d₀` on `n → ℝ`. -/
@[expose]
def affineLTIOutput (C : n → ℝ) (d d₀ : ℝ) (x : n → ℝ) (u : ℝ) : ℝ := dotProduct C x + d * u + d₀

@[simp, grind =] theorem affineLTIOutput_apply (C : n → ℝ) (d d₀ : ℝ) (x : n → ℝ) (u : ℝ) :
    affineLTIOutput C d d₀ x u = dotProduct C x + d * u + d₀ := rfl

/-- Difference of two evaluations of `affineLTIOutput` eliminates `d₀`. -/
theorem affineLTIOutput_sub_eq (C : n → ℝ) (d d₀ : ℝ) (x xStar : n → ℝ) (u uStar : ℝ) :
    affineLTIOutput C d d₀ x u - affineLTIOutput C d d₀ xStar uStar =
      dotProduct C (x - xStar) + d * (u - uStar) := by
  simp only [affineLTIOutput_apply, dotProduct_sub]; ring

/-- Shifted quadratic storage `V_M(x) = (x - xStar)ᵀ M (x - xStar)` on `n → ℝ`. -/
@[expose]
def quadraticStorage (M : Matrix n n ℝ) (xStar x : n → ℝ) : ℝ :=
  dotProduct (x - xStar) (M *ᵥ (x - xStar))

@[simp, grind =] theorem quadraticStorage_apply (M : Matrix n n ℝ) (xStar x : n → ℝ) :
    quadraticStorage M xStar x = dotProduct (x - xStar) (M *ᵥ (x - xStar)) := rfl

@[grind =] theorem quadraticStorage_self (M : Matrix n n ℝ) (xStar : n → ℝ) :
    quadraticStorage M xStar xStar = 0 := by simp [quadraticStorage_apply]

/-- A positive semidefinite matrix yields a nonnegative quadratic storage. -/
theorem quadraticStorage_nonneg_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (xStar x : n → ℝ) : 0 ≤ quadraticStorage M xStar x := by
  simpa only [quadraticStorage_apply, star_trivial] using hM.dotProduct_mulVec_nonneg (x - xStar)

/-- A positive definite matrix yields strictly positive quadratic storage away from `xStar`. -/
theorem quadraticStorage_pos_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) {xStar x : n → ℝ}
    (hne : x ≠ xStar) : 0 < quadraticStorage M xStar x := by
  simpa only [quadraticStorage_apply, star_trivial] using
    hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)

/-- For positive definite `M`, `quadraticStorage M xStar x = 0` holds iff `x = xStar`. -/
theorem quadraticStorage_eq_zero_iff_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef)
    (xStar x : n → ℝ) : quadraticStorage M xStar x = 0 ↔ x = xStar :=
  ⟨fun hv ↦ by by_contra hne; exact (quadraticStorage_pos_of_posDef hM hne).ne' hv,
   fun h ↦ by rw [h, quadraticStorage_self]⟩

private lemma quadraticStorage_eq_sum (M : Matrix n n ℝ) (xStar : n → ℝ) :
    quadraticStorage M xStar = fun z : n → ℝ ↦
      ∑ i : n, ∑ j : n, M i j * ((z i - xStar i) * (z j - xStar j)) := by
  ext z; simp only [quadraticStorage_apply, dotProduct, mulVec, Pi.sub_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Fréchet derivative of `quadraticStorage M xStar` for a symmetric matrix `M`. -/
theorem hasFDerivAt_quadraticStorage {M : Matrix n n ℝ} (hM : M.IsSymm) (xStar x : n → ℝ) :
    HasFDerivAt (quadraticStorage M xStar)
      ((2 : ℝ) • ∑ i : n, (M *ᵥ (x - xStar)) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) x := by
  rw [quadraticStorage_eq_sum]
  let p (i : n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i
  refine (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    ((((p i).hasFDerivAt.sub_const (xStar i)).mul
      ((p j).hasFDerivAt.sub_const (xStar j))).const_mul (M i j))).congr_fderiv ?_
  ext v
  simp only [p, smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mulVec, dotProduct, Pi.sub_apply]
  have hsp : ∀ i j : n, M i j * ((x i - xStar i) * v j + (x j - xStar j) * v i) =
      M i j * (x i - xStar i) * v j + M i j * (x j - xStar j) * v i := fun _ _ ↦ by ring
  simp_rw [hsp, Finset.sum_add_distrib]
  have hsym : ∑ i : n, ∑ j : n, M i j * (x i - xStar i) * v j =
      ∑ i : n, ∑ j : n, M i j * (x j - xStar j) * v i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply j i]
  rw [hsym]; simp only [Finset.sum_mul]; ring

/-- Directional Fréchet derivative formula for `quadraticStorage` when `M` is symmetric. -/
theorem fderiv_quadraticStorage {M : Matrix n n ℝ} (hM : M.IsSymm) (xStar x v : n → ℝ) :
    fderiv ℝ (quadraticStorage M xStar) x v = 2 * dotProduct (x - xStar) (M *ᵥ v) := by
  rw [(hasFDerivAt_quadraticStorage hM xStar x).fderiv]
  have heq : (∑ i : n, (M *ᵥ (x - xStar)) i * v i) = dotProduct (x - xStar) (M *ᵥ v) := by
    change dotProduct (M *ᵥ (x - xStar)) v = dotProduct (x - xStar) (M *ᵥ v)
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, heq]

/-- Smoothness (`C^∞`) of the shifted quadratic storage `quadraticStorage M xStar`. -/
theorem contDiff_quadraticStorage (M : Matrix n n ℝ) (xStar : n → ℝ) :
    ContDiff ℝ ⊤ (quadraticStorage M xStar) := by
  rw [quadraticStorage_eq_sum]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ contDiff_const.mul
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).contDiff.sub contDiff_const).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).contDiff.sub contDiff_const))
end AffineLTI

/-! ### 2. Scherer–Weiland KYP block matrices and LMI passivity -/

section KYPSupplyBlock
variable {n : Type*} (C : n → ℝ) (d Q S R : ℝ)
/-- Negated `(Q, S, R)`-supply block matrix `-W_{Q, S, R}` on `n ⊕ Unit`. -/
@[expose]
def kypSupplyBlock : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-(R • Matrix.vecMulVec C C))
    (Matrix.of fun i (_ : Unit) ↦ -((S + R * d) * C i))
    (Matrix.of fun (_ : Unit) j ↦ -((S + R * d) * C j))
    (Matrix.of fun (_ _ : Unit) ↦ -(Q + 2 * S * d + R * d ^ 2))

@[simp, grind =] theorem kypSupplyBlock_inl_inl (i j : n) :
    kypSupplyBlock C d Q S R (Sum.inl i) (Sum.inl j) = -(R * (C i * C j)) := rfl

@[simp, grind =] theorem kypSupplyBlock_inl_inr (i : n) (u : Unit) :
    kypSupplyBlock C d Q S R (Sum.inl i) (Sum.inr u) = -((S + R * d) * C i) := rfl

@[simp, grind =] theorem kypSupplyBlock_inr_inl (u : Unit) (j : n) :
    kypSupplyBlock C d Q S R (Sum.inr u) (Sum.inl j) = -((S + R * d) * C j) := rfl

@[simp, grind =] theorem kypSupplyBlock_inr_inr (u v : Unit) :
    kypSupplyBlock C d Q S R (Sum.inr u) (Sum.inr v) = -(Q + 2 * S * d + R * d ^ 2) := rfl

/-- `kypSupplyBlock C d Q S R` is always symmetric. -/
theorem kypSupplyBlock_isSymm : (kypSupplyBlock C d Q S R).IsSymm := by
  ext i j; cases i <;> cases j <;> simp [transpose_apply, mul_comm]

/-- Congruence factorization `kypSupplyBlock = -Tᵀ * [[Q, S], [S, R]] * T`. -/
theorem kypSupplyBlock_eq_neg_transpose_mul :
    let T : Matrix (Fin 2) (n ⊕ Unit) ℝ := Matrix.of fun r ↦ match r with
      | 0 => Sum.elim 0 (fun _ ↦ 1) | 1 => Sum.elim C (fun _ ↦ d)
    kypSupplyBlock C d Q S R = -Tᵀ * Matrix.of (fun r s : Fin 2 ↦ match r, s with
      | 0, 0 => Q | 0, 1 => S | 1, 0 => S | 1, 1 => R) * T := by
  intro T; ext i j; cases i <;> cases j <;> simp only [T, kypSupplyBlock_inl_inl,
    kypSupplyBlock_inl_inr, kypSupplyBlock_inr_inl, kypSupplyBlock_inr_inr, Matrix.neg_mul,
    Matrix.neg_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] <;> ring
end KYPSupplyBlock

section KYPBlockMatrices
variable {n : Type*} [Fintype n]

section Defs
variable (A : Matrix n n ℝ) (B : n → ℝ) (M : Matrix n n ℝ)
/-- Lyapunov block matrix `[[Aᵀ * M + M * A, M *ᵥ B], [B ᵥ* M, 0]]` on `n ⊕ Unit`. -/
@[expose]
def kypLyapunovBlock : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Aᵀ * M + M * A) (Matrix.of fun i (_ : Unit) ↦ (M *ᵥ B) i)
    (Matrix.of fun (_ : Unit) j ↦ (B ᵥ* M) j) 0

@[simp, grind =] theorem kypLyapunovBlock_inl_inl (i j : n) :
    kypLyapunovBlock A B M (Sum.inl i) (Sum.inl j) = (Aᵀ * M + M * A) i j := rfl

@[simp, grind =] theorem kypLyapunovBlock_inl_inr (i : n) (u : Unit) :
    kypLyapunovBlock A B M (Sum.inl i) (Sum.inr u) = (M *ᵥ B) i := rfl

@[simp, grind =] theorem kypLyapunovBlock_inr_inl (u : Unit) (j : n) :
    kypLyapunovBlock A B M (Sum.inr u) (Sum.inl j) = (B ᵥ* M) j := rfl

@[simp, grind =] theorem kypLyapunovBlock_inr_inr (u v : Unit) :
    kypLyapunovBlock A B M (Sum.inr u) (Sum.inr v) = 0 := rfl

/-- Congruence factorization `kypLyapunovBlock = Lᵀ * J_M * L` (for arbitrary `M`). -/
theorem kypLyapunovBlock_eq_transpose_mul [DecidableEq n] :
    let L := Matrix.fromBlocks (1 : Matrix n n ℝ) (0 : Matrix n Unit ℝ) A
      (Matrix.of fun i (_ : Unit) ↦ B i)
    kypLyapunovBlock A B M = Lᵀ * Matrix.fromBlocks (0 : Matrix n n ℝ) M M 0 * L := by
  intro L; rw [kypLyapunovBlock, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_one, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, zero_add, add_zero, Matrix.fromBlocks_inj, true_and, and_true]
  exact ⟨by ext i u; simp [Matrix.mul_apply, mulVec, dotProduct],
    by ext u j; simp [Matrix.mul_apply, vecMul, dotProduct]⟩
end Defs

section MatrixAPI
variable (A : Matrix n n ℝ) (B C : n → ℝ) (d : ℝ) (M : Matrix n n ℝ) (Q S R : ℝ)
/-- The Scherer–Weiland KYP block matrix `kypLyapunovBlock + kypSupplyBlock` on `n ⊕ Unit`. -/
@[expose]
def kypMatrix : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  kypLyapunovBlock A B M + kypSupplyBlock C d Q S R

@[simp, grind =] theorem kypMatrix_inl_inl (i j : n) :
    kypMatrix A B C d M Q S R (Sum.inl i) (Sum.inl j) =
      (Aᵀ * M + M * A) i j + -(R * (C i * C j)) := rfl

@[simp, grind =] theorem kypMatrix_inl_inr (i : n) (u : Unit) :
    kypMatrix A B C d M Q S R (Sum.inl i) (Sum.inr u) = (M *ᵥ B) i + -((S + R * d) * C i) := rfl

@[simp, grind =] theorem kypMatrix_inr_inl (u : Unit) (j : n) :
    kypMatrix A B C d M Q S R (Sum.inr u) (Sum.inl j) = (B ᵥ* M) j + -((S + R * d) * C j) := rfl

@[simp, grind =] theorem kypMatrix_inr_inr (u v : Unit) :
    kypMatrix A B C d M Q S R (Sum.inr u) (Sum.inr v) = -(Q + 2 * S * d + R * d ^ 2) := by
  simp [kypMatrix]
end MatrixAPI

/-- `kypLyapunovBlock A B M` is symmetric whenever `M` is symmetric. -/
theorem kypLyapunovBlock_isSymm (A : Matrix n n ℝ) (B : n → ℝ) {M : Matrix n n ℝ}
    (hM : M.IsSymm) : (kypLyapunovBlock A B M).IsSymm := by
  ext i j; cases i <;> cases j
  · exact congrArg (fun X : Matrix n n ℝ ↦ X _ _) (show (Aᵀ * M + M * A)ᵀ = Aᵀ * M + M * A by
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hM.eq, add_comm])
  · simp only [transpose_apply, kypLyapunovBlock_inr_inl, kypLyapunovBlock_inl_inr,
      ← mulVec_transpose, hM.eq]
  · simp only [transpose_apply, kypLyapunovBlock_inr_inl, kypLyapunovBlock_inl_inr,
      ← mulVec_transpose, hM.eq]
  · simp [transpose_apply]

/-- `kypMatrix A B C d M Q S R` is symmetric whenever `M` is symmetric. -/
theorem kypMatrix_isSymm (A : Matrix n n ℝ) (B C : n → ℝ) (d : ℝ) {M : Matrix n n ℝ}
    (hM : M.IsSymm) (Q S R : ℝ) : (kypMatrix A B C d M Q S R).IsSymm :=
  (kypLyapunovBlock_isSymm A B hM).add (kypSupplyBlock_isSymm C d Q S R)

/-- `kypMatrix A B C d M Q S R` is Hermitian whenever `M` is Hermitian. -/
theorem kypMatrix_isHermitian (A : Matrix n n ℝ) (B C : n → ℝ) (d : ℝ) {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (Q S R : ℝ) : (kypMatrix A B C d M Q S R).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    (kypMatrix_isSymm A B C d (Matrix.isHermitian_iff_isSymm.mp hM) Q S R)

private lemma dotProduct_fromBlocks_elim (P : Matrix n n ℝ) (Q : Matrix n Unit ℝ)
    (R : Matrix Unit n ℝ) (S : Matrix Unit Unit ℝ) (e : n → ℝ) (δ : ℝ) :
    dotProduct (Sum.elim e (fun _ ↦ δ)) (Matrix.fromBlocks P Q R S *ᵥ Sum.elim e (fun _ ↦ δ)) =
      dotProduct e (P *ᵥ e) + δ * (∑ i : n, e i * Q i ()) + δ * (∑ j : n, R () j * e j) +
        δ * (S () () * δ) := by
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    Fintype.sum_unique (ι := Unit)]
  have h1 : ∑ i : n, e i * (Q *ᵥ fun _ ↦ δ) i = δ * ∑ i : n, e i * Q i () := by
    simp only [mulVec, dotProduct, Fintype.sum_unique (ι := Unit), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change dotProduct e (P *ᵥ e) + (∑ i : n, e i * (Q *ᵥ fun _ ↦ δ) i) +
    (δ * (R *ᵥ e) () + δ * (S *ᵥ fun _ ↦ δ) ()) = _
  rw [h1, show δ * (R *ᵥ e) () = δ * ∑ j : n, R () j * e j by simp [mulVec, dotProduct],
    show δ * (S *ᵥ fun _ ↦ δ) () = δ * (S () () * δ) by simp [mulVec, dotProduct]]; ring

/-- Exact quadratic form of `kypLyapunovBlock A B M` for symmetric `M`. -/
theorem dotProduct_kypLyapunovBlock_mulVec (A : Matrix n n ℝ) (B : n → ℝ) {M : Matrix n n ℝ}
    (hM : M.IsSymm) (e : n → ℝ) (δ : ℝ) :
    dotProduct (Sum.elim e (fun _ ↦ δ)) (kypLyapunovBlock A B M *ᵥ Sum.elim e (fun _ ↦ δ)) =
      2 * dotProduct e (M *ᵥ (A *ᵥ e + δ • B)) := by
  rw [kypLyapunovBlock, dotProduct_fromBlocks_elim]
  simp only [Matrix.of_apply, Matrix.zero_apply, zero_mul, mul_zero, add_zero, add_mulVec,
    dotProduct_add]
  have hsym1 : dotProduct e ((Aᵀ * M) *ᵥ e) = dotProduct e (M *ᵥ (A *ᵥ e)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec,
      ← mulVec_transpose, hM.eq, dotProduct_comm]
  have hsym2 : (∑ j : n, (B ᵥ* M) j * e j) = dotProduct e (M *ᵥ B) := by
    change dotProduct (B ᵥ* M) e = dotProduct e (M *ᵥ B)
    rw [← mulVec_transpose, hM.eq, dotProduct_comm]
  change _ + δ * dotProduct e (M *ᵥ B) + _ = _
  rw [hsym1, hsym2, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul]; ring

/-- Exact quadratic form of `kypSupplyBlock C d Q S R`. -/
theorem dotProduct_kypSupplyBlock_mulVec (C : n → ℝ) (d Q S R : ℝ) (e : n → ℝ) (δ : ℝ) :
    dotProduct (Sum.elim e (fun _ ↦ δ)) (kypSupplyBlock C d Q S R *ᵥ Sum.elim e (fun _ ↦ δ)) =
      -(Q * δ ^ 2 + 2 * S * δ * (dotProduct C e + d * δ) + R * (dotProduct C e + d * δ) ^ 2) := by
  rw [kypSupplyBlock, dotProduct_fromBlocks_elim]; simp only [Matrix.of_apply]
  have htl : dotProduct e (-(R • Matrix.vecMulVec C C) *ᵥ e) = -R * (dotProduct C e) ^ 2 := by
    simp only [dotProduct, mulVec, Matrix.neg_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul]; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have htr : ∑ i : n, e i * -((S + R * d) * C i) = -((S + R * d) * dotProduct C e) := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hbl : ∑ j : n, -((S + R * d) * C j) * e j = -((S + R * d) * dotProduct C e) := by
    rw [← htr]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htl, htr, hbl]; ring

section QuadForm
variable (A : Matrix n n ℝ) (B C : n → ℝ) (d : ℝ) {M : Matrix n n ℝ}
/-- Exact Scherer–Weiland KYP quadratic form identity for symmetric `M` and any `(Q, S, R)`. -/
theorem dotProduct_kypMatrix_mulVec (hM : M.IsSymm) (Q S R : ℝ) (e : n → ℝ) (δ : ℝ) :
    dotProduct (Sum.elim e (fun _ ↦ δ)) (kypMatrix A B C d M Q S R *ᵥ Sum.elim e (fun _ ↦ δ)) =
      2 * dotProduct e (M *ᵥ (A *ᵥ e + δ • B)) -
        (Q * δ ^ 2 + 2 * S * δ * (dotProduct C e + d * δ) + R * (dotProduct C e + d * δ) ^ 2) := by
  rw [kypMatrix, add_mulVec, dotProduct_add, dotProduct_kypLyapunovBlock_mulVec A B hM e δ,
    dotProduct_kypSupplyBlock_mulVec C d Q S R e δ]; ring

/-- Input-strict passivity specialization `(Q, S, R) = (-η, 1 / 2, 0)` of the KYP form. -/
theorem dotProduct_kypMatrix_passivity (hM : M.IsSymm) (η : ℝ) (e : n → ℝ) (δ : ℝ) :
    dotProduct (Sum.elim e (fun _ ↦ δ))
      (kypMatrix A B C d M (-η) (1 / 2) 0 *ᵥ Sum.elim e (fun _ ↦ δ)) =
      2 * dotProduct e (M *ᵥ (A *ᵥ e + δ • B)) - (δ * (dotProduct C e + d * δ) - η * δ ^ 2) := by
  rw [dotProduct_kypMatrix_mulVec A B C d hM (-η) (1 / 2) 0 e δ]; ring

/-- Bounded-real specialization `(Q, S, R) = (K ^ 2, 0, -1)` of the KYP quadratic form. -/
theorem dotProduct_kypMatrix_boundedReal (hM : M.IsSymm) (K : ℝ) (e : n → ℝ) (δ : ℝ) :
    dotProduct (Sum.elim e (fun _ ↦ δ))
      (kypMatrix A B C d M (K ^ 2) 0 (-1) *ᵥ Sum.elim e (fun _ ↦ δ)) =
      2 * dotProduct e (M *ᵥ (A *ᵥ e + δ • B)) + (dotProduct C e + d * δ) ^ 2 - K ^ 2 * δ ^ 2 := by
  rw [dotProduct_kypMatrix_mulVec A B C d hM (K ^ 2) 0 (-1) e δ]; ring
end QuadForm

/-- The negative KYP matrix is positive semidefinite iff its quadratic form is nonpositive. -/
theorem posSemidef_neg_kypMatrix_iff {A : Matrix n n ℝ} {B C : n → ℝ} {d : ℝ}
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (Q S R : ℝ) :
    (-kypMatrix A B C d M Q S R).PosSemidef ↔
      ∀ v : n ⊕ Unit → ℝ, dotProduct v (kypMatrix A B C d M Q S R *ᵥ v) ≤ 0 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨fun h v ↦ by simpa [star_trivial, neg_mulVec, dotProduct_neg] using h.2 v,
    fun h ↦ ⟨(kypMatrix_isHermitian A B C d hM Q S R).neg, fun v ↦ by
      simpa [star_trivial, neg_mulVec, dotProduct_neg] using h v⟩⟩

/-- Transporting `(-kypMatrix ...).PosSemidef` across any index equivalence `e : m ≃ n ⊕ Unit`. -/
theorem posSemidef_neg_kypMatrix_iff_submatrix {m : Type*} (A : Matrix n n ℝ) (B C : n → ℝ)
    (d : ℝ) (M : Matrix n n ℝ) (Q S R : ℝ) (e : m ≃ n ⊕ Unit) :
    (-kypMatrix A B C d M Q S R).PosSemidef ↔
      (-((kypMatrix A B C d M Q S R).submatrix e e)).PosSemidef :=
  (Matrix.posSemidef_submatrix_equiv (M := -kypMatrix A B C d M Q S R) e).symm

section LMISufficiency
variable {A : Matrix n n ℝ} {B C b₀ : n → ℝ} {d d₀ : ℝ} {M : Matrix n n ℝ}
  {xStar : n → ℝ} {uStar : ℝ}

/-- KYP LMI sufficiency for global input-strict passivity with quadratic storage. -/
theorem hasLocalInputStrictPassivityStorage_affineLTI_of_kyp {η : ℝ} (hM : M.PosDef) (hη : 0 < η)
    (heq : affineLTIDrift A B b₀ xStar uStar = 0)
    (hkyp : ∀ v : n ⊕ Unit → ℝ, dotProduct v (kypMatrix A B C d M (-η) (1 / 2) 0 *ᵥ v) ≤ 0) :
    HasLocalInputStrictPassivityStorage (affineLTIDrift A B b₀) (affineLTIOutput C d d₀) xStar
      uStar univ univ (quadraticStorage M xStar) (fun e ↦ η * e ^ 2) η :=
  { index_pos := hη, isOpen_state := isOpen_univ, mem_state := mem_univ xStar,
    isOpen_input := isOpen_univ, mem_input := mem_univ uStar,
    contDiffOn := ((contDiff_quadraticStorage M xStar).of_le le_top).contDiffOn,
    storage_zero := quadraticStorage_self M xStar,
    storage_pos := fun _ _ hne ↦ quadraticStorage_pos_of_posDef hM hne,
    dissipation_zero := by ring, dissipation_nonneg := fun e ↦ mul_nonneg hη.le (sq_nonneg e),
    dissipation_ge := fun _ ↦ le_rfl,
    supply_le := fun x _ u _ ↦ by
      have hsym := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
      rw [fderiv_quadraticStorage hsym xStar x (affineLTIDrift A B b₀ x u),
        affineLTIDrift_eq_of_eq_zero heq x u, affineLTIOutput_sub_eq]
      have hle := hkyp (Sum.elim (x - xStar) (fun _ ↦ u - uStar))
      rw [dotProduct_kypMatrix_passivity A B C d hsym η (x - xStar) (u - uStar)] at hle
      linarith }

/-- `Matrix.PosSemidef`-form KYP LMI sufficiency for global input-strict passivity. -/
theorem hasLocalInputStrictPassivityStorage_affineLTI_of_neg_kyp_posSemidef {η : ℝ}
    (hM : M.PosDef) (hη : 0 < η) (heq : affineLTIDrift A B b₀ xStar uStar = 0)
    (hkyp : (-kypMatrix A B C d M (-η) (1 / 2) 0).PosSemidef) :
    HasLocalInputStrictPassivityStorage (affineLTIDrift A B b₀) (affineLTIOutput C d d₀) xStar
      uStar univ univ (quadraticStorage M xStar) (fun e ↦ η * e ^ 2) η :=
  hasLocalInputStrictPassivityStorage_affineLTI_of_kyp hM hη heq
    ((posSemidef_neg_kypMatrix_iff hM.isHermitian (-η) (1 / 2) 0).mp hkyp)

/-- Bounded-real KYP LMI sufficiency: nonpositivity at `(K ^ 2, 0, -1)` certifies `L₂`-gain `K`. -/
theorem hasBoundedRealStorage_affineLTI_of_kyp {K : ℝ} (hM : M.PosDef) (hK : 0 < K)
    (heq : affineLTIDrift A B b₀ xStar uStar = 0)
    (hkyp : ∀ v : n ⊕ Unit → ℝ, dotProduct v (kypMatrix A B C d M (K ^ 2) 0 (-1) *ᵥ v) ≤ 0) :
    HasBoundedRealStorage (affineLTIDrift A B b₀) (affineLTIOutput C d d₀) xStar uStar K univ univ
      (quadraticStorage M xStar) :=
  { gain_pos := hK, isOpen_state := isOpen_univ, mem_state := mem_univ xStar,
    isOpen_input := isOpen_univ, mem_input := mem_univ uStar,
    contDiffOn := ((contDiff_quadraticStorage M xStar).of_le le_top).contDiffOn,
    storage_zero := quadraticStorage_self M xStar,
    storage_pos := fun _ _ hne ↦ quadraticStorage_pos_of_posDef hM hne,
    dissipation_le := fun x _ u _ ↦ by
      have hsym := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
      rw [fderiv_quadraticStorage hsym xStar x (affineLTIDrift A B b₀ x u),
        affineLTIDrift_eq_of_eq_zero heq x u, affineLTIOutput_sub_eq]
      have hle := hkyp (Sum.elim (x - xStar) (fun _ ↦ u - uStar))
      rw [dotProduct_kypMatrix_boundedReal A B C d hsym K (x - xStar) (u - uStar)] at hle
      linarith }
end LMISufficiency
end KYPBlockMatrices

section FinIndexBridge
/-- Reindexing equivalence `Fin m ⊕ Unit ≃ Fin (m + 1)` placing `Unit` at `Fin.last m`. -/
@[expose]
def finSumUnitEquiv (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc fun _ ↦ Fin.last m
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv := fun x ↦ by cases x with | inl _ => simp | inr u => cases u; simp
  right_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

@[simp, grind =] theorem finSumUnitEquiv_inl (m : ℕ) (i : Fin m) :
    finSumUnitEquiv m (Sum.inl i) = i.castSucc := rfl

@[simp, grind =] theorem finSumUnitEquiv_inr (m : ℕ) (u : Unit) :
    finSumUnitEquiv m (Sum.inr u) = Fin.last m := rfl

@[simp, grind =] theorem finSumUnitEquiv_symm_castSucc (m : ℕ) (i : Fin m) :
    (finSumUnitEquiv m).symm i.castSucc = Sum.inl i := by simp [finSumUnitEquiv]

@[simp, grind =] theorem finSumUnitEquiv_symm_last (m : ℕ) :
    (finSumUnitEquiv m).symm (Fin.last m) = Sum.inr () := by simp [finSumUnitEquiv]

/-- Explicit `Fin 2 ⊕ Unit ≃ Fin 3` bridge equivalence for checking `3 × 3` LMI certificates. -/
abbrev finTwoSumUnitEquiv : Fin 2 ⊕ Unit ≃ Fin 3 := finSumUnitEquiv 2

@[simp, grind =] theorem finTwoSumUnitEquiv_symm_zero : finTwoSumUnitEquiv.symm 0 = Sum.inl 0 := rfl

@[simp, grind =] theorem finTwoSumUnitEquiv_symm_one : finTwoSumUnitEquiv.symm 1 = Sum.inl 1 := rfl

@[simp, grind =] theorem finTwoSumUnitEquiv_symm_two : finTwoSumUnitEquiv.symm 2 = Sum.inr () := rfl
end FinIndexBridge

/-! ### 3. Universal KYP feedthrough obstructions -/

section FeedthroughObstruction

/-- Any vector yielding a strictly positive quadratic form rules out `(-K).PosSemidef`. -/
theorem not_posSemidef_neg_of_exists_pos {m : Type*} [Fintype m] {K : Matrix m m ℝ}
    (h : ∃ v : m → ℝ, 0 < dotProduct v (K *ᵥ v)) : ¬ (-K).PosSemidef := fun hpsd ↦ by
  obtain ⟨v, hv⟩ := h
  have hle := hpsd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg] at hle; linarith

variable {n : Type*} [Fintype n] (A : Matrix n n ℝ)

/-- Evaluating the passivity KYP quadratic form on `(0, 1)` yields `η - d` for arbitrary `M`. -/
theorem dotProduct_kypMatrix_passivity_zero_one (B C : n → ℝ) (d : ℝ) (M : Matrix n n ℝ) (η : ℝ) :
    dotProduct (Sum.elim (0 : n → ℝ) (fun _ ↦ (1 : ℝ)))
      (kypMatrix A B C d M (-η) (1 / 2) 0 *ᵥ Sum.elim (0 : n → ℝ) (fun _ ↦ (1 : ℝ))) = η - d := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_unique (ι := Unit), one_mul,
    mul_one, kypMatrix_inr_inr]; ring

/-- Universal super-feedthrough obstruction: for any `M` and `η > d`, the passivity KYP matrix
takes value `η - d > 0` on `(0, 1)`. -/
theorem exists_pos_kypMatrix_of_gt_feedthrough (B C : n → ℝ) {d : ℝ} (M : Matrix n n ℝ) {η : ℝ}
    (hη : d < η) :
    ∃ v : n ⊕ Unit → ℝ, 0 < dotProduct v (kypMatrix A B C d M (-η) (1 / 2) 0 *ᵥ v) :=
  ⟨Sum.elim 0 (fun _ ↦ 1), by rw [dotProduct_kypMatrix_passivity_zero_one]; linarith⟩

/-- Critical-threshold obstruction: at `η = d`, whenever `M *ᵥ B - (1 / 2 : ℝ) • C ≠ 0` the
passivity KYP quadratic form attains a strictly positive value. -/
theorem exists_pos_kypMatrix_at_feedthrough_of_ne (B C : n → ℝ) (d : ℝ) {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hq : M *ᵥ B - (1 / 2 : ℝ) • C ≠ 0) :
    ∃ v : n ⊕ Unit → ℝ, 0 < dotProduct v (kypMatrix A B C d M (-d) (1 / 2) 0 *ᵥ v) := by
  set q : n → ℝ := M *ᵥ B - (1 / 2 : ℝ) • C
  have hqq : 0 < dotProduct q q := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hq
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (q i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  set a : ℝ := 2 * dotProduct q (M *ᵥ (A *ᵥ q))
  set t : ℝ := (|a| + 1) / (2 * dotProduct q q)
  refine ⟨Sum.elim q (fun _ ↦ t), ?_⟩
  rw [dotProduct_kypMatrix_passivity A B C d hM d q t]
  have hq_dot : dotProduct q q = dotProduct q (M *ᵥ B) - (1 / 2 : ℝ) * dotProduct C q := by
    simp only [q, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm C q]
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hid : 2 * (dotProduct q (M *ᵥ (A *ᵥ q)) + t * dotProduct q (M *ᵥ B)) -
      (t * (dotProduct C q + d * t) - d * t ^ 2) = a + 2 * t * dotProduct q q := by
    rw [hq_dot]; dsimp only [a]; ring
  rw [hid, show 2 * t * dotProduct q q = |a| + 1 by dsimp only [t]; field_simp [hqq.ne']]
  linarith [neg_abs_le a]

/-- Necessary balancing condition at `η = d`: nonpositivity forces `M *ᵥ B = (1 / 2 : ℝ) • C`. -/
theorem mulVec_eq_half_smul_of_kypMatrix_at_feedthrough_nonpos {A : Matrix n n ℝ} {B C : n → ℝ}
    {d : ℝ} {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hkyp : ∀ v : n ⊕ Unit → ℝ, dotProduct v (kypMatrix A B C d M (-d) (1 / 2) 0 *ᵥ v) ≤ 0) :
    M *ᵥ B = (1 / 2 : ℝ) • C := by
  by_contra hne
  obtain ⟨v, hv⟩ := exists_pos_kypMatrix_at_feedthrough_of_ne A B C d hM (sub_ne_zero.mpr hne)
  exact hv.not_ge (hkyp v)

/-- Specialization when `C = 0`: negative semidefiniteness at `η = d` fails when `M *ᵥ B ≠ 0`. -/
theorem exists_pos_kypMatrix_at_feedthrough_of_output_zero (B : n → ℝ) (d : ℝ) {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hMB : M *ᵥ B ≠ 0) :
    ∃ v : n ⊕ Unit → ℝ, 0 < dotProduct v (kypMatrix A B 0 d M (-d) (1 / 2) 0 *ᵥ v) :=
  exists_pos_kypMatrix_at_feedthrough_of_ne A B 0 d hM (by simpa [sub_zero] using hMB)

/-- Relative-degree obstruction: if `M.PosDef`, `B ≠ 0`, and `dotProduct C B ≤ 0` (including
relative degree ≥ 2 where `dotProduct C B = 0`), then `kypMatrix` at `η = d` cannot be `⪯ 0`. -/
theorem exists_pos_kypMatrix_at_feedthrough_of_relDeg_ge_two {B C : n → ℝ} (d : ℝ)
    {M : Matrix n n ℝ} (hM : M.PosDef) (hB : B ≠ 0) (hCB : dotProduct C B ≤ 0) :
    ∃ v : n ⊕ Unit → ℝ, 0 < dotProduct v (kypMatrix A B C d M (-d) (1 / 2) 0 *ᵥ v) := by
  refine exists_pos_kypMatrix_at_feedthrough_of_ne A B C d
    (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) fun hq ↦ ?_
  have hpos : 0 < dotProduct B (M *ᵥ B) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hB
  rw [sub_eq_zero.mp hq, dotProduct_smul, smul_eq_mul, dotProduct_comm] at hpos; linarith
end FeedthroughObstruction

/-! ### 4. Second-order lead–lag transfer function and `H∞` characterization -/

section LeadLagTransfer
variable (K T₁ T₂ T₃ : ℝ)

/-- Complex second-order lead–lag transfer function
`G(s) = K * (1 + s * T₁) / ((1 + s * T₂) * (1 + s * T₃))`. -/
@[expose]
noncomputable def leadLagTransfer (s : ℂ) : ℂ :=
  (K : ℂ) * (1 + s * (T₁ : ℂ)) / ((1 + s * (T₂ : ℂ)) * (1 + s * (T₃ : ℂ)))

@[simp, grind =] theorem leadLagTransfer_zero :
    leadLagTransfer K T₁ T₂ T₃ 0 = (K : ℂ) := by simp [leadLagTransfer]

private lemma norm_sq_one_add_I_mul_real (ω T : ℝ) :
    ‖(1 : ℂ) + Complex.I * (ω : ℂ) * (T : ℂ)‖ ^ 2 = 1 + ω ^ 2 * T ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]; ring

/-- Along the imaginary axis `s = i * ω`, the denominator of `leadLagTransfer` never vanishes. -/
theorem leadLagTransfer_denom_ne_zero (ω : ℝ) :
    (1 + Complex.I * (ω : ℂ) * (T₂ : ℂ)) * (1 + Complex.I * (ω : ℂ) * (T₃ : ℂ)) ≠ 0 := by
  have nz (T : ℝ) : (1 : ℂ) + Complex.I * (ω : ℂ) * (T : ℂ) ≠ 0 := fun h ↦ by
    have hsq := norm_sq_one_add_I_mul_real ω T
    rw [h, norm_zero, zero_pow two_ne_zero] at hsq; nlinarith [sq_nonneg (ω * T)]
  exact mul_ne_zero (nz T₂) (nz T₃)

/-- Exact squared magnitude response along the imaginary axis `s = i * ω`. -/
theorem norm_sq_leadLagTransfer_I_mul (ω : ℝ) :
    ‖leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ))‖ ^ 2 =
      K ^ 2 * (1 + ω ^ 2 * T₁ ^ 2) / ((1 + ω ^ 2 * T₂ ^ 2) * (1 + ω ^ 2 * T₃ ^ 2)) := by
  rw [leadLagTransfer, norm_div, norm_mul, norm_mul, Complex.norm_real, div_pow, mul_pow,
    mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_one_add_I_mul_real, norm_sq_one_add_I_mul_real,
    norm_sq_one_add_I_mul_real]

/-- Unconditional upper bound showing the magnitude response is bounded above when `T₂ > 0`. -/
theorem bddAbove_norm_leadLagTransfer_range (hT₂ : 0 < T₂) :
    BddAbove (range fun ω : ℝ ↦ ‖leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ))‖) := by
  refine ⟨|K| * Real.sqrt (1 + T₁ ^ 2 / T₂ ^ 2), ?_⟩; rintro _ ⟨ω, rfl⟩
  have hden : 0 < (1 + ω ^ 2 * T₂ ^ 2) * (1 + ω ^ 2 * T₃ ^ 2) := by positivity
  have hmul : (1 + T₁ ^ 2 / T₂ ^ 2) * (1 + ω ^ 2 * T₂ ^ 2) =
      1 + ω ^ 2 * T₁ ^ 2 + ω ^ 2 * T₂ ^ 2 + T₁ ^ 2 / T₂ ^ 2 := by field_simp [hT₂.ne']; ring
  have hrat : (1 + ω ^ 2 * T₁ ^ 2) / ((1 + ω ^ 2 * T₂ ^ 2) * (1 + ω ^ 2 * T₃ ^ 2)) ≤
      1 + T₁ ^ 2 / T₂ ^ 2 := by
    rw [div_le_iff₀ hden, ← mul_assoc]
    exact (by linarith [mul_nonneg (sq_nonneg ω) (sq_nonneg T₂),
      div_nonneg (sq_nonneg T₁) (sq_nonneg T₂)] : _ ≤ _).trans (le_mul_of_one_le_right
        (by positivity) (by linarith [mul_nonneg (sq_nonneg ω) (sq_nonneg T₃)]))
  have hsq : ‖leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ))‖ ^ 2 ≤
      (|K| * Real.sqrt (1 + T₁ ^ 2 / T₂ ^ 2)) ^ 2 := by
    rw [norm_sq_leadLagTransfer_I_mul, mul_pow, sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + T₁ ^ 2 / T₂ ^ 2), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hrat (sq_nonneg K)
  have : 0 ≤ |K| * Real.sqrt (1 + T₁ ^ 2 / T₂ ^ 2) := by positivity
  nlinarith [norm_nonneg (leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ)))]

private lemma norm_leadLagTransfer_le_iff_factor {K : ℝ} (hK : 0 < K) (T₁ T₂ T₃ ω : ℝ) :
    ‖leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ))‖ ≤ K ↔
      0 ≤ ω ^ 2 * ((T₂ ^ 2 + T₃ ^ 2 - T₁ ^ 2) + ω ^ 2 * T₂ ^ 2 * T₃ ^ 2) := by
  have hden : 0 < (1 + ω ^ 2 * T₂ ^ 2) * (1 + ω ^ 2 * T₃ ^ 2) := by positivity
  have hsq_iff : ‖leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ))‖ ≤ K ↔
      ‖leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ))‖ ^ 2 ≤ K ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
     fun h ↦ by nlinarith [norm_nonneg (leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ)))]⟩
  rw [hsq_iff, norm_sq_leadLagTransfer_I_mul, div_le_iff₀ hden]
  have hid : K ^ 2 * ((1 + ω ^ 2 * T₂ ^ 2) * (1 + ω ^ 2 * T₃ ^ 2)) - K ^ 2 * (1 + ω ^ 2 * T₁ ^ 2) =
      K ^ 2 * (ω ^ 2 * ((T₂ ^ 2 + T₃ ^ 2 - T₁ ^ 2) + ω ^ 2 * T₂ ^ 2 * T₃ ^ 2)) := by ring
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos hK),
    fun h ↦ by linarith [mul_nonneg (sq_nonneg K) h]⟩

variable {K T₁ T₂ T₃}
/-- Sharp `H∞` characterization of the second-order lead–lag transfer function: for `K, T₂, T₃ > 0`,
`‖G(iω)‖ ≤ K` for all real `ω` iff `T₁ ^ 2 ≤ T₂ ^ 2 + T₃ ^ 2`. -/
theorem forall_norm_leadLagTransfer_le_iff (hK : 0 < K) (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) :
    (∀ ω : ℝ, ‖leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ))‖ ≤ K) ↔
      T₁ ^ 2 ≤ T₂ ^ 2 + T₃ ^ 2 := by
  refine ⟨fun h ↦ by
    by_contra hlt; push Not at hlt
    set Δ : ℝ := T₁ ^ 2 - T₂ ^ 2 - T₃ ^ 2
    have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
    have hden : 0 < 2 * T₂ ^ 2 * T₃ ^ 2 := by positivity
    set ω₀ : ℝ := Real.sqrt (Δ / (2 * T₂ ^ 2 * T₃ ^ 2))
    have hω₀ : ω₀ ^ 2 = Δ / (2 * T₂ ^ 2 * T₃ ^ 2) := Real.sq_sqrt (div_nonneg hΔ.le hden.le)
    have hle := (norm_leadLagTransfer_le_iff_factor hK T₁ T₂ T₃ ω₀).mp (h ω₀)
    have hneg : (T₂ ^ 2 + T₃ ^ 2 - T₁ ^ 2) + ω₀ ^ 2 * T₂ ^ 2 * T₃ ^ 2 = -(Δ / 2) := by
      rw [hω₀, show Δ / (2 * T₂ ^ 2 * T₃ ^ 2) * T₂ ^ 2 * T₃ ^ 2 = Δ / 2 by
        field_simp [hT₂.ne', hT₃.ne']]; dsimp only [Δ]; ring
    rw [hneg] at hle; nlinarith [div_pos hΔ hden],
  fun hT₁ ω ↦ (norm_leadLagTransfer_le_iff_factor hK T₁ T₂ T₃ ω).mpr
    (mul_nonneg (sq_nonneg ω) (add_nonneg (by linarith) (by positivity)))⟩

/-- `sSup`-inequality form of the sharp `H∞` lead–lag characterization. -/
theorem sSup_norm_leadLagTransfer_le_iff (hK : 0 < K) (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) :
    sSup {r : ℝ | ∃ ω : ℝ, ‖leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ))‖ = r} ≤ K ↔
      T₁ ^ 2 ≤ T₂ ^ 2 + T₃ ^ 2 := by
  rw [← forall_norm_leadLagTransfer_le_iff hK hT₂ hT₃]
  exact ⟨fun hs ω ↦ le_trans (le_csSup (bddAbove_norm_leadLagTransfer_range K T₁ T₂ T₃ hT₂)
    ⟨ω, rfl⟩) hs, fun hall ↦ csSup_le ⟨_, 0, rfl⟩ fun _ ⟨ω, hω⟩ ↦ hω ▸ hall ω⟩

/-- Exact `sSup`-equality form of the sharp `H∞` lead–lag characterization. -/
theorem sSup_norm_leadLagTransfer_eq_iff (hK : 0 < K) (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) :
    sSup {r : ℝ | ∃ ω : ℝ, ‖leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ))‖ = r} = K ↔
      T₁ ^ 2 ≤ T₂ ^ 2 + T₃ ^ 2 :=
  ⟨fun h ↦ (sSup_norm_leadLagTransfer_le_iff hK hT₂ hT₃).mp h.le, fun h ↦ le_antisymm
    ((sSup_norm_leadLagTransfer_le_iff hK hT₂ hT₃).mpr h)
    (le_csSup (bddAbove_norm_leadLagTransfer_range K T₁ T₂ T₃ hT₂)
      ⟨0, by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK.le]⟩)⟩

/-- `iSup` form of the sharp `H∞` lead–lag characterization. -/
theorem iSup_norm_leadLagTransfer_eq_iff (hK : 0 < K) (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) :
    (⨆ ω : ℝ, ‖leadLagTransfer K T₁ T₂ T₃ (Complex.I * (ω : ℂ))‖) = K ↔
      T₁ ^ 2 ≤ T₂ ^ 2 + T₃ ^ 2 := by
  simpa only [iSup, range] using sSup_norm_leadLagTransfer_eq_iff hK hT₂ hT₃
end LeadLagTransfer

/-! ### 5. Second-order lead–lag realization and explicit bounded-real storage -/

section LeadLagRealization

section DriftOutput
variable (K T₁ T₂ T₃ : ℝ)
/-- State-space drift of the canonical 2-state realization of `leadLagTransfer K T₁ T₂ T₃`. -/
@[expose]
noncomputable def leadLagDrift (K T₂ T₃ : ℝ) (p : ℝ × ℝ) (v : ℝ) : ℝ × ℝ :=
  (T₂⁻¹ * (-p.1 + K * v), T₃⁻¹ * (p.1 - p.2))

@[simp, grind =] theorem leadLagDrift_apply (p : ℝ × ℝ) (v : ℝ) :
    leadLagDrift K T₂ T₃ p v = (T₂⁻¹ * (-p.1 + K * v), T₃⁻¹ * (p.1 - p.2)) := rfl

/-- Strictly proper readout map of the canonical 2-state lead–lag realization. -/
@[expose]
noncomputable def leadLagOutput (T₁ T₃ : ℝ) (p : ℝ × ℝ) (_ : ℝ) : ℝ :=
  (T₁ / T₃) * p.1 + (1 - T₁ / T₃) * p.2

@[simp, grind =] theorem leadLagOutput_apply (p : ℝ × ℝ) (v : ℝ) :
    leadLagOutput T₁ T₃ p v = (T₁ / T₃) * p.1 + (1 - T₁ / T₃) * p.2 := rfl

/-- `((K * vStar, K * vStar), vStar, K * vStar)` is an equilibrium triple of lead–lag. -/
theorem isControlEquilibrium_leadLag (vStar : ℝ) :
    IsControlEquilibrium (leadLagDrift K T₂ T₃) (leadLagOutput T₁ T₃)
      (K * vStar, K * vStar) vStar (K * vStar) :=
  ⟨by simp [leadLagDrift_apply], by simp only [leadLagOutput_apply]; ring⟩
end DriftOutput

/-- Characterization of equilibrium triples of `(leadLagDrift, leadLagOutput)` for `T₂, T₃ ≠ 0`. -/
theorem isControlEquilibrium_leadLag_iff {T₂ T₃ : ℝ} (hT₂ : T₂ ≠ 0) (hT₃ : T₃ ≠ 0)
    (K T₁ : ℝ) (p : ℝ × ℝ) (vStar yStar : ℝ) :
    IsControlEquilibrium (leadLagDrift K T₂ T₃) (leadLagOutput T₁ T₃) p vStar yStar ↔
      p.1 = K * vStar ∧ p.2 = K * vStar ∧ yStar = K * vStar := by
  simp only [isControlEquilibrium_iff, leadLagDrift_apply, leadLagOutput_apply, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, mul_eq_zero, inv_eq_zero, hT₂, hT₃, false_or]
  exact ⟨fun ⟨⟨h1, h2⟩, hy⟩ ↦ by
      have hp1 : p.1 = K * vStar := by linarith
      have hp2 : p.2 = K * vStar := by linarith
      exact ⟨hp1, hp2, by rw [hp1, hp2] at hy; linarith⟩,
    fun ⟨hp1, hp2, hy⟩ ↦ ⟨⟨by linarith, by linarith⟩, by rw [hp1, hp2, hy]; ring⟩⟩

section StorageMatrix
variable (T₁ T₂ T₃ : ℝ)
/-- Symmetric `2 × 2` coefficient matrix `P` of the explicit bounded-real quadratic storage. -/
@[expose]
noncomputable def leadLagStorageMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => T₂ + T₂ ^ 2 / T₃ | 0, 1 => -(T₂ ^ 2 / T₃)
    | 1, 0 => -(T₂ ^ 2 / T₃) | 1, 1 => T₃ + T₂ ^ 2 / T₃ - T₁

@[simp, grind =] theorem leadLagStorageMatrix_zero_zero :
    leadLagStorageMatrix T₁ T₂ T₃ 0 0 = T₂ + T₂ ^ 2 / T₃ := rfl

@[simp, grind =] theorem leadLagStorageMatrix_zero_one :
    leadLagStorageMatrix T₁ T₂ T₃ 0 1 = -(T₂ ^ 2 / T₃) := rfl

@[simp, grind =] theorem leadLagStorageMatrix_one_zero :
    leadLagStorageMatrix T₁ T₂ T₃ 1 0 = -(T₂ ^ 2 / T₃) := rfl

@[simp, grind =] theorem leadLagStorageMatrix_one_one :
    leadLagStorageMatrix T₁ T₂ T₃ 1 1 = T₃ + T₂ ^ 2 / T₃ - T₁ := rfl

/-- `leadLagStorageMatrix T₁ T₂ T₃` is always symmetric. -/
theorem leadLagStorageMatrix_isSymm : (leadLagStorageMatrix T₁ T₂ T₃).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transpose_apply]
end StorageMatrix

/-- Exact determinant formula for `leadLagStorageMatrix`. -/
theorem det_leadLagStorageMatrix {T₃ : ℝ} (hT₃ : T₃ ≠ 0) (T₁ T₂ : ℝ) :
    (leadLagStorageMatrix T₁ T₂ T₃).det =
      (T₂ / T₃) * (T₂ ^ 2 + T₂ * T₃ + T₃ ^ 2 - T₁ * (T₂ + T₃)) := by
  rw [Matrix.det_fin_two]; simp only [leadLagStorageMatrix_zero_zero, leadLagStorageMatrix_one_one,
    leadLagStorageMatrix_zero_one, leadLagStorageMatrix_one_zero]; field_simp [hT₃]; ring

/-- Strict positivity of `det (leadLagStorageMatrix T₁ T₂ T₃)`. -/
theorem det_leadLagStorageMatrix_pos {T₁ T₂ T₃ : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃)
    (hT₁ : T₁ ^ 2 ≤ T₂ ^ 2 + T₃ ^ 2) : 0 < (leadLagStorageMatrix T₁ T₂ T₃).det := by
  rw [det_leadLagStorageMatrix hT₃.ne']
  have : 0 < T₂ ^ 2 + T₂ * T₃ + T₃ ^ 2 := by positivity
  have : (T₂ ^ 2 + T₂ * T₃ + T₃ ^ 2) ^ 2 - (T₂ + T₃) ^ 2 * (T₂ ^ 2 + T₃ ^ 2) =
      T₂ ^ 2 * T₃ ^ 2 := by ring
  exact mul_pos (div_pos hT₂ hT₃) (by
    nlinarith [mul_le_mul_of_nonneg_right hT₁ (sq_nonneg (T₂ + T₃)),
      show 0 < T₂ ^ 2 * T₃ ^ 2 by positivity])

/-- Positive definiteness of `leadLagStorageMatrix T₁ T₂ T₃`. -/
theorem posDef_leadLagStorageMatrix {T₁ T₂ T₃ : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃)
    (hT₁ : T₁ ^ 2 ≤ T₂ ^ 2 + T₃ ^ 2) : (leadLagStorageMatrix T₁ T₂ T₃).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (leadLagStorageMatrix_isSymm T₁ T₂ T₃)) fun x hx ↦ ?_
  have ha : 0 < T₂ + T₂ ^ 2 / T₃ := by positivity
  have hcomp : star x ⬝ᵥ (leadLagStorageMatrix T₁ T₂ T₃ *ᵥ x) =
      (T₂ + T₂ ^ 2 / T₃) * (x 0 - (T₂ ^ 2 / T₃) / (T₂ + T₂ ^ 2 / T₃) * x 1) ^ 2 +
        ((leadLagStorageMatrix T₁ T₂ T₃).det / (T₂ + T₂ ^ 2 / T₃)) * (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, leadLagStorageMatrix_zero_zero,
      leadLagStorageMatrix_zero_one, leadLagStorageMatrix_one_zero, leadLagStorageMatrix_one_one,
      det_leadLagStorageMatrix hT₃.ne']
    field_simp [hT₃.ne', ha.ne']; ring
  rw [hcomp]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hx1]; simp only [mul_zero, sub_zero, zero_pow two_ne_zero, add_zero]
    exact mul_pos ha (sq_pos_of_ne_zero hx0)
  · linarith [mul_nonneg ha.le (sq_nonneg (x 0 - (T₂ ^ 2 / T₃) / (T₂ + T₂ ^ 2 / T₃) * x 1)),
      mul_pos (div_pos (det_leadLagStorageMatrix_pos hT₂ hT₃ hT₁) ha) (sq_pos_of_ne_zero hx1)]

private def prodToFinTwoCLM : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦
  match i with | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ

section StorageFn
variable (K T₁ T₂ T₃ vStar : ℝ)
/-- Explicit bounded-real quadratic storage on `ℝ × ℝ` for the second-order lead–lag system. -/
@[expose]
noncomputable def leadLagStorage (p : ℝ × ℝ) : ℝ :=
  (T₂ + T₂ ^ 2 / T₃) * (p.1 - K * vStar) ^ 2 - 2 * (T₂ ^ 2 / T₃) * (p.1 - K * vStar) *
    (p.2 - K * vStar) + (T₃ + T₂ ^ 2 / T₃ - T₁) * (p.2 - K * vStar) ^ 2

@[simp, grind =] theorem leadLagStorage_apply (p : ℝ × ℝ) :
    leadLagStorage K T₁ T₂ T₃ vStar p = (T₂ + T₂ ^ 2 / T₃) * (p.1 - K * vStar) ^ 2 -
      2 * (T₂ ^ 2 / T₃) * (p.1 - K * vStar) * (p.2 - K * vStar) +
      (T₃ + T₂ ^ 2 / T₃ - T₁) * (p.2 - K * vStar) ^ 2 := rfl

@[grind =] theorem leadLagStorage_self :
    leadLagStorage K T₁ T₂ T₃ vStar (K * vStar, K * vStar) = 0 := by simp [leadLagStorage_apply]

/-- Bridge expressing `leadLagStorage` on `ℝ × ℝ` as `quadraticStorage` on `Fin 2 → ℝ`. -/
theorem leadLagStorage_eq_quadraticStorage (p : ℝ × ℝ) :
    leadLagStorage K T₁ T₂ T₃ vStar p =
      quadraticStorage (leadLagStorageMatrix T₁ T₂ T₃) (fun _ ↦ K * vStar) ![p.1, p.2] := by
  simp only [leadLagStorage_apply, quadraticStorage_apply, dotProduct, mulVec, Fin.sum_univ_two,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, leadLagStorageMatrix_zero_zero,
    leadLagStorageMatrix_zero_one, leadLagStorageMatrix_one_zero, leadLagStorageMatrix_one_one]
  ring

private lemma leadLagStorage_eq_comp : leadLagStorage K T₁ T₂ T₃ vStar =
    quadraticStorage (leadLagStorageMatrix T₁ T₂ T₃) (fun _ ↦ K * vStar) ∘ prodToFinTwoCLM := by
  ext p; have hp : prodToFinTwoCLM p = ![p.1, p.2] := by ext i; fin_cases i <;> rfl
  simp only [Function.comp_apply, hp]; exact leadLagStorage_eq_quadraticStorage K T₁ T₂ T₃ vStar p

/-- Smoothness (`C^∞`) of `leadLagStorage`. -/
theorem contDiff_leadLagStorage : ContDiff ℝ ⊤ (leadLagStorage K T₁ T₂ T₃ vStar) := by
  rw [leadLagStorage_eq_comp]; exact (contDiff_quadraticStorage _ _).comp prodToFinTwoCLM.contDiff

/-- Exact Fréchet derivative of `leadLagStorage`. -/
theorem hasFDerivAt_leadLagStorage (p : ℝ × ℝ) :
    HasFDerivAt (leadLagStorage K T₁ T₂ T₃ vStar)
      ((2 * (T₂ + T₂ ^ 2 / T₃) * (p.1 - K * vStar) -
          2 * (T₂ ^ 2 / T₃) * (p.2 - K * vStar)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * (T₂ ^ 2 / T₃) * (p.1 - K * vStar) +
          2 * (T₃ + T₂ ^ 2 / T₃ - T₁) * (p.2 - K * vStar)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rw [leadLagStorage_eq_comp]
  refine ((hasFDerivAt_quadraticStorage (leadLagStorageMatrix_isSymm T₁ T₂ T₃)
    (fun _ ↦ K * vStar) (prodToFinTwoCLM p)).comp p prodToFinTwoCLM.hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro dp
  have hfn (q : ℝ × ℝ) : prodToFinTwoCLM q = ![q.1, q.2] := by ext i; fin_cases i <;> rfl
  simp only [ContinuousLinearMap.comp_apply, hfn, smul_apply, add_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, leadLagStorageMatrix_zero_zero, leadLagStorageMatrix_zero_one,
    leadLagStorageMatrix_one_zero, leadLagStorageMatrix_one_one]; ring

/-- Directional Fréchet derivative formula for `leadLagStorage`. -/
theorem fderiv_leadLagStorage (p dp : ℝ × ℝ) :
    fderiv ℝ (leadLagStorage K T₁ T₂ T₃ vStar) p dp =
      (2 * (T₂ + T₂ ^ 2 / T₃) * (p.1 - K * vStar) - 2 * (T₂ ^ 2 / T₃) * (p.2 - K * vStar)) * dp.1 +
      (-2 * (T₂ ^ 2 / T₃) * (p.1 - K * vStar) + 2 * (T₃ + T₂ ^ 2 / T₃ - T₁) * (p.2 - K * vStar)) *
        dp.2 := by rw [(hasFDerivAt_leadLagStorage K T₁ T₂ T₃ vStar p).fderiv]; simp [smul_eq_mul]
end StorageFn

/-- Strict positivity of `leadLagStorage` away from `(K * vStar, K * vStar)`. -/
theorem leadLagStorage_pos {T₁ T₂ T₃ : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃)
    (hT₁ : T₁ ^ 2 ≤ T₂ ^ 2 + T₃ ^ 2) (K vStar : ℝ) {p : ℝ × ℝ}
    (hne : p ≠ (K * vStar, K * vStar)) : 0 < leadLagStorage K T₁ T₂ T₃ vStar p := by
  rw [leadLagStorage_eq_quadraticStorage]
  refine quadraticStorage_pos_of_posDef (posDef_leadLagStorageMatrix hT₂ hT₃ hT₁) fun heq ↦ hne ?_
  exact Prod.ext (by simpa using congrFun heq 0) (by simpa using congrFun heq 1)

/-- Exact sum-of-squares dissipation identity for the second-order lead–lag system. -/
theorem leadLagStorage_dissipation_eq {T₂ T₃ : ℝ} (hT₂ : T₂ ≠ 0) (hT₃ : T₃ ≠ 0)
    (K T₁ vStar : ℝ) (p : ℝ × ℝ) (v : ℝ) :
    fderiv ℝ (leadLagStorage K T₁ T₂ T₃ vStar) p (leadLagDrift K T₂ T₃ p v) +
        (leadLagOutput T₁ T₃ p v - K * vStar) ^ 2 - (K * (v - vStar)) ^ 2 =
      -((K * (v - vStar) - (p.1 - K * vStar) - (T₂ / T₃) * ((p.1 - K * vStar) -
          (p.2 - K * vStar))) ^ 2) -
        ((T₂ ^ 2 + T₃ ^ 2 - T₁ ^ 2) / T₃ ^ 2) * ((p.1 - K * vStar) - (p.2 - K * vStar)) ^ 2 := by
  rw [fderiv_leadLagStorage, leadLagDrift_apply, leadLagOutput_apply]; field_simp [hT₂, hT₃]; ring

/-- Global bounded-real storage certificate for the canonical second-order lead–lag system. -/
theorem hasBoundedRealStorage_leadLag {K T₁ T₂ T₃ : ℝ} (hK : 0 < K) (hT₂ : 0 < T₂) (hT₃ : 0 < T₃)
    (hT₁ : T₁ ^ 2 ≤ T₂ ^ 2 + T₃ ^ 2) (vStar : ℝ) :
    HasBoundedRealStorage (leadLagDrift K T₂ T₃) (leadLagOutput T₁ T₃)
      (K * vStar, K * vStar) vStar K univ univ (leadLagStorage K T₁ T₂ T₃ vStar) :=
  { gain_pos := hK, isOpen_state := isOpen_univ, mem_state := mem_univ _,
    isOpen_input := isOpen_univ, mem_input := mem_univ _,
    contDiffOn := ((contDiff_leadLagStorage K T₁ T₂ T₃ vStar).of_le le_top).contDiffOn,
    storage_zero := leadLagStorage_self K T₁ T₂ T₃ vStar,
    storage_pos := fun _ _ hne ↦ leadLagStorage_pos hT₂ hT₃ hT₁ K vStar hne,
    dissipation_le := fun p _ v _ ↦ by
      have hid := leadLagStorage_dissipation_eq hT₂.ne' hT₃.ne' K T₁ vStar p v
      rw [show leadLagOutput T₁ T₃ (K * vStar, K * vStar) vStar = K * vStar by
        simp only [leadLagOutput_apply]; ring]
      have hterm2 := mul_nonneg (div_nonneg (show 0 ≤ T₂ ^ 2 + T₃ ^ 2 - T₁ ^ 2 by linarith)
        (sq_nonneg T₃)) (sq_nonneg ((p.1 - K * vStar) - (p.2 - K * vStar)))
      linarith [sq_nonneg (K * (v - vStar) - (p.1 - K * vStar) -
        (T₂ / T₃) * ((p.1 - K * vStar) - (p.2 - K * vStar))),
        show (K * (v - vStar)) ^ 2 = K ^ 2 * (v - vStar) ^ 2 by ring] }
end LeadLagRealization

/-! ### 6. Forward-trajectory box-invariance lemmas for first-order lags -/

section BoxInvariance
/-- Upper bound invariance for the first-order lag ODE `x' = τ⁻¹ * (u(t) - x(t))` (`0 < τ`). -/
theorem scalarLag_le_of_input_le {τ t₀ b : ℝ} (hτ : 0 < τ) {x u : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (τ⁻¹ * (u t - x t)) (Ici t₀) t)
    (hx0 : x t₀ ≤ b) (hu : ∀ t ∈ Ici t₀, u t ≤ b) : ∀ t ∈ Ici t₀, x t ≤ b := fun t ht ↦ by
  let g : ℝ → ℝ := fun s ↦ Real.exp (s / τ) * (x s - b)
  have hcont_x : ContinuousOn x (Ici t₀) := fun s hs ↦ (hderiv s hs).continuousWithinAt
  have hcont_g : ContinuousOn g (Icc t₀ t) :=
    (Real.continuous_exp.comp (continuous_id.div_const τ)).continuousOn.mul
      ((hcont_x.mono Icc_subset_Ici_self).sub continuousOn_const)
  have hdg : ∀ r ∈ Ico t₀ t,
      HasDerivWithinAt g (Real.exp (r / τ) * τ⁻¹ * (u r - b)) (Ici r) r := fun r hr ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s / τ)) (Real.exp (r / τ) * τ⁻¹) r := by
      simpa only [one_div] using ((hasDerivAt_id' r).div_const τ).exp
    convert hexp.hasDerivWithinAt.mul
      (((hderiv r hr.1).mono (Ici_subset_Ici.mpr hr.1)).sub_const b) using 1
    ring
  have hle : g t ≤ 0 := image_le_of_deriv_right_le_deriv_boundary hcont_g hdg
    (B := fun _ ↦ (0 : ℝ)) (B' := fun _ ↦ (0 : ℝ))
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hx0))
    continuousOn_const (fun r _ ↦ (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt)
    (fun r hr ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hu r hr.1)))
    ⟨ht, le_rfl⟩
  linarith [nonpos_of_mul_nonpos_right hle (Real.exp_pos (t / τ))]

/-- Lower bound invariance for the first-order lag ODE `x' = τ⁻¹ * (u(t) - x(t))` (`0 < τ`). -/
theorem scalarLag_ge_of_input_ge {τ t₀ a : ℝ} (hτ : 0 < τ) {x u : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (τ⁻¹ * (u t - x t)) (Ici t₀) t)
    (hx0 : a ≤ x t₀) (hu : ∀ t ∈ Ici t₀, a ≤ u t) : ∀ t ∈ Ici t₀, a ≤ x t := fun t ht ↦ by
  linarith [scalarLag_le_of_input_le hτ (t₀ := t₀) (b := -a) (x := fun s ↦ -x s)
    (u := fun s ↦ -u s) (fun s hs ↦ by convert (hderiv s hs).neg using 1; ring)
    (by linarith) (fun s hs ↦ by linarith [hu s hs]) t ht]

/-- Box invariance for the first-order lag ODE `x' = τ⁻¹ * (u(t) - x(t))` (`0 < τ`) on `Ici t₀`. -/
theorem scalarLag_mem_Icc_of_input_mem_Icc {τ t₀ a b : ℝ} (hτ : 0 < τ) {x u : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (τ⁻¹ * (u t - x t)) (Ici t₀) t)
    (hx0 : x t₀ ∈ Icc a b) (hu : ∀ t ∈ Ici t₀, u t ∈ Icc a b) :
    ∀ t ∈ Ici t₀, x t ∈ Icc a b := fun t ht ↦
  ⟨scalarLag_ge_of_input_ge hτ hderiv hx0.1 (fun s hs ↦ (hu s hs).1) t ht,
   scalarLag_le_of_input_le hτ hderiv hx0.2 (fun s hs ↦ (hu s hs).2) t ht⟩

/-- Box invariance for the first state `(p t).1` of a forward trajectory of `leadLagDrift`. -/
theorem leadLag_fst_mem_Icc {K T₂ T₃ t₀ a b : ℝ} (hT₂ : 0 < T₂) {p : ℝ → ℝ × ℝ} {v : ℝ → ℝ}
    (hp : IsForwardControlTrajectoryOn (leadLagDrift K T₂ T₃) p v (Ici t₀))
    (hp0 : (p t₀).1 ∈ Icc a b) (hv : ∀ t ∈ Ici t₀, K * v t ∈ Icc a b) :
    ∀ t ∈ Ici t₀, (p t).1 ∈ Icc a b :=
  scalarLag_mem_Icc_of_input_mem_Icc hT₂ (x := fun t ↦ (p t).1) (u := fun t ↦ K * v t)
    (fun t ht ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', leadLagDrift_apply,
        neg_add_eq_sub] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hp t ht)) hp0 hv

/-- Box invariance for the second state `(p t).2` of a forward trajectory of `leadLagDrift`. -/
theorem leadLag_snd_mem_Icc {K T₂ T₃ t₀ a b : ℝ} (hT₃ : 0 < T₃) {p : ℝ → ℝ × ℝ} {v : ℝ → ℝ}
    (hp : IsForwardControlTrajectoryOn (leadLagDrift K T₂ T₃) p v (Ici t₀))
    (hp0 : (p t₀).2 ∈ Icc a b) (hp1 : ∀ t ∈ Ici t₀, (p t).1 ∈ Icc a b) :
    ∀ t ∈ Ici t₀, (p t).2 ∈ Icc a b :=
  scalarLag_mem_Icc_of_input_mem_Icc hT₃ (x := fun t ↦ (p t).2) (u := fun t ↦ (p t).1)
    (fun t ht ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', leadLagDrift_apply] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hp t ht)) hp0 hp1

/-- Joint box invariance for both states of a forward trajectory of `leadLagDrift K T₂ T₃`. -/
theorem leadLag_mem_Icc {K T₂ T₃ t₀ a b : ℝ} (hK : 0 ≤ K) (hT₂ : 0 < T₂) (hT₃ : 0 < T₃)
    {p : ℝ → ℝ × ℝ} {v : ℝ → ℝ}
    (hp : IsForwardControlTrajectoryOn (leadLagDrift K T₂ T₃) p v (Ici t₀))
    (hp0_1 : (p t₀).1 ∈ Icc (K * a) (K * b)) (hp0_2 : (p t₀).2 ∈ Icc (K * a) (K * b))
    (hv : ∀ t ∈ Ici t₀, v t ∈ Icc a b) :
    ∀ t ∈ Ici t₀, (p t).1 ∈ Icc (K * a) (K * b) ∧ (p t).2 ∈ Icc (K * a) (K * b) := by
  have h1 := leadLag_fst_mem_Icc hT₂ hp hp0_1 fun t ht ↦
    ⟨mul_le_mul_of_nonneg_left (hv t ht).1 hK, mul_le_mul_of_nonneg_left (hv t ht).2 hK⟩
  exact fun t ht ↦ ⟨h1 t ht, leadLag_snd_mem_Icc hT₃ hp hp0_2 h1 t ht⟩
end BoxInvariance

/-! ### 7. Active positive and negative witnesses -/

section Witnesses

private lemma sum_elim_decomp {n : Type*} (v : n ⊕ Unit → ℝ) :
    v = Sum.elim (v ∘ Sum.inl) (fun _ ↦ v (Sum.inr ())) := by
  ext x; cases x with | inl _ => rfl | inr u => cases u; rfl

private lemma posDef_half_one {k : ℕ} : ((1 / 2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
  have hsym : ((1 / 2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)).IsSymm := by
    rw [IsSymm, transpose_smul, transpose_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simp only [star_trivial, smul_mulVec, one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_pos' (fun j _ ↦ by nlinarith [sq_nonneg (x j)])
    ⟨i, Finset.mem_univ i, by nlinarith [sq_pos_of_ne_zero hi]⟩

/-- Active 1D witness (`rem:kyp_critical_attainable`): `A = -1, B = 1, C = 1, M = 1/2` attains
`(-kypMatrix ...).PosSemidef` at `η = d` and certifies passivity when `0 < d`. -/
private theorem kypMatrix_critical_attainable_witness (d : ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
    let B : Fin 1 → ℝ := fun _ ↦ 1
    let C : Fin 1 → ℝ := fun _ ↦ 1
    let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    M.PosDef ∧ (-kypMatrix A B C d M (-d) (1 / 2) 0).PosSemidef ∧
      (0 < d → HasLocalInputStrictPassivityStorage (affineLTIDrift A B 0) (affineLTIOutput C d 0)
        0 0 univ univ (quadraticStorage M 0) (fun e ↦ d * e ^ 2) d) := by
  intro A B C M
  have hMeq : M = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [M]
  have hM : M.PosDef := hMeq ▸ posDef_half_one
  have hMsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hpsd : (-kypMatrix A B C d M (-d) (1 / 2) 0).PosSemidef :=
    (posSemidef_neg_kypMatrix_iff hM.isHermitian (-d) (1 / 2) 0).mpr fun v ↦ by
      rw [sum_elim_decomp v, dotProduct_kypMatrix_passivity A B C d hMsym d]
      simp only [A, B, C, M, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      nlinarith [sq_nonneg (v (Sum.inl 0))]
  exact ⟨hM, hpsd, fun hd ↦ hasLocalInputStrictPassivityStorage_affineLTI_of_neg_kyp_posSemidef
    hM hd (by simp [affineLTIDrift_apply]) hpsd⟩

/-- Nontrivial 2D witness contrasting relative-degree-1 (`C₁ = ![1, 0]`, attaining `η = d`) against
relative-degree-2 (`C₂ = ![0, 1]`, obstructed at `η = d`). -/
private theorem kypMatrix_critical_attainable_finTwo_witness (d : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let B : Fin 2 → ℝ := ![1, 0]
    let C₁ : Fin 2 → ℝ := ![1, 0]
    let C₂ : Fin 2 → ℝ := ![0, 1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    M.PosDef ∧ (-kypMatrix A B C₁ d M (-d) (1 / 2) 0).PosSemidef ∧
      ¬ (-kypMatrix A B C₂ d M (-d) (1 / 2) 0).PosSemidef := by
  intro A B C₁ C₂ M
  have hM : M.PosDef := posDef_half_one
  have hMsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hpsd1 : (-kypMatrix A B C₁ d M (-d) (1 / 2) 0).PosSemidef :=
    (posSemidef_neg_kypMatrix_iff hM.isHermitian (-d) (1 / 2) 0).mpr fun v ↦ by
      rw [sum_elim_decomp v, dotProduct_kypMatrix_passivity A B C₁ d hMsym d]
      simp only [A, B, C₁, M, neg_mulVec, one_mulVec, smul_mulVec, dotProduct, Pi.add_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1))]
  exact ⟨hM, hpsd1, not_posSemidef_neg_of_exists_pos
    (exists_pos_kypMatrix_at_feedthrough_of_relDeg_ge_two A d hM
      (fun h0 ↦ by have := congrFun h0 0; norm_num [B] at this)
      (by simp [C₂, B, dotProduct, Fin.sum_univ_two]))⟩

/-- Positive lead–lag witness (`prop:lead_lag_witnesses` (i)): `T₁ = T₂ = T₃ = 1`. -/
private theorem leadLag_positive_witness {K : ℝ} (hK : 0 < K) (vStar : ℝ) :
    (∀ ω : ℝ, ‖leadLagTransfer K 1 1 1 (Complex.I * (ω : ℂ))‖ ≤ K) ∧
      sSup {r : ℝ | ∃ ω : ℝ, ‖leadLagTransfer K 1 1 1 (Complex.I * (ω : ℂ))‖ = r} = K ∧
      (leadLagStorageMatrix 1 1 1).det = 1 ∧ (leadLagStorageMatrix 1 1 1).PosDef ∧
      HasBoundedRealStorage (leadLagDrift K 1 1) (leadLagOutput 1 1)
        (K * vStar, K * vStar) vStar K univ univ (leadLagStorage K 1 1 1 vStar) := by
  have hle : (1 : ℝ) ^ 2 ≤ 1 ^ 2 + 1 ^ 2 := by norm_num
  exact ⟨(forall_norm_leadLagTransfer_le_iff hK zero_lt_one zero_lt_one).mpr hle,
    (sSup_norm_leadLagTransfer_eq_iff hK zero_lt_one zero_lt_one).mpr hle,
    by rw [det_leadLagStorageMatrix one_ne_zero]; norm_num,
    posDef_leadLagStorageMatrix zero_lt_one zero_lt_one hle,
    hasBoundedRealStorage_leadLag hK zero_lt_one zero_lt_one hle vStar⟩

/-- Negative lead–lag witness (`prop:lead_lag_witnesses` (ii)): `T₁ = 2, T₂ = T₃ = 1`. -/
private theorem leadLag_negative_witness {K : ℝ} (hK : 0 < K) :
    ‖leadLagTransfer K 2 1 1 (Complex.I * (1 : ℂ))‖ ^ 2 = (5 / 4 : ℝ) * K ^ 2 ∧
      K < ‖leadLagTransfer K 2 1 1 (Complex.I * (1 : ℂ))‖ ∧
      ¬ (∀ ω : ℝ, ‖leadLagTransfer K 2 1 1 (Complex.I * (ω : ℂ))‖ ≤ K) ∧
      (leadLagStorageMatrix 2 1 1).det = -1 ∧ ¬ (leadLagStorageMatrix 2 1 1).PosDef := by
  have hsq : ‖leadLagTransfer K 2 1 1 (Complex.I * (1 : ℂ))‖ ^ 2 = (5 / 4 : ℝ) * K ^ 2 := by
    have h := norm_sq_leadLagTransfer_I_mul K 2 1 1 1
    simp only [Complex.ofReal_one] at h; rw [h]; ring
  have hgt : K < ‖leadLagTransfer K 2 1 1 (Complex.I * (1 : ℂ))‖ := by
    nlinarith [sq_pos_of_pos hK, norm_nonneg (leadLagTransfer K 2 1 1 (Complex.I * (1 : ℂ)))]
  refine ⟨hsq, hgt, fun hall ↦ by have := hall 1; simp only [Complex.ofReal_one] at this; linarith,
    by rw [det_leadLagStorageMatrix one_ne_zero]; norm_num, fun hpd ↦ ?_⟩
  have hpos := hpd.dotProduct_mulVec_pos (x := ![0, 1]) fun h0 ↦ by
    have := congrFun h0 1; norm_num at this
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, leadLagStorageMatrix_zero_zero, leadLagStorageMatrix_zero_one,
    leadLagStorageMatrix_one_zero, leadLagStorageMatrix_one_one] at hpos; norm_num at hpos

end Witnesses

end PaperLib.Dynamics
