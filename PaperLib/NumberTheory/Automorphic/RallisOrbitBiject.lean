module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jacquet-Rallis Categorical-Quotient Orbit Bijection and Unitary Pure Inner Forms

Concrete linear-algebraic and Hermitian invariant theory for the Jacquet-Rallis relative trace
transfer between general linear groups and unitary pure inner forms, following H. Jacquet and
S. Rallis (2011), Clay Math. Proc. 13, pp. 205-264, Sections 2-3, and W. Zhang (2014), Ann. of
Math. (2) 180, pp. 971-1049, Section 2. Covers bordered $(n + 1) \times (n + 1)$ decompositions
and $\mathrm{GL}_n$-conjugation, Krylov matrices, Hankel pairings, and Rallis discriminants,
companion normal forms and orbit bijection, Hermitian Krylov Gram matrices and pure inner form
sign dichotomy, and closed rank-$2, 3$ realizations over $\mathbb{Q}, \mathbb{C}$ with sharpness
counterexamples.
-/

@[expose] public section

open Polynomial

namespace NumberTheory.Automorphic.RallisOrbitBiject

/-! ### 1. Bordered $(n + 1) \times (n + 1)$ matrices and $\mathrm{GL}_n$-conjugation -/
/-- Bordered decomposition $(A, u, v, d)$ of an $(n + 1) \times (n + 1)$ matrix over $K$. -/
structure BorderedMat (n : ℕ) (K : Type*) where
  /-- Top-left $n \times n$ core matrix $A$. -/
  coreMat : Matrix (Fin n) (Fin n) K
  /-- Top-right $n \times 1$ column vector $u$. -/
  colVec : Fin n → K
  /-- Bottom-left $1 \times n$ row covector $v$. -/
  rowCovec : Fin n → K
  /-- Bottom-right $1 \times 1$ corner scalar $d$. -/
  cornerScalar : K
private theorem borderedMat_eq_of_parts {n : ℕ} {K : Type*} {g₁ g₂ : BorderedMat n K}
    (hA : g₁.coreMat = g₂.coreMat) (hu : g₁.colVec = g₂.colVec)
    (hv : g₁.rowCovec = g₂.rowCovec) (hd : g₁.cornerScalar = g₂.cornerScalar) : g₁ = g₂ := by
  cases g₁
  cases g₂
  simp only [BorderedMat.mk.injEq] at *
  exact ⟨hA, hu, hv, hd⟩
/-- Assemble `BorderedMat n K` into `Matrix (Fin (n + 1)) (Fin (n + 1)) K`. -/
def borderedToMatrix {n : ℕ} {K : Type*} (g : BorderedMat n K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.lastCases (Fin.lastCases g.cornerScalar g.rowCovec)
    (fun i ↦ Fin.lastCases (g.colVec i) (fun j ↦ g.coreMat i j)))
/-- Extract `BorderedMat n K` blocks from `Matrix (Fin (n + 1)) (Fin (n + 1)) K`. -/
def matrixToBordered {n : ℕ} {K : Type*}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : BorderedMat n K :=
  ⟨fun i j ↦ M i.castSucc j.castSucc, fun i ↦ M i.castSucc (Fin.last n),
   fun j ↦ M (Fin.last n) j.castSucc, M (Fin.last n) (Fin.last n)⟩
/-- Top-left `(i.castSucc, j.castSucc)` core entry of `borderedToMatrix`. -/
@[scoped simp]
theorem borderedToMatrix_castSucc_castSucc {n : ℕ} {K : Type*}
    (g : BorderedMat n K) (i j : Fin n) :
    borderedToMatrix g i.castSucc j.castSucc = g.coreMat i j := by simp [borderedToMatrix]
/-- Top-right `(i.castSucc, Fin.last n)` column entry of `borderedToMatrix`. -/
@[scoped simp]
theorem borderedToMatrix_castSucc_last {n : ℕ} {K : Type*} (g : BorderedMat n K) (i : Fin n) :
    borderedToMatrix g i.castSucc (Fin.last n) = g.colVec i := by simp [borderedToMatrix]
/-- Bottom-left `(Fin.last n, j.castSucc)` row entry of `borderedToMatrix`. -/
@[scoped simp]
theorem borderedToMatrix_last_castSucc {n : ℕ} {K : Type*} (g : BorderedMat n K) (j : Fin n) :
    borderedToMatrix g (Fin.last n) j.castSucc = g.rowCovec j := by simp [borderedToMatrix]
/-- Bottom-right `(Fin.last n, Fin.last n)` corner entry of `borderedToMatrix`. -/
@[scoped simp]
theorem borderedToMatrix_last_last {n : ℕ} {K : Type*} (g : BorderedMat n K) :
    borderedToMatrix g (Fin.last n) (Fin.last n) = g.cornerScalar := by simp [borderedToMatrix]
/-- Left inverse law `matrixToBordered (borderedToMatrix g) = g`. -/
@[scoped simp]
theorem matrixToBordered_borderedToMatrix {n : ℕ} {K : Type*} (g : BorderedMat n K) :
    matrixToBordered (borderedToMatrix g) = g :=
  borderedMat_eq_of_parts (Matrix.ext fun _ _ ↦ by simp [matrixToBordered])
    (funext fun _ ↦ by simp [matrixToBordered])
    (funext fun _ ↦ by simp [matrixToBordered]) (by simp [matrixToBordered])
/-- Right inverse law `borderedToMatrix (matrixToBordered M) = M`. -/
@[scoped simp]
theorem borderedToMatrix_matrixToBordered {n : ℕ} {K : Type*}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : borderedToMatrix (matrixToBordered M) = M := by
  ext i j
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · refine Fin.lastCases (by simp [matrixToBordered]) (fun _ ↦ by simp [matrixToBordered]) j
  · refine Fin.lastCases (by simp [matrixToBordered]) (fun _ ↦ by simp [matrixToBordered]) j
/-- Block multiplication on `BorderedMat n K` matching $(n + 1) \times (n + 1)$ multiplication. -/
def borderedMul {n : ℕ} {K : Type*} [CommRing K] (g₁ g₂ : BorderedMat n K) : BorderedMat n K where
  coreMat := g₁.coreMat * g₂.coreMat + Matrix.of fun i j ↦ g₁.colVec i * g₂.rowCovec j
  colVec := g₁.coreMat.mulVec g₂.colVec + fun i ↦ g₁.colVec i * g₂.cornerScalar
  rowCovec := Matrix.vecMul g₁.rowCovec g₂.coreMat + fun j ↦ g₁.cornerScalar * g₂.rowCovec j
  cornerScalar := dotProduct g₁.rowCovec g₂.colVec + g₁.cornerScalar * g₂.cornerScalar
/-- `borderedToMatrix` intertwines `borderedMul` with matrix multiplication. -/
theorem borderedToMatrix_borderedMul {n : ℕ} {K : Type*} [CommRing K] (g₁ g₂ : BorderedMat n K) :
    borderedToMatrix (borderedMul g₁ g₂) = borderedToMatrix g₁ * borderedToMatrix g₂ := by
  ext i j
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · refine Fin.lastCases
      (by simp [borderedMul, Matrix.mul_apply, Fin.sum_univ_castSucc, dotProduct])
      (fun _ ↦ by simp [borderedMul, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.vecMul,
        dotProduct]) j
  · refine Fin.lastCases (by simp [borderedMul, Matrix.mul_apply, Fin.sum_univ_castSucc,
      Matrix.mulVec, dotProduct])
      (fun _ ↦ by simp [borderedMul, Matrix.mul_apply, Fin.sum_univ_castSucc]) j
/-- Laplace determinant `(borderedToMatrix g).det = g.coreMat.det * g.cornerScalar` if `u = 0`. -/
theorem det_borderedToMatrix_zero_col {n : ℕ} {K : Type*} [CommRing K]
    (g : BorderedMat n K) (hu : g.colVec = 0) :
    (borderedToMatrix g).det = g.coreMat.det * g.cornerScalar := by
  rw [Matrix.det_succ_column (borderedToMatrix g) (Fin.last n), Fin.sum_univ_castSucc]
  have hzero : ∑ i : Fin n, (-1 : K) ^ ((i.castSucc : ℕ) + (Fin.last n : ℕ)) *
      borderedToMatrix g i.castSucc (Fin.last n) *
      ((borderedToMatrix g).submatrix i.castSucc.succAbove (Fin.last n).succAbove).det = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [hu]
  have heven : (Fin.last n : ℕ) + (Fin.last n : ℕ) = 2 * n := by
    simp [Fin.val_last]
    ring
  have hsign : (-1 : K) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
    rw [heven, pow_mul]
    norm_num
  have hsub : (borderedToMatrix g).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
      g.coreMat := Matrix.ext fun _ _ ↦ by simp [Fin.succAbove_last]
  rw [hzero, zero_add, hsign, one_mul, borderedToMatrix_last_last, hsub, mul_comm]
/-- Trace decomposition `(borderedToMatrix g).trace = g.coreMat.trace + g.cornerScalar`. -/
theorem trace_borderedToMatrix {n : ℕ} {K : Type*} [CommRing K] (g : BorderedMat n K) :
    (borderedToMatrix g).trace = g.coreMat.trace + g.cornerScalar := by
  simp [Matrix.trace, Fin.sum_univ_castSucc]
/-- Block-diagonal $(n + 1) \times (n + 1)$ embedding $h \mapsto \mathrm{diag}(h, 1)$. -/
def embedGLBlock {n : ℕ} {K : Type*} [CommRing K] (h : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K := borderedToMatrix ⟨h, 0, 0, 1⟩
/-- Identity preservation `embedGLBlock 1 = 1`. -/
@[scoped simp]
theorem embedGLBlock_one {n : ℕ} {K : Type*} [CommRing K] :
    embedGLBlock (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases (by simp [embedGLBlock]) (fun j' ↦ ?_) j
    simp [embedGLBlock, Fin.ext_iff, Fin.val_last, Nat.ne_of_gt j'.isLt]
  · refine Fin.lastCases ?_ (fun _ ↦ by simp [embedGLBlock, Matrix.one_apply]) j
    simp [embedGLBlock, Fin.ext_iff, Fin.val_last, Nat.ne_of_lt i'.isLt]
/-- Multiplicativity `embedGLBlock (h₁ * h₂) = embedGLBlock h₁ * embedGLBlock h₂`. -/
theorem embedGLBlock_mul {n : ℕ} {K : Type*} [CommRing K] (h₁ h₂ : Matrix (Fin n) (Fin n) K) :
    embedGLBlock (h₁ * h₂) = embedGLBlock h₁ * embedGLBlock h₂ := by
  simp only [embedGLBlock, ← borderedToMatrix_borderedMul]
  exact congrArg borderedToMatrix (borderedMat_eq_of_parts
    (Matrix.ext fun _ _ ↦ by simp [borderedMul]) (funext fun _ ↦ by simp [borderedMul])
    (funext fun _ ↦ by simp [borderedMul]) (by simp [borderedMul]))
/-- Determinant preservation `(embedGLBlock h).det = h.det`. -/
theorem det_embedGLBlock {n : ℕ} {K : Type*} [CommRing K] (h : Matrix (Fin n) (Fin n) K) :
    (embedGLBlock h).det = h.det := by
  simpa [embedGLBlock] using det_borderedToMatrix_zero_col ⟨h, 0, 0, 1⟩ rfl
/-- Nonsingular inverse law `(embedGLBlock h)⁻¹ = embedGLBlock h⁻¹` under `IsUnit h.det`. -/
theorem embedGLBlock_inv {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) : (embedGLBlock h)⁻¹ = embedGLBlock h⁻¹ :=
  Matrix.inv_eq_right_inv
    (by rw [← embedGLBlock_mul, Matrix.mul_nonsing_inv h hh, embedGLBlock_one])
/-- Embedded $\mathrm{GL}_n(K)$-conjugation on `BorderedMat n K`. -/
noncomputable def conjBordered {n : ℕ} {K : Type*} [CommRing K]
    (h : Matrix (Fin n) (Fin n) K) (g : BorderedMat n K) : BorderedMat n K :=
  ⟨h * g.coreMat * h⁻¹, h.mulVec g.colVec, Matrix.vecMul g.rowCovec h⁻¹, g.cornerScalar⟩
/-- Identity law `conjBordered 1 g = g`. -/
@[scoped simp]
theorem conjBordered_one {n : ℕ} {K : Type*} [CommRing K] (g : BorderedMat n K) :
    conjBordered 1 g = g :=
  borderedMat_eq_of_parts (by simp [conjBordered]) (by simp [conjBordered])
    (by simp [conjBordered]) rfl
/-- Matrix realization of `conjBordered` as conjugation by `embedGLBlock h` under `IsUnit h.det`. -/
theorem borderedToMatrix_conjBordered {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (g : BorderedMat n K) :
    borderedToMatrix (conjBordered h g) =
      embedGLBlock h * borderedToMatrix g * (embedGLBlock h)⁻¹ := by
  rw [embedGLBlock_inv hh]
  simp only [embedGLBlock, ← borderedToMatrix_borderedMul]
  exact congrArg borderedToMatrix (borderedMat_eq_of_parts
    (Matrix.ext fun _ _ ↦ by simp [conjBordered, borderedMul, Matrix.mul_apply])
    (funext fun _ ↦ by simp [conjBordered, borderedMul])
    (funext fun _ ↦ by simp [conjBordered, borderedMul]) (by simp [conjBordered, borderedMul]))
/-- Action composition `conjBordered (h₁ * h₂) g = conjBordered h₁ (conjBordered h₂ g)`. -/
theorem conjBordered_mul {n : ℕ} {K : Type*} [CommRing K]
    {h₁ h₂ : Matrix (Fin n) (Fin n) K} (_hh₁ : IsUnit h₁.det) (_hh₂ : IsUnit h₂.det)
    (g : BorderedMat n K) : conjBordered (h₁ * h₂) g = conjBordered h₁ (conjBordered h₂ g) := by
  have hinv : (h₁ * h₂)⁻¹ = h₂⁻¹ * h₁⁻¹ := Matrix.mul_inv_rev h₁ h₂
  exact borderedMat_eq_of_parts (by simp [conjBordered, hinv, mul_assoc])
    (by simp [conjBordered, Matrix.mulVec_mulVec])
    (by simp [conjBordered, hinv, Matrix.vecMul_vecMul]) rfl
/-- Inverse cancellation `conjBordered h⁻¹ (conjBordered h g) = g` when `IsUnit h.det`. -/
theorem conjBordered_inv_cancel {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (g : BorderedMat n K) :
    conjBordered h⁻¹ (conjBordered h g) = g := by
  rw [← conjBordered_mul (Matrix.isUnit_nonsing_inv_det h hh) hh,
    Matrix.nonsing_inv_mul h hh, conjBordered_one]
/-- Determinant and trace preservation of `borderedToMatrix` under `conjBordered`. -/
theorem det_and_trace_conjBordered {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (g : BorderedMat n K) :
    (borderedToMatrix (conjBordered h g)).det = (borderedToMatrix g).det ∧
    (borderedToMatrix (conjBordered h g)).trace = (borderedToMatrix g).trace := by
  have hu : IsUnit (embedGLBlock h) := (Matrix.isUnit_iff_isUnit_det _).mpr
    ((det_embedGLBlock h).symm ▸ hh)
  have hmul : (embedGLBlock h)⁻¹ * embedGLBlock h = 1 := by
    rw [embedGLBlock_inv hh, ← embedGLBlock_mul, Matrix.nonsing_inv_mul h hh, embedGLBlock_one]
  refine ⟨(borderedToMatrix_conjBordered hh g).symm ▸ Matrix.det_conj hu _, ?_⟩
  rw [borderedToMatrix_conjBordered hh, Matrix.trace_mul_comm, ← mul_assoc, hmul, one_mul]
/-- Orbit equivalence relation on `BorderedMat n K` under $\mathrm{GL}_n(K)$-conjugation. -/
def AreGLConj {n : ℕ} {K : Type*} [CommRing K] (g₁ g₂ : BorderedMat n K) : Prop :=
  ∃ h : Matrix (Fin n) (Fin n) K, IsUnit h.det ∧ conjBordered h g₁ = g₂
/-- Reflexivity of `AreGLConj`. -/
theorem areGLConj_refl {n : ℕ} {K : Type*} [CommRing K] (g : BorderedMat n K) : AreGLConj g g :=
  ⟨1, by simp, conjBordered_one g⟩
/-- Symmetry of `AreGLConj`. -/
theorem areGLConj_symm {n : ℕ} {K : Type*} [CommRing K] {g₁ g₂ : BorderedMat n K}
    (hconj : AreGLConj g₁ g₂) : AreGLConj g₂ g₁ := by
  rcases hconj with ⟨h, hh, rfl⟩
  exact ⟨h⁻¹, Matrix.isUnit_nonsing_inv_det h hh, conjBordered_inv_cancel hh g₁⟩
/-- Transitivity of `AreGLConj`. -/
theorem areGLConj_trans {n : ℕ} {K : Type*} [CommRing K] {g₁ g₂ g₃ : BorderedMat n K}
    (h₁₂ : AreGLConj g₁ g₂) (h₂₃ : AreGLConj g₂ g₃) : AreGLConj g₁ g₃ := by
  rcases h₁₂ with ⟨h₁, hh₁, rfl⟩
  rcases h₂₃ with ⟨h₂, hh₂, rfl⟩
  exact ⟨h₂ * h₁, (Matrix.det_mul h₂ h₁).symm ▸ hh₂.mul hh₁, conjBordered_mul hh₂ hh₁ g₁⟩

/-! ### 2. Krylov controllability/observability matrices and Jacquet-Rallis invariants -/

/-- Krylov controllability column matrix $C(A, u) = [u, A u, \dots, A^{n-1} u]$. -/
def krylovColMat {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (u : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ ((A ^ (j : ℕ)).mulVec u) i
/-- Krylov observability row matrix $R(A, v)$ whose $i$-th row is $v A^i$. -/
def krylovRowMat {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (Matrix.vecMul v (A ^ (i : ℕ))) j
/-- Degree-$m$ Jacquet-Rallis bilinear Krylov pairing $b_m(g) = v A^m u$. -/
def krylovPairing {n : ℕ} {K : Type*} [CommRing K] (g : BorderedMat n K) (m : ℕ) : K :=
  dotProduct g.rowCovec ((g.coreMat ^ m).mulVec g.colVec)
/-- Hankel-Krylov pairing matrix $H_{i, j}(g) = v A^{i + j} u$ of a bordered matrix $g$. -/
def hankelKrylovMat {n : ℕ} {K : Type*} [CommRing K] (g : BorderedMat n K) :
    Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ krylovPairing g ((i : ℕ) + (j : ℕ))
/-- Degree-$k$ trace-power invariant $\mathrm{tr}(A^k)$ of the core matrix of $g$. -/
def tracePowerInv {n : ℕ} {K : Type*} [CommRing K] (g : BorderedMat n K) (k : ℕ) : K :=
  (g.coreMat ^ k).trace
/-- Jacquet-Rallis discriminant $\Delta_{\mathrm{JR}}(g) = \det R(A, v) \cdot \det C(A, u)$. -/
def rallisDiscriminant {n : ℕ} {K : Type*} [CommRing K] (g : BorderedMat n K) : K :=
  (krylovRowMat g.coreMat g.rowCovec).det * (krylovColMat g.coreMat g.colVec).det
/-- Complete Jacquet-Rallis categorical-quotient invariant tuple of a bordered matrix. -/
structure JacquetRallisJet (n : ℕ) (K : Type*) [CommRing K] where
  /-- Characteristic polynomial $\chi_A \in K[X]$ of the core matrix $A$. -/
  coreCharpoly : Polynomial K
  /-- Trace-power invariants $k \mapsto \mathrm{tr}(A^k)$ for $k \in \mathrm{Fin}\,n$. -/
  tracePowers : Fin n → K
  /-- Bilinear Krylov pairings $m \mapsto v A^m u$ for $m \in \mathrm{Fin}\,n$. -/
  bilinearPairings : Fin n → K
  /-- Corner scalar invariant $d \in K$. -/
  cornerEntry : K
private theorem jacquetRallisJet_eq_of_parts {n : ℕ} {K : Type*} [CommRing K]
    {J₁ J₂ : JacquetRallisJet n K} (hc : J₁.coreCharpoly = J₂.coreCharpoly)
    (ht : J₁.tracePowers = J₂.tracePowers) (hb : J₁.bilinearPairings = J₂.bilinearPairings)
    (hd : J₁.cornerEntry = J₂.cornerEntry) : J₁ = J₂ := by
  cases J₁
  cases J₂
  simp only [JacquetRallisJet.mk.injEq] at *
  exact ⟨hc, ht, hb, hd⟩
/-- Map sending $g = (A, u, v, d)$ to its Jacquet-Rallis invariant jet. -/
noncomputable def jacquetRallisJet {n : ℕ} {K : Type*} [CommRing K]
    (g : BorderedMat n K) : JacquetRallisJet n K :=
  ⟨g.coreMat.charpoly, fun k ↦ tracePowerInv g (k : ℕ),
   fun m ↦ krylovPairing g (m : ℕ), g.cornerScalar⟩
private theorem conj_pow_of_isUnit_det {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det)
    (A : Matrix (Fin n) (Fin n) K) (m : ℕ) : (h * A * h⁻¹) ^ m = h * A ^ m * h⁻¹ := by
  induction m with
  | zero => simp [Matrix.mul_nonsing_inv h hh]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      h * A ^ m * h⁻¹ * (h * A * h⁻¹) = h * A ^ m * (h⁻¹ * h) * A * h⁻¹ := by simp [mul_assoc]
      _ = h * (A ^ m * A) * h⁻¹ := by simp [Matrix.nonsing_inv_mul h hh, mul_assoc]
/-- Left equivariance $C(h A h^{-1}, h u) = h \cdot C(A, u)$ under `IsUnit h.det`. -/
theorem krylovColMat_conj {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det)
    (A : Matrix (Fin n) (Fin n) K) (u : Fin n → K) :
    krylovColMat (h * A * h⁻¹) (h.mulVec u) = h * krylovColMat A u := by
  ext i j
  simp only [krylovColMat, Matrix.of_apply]
  rw [conj_pow_of_isUnit_det hh A (j : ℕ), Matrix.mulVec_mulVec,
    mul_assoc (h * A ^ (j : ℕ)), Matrix.nonsing_inv_mul h hh, mul_one, ← Matrix.mulVec_mulVec]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
/-- Right equivariance $R(h A h^{-1}, v h^{-1}) = R(A, v) \cdot h^{-1}$ under `IsUnit h.det`. -/
theorem krylovRowMat_conj {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det)
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    krylovRowMat (h * A * h⁻¹) (Matrix.vecMul v h⁻¹) = krylovRowMat A v * h⁻¹ := by
  ext i j
  simp only [krylovRowMat, Matrix.of_apply]
  rw [conj_pow_of_isUnit_det hh A (i : ℕ), Matrix.vecMul_vecMul, ← mul_assoc h⁻¹, ← mul_assoc h⁻¹,
    Matrix.nonsing_inv_mul h hh, one_mul, ← Matrix.vecMul_vecMul]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
/-- Matrix factorization $R(A, v) \cdot C(A, u) = H(g)$ of the Hankel-Krylov pairing matrix. -/
theorem krylovRowMat_mul_krylovColMat {n : ℕ} {K : Type*} [CommRing K] (g : BorderedMat n K) :
    krylovRowMat g.coreMat g.rowCovec * krylovColMat g.coreMat g.colVec = hankelKrylovMat g := by
  ext i j
  simp only [krylovRowMat, krylovColMat, hankelKrylovMat, krylovPairing, Matrix.mul_apply,
    Matrix.of_apply]
  change dotProduct (Matrix.vecMul g.rowCovec (g.coreMat ^ (i : ℕ)))
    ((g.coreMat ^ (j : ℕ)).mulVec g.colVec) = _
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← pow_add, Matrix.dotProduct_mulVec]
/-- Strict $\mathrm{GL}_n(K)$-conjugation invariance of `hankelKrylovMat`. -/
theorem hankelKrylovMat_conjBordered {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (g : BorderedMat n K) :
    hankelKrylovMat (conjBordered h g) = hankelKrylovMat g := by
  rw [← krylovRowMat_mul_krylovColMat (conjBordered h g), ← krylovRowMat_mul_krylovColMat g]
  simp only [conjBordered, krylovRowMat_conj hh, krylovColMat_conj hh]
  rw [← mul_assoc _ _ (krylovColMat _ _), mul_assoc (krylovRowMat _ _) h⁻¹ h,
    Matrix.nonsing_inv_mul h hh, mul_one]
private theorem krylovPairing_conjBordered {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (g : BorderedMat n K) (m : ℕ) :
    krylovPairing (conjBordered h g) m = krylovPairing g m := by
  simp only [krylovPairing, conjBordered]
  rw [conj_pow_of_isUnit_det hh g.coreMat m, Matrix.mulVec_mulVec,
    mul_assoc (h * g.coreMat ^ m), Matrix.nonsing_inv_mul h hh, mul_one,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← mul_assoc h⁻¹,
    Matrix.nonsing_inv_mul h hh, one_mul, ← Matrix.dotProduct_mulVec]
private theorem tracePowerInv_conjBordered {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (g : BorderedMat n K) (k : ℕ) :
    tracePowerInv (conjBordered h g) k = tracePowerInv g k := by
  simp only [tracePowerInv, conjBordered]
  rw [conj_pow_of_isUnit_det hh g.coreMat k, Matrix.trace_mul_comm, ← mul_assoc,
    Matrix.nonsing_inv_mul h hh, one_mul]
/-- Full $\mathrm{GL}_n(K)$-conjugation invariance of `jacquetRallisJet`. -/
theorem jacquetRallisJet_conjBordered {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (g : BorderedMat n K) :
    jacquetRallisJet (conjBordered h g) = jacquetRallisJet g := by
  have hchar : (conjBordered h g).coreMat.charpoly = g.coreMat.charpoly := by
    dsimp [conjBordered]
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul h hh, one_mul]
  exact jacquetRallisJet_eq_of_parts hchar
    (funext fun k ↦ tracePowerInv_conjBordered hh g (k : ℕ))
    (funext fun m ↦ krylovPairing_conjBordered hh g (m : ℕ)) rfl
/-- Orbit invariance of `jacquetRallisJet` under `AreGLConj`. -/
theorem jacquetRallisJet_eq_of_areGLConj {n : ℕ} {K : Type*} [CommRing K]
    {g₁ g₂ : BorderedMat n K} (hconj : AreGLConj g₁ g₂) :
    jacquetRallisJet g₁ = jacquetRallisJet g₂ := by
  rcases hconj with ⟨h, hh, rfl⟩
  exact (jacquetRallisJet_conjBordered hh g₁).symm
/-- Determinant identity $\Delta_{\mathrm{JR}}(g) = \det H(g)$. -/
theorem rallisDiscriminant_eq_det_hankel {n : ℕ} {K : Type*} [CommRing K] (g : BorderedMat n K) :
    rallisDiscriminant g = (hankelKrylovMat g).det := by
  rw [← krylovRowMat_mul_krylovColMat g, Matrix.det_mul, rallisDiscriminant]
/-- $\mathrm{GL}_n(K)$-conjugation invariance of `rallisDiscriminant`. -/
theorem rallisDiscriminant_conjBordered {n : ℕ} {K : Type*} [CommRing K]
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (g : BorderedMat n K) :
    rallisDiscriminant (conjBordered h g) = rallisDiscriminant g := by
  rw [rallisDiscriminant_eq_det_hankel, rallisDiscriminant_eq_det_hankel,
    hankelKrylovMat_conjBordered hh]

/-! ### 3. Companion normal form, Cayley-Hamilton recurrence, and $\mathrm{GL}_n$-orbit bijection -/

/-- Frobenius companion matrix of size $n \times n$ associated to $p \in K[X]$. -/
def companionMat {K : Type*} [CommRing K] (n : ℕ) (p : Polynomial K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if (j : ℕ) + 1 < n then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) else -p.coeff (i : ℕ)
/-- First standard basis vector $e_0 = (1, 0, \dots, 0)^T \in K^n$. -/
def stdBasisZero {K : Type*} [CommRing K] (n : ℕ) : Fin n → K :=
  fun i ↦ if (i : ℕ) = 0 then 1 else 0
/-- Canonical companion normal form associated to a `JacquetRallisJet`. -/
noncomputable def companionNormalBordered {n : ℕ} {K : Type*} [CommRing K]
    (J : JacquetRallisJet n K) : BorderedMat n K :=
  ⟨companionMat n J.coreCharpoly, stdBasisZero n, J.bilinearPairings, J.cornerEntry⟩
/-- Cayley-Hamilton law $A^n = \sum_{k : \mathrm{Fin}\,n} (-\chi_A.\mathrm{coeff}\,k) A^k$. -/
theorem pow_dim_eq_sum_neg_charpoly {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) :
    A ^ n = ∑ k : Fin n, (-A.charpoly.coeff (k : ℕ)) • A ^ (k : ℕ) := by
  rcases subsingleton_or_nontrivial K with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hdeg : A.charpoly.natDegree = n := by simp
    have hmonic : A.charpoly.coeff n = 1 := by
      have hm := (Matrix.charpoly_monic A).leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at hm
    have haeval : (∑ i ∈ Finset.range (n + 1), A.charpoly.coeff i • A ^ i) = 0 := by
      have h := Matrix.aeval_self_charpoly A
      rwa [Polynomial.aeval_eq_sum_range, hdeg] at h
    rw [Finset.sum_range_succ, hmonic, one_smul, ← Fin.sum_univ_eq_sum_range] at haeval
    rw [eq_neg_of_add_eq_zero_right haeval, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (neg_smul _ _).symm
/-- Universal Krylov intertwining law $A C(A, u) = C(A, u) M_{\mathrm{comp}}(\chi_A)$. -/
theorem mul_krylovColMat_eq_companionMat {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (u : Fin n → K) :
    A * krylovColMat A u = krylovColMat A u * companionMat n A.charpoly := by
  ext i j
  have hcol : (A * krylovColMat A u) i j = ((A ^ ((j : ℕ) + 1)).mulVec u) i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp [krylovColMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  simp only [Matrix.mul_apply, krylovColMat, companionMat, Matrix.of_apply]
  by_cases hlt : (j : ℕ) + 1 < n
  · simp only [hlt, ↓reduceIte]
    let k₀ : Fin n := ⟨(j : ℕ) + 1, hlt⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
    · intro k _ hk
      simp [show (k : ℕ) ≠ (j : ℕ) + 1 from fun hv ↦ hk (Fin.ext hv)]
    · exact fun hk₀ ↦ (hk₀ (Finset.mem_univ k₀)).elim
  · simp only [hlt, ↓reduceIte]
    have hj : (j : ℕ) + 1 = n := by
      have hjlt := j.isLt
      omega
    rw [hj, pow_dim_eq_sum_neg_charpoly A]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Companion conjugation $C(A, u)^{-1} A C(A, u) = M_{\mathrm{comp}}(\chi_A)$ when cyclic. -/
theorem inv_krylovColMat_mul_self {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (u : Fin n → K) (hC : IsUnit (krylovColMat A u).det) :
    (krylovColMat A u)⁻¹ * A * krylovColMat A u = companionMat n A.charpoly := by
  rw [mul_assoc, mul_krylovColMat_eq_companionMat, ← mul_assoc,
    Matrix.nonsing_inv_mul (krylovColMat A u) hC, one_mul]
/-- Acting by $C(A, u)^{-1}$ on $u$ sends $u$ to `stdBasisZero (n + 1)`. -/
theorem inv_krylovColMat_mulVec_colVec {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (u : Fin (n + 1) → K)
    (hC : IsUnit (krylovColMat A u).det) :
    (krylovColMat A u)⁻¹.mulVec u = stdBasisZero (n + 1) := by
  have he0 : (krylovColMat A u).mulVec (stdBasisZero (n + 1)) = u := by
    funext i
    simp only [Matrix.mulVec, dotProduct, krylovColMat, stdBasisZero, Matrix.of_apply]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp only [Fin.val_zero, ↓reduceIte, mul_one, pow_zero]
      exact congrFun (Matrix.one_mulVec u) i
    · exact fun j _ hj ↦ by simp [show (j : ℕ) ≠ 0 from fun hv ↦ hj (Fin.ext hv)]
    · exact fun h0 ↦ (h0 (Finset.mem_univ 0)).elim
  calc
    (krylovColMat A u)⁻¹.mulVec u =
        (krylovColMat A u)⁻¹.mulVec ((krylovColMat A u).mulVec (stdBasisZero (n + 1))) := by
      rw [he0]
    _ = stdBasisZero (n + 1) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (krylovColMat A u) hC, Matrix.one_mulVec]
/-- Conjugation by $C(A, u)^{-1}$ sends cyclic $g$ to `companionNormalBordered`. -/
theorem conjBordered_inv_krylovColMat {n : ℕ} {K : Type*} [CommRing K]
    (g : BorderedMat (n + 1) K) (hC : IsUnit (krylovColMat g.coreMat g.colVec).det) :
    conjBordered (krylovColMat g.coreMat g.colVec)⁻¹ g =
      companionNormalBordered (jacquetRallisJet g) := by
  have hinv_inv : ((krylovColMat g.coreMat g.colVec)⁻¹)⁻¹ = krylovColMat g.coreMat g.colVec :=
    Matrix.nonsing_inv_nonsing_inv (krylovColMat g.coreMat g.colVec) hC
  apply borderedMat_eq_of_parts
  · simp only [conjBordered, hinv_inv, companionNormalBordered, jacquetRallisJet]
    exact inv_krylovColMat_mul_self g.coreMat g.colVec hC
  · exact inv_krylovColMat_mulVec_colVec g.coreMat g.colVec hC
  · dsimp [conjBordered, companionNormalBordered]
    rw [hinv_inv]
    exact funext fun _ ↦ by simp [Matrix.vecMul, dotProduct, krylovColMat, jacquetRallisJet,
      krylovPairing]
  · rfl
/-- Unique intertwiner $h = C(A_2, u_2) C(A_1, u_1)^{-1}$ conjugating cyclic $g_1$ to $g_2$. -/
theorem eq_krylovTransition_of_conjBordered {n : ℕ} {K : Type*} [CommRing K]
    {g₁ g₂ : BorderedMat n K} (hC₁ : IsUnit (krylovColMat g₁.coreMat g₁.colVec).det)
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (hconj : conjBordered h g₁ = g₂) :
    h = krylovColMat g₂.coreMat g₂.colVec * (krylovColMat g₁.coreMat g₁.colVec)⁻¹ := by
  have hcol : krylovColMat (conjBordered h g₁).coreMat (conjBordered h g₁).colVec =
      krylovColMat g₂.coreMat g₂.colVec := by rw [hconj]
  simp only [conjBordered, krylovColMat_conj hh] at hcol
  rw [← hcol, mul_assoc, Matrix.mul_nonsing_inv _ hC₁, mul_one]
/-- Trivial centralizer: any $h \in \mathrm{GL}_n(K)$ fixing cyclic $g$ satisfies $h = 1$. -/
theorem eq_one_of_conjBordered_eq_self {n : ℕ} {K : Type*} [CommRing K]
    {g : BorderedMat n K} (hC : IsUnit (krylovColMat g.coreMat g.colVec).det)
    {h : Matrix (Fin n) (Fin n) K} (hh : IsUnit h.det) (hfix : conjBordered h g = g) : h = 1 := by
  rw [eq_krylovTransition_of_conjBordered hC hh hfix, Matrix.mul_nonsing_inv _ hC]
/-- Equality of `jacquetRallisJet` implies equality of $v A^m u$ for all $m \in \mathbb{N}$. -/
theorem krylovPairing_eq_forall_of_jet_eq {n : ℕ} {K : Type*} [CommRing K]
    {g₁ g₂ : BorderedMat n K} (hjet : jacquetRallisJet g₁ = jacquetRallisJet g₂) (m : ℕ) :
    krylovPairing g₁ m = krylovPairing g₂ m := by
  have hchar : g₁.coreMat.charpoly = g₂.coreMat.charpoly :=
    congrArg JacquetRallisJet.coreCharpoly hjet
  have hbil : ∀ k : Fin n, krylovPairing g₁ (k : ℕ) = krylovPairing g₂ (k : ℕ) :=
    fun k ↦ congrFun (congrArg JacquetRallisJet.bilinearPairings hjet) k
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hlt : m < n
    · exact hbil ⟨m, hlt⟩
    · cases n with
      | zero => simp [krylovPairing, dotProduct, Finset.univ_eq_empty]
      | succ n' =>
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hlt)
        have hexpand : ∀ g : BorderedMat (n' + 1) K, krylovPairing g (n' + 1 + r) =
            ∑ k : Fin (n' + 1), (-g.coreMat.charpoly.coeff (k : ℕ)) *
              krylovPairing g ((k : ℕ) + r) := fun g ↦ by
          have hterm : ∀ k : Fin (n' + 1),
              ((-g.coreMat.charpoly.coeff (k : ℕ)) • g.coreMat ^ (k : ℕ)) * g.coreMat ^ r =
                (-g.coreMat.charpoly.coeff (k : ℕ)) • g.coreMat ^ ((k : ℕ) + r) := fun k ↦ by
            rw [smul_mul_assoc, ← pow_add]
          have hpow : (g.coreMat ^ (n' + 1 + r)).mulVec g.colVec =
              ∑ k : Fin (n' + 1), (-g.coreMat.charpoly.coeff (k : ℕ)) •
                ((g.coreMat ^ ((k : ℕ) + r)).mulVec g.colVec) := by
            rw [pow_add, pow_dim_eq_sum_neg_charpoly g.coreMat, Finset.sum_mul]
            funext i
            simp only [hterm, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
              Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          simp only [krylovPairing, hpow, dotProduct, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hexpand g₁, hexpand g₂, hchar]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [ih ((k : ℕ) + r) (by omega)]
/-- Equality of `jacquetRallisJet` fixes `hankelKrylovMat` and `rallisDiscriminant`. -/
theorem hankel_and_discriminant_eq_of_jet_eq {n : ℕ} {K : Type*} [CommRing K]
    {g₁ g₂ : BorderedMat n K} (hjet : jacquetRallisJet g₁ = jacquetRallisJet g₂) :
    hankelKrylovMat g₁ = hankelKrylovMat g₂ ∧ rallisDiscriminant g₁ = rallisDiscriminant g₂ := by
  have hh : hankelKrylovMat g₁ = hankelKrylovMat g₂ :=
    Matrix.ext fun i j ↦ krylovPairing_eq_forall_of_jet_eq hjet ((i : ℕ) + (j : ℕ))
  refine ⟨hh, ?_⟩
  rw [rallisDiscriminant_eq_det_hankel, rallisDiscriminant_eq_det_hankel, hh]
/-- Orbit bijection for cyclic bordered matrices: when $C(A_1, u_1)$ and $C(A_2, u_2)$ have unit
determinant, `AreGLConj g₁ g₂ ↔ jacquetRallisJet g₁ = jacquetRallisJet g₂`. -/
theorem areGLConj_iff_jet_eq_of_cyclic {n : ℕ} {K : Type*} [CommRing K]
    {g₁ g₂ : BorderedMat n K} (hC₁ : IsUnit (krylovColMat g₁.coreMat g₁.colVec).det)
    (hC₂ : IsUnit (krylovColMat g₂.coreMat g₂.colVec).det) :
    AreGLConj g₁ g₂ ↔ jacquetRallisJet g₁ = jacquetRallisJet g₂ := by
  refine ⟨jacquetRallisJet_eq_of_areGLConj, fun hjet ↦ ?_⟩
  cases n with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    rw [conjBordered_one]
    exact borderedMat_eq_of_parts (Matrix.ext fun i _ ↦ (Nat.not_lt_zero i.1 i.isLt).elim)
      (funext fun i ↦ (Nat.not_lt_zero i.1 i.isLt).elim)
      (funext fun j ↦ (Nat.not_lt_zero j.1 j.isLt).elim)
      (congrArg JacquetRallisJet.cornerEntry hjet)
  | succ m =>
    have hnorm₁ := conjBordered_inv_krylovColMat g₁ hC₁
    have hnorm₂ := conjBordered_inv_krylovColMat g₂ hC₂
    rw [hjet] at hnorm₁
    have hconj₁ : AreGLConj g₁ (conjBordered (krylovColMat g₁.coreMat g₁.colVec)⁻¹ g₁) :=
      ⟨_, Matrix.isUnit_nonsing_inv_det _ hC₁, rfl⟩
    rw [hnorm₁.trans hnorm₂.symm] at hconj₁
    exact areGLConj_trans hconj₁ (areGLConj_symm ⟨_, Matrix.isUnit_nonsing_inv_det _ hC₂, rfl⟩)
/-- Regular Rallis non-degenerate orbit bijection over a field $K$: assuming only
`rallisDiscriminant g₁ ≠ 0`, `AreGLConj g₁ g₂ ↔ jacquetRallisJet g₁ = jacquetRallisJet g₂`. -/
theorem areGLConj_iff_jet_eq_of_discriminant_ne_zero {n : ℕ} {K : Type*} [Field K]
    {g₁ g₂ : BorderedMat n K} (hreg : rallisDiscriminant g₁ ≠ 0) :
    AreGLConj g₁ g₂ ↔ jacquetRallisJet g₁ = jacquetRallisJet g₂ := by
  refine ⟨jacquetRallisJet_eq_of_areGLConj, fun hjet ↦ ?_⟩
  have hreg₂ : rallisDiscriminant g₂ ≠ 0 := (hankel_and_discriminant_eq_of_jet_eq hjet).2 ▸ hreg
  exact (areGLConj_iff_jet_eq_of_cyclic (right_ne_zero_of_mul hreg).isUnit
    (right_ne_zero_of_mul hreg₂).isUnit).mpr hjet
/-- Newton's quadratic characteristic polynomial identity over a characteristic-zero field. -/
theorem charpoly_fin2_of_traces {K : Type*} [Field K] [CharZero K] (A : Matrix (Fin 2) (Fin 2) K) :
    A.charpoly = X ^ 2 - C A.trace * X + C ((A.trace ^ 2 - (A ^ 2).trace) / 2) := by
  have hchar : A.charpoly = (X - C (A 0 0)) * (X - C (A 1 1)) - C (A 0 1) * C (A 1 0) := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.diagonal]
  have htr : A.trace = A 0 0 + A 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have htr2 : (A ^ 2).trace =
      (A 0 0 * A 0 0 + A 0 1 * A 1 0) + (A 1 0 * A 0 1 + A 1 1 * A 1 1) := by
    simp [sq, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : (A.trace ^ 2 - (A ^ 2).trace) / 2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    rw [htr, htr2]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2]
    ring
  rw [hchar, hdet, htr]
  simp only [map_add, map_sub, map_mul]
  ring
/-- Characteristic-zero rank-$2$ pure trace-power Jacquet-Rallis orbit bijection. -/
theorem areGLConj_fin2_iff_traces_and_pairings {K : Type*} [Field K] [CharZero K]
    {g₁ g₂ : BorderedMat 2 K} (hreg : rallisDiscriminant g₁ ≠ 0) :
    AreGLConj g₁ g₂ ↔
      (∀ k : Fin 2, tracePowerInv g₁ ((k : ℕ) + 1) = tracePowerInv g₂ ((k : ℕ) + 1)) ∧
      (∀ m : Fin 2, krylovPairing g₁ (m : ℕ) = krylovPairing g₂ (m : ℕ)) ∧
      g₁.cornerScalar = g₂.cornerScalar := by
  rw [areGLConj_iff_jet_eq_of_discriminant_ne_zero hreg]
  constructor
  · intro hjet
    have htr1 : tracePowerInv g₁ 1 = tracePowerInv g₂ 1 :=
      congrFun (congrArg JacquetRallisJet.tracePowers hjet) 1
    have htr2 : tracePowerInv g₁ 2 = tracePowerInv g₂ 2 := by
      have hc0 : (g₁.coreMat.trace ^ 2 - (g₁.coreMat ^ 2).trace) / 2 =
          (g₂.coreMat.trace ^ 2 - (g₂.coreMat ^ 2).trace) / 2 := by
        have h := congrArg (fun p ↦ p.coeff 0) (congrArg JacquetRallisJet.coreCharpoly hjet)
        dsimp [jacquetRallisJet] at h
        rw [charpoly_fin2_of_traces g₁.coreMat, charpoly_fin2_of_traces g₂.coreMat] at h
        simpa [coeff_C, coeff_X_pow] using h
      have htr_eq : g₁.coreMat.trace = g₂.coreMat.trace := by simpa [tracePowerInv] using htr1
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      have hnum : g₁.coreMat.trace ^ 2 - (g₁.coreMat ^ 2).trace =
          g₂.coreMat.trace ^ 2 - (g₂.coreMat ^ 2).trace := by
        calc
          g₁.coreMat.trace ^ 2 - (g₁.coreMat ^ 2).trace =
              ((g₁.coreMat.trace ^ 2 - (g₁.coreMat ^ 2).trace) / 2) * 2 := by field_simp [h2]
          _ = ((g₂.coreMat.trace ^ 2 - (g₂.coreMat ^ 2).trace) / 2) * 2 := by rw [hc0]
          _ = g₂.coreMat.trace ^ 2 - (g₂.coreMat ^ 2).trace := by field_simp [h2]
      rw [htr_eq] at hnum
      change (g₁.coreMat ^ 2).trace = (g₂.coreMat ^ 2).trace
      linear_combination -hnum
    refine ⟨fun k ↦ ?_, fun m ↦ congrFun (congrArg JacquetRallisJet.bilinearPairings hjet) m,
      congrArg JacquetRallisJet.cornerEntry hjet⟩
    fin_cases k
    · exact htr1
    · exact htr2
  · rintro ⟨htr, hb, hd⟩
    have htr1 : g₁.coreMat.trace = g₂.coreMat.trace := by simpa [tracePowerInv] using htr 0
    have htr2 : (g₁.coreMat ^ 2).trace = (g₂.coreMat ^ 2).trace := by
      simpa [tracePowerInv] using htr 1
    apply jacquetRallisJet_eq_of_parts
    · dsimp [jacquetRallisJet]
      rw [charpoly_fin2_of_traces g₁.coreMat, charpoly_fin2_of_traces g₂.coreMat, htr1, htr2]
    · funext k
      fin_cases k
      · simp [jacquetRallisJet, tracePowerInv]
      · exact htr 0
    · exact funext hb
    · exact hd

/-! ### 4. Quadratic involutions, Hermitian Gram forms, and pure inner form orbit matching -/

/-- Ring endomorphism involution predicate ($\sigma(\sigma(x)) = x$ for all $x \in E$). -/
def IsRingInvolution {E : Type*} [CommRing E] (σ : E →+* E) : Prop := ∀ x : E, σ (σ x) = x
/-- Complex conjugation `starRingEnd ℂ` satisfies `IsRingInvolution`. -/
theorem isRingInvolution_starRingEnd : IsRingInvolution (starRingEnd ℂ) :=
  fun z ↦ Complex.conj_conj z
/-- Multiplicative norm $N_\sigma(x) = x \sigma(x)$ associated to $\sigma : E \to+* E$. -/
def invNorm {E : Type*} [CommRing E] (σ : E →+* E) (x : E) : E := x * σ x
/-- Additive trace $\mathrm{Tr}_\sigma(x) = x + \sigma(x)$ associated to $\sigma : E \to+* E$. -/
def invTrace {E : Type*} [CommRing E] (σ : E →+* E) (x : E) : E := x + σ x
/-- Identity norm `invNorm σ 1 = 1`. -/
@[scoped simp]
theorem invNorm_one {E : Type*} [CommRing E] (σ : E →+* E) : invNorm σ 1 = 1 := by simp [invNorm]
/-- Multiplicativity and $\sigma$-fixation of `invNorm` and `invTrace`. -/
theorem invNorm_mul_and_fixed {E : Type*} [CommRing E] {σ : E →+* E}
    (hσ : IsRingInvolution σ) (x y : E) :
    invNorm σ (x * y) = invNorm σ x * invNorm σ y ∧
    σ (invNorm σ x) = invNorm σ x ∧ σ (invTrace σ x) = invTrace σ x :=
  ⟨by
    simp only [invNorm, map_mul]
    ring,
   by simp only [invNorm, map_mul, hσ x, mul_comm],
   by simp only [invTrace, map_add, hσ x, add_comm]⟩
/-- Characteristic-zero decomposition into $\sigma$-symmetric and $\sigma$-skew parts. -/
theorem eq_half_invTrace_add_skew {E : Type*} [Field E] [CharZero E] (σ : E →+* E) (x : E) :
    x = invTrace σ x / 2 + (x - σ x) / 2 := by
  simp only [invTrace]
  have h2 : (2 : E) ≠ 0 := two_ne_zero
  field_simp [h2]
  ring
/-- Matrix $\sigma$-conjugate transpose $M^* = (M.\mathrm{map}\,\sigma)^T$. -/
def sigmaConjTranspose {m n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (M : Matrix (Fin m) (Fin n) E) : Matrix (Fin n) (Fin m) E := (M.map σ).transpose
/-- Identity preservation `sigmaConjTranspose σ 1 = 1`. -/
@[scoped simp]
theorem sigmaConjTranspose_one {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E) :
    sigmaConjTranspose σ (1 : Matrix (Fin n) (Fin n) E) = 1 :=
  Matrix.ext fun _ _ ↦ by simp [sigmaConjTranspose, Matrix.one_apply, eq_comm]
/-- Anti-multiplicativity `(A * B)^* = B^* * A^*` of `sigmaConjTranspose`. -/
theorem sigmaConjTranspose_mul {l m n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (A : Matrix (Fin l) (Fin m) E) (B : Matrix (Fin m) (Fin n) E) :
    sigmaConjTranspose σ (A * B) = sigmaConjTranspose σ B * sigmaConjTranspose σ A :=
  Matrix.ext fun _ _ ↦ by simp [sigmaConjTranspose, Matrix.mul_apply, mul_comm]
/-- Involutivity `(M^*)^* = M` when `IsRingInvolution σ`. -/
theorem sigmaConjTranspose_involutive {m n : ℕ} {E : Type*} [CommRing E]
    {σ : E →+* E} (hσ : IsRingInvolution σ) (M : Matrix (Fin m) (Fin n) E) :
    sigmaConjTranspose σ (sigmaConjTranspose σ M) = M :=
  Matrix.ext fun i j ↦ by simp [sigmaConjTranspose, hσ (M i j)]
/-- Determinant rule `(sigmaConjTranspose σ M).det = σ M.det`. -/
theorem det_sigmaConjTranspose {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (M : Matrix (Fin n) (Fin n) E) : (sigmaConjTranspose σ M).det = σ M.det := by
  rw [sigmaConjTranspose, Matrix.det_transpose]
  change (σ.mapMatrix M).det = σ M.det
  exact (RingHom.map_det σ M).symm
/-- Compatibility with `Matrix.conjTranspose` over `ℂ` at `σ = starRingEnd ℂ`. -/
theorem sigmaConjTranspose_starRingEnd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    sigmaConjTranspose (starRingEnd ℂ) M = M.conjTranspose := Matrix.ext fun _ _ ↦ rfl
/-- Non-degenerate $\sigma$-Hermitian Gram matrix predicate ($J^* = J$ and `IsUnit J.det`). -/
def IsHermitianGram {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (J : Matrix (Fin n) (Fin n) E) : Prop := sigmaConjTranspose σ J = J ∧ IsUnit J.det
/-- The $n \times n$ identity matrix satisfies `IsHermitianGram σ 1`. -/
theorem isHermitianGram_one {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E) :
    IsHermitianGram σ (1 : Matrix (Fin n) (Fin n) E) := ⟨sigmaConjTranspose_one σ, by simp⟩
/-- Bordered $(n + 1) \times (n + 1)$ Hermitian Gram extension $\widetilde{J}_\varepsilon$. -/
def borderedGram {n : ℕ} {E : Type*} [CommRing E]
    (J : Matrix (Fin n) (Fin n) E) (ε : E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  borderedToMatrix ⟨J, 0, 0, ε⟩
/-- Determinant `(borderedGram J ε).det = J.det * ε`. -/
theorem det_borderedGram {n : ℕ} {E : Type*} [CommRing E]
    (J : Matrix (Fin n) (Fin n) E) (ε : E) : (borderedGram J ε).det = J.det * ε :=
  det_borderedToMatrix_zero_col ⟨J, 0, 0, ε⟩ rfl
/-- `borderedGram J ε` preserves `IsHermitianGram` for any $\sigma$-fixed unit $\varepsilon$. -/
theorem isHermitianGram_borderedGram {n : ℕ} {E : Type*} [CommRing E]
    {σ : E →+* E} {J : Matrix (Fin n) (Fin n) E} {ε : E}
    (hJ : IsHermitianGram σ J) (hε_fix : σ ε = ε) (hε_unit : IsUnit ε) :
    IsHermitianGram σ (borderedGram J ε) := by
  refine ⟨?_, (det_borderedGram J ε).symm ▸ hJ.2.mul hε_unit⟩
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases (by simp [borderedGram, sigmaConjTranspose, hε_fix])
      (fun _ ↦ by simp [borderedGram, sigmaConjTranspose]) j
  · refine Fin.lastCases (by simp [borderedGram, sigmaConjTranspose]) (fun j' ↦ ?_) j
    simpa [borderedGram, sigmaConjTranspose] using congrFun (congrFun hJ.1 i') j'
/-- Unitary group membership $u_0 \in \mathrm{U}(J)$ ($u_0^* J u_0 = J$ and `IsUnit u₀.det`). -/
def IsUnitaryMat {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (J u₀ : Matrix (Fin n) (Fin n) E) : Prop :=
  sigmaConjTranspose σ u₀ * J * u₀ = J ∧ IsUnit u₀.det
/-- Identity matrix lies in $\mathrm{U}(J)$. -/
theorem isUnitaryMat_one {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (J : Matrix (Fin n) (Fin n) E) : IsUnitaryMat σ J 1 := ⟨by simp, by simp⟩
/-- Closure of `IsUnitaryMat σ J` under multiplication and nonsingular inversion. -/
theorem isUnitaryMat_mul_and_inv {n : ℕ} {E : Type*} [CommRing E] {σ : E →+* E}
    {J u₁ u₂ : Matrix (Fin n) (Fin n) E}
    (hu₁ : IsUnitaryMat σ J u₁) (hu₂ : IsUnitaryMat σ J u₂) :
    IsUnitaryMat σ J (u₁ * u₂) ∧ IsUnitaryMat σ J u₁⁻¹ := by
  have hleft : sigmaConjTranspose σ u₁⁻¹ * sigmaConjTranspose σ u₁ = 1 := by
    rw [← sigmaConjTranspose_mul, Matrix.mul_nonsing_inv u₁ hu₁.2, sigmaConjTranspose_one]
  refine ⟨⟨?_, (Matrix.det_mul u₁ u₂).symm ▸ hu₁.2.mul hu₂.2⟩,
    ⟨?_, Matrix.isUnit_nonsing_inv_det u₁ hu₁.2⟩⟩
  · calc
      sigmaConjTranspose σ (u₁ * u₂) * J * (u₁ * u₂) =
          sigmaConjTranspose σ u₂ * (sigmaConjTranspose σ u₁ * J * u₁) * u₂ := by
        rw [sigmaConjTranspose_mul]
        simp [mul_assoc]
      _ = J := by rw [hu₁.1, hu₂.1]
  · calc
      sigmaConjTranspose σ u₁⁻¹ * J * u₁⁻¹ =
          sigmaConjTranspose σ u₁⁻¹ * (sigmaConjTranspose σ u₁ * J * u₁) * u₁⁻¹ := by
        conv_lhs => rw [← hu₁.1]
      _ = (sigmaConjTranspose σ u₁⁻¹ * sigmaConjTranspose σ u₁) * J * (u₁ * u₁⁻¹) := by
        simp [mul_assoc]
      _ = J := by rw [hleft, Matrix.mul_nonsing_inv u₁ hu₁.2, one_mul, mul_one]
/-- Norm-one determinant law $N_\sigma(\det u_0) = 1$ and bordered subgroup embedding
$\mathrm{diag}(u_0, 1) \in \mathrm{U}(\widetilde{J}_\varepsilon)$ for $u_0 \in \mathrm{U}(J)$. -/
theorem invNorm_det_and_embed_of_isUnitaryMat {n : ℕ} {E : Type*} [CommRing E] {σ : E →+* E}
    {J u₀ : Matrix (Fin n) (Fin n) E}
    (hJ : IsHermitianGram σ J) (hu : IsUnitaryMat σ J u₀) (ε : E) :
    invNorm σ u₀.det = 1 ∧ IsUnitaryMat σ (borderedGram J ε) (embedGLBlock u₀) := by
  have hd := congrArg Matrix.det hu.1
  rw [Matrix.det_mul, Matrix.det_mul, det_sigmaConjTranspose] at hd
  have hmul : invNorm σ u₀.det * J.det = 1 * J.det := by
    calc
      invNorm σ u₀.det * J.det = σ u₀.det * J.det * u₀.det := by
        simp only [invNorm]
        ring
      _ = 1 * J.det := by rw [hd, one_mul]
  have hct : sigmaConjTranspose σ (embedGLBlock u₀) = embedGLBlock (sigmaConjTranspose σ u₀) := by
    ext i j
    refine Fin.lastCases ?_ (fun _ ↦ ?_) i
    · refine Fin.lastCases (by simp [embedGLBlock, sigmaConjTranspose])
        (fun _ ↦ by simp [embedGLBlock, sigmaConjTranspose]) j
    · refine Fin.lastCases (by simp [embedGLBlock, sigmaConjTranspose])
        (fun _ ↦ by simp [embedGLBlock, sigmaConjTranspose]) j
  refine ⟨hJ.2.mul_left_inj.mp hmul, ?_, (det_embedGLBlock u₀).symm ▸ hu.2⟩
  rw [hct]
  simp only [embedGLBlock, borderedGram, ← borderedToMatrix_borderedMul]
  exact congrArg borderedToMatrix (borderedMat_eq_of_parts
    (Matrix.ext fun i j ↦ by
      simpa [borderedMul, Matrix.mul_apply] using congrFun (congrFun hu.1 i) j)
    (funext fun _ ↦ by simp [borderedMul])
    (funext fun _ ↦ by simp [borderedMul, Matrix.vecMul, dotProduct]) (by simp [borderedMul]))
/-- Hermitian Krylov Gram matrix $G_J(A, u) = C(A, u)^* J C(A, u)$. -/
def krylovGramMat {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (J A : Matrix (Fin n) (Fin n) E) (u : Fin n → E) : Matrix (Fin n) (Fin n) E :=
  sigmaConjTranspose σ (krylovColMat A u) * J * krylovColMat A u
/-- Unitary invariance $G_J(u_0 \cdot g) = G_J(g)$ for every $u_0 \in \mathrm{U}(J)$. -/
theorem krylovGramMat_conjBordered {n : ℕ} {E : Type*} [CommRing E] {σ : E →+* E}
    {J u₀ : Matrix (Fin n) (Fin n) E} (hu : IsUnitaryMat σ J u₀) (g : BorderedMat n E) :
    krylovGramMat σ J (conjBordered u₀ g).coreMat (conjBordered u₀ g).colVec =
      krylovGramMat σ J g.coreMat g.colVec := by
  simp only [conjBordered, krylovGramMat, krylovColMat_conj hu.2, sigmaConjTranspose_mul]
  calc
    sigmaConjTranspose σ (krylovColMat g.coreMat g.colVec) * sigmaConjTranspose σ u₀ * J *
        (u₀ * krylovColMat g.coreMat g.colVec) =
        sigmaConjTranspose σ (krylovColMat g.coreMat g.colVec) *
          (sigmaConjTranspose σ u₀ * J * u₀) * krylovColMat g.coreMat g.colVec := by
      simp [mul_assoc]
    _ = sigmaConjTranspose σ (krylovColMat g.coreMat g.colVec) * J *
          krylovColMat g.coreMat g.colVec := by rw [hu.1]
/-- Basis-change determinant law $\det(P^* G P) = N_\sigma(\det P) \cdot \det G$. -/
theorem det_sigmaConjTranspose_mul_self {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (G P : Matrix (Fin n) (Fin n) E) :
    (sigmaConjTranspose σ P * G * P).det = invNorm σ P.det * G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, det_sigmaConjTranspose, invNorm]
  ring
/-- Determinant factorization $\det G_J(A, u) = N_\sigma(\det C(A, u)) \cdot \det J$. -/
theorem det_krylovGramMat {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (J A : Matrix (Fin n) (Fin n) E) (u : Fin n → E) :
    (krylovGramMat σ J A u).det = invNorm σ (krylovColMat A u).det * J.det :=
  det_sigmaConjTranspose_mul_self σ J (krylovColMat A u)
/-- Unitary conjugacy orbit relation on `BorderedMat n E` under $\mathrm{U}(J)$. -/
def AreUnitaryConj {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (J : Matrix (Fin n) (Fin n) E) (g₁ g₂ : BorderedMat n E) : Prop :=
  ∃ u₀ : Matrix (Fin n) (Fin n) E, IsUnitaryMat σ J u₀ ∧ conjBordered u₀ g₁ = g₂
/-- Reflexivity of `AreUnitaryConj`. -/
theorem areUnitaryConj_refl {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (J : Matrix (Fin n) (Fin n) E) (g : BorderedMat n E) : AreUnitaryConj σ J g g :=
  ⟨1, isUnitaryMat_one σ J, conjBordered_one g⟩
/-- Two cyclic bordered matrices are $\mathrm{U}(J)$-conjugate iff they share both
`jacquetRallisJet` and `krylovGramMat`. -/
theorem areUnitaryConj_iff_jet_and_gram_eq {n : ℕ} {E : Type*} [CommRing E]
    {σ : E →+* E} {J : Matrix (Fin n) (Fin n) E} {g₁ g₂ : BorderedMat n E}
    (hC₁ : IsUnit (krylovColMat g₁.coreMat g₁.colVec).det)
    (hC₂ : IsUnit (krylovColMat g₂.coreMat g₂.colVec).det) :
    AreUnitaryConj σ J g₁ g₂ ↔
      jacquetRallisJet g₁ = jacquetRallisJet g₂ ∧
      krylovGramMat σ J g₁.coreMat g₁.colVec = krylovGramMat σ J g₂.coreMat g₂.colVec := by
  constructor
  · rintro ⟨u₀, hu₀, rfl⟩
    exact ⟨(jacquetRallisJet_conjBordered hu₀.2 g₁).symm,
      (krylovGramMat_conjBordered hu₀ g₁).symm⟩
  · rintro ⟨hjet, hgram⟩
    rcases (areGLConj_iff_jet_eq_of_cyclic hC₁ hC₂).mpr hjet with ⟨u₀, hu₀, hconj⟩
    refine ⟨u₀, ⟨?_, hu₀⟩, hconj⟩
    have hC_eq : krylovColMat g₂.coreMat g₂.colVec =
        u₀ * krylovColMat g₁.coreMat g₁.colVec :=
      hconj ▸ krylovColMat_conj hu₀ g₁.coreMat g₁.colVec
    rw [krylovGramMat, krylovGramMat, hC_eq, sigmaConjTranspose_mul] at hgram
    set C₁ := krylovColMat g₁.coreMat g₁.colVec
    have hC₁_star : IsUnit (sigmaConjTranspose σ C₁).det := (det_sigmaConjTranspose σ C₁).symm ▸
      hC₁.map σ
    have heq : sigmaConjTranspose σ C₁ * (sigmaConjTranspose σ u₀ * J * u₀) * C₁ =
        sigmaConjTranspose σ C₁ * J * C₁ := by simpa [mul_assoc] using hgram.symm
    calc
      sigmaConjTranspose σ u₀ * J * u₀ =
          ((sigmaConjTranspose σ C₁)⁻¹ * sigmaConjTranspose σ C₁) *
            (sigmaConjTranspose σ u₀ * J * u₀) * (C₁ * C₁⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hC₁_star, Matrix.mul_nonsing_inv _ hC₁, one_mul, mul_one]
      _ = (sigmaConjTranspose σ C₁)⁻¹ *
            (sigmaConjTranspose σ C₁ * (sigmaConjTranspose σ u₀ * J * u₀) * C₁) * C₁⁻¹ := by
        simp [mul_assoc]
      _ = ((sigmaConjTranspose σ C₁)⁻¹ * sigmaConjTranspose σ C₁) * J * (C₁ * C₁⁻¹) := by
        rw [heq]
        simp [mul_assoc]
      _ = J := by
        rw [Matrix.nonsing_inv_mul _ hC₁_star, Matrix.mul_nonsing_inv _ hC₁, one_mul, mul_one]
/-- Bordered self-adjointness $\widetilde{J}_\varepsilon M = M^* \widetilde{J}_\varepsilon$. -/
def IsGramSelfAdjoint {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (J : Matrix (Fin n) (Fin n) E) (ε : E) (g : BorderedMat n E) : Prop :=
  borderedGram J ε * borderedToMatrix g =
    sigmaConjTranspose σ (borderedToMatrix g) * borderedGram J ε
/-- Block criterion establishing `IsGramSelfAdjoint` from core, vector, and corner identities. -/
theorem isGramSelfAdjoint_of_blocks {n : ℕ} {E : Type*} [CommRing E]
    {σ : E →+* E} (hσ : IsRingInvolution σ) {J : Matrix (Fin n) (Fin n) E} {ε : E}
    (hJ : sigmaConjTranspose σ J = J) (hε : σ ε = ε) (g : BorderedMat n E)
    (hA : J * g.coreMat = sigmaConjTranspose σ g.coreMat * J)
    (huv : J.mulVec g.colVec = fun i ↦ σ (g.rowCovec i) * ε)
    (hd : ε * g.cornerScalar = σ g.cornerScalar * ε) : IsGramSelfAdjoint σ J ε g := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simpa [borderedGram, sigmaConjTranspose, Matrix.mul_apply, Fin.sum_univ_castSucc] using hd
    · have hj := congrArg σ (congrFun huv j')
      have hJsym : ∀ k : Fin n, σ (J j' k) = J k j' := fun k ↦ congrFun (congrFun hJ k) j'
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hε, hJsym] at hj
      rw [hσ (g.rowCovec j')] at hj
      simpa [borderedGram, sigmaConjTranspose, Matrix.mul_apply, Fin.sum_univ_castSucc,
        mul_comm] using hj.symm
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simpa [borderedGram, sigmaConjTranspose, Matrix.mul_apply, Fin.sum_univ_castSucc,
        Matrix.mulVec, dotProduct] using congrFun huv i'
    · simpa [borderedGram, sigmaConjTranspose, Matrix.mul_apply, Fin.sum_univ_castSucc] using
        congrFun (congrFun hA i') j'
/-- Gram-Hankel identity $\varepsilon H(g) = G_J(A, u)$ under `IsGramSelfAdjoint`. -/
theorem smul_hankelKrylovMat_eq_krylovGramMat {n : ℕ} {E : Type*} [CommRing E]
    {σ : E →+* E} {J : Matrix (Fin n) (Fin n) E} {ε : E} {g : BorderedMat n E}
    (hsa : IsGramSelfAdjoint σ J ε g) :
    ε • hankelKrylovMat g = krylovGramMat σ J g.coreMat g.colVec := by
  have hJA : J * g.coreMat = sigmaConjTranspose σ g.coreMat * J :=
    Matrix.ext fun i j ↦ by
      simpa [borderedGram, sigmaConjTranspose, Matrix.mul_apply, Fin.sum_univ_castSucc] using
        congrFun (congrFun hsa i.castSucc) j.castSucc
  have hJApow : ∀ m : ℕ, J * g.coreMat ^ m = sigmaConjTranspose σ (g.coreMat ^ m) * J := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hJA, ← mul_assoc, ← sigmaConjTranspose_mul,
        ← pow_succ', ← pow_succ]
  have hv : ∀ l : Fin n, ε * g.rowCovec l = ∑ k : Fin n, σ (g.colVec k) * J k l := fun l ↦ by
    simpa [borderedGram, sigmaConjTranspose, Matrix.mul_apply, Fin.sum_univ_castSucc] using
      congrFun (congrFun hsa (Fin.last n)) l.castSucc
  ext i j
  have hrow : ∀ l : Fin n, ε * Matrix.vecMul g.rowCovec (g.coreMat ^ (i : ℕ)) l =
      ∑ m : Fin n, σ (((g.coreMat ^ (i : ℕ)).mulVec g.colVec) m) * J m l := fun l ↦ by
    calc
      ε * Matrix.vecMul g.rowCovec (g.coreMat ^ (i : ℕ)) l =
          ∑ r : Fin n, (∑ k : Fin n, σ (g.colVec k) * J k r) * (g.coreMat ^ (i : ℕ)) r l := by
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, ← mul_assoc]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hv r]
      _ = ∑ k : Fin n, σ (g.colVec k) *
            (sigmaConjTranspose σ (g.coreMat ^ (i : ℕ)) * J) k l := by
        rw [← hJApow (i : ℕ)]
        simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = ∑ m : Fin n, σ (((g.coreMat ^ (i : ℕ)).mulVec g.colVec) m) * J m l := by
        simp only [Matrix.mul_apply, sigmaConjTranspose, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← krylovRowMat_mul_krylovColMat g]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, krylovRowMat, krylovColMat,
    krylovGramMat, sigmaConjTranspose, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← mul_assoc, hrow l]
/-- Unitary orbit bijection on $\widetilde{J}_\varepsilon$-self-adjoint regular elements. -/
theorem areUnitaryConj_iff_jet_eq_of_selfAdjoint {n : ℕ} {E : Type*} [Field E]
    {σ : E →+* E} {J : Matrix (Fin n) (Fin n) E} {ε : E} {g₁ g₂ : BorderedMat n E}
    (hsa₁ : IsGramSelfAdjoint σ J ε g₁) (hsa₂ : IsGramSelfAdjoint σ J ε g₂)
    (hreg : rallisDiscriminant g₁ ≠ 0) :
    AreUnitaryConj σ J g₁ g₂ ↔ jacquetRallisJet g₁ = jacquetRallisJet g₂ := by
  refine ⟨fun ⟨u₀, hu₀, h⟩ ↦ h ▸ (jacquetRallisJet_conjBordered hu₀.2 g₁).symm, fun hjet ↦ ?_⟩
  have hhd := hankel_and_discriminant_eq_of_jet_eq hjet
  have hreg₂ : rallisDiscriminant g₂ ≠ 0 := by rwa [← hhd.2]
  rw [areUnitaryConj_iff_jet_and_gram_eq (right_ne_zero_of_mul hreg).isUnit
    (right_ne_zero_of_mul hreg₂).isUnit]
  refine ⟨hjet, ?_⟩
  rw [← smul_hankelKrylovMat_eq_krylovGramMat hsa₁,
    ← smul_hankelKrylovMat_eq_krylovGramMat hsa₂, hhd.1]
/-- Quadratic norm-class sign character $\eta : E \to \mathbb{Z}$ on $\sigma$-fixed elements. -/
def IsNormSignChar {E : Type*} [CommRing E] (σ : E →+* E) (η : E → ℤ) : Prop :=
  (∀ x y : E, σ x = x → σ y = y → η (x * y) = η x * η y) ∧
  (∀ x : E, σ x = x → x ≠ 0 → η x = 1 ∨ η x = -1) ∧
  (∀ z : E, z ≠ 0 → η (invNorm σ z) = 1)
/-- Pair of opposite Hermitian Gram forms $(J^+, J^-)$ over $(E, \sigma)$ with border scalar. -/
structure PureInnerFormPair (n : ℕ) (E : Type*) [CommRing E] where
  /-- Underlying involutive ring endomorphism $\sigma : E \to+* E$. -/
  involution : E →+* E
  /-- Positive norm-class Hermitian Gram matrix $J^+$. -/
  posGram : Matrix (Fin n) (Fin n) E
  /-- Negative norm-class Hermitian Gram matrix $J^-$. -/
  negGram : Matrix (Fin n) (Fin n) E
  /-- Border extension scalar $\varepsilon \in E$. -/
  borderUnit : E
/-- Opposite-sign pure inner form predicate ($\eta(\det J^+) = +1$ and $\eta(\det J^-) = -1$). -/
def IsOppositeInnerFormPair {n : ℕ} {E : Type*} [CommRing E]
    (P : PureInnerFormPair n E) (η : E → ℤ) : Prop :=
  IsHermitianGram P.involution P.posGram ∧ IsHermitianGram P.involution P.negGram ∧
  η P.posGram.det = 1 ∧ η P.negGram.det = -1
/-- Norm-class sign invariance $\eta(\det(Q^* G Q)) = \eta(\det G)$ under basis change. -/
theorem normSign_det_conjTranspose_mul {n : ℕ} {E : Type*} [Field E]
    {σ : E →+* E} {η : E → ℤ} (hσ : IsRingInvolution σ) (hη : IsNormSignChar σ η)
    {G Q : Matrix (Fin n) (Fin n) E} (hG : sigmaConjTranspose σ G = G) (hQ : Q.det ≠ 0) :
    η (sigmaConjTranspose σ Q * G * Q).det = η G.det := by
  have hGfix : σ G.det = G.det := by rw [← det_sigmaConjTranspose, hG]
  rw [det_sigmaConjTranspose_mul_self,
    hη.1 (invNorm σ Q.det) G.det (invNorm_mul_and_fixed hσ Q.det Q.det).2.1 hGfix,
    hη.2.2 Q.det hQ, one_mul]
/-- Krylov Gram and Rallis discriminant sign laws on $\widetilde{J}_1$-self-adjoint elements. -/
theorem normSign_rallisDiscriminant_of_selfAdjoint {n : ℕ} {E : Type*} [Field E]
    {σ : E →+* E} {η : E → ℤ} (hσ : IsRingInvolution σ) (hη : IsNormSignChar σ η)
    {J : Matrix (Fin n) (Fin n) E} {g : BorderedMat n E}
    (hJ : IsHermitianGram σ J) (hsa : IsGramSelfAdjoint σ J 1 g)
    (hreg : rallisDiscriminant g ≠ 0) :
    η (krylovGramMat σ J g.coreMat g.colVec).det = η J.det ∧
    η (rallisDiscriminant g) = η J.det := by
  have hgram : η (krylovGramMat σ J g.coreMat g.colVec).det = η J.det :=
    normSign_det_conjTranspose_mul hσ hη hJ.1 (right_ne_zero_of_mul hreg)
  have h1 : hankelKrylovMat g = krylovGramMat σ J g.coreMat g.colVec := by
    simpa using smul_hankelKrylovMat_eq_krylovGramMat hsa
  exact ⟨hgram, by rw [rallisDiscriminant_eq_det_hankel, h1, hgram]⟩
/-- Mutual exclusion across opposite pure inner forms: no regular Jacquet-Rallis invariant jet can
be realized simultaneously on both $J^+$ and $J^-$ at $\varepsilon = 1$. -/
theorem not_both_innerForms_realize_jet {n : ℕ} {E : Type*} [Field E]
    {P : PureInnerFormPair n E} {η : E → ℤ}
    (hσ : IsRingInvolution P.involution) (hη : IsNormSignChar P.involution η)
    (hP : IsOppositeInnerFormPair P η) {gpos gneg : BorderedMat n E}
    (hsapos : IsGramSelfAdjoint P.involution P.posGram 1 gpos)
    (hsaneg : IsGramSelfAdjoint P.involution P.negGram 1 gneg)
    (hreg : rallisDiscriminant gpos ≠ 0) : jacquetRallisJet gpos ≠ jacquetRallisJet gneg := by
  intro hjet
  have hreg_neg : rallisDiscriminant gneg ≠ 0 := by
    rwa [← (hankel_and_discriminant_eq_of_jet_eq hjet).2]
  have hs_pos : η (rallisDiscriminant gpos) = 1 := by
    rw [(normSign_rallisDiscriminant_of_selfAdjoint hσ hη hP.1 hsapos hreg).2, hP.2.2.1]
  have hs_neg : η (rallisDiscriminant gneg) = -1 := by
    rw [(normSign_rallisDiscriminant_of_selfAdjoint hσ hη hP.2.1 hsaneg hreg_neg).2, hP.2.2.2]
  rw [(hankel_and_discriminant_eq_of_jet_eq hjet).2, hs_neg] at hs_pos
  omega
/-- Exact pure inner form dichotomy pinning $J^+$ vs $J^-$ via $\eta(\Delta_{\mathrm{JR}}(g))$. -/
theorem innerForm_dichotomy_of_rallisDiscriminant {n : ℕ} {E : Type*} [Field E]
    {P : PureInnerFormPair n E} {η : E → ℤ}
    (hσ : IsRingInvolution P.involution) (hη : IsNormSignChar P.involution η)
    (hP : IsOppositeInnerFormPair P η)
    {J : Matrix (Fin n) (Fin n) E} (hJmem : J = P.posGram ∨ J = P.negGram)
    {g : BorderedMat n E} (hsa : IsGramSelfAdjoint P.involution J 1 g)
    (hreg : rallisDiscriminant g ≠ 0) :
    (η (rallisDiscriminant g) = 1 ↔ J = P.posGram) ∧
    (η (rallisDiscriminant g) = -1 ↔ J = P.negGram) := by
  have hneq : P.posGram ≠ P.negGram := fun heq ↦ by
    have h1 := hP.2.2.1
    rw [heq, hP.2.2.2] at h1
    omega
  rcases hJmem with rfl | rfl
  · rw [(normSign_rallisDiscriminant_of_selfAdjoint hσ hη hP.1 hsa hreg).2, hP.2.2.1]
    exact ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ⟨by omega, fun h ↦ (hneq h).elim⟩⟩
  · rw [(normSign_rallisDiscriminant_of_selfAdjoint hσ hη hP.2.1 hsa hreg).2, hP.2.2.2]
    exact ⟨⟨by omega, fun h ↦ (hneq h.symm).elim⟩, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-! ### 5. Concrete ground realizations (`n = 2, 3` over `ℚ, ℂ`) and sharpness counterexamples -/

/-- Concrete length-$2$ vector constructor over `Fin 2`. -/
def vec2 {K : Type*} (a b : K) : Fin 2 → K := fun i ↦ if (i : ℕ) = 0 then a else b
/-- Concrete $2 \times 2$ matrix constructor over `Fin 2`. -/
def mat2 {K : Type*} (a b c d : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 then a else b) else (if (j : ℕ) = 0 then c else d)
/-- Determinant and leading coordinate formula for `mat2` and `vec2`. -/
theorem det_mat2_and_vec2 {K : Type*} [CommRing K] (a b c d : K) :
    (mat2 a b c d).det = a * d - b * c ∧ vec2 a b 0 = a :=
  ⟨by simp [Matrix.det_fin_two, mat2], by simp [vec2]⟩
private theorem ext_fin2 {K : Type*} {M N : Matrix (Fin 2) (Fin 2) K}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
private theorem funext_fin2 {K : Type*} {v w : Fin 2 → K} (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    v = w := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
private theorem funext_fin3 {K : Type*} {v w : Fin 3 → K}
    (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
private theorem trace_mat2 {K : Type*} [CommRing K] (a b c d : K) :
    (mat2 a b c d).trace = a + d := by simp [Matrix.trace, Fin.sum_univ_two, mat2]
private theorem mat2_one {K : Type*} [CommRing K] : mat2 (1 : K) 0 0 1 = 1 :=
  ext_fin2 (by simp [mat2]) (by simp [mat2]) (by simp [mat2]) (by simp [mat2])
private theorem mat2_mul {K : Type*} [CommRing K] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
           (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) :=
  ext_fin2 (by simp [Matrix.mul_apply, Fin.sum_univ_two, mat2])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two, mat2])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two, mat2])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two, mat2])
private theorem mat2_mulVec {K : Type*} [CommRing K] (a b c d x y : K) :
    (mat2 a b c d).mulVec (vec2 x y) = vec2 (a * x + b * y) (c * x + d * y) :=
  funext_fin2 (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat2, vec2])
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat2, vec2])
private theorem vecMul_mat2 {K : Type*} [CommRing K] (x y a b c d : K) :
    Matrix.vecMul (vec2 x y) (mat2 a b c d) = vec2 (x * a + y * c) (x * b + y * d) :=
  funext_fin2 (by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, mat2, vec2])
    (by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, mat2, vec2])
private theorem sigmaConjTranspose_mat2 {E : Type*} [CommRing E] (σ : E →+* E) (a b c d : E) :
    sigmaConjTranspose σ (mat2 a b c d) = mat2 (σ a) (σ c) (σ b) (σ d) :=
  ext_fin2 (by simp [sigmaConjTranspose, mat2]) (by simp [sigmaConjTranspose, mat2])
    (by simp [sigmaConjTranspose, mat2]) (by simp [sigmaConjTranspose, mat2])
private theorem sigmaConjTranspose_diagonal {n : ℕ} {E : Type*} [CommRing E]
    (σ : E →+* E) (v : Fin n → E) (hv : ∀ i, σ (v i) = v i) :
    sigmaConjTranspose σ (Matrix.diagonal v) = Matrix.diagonal v := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [sigmaConjTranspose, hv i]
  · simp [sigmaConjTranspose, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]
/-- Closed rank-$2$ regular rational bordered matrix with $\Delta_{\mathrm{JR}} = -9$. -/
def borderedRatRank2 : BorderedMat 2 ℚ := ⟨mat2 1 2 3 4, vec2 1 0, vec2 0 1, 5⟩
/-- Companion normal form of `borderedRatRank2` over $\mathbb{Q}$. -/
def borderedRatRank2Norm : BorderedMat 2 ℚ := ⟨mat2 0 2 1 5, vec2 1 0, vec2 0 3, 5⟩
/-- Closed rank-$2$ rational `JacquetRallisJet` matching `borderedRatRank2`. -/
noncomputable def jetRatRank2 : JacquetRallisJet 2 ℚ :=
  ⟨X ^ 2 - C 5 * X - C 2, vec2 2 5, vec2 0 3, 5⟩
/-- Closed rank-$3$ regular rational bordered matrix with $\Delta_{\mathrm{JR}} = -4$. -/
def borderedRatRank3 : BorderedMat 3 ℚ :=
  ⟨Matrix.of ![![0, 1, 0], ![0, 0, 1], ![2, -1, 1]], ![1, 0, 0], ![1, 0, 0], 7⟩
/-- Closed rank-$3$ rational `JacquetRallisJet` matching `borderedRatRank3`. -/
noncomputable def jetRatRank3 : JacquetRallisJet 3 ℚ :=
  ⟨X ^ 3 - X ^ 2 + X - C 2, ![3, 1, -1], ![1, 0, 0], 7⟩
/-- Field verification and $\Delta_{\mathrm{JR}} = -9$ evaluation for `borderedRatRank2`. -/
theorem rallisDiscriminant_borderedRatRank2 :
    borderedRatRank2.coreMat 0 1 = 2 ∧ borderedRatRank2.colVec 0 = 1 ∧
    borderedRatRank2.rowCovec 1 = 1 ∧ rallisDiscriminant borderedRatRank2 = -9 := by
  refine ⟨by simp [borderedRatRank2, mat2], by simp [borderedRatRank2, vec2],
    by simp [borderedRatRank2, vec2], ?_⟩
  simp [rallisDiscriminant, krylovRowMat, krylovColMat, borderedRatRank2, Matrix.det_fin_two,
    vecMul_mat2, mat2_mulVec, vec2]
  norm_num
/-- Explicit $\mathrm{GL}_2(\mathbb{Q})$-conjugation of `borderedRatRank2` to normal form. -/
theorem conjBordered_and_jet_borderedRatRank2 :
    AreGLConj borderedRatRank2 borderedRatRank2Norm ∧
    jacquetRallisJet borderedRatRank2 = jetRatRank2 ∧
    jetRatRank2.cornerEntry = borderedRatRank2.cornerScalar := by
  have hh : IsUnit (mat2 (1 : ℚ) (-1 / 3) 0 (1 / 3)).det := by
    rw [(det_mat2_and_vec2 (1 : ℚ) (-1 / 3) 0 (1 / 3)).1]
    norm_num
  have hinv : (mat2 (1 : ℚ) (-1 / 3) 0 (1 / 3))⁻¹ = mat2 1 1 0 3 := by
    apply Matrix.inv_eq_right_inv
    rw [mat2_mul, ← mat2_one]
    norm_num
  have hconj : conjBordered (mat2 1 (-1 / 3) 0 (1 / 3)) borderedRatRank2 =
      borderedRatRank2Norm := by
    apply borderedMat_eq_of_parts
    · simp only [conjBordered, borderedRatRank2, borderedRatRank2Norm, hinv, mat2_mul]
      norm_num
    · simp only [conjBordered, borderedRatRank2, borderedRatRank2Norm, mat2_mulVec]
      norm_num
    · simp only [conjBordered, borderedRatRank2, borderedRatRank2Norm, hinv, vecMul_mat2]
      norm_num
    · rfl
  refine ⟨⟨mat2 1 (-1 / 3) 0 (1 / 3), hh, hconj⟩, ?_, rfl⟩
  have ht0 : (jacquetRallisJet borderedRatRank2).tracePowers 0 = jetRatRank2.tracePowers 0 := by
    simp [jacquetRallisJet, jetRatRank2, tracePowerInv, Matrix.trace, Fin.sum_univ_two, vec2]
    norm_num
  have ht1 : (jacquetRallisJet borderedRatRank2).tracePowers 1 = jetRatRank2.tracePowers 1 := by
    simp [jacquetRallisJet, jetRatRank2, tracePowerInv, borderedRatRank2, trace_mat2, vec2]
    norm_num
  apply jacquetRallisJet_eq_of_parts
  · dsimp [jacquetRallisJet, jetRatRank2, borderedRatRank2]
    rw [charpoly_fin2_of_traces, pow_two (mat2 (1 : ℚ) 2 3 4), mat2_mul, trace_mat2, trace_mat2]
    norm_num
    ring
  · exact funext_fin2 ht0 ht1
  · exact funext_fin2
      (by simp [jacquetRallisJet, jetRatRank2, krylovPairing, borderedRatRank2, dotProduct, vec2])
      (by simp [jacquetRallisJet, jetRatRank2, krylovPairing, borderedRatRank2, mat2_mulVec,
        dotProduct, Fin.sum_univ_two, vec2])
  · rfl
/-- Jet evaluation and $\Delta_{\mathrm{JR}} = -4$ verification for `borderedRatRank3`. -/
theorem jacquetRallisJet_borderedRatRank3 :
    jacquetRallisJet borderedRatRank3 = jetRatRank3 ∧
    rallisDiscriminant borderedRatRank3 = -4 := by
  refine ⟨?_, ?_⟩
  · apply jacquetRallisJet_eq_of_parts
    · dsimp [jacquetRallisJet, jetRatRank3, borderedRatRank3]
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp [Matrix.charmatrix, Matrix.diagonal]
      ring
    · refine funext_fin3 ?_
        (by simp [jacquetRallisJet, jetRatRank3, tracePowerInv, borderedRatRank3, Matrix.trace,
          Fin.sum_univ_three])
        (by simp [jacquetRallisJet, jetRatRank3, tracePowerInv, borderedRatRank3, sq, Matrix.trace,
          Matrix.mul_apply, Fin.sum_univ_three])
      simp [jacquetRallisJet, jetRatRank3, tracePowerInv, Matrix.trace, Fin.sum_univ_three]
      norm_num
    · exact funext_fin3
        (by simp [jacquetRallisJet, jetRatRank3, krylovPairing, borderedRatRank3, dotProduct,
          Fin.sum_univ_three])
        (by simp [jacquetRallisJet, jetRatRank3, krylovPairing, borderedRatRank3, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three])
        (by simp [jacquetRallisJet, jetRatRank3, krylovPairing, borderedRatRank3, sq, Matrix.mulVec,
          Matrix.mul_apply, dotProduct, Fin.sum_univ_three])
    · rfl
  · simp [rallisDiscriminant, krylovRowMat, krylovColMat, borderedRatRank3, Matrix.det_fin_three,
      sq, Matrix.vecMul, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
    norm_num
private noncomputable def orderedSign {R : Type*} [Ring R] [LinearOrder R] (x : R) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0
private theorem orderedSign_mul {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (x y : R) : orderedSign (x * y) = orderedSign x * orderedSign y := by
  simp only [orderedSign]
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rcases lt_trichotomy 0 y with hy | rfl | hy
    · simp [hx, hy, mul_pos hx hy]
    · simp
    · simp [hx, not_lt.mpr (le_of_lt hy), hy, not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hx hy)),
        mul_neg_of_pos_of_neg hx hy]
  · simp
  · rcases lt_trichotomy 0 y with hy | rfl | hy
    · simp [not_lt.mpr (le_of_lt hx), hx, hy, not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hx hy)),
        mul_neg_of_neg_of_pos hx hy]
    · simp
    · simp [not_lt.mpr (le_of_lt hx), hx, not_lt.mpr (le_of_lt hy), hy,
        mul_pos_of_neg_of_neg hx hy]
/-- Rational sign character $\eta_{\mathbb{Q}} : \mathbb{Q} \to \mathbb{Z}$. -/
def ratNormSign (q : ℚ) : ℤ := if 0 < q then 1 else if q < 0 then -1 else 0
/-- Archimedean real-part sign character $\eta_{\mathbb{C}} : \mathbb{C} \to \mathbb{Z}$. -/
noncomputable def archimedeanNormSign (z : ℂ) : ℤ :=
  if 0 < z.re then 1 else if z.re < 0 then -1 else 0
/-- `ratNormSign` is a quadratic norm-sign character on $(\mathbb{Q}, \mathrm{id})$. -/
theorem isNormSignChar_ratNormSign : IsNormSignChar (RingHom.id ℚ) ratNormSign := by
  have heq : ratNormSign = orderedSign := rfl
  refine ⟨fun x y _ _ ↦ by simpa [heq] using orderedSign_mul x y, ?_, fun z hz ↦ by
    simp only [ratNormSign, invNorm, RingHom.id_apply, mul_self_pos.mpr hz, ↓reduceIte]⟩
  intro x _ hx
  simp only [ratNormSign]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact Or.inr (by simp [not_lt.mpr (le_of_lt hlt), hlt])
  · exact Or.inl (by simp [hgt])
private theorem im_eq_zero_of_conj_eq {z : ℂ} (hz : starRingEnd ℂ z = z) : z.im = 0 := by
  have him := congrArg Complex.im hz
  simp only [Complex.conj_im] at him
  linarith
/-- `archimedeanNormSign` is a quadratic norm-sign character on $(\mathbb{C}, \mathrm{conj})$. -/
theorem isNormSignChar_archimedeanNormSign :
    IsNormSignChar (starRingEnd ℂ) archimedeanNormSign := by
  have heq : ∀ z : ℂ, archimedeanNormSign z = orderedSign z.re := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    have hre : (x * y).re = x.re * y.re := by
      simp [Complex.mul_re, im_eq_zero_of_conj_eq hx, im_eq_zero_of_conj_eq hy]
    rw [heq, heq, heq, hre]
    exact orderedSign_mul x.re y.re
  · intro x hx hne
    have hxre : x.re ≠ 0 := fun h0 ↦ hne (Complex.ext h0 (im_eq_zero_of_conj_eq hx))
    simp only [archimedeanNormSign]
    rcases lt_or_gt_of_ne hxre with hlt | hgt
    · exact Or.inr (by simp [not_lt.mpr (le_of_lt hlt), hlt])
    · exact Or.inl (by simp [hgt])
  · intro z hz
    rw [heq]
    have hre : (invNorm (starRingEnd ℂ) z).re = z.re * z.re + z.im * z.im := by
      simp [invNorm, Complex.mul_re]
    rw [hre]
    have hpos : 0 < z.re * z.re + z.im * z.im := by
      by_cases hzr : z.re = 0
      · rw [hzr, zero_mul, zero_add]
        exact mul_self_pos.mpr fun hzi ↦ hz (Complex.ext hzr hzi)
      · linarith [mul_self_pos.mpr hzr, mul_self_nonneg z.im]
    simp [orderedSign, hpos]
/-- Closed rank-$2$ complex pure inner form pair: $J^+ = I_2$ vs $J^- = \mathrm{diag}(1, -1)$. -/
noncomputable def complexInnerFormsRank2 : PureInnerFormPair 2 ℂ :=
  ⟨starRingEnd ℂ, mat2 1 0 0 1, mat2 1 0 0 (-1), 1⟩
/-- Closed rank-$3$ complex pure inner form pair: $J^+ = \mathrm{diag}(1, 1, 2)$ vs
$J^- = \mathrm{diag}(1, 1, -2)$. -/
noncomputable def complexInnerFormsRank3 : PureInnerFormPair 3 ℂ :=
  ⟨starRingEnd ℂ, Matrix.diagonal ![1, 1, 2], Matrix.diagonal ![1, 1, -2], 1⟩
/-- Verification that `complexInnerFormsRank2` satisfies `IsOppositeInnerFormPair`. -/
theorem isOppositeInnerFormPair_complexRank2 :
    IsRingInvolution complexInnerFormsRank2.involution ∧
    IsOppositeInnerFormPair complexInnerFormsRank2 archimedeanNormSign ∧
    complexInnerFormsRank2.borderUnit = 1 :=
  ⟨isRingInvolution_starRingEnd,
   ⟨⟨by simp [complexInnerFormsRank2, sigmaConjTranspose_mat2],
     by simp [complexInnerFormsRank2, (det_mat2_and_vec2 (1 : ℂ) 0 0 1).1]⟩,
    ⟨by simp [complexInnerFormsRank2, sigmaConjTranspose_mat2],
     by simp [complexInnerFormsRank2, (det_mat2_and_vec2 (1 : ℂ) 0 0 (-1)).1]⟩,
    by simp [complexInnerFormsRank2, (det_mat2_and_vec2 (1 : ℂ) 0 0 1).1, archimedeanNormSign],
    by simp [complexInnerFormsRank2, (det_mat2_and_vec2 (1 : ℂ) 0 0 (-1)).1,
      archimedeanNormSign]⟩, rfl⟩
/-- Verification that `complexInnerFormsRank3` satisfies `IsOppositeInnerFormPair`. -/
theorem isOppositeInnerFormPair_complexRank3 :
    IsOppositeInnerFormPair complexInnerFormsRank3 archimedeanNormSign ∧
    complexInnerFormsRank3.borderUnit = 1 := by
  refine ⟨⟨⟨sigmaConjTranspose_diagonal _ _ fun i ↦ ?_,
      by simp [complexInnerFormsRank3, Matrix.det_diagonal, Fin.prod_univ_three]⟩,
    ⟨sigmaConjTranspose_diagonal _ _ fun i ↦ ?_,
      by simp [complexInnerFormsRank3, Matrix.det_diagonal, Fin.prod_univ_three]⟩,
    by simp [complexInnerFormsRank3, Matrix.det_diagonal, Fin.prod_univ_three, archimedeanNormSign],
    by simp [complexInnerFormsRank3, Matrix.det_diagonal, Fin.prod_univ_three,
      archimedeanNormSign]⟩, rfl⟩
  · fin_cases i
    · simp
    · simp
    · simp [map_ofNat]
  · fin_cases i
    · simp
    · simp
    · simp [map_ofNat]
/-- Closed positive-definite $\widetilde{J}^+_1$-self-adjoint bordered element over $\mathbb{C}$. -/
noncomputable def borderedComplexPos : BorderedMat 2 ℂ :=
  ⟨mat2 0 Complex.I (-Complex.I) 1, vec2 1 0, vec2 1 0, 2⟩
/-- Closed indefinite $\widetilde{J}^-_1$-self-adjoint bordered element over $\mathbb{C}$. -/
def borderedComplexIndef : BorderedMat 2 ℂ := ⟨mat2 0 1 (-1) 1, vec2 1 0, vec2 1 0, 2⟩
/-- `borderedComplexPos` is $\widetilde{J}^+_1$-self-adjoint with Gram determinant $+1$. -/
theorem gramDet_borderedComplexPos :
    IsGramSelfAdjoint (starRingEnd ℂ) complexInnerFormsRank2.posGram 1 borderedComplexPos ∧
    (krylovGramMat (starRingEnd ℂ) complexInnerFormsRank2.posGram
      borderedComplexPos.coreMat borderedComplexPos.colVec).det = 1 ∧
    rallisDiscriminant borderedComplexPos = 1 := by
  have hsa : IsGramSelfAdjoint (starRingEnd ℂ) complexInnerFormsRank2.posGram 1
      borderedComplexPos := by
    refine isGramSelfAdjoint_of_blocks isRingInvolution_starRingEnd
      (by simp [complexInnerFormsRank2, sigmaConjTranspose_mat2]) (by simp) _
      (by simp [complexInnerFormsRank2, borderedComplexPos, sigmaConjTranspose_mat2, mat2_mul]) ?_
      (by simp [borderedComplexPos, map_ofNat])
    dsimp [complexInnerFormsRank2, borderedComplexPos]
    rw [mat2_mulVec]
    exact funext_fin2 (by simp [vec2]) (by simp [vec2])
  have hd : rallisDiscriminant borderedComplexPos = 1 := by
    simp [rallisDiscriminant, krylovRowMat, krylovColMat, borderedComplexPos, Matrix.det_fin_two,
      vecMul_mat2, mat2_mulVec, vec2]
  have h1 : hankelKrylovMat borderedComplexPos = krylovGramMat (starRingEnd ℂ)
      complexInnerFormsRank2.posGram borderedComplexPos.coreMat borderedComplexPos.colVec := by
    simpa using smul_hankelKrylovMat_eq_krylovGramMat hsa
  exact ⟨hsa, by rw [← h1, ← rallisDiscriminant_eq_det_hankel, hd], hd⟩
/-- `borderedComplexIndef` is $\widetilde{J}^-_1$-self-adjoint with Gram determinant $-1$. -/
theorem gramDet_borderedComplexIndef :
    IsGramSelfAdjoint (starRingEnd ℂ) complexInnerFormsRank2.negGram 1 borderedComplexIndef ∧
    (krylovGramMat (starRingEnd ℂ) complexInnerFormsRank2.negGram
      borderedComplexIndef.coreMat borderedComplexIndef.colVec).det = -1 ∧
    rallisDiscriminant borderedComplexIndef = -1 := by
  have hsa : IsGramSelfAdjoint (starRingEnd ℂ) complexInnerFormsRank2.negGram 1
      borderedComplexIndef := by
    refine isGramSelfAdjoint_of_blocks isRingInvolution_starRingEnd
      (by simp [complexInnerFormsRank2, sigmaConjTranspose_mat2]) (by simp) _
      (by simp [complexInnerFormsRank2, borderedComplexIndef, sigmaConjTranspose_mat2, mat2_mul]) ?_
      (by simp [borderedComplexIndef, map_ofNat])
    dsimp [complexInnerFormsRank2, borderedComplexIndef]
    rw [mat2_mulVec]
    exact funext_fin2 (by simp [vec2]) (by simp [vec2])
  have hd : rallisDiscriminant borderedComplexIndef = -1 := by
    simp [rallisDiscriminant, krylovRowMat, krylovColMat, borderedComplexIndef, Matrix.det_fin_two,
      vecMul_mat2, mat2_mulVec, vec2]
  have h1 : hankelKrylovMat borderedComplexIndef = krylovGramMat (starRingEnd ℂ)
      complexInnerFormsRank2.negGram borderedComplexIndef.coreMat borderedComplexIndef.colVec := by
    simpa using smul_hankelKrylovMat_eq_krylovGramMat hsa
  exact ⟨hsa, by rw [← h1, ← rallisDiscriminant_eq_det_hankel, hd], hd⟩
/-- Counterexample (a1): singular Krylov column bordered matrix $(I_2, e_0, e_0^T, 0)$. -/
def singularStabBordered : BorderedMat 2 ℚ := ⟨mat2 1 0 0 1, vec2 1 0, vec2 1 0, 0⟩
/-- Non-identity stabilizer matrix $\mathrm{diag}(1, 2) \in \mathrm{GL}_2(\mathbb{Q})$. -/
def singularStabMat : Matrix (Fin 2) (Fin 2) ℚ := mat2 1 0 0 2
/-- Sharpness of cyclicity: `singularStabMat` fixes `singularStabBordered`. -/
theorem conjBordered_singularStab_eq_self :
    (krylovColMat singularStabBordered.coreMat singularStabBordered.colVec).det = 0 ∧
    IsUnit singularStabMat.det ∧
    conjBordered singularStabMat singularStabBordered = singularStabBordered := by
  have hinv : singularStabMat⁻¹ = mat2 1 0 0 (1 / 2) := by
    apply Matrix.inv_eq_right_inv
    rw [singularStabMat, mat2_mul, ← mat2_one]
    norm_num
  refine ⟨by simp [krylovColMat, singularStabBordered, Matrix.det_fin_two, mat2_mulVec, vec2],
    by simp [singularStabMat, (det_mat2_and_vec2 (1 : ℚ) 0 0 2).1], ?_⟩
  apply borderedMat_eq_of_parts
  · dsimp [conjBordered, singularStabBordered]
    rw [hinv, singularStabMat, mat2_mul, mat2_mul]
    norm_num
  · simp only [conjBordered, singularStabBordered, singularStabMat, mat2_mulVec]
    norm_num
  · simp only [conjBordered, singularStabBordered, hinv, vecMul_mat2]
    norm_num
  · rfl
/-- `singularStabMat` is non-trivial ($h \ne I_2$). -/
theorem singularStabMat_ne_one : singularStabMat ≠ 1 := fun h ↦ by
  have h11 := congrFun (congrFun h 1) 1
  simp [singularStabMat, mat2] at h11
/-- Counterexample (a2): Jordan-nilpotent bordered matrix with singular Krylov column. -/
def singularJetBorderedA : BorderedMat 2 ℚ := ⟨mat2 0 1 0 0, vec2 1 0, vec2 1 0, 3⟩
/-- Zero-core bordered matrix sharing its entire `JacquetRallisJet` with `singularJetBorderedA`. -/
def singularJetBorderedB : BorderedMat 2 ℚ := ⟨0, vec2 1 0, vec2 1 0, 3⟩
/-- `singularJetBorderedA` and `singularJetBorderedB` have identical `jacquetRallisJet`s. -/
theorem jacquetRallisJet_singularJet_eq :
    jacquetRallisJet singularJetBorderedA = jacquetRallisJet singularJetBorderedB := by
  apply jacquetRallisJet_eq_of_parts
  · dsimp [jacquetRallisJet, singularJetBorderedA, singularJetBorderedB]
    rw [charpoly_fin2_of_traces, charpoly_fin2_of_traces, pow_two (mat2 (0 : ℚ) 1 0 0),
      mat2_mul, trace_mat2, trace_mat2]
    simp
  · exact funext_fin2
      (by simp [jacquetRallisJet, tracePowerInv, Matrix.trace, Fin.sum_univ_two])
      (by simp [jacquetRallisJet, tracePowerInv, singularJetBorderedA, singularJetBorderedB,
        trace_mat2])
  · exact funext_fin2
      (by simp [jacquetRallisJet, krylovPairing, singularJetBorderedA, singularJetBorderedB,
        dotProduct, vec2])
      (by simp [jacquetRallisJet, krylovPairing, singularJetBorderedA, singularJetBorderedB,
        mat2_mulVec, dotProduct, vec2])
  · rfl
/-- Sharpness of cyclicity in `areGLConj_iff_jet_eq_of_cyclic`: `singularJetBorderedA` and
`singularJetBorderedB` are not $\mathrm{GL}_2(\mathbb{Q})$-conjugate. -/
theorem not_areGLConj_singularJet : ¬ AreGLConj singularJetBorderedA singularJetBorderedB := by
  rintro ⟨h, hh, hconj⟩
  have hsymm := conjBordered_inv_cancel hh singularJetBorderedA
  rw [hconj] at hsymm
  have hcore := congrArg BorderedMat.coreMat hsymm
  simp only [conjBordered, singularJetBorderedB, mul_zero, zero_mul] at hcore
  have h01 := congrFun (congrFun hcore 0) 1
  simp [singularJetBorderedA, mat2] at h01
/-- Counterexample (b): cyclic column vector ($\det C(A, u) = 3$) with zero row covector $v = 0$. -/
def cyclicColZeroRowBordered : BorderedMat 2 ℚ := ⟨mat2 1 2 3 4, vec2 1 0, 0, 1⟩
/-- `cyclicColZeroRowBordered` has invertible $C(A, u)$ yet $\Delta_{\mathrm{JR}} = 0$. -/
theorem det_krylovColMat_cyclicColZeroRow :
    (krylovColMat cyclicColZeroRowBordered.coreMat cyclicColZeroRowBordered.colVec).det = 3 ∧
    rallisDiscriminant cyclicColZeroRowBordered = 0 :=
  ⟨by simp [krylovColMat, cyclicColZeroRowBordered, Matrix.det_fin_two, mat2_mulVec, vec2],
   by simp [rallisDiscriminant, krylovRowMat, cyclicColZeroRowBordered, Matrix.det_fin_two,
        Matrix.vecMul, dotProduct]⟩
/-- Counterexample (c), positivity obstruction: on $(\mathbb{C}^n, I_n)$, every Krylov Gram
determinant has non-negative real part. -/
theorem re_det_krylovGramMat_one_nonneg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    0 ≤ (krylovGramMat (starRingEnd ℂ) 1 A u).det.re := by
  rw [det_krylovGramMat, Matrix.det_one, mul_one]
  simp only [invNorm, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  linarith [mul_self_nonneg (krylovColMat A u).det.re,
    mul_self_nonneg (krylovColMat A u).det.im]
/-- Necessity of the non-quasi-split pure inner form $V^-$: no $\widetilde{J}^+_1$-self-adjoint
element on $J^+ = I_2$ can realize the regular invariant jet of `borderedComplexIndef`. -/
theorem not_exists_posGram_realizing_indef_jet :
    ¬ ∃ g : BorderedMat 2 ℂ,
      IsGramSelfAdjoint (starRingEnd ℂ) complexInnerFormsRank2.posGram 1 g ∧
      jacquetRallisJet g = jacquetRallisJet borderedComplexIndef := by
  rintro ⟨g, hsa, hjet⟩
  have hone : complexInnerFormsRank2.posGram = 1 := mat2_one
  rw [hone] at hsa
  have hnonneg := re_det_krylovGramMat_one_nonneg g.coreMat g.colVec
  have h1 : hankelKrylovMat g = krylovGramMat (starRingEnd ℂ) 1 g.coreMat g.colVec := by
    simpa using smul_hankelKrylovMat_eq_krylovGramMat hsa
  rw [← h1, ← rallisDiscriminant_eq_det_hankel,
    (hankel_and_discriminant_eq_of_jet_eq hjet).2, gramDet_borderedComplexIndef.2.2] at hnonneg
  norm_num at hnonneg

end NumberTheory.Automorphic.RallisOrbitBiject
