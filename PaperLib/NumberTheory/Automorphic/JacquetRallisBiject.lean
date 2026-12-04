module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jacquet–Rallis Regular Semisimple Orbit Bijection and Transfer Factors
Algebraic and Hermitian invariant theory for the local Jacquet–Rallis comparison between the
symmetric variety of an involutive commutative ring extension and the pure-inner pair of bordered
Hermitian unitary groups, following Jacquet–Rallis (2011) and W. Zhang (2014, Section 2).
-/

@[expose] public section

namespace NumberTheory.Automorphic.JacquetRallisBiject
/-! ### 1. Involutive Quadratic Algebra, Symmetric Variety, and Bordered Embedding -/
/-- Entrywise star conjugation `σ(M) = (Mᴴ)ᵀ` on matrices over a star type. -/
def entryStar {m k E : Type*} [Star E] (M : Matrix m k E) : Matrix m k E :=
  M.conjTranspose.transpose
/-- Entrywise unfolding of `entryStar`. -/
@[scoped simp] theorem entryStar_apply {m k E : Type*} [Star E] (M : Matrix m k E) (i : m)
    (j : k) : entryStar M i j = star (M i j) := rfl
/-- Applying `entryStar` twice is the identity on matrices over an involutive star type. -/
@[scoped simp] theorem entryStar_entryStar {m k E : Type*} [InvolutiveStar E] (M : Matrix m k E) :
    entryStar (entryStar M) = M :=
  Matrix.ext fun i j => star_star (M i j)
/-- `entryStar` preserves the zero matrix. -/
@[scoped simp] theorem entryStar_zero {m k E : Type*} [AddMonoid E] [StarAddMonoid E] :
    entryStar (0 : Matrix m k E) = 0 := by
  ext i j
  simp [entryStar]
/-- `entryStar` preserves the identity matrix. -/
@[scoped simp] theorem entryStar_one {m E : Type*} [DecidableEq m] [Semiring E] [StarRing E] :
    entryStar (1 : Matrix m m E) = 1 := by
  rw [entryStar, Matrix.conjTranspose_one, Matrix.transpose_one]
/-- `entryStar` distributes over matrix addition. -/
theorem entryStar_add {m k E : Type*} [AddMonoid E] [StarAddMonoid E] (M N : Matrix m k E) :
    entryStar (M + N) = entryStar M + entryStar N :=
  Matrix.ext fun i j => star_add (M i j) (N i j)
/-- `entryStar` commutes with matrix negation. -/
theorem entryStar_neg {m k E : Type*} [AddGroup E] [StarAddMonoid E] (M : Matrix m k E) :
    entryStar (-M) = -entryStar M :=
  Matrix.ext fun i j => star_neg (M i j)
/-- `entryStar` is multiplicative on matrices over a commutative star ring. -/
theorem entryStar_mul {m l k E : Type*} [Fintype l] [CommRing E] [StarRing E]
    (M : Matrix m l E) (N : Matrix l k E) : entryStar (M * N) = entryStar M * entryStar N := by
  ext i j
  simp only [entryStar_apply, Matrix.mul_apply, star_sum, star_mul]
  exact Finset.sum_congr rfl fun r _ => mul_comm (star (N r j)) (star (M i r))
/-- Determinant of `entryStar M` equals `star M.det`. -/
theorem det_entryStar {m E : Type*} [Fintype m] [DecidableEq m] [CommRing E] [StarRing E]
    (M : Matrix m m E) : (entryStar M).det = star M.det := by
  rw [entryStar, Matrix.det_transpose, Matrix.det_conjTranspose]
/-- Action of `entryStar` lifted to invertible square matrix units. -/
def entryStarUnit {m E : Type*} [Fintype m] [DecidableEq m] [CommRing E] [StarRing E]
    (u : (Matrix m m E)ˣ) : (Matrix m m E)ˣ :=
  ⟨entryStar u.val, entryStar u.inv, by rw [← entryStar_mul, u.val_inv, entryStar_one],
    by rw [← entryStar_mul, u.inv_val, entryStar_one]⟩
/-- Underlying matrix and inverse of `entryStarUnit u`. -/
theorem entryStarUnit_spec {m E : Type*} [Fintype m] [DecidableEq m] [CommRing E] [StarRing E]
    (u : (Matrix m m E)ˣ) :
    (entryStarUnit u).val = entryStar u.val ∧ (entryStarUnit u).inv = entryStar u.inv :=
  ⟨rfl, rfl⟩
private theorem isUnit_of_mul_one {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm, h]⟩, rfl⟩
private theorem isUnit_star_of_isUnit {R : Type*} [CommRing R] [StarRing R]
    {a : R} (ha : IsUnit a) : IsUnit (star a) := by
  rcases ha with ⟨u, rfl⟩
  exact isUnit_of_mul_one (star u.val) (star u.inv) (by rw [← star_mul, u.inv_val, star_one])
private theorem left_inv_of_right_inv {m E : Type*} [Fintype m] [DecidableEq m] [CommRing E]
    {M N : Matrix m m E} (h : M * N = 1) : N * M = 1 := by
  have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  let u : (Matrix m m E)ˣ := Matrix.nonsingInvUnit M (isUnit_of_mul_one M.det N.det hdet)
  have hN : N = u.inv := by
    rw [← one_mul N, ← u.inv_val, mul_assoc, show u.val = M from rfl, h, mul_one]
  rw [hN, ← show u.val = M from rfl, u.inv_val]
/-- Predicate for the Jacquet–Rallis symmetric variety `S = {γ | γ * σ(γ) = 1}`. -/
def IsSymmetricElem {m E : Type*} [Fintype m] [DecidableEq m] [Semiring E] [Star E]
    (M : Matrix m m E) : Prop :=
  M * entryStar M = 1
/-- The identity matrix lies in the symmetric variety. -/
theorem isSymmetricElem_one {m E : Type*} [Fintype m] [DecidableEq m] [CommRing E] [StarRing E] :
    IsSymmetricElem (1 : Matrix m m E) := by
  rw [IsSymmetricElem, entryStar_one, mul_one]
/-- Any symmetric-variety matrix satisfies `σ(M) * M = 1` and `IsUnit M.det`. -/
theorem IsSymmetricElem.entryStar_mul_and_isUnit_det {m E : Type*} [Fintype m] [DecidableEq m]
    [CommRing E] [StarRing E] {M : Matrix m m E} (hM : IsSymmetricElem M) :
    entryStar M * M = 1 ∧ IsUnit M.det := by
  have hdet : M.det * star M.det = 1 := by
    rw [← det_entryStar, ← Matrix.det_mul, hM, Matrix.det_one]
  exact ⟨left_inv_of_right_inv hM, isUnit_of_mul_one M.det (star M.det) hdet⟩
/-- Invertible matrix unit attached to an element of the symmetric variety. -/
def symmetricUnit {m E : Type*} [Fintype m] [DecidableEq m] [CommRing E] [StarRing E]
    (M : Matrix m m E) (hM : IsSymmetricElem M) : (Matrix m m E)ˣ :=
  ⟨M, entryStar M, hM, hM.entryStar_mul_and_isUnit_det.1⟩
/-- Underlying value and inverse of `symmetricUnit M hM`. -/
theorem symmetricUnit_spec {m E : Type*} [Fintype m] [DecidableEq m] [CommRing E] [StarRing E]
    (M : Matrix m m E) (hM : IsSymmetricElem M) :
    (symmetricUnit M hM).val = M ∧ (symmetricUnit M hM).inv = entryStar M :=
  ⟨rfl, rfl⟩
/-- Quotient projection `u ↦ u * σ(u)⁻¹` from invertible matrices to the symmetric variety. -/
def cayleySymProj {m E : Type*} [Fintype m] [DecidableEq m] [CommRing E] [StarRing E]
    (u : (Matrix m m E)ˣ) : Matrix m m E :=
  u.val * (entryStarUnit u).inv
/-- Every image `cayleySymProj u` lies in the Jacquet–Rallis symmetric variety. -/
theorem isSymmetricElem_cayleySymProj {m E : Type*} [Fintype m] [DecidableEq m]
    [CommRing E] [StarRing E] (u : (Matrix m m E)ˣ) : IsSymmetricElem (cayleySymProj u) := by
  unfold IsSymmetricElem cayleySymProj
  rw [entryStar_mul, (entryStarUnit_spec u).2, entryStar_entryStar]
  calc u.val * entryStar u.inv * (entryStar u.val * u.inv)
        = u.val * (entryStar u.inv * entryStar u.val) * u.inv := by simp only [mul_assoc]
    _ = u.val * entryStar (u.inv * u.val) * u.inv := by rw [← entryStar_mul]
    _ = 1 := by rw [u.inv_val, entryStar_one, mul_one, u.val_inv]
/-- Predicate for matrices fixed entrywise by the star involution (`σ(M) = M`). -/
def IsBaseFixed {m k E : Type*} [Star E] (M : Matrix m k E) : Prop := entryStar M = M
/-- The identity matrix and trace-symmetrized matrices `M + σ(M)` satisfy `IsBaseFixed`. -/
theorem isBaseFixed_one_and_sym {m E : Type*} [DecidableEq m] [Semiring E] [StarRing E]
    (M : Matrix m m E) : IsBaseFixed (1 : Matrix m m E) ∧ IsBaseFixed (M + entryStar M) := by
  refine ⟨entryStar_one, ?_⟩
  rw [IsBaseFixed, entryStar_add, entryStar_entryStar, add_comm]
/-- Product of base-fixed matrices and inverse of a base-fixed unit remain base-fixed. -/
theorem IsBaseFixed.mul_and_inv {m E : Type*} [Fintype m] [DecidableEq m]
    [CommRing E] [StarRing E] {u w : (Matrix m m E)ˣ}
    (hu : IsBaseFixed u.val) (hw : IsBaseFixed w.val) :
    IsBaseFixed (u.val * w.val) ∧ IsBaseFixed u.inv := by
  refine ⟨by rw [IsBaseFixed, entryStar_mul, hu, hw], ?_⟩
  have hprod : u.val * entryStar u.inv = 1 := by
    rw [← hu, ← entryStar_mul, u.val_inv, entryStar_one]
  rw [IsBaseFixed, ← one_mul (entryStar u.inv), ← u.inv_val, mul_assoc, hprod, mul_one]
/-- Bordered `(n + 1) × (n + 1)` matrix built from `c`, `r`, `v`, and `A` via `Fin.cases`. -/
def borderMat {n : ℕ} {E : Type*} (c : E) (r v : Fin n → E)
    (A : Matrix (Fin n) (Fin n) E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases c (fun j' => r j') j) (fun i' => Fin.cases (v i') (fun j' => A i' j') j) i
/-- `(0, 0)` entry of `borderMat`. -/
@[scoped simp] theorem borderMat_zero_zero {n : ℕ} {E : Type*} (c : E) (r v : Fin n → E)
    (A : Matrix (Fin n) (Fin n) E) : borderMat c r v A 0 0 = c := rfl
/-- `(0, j.succ)` entry of `borderMat`. -/
@[scoped simp] theorem borderMat_zero_succ {n : ℕ} {E : Type*} (c : E) (r v : Fin n → E)
    (A : Matrix (Fin n) (Fin n) E) (j : Fin n) : borderMat c r v A 0 j.succ = r j := rfl
/-- `(i.succ, 0)` entry of `borderMat`. -/
@[scoped simp] theorem borderMat_succ_zero {n : ℕ} {E : Type*} (c : E) (r v : Fin n → E)
    (A : Matrix (Fin n) (Fin n) E) (i : Fin n) : borderMat c r v A i.succ 0 = v i := rfl
/-- `(i.succ, j.succ)` entry of `borderMat`. -/
@[scoped simp] theorem borderMat_succ_succ {n : ℕ} {E : Type*} (c : E) (r v : Fin n → E)
    (A : Matrix (Fin n) (Fin n) E) (i j : Fin n) : borderMat c r v A i.succ j.succ = A i j := rfl
/-- Top-left `(0, 0)` scalar entry of a bordered `(n + 1) × (n + 1)` matrix. -/
def headScalar {n : ℕ} {E : Type*} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : E := M 0 0
/-- Top border row vector `(M 0 j.succ)_j` of a bordered `(n + 1) × (n + 1)` matrix. -/
def rowVec {n : ℕ} {E : Type*} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : Fin n → E :=
  fun j => M 0 j.succ
/-- Left border column vector `(M i.succ 0)_i` of a bordered `(n + 1) × (n + 1)` matrix. -/
def colVec {n : ℕ} {E : Type*} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : Fin n → E :=
  fun i => M i.succ 0
/-- Bottom-right `n × n` core block `(M i.succ j.succ)_{i, j}` of a bordered matrix. -/
def coreBlock {n : ℕ} {E : Type*}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => M i.succ j.succ
/-- `headScalar` extracts `c` from `borderMat c r v A`. -/
@[scoped simp] theorem headScalar_borderMat {n : ℕ} {E : Type*} (c : E) (r v : Fin n → E)
    (A : Matrix (Fin n) (Fin n) E) : headScalar (borderMat c r v A) = c := rfl
/-- `rowVec` extracts `r` from `borderMat c r v A`. -/
@[scoped simp] theorem rowVec_borderMat {n : ℕ} {E : Type*} (c : E) (r v : Fin n → E)
    (A : Matrix (Fin n) (Fin n) E) : rowVec (borderMat c r v A) = r := rfl
/-- `colVec` extracts `v` from `borderMat c r v A`. -/
@[scoped simp] theorem colVec_borderMat {n : ℕ} {E : Type*} (c : E) (r v : Fin n → E)
    (A : Matrix (Fin n) (Fin n) E) : colVec (borderMat c r v A) = v := rfl
/-- `coreBlock` extracts `A` from `borderMat c r v A`. -/
@[scoped simp] theorem coreBlock_borderMat {n : ℕ} {E : Type*} (c : E) (r v : Fin n → E)
    (A : Matrix (Fin n) (Fin n) E) : coreBlock (borderMat c r v A) = A := rfl
/-- Reassembling the four bordered components of `M` recovers `M`. -/
theorem borderMat_eta {n : ℕ} {E : Type*} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    borderMat (headScalar M) (rowVec M) (colVec M) (coreBlock M) = M :=
  Matrix.ext fun i j =>
    Fin.cases (Fin.cases rfl (fun _ => rfl) j) (fun _ => Fin.cases rfl (fun _ => rfl) j) i
/-- Two `(n + 1) × (n + 1)` matrices agree iff their four bordered components agree. -/
theorem borderMat_eq_iff {n : ℕ} {E : Type*} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) E} :
    M = N ↔ headScalar M = headScalar N ∧ rowVec M = rowVec N ∧
      colVec M = colVec N ∧ coreBlock M = coreBlock N := by
  refine ⟨?_, fun ⟨hc, hr, hv, hA⟩ => by rw [← borderMat_eta M, ← borderMat_eta N, hc, hr, hv, hA]⟩
  rintro rfl
  exact ⟨rfl, rfl, rfl, rfl⟩
/-- Representation of the `(n + 1) × (n + 1)` identity matrix as `borderMat 1 0 0 1`. -/
theorem borderMat_one {n : ℕ} {E : Type*} [Zero E] [One E] :
    borderMat (1 : E) (0 : Fin n → E) (0 : Fin n → E) (1 : Matrix (Fin n) (Fin n) E) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases (by simp) (fun j' => ?_) j
    simp [Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
  · refine Fin.cases (by simp [Matrix.one_apply_ne (Fin.succ_ne_zero i')]) (fun j' => ?_) j
    by_cases h : i' = j'
    · subst h
      simp
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun hs => h (Fin.succ_inj.mp hs))]
/-- Block multiplication law for bordered `(n + 1) × (n + 1)` matrices. -/
theorem borderMat_mul {n : ℕ} {E : Type*} [Semiring E]
    (c₁ : E) (r₁ v₁ : Fin n → E) (A₁ : Matrix (Fin n) (Fin n) E)
    (c₂ : E) (r₂ v₂ : Fin n → E) (A₂ : Matrix (Fin n) (Fin n) E) :
    borderMat c₁ r₁ v₁ A₁ * borderMat c₂ r₂ v₂ A₂ = borderMat (c₁ * c₂ + dotProduct r₁ v₂)
        (fun j => c₁ * r₂ j + Matrix.vecMul r₁ A₂ j)
        (fun i => v₁ i * c₂ + Matrix.mulVec A₁ v₂ i)
        (Matrix.of fun i j => v₁ i * r₂ j + (A₁ * A₂) i j) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec, dotProduct]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
/-- Action of `entryStar` on `borderMat c r v A`. -/
theorem entryStar_borderMat {n : ℕ} {E : Type*} [Star E]
    (c : E) (r v : Fin n → E) (A : Matrix (Fin n) (Fin n) E) : entryStar (borderMat c r v A) =
      borderMat (star c) (fun j => star (r j)) (fun i => star (v i)) (entryStar A) :=
  Matrix.ext fun i j =>
    Fin.cases (Fin.cases rfl (fun _ => rfl) j) (fun _ => Fin.cases rfl (fun _ => rfl) j) i
/-- Conjugate transpose of `borderMat c r v A` swaps `r` and `v` under `star`. -/
theorem conjTranspose_borderMat {n : ℕ} {E : Type*} [Star E]
    (c : E) (r v : Fin n → E) (A : Matrix (Fin n) (Fin n) E) : (borderMat c r v A).conjTranspose =
      borderMat (star c) (fun j => star (v j)) (fun i => star (r i)) A.conjTranspose :=
  Matrix.ext fun i j =>
    Fin.cases (Fin.cases rfl (fun _ => rfl) j) (fun _ => Fin.cases rfl (fun _ => rfl) j) i
/-- Bordered block-diagonal matrix `diag(ε, J₀)` extending an `n × n` matrix `J₀`. -/
def hermitianGram {n : ℕ} {E : Type*} [Zero E]
    (ε : E) (J₀ : Matrix (Fin n) (Fin n) E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  borderMat ε 0 0 J₀
/-- Conjugate transpose of `hermitianGram ε J₀`. -/
theorem conjTranspose_hermitianGram {n : ℕ} {E : Type*} [AddMonoid E] [StarAddMonoid E]
    (ε : E) (J₀ : Matrix (Fin n) (Fin n) E) :
    (hermitianGram ε J₀).conjTranspose = hermitianGram (star ε) J₀.conjTranspose := by
  simp [hermitianGram, conjTranspose_borderMat, Pi.zero_def]
/-- Product law `hermitianGram ε J₀ * hermitianGram δ J₁ = hermitianGram (ε * δ) (J₀ * J₁)`. -/
theorem hermitianGram_mul {n : ℕ} {E : Type*} [Semiring E]
    (ε δ : E) (J₀ J₁ : Matrix (Fin n) (Fin n) E) :
    hermitianGram ε J₀ * hermitianGram δ J₁ = hermitianGram (ε * δ) (J₀ * J₁) := by
  unfold hermitianGram
  rw [borderMat_mul]
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases (by simp [dotProduct]) (fun _ => by simp [Matrix.vecMul, dotProduct]) j
  · refine Fin.cases (by simp [Matrix.mulVec, dotProduct]) (fun _ => by simp) j
/-- Determinant of `hermitianGram ε J₀` equals `ε * J₀.det`. -/
@[scoped simp] theorem det_hermitianGram {n : ℕ} {E : Type*} [CommRing E]
    (ε : E) (J₀ : Matrix (Fin n) (Fin n) E) : (hermitianGram ε J₀).det = ε * J₀.det := by
  unfold hermitianGram
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin n, (-1 : E) ^ (j.succ : ℕ) * borderMat ε 0 0 J₀ 0 j.succ *
      ((borderMat ε 0 0 J₀).submatrix Fin.succ j.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp
  have hsub : (borderMat ε 0 0 J₀).submatrix Fin.succ (Fin.succAbove 0) = J₀ :=
    Matrix.ext fun _ _ => by simp [Matrix.submatrix_apply]
  rw [hrest, add_zero, hsub]
  simp
/-- Codimension-one block-diagonal matrix embedding `B ↦ diag(1, B)`. -/
def embedGLMat {n : ℕ} {E : Type*} [Zero E] [One E]
    (B : Matrix (Fin n) (Fin n) E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  hermitianGram 1 B
/-- `embedGLMat` preserves `1`, multiplication, determinants, and `entryStar`. -/
theorem embedGLMat_algebra {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (B₁ B₂ : Matrix (Fin n) (Fin n) E) : embedGLMat (1 : Matrix (Fin n) (Fin n) E) = 1 ∧
      embedGLMat B₁ * embedGLMat B₂ = embedGLMat (B₁ * B₂) ∧ (embedGLMat B₁).det = B₁.det ∧
        entryStar (embedGLMat B₁) = embedGLMat (entryStar B₁) := by
  refine ⟨borderMat_one, ?_, ?_, ?_⟩
  · rw [embedGLMat, embedGLMat, hermitianGram_mul, one_mul, embedGLMat]
  · rw [embedGLMat, det_hermitianGram, one_mul]
  · simp [embedGLMat, hermitianGram, entryStar_borderMat, Pi.zero_def]
/-- Homomorphic unit embedding `GL_n(E) → GL_{n+1}(E)` fixing the `0`-th basis vector. -/
def embedGLUnit {n : ℕ} {E : Type*} [Semiring E]
    (u : (Matrix (Fin n) (Fin n) E)ˣ) : (Matrix (Fin (n + 1)) (Fin (n + 1)) E)ˣ :=
  ⟨embedGLMat u.val, embedGLMat u.inv, by
    rw [embedGLMat, embedGLMat, hermitianGram_mul, one_mul, u.val_inv, hermitianGram,
      borderMat_one], by
    rw [embedGLMat, embedGLMat, hermitianGram_mul, one_mul, u.inv_val, hermitianGram,
      borderMat_one]⟩
/-- `embedGLUnit` maps `1` to `1` and respects unit multiplication. -/
theorem embedGLUnit_one_and_mul {n : ℕ} {E : Type*} [Semiring E]
    (u w : (Matrix (Fin n) (Fin n) E)ˣ) : embedGLUnit (1 : (Matrix (Fin n) (Fin n) E)ˣ) = 1 ∧
      embedGLUnit (u * w) = embedGLUnit u * embedGLUnit w := by
  refine ⟨Units.ext borderMat_one, Units.ext ?_⟩
  change embedGLMat (u.val * w.val) = embedGLMat u.val * embedGLMat w.val
  rw [embedGLMat, embedGLMat, embedGLMat, hermitianGram_mul, one_mul]
/-- Adjoint matrix conjugation `g ↦ g * M * g⁻¹` by a matrix unit. -/
def adjointConj {m E : Type*} [Fintype m] [DecidableEq m] [Semiring E]
    (g : (Matrix m m E)ˣ) (M : Matrix m m E) : Matrix m m E :=
  g.val * M * g.inv
/-- Conjugation by `1` acts as the identity. -/
@[scoped simp] theorem adjointConj_one {m E : Type*} [Fintype m] [DecidableEq m] [Semiring E]
    (M : Matrix m m E) : adjointConj (1 : (Matrix m m E)ˣ) M = M := by
  change (1 : Matrix m m E) * M * (1 : Matrix m m E) = M
  rw [one_mul, mul_one]
/-- Group action law `adjointConj (g * h) M = adjointConj g (adjointConj h M)`. -/
theorem adjointConj_mul {m E : Type*} [Fintype m] [DecidableEq m] [Semiring E]
    (g h : (Matrix m m E)ˣ) (M : Matrix m m E) :
    adjointConj (g * h) M = adjointConj g (adjointConj h M) := by
  have hinv : (g * h).inv = h.inv * g.inv := congr_arg Units.val (mul_inv_rev g h)
  unfold adjointConj
  rw [Units.val_mul, hinv]
  simp only [mul_assoc]
/-- `adjointConj g` commutes with matrix powers `M ^ k`. -/
theorem adjointConj_pow {m E : Type*} [Fintype m] [DecidableEq m] [Semiring E]
    (g : (Matrix m m E)ˣ) (M : Matrix m m E) (k : ℕ) :
    adjointConj g M ^ k = adjointConj g (M ^ k) := by
  induction k with
  | zero =>
    unfold adjointConj
    rw [pow_zero, pow_zero, mul_one, g.val_inv]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    unfold adjointConj
    calc g.val * M ^ k * g.inv * (g.val * M * g.inv)
          = g.val * M ^ k * (g.inv * g.val) * M * g.inv := by simp only [mul_assoc]
      _ = g.val * M ^ k * M * g.inv := by rw [g.inv_val, mul_one]
      _ = g.val * (M ^ k * M) * g.inv := by simp only [mul_assoc]
/-- Compatibility of `entryStar` with `adjointConj`. -/
theorem entryStar_adjointConj {m E : Type*} [Fintype m] [DecidableEq m]
    [CommRing E] [StarRing E] (g : (Matrix m m E)ˣ) (M : Matrix m m E) :
    entryStar (adjointConj g M) = adjointConj (entryStarUnit g) (entryStar M) := by
  unfold adjointConj
  rw [entryStar_mul, entryStar_mul, (entryStarUnit_spec g).1, (entryStarUnit_spec g).2]
/-- Master decomposition of `adjointConj (embedGLUnit u) M` into transformed bordered blocks. -/
theorem adjointConj_embedGLUnit_eq {n : ℕ} {E : Type*} [Semiring E]
    (u : (Matrix (Fin n) (Fin n) E)ˣ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    adjointConj (embedGLUnit u) M = borderMat (headScalar M) (Matrix.vecMul (rowVec M) u.inv)
        (Matrix.mulVec u.val (colVec M)) (adjointConj u (coreBlock M)) := by
  conv_lhs => rw [← borderMat_eta M]
  unfold adjointConj embedGLUnit embedGLMat hermitianGram
  dsimp only
  rw [borderMat_mul, borderMat_mul]
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases (by simp [dotProduct]) (fun _ => by simp [Matrix.vecMul, dotProduct]) j
  · refine Fin.cases (by simp [Matrix.mulVec, dotProduct]) (fun _ => by simp [Matrix.mul_apply]) j
/-- Conjugation by `embedGLUnit u` for a base-fixed unit `u` preserves `IsSymmetricElem`. -/
theorem IsSymmetricElem.adjointConj_embedGLUnit {n : ℕ} {E : Type*}
    [CommRing E] [StarRing E] {u : (Matrix (Fin n) (Fin n) E)ˣ} (hu : IsBaseFixed u.val)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) E} (hM : IsSymmetricElem M) :
    IsSymmetricElem (adjointConj (embedGLUnit u) M) := by
  unfold IsSymmetricElem
  let g := embedGLUnit u
  have hg : entryStarUnit g = g := by
    apply Units.ext
    change entryStar (embedGLMat u.val) = embedGLMat u.val
    rw [(embedGLMat_algebra u.val u.val).2.2.2, hu]
  rw [entryStar_adjointConj, hg]
  unfold adjointConj
  calc g.val * M * g.inv * (g.val * entryStar M * g.inv)
        = g.val * M * (g.inv * g.val) * entryStar M * g.inv := by simp only [mul_assoc]
    _ = g.val * M * entryStar M * g.inv := by rw [g.inv_val, mul_one]
    _ = 1 := by rw [mul_assoc g.val M, hM, mul_one, g.val_inv]
/-! ### 2. Pure-Inner Hermitian Extensions and Unitary Conjugation -/
/-- Pure-inner sign scalar `+1` (`b = true`) versus `-1` (`b = false`). -/
def sectorSign {E : Type*} [One E] [Neg E] (b : Bool) : E := if b then 1 else -1
/-- `sectorSign true` evaluates to `1`. -/
@[scoped simp] theorem sectorSign_true {E : Type*} [One E] [Neg E] :
    (sectorSign true : E) = 1 := rfl
/-- `sectorSign false` evaluates to `-1`. -/
@[scoped simp] theorem sectorSign_false {E : Type*} [One E] [Neg E] :
    (sectorSign false : E) = -1 := rfl
/-- `sectorSign b` is self-star, involutive (`s * s = 1`), and a unit in any commutative ring. -/
theorem sectorSign_properties {E : Type*} [CommRing E] [StarRing E] (b : Bool) :
    star (sectorSign b : E) = sectorSign b ∧
      (sectorSign b : E) * sectorSign b = 1 ∧ IsUnit (sectorSign b : E) := by
  cases b
  · exact ⟨by simp, by simp, isUnit_of_mul_one _ (-1) (by simp)⟩
  · exact ⟨by simp, by simp, isUnit_of_mul_one _ 1 (by simp)⟩
/-- Pure-inner bordered Hermitian Gram matrix `diag(±1, J₀)` indexed by `b : Bool`. -/
def sectorHermGram {n : ℕ} {E : Type*} [Zero E] [One E] [Neg E]
    (b : Bool) (J₀ : Matrix (Fin n) (Fin n) E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  hermitianGram (sectorSign b) J₀
/-- When `J₀` is Hermitian and involutive, `sectorHermGram b J₀` is Hermitian and involutive. -/
theorem sectorHermGram_hermitian_and_involutive {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (b : Bool) {J₀ : Matrix (Fin n) (Fin n) E} (hJh : J₀.conjTranspose = J₀) (hJi : J₀ * J₀ = 1) :
    (sectorHermGram b J₀).conjTranspose = sectorHermGram b J₀ ∧
      sectorHermGram b J₀ * sectorHermGram b J₀ = 1 := by
  unfold sectorHermGram
  rw [conjTranspose_hermitianGram, (sectorSign_properties b).1, hJh,
    hermitianGram_mul, (sectorSign_properties b).2.1, hJi]
  exact ⟨rfl, borderMat_one⟩
/-- Unitary group membership predicate `gᴴ * J * g = J` with respect to Gram matrix `J`. -/
def IsHermUnitary {m E : Type*} [Fintype m] [Semiring E] [Star E] (J g : Matrix m m E) : Prop :=
  g.conjTranspose * J * g = J
/-- Identity and negative identity matrices are `J`-unitary. -/
theorem isHermUnitary_one_and_neg_one {m E : Type*} [Fintype m] [DecidableEq m]
    [Ring E] [StarRing E] (J : Matrix m m E) : IsHermUnitary J 1 ∧ IsHermUnitary J (-1) := by
  refine ⟨?_, ?_⟩
  · unfold IsHermUnitary
    rw [Matrix.conjTranspose_one, one_mul, mul_one]
  · unfold IsHermUnitary
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_one, neg_mul, one_mul, mul_neg,
      mul_one, neg_neg]
/-- Product of `J`-unitary matrices and inverse of a `J`-unitary unit are `J`-unitary. -/
theorem IsHermUnitary.mul_and_inv_unit {m E : Type*} [Fintype m] [DecidableEq m]
    [Ring E] [StarRing E] {J : Matrix m m E} {u w : (Matrix m m E)ˣ}
    (hu : IsHermUnitary J u.val) (hw : IsHermUnitary J w.val) :
    IsHermUnitary J (u.val * w.val) ∧ IsHermUnitary J u.inv := by
  refine ⟨?_, ?_⟩
  · unfold IsHermUnitary
    rw [Matrix.conjTranspose_mul]
    calc _ = w.val.conjTranspose * (u.val.conjTranspose * J * u.val) * w.val := by
            simp only [mul_assoc]
      _ = J := by rw [hu, hw]
  · unfold IsHermUnitary
    have hleft : u.inv.conjTranspose * u.val.conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, u.val_inv, Matrix.conjTranspose_one]
    calc u.inv.conjTranspose * J * u.inv
          = u.inv.conjTranspose * (u.val.conjTranspose * J * u.val) * u.inv := by rw [hu]
      _ = (u.inv.conjTranspose * u.val.conjTranspose) * J * (u.val * u.inv) := by
            simp only [mul_assoc]
      _ = J := by rw [hleft, u.val_inv, one_mul, mul_one]
/-- Norm-one determinant equation and invertibility when `IsUnit J.det`. -/
theorem IsHermUnitary.star_det_mul_and_isUnit {m E : Type*} [Fintype m] [DecidableEq m]
    [CommRing E] [StarRing E] {J g : Matrix m m E} (hJ : IsUnit J.det)
    (hg : IsHermUnitary J g) : star g.det * g.det = 1 ∧ IsUnit g.det := by
  have hdet : J.det * (star g.det * g.det) = J.det * 1 := by
    calc J.det * (star g.det * g.det) = star g.det * J.det * g.det := by ring
      _ = (g.conjTranspose * J * g).det := by
            rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
      _ = J.det * 1 := by rw [hg, mul_one]
  have hnorm := hJ.mul_left_cancel hdet
  exact ⟨hnorm, isUnit_of_mul_one g.det (star g.det) ((mul_comm g.det (star g.det)).trans hnorm)⟩
/-- `embedGLMat` embeds `U(J₀)` into `U(hermitianGram ε J₀)` for every border scalar `ε`. -/
theorem IsHermUnitary.embedGLMat_unitary {n : ℕ} {E : Type*} [Ring E] [StarRing E]
    (ε : E) {J₀ B : Matrix (Fin n) (Fin n) E} (hB : IsHermUnitary J₀ B) :
    IsHermUnitary (hermitianGram ε J₀) (embedGLMat B) := by
  unfold IsHermUnitary embedGLMat
  rw [conjTranspose_hermitianGram, star_one, hermitianGram_mul, hermitianGram_mul,
    one_mul, mul_one, hB]
private theorem isHermUnitary_adjointConj {m E : Type*} [Fintype m] [DecidableEq m]
    [Ring E] [StarRing E] {J : Matrix m m E} {w : (Matrix m m E)ˣ}
    (hw : IsHermUnitary J w.val) (hw_inv : IsHermUnitary J w.inv) {g : Matrix m m E}
    (hg : IsHermUnitary J g) : IsHermUnitary J (adjointConj w g) := by
  unfold IsHermUnitary adjointConj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc w.inv.conjTranspose * (g.conjTranspose * w.val.conjTranspose) * J * (w.val * g * w.inv)
        = w.inv.conjTranspose * (g.conjTranspose * (w.val.conjTranspose * J * w.val) * g) *
            w.inv := by simp only [mul_assoc]
    _ = J := by rw [hw, hg, hw_inv]
/-- Conjugation by `u ∈ U(J₀)` preserves `U(hermitianGram ε J₀)` and each pure-inner sector. -/
theorem IsHermUnitary.adjointConj_embedGLUnit {n : ℕ} {E : Type*} [Ring E] [StarRing E]
    (ε : E) (b : Bool) {J₀ : Matrix (Fin n) (Fin n) E} {u : (Matrix (Fin n) (Fin n) E)ˣ}
    (hu : IsHermUnitary J₀ u.val) {g₁ g₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) E}
    (hg₁ : IsHermUnitary (hermitianGram ε J₀) g₁) (hg₂ : IsHermUnitary (sectorHermGram b J₀) g₂) :
    IsHermUnitary (hermitianGram ε J₀) (adjointConj (embedGLUnit u) g₁) ∧
      IsHermUnitary (sectorHermGram b J₀) (adjointConj (embedGLUnit u) g₂) := by
  have hinv : IsHermUnitary J₀ u.inv := (hu.mul_and_inv_unit hu).2
  have hw1 : IsHermUnitary (hermitianGram ε J₀) (embedGLUnit u).val := hu.embedGLMat_unitary ε
  have hwi1 : IsHermUnitary (hermitianGram ε J₀) (embedGLUnit u).inv := hinv.embedGLMat_unitary ε
  have hw2 : IsHermUnitary (sectorHermGram b J₀) (embedGLUnit u).val :=
    hu.embedGLMat_unitary (sectorSign b)
  have hwi2 : IsHermUnitary (sectorHermGram b J₀) (embedGLUnit u).inv :=
    hinv.embedGLMat_unitary (sectorSign b)
  exact ⟨isHermUnitary_adjointConj hw1 hwi1 hg₁, isHermUnitary_adjointConj hw2 hwi2 hg₂⟩
/-- Four bordered block equations of `gᴴ * hermitianGram ε J₀ * g = hermitianGram ε J₀`. -/
theorem IsHermUnitary.bordered_blocks {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {ε : E} {J₀ : Matrix (Fin n) (Fin n) E} {g : Matrix (Fin (n + 1)) (Fin (n + 1)) E}
    (hg : IsHermUnitary (hermitianGram ε J₀) g) : (star (headScalar g) * ε * headScalar g +
        dotProduct (fun i => star (colVec g i)) (Matrix.mulVec J₀ (colVec g)) = ε) ∧
      (∀ j : Fin n, Matrix.vecMul (Matrix.vecMul (fun i => star (colVec g i)) J₀) (coreBlock g) j =
          -(star (headScalar g) * ε * rowVec g j)) ∧
      (∀ i : Fin n, Matrix.mulVec ((coreBlock g).conjTranspose * J₀) (colVec g) i =
          -(star (rowVec g i) * ε * headScalar g)) ∧
      (∀ i j : Fin n, ((coreBlock g).conjTranspose * J₀ * coreBlock g) i j =
          J₀ i j - star (rowVec g i) * ε * rowVec g j) := by
  refine ⟨?_, fun j => ?_, fun i => ?_, fun i j => ?_⟩
  · have h00 := congr_fun (congr_fun hg 0) 0
    unfold hermitianGram at h00
    rw [← borderMat_eta g, conjTranspose_borderMat, borderMat_mul, borderMat_mul] at h00
    have hexp : star (headScalar g) * ε * headScalar g +
        dotProduct (Matrix.vecMul (fun i => star (colVec g i)) J₀) (colVec g) = ε := by
      simpa [Matrix.vecMul, dotProduct] using h00
    rwa [← Matrix.dotProduct_mulVec] at hexp
  · have h0j := congr_fun (congr_fun hg 0) j.succ
    unfold hermitianGram at h0j
    rw [← borderMat_eta g, conjTranspose_borderMat, borderMat_mul, borderMat_mul] at h0j
    have hexp : star (headScalar g) * ε * rowVec g j +
        Matrix.vecMul (Matrix.vecMul (fun i => star (colVec g i)) J₀) (coreBlock g) j = 0 := by
      simpa [Matrix.vecMul, dotProduct, mul_assoc] using h0j
    linear_combination hexp
  · have hi0 := congr_fun (congr_fun hg i.succ) 0
    unfold hermitianGram at hi0
    rw [← borderMat_eta g, conjTranspose_borderMat, borderMat_mul, borderMat_mul] at hi0
    simp only [borderMat_succ_zero, Pi.zero_apply, mul_zero, zero_add, add_zero,
      Matrix.mulVec_zero] at hi0
    have hexp : star (rowVec g i) * ε * headScalar g +
        Matrix.mulVec ((coreBlock g).conjTranspose * J₀) (colVec g) i = 0 := hi0
    linear_combination hexp
  · have hij := congr_fun (congr_fun hg i.succ) j.succ
    unfold hermitianGram at hij
    rw [← borderMat_eta g, conjTranspose_borderMat, borderMat_mul, borderMat_mul] at hij
    simp only [borderMat_succ_succ, Matrix.of_apply, Pi.zero_apply, mul_zero, zero_add,
      add_zero, Matrix.mulVec_zero] at hij
    have hexp : star (rowVec g i) * ε * rowVec g j +
        ((coreBlock g).conjTranspose * J₀ * coreBlock g) i j = J₀ i j := hij
    linear_combination hexp
/-! ### 3. Jacquet–Rallis Polynomial and Cyclic Krylov Invariants -/
/-- Characteristic polynomial of the `n × n` core block `coreBlock M`. -/
noncomputable def coreCharpoly {n : ℕ} {E : Type*} [CommRing E]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : Polynomial E :=
  (coreBlock M).charpoly
/-- `k`-th power trace `tr((coreBlock M) ^ k)` of a bordered matrix. -/
def corePowerTrace {n : ℕ} {E : Type*} [Semiring E] (k : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : E :=
  Matrix.trace (coreBlock M ^ k)
/-- Linear power pairing `rᵀ (A ^ k) v` of a bordered matrix `M = borderMat c r v A`. -/
def rowColPairing {n : ℕ} {E : Type*} [Semiring E] (k : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : E :=
  dotProduct (rowVec M) (Matrix.mulVec (coreBlock M ^ k) (colVec M))
/-- Cyclic Krylov column matrix `[v | A v | ... | A^{n-1} v]` whose `j`-th column is `A ^ j * v`. -/
def krylovCols {n : ℕ} {E : Type*} [Semiring E]
    (v : Fin n → E) (A : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => Matrix.mulVec (A ^ (j : ℕ)) v i
/-- Cyclic Krylov row matrix whose `i`-th row is `rᵀ * A ^ i`. -/
def krylovRows {n : ℕ} {E : Type*} [Semiring E]
    (r : Fin n → E) (A : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => Matrix.vecMul r (A ^ (i : ℕ)) j
/-- Jacquet–Rallis Krylov transfer determinant `Δ(M) = det(krylovCols (colVec M) (coreBlock M))`. -/
def transferDet {n : ℕ} {E : Type*} [CommRing E] (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : E :=
  (krylovCols (colVec M) (coreBlock M)).det
/-- Hankel pairing product matrix `krylovRows r A * krylovCols v A`. -/
def krylovPairMat {n : ℕ} {E : Type*} [Semiring E]
    (r v : Fin n → E) (A : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  krylovRows r A * krylovCols v A
/-- Shifted Hankel pairing matrix `(rᵀ A^{i + j + 1} v)_{i, j}` of a bordered matrix `M`. -/
def krylovShiftedPairMat {n : ℕ} {E : Type*} [Semiring E]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => rowColPairing ((i : ℕ) + (j : ℕ) + 1) M
/-- Entry formula for `krylovCols v A`. -/
@[scoped simp] theorem krylovCols_apply {n : ℕ} {E : Type*} [Semiring E]
    (v : Fin n → E) (A : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    krylovCols v A i j = Matrix.mulVec (A ^ (j : ℕ)) v i := rfl
/-- Entry formula for `krylovRows r A`. -/
@[scoped simp] theorem krylovRows_apply {n : ℕ} {E : Type*} [Semiring E]
    (r : Fin n → E) (A : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    krylovRows r A i j = Matrix.vecMul r (A ^ (i : ℕ)) j := rfl
/-- Initial-vector recovery `K_v * e₀ = v` and pairing vector `rᵀ * K_v = (rowColPairing j M)_j`. -/
theorem krylovCols_basis_and_rowVec {m : ℕ} {E : Type*} [Semiring E]
    (M : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) E) :
    Matrix.mulVec (krylovCols (colVec M) (coreBlock M)) (Pi.single 0 1) = colVec M ∧
      Matrix.vecMul (rowVec M) (krylovCols (colVec M) (coreBlock M)) =
        fun j : Fin (m + 1) => rowColPairing (j : ℕ) M :=
  ⟨funext fun _ => by simp [Matrix.mulVec_single, krylovCols_apply], rfl⟩
/-- Hankel entry formula `(krylovPairMat r v A)_{i,j} = rᵀ A^{i+j} v` and determinant product. -/
theorem krylovPairMat_entries_and_det {n : ℕ} {E : Type*} [CommRing E]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    (∀ i j : Fin n, krylovPairMat (rowVec M) (colVec M) (coreBlock M) i j =
      rowColPairing ((i : ℕ) + (j : ℕ)) M) ∧
      (krylovPairMat (rowVec M) (colVec M) (coreBlock M)).det =
        (krylovRows (rowVec M) (coreBlock M)).det * transferDet M := by
  refine ⟨fun i j => ?_, Matrix.det_mul _ _⟩
  unfold krylovPairMat rowColPairing
  rw [Matrix.mul_apply]
  change dotProduct (Matrix.vecMul (rowVec M) (coreBlock M ^ (i : ℕ)))
    (Matrix.mulVec (coreBlock M ^ (j : ℕ)) (colVec M)) = _
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← pow_add, ← Matrix.dotProduct_mulVec]
/-- Exact factorization `krylovRows * A * krylovCols = krylovShiftedPairMat M`. -/
theorem krylovRows_mul_core_mul_krylovCols {n : ℕ} {E : Type*} [CommRing E]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    krylovRows (rowVec M) (coreBlock M) * coreBlock M *
        krylovCols (colVec M) (coreBlock M) = krylovShiftedPairMat M := by
  ext i j
  have hrow : (krylovRows (rowVec M) (coreBlock M) * coreBlock M) i =
      Matrix.vecMul (rowVec M) (coreBlock M ^ ((i : ℕ) + 1)) := by
    funext l
    rw [Matrix.mul_apply]
    change Matrix.vecMul (Matrix.vecMul (rowVec M) (coreBlock M ^ (i : ℕ))) (coreBlock M) l = _
    rw [Matrix.vecMul_vecMul, ← pow_succ]
  rw [Matrix.mul_apply]
  change dotProduct ((krylovRows (rowVec M) (coreBlock M) * coreBlock M) i)
      (Matrix.mulVec (coreBlock M ^ (j : ℕ)) (colVec M)) = _
  rw [hrow, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← pow_add, ← Matrix.dotProduct_mulVec]
  unfold krylovShiftedPairMat rowColPairing
  simp [Nat.add_right_comm]
/-- `GL_n`-invariance of `headScalar`, `coreCharpoly`, `corePowerTrace`, and `rowColPairing`. -/
theorem invariants_adjointConj_embedGLUnit {n : ℕ} {E : Type*} [CommRing E]
    (k : ℕ) (u : (Matrix (Fin n) (Fin n) E)ˣ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    headScalar (adjointConj (embedGLUnit u) M) = headScalar M ∧
      coreCharpoly (adjointConj (embedGLUnit u) M) = coreCharpoly M ∧
        corePowerTrace k (adjointConj (embedGLUnit u) M) = corePowerTrace k M ∧
          rowColPairing k (adjointConj (embedGLUnit u) M) = rowColPairing k M := by
  refine ⟨by rw [adjointConj_embedGLUnit_eq, headScalar_borderMat], ?_, ?_, ?_⟩
  · unfold coreCharpoly
    rw [adjointConj_embedGLUnit_eq, coreBlock_borderMat]
    unfold adjointConj
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, u.inv_val, one_mul]
  · unfold corePowerTrace
    rw [adjointConj_embedGLUnit_eq, coreBlock_borderMat, adjointConj_pow]
    unfold adjointConj
    rw [Matrix.trace_mul_comm, ← mul_assoc, u.inv_val, one_mul]
  · unfold rowColPairing
    rw [adjointConj_embedGLUnit_eq, rowVec_borderMat, colVec_borderMat, coreBlock_borderMat,
      adjointConj_pow]
    unfold adjointConj
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, u.inv_val, mul_one,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      u.inv_val, Matrix.vecMul_one]
/-- Left and right multiplication covariance of `krylovCols` and `krylovRows` under `u`. -/
theorem krylov_matrices_conj {n : ℕ} {E : Type*} [Semiring E]
    (u : (Matrix (Fin n) (Fin n) E)ˣ) (r v : Fin n → E) (A : Matrix (Fin n) (Fin n) E) :
    krylovCols (Matrix.mulVec u.val v) (adjointConj u A) = u.val * krylovCols v A ∧
      krylovRows (Matrix.vecMul r u.inv) (adjointConj u A) = krylovRows r A * u.inv := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [krylovCols_apply, adjointConj_pow]
    unfold adjointConj
    have hcol : Matrix.mulVec (u.val * A ^ (j : ℕ) * u.inv) (Matrix.mulVec u.val v) =
        Matrix.mulVec u.val (Matrix.mulVec (A ^ (j : ℕ)) v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, u.inv_val, mul_one, ← Matrix.mulVec_mulVec]
    rw [hcol, Matrix.mul_apply]
    rfl
  · ext i j
    rw [krylovRows_apply, adjointConj_pow]
    unfold adjointConj
    have hrow : Matrix.vecMul (Matrix.vecMul r u.inv) (u.val * A ^ (i : ℕ) * u.inv) =
        Matrix.vecMul (Matrix.vecMul r (A ^ (i : ℕ))) u.inv := by
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u.inv_val,
        one_mul, ← Matrix.vecMul_vecMul]
    rw [hrow, Matrix.mul_apply]
    rfl
/-- Determinant covariance of `transferDet` and `GL_n`-invariance of Hankel pairing matrices. -/
theorem transferDet_and_pairMat_conj {n : ℕ} {E : Type*} [CommRing E]
    (u : (Matrix (Fin n) (Fin n) E)ˣ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    transferDet (adjointConj (embedGLUnit u) M) = u.val.det * transferDet M ∧
      krylovPairMat (rowVec (adjointConj (embedGLUnit u) M))
          (colVec (adjointConj (embedGLUnit u) M))
          (coreBlock (adjointConj (embedGLUnit u) M)) =
        krylovPairMat (rowVec M) (colVec M) (coreBlock M) ∧
        krylovShiftedPairMat (adjointConj (embedGLUnit u) M) = krylovShiftedPairMat M := by
  refine ⟨?_, ?_, ?_⟩
  · unfold transferDet
    rw [adjointConj_embedGLUnit_eq, colVec_borderMat, coreBlock_borderMat,
      (krylov_matrices_conj u (rowVec M) (colVec M) (coreBlock M)).1, Matrix.det_mul]
  · unfold krylovPairMat
    rw [adjointConj_embedGLUnit_eq, rowVec_borderMat, colVec_borderMat, coreBlock_borderMat,
      (krylov_matrices_conj u (rowVec M) (colVec M) (coreBlock M)).2,
      (krylov_matrices_conj u (rowVec M) (colVec M) (coreBlock M)).1]
    calc _ = krylovRows (rowVec M) (coreBlock M) * (u.inv * u.val) *
              krylovCols (colVec M) (coreBlock M) := by simp only [mul_assoc]
      _ = krylovRows (rowVec M) (coreBlock M) * krylovCols (colVec M) (coreBlock M) := by
            rw [u.inv_val, mul_one]
  · ext i j
    unfold krylovShiftedPairMat
    simp [(invariants_adjointConj_embedGLUnit ((i : ℕ) + (j : ℕ) + 1) u M).2.2.2]
/-- Preservation of `IsUnit (transferDet γ)` under `GL_n`-conjugation. -/
theorem isUnit_transferDet_adjointConj {n : ℕ} {E : Type*} [CommRing E]
    (h : (Matrix (Fin n) (Fin n) E)ˣ) {γ : Matrix (Fin (n + 1)) (Fin (n + 1)) E}
    (hK : IsUnit (transferDet γ)) : IsUnit (transferDet (adjointConj (embedGLUnit h) γ)) := by
  rw [(transferDet_and_pairMat_conj h γ).1]
  exact (Units.map Matrix.detMonoidHom h).isUnit.mul hK
/-! ### 4. Regular Semisimple Orbit Rigidity, Star Descent, and Pure-Inner Dichotomy -/
/-- Regular semisimplicity via invertibility of both column and row Krylov determinants. -/
def IsRegSemisimple {n : ℕ} {E : Type*} [CommRing E]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : Prop :=
  IsUnit (krylovCols (colVec M) (coreBlock M)).det ∧
    IsUnit (krylovRows (rowVec M) (coreBlock M)).det
/-- Invertibility of the Hankel pairing determinant produces `IsRegSemisimple M`. -/
theorem isRegSemisimple_of_isUnit_krylovPairMat_det {n : ℕ} {E : Type*} [CommRing E]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) E}
    (hP : IsUnit (krylovPairMat (rowVec M) (colVec M) (coreBlock M)).det) : IsRegSemisimple M := by
  rw [(krylovPairMat_entries_and_det M).2] at hP
  rcases hP with ⟨u, hu⟩
  have hmul : (krylovRows (rowVec M) (coreBlock M)).det * transferDet M * u.inv = 1 := by
    rw [← hu, u.val_inv]
  unfold transferDet at hmul
  exact ⟨isUnit_of_mul_one _ ((krylovRows (rowVec M) (coreBlock M)).det * u.inv)
      (by linear_combination hmul),
    isUnit_of_mul_one _ ((krylovCols (colVec M) (coreBlock M)).det * u.inv)
      (by linear_combination hmul)⟩
/-- Equivalence of `IsRegSemisimple` with Hankel invertibility and `GL_n`-invariance. -/
theorem isRegSemisimple_iff_and_conj {n : ℕ} {E : Type*} [CommRing E]
    (u : (Matrix (Fin n) (Fin n) E)ˣ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    (IsRegSemisimple M ↔ IsUnit (krylovPairMat (rowVec M) (colVec M) (coreBlock M)).det) ∧
      (IsRegSemisimple M → IsRegSemisimple (adjointConj (embedGLUnit u) M)) := by
  have hiff : ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) E,
      IsRegSemisimple N ↔ IsUnit (krylovPairMat (rowVec N) (colVec N) (coreBlock N)).det :=
    fun N => ⟨fun ⟨hC, hR⟩ => (krylovPairMat_entries_and_det N).2.symm ▸ hR.mul hC,
      isRegSemisimple_of_isUnit_krylovPairMat_det⟩
  refine ⟨hiff M, fun hM => ?_⟩
  rw [hiff, (transferDet_and_pairMat_conj u M).2.1]
  exact (hiff M).mp hM
/-- Invertible Krylov column matrix unit attached to `hK : IsUnit (transferDet M)`. -/
noncomputable def krylovColUnit {n : ℕ} {E : Type*} [CommRing E]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (hK : IsUnit (transferDet M)) :
    (Matrix (Fin n) (Fin n) E)ˣ :=
  Matrix.nonsingInvUnit (krylovCols (colVec M) (coreBlock M)) hK
/-- Underlying matrix of `krylovColUnit M hK`. -/
@[scoped simp] theorem val_krylovColUnit {n : ℕ} {E : Type*} [CommRing E]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (hK : IsUnit (transferDet M)) :
    (krylovColUnit M hK).val = krylovCols (colVec M) (coreBlock M) := rfl
/-- Krylov-normalized core companion matrix `K_v(M)⁻¹ * A * K_v(M)`. -/
noncomputable def krylovCompanion {n : ℕ} {E : Type*} [CommRing E]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (hK : IsUnit (transferDet M)) :
    Matrix (Fin n) (Fin n) E :=
  (krylovColUnit M hK).inv * coreBlock M * (krylovColUnit M hK).val
/-- Reconstruction `krylovCompanion = P₀(M)⁻¹ * P₁(M)` and Krylov normal form on `Fin (m + 2)`. -/
theorem krylovCompanion_and_normal_form {m : ℕ} {E : Type*} [CommRing E]
    (M : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) E) (hRS : IsRegSemisimple M) :
    krylovCompanion M hRS.1 =
        (Matrix.nonsingInvUnit (krylovPairMat (rowVec M) (colVec M) (coreBlock M))
          ((isRegSemisimple_iff_and_conj 1 M).1.mp hRS)).inv * krylovShiftedPairMat M ∧
      adjointConj (embedGLUnit (krylovColUnit M hRS.1))
          (borderMat (headScalar M) (fun j : Fin (m + 1) => rowColPairing (j : ℕ) M)
            (Pi.single 0 1) (krylovCompanion M hRS.1)) = M := by
  let uC : (Matrix (Fin (m + 1)) (Fin (m + 1)) E)ˣ := krylovColUnit M hRS.1
  let uR : (Matrix (Fin (m + 1)) (Fin (m + 1)) E)ˣ :=
    Matrix.nonsingInvUnit (krylovRows (rowVec M) (coreBlock M)) hRS.2
  let uP : (Matrix (Fin (m + 1)) (Fin (m + 1)) E)ˣ :=
    Matrix.nonsingInvUnit (krylovPairMat (rowVec M) (colVec M) (coreBlock M))
      ((isRegSemisimple_iff_and_conj 1 M).1.mp hRS)
  have huP : uP = uR * uC := Units.ext rfl
  refine ⟨?_, ?_⟩
  · unfold krylovCompanion
    change uC.inv * coreBlock M * uC.val = ((uP)⁻¹).val * krylovShiftedPairMat M
    rw [huP, mul_inv_rev, Units.val_mul, ← krylovRows_mul_core_mul_krylovCols M]
    change uC.inv * coreBlock M * uC.val = uC.inv * uR.inv * (uR.val * coreBlock M * uC.val)
    calc uC.inv * coreBlock M * uC.val
          = uC.inv * (uR.inv * uR.val) * coreBlock M * uC.val := by rw [uR.inv_val, mul_one]
      _ = uC.inv * uR.inv * (uR.val * coreBlock M * uC.val) := by simp only [mul_assoc]
  · rw [adjointConj_embedGLUnit_eq, headScalar_borderMat, rowVec_borderMat, colVec_borderMat,
      coreBlock_borderMat, ← (krylovCols_basis_and_rowVec M).2]
    change borderMat (headScalar M) (Matrix.vecMul (Matrix.vecMul (rowVec M) uC.val) uC.inv)
      (Matrix.mulVec (krylovCols (colVec M) (coreBlock M)) (Pi.single 0 1))
      (uC.val * (uC.inv * coreBlock M * uC.val) * uC.inv) = M
    have hcore : uC.val * (uC.inv * coreBlock M * uC.val) * uC.inv = coreBlock M := by
      calc uC.val * (uC.inv * coreBlock M * uC.val) * uC.inv
            = (uC.val * uC.inv) * coreBlock M * (uC.val * uC.inv) := by simp only [mul_assoc]
        _ = coreBlock M := by rw [uC.val_inv, one_mul, mul_one]
    rw [Matrix.vecMul_vecMul, uC.val_inv, Matrix.vecMul_one,
      (krylovCols_basis_and_rowVec M).1, hcore, borderMat_eta]
/-- Orbit rigidity: any `GL_n`-conjugator out of a matrix with unit `transferDet` is unique. -/
theorem conjugator_unique_of_isUnit_transferDet {n : ℕ} {E : Type*} [CommRing E]
    {M₁ M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) E} (hK₁ : IsUnit (transferDet M₁))
    {u w : (Matrix (Fin n) (Fin n) E)ˣ} (hu : adjointConj (embedGLUnit u) M₁ = M₂)
    (hw : adjointConj (embedGLUnit w) M₁ = M₂) : u = w := by
  have hk : ∀ {x : (Matrix (Fin n) (Fin n) E)ˣ}, adjointConj (embedGLUnit x) M₁ = M₂ →
      x.val * (krylovColUnit M₁ hK₁).val = krylovCols (colVec M₂) (coreBlock M₂) := fun hx => by
    rw [← hx, adjointConj_embedGLUnit_eq, colVec_borderMat, coreBlock_borderMat,
      (krylov_matrices_conj _ (rowVec M₁) (colVec M₁) (coreBlock M₁)).1]
    rfl
  apply Units.ext
  rw [← mul_one u.val, ← (krylovColUnit M₁ hK₁).val_inv, ← mul_assoc, hk hu, ← hk hw,
    mul_assoc, (krylovColUnit M₁ hK₁).val_inv, mul_one]
/-- Matching invariants on regular semisimple bordered matrices determine a unique `GL_{m+1}`
conjugator `u = k₂ * k₁⁻¹`. -/
theorem existsUnique_gl_conjugator_of_invariants {m : ℕ} {E : Type*} [CommRing E]
    {M₁ M₂ : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) E}
    (hRS₁ : IsRegSemisimple M₁) (hc : headScalar M₁ = headScalar M₂)
    (hp : ∀ k : ℕ, rowColPairing k M₁ = rowColPairing k M₂) :
    (∃! u : (Matrix (Fin (m + 1)) (Fin (m + 1)) E)ˣ, adjointConj (embedGLUnit u) M₁ = M₂) := by
  have hP_eq : krylovPairMat (rowVec M₁) (colVec M₁) (coreBlock M₁) =
      krylovPairMat (rowVec M₂) (colVec M₂) (coreBlock M₂) :=
    Matrix.ext fun i j => by
      rw [(krylovPairMat_entries_and_det M₁).1, (krylovPairMat_entries_and_det M₂).1, hp]
  have hS_eq : krylovShiftedPairMat M₁ = krylovShiftedPairMat M₂ :=
    Matrix.ext fun _ _ => by simp [krylovShiftedPairMat, hp]
  have hRS₂ : IsRegSemisimple M₂ := by
    rw [(isRegSemisimple_iff_and_conj 1 M₂).1, ← hP_eq]
    exact (isRegSemisimple_iff_and_conj 1 M₁).1.mp hRS₁
  have hComp : krylovCompanion M₁ hRS₁.1 = krylovCompanion M₂ hRS₂.1 := by
    rw [(krylovCompanion_and_normal_form M₁ hRS₁).1,
      (krylovCompanion_and_normal_form M₂ hRS₂).1, hS_eq]
    congr 1
    exact congr_arg Units.inv (Units.ext hP_eq :
      Matrix.nonsingInvUnit (krylovPairMat (rowVec M₁) (colVec M₁) (coreBlock M₁))
        ((isRegSemisimple_iff_and_conj 1 M₁).1.mp hRS₁) =
      Matrix.nonsingInvUnit (krylovPairMat (rowVec M₂) (colVec M₂) (coreBlock M₂))
        ((isRegSemisimple_iff_and_conj 1 M₂).1.mp hRS₂))
  have hN : borderMat (headScalar M₁) (fun j : Fin (m + 1) => rowColPairing (j : ℕ) M₁)
        (Pi.single 0 1) (krylovCompanion M₁ hRS₁.1) =
      borderMat (headScalar M₂) (fun j : Fin (m + 1) => rowColPairing (j : ℕ) M₂)
        (Pi.single 0 1) (krylovCompanion M₂ hRS₂.1) := by
    rw [hc, hComp, show (fun j : Fin (m + 1) => rowColPairing (j : ℕ) M₁) =
      fun j : Fin (m + 1) => rowColPairing (j : ℕ) M₂ from funext fun j => hp (j : ℕ)]
  let u₀ : (Matrix (Fin (m + 1)) (Fin (m + 1)) E)ˣ :=
    krylovColUnit M₂ hRS₂.1 * (krylovColUnit M₁ hRS₁.1)⁻¹
  have hu₀ : adjointConj (embedGLUnit u₀) M₁ = M₂ := by
    conv_lhs => rw [← (krylovCompanion_and_normal_form M₁ hRS₁).2]
    rw [← adjointConj_mul, ← (embedGLUnit_one_and_mul _ _).2]
    have hmul : u₀ * krylovColUnit M₁ hRS₁.1 = krylovColUnit M₂ hRS₂.1 := by
      simp [u₀]
    rw [hmul, hN, (krylovCompanion_and_normal_form M₂ hRS₂).2]
  exact ⟨u₀, hu₀, fun w hw => (conjugator_unique_of_isUnit_transferDet hRS₁.1 hu₀ hw).symm⟩
/-- Galois star descent: any `GL_n(E)`-conjugator between symmetric-variety elements with
invertible `transferDet` is automatically fixed by `entryStar`. -/
theorem symSpace_conjugator_isBaseFixed {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {M₁ M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) E} (hK₁ : IsUnit (transferDet M₁))
    (hS₁ : IsSymmetricElem M₁) (hS₂ : IsSymmetricElem M₂) {u : (Matrix (Fin n) (Fin n) E)ˣ}
    (hConj : adjointConj (embedGLUnit u) M₁ = M₂) : IsBaseFixed u.val := by
  have hstar_emb : entryStarUnit (embedGLUnit u) = embedGLUnit (entryStarUnit u) :=
    Units.ext (embedGLMat_algebra u.val u.val).2.2.2
  let g : (Matrix (Fin (n + 1)) (Fin (n + 1)) E)ˣ := embedGLUnit (entryStarUnit u)
  have hinv_eq : adjointConj g (entryStar M₁) = entryStar M₂ := by
    change adjointConj (embedGLUnit (entryStarUnit u)) (entryStar M₁) = entryStar M₂
    rw [← hstar_emb, ← entryStar_adjointConj, hConj]
  have hprod : adjointConj g M₁ * entryStar M₂ = 1 := by
    rw [← hinv_eq]
    unfold adjointConj
    calc g.val * M₁ * g.inv * (g.val * entryStar M₁ * g.inv)
          = g.val * M₁ * (g.inv * g.val) * entryStar M₁ * g.inv := by simp only [mul_assoc]
      _ = g.val * M₁ * entryStar M₁ * g.inv := by rw [g.inv_val, mul_one]
      _ = 1 := by rw [mul_assoc g.val M₁, hS₁, mul_one, g.val_inv]
  have hConj_star : adjointConj g M₁ = M₂ := by
    calc adjointConj g M₁
          = (adjointConj g M₁ * entryStar M₂) * M₂ := by
            rw [mul_assoc, hS₂.entryStar_mul_and_isUnit_det.1, mul_one]
      _ = M₂ := by rw [hprod, one_mul]
  exact congr_arg Units.val (conjugator_unique_of_isUnit_transferDet hK₁ hConj_star hConj)
/-- Regular semisimple `GL_{m+1}(F)`-orbit rigidity and invariant bijection on `S_{m+2}`. -/
theorem symSpace_orbit_bijection_iff {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {M₁ M₂ : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) E}
    (hRS₁ : IsRegSemisimple M₁) (hS₁ : IsSymmetricElem M₁) (hS₂ : IsSymmetricElem M₂) :
    (∃! u : (Matrix (Fin (m + 1)) (Fin (m + 1)) E)ˣ,
        IsBaseFixed u.val ∧ adjointConj (embedGLUnit u) M₁ = M₂) ↔
      headScalar M₁ = headScalar M₂ ∧ ∀ k : ℕ, rowColPairing k M₁ = rowColPairing k M₂ := by
  constructor
  · rintro ⟨u, ⟨_, hConj⟩, _⟩
    exact ⟨by rw [← hConj, (invariants_adjointConj_embedGLUnit 0 u M₁).1],
      fun k => by rw [← hConj, (invariants_adjointConj_embedGLUnit k u M₁).2.2.2]⟩
  · rintro ⟨hc, hp⟩
    rcases existsUnique_gl_conjugator_of_invariants hRS₁ hc hp with ⟨u, hu, huniq⟩
    exact ⟨u, ⟨symSpace_conjugator_isBaseFixed hRS₁.1 hS₁ hS₂ hu, hu⟩, fun w ⟨_, hw⟩ => huniq w hw⟩
/-- Hermitian Krylov Gram matrix `H(g) = K_v(g)ᴴ * J₀ * K_v(g)` on `E^n`. -/
def hermKrylovGram {n : ℕ} {E : Type*} [Semiring E] [Star E] (J₀ : Matrix (Fin n) (Fin n) E)
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : Matrix (Fin n) (Fin n) E :=
  (krylovCols (colVec g) (coreBlock g)).conjTranspose * J₀ * krylovCols (colVec g) (coreBlock g)
/-- Hermitian symmetry, `GL_n`-pullback, and `U(J₀)`-invariance of `hermKrylovGram`. -/
theorem hermKrylovGram_conj_and_unitary {n : ℕ} {E : Type*} [Semiring E] [StarRing E]
    {J₀ : Matrix (Fin n) (Fin n) E} (hJ : J₀.conjTranspose = J₀)
    (u : (Matrix (Fin n) (Fin n) E)ˣ) (g : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    (hermKrylovGram J₀ g).conjTranspose = hermKrylovGram J₀ g ∧
      hermKrylovGram J₀ (adjointConj (embedGLUnit u) g) =
        hermKrylovGram (u.val.conjTranspose * J₀ * u.val) g ∧
        (IsHermUnitary J₀ u.val →
          hermKrylovGram J₀ (adjointConj (embedGLUnit u) g) = hermKrylovGram J₀ g) := by
  have hpull : hermKrylovGram J₀ (adjointConj (embedGLUnit u) g) =
      hermKrylovGram (u.val.conjTranspose * J₀ * u.val) g := by
    unfold hermKrylovGram
    rw [adjointConj_embedGLUnit_eq, colVec_borderMat, coreBlock_borderMat,
      (krylov_matrices_conj u (rowVec g) (colVec g) (coreBlock g)).1, Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  refine ⟨?_, hpull, fun hu => by rw [hpull, hu]⟩
  unfold hermKrylovGram
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hJ, Matrix.mul_assoc]
/-- Recursive `(p, q)` entry formula expressing unitary Krylov Gram entries via invariants. -/
def invHermEntry {n : ℕ} {E : Type*} [Ring E] [Star E]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : ℕ → ℕ → E
  | 0, 0 => 1 - star (headScalar M) * headScalar M
  | 0, j + 1 => -(star (headScalar M) * rowColPairing j M)
  | i + 1, 0 => -(headScalar M * star (rowColPairing i M))
  | i + 1, j + 1 => invHermEntry M i j - star (rowColPairing i M) * rowColPairing j M
/-- Invariant `n × n` Hermitian matrix built purely from `headScalar` and `rowColPairing`. -/
def invHermMat {n : ℕ} {E : Type*} [Ring E] [Star E]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => invHermEntry M (i : ℕ) (j : ℕ)
private theorem invHermEntry_congr {n : ℕ} {E : Type*} [Ring E] [Star E]
    {M₁ M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) E} (hc : headScalar M₁ = headScalar M₂)
    (hp : ∀ k : ℕ, rowColPairing k M₁ = rowColPairing k M₂) :
    ∀ p q : ℕ, invHermEntry M₁ p q = invHermEntry M₂ p q
  | 0, 0 => by simp [invHermEntry, hc]
  | 0, q + 1 => by simp [invHermEntry, hc, hp]
  | p + 1, 0 => by simp [invHermEntry, hc, hp]
  | p + 1, q + 1 => by simp [invHermEntry, hp, invHermEntry_congr hc hp p q]
/-- `(0, 0)` norm entry `1 - star c * c` and invariance of `invHermEntry` and `invHermMat`. -/
theorem invHermMat_head_and_conj {m : ℕ} {E : Type*} [CommRing E] [Star E]
    (u : (Matrix (Fin (m + 1)) (Fin (m + 1)) E)ˣ)
    (M : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) E) :
    invHermEntry M 0 0 = 1 - star (headScalar M) * headScalar M ∧
      invHermMat M 0 0 = 1 - star (headScalar M) * headScalar M ∧
        invHermMat (adjointConj (embedGLUnit u) M) = invHermMat M := by
  refine ⟨rfl, rfl, Matrix.ext fun i j => ?_⟩
  exact invHermEntry_congr (invariants_adjointConj_embedGLUnit 0 u M).1
    (fun k => (invariants_adjointConj_embedGLUnit k u M).2.2.2) (i : ℕ) (j : ℕ)
private theorem star_dotProduct_comm {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (r u : Fin n → E) :
    dotProduct (fun l => star (u l)) (fun l => star (r l)) = star (dotProduct r u) := by
  simp only [dotProduct, star_sum, star_mul, mul_comm]
private theorem star_mulVec_conj {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (A : Matrix (Fin n) (Fin n) E) (u : Fin n → E) :
    (fun l => star (Matrix.mulVec A u l)) = Matrix.vecMul (fun r => star (u r)) A.conjTranspose :=
  funext fun _ => by
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul,
      Matrix.conjTranspose_apply, mul_comm]
private theorem dotProduct_mul_vec {n : ℕ} {E : Type*} [CommRing E] (c : E) (u w : Fin n → E) :
    dotProduct u (fun r => c * w r) = c * dotProduct u w := by
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
private theorem hermPow_eq_mul_invHermEntry {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {ε : E} {J₀ : Matrix (Fin n) (Fin n) E}
    {g : Matrix (Fin (n + 1)) (Fin (n + 1)) E} (hg : IsHermUnitary (hermitianGram ε J₀) g) :
    ∀ p q : ℕ, dotProduct (fun l => star (Matrix.mulVec (coreBlock g ^ p) (colVec g) l))
        (Matrix.mulVec J₀ (Matrix.mulVec (coreBlock g ^ q) (colVec g))) =
        ε * invHermEntry g p q
  | 0, 0 => by
      simp only [pow_zero, Matrix.one_mulVec, invHermEntry]
      linear_combination hg.bordered_blocks.1
  | 0, q + 1 => by
      rw [pow_zero, Matrix.one_mulVec, pow_succ', ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, funext hg.bordered_blocks.2.1]
      simp only [dotProduct, invHermEntry, rowColPairing, Finset.mul_sum, neg_mul, mul_neg,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  | p + 1, 0 => by
      rw [pow_zero, Matrix.one_mulVec, pow_succ', ← Matrix.mulVec_mulVec,
        star_mulVec_conj, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        funext hg.bordered_blocks.2.2.1]
      have hpull : (fun r => -(star (rowVec g r) * ε * headScalar g)) =
          fun r => -(ε * headScalar g) * star (rowVec g r) := funext fun _ => by ring
      rw [hpull, dotProduct_mul_vec, star_dotProduct_comm, invHermEntry]
      change -(ε * headScalar g) * star (rowColPairing p g) =
        ε * -(headScalar g * star (rowColPairing p g))
      ring
  | p + 1, q + 1 => by
      have ih := hermPow_eq_mul_invHermEntry hg p q
      let up : Fin n → E := Matrix.mulVec (coreBlock g ^ p) (colVec g)
      let uq : Fin n → E := Matrix.mulVec (coreBlock g ^ q) (colVec g)
      have hcore : (coreBlock g).conjTranspose * J₀ * coreBlock g =
          J₀ - Matrix.of (fun r s => star (rowVec g r) * ε * rowVec g s) :=
        Matrix.ext hg.bordered_blocks.2.2.2
      rw [pow_succ' (coreBlock g) p, pow_succ' (coreBlock g) q,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change dotProduct (fun l => star (Matrix.mulVec (coreBlock g) up l))
        (Matrix.mulVec J₀ (Matrix.mulVec (coreBlock g) uq)) =
        ε * invHermEntry g (p + 1) (q + 1)
      rw [star_mulVec_conj, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hcore, Matrix.sub_mulVec, dotProduct_sub]
      have hmv : Matrix.mulVec (Matrix.of fun r s => star (rowVec g r) * ε * rowVec g s) uq =
          fun r => (ε * rowColPairing q g) * star (rowVec g r) := funext fun r => by
        change (∑ s : Fin n, (star (rowVec g r) * ε * rowVec g s) * uq s) =
          (ε * ∑ s : Fin n, rowVec g s * uq s) * star (rowVec g r)
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [ih, hmv, dotProduct_mul_vec, star_dotProduct_comm, invHermEntry]
      change ε * invHermEntry g p q - (ε * rowColPairing q g) * star (rowColPairing p g) =
        ε * (invHermEntry g p q - star (rowColPairing p g) * rowColPairing q g)
      ring
/-- Universal identity `hermKrylovGram J₀ g = ε • invHermMat g` and Krylov-row relation on
`U(hermitianGram ε J₀)`. -/
theorem hermKrylovGram_eq_smul_and_krylovRows {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {ε : E} {J₀ : Matrix (Fin n) (Fin n) E} {g : Matrix (Fin (n + 1)) (Fin (n + 1)) E}
    (hg : IsHermUnitary (hermitianGram ε J₀) g) : hermKrylovGram J₀ g = ε • invHermMat g ∧
      (∀ i : Fin n, Matrix.vecMul (Matrix.vecMul (fun l => star (colVec g l)) J₀)
          (coreBlock g ^ ((i : ℕ) + 1)) =
        fun j => -(star (headScalar g) * ε) * krylovRows (rowVec g) (coreBlock g) i j) := by
  refine ⟨?_, fun i => ?_⟩
  · ext i j
    rw [Matrix.smul_apply, smul_eq_mul, invHermMat, Matrix.of_apply,
      ← hermPow_eq_mul_invHermEntry hg (i : ℕ) (j : ℕ)]
    unfold hermKrylovGram
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, krylovCols_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  · funext j
    rw [pow_succ', ← Matrix.vecMul_vecMul]
    have h01 : Matrix.vecMul (Matrix.vecMul (fun l => star (colVec g l)) J₀) (coreBlock g) =
        fun l => -(star (headScalar g) * ε) * rowVec g l := funext fun l => by
      rw [hg.bordered_blocks.2.1 l]
      ring
    rw [h01]
    simp only [Matrix.vecMul, dotProduct, krylovRows_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
/-- Conjugator Gram-scaling rigidity between unitary sectors `ε₁` and `ε₂`. -/
theorem hermUnitary_conjugator_gram_scaling {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {ε₁ ε₂ : E} {J₀ : Matrix (Fin n) (Fin n) E}
    {g₁ g₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) E} (hK₁ : IsUnit (transferDet g₁))
    (hg₁ : IsHermUnitary (hermitianGram ε₁ J₀) g₁) (hg₂ : IsHermUnitary (hermitianGram ε₂ J₀) g₂)
    {u : (Matrix (Fin n) (Fin n) E)ˣ} (hConj : adjointConj (embedGLUnit u) g₁ = g₂) :
    ε₁ • (u.val.conjTranspose * J₀ * u.val) = ε₂ • J₀ := by
  let uK : (Matrix (Fin n) (Fin n) E)ˣ := krylovColUnit g₁ hK₁
  have hKt_det : IsUnit uK.val.conjTranspose.det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_star_of_isUnit hK₁
  let uKt : (Matrix (Fin n) (Fin n) E)ˣ := Matrix.nonsingInvUnit uK.val.conjTranspose hKt_det
  have hc' : headScalar g₂ = headScalar g₁ := by
    rw [← hConj, (invariants_adjointConj_embedGLUnit 0 u g₁).1]
  have hp' : ∀ k : ℕ, rowColPairing k g₂ = rowColPairing k g₁ := fun k => by
    rw [← hConj, (invariants_adjointConj_embedGLUnit k u g₁).2.2.2]
  have hInv : invHermMat g₂ = invHermMat g₁ :=
    Matrix.ext fun i j => invHermEntry_congr hc' hp' (i : ℕ) (j : ℕ)
  have hLHS : ε₁ • hermKrylovGram J₀ g₂ =
      uKt.val * (ε₁ • (u.val.conjTranspose * J₀ * u.val)) * uK.val := by
    rw [← hConj]
    unfold hermKrylovGram
    rw [adjointConj_embedGLUnit_eq, colVec_borderMat, coreBlock_borderMat,
      (krylov_matrices_conj u (rowVec g₁) (colVec g₁) (coreBlock g₁)).1, Matrix.conjTranspose_mul]
    simp only [mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rfl
  have hRHS : ε₁ • hermKrylovGram J₀ g₂ = uKt.val * (ε₂ • J₀) * uK.val := by
    rw [(hermKrylovGram_eq_smul_and_krylovRows hg₂).1, hInv, smul_comm,
      ← (hermKrylovGram_eq_smul_and_krylovRows hg₁).1]
    unfold hermKrylovGram
    simp only [mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rfl
  have hEq := hLHS.symm.trans hRHS
  calc ε₁ • (u.val.conjTranspose * J₀ * u.val)
        = (uKt.inv * uKt.val) * (ε₁ • (u.val.conjTranspose * J₀ * u.val)) *
            (uK.val * uK.inv) := by rw [uKt.inv_val, uK.val_inv, one_mul, mul_one]
    _ = uKt.inv * (uKt.val * (ε₁ • (u.val.conjTranspose * J₀ * u.val)) * uK.val) * uK.inv := by
          simp only [mul_assoc]
    _ = (uKt.inv * uKt.val) * (ε₂ • J₀) * (uK.val * uK.inv) := by
          rw [hEq]
          simp only [mul_assoc]
    _ = ε₂ • J₀ := by rw [uKt.inv_val, uK.val_inv, one_mul, mul_one]
/-- Regular semisimple `U(J₀)`-orbit rigidity and invariant bijection on `U(hermitianGram ε J₀)`. -/
theorem hermUnitary_orbit_bijection_iff {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {ε : E} (hε : IsUnit ε) {J₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) E}
    {g₁ g₂ : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) E} (hRS₁ : IsRegSemisimple g₁)
    (hg₁ : IsHermUnitary (hermitianGram ε J₀) g₁) (hg₂ : IsHermUnitary (hermitianGram ε J₀) g₂) :
    (∃! u : (Matrix (Fin (m + 1)) (Fin (m + 1)) E)ˣ,
        IsHermUnitary J₀ u.val ∧ adjointConj (embedGLUnit u) g₁ = g₂) ↔
      headScalar g₁ = headScalar g₂ ∧ ∀ k : ℕ, rowColPairing k g₁ = rowColPairing k g₂ := by
  constructor
  · rintro ⟨u, ⟨_, hConj⟩, _⟩
    exact ⟨by rw [← hConj, (invariants_adjointConj_embedGLUnit 0 u g₁).1],
      fun k => by rw [← hConj, (invariants_adjointConj_embedGLUnit k u g₁).2.2.2]⟩
  · rintro ⟨hc, hp⟩
    rcases existsUnique_gl_conjugator_of_invariants hRS₁ hc hp with ⟨u, hu, huniq⟩
    have hscale := hermUnitary_conjugator_gram_scaling hRS₁.1 hg₁ hg₂ hu
    have huU : IsHermUnitary J₀ u.val := by
      unfold IsHermUnitary
      rcases hε with ⟨eu, heu⟩
      calc u.val.conjTranspose * J₀ * u.val
            = eu.inv • (ε • (u.val.conjTranspose * J₀ * u.val)) := by
              rw [← mul_smul, ← heu, eu.inv_val, one_smul]
        _ = J₀ := by rw [hscale, ← mul_smul, ← heu, eu.inv_val, one_smul]
    exact ⟨u, ⟨huU, hu⟩, fun w ⟨_, hw⟩ => huniq w hw⟩
/-- Odd-rank discriminant norm sign law on `Fin (2 * m + 1 + 1)`. -/
theorem det_invHermMat_sectorSign_odd {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (b : Bool) (J₀ : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) E)
    {g : Matrix (Fin (2 * m + 1 + 1)) (Fin (2 * m + 1 + 1)) E}
    (hg : IsHermUnitary (sectorHermGram b J₀) g) :
    sectorSign b * (invHermMat g).det = J₀.det * (star (transferDet g) * transferDet g) := by
  have hdet : (hermKrylovGram J₀ g).det =
      (sectorSign b : E) ^ (2 * m + 1) * (invHermMat g).det := by
    rw [(hermKrylovGram_eq_smul_and_krylovRows hg).1, Matrix.det_smul, Fintype.card_fin]
  have hpow : (sectorSign b : E) ^ (2 * m + 1) = sectorSign b := by
    rw [pow_add, pow_one, pow_mul, pow_two, (sectorSign_properties b).2.1, one_pow, one_mul]
  rw [hpow] at hdet
  unfold hermKrylovGram at hdet
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hdet
  unfold transferDet
  linear_combination -hdet
/-- Pure-inner sector disjointness over `ℂ` between `sectorHermGram true 1` and `false 1`. -/
theorem pureInner_sector_disjoint_complex {m : ℕ}
    {gPos gNeg : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℂ} (hRS : IsRegSemisimple gPos)
    (hPos : IsHermUnitary (sectorHermGram true (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) gPos)
    (hNeg : IsHermUnitary (sectorHermGram false (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) gNeg)
    (hc : headScalar gPos = headScalar gNeg)
    (hp : ∀ k : ℕ, rowColPairing k gPos = rowColPairing k gNeg) : False := by
  rcases existsUnique_gl_conjugator_of_invariants hRS hc hp with ⟨u, hu, _⟩
  have hscale := hermUnitary_conjugator_gram_scaling hRS.1 hPos hNeg hu
  simp only [sectorSign_true, sectorSign_false, one_smul, neg_one_smul] at hscale
  have h00 := congr_fun (congr_fun hscale 0) 0
  rw [Matrix.mul_one] at h00
  have hre : (∑ i : Fin (m + 1), (star (u.val i 0) * u.val i 0)).re = (-1 : ℂ).re := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congr_arg Complex.re h00
  rw [Complex.re_sum] at hre
  have hnonneg : 0 ≤ ∑ i : Fin (m + 1), (star (u.val i 0) * u.val i 0).re :=
    Finset.sum_nonneg fun i _ => by
      have hsq : (star (u.val i 0) * u.val i 0).re =
          (u.val i 0).re * (u.val i 0).re + (u.val i 0).im * (u.val i 0).im := by
        simp [Complex.mul_re]
      rw [hsq]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hneg : ((-1 : ℂ).re) < 0 := by norm_num
  linarith
/-- Symmetric-to-unitary pure-inner orbit dichotomy and orbit uniqueness over `ℂ`. -/
theorem symSpace_pureInner_orbit_dichotomy {m : ℕ}
    {γ g₁ g₂ : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℂ} {b₁ b₂ : Bool}
    (hRSγ : IsRegSemisimple γ)
    (hg₁ : IsHermUnitary (sectorHermGram b₁ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) g₁)
    (hg₂ : IsHermUnitary (sectorHermGram b₂ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) g₂)
    (hc₁ : headScalar γ = headScalar g₁) (hp₁ : ∀ k : ℕ, rowColPairing k γ = rowColPairing k g₁)
    (hc₂ : headScalar γ = headScalar g₂) (hp₂ : ∀ k : ℕ, rowColPairing k γ = rowColPairing k g₂) :
    b₁ = b₂ ∧ (∃! u : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ,
        IsHermUnitary (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) u.val ∧
          adjointConj (embedGLUnit u) g₁ = g₂) := by
  have hpair_rs : ∀ {A B : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℂ},
      IsRegSemisimple A → (∀ k, rowColPairing k A = rowColPairing k B) → IsRegSemisimple B := by
    intro A B hA hpAB
    have hP : krylovPairMat (rowVec A) (colVec A) (coreBlock A) =
        krylovPairMat (rowVec B) (colVec B) (coreBlock B) := Matrix.ext fun _ _ => by
      rw [(krylovPairMat_entries_and_det A).1, (krylovPairMat_entries_and_det B).1, hpAB]
    rw [(isRegSemisimple_iff_and_conj 1 B).1, ← hP]
    exact (isRegSemisimple_iff_and_conj 1 A).1.mp hA
  have hRS₁ := hpair_rs hRSγ hp₁
  have hc12 : headScalar g₁ = headScalar g₂ := hc₁.symm.trans hc₂
  have hp12 : ∀ k : ℕ, rowColPairing k g₁ = rowColPairing k g₂ :=
    fun k => (hp₁ k).symm.trans (hp₂ k)
  have hb : b₁ = b₂ := by
    cases b₁
    · cases b₂
      · rfl
      · exact False.elim (pureInner_sector_disjoint_complex (hpair_rs hRS₁ hp12)
          hg₂ hg₁ hc12.symm fun k => (hp12 k).symm)
    · cases b₂
      · exact False.elim (pureInner_sector_disjoint_complex hRS₁ hg₁ hg₂ hc12 hp12)
      · rfl
  subst hb
  exact ⟨rfl, (hermUnitary_orbit_bijection_iff (sectorSign_properties b₁).2.2 hRS₁ hg₁ hg₂).mpr
    ⟨hc12, hp12⟩⟩
/-! ### 5. Quadratic Jacquet–Rallis Transfer Factor and Orbital Cocycle Law -/
/-- Predicate for quadratic characters `η : G →* M` satisfying `η(x) * η(x) = 1`. -/
def IsQuadChar {G M : Type*} [Monoid G] [Monoid M] (η : G →* M) : Prop := ∀ x : G, η x * η x = 1
/-- The trivial character `1 : G →* M` is a quadratic character. -/
theorem isQuadChar_one {G M : Type*} [Monoid G] [Monoid M] : IsQuadChar (1 : G →* M) :=
  fun _ => by simp
/-- Jacquet–Rallis transfer factor `ω_η(γ) = η(det K_v(γ))` valued in `K`. -/
noncomputable def transferFactor {n : ℕ} {E K : Type*} [CommRing E] [Field K]
    (η : Eˣ →* Kˣ) (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (hK : IsUnit (transferDet γ)) : K :=
  (η (Units.map Matrix.detMonoidHom (krylovColUnit γ hK))).val
/-- Nonvanishing, square-one identity, and `{1, -1}` sign dichotomy in `[CharZero K]`. -/
theorem transferFactor_sign_dichotomy {n : ℕ} {E K : Type*} [CommRing E]
    [Field K] [CharZero K] {η : Eˣ →* Kˣ} (hη : IsQuadChar η)
    (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (hK : IsUnit (transferDet γ)) :
    transferFactor η γ hK ≠ 0 ∧ transferFactor η γ hK ^ 2 = 1 ∧
      (transferFactor η γ hK = 1 ∨ transferFactor η γ hK = -1) ∧ (1 : K) ≠ -1 := by
  have hsq : transferFactor η γ hK ^ 2 = 1 := by
    unfold transferFactor
    rw [sq, ← Units.val_mul, hη, Units.val_one]
  refine ⟨Units.ne_zero _, hsq, sq_eq_one_iff.mp hsq, fun h1 => ?_⟩
  exact two_ne_zero (by linear_combination h1 : (2 : K) = 0)
/-- Exact orbital cocycle law `ω_η(Ad(ι(h)) γ) = η(det h) * ω_η(γ)` under `h ∈ GL_n`. -/
theorem transferFactor_adjointConj_embedGLUnit {n : ℕ} {E K : Type*} [CommRing E] [Field K]
    (η : Eˣ →* Kˣ) (h : (Matrix (Fin n) (Fin n) E)ˣ)
    (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (hK : IsUnit (transferDet γ)) :
    transferFactor η (adjointConj (embedGLUnit h) γ) (isUnit_transferDet_adjointConj h hK) =
      (η (Units.map Matrix.detMonoidHom h)).val * transferFactor η γ hK := by
  unfold transferFactor
  have hdet_eq : Units.map Matrix.detMonoidHom
      (krylovColUnit (adjointConj (embedGLUnit h) γ) (isUnit_transferDet_adjointConj h hK)) =
      Units.map Matrix.detMonoidHom h * Units.map Matrix.detMonoidHom (krylovColUnit γ hK) :=
    Units.ext (transferDet_and_pairMat_conj h γ).1
  rw [hdet_eq, map_mul, Units.val_mul]
/-- Transfer-factor-weighted orbital value `ω_η(γ) * Φ(γ)`. -/
noncomputable def weightedValue {n : ℕ} {E K : Type*} [CommRing E] [Field K]
    (η : Eˣ →* Kˣ) (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) E → K)
    (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (hK : IsUnit (transferDet γ)) : K :=
  transferFactor η γ hK * Φ γ
/-- Weighted orbital invariance when `Φ(Ad(ι(h)) γ) = η(det h) * Φ(γ)` under `IsQuadChar η`. -/
theorem weightedValue_adjointConj_embedGLUnit {n : ℕ} {E K : Type*} [CommRing E] [Field K]
    {η : Eˣ →* Kˣ} (hη : IsQuadChar η) (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) E → K)
    (h : (Matrix (Fin n) (Fin n) E)ˣ) (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (hK : IsUnit (transferDet γ)) (hΦ : Φ (adjointConj (embedGLUnit h) γ) =
      (η (Units.map Matrix.detMonoidHom h)).val * Φ γ) :
    weightedValue η Φ (adjointConj (embedGLUnit h) γ) (isUnit_transferDet_adjointConj h hK) =
      weightedValue η Φ γ hK := by
  unfold weightedValue
  rw [transferFactor_adjointConj_embedGLUnit η h γ hK, hΦ]
  have hsq : (η (Units.map Matrix.detMonoidHom h)).val *
      (η (Units.map Matrix.detMonoidHom h)).val = 1 := by
    rw [← Units.val_mul, hη, Units.val_one]
  linear_combination (transferFactor η γ hK * Φ γ) * hsq
/-- Concrete rational quadratic sign character `ℚˣ →* ℚˣ` sending positive units to `1`. -/
noncomputable def ratSignHom : ℚˣ →* ℚˣ where
  toFun u := if (0 : ℚ) < u.val then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    apply Units.ext
    rcases lt_trichotomy 0 u.val with hu | hu | hu
    · rcases lt_trichotomy 0 v.val with hv | hv | hv
      · simp [Units.val_mul, hu, hv, mul_pos hu hv]
      · exact False.elim (Units.ne_zero v hv.symm)
      · simp [Units.val_mul, hu, not_lt.mpr (le_of_lt hv),
          not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hu hv))]
    · exact False.elim (Units.ne_zero u hu.symm)
    · have hnu : ¬ (0 : ℚ) < u.val := not_lt.mpr (le_of_lt hu)
      rcases lt_trichotomy 0 v.val with hv | hv | hv
      · simp [Units.val_mul, hnu, hv, not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hu hv))]
      · exact False.elim (Units.ne_zero v hv.symm)
      · simp [Units.val_mul, hnu, not_lt.mpr (le_of_lt hv), mul_pos_of_neg_of_neg hu hv]
/-- `ratSignHom` is a genuine quadratic character taking `-1` on `-1 : ℚˣ`. -/
theorem ratSignHom_isQuadChar_and_neg_one :
    IsQuadChar ratSignHom ∧ (ratSignHom (-1 : ℚˣ)).val = -1 := by
  refine ⟨fun u => ?_, by norm_num [ratSignHom]⟩
  unfold ratSignHom
  dsimp
  by_cases h : (0 : ℚ) < u.val
  · simp [h]
  · simp [h]
/-! ### 6. Rank-Three Complex and Rational Realizations and Sharpness -/
private theorem fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := fun i => by
  fin_cases i
  · exact h0
  · exact h1
private theorem fin2_mat_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B :=
  Matrix.ext (fin2_forall (fin2_forall h00 h01) (fin2_forall h10 h11))
/-- Real `2 × 2` coordinate-swap reflection matrix over `ℂ`. -/
def swapReflMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = j then 0 else 1
/-- `swapReflMat` bundled as a `GL_2(ℂ)` unit. -/
def swapReflUnit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  let h : swapReflMat * swapReflMat = 1 := Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by simp [swapReflMat, Matrix.mul_apply, Fin.sum_univ_two],
      by simp [swapReflMat, Matrix.mul_apply, Fin.sum_univ_two]⟩,
     Fin.forall_fin_two.mpr ⟨by simp [swapReflMat, Matrix.mul_apply, Fin.sum_univ_two],
      by simp [swapReflMat, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
  ⟨swapReflMat, swapReflMat, h, h⟩
/-- `swapReflMat` lies in `GL_2(ℝ) ∩ U(I₂)` and has determinant `-1`. -/
theorem swapReflMat_properties : IsBaseFixed swapReflMat ∧
      IsHermUnitary (1 : Matrix (Fin 2) (Fin 2) ℂ) swapReflMat ∧ swapReflMat.det = -1 := by
  have hct : swapReflMat.conjTranspose = swapReflMat :=
    fin2_mat_ext (by simp [swapReflMat]) (by simp [swapReflMat])
      (by simp [swapReflMat]) (by simp [swapReflMat])
  have hdet : swapReflMat.det = -1 := by
    rw [Matrix.det_fin_two]
    norm_num [swapReflMat]
  refine ⟨?_, ?_, hdet⟩
  · rw [IsBaseFixed, entryStar, hct]
    exact fin2_mat_ext rfl rfl rfl rfl
  · unfold IsHermUnitary
    rw [hct, mul_one]
    exact swapReflUnit.val_inv
/-- Explicit `3 × 3` matrix over `ℂ` lying simultaneously in `S₃(ℂ/ℝ)` and compact `U(I₃)`. -/
noncomputable def compactSymMat : Matrix (Fin 3) (Fin 3) ℂ := borderMat ((3 + 4 * Complex.I) / 9)
    (fun j => if j = 0 then -4 * Complex.I / 9 else (6 - 2 * Complex.I) / 9)
    (fun i => if i = 0 then -4 * Complex.I / 9 else (6 - 2 * Complex.I) / 9) (Matrix.of fun i j =>
      if i = 0 then if j = 0 then (-3 + 4 * Complex.I) / 9 else (6 + 2 * Complex.I) / 9
      else if j = 0 then (6 + 2 * Complex.I) / 9 else Complex.I / 9)
/-- Explicit `3 × 3` matrix over `ℂ` lying simultaneously in `S₃(ℂ/ℝ)` and split `U(I_{2,1})`. -/
noncomputable def splitSymMat : Matrix (Fin 3) (Fin 3) ℂ := borderMat ((5 - 2 * Complex.I) / 2)
    (fun j => if j = 0 then -2 + Complex.I else (-1 + 2 * Complex.I) / 2)
    (fun i => if i = 0 then 2 - Complex.I else (1 - 2 * Complex.I) / 2) (Matrix.of fun i j =>
      if i = 0 then if j = 0 then -2 + Complex.I else Complex.I
      else if j = 0 then Complex.I else (-1 + 2 * Complex.I) / 2)
private theorem complex_eq_of_parts {z w : ℂ} (h : z.re = w.re ∧ z.im = w.im) : z = w :=
  Complex.ext h.1 h.2
private theorem complex_vec2_eq {u w : Fin 2 → ℂ}
    (h0 : (u 0).re = (w 0).re ∧ (u 0).im = (w 0).im)
    (h1 : (u 1).re = (w 1).re ∧ (u 1).im = (w 1).im) : u = w :=
  funext (fin2_forall (complex_eq_of_parts h0) (complex_eq_of_parts h1))
private theorem complex_mat2_eq {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : (A 0 0).re = (B 0 0).re ∧ (A 0 0).im = (B 0 0).im)
    (h01 : (A 0 1).re = (B 0 1).re ∧ (A 0 1).im = (B 0 1).im)
    (h10 : (A 1 0).re = (B 1 0).re ∧ (A 1 0).im = (B 1 0).im)
    (h11 : (A 1 1).re = (B 1 1).re ∧ (A 1 1).im = (B 1 1).im) : A = B :=
  fin2_mat_ext (complex_eq_of_parts h00) (complex_eq_of_parts h01)
    (complex_eq_of_parts h10) (complex_eq_of_parts h11)
/-- `compactSymMat` lies in `S₃(ℂ/ℝ) ∩ U(3)`, is regular semisimple, and flips `Δ` sign. -/
theorem compactSymMat_realization : IsSymmetricElem compactSymMat ∧
      IsHermUnitary (sectorHermGram true (1 : Matrix (Fin 2) (Fin 2) ℂ)) compactSymMat ∧
        IsRegSemisimple compactSymMat ∧
          transferDet (adjointConj (embedGLUnit swapReflUnit) compactSymMat) = (16 / 27 : ℂ) := by
  have hsym : compactSymMat * entryStar compactSymMat = 1 := by
    rw [compactSymMat, entryStar_borderMat, borderMat_mul, ← borderMat_one, borderMat_eq_iff]
    refine ⟨complex_eq_of_parts (by norm_num [dotProduct, Fin.sum_univ_two, map_ofNat,
      Complex.conj_I]), complex_vec2_eq ?_ ?_, complex_vec2_eq ?_ ?_, complex_mat2_eq ?_ ?_ ?_ ?_⟩
    · norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
  have htr : compactSymMat.conjTranspose = entryStar compactSymMat := by
    rw [compactSymMat, conjTranspose_borderMat, entryStar_borderMat, borderMat_eq_iff]
    exact ⟨rfl, rfl, rfl, fin2_mat_ext rfl (by simp) (by simp) rfl⟩
  have hU : IsHermUnitary (sectorHermGram true (1 : Matrix (Fin 2) (Fin 2) ℂ)) compactSymMat := by
    unfold IsHermUnitary sectorHermGram hermitianGram
    rw [sectorSign_true, borderMat_one, mul_one, htr]
    exact left_inv_of_right_inv hsym
  have hdetC : transferDet compactSymMat = -(16 / 27 : ℂ) := by
    rw [transferDet, Matrix.det_fin_two]
    exact complex_eq_of_parts (by
      norm_num [compactSymMat, krylovCols_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hdetR : (krylovRows (rowVec compactSymMat) (coreBlock compactSymMat)).det =
      -(16 / 27 : ℂ) := by
    rw [Matrix.det_fin_two]
    exact complex_eq_of_parts (by
      norm_num [compactSymMat, krylovRows_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two])
  have hne0 : (-(16 / 27 : ℂ)) ≠ 0 := by norm_num
  have hC_unit : IsUnit (transferDet compactSymMat) := hdetC.symm ▸ hne0.isUnit
  refine ⟨hsym, hU, ⟨hC_unit, hdetR.symm ▸ hne0.isUnit⟩, ?_⟩
  rw [(transferDet_and_pairMat_conj swapReflUnit compactSymMat).1, hdetC]
  change swapReflMat.det * -(16 / 27 : ℂ) = 16 / 27
  rw [swapReflMat_properties.2.2]
  ring
/-- `splitSymMat` lies in `S₃(ℂ/ℝ) ∩ U(2, 1)`, with `Δ = 3` and regular semisimplicity. -/
theorem splitSymMat_realization : IsSymmetricElem splitSymMat ∧
      IsHermUnitary (sectorHermGram false (1 : Matrix (Fin 2) (Fin 2) ℂ)) splitSymMat ∧
        transferDet splitSymMat = 3 ∧ IsRegSemisimple splitSymMat := by
  have hsym : splitSymMat * entryStar splitSymMat = 1 := by
    rw [splitSymMat, entryStar_borderMat, borderMat_mul, ← borderMat_one, borderMat_eq_iff]
    refine ⟨complex_eq_of_parts (by norm_num [dotProduct, Fin.sum_univ_two, map_ofNat,
      Complex.conj_I]), complex_vec2_eq ?_ ?_, complex_vec2_eq ?_ ?_, complex_mat2_eq ?_ ?_ ?_ ?_⟩
    · norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
  have hU : IsHermUnitary (sectorHermGram false (1 : Matrix (Fin 2) (Fin 2) ℂ)) splitSymMat := by
    unfold IsHermUnitary sectorHermGram hermitianGram
    rw [sectorSign_false]
    have hct : splitSymMat.conjTranspose * borderMat (-1 : ℂ) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        borderMat (-1 : ℂ) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) * entryStar splitSymMat := by
      rw [splitSymMat, conjTranspose_borderMat, entryStar_borderMat,
        borderMat_mul, borderMat_mul, borderMat_eq_iff]
      refine ⟨by simp [dotProduct], complex_vec2_eq ?_ ?_, complex_vec2_eq ?_ ?_,
        fin2_mat_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])⟩
      · norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
      · norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
      · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
      · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_I]
    rw [hct, mul_assoc, left_inv_of_right_inv hsym, mul_one]
  have hdetC : transferDet splitSymMat = (3 : ℂ) := by
    rw [transferDet, Matrix.det_fin_two]
    exact complex_eq_of_parts (by
      norm_num [splitSymMat, krylovCols_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hdetR : (krylovRows (rowVec splitSymMat) (coreBlock splitSymMat)).det = (3 : ℂ) := by
    rw [Matrix.det_fin_two]
    exact complex_eq_of_parts (by
      norm_num [splitSymMat, krylovRows_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two])
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have hC_unit : IsUnit (transferDet splitSymMat) := hdetC.symm ▸ h3.isUnit
  exact ⟨hsym, hU, hdetC, ⟨hC_unit, hdetR.symm ▸ h3.isUnit⟩⟩
/-- Concrete regular semisimple `3 × 3` bordered matrix over `ℚ` with unit Krylov determinants. -/
def ratBorderMat : Matrix (Fin 3) (Fin 3) ℚ :=
  borderMat 1 (fun j => if j = 0 then 1 else 0) (fun i => if i = 0 then 1 else 0)
    (Matrix.of fun i j => if i = j then 0 else 1)
/-- Concrete rational reflection `diag(-1, 1)` bundled as a `GL_2(ℚ)` unit. -/
def ratReflUnit : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  let R : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if i = 0 then (if j = 0 then -1 else 0) else (if j = 0 then 0 else 1)
  let h : R * R = 1 := Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by norm_num [R, Matrix.mul_apply, Fin.sum_univ_two],
      by norm_num [R, Matrix.mul_apply, Fin.sum_univ_two]⟩,
     Fin.forall_fin_two.mpr ⟨by norm_num [R, Matrix.mul_apply, Fin.sum_univ_two],
      by norm_num [R, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
  ⟨R, R, h, h⟩
private theorem ratReflUnit_det : Units.map Matrix.detMonoidHom ratReflUnit = (-1 : ℚˣ) := by
  apply Units.ext
  change ratReflUnit.val.det = -1
  rw [Matrix.det_fin_two]
  norm_num [ratReflUnit]
/-- `ratBorderMat` is regular semisimple with `ω_η = +1` flipping to `-1` under `ratReflUnit`. -/
theorem ratBorderMat_transferFactor_flip : ∃ hK : IsUnit (transferDet ratBorderMat),
      IsRegSemisimple ratBorderMat ∧ transferFactor ratSignHom ratBorderMat hK = 1 ∧
        transferFactor ratSignHom (adjointConj (embedGLUnit ratReflUnit) ratBorderMat)
          (isUnit_transferDet_adjointConj ratReflUnit hK) = -1 := by
  have hdetC : transferDet ratBorderMat = 1 := by
    unfold transferDet
    rw [Matrix.det_fin_two]
    norm_num [ratBorderMat, krylovCols_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdetR : (krylovRows (rowVec ratBorderMat) (coreBlock ratBorderMat)).det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [ratBorderMat, krylovRows_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hK : IsUnit (transferDet ratBorderMat) := hdetC.symm ▸ isUnit_one
  have hu1 : Units.map Matrix.detMonoidHom (krylovColUnit ratBorderMat hK) = (1 : ℚˣ) :=
    Units.ext hdetC
  have htf1 : transferFactor ratSignHom ratBorderMat hK = 1 := by
    unfold transferFactor
    rw [hu1, map_one, Units.val_one]
  refine ⟨hK, ⟨hK, hdetR.symm ▸ isUnit_one⟩, htf1, ?_⟩
  rw [transferFactor_adjointConj_embedGLUnit ratSignHom ratReflUnit ratBorderMat hK,
    ratReflUnit_det, ratSignHom_isQuadChar_and_neg_one.2, htf1, mul_one]
/-- Sharpness of regular semisimplicity: at the singular Krylov locus (`Δ(1) = 0`), distinct
`GL₂(ℝ)` units (`1` and `swapReflUnit`) both fix `1 ∈ S₃`, violating unique conjugator rigidity. -/
theorem singularKrylov_sharp : transferDet (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 ∧ swapReflUnit ≠ 1 ∧
      adjointConj (embedGLUnit swapReflUnit) (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 ∧
        ¬ (∃! u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
            adjointConj (embedGLUnit u) (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1) := by
  have hdet0 : transferDet (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by
    rw [← borderMat_one]
    unfold transferDet
    rw [Matrix.det_fin_two]
    simp [krylovCols_apply, Matrix.mulVec, dotProduct]
  have hne : swapReflUnit ≠ 1 := by
    intro h
    have hval : swapReflMat = (1 : Matrix (Fin 2) (Fin 2) ℂ) := congr_arg Units.val h
    have h01 := congr_fun (congr_fun hval 0) 1
    norm_num [swapReflMat] at h01
  have hconj : adjointConj (embedGLUnit swapReflUnit) (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
    unfold adjointConj
    rw [mul_one, (embedGLUnit swapReflUnit).val_inv]
  refine ⟨hdet0, hne, hconj, ?_⟩
  rintro ⟨u, _, huniq⟩
  have h1 : adjointConj (embedGLUnit (1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ))
      (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
    rw [(embedGLUnit_one_and_mul swapReflUnit swapReflUnit).1, adjointConj_one]
  exact hne ((huniq swapReflUnit hconj).trans (huniq 1 h1).symm)
/-- Sharpness of the quadratic transfer factor over `ℚ`: under `ratReflUnit` (`η(det h) = -1`),
any nonvanishing `η`-twisted `Φ` preserves `weightedValue` while `Φ` itself flips sign. -/
theorem untwistedFactor_sharp (Φ : Matrix (Fin 3) (Fin 3) ℚ → ℚ) (hΦ_nz : Φ ratBorderMat ≠ 0)
    (hΦ_tw : Φ (adjointConj (embedGLUnit ratReflUnit) ratBorderMat) =
      (ratSignHom (Units.map Matrix.detMonoidHom ratReflUnit)).val * Φ ratBorderMat) :
    (∃ hK : IsUnit (transferDet ratBorderMat),
      weightedValue ratSignHom Φ (adjointConj (embedGLUnit ratReflUnit) ratBorderMat)
        (isUnit_transferDet_adjointConj ratReflUnit hK) =
        weightedValue ratSignHom Φ ratBorderMat hK) ∧
      Φ (adjointConj (embedGLUnit ratReflUnit) ratBorderMat) = -Φ ratBorderMat ∧
        Φ (adjointConj (embedGLUnit ratReflUnit) ratBorderMat) ≠ Φ ratBorderMat := by
  rcases ratBorderMat_transferFactor_flip with ⟨hK, _, _, _⟩
  have hflip : Φ (adjointConj (embedGLUnit ratReflUnit) ratBorderMat) = -Φ ratBorderMat := by
    rw [hΦ_tw, ratReflUnit_det, ratSignHom_isQuadChar_and_neg_one.2, neg_one_mul]
  refine ⟨⟨hK, weightedValue_adjointConj_embedGLUnit ratSignHom_isQuadChar_and_neg_one.1
    Φ ratReflUnit ratBorderMat hK hΦ_tw⟩, hflip, ?_⟩
  rw [hflip]
  intro heq
  have h2 : (2 : ℚ) * Φ ratBorderMat = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp h2 with h20 | hz
  · norm_num at h20
  · exact hΦ_nz hz
/-- Sharpness of `[CharZero]` (`2 ≠ 0`) for pure-inner sectors: over `ZMod 2`, `+1 = -1`
identifies `sectorSign true` with `sectorSign false` and collapses `sectorHermGram`. -/
theorem charTwoSign_sharp {n : ℕ} (J₀ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (sectorSign true : ZMod 2) = (sectorSign false : ZMod 2) ∧
      sectorHermGram true J₀ = sectorHermGram false J₀ := by
  have hsign : (sectorSign true : ZMod 2) = (sectorSign false : ZMod 2) := by decide
  refine ⟨hsign, ?_⟩
  unfold sectorHermGram
  rw [hsign]
end NumberTheory.Automorphic.JacquetRallisBiject
