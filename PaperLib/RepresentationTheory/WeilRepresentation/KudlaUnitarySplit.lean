module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Kudla Metaplectic Splitting and Perrin-Rao Cocycle for Unitary Dual Pairs
Pulling back the Weil cover along `ι_W : U(V) → Sp_{2mn}(F)` yields the Perrin-Rao 2-cocycle `c_W`
governed by Cayley rank `j(g)`, Leray-Wall defect `d(g₁, g₂)`, Hasse sign `ε_v(W)`, Weil phase
`λ_v`, and Hilbert 90. Kudla (Israel J. Math. 87, 1994, Thm. 3.1) split `c_W` via `β_{W, χ_v}`, and
Harris-Kudla-Sweet (J. Reine Angew. Math. 483, 1996, §1) proved Witt shifts and theta dichotomy. -/
@[expose] public section
noncomputable section
open scoped Kronecker Matrix
namespace RepresentationTheory.WeilRepresentation.KudlaUnitarySplit
/-! ### 1. Quadratic Involution, `σ`-Hermitian Forms, and Unitary Group `U(V)` -/
/-- The `σ`-conjugate transpose `(A^†)_{j, i} = σ(A_{i, j})` of a matrix over `E`. -/
def sigmaConjTranspose {ι κ E : Type*} [CommRing E] (σ : E →+* E) (A : Matrix ι κ E) :
    Matrix κ ι E := A.transpose.map σ
/-- Entrywise formula for `sigmaConjTranspose`. -/
@[scoped simp] theorem sigmaConjTranspose_apply {ι κ E : Type*} [CommRing E] (σ : E →+* E)
    (A : Matrix ι κ E) (j : κ) (i : ι) : sigmaConjTranspose σ A j i = σ (A i j) := rfl
/-- `sigmaConjTranspose` fixes the identity matrix. -/
@[scoped simp] theorem sigmaConjTranspose_one {ι E : Type*} [DecidableEq ι] [CommRing E]
    (σ : E →+* E) : sigmaConjTranspose σ (1 : Matrix ι ι E) = 1 := Matrix.ext fun j i =>
  (eq_or_ne j i).elim (fun h => h ▸ by simp [sigmaConjTranspose]) fun h => by
    rw [sigmaConjTranspose_apply, Matrix.one_apply_ne h.symm, Matrix.one_apply_ne h, map_zero]
private theorem sigmaConjTranspose_neg {ι κ E : Type*} [CommRing E] (σ : E →+* E) (A : Matrix ι κ
    E) : sigmaConjTranspose σ (-A) = -sigmaConjTranspose σ A := Matrix.ext fun _ _ => map_neg σ _
private theorem sigmaConjTranspose_sub {ι κ E : Type*} [CommRing E] (σ : E →+* E) (A B : Matrix ι κ
    E) : sigmaConjTranspose σ (A - B) = sigmaConjTranspose σ A - sigmaConjTranspose σ B :=
  Matrix.ext fun _ _ => map_sub σ _ _
/-- `sigmaConjTranspose` reverses matrix multiplication over a commutative ring. -/
@[scoped simp] theorem sigmaConjTranspose_mul {ι κ μ E : Type*} [Fintype κ] [CommRing E] (σ : E →+*
    E) (A : Matrix ι κ E) (B : Matrix κ μ E) : sigmaConjTranspose σ (A * B) = sigmaConjTranspose σ
    B * sigmaConjTranspose σ A :=
  Matrix.ext fun _ _ => by simp [sigmaConjTranspose, Matrix.mul_apply, map_sum, mul_comm]
/-- When `σ` is involutive, `sigmaConjTranspose σ` is an involution on matrices. -/
theorem sigmaConjTranspose_involutive {ι κ E : Type*} [CommRing E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (A : Matrix ι κ E) :
    sigmaConjTranspose σ (sigmaConjTranspose σ A) = A := Matrix.ext fun i j => hσ (A i j)
/-- The determinant of `sigmaConjTranspose σ A` equals `σ A.det`. -/
@[scoped simp] theorem det_sigmaConjTranspose {ι E : Type*} [Fintype ι] [DecidableEq ι] [CommRing
    E] (σ : E →+* E) (A : Matrix ι ι E) : (sigmaConjTranspose σ A).det = σ A.det := by
  change ((RingHom.mapMatrix σ) A.transpose).det = σ A.det
  rw [← RingHom.map_det σ A.transpose, Matrix.det_transpose]
/-- Predicate that `H` is `σ`-Hermitian (`H^† = H`). -/
def IsSigmaHermitian {m : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin m) (Fin m) E) : Prop := sigmaConjTranspose σ H = H
/-- Predicate that `g ∈ M_ι(E)` preserves the form `H` (`g^† H g = H`). -/
def MemUnitary {ι E : Type*} [Fintype ι] [CommRing E] (σ : E →+* E) (H g : Matrix ι ι E) : Prop :=
  sigmaConjTranspose σ g * H * g = H
/-- Both `1` and `-1` belong to `MemUnitary σ H`. -/
theorem memUnitary_one_and_neg_one {ι E : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] (σ : E
    →+* E) (H : Matrix ι ι E) : MemUnitary σ H 1 ∧ MemUnitary σ H (-1) :=
  ⟨by simp [MemUnitary], by simp [MemUnitary, sigmaConjTranspose_neg]⟩
/-- `MemUnitary σ H` is closed under matrix multiplication. -/
theorem memUnitary_mul {ι E : Type*} [Fintype ι] [CommRing E] (σ : E →+* E) {H g₁ g₂ : Matrix ι ι
    E} (hg₁ : MemUnitary σ H g₁) (hg₂ : MemUnitary σ H g₂) : MemUnitary σ H (g₁ * g₂) := by
  unfold MemUnitary at hg₁ hg₂ ⊢
  rw [show sigmaConjTranspose σ (g₁ * g₂) * H * (g₁ * g₂) =
    sigmaConjTranspose σ g₂ * (sigmaConjTranspose σ g₁ * H * g₁) * g₂ by
      rw [sigmaConjTranspose_mul]
      simp [Matrix.mul_assoc], hg₁, hg₂]
/-- Every `g` preserving a nonsingular `H` satisfies `g.det * σ g.det = 1` and `IsUnit g.det`. -/
theorem det_mul_sigma_det_eq_one {ι E : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] (σ : E →+*
    E) {H g : Matrix ι ι E} (hH : IsUnit H.det) (hg : MemUnitary σ H g) : g.det * σ g.det = 1 ∧
    IsUnit g.det := by
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, det_sigmaConjTranspose] at hdet
  have h1 : g.det * σ g.det = 1 := hH.mul_right_cancel (by linear_combination hdet)
  exact ⟨h1, IsUnit.of_mul_eq_one (σ g.det) h1⟩
/-- `MemUnitary σ H` is closed under nonsingular matrix inversion when `IsUnit g.det`. -/
theorem memUnitary_nonsing_inv {ι E : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] (σ : E →+* E)
    {H g : Matrix ι ι E} (hg : MemUnitary σ H g) (hu : IsUnit g.det) : MemUnitary σ H g⁻¹ := by
  have hleft : sigmaConjTranspose σ g⁻¹ * sigmaConjTranspose σ g = 1 := by
    rw [← sigmaConjTranspose_mul, Matrix.mul_nonsing_inv g hu, sigmaConjTranspose_one]
  unfold MemUnitary at hg ⊢
  rw [show sigmaConjTranspose σ g⁻¹ * H * g⁻¹ =
    (sigmaConjTranspose σ g⁻¹ * sigmaConjTranspose σ g) * H * (g * g⁻¹) by
      nth_rw 1 [← hg]
      simp [Matrix.mul_assoc], hleft, Matrix.mul_nonsing_inv g hu, one_mul, mul_one]
/-- Relative norm-1 determinant law: `N_{E/F}(det_E g) = 1` for nonsingular `H`. -/
theorem relative_norm_det_eq_one {F E : Type*} [CommRing F] [CommRing E] (ι : F →+* E) (σ : E →+*
    E) (normEF : E →* F) (hι : Function.Injective ι) (hnorm : ∀ z : E, ι (normEF z) = z * σ z) {m :
    ℕ} {H g : Matrix (Fin m) (Fin m) E} (hH : IsUnit H.det) (hg : MemUnitary σ H g) : normEF g.det
    = 1 := hι (by rw [hnorm g.det, map_one, (det_mul_sigma_det_eq_one σ hH hg).1])
/-! ### 2. Symplectic Restriction Block-Matrix Embedding `ι_W` for Dual Pairs -/
/-- Pure-data Gram pair over `F` defining `(U(V), U(W))` over `QuadraticAlgebra F discParam 0`. -/
structure DualUnitaryPair (F : Type*) (m n : ℕ) where
  /-- Quadratic parameter `d ∈ F` with `ω² = d` in `QuadraticAlgebra F d 0`. -/
  discParam : F
  /-- Symmetric Gram matrix `H₀ ∈ M_m(F)` inducing the `star`-Hermitian form on `E^m`. -/
  hermGram : Matrix (Fin m) (Fin m) F
  /-- Symmetric Gram matrix `S₀ ∈ M_n(F)` inducing the `star`-skew-Hermitian form `ω • S₀`. -/
  skewGram : Matrix (Fin n) (Fin n) F
/-- Induced `E`-valued Hermitian Gram matrix `H = H₀.map C` on `E^m`. -/
def hermFormE {F : Type*} [CommRing F] {m n : ℕ} (P : DualUnitaryPair F m n) :
    Matrix (Fin m) (Fin m) (QuadraticAlgebra F P.discParam 0) := P.hermGram.map QuadraticAlgebra.C
/-- Tensor product symmetric `F`-Gram matrix `H₀ ⊗ₖ S₀` on `Fin m × Fin n`. -/
def tensorGram {F : Type*} [CommRing F] {m n : ℕ} (P : DualUnitaryPair F m n) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) F := P.hermGram ⊗ₖ P.skewGram
/-- When `P.hermGram` is symmetric, `hermFormE P` is `star`-Hermitian. -/
theorem isSigmaHermitian_hermFormE {F : Type*} [CommRing F] {m n : ℕ} (P : DualUnitaryPair F m n)
    (hH : P.hermGram.transpose = P.hermGram) : IsSigmaHermitian (starRingEnd (QuadraticAlgebra F
    P.discParam 0)) (hermFormE P) :=
  Matrix.ext fun i j => QuadraticAlgebra.ext
    (by simpa [sigmaConjTranspose, hermFormE, starRingEnd_apply, QuadraticAlgebra.re_star,
      ← QuadraticAlgebra.C_eq_algebraMap] using congrFun (congrFun hH i) j)
    (by simp [sigmaConjTranspose, hermFormE, starRingEnd_apply, QuadraticAlgebra.im_star])
/-- Standard skew-symmetric Darboux matrix `Matrix.fromBlocks 0 1 (-1) 0` on `ι ⊕ ι`. -/
def stdSymplecticForm (ι F : Type*) [DecidableEq ι] [CommRing F] : Matrix (ι ⊕ ι) (ι ⊕ ι) F :=
  Matrix.fromBlocks 0 1 (-1) 0
/-- Skew-symmetry `(stdSymplecticForm ι F)ᵀ = -stdSymplecticForm ι F`. -/
@[scoped simp] theorem stdSymplecticForm_transpose (ι F : Type*) [DecidableEq ι] [CommRing F] :
    (stdSymplecticForm ι F).transpose = -stdSymplecticForm ι F := by
  rw [stdSymplecticForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp
/-- Predicate that `M ∈ M_{2k}(F)` preserves `stdSymplecticForm ι F` (`Mᵀ J M = J`). -/
def MemSymplectic {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] (M : Matrix (ι ⊕ ι) (ι ⊕
    ι) F) : Prop := M.transpose * stdSymplecticForm ι F * M = stdSymplecticForm ι F
/-- Darboux `2 × 2` block-matrix representation of `G ∈ M_ι(QuadraticAlgebra F d 0)`. -/
def darbouxBlock {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] (d : F) (Q : Matrix ι ι F)
    (G : Matrix ι ι (QuadraticAlgebra F d 0)) : Matrix (ι ⊕ ι) (ι ⊕ ι) F :=
  Matrix.fromBlocks (G.map QuadraticAlgebra.re) (d • (G.map QuadraticAlgebra.im * Q⁻¹))
    (Q * G.map QuadraticAlgebra.im) (Q * G.map QuadraticAlgebra.re * Q⁻¹)
private theorem map_re_mul {ι F : Type*} [Fintype ι] [CommRing F] (d : F) (G₁ G₂ : Matrix ι ι
    (QuadraticAlgebra F d 0)) : (G₁ * G₂).map QuadraticAlgebra.re = G₁.map QuadraticAlgebra.re *
    G₂.map QuadraticAlgebra.re + d • (G₁.map QuadraticAlgebra.im * G₂.map QuadraticAlgebra.im) :=
  Matrix.ext fun i j => by
    let f : QuadraticAlgebra F d 0 →+ F := ⟨⟨QuadraticAlgebra.re, rfl⟩, fun _ _ => rfl⟩
    change f (∑ k, G₁ i k * G₂ k j) = _
    rw [map_sum]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      change (G₁ i k * G₂ k j).re = _
      rw [QuadraticAlgebra.re_mul]
      ring
private theorem map_im_mul {ι F : Type*} [Fintype ι] [CommRing F] (d : F) (G₁ G₂ : Matrix ι ι
    (QuadraticAlgebra F d 0)) : (G₁ * G₂).map QuadraticAlgebra.im = G₁.map QuadraticAlgebra.re *
    G₂.map QuadraticAlgebra.im + G₁.map QuadraticAlgebra.im * G₂.map QuadraticAlgebra.re :=
  Matrix.ext fun i j => by
    let f : QuadraticAlgebra F d 0 →+ F := ⟨⟨QuadraticAlgebra.im, rfl⟩, fun _ _ => rfl⟩
    change f (∑ k, G₁ i k * G₂ k j) = _
    rw [map_sum]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      change (G₁ i k * G₂ k j).im = _
      rw [QuadraticAlgebra.im_mul]
      ring
/-- `darbouxBlock` maps `1` to `1` whenever `IsUnit Q.det`. -/
theorem darbouxBlock_one {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] (d : F) {Q : Matrix
    ι ι F} (hQ : IsUnit Q.det) : darbouxBlock d Q 1 = 1 := by
  rw [darbouxBlock, show (1 : Matrix ι ι (QuadraticAlgebra F d 0)).map QuadraticAlgebra.re = 1 from
      Matrix.ext fun i j => (eq_or_ne i j).elim (fun h => h ▸ by simp [QuadraticAlgebra.re_one])
        fun h => by simp [Matrix.one_apply_ne h],
    show (1 : Matrix ι ι (QuadraticAlgebra F d 0)).map QuadraticAlgebra.im = 0 from
      Matrix.ext fun i j => (eq_or_ne i j).elim (fun h => h ▸ by simp [QuadraticAlgebra.im_one])
        fun h => by simp [Matrix.one_apply_ne h],
    zero_mul, smul_zero, mul_zero, mul_one, Matrix.mul_nonsing_inv Q hQ, Matrix.fromBlocks_one]
private theorem darbouxBlock_mul {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] (d : F) {Q
    : Matrix ι ι F} (hQ : IsUnit Q.det) (G₁ G₂ : Matrix ι ι (QuadraticAlgebra F d 0)) :
    darbouxBlock d Q (G₁ * G₂) = darbouxBlock d Q G₁ * darbouxBlock d Q G₂ := by
  have hc : ∀ X Y : Matrix ι ι F, X * Q⁻¹ * (Q * Y) = X * Y := fun X Y => by
    rw [Matrix.mul_assoc X Q⁻¹, ← Matrix.mul_assoc Q⁻¹ Q Y, Matrix.nonsing_inv_mul Q hQ, one_mul]
  rw [darbouxBlock, darbouxBlock, darbouxBlock, Matrix.fromBlocks_multiply, map_re_mul, map_im_mul]
  congr 1
  · rw [smul_mul_assoc, hc]
  · rw [Matrix.add_mul, smul_add, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc Q (G₂.map
      QuadraticAlgebra.re) Q⁻¹, hc, Matrix.mul_assoc (G₁.map QuadraticAlgebra.re), Matrix.mul_assoc
      (G₁.map QuadraticAlgebra.im)]
  · rw [Matrix.mul_add, add_comm, hc, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [Matrix.mul_add, Matrix.add_mul, add_comm]
    congr 1
    · rw [mul_smul_comm, smul_mul_assoc]
      simp [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc Q (G₂.map QuadraticAlgebra.re) Q⁻¹, hc]
      simp [Matrix.mul_assoc]
private theorem darbouxBlock_memSymplectic {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]
    (d : F) {Q : Matrix ι ι F} (hQsym : Q.transpose = Q) (hQ : IsUnit Q.det) {G : Matrix ι ι
    (QuadraticAlgebra F d 0)} (hG : MemUnitary (starRingEnd (QuadraticAlgebra F d 0)) (Q.map
    QuadraticAlgebra.C) G) : MemSymplectic (darbouxBlock d Q G) := by
  let A := G.map QuadraticAlgebra.re
  let B := G.map QuadraticAlgebra.im
  have hR : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ
  have hL : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ
  have hQinvT : (Q⁻¹).transpose = Q⁻¹ := by
    have ht : (Q⁻¹).transpose * Q = 1 := by simpa [hQsym] using congrArg Matrix.transpose hR
    rw [← mul_one (Q⁻¹).transpose, ← hR, ← Matrix.mul_assoc, ht, one_mul]
  have h2 : (Q.map (QuadraticAlgebra.C (a := d) (b := 0))).map QuadraticAlgebra.re = Q := rfl
  have h3 : (Q.map (QuadraticAlgebra.C (a := d) (b := 0))).map QuadraticAlgebra.im = 0 :=
    Matrix.ext fun _ _ => rfl
  have hA : (sigmaConjTranspose (starRingEnd (QuadraticAlgebra F d 0)) G).map QuadraticAlgebra.re =
    A.transpose :=
    Matrix.ext fun i j => by
      simp [sigmaConjTranspose, A, starRingEnd_apply, QuadraticAlgebra.re_star]
  have hB : (sigmaConjTranspose (starRingEnd (QuadraticAlgebra F d 0)) G).map
      QuadraticAlgebra.im = -B.transpose := Matrix.ext fun i j => QuadraticAlgebra.im_star (G j i)
  have h1re := congrArg (fun M => M.map QuadraticAlgebra.re) hG
  rw [map_re_mul, map_re_mul, map_im_mul, h2, h3, hA, hB] at h1re
  have hre : A.transpose * Q * A - d • (B.transpose * Q * B) = Q := by
    simpa [A, B, smul_neg, sub_eq_add_neg, Matrix.mul_assoc] using h1re
  have h1im := congrArg (fun M => M.map QuadraticAlgebra.im) hG
  rw [map_im_mul, map_re_mul, map_im_mul, h2, h3, hA, hB] at h1im
  have him : A.transpose * Q * B = B.transpose * Q * A := eq_of_sub_eq_zero (by
    simpa [A, B, sub_eq_add_neg, Matrix.mul_assoc] using h1im)
  change (Matrix.fromBlocks A (d • (B * Q⁻¹)) (Q * B) (Q * A * Q⁻¹)).transpose * Matrix.fromBlocks
    0 1 (-1) 0 * Matrix.fromBlocks A (d • (B * Q⁻¹)) (Q * B) (Q * A * Q⁻¹) = Matrix.fromBlocks 0 1
    (-1) 0
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_mul, Matrix.transpose_smul, hQsym, hQinvT, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  · rw [← Matrix.mul_assoc A.transpose Q B, him, neg_add_cancel]
  · rw [show -(B.transpose * Q * (d • (B * Q⁻¹))) + A.transpose * (Q * A * Q⁻¹) =
        (A.transpose * Q * A - d • (B.transpose * Q * B)) * Q⁻¹ by
      rw [mul_smul_comm, Matrix.sub_mul, smul_mul_assoc, sub_eq_neg_add]
      simp [Matrix.mul_assoc], hre, hR]
  · rw [show -(Q⁻¹ * (A.transpose * Q) * A) + d • (Q⁻¹ * B.transpose) * (Q * B) =
        -(Q⁻¹ * (A.transpose * Q * A - d • (B.transpose * Q * B))) by
      rw [smul_mul_assoc, Matrix.mul_sub, mul_smul_comm, neg_sub, sub_eq_add_neg, add_comm]
      simp [Matrix.mul_assoc], hre, hL]
  · rw [show -(Q⁻¹ * (A.transpose * Q) * (d • (B * Q⁻¹))) + d • (Q⁻¹ * B.transpose) * (Q * A * Q⁻¹)
        = d • (Q⁻¹ * (B.transpose * Q * A - A.transpose * Q * B) * Q⁻¹) by
      rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul, smul_sub, sub_eq_neg_add]
      simp [Matrix.mul_assoc], him, sub_self, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
/-- Symplectic restriction embedding `ι_W : M_m(E) → M_{2mn}(F)` via `g ⊗ₖ I_n`. -/
def symplecticRestrict {F : Type*} [CommRing F] {m n : ℕ} (P : DualUnitaryPair F m n) (g : Matrix
    (Fin m) (Fin m) (QuadraticAlgebra F P.discParam 0)) : Matrix ((Fin m × Fin n) ⊕ (Fin m × Fin
    n)) ((Fin m × Fin n) ⊕ (Fin m × Fin n)) F :=
  darbouxBlock P.discParam (tensorGram P) (g ⊗ₖ (1 : Matrix (Fin n) (Fin n) _))
private theorem isUnit_det_tensorGram {F : Type*} [CommRing F] {m n : ℕ} (P : DualUnitaryPair F m
    n) (hH : IsUnit P.hermGram.det) (hS : IsUnit P.skewGram.det) : IsUnit (tensorGram P).det := by
  rw [tensorGram, Matrix.det_kronecker]
  exact (hH.pow (Fintype.card (Fin n))).mul (hS.pow (Fintype.card (Fin m)))
/-- `symplecticRestrict` maps `1` to `1` whenever `hermGram` and `skewGram` are nonsingular. -/
theorem symplecticRestrict_one {F : Type*} [CommRing F] {m n : ℕ} (P : DualUnitaryPair F m n) (hH :
    IsUnit P.hermGram.det) (hS : IsUnit P.skewGram.det) : symplecticRestrict P 1 = 1 := by
  rw [symplecticRestrict, Matrix.one_kronecker_one]
  exact darbouxBlock_one P.discParam (isUnit_det_tensorGram P hH hS)
/-- `symplecticRestrict` preserves matrix multiplication when `hermGram`, `skewGram` invert. -/
theorem symplecticRestrict_mul {F : Type*} [CommRing F] {m n : ℕ} (P : DualUnitaryPair F m n) (hH :
    IsUnit P.hermGram.det) (hS : IsUnit P.skewGram.det) (g₁ g₂ : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F P.discParam 0)) : symplecticRestrict P (g₁ * g₂) = symplecticRestrict P g₁
    * symplecticRestrict P g₂ := by
  rw [symplecticRestrict, show (g₁ * g₂) ⊗ₖ (1 : Matrix (Fin n) (Fin n) _) =
    (g₁ ⊗ₖ 1) * (g₂ ⊗ₖ 1) by rw [← Matrix.mul_kronecker_mul, mul_one]]
  exact darbouxBlock_mul P.discParam (isUnit_det_tensorGram P hH hS) (g₁ ⊗ₖ 1) (g₂ ⊗ₖ 1)
/-- `symplecticRestrict P g` preserves `Matrix.fromBlocks 0 1 (-1) 0` on `g ∈ U(V)`. -/
theorem memSymplectic_symplecticRestrict {F : Type*} [CommRing F] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤
    n) (P : DualUnitaryPair F m n) (hHsym : P.hermGram.transpose = P.hermGram) (hSsym :
    P.skewGram.transpose = P.skewGram) (hH : IsUnit P.hermGram.det) (hS : IsUnit P.skewGram.det) {g
    : Matrix (Fin m) (Fin m) (QuadraticAlgebra F P.discParam 0)} (hg : MemUnitary (starRingEnd
    (QuadraticAlgebra F P.discParam 0)) (hermFormE P) g) : MemSymplectic (symplecticRestrict P g)
    := by
  have hQsym : (tensorGram P).transpose = tensorGram P ∧ 1 ≤ m * n :=
    ⟨by simp [tensorGram, ← Matrix.kroneckerMap_transpose, hHsym, hSsym], Nat.mul_le_mul hm hn⟩
  have hmap : (tensorGram P).map (QuadraticAlgebra.C (a := P.discParam) (b := 0)) = hermFormE P ⊗ₖ
      (P.skewGram.map QuadraticAlgebra.C) := Matrix.ext fun _ _ => QuadraticAlgebra.ext
    (by simp [tensorGram, hermFormE, QuadraticAlgebra.re_mul])
    (by simp [tensorGram, hermFormE, QuadraticAlgebra.im_mul])
  have hct : sigmaConjTranspose (starRingEnd (QuadraticAlgebra F P.discParam 0)) (g ⊗ₖ (1 : Matrix
    (Fin n) (Fin n) (QuadraticAlgebra F P.discParam 0))) = sigmaConjTranspose (starRingEnd
    (QuadraticAlgebra F P.discParam 0)) g ⊗ₖ 1 := by
    change (g ⊗ₖ (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra F P.discParam 0)))ᴴ = gᴴ ⊗ₖ 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  refine darbouxBlock_memSymplectic P.discParam hQsym.1 (isUnit_det_tensorGram P hH hS) ?_
  unfold MemUnitary at hg ⊢
  rw [hmap, hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hg, one_mul, mul_one]
/-! ### 3. Cayley Defect Rank `j(g)` and Leray-Wall Rank Defect `d(g₁, g₂)` -/
/-- Cayley rank defect `j(g) = rank_E(g - I_m) ∈ ℕ` of an `m × m` matrix `g`. -/
def cayleyRank {m : ℕ} {E : Type*} [CommRing E] (g : Matrix (Fin m) (Fin m) E) : ℕ := (g - 1).rank
/-- Over a field `E`, the Cayley rank defect satisfies `cayleyRank g ≤ m`. -/
theorem cayleyRank_le_dim {m : ℕ} {E : Type*} [Field E] (g : Matrix (Fin m) (Fin m) E) :
    cayleyRank g ≤ m := Matrix.rank_le_width (g - 1)
/-- `cayleyRank I_m = 0` over any nontrivial commutative ring `E`. -/
@[scoped simp] theorem cayleyRank_one {m : ℕ} {E : Type*} [CommRing E] [Nontrivial E] :
    cayleyRank (1 : Matrix (Fin m) (Fin m) E) = 0 := by simp [cayleyRank]
/-- Over a characteristic-zero field `E`, `cayleyRank (-I_m) = m`. -/
@[scoped simp] theorem cayleyRank_neg_one {m : ℕ} {E : Type*} [Field E] [CharZero E] : cayleyRank
    (-1 : Matrix (Fin m) (Fin m) E) = m := by
  have hsub : (-1 : Matrix (Fin m) (Fin m) E) - 1 = (-2 : E) • 1 := Matrix.ext fun i j =>
    (eq_or_ne i j).elim (fun h => h ▸ by norm_num) fun h => by simp [Matrix.one_apply_ne h]
  rw [cayleyRank, hsub, Matrix.rank_of_det_ne_zero (by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero (Fintype.card (Fin m)) (by norm_num)), Fintype.card_fin]
/-- Subadditivity of Cayley rank: `j(g₁ g₂) ≤ j(g₁) + j(g₂)` over `[Field E]`. -/
theorem cayleyRank_mul_le {m : ℕ} {E : Type*} [Field E] (g₁ g₂ : Matrix (Fin m) (Fin m) E) :
    cayleyRank (g₁ * g₂) ≤ cayleyRank g₁ + cayleyRank g₂ := by
  unfold cayleyRank
  have hadd : ∀ A B : Matrix (Fin m) (Fin m) E, (A + B).rank ≤ A.rank + B.rank := fun A B => by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_cols]
    refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_)) (Nat.le.intro
      (Submodule.finrank_sup_add_finrank_inf_eq _ _))
    rintro _ ⟨j, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨j, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
  rw [show g₁ * g₂ - 1 = (g₁ - 1) * g₂ + (g₂ - 1) by
    rw [Matrix.sub_mul, one_mul, sub_add_sub_cancel]]
  exact le_trans (hadd _ _) (Nat.add_le_add_right (Matrix.rank_mul_le_left (g₁ - 1) g₂) _)
/-- Conjugation invariance of Cayley rank under `GL_m(E)`. -/
theorem cayleyRank_conj_units {m : ℕ} {E : Type*} [Field E] (u : (Matrix (Fin m) (Fin m) E)ˣ) (g :
    Matrix (Fin m) (Fin m) E) : cayleyRank (u.val * g * (u⁻¹).val) = cayleyRank g := by
  rw [cayleyRank, show u.val * g * (u⁻¹).val - 1 = u.val * (g - 1) * (u⁻¹).val by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, u.mul_inv],
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp u⁻¹.isUnit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit),
    cayleyRank]
/-- Orthogonal direct-sum block matrix `g₁ ⊕ g₂` on `Fin (m₁ + m₂)`. -/
def orthSumMatrix {m₁ m₂ : ℕ} {E : Type*} [CommRing E] (g₁ : Matrix (Fin m₁) (Fin m₁) E) (g₂ :
    Matrix (Fin m₂) (Fin m₂) E) : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) E :=
  (Matrix.fromBlocks g₁ 0 0 g₂).reindex finSumFinEquiv finSumFinEquiv
private theorem rank_fromBlocks_diag {ι₁ ι₂ E : Type*} [Fintype ι₁] [Fintype ι₂] [Field E]
    (A : Matrix ι₁ ι₁ E) (D : Matrix ι₂ ι₂ E) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  let f₁ : (ι₁ → E) →ₗ[E] (ι₁ ⊕ ι₂ → E) :=
    ⟨⟨fun v x => Sum.casesOn x v 0, fun _ _ => funext fun x =>
        Sum.casesOn x (fun _ => rfl) fun _ => (add_zero 0).symm⟩,
      fun c _ => funext fun x => Sum.casesOn x (fun _ => rfl) fun _ => (smul_zero c).symm⟩
  let f₂ : (ι₂ → E) →ₗ[E] (ι₁ ⊕ ι₂ → E) :=
    ⟨⟨fun v x => Sum.casesOn x 0 v, fun _ _ => funext fun x =>
        Sum.casesOn x (fun _ => (add_zero 0).symm) fun _ => rfl⟩,
      fun c _ => funext fun x => Sum.casesOn x (fun _ => (smul_zero c).symm) fun _ => rfl⟩
  have hf₁ : Function.Injective f₁ := fun _ _ h => funext fun i => congrFun h (Sum.inl i)
  have hf₂ : Function.Injective f₂ := fun _ _ h => funext fun j => congrFun h (Sum.inr j)
  let S₁ := Submodule.span E (Set.range A.col)
  let S₂ := Submodule.span E (Set.range D.col)
  have he1 : ∀ j₁, (Matrix.fromBlocks A 0 0 D).col (Sum.inl j₁) = f₁ (A.col j₁) :=
    fun _ => funext fun x => Sum.casesOn x (fun _ => rfl) fun _ => rfl
  have he2 : ∀ j₂, (Matrix.fromBlocks A 0 0 D).col (Sum.inr j₂) = f₂ (D.col j₂) :=
    fun _ => funext fun x => Sum.casesOn x (fun _ => rfl) fun _ => rfl
  have hrange : Set.range (Matrix.fromBlocks A 0 0 D).col = f₁ '' Set.range A.col ∪ f₂ '' Set.range
    D.col :=
    Set.ext fun _ => by simp [Set.mem_range, Set.mem_image, Sum.exists, he1, he2]
  have hdisj : Disjoint (S₁.map f₁) (S₂.map f₂) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, hv⟩
    exact funext fun x => Sum.casesOn x (fun i => (congrFun hv (Sum.inl i)).symm) fun _ => rfl
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (S₁.map f₁) (S₂.map f₂)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  rw [hrange, Submodule.span_union, ← Submodule.map_span, ← Submodule.map_span, hsup,
    (S₁.equivMapOfInjective f₁ hf₁).symm.finrank_eq, (S₂.equivMapOfInjective f₂
    hf₂).symm.finrank_eq]
/-- Orthogonal-sum additivity of Cayley rank: `j(g₁ ⊕ g₂) = j(g₁) + j(g₂)` over `[Field E]`. -/
theorem cayleyRank_orthSum {m₁ m₂ : ℕ} {E : Type*} [Field E] (g₁ : Matrix (Fin m₁) (Fin m₁) E) (g₂
    : Matrix (Fin m₂) (Fin m₂) E) : cayleyRank (orthSumMatrix g₁ g₂) = cayleyRank g₁ + cayleyRank
    g₂ := by
  have hfb : Matrix.fromBlocks g₁ 0 0 g₂ - 1 = Matrix.fromBlocks (g₁ - 1) 0 0 (g₂ - 1) := by
    rw [← Matrix.fromBlocks_one]
    exact Matrix.ext fun i j => Sum.casesOn i
      (fun _ => Sum.casesOn j (fun _ => rfl) fun _ => by simp)
      (fun _ => Sum.casesOn j (fun _ => by simp) fun _ => rfl)
  have hsub : orthSumMatrix g₁ g₂ - 1 = (Matrix.fromBlocks (g₁ - 1) 0 0 (g₂ - 1)).reindex
    finSumFinEquiv finSumFinEquiv := by
    change Matrix.reindexRingEquiv E finSumFinEquiv _ - 1 = Matrix.reindexRingEquiv E _ _
    rw [← (Matrix.reindexRingEquiv E finSumFinEquiv).map_one, ← (Matrix.reindexRingEquiv E
      finSumFinEquiv).map_sub, hfb]
  rw [cayleyRank, hsub, Matrix.rank_reindex, rank_fromBlocks_diag, cayleyRank, cayleyRank]
/-- Invariance of Cayley rank under `sigmaConjTranspose` over `[Field E]`. -/
theorem cayleyRank_sigmaConjTranspose {m : ℕ} {E : Type*} [Field E] (σ : E →+* E) (g : Matrix (Fin
    m) (Fin m) E) : cayleyRank (sigmaConjTranspose σ g) = cayleyRank g := by
  have hrk : ∀ M : Matrix (Fin m) (Fin m) E, (M.map σ).rank = M.rank := fun M => by
    obtain ⟨V, U, e, hV, hU, hnorm⟩ := Matrix.exists_rank_normal_form M
    let N : Matrix (Fin M.rank ⊕ Fin (Fintype.card (Fin m) - M.rank))
        (Fin M.rank ⊕ Fin (Fintype.card (Fin m) - M.rank)) E := Matrix.fromBlocks 1 0 0 0
    have h := congrArg (fun X => ((RingHom.mapMatrix σ) X).rank) hnorm
    rw [map_mul, map_mul, show (RingHom.mapMatrix σ) M = M.map σ from rfl,
      show (RingHom.mapMatrix σ) (N.submatrix e e) = N.submatrix e e from Matrix.ext fun i j =>
        Sum.casesOn (motive := fun x => σ (N x (e j)) = N x (e j)) (e i)
          (fun i₁ => Sum.casesOn (motive := fun y => σ (N (Sum.inl i₁) y) = N (Sum.inl i₁) y) (e j)
            (fun j₁ => (eq_or_ne i₁ j₁).elim (fun h => h ▸ by simp [N])
              fun h => by simp [N, Matrix.one_apply_ne h]) fun _ => by simp [N])
          (fun _ => Sum.casesOn (motive := fun y => σ (N _ y) = N _ y) (e j)
            (fun _ => by simp [N]) fun _ => by simp [N]),
      Matrix.rank_mul_eq_left_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp (hU.map (RingHom.mapMatrix σ))),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp (hV.map (RingHom.mapMatrix σ))),
      Matrix.rank_submatrix, rank_fromBlocks_diag, Matrix.rank_one, Matrix.rank_zero, add_zero,
      Fintype.card_fin] at h
    exact h
  unfold cayleyRank
  nth_rw 1 [← sigmaConjTranspose_one σ]
  rw [← sigmaConjTranspose_sub]
  exact (hrk (g - 1).transpose).trans (Matrix.rank_transpose (g - 1))
/-- Leray-Wall rank defect `d(g₁, g₂) := j(g₁) + j(g₂) - j(g₁ g₂)` on `M_m(E)`. -/
def lerayWallDefect {m : ℕ} {E : Type*} [CommRing E] (g₁ g₂ : Matrix (Fin m) (Fin m) E) : ℕ :=
  cayleyRank g₁ + cayleyRank g₂ - cayleyRank (g₁ * g₂)
/-- Exact additive decomposition `d(g₁, g₂) + j(g₁ g₂) = j(g₁) + j(g₂)` over `[Field E]`. -/
theorem lerayWallDefect_add_cayleyRank {m : ℕ} {E : Type*} [Field E] (g₁ g₂ : Matrix (Fin m) (Fin
    m) E) : lerayWallDefect g₁ g₂ + cayleyRank (g₁ * g₂) = cayleyRank g₁ + cayleyRank g₂ :=
  Nat.sub_add_cancel (cayleyRank_mul_le g₁ g₂)
/-- Left identity normalization `d(I_m, g) = 0`. -/
@[scoped simp] theorem lerayWallDefect_one_left {m : ℕ} {E : Type*} [CommRing E] [Nontrivial E]
    (g : Matrix (Fin m) (Fin m) E) : lerayWallDefect 1 g = 0 := by simp [lerayWallDefect]
/-- Right identity normalization `d(g, I_m) = 0`. -/
@[scoped simp] theorem lerayWallDefect_one_right {m : ℕ} {E : Type*} [CommRing E] [Nontrivial E]
    (g : Matrix (Fin m) (Fin m) E) : lerayWallDefect g 1 = 0 := by simp [lerayWallDefect]
/-- Associative 2-cocycle identity for the Leray-Wall rank defect `d(g₁, g₂)` over `[Field E]`. -/
theorem lerayWallDefect_cocycle {m : ℕ} {E : Type*} [Field E] (g₁ g₂ g₃ : Matrix (Fin m) (Fin m) E)
    : lerayWallDefect g₁ g₂ + lerayWallDefect (g₁ * g₂) g₃ = lerayWallDefect g₂ g₃ +
    lerayWallDefect g₁ (g₂ * g₃) := by
  have h12 := cayleyRank_mul_le g₁ g₂
  have h23 := cayleyRank_mul_le g₂ g₃
  have h123 := cayleyRank_mul_le (g₁ * g₂) g₃
  have h1_23 : cayleyRank (g₁ * g₂ * g₃) ≤ cayleyRank g₁ + cayleyRank (g₂ * g₃) :=
    (Matrix.mul_assoc g₁ g₂ g₃).symm ▸ cayleyRank_mul_le g₁ (g₂ * g₃)
  unfold lerayWallDefect
  rw [Matrix.mul_assoc] at h123 h1_23 ⊢
  omega
/-! ### 4. Perrin-Rao Pulled-Back Weil 2-Cocycle and Metaplectic Cover Extension -/
private theorem isUnit_or_eq_zero_of_no_sq {F : Type*} [Field F] {d : F} (hd : ∀ r : F, r ^ 2 ≠ d)
    (z : QuadraticAlgebra F d 0) : IsUnit z ∨ z = 0 :=
  (eq_or_ne z 0).elim Or.inr fun hz => Or.inl (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (isUnit_iff_ne_zero.mpr fun hn => by
      have h1 : z.re * z.re = d * z.im * z.im := by
        rw [QuadraticAlgebra.norm_def] at hn
        linear_combination hn
      exact (eq_or_ne z.im 0).elim
        (fun hy => hz (QuadraticAlgebra.ext (mul_self_eq_zero.mp (by simpa [hy] using h1)) hy))
        fun hy => hd (z.re / z.im) (by
          field_simp
          linear_combination h1)))
/-- Canonical unit embedding `Fˣ →* (QuadraticAlgebra F d 0)ˣ`. -/
def quadBaseUnit {F : Type*} [CommRing F] (d : F) : Fˣ →* (QuadraticAlgebra F d 0)ˣ :=
  Units.map (algebraMap F (QuadraticAlgebra F d 0)).toMonoidHom
/-- Relative norm homomorphism `(QuadraticAlgebra F d 0)ˣ →* Fˣ` on units. -/
def quadNormUnit {F : Type*} [CommRing F] (d : F) : (QuadraticAlgebra F d 0)ˣ →* Fˣ :=
  Units.map (QuadraticAlgebra.norm (R := F) (a := d) (b := 0))
private theorem quadBaseUnit_injective {F : Type*} [Field F] (d : F) :
    Function.Injective (quadBaseUnit d) := fun _ _ hab =>
  Units.ext ((RingHom.injective (algebraMap F (QuadraticAlgebra F d 0))) (congrArg Units.val hab))
/-- Constructive Hilbert-90 section `τ_d` mapping `-1 ↦ ω` and `u ≠ -1 ↦ 2⁻¹ • (1 + u)`. -/
def tauHilbert {F : Type*} [Field F] (d : F) (u : QuadraticAlgebra F d 0) : QuadraticAlgebra F d 0
    := by
  classical
  exact if u = -1 then QuadraticAlgebra.omega else (2 : F)⁻¹ • (1 + u)
/-- Normalization `tauHilbert d 1 = 1` over `[Field F] [CharZero F]`. -/
@[scoped simp] theorem tauHilbert_one {F : Type*} [Field F] [CharZero F] (d : F) : tauHilbert d 1 =
    1 := by
  classical
  unfold tauHilbert
  have hne : (1 : QuadraticAlgebra F d 0) ≠ -1 :=
    fun h => absurd (congrArg QuadraticAlgebra.re h) (by norm_num [QuadraticAlgebra.re_one])
  rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
  exact QuadraticAlgebra.ext (show ((2 : F)⁻¹ * (1 + 1) : F) = 1 by norm_num)
    (show ((2 : F)⁻¹ * (0 + 0) : F) = 0 by norm_num)
/-- Evaluation `tauHilbert d (-1) = ω`. -/
@[scoped simp] theorem tauHilbert_neg_one {F : Type*} [Field F] (d : F) : tauHilbert d (-1) =
    QuadraticAlgebra.omega := by
  classical
  simp [tauHilbert]
/-- Hilbert-90 ratio law: when `N_{E/F}(u) = 1`, `tauHilbert d u = u * star (tauHilbert d u)`. -/
theorem tauHilbert_eq_mul_star {F : Type*} [Field F] [CharZero F] (d : F) {u : QuadraticAlgebra F d
    0} (hu : QuadraticAlgebra.norm u = 1) : tauHilbert d u = u * star (tauHilbert d u) := by
  classical
  have hustar : u * star u = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hu, map_one]
  unfold tauHilbert
  split_ifs with hneg
  · subst hneg
    exact QuadraticAlgebra.ext
      (by simp [QuadraticAlgebra.re_star, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega])
      (by simp [QuadraticAlgebra.im_star, QuadraticAlgebra.im_omega])
  · rw [show star ((2 : F)⁻¹ • (1 + u)) = (2 : F)⁻¹ • (1 + star u) from
      QuadraticAlgebra.ext (by simp [QuadraticAlgebra.re_star]) (by
        simp only [QuadraticAlgebra.im_star, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add,
          QuadraticAlgebra.im_one, smul_eq_mul, zero_add]
        ring), Algebra.mul_smul_comm, mul_add, mul_one, hustar, add_comm]
/-- For `d ≠ 0` and `N_{E/F}(u) = 1`, `tauHilbert d u` is a unit in `QuadraticAlgebra F d 0`. -/
theorem isUnit_tauHilbert {F : Type*} [Field F] [CharZero F] {d : F} (hd0 : d ≠ 0) {u :
    QuadraticAlgebra F d 0} (hu : QuadraticAlgebra.norm u = 1) : IsUnit (tauHilbert d u) := by
  classical
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_iff_ne_zero]
  unfold tauHilbert
  split_ifs with hneg
  · simp [QuadraticAlgebra.omega, QuadraticAlgebra.norm_def, hd0]
  · have h1 : u.re * u.re - d * u.im * u.im = 1 := by
      rw [QuadraticAlgebra.norm_def] at hu
      linear_combination hu
    rw [show QuadraticAlgebra.norm ((2 : F)⁻¹ • (1 + u)) = (u.re + 1) / 2 by
      rw [QuadraticAlgebra.norm_smul, QuadraticAlgebra.norm_def]
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, smul_eq_mul]
      field_simp
      linear_combination h1]
    refine div_ne_zero (fun hre0 => hneg ?_) two_ne_zero
    have hre : u.re = -1 := by linear_combination hre0
    have him : u.im = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp (show d * (u.im * u.im) = 0 by
      rw [hre] at h1
      linear_combination -h1)).resolve_left hd0)
    exact QuadraticAlgebra.ext hre (by simp [him, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one])
/-- Unit-valued Hilbert-90 section `tauHilbertUnit hd0 : ker(N_{E/F}) → Eˣ` on norm-1 units. -/
def tauHilbertUnit {F : Type*} [Field F] [CharZero F] {d : F} (hd0 : d ≠ 0) (u : (quadNormUnit
    d).ker) : (QuadraticAlgebra F d 0)ˣ := (isUnit_tauHilbert hd0 (congrArg Units.val u.2)).unit
/-- Normalization `tauHilbertUnit hd0 1 = 1`. -/
@[scoped simp] theorem tauHilbertUnit_one {F : Type*} [Field F] [CharZero F] {d : F} (hd0 : d ≠ 0)
    : tauHilbertUnit hd0 1 = 1 :=
  Units.ext ((isUnit_tauHilbert hd0
    (congrArg Units.val (1 : (quadNormUnit d).ker).2)).unit_spec.trans (tauHilbert_one d))
private theorem im_tauRatio_eq_zero {F : Type*} [Field F] [CharZero F] {d : F} (hd0 : d ≠ 0) (u₁ u₂
    : (quadNormUnit d).ker) : (tauHilbertUnit hd0 (u₁ * u₂) / (tauHilbertUnit hd0 u₁ *
    tauHilbertUnit hd0 u₂)).val.im = 0 := by
  let κ := tauHilbertUnit hd0 (u₁ * u₂) / (tauHilbertUnit hd0 u₁ * tauHilbertUnit hd0 u₂)
  have hmul : κ.val * (tauHilbert d u₁.1.val * tauHilbert d u₂.1.val) = tauHilbert d (u₁ *
    u₂).1.val := by
    change (κ * (tauHilbertUnit hd0 u₁ * tauHilbertUnit hd0 u₂)).val = _
    rw [div_mul_cancel]
    exact (isUnit_tauHilbert hd0 (congrArg Units.val (u₁ * u₂).2)).unit_spec
  have hfixed : star κ.val = κ.val := by
    apply (tauHilbertUnit hd0 u₁ * tauHilbertUnit hd0 u₂).isUnit.mul_right_cancel
    change star κ.val * (tauHilbert d u₁.1.val * tauHilbert d u₂.1.val) = κ.val * (tauHilbert d
      u₁.1.val * tauHilbert d u₂.1.val)
    nth_rw 1 [tauHilbert_eq_mul_star d (congrArg Units.val u₁.2),
      tauHilbert_eq_mul_star d (congrArg Units.val u₂.2)]
    rw [show star κ.val * (u₁.1.val * star (tauHilbert d u₁.1.val) * (u₂.1.val * star (tauHilbert d
      u₂.1.val))) =
        (u₁ * u₂).1.val * star (κ.val * (tauHilbert d u₁.1.val * tauHilbert d u₂.1.val)) by
      change _ = (u₁.1.val * u₂.1.val) * _
      rw [star_mul, star_mul]
      ring, hmul, ← tauHilbert_eq_mul_star d (congrArg Units.val (u₁ * u₂).2)]
  have him := (QuadraticAlgebra.im_star _).symm.trans (congrArg QuadraticAlgebra.im hfixed)
  exact (mul_eq_zero.mp (show (2 : F) * κ.val.im = 0 by linear_combination him.symm)).resolve_left
    two_ne_zero
/-- Base-field Hilbert-90 2-cocycle `a_d(u₁, u₂) ∈ Fˣ` on norm-1 units `u₁, u₂ ∈ ker(N_{E/F})`. -/
def hilbertCocycleUnit {F : Type*} [Field F] [CharZero F] {d : F} (hd0 : d ≠ 0) (u₁ u₂ :
    (quadNormUnit d).ker) : Fˣ := Units.mk0 (tauHilbertUnit hd0 (u₁ * u₂) /
      (tauHilbertUnit hd0 u₁ * tauHilbertUnit hd0 u₂)).val.re (by
    intro hre0
    exact (tauHilbertUnit hd0 (u₁ * u₂) / (tauHilbertUnit hd0 u₁ * tauHilbertUnit hd0 u₂)).ne_zero
      (QuadraticAlgebra.ext hre0 (im_tauRatio_eq_zero hd0 u₁ u₂)))
/-- Fundamental coboundary lift of `hilbertCocycleUnit` inside `(QuadraticAlgebra F d 0)ˣ`. -/
theorem quadBaseUnit_hilbertCocycle {F : Type*} [Field F] [CharZero F] {d : F} (hd0 : d ≠ 0) (u₁ u₂
    : (quadNormUnit d).ker) : quadBaseUnit d (hilbertCocycleUnit hd0 u₁ u₂) = tauHilbertUnit hd0
    (u₁ * u₂) / (tauHilbertUnit hd0 u₁ * tauHilbertUnit hd0 u₂) :=
  Units.ext (QuadraticAlgebra.ext rfl (by
    change (algebraMap F (QuadraticAlgebra F d 0) _).im = _
    rw [← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.im_C, im_tauRatio_eq_zero hd0 u₁ u₂]))
private theorem hilbertCocycleUnit_one_left {F : Type*} [Field F] [CharZero F] {d : F} (hd0 : d ≠
    0) (u : (quadNormUnit d).ker) : hilbertCocycleUnit hd0 1 u = 1 := quadBaseUnit_injective d
    (by rw [quadBaseUnit_hilbertCocycle, map_one, one_mul, tauHilbertUnit_one, one_mul, div_self'])
private theorem hilbertCocycleUnit_one_right {F : Type*} [Field F] [CharZero F] {d : F} (hd0 : d ≠
    0) (u : (quadNormUnit d).ker) : hilbertCocycleUnit hd0 u 1 = 1 := quadBaseUnit_injective d
    (by rw [quadBaseUnit_hilbertCocycle, map_one, mul_one, tauHilbertUnit_one, mul_one, div_self'])
private theorem hilbertCocycleUnit_assoc {F : Type*} [Field F] [CharZero F] {d : F} (hd0 : d ≠ 0)
    (u₁ u₂ u₃ : (quadNormUnit d).ker) : hilbertCocycleUnit hd0 u₁ u₂ * hilbertCocycleUnit hd0 (u₁ *
    u₂) u₃ = hilbertCocycleUnit hd0 u₂ u₃ * hilbertCocycleUnit hd0 u₁ (u₂ * u₃) := by
  apply quadBaseUnit_injective d
  rw [map_mul, map_mul, quadBaseUnit_hilbertCocycle, quadBaseUnit_hilbertCocycle,
    quadBaseUnit_hilbertCocycle, quadBaseUnit_hilbertCocycle, mul_assoc u₁ u₂ u₃]
  have hc : ∀ a b c ab bc abc : (QuadraticAlgebra F d 0)ˣ,
      ab / (a * b) * (abc / (ab * c)) = bc / (b * c) * (abc / (a * bc)) := fun a b c ab bc abc => by
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [show ab * (b⁻¹ * a⁻¹) * (abc * (c⁻¹ * ab⁻¹)) = ab * (ab⁻¹ * (abc * (a⁻¹ * b⁻¹ * c⁻¹))) by
        ac_rfl, mul_inv_cancel_left,
      show bc * (c⁻¹ * b⁻¹) * (abc * (bc⁻¹ * a⁻¹)) = bc * (bc⁻¹ * (abc * (a⁻¹ * b⁻¹ * c⁻¹))) by
        ac_rfl, mul_inv_cancel_left]
  exact hc _ _ _ _ _ _
/-- Subgroup of `GL_m(E)` of `star`-unitary matrices with relative norm-1 determinant. -/
def unitaryNormOneSubgroup {F : Type*} [CommRing F] (d : F) {m : ℕ} (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F d 0)) : Subgroup (Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0))ˣ where
  carrier := { u | MemUnitary (starRingEnd (QuadraticAlgebra F d 0)) H u.val ∧
    QuadraticAlgebra.norm u.val.det = 1 }
  one_mem' := ⟨(memUnitary_one_and_neg_one _ H).1, by simp⟩
  mul_mem' hu₁ hu₂ := ⟨memUnitary_mul _ hu₁.1 hu₂.1, by
    rw [Units.val_mul, Matrix.det_mul, map_mul, hu₁.2, hu₂.2, mul_one]⟩
  inv_mem' {u} hu := ⟨by
    change MemUnitary (starRingEnd (QuadraticAlgebra F d 0)) H (u⁻¹).val
    rw [Matrix.coe_units_inv]
    exact memUnitary_nonsing_inv _ hu.1 ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit), by
    have hm : u.val.det * (u⁻¹).val.det = 1 := by rw [← Matrix.det_mul, u.mul_inv, Matrix.det_one]
    have hn := congrArg (QuadraticAlgebra.norm (R := F) (a := d) (b := 0)) hm
    rw [map_mul, hu.2, one_mul, QuadraticAlgebra.norm_one] at hn
    exact hn⟩
/-- Determinant homomorphism `unitaryNormOneSubgroup d H →* (QuadraticAlgebra F d 0)ˣ`. -/
def detUnitHom {F : Type*} [CommRing F] (d : F) {m : ℕ} (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F d 0)) : unitaryNormOneSubgroup d H →* (QuadraticAlgebra F d 0)ˣ :=
  (Units.map (Matrix.detMonoidHom (n := Fin m) (R := QuadraticAlgebra F d 0))).comp
    (unitaryNormOneSubgroup d H).subtype
/-- Norm-1 determinant homomorphism `unitaryNormOneSubgroup d H →* (quadNormUnit d).ker`. -/
def detNormOneHom {F : Type*} [CommRing F] (d : F) {m : ℕ} (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F d 0)) : unitaryNormOneSubgroup d H →* (quadNormUnit d).ker :=
  MonoidHom.codRestrict (detUnitHom d H) (quadNormUnit d).ker fun g => Units.ext g.2.2
/-- Pure-data local Weil and Perrin-Rao invariants of an `n`-dimensional skew-Hermitian `W_v`. -/
structure PerrinRaoFactor (F : Type*) [Field F] where
  /-- Dimension `n = dim_E W_v`. -/
  dimW : ℕ
  /-- Local Hasse-Landherr discriminant sign `ε_v(W_v) ∈ {+1, -1} ⊂ ℂˣ`. -/
  hasseSign : ℂˣ
  /-- Local Weil eighth-root phase `λ_v ∈ ℂˣ` (`‖(λ_v : ℂ)‖ = 1`). -/
  weilPhase : ℂˣ
  /-- Local quadratic norm-residue character `ω_{E/F} : Fˣ →* ℂˣ`. -/
  quadChar : Fˣ →* ℂˣ
/-- Local Weil and class-field laws for a `PerrinRaoFactor` on `QuadraticAlgebra F d 0`. -/
def PerrinRaoLaw {F : Type*} [Field F] (d : F) (W : PerrinRaoFactor F) : Prop :=
  1 ≤ W.dimW ∧ W.hasseSign ^ 2 = 1 ∧ ‖(W.weilPhase : ℂ)‖ = 1 ∧ (∀ a : Fˣ, W.quadChar a ^ 2 = 1) ∧
    (∀ z : (QuadraticAlgebra F d 0)ˣ, W.quadChar (quadNormUnit d z) = 1)
/-- Concrete `ℂˣ`-valued Perrin-Rao pulled-back metaplectic 2-cocycle `c_{W_v}` on `U(V_v)`. -/
def perrinRaoCocycle {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^ 2 ≠ d) (W :
    PerrinRaoFactor F) {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)} (g₁ g₂ :
    unitaryNormOneSubgroup d H) : ℂˣ :=
  (W.hasseSign * W.weilPhase) ^ lerayWallDefect g₁.1.val g₂.1.val *
    W.quadChar (hilbertCocycleUnit (fun h0 => hd 0 (by rw [sq, mul_zero, h0]))
      (detNormOneHom d H g₁) (detNormOneHom d H g₂)) ^ W.dimW
/-- Left identity normalization `c_{W_v}(1, g) = 1`. -/
@[scoped simp] theorem perrinRaoCocycle_one_left {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀
    r : F, r ^ 2 ≠ d) (W : PerrinRaoFactor F) {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra
    F d 0)} (g : unitaryNormOneSubgroup d H) : perrinRaoCocycle hd W 1 g = 1 := by
  change (W.hasseSign * W.weilPhase) ^ lerayWallDefect 1 g.1.val * W.quadChar (hilbertCocycleUnit _
    (detNormOneHom d H 1) (detNormOneHom d H g)) ^ W.dimW = 1
  rw [lerayWallDefect_one_left, pow_zero, one_mul, map_one, hilbertCocycleUnit_one_left, map_one,
    one_pow]
/-- Right identity normalization `c_{W_v}(g, 1) = 1`. -/
@[scoped simp] theorem perrinRaoCocycle_one_right {F : Type*} [Field F] [CharZero F] {d : F} (hd :
    ∀ r : F, r ^ 2 ≠ d) (W : PerrinRaoFactor F) {m : ℕ} {H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F d 0)} (g : unitaryNormOneSubgroup d H) : perrinRaoCocycle hd W g 1 = 1
    := by
  change (W.hasseSign * W.weilPhase) ^ lerayWallDefect g.1.val 1 * W.quadChar (hilbertCocycleUnit _
    (detNormOneHom d H g) (detNormOneHom d H 1)) ^ W.dimW = 1
  rw [lerayWallDefect_one_right, pow_zero, one_mul, map_one, hilbertCocycleUnit_one_right, map_one,
    one_pow]
/-- Strict 2-cocycle associativity `c(g₁, g₂) * c(g₁ g₂, g₃) = c(g₂, g₃) * c(g₁, g₂ g₃)`. -/
theorem perrinRaoCocycle_assoc {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^ 2 ≠ d)
    (W : PerrinRaoFactor F) {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)} (g₁ g₂ g₃
    : unitaryNormOneSubgroup d H) : perrinRaoCocycle hd W g₁ g₂ * perrinRaoCocycle hd W (g₁ * g₂)
    g₃ = perrinRaoCocycle hd W g₂ g₃ * perrinRaoCocycle hd W g₁ (g₂ * g₃) := by
  unfold perrinRaoCocycle
  have hmc : ∀ a b c e : ℂˣ, (a * b) * (c * e) = (a * c) * (b * e) := fun _ _ _ _ => by ac_rfl
  have hlw : lerayWallDefect g₁.1.val g₂.1.val + lerayWallDefect (g₁ * g₂).1.val g₃.1.val =
    lerayWallDefect g₂.1.val g₃.1.val + lerayWallDefect g₁.1.val (g₂ * g₃).1.val :=
    @lerayWallDefect_cocycle m (QuadraticAlgebra F d 0)
      (Field.ofIsUnitOrEqZero (isUnit_or_eq_zero_of_no_sq hd)) g₁.1.val g₂.1.val g₃.1.val
  rw [hmc, ← pow_add, hlw, pow_add, map_mul (detNormOneHom d H), map_mul (detNormOneHom d H), ←
    mul_pow, ← map_mul W.quadChar, hilbertCocycleUnit_assoc, map_mul W.quadChar, mul_pow
    (W.quadChar _) (W.quadChar _), ← hmc]
/-- Inverse symmetry `c(g⁻¹, g) = c(g, g⁻¹)` deduced from the normalized 2-cocycle law. -/
theorem perrinRaoCocycle_inv_symm {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^ 2 ≠
    d) (W : PerrinRaoFactor F) {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)} (g :
    unitaryNormOneSubgroup d H) : perrinRaoCocycle hd W g⁻¹ g = perrinRaoCocycle hd W g g⁻¹ := by
  simpa [inv_mul_cancel, mul_inv_cancel] using perrinRaoCocycle_assoc hd W g⁻¹ g g⁻¹
/-- Every value of `perrinRaoCocycle` is nonzero in `ℂ` (`[CharZero ℂ]`). -/
theorem perrinRaoCocycle_coe_ne_zero {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^
    2 ≠ d) (W : PerrinRaoFactor F) {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)}
    (g₁ g₂ : unitaryNormOneSubgroup d H) : ((perrinRaoCocycle hd W g₁ g₂ : ℂˣ) : ℂ) ≠ 0 :=
  Units.ne_zero _
private theorem norm_eq_one_of_sq_eq_one {z : ℂˣ} (hz : z ^ 2 = 1) : ‖(z : ℂ)‖ = 1 := by
  have hsq : (z : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hz, Units.val_one]
  have hn : ‖(z : ℂ)‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
  nlinarith [norm_nonneg (z : ℂ)]
/-- Under `PerrinRaoLaw`, `perrinRaoCocycle` lies on the complex unit circle `‖z‖ = 1`. -/
theorem norm_perrinRaoCocycle_eq_one {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^
    2 ≠ d) {W : PerrinRaoFactor F} (hW : PerrinRaoLaw d W) {m : ℕ} {H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F d 0)} (g₁ g₂ : unitaryNormOneSubgroup d H) : ‖((perrinRaoCocycle hd W g₁ g₂
    : ℂˣ) : ℂ)‖ = 1 := by
  have hhasse : ‖(W.hasseSign : ℂ)‖ = 1 := norm_eq_one_of_sq_eq_one hW.2.1
  have hqc : ‖(W.quadChar (hilbertCocycleUnit (fun h0 => hd 0 (by rw [sq, mul_zero, h0]))
      (detNormOneHom d H g₁) (detNormOneHom d H g₂)) : ℂ)‖ = 1 :=
    norm_eq_one_of_sq_eq_one (hW.2.2.2.1 _)
  unfold perrinRaoCocycle
  push_cast
  rw [norm_mul, norm_pow, norm_mul, hhasse, hW.2.2.1, norm_pow, hqc]
  norm_num
/-- Metaplectic group extension of `unitaryNormOneSubgroup d H` by `ℂˣ` via `perrinRaoCocycle`. -/
structure MetaplecticExt {F : Type*} [Field F] {d : F} (hd : ∀ r : F, r ^ 2 ≠ d)
    (W : PerrinRaoFactor F) {m : ℕ} (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)) where
  /-- Underlying unitary matrix in `unitaryNormOneSubgroup d H`. -/
  baseElem : unitaryNormOneSubgroup d H
  /-- Central fiber element in `ℂˣ`. -/
  fiberPhase : ℂˣ
/-- Extensionality for `MetaplecticExt`. -/
@[scoped ext] theorem metaplecticExt_ext {F : Type*} [Field F] {d : F}
    {hd : ∀ r : F, r ^ 2 ≠ d} {W : PerrinRaoFactor F} {m : ℕ}
    {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)} :
    ∀ {x y : MetaplecticExt hd W H}, x.baseElem = y.baseElem → x.fiberPhase = y.fiberPhase → x = y
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Group structure `(g₁, z₁) * (g₂, z₂) = (g₁ g₂, z₁ z₂ c_{W_v}(g₁, g₂))` on `MetaplecticExt`. -/
scoped instance instGroupMetaplecticExt {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r
    ^ 2 ≠ d) (W : PerrinRaoFactor F) {m : ℕ} (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0))
    : Group (MetaplecticExt hd W H) where
  mul x y := ⟨x.baseElem * y.baseElem,
    x.fiberPhase * y.fiberPhase * perrinRaoCocycle hd W x.baseElem y.baseElem⟩
  one := ⟨1, 1⟩
  inv x := ⟨x.baseElem⁻¹, (x.fiberPhase * perrinRaoCocycle hd W x.baseElem x.baseElem⁻¹)⁻¹⟩
  mul_assoc x y z := metaplecticExt_ext (mul_assoc x.baseElem y.baseElem z.baseElem) (by
    change x.fiberPhase * y.fiberPhase * perrinRaoCocycle hd W x.baseElem y.baseElem *
        z.fiberPhase * perrinRaoCocycle hd W (x.baseElem * y.baseElem) z.baseElem =
      x.fiberPhase * (y.fiberPhase * z.fiberPhase * perrinRaoCocycle hd W y.baseElem z.baseElem) *
        perrinRaoCocycle hd W x.baseElem (y.baseElem * z.baseElem)
    have hL : ∀ a b c u v : ℂˣ, a * b * u * c * v = a * b * c * (u * v) :=
      fun _ _ _ _ _ => by ac_rfl
    have hR : ∀ a b c u v : ℂˣ, a * (b * c * u) * v = a * b * c * (u * v) :=
      fun _ _ _ _ _ => by ac_rfl
    rw [hL, perrinRaoCocycle_assoc hd W x.baseElem y.baseElem z.baseElem, ← hR])
  one_mul x := metaplecticExt_ext (one_mul x.baseElem) (by
    change 1 * x.fiberPhase * perrinRaoCocycle hd W 1 x.baseElem = x.fiberPhase
    rw [perrinRaoCocycle_one_left, one_mul, mul_one])
  mul_one x := metaplecticExt_ext (mul_one x.baseElem) (by
    change x.fiberPhase * 1 * perrinRaoCocycle hd W x.baseElem 1 = x.fiberPhase
    rw [perrinRaoCocycle_one_right, mul_one, mul_one])
  inv_mul_cancel x := metaplecticExt_ext (inv_mul_cancel x.baseElem) (by
    change (x.fiberPhase * perrinRaoCocycle hd W x.baseElem x.baseElem⁻¹)⁻¹ * x.fiberPhase *
      perrinRaoCocycle hd W x.baseElem⁻¹ x.baseElem = 1
    rw [perrinRaoCocycle_inv_symm, mul_assoc, inv_mul_cancel])
/-! ### 5. Kudla Theorem 3.1 Splitting, Witt Tower, Siegel Levi, and Theta Dichotomy -/
/-- Pure-data local splitting choice pairing `PerrinRaoFactor` with `splitChar : Eˣ →* ℂˣ`. -/
structure LocalSplitChoice (F : Type*) [Field F] (d : F) where
  /-- Underlying local Weil and Perrin-Rao invariants of `W_v`. -/
  factor : PerrinRaoFactor F
  /-- Local multiplicative character `χ_v : Eˣ →* ℂˣ`. -/
  splitChar : (QuadraticAlgebra F d 0)ˣ →* ℂˣ
/-- Admissibility and parity restriction `χ_v(ι(a)) = ω_{E/F}(a)^n` for `LocalSplitChoice`. -/
def SplitParityLaw {F : Type*} [Field F] (d : F) (S : LocalSplitChoice F d) : Prop :=
  PerrinRaoLaw d S.factor ∧ (∀ u : (QuadraticAlgebra F d 0)ˣ, ‖((S.splitChar u : ℂˣ) : ℂ)‖ = 1) ∧
    (∀ a : Fˣ, S.splitChar (quadBaseUnit d a) = S.factor.quadChar a ^ S.factor.dimW)
/-- Kudla's explicit local splitting map `β_{W_v, χ_v} : U(V_v) → ℂˣ`. -/
def kudlaSplitMap {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^ 2 ≠ d) (S :
    LocalSplitChoice F d) {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)} (g :
    unitaryNormOneSubgroup d H) : ℂˣ :=
  (S.factor.hasseSign * S.factor.weilPhase⁻¹) ^ cayleyRank g.1.val *
    (S.splitChar (tauHilbertUnit (fun h0 => hd 0 (by rw [sq, mul_zero, h0]))
        (detNormOneHom d H g)) ^ (S.factor.dimW % 2) *
      S.splitChar (detUnitHom d H g) ^ (S.factor.dimW / 2))
/-- Identity normalization `β_{W_v, χ_v}(I_m) = 1`. -/
@[scoped simp] theorem kudlaSplitMap_one {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F,
    r ^ 2 ≠ d) (S : LocalSplitChoice F d) {m : ℕ} (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d
    0)) : kudlaSplitMap hd S (1 : unitaryNormOneSubgroup d H) = 1 := by
  change (S.factor.hasseSign * S.factor.weilPhase⁻¹) ^ cayleyRank 1 * (S.splitChar (tauHilbertUnit
    _ (detNormOneHom d H 1)) ^ (S.factor.dimW % 2) * S.splitChar (detUnitHom d H 1) ^
    (S.factor.dimW / 2)) = 1
  simp only [cayleyRank_one, pow_zero, map_one, tauHilbertUnit_one, one_pow, mul_one]
/-- Under `SplitParityLaw`, `kudlaSplitMap hd S g` lies on the complex unit circle `‖z‖ = 1`. -/
theorem norm_kudlaSplitMap_eq_one {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^ 2 ≠
    d) {S : LocalSplitChoice F d} (hS : SplitParityLaw d S) {m : ℕ} {H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F d 0)} (g : unitaryNormOneSubgroup d H) : ‖((kudlaSplitMap hd S g : ℂˣ) :
    ℂ)‖ = 1 := by
  have hhasse : ‖(S.factor.hasseSign : ℂ)‖ = 1 := norm_eq_one_of_sq_eq_one hS.1.2.1
  unfold kudlaSplitMap
  push_cast
  rw [norm_mul, norm_pow, norm_mul, norm_inv, hhasse, hS.1.2.2.1, norm_mul, norm_pow, norm_pow,
    hS.2.1, hS.2.1]
  norm_num
/-- **Kudla's Theorem 3.1** (in `ℂˣ`): `c_W(g₁, g₂) = β(g₁ g₂) / (β(g₁) * β(g₂))`. -/
theorem perrinRaoCocycle_eq_split_units {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r
    ^ 2 ≠ d) {S : LocalSplitChoice F d} {m : ℕ} (hm : 1 ≤ m) (hS : SplitParityLaw d S) {H : Matrix
    (Fin m) (Fin m) (QuadraticAlgebra F d 0)} (g₁ g₂ : unitaryNormOneSubgroup d H) :
    perrinRaoCocycle hd S.factor g₁ g₂ = kudlaSplitMap hd S (g₁ * g₂) / (kudlaSplitMap hd S g₁ *
    kudlaSplitMap hd S g₂) := by
  let hd0 : d ≠ 0 := fun h0 => hd 0 (by rw [sq, mul_zero, h0])
  let u₁ := detNormOneHom d H g₁
  let u₂ := detNormOneHom d H g₂
  have hhasse : S.factor.hasseSign⁻¹ = S.factor.hasseSign ∧ 0 < m :=
    ⟨inv_eq_of_mul_eq_one_right (by simpa [sq] using hS.1.2.1), hm⟩
  have hlw : cayleyRank g₁.1.val + cayleyRank g₂.1.val = lerayWallDefect g₁.1.val g₂.1.val +
    cayleyRank (g₁ * g₂).1.val := (@lerayWallDefect_add_cayleyRank m (QuadraticAlgebra F d 0)
      (Field.ofIsUnitOrEqZero (isUnit_or_eq_zero_of_no_sq hd)) g₁.1.val g₂.1.val).symm
  let Y := S.factor.hasseSign * S.factor.weilPhase⁻¹
  have hphase : Y ^ cayleyRank (g₁ * g₂).1.val / (Y ^ cayleyRank g₁.1.val * Y ^ cayleyRank
    g₂.1.val) = (S.factor.hasseSign * S.factor.weilPhase) ^ lerayWallDefect g₁.1.val g₂.1.val := by
    have hinv_y : Y⁻¹ = S.factor.hasseSign * S.factor.weilPhase := by
      dsimp [Y]
      rw [mul_inv_rev, mul_comm, hhasse.1, inv_inv]
    rw [← pow_add, hlw, pow_add, ← hinv_y, inv_pow, div_eq_mul_inv, mul_inv_rev,
      mul_inv_cancel_left]
  have hhalf : S.splitChar (detUnitHom d H (g₁ * g₂)) ^ (S.factor.dimW / 2) / (S.splitChar
    (detUnitHom d H g₁) ^ (S.factor.dimW / 2) * S.splitChar (detUnitHom d H g₂) ^ (S.factor.dimW /
    2)) = 1 := by
    rw [map_mul, map_mul, mul_pow, div_self']
  have htau : S.splitChar (tauHilbertUnit hd0 (detNormOneHom d H (g₁ * g₂))) ^ (S.factor.dimW % 2)
    / (S.splitChar (tauHilbertUnit hd0 u₁) ^ (S.factor.dimW % 2) * S.splitChar (tauHilbertUnit hd0
    u₂) ^ (S.factor.dimW % 2)) = S.factor.quadChar (hilbertCocycleUnit hd0 u₁ u₂) ^ S.factor.dimW
    := by
    rw [map_mul (detNormOneHom d H), ← mul_pow, ← div_pow, ← map_mul S.splitChar, ← map_div
      S.splitChar, ← quadBaseUnit_hilbertCocycle hd0, hS.2.2]
    rcases Nat.mod_two_eq_zero_or_one S.factor.dimW with h0 | h1
    · rw [h0, pow_zero, show S.factor.dimW = 2 * (S.factor.dimW / 2) by omega, pow_mul,
        hS.1.2.2.2.1, one_pow]
    · rw [h1, pow_one]
  unfold perrinRaoCocycle kudlaSplitMap
  rw [← hphase, ← htau, ← mul_one (S.splitChar _ ^ (S.factor.dimW % 2) / _), ← hhalf]
  simp only [Y, u₁, u₂, div_eq_mul_inv, mul_inv_rev]
  ac_rfl
/-- Explicit nonvanishing `(β(g) : ℂ) ≠ 0` of Kudla's splitting map in `ℂ`. -/
theorem kudlaSplitMap_coe_ne_zero {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^
    2 ≠ d) (S : LocalSplitChoice F d) {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)}
    (g : unitaryNormOneSubgroup d H) : ((kudlaSplitMap hd S g : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
/-- **Kudla's Theorem 3.1** (in `ℂ` with nonzero denominator): `c_W = β(g₁ g₂) / (β(g₁) β(g₂))`. -/
theorem perrinRaoCocycle_eq_split_div {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^
    2 ≠ d) {S : LocalSplitChoice F d} {m : ℕ} (hm : 1 ≤ m) (hS : SplitParityLaw d S) {H : Matrix
    (Fin m) (Fin m) (QuadraticAlgebra F d 0)} (g₁ g₂ : unitaryNormOneSubgroup d H) :
    ((kudlaSplitMap hd S g₁ : ℂˣ) : ℂ) * ((kudlaSplitMap hd S g₂ : ℂˣ) : ℂ) ≠ 0 ∧
    ((perrinRaoCocycle hd S.factor g₁ g₂ : ℂˣ) : ℂ) = ((kudlaSplitMap hd S (g₁ * g₂) : ℂˣ) : ℂ) /
    (((kudlaSplitMap hd S g₁ : ℂˣ) : ℂ) * ((kudlaSplitMap hd S g₂ : ℂˣ) : ℂ)) :=
  ⟨mul_ne_zero (Units.ne_zero _) (Units.ne_zero _), by
    simpa [Units.val_div_eq_div_val] using congrArg (fun u : ℂˣ => (u : ℂ))
      (perrinRaoCocycle_eq_split_units hd hm hS g₁ g₂)⟩
/-- Kudla's group homomorphism `g ↦ (g, β_{W_v, χ_v}(g))` splitting `MetaplecticExt`. -/
def kudlaSplitHom {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^ 2 ≠ d) (S :
    LocalSplitChoice F d) {m : ℕ} (hm : 1 ≤ m) (hS : SplitParityLaw d S) (H : Matrix (Fin m) (Fin
    m) (QuadraticAlgebra F d 0)) : unitaryNormOneSubgroup d H →* MetaplecticExt hd S.factor H where
  toFun g := ⟨g, kudlaSplitMap hd S g⟩
  map_one' := metaplecticExt_ext (by rfl) (kudlaSplitMap_one hd S H)
  map_mul' g₁ g₂ := metaplecticExt_ext (by rfl) (by
    change kudlaSplitMap hd S (g₁ * g₂) =
      kudlaSplitMap hd S g₁ * kudlaSplitMap hd S g₂ * perrinRaoCocycle hd S.factor g₁ g₂
    rw [perrinRaoCocycle_eq_split_units hd hm hS g₁ g₂, mul_comm (kudlaSplitMap hd S g₁ *
      kudlaSplitMap hd S g₂), div_mul_cancel])
/-- `kudlaSplitHom` is an injective group embedding into the metaplectic cover. -/
theorem kudlaSplitHom_injective {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^ 2 ≠
    d) (S : LocalSplitChoice F d) {m : ℕ} (hm : 1 ≤ m) (hS : SplitParityLaw d S) (H : Matrix (Fin
    m) (Fin m) (QuadraticAlgebra F d 0)) : Function.Injective (kudlaSplitHom hd S hm hS H) :=
  fun _ _ h => by exact congrArg MetaplecticExt.baseElem h
/-- Witt-tower hyperbolic-plane shift `W_v ↦ W_v ⊕ H` (`dimW ↦ dimW + 2`). -/
def shiftWittPlane {F : Type*} [Field F] (d : F) (S : LocalSplitChoice F d) : LocalSplitChoice F d
    :=
  ⟨⟨S.factor.dimW + 2, S.factor.hasseSign, S.factor.weilPhase, S.factor.quadChar⟩, S.splitChar⟩
/-- `shiftWittPlane` preserves `SplitParityLaw`. -/
theorem splitParityLaw_shiftWittPlane {F : Type*} [Field F] (d : F) {S : LocalSplitChoice F d} (hS
    : SplitParityLaw d S) : SplitParityLaw d (shiftWittPlane d S) := by
  refine ⟨⟨Nat.le_add_left 1 _, hS.1.2.1, hS.1.2.2.1, hS.1.2.2.2.1, hS.1.2.2.2.2⟩, hS.2.1,
    fun a => ?_⟩
  change S.splitChar (quadBaseUnit d a) = S.factor.quadChar a ^ (S.factor.dimW + 2)
  rw [pow_add, hS.1.2.2.2.1 a, mul_one, hS.2.2 a]
/-- **Witt-Tower Shift Law**: `β_{W ⊕ H, χ_v}(g) = χ_v(det_E g) * β_{W, χ_v}(g)`. -/
theorem kudlaSplitMap_shiftWittPlane {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^
    2 ≠ d) (S : LocalSplitChoice F d) {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)}
    (g : unitaryNormOneSubgroup d H) : kudlaSplitMap hd (shiftWittPlane d S) g = S.splitChar
    (detUnitHom d H g) * kudlaSplitMap hd S g := by
  unfold kudlaSplitMap shiftWittPlane
  dsimp
  rw [Nat.add_mod_right, Nat.add_div_right S.factor.dimW zero_lt_two, pow_succ]
  ac_rfl
/-- Hasse-invariant dichotomy flip `W_v⁺ ↦ W_v⁻` (`ε_v ↦ -ε_v`). -/
def flipHasseChoice {F : Type*} [Field F] (d : F) (S : LocalSplitChoice F d) : LocalSplitChoice F d
    := ⟨⟨S.factor.dimW, -S.factor.hasseSign, S.factor.weilPhase, S.factor.quadChar⟩, S.splitChar⟩
/-- `flipHasseChoice` preserves `SplitParityLaw`. -/
theorem splitParityLaw_flipHasseChoice {F : Type*} [Field F] (d : F) {S : LocalSplitChoice F d} (hS
    : SplitParityLaw d S) : SplitParityLaw d (flipHasseChoice d S) :=
  ⟨⟨hS.1.1, (neg_sq S.factor.hasseSign).trans hS.1.2.1, hS.1.2.2.1, hS.1.2.2.2.1, hS.1.2.2.2.2⟩,
    hS.2.1, hS.2.2⟩
/-- **Harris-Kudla-Sweet Theta Dichotomy Sign Law**: `β_{W⁻}(g) = (-1)^{j(g)} * β_{W⁺}(g)`. -/
theorem kudlaSplitMap_flipHasseChoice {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ r : F, r ^
    2 ≠ d) (S : LocalSplitChoice F d) {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)}
    (g : unitaryNormOneSubgroup d H) : kudlaSplitMap hd (flipHasseChoice d S) g = (-1 : ℂˣ) ^
    cayleyRank g.1.val * kudlaSplitMap hd S g := by
  unfold kudlaSplitMap flipHasseChoice
  dsimp
  have hneg : -S.factor.hasseSign * S.factor.weilPhase⁻¹ = (-1 : ℂˣ) * (S.factor.hasseSign *
    S.factor.weilPhase⁻¹) := by
    apply Units.ext
    push_cast
    ring
  rw [hneg, mul_pow, mul_assoc]
/-- Split hyperbolic Hermitian Gram matrix `fromBlocks 0 I_r I_r 0` on `Fin (r + r)`. -/
def hyperbolicHermForm (r : ℕ) (E : Type*) [CommRing E] : Matrix (Fin (r + r)) (Fin (r + r)) E :=
  (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) E) 1 1 0).reindex finSumFinEquiv finSumFinEquiv
/-- `hyperbolicHermForm r E` is `σ`-Hermitian for every ring endomorphism `σ`. -/
theorem isSigmaHermitian_hyperbolicForm (r : ℕ) {E : Type*} [CommRing E] (σ : E →+* E) :
    IsSigmaHermitian σ (hyperbolicHermForm r E) := Matrix.ext fun i j => by
  simp only [hyperbolicHermForm, sigmaConjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm j with j₁ | j₂
  · exact Sum.casesOn (finSumFinEquiv.symm i) (fun _ => by simp) fun i₂ =>
      (eq_or_ne i₂ j₁).elim (fun h => h ▸ by simp)
        fun h => by simp [Matrix.one_apply_ne h, Matrix.one_apply_ne h.symm]
  · exact Sum.casesOn (finSumFinEquiv.symm i)
      (fun i₁ => (eq_or_ne i₁ j₂).elim (fun h => h ▸ by simp)
        fun h => by simp [Matrix.one_apply_ne h, Matrix.one_apply_ne h.symm]) fun _ => by simp
/-- Siegel Levi block matrix `m(a) = diag(a, (a⁻¹)^†)` on `Fin (r + r)`. -/
def siegelLeviMatrix {r : ℕ} {E : Type*} [CommRing E] (σ : E →+* E) (a : (Matrix (Fin r) (Fin r)
    E)ˣ) : Matrix (Fin (r + r)) (Fin (r + r)) E :=
  (Matrix.fromBlocks a.val 0 0 (sigmaConjTranspose σ (a⁻¹).val)).reindex
    finSumFinEquiv finSumFinEquiv
private theorem siegelLeviMatrix_one {r : ℕ} {E : Type*} [CommRing E] (σ : E →+* E) :
    siegelLeviMatrix σ (1 : (Matrix (Fin r) (Fin r) E)ˣ) = 1 := by
  unfold siegelLeviMatrix
  change Matrix.reindexRingEquiv E finSumFinEquiv _ = 1
  rw [inv_one, Units.val_one, sigmaConjTranspose_one, Matrix.fromBlocks_one, map_one]
private theorem siegelLeviMatrix_mul {r : ℕ} {E : Type*} [CommRing E] (σ : E →+* E) (a b : (Matrix
    (Fin r) (Fin r) E)ˣ) : siegelLeviMatrix σ (a * b) = siegelLeviMatrix σ a * siegelLeviMatrix σ b
    := by
  unfold siegelLeviMatrix
  change Matrix.reindexRingEquiv E finSumFinEquiv _ = Matrix.reindexRingEquiv E finSumFinEquiv _ *
    Matrix.reindexRingEquiv E finSumFinEquiv _
  rw [← map_mul]
  refine congrArg (Matrix.reindexRingEquiv E finSumFinEquiv) ?_
  rw [Matrix.fromBlocks_multiply, mul_inv_rev, Units.val_mul, Units.val_mul, sigmaConjTranspose_mul]
  simp
/-- Every Siegel Levi block matrix preserves `hyperbolicHermForm r E` when `σ` is involutive. -/
theorem memUnitary_siegelLeviMatrix {r : ℕ} {E : Type*} [CommRing E] (σ : E →+* E) (hσ :
    Function.Involutive σ) (a : (Matrix (Fin r) (Fin r) E)ˣ) : MemUnitary σ (hyperbolicHermForm r
    E) (siegelLeviMatrix σ a) := by
  have hct : sigmaConjTranspose σ (siegelLeviMatrix σ a) = (Matrix.fromBlocks (sigmaConjTranspose σ
    a.val) 0 0 (a⁻¹).val).reindex
        finSumFinEquiv finSumFinEquiv := Matrix.ext fun i j => by
    simp only [siegelLeviMatrix, sigmaConjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact Sum.casesOn (finSumFinEquiv.symm i)
      (fun _ => Sum.casesOn (finSumFinEquiv.symm j) (fun _ => rfl) fun _ => by simp)
      (fun _ => Sum.casesOn (finSumFinEquiv.symm j) (fun _ => by simp) fun _ => hσ _)
  rw [MemUnitary, hct, hyperbolicHermForm, siegelLeviMatrix]
  change Matrix.reindexRingEquiv E finSumFinEquiv _ * Matrix.reindexRingEquiv E finSumFinEquiv _ *
    Matrix.reindexRingEquiv E finSumFinEquiv _ = Matrix.reindexRingEquiv E finSumFinEquiv _
  rw [← map_mul, ← map_mul]
  exact congrArg (Matrix.reindexRingEquiv E finSumFinEquiv) (by
    simp [Matrix.fromBlocks_multiply, ← sigmaConjTranspose_mul])
/-- Cayley rank of a Siegel Levi block matrix: `j(m(a)) = 2 * j(a)`. -/
theorem cayleyRank_siegelLeviMatrix {r : ℕ} {E : Type*} [Field E] (σ : E →+* E) (a : (Matrix (Fin
    r) (Fin r) E)ˣ) : cayleyRank (siegelLeviMatrix σ a) = 2 * cayleyRank a.val := by
  rw [show siegelLeviMatrix σ a = orthSumMatrix a.val (sigmaConjTranspose σ (a⁻¹).val) from rfl,
    cayleyRank_orthSum, cayleyRank_sigmaConjTranspose]
  rw [show cayleyRank (a⁻¹).val = cayleyRank a.val by
    rw [cayleyRank, show (a⁻¹).val - 1 = (a⁻¹).val * ((-1 : E) • (a.val - 1)) by
        rw [mul_smul_comm, neg_one_smul, Matrix.mul_sub, a.inv_mul, Matrix.mul_one, neg_sub],
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp a⁻¹.isUnit),
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
      cayleyRank], two_mul]
/-- Siegel Levi group embedding `GL_r(E) →* unitaryNormOneSubgroup d (hyperbolicHermForm r E)`. -/
def siegelLeviHom {F : Type*} [CommRing F] (d : F) (r : ℕ) : (Matrix (Fin r) (Fin r)
    (QuadraticAlgebra F d 0))ˣ →* unitaryNormOneSubgroup d (hyperbolicHermForm r (QuadraticAlgebra
    F d 0)) where
  toFun a := ⟨⟨siegelLeviMatrix (starRingEnd _) a, siegelLeviMatrix (starRingEnd _) a⁻¹,
      by rw [← siegelLeviMatrix_mul, mul_inv_cancel, siegelLeviMatrix_one],
      by rw [← siegelLeviMatrix_mul, inv_mul_cancel, siegelLeviMatrix_one]⟩,
    ⟨memUnitary_siegelLeviMatrix (starRingEnd _) star_involutive a, by
      change QuadraticAlgebra.norm (siegelLeviMatrix (starRingEnd _) a).det = 1
      rw [siegelLeviMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
        det_sigmaConjTranspose]
      change QuadraticAlgebra.norm (a.val.det * star (a⁻¹).val.det) = 1
      rw [map_mul, QuadraticAlgebra.norm_star, ← map_mul, ← Matrix.det_mul, a.mul_inv,
        Matrix.det_one, QuadraticAlgebra.norm_one]⟩⟩
  map_one' := by exact Subtype.ext (Units.ext (siegelLeviMatrix_one _))
  map_mul' a b := by exact Subtype.ext (Units.ext (siegelLeviMatrix_mul _ a b))
/-- **Siegel Levi Block Evaluation**: `β_{W, χ_v}(m(a)) = χ_v(det_E a)^{dimW}` for even `dimW`. -/
theorem kudlaSplitMap_siegelLevi_even {F : Type*} [Field F] [CharZero F] {d : F} (hd : ∀ t : F, t ^
    2 ≠ d) {S : LocalSplitChoice F d} (hS : SplitParityLaw d S) {k : ℕ} (hdim : S.factor.dimW = 2 *
    k) (hweil : S.factor.weilPhase ^ 2 = 1) (r : ℕ) (a : (Matrix (Fin r) (Fin r) (QuadraticAlgebra
    F d 0))ˣ) : kudlaSplitMap hd S (siegelLeviHom d r a) = S.splitChar (Units.map
    Matrix.detMonoidHom a) ^ S.factor.dimW := by
  have hweil_inv_sq : (S.factor.weilPhase⁻¹) ^ 2 = 1 := by rw [inv_pow, hweil, inv_one]
  set da : (QuadraticAlgebra F d 0)ˣ := Units.map Matrix.detMonoidHom a
  have hdet_levi : detUnitHom d (hyperbolicHermForm r _) (siegelLeviHom d r a) * quadBaseUnit d
    (quadNormUnit d da) = da ^ 2 := by
    apply Units.ext
    change (siegelLeviMatrix (starRingEnd (QuadraticAlgebra F d 0)) a).det * (quadBaseUnit d
      (quadNormUnit d da)).val = da.val ^ 2
    rw [siegelLeviMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
      det_sigmaConjTranspose, show (quadBaseUnit d (quadNormUnit d da)).val = da.val * star da.val
      from QuadraticAlgebra.algebraMap_norm_eq_mul_star da.val]
    have hstar_mul : star da.val * star (a⁻¹).val.det = 1 := by
      rw [← star_mul, mul_comm]
      dsimp [da]
      rw [← Matrix.det_mul, a.mul_inv, Matrix.det_one, star_one]
    change da.val * star (a⁻¹).val.det * (da.val * star da.val) = da.val ^ 2
    rw [show da.val * star (a⁻¹).val.det * (da.val * star da.val) =
      da.val ^ 2 * (star da.val * star (a⁻¹).val.det) by ring, hstar_mul, mul_one]
  have hm := congrArg S.splitChar hdet_levi
  rw [map_mul, hS.2.2, hS.1.2.2.2.2 da, one_pow, mul_one, map_pow] at hm
  unfold kudlaSplitMap
  have hrk : cayleyRank (siegelLeviHom d r a).1.val = 2 * cayleyRank a.val :=
    @cayleyRank_siegelLeviMatrix r (QuadraticAlgebra F d 0)
      (Field.ofIsUnitOrEqZero (isUnit_or_eq_zero_of_no_sq hd)) (starRingEnd _) a
  rw [hrk, pow_mul, mul_pow, hS.1.2.1, hweil_inv_sq, one_mul, one_pow, one_mul,
    show S.factor.dimW % 2 = 0 by omega, pow_zero, one_mul,
    show S.factor.dimW / 2 = k by omega, hm, ← pow_mul, ← hdim]
/-! ### 6. Closed Ground Producers over `ℚ(i)` and Sharpness Counterexamples -/
/-- Anisotropy proof `∀ r : ℚ, r ^ 2 ≠ -1` for the Gaussian rationals `ℚ(i)`. -/
theorem rat_sq_ne_neg_one (r : ℚ) : r ^ 2 ≠ (-1 : ℚ) := fun hr => by nlinarith [sq_nonneg r]
/-- Field instance on the Gaussian rationals `ℚ(i) = QuadraticAlgebra ℚ (-1) 0`. -/
scoped instance instFieldGaussianRat : Field (QuadraticAlgebra ℚ (-1) 0) :=
  Field.ofIsUnitOrEqZero (by exact isUnit_or_eq_zero_of_no_sq rat_sq_ne_neg_one)
/-- Imaginary unit `i ∈ ℂˣ` as a unit of `ℂ`. -/
def complexUnitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
/-- Archimedean real sign character `ω_∞ : ℚˣ →* ℂˣ` (`a > 0 ↦ 1`, `a < 0 ↦ -1`). -/
def realSignChar : ℚˣ →* ℂˣ where
  toFun a := if (0 : ℚ) < a.val then 1 else -1
  map_one' := by simp
  map_mul' a b := (lt_or_gt_of_ne a.ne_zero).elim
    (fun ha => (lt_or_gt_of_ne b.ne_zero).elim
      (fun hb => by simp [not_lt.mpr ha.le, not_lt.mpr hb.le, mul_pos_of_neg_of_neg ha hb])
      fun hb => by simp [not_lt.mpr ha.le, hb, not_lt.mpr (mul_neg_of_neg_of_pos ha hb).le])
    fun ha => (lt_or_gt_of_ne b.ne_zero).elim
      (fun hb => by simp [ha, not_lt.mpr hb.le, not_lt.mpr (mul_neg_of_pos_of_neg ha hb).le])
      fun hb => by simp [ha, hb, mul_pos ha hb]
/-- Ring embedding `ℚ(i) →+* ℂ` sending `x + y i ↦ x + y I`. -/
def gaussToComplexHom : QuadraticAlgebra ℚ (-1) 0 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * Complex.I
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Rat.cast_add, Rat.cast_mul,
      Rat.cast_neg, Rat.cast_one, Rat.cast_zero]
    linear_combination -(z.im : ℂ) * w.im * Complex.I_sq
  map_zero' := by simp [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Rat.cast_add]
    ring
/-- Kudla's Archimedean splitting character `χ_∞ : ℚ(i)ˣ →* ℂˣ` (`u ↦ φ(u) / φ(star u)`). -/
def archGaussSplitChar : (QuadraticAlgebra ℚ (-1) 0)ˣ →* ℂˣ :=
  ⟨⟨fun u => Units.map gaussToComplexHom.toMonoidHom u /
      Units.map (gaussToComplexHom.comp (starRingEnd _)).toMonoidHom u, by simp⟩,
    fun _ _ => by simp [mul_div_mul_comm]⟩
/-- Exact `3`-adic integer valuation `v_3(q) ∈ ℤ` on `ℚ`. -/
def ord3Rat (q : ℚ) : ℤ := (q.num.natAbs.factorization 3 : ℤ) - (q.den.factorization 3 : ℤ)
private theorem gaussianRat_norm_ne_zero (u : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra.norm
    u.val ≠ 0 := ((QuadraticAlgebra.isUnit_iff_norm_isUnit (x := u.val)).mp u.isUnit).ne_zero
private theorem ord3Rat_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) : ord3Rat (q * r) = ord3Rat q +
    ord3Rat r := by
  have hnz : ∀ {x : ℚ}, x ≠ 0 → x.num.natAbs ≠ 0 :=
    fun h => Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h)
  have hcross : ((q * r).num * (q.den : ℤ) * (r.den : ℤ)).natAbs =
      (q.num * r.num * ((q * r).den : ℤ)).natAbs := congrArg Int.natAbs (by
    exact_mod_cast (show ((q * r).num : ℚ) * (q.den : ℚ) * (r.den : ℚ) =
        (q.num : ℚ) * (r.num : ℚ) * ((q * r).den : ℚ) by
      rw [mul_assoc ((q * r).num : ℚ), ← div_eq_div_iff (by positivity) (by positivity),
        mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]))
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hcross
  have hf := congrArg (fun n : ℕ => n.factorization 3) hcross
  rw [Nat.factorization_mul (mul_ne_zero (hnz (mul_ne_zero hq hr)) q.den_nz) r.den_nz,
    Nat.factorization_mul (hnz (mul_ne_zero hq hr)) q.den_nz, Nat.factorization_mul (mul_ne_zero
    (hnz hq) (hnz hr)) (q * r).den_nz, Nat.factorization_mul (hnz hq) (hnz hr)] at hf
  simp only [Finsupp.add_apply] at hf
  unfold ord3Rat
  omega
private theorem even_factorization_three_sum_sq (n : ℕ) : ∀ a b : ℕ, a ^ 2 + b ^ 2 = n → n ≠ 0 →
    Even (n.factorization 3) :=
  Nat.strongRecOn n fun m ih a b hab hm0 => by
    by_cases hdvd : 3 ∣ m
    · have hzm : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
      have hab0 : (a : ZMod 3) ^ 2 + (b : ZMod 3) ^ 2 = 0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) 3).mpr (hab ▸ hdvd)
      rcases (ZMod.natCast_eq_zero_iff a 3).mp (hzm a b hab0).1 with ⟨a', rfl⟩
      rcases (ZMod.natCast_eq_zero_iff b 3).mp (hzm _ b hab0).2 with ⟨b', rfl⟩
      have hm9 : m = 9 * (a' ^ 2 + b' ^ 2) := by linarith
      have hm' : a' ^ 2 + b' ^ 2 ≠ 0 := by omega
      have h9f : (9 : ℕ).factorization 3 = 2 := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_three]
        simp
      rw [hm9, Nat.factorization_mul (by norm_num) hm', Finsupp.add_apply, h9f]
      rcases ih (a' ^ 2 + b' ^ 2) (by omega) a' b' rfl hm' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · exact ⟨0, Nat.factorization_eq_zero_of_not_dvd hdvd⟩
private theorem even_ord3Rat_gaussNorm (u : (QuadraticAlgebra ℚ (-1) 0)ˣ) : ∃ k : ℤ, ord3Rat
    (QuadraticAlgebra.norm u.val) = 2 * k := by
  let z := u.val
  let A : ℤ := z.re.num * (z.im.den : ℤ)
  let B : ℤ := z.im.num * (z.re.den : ℤ)
  let D : ℕ := z.re.den * z.im.den
  have hD_nz : D ≠ 0 := mul_ne_zero z.re.den_nz z.im.den_nz
  have hDsq_ne : ((D ^ 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hD_nz
  have hprod : QuadraticAlgebra.norm z * ((D ^ 2 : ℕ) : ℚ) = ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) :
    ℚ) := by
    have habs : ∀ x : ℤ, ((x.natAbs ^ 2 : ℕ) : ℚ) = (x : ℚ) ^ 2 := fun x => by
      rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [QuadraticAlgebra.norm_def, Nat.cast_add, habs, habs]
    dsimp [A, B, D]
    push_cast
    rw [(div_eq_iff (by positivity)).mp (Rat.num_div_den z.re),
      (div_eq_iff (by positivity)).mp (Rat.num_div_den z.im)]
    ring
  have hAB_ne : A.natAbs ^ 2 + B.natAbs ^ 2 ≠ 0 := fun h0 =>
    mul_ne_zero (gaussianRat_norm_ne_zero u) hDsq_ne (by rw [hprod, h0, Nat.cast_zero])
  rcases even_factorization_three_sum_sq _ A.natAbs B.natAbs rfl hAB_ne with ⟨m₁, hm₁⟩
  have hmul := ord3Rat_mul (gaussianRat_norm_ne_zero u) hDsq_ne
  have hnat : ∀ n : ℕ, ord3Rat (n : ℚ) = (n.factorization 3 : ℤ) := fun n => by simp [ord3Rat]
  rw [hprod, hnat, hnat, hm₁, sq, Nat.factorization_mul hD_nz hD_nz, Finsupp.add_apply] at hmul
  exact ⟨(m₁ : ℤ) - (D.factorization 3 : ℤ), by omega⟩
/-- Local `3`-adic inert quadratic character `ω_3 : ℚˣ →* ℂˣ` (`q ↦ (-1)^{v_3(q)}`). -/
def padic3InertChar : ℚˣ →* ℂˣ where
  toFun a := (-1 : ℂˣ) ^ ord3Rat a.val
  map_one' := by simp [ord3Rat]
  map_mul' a b := by rw [Units.val_mul, ord3Rat_mul a.ne_zero b.ne_zero, zpow_add]
/-- Local `3`-adic unramified splitting character `χ_3 : ℚ(i)ˣ →* ℂˣ` (`u ↦ (-1)^{v_3(N u)/2}`). -/
def padic3GaussSplitChar : (QuadraticAlgebra ℚ (-1) 0)ˣ →* ℂˣ where
  toFun u := (-1 : ℂˣ) ^ (ord3Rat (QuadraticAlgebra.norm u.val) / 2)
  map_one' := by simp [ord3Rat]
  map_mul' u v := by
    rcases even_ord3Rat_gaussNorm u with ⟨ku, hku⟩
    rcases even_ord3Rat_gaussNorm v with ⟨kv, hkv⟩
    have huv : ord3Rat (QuadraticAlgebra.norm (u * v).val) = 2 * (ku + kv) := by
      rw [Units.val_mul, map_mul, ord3Rat_mul (gaussianRat_norm_ne_zero u)
        (gaussianRat_norm_ne_zero v), hku, hkv]
      ring
    rw [huv, hku, hkv, show 2 * (ku + kv) / 2 = ku + kv by omega, show 2 * ku / 2 = ku by omega,
      show 2 * kv / 2 = kv by omega, zpow_add]
/-- First closed `0`-binder ground producer of `DualUnitaryPair` (`2 × 2`, `discParam = -1`). -/
def gaussDualPairStd : DualUnitaryPair ℚ 2 2 := ⟨-1, 1, Matrix.diagonal ![2, 3]⟩
/-- Second closed `0`-binder ground producer of `DualUnitaryPair` (`3 × 2`, `discParam = -4`). -/
def gaussDualPairIndef : DualUnitaryPair ℚ 3 2 :=
  ⟨-4, Matrix.diagonal ![1, -1, 2], Matrix.of ![![0, 1], ![1, 0]]⟩
/-- First closed `0`-binder ground producer of `PerrinRaoFactor` (Archimedean `v = ∞`, `n = 2`). -/
def archPerrinRao : PerrinRaoFactor ℚ := ⟨2, 1, 1, realSignChar⟩
/-- Second closed `0`-binder ground producer of `PerrinRaoFactor` (`3`-adic inert, `n = 3`). -/
def padic3PerrinRao : PerrinRaoFactor ℚ := ⟨3, -1, complexUnitI, padic3InertChar⟩
/-- First closed `0`-binder ground producer of `LocalSplitChoice` (Archimedean). -/
def archSplitChoice : LocalSplitChoice ℚ (-1) := ⟨archPerrinRao, archGaussSplitChar⟩
/-- Second closed `0`-binder ground producer of `LocalSplitChoice` (`3`-adic inert). -/
def padic3SplitChoice : LocalSplitChoice ℚ (-1) := ⟨padic3PerrinRao, padic3GaussSplitChar⟩
/-- Closed `0`-binder verification of `SplitParityLaw` for `archSplitChoice`. -/
theorem archSplitChoice_splitParityLaw : SplitParityLaw (-1 : ℚ) archSplitChoice := by
  have hqs : ∀ a : ℚˣ, realSignChar a ^ 2 = 1 := fun a => by
    change (if (0 : ℚ) < a.val then (1 : ℂˣ) else -1) ^ 2 = 1
    split_ifs
    · exact one_pow 2
    · exact Units.ext (by norm_num)
  refine ⟨⟨by decide, one_pow 2, norm_one, hqs, fun z => ?_⟩, fun u => ?_, fun a => ?_⟩
  · change (if (0 : ℚ) < QuadraticAlgebra.norm z.val then (1 : ℂˣ) else -1) = 1
    have hnn : (0 : ℚ) ≤ QuadraticAlgebra.norm z.val := by
      rw [QuadraticAlgebra.norm_def]
      nlinarith [mul_self_nonneg z.val.re, mul_self_nonneg z.val.im]
    exact ite_eq_left_iff.mpr fun hn =>
      (hn (lt_of_le_of_ne hnn (gaussianRat_norm_ne_zero z).symm)).elim
  · have hconj : gaussToComplexHom (star u.val) = star (gaussToComplexHom u.val) :=
      Complex.ext (by simp [gaussToComplexHom, QuadraticAlgebra.re_star])
        (by simp [gaussToComplexHom, QuadraticAlgebra.im_star])
    let wu : ℂˣ := Units.map gaussToComplexHom.toMonoidHom u
    dsimp [archSplitChoice, archGaussSplitChar]
    rw [Units.val_div_eq_div_val]
    change ‖wu.val / gaussToComplexHom (star u.val)‖ = 1
    rw [hconj, norm_div, norm_star]
    exact div_self (norm_ne_zero_iff.mpr wu.ne_zero)
  · dsimp [archSplitChoice, archPerrinRao]
    rw [hqs a]
    have hst : star (quadBaseUnit (-1 : ℚ) a).val = (quadBaseUnit (-1 : ℚ) a).val :=
      QuadraticAlgebra.ext (by simp [quadBaseUnit]) (by simp [quadBaseUnit])
    refine Units.ext ?_
    dsimp [archGaussSplitChar]
    rw [Units.val_div_eq_div_val]
    change gaussToComplexHom (quadBaseUnit (-1 : ℚ) a).val / gaussToComplexHom (star (quadBaseUnit
      (-1 : ℚ) a).val) = 1
    rw [hst]
    exact div_self (Units.map gaussToComplexHom.toMonoidHom (quadBaseUnit (-1 : ℚ) a)).ne_zero
/-- Closed `0`-binder verification of `PerrinRaoLaw` for `archPerrinRao`. -/
theorem archPerrinRao_perrinRaoLaw : PerrinRaoLaw (-1 : ℚ) archPerrinRao :=
  archSplitChoice_splitParityLaw.1
/-- Closed `0`-binder verification of `SplitParityLaw` for `padic3SplitChoice`. -/
theorem padic3SplitChoice_splitParityLaw : SplitParityLaw (-1 : ℚ) padic3SplitChoice := by
  have hm1sq : (-1 : ℂˣ) ^ 2 = 1 := Units.ext (by norm_num)
  have hm1z : (-1 : ℂˣ) ^ (2 : ℤ) = 1 := Units.ext (by norm_num)
  have hneg1_even : ∀ k : ℤ, (-1 : ℂˣ) ^ (2 * k) = 1 := fun k => by rw [zpow_mul, hm1z, one_zpow]
  have hneg1_sq : ∀ k : ℤ, ((-1 : ℂˣ) ^ k) ^ 2 = 1 := fun k => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm k]
    exact hneg1_even k
  refine ⟨⟨by decide, hm1sq, Complex.norm_I, fun _ => hneg1_sq _, fun z => ?_⟩,
    fun _ => norm_eq_one_of_sq_eq_one (hneg1_sq _), fun a => ?_⟩
  · rcases even_ord3Rat_gaussNorm z with ⟨k, hk⟩
    change (-1 : ℂˣ) ^ ord3Rat (QuadraticAlgebra.norm z.val) = 1
    rw [hk, hneg1_even]
  · dsimp [padic3SplitChoice, padic3GaussSplitChar, padic3PerrinRao, padic3InertChar, quadBaseUnit]
    rw [QuadraticAlgebra.norm_algebraMap, sq, ord3Rat_mul a.ne_zero a.ne_zero,
      show (ord3Rat a.val + ord3Rat a.val) / 2 = ord3Rat a.val by omega,
      show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hneg1_sq, one_mul]
/-- Diagonal unitary constructor over `ℚ(i)` from norm-1 diagonal entries. -/
def diagGaussUnitary {m : ℕ} (v : Fin m → QuadraticAlgebra ℚ (-1) 0) (hv : ∀ i : Fin m,
    QuadraticAlgebra.norm (v i) = 1) : unitaryNormOneSubgroup (-1 : ℚ) (1 : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ (-1) 0)) :=
  have hm1 : (fun i => v i * star (v i)) = fun _ => 1 := funext fun i => by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hv i, map_one]
  have hm2 : (fun i => star (v i) * v i) = fun _ => 1 := funext fun i => by
    rw [mul_comm, congrFun hm1 i]
  ⟨⟨Matrix.diagonal v, Matrix.diagonal (fun i => star (v i)),
    by rw [Matrix.diagonal_mul_diagonal, hm1, Matrix.diagonal_one],
    by rw [Matrix.diagonal_mul_diagonal, hm2, Matrix.diagonal_one]⟩,
    ⟨by
      unfold MemUnitary
      rw [show sigmaConjTranspose (starRingEnd (QuadraticAlgebra ℚ (-1) 0)) (Matrix.diagonal v) =
          Matrix.diagonal (fun i => star (v i)) from Matrix.ext fun i j => (eq_or_ne i j).elim
        (fun h => h ▸ by simp [Matrix.diagonal_apply_eq, starRingEnd_apply]) fun h => by
          rw [sigmaConjTranspose_apply, Matrix.diagonal_apply_ne _ h.symm, Matrix.diagonal_apply_ne
            _ h, map_zero],
        Matrix.mul_one, Matrix.diagonal_mul_diagonal, hm2, Matrix.diagonal_one],
     by
      rw [Matrix.det_diagonal, map_prod]
      exact Finset.prod_eq_one fun i _ => hv i⟩⟩
/-- Matrix projection of `diagGaussUnitary`. -/
@[scoped simp] theorem diagGaussUnitary_val {m : ℕ} (v : Fin m → QuadraticAlgebra ℚ (-1) 0)
    (hv : ∀ i : Fin m, QuadraticAlgebra.norm (v i) = 1) :
    (diagGaussUnitary v hv).1.val = Matrix.diagonal v := rfl
private theorem norm_omega_gauss : QuadraticAlgebra.norm (QuadraticAlgebra.omega : QuadraticAlgebra
    ℚ (-1) 0) = 1 := by simp [QuadraticAlgebra.omega, QuadraticAlgebra.norm_def]
/-- Concrete `2 × 2` unitary matrix `diag(i, 1)` over `ℚ(i)` of Cayley rank `1`. -/
def gaussUnitary2Rank1 : unitaryNormOneSubgroup (-1 : ℚ) (1 : Matrix (Fin 2) (Fin 2)
    (QuadraticAlgebra ℚ (-1) 0)) :=
  diagGaussUnitary ![QuadraticAlgebra.omega, 1]
    (by exact Fin.forall_fin_two.mpr ⟨norm_omega_gauss, QuadraticAlgebra.norm_one⟩)
/-- Concrete `2 × 2` unitary matrix `diag(i, -1)` over `ℚ(i)` of Cayley rank `2`. -/
def gaussUnitary2Rank2 : unitaryNormOneSubgroup (-1 : ℚ) (1 : Matrix (Fin 2) (Fin 2)
    (QuadraticAlgebra ℚ (-1) 0)) :=
  diagGaussUnitary ![QuadraticAlgebra.omega, -1]
    (by exact Fin.forall_fin_two.mpr ⟨norm_omega_gauss, by simp⟩)
/-- Concrete `3 × 3` Pythagorean unitary matrix `diag(3/5 + 4/5 i, 1, 1)` of Cayley rank `1`. -/
def gaussUnitary3Rank1 : unitaryNormOneSubgroup (-1 : ℚ) (1 : Matrix (Fin 3) (Fin 3)
    (QuadraticAlgebra ℚ (-1) 0)) :=
  diagGaussUnitary ![⟨3 / 5, 4 / 5⟩, 1, 1] (by
    exact Fin.forall_fin_succ.mpr ⟨by norm_num [QuadraticAlgebra.norm_def],
      Fin.forall_fin_two.mpr ⟨QuadraticAlgebra.norm_one, QuadraticAlgebra.norm_one⟩⟩)
/-- Concrete `3 × 3` unitary matrix `diag(i, -1, 1)` over `ℚ(i)` of Cayley rank `2`. -/
def gaussUnitary3Rank2 : unitaryNormOneSubgroup (-1 : ℚ) (1 : Matrix (Fin 3) (Fin 3)
    (QuadraticAlgebra ℚ (-1) 0)) :=
  diagGaussUnitary ![QuadraticAlgebra.omega, -1, 1] (by
    exact Fin.forall_fin_succ.mpr
      ⟨norm_omega_gauss, Fin.forall_fin_two.mpr ⟨by simp, QuadraticAlgebra.norm_one⟩⟩)
/-- First closed `0`-binder ground producer of `MetaplecticExt` (Archimedean, `m = 2`). -/
def archMetaplecticElem : MetaplecticExt rat_sq_ne_neg_one archPerrinRao (1 : Matrix (Fin 2) (Fin
    2) (QuadraticAlgebra ℚ (-1) 0)) :=
  kudlaSplitHom rat_sq_ne_neg_one archSplitChoice (by decide) archSplitChoice_splitParityLaw 1
    gaussUnitary2Rank1
/-- Second closed `0`-binder ground producer of `MetaplecticExt` (`3`-adic, `m = 3`). -/
def padic3MetaplecticElem : MetaplecticExt rat_sq_ne_neg_one padic3PerrinRao
    (1 : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra ℚ (-1) 0)) := ⟨gaussUnitary3Rank2, -1⟩
/-- Closed `0`-binder evaluation of Cayley ranks `j = 1, 2` on the `2 × 2` and `3 × 3` matrices. -/
theorem gaussUnitary_cayleyRank_eval : cayleyRank gaussUnitary2Rank1.1.val = 1 ∧ cayleyRank
    gaussUnitary2Rank2.1.val = 2 ∧ cayleyRank gaussUnitary3Rank1.1.val = 1 ∧ cayleyRank
    gaussUnitary3Rank2.1.val = 2 := by
  have hdc : ∀ {m : ℕ} (v : Fin m → QuadraticAlgebra ℚ (-1) 0) (s : Finset (Fin m)), (∀ i : Fin m,
    (v i - 1 ≠ 0) ↔ i ∈ s) → cayleyRank (Matrix.diagonal v) = s.card :=
    fun {m} v s hs => by
      rw [cayleyRank, show Matrix.diagonal v - 1 = Matrix.diagonal (fun i => v i - 1) from
        Matrix.ext fun i j => (eq_or_ne i j).elim (fun h => h ▸ by simp)
          fun h => by simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h],
        Matrix.rank_diagonal, Fintype.card_subtype,
        show (Finset.univ.filter fun i : Fin m => v i - 1 ≠ 0) = s from Finset.ext fun i => by
          simp [hs i]]
  have hω : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-1) 0) - 1 ≠ 0 :=
    fun h => absurd (congrArg QuadraticAlgebra.im h)
      (by simp [QuadraticAlgebra.im_omega, QuadraticAlgebra.im_one])
  have hm : (-1 : QuadraticAlgebra ℚ (-1) 0) - 1 ≠ 0 := fun h => by
    have hr : (-1 : ℚ) - 1 = 0 := by
      simpa [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] using
        congrArg QuadraticAlgebra.re h
    norm_num at hr
  have hp : (⟨3 / 5, 4 / 5⟩ : QuadraticAlgebra ℚ (-1) 0) - 1 ≠ 0 :=
    fun h => absurd (congrArg QuadraticAlgebra.im h) (by norm_num [QuadraticAlgebra.im_one])
  exact ⟨(congrArg cayleyRank (diagGaussUnitary_val _ _)).trans
      (hdc _ {0} (Fin.forall_fin_two.mpr ⟨by simp [hω], by simp⟩)),
    (congrArg cayleyRank (diagGaussUnitary_val _ _)).trans
      ((hdc _ {0, 1} (Fin.forall_fin_two.mpr ⟨by simp [hω], by simp [hm]⟩)).trans (by decide)),
    (congrArg cayleyRank (diagGaussUnitary_val _ _)).trans
      (hdc _ {0} (Fin.forall_fin_succ.mpr
        ⟨by simp [hp], Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩)),
    (congrArg cayleyRank (diagGaussUnitary_val _ _)).trans ((hdc _ {0, 1}
      (Fin.forall_fin_succ.mpr
        ⟨by simp [hω], Fin.forall_fin_two.mpr ⟨by simp [hm], by simp⟩⟩)).trans
        (by decide))⟩
private theorem hermFormE_gaussDualPairStd : hermFormE gaussDualPairStd = 1 :=
  Matrix.ext fun i j => (eq_or_ne i j).elim
    (fun h => h ▸ QuadraticAlgebra.ext
      (by simp [gaussDualPairStd, hermFormE, QuadraticAlgebra.re_one])
      (by simp [gaussDualPairStd, hermFormE, QuadraticAlgebra.im_one]))
    fun h => QuadraticAlgebra.ext (by simp [gaussDualPairStd, hermFormE, Matrix.one_apply_ne h])
      (by simp [gaussDualPairStd, hermFormE, Matrix.one_apply_ne h])
/-- Closed `0`-binder field evaluation of `gaussDualPairStd`, `gaussDualPairIndef`, and `ι_W`. -/
theorem gaussDualPair_symplectic_eval : gaussDualPairStd.discParam + gaussDualPairIndef.discParam =
    -5 ∧ gaussDualPairStd.hermGram.det + gaussDualPairIndef.hermGram.det = -1 ∧
    gaussDualPairStd.skewGram.det + gaussDualPairIndef.skewGram.det = 5 ∧ MemSymplectic
    (symplecticRestrict gaussDualPairStd gaussUnitary2Rank1.1.val) := by
  have hs1 : gaussDualPairStd.skewGram.det = 6 := by
    norm_num [gaussDualPairStd, Matrix.det_diagonal, Fin.prod_univ_two]
  exact ⟨by norm_num [gaussDualPairStd, gaussDualPairIndef],
    by norm_num [gaussDualPairStd, gaussDualPairIndef, Matrix.det_diagonal, Fin.prod_univ_three],
    by norm_num [hs1, gaussDualPairIndef, Matrix.det_fin_two],
    memSymplectic_symplecticRestrict (by decide) (by decide) gaussDualPairStd
      (by simp [gaussDualPairStd]) (by simp [gaussDualPairStd]) (by simp [gaussDualPairStd])
      (hs1.symm ▸ isUnit_iff_ne_zero.mpr (by norm_num))
      (hermFormE_gaussDualPairStd.symm ▸ gaussUnitary2Rank1.2.1)⟩
/-- Closed `0`-binder evaluation of `tensorGram`, `hermFormE`, and `IsSigmaHermitian`. -/
theorem gaussDualPair_gram_eval : (tensorGram gaussDualPairStd).det = 36 ∧ (hermFormE
    gaussDualPairStd).det = 1 ∧ IsSigmaHermitian (starRingEnd (QuadraticAlgebra ℚ
    gaussDualPairStd.discParam 0)) (hermFormE gaussDualPairStd) ∧ IsSigmaHermitian (starRingEnd
    (QuadraticAlgebra ℚ gaussDualPairIndef.discParam 0)) (hermFormE gaussDualPairIndef) :=
  ⟨by norm_num [tensorGram, gaussDualPairStd, Matrix.det_kronecker, Matrix.det_diagonal,
      Fin.prod_univ_two],
   by rw [hermFormE_gaussDualPairStd, Matrix.det_one],
   isSigmaHermitian_hermFormE gaussDualPairStd (by simp [gaussDualPairStd]),
   isSigmaHermitian_hermFormE gaussDualPairIndef (by simp [gaussDualPairIndef])⟩
/-- Closed `0`-binder field evaluation of `archPerrinRao`, `padic3PerrinRao`, `complexUnitI`. -/
theorem perrinRaoProducers_fields_eval : archPerrinRao.dimW + padic3PerrinRao.dimW = 5 ∧
    archPerrinRao.hasseSign * padic3PerrinRao.hasseSign = -1 ∧ archPerrinRao.weilPhase *
    padic3PerrinRao.weilPhase = complexUnitI ∧ ord3Rat 9 = 2 := by
  refine ⟨by decide, by simp [archPerrinRao, padic3PerrinRao],
    by simp [archPerrinRao, padic3PerrinRao], ?_⟩
  have h9 : (9 : ℕ).factorization 3 = 2 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  simp [ord3Rat, h9]
/-- Closed `0`-binder evaluation of `realSignChar`, `padic3InertChar`, and split characters. -/
theorem localChars_producers_eval : realSignChar (-1) = -1 ∧ padic3InertChar (Units.mk0 3 (by
    norm_num)) = -1 ∧ archGaussSplitChar 1 = 1 ∧ padic3GaussSplitChar 1 = 1 := by
  refine ⟨by simp [realSignChar], ?_, map_one _, map_one _⟩
  dsimp [padic3InertChar]
  rw [show ord3Rat 3 = 1 by simp [ord3Rat, Nat.Prime.factorization_self Nat.prime_three], zpow_one]
/-- Closed `0`-binder evaluation of `archSplitChoice`, `padic3SplitChoice`, `gaussToComplexHom`. -/
theorem splitChoiceProducers_eval : archSplitChoice.splitChar (-1) = 1 ∧
    padic3SplitChoice.splitChar (quadBaseUnit (-1 : ℚ) (Units.mk0 3 (by norm_num))) = -1 ∧
    gaussToComplexHom QuadraticAlgebra.omega = Complex.I :=
  ⟨by
    rw [show (-1 : (QuadraticAlgebra ℚ (-1) 0)ˣ) = quadBaseUnit (-1 : ℚ) (-1) from
      Units.ext (by simp [quadBaseUnit]), archSplitChoice_splitParityLaw.2.2 (-1)]
    exact (congrArg (· ^ 2) localChars_producers_eval.1).trans (Units.ext (by norm_num)),
   (padic3SplitChoice_splitParityLaw.2.2 _).trans
     ((congrArg (· ^ 3) localChars_producers_eval.2.1).trans (Units.ext (by norm_num))),
   by simp [gaussToComplexHom, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]⟩
/-- Closed `0`-binder field evaluation of `archMetaplecticElem` and `padic3MetaplecticElem`. -/
theorem metaplecticProducers_eval : archMetaplecticElem.baseElem = gaussUnitary2Rank1 ∧
    padic3MetaplecticElem.fiberPhase = -1 ∧ 1 * archMetaplecticElem = archMetaplecticElem ∧
    padic3MetaplecticElem * 1 = padic3MetaplecticElem := ⟨by rfl, rfl, one_mul _, mul_one _⟩
/-- Mismatched local splitting choice violating `χ(-1) = ω(-1)^n` (`n = 1`). -/
def mismatchedParityChoice : LocalSplitChoice ℚ (-1) :=
  ⟨⟨1, 1, complexUnitI, realSignChar⟩, padic3GaussSplitChar⟩
/-- Negation `-I_3` inside `unitaryNormOneSubgroup (-1) 1` on `Fin 3`. -/
def negOneUnitary3 : unitaryNormOneSubgroup (-1 : ℚ) (1 : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra
    ℚ (-1) 0)) :=
  ⟨-1, ⟨(memUnitary_one_and_neg_one _ 1).2, by
    rw [Units.val_neg, Units.val_one, Matrix.det_neg, Fintype.card_fin, Matrix.det_one, mul_one,
      show ((-1 : QuadraticAlgebra ℚ (-1) 0)) ^ 3 = -1 by norm_num]
    simp⟩⟩
/-- Closed `0`-binder positive evaluation of `mismatchedParityChoice` and `negOneUnitary3`. -/
theorem mismatchedParity_eval : mismatchedParityChoice.splitChar (-1) = 1 ∧
    mismatchedParityChoice.factor.quadChar (-1) = -1 ∧ cayleyRank negOneUnitary3.1.val = 3 ∧
    (detNormOneHom (-1 : ℚ) 1 negOneUnitary3).1 = -1 :=
  ⟨by simp [mismatchedParityChoice, padic3GaussSplitChar, ord3Rat], localChars_producers_eval.1,
   cayleyRank_neg_one, Units.ext (by
     change (-1 : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra ℚ (-1) 0)).det = -1
     norm_num [Matrix.det_neg])⟩
/-- **Sharpness Counterexample 1 (Parity Mismatch at `-I_3`)**: cocycle trivialization fails. -/
theorem parity_mismatch_breaks_cocycle :
    mismatchedParityChoice.splitChar (-1) ≠
        mismatchedParityChoice.factor.quadChar (-1) ^ mismatchedParityChoice.factor.dimW ∧
      perrinRaoCocycle rat_sq_ne_neg_one mismatchedParityChoice.factor
          negOneUnitary3 negOneUnitary3 ≠
        kudlaSplitMap rat_sq_ne_neg_one mismatchedParityChoice (negOneUnitary3 * negOneUnitary3) /
          (kudlaSplitMap rat_sq_ne_neg_one mismatchedParityChoice negOneUnitary3 *
            kudlaSplitMap rat_sq_ne_neg_one mismatchedParityChoice negOneUnitary3) := by
  let S := mismatchedParityChoice
  let g := negOneUnitary3
  have heval := mismatchedParity_eval
  have h1ne : (1 : ℂˣ) ≠ -1 := fun h => absurd (congrArg (fun u : ℂˣ => (u : ℂ)) h) (by norm_num)
  refine ⟨heval.1.symm ▸ (pow_one (S.factor.quadChar (-1))).symm ▸ heval.2.1.symm ▸ h1ne, ?_⟩
  have hmul1 : g * g = 1 := Subtype.ext (Units.ext (by simp [g, negOneUnitary3]))
  have hlw : lerayWallDefect g.1.val g.1.val = 6 := by
    rw [lerayWallDefect, heval.2.2.1, show g.1.val * g.1.val = 1 from congrArg (·.1.val) hmul1,
      cayleyRank_one]
  let hd0 : (-1 : ℚ) ≠ 0 := fun h0 => rat_sq_ne_neg_one 0 (by rw [sq, mul_zero, h0])
  set uNeg := detNormOneHom (-1 : ℚ) 1 g
  have htau_neg : (tauHilbertUnit hd0 uNeg).val = QuadraticAlgebra.omega :=
    (isUnit_tauHilbert hd0 (congrArg Units.val uNeg.2)).unit_spec.trans
      (by rw [congrArg Units.val heval.2.2.2, Units.val_neg, Units.val_one, tauHilbert_neg_one])
  have hhc : hilbertCocycleUnit hd0 uNeg uNeg = -1 := quadBaseUnit_injective (-1 : ℚ) (by
    rw [quadBaseUnit_hilbertCocycle, show uNeg * uNeg = 1 by rw [← map_mul, hmul1, map_one],
      tauHilbertUnit_one, show tauHilbertUnit hd0 uNeg * tauHilbertUnit hd0 uNeg = -1 from
        Units.ext (QuadraticAlgebra.ext
          (by simp [Units.val_mul, htau_neg, QuadraticAlgebra.omega_mul_omega_eq_mk])
          (by simp [Units.val_mul, htau_neg, QuadraticAlgebra.omega_mul_omega_eq_mk]))]
    exact Units.ext (by simp [quadBaseUnit]))
  have hI6 : complexUnitI ^ 6 = -1 := Units.ext (by
    change Complex.I ^ (2 * 3) = -1
    rw [pow_mul, Complex.I_sq]
    norm_num)
  have hlhs : perrinRaoCocycle rat_sq_ne_neg_one S.factor g g = 1 := by
    unfold perrinRaoCocycle
    dsimp [S, mismatchedParityChoice]
    rw [hlw, hhc, pow_one, localChars_producers_eval.1, one_mul, hI6]
    exact Units.ext (by norm_num)
  have htau_chi : padic3GaussSplitChar (tauHilbertUnit hd0 uNeg) = 1 := by
    simp [padic3GaussSplitChar, htau_neg, norm_omega_gauss, ord3Rat]
  have hrhs : kudlaSplitMap rat_sq_ne_neg_one S (g * g) / (kudlaSplitMap rat_sq_ne_neg_one S g *
    kudlaSplitMap rat_sq_ne_neg_one S g) = -1 := by
    rw [hmul1, kudlaSplitMap_one]
    unfold kudlaSplitMap
    dsimp [S, mismatchedParityChoice]
    rw [show cayleyRank g.1.val = 3 from heval.2.2.1, htau_chi, one_mul, pow_one, pow_zero,
      mul_one, mul_one, ← pow_add, inv_pow, hI6, inv_neg, inv_one, div_neg, div_one]
  exact hlhs.symm ▸ hrhs.symm ▸ h1ne
/-- Characteristic-2 collapse evaluation: `cayleyRank (-I_2) = 0` over `ZMod 2`. -/
theorem cayleyRank_neg_one_zmod_two : cayleyRank (-1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
  rw [show (-1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 from Matrix.ext
    (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
      Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩), cayleyRank_one]
/-- **Sharpness Counterexample 2 (Char-2 Collapse)**: `cayleyRank (-I_2) ≠ 2` on `ZMod 2`. -/
theorem cayleyRank_zmod_two_ne_dim : cayleyRank (-1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 2 := by
  rw [cayleyRank_neg_one_zmod_two]
  decide
/-- Positive evaluation of the dichotomy sign flip on `negOneUnitary3` and `gaussUnitary2Rank1`. -/
theorem kudlaSplitMap_dichotomy_odd_eq : kudlaSplitMap rat_sq_ne_neg_one (flipHasseChoice (-1 : ℚ)
    archSplitChoice) negOneUnitary3 = -kudlaSplitMap rat_sq_ne_neg_one archSplitChoice
    negOneUnitary3 ∧ kudlaSplitMap rat_sq_ne_neg_one (flipHasseChoice (-1 : ℚ) archSplitChoice)
    gaussUnitary2Rank1 = -kudlaSplitMap rat_sq_ne_neg_one archSplitChoice gaussUnitary2Rank1 :=
  ⟨by simpa [mismatchedParity_eval.2.2, show (-1 : ℂˣ) ^ 3 = -1 from Units.ext (by norm_num)]
      using kudlaSplitMap_flipHasseChoice rat_sq_ne_neg_one archSplitChoice negOneUnitary3,
   by simpa [gaussUnitary_cayleyRank_eval.1]
      using kudlaSplitMap_flipHasseChoice rat_sq_ne_neg_one archSplitChoice gaussUnitary2Rank1⟩
/-- **Sharpness Counterexample 3 (Theta Dichotomy Sign Flip)**: `β_{W⁻} ≠ β_{W⁺}` at odd rank. -/
theorem kudlaSplitMap_dichotomy_odd_ne : kudlaSplitMap rat_sq_ne_neg_one (flipHasseChoice (-1 : ℚ)
    archSplitChoice) negOneUnitary3 ≠ kudlaSplitMap rat_sq_ne_neg_one archSplitChoice
    negOneUnitary3 := by
  rw [kudlaSplitMap_dichotomy_odd_eq.1]
  intro h
  have hc := congrArg (fun u : ℂˣ => (u : ℂ)) h
  rw [Units.val_neg] at hc
  exact mul_ne_zero two_ne_zero (Units.ne_zero _) (show (2 : ℂ) * ((kudlaSplitMap rat_sq_ne_neg_one
    archSplitChoice negOneUnitary3 : ℂˣ) : ℂ) = 0
      by linear_combination -hc)

end RepresentationTheory.WeilRepresentation.KudlaUnitarySplit
end
