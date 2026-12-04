module

public import PaperLib.NumberTheory.ModularForms.UnitaryGroup

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-Block Skew-Hermitian Forms and Unitary Tube Parabolic Embeddings

This module constructs the block skew-Hermitian forms, split unitary embeddings, Klingen/Siegel
Levi homomorphisms, and Heisenberg unipotent subgroups underlying unitary groups of signature
$(r, s) = (s + t, s)$ over an arbitrary commutative `StarRing`.

## Main declarations

* `UnitarySimilitude.tubeCol`, `UnitarySimilitude.tubeRow`: vertical and horizontal two-block
  rectangular matrix constructors with block multiplication and conjugate-transpose rules.
* `UnitarySimilitude.tubeTopIncl`, `UnitarySimilitude.skewTubeForm`,
  `UnitarySimilitude.skewTubeFormInv`, `UnitarySimilitude.skewTubeFormGL`: the
  $(s + t + s) \times (s + t + s)$ skew-Hermitian form $S_{\gamma_0}$ and its explicit inverse.
* `UnitarySimilitude.skewSplitForm`, `UnitarySimilitude.tubeSplitEmbedMat`,
  `UnitarySimilitude.tubeSplitEmbedGL`, `UnitarySimilitude.tubeSplitEmbedU`,
  `UnitarySimilitude.tubeSimilitudeFiber`, `UnitarySimilitude.tubeSplitEmbedGU`: split skew form
  $J_s$ and natural embeddings of $\mathrm{U}(J_s)$ and
  $\mathrm{GU}(J_s) \times_{R^\times} \mathrm{GU}(\gamma_0)$ into $\mathrm{U}(S_{\gamma_0})$ and
  $\mathrm{GU}(S_{\gamma_0})$.
* `UnitarySimilitude.tubeLeviToGU`, `UnitarySimilitude.tubeHeisenbergMat`,
  `UnitarySimilitude.tubeHeisenbergGL`, `UnitarySimilitude.tubeHeisenbergToU`: Levi embedding
  $\mathrm{GL}_s(R) \times \mathrm{GU}(\gamma_0) \to \mathrm{GU}(S_{\gamma_0})$ and Heisenberg
  unipotent matrices $\mathbf{n}(w, z) \in \mathrm{U}(S_{\gamma_0})$ with exact cocycle law.
-/

public section

open Matrix

namespace UnitarySimilitude

/-! ### Rectangular Two-Block Matrix Constructors `tubeCol` and `tubeRow` -/

/-- Vertical two-block matrix $\begin{bmatrix} A \\ B \end{bmatrix}$ in
$M_{(s \oplus t) \times p}$. -/
def tubeCol {s t p α : Type*} (A : Matrix s p α) (B : Matrix t p α) : Matrix (s ⊕ t) p α :=
  Matrix.of (Sum.elim A B)

/-- Horizontal two-block matrix $\begin{bmatrix} C & D \end{bmatrix}$ in
$M_{p \times (s \oplus t)}$. -/
def tubeRow {p s t α : Type*} (C : Matrix p s α) (D : Matrix p t α) : Matrix p (s ⊕ t) α :=
  Matrix.of fun i ↦ Sum.elim (C i) (D i)

@[simp]
theorem tubeCol_inl {s t p α : Type*} (A : Matrix s p α) (B : Matrix t p α) (i : s) (j : p) :
    tubeCol A B (Sum.inl i) j = A i j := by
  rfl

@[simp]
theorem tubeCol_inr {s t p α : Type*} (A : Matrix s p α) (B : Matrix t p α) (i : t) (j : p) :
    tubeCol A B (Sum.inr i) j = B i j := by
  rfl

@[simp]
theorem tubeRow_inl {p s t α : Type*} (C : Matrix p s α) (D : Matrix p t α) (i : p) (j : s) :
    tubeRow C D i (Sum.inl j) = C i j := by
  rfl

@[simp]
theorem tubeRow_inr {p s t α : Type*} (C : Matrix p s α) (D : Matrix p t α) (i : p) (j : t) :
    tubeRow C D i (Sum.inr j) = D i j := by
  rfl

@[simp]
theorem tubeCol_inj {s t p α : Type*} {A A' : Matrix s p α} {B B' : Matrix t p α} :
    tubeCol A B = tubeCol A' B' ↔ A = A' ∧ B = B' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hB⟩ ↦ by rw [hA, hB]⟩
  · ext i j; exact congrFun (congrFun h (Sum.inl i)) j
  · ext i j; exact congrFun (congrFun h (Sum.inr i)) j

@[simp]
theorem tubeRow_inj {p s t α : Type*} {C C' : Matrix p s α} {D D' : Matrix p t α} :
    tubeRow C D = tubeRow C' D' ↔ C = C' ∧ D = D' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hC, hD⟩ ↦ by rw [hC, hD]⟩
  · ext i j; exact congrFun (congrFun h i) (Sum.inl j)
  · ext i j; exact congrFun (congrFun h i) (Sum.inr j)

@[simp]
theorem tubeCol_submatrix {s t p α : Type*} (Z : Matrix (s ⊕ t) p α) :
    tubeCol (Z.submatrix Sum.inl id) (Z.submatrix Sum.inr id) = Z := by
  ext x j; cases x <;> rfl

@[simp]
theorem tubeCol_zero {s t p α : Type*} [Zero α] :
    tubeCol (0 : Matrix s p α) (0 : Matrix t p α) = 0 := by
  ext x j; cases x <;> rfl

@[simp]
theorem tubeRow_zero {p s t α : Type*} [Zero α] :
    tubeRow (0 : Matrix p s α) (0 : Matrix p t α) = 0 := by
  ext i y; cases y <;> rfl

@[simp]
theorem tubeCol_add {s t p α : Type*} [Add α] (A₁ A₂ : Matrix s p α) (B₁ B₂ : Matrix t p α) :
    tubeCol A₁ B₁ + tubeCol A₂ B₂ = tubeCol (A₁ + A₂) (B₁ + B₂) := by
  ext x j; cases x <;> rfl

@[simp]
theorem tubeRow_add {p s t α : Type*} [Add α] (C₁ C₂ : Matrix p s α) (D₁ D₂ : Matrix p t α) :
    tubeRow C₁ D₁ + tubeRow C₂ D₂ = tubeRow (C₁ + C₂) (D₁ + D₂) := by
  ext i y; cases y <;> rfl

@[simp]
theorem tubeCol_neg {s t p α : Type*} [Neg α] (A : Matrix s p α) (B : Matrix t p α) :
    -tubeCol A B = tubeCol (-A) (-B) := by
  ext x j; cases x <;> rfl

@[simp]
theorem tubeRow_neg {p s t α : Type*} [Neg α] (C : Matrix p s α) (D : Matrix p t α) :
    -tubeRow C D = tubeRow (-C) (-D) := by
  ext i y; cases y <;> rfl

@[simp]
theorem tubeCol_sub {s t p α : Type*} [Sub α] (A₁ A₂ : Matrix s p α) (B₁ B₂ : Matrix t p α) :
    tubeCol A₁ B₁ - tubeCol A₂ B₂ = tubeCol (A₁ - A₂) (B₁ - B₂) := by
  ext x j; cases x <;> rfl

@[simp]
theorem tubeRow_sub {p s t α : Type*} [Sub α] (C₁ C₂ : Matrix p s α) (D₁ D₂ : Matrix p t α) :
    tubeRow C₁ D₁ - tubeRow C₂ D₂ = tubeRow (C₁ - C₂) (D₁ - D₂) := by
  ext i y; cases y <;> rfl

@[simp]
theorem tubeCol_smul {s t p R α : Type*} [SMul R α] (c : R) (A : Matrix s p α) (B : Matrix t p α) :
    c • tubeCol A B = tubeCol (c • A) (c • B) := by
  ext x j; cases x <;> rfl

@[simp]
theorem tubeRow_smul {p s t R α : Type*} [SMul R α] (c : R) (C : Matrix p s α) (D : Matrix p t α) :
    c • tubeRow C D = tubeRow (c • C) (c • D) := by
  ext i y; cases y <;> rfl

@[simp]
theorem tubeCol_map {s t p α β : Type*} (A : Matrix s p α) (B : Matrix t p α) (f : α → β) :
    (tubeCol A B).map f = tubeCol (A.map f) (B.map f) := by
  ext x j; cases x <;> rfl

@[simp]
theorem tubeRow_map {p s t α β : Type*} (C : Matrix p s α) (D : Matrix p t α) (f : α → β) :
    (tubeRow C D).map f = tubeRow (C.map f) (D.map f) := by
  ext i y; cases y <;> rfl

@[simp]
theorem tubeCol_conjTranspose {s t p α : Type*} [Star α] (A : Matrix s p α) (B : Matrix t p α) :
    (tubeCol A B)ᴴ = tubeRow Aᴴ Bᴴ := by
  ext j x; cases x <;> rfl

@[simp]
theorem tubeRow_conjTranspose {p s t α : Type*} [Star α] (C : Matrix p s α) (D : Matrix p t α) :
    (tubeRow C D)ᴴ = tubeCol Cᴴ Dᴴ := by
  ext x j; cases x <;> rfl

@[simp]
theorem fromBlocks_mul_tubeCol {m n s t p α : Type*} [Fintype s] [Fintype t]
    [NonUnitalNonAssocSemiring α]
    (M₁₁ : Matrix m s α) (M₁₂ : Matrix m t α) (M₂₁ : Matrix n s α) (M₂₂ : Matrix n t α)
    (A : Matrix s p α) (B : Matrix t p α) :
    Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * tubeCol A B =
      tubeCol (M₁₁ * A + M₁₂ * B) (M₂₁ * A + M₂₂ * B) := by
  ext x j
  cases x <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

@[simp]
theorem tubeRow_mul_fromBlocks {p s t m n α : Type*} [Fintype s] [Fintype t]
    [NonUnitalNonAssocSemiring α]
    (C : Matrix p s α) (D : Matrix p t α)
    (M₁₁ : Matrix s m α) (M₁₂ : Matrix s n α) (M₂₁ : Matrix t m α) (M₂₂ : Matrix t n α) :
    tubeRow C D * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ =
      tubeRow (C * M₁₁ + D * M₂₁) (C * M₁₂ + D * M₂₂) := by
  ext i y
  cases y <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

@[simp]
theorem tubeRow_mul_tubeCol {p s t q α : Type*} [Fintype s] [Fintype t]
    [NonUnitalNonAssocSemiring α]
    (C : Matrix p s α) (D : Matrix p t α) (A : Matrix s q α) (B : Matrix t q α) :
    tubeRow C D * tubeCol A B = C * A + D * B := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

@[simp]
theorem tubeCol_mul_tubeRow {s t p m n α : Type*} [Fintype p] [NonUnitalNonAssocSemiring α]
    (A : Matrix s p α) (B : Matrix t p α) (C : Matrix p m α) (D : Matrix p n α) :
    tubeCol A B * tubeRow C D = Matrix.fromBlocks (A * C) (A * D) (B * C) (B * D) := by
  ext x y
  cases x <;> cases y <;> simp [Matrix.mul_apply]

theorem tubeCol_mul {s t p q α : Type*} [Fintype p] [NonUnitalNonAssocSemiring α]
    (A : Matrix s p α) (B : Matrix t p α) (X : Matrix p q α) :
    tubeCol A B * X = tubeCol (A * X) (B * X) := by
  ext x j
  cases x <;> simp [Matrix.mul_apply]

theorem mul_tubeRow {q p s t α : Type*} [Fintype p] [NonUnitalNonAssocSemiring α]
    (X : Matrix q p α) (C : Matrix p s α) (D : Matrix p t α) :
    X * tubeRow C D = tubeRow (X * C) (X * D) := by
  ext i y
  cases y <;> simp [Matrix.mul_apply]

/-! ### Three-Block Skew-Hermitian Form $S_{\gamma_0}$ and Explicit Inverse -/

/-- Top-block inclusion matrix $\begin{bmatrix} I_s \\ 0 \end{bmatrix}$ in
$M_{(s \oplus t) \times s}$. -/
def tubeTopIncl (s t R : Type*) [DecidableEq s] [Zero R] [One R] : Matrix (s ⊕ t) s R :=
  tubeCol (1 : Matrix s s R) (0 : Matrix t s R)

theorem tubeTopIncl_def (s t R : Type*) [DecidableEq s] [Zero R] [One R] :
    tubeTopIncl s t R = tubeCol (1 : Matrix s s R) (0 : Matrix t s R) := by
  rfl

@[simp]
theorem tubeTopIncl_inl {s t R : Type*} [DecidableEq s] [Zero R] [One R] (i j : s) :
    tubeTopIncl s t R (Sum.inl i) j = (1 : Matrix s s R) i j := by
  rfl

@[simp]
theorem tubeTopIncl_inr {s t R : Type*} [DecidableEq s] [Zero R] [One R] (i : t) (j : s) :
    tubeTopIncl s t R (Sum.inr i) j = 0 := by
  rfl

@[simp]
theorem tubeTopIncl_conjTranspose (s t R : Type*) [DecidableEq s] [Semiring R] [StarRing R] :
    (tubeTopIncl s t R)ᴴ = tubeRow (1 : Matrix s s R) (0 : Matrix s t R) := by
  rw [tubeTopIncl_def, tubeCol_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero]

/-- The $(s + t + s) \times (s + t + s)$ skew-Hermitian block matrix
$S_{\gamma_0} = \begin{bmatrix} 0 & 0 & -I_s \\ 0 & -\gamma_0 & 0 \\ I_s & 0 & 0 \end{bmatrix}$
indexed by $(s \oplus t) \oplus s$. -/
def skewTubeForm (s : Type*) {t R : Type*} [DecidableEq s] [CommRing R] [StarRing R]
    (γ₀ : Matrix t t R) : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (0 : Matrix s s R) 0 0 (-γ₀))
    (-tubeTopIncl s t R)
    (tubeTopIncl s t R)ᴴ
    (0 : Matrix s s R)

theorem skewTubeForm_def (s : Type*) {t R : Type*} [DecidableEq s] [CommRing R] [StarRing R]
    (γ₀ : Matrix t t R) :
    skewTubeForm s γ₀ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix s s R) 0 0 (-γ₀))
        (-tubeTopIncl s t R)
        (tubeTopIncl s t R)ᴴ
        (0 : Matrix s s R) := by
  rfl

/-- When $\gamma_0^{\mathrm{H}} = -\gamma_0$, the block matrix $S_{\gamma_0}$ is skew-Hermitian. -/
theorem skewTubeForm_conjTranspose {s t R : Type*} [DecidableEq s] [CommRing R] [StarRing R]
    {γ₀ : Matrix t t R} (hγ : γ₀ᴴ = -γ₀) :
    (skewTubeForm s γ₀)ᴴ = -skewTubeForm s γ₀ := by
  rw [skewTubeForm_def, tubeTopIncl_conjTranspose, tubeTopIncl_def,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_conjTranspose]
  simp [hγ, Matrix.fromBlocks_neg]

/-- When $s$ is nonempty, $S_{\gamma_0}$ has faithful scalar multiplication. -/
instance instHasFaithfulSMulFormSkewTubeForm {s t R : Type*} [DecidableEq s] [Nonempty s]
    [CommRing R] [StarRing R] (γ₀ : Matrix t t R) :
    HasFaithfulSMulForm (skewTubeForm s γ₀) := by
  obtain ⟨i₀⟩ := ‹Nonempty s›
  refine HasFaithfulSMulForm.of_exists_isUnit_entry ⟨Sum.inr i₀, Sum.inl (Sum.inl i₀), ?_⟩
  rw [skewTubeForm_def, Matrix.fromBlocks_apply₂₁, tubeTopIncl_conjTranspose]
  simp

/-- Explicit inverse matrix
$S_{\gamma_0}^{-1} =
  \begin{bmatrix} 0 & 0 & I_s \\ 0 & -\gamma_0^{-1} & 0 \\ -I_s & 0 & 0 \end{bmatrix}$
when $\gamma_0 \in \mathrm{GL}_t(R)$. -/
def skewTubeFormInv (s : Type*) {t R : Type*} [Fintype t] [DecidableEq t] [DecidableEq s]
    [CommRing R] [StarRing R] (γ₀ : GL t R) :
    Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (0 : Matrix s s R) 0 0 (-((γ₀⁻¹ : GL t R) : Matrix t t R)))
    (tubeTopIncl s t R)
    (-(tubeTopIncl s t R)ᴴ)
    (0 : Matrix s s R)

theorem skewTubeFormInv_def (s : Type*) {t R : Type*} [Fintype t] [DecidableEq t] [DecidableEq s]
    [CommRing R] [StarRing R] (γ₀ : GL t R) :
    skewTubeFormInv s γ₀ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix s s R) 0 0 (-((γ₀⁻¹ : GL t R) : Matrix t t R)))
        (tubeTopIncl s t R)
        (-(tubeTopIncl s t R)ᴴ)
        (0 : Matrix s s R) := by
  rfl

/-- Right-inverse identity $S_{\gamma_0} S_{\gamma_0}^{-1} = I$. -/
@[simp]
theorem skewTubeForm_mul_inv (s : Type*) {t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : GL t R) :
    skewTubeForm s (γ₀ : Matrix t t R) * skewTubeFormInv s γ₀ = 1 := by
  rw [skewTubeForm_def, skewTubeFormInv_def, Matrix.fromBlocks_multiply,
    tubeTopIncl_conjTranspose, tubeTopIncl_def]
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_one]

/-- Left-inverse identity $S_{\gamma_0}^{-1} S_{\gamma_0} = I$. -/
@[simp]
theorem skewTubeFormInv_mul (s : Type*) {t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : GL t R) :
    skewTubeFormInv s γ₀ * skewTubeForm s (γ₀ : Matrix t t R) = 1 := by
  rw [skewTubeForm_def, skewTubeFormInv_def, Matrix.fromBlocks_multiply,
    tubeTopIncl_conjTranspose, tubeTopIncl_def]
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_one]

/-- Invertible unit wrapper for $S_{\gamma_0}$ when $\gamma_0 \in \mathrm{GL}_t(R)$. -/
def skewTubeFormGL (s : Type*) {t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : GL t R) :
    GL ((s ⊕ t) ⊕ s) R where
  val := skewTubeForm s (γ₀ : Matrix t t R)
  inv := skewTubeFormInv s γ₀
  val_inv := skewTubeForm_mul_inv s γ₀
  inv_val := skewTubeFormInv_mul s γ₀

@[simp]
theorem coe_skewTubeFormGL (s : Type*) {t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : GL t R) :
    ((skewTubeFormGL s γ₀ : GL ((s ⊕ t) ⊕ s) R) : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R) =
      skewTubeForm s (γ₀ : Matrix t t R) := by
  rfl

theorem coe_skewTubeFormGL_inv (s : Type*) {t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : GL t R) :
    (((skewTubeFormGL s γ₀)⁻¹ : GL ((s ⊕ t) ⊕ s) R) :
      Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R) = skewTubeFormInv s γ₀ := by
  rfl

/-! ### Split Skew-Hermitian Form $J_s$ and Block Unitary Embeddings -/

/-- Standard split skew-Hermitian form
$J_s = \begin{bmatrix} 0 & I_s \\ -I_s & 0 \end{bmatrix} \in M_{s \oplus s}(R)$. -/
def skewSplitForm (s R : Type*) [DecidableEq s] [CommRing R] : Matrix (s ⊕ s) (s ⊕ s) R :=
  Matrix.fromBlocks (0 : Matrix s s R) 1 (-1) 0

theorem skewSplitForm_def (s R : Type*) [DecidableEq s] [CommRing R] :
    skewSplitForm s R = Matrix.fromBlocks (0 : Matrix s s R) 1 (-1) 0 := by
  rfl

@[simp]
theorem skewSplitForm_conjTranspose {s R : Type*} [DecidableEq s] [CommRing R] [StarRing R] :
    (skewSplitForm s R)ᴴ = -skewSplitForm s R := by
  simp [skewSplitForm_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]

@[simp]
theorem skewSplitForm_mul_self {s R : Type*} [Fintype s] [DecidableEq s] [CommRing R] :
    skewSplitForm s R * skewSplitForm s R = -1 := by
  rw [skewSplitForm_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one (l := s) (m := s), Matrix.fromBlocks_neg]
  simp

instance instHasFaithfulSMulFormSkewSplitForm {s R : Type*} [DecidableEq s] [Nonempty s]
    [CommRing R] : HasFaithfulSMulForm (skewSplitForm s R) := by
  obtain ⟨i₀⟩ := ‹Nonempty s›
  refine HasFaithfulSMulForm.of_exists_isUnit_entry ⟨Sum.inl i₀, Sum.inr i₀, ?_⟩
  simp [skewSplitForm_def]

/-- Matrix embedding $\iota\left(\begin{bmatrix} A & B \\ C & D \end{bmatrix}\right) =
\begin{bmatrix} A & 0 & B \\ 0 & I_t & 0 \\ C & 0 & D \end{bmatrix}$ from $M_{s \oplus s}(R)$
into $M_{(s \oplus t) \oplus s}(R)$. -/
def tubeSplitEmbedMat (t : Type*) {s R : Type*} [DecidableEq t] [Zero R] [One R]
    (M : Matrix (s ⊕ s) (s ⊕ s) R) : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks M.toBlocks₁₁ 0 0 (1 : Matrix t t R))
    (tubeCol M.toBlocks₁₂ 0)
    (tubeRow M.toBlocks₂₁ 0)
    M.toBlocks₂₂

theorem tubeSplitEmbedMat_def (t : Type*) {s R : Type*} [DecidableEq t] [Zero R] [One R]
    (M : Matrix (s ⊕ s) (s ⊕ s) R) :
    tubeSplitEmbedMat t M =
      Matrix.fromBlocks
        (Matrix.fromBlocks M.toBlocks₁₁ 0 0 (1 : Matrix t t R))
        (tubeCol M.toBlocks₁₂ 0)
        (tubeRow M.toBlocks₂₁ 0)
        M.toBlocks₂₂ := by
  rfl

@[simp]
theorem tubeSplitEmbedMat_fromBlocks (t : Type*) {s R : Type*} [DecidableEq t] [Zero R] [One R]
    (A B C D : Matrix s s R) :
    tubeSplitEmbedMat t (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks
        (Matrix.fromBlocks A 0 0 (1 : Matrix t t R))
        (tubeCol B 0)
        (tubeRow C 0)
        D := by
  rfl

@[simp]
theorem tubeSplitEmbedMat_one {s t R : Type*} [DecidableEq s] [DecidableEq t] [Zero R] [One R] :
    tubeSplitEmbedMat t (1 : Matrix (s ⊕ s) (s ⊕ s) R) = 1 := by
  rw [← Matrix.fromBlocks_one (l := s) (m := s), tubeSplitEmbedMat_fromBlocks]
  simp [Matrix.fromBlocks_one]

theorem tubeSplitEmbedMat_mul {s t R : Type*} [Fintype s] [Fintype t] [DecidableEq t]
    [CommRing R] (M N : Matrix (s ⊕ s) (s ⊕ s) R) :
    tubeSplitEmbedMat t (M * N) = tubeSplitEmbedMat t M * tubeSplitEmbedMat t N := by
  rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks N,
    Matrix.fromBlocks_multiply]
  simp only [tubeSplitEmbedMat_fromBlocks, Matrix.fromBlocks_multiply,
    fromBlocks_mul_tubeCol, tubeRow_mul_fromBlocks, tubeRow_mul_tubeCol, tubeCol_mul_tubeRow]
  simp [Matrix.fromBlocks_add, tubeCol_mul, mul_tubeRow]

theorem tubeSplitEmbedMat_conjTranspose {s t R : Type*} [DecidableEq t] [CommRing R] [StarRing R]
    (M : Matrix (s ⊕ s) (s ⊕ s) R) :
    (tubeSplitEmbedMat t M)ᴴ = tubeSplitEmbedMat t Mᴴ := by
  rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_conjTranspose]
  simp [Matrix.fromBlocks_conjTranspose]

/-- General linear group homomorphism $\mathrm{GL}_{s \oplus s}(R) \to
\mathrm{GL}_{(s \oplus t) \oplus s}(R)$ induced by `tubeSplitEmbedMat`. -/
def tubeSplitEmbedGL (t : Type*) {s R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] :
    GL (s ⊕ s) R →* GL ((s ⊕ t) ⊕ s) R where
  toFun g :=
    { val := tubeSplitEmbedMat t (g : Matrix (s ⊕ s) (s ⊕ s) R)
      inv := tubeSplitEmbedMat t ((g⁻¹ : GL (s ⊕ s) R) : Matrix (s ⊕ s) (s ⊕ s) R)
      val_inv := by rw [← tubeSplitEmbedMat_mul, Units.mul_inv, tubeSplitEmbedMat_one]
      inv_val := by rw [← tubeSplitEmbedMat_mul, Units.inv_mul, tubeSplitEmbedMat_one] }
  map_one' := by
    apply Units.ext (α := Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R)
    exact tubeSplitEmbedMat_one
  map_mul' g h := by
    apply Units.ext (α := Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R)
    change tubeSplitEmbedMat t ((g : Matrix (s ⊕ s) (s ⊕ s) R) * (h : Matrix (s ⊕ s) (s ⊕ s) R)) =
      tubeSplitEmbedMat t (g : Matrix (s ⊕ s) (s ⊕ s) R) *
        tubeSplitEmbedMat t (h : Matrix (s ⊕ s) (s ⊕ s) R)
    exact tubeSplitEmbedMat_mul (g : Matrix (s ⊕ s) (s ⊕ s) R) (h : Matrix (s ⊕ s) (s ⊕ s) R)

@[simp]
theorem coe_tubeSplitEmbedGL {s t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] (g : GL (s ⊕ s) R) :
    ((tubeSplitEmbedGL t g : GL ((s ⊕ t) ⊕ s) R) :
      Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R) =
      tubeSplitEmbedMat t (g : Matrix (s ⊕ s) (s ⊕ s) R) := by
  rfl

private def tubePairMat {s t R : Type*} [Zero R]
    (M : Matrix (s ⊕ s) (s ⊕ s) R) (G₀ : Matrix t t R) :
    Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks M.toBlocks₁₁ 0 0 G₀)
    (tubeCol M.toBlocks₁₂ 0)
    (tubeRow M.toBlocks₂₁ 0)
    M.toBlocks₂₂

private lemma tubePairMat_one {s t R : Type*} [DecidableEq s] [DecidableEq t] [Zero R] [One R] :
    tubePairMat (1 : Matrix (s ⊕ s) (s ⊕ s) R) (1 : Matrix t t R) = 1 := by
  rw [← Matrix.fromBlocks_one (l := s) (m := s), tubePairMat]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
    tubeCol_zero, tubeRow_zero]
  rw [Matrix.fromBlocks_one, Matrix.fromBlocks_one]

private lemma tubePairMat_mul {s t R : Type*} [Fintype s] [Fintype t] [CommRing R]
    (M₁ M₂ : Matrix (s ⊕ s) (s ⊕ s) R) (G₁ G₂ : Matrix t t R) :
    tubePairMat (M₁ * M₂) (G₁ * G₂) = tubePairMat M₁ G₁ * tubePairMat M₂ G₂ := by
  rw [tubePairMat, tubePairMat, tubePairMat,
    ← Matrix.fromBlocks_toBlocks M₁, ← Matrix.fromBlocks_toBlocks M₂,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.fromBlocks_multiply,
    fromBlocks_mul_tubeCol, tubeRow_mul_fromBlocks, tubeRow_mul_tubeCol, tubeCol_mul_tubeRow]
  simp [Matrix.fromBlocks_add, tubeCol_mul, mul_tubeRow]

private lemma tubePairMat_mul_skewTubeForm {s t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [CommRing R] [StarRing R] (γ₀ : Matrix t t R)
    {M : Matrix (s ⊕ s) (s ⊕ s) R} {G₀ : Matrix t t R} {μ : R}
    (hM : M * (-skewSplitForm s R) * Mᴴ = μ • (-skewSplitForm s R))
    (hG : G₀ * γ₀ * G₀ᴴ = μ • γ₀) :
    tubePairMat M G₀ * skewTubeForm s γ₀ * (tubePairMat M G₀)ᴴ = μ • skewTubeForm s γ₀ := by
  rw [← Matrix.fromBlocks_toBlocks M, skewSplitForm_def, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] at hM
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero,
    zero_add, add_zero, smul_zero, smul_neg, Matrix.fromBlocks_inj] at hM
  rcases hM with ⟨hh11, hh12, hh21, hh22⟩
  have hP : tubePairMat M G₀ * skewTubeForm s γ₀ =
      Matrix.fromBlocks
        (Matrix.fromBlocks M.toBlocks₁₂ 0 0 (-(G₀ * γ₀)))
        (tubeCol (-M.toBlocks₁₁) 0)
        (tubeRow M.toBlocks₂₂ 0)
        (-M.toBlocks₂₁) := by
    rw [tubePairMat, skewTubeForm_def, tubeTopIncl_conjTranspose, tubeTopIncl_def,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.fromBlocks_multiply, tubeCol_neg, fromBlocks_mul_tubeCol,
      tubeRow_mul_fromBlocks, tubeRow_mul_tubeCol, tubeCol_mul_tubeRow]
    simp [Matrix.fromBlocks_add, mul_tubeRow]
  rw [hP, tubePairMat, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    skewTubeForm_def, tubeTopIncl_conjTranspose, tubeTopIncl_def]
  simp only [Matrix.fromBlocks_conjTranspose, tubeCol_conjTranspose, tubeRow_conjTranspose,
    Matrix.fromBlocks_multiply, fromBlocks_mul_tubeCol, tubeRow_mul_fromBlocks,
    tubeRow_mul_tubeCol, tubeCol_mul_tubeRow]
  simp [Matrix.fromBlocks_add, Matrix.fromBlocks_smul, tubeCol_mul, mul_tubeRow,
    hh11, hh12, hh21, hh22, hG]

/-- Natural unitary embedding $\iota : \mathrm{U}(-J_s) \to \mathrm{U}(S_{\gamma_0})$ fixing the
middle $t$-dimensional block identically. -/
def tubeSplitEmbedU {s t R : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    [CommRing R] [StarRing R] (γ₀ : Matrix t t R) :
    U (-skewSplitForm s R) →* U (skewTubeForm s γ₀) where
  toFun h :=
    ⟨tubeSplitEmbedGL t h.1, by
      rw [mem_U_iff, coe_tubeSplitEmbedGL]
      have hh : (h.1 : Matrix (s ⊕ s) (s ⊕ s) R) * (-skewSplitForm s R) *
          (h.1 : Matrix (s ⊕ s) (s ⊕ s) R)ᴴ = (1 : R) • (-skewSplitForm s R) := by
        simpa using mem_U_iff.mp h.2
      have hG : (1 : Matrix t t R) * γ₀ * (1 : Matrix t t R)ᴴ = (1 : R) • γ₀ := by simp
      simpa [tubeSplitEmbedMat_def, tubePairMat] using tubePairMat_mul_skewTubeForm γ₀ hh hG⟩
  map_one' := by apply Subtype.ext; exact map_one (tubeSplitEmbedGL t)
  map_mul' g h := by apply Subtype.ext; exact map_mul (tubeSplitEmbedGL t) g.1 h.1

@[simp]
theorem coe_tubeSplitEmbedU_val {s t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : Matrix t t R)
    (h : U (-skewSplitForm s R)) :
    (((tubeSplitEmbedU γ₀ h).1 : GL ((s ⊕ t) ⊕ s) R) :
      Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R) =
      tubeSplitEmbedMat t (h.1 : Matrix (s ⊕ s) (s ⊕ s) R) := by
  rfl

/-- Fibered similitude product $\mathrm{GU}(-J_s) \times_{R^\times} \mathrm{GU}(\gamma_0)$ over the
common similitude character. -/
def tubeSimilitudeFiber {s t R : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : Matrix t t R)
    [HasFaithfulSMulForm γ₀] :
    Subgroup (GU (-skewSplitForm s R) × GU γ₀) where
  carrier := {p | similitude (-skewSplitForm s R) p.1 = similitude γ₀ p.2}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change similitude (-skewSplitForm s R) (a.1 * b.1) = similitude γ₀ (a.2 * b.2)
    rw [similitude_mul, similitude_mul, ha, hb]
  inv_mem' {a} ha := by
    change similitude (-skewSplitForm s R) a.1⁻¹ = similitude γ₀ a.2⁻¹
    rw [similitude_inv, similitude_inv, ha]

/-- Embedding of the similitude fiber $\mathrm{GU}(-J_s) \times_{R^\times} \mathrm{GU}(\gamma_0)$
into $\mathrm{GU}(S_{\gamma_0})$. -/
def tubeSplitEmbedGU {s t R : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : Matrix t t R)
    [HasFaithfulSMulForm γ₀] :
    tubeSimilitudeFiber (s := s) γ₀ →* GU (skewTubeForm s γ₀) where
  toFun p :=
    let h := p.1.1.1
    let g₀ := p.1.2.1
    ⟨{ val := tubePairMat (h : Matrix (s ⊕ s) (s ⊕ s) R) (g₀ : Matrix t t R)
       inv := tubePairMat ((h⁻¹ : GL (s ⊕ s) R) : Matrix (s ⊕ s) (s ⊕ s) R)
         ((g₀⁻¹ : GL t R) : Matrix t t R)
       val_inv := by rw [← tubePairMat_mul, Units.mul_inv, Units.mul_inv, tubePairMat_one]
       inv_val := by rw [← tubePairMat_mul, Units.inv_mul, Units.inv_mul, tubePairMat_one] }, by
      rw [mem_GU_iff]
      refine ⟨similitude γ₀ p.1.2, star_similitude p.1.2, ?_⟩
      have hh : (h : Matrix (s ⊕ s) (s ⊕ s) R) * (-skewSplitForm s R) *
          (h : Matrix (s ⊕ s) (s ⊕ s) R)ᴴ =
          (similitude γ₀ p.1.2 : R) • (-skewSplitForm s R) := by
        have hp2 : similitude (-skewSplitForm s R) p.1.1 = similitude γ₀ p.1.2 := p.2
        rw [← hp2]
        exact mul_form_mul_conjTranspose p.1.1
      have hg₀ : (g₀ : Matrix t t R) * γ₀ * (g₀ : Matrix t t R)ᴴ =
          (similitude γ₀ p.1.2 : R) • γ₀ :=
        mul_form_mul_conjTranspose p.1.2
      exact tubePairMat_mul_skewTubeForm γ₀ hh hg₀⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext (α := Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R)
    exact tubePairMat_one
  map_mul' p q := by
    apply Subtype.ext
    apply Units.ext (α := Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R)
    change tubePairMat ((p.1.1.1 : Matrix (s ⊕ s) (s ⊕ s) R) * (q.1.1.1 : Matrix (s ⊕ s) (s ⊕ s) R))
        ((p.1.2.1 : Matrix t t R) * (q.1.2.1 : Matrix t t R)) =
      tubePairMat (p.1.1.1 : Matrix (s ⊕ s) (s ⊕ s) R) (p.1.2.1 : Matrix t t R) *
        tubePairMat (q.1.1.1 : Matrix (s ⊕ s) (s ⊕ s) R) (q.1.2.1 : Matrix t t R)
    exact tubePairMat_mul _ _ _ _

private lemma coe_tubeSplitEmbedGU_val {s t R : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : Matrix t t R)
    [HasFaithfulSMulForm γ₀] (p : tubeSimilitudeFiber (s := s) γ₀) :
    (((tubeSplitEmbedGU γ₀ p).1 : GL ((s ⊕ t) ⊕ s) R) :
      Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R) =
      tubePairMat (p.1.1.1 : Matrix (s ⊕ s) (s ⊕ s) R) (p.1.2.1 : Matrix t t R) := by
  rfl

@[simp]
theorem similitude_tubeSplitEmbedGU {s t R : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : Matrix t t R)
    [HasFaithfulSMulForm γ₀] (p : tubeSimilitudeFiber (s := s) γ₀) :
    similitude (skewTubeForm s γ₀) (tubeSplitEmbedGU γ₀ p) = similitude γ₀ p.1.2 := by
  rw [similitude_eq_iff, coe_tubeSplitEmbedGU_val]
  have hh : (p.1.1.1 : Matrix (s ⊕ s) (s ⊕ s) R) * (-skewSplitForm s R) *
      (p.1.1.1 : Matrix (s ⊕ s) (s ⊕ s) R)ᴴ =
      (similitude γ₀ p.1.2 : R) • (-skewSplitForm s R) := by
    have hp2 : similitude (-skewSplitForm s R) p.1.1 = similitude γ₀ p.1.2 := p.2
    rw [← hp2]
    exact mul_form_mul_conjTranspose p.1.1
  have hg₀ : (p.1.2.1 : Matrix t t R) * γ₀ * (p.1.2.1 : Matrix t t R)ᴴ =
      (similitude γ₀ p.1.2 : R) • γ₀ :=
    mul_form_mul_conjTranspose p.1.2
  exact tubePairMat_mul_skewTubeForm γ₀ hh hg₀

/-! ### Levi Subgroup Homomorphism and Heisenberg Unipotent Subgroup -/

/-- Standard Levi block embedding
$(A, g_0) \mapsto \mathrm{diag}(A, g_0, \nu(g_0)(A^{-1})^{\mathrm{H}})$ from
$\mathrm{GL}_s(R) \times \mathrm{GU}(\gamma_0)$ into $\mathrm{GU}(S_{\gamma_0})$. -/
noncomputable def tubeLeviToGU {s t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : Matrix t t R)
    [HasFaithfulSMulForm γ₀] :
    GL s R × GU γ₀ →* GU (skewTubeForm s γ₀) where
  toFun p :=
    let A := p.1
    let g₀ := p.2
    let ν := similitude γ₀ g₀
    ⟨{ val := Matrix.fromBlocks
          (Matrix.fromBlocks (A : Matrix s s R) 0 0 (g₀.1 : Matrix t t R)) 0 0
          ((ν : R) • (((A⁻¹ : GL s R) : Matrix s s R))ᴴ)
       inv := Matrix.fromBlocks
          (Matrix.fromBlocks ((A⁻¹ : GL s R) : Matrix s s R) 0 0
            (((g₀⁻¹).1 : GL t R) : Matrix t t R)) 0 0
          (((ν⁻¹ : Rˣ) : R) • (A : Matrix s s R)ᴴ)
       val_inv := by
         have hA : ((ν : R) • (((A⁻¹ : GL s R) : Matrix s s R))ᴴ) *
             (((ν⁻¹ : Rˣ) : R) • (A : Matrix s s R)ᴴ) = 1 := by
           rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
             Units.val_one, one_smul, ← Matrix.conjTranspose_mul, Units.mul_inv,
             Matrix.conjTranspose_one]
         have hg : (g₀.1 : Matrix t t R) * (((g₀⁻¹).1 : GL t R) : Matrix t t R) = 1 :=
           Units.mul_inv g₀.1
         rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hA]
         simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.mul_inv, hg,
           Matrix.fromBlocks_one]
       inv_val := by
         have hA : (((ν⁻¹ : Rˣ) : R) • (A : Matrix s s R)ᴴ) *
             ((ν : R) • (((A⁻¹ : GL s R) : Matrix s s R))ᴴ) = 1 := by
           rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, inv_mul_cancel,
             Units.val_one, one_smul, ← Matrix.conjTranspose_mul, Units.inv_mul,
             Matrix.conjTranspose_one]
         have hg : (((g₀⁻¹).1 : GL t R) : Matrix t t R) * (g₀.1 : Matrix t t R) = 1 :=
           Units.inv_mul g₀.1
         rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hA]
         simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.inv_mul, hg,
           Matrix.fromBlocks_one] }, by
      rw [mem_GU_iff]
      refine ⟨similitude γ₀ p.2, star_similitude p.2, ?_⟩
      have hg₀ : (p.2.1 : Matrix t t R) * γ₀ * (p.2.1 : Matrix t t R)ᴴ =
          (similitude γ₀ p.2 : R) • γ₀ :=
        mul_form_mul_conjTranspose p.2
      have hstarν : star (similitude γ₀ p.2 : R) = (similitude γ₀ p.2 : R) :=
        star_similitude p.2
      have hA_conj : (p.1 : Matrix s s R)⁻¹ᴴ * (p.1 : Matrix s s R)ᴴ = 1 := by
        have hraw : (((p.1⁻¹ : GL s R) : Matrix s s R))ᴴ * (p.1 : Matrix s s R)ᴴ = 1 := by
          rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
        simpa using hraw
      change Matrix.fromBlocks
          (Matrix.fromBlocks (p.1 : Matrix s s R) 0 0 (p.2.1 : Matrix t t R)) 0 0
          ((similitude γ₀ p.2 : R) • (((p.1⁻¹ : GL s R) : Matrix s s R))ᴴ) *
        skewTubeForm s γ₀ *
        (Matrix.fromBlocks
          (Matrix.fromBlocks (p.1 : Matrix s s R) 0 0 (p.2.1 : Matrix t t R)) 0 0
          ((similitude γ₀ p.2 : R) • (((p.1⁻¹ : GL s R) : Matrix s s R))ᴴ))ᴴ =
        (similitude γ₀ p.2 : R) • skewTubeForm s γ₀
      rw [skewTubeForm_def, tubeTopIncl_conjTranspose, tubeTopIncl_def,
        Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_conjTranspose,
        Matrix.conjTranspose_smul, hstarν, Matrix.conjTranspose_conjTranspose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, tubeCol_mul, mul_tubeRow,
        hA_conj, hg₀]⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext (α := Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R)
    change Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix s s R) 0 0 (1 : Matrix t t R)) 0 0
      (((similitude γ₀ 1 : Rˣ) : R) • (1 : Matrix s s R)ᴴ) = 1
    simp [Matrix.fromBlocks_one]
  map_mul' p q := by
    apply Subtype.ext
    apply Units.ext (α := Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R)
    have hinv : (((((p.1 * q.1)⁻¹ : GL s R) : Matrix s s R)))ᴴ =
        (((p.1⁻¹ : GL s R) : Matrix s s R))ᴴ * (((q.1⁻¹ : GL s R) : Matrix s s R))ᴴ := by
      rw [_root_.mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul]
    change Matrix.fromBlocks
        (Matrix.fromBlocks ((p.1 * q.1 : GL s R) : Matrix s s R) 0 0
          (((p.2 * q.2).1 : GL t R) : Matrix t t R)) 0 0
        ((similitude γ₀ (p.2 * q.2) : R) • ((((p.1 * q.1)⁻¹ : GL s R) : Matrix s s R))ᴴ) =
      Matrix.fromBlocks (Matrix.fromBlocks (p.1 : Matrix s s R) 0 0 (p.2.1 : Matrix t t R)) 0 0
        ((similitude γ₀ p.2 : R) • (((p.1⁻¹ : GL s R) : Matrix s s R))ᴴ) *
      Matrix.fromBlocks (Matrix.fromBlocks (q.1 : Matrix s s R) 0 0 (q.2.1 : Matrix t t R)) 0 0
        ((similitude γ₀ q.2 : R) • (((q.1⁻¹ : GL s R) : Matrix s s R))ᴴ)
    rw [hinv, similitude_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_smul, smul_smul, mul_comm]

@[simp]
theorem coe_tubeLeviToGU_val {s t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : Matrix t t R)
    [HasFaithfulSMulForm γ₀] (p : GL s R × GU γ₀) :
    (((tubeLeviToGU γ₀ p).1 : GL ((s ⊕ t) ⊕ s) R) :
      Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R) =
      Matrix.fromBlocks
        (Matrix.fromBlocks (p.1 : Matrix s s R) 0 0 (p.2.1 : Matrix t t R)) 0 0
        ((similitude γ₀ p.2 : R) • (((p.1⁻¹ : GL s R) : Matrix s s R))ᴴ) := by
  rfl

@[simp]
theorem similitude_tubeLeviToGU {s t R : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] (γ₀ : Matrix t t R)
    [HasFaithfulSMulForm γ₀] (p : GL s R × GU γ₀) :
    similitude (skewTubeForm s γ₀) (tubeLeviToGU γ₀ p) = similitude γ₀ p.2 := by
  rw [similitude_eq_iff, coe_tubeLeviToGU_val]
  have hg₀ : (p.2.1 : Matrix t t R) * γ₀ * (p.2.1 : Matrix t t R)ᴴ =
      (similitude γ₀ p.2 : R) • γ₀ :=
    mul_form_mul_conjTranspose p.2
  have hstarν : star (similitude γ₀ p.2 : R) = (similitude γ₀ p.2 : R) := star_similitude p.2
  have hA_conj : (p.1 : Matrix s s R)⁻¹ᴴ * (p.1 : Matrix s s R)ᴴ = 1 := by
    have hraw : (((p.1⁻¹ : GL s R) : Matrix s s R))ᴴ * (p.1 : Matrix s s R)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
    simpa using hraw
  rw [skewTubeForm_def, tubeTopIncl_conjTranspose, tubeTopIncl_def,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_smul, hstarν, Matrix.conjTranspose_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, tubeCol_mul, mul_tubeRow,
    hA_conj, hg₀]

/-- Heisenberg unipotent block matrix
$\mathbf{n}(w, z) =
  \begin{bmatrix}
    I_s & -w^{\mathrm{H}} \gamma_0^{-1} & z - \tfrac{1}{2} w^{\mathrm{H}} \gamma_0^{-1} w \\
    0 & I_t & w \\
    0 & 0 & I_s
  \end{bmatrix}$
attached to $\gamma_0 \in \mathrm{GL}_t(R)$, $w \in M_{t \times s}(R)$, and $z \in M_s(R)$. -/
def tubeHeisenbergMat {s t R : Type*} [Fintype t] [DecidableEq t] [DecidableEq s]
    [CommRing R] [StarRing R] [Invertible (2 : R)] (γ₀ : GL t R) (w : Matrix t s R)
    (z : Matrix s s R) : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix s s R) (-wᴴ * ((γ₀⁻¹ : GL t R) : Matrix t t R))
      0 (1 : Matrix t t R))
    (tubeCol (z - (⅟(2 : R) : R) • (wᴴ * ((γ₀⁻¹ : GL t R) : Matrix t t R) * w)) w)
    (tubeRow (0 : Matrix s s R) (0 : Matrix s t R))
    (1 : Matrix s s R)

theorem tubeHeisenbergMat_def {s t R : Type*} [Fintype t] [DecidableEq t] [DecidableEq s]
    [CommRing R] [StarRing R] [Invertible (2 : R)] (γ₀ : GL t R) (w : Matrix t s R)
    (z : Matrix s s R) :
    tubeHeisenbergMat γ₀ w z =
      Matrix.fromBlocks
        (Matrix.fromBlocks (1 : Matrix s s R) (-wᴴ * ((γ₀⁻¹ : GL t R) : Matrix t t R))
          0 (1 : Matrix t t R))
        (tubeCol (z - (⅟(2 : R) : R) • (wᴴ * ((γ₀⁻¹ : GL t R) : Matrix t t R) * w)) w)
        (tubeRow (0 : Matrix s s R) (0 : Matrix s t R))
        (1 : Matrix s s R) := by
  rfl

@[simp]
theorem tubeHeisenbergMat_zero {s t R : Type*} [Fintype t] [DecidableEq t] [DecidableEq s]
    [CommRing R] [StarRing R] [Invertible (2 : R)] (γ₀ : GL t R) :
    tubeHeisenbergMat γ₀ (0 : Matrix t s R) (0 : Matrix s s R) = 1 := by
  rw [tubeHeisenbergMat_def]
  simp [Matrix.fromBlocks_one]

/-- Exact Heisenberg multiplication law
$\mathbf{n}(w_1, z_1) \mathbf{n}(w_2, z_2) =
  \mathbf{n}\bigl(w_1 + w_2,\, z_1 + z_2 +
    \tfrac{1}{2}(w_2^{\mathrm{H}} \gamma_0^{-1} w_1 - w_1^{\mathrm{H}} \gamma_0^{-1} w_2)\bigr)$. -/
theorem tubeHeisenbergMat_mul {s t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] [Invertible (2 : R)] (γ₀ : GL t R)
    (w₁ w₂ : Matrix t s R) (z₁ z₂ : Matrix s s R) :
    tubeHeisenbergMat γ₀ w₁ z₁ * tubeHeisenbergMat γ₀ w₂ z₂ =
      tubeHeisenbergMat γ₀ (w₁ + w₂)
        (z₁ + z₂ + (⅟(2 : R) : R) •
          (w₂ᴴ * ((γ₀⁻¹ : GL t R) : Matrix t t R) * w₁ -
            w₁ᴴ * ((γ₀⁻¹ : GL t R) : Matrix t t R) * w₂)) := by
  have htwo : (⅟(2 : R) : R) + (⅟(2 : R) : R) = 1 := by
    have h2 : (2 : R) * (⅟(2 : R) : R) = 1 := mul_invOf_self (2 : R)
    linear_combination h2
  rw [tubeHeisenbergMat_def, tubeHeisenbergMat_def, tubeHeisenbergMat_def,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, fromBlocks_mul_tubeCol, tubeRow_zero,
    tubeCol_add, Matrix.fromBlocks_inj, tubeCol_inj, Matrix.conjTranspose_add,
    Matrix.add_mul, true_and, and_true]
  refine ⟨?_, ?_, add_comm w₂ w₁⟩
  · simp only [Matrix.neg_mul, Matrix.add_mul, neg_add_rev]
  · rw [Matrix.mul_add, Matrix.mul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_mul,
      Matrix.neg_apply, smul_eq_mul, Matrix.mul_assoc]
    linear_combination htwo * (w₁ᴴ * (((γ₀⁻¹ : GL t R) : Matrix t t R) * w₂)) i j

/-- Invertible general linear element $\mathbf{n}(w, z) \in \mathrm{GL}_{(s \oplus t) \oplus s}(R)$
with explicit inverse $\mathbf{n}(-w, -z)$. -/
def tubeHeisenbergGL {s t R : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    [CommRing R] [StarRing R] [Invertible (2 : R)] (γ₀ : GL t R) (w : Matrix t s R)
    (z : Matrix s s R) : GL ((s ⊕ t) ⊕ s) R where
  val := tubeHeisenbergMat γ₀ w z
  inv := tubeHeisenbergMat γ₀ (-w) (-z)
  val_inv := by simp [tubeHeisenbergMat_mul]
  inv_val := by simp [tubeHeisenbergMat_mul]

@[simp]
theorem coe_tubeHeisenbergGL {s t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] [Invertible (2 : R)]
    (γ₀ : GL t R) (w : Matrix t s R) (z : Matrix s s R) :
    ((tubeHeisenbergGL γ₀ w z : GL ((s ⊕ t) ⊕ s) R) :
      Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R) = tubeHeisenbergMat γ₀ w z := by
  rfl

/-- When $\gamma_0^{\mathrm{H}} = -\gamma_0$ and $z^{\mathrm{H}} = z$, the Heisenberg matrix
$\mathbf{n}(w, z)$ preserves $S_{\gamma_0}$ with similitude $1$. -/
theorem tubeHeisenbergMat_mem_isUnitarySimilitude {s t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] [Invertible (2 : R)] {γ₀ : GL t R}
    (hγ : (γ₀ : Matrix t t R)ᴴ = -(γ₀ : Matrix t t R)) (w : Matrix t s R)
    {z : Matrix s s R} (hz : zᴴ = z) :
    IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t R)) (tubeHeisenbergMat γ₀ w z) 1 := by
  have hγinv : (((γ₀⁻¹ : GL t R) : Matrix t t R))ᴴ = -((γ₀⁻¹ : GL t R) : Matrix t t R) := by
    have h1 : ((γ₀⁻¹ : GL t R) : Matrix t t R) * (γ₀ : Matrix t t R) = 1 := Units.inv_mul γ₀
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hγ, Matrix.neg_mul] at h2
    have h3 : (γ₀ : Matrix t t R) * (((γ₀⁻¹ : GL t R) : Matrix t t R))ᴴ = -1 := by
      simpa using congrArg Neg.neg h2
    calc (((γ₀⁻¹ : GL t R) : Matrix t t R))ᴴ
        = ((γ₀⁻¹ : GL t R) : Matrix t t R) *
            ((γ₀ : Matrix t t R) * (((γ₀⁻¹ : GL t R) : Matrix t t R))ᴴ) := by
            rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = -((γ₀⁻¹ : GL t R) : Matrix t t R) := by
            rw [h3, Matrix.mul_neg, Matrix.mul_one]
  have hstar_half : star (⅟(2 : R) : R) = (⅟(2 : R) : R) := by
    have h1 := congrArg star (mul_invOf_self (2 : R))
    rw [star_mul, star_one, star_ofNat, mul_comm] at h1
    calc star (⅟(2 : R) : R)
        = (⅟(2 : R) : R) * ((2 : R) * star (⅟(2 : R) : R)) := by
            rw [← mul_assoc, invOf_mul_self, one_mul]
      _ = (⅟(2 : R) : R) := by rw [h1, mul_one]
  have htwo : (⅟(2 : R) : R) + (⅟(2 : R) : R) = 1 := by
    have h2 : (2 : R) * (⅟(2 : R) : R) = 1 := mul_invOf_self (2 : R)
    linear_combination h2
  rw [isUnitarySimilitude_iff, one_smul, tubeHeisenbergMat_def, skewTubeForm_def,
    tubeTopIncl_conjTranspose, tubeTopIncl_def, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [tubeCol_conjTranspose, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, hγinv,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.conjTranspose_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
    add_zero, zero_add, tubeCol_neg, fromBlocks_mul_tubeCol, tubeCol_mul_tubeRow,
    tubeRow_mul_fromBlocks, tubeRow_zero, Matrix.fromBlocks_add,
    Matrix.mul_assoc, Units.inv_mul, Matrix.fromBlocks_inj, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_sub, hz, Matrix.conjTranspose_smul, hstar_half,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hγinv, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_zero, add_zero, Matrix.one_mul,
      smul_neg, sub_neg_eq_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.zero_apply, smul_eq_mul, Matrix.mul_assoc]
    linear_combination (-htwo) * (wᴴ * (((γ₀⁻¹ : GL t R) : Matrix t t R) * w)) i j
  · simp
  · have hgw : (γ₀ : Matrix t t R) * (((γ₀⁻¹ : GL t R) : Matrix t t R) * w) = w := by
      rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [hgw]
    simp
  · simp
  · simp

/-- Element of the unitary group $\mathrm{U}(S_{\gamma_0})$ defined by $\mathbf{n}(w, z)$ for
Hermitian $z \in M_s(R)$. -/
def tubeHeisenbergToU {s t R : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    [CommRing R] [StarRing R] [Invertible (2 : R)] {γ₀ : GL t R}
    (hγ : (γ₀ : Matrix t t R)ᴴ = -(γ₀ : Matrix t t R)) (w : Matrix t s R)
    {z : Matrix s s R} (hz : zᴴ = z) :
    U (skewTubeForm s (γ₀ : Matrix t t R)) :=
  ⟨tubeHeisenbergGL γ₀ w z, by
    rw [mem_U_iff, coe_tubeHeisenbergGL]
    exact (isUnitarySimilitude_iff.mp (tubeHeisenbergMat_mem_isUnitarySimilitude hγ w hz)).trans
      (one_smul _ _)⟩

@[simp]
theorem coe_tubeHeisenbergToU_val {s t R : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] [CommRing R] [StarRing R] [Invertible (2 : R)] {γ₀ : GL t R}
    (hγ : (γ₀ : Matrix t t R)ᴴ = -(γ₀ : Matrix t t R)) (w : Matrix t s R)
    {z : Matrix s s R} (hz : zᴴ = z) :
    (((tubeHeisenbergToU hγ w hz).1 : GL ((s ⊕ t) ⊕ s) R) :
      Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) R) = tubeHeisenbergMat γ₀ w z := by
  rfl

end UnitarySimilitude
