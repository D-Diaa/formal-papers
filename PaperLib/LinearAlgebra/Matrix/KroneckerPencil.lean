module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import Mathlib.Data.Matrix.PEquiv

/-!
# Matrix Pencils, Strict Equivalence, and Kronecker Canonical Forms

Textbook foundations for linear matrix pencils $A + \lambda B$ over a ring or field, strict
equivalence under left and right general linear actions, canonical Jordan and singular blocks
over the extended scalar line $K \cup \{\infty\}$, Weyr characteristics of block-size multisets,
and Kronecker canonical forms with block-diagonal pencil realizations.

## Main declarations

* `Matrix.Pencil` — pair of matrices $(A, B)$ representing a linear matrix pencil $A + \lambda B$.
* `Matrix.Pencil.AreStrictlyEquivalent` — strict equivalence $M = P L Q$ with
  $P \in \mathrm{GL}_m(R)$ and $Q \in \mathrm{GL}_n(R)$.
* `Matrix.Pencil.jordanBlock`, `Matrix.Pencil.rightSingularBlock`,
  `Matrix.Pencil.leftSingularBlock` — elementary canonical blocks $J_k(\mu)$, $L_k$, and
  $L_k^\top$.
* `Multiset.weyrChar` — Weyr characteristic $W_i(\mathcal{S}) = |\{s \in \mathcal{S} : s \ge i\}|$
  of a finite multiset of block sizes.
* `Matrix.KroneckerForm` — combinatorial Kronecker canonical form up to block permutation, with
  Weyr characteristics, dimension/rank formulas, and block-diagonal realization `toPencil`, plus
  `Matrix.HasKroneckerForm`.
-/

public section

open scoped Matrix

universe u v

namespace Matrix

/-- A linear matrix pencil $A + \lambda B$ of size $m \times n$ over $R$, represented by its
coefficient pair $(A, B)$. -/
abbrev Pencil (m : Type u) (n : Type v) (R : Type*) := Matrix m n R × Matrix m n R

namespace Pencil

section Algebraic

variable {m n p q : Type*} {R : Type*}

/-- Evaluation of a linear matrix pencil $L = (A, B)$ at a scalar $z \in R$, yielding
$A + z B$. -/
@[expose] def eval [Semiring R] (L : Pencil m n R) (z : R) : Matrix m n R :=
  L.1 + z • L.2

theorem eval_def [Semiring R] (L : Pencil m n R) (z : R) :
    L.eval z = L.1 + z • L.2 := rfl

@[simp]
theorem eval_zero [Semiring R] (L : Pencil m n R) :
    L.eval 0 = L.1 := by
  simp [eval]

/-- Transpose $A^\top + \lambda B^\top$ of a matrix pencil $A + \lambda B$. -/
@[expose] def transpose (L : Pencil m n R) : Pencil n m R :=
  (L.1ᵀ, L.2ᵀ)

theorem transpose_def (L : Pencil m n R) :
    L.transpose = (L.1ᵀ, L.2ᵀ) := rfl

@[simp]
theorem transpose_fst (L : Pencil m n R) : L.transpose.1 = L.1ᵀ := rfl

@[simp]
theorem transpose_snd (L : Pencil m n R) : L.transpose.2 = L.2ᵀ := rfl

@[simp]
theorem transpose_transpose (L : Pencil m n R) : L.transpose.transpose = L := by
  ext <;> rfl

/-- Block-diagonal direct sum $L_1 \oplus L_2$ of two matrix pencils. -/
@[expose] def directSum [Zero R] (L₁ : Pencil m n R) (L₂ : Pencil p q R) :
    Pencil (m ⊕ p) (n ⊕ q) R :=
  (Matrix.fromBlocks L₁.1 0 0 L₂.1, Matrix.fromBlocks L₁.2 0 0 L₂.2)

theorem directSum_def [Zero R] (L₁ : Pencil m n R) (L₂ : Pencil p q R) :
    L₁.directSum L₂ = (Matrix.fromBlocks L₁.1 0 0 L₂.1, Matrix.fromBlocks L₁.2 0 0 L₂.2) := rfl

@[simp]
theorem directSum_fst [Zero R] (L₁ : Pencil m n R) (L₂ : Pencil p q R) :
    (L₁.directSum L₂).1 = Matrix.fromBlocks L₁.1 0 0 L₂.1 := rfl

@[simp]
theorem directSum_snd [Zero R] (L₁ : Pencil m n R) (L₂ : Pencil p q R) :
    (L₁.directSum L₂).2 = Matrix.fromBlocks L₁.2 0 0 L₂.2 := rfl

/-- Reindexing the rows and columns of a matrix pencil along equivalences. -/
@[expose] def reindex (eₘ : m ≃ p) (eₙ : n ≃ q) (L : Pencil m n R) : Pencil p q R :=
  (Matrix.reindex eₘ eₙ L.1, Matrix.reindex eₘ eₙ L.2)

theorem reindex_def (eₘ : m ≃ p) (eₙ : n ≃ q) (L : Pencil m n R) :
    L.reindex eₘ eₙ = (Matrix.reindex eₘ eₙ L.1, Matrix.reindex eₘ eₙ L.2) := rfl

@[simp]
theorem reindex_refl (L : Pencil m n R) :
    L.reindex (Equiv.refl m) (Equiv.refl n) = L := by
  ext <;> rfl

/-- Two matrix pencils $L$ and $M$ of the same size are *strictly equivalent* if there exist
invertible matrices $P \in \mathrm{GL}_m(R)$ and $Q \in \mathrm{GL}_n(R)$ such that
$M = P L Q$ (i.e., $M_1 = P L_1 Q$ and $M_2 = P L_2 Q$). -/
def AreStrictlyEquivalent [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Semiring R]
    (L M : Pencil m n R) : Prop :=
  ∃ (P : Matrix.GeneralLinearGroup m R) (Q : Matrix.GeneralLinearGroup n R),
    M.1 = P.val * L.1 * Q.val ∧ M.2 = P.val * L.2 * Q.val

theorem areStrictlyEquivalent_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Semiring R] (L M : Pencil m n R) :
    L.AreStrictlyEquivalent M ↔
      ∃ (P : Matrix.GeneralLinearGroup m R) (Q : Matrix.GeneralLinearGroup n R),
        M.1 = P.val * L.1 * Q.val ∧ M.2 = P.val * L.2 * Q.val := Iff.rfl

/-- The orbit $\mathcal{O}(L)$ of a matrix pencil $L$ under strict equivalence. -/
def strictEquivOrbit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Semiring R]
    (L : Pencil m n R) : Set (Pencil m n R) :=
  {M | L.AreStrictlyEquivalent M}

@[simp]
theorem mem_strictEquivOrbit_iff [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Semiring R] (L M : Pencil m n R) :
    M ∈ L.strictEquivOrbit ↔ L.AreStrictlyEquivalent M := Iff.rfl

@[simp]
theorem AreStrictlyEquivalent.refl [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Semiring R] (L : Pencil m n R) :
    L.AreStrictlyEquivalent L :=
  ⟨1, 1, by simp, by simp⟩

theorem mem_strictEquivOrbit_self [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Semiring R] (L : Pencil m n R) :
    L ∈ L.strictEquivOrbit :=
  AreStrictlyEquivalent.refl L

theorem AreStrictlyEquivalent.symm [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Semiring R] {L M : Pencil m n R} (h : L.AreStrictlyEquivalent M) :
    M.AreStrictlyEquivalent L := by
  rcases h with ⟨P, Q, h1, h2⟩
  refine ⟨P⁻¹, Q⁻¹, ?_, ?_⟩
  · calc
      L.1 = (P⁻¹.val * P.val) * L.1 * (Q.val * Q⁻¹.val) := by simp
      _ = P⁻¹.val * (P.val * L.1 * Q.val) * Q⁻¹.val := by
        simp only [Matrix.mul_assoc]
      _ = P⁻¹.val * M.1 * Q⁻¹.val := by rw [h1]
  · calc
      L.2 = (P⁻¹.val * P.val) * L.2 * (Q.val * Q⁻¹.val) := by simp
      _ = P⁻¹.val * (P.val * L.2 * Q.val) * Q⁻¹.val := by
        simp only [Matrix.mul_assoc]
      _ = P⁻¹.val * M.2 * Q⁻¹.val := by rw [h2]

theorem AreStrictlyEquivalent.trans [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Semiring R] {L M N : Pencil m n R}
    (hLM : L.AreStrictlyEquivalent M) (hMN : M.AreStrictlyEquivalent N) :
    L.AreStrictlyEquivalent N := by
  rcases hLM with ⟨P₁, Q₁, h1, h2⟩
  rcases hMN with ⟨P₂, Q₂, h3, h4⟩
  refine ⟨P₂ * P₁, Q₁ * Q₂, ?_, ?_⟩
  · calc
      N.1 = P₂.val * M.1 * Q₂.val := h3
      _ = P₂.val * (P₁.val * L.1 * Q₁.val) * Q₂.val := by rw [h1]
      _ = (P₂ * P₁).val * L.1 * (Q₁ * Q₂).val := by simp [Matrix.mul_assoc]
  · calc
      N.2 = P₂.val * M.2 * Q₂.val := h4
      _ = P₂.val * (P₁.val * L.2 * Q₁.val) * Q₂.val := by rw [h2]
      _ = (P₂ * P₁).val * L.2 * (Q₁ * Q₂).val := by simp [Matrix.mul_assoc]

theorem strictEquivOrbit_eq_of_areStrictlyEquivalent [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Semiring R] {L M : Pencil m n R}
    (h : L.AreStrictlyEquivalent M) :
    L.strictEquivOrbit = M.strictEquivOrbit := by
  ext N
  exact ⟨fun hLN ↦ h.symm.trans hLN, fun hMN ↦ h.trans hMN⟩

@[simp]
theorem reindex_reindex {m' n' m'' n'' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (f₁ : m' ≃ m'') (f₂ : n' ≃ n'') (L : Pencil m n R) :
    (L.reindex e₁ e₂).reindex f₁ f₂ = L.reindex (e₁.trans f₁) (e₂.trans f₂) := by
  ext i j <;> rfl

theorem reindex_transpose {m' n' : Type*} (eₘ : m ≃ m') (eₙ : n ≃ n') (L : Pencil m n R) :
    (L.reindex eₘ eₙ).transpose = L.transpose.reindex eₙ eₘ := by
  ext i j <;> rfl

theorem directSum_transpose [Zero R] (L₁ : Pencil m n R) (L₂ : Pencil p q R) :
    (L₁.directSum L₂).transpose = L₁.transpose.directSum L₂.transpose := by
  ext i j <;> rcases i with i | i <;> rcases j with j | j <;> rfl

theorem directSum_reindex {m' n' p' q' : Type*} [Zero R]
    (e₁ : m ≃ m') (e₂ : n ≃ n') (f₁ : p ≃ p') (f₂ : q ≃ q')
    (L₁ : Pencil m n R) (L₂ : Pencil p q R) :
    (L₁.reindex e₁ e₂).directSum (L₂.reindex f₁ f₂) =
      (L₁.directSum L₂).reindex (e₁.sumCongr f₁) (e₂.sumCongr f₂) := by
  ext i j <;> rcases i with i | i <;> rcases j with j | j <;> rfl

theorem AreStrictlyEquivalent.transpose [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommSemiring R] {L M : Pencil m n R} (h : L.AreStrictlyEquivalent M) :
    L.transpose.AreStrictlyEquivalent M.transpose := by
  rcases h with ⟨P, Q, h1, h2⟩
  refine ⟨⟨Q.valᵀ, Q⁻¹.valᵀ, ?_, ?_⟩, ⟨P.valᵀ, P⁻¹.valᵀ, ?_, ?_⟩, ?_, ?_⟩
  · rw [← Matrix.transpose_mul]; simp
  · rw [← Matrix.transpose_mul]; simp
  · rw [← Matrix.transpose_mul]; simp
  · rw [← Matrix.transpose_mul]; simp
  · change M.1ᵀ = Q.valᵀ * L.1ᵀ * P.valᵀ
    rw [h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  · change M.2ᵀ = Q.valᵀ * L.2ᵀ * P.valᵀ
    rw [h2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem AreStrictlyEquivalent.reindex {m' n' : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n'] [Semiring R]
    {L M : Pencil m n R} (h : L.AreStrictlyEquivalent M) (eₘ : m ≃ m') (eₙ : n ≃ n') :
    (L.reindex eₘ eₙ).AreStrictlyEquivalent (M.reindex eₘ eₙ) := by
  rcases h with ⟨P, Q, h1, h2⟩
  let P' : Matrix.GeneralLinearGroup m' R :=
    ⟨Matrix.reindex eₘ eₘ P.val, Matrix.reindex eₘ eₘ P⁻¹.val,
      by simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, P.mul_inv,
        Matrix.submatrix_one_equiv],
      by simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, P.inv_mul,
        Matrix.submatrix_one_equiv]⟩
  let Q' : Matrix.GeneralLinearGroup n' R :=
    ⟨Matrix.reindex eₙ eₙ Q.val, Matrix.reindex eₙ eₙ Q⁻¹.val,
      by simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Q.mul_inv,
        Matrix.submatrix_one_equiv],
      by simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Q.inv_mul,
        Matrix.submatrix_one_equiv]⟩
  refine ⟨P', Q', ?_, ?_⟩
  · change Matrix.reindex eₘ eₙ M.1 =
        Matrix.reindex eₘ eₘ P.val * Matrix.reindex eₘ eₙ L.1 * Matrix.reindex eₙ eₙ Q.val
    simp only [h1, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  · change Matrix.reindex eₘ eₙ M.2 =
        Matrix.reindex eₘ eₘ P.val * Matrix.reindex eₘ eₙ L.2 * Matrix.reindex eₙ eₙ Q.val
    simp only [h2, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem AreStrictlyEquivalent.directSum [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Semiring R]
    {L₁ M₁ : Pencil m n R} {L₂ M₂ : Pencil p q R}
    (h₁ : L₁.AreStrictlyEquivalent M₁) (h₂ : L₂.AreStrictlyEquivalent M₂) :
    (L₁.directSum L₂).AreStrictlyEquivalent (M₁.directSum M₂) := by
  rcases h₁ with ⟨P₁, Q₁, h11, h12⟩
  rcases h₂ with ⟨P₂, Q₂, h21, h22⟩
  let P : Matrix.GeneralLinearGroup (m ⊕ p) R :=
    ⟨Matrix.fromBlocks P₁.val 0 0 P₂.val, Matrix.fromBlocks P₁⁻¹.val 0 0 P₂⁻¹.val,
      by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one],
      by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]⟩
  let Q : Matrix.GeneralLinearGroup (n ⊕ q) R :=
    ⟨Matrix.fromBlocks Q₁.val 0 0 Q₂.val, Matrix.fromBlocks Q₁⁻¹.val 0 0 Q₂⁻¹.val,
      by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one],
      by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]⟩
  refine ⟨P, Q, ?_, ?_⟩
  · change Matrix.fromBlocks M₁.1 0 0 M₂.1 =
        Matrix.fromBlocks P₁.val 0 0 P₂.val * Matrix.fromBlocks L₁.1 0 0 L₂.1 *
          Matrix.fromBlocks Q₁.val 0 0 Q₂.val
    simp [Matrix.fromBlocks_multiply, h11, h21]
  · change Matrix.fromBlocks M₁.2 0 0 M₂.2 =
        Matrix.fromBlocks P₁.val 0 0 P₂.val * Matrix.fromBlocks L₁.2 0 0 L₂.2 *
          Matrix.fromBlocks Q₁.val 0 0 Q₂.val
    simp [Matrix.fromBlocks_multiply, h12, h22]

theorem AreStrictlyEquivalent.directSum_left [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Semiring R]
    (L : Pencil p q R) {L₁ M₁ : Pencil m n R} (h : L₁.AreStrictlyEquivalent M₁) :
    (L.directSum L₁).AreStrictlyEquivalent (L.directSum M₁) :=
  (AreStrictlyEquivalent.refl L).directSum h

theorem AreStrictlyEquivalent.directSum_right [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Semiring R]
    {L₁ M₁ : Pencil m n R} (h : L₁.AreStrictlyEquivalent M₁) (L : Pencil p q R) :
    (L₁.directSum L).AreStrictlyEquivalent (M₁.directSum L) :=
  h.directSum (AreStrictlyEquivalent.refl L)

private def permUnit [Fintype m] [DecidableEq m] [Semiring R] (σ : Equiv.Perm m) :
    Matrix.GeneralLinearGroup m R where
  val := σ.toPEquiv.toMatrix
  inv := σ⁻¹.toPEquiv.toMatrix
  val_inv := by
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [Matrix.submatrix_apply, PEquiv.toMatrix_apply, Matrix.one_apply]
  inv_val := by
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [Matrix.submatrix_apply, PEquiv.toMatrix_apply, Matrix.one_apply, Equiv.Perm.inv_def]

theorem areStrictlyEquivalent_reindex_reindex {m₀ n₀ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Semiring R] (L : Pencil m₀ n₀ R)
    (e₁ f₁ : m₀ ≃ m) (e₂ f₂ : n₀ ≃ n) :
    (L.reindex e₁ e₂).AreStrictlyEquivalent (L.reindex f₁ f₂) := by
  refine ⟨permUnit (f₁.symm.trans e₁), permUnit (e₂.symm.trans f₂), ?_, ?_⟩
  all_goals
    dsimp only [permUnit]
    rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [reindex_def]

theorem directSum_comm_areStrictlyEquivalent [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Semiring R]
    (L₁ : Pencil m n R) (L₂ : Pencil p q R) :
    (L₁.directSum L₂).AreStrictlyEquivalent
      ((L₂.directSum L₁).reindex (Equiv.sumComm p m) (Equiv.sumComm q n)) := by
  have heq : L₁.directSum L₂ =
      (L₂.directSum L₁).reindex (Equiv.sumComm p m) (Equiv.sumComm q n) := by
    ext i j <;> rcases i with i | i <;> rcases j with j | j <;> rfl
  rw [heq]
  exact AreStrictlyEquivalent.refl _

theorem directSum_assoc_areStrictlyEquivalent {r s : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    [Semiring R] (L₁ : Pencil m n R) (L₂ : Pencil p q R) (L₃ : Pencil r s R) :
    (L₁.directSum (L₂.directSum L₃)).AreStrictlyEquivalent
      (((L₁.directSum L₂).directSum L₃).reindex
        (Equiv.sumAssoc m p r) (Equiv.sumAssoc n q s)) := by
  have heq : L₁.directSum (L₂.directSum L₃) =
      ((L₁.directSum L₂).directSum L₃).reindex
        (Equiv.sumAssoc m p r) (Equiv.sumAssoc n q s) := by
    ext i j <;> rcases i with i | i | i <;> rcases j with j | j | j <;> rfl
  rw [heq]
  exact AreStrictlyEquivalent.refl _

end Algebraic

section CanonicalBlocks

variable {R : Type*}

/-- Canonical $k \times k$ Jordan pencil $J_k(\mu)_{\mathrm{mat}} - \lambda I_k$ associated with a
finite eigenvalue $\mu \in R$. -/
@[expose] def jordanBlockFinite [Ring R] (μ : R) (k : ℕ) : Pencil (Fin k) (Fin k) R :=
  (Matrix.upperJordanBlock k μ, -(1 : Matrix (Fin k) (Fin k) R))

theorem jordanBlockFinite_def [Ring R] (μ : R) (k : ℕ) :
    jordanBlockFinite μ k =
      (Matrix.upperJordanBlock k μ, -(1 : Matrix (Fin k) (Fin k) R)) := rfl

/-- Canonical $k \times k$ Jordan pencil $I_k - \lambda J_k(0)_{\mathrm{mat}}$ associated with the
infinite eigenvalue $\infty$. -/
@[expose] def jordanBlockInfinite [Ring R] (k : ℕ) : Pencil (Fin k) (Fin k) R :=
  ((1 : Matrix (Fin k) (Fin k) R),
    -(TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) R))

theorem jordanBlockInfinite_def [Ring R] (k : ℕ) :
    jordanBlockInfinite (R := R) k =
      ((1 : Matrix (Fin k) (Fin k) R),
        -(TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) R)) := rfl

/-- Canonical $k \times k$ Jordan pencil $J_k(\mu)$ associated with an extended eigenvalue
$\mu \in R \cup \{\infty\} = \mathrm{OnePoint}\,R$. -/
@[expose] def jordanBlock [Ring R] (μ : OnePoint R) (k : ℕ) : Pencil (Fin k) (Fin k) R :=
  match μ with
  | OnePoint.some z => jordanBlockFinite z k
  | Option.none => jordanBlockInfinite k

@[simp]
theorem jordanBlock_some [Ring R] (z : R) (k : ℕ) :
    jordanBlock (OnePoint.some z) k = jordanBlockFinite z k := rfl

@[simp]
theorem jordanBlock_infty [Ring R] (k : ℕ) :
    jordanBlock (Option.none : OnePoint R) k = jordanBlockInfinite k := rfl

theorem jordanBlock_transpose_areStrictlyEquivalent [Ring R] (μ : OnePoint R) (s : ℕ) :
    ((jordanBlock (R := R) μ s).transpose).AreStrictlyEquivalent (jordanBlock (R := R) μ s) := by
  have heq : ((jordanBlock (R := R) μ s).transpose).reindex Fin.revPerm Fin.revPerm =
      jordanBlock (R := R) μ s := by
    induction μ using OnePoint.rec with
    | coe z =>
      ext i j
      · simp only [jordanBlock_some, jordanBlockFinite_def, reindex_def, transpose_def,
          Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Fin.revPerm_symm,
          Fin.revPerm_apply, Matrix.upperJordanBlock_apply]
        have h0 : (Fin.rev j = Fin.rev i) ↔ (i = j) := Fin.rev_inj.trans eq_comm
        have h1 : ((Fin.rev i).1 = (Fin.rev j).1 + 1) ↔ ((j : ℕ) = (i : ℕ) + 1) := by
          simp only [Fin.val_rev]; have := i.2; have := j.2; omega
        simp only [h0, h1]
      · simp only [jordanBlock_some, jordanBlockFinite_def, reindex_def, transpose_def,
          Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.neg_apply,
          Matrix.one_apply, Fin.revPerm_symm, Fin.revPerm_apply]
        have h0 : (Fin.rev j = Fin.rev i) ↔ (i = j) := Fin.rev_inj.trans eq_comm
        simp only [h0]
    | infty =>
      change ((jordanBlock (R := R) Option.none s).transpose).reindex Fin.revPerm Fin.revPerm =
        jordanBlock (R := R) Option.none s
      ext i j
      · simp only [jordanBlock_infty, jordanBlockInfinite_def, reindex_def, transpose_def,
          Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply,
          Fin.revPerm_symm, Fin.revPerm_apply]
        have h0 : (Fin.rev j = Fin.rev i) ↔ (i = j) := Fin.rev_inj.trans eq_comm
        simp only [h0]
      · simp only [jordanBlock_infty, jordanBlockInfinite_def, reindex_def, transpose_def,
          Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.neg_apply,
          TauCeti.superdiagonalShift_apply, Fin.revPerm_symm, Fin.revPerm_apply]
        have h1 : ((Fin.rev i).1 = (Fin.rev j).1 + 1) ↔ ((j : ℕ) = (i : ℕ) + 1) := by
          simp only [Fin.val_rev]; have := i.2; have := j.2; omega
        simp only [h1]
  have h1 := areStrictlyEquivalent_reindex_reindex (jordanBlock (R := R) μ s).transpose
    (Equiv.refl _) Fin.revPerm (Equiv.refl _) Fin.revPerm
  rwa [reindex_refl, heq] at h1

/-- Canonical right singular block $L_k$ of size $k \times (k + 1)$ ($k \ge 0$), with
$(L_k(\lambda))_{i, i} = 1$ and $(L_k(\lambda))_{i, i+1} = \lambda$. -/
@[expose] def rightSingularBlock [Semiring R] (k : ℕ) : Pencil (Fin k) (Fin (k + 1)) R :=
  (Matrix.of fun i : Fin k ↦ fun j : Fin (k + 1) ↦ if i.1 = j.1 then 1 else 0,
    Matrix.of fun i : Fin k ↦ fun j : Fin (k + 1) ↦ if i.1 + 1 = j.1 then 1 else 0)

theorem rightSingularBlock_def [Semiring R] (k : ℕ) :
    rightSingularBlock (R := R) k =
      (Matrix.of fun i : Fin k ↦ fun j : Fin (k + 1) ↦ if i.1 = j.1 then 1 else 0,
        Matrix.of fun i : Fin k ↦ fun j : Fin (k + 1) ↦ if i.1 + 1 = j.1 then 1 else 0) := rfl

/-- Canonical left singular block $L_k^\top$ of size $(k + 1) \times k$ ($k \ge 0$), defined as
the transpose of `rightSingularBlock k`. -/
@[expose] def leftSingularBlock [Semiring R] (k : ℕ) : Pencil (Fin (k + 1)) (Fin k) R :=
  (rightSingularBlock k).transpose

theorem leftSingularBlock_def [Semiring R] (k : ℕ) :
    leftSingularBlock (R := R) k = (rightSingularBlock k).transpose := rfl

end CanonicalBlocks

end Pencil

end Matrix

namespace Multiset

/-- The $i$-th Weyr characteristic $W_i(\mathcal{S}) = |\{s \in \mathcal{S} : s \ge i\}|$ of a
finite multiset $\mathcal{S}$ of natural numbers. In particular,
$W_0(\mathcal{S}) = |\mathcal{S}|$. -/
@[expose] def weyrChar (S : Multiset ℕ) (i : ℕ) : ℕ :=
  (S.filter (i ≤ ·)).card

theorem weyrChar_def (S : Multiset ℕ) (i : ℕ) :
    S.weyrChar i = (S.filter (i ≤ ·)).card := rfl

@[simp]
theorem weyrChar_zero (S : Multiset ℕ) : S.weyrChar 0 = S.card := by
  simp [weyrChar]

@[simp]
theorem weyrChar_empty (i : ℕ) : (0 : Multiset ℕ).weyrChar i = 0 := by
  simp [weyrChar]

@[simp]
theorem weyrChar_singleton (s i : ℕ) :
    ({s} : Multiset ℕ).weyrChar i = if i ≤ s then 1 else 0 := by
  by_cases h : i ≤ s
  · simp [weyrChar, Multiset.filter_singleton, h]
  · simp [weyrChar, Multiset.filter_singleton, h]

@[simp]
theorem weyrChar_add (S T : Multiset ℕ) (i : ℕ) :
    (S + T).weyrChar i = S.weyrChar i + T.weyrChar i := by
  simp [weyrChar, Multiset.filter_add]

theorem weyrChar_antitone (S : Multiset ℕ) : Antitone S.weyrChar := by
  intro i j hij
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun s ↦ ?_)
  simp only [Multiset.count_filter]
  split_ifs <;> omega

theorem weyrChar_eq_zero_of_gt {S : Multiset ℕ} {i : ℕ} (hi : ∀ s ∈ S, s < i) :
    S.weyrChar i = 0 := by
  rw [weyrChar, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro s hs
  exact not_le_of_gt (hi s hs)

theorem weyrChar_eventually_zero (S : Multiset ℕ) : ∃ N, ∀ i ≥ N, S.weyrChar i = 0 := by
  refine ⟨S.sum + 1, fun i hi ↦ weyrChar_eq_zero_of_gt fun s hs ↦ ?_⟩
  have hle : s ≤ S.sum := Multiset.le_sum_of_mem hs
  omega

theorem sum_weyrChar_eq_sum (S : Multiset ℕ) (N : ℕ) (hN : ∀ s ∈ S, s ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, S.weyrChar i = S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons s S ih =>
    have hs : s ≤ N := hN s (Multiset.mem_cons_self s S)
    have hS : ∀ x ∈ S, x ≤ N := fun x hx ↦ hN x (Multiset.mem_cons_of_mem hx)
    rw [← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]
    simp_rw [weyrChar_add, weyrChar_singleton]
    rw [Finset.sum_add_distrib, ih hS]
    have hcard : (∑ i ∈ Finset.Icc 1 N, if i ≤ s then 1 else 0) = s := by
      have hsub : (Finset.Icc 1 N).filter (· ≤ s) = Finset.Icc 1 s := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      simp [Finset.sum_boole, hsub]
    omega

theorem weyrChar_sub_succ_eq_count (S : Multiset ℕ) (k : ℕ) :
    S.weyrChar k - S.weyrChar (k + 1) = S.count k := by
  have hsplit : S.filter (k ≤ ·) = S.filter (· = k) + S.filter (k + 1 ≤ ·) := by
    rw [← Multiset.filter_add_not (fun x ↦ x = k) (S.filter (k ≤ ·))]
    congr 1
    · ext x
      simp only [Multiset.count_filter]
      by_cases h1 : x = k <;> by_cases _h2 : k ≤ x <;> simp [h1]
    · ext x
      simp only [Multiset.count_filter]
      by_cases h1 : x = k <;> by_cases h2 : k ≤ x <;> by_cases h3 : k + 1 ≤ x <;>
        simp [h1, h2, h3] <;> omega
  have hcard : S.weyrChar k = S.count k + S.weyrChar (k + 1) := by
    unfold weyrChar
    rw [hsplit, Multiset.card_add, Multiset.count_eq_card_filter_eq]
    congr 2
    ext x
    simp [eq_comm]
  omega

/-- Two finite multisets of natural numbers with the same Weyr characteristic at all indices
$i \ge 0$ are equal. -/
theorem ext_of_weyrChar_eq {S T : Multiset ℕ} (h : ∀ i, S.weyrChar i = T.weyrChar i) :
    S = T := by
  ext k
  rw [← weyrChar_sub_succ_eq_count, ← weyrChar_sub_succ_eq_count, h k, h (k + 1)]

/-- Two finite multisets of positive integers with the same Weyr characteristic at all indices
$i \ge 1$ are equal. -/
theorem ext_of_weyrChar_pos_eq {S T : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s) (hT : ∀ t ∈ T, 1 ≤ t)
    (h : ∀ i ≥ 1, S.weyrChar i = T.weyrChar i) :
    S = T := by
  apply ext_of_weyrChar_eq
  intro i
  cases i with
  | zero =>
    have hS0 : S.weyrChar 0 = S.weyrChar 1 := by
      simp only [weyrChar]
      congr 1
      ext x
      simp only [Multiset.count_filter]
      by_cases hx : x ∈ S
      · have h1 := hS x hx
        simp [h1]
      · simp [hx]
    have hT0 : T.weyrChar 0 = T.weyrChar 1 := by
      simp only [weyrChar]
      congr 1
      ext x
      simp only [Multiset.count_filter]
      by_cases hx : x ∈ T
      · have h1 := hT x hx
        simp [h1]
      · simp [hx]
    rw [hS0, hT0, h 1 le_rfl]
  | succ k =>
    exact h (k + 1) (Nat.succ_pos k)

end Multiset

namespace Matrix

/-- Combinatorial data of a Kronecker canonical form (unique up to block permutation):
a finite multiset of right singular block sizes $c \ge 0$, a finite multiset of left singular
block sizes $d \ge 0$, and for each extended eigenvalue $\mu \in K \cup \{\infty\}$ a finite
multiset of Jordan block sizes $s \ge 1$. -/
@[ext]
structure KroneckerForm (K : Type*) where
  /-- Multiset of sizes $k \ge 0$ of right singular blocks $L_k$ ($k \times (k + 1)$). -/
  rightBlocks : Multiset ℕ
  /-- Multiset of sizes $k \ge 0$ of left singular blocks $L_k^\top$ ($(k + 1) \times k$). -/
  leftBlocks : Multiset ℕ
  /-- Finitely supported assignment of Jordan block sizes $k \ge 1$ to
  $\mu \in K \cup \{\infty\}$. -/
  jordanBlocks : OnePoint K →₀ Multiset ℕ
  /-- Every Jordan block has size at least $1$. -/
  jordanBlocks_pos : ∀ μ s, s ∈ jordanBlocks μ → 1 ≤ s

namespace KroneckerForm

section WeyrAndDimensions

variable {K : Type*} (F : KroneckerForm K)

/-- The $i$-th right singular Weyr characteristic $r_i(F)$ ($i \ge 0$). -/
@[expose] def rightWeyr (i : ℕ) : ℕ :=
  F.rightBlocks.weyrChar i

theorem rightWeyr_def (i : ℕ) : F.rightWeyr i = F.rightBlocks.weyrChar i := rfl

/-- The $i$-th left singular Weyr characteristic $\ell_i(F)$ ($i \ge 0$). -/
@[expose] def leftWeyr (i : ℕ) : ℕ :=
  F.leftBlocks.weyrChar i

theorem leftWeyr_def (i : ℕ) : F.leftWeyr i = F.leftBlocks.weyrChar i := rfl

/-- The $i$-th Jordan Weyr characteristic $W_i(\mu, F)$ at $\mu \in K \cup \{\infty\}$
($i \ge 1$). -/
@[expose] def jordanWeyr (μ : OnePoint K) (i : ℕ) : ℕ :=
  (F.jordanBlocks μ).weyrChar i

theorem jordanWeyr_def (μ : OnePoint K) (i : ℕ) :
    F.jordanWeyr μ i = (F.jordanBlocks μ).weyrChar i := rfl

theorem rightWeyr_antitone : Antitone F.rightWeyr :=
  F.rightBlocks.weyrChar_antitone

theorem leftWeyr_antitone : Antitone F.leftWeyr :=
  F.leftBlocks.weyrChar_antitone

theorem jordanWeyr_antitone (μ : OnePoint K) : Antitone (F.jordanWeyr μ) :=
  (F.jordanBlocks μ).weyrChar_antitone

theorem rightWeyr_eventually_zero : ∃ N, ∀ i ≥ N, F.rightWeyr i = 0 :=
  F.rightBlocks.weyrChar_eventually_zero

theorem leftWeyr_eventually_zero : ∃ N, ∀ i ≥ N, F.leftWeyr i = 0 :=
  F.leftBlocks.weyrChar_eventually_zero

theorem jordanWeyr_eq_zero_of_notMem_support {μ : OnePoint K} (hμ : μ ∉ F.jordanBlocks.support)
    (i : ℕ) : F.jordanWeyr μ i = 0 := by
  rw [Finsupp.notMem_support_iff] at hμ
  simp [jordanWeyr, hμ]

theorem jordanWeyr_eventually_zero (μ : OnePoint K) : ∃ N, ∀ i ≥ N, F.jordanWeyr μ i = 0 :=
  (F.jordanBlocks μ).weyrChar_eventually_zero

/-- Uniqueness of a Kronecker canonical form from its Weyr characteristics $r$, $\ell$, and $W$. -/
theorem ext_of_weyr {F₁ F₂ : KroneckerForm K}
    (hr : ∀ i, F₁.rightWeyr i = F₂.rightWeyr i)
    (hl : ∀ i, F₁.leftWeyr i = F₂.leftWeyr i)
    (hW : ∀ μ, ∀ i ≥ 1, F₁.jordanWeyr μ i = F₂.jordanWeyr μ i) :
    F₁ = F₂ := by
  have h1 : F₁.rightBlocks = F₂.rightBlocks := Multiset.ext_of_weyrChar_eq hr
  have h2 : F₁.leftBlocks = F₂.leftBlocks := Multiset.ext_of_weyrChar_eq hl
  have h3 : F₁.jordanBlocks = F₂.jordanBlocks := by
    ext μ
    exact congrArg (Multiset.count _)
      (Multiset.ext_of_weyrChar_pos_eq (F₁.jordanBlocks_pos μ) (F₂.jordanBlocks_pos μ) (hW μ))
  exact KroneckerForm.ext h1 h2 h3

/-- Total number of rows $m$ of the block-diagonal pencil associated with $F$. -/
@[expose] def rows : ℕ :=
  F.rightBlocks.sum + (F.leftBlocks.sum + F.leftBlocks.card) +
    F.jordanBlocks.sum fun _ S ↦ S.sum

theorem rows_def :
    F.rows = F.rightBlocks.sum + (F.leftBlocks.sum + F.leftBlocks.card) +
      F.jordanBlocks.sum fun _ S ↦ S.sum := rfl

/-- Total number of columns $n$ of the block-diagonal pencil associated with $F$. -/
@[expose] def cols : ℕ :=
  (F.rightBlocks.sum + F.rightBlocks.card) + F.leftBlocks.sum +
    F.jordanBlocks.sum fun _ S ↦ S.sum

theorem cols_def :
    F.cols = (F.rightBlocks.sum + F.rightBlocks.card) + F.leftBlocks.sum +
      F.jordanBlocks.sum fun _ S ↦ S.sum := rfl

/-- Normal rank $\mathrm{rank}(F) = m - \ell_0(F) = n - r_0(F)$ of a Kronecker canonical form. -/
@[expose] def rank : ℕ :=
  F.rightBlocks.sum + F.leftBlocks.sum + F.jordanBlocks.sum fun _ S ↦ S.sum

theorem rank_def :
    F.rank = F.rightBlocks.sum + F.leftBlocks.sum + F.jordanBlocks.sum fun _ S ↦ S.sum := rfl

theorem rows_eq_rank_add_leftWeyr_zero : F.rows = F.rank + F.leftWeyr 0 := by
  simp only [rows, rank, leftWeyr, Multiset.weyrChar_zero]
  omega

theorem cols_eq_rank_add_rightWeyr_zero : F.cols = F.rank + F.rightWeyr 0 := by
  simp only [cols, rank, rightWeyr, Multiset.weyrChar_zero]
  omega

theorem rank_eq_rows_sub_leftWeyr_zero : F.rank = F.rows - F.leftWeyr 0 := by
  rw [rows_eq_rank_add_leftWeyr_zero]
  omega

theorem rank_eq_cols_sub_rightWeyr_zero : F.rank = F.cols - F.rightWeyr 0 := by
  rw [cols_eq_rank_add_rightWeyr_zero]
  omega

theorem rows_eq_sum_weyr (N : ℕ)
    (hr : ∀ c ∈ F.rightBlocks, c ≤ N)
    (hl : ∀ d ∈ F.leftBlocks, d ≤ N)
    (hW : ∀ μ, ∀ s ∈ F.jordanBlocks μ, s ≤ N) :
    F.rows = (∑ i ∈ Finset.Icc 1 N, F.rightWeyr i) +
      (∑ i ∈ Finset.Icc 0 N, F.leftWeyr i) +
      ∑ μ ∈ F.jordanBlocks.support, ∑ i ∈ Finset.Icc 1 N, F.jordanWeyr μ i := by
  have h1 : ∑ i ∈ Finset.Icc 1 N, F.rightWeyr i = F.rightBlocks.sum :=
    Multiset.sum_weyrChar_eq_sum F.rightBlocks N hr
  have h2 : ∑ i ∈ Finset.Icc 0 N, F.leftWeyr i = F.leftBlocks.sum + F.leftBlocks.card := by
    have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [leftWeyr, Multiset.weyrChar_zero]
    rw [Multiset.sum_weyrChar_eq_sum F.leftBlocks N hl]
    omega
  have h3 : (∑ μ ∈ F.jordanBlocks.support, ∑ i ∈ Finset.Icc 1 N, F.jordanWeyr μ i) =
      F.jordanBlocks.sum fun _ S ↦ S.sum := by
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    exact Multiset.sum_weyrChar_eq_sum (F.jordanBlocks μ) N (hW μ)
  rw [rows, h1, h2, h3]

theorem cols_eq_sum_weyr (N : ℕ)
    (hr : ∀ c ∈ F.rightBlocks, c ≤ N)
    (hl : ∀ d ∈ F.leftBlocks, d ≤ N)
    (hW : ∀ μ, ∀ s ∈ F.jordanBlocks μ, s ≤ N) :
    F.cols = (∑ i ∈ Finset.Icc 0 N, F.rightWeyr i) +
      (∑ i ∈ Finset.Icc 1 N, F.leftWeyr i) +
      ∑ μ ∈ F.jordanBlocks.support, ∑ i ∈ Finset.Icc 1 N, F.jordanWeyr μ i := by
  have h1 : ∑ i ∈ Finset.Icc 0 N, F.rightWeyr i = F.rightBlocks.sum + F.rightBlocks.card := by
    have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [rightWeyr, Multiset.weyrChar_zero]
    rw [Multiset.sum_weyrChar_eq_sum F.rightBlocks N hr]
    omega
  have h2 : ∑ i ∈ Finset.Icc 1 N, F.leftWeyr i = F.leftBlocks.sum :=
    Multiset.sum_weyrChar_eq_sum F.leftBlocks N hl
  have h3 : (∑ μ ∈ F.jordanBlocks.support, ∑ i ∈ Finset.Icc 1 N, F.jordanWeyr μ i) =
      F.jordanBlocks.sum fun _ S ↦ S.sum := by
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    exact Multiset.sum_weyrChar_eq_sum (F.jordanBlocks μ) N (hW μ)
  rw [cols, h1, h2, h3]

end WeyrAndDimensions

section PencilRealization

private structure BlockSpec (K : Type*) where
  rows : ℕ
  cols : ℕ
  pencil : Pencil (Fin rows) (Fin cols) K

private def foldStep {K : Type*} [Zero K] (a b : BlockSpec K) : BlockSpec K :=
  ⟨a.rows + b.rows, a.cols + b.cols,
    (a.pencil.directSum b.pencil).reindex finSumFinEquiv finSumFinEquiv⟩

private def foldBlocks {K : Type*} [Zero K] : List (BlockSpec K) → BlockSpec K
  | [] => ⟨0, 0, (0, 0)⟩
  | b :: bs => foldStep b (foldBlocks bs)

private theorem foldBlocks_rows {K : Type*} [Zero K] (bs : List (BlockSpec K)) :
    (foldBlocks bs).rows = (bs.map BlockSpec.rows).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [foldBlocks, foldStep, ih]

private theorem foldBlocks_cols {K : Type*} [Zero K] (bs : List (BlockSpec K)) :
    (foldBlocks bs).cols = (bs.map BlockSpec.cols).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [foldBlocks, foldStep, ih]

private theorem sum_sort_le (S : Multiset ℕ) : (S.sort (· ≤ ·)).sum = S.sum := by
  rw [← Multiset.sum_coe]
  exact congrArg Multiset.sum (Multiset.sort_eq S (· ≤ ·))

private theorem sum_sort_add_one (S : Multiset ℕ) :
    ((S.sort (· ≤ ·)).map (fun k ↦ k + 1)).sum = S.sum + S.card := by
  have h1 : ∀ l : List ℕ, (l.map (fun k ↦ k + 1)).sum = l.sum + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  rw [h1, sum_sort_le, Multiset.length_sort]

private theorem sum_flatMap_nat {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private def rightBlockList (K : Type*) [Semiring K] (S : Multiset ℕ) : List (BlockSpec K) :=
  (S.sort (· ≤ ·)).map fun k ↦ ⟨k, k + 1, Pencil.rightSingularBlock k⟩

private theorem rightBlockList_rows (K : Type*) [Semiring K] (S : Multiset ℕ) :
    ((rightBlockList K S).map BlockSpec.rows).sum = S.sum := by
  have h1 : (rightBlockList K S).map BlockSpec.rows = S.sort (· ≤ ·) := by
    simp [rightBlockList, Function.comp_def]
  rw [h1, sum_sort_le]

private theorem rightBlockList_cols (K : Type*) [Semiring K] (S : Multiset ℕ) :
    ((rightBlockList K S).map BlockSpec.cols).sum = S.sum + S.card := by
  have h1 : (rightBlockList K S).map BlockSpec.cols =
      (S.sort (· ≤ ·)).map (fun k ↦ k + 1) := by
    simp [rightBlockList, Function.comp_def]
  rw [h1, sum_sort_add_one]

private def leftBlockList (K : Type*) [Semiring K] (S : Multiset ℕ) : List (BlockSpec K) :=
  (S.sort (· ≤ ·)).map fun k ↦ ⟨k + 1, k, Pencil.leftSingularBlock k⟩

private theorem leftBlockList_rows (K : Type*) [Semiring K] (S : Multiset ℕ) :
    ((leftBlockList K S).map BlockSpec.rows).sum = S.sum + S.card := by
  have h1 : (leftBlockList K S).map BlockSpec.rows =
      (S.sort (· ≤ ·)).map (fun k ↦ k + 1) := by
    simp [leftBlockList, Function.comp_def]
  rw [h1, sum_sort_add_one]

private theorem leftBlockList_cols (K : Type*) [Semiring K] (S : Multiset ℕ) :
    ((leftBlockList K S).map BlockSpec.cols).sum = S.sum := by
  have h1 : (leftBlockList K S).map BlockSpec.cols = S.sort (· ≤ ·) := by
    simp [leftBlockList, Function.comp_def]
  rw [h1, sum_sort_le]

private def jordanBlockListFor (K : Type*) [Ring K] (μ : OnePoint K) (S : Multiset ℕ) :
    List (BlockSpec K) :=
  (S.sort (· ≤ ·)).map fun k ↦ ⟨k, k, Pencil.jordanBlock μ k⟩

private theorem jordanBlockListFor_rows (K : Type*) [Ring K] (μ : OnePoint K) (S : Multiset ℕ) :
    ((jordanBlockListFor K μ S).map BlockSpec.rows).sum = S.sum := by
  have h1 : (jordanBlockListFor K μ S).map BlockSpec.rows = S.sort (· ≤ ·) := by
    simp [jordanBlockListFor, Function.comp_def]
  rw [h1, sum_sort_le]

private theorem jordanBlockListFor_cols (K : Type*) [Ring K] (μ : OnePoint K) (S : Multiset ℕ) :
    ((jordanBlockListFor K μ S).map BlockSpec.cols).sum = S.sum := by
  have h1 : (jordanBlockListFor K μ S).map BlockSpec.cols = S.sort (· ≤ ·) := by
    simp [jordanBlockListFor, Function.comp_def]
  rw [h1, sum_sort_le]

private noncomputable def jordanBlockList {K : Type*} [Ring K]
    (J : OnePoint K →₀ Multiset ℕ) : List (BlockSpec K) :=
  J.support.toList.flatMap fun μ ↦ jordanBlockListFor K μ (J μ)

private theorem sum_map_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  have h : (∑ x ∈ s, f x) = (s.toList.map f).sum := by
    rw [Finset.sum_eq_multiset_sum]
    simp
  exact h.symm

private theorem jordanBlockList_rows {K : Type*} [Ring K] (J : OnePoint K →₀ Multiset ℕ) :
    ((jordanBlockList J).map BlockSpec.rows).sum = J.sum fun _ S ↦ S.sum := by
  unfold jordanBlockList
  rw [sum_flatMap_nat]
  simp only [jordanBlockListFor_rows]
  exact sum_map_toList J.support (fun a ↦ (J a).sum)

private theorem jordanBlockList_cols {K : Type*} [Ring K] (J : OnePoint K →₀ Multiset ℕ) :
    ((jordanBlockList J).map BlockSpec.cols).sum = J.sum fun _ S ↦ S.sum := by
  unfold jordanBlockList
  rw [sum_flatMap_nat]
  simp only [jordanBlockListFor_cols]
  exact sum_map_toList J.support (fun a ↦ (J a).sum)

private noncomputable def allBlocks {K : Type*} [Ring K] (F : KroneckerForm K) :
    List (BlockSpec K) :=
  rightBlockList K F.rightBlocks ++ leftBlockList K F.leftBlocks ++ jordanBlockList F.jordanBlocks

private theorem allBlocks_rows {K : Type*} [Ring K] (F : KroneckerForm K) :
    (foldBlocks (allBlocks F)).rows = F.rows := by
  rw [foldBlocks_rows, allBlocks, List.map_append, List.map_append,
    List.sum_append, List.sum_append, rightBlockList_rows, leftBlockList_rows,
    jordanBlockList_rows, rows]

private theorem allBlocks_cols {K : Type*} [Ring K] (F : KroneckerForm K) :
    (foldBlocks (allBlocks F)).cols = F.cols := by
  rw [foldBlocks_cols, allBlocks, List.map_append, List.map_append,
    List.sum_append, List.sum_append, rightBlockList_cols, leftBlockList_cols,
    jordanBlockList_cols, cols]

/-- Concrete block-diagonal matrix pencil of size $F.\mathrm{rows} \times F.\mathrm{cols}$
realizing a Kronecker canonical form $F$. -/
noncomputable def toPencil {K : Type*} [Ring K] (F : KroneckerForm K) :
    Pencil (Fin F.rows) (Fin F.cols) K :=
  (foldBlocks (allBlocks F)).pencil.reindex
    (finCongr (allBlocks_rows F)) (finCongr (allBlocks_cols F))

private def BlockEquiv {K : Type*} [Semiring K] (a b : BlockSpec K) : Prop :=
  ∃ (hr : b.rows = a.rows) (hc : b.cols = a.cols),
    a.pencil.AreStrictlyEquivalent (b.pencil.reindex (finCongr hr) (finCongr hc))

private theorem BlockEquiv.refl {K : Type*} [Semiring K] (a : BlockSpec K) :
    BlockEquiv a a :=
  ⟨rfl, rfl, by simp⟩

private theorem BlockEquiv.symm {K : Type*} [Semiring K] {a b : BlockSpec K}
    (h : BlockEquiv a b) : BlockEquiv b a := by
  rcases h with ⟨hr, hc, hEq⟩
  have h1 := Pencil.areStrictlyEquivalent_reindex_reindex b.pencil
    (Equiv.refl _) ((finCongr hr).trans (finCongr hr.symm))
    (Equiv.refl _) ((finCongr hc).trans (finCongr hc.symm))
  rw [Pencil.reindex_refl, ← Pencil.reindex_reindex] at h1
  exact ⟨hr.symm, hc.symm, h1.trans (hEq.symm.reindex (finCongr hr.symm) (finCongr hc.symm))⟩

private theorem BlockEquiv.trans {K : Type*} [Semiring K] {a b c : BlockSpec K}
    (h1 : BlockEquiv a b) (h2 : BlockEquiv b c) : BlockEquiv a c := by
  rcases h1 with ⟨hr1, hc1, hEq1⟩
  rcases h2 with ⟨hr2, hc2, hEq2⟩
  refine ⟨hr2.trans hr1, hc2.trans hc1,
    hEq1.trans ((hEq2.reindex (finCongr hr1) (finCongr hc1)).trans ?_)⟩
  rw [Pencil.reindex_reindex]
  exact Pencil.areStrictlyEquivalent_reindex_reindex _ _ _ _ _

private theorem BlockEquiv.unwrap {K : Type*} [Semiring K] {m n : ℕ}
    {P : Pencil (Fin m) (Fin n) K} {b : BlockSpec K}
    (h : BlockEquiv ⟨m, n, P⟩ b) (hr : b.rows = m) (hc : b.cols = n) :
    P.AreStrictlyEquivalent (b.pencil.reindex (finCongr hr) (finCongr hc)) := by
  rcases h with ⟨hr', hc', hEq⟩
  exact hEq.trans (Pencil.areStrictlyEquivalent_reindex_reindex _ _ _ _ _)

private theorem BlockEquiv.of_areStrictlyEquivalent {K : Type*} [Semiring K] {m n : ℕ}
    {P Q : Pencil (Fin m) (Fin n) K} (h : P.AreStrictlyEquivalent Q) :
    BlockEquiv ⟨m, n, P⟩ ⟨m, n, Q⟩ := by
  refine ⟨rfl, rfl, h.trans ?_⟩
  have h1 := Pencil.areStrictlyEquivalent_reindex_reindex Q
    (Equiv.refl _) (finCongr rfl) (Equiv.refl _) (finCongr rfl)
  rwa [Pencil.reindex_refl] at h1

private theorem BlockEquiv.foldStep {K : Type*} [Semiring K] {a₁ a₂ b₁ b₂ : BlockSpec K}
    (h1 : BlockEquiv a₁ b₁) (h2 : BlockEquiv a₂ b₂) :
    BlockEquiv (foldStep a₁ a₂) (foldStep b₁ b₂) := by
  rcases h1 with ⟨hr1, hc1, hEq1⟩
  rcases h2 with ⟨hr2, hc2, hEq2⟩
  refine ⟨by dsimp [KroneckerForm.foldStep]; omega,
    by dsimp [KroneckerForm.foldStep]; omega, ?_⟩
  have hds := (hEq1.directSum hEq2).reindex finSumFinEquiv finSumFinEquiv
  rw [Pencil.directSum_reindex, Pencil.reindex_reindex] at hds
  dsimp only [KroneckerForm.foldStep]
  rw [Pencil.reindex_reindex]
  exact hds.trans (Pencil.areStrictlyEquivalent_reindex_reindex _ _ _ _ _)

private theorem foldStep_comm {K : Type*} [Semiring K] (a b : BlockSpec K) :
    BlockEquiv (foldStep a b) (foldStep b a) := by
  refine ⟨Nat.add_comm b.rows a.rows, Nat.add_comm b.cols a.cols, ?_⟩
  have hc := (Pencil.directSum_comm_areStrictlyEquivalent a.pencil b.pencil).reindex
    finSumFinEquiv finSumFinEquiv
  dsimp only [KroneckerForm.foldStep]
  rw [Pencil.reindex_reindex] at hc ⊢
  exact hc.trans (Pencil.areStrictlyEquivalent_reindex_reindex _ _ _ _ _)

private theorem foldStep_assoc {K : Type*} [Semiring K] (a b c : BlockSpec K) :
    BlockEquiv (foldStep a (foldStep b c)) (foldStep (foldStep a b) c) := by
  refine ⟨Nat.add_assoc a.rows b.rows c.rows, Nat.add_assoc a.cols b.cols c.cols, ?_⟩
  dsimp only [KroneckerForm.foldStep]
  nth_rw 1 [← Pencil.reindex_refl a.pencil]
  nth_rw 2 [← Pencil.reindex_refl c.pencil]
  rw [Pencil.directSum_reindex, Pencil.directSum_reindex,
    Pencil.reindex_reindex, Pencil.reindex_reindex, Pencil.reindex_reindex]
  have ha := (Pencil.directSum_assoc_areStrictlyEquivalent a.pencil b.pencil c.pencil).reindex
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
  rw [Pencil.reindex_reindex] at ha
  exact ha.trans (Pencil.areStrictlyEquivalent_reindex_reindex _ _ _ _ _)

private theorem foldBlocks_nil_left {K : Type*} [Semiring K] (a : BlockSpec K) :
    BlockEquiv (foldStep (foldBlocks []) a) a := by
  refine ⟨(Nat.zero_add a.rows).symm, (Nat.zero_add a.cols).symm, ?_⟩
  have heq : (foldStep (foldBlocks []) a).pencil =
      a.pencil.reindex (finCongr (Nat.zero_add a.rows).symm)
        (finCongr (Nat.zero_add a.cols).symm) := by
    dsimp only [foldStep, foldBlocks]
    ext i j <;>
    · have h1 : finSumFinEquiv.symm i = Sum.inr ((finCongr (Nat.zero_add a.rows)) i) :=
        finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
      have h2 : finSumFinEquiv.symm j = Sum.inr ((finCongr (Nat.zero_add a.cols)) j) :=
        finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
      simp only [Pencil.reindex_def, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
      rfl
  rw [heq]
  exact Pencil.AreStrictlyEquivalent.refl _

private theorem foldBlocks_singleton {K : Type*} [Semiring K] (b : BlockSpec K) :
    BlockEquiv (foldBlocks [b]) b := by
  refine ⟨(Nat.add_zero b.rows).symm, (Nat.add_zero b.cols).symm, ?_⟩
  have heq : (foldBlocks [b]).pencil =
      b.pencil.reindex (finCongr (Nat.add_zero b.rows).symm)
        (finCongr (Nat.add_zero b.cols).symm) := by
    dsimp only [foldBlocks, foldStep]
    ext i j <;>
    · have h1 : finSumFinEquiv.symm i = Sum.inl ((finCongr (Nat.add_zero b.rows)) i) :=
        finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
      have h2 : finSumFinEquiv.symm j = Sum.inl ((finCongr (Nat.add_zero b.cols)) j) :=
        finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
      simp only [Pencil.reindex_def, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
      rfl
  rw [heq]
  exact Pencil.AreStrictlyEquivalent.refl _

private theorem foldBlocks_append {K : Type*} [Semiring K] (bs₁ bs₂ : List (BlockSpec K)) :
    BlockEquiv (foldBlocks (bs₁ ++ bs₂)) (foldStep (foldBlocks bs₁) (foldBlocks bs₂)) := by
  induction bs₁ with
  | nil => exact (foldBlocks_nil_left (foldBlocks bs₂)).symm
  | cons b bs₁ ih =>
    exact (BlockEquiv.foldStep (.refl b) ih).trans (foldStep_assoc b _ _)

private theorem foldBlocks_perm {K : Type*} [Semiring K] {bs₁ bs₂ : List (BlockSpec K)}
    (hp : bs₁.Perm bs₂) : BlockEquiv (foldBlocks bs₁) (foldBlocks bs₂) := by
  induction hp with
  | nil => exact .refl _
  | @cons b _ _ _ ih => exact BlockEquiv.foldStep (.refl b) ih
  | swap b₁ b₂ l =>
    exact (foldStep_assoc b₂ b₁ (foldBlocks l)).trans
      ((BlockEquiv.foldStep (foldStep_comm b₂ b₁) (.refl _)).trans
        (foldStep_assoc b₁ b₂ (foldBlocks l)).symm)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem foldBlocks_map_congr {K : Type*} [Semiring K] (bs : List (BlockSpec K))
    (f : BlockSpec K → BlockSpec K) (hf : ∀ b ∈ bs, BlockEquiv (f b) b) :
    BlockEquiv (foldBlocks (bs.map f)) (foldBlocks bs) := by
  induction bs with
  | nil => exact .refl _
  | cons b bs ih =>
    exact BlockEquiv.foldStep (hf b List.mem_cons_self)
      (ih fun x hx ↦ hf x (List.mem_cons_of_mem b hx))

private def revSpec {K : Type*} (b : BlockSpec K) : BlockSpec K :=
  ⟨b.cols, b.rows, b.pencil.transpose⟩

private theorem foldBlocks_map_revSpec {K : Type*} [Ring K] (bs : List (BlockSpec K)) :
    BlockEquiv (foldBlocks (bs.map revSpec)) (revSpec (foldBlocks bs)) := by
  induction bs with
  | nil =>
    refine BlockEquiv.of_areStrictlyEquivalent ?_
    have heq : (foldBlocks ([] : List (BlockSpec K))).pencil =
        (revSpec (foldBlocks [])).pencil := by
      ext i j <;> exact False.elim (Nat.not_lt_zero _ i.2)
    rw [heq]
    exact Pencil.AreStrictlyEquivalent.refl _
  | cons b bs ih =>
    have heq : foldStep (revSpec b) (revSpec (foldBlocks bs)) =
        revSpec (foldBlocks (b :: bs)) := by
      dsimp only [revSpec, foldBlocks, foldStep]
      congr 1
      rw [Pencil.reindex_transpose, Pencil.directSum_transpose]
    exact (BlockEquiv.foldStep (.refl (revSpec b)) ih).trans (heq ▸ .refl _)

private theorem toPencil_blockEquiv {K : Type*} [Ring K] (F : KroneckerForm K) :
    BlockEquiv ⟨F.rows, F.cols, F.toPencil⟩ (foldBlocks (allBlocks F)) :=
  ⟨allBlocks_rows F, allBlocks_cols F, by simp [toPencil]⟩

private theorem jordanBlockList_perm_subset {K : Type*} [Ring K]
    (J : OnePoint K →₀ Multiset ℕ) {T : Finset (OnePoint K)} (hT : J.support ⊆ T) :
    (jordanBlockList J).Perm (T.toList.flatMap fun μ ↦ jordanBlockListFor K μ (J μ)) := by
  classical
  have hfilt : ∀ l : List (OnePoint K),
      l.flatMap (fun μ ↦ jordanBlockListFor K μ (J μ)) =
        (l.filter (· ∈ J.support)).flatMap fun μ ↦ jordanBlockListFor K μ (J μ) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : J a = 0
      · have ha' : a ∉ J.support := Finsupp.notMem_support_iff.mpr ha
        simp only [List.flatMap_cons, List.filter_cons, ha', decide_false, Bool.false_eq_true,
          ↓reduceIte, jordanBlockListFor, ha, Multiset.sort_zero, List.map_nil, List.nil_append]
        exact ih
      · have ha' : a ∈ J.support := Finsupp.mem_support_iff.mpr ha
        simp only [List.flatMap_cons, List.filter_cons, ha', decide_true, ↓reduceIte, ih]
  rw [hfilt T.toList]
  have hp : J.support.toList.Perm (T.toList.filter (· ∈ J.support)) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList _).filter _)).mpr fun μ ↦ ?_
    simp only [Finset.mem_toList, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨hT h, h⟩, fun h ↦ h.2⟩
  exact hp.flatMap_right _

theorem toPencil_zero {K : Type*} [Ring K] (F : KroneckerForm K)
    (hr : F.rightBlocks = 0) (hl : F.leftBlocks = 0) (hJ : F.jordanBlocks = 0)
    (hrows : 0 = F.rows) (hcols : 0 = F.cols) :
    F.toPencil.AreStrictlyEquivalent
      (Pencil.reindex (finCongr hrows) (finCongr hcols)
        ((0, 0) : Pencil (Fin 0) (Fin 0) K)) := by
  have hall : foldBlocks (allBlocks F) = foldBlocks ([] : List (BlockSpec K)) := by
    simp [allBlocks, rightBlockList, leftBlockList, jordanBlockList, hr, hl, hJ]
  have h1 : BlockEquiv ⟨F.rows, F.cols, F.toPencil⟩ ⟨0, 0, (0, 0)⟩ :=
    (toPencil_blockEquiv F).trans (hall ▸ BlockEquiv.refl _)
  exact h1.unwrap hrows hcols

private theorem toPencil_singleton {K : Type*} [Ring K] (F : KroneckerForm K) (b : BlockSpec K)
    (hall : allBlocks F = [b]) (hrows : b.rows = F.rows) (hcols : b.cols = F.cols) :
    F.toPencil.AreStrictlyEquivalent
      (b.pencil.reindex (finCongr hrows) (finCongr hcols)) := by
  have heq : foldBlocks (allBlocks F) = foldBlocks [b] := by rw [hall]
  have h1 : BlockEquiv ⟨F.rows, F.cols, F.toPencil⟩ b :=
    (toPencil_blockEquiv F).trans (heq ▸ foldBlocks_singleton b)
  exact h1.unwrap hrows hcols

theorem toPencil_singletonRight {K : Type*} [Ring K] (F : KroneckerForm K) (c : ℕ)
    (hr : F.rightBlocks = {c}) (hl : F.leftBlocks = 0) (hJ : F.jordanBlocks = 0)
    (hrows : c = F.rows) (hcols : c + 1 = F.cols) :
    F.toPencil.AreStrictlyEquivalent
      ((Pencil.rightSingularBlock c).reindex (finCongr hrows) (finCongr hcols)) :=
  toPencil_singleton F ⟨c, c + 1, Pencil.rightSingularBlock c⟩
    (by simp [allBlocks, rightBlockList, leftBlockList, jordanBlockList, hr, hl, hJ]) hrows hcols

theorem toPencil_singletonLeft {K : Type*} [Ring K] (F : KroneckerForm K) (d : ℕ)
    (hr : F.rightBlocks = 0) (hl : F.leftBlocks = {d}) (hJ : F.jordanBlocks = 0)
    (hrows : d + 1 = F.rows) (hcols : d = F.cols) :
    F.toPencil.AreStrictlyEquivalent
      ((Pencil.leftSingularBlock d).reindex (finCongr hrows) (finCongr hcols)) :=
  toPencil_singleton F ⟨d + 1, d, Pencil.leftSingularBlock d⟩
    (by simp [allBlocks, rightBlockList, leftBlockList, jordanBlockList, hr, hl, hJ]) hrows hcols

theorem toPencil_singletonJordan {K : Type*} [Ring K] (F : KroneckerForm K)
    (μ : OnePoint K) (s : ℕ) (hr : F.rightBlocks = 0) (hl : F.leftBlocks = 0)
    (hJ : F.jordanBlocks = Finsupp.single μ {s}) (hrows : s = F.rows) (hcols : s = F.cols) :
    F.toPencil.AreStrictlyEquivalent
      ((Pencil.jordanBlock μ s).reindex (finCongr hrows) (finCongr hcols)) :=
  toPencil_singleton F ⟨s, s, Pencil.jordanBlock μ s⟩
    (by simp [allBlocks, rightBlockList, leftBlockList, jordanBlockList,
      jordanBlockListFor, hr, hl, hJ]) hrows hcols

theorem toPencil_add {K : Type*} [Ring K] (F F₁ F₂ : KroneckerForm K)
    (hr : F.rightBlocks = F₁.rightBlocks + F₂.rightBlocks)
    (hl : F.leftBlocks = F₁.leftBlocks + F₂.leftBlocks)
    (hJ : F.jordanBlocks = F₁.jordanBlocks + F₂.jordanBlocks)
    (hrows : F₁.rows + F₂.rows = F.rows) (hcols : F₁.cols + F₂.cols = F.cols) :
    F.toPencil.AreStrictlyEquivalent
      ((F₁.toPencil.directSum F₂.toPencil).reindex
        (finSumFinEquiv.trans (finCongr hrows)) (finSumFinEquiv.trans (finCongr hcols))) := by
  classical
  have hr_perm : (rightBlockList K F.rightBlocks).Perm
      (rightBlockList K F₁.rightBlocks ++ rightBlockList K F₂.rightBlocks) := by
    rw [hr, rightBlockList, rightBlockList, rightBlockList, ← List.map_append]
    refine List.Perm.map _ ?_
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
      Multiset.sort_eq]
  have hl_perm : (leftBlockList K F.leftBlocks).Perm
      (leftBlockList K F₁.leftBlocks ++ leftBlockList K F₂.leftBlocks) := by
    rw [hl, leftBlockList, leftBlockList, leftBlockList, ← List.map_append]
    refine List.Perm.map _ ?_
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
      Multiset.sort_eq]
  have hJ_perm : (jordanBlockList F.jordanBlocks).Perm
      (jordanBlockList F₁.jordanBlocks ++ jordanBlockList F₂.jordanBlocks) := by
    let T := F₁.jordanBlocks.support ∪ F₂.jordanBlocks.support
    have hT : F.jordanBlocks.support ⊆ T := by rw [hJ]; exact Finsupp.support_add
    have h1 := jordanBlockList_perm_subset F.jordanBlocks hT
    have h2 := jordanBlockList_perm_subset F₁.jordanBlocks
      (Finset.subset_union_left (s₂ := F₂.jordanBlocks.support))
    have h3 := jordanBlockList_perm_subset F₂.jordanBlocks
      (Finset.subset_union_right (s₁ := F₁.jordanBlocks.support))
    have hpair : (T.toList.flatMap fun μ ↦ jordanBlockListFor K μ (F.jordanBlocks μ)).Perm
        (T.toList.flatMap fun μ ↦
          jordanBlockListFor K μ (F₁.jordanBlocks μ) ++
            jordanBlockListFor K μ (F₂.jordanBlocks μ)) := by
      refine List.Perm.flatMap_left T.toList fun μ _ ↦ ?_
      rw [hJ, Finsupp.coe_add, Pi.add_apply, jordanBlockListFor, jordanBlockListFor,
        jordanBlockListFor, ← List.map_append]
      refine List.Perm.map _ ?_
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
        Multiset.sort_eq]
    exact h1.trans (hpair.trans ((List.flatMap_append_perm T.toList _ _).symm.trans
      (h2.symm.append h3.symm)))
  have hall_perm : (allBlocks F).Perm (allBlocks F₁ ++ allBlocks F₂) := by
    unfold allBlocks
    have hp12 : ((rightBlockList K F₁.rightBlocks ++ rightBlockList K F₂.rightBlocks) ++
        (leftBlockList K F₁.leftBlocks ++ leftBlockList K F₂.leftBlocks) ++
        (jordanBlockList F₁.jordanBlocks ++ jordanBlockList F₂.jordanBlocks)).Perm
        ((rightBlockList K F₁.rightBlocks ++ leftBlockList K F₁.leftBlocks ++
          jordanBlockList F₁.jordanBlocks) ++
         (rightBlockList K F₂.rightBlocks ++ leftBlockList K F₂.leftBlocks ++
          jordanBlockList F₂.jordanBlocks)) := by
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add]
      ac_rfl
    exact ((hr_perm.append hl_perm).append hJ_perm).trans hp12
  have hbe : BlockEquiv ⟨F.rows, F.cols, F.toPencil⟩
      (foldStep ⟨F₁.rows, F₁.cols, F₁.toPencil⟩ ⟨F₂.rows, F₂.cols, F₂.toPencil⟩) :=
    (toPencil_blockEquiv F).trans
      ((foldBlocks_perm hall_perm).trans
        ((foldBlocks_append _ _).trans
          (BlockEquiv.foldStep (toPencil_blockEquiv F₁).symm (toPencil_blockEquiv F₂).symm)))
  have hu := hbe.unwrap hrows hcols
  dsimp only [foldStep] at hu
  rwa [Pencil.reindex_reindex] at hu

theorem toPencil_transpose {K : Type*} [Ring K] (F F' : KroneckerForm K)
    (hr : F'.rightBlocks = F.leftBlocks) (hl : F'.leftBlocks = F.rightBlocks)
    (hJ : F'.jordanBlocks = F.jordanBlocks) (hrows : F.cols = F'.rows)
    (hcols : F.rows = F'.cols) :
    F'.toPencil.AreStrictlyEquivalent
      (F.toPencil.transpose.reindex (finCongr hrows) (finCongr hcols)) := by
  have hr_map : (rightBlockList K F.rightBlocks).map revSpec = leftBlockList K F.rightBlocks := by
    simp [rightBlockList, leftBlockList, List.map_map, Function.comp_def, revSpec,
      Pencil.leftSingularBlock_def]
  have hl_map : (leftBlockList K F.leftBlocks).map revSpec = rightBlockList K F.leftBlocks := by
    simp [leftBlockList, rightBlockList, List.map_map, Function.comp_def, revSpec,
      Pencil.leftSingularBlock_def]
  have hrl_perm : (rightBlockList K F'.rightBlocks ++ leftBlockList K F'.leftBlocks).Perm
      ((rightBlockList K F.rightBlocks).map revSpec ++
        (leftBlockList K F.leftBlocks).map revSpec) := by
    rw [hr, hl, hr_map, hl_map]
    exact List.perm_append_comm
  have hJ_mem : ∀ b ∈ jordanBlockList F.jordanBlocks, BlockEquiv b (revSpec b) := by
    intro b hb
    rcases List.mem_flatMap.mp hb with ⟨μ, _, hμ⟩
    rcases List.mem_map.mp hμ with ⟨s, _, rfl⟩
    exact BlockEquiv.of_areStrictlyEquivalent
      (Pencil.jordanBlock_transpose_areStrictlyEquivalent μ s).symm
  have hJ_eqv : BlockEquiv (foldBlocks (jordanBlockList F'.jordanBlocks))
      (foldBlocks ((jordanBlockList F.jordanBlocks).map revSpec)) := by
    rw [hJ]
    exact (foldBlocks_map_congr _ revSpec fun b hb ↦ (hJ_mem b hb).symm).symm
  have hbe_all : BlockEquiv (foldBlocks (allBlocks F')) (revSpec (foldBlocks (allBlocks F))) := by
    have h1 := foldBlocks_append
      (rightBlockList K F'.rightBlocks ++ leftBlockList K F'.leftBlocks)
      (jordanBlockList F'.jordanBlocks)
    have h2 := BlockEquiv.foldStep (foldBlocks_perm hrl_perm) hJ_eqv
    have h3 := (foldBlocks_append
      ((rightBlockList K F.rightBlocks).map revSpec ++ (leftBlockList K F.leftBlocks).map revSpec)
      ((jordanBlockList F.jordanBlocks).map revSpec)).symm
    have hmap : (allBlocks F).map revSpec =
        ((rightBlockList K F.rightBlocks).map revSpec ++
          (leftBlockList K F.leftBlocks).map revSpec) ++
          (jordanBlockList F.jordanBlocks).map revSpec := by
      simp [allBlocks, List.map_append]
    rw [← hmap] at h3
    exact h1.trans (h2.trans (h3.trans (foldBlocks_map_revSpec (allBlocks F))))
  have hrev : BlockEquiv (revSpec (foldBlocks (allBlocks F)))
      (revSpec ⟨F.rows, F.cols, F.toPencil⟩) := by
    refine ⟨(allBlocks_cols F).symm, (allBlocks_rows F).symm, ?_⟩
    dsimp only [revSpec]
    have htr : F.toPencil.transpose =
        ((foldBlocks (allBlocks F)).pencil.transpose).reindex
          (finCongr (allBlocks_cols F)) (finCongr (allBlocks_rows F)) := by
      dsimp only [toPencil]
      rw [Pencil.reindex_transpose]
    rw [htr, Pencil.reindex_reindex]
    have h1 := Pencil.areStrictlyEquivalent_reindex_reindex
      (foldBlocks (allBlocks F)).pencil.transpose
      (Equiv.refl _) ((finCongr (allBlocks_cols F)).trans (finCongr (allBlocks_cols F).symm))
      (Equiv.refl _) ((finCongr (allBlocks_rows F)).trans (finCongr (allBlocks_rows F).symm))
    rwa [Pencil.reindex_refl] at h1
  have hbe : BlockEquiv ⟨F'.rows, F'.cols, F'.toPencil⟩
      (revSpec ⟨F.rows, F.cols, F.toPencil⟩) :=
    (toPencil_blockEquiv F').trans (hbe_all.trans hrev)
  exact hbe.unwrap hrows hcols

end PencilRealization

end KroneckerForm

/-- Predicate stating that an $m \times n$ matrix pencil $L$ has Kronecker canonical form $F$,
i.e., $L$ is strictly equivalent to the canonical block-diagonal pencil $F.\mathrm{toPencil}$. -/
def HasKroneckerForm {m n : ℕ} {K : Type*} [Ring K]
    (L : Pencil (Fin m) (Fin n) K) (F : KroneckerForm K) : Prop :=
  ∃ (hm : F.rows = m) (hn : F.cols = n),
    L.AreStrictlyEquivalent (F.toPencil.reindex (finCongr hm) (finCongr hn))

theorem hasKroneckerForm_def {m n : ℕ} {K : Type*} [Ring K]
    (L : Pencil (Fin m) (Fin n) K) (F : KroneckerForm K) :
    HasKroneckerForm L F ↔
      ∃ (hm : F.rows = m) (hn : F.cols = n),
        L.AreStrictlyEquivalent (F.toPencil.reindex (finCongr hm) (finCongr hn)) :=
  Iff.rfl

theorem HasKroneckerForm.rows_eq {m n : ℕ} {K : Type*} [Ring K]
    {L : Pencil (Fin m) (Fin n) K} {F : KroneckerForm K}
    (h : HasKroneckerForm L F) : F.rows = m :=
  h.1

theorem HasKroneckerForm.cols_eq {m n : ℕ} {K : Type*} [Ring K]
    {L : Pencil (Fin m) (Fin n) K} {F : KroneckerForm K}
    (h : HasKroneckerForm L F) : F.cols = n :=
  h.2.1

theorem HasKroneckerForm.of_areStrictlyEquivalent {m n : ℕ} {K : Type*} [Ring K]
    {L M : Pencil (Fin m) (Fin n) K} {F : KroneckerForm K}
    (hLM : L.AreStrictlyEquivalent M) (hF : HasKroneckerForm L F) :
    HasKroneckerForm M F := by
  rcases hF with ⟨hm, hn, hEq⟩
  exact ⟨hm, hn, hLM.symm.trans hEq⟩

theorem hasKroneckerForm_toPencil {K : Type*} [Ring K] (F : KroneckerForm K) :
    HasKroneckerForm F.toPencil F :=
  ⟨rfl, rfl, by simp⟩

theorem HasKroneckerForm.reindex {m n m' n' : ℕ} {K : Type*} [Ring K]
    {L : Pencil (Fin m) (Fin n) K} {F : KroneckerForm K}
    (hL : HasKroneckerForm L F) (eₘ : Fin m ≃ Fin m') (eₙ : Fin n ≃ Fin n') :
    HasKroneckerForm (L.reindex eₘ eₙ) F := by
  rcases hL with ⟨hm, hn, hEq⟩
  have hm' : F.rows = m' := hm.trans (by simpa using Fintype.card_congr eₘ)
  have hn' : F.cols = n' := hn.trans (by simpa using Fintype.card_congr eₙ)
  refine ⟨hm', hn', ?_⟩
  have h1 := hEq.reindex eₘ eₙ
  rw [Pencil.reindex_reindex] at h1
  exact h1.trans (Pencil.areStrictlyEquivalent_reindex_reindex _ _ _ _ _)

theorem HasKroneckerForm.transpose {m n : ℕ} {K : Type*} [CommRing K]
    {L : Pencil (Fin m) (Fin n) K} {F F' : KroneckerForm K}
    (hL : HasKroneckerForm L F)
    (hr : F'.rightBlocks = F.leftBlocks) (hl : F'.leftBlocks = F.rightBlocks)
    (hJ : F'.jordanBlocks = F.jordanBlocks) :
    HasKroneckerForm L.transpose F' := by
  rcases hL with ⟨hm, hn, hEq⟩
  have hr' : F'.rows = n := by
    simp only [KroneckerForm.rows_def, hr, hl, hJ]
    simpa [KroneckerForm.cols_def, add_comm, add_left_comm, add_assoc] using hn
  have hc' : F'.cols = m := by
    simp only [KroneckerForm.cols_def, hr, hl, hJ]
    simpa [KroneckerForm.rows_def, add_comm, add_left_comm, add_assoc] using hm
  refine ⟨hr', hc', ?_⟩
  have h1 := hEq.transpose
  rw [Pencil.reindex_transpose] at h1
  have hrows : F.cols = F'.rows := hn.trans hr'.symm
  have hcols : F.rows = F'.cols := hm.trans hc'.symm
  have h2 := (KroneckerForm.toPencil_transpose F F' hr hl hJ hrows hcols).symm.reindex
    (finCongr hr') (finCongr hc')
  rw [Pencil.reindex_reindex] at h2
  exact h1.trans ((Pencil.areStrictlyEquivalent_reindex_reindex _ _ _ _ _).trans h2)

theorem HasKroneckerForm.directSum {m₁ n₁ m₂ n₂ : ℕ} {K : Type*} [Ring K]
    {L₁ : Pencil (Fin m₁) (Fin n₁) K} {L₂ : Pencil (Fin m₂) (Fin n₂) K}
    {F F₁ F₂ : KroneckerForm K}
    (h₁ : HasKroneckerForm L₁ F₁) (h₂ : HasKroneckerForm L₂ F₂)
    (hr : F.rightBlocks = F₁.rightBlocks + F₂.rightBlocks)
    (hl : F.leftBlocks = F₁.leftBlocks + F₂.leftBlocks)
    (hJ : F.jordanBlocks = F₁.jordanBlocks + F₂.jordanBlocks) :
    HasKroneckerForm ((L₁.directSum L₂).reindex finSumFinEquiv finSumFinEquiv) F := by
  rcases h₁ with ⟨hm1, hn1, hEq1⟩
  rcases h₂ with ⟨hm2, hn2, hEq2⟩
  have hsum : ∀ (J₁ J₂ : OnePoint K →₀ Multiset ℕ),
      (J₁ + J₂).sum (fun _ S ↦ S.sum) =
        (J₁.sum fun _ S ↦ S.sum) + (J₂.sum fun _ S ↦ S.sum) := fun J₁ J₂ ↦ by
    classical
    exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ Multiset.sum_add _ _)
  have hrows : F₁.rows + F₂.rows = F.rows := by
    simp only [KroneckerForm.rows_def, hr, hl, hJ, Multiset.sum_add, Multiset.card_add, hsum]
    omega
  have hcols : F₁.cols + F₂.cols = F.cols := by
    simp only [KroneckerForm.cols_def, hr, hl, hJ, Multiset.sum_add, Multiset.card_add, hsum]
    omega
  have hm : F.rows = m₁ + m₂ := by omega
  have hn : F.cols = n₁ + n₂ := by omega
  refine ⟨hm, hn, ?_⟩
  have hd := (hEq1.directSum hEq2).reindex finSumFinEquiv finSumFinEquiv
  rw [Pencil.directSum_reindex, Pencil.reindex_reindex] at hd
  have htp := (KroneckerForm.toPencil_add F F₁ F₂ hr hl hJ hrows hcols).symm.reindex
    (finCongr hm) (finCongr hn)
  rw [Pencil.reindex_reindex] at htp
  exact hd.trans ((Pencil.areStrictlyEquivalent_reindex_reindex _ _ _ _ _).trans htp)

end Matrix

end
