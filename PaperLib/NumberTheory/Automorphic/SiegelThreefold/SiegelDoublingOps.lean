module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symplectic Doubling Embeddings and Double-Coset Decomposition for $\mathrm{Sp}_4$

This module establishes the algebraic group geometry underlying the Piatetski-Shapiro--Rallis
and Garrett--B\"ocherer doubling method for $\mathrm{Sp}_4 \times \mathrm{Sp}_4
\hookrightarrow \mathrm{Sp}_8$.

## Main Results

1. **Symplectic groups and doubling embeddings**: concrete block-matrix groups `DoublingSp4`
   and `DoublingSp8` with determinant $1$ via the $4 \times 4$ Pfaffian, the Garrett--B\"ocherer
   embedding `doublingDiagEmbed` and twisted Piatetski-Shapiro--Rallis embedding
   `doublingPSREmbed`, and their injectivity over any commutative ring $R$.
2. **Double-coset decomposition $P_4 \backslash \mathrm{Sp}_8 / (\mathrm{Sp}_4 \times
   \mathrm{Sp}_4)$**: complete classification over any field $K$ into exactly three orbits
   indexed by the Lagrangian corank $r = \dim(L(g) \cap V_1) = \dim(L(g) \cap V_2) \in
   \{0, 1, 2\}$ (`doubling_doubleCoset_decomposition`), and exact stabilizers showing that the
   negligible orbits $r = 1, 2$ contain the full Klingen and Siegel unipotent radicals with unit
   Levi determinant while the unique open orbit $r = 0$ has diagonal stabilizer.

## References

- I. Piatetski-Shapiro and S. Rallis, *L-Functions for the Classical Groups*, LNM 1254 (1987).
- S. B\"ocherer, *\"Uber die Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen II*,
  Math. Z. 189 (1985), 81--110.
- P. Garrett, *Pullbacks of Eisenstein series, Hecke-Jacobi theory and automorphic L-functions*,
  Proc. Symp. Pure Math. 66 (1999).
-/

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open scoped BigOperators Matrix

public section

/-! ### 1. Symplectic Groups $\mathrm{Sp}_4, \mathrm{Sp}_8$ and the Doubling Embeddings -/

section SymplecticDoublingSection

/-- Standard split symplectic form $J_\alpha = \begin{pmatrix} 0 & I \\ -I & 0 \end{pmatrix}$
on $\alpha \oplus \alpha$. -/
def doublingSympJ (α : Type*) [DecidableEq α] (R : Type*) [CommRing R] :
    Matrix (α ⊕ α) (α ⊕ α) R :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Transpose skew-symmetry $J_\alpha^T = -J_\alpha$. -/
theorem doublingSympJ_transpose (α : Type*) [DecidableEq α] (R : Type*) [CommRing R] :
    (doublingSympJ α R)ᵀ = -doublingSympJ α R := by
  simp [doublingSympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- Involution identity $J_\alpha^2 = -I$. -/
theorem doublingSympJ_mul_self (α : Type*) [Fintype α] [DecidableEq α] (R : Type*) [CommRing R] :
    doublingSympJ α R * doublingSympJ α R = -1 := by
  simp [doublingSympJ, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]

/-- Concrete symplectic group $\mathrm{Sp}_{2|\alpha|}(R) = \{g \mid g^T J_\alpha g = J_\alpha\}$
over a commutative ring $R$. -/
@[ext]
structure DoublingSp (α : Type*) [Fintype α] [DecidableEq α] (R : Type*) [CommRing R] where
  /-- Underlying $2|\alpha| \times 2|\alpha|$ matrix. -/
  val : Matrix (α ⊕ α) (α ⊕ α) R
  /-- Symplectic preservation identity $g^T J_\alpha g = J_\alpha$. -/
  symp : valᵀ * doublingSympJ α R * val = doublingSympJ α R

section SpGroupSection

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R]

/-- Symplectic matrix inverse formula $(-J_\alpha g^T J_\alpha) g = 1$. -/
theorem DoublingSp.inv_mul_val (g : DoublingSp α R) :
    (-doublingSympJ α R * g.valᵀ * doublingSympJ α R) * g.val = 1 := by
  calc
    (-doublingSympJ α R * g.valᵀ * doublingSympJ α R) * g.val
        = -doublingSympJ α R * (g.valᵀ * doublingSympJ α R * g.val) := by
          simp only [Matrix.mul_assoc, Matrix.neg_mul]
    _ = -(doublingSympJ α R * doublingSympJ α R) := by rw [g.symp, Matrix.neg_mul]
    _ = 1 := by rw [doublingSympJ_mul_self, neg_neg]

/-- Right inverse identity $g (-J_\alpha g^T J_\alpha) = 1$. -/
theorem DoublingSp.val_mul_inv (g : DoublingSp α R) :
    g.val * (-doublingSympJ α R * g.valᵀ * doublingSympJ α R) = 1 :=
  mul_eq_one_comm.mp g.inv_mul_val

/-- Dual symplectic identity $g J_\alpha g^T = J_\alpha$. -/
theorem DoublingSp.symp_right (g : DoublingSp α R) :
    g.val * doublingSympJ α R * g.valᵀ = doublingSympJ α R := by
  have h1 := congrArg (· * doublingSympJ α R) g.val_mul_inv
  rw [Matrix.one_mul] at h1
  calc
    g.val * doublingSympJ α R * g.valᵀ
        = -(g.val * doublingSympJ α R * g.valᵀ * (doublingSympJ α R * doublingSympJ α R)) := by
          rw [doublingSympJ_mul_self]; simp
    _ = g.val * (-doublingSympJ α R * g.valᵀ * doublingSympJ α R) * doublingSympJ α R := by
          simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
    _ = doublingSympJ α R := h1

/-- Transpose membership: $g \in \mathrm{Sp}_{2|\alpha|}(R) \implies
g^T \in \mathrm{Sp}_{2|\alpha|}(R)$. -/
def DoublingSp.transpose (g : DoublingSp α R) : DoublingSp α R where
  val := g.valᵀ
  symp := by rw [Matrix.transpose_transpose]; exact g.symp_right

instance : Group (DoublingSp α R) where
  one := ⟨1, by simp⟩
  mul g h := ⟨g.val * h.val, by
    rw [Matrix.transpose_mul]
    calc
      h.valᵀ * g.valᵀ * doublingSympJ α R * (g.val * h.val)
          = h.valᵀ * (g.valᵀ * doublingSympJ α R * g.val) * h.val := by
            simp only [Matrix.mul_assoc]
      _ = doublingSympJ α R := by rw [g.symp, h.symp]⟩
  inv g := ⟨-doublingSympJ α R * g.valᵀ * doublingSympJ α R, by
    have hT : (-doublingSympJ α R * g.valᵀ * doublingSympJ α R)ᵀ =
        -doublingSympJ α R * g.val * doublingSympJ α R := by
      simp only [Matrix.transpose_mul, Matrix.transpose_neg, doublingSympJ_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hT]; simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [← Matrix.mul_assoc (doublingSympJ α R) (doublingSympJ α R), doublingSympJ_mul_self]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul]
    rw [← Matrix.mul_assoc g.val (doublingSympJ α R),
      ← Matrix.mul_assoc (g.val * doublingSympJ α R) g.valᵀ, g.symp_right]
    rw [← Matrix.mul_assoc (doublingSympJ α R), doublingSympJ_mul_self]; simp⟩
  mul_assoc a b c := DoublingSp.ext (Matrix.mul_assoc a.val b.val c.val)
  one_mul a := DoublingSp.ext (Matrix.one_mul a.val)
  mul_one a := DoublingSp.ext (Matrix.mul_one a.val)
  inv_mul_cancel a := DoublingSp.ext a.inv_mul_val

/-- Matrix coercion of `1 : DoublingSp α R`. -/
@[simp] theorem DoublingSp.val_one : (1 : DoublingSp α R).val = 1 := by rfl

/-- Matrix coercion of multiplication in `DoublingSp α R`. -/
@[simp] theorem DoublingSp.val_mul (g h : DoublingSp α R) : (g * h).val = g.val * h.val := by rfl

/-- Matrix coercion of inversion in `DoublingSp α R`. -/
theorem DoublingSp.val_inv (g : DoublingSp α R) :
    g⁻¹.val = -doublingSympJ α R * g.valᵀ * doublingSympJ α R := by rfl

/-- Left matrix inverse identity `g⁻¹.val * g.val = 1`. -/
@[simp] theorem DoublingSp.inv_val_mul (g : DoublingSp α R) : g⁻¹.val * g.val = 1 := g.inv_mul_val

/-- Right matrix inverse identity `g.val * g⁻¹.val = 1`. -/
@[simp] theorem DoublingSp.val_mul_inv_val (g : DoublingSp α R) : g.val * g⁻¹.val = 1 :=
  g.val_mul_inv

/-- Top-left block $A$ of $g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
def DoublingSp.blockA (g : DoublingSp α R) : Matrix α α R := Matrix.toBlocks₁₁ g.val

/-- Top-right block $B$ of $g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
def DoublingSp.blockB (g : DoublingSp α R) : Matrix α α R := Matrix.toBlocks₁₂ g.val

/-- Bottom-left block $C$ of $g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
def DoublingSp.blockC (g : DoublingSp α R) : Matrix α α R := Matrix.toBlocks₂₁ g.val

/-- Bottom-right block $D$ of $g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
def DoublingSp.blockD (g : DoublingSp α R) : Matrix α α R := Matrix.toBlocks₂₂ g.val

/-- Block reconstruction $g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
theorem DoublingSp.val_eq_fromBlocks (g : DoublingSp α R) :
    g.val = Matrix.fromBlocks g.blockA g.blockB g.blockC g.blockD :=
  (Matrix.fromBlocks_toBlocks g.val).symm

/-- Construct a symplectic matrix from four blocks $(A, B, C, D)$. -/
def DoublingSp.ofBlocks (A B C D : Matrix α α R)
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1) :
    DoublingSp α R where
  val := Matrix.fromBlocks A B C D
  symp := by
    have hCB : Bᵀ * C - Dᵀ * A = -1 := by
      have hT := congrArg Matrix.transpose hAD
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_one] at hT
      rw [← hT]; abel
    simp only [doublingSympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    congr 1
    · simp [hAC]
    · simpa [sub_eq_add_neg, add_comm] using hAD
    · simpa [sub_eq_add_neg, add_comm] using hCB
    · simp [hBD]

/-- Classical symplectic block identities for $g \in \mathrm{Sp}_{2|\alpha|}(R)$. -/
theorem DoublingSp.block_relations (g : DoublingSp α R) :
    (g.blockAᵀ * g.blockC = g.blockCᵀ * g.blockA ∧
      g.blockBᵀ * g.blockD = g.blockDᵀ * g.blockB ∧
      g.blockAᵀ * g.blockD - g.blockCᵀ * g.blockB = 1) ∧
    (g.blockA * g.blockBᵀ = g.blockB * g.blockAᵀ ∧
      g.blockC * g.blockDᵀ = g.blockD * g.blockCᵀ ∧
      g.blockA * g.blockDᵀ - g.blockB * g.blockCᵀ = 1) := by
  have hL := g.symp; have hR := g.symp_right
  rw [g.val_eq_fromBlocks] at hL hR
  simp only [doublingSympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj] at hL hR
  obtain ⟨hL11, hL12, _, hL22⟩ := hL
  obtain ⟨hR11, hR12, _, hR22⟩ := hR
  refine ⟨⟨?_, ?_, by simpa [add_comm, sub_eq_add_neg] using hL12⟩,
    ⟨?_, ?_, by simpa [add_comm, sub_eq_add_neg] using hR12⟩⟩
  · exact sub_eq_zero.mp (by simpa [add_comm, sub_eq_add_neg] using hL11)
  · exact sub_eq_zero.mp (by simpa [add_comm, sub_eq_add_neg] using hL22)
  · exact sub_eq_zero.mp (by simpa [add_comm, sub_eq_add_neg] using hR11)
  · exact sub_eq_zero.mp (by simpa [add_comm, sub_eq_add_neg] using hR22)

/-- Block formula for $g^{-1} = \begin{pmatrix} D^T & -B^T \\ -C^T & A^T \end{pmatrix}$. -/
theorem DoublingSp.val_inv_fromBlocks (g : DoublingSp α R) :
    g⁻¹.val = Matrix.fromBlocks g.blockDᵀ (-g.blockBᵀ) (-g.blockCᵀ) g.blockAᵀ := by
  rw [g.val_inv, g.val_eq_fromBlocks]
  simp [doublingSympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg]

/-- Block decomposition of the identity `1 : DoublingSp α R`. -/
theorem DoublingSp.blocks_one :
    (1 : DoublingSp α R).blockA = 1 ∧ (1 : DoublingSp α R).blockB = 0 ∧
      (1 : DoublingSp α R).blockC = 0 ∧ (1 : DoublingSp α R).blockD = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp [DoublingSp.blockA, DoublingSp.blockB,
    DoublingSp.blockC, DoublingSp.blockD, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.one_apply]

private lemma doublingSp_blocks_mul (a b : DoublingSp α R) :
    (a * b).blockA = a.blockA * b.blockA + a.blockB * b.blockC ∧
      (a * b).blockB = a.blockA * b.blockB + a.blockB * b.blockD ∧
      (a * b).blockC = a.blockC * b.blockA + a.blockD * b.blockC ∧
      (a * b).blockD = a.blockC * b.blockB + a.blockD * b.blockD := by
  have hab : (a * b).val = Matrix.fromBlocks a.blockA a.blockB a.blockC a.blockD *
      Matrix.fromBlocks b.blockA b.blockB b.blockC b.blockD := by
    rw [DoublingSp.val_mul, a.val_eq_fromBlocks, b.val_eq_fromBlocks]
  rw [Matrix.fromBlocks_multiply] at hab
  exact ⟨by simp [DoublingSp.blockA, hab], by simp [DoublingSp.blockB, hab],
    by simp [DoublingSp.blockC, hab], by simp [DoublingSp.blockD, hab]⟩

end SpGroupSection

/-- Genus-$2$ symplectic group $\mathrm{Sp}_4(R)$. -/
abbrev DoublingSp4 (R : Type*) [CommRing R] := DoublingSp (Fin 2) R

/-- Genus-$4$ doubled symplectic group $\mathrm{Sp}_8(R)$, indexed by `Fin 2 ⊕ Fin 2`. -/
abbrev DoublingSp8 (R : Type*) [CommRing R] := DoublingSp (Fin 2 ⊕ Fin 2) R

/-- Pfaffian of a $4 \times 4$ matrix indexed by `Fin 2 ⊕ Fin 2`. -/
def pfaffian4 {R : Type*} [CommRing R] (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) : R :=
  M (Sum.inl 0) (Sum.inl 1) * M (Sum.inr 0) (Sum.inr 1) -
    M (Sum.inl 0) (Sum.inr 0) * M (Sum.inl 1) (Sum.inr 1) +
    M (Sum.inl 0) (Sum.inr 1) * M (Sum.inl 1) (Sum.inr 0)

/-- Every matrix $g \in \mathrm{Sp}_4(R)$ has determinant $1$ (via $\mathrm{Pf}(g^T J_2 g) =
-\det(g)$). -/
theorem DoublingSp4.det_eq_one {R : Type*} [CommRing R] (g : DoublingSp4 R) :
    Matrix.det g.val = 1 := by
  have hpfJ : pfaffian4 (doublingSympJ (Fin 2) R) = -1 := by
    simp [pfaffian4, doublingSympJ, Matrix.fromBlocks]
  have hpf : pfaffian4 (g.valᵀ * doublingSympJ (Fin 2) R * g.val) = -Matrix.det g.val := by
    let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv (m := 2) (n := 2)
    have hdet : Matrix.det g.val = Matrix.det (Matrix.reindex e4 e4 g.val) :=
      (Matrix.det_reindex_self e4 g.val).symm
    have hidx : (e4.symm 0 = Sum.inl 0) ∧ (e4.symm 1 = Sum.inl 1) ∧ (e4.symm 2 = Sum.inr 0) ∧
        (e4.symm 3 = Sum.inr 1) ∧ (Fin.succ (0 : Fin 3) = (1 : Fin 4)) ∧
        (Fin.succ (1 : Fin 3) = (2 : Fin 4)) ∧ (Fin.succ (2 : Fin 3) = (3 : Fin 4)) ∧
        ((0 : Fin 4).val = 0) ∧ ((1 : Fin 4).val = 1) ∧ ((2 : Fin 4).val = 2) ∧
        ((3 : Fin 4).val = 3) ∧ ((0 : Fin 4).succAbove 0 = 1) ∧ ((0 : Fin 4).succAbove 1 = 2) ∧
        ((0 : Fin 4).succAbove 2 = 3) ∧ ((1 : Fin 4).succAbove 0 = 0) ∧
        ((1 : Fin 4).succAbove 1 = 2) ∧ ((1 : Fin 4).succAbove 2 = 3) ∧
        ((2 : Fin 4).succAbove 0 = 0) ∧ ((2 : Fin 4).succAbove 1 = 1) ∧
        ((2 : Fin 4).succAbove 2 = 3) ∧ ((3 : Fin 4).succAbove 0 = 0) ∧
        ((3 : Fin 4).succAbove 1 = 1) ∧ ((3 : Fin 4).succAbove 2 = 2) := by decide
    rw [hdet, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, pfaffian4, Matrix.mul_apply, Matrix.transpose_apply,
      doublingSympJ, Matrix.reindex_apply, Matrix.submatrix_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      Matrix.neg_apply, Fin.isValue, hidx, ite_true, ite_false,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]; ring
  rw [g.symp, hpfJ] at hpf
  linear_combination hpf

private def swapBlocks {R : Type*} [CommRing R] (g : DoublingSp4 R) : DoublingSp4 R :=
  DoublingSp.ofBlocks g.blockD g.blockC g.blockB g.blockA
    g.block_relations.1.2.1.symm g.block_relations.1.1.symm
    (by
      have hT := congrArg Matrix.transpose g.block_relations.1.2.2
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_one] at hT
      exact hT)

/-- Anti-symplectic block-swap involution $\tau(g) = \tau g \tau$, sending
$\begin{pmatrix} A & B \\ C & D \end{pmatrix} \mapsto \begin{pmatrix} D & C \\ B & A
\end{pmatrix}$ as an involutive automorphism of $\mathrm{Sp}_4(R)$. -/
def doublingSwapInvolution (R : Type*) [CommRing R] : DoublingSp4 R ≃* DoublingSp4 R where
  toFun := swapBlocks
  invFun := swapBlocks
  left_inv g := by
    ext i j; rw [g.val_eq_fromBlocks]; rcases i with _ | _ <;> rcases j with _ | _ <;> rfl
  right_inv g := by
    ext i j; rw [g.val_eq_fromBlocks]; rcases i with _ | _ <;> rcases j with _ | _ <;> rfl
  map_mul' g h := by
    obtain ⟨hA, hB, hC, hD⟩ := doublingSp_blocks_mul g h
    apply DoublingSp.ext
    change Matrix.fromBlocks (g * h).blockD (g * h).blockC (g * h).blockB (g * h).blockA =
      Matrix.fromBlocks g.blockD g.blockC g.blockB g.blockA *
        Matrix.fromBlocks h.blockD h.blockC h.blockB h.blockA
    rw [hA, hB, hC, hD, Matrix.fromBlocks_multiply]
    congr 1 <;> abel

/-- Involution law $\tau(\tau(g)) = g$. -/
@[simp]
theorem doublingSwapInvolution_involutive {R : Type*} [CommRing R] (g : DoublingSp4 R) :
    doublingSwapInvolution R (doublingSwapInvolution R g) = g :=
  (doublingSwapInvolution R).left_inv g

/-- Block values of `doublingSwapInvolution`. -/
@[simp]
theorem doublingSwapInvolution_blocks {R : Type*} [CommRing R] (g : DoublingSp4 R) :
    (doublingSwapInvolution R g).blockA = g.blockD ∧
      (doublingSwapInvolution R g).blockB = g.blockC ∧
      (doublingSwapInvolution R g).blockC = g.blockB ∧
      (doublingSwapInvolution R g).blockD = g.blockA :=
  ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- **Garrett--B\"ocherer diagonal doubling embedding**
$\iota_{\mathrm{GB}} : \mathrm{Sp}_4(R) \times \mathrm{Sp}_4(R) \hookrightarrow \mathrm{Sp}_8(R)$.
-/
def doublingDiagEmbed (R : Type*) [CommRing R] :
    DoublingSp4 R × DoublingSp4 R →* DoublingSp8 R where
  toFun gh := DoublingSp.ofBlocks
    (Matrix.fromBlocks gh.1.blockA 0 0 gh.2.blockA)
    (Matrix.fromBlocks gh.1.blockB 0 0 gh.2.blockB)
    (Matrix.fromBlocks gh.1.blockC 0 0 gh.2.blockC)
    (Matrix.fromBlocks gh.1.blockD 0 0 gh.2.blockD)
    (by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      gh.1.block_relations.1.1, gh.2.block_relations.1.1])
    (by simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      gh.1.block_relations.1.2.1, gh.2.block_relations.1.2.1])
    (by
      simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, sub_eq_add_neg,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, neg_zero]
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, gh.1.block_relations.1.2.2,
        gh.2.block_relations.1.2.2, Matrix.fromBlocks_one])
  map_one' := by
    obtain ⟨hA, hB, hC, hD⟩ := DoublingSp.blocks_one (α := Fin 2) (R := R)
    apply DoublingSp.ext
    change Matrix.fromBlocks
      (Matrix.fromBlocks (1 : DoublingSp4 R).blockA 0 0 (1 : DoublingSp4 R).blockA)
      (Matrix.fromBlocks (1 : DoublingSp4 R).blockB 0 0 (1 : DoublingSp4 R).blockB)
      (Matrix.fromBlocks (1 : DoublingSp4 R).blockC 0 0 (1 : DoublingSp4 R).blockC)
      (Matrix.fromBlocks (1 : DoublingSp4 R).blockD 0 0 (1 : DoublingSp4 R).blockD) = 1
    rw [hA, hB, hC, hD, Matrix.fromBlocks_one, Matrix.fromBlocks_zero, Matrix.fromBlocks_one]
  map_mul' x y := by
    obtain ⟨h1A, h1B, h1C, h1D⟩ := doublingSp_blocks_mul x.1 y.1
    obtain ⟨h2A, h2B, h2C, h2D⟩ := doublingSp_blocks_mul x.2 y.2
    apply DoublingSp.ext
    change Matrix.fromBlocks (Matrix.fromBlocks (x.1 * y.1).blockA 0 0 (x.2 * y.2).blockA)
      (Matrix.fromBlocks (x.1 * y.1).blockB 0 0 (x.2 * y.2).blockB)
      (Matrix.fromBlocks (x.1 * y.1).blockC 0 0 (x.2 * y.2).blockC)
      (Matrix.fromBlocks (x.1 * y.1).blockD 0 0 (x.2 * y.2).blockD) = _
    rw [DoublingSp.val_mul, h1A, h1B, h1C, h1D, h2A, h2B, h2C, h2D]
    change _ = Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]

/-- Block formulas for `doublingDiagEmbed`. -/
@[simp]
theorem doublingDiagEmbed_blocks {R : Type*} [CommRing R] (g₁ g₂ : DoublingSp4 R) :
    (doublingDiagEmbed R (g₁, g₂)).blockA = Matrix.fromBlocks g₁.blockA 0 0 g₂.blockA ∧
      (doublingDiagEmbed R (g₁, g₂)).blockB = Matrix.fromBlocks g₁.blockB 0 0 g₂.blockB ∧
      (doublingDiagEmbed R (g₁, g₂)).blockC = Matrix.fromBlocks g₁.blockC 0 0 g₂.blockC ∧
      (doublingDiagEmbed R (g₁, g₂)).blockD = Matrix.fromBlocks g₁.blockD 0 0 g₂.blockD :=
  ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- Injectivity of `doublingDiagEmbed`. -/
theorem doublingDiagEmbed_injective (R : Type*) [CommRing R] :
    Function.Injective (doublingDiagEmbed R) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ heq
  have hA := congrArg DoublingSp.blockA heq; have hB := congrArg DoublingSp.blockB heq
  have hC := congrArg DoublingSp.blockC heq; have hD := congrArg DoublingSp.blockD heq
  simp only [doublingDiagEmbed_blocks, Matrix.fromBlocks_inj] at hA hB hC hD
  exact Prod.ext
    (DoublingSp.ext (by rw [g₁.val_eq_fromBlocks, h₁.val_eq_fromBlocks, hA.1, hB.1, hC.1, hD.1]))
    (DoublingSp.ext (by rw [g₂.val_eq_fromBlocks, h₂.val_eq_fromBlocks, hA.2.2.2, hB.2.2.2,
      hC.2.2.2, hD.2.2.2]))

/-- **Piatetski-Shapiro--Rallis twisted doubling embedding**
$\iota_{\mathrm{PSR}}(g_1, g_2) = \iota_{\mathrm{GB}}(g_1, \tau g_2 \tau)$. -/
def doublingPSREmbed (R : Type*) [CommRing R] :
    DoublingSp4 R × DoublingSp4 R →* DoublingSp8 R :=
  (doublingDiagEmbed R).comp
    (MonoidHom.prodMap (MonoidHom.id (DoublingSp4 R)) (doublingSwapInvolution R).toMonoidHom)

/-- Evaluation formula $\iota_{\mathrm{PSR}}(g_1, g_2) = \iota_{\mathrm{GB}}(g_1, \tau g_2 \tau)$.
-/
theorem doublingPSREmbed_apply {R : Type*} [CommRing R] (g₁ g₂ : DoublingSp4 R) :
    doublingPSREmbed R (g₁, g₂) = doublingDiagEmbed R (g₁, doublingSwapInvolution R g₂) := by
  rfl

/-- Injectivity of `doublingPSREmbed`. -/
theorem doublingPSREmbed_injective (R : Type*) [CommRing R] :
    Function.Injective (doublingPSREmbed R) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ heq
  rw [doublingPSREmbed_apply, doublingPSREmbed_apply] at heq
  have h := doublingDiagEmbed_injective R heq
  have h1 : g₁ = h₁ := congrArg Prod.fst h
  have h2 : doublingSwapInvolution R g₂ = doublingSwapInvolution R h₂ := congrArg Prod.snd h
  exact Prod.ext h1 ((doublingSwapInvolution R).injective h2)

end SymplecticDoublingSection

/-! ### 2. Double-Coset Decomposition $P_4 \backslash \mathrm{Sp}_8 / (\mathrm{Sp}_4)^2$ -/

section DoubleCosetSection

/-- Siegel parabolic subgroup $P_{|\alpha|}(R) = \{g \in \mathrm{Sp}_{2|\alpha|}(R) \mid
C_g = 0\}$. -/
def doublingSiegelParabolic (α : Type*) [Fintype α] [DecidableEq α] (R : Type*) [CommRing R] :
    Subgroup (DoublingSp α R) where
  carrier := {g | g.blockC = 0}
  one_mem' := (DoublingSp.blocks_one (α := α) (R := R)).2.2.1
  mul_mem' {a b} ha hb := by
    change (a * b).blockC = 0
    rw [(doublingSp_blocks_mul a b).2.2.1, ha, hb]; simp
  inv_mem' {a} ha := by
    change a⁻¹.blockC = 0
    have hC : a.blockC = 0 := ha
    rw [DoublingSp.blockC, a.val_inv_fromBlocks, Matrix.toBlocks_fromBlocks₂₁, neg_eq_zero,
      Matrix.transpose_eq_zero]
    exact hC

/-- Membership criterion $g \in P_{|\alpha|}(R) \iff C_g = 0$. -/
theorem mem_doublingSiegelParabolic_iff {α : Type*} [Fintype α] [DecidableEq α]
    {R : Type*} [CommRing R] (g : DoublingSp α R) :
    g ∈ doublingSiegelParabolic α R ↔ g.blockC = 0 := by rfl

/-- Siegel unipotent element $N_2(B) = \begin{pmatrix} I_2 & B \\ 0 & I_2 \end{pmatrix}$ for
$B^T = B$. -/
def doublingSiegelUnipotent {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R)
    (hB : Bᵀ = B) : DoublingSp4 R :=
  DoublingSp.ofBlocks 1 B 0 1 (by simp) (by simp [hB]) (by simp)

/-- Klingen unipotent element $U_Q(x, y, z) \in \mathrm{Sp}_4(R)$, generating the $3$-dimensional
Heisenberg radical stabilizing the rank-$1$ doubling orbit. -/
def doublingKlingenUnipotent {R : Type*} [CommRing R] (x y z : R) : DoublingSp4 R :=
  DoublingSp.ofBlocks !![1, 0; x, 1] !![0, y; y, z] 0 !![1, -x; 0, 1]
    (by simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Heisenberg multiplication law for the Klingen unipotent radical:
$U_Q(x_1, y_1, z_1) U_Q(x_2, y_2, z_2) = U_Q(x_1+x_2, y_1+y_2, z_1+z_2+x_1 y_2 - x_2 y_1)$. -/
theorem doublingKlingenUnipotent_mul {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    doublingKlingenUnipotent x₁ y₁ z₁ * doublingKlingenUnipotent x₂ y₂ z₂ =
      doublingKlingenUnipotent (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ * y₂ - x₂ * y₁) := by
  apply DoublingSp.ext
  change Matrix.fromBlocks !![1, 0; x₁, 1] !![0, y₁; y₁, z₁] 0 !![1, -x₁; 0, 1] *
      Matrix.fromBlocks !![1, 0; x₂, 1] !![0, y₂; y₂, z₂] 0 !![1, -x₂; 0, 1] =
    Matrix.fromBlocks !![1, 0; x₁ + x₂, 1] !![0, y₁ + y₂; y₁ + y₂, z₁ + z₂ + x₁ * y₂ - x₂ * y₁]
      0 !![1, -(x₁ + x₂); 0, 1]
  rw [Matrix.fromBlocks_multiply]
  congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)

/-- Symmetric $2 \times 2$ block $S_r$ for orbit $r \in \mathrm{Fin}\,3$:
$S_0 = I_2$, $S_1 = \mathrm{diag}(1, 0)$, $S_2 = 0$. -/
def doublingOrbitBlock {R : Type*} [CommRing R] (r : Fin 3) : Matrix (Fin 2) (Fin 2) R :=
  match r.val with | 0 => 1 | 1 => !![1, 0; 0, 0] | _ => 0

/-- Symmetry $S_r^T = S_r$. -/
theorem doublingOrbitBlock_transpose {R : Type*} [CommRing R] (r : Fin 3) :
    (doublingOrbitBlock (R := R) r)ᵀ = doublingOrbitBlock (R := R) r := by
  fin_cases r
  · simp [doublingOrbitBlock]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [doublingOrbitBlock]
  · simp [doublingOrbitBlock]

/-- Double-coset representatives $\delta_r = \begin{pmatrix} I_4 & 0 \\ C_r & I_4 \end{pmatrix}$
with $C_r = \begin{pmatrix} 0 & S_r \\ S_r & 0 \end{pmatrix}$ for $r \in \{0, 1, 2\}$. -/
def doublingOrbitRep (R : Type*) [CommRing R] (r : Fin 3) : DoublingSp8 R :=
  DoublingSp.ofBlocks 1 0
    (Matrix.fromBlocks 0 (doublingOrbitBlock r) (doublingOrbitBlock r) 0) 1
    (by simp [Matrix.fromBlocks_transpose, doublingOrbitBlock_transpose]) (by simp) (by simp)

section OrbitStabilizerSection

variable {R : Type*} [CommRing R]

/-- Block formulas for the double-coset representative $\delta_r$. -/
theorem doublingOrbitRep_blocks (r : Fin 3) :
    (doublingOrbitRep R r).blockA = 1 ∧ (doublingOrbitRep R r).blockB = 0 ∧
      (doublingOrbitRep R r).blockC =
        Matrix.fromBlocks 0 (doublingOrbitBlock r) (doublingOrbitBlock r) 0 ∧
      (doublingOrbitRep R r).blockD = 1 :=
  ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- Explicit values of $S_r$ for $r = 0, 1, 2$. -/
theorem doublingOrbitBlock_values :
    doublingOrbitBlock (R := R) 0 = 1 ∧
      doublingOrbitBlock (R := R) 1 = !![1, 0; 0, 0] ∧
      doublingOrbitBlock (R := R) 2 = 0 :=
  ⟨by rfl, by rfl, by rfl⟩

/-- Unified conjugate-block formula for $\delta_r \iota_{\mathrm{GB}}(g_1, g_2) \delta_r^{-1}$,
governing the exact stabilizers of all three double-coset orbits over any commutative ring $R$. -/
theorem doublingOrbitRep_conj_diagEmbed_blocks (r : Fin 3) (g₁ g₂ : DoublingSp4 R) :
    let S := doublingOrbitBlock (R := R) r
    let M := doublingOrbitRep R r * doublingDiagEmbed R (g₁, g₂) * (doublingOrbitRep R r)⁻¹
    M.blockC = Matrix.fromBlocks
        (g₁.blockC - S * g₂.blockB * S) (S * g₂.blockA - g₁.blockD * S)
        (S * g₁.blockA - g₂.blockD * S) (g₂.blockC - S * g₁.blockB * S) ∧
      M.blockD = Matrix.fromBlocks g₁.blockD (S * g₂.blockB) (S * g₁.blockB) g₂.blockD := by
  intro S M; set C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := Matrix.fromBlocks 0 S S 0
  have hCT : Cᵀ = C := by simp [C, S, Matrix.fromBlocks_transpose, doublingOrbitBlock_transpose]
  have hdi : (doublingOrbitRep R r)⁻¹.val = Matrix.fromBlocks 1 0 (-C) 1 := by
    rw [DoublingSp.val_inv_fromBlocks]
    change Matrix.fromBlocks (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)ᵀ
      (-(0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)ᵀ) (-Cᵀ) 1ᵀ = _
    simp [hCT]
  have hM : M.val = Matrix.fromBlocks 1 0 C 1 *
      Matrix.fromBlocks (Matrix.fromBlocks g₁.blockA 0 0 g₂.blockA)
        (Matrix.fromBlocks g₁.blockB 0 0 g₂.blockB) (Matrix.fromBlocks g₁.blockC 0 0 g₂.blockC)
        (Matrix.fromBlocks g₁.blockD 0 0 g₂.blockD) * Matrix.fromBlocks 1 0 (-C) 1 := by
    simp only [M, DoublingSp.val_mul, hdi]; rfl
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg] at hM
  refine ⟨?_, by simp [DoublingSp.blockD, hM, C, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]⟩
  simp only [DoublingSp.blockC, hM, Matrix.toBlocks_fromBlocks₂₁, C, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_assoc]

/-- **Exact Stabilizer of the Unique Open Orbit ($r = 0$)**:
under $\iota_{\mathrm{GB}}$ the stabilizer is $\{(g, \tau g \tau)\}$ with Levi determinant $1$;
under $\iota_{\mathrm{PSR}}$ it is literally the diagonal $\Delta(\mathrm{Sp}_4)$. -/
theorem doublingOpenOrbit_stabilizer_iff (g₁ g₂ : DoublingSp4 R) :
    (doublingOrbitRep R 0 * doublingDiagEmbed R (g₁, g₂) * (doublingOrbitRep R 0)⁻¹ ∈
        doublingSiegelParabolic (Fin 2 ⊕ Fin 2) R ↔ g₂ = doublingSwapInvolution R g₁) ∧
    (doublingOrbitRep R 0 * doublingPSREmbed R (g₁, g₂) * (doublingOrbitRep R 0)⁻¹ ∈
        doublingSiegelParabolic (Fin 2 ⊕ Fin 2) R ↔ g₁ = g₂) ∧
    Matrix.det (doublingOrbitRep R 0 * doublingDiagEmbed R (g₁, doublingSwapInvolution R g₁) *
      (doublingOrbitRep R 0)⁻¹).blockD = 1 := by
  have hGB : ∀ a b : DoublingSp4 R,
      doublingOrbitRep R 0 * doublingDiagEmbed R (a, b) * (doublingOrbitRep R 0)⁻¹ ∈
        doublingSiegelParabolic (Fin 2 ⊕ Fin 2) R ↔ b = doublingSwapInvolution R a := fun a b ↦ by
    obtain ⟨hC, _⟩ := doublingOrbitRep_conj_diagEmbed_blocks (R := R) 0 a b
    rw [mem_doublingSiegelParabolic_iff, hC, doublingOrbitBlock_values.1,
      ← Matrix.fromBlocks_zero]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.fromBlocks_inj, sub_eq_zero]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ DoublingSp.ext ?_, fun hg ↦ by subst hg; simp⟩
    rw [b.val_eq_fromBlocks]
    change Matrix.fromBlocks b.blockA b.blockB b.blockC b.blockD =
      Matrix.fromBlocks a.blockD a.blockC a.blockB a.blockA
    rw [h2, ← h1, h4, ← h3]
  have hPSR : doublingOrbitRep R 0 * doublingPSREmbed R (g₁, g₂) * (doublingOrbitRep R 0)⁻¹ ∈
      doublingSiegelParabolic (Fin 2 ⊕ Fin 2) R ↔ g₁ = g₂ := by
    rw [doublingPSREmbed_apply, hGB]
    exact ⟨fun h ↦ by simpa using (congrArg (doublingSwapInvolution R) h).symm,
      fun h ↦ by subst h; rfl⟩
  have hdet : Matrix.det (doublingOrbitRep R 0 *
      doublingDiagEmbed R (g₁, doublingSwapInvolution R g₁) *
      (doublingOrbitRep R 0)⁻¹).blockD = 1 := by
    obtain ⟨_, hD⟩ :=
      doublingOrbitRep_conj_diagEmbed_blocks (R := R) 0 g₁ (doublingSwapInvolution R g₁)
    rw [hD]
    change Matrix.det (Matrix.fromBlocks g₁.blockD (1 * g₁.blockC) (1 * g₁.blockB) g₁.blockA) = 1
    simp only [Matrix.one_mul]
    exact (doublingSwapInvolution R g₁).det_eq_one
  exact ⟨hGB g₁ g₂, hPSR, hdet⟩

/-- **Negligible Orbit Stabilizers ($r = 1, 2$)**: $r = 1$ contains the full Klingen unipotent
radical $U_Q(x, y, z) \times \{1\}$ with Levi determinant $1$, and $r = 2$ has stabilizer
$P_2 \times P_2$ containing the full Siegel unipotent radical $N_2(B) \times \{1\}$ with Levi
determinant $1$. -/
theorem doublingNegligibleOrbits_unipotent_stabilizers (x y z : R)
    (B : Matrix (Fin 2) (Fin 2) R) (hB : Bᵀ = B) (g₁ g₂ : DoublingSp4 R) :
    (doublingOrbitRep R 1 * doublingDiagEmbed R (doublingKlingenUnipotent x y z, 1) *
        (doublingOrbitRep R 1)⁻¹ ∈ doublingSiegelParabolic (Fin 2 ⊕ Fin 2) R ∧
      Matrix.det (doublingOrbitRep R 1 * doublingDiagEmbed R (doublingKlingenUnipotent x y z, 1) *
        (doublingOrbitRep R 1)⁻¹).blockD = 1) ∧
    (doublingOrbitRep R 2 * doublingDiagEmbed R (g₁, g₂) * (doublingOrbitRep R 2)⁻¹ ∈
        doublingSiegelParabolic (Fin 2 ⊕ Fin 2) R ↔
      g₁ ∈ doublingSiegelParabolic (Fin 2) R ∧ g₂ ∈ doublingSiegelParabolic (Fin 2) R) ∧
    (doublingOrbitRep R 2 * doublingDiagEmbed R (doublingSiegelUnipotent B hB, 1) *
        (doublingOrbitRep R 2)⁻¹ ∈ doublingSiegelParabolic (Fin 2 ⊕ Fin 2) R ∧
      Matrix.det (doublingOrbitRep R 2 * doublingDiagEmbed R (doublingSiegelUnipotent B hB, 1) *
        (doublingOrbitRep R 2)⁻¹).blockD = 1) := by
  obtain ⟨h1A, h1B, h1C, h1D⟩ := DoublingSp.blocks_one (α := Fin 2) (R := R)
  obtain ⟨hC1, hD1⟩ :=
    doublingOrbitRep_conj_diagEmbed_blocks (R := R) 1 (doublingKlingenUnipotent x y z) 1
  have hr1_mem : doublingOrbitRep R 1 *
      doublingDiagEmbed R (doublingKlingenUnipotent x y z, 1) *
      (doublingOrbitRep R 1)⁻¹ ∈ doublingSiegelParabolic (Fin 2 ⊕ Fin 2) R := by
    rw [mem_doublingSiegelParabolic_iff, hC1, h1A, h1B, h1C, h1D]
    change Matrix.fromBlocks (0 - !![1, 0; 0, 0] * 0 * !![1, 0; 0, 0])
      (!![1, 0; 0, 0] * 1 - !![1, -x; 0, 1] * !![1, 0; 0, 0])
      (!![1, 0; 0, 0] * !![1, 0; x, 1] - 1 * !![1, 0; 0, 0])
      (0 - !![1, 0; 0, 0] * !![0, y; y, z] * !![1, 0; 0, 0]) = 0
    rw [← Matrix.fromBlocks_zero]
    congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hr1_det : Matrix.det (doublingOrbitRep R 1 *
      doublingDiagEmbed R (doublingKlingenUnipotent x y z, 1) *
      (doublingOrbitRep R 1)⁻¹).blockD = 1 := by
    rw [hD1, h1B, h1D]
    change Matrix.det (Matrix.fromBlocks !![1, -x; 0, 1] (!![1, 0; 0, 0] * 0)
      (!![1, 0; 0, 0] * !![0, y; y, z]) 1) = 1
    rw [Matrix.mul_zero, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_fin_two]; simp
  have hr2_iff : ∀ a b : DoublingSp4 R,
      doublingOrbitRep R 2 * doublingDiagEmbed R (a, b) * (doublingOrbitRep R 2)⁻¹ ∈
        doublingSiegelParabolic (Fin 2 ⊕ Fin 2) R ↔
      a ∈ doublingSiegelParabolic (Fin 2) R ∧ b ∈ doublingSiegelParabolic (Fin 2) R := fun a b ↦ by
    obtain ⟨hC2, _⟩ := doublingOrbitRep_conj_diagEmbed_blocks (R := R) 2 a b
    rw [mem_doublingSiegelParabolic_iff, hC2, doublingOrbitBlock_values.2.2,
      mem_doublingSiegelParabolic_iff, mem_doublingSiegelParabolic_iff, ← Matrix.fromBlocks_zero]
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, Matrix.fromBlocks_inj, true_and]
  obtain ⟨_, hD2⟩ :=
    doublingOrbitRep_conj_diagEmbed_blocks (R := R) 2 (doublingSiegelUnipotent B hB) 1
  exact ⟨⟨hr1_mem, hr1_det⟩, hr2_iff g₁ g₂,
    ⟨(hr2_iff _ _).mpr ⟨by rw [mem_doublingSiegelParabolic_iff]; rfl,
      (mem_doublingSiegelParabolic_iff 1).mpr h1C⟩, by
      rw [hD2, h1D]
      change Matrix.det (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R)
        (0 * (1 : DoublingSp4 R).blockB) (0 * B) 1) = 1
      simp [Matrix.fromBlocks_one]⟩⟩

end OrbitStabilizerSection

/-! #### Complete $3$-Orbit Double-Coset Classification over a Field -/

section FieldDoubleCosetSection

/-- Ambient $4$-dimensional symplectic vector space $K^4$. -/
abbrev DoublingVec4 (K : Type*) := (Fin 2 ⊕ Fin 2) → K

/-- Ambient $8$-dimensional doubled symplectic vector space $K^8$. -/
abbrev DoublingVec8 (K : Type*) := ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) → K

/-- Standard symplectic bilinear form $\omega : K^{2|\beta|} \times K^{2|\beta|} \to K$. -/
def doublingSympBilin (β : Type*) [Fintype β] (K : Type*) [Field K] :
    ((β ⊕ β) → K) →ₗ[K] ((β ⊕ β) → K) →ₗ[K] K where
  toFun u :=
    { toFun := fun v ↦ ∑ i : β, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i))
      map_add' := fun v₁ v₂ ↦ by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' c u := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Embed $(v_1, v_2) \in V_1 \times V_2$ into $K^8$. -/
def doublingPairVec {K : Type*} (v₁ v₂ : DoublingVec4 K) : DoublingVec8 K
  | Sum.inl (Sum.inl i) => v₁ (Sum.inl i) | Sum.inl (Sum.inr i) => v₂ (Sum.inl i)
  | Sum.inr (Sum.inl i) => v₁ (Sum.inr i) | Sum.inr (Sum.inr i) => v₂ (Sum.inr i)

/-- Projection $\pi_1 : K^8 \to V_1$. -/
def doublingProj1 {K : Type*} [Field K] : DoublingVec8 K →ₗ[K] DoublingVec4 K where
  toFun w := fun x ↦ match x with
    | Sum.inl i => w (Sum.inl (Sum.inl i)) | Sum.inr i => w (Sum.inr (Sum.inl i))
  map_add' _ _ := by ext x; rcases x with _ | _ <;> rfl
  map_smul' _ _ := by ext x; rcases x with _ | _ <;> rfl

/-- Projection $\pi_2 : K^8 \to V_2$. -/
def doublingProj2 {K : Type*} [Field K] : DoublingVec8 K →ₗ[K] DoublingVec4 K where
  toFun w := fun x ↦ match x with
    | Sum.inl i => w (Sum.inl (Sum.inr i)) | Sum.inr i => w (Sum.inr (Sum.inr i))
  map_add' _ _ := by ext x; rcases x with _ | _ <;> rfl
  map_smul' _ _ := by ext x; rcases x with _ | _ <;> rfl

/-- First symplectic factor $V_1 = \ker(\pi_2) \le K^8$. -/
def doublingV1 (K : Type*) [Field K] : Submodule K (DoublingVec8 K) :=
  LinearMap.ker (doublingProj2 (K := K))

/-- Second symplectic factor $V_2 = \ker(\pi_1) \le K^8$. -/
def doublingV2 (K : Type*) [Field K] : Submodule K (DoublingVec8 K) :=
  LinearMap.ker (doublingProj1 (K := K))

/-- Standard Lagrangian $L_0 = \{0\} \times K^4 \le K^8$. -/
def doublingStdLagrangian (K : Type*) [Field K] : Submodule K (DoublingVec8 K) where
  carrier := {w | ∀ i, w (Sum.inl i) = 0}
  add_mem' ha hb i := by simp [ha i, hb i]
  zero_mem' _ := rfl
  smul_mem' _ _ ha i := by simp [ha i]

variable {K : Type*} [Field K]

private lemma symp_apply {β : Type*} [Fintype β] (u v : (β ⊕ β) → K) :
    doublingSympBilin β K u v =
      ∑ i : β, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i)) := rfl

private lemma finrank_vec4 : Module.finrank K (DoublingVec4 K) = 4 := by
  rw [Module.finrank_pi_fintype]; simp

private lemma finrank_vec2 : Module.finrank K (Fin 2 → K) = 2 := by
  rw [Module.finrank_pi_fintype]; simp

private lemma symp_skew {β : Type*} [Fintype β] (u v : (β ⊕ β) → K) :
    doublingSympBilin β K u v = -doublingSympBilin β K v u := by
  rw [symp_apply, symp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma symp_self {β : Type*} [Fintype β] (u : (β ⊕ β) → K) :
    doublingSympBilin β K u u = 0 := by rw [symp_apply]; simp [mul_comm]

private lemma symp_vecMul {β : Type*} [Fintype β] [DecidableEq β]
    (g : DoublingSp β K) (u v : (β ⊕ β) → K) :
    doublingSympBilin β K (Matrix.vecMul u g.val) (Matrix.vecMul v g.val) =
      doublingSympBilin β K u v := by
  have hdot : ∀ a b : (β ⊕ β) → K,
      doublingSympBilin β K a b = dotProduct a (Matrix.mulVec (doublingSympJ β K) b) := fun a b ↦ by
    rw [symp_apply, dotProduct, Fintype.sum_sum_type, Finset.sum_sub_distrib]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, doublingSympJ,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
      ite_mul, zero_mul, one_mul, neg_mul, Finset.sum_const_zero, zero_add, add_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  rw [hdot, hdot, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, g.symp_right]

private lemma exists_symp_dual {v : DoublingVec4 K} (hv : v ≠ 0) :
    ∃ w : DoublingVec4 K, doublingSympBilin (Fin 2) K w v = 1 := by
  have hne : ∃ idx, v idx ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨idx, hj⟩ := hne
  rcases idx with j | j
  · refine ⟨Pi.single (Sum.inr j) (-(v (Sum.inl j))⁻¹), ?_⟩
    rw [symp_apply]; simp [Pi.single_apply, hj]
  · refine ⟨Pi.single (Sum.inl j) (v (Sum.inr j))⁻¹, ?_⟩
    rw [symp_apply]; simp [Pi.single_apply, hj]

private lemma proj1_pair (v₁ v₂ : DoublingVec4 K) : doublingProj1 (doublingPairVec v₁ v₂) = v₁ := by
  ext x; rcases x with _ | _ <;> rfl

private lemma proj2_pair (v₁ v₂ : DoublingVec4 K) : doublingProj2 (doublingPairVec v₁ v₂) = v₂ := by
  ext x; rcases x with _ | _ <;> rfl

private lemma pair_proj (w : DoublingVec8 K) :
    doublingPairVec (doublingProj1 w) (doublingProj2 w) = w := by
  ext x; rcases x with (_ | _) | (_ | _) <;> rfl

private lemma symp_split (u v : DoublingVec8 K) :
    doublingSympBilin (Fin 2 ⊕ Fin 2) K u v =
      doublingSympBilin (Fin 2) K (doublingProj1 u) (doublingProj1 v) +
        doublingSympBilin (Fin 2) K (doublingProj2 u) (doublingProj2 v) := by
  rw [symp_apply, symp_apply, symp_apply]
  simp only [doublingProj1, doublingProj2, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type]

private lemma pair_vecMul_diagEmbed (v₁ v₂ : DoublingVec4 K) (h₁ h₂ : DoublingSp4 K) :
    Matrix.vecMul (doublingPairVec v₁ v₂) (doublingDiagEmbed K (h₁, h₂)).val =
      doublingPairVec (Matrix.vecMul v₁ h₁.val) (Matrix.vecMul v₂ h₂.val) := by
  ext x
  rw [h₁.val_eq_fromBlocks, h₂.val_eq_fromBlocks]
  rcases x with (i | i) | (i | i) <;>
    simp [Matrix.vecMul, dotProduct, doublingPairVec, doublingDiagEmbed, DoublingSp.ofBlocks,
      Matrix.fromBlocks, Fintype.sum_sum_type]

/-- Row-action linear equivalence $w \mapsto w \cdot g$ on $K^8$. -/
def doublingRowAct (g : DoublingSp8 K) : DoublingVec8 K ≃ₗ[K] DoublingVec8 K where
  toFun w := Matrix.vecMul w g.val
  invFun w := Matrix.vecMul w g⁻¹.val
  map_add' _ _ := Matrix.add_vecMul _ _ _
  map_smul' _ _ := Matrix.smul_vecMul _ _ _
  left_inv w := by
    change Matrix.vecMul (Matrix.vecMul w g.val) g⁻¹.val = w
    rw [Matrix.vecMul_vecMul, g.val_mul_inv_val, Matrix.vecMul_one]
  right_inv w := by
    change Matrix.vecMul (Matrix.vecMul w g⁻¹.val) g.val = w
    rw [Matrix.vecMul_vecMul, g.inv_val_mul, Matrix.vecMul_one]

/-- Evaluation formula for `doublingRowAct`. -/
@[simp]
theorem doublingRowAct_apply (g : DoublingSp8 K) (w : DoublingVec8 K) :
    doublingRowAct g w = Matrix.vecMul w g.val := by rfl

/-- Lagrangian subspace $L(g) = L_0 \cdot g \le K^8$ spanned by the bottom four rows of $g$. -/
def doublingLagrangian (g : DoublingSp8 K) : Submodule K (DoublingVec8 K) :=
  (doublingStdLagrangian K).map (doublingRowAct g).toLinearMap

private lemma finrank_stdLag : Module.finrank K (doublingStdLagrangian K) = 4 := by
  let e : ((Fin 2 ⊕ Fin 2) → K) ≃ₗ[K] doublingStdLagrangian K :=
    { toFun := fun f ↦ ⟨fun | Sum.inl _ => 0 | Sum.inr j => f j, fun _ ↦ rfl⟩
      invFun := fun w j ↦ w.1 (Sum.inr j)
      map_add' := fun _ _ ↦ Subtype.ext (by ext x; rcases x with _ | _ <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext x; rcases x with _ | _ <;> simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ Subtype.ext <| by
        ext x; rcases x with i | _
        · exact (w.2 i).symm
        · rfl }
  rw [← e.finrank_eq, finrank_vec4]

/-- Every $L(g)$ has dimension $4$. -/
theorem finrank_doublingLagrangian (g : DoublingSp8 K) :
    Module.finrank K (doublingLagrangian g) = 4 := by
  rw [doublingLagrangian, (doublingRowAct g).finrank_map_eq, finrank_stdLag]

private lemma lag_isotropic (g : DoublingSp8 K) {u v : DoublingVec8 K}
    (hu : u ∈ doublingLagrangian g) (hv : v ∈ doublingLagrangian g) :
    doublingSympBilin (Fin 2 ⊕ Fin 2) K u v = 0 := by
  rcases hu with ⟨u₀, hu₀, rfl⟩; rcases hv with ⟨v₀, hv₀, rfl⟩
  have hu' : ∀ i, u₀ (Sum.inl i) = 0 := hu₀
  have hv' : ∀ i, v₀ (Sum.inl i) = 0 := hv₀
  simp only [LinearEquiv.coe_toLinearMap, doublingRowAct_apply]
  rw [symp_vecMul, symp_apply]; simp [hu', hv']

private lemma mem_lag_iff_orth (g : DoublingSp8 K) (u : DoublingVec8 K) :
    u ∈ doublingLagrangian g ↔
      ∀ v ∈ doublingLagrangian g, doublingSympBilin (Fin 2 ⊕ Fin 2) K u v = 0 := by
  refine ⟨fun hu _ hv ↦ lag_isotropic g hu hv, fun horth ↦ ⟨Matrix.vecMul u g⁻¹.val, fun i ↦ ?_,
    by simp only [LinearEquiv.coe_toLinearMap, doublingRowAct_apply]
       rw [Matrix.vecMul_vecMul, g.inv_val_mul, Matrix.vecMul_one]⟩⟩
  set v₀ : DoublingVec8 K := Pi.single (Sum.inr i) 1
  have hv : Matrix.vecMul v₀ g.val ∈ doublingLagrangian g := ⟨v₀, fun j ↦ by simp [v₀], rfl⟩
  have h1 : doublingSympBilin (Fin 2 ⊕ Fin 2) K (Matrix.vecMul u g⁻¹.val) v₀ = 0 := by
    rw [← symp_vecMul g, Matrix.vecMul_vecMul, g.inv_val_mul, Matrix.vecMul_one]
    exact horth _ hv
  rw [symp_apply] at h1; simpa [v₀, Pi.single_apply] using h1

/-- Left $P_4(K)$-coset characterization: $g \in P_4(K) g' \iff L(g) = L(g')$. -/
theorem doublingLagrangian_eq_iff_left_parabolic (g g' : DoublingSp8 K) :
    g * g'⁻¹ ∈ doublingSiegelParabolic (Fin 2 ⊕ Fin 2) K ↔
      doublingLagrangian g = doublingLagrangian g' := by
  have hrow : ∀ h : DoublingSp8 K, h ∈ doublingSiegelParabolic (Fin 2 ⊕ Fin 2) K ↔
      doublingLagrangian h = doublingStdLagrangian K := fun h ↦ by
    refine ⟨fun hp ↦ Submodule.eq_of_le_of_finrank_eq (fun _ ⟨w, hw, hx⟩ i ↦ by
      rw [← hx]; simp only [LinearEquiv.coe_toLinearMap, doublingRowAct_apply]
      have hC : h.blockC = 0 := hp
      have hw' : ∀ j, w (Sum.inl j) = 0 := hw
      rw [h.val_eq_fromBlocks]
      simp [Matrix.vecMul, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type, hw', hC])
      (by rw [finrank_doublingLagrangian, finrank_stdLag]), fun hL ↦ ?_⟩
    rw [mem_doublingSiegelParabolic_iff]; ext i j
    have hmem : Matrix.vecMul (Pi.single (Sum.inr i) (1 : K)) h.val ∈ doublingStdLagrangian K :=
      hL ▸ ⟨Pi.single (Sum.inr i) 1, fun _ ↦ by simp, rfl⟩
    simpa [DoublingSp.blockC, Matrix.toBlocks₂₁, Matrix.vecMul, dotProduct, Pi.single_apply]
      using hmem j
  rw [hrow (g * g'⁻¹)]
  have hmap : doublingLagrangian (g * g'⁻¹) =
      (doublingLagrangian g).map (doublingRowAct g'⁻¹).toLinearMap := by
    ext x; simp only [doublingLagrangian, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      doublingRowAct_apply, DoublingSp.val_mul]
    exact ⟨fun ⟨w, hw, hx⟩ ↦ ⟨Matrix.vecMul w g.val, ⟨w, hw, rfl⟩,
        by rw [Matrix.vecMul_vecMul]; exact hx⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, hx⟩ ↦ ⟨w, hw, by rw [← Matrix.vecMul_vecMul]; exact hx⟩⟩
  rw [hmap]
  constructor
  · intro heq
    have h1 := congrArg (fun S ↦ S.map (doublingRowAct g').toLinearMap) heq
    ext x; simpa only [doublingLagrangian, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      doublingRowAct_apply, exists_exists_and_eq_and, Matrix.vecMul_vecMul, Matrix.mul_assoc,
      g'.inv_val_mul, Matrix.mul_one] using SetLike.ext_iff.mp h1 x
  · intro heq; rw [heq]; ext x
    simp only [doublingLagrangian, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      doublingRowAct_apply, exists_exists_and_eq_and, Matrix.vecMul_vecMul, g'.val_mul_inv_val,
      Matrix.vecMul_one, exists_eq_right]

/-- Orbit corank invariant $r(g) = \dim_K(L(g) \cap V_1) \in \{0, 1, 2\}$. -/
noncomputable def doublingOrbitCorank (g : DoublingSp8 K) : ℕ :=
  Module.finrank K ↥(doublingLagrangian g ⊓ doublingV1 K)

/-- Double-coset invariance of $r(g)$ under $P_4(K) \times (\mathrm{Sp}_4(K) \times
\mathrm{Sp}_4(K))$. -/
theorem doublingOrbitCorank_doubleCoset_inv (g : DoublingSp8 K)
    {p : DoublingSp8 K} (hp : p ∈ doublingSiegelParabolic (Fin 2 ⊕ Fin 2) K)
    (h₁ h₂ : DoublingSp4 K) :
    doublingOrbitCorank (p * g * doublingDiagEmbed K (h₁, h₂)) = doublingOrbitCorank g := by
  have hLpg : doublingLagrangian (p * g) = doublingLagrangian g := by
    rw [← doublingLagrangian_eq_iff_left_parabolic]; simpa [mul_assoc] using hp
  have hmap : doublingLagrangian (p * g * doublingDiagEmbed K (h₁, h₂)) =
      (doublingLagrangian g).map (doublingRowAct (doublingDiagEmbed K (h₁, h₂))).toLinearMap := by
    rw [← hLpg]; ext x; simp only [doublingLagrangian, Submodule.mem_map,
      LinearEquiv.coe_toLinearMap, doublingRowAct_apply, DoublingSp.val_mul,
      exists_exists_and_eq_and, Matrix.vecMul_vecMul]
  have hV1 : (doublingV1 K).map (doublingRowAct (doublingDiagEmbed K (h₁, h₂))).toLinearMap =
      doublingV1 K := by
    ext x; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, doublingRowAct_apply]
    refine ⟨fun ⟨w, hw, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [← hx, ← pair_proj w, show doublingProj2 w = 0 from hw, pair_vecMul_diagEmbed,
        Matrix.zero_vecMul]; exact proj2_pair _ 0
    · refine ⟨doublingPairVec (Matrix.vecMul (doublingProj1 x) h₁⁻¹.val) 0, proj2_pair _ 0, ?_⟩
      rw [pair_vecMul_diagEmbed, Matrix.zero_vecMul, Matrix.vecMul_vecMul, h₁.inv_val_mul,
        Matrix.vecMul_one, ← show doublingProj2 x = 0 from hx, pair_proj]
  rw [doublingOrbitCorank, doublingOrbitCorank, hmap]
  conv_lhs => rw [← hV1]
  rw [← Submodule.map_inf _ (doublingRowAct (doublingDiagEmbed K (h₁, h₂))).injective,
    (doublingRowAct (doublingDiagEmbed K (h₁, h₂))).finrank_map_eq]

private lemma finrank_sympOrth4 (U : Submodule K (DoublingVec4 K))
    (W : Submodule K (DoublingVec4 K))
    (hW : ∀ v, v ∈ W ↔ ∀ u ∈ U, doublingSympBilin (Fin 2) K v u = 0) :
    Module.finrank K U + Module.finrank K W = 4 := by
  let Φ : DoublingVec4 K →ₗ[K] (U →ₗ[K] K) :=
    { toFun := fun v ↦ (doublingSympBilin (Fin 2) K v).comp U.subtype
      map_add' := fun a b ↦ by
        ext u; simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add,
          LinearMap.add_apply]
      map_smul' := fun c a ↦ by
        ext u; simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_smul,
          LinearMap.smul_apply, RingHom.id_apply] }
  have hsurj : Function.Surjective Φ := by
    have hinj : Function.Injective (doublingSympBilin (Fin 2) K) := by
      rw [injective_iff_map_eq_zero]; intro v hv; by_contra hne
      obtain ⟨w, hw⟩ := exists_symp_dual hne
      have h0 : doublingSympBilin (Fin 2) K v w = 0 := congrArg (fun f ↦ f w) hv
      rw [symp_skew] at h0; exact one_ne_zero (by linear_combination -hw - h0)
    have hψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj
    intro f
    obtain ⟨F, hF⟩ := U.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype U)
    obtain ⟨v, hv⟩ := hψ (f.comp F)
    refine ⟨v, ?_⟩; ext u
    have hFu : F u.1 = u := congrArg (fun g ↦ g u) hF
    change doublingSympBilin (Fin 2) K v u.1 = f u
    exact (congrArg (fun g ↦ g u.1) hv).trans (congrArg f hFu)
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, finrank_vec4] at hrk
  have hker : LinearMap.ker Φ = W := by
    ext v; rw [hW]; simp [Φ, LinearMap.ext_iff]
  rwa [hker] at hrk

/-- **Symplectic Corank Symmetry and Bound**: for every $g \in \mathrm{Sp}_8(K)$,
$\dim_K(L(g) \cap V_1) = \dim_K(L(g) \cap V_2) \le 2$. -/
theorem doublingOrbitCorank_symm_and_le_two (g : DoublingSp8 K) :
    Module.finrank K ↥(doublingLagrangian g ⊓ doublingV1 K) =
        Module.finrank K ↥(doublingLagrangian g ⊓ doublingV2 K) ∧
      doublingOrbitCorank g ≤ 2 := by
  let L := doublingLagrangian g
  let p1 : L →ₗ[K] DoublingVec4 K := doublingProj1.comp L.subtype
  have hker : Module.finrank K (LinearMap.ker p1) = Module.finrank K ↥(L ⊓ doublingV2 K) :=
    ({ toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
      LinearMap.ker p1 ≃ₗ[K] ↥(L ⊓ doublingV2 K)).finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker p1
  rw [hker, finrank_doublingLagrangian] at hrk
  let U1 : Submodule K (DoublingVec4 K) := (L ⊓ doublingV1 K).map doublingProj1
  have hU1_range : U1 = LinearMap.range (doublingProj1.comp (L ⊓ doublingV1 K).subtype) := by
    ext x; simp [U1, Submodule.mem_map, LinearMap.mem_range]
  have hU1_fin : Module.finrank K U1 = Module.finrank K ↥(L ⊓ doublingV1 K) := by
    rw [hU1_range]
    exact (LinearEquiv.ofInjective (doublingProj1.comp (L ⊓ doublingV1 K).subtype) fun a b hab ↦
      Subtype.ext (by
        change doublingProj1 a.1 = doublingProj1 b.1 at hab
        rw [← pair_proj a.1, ← pair_proj b.1, hab, show doublingProj2 a.1 = 0 from a.2.2,
          show doublingProj2 b.1 = 0 from b.2.2])).finrank_eq.symm
  have horth_iff : ∀ v : DoublingVec4 K,
      v ∈ U1 ↔ ∀ u ∈ LinearMap.range p1, doublingSympBilin (Fin 2) K v u = 0 := fun v ↦ by
    simp only [U1, Submodule.mem_map, Submodule.mem_inf]
    refine ⟨fun ⟨w, ⟨hwL, hwV1⟩, hvw⟩ u ⟨⟨z, hzL⟩, hzu⟩ ↦ ?_,
      fun hv ↦ ⟨doublingPairVec v 0, ⟨(mem_lag_iff_orth g _).mpr fun w hw ↦ ?_,
        proj2_pair v 0⟩, proj1_pair v 0⟩⟩
    · change doublingProj1 z = u at hzu
      have h0 := lag_isotropic g hwL hzL
      rw [symp_split, hvw, hzu, show doublingProj2 w = 0 from hwV1, map_zero,
        LinearMap.zero_apply, add_zero] at h0
      exact h0
    · rw [symp_split, proj1_pair, proj2_pair, map_zero, LinearMap.zero_apply, add_zero]
      exact hv _ ⟨⟨w, hw⟩, rfl⟩
  have hsum := finrank_sympOrth4 (LinearMap.range p1) U1 horth_iff
  have hle : Module.finrank K U1 ≤ Module.finrank K (LinearMap.range p1) :=
    Submodule.finrank_mono fun _ ⟨w, ⟨hwL, _⟩, h⟩ ↦ ⟨⟨w, hwL⟩, h⟩
  have hsymm : Module.finrank K ↥(L ⊓ doublingV1 K) = Module.finrank K ↥(L ⊓ doublingV2 K) := by
    rw [← hU1_fin]; omega
  exact ⟨hsymm, by rw [doublingOrbitCorank, ← hU1_fin]; omega⟩

/-- Explicit corank evaluation $r(\delta_0) = 0$, $r(\delta_1) = 1$, $r(\delta_2) = 2$. -/
theorem doublingOrbitCorank_rep (r : Fin 3) :
    doublingOrbitCorank (doublingOrbitRep K r) = r.val := by
  let emb : (Fin 2 → K) →ₗ[K] DoublingVec8 K :=
    { toFun := fun y ↦ doublingPairVec (fun | Sum.inl _ => 0 | Sum.inr j => y j) 0
      map_add' := fun _ _ ↦ by ext x; rcases x with (_ | _) | (_ | _) <;> simp [doublingPairVec]
      map_smul' := fun _ _ ↦ by ext x; rcases x with (_ | _) | (_ | _) <;> simp [doublingPairVec] }
  have hemb_inj : Function.Injective emb := fun a b h ↦ by
    ext j; simpa [emb, doublingPairVec] using congrFun h (Sum.inr (Sum.inl j))
  have hS := doublingOrbitBlock_transpose (R := K) r
  have hSe : ∀ a b, doublingOrbitBlock (R := K) r a b = doublingOrbitBlock (R := K) r b a :=
    fun a b ↦ congrFun (congrFun hS b) a
  have hEq : doublingLagrangian (doublingOrbitRep K r) ⊓ doublingV1 K =
      (LinearMap.ker (Matrix.mulVecLin (doublingOrbitBlock (R := K) r))).map emb := by
    ext w; simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨⟨w₀, hw₀, rfl⟩, hwV1⟩
      have hw₀' : ∀ i, w₀ (Sum.inl i) = 0 := hw₀
      set y₁ : Fin 2 → K := fun j ↦ w₀ (Sum.inr (Sum.inl j))
      set y₂ : Fin 2 → K := fun j ↦ w₀ (Sum.inr (Sum.inr j))
      have hvec : Matrix.vecMul w₀ (doublingOrbitRep K r).val = doublingPairVec
          (fun | Sum.inl j => (doublingOrbitBlock (R := K) r *ᵥ y₂) j | Sum.inr j => y₁ j)
          (fun | Sum.inl j => (doublingOrbitBlock (R := K) r *ᵥ y₁) j | Sum.inr j => y₂ j) := by
        ext x; rcases x with (i | i) | (i | i) <;>
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, doublingOrbitRep,
            DoublingSp.ofBlocks, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            Matrix.one_apply, doublingPairVec, Fintype.sum_sum_type, hw₀', y₁, y₂,
            mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] <;>
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, hSe]
      have hp2 : doublingProj2 (Matrix.vecMul w₀ (doublingOrbitRep K r).val) = 0 := hwV1
      rw [hvec, proj2_pair] at hp2
      have hy₂ : y₂ = 0 := funext fun j ↦ congrFun hp2 (Sum.inr j)
      have hSy₁ : doublingOrbitBlock (R := K) r *ᵥ y₁ = 0 := funext fun j ↦ congrFun hp2 (Sum.inl j)
      refine ⟨y₁, hSy₁, ?_⟩
      change emb y₁ = Matrix.vecMul w₀ (doublingOrbitRep K r).val
      rw [hvec, hy₂, hSy₁]; ext x; rcases x with (_ | _) | (_ | _) <;> simp [emb, doublingPairVec]
    · rintro ⟨y, hSy, rfl⟩
      refine ⟨⟨emb y, fun idx ↦ by rcases idx with _ | _ <;> rfl, ?_⟩,
        proj2_pair (fun | Sum.inl _ => 0 | Sum.inr j => y j) 0⟩
      change Matrix.vecMul (emb y) (doublingOrbitRep K r).val = emb y
      have hi_all : ∀ i : Fin 2,
          y 0 * doublingOrbitBlock (R := K) r 0 i + y 1 * doublingOrbitBlock (R := K) r 1 i = 0 :=
        fun i ↦ by
          have hi := congrFun hSy i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at hi
          rw [mul_comm (y 0), mul_comm (y 1), hSe 0 i, hSe 1 i]; exact hi
      ext x; rcases x with (i | i) | (i | i) <;>
        simp [emb, Matrix.vecMul, dotProduct, doublingOrbitRep, DoublingSp.ofBlocks,
          Matrix.fromBlocks, doublingPairVec, Fintype.sum_sum_type, Matrix.one_apply, hi_all]
  have hfin_map : Module.finrank K
      ((LinearMap.ker (Matrix.mulVecLin (doublingOrbitBlock (R := K) r))).map emb) =
      Module.finrank K (LinearMap.ker (Matrix.mulVecLin (doublingOrbitBlock (R := K) r))) := by
    let kerS := LinearMap.ker (Matrix.mulVecLin (doublingOrbitBlock (R := K) r))
    have hr : kerS.map emb = LinearMap.range (emb.comp kerS.subtype) := by
      ext x; simp [Submodule.mem_map, LinearMap.mem_range]
    change Module.finrank K (kerS.map emb) = Module.finrank K kerS
    rw [hr]
    exact (LinearEquiv.ofInjective (emb.comp kerS.subtype)
      (hemb_inj.comp Subtype.val_injective)).finrank_eq.symm
  rw [doublingOrbitCorank, hEq, hfin_map]
  fin_cases r <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact Submodule.finrank_eq_zero.mpr (by ext y; simp [doublingOrbitBlock_values.1])
  · let e1 : K ≃ₗ[K] LinearMap.ker (Matrix.mulVecLin (doublingOrbitBlock (R := K) 1)) :=
      { toFun := fun c ↦ ⟨![0, c], by
          ext i; fin_cases i <;> simp [doublingOrbitBlock_values.2.1, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]⟩
        invFun := fun y ↦ y.1 1
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ by
          ext i; have h0 := congrFun y.2 0
          simp [doublingOrbitBlock_values.2.1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
          fin_cases i <;> simp [h0] }
    rw [← e1.finrank_eq, Module.finrank_self]; rfl
  · have htop : LinearMap.ker (Matrix.mulVecLin (doublingOrbitBlock (R := K) 2)) = ⊤ := by
      ext y; simp [doublingOrbitBlock_values.2.2]
    rw [(LinearEquiv.ofEq _ _ htop).finrank_eq, finrank_top, finrank_vec2]; rfl

/-- **Pairwise Disjointness of the Three Double Cosets**. -/
theorem doublingOrbitRep_disjoint {r₁ r₂ : Fin 3}
    {p : DoublingSp8 K} (hp : p ∈ doublingSiegelParabolic (Fin 2 ⊕ Fin 2) K)
    (h₁ h₂ : DoublingSp4 K)
    (heq : p * doublingOrbitRep K r₁ * doublingDiagEmbed K (h₁, h₂) = doublingOrbitRep K r₂) :
    r₁ = r₂ := by
  have h := congrArg doublingOrbitCorank heq
  rw [doublingOrbitCorank_doubleCoset_inv _ hp, doublingOrbitCorank_rep,
    doublingOrbitCorank_rep] at h
  exact Fin.ext h

private def sp4OfSympRows (e₀ e₁ f₀ f₁ : DoublingVec4 K)
    (he01 : doublingSympBilin (Fin 2) K e₀ e₁ = 0)
    (hf01 : doublingSympBilin (Fin 2) K f₀ f₁ = 0)
    (he0f0 : doublingSympBilin (Fin 2) K e₀ f₀ = 1)
    (he0f1 : doublingSympBilin (Fin 2) K e₀ f₁ = 0)
    (he1f0 : doublingSympBilin (Fin 2) K e₁ f₀ = 0)
    (he1f1 : doublingSympBilin (Fin 2) K e₁ f₁ = 1) : DoublingSp4 K :=
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K := fun r c ↦ match r with
    | Sum.inl 0 => e₀ c | Sum.inl 1 => e₁ c | Sum.inr 0 => f₀ c | Sum.inr 1 => f₁ c
  have hright : M * doublingSympJ (Fin 2) K * Mᵀ = doublingSympJ (Fin 2) K := by
    ext r s
    have hrow : (M * doublingSympJ (Fin 2) K * Mᵀ) r s =
        doublingSympBilin (Fin 2) K (M r) (M s) := by
      rw [symp_apply]; simp [Matrix.mul_apply, doublingSympJ, Matrix.fromBlocks,
        Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    rw [hrow]
    have hsk1 : ∀ u v, doublingSympBilin (Fin 2) K u v = 1 →
        doublingSympBilin (Fin 2) K v u = -1 := fun _ _ h ↦ by rw [symp_skew, h]
    have hsk0 : ∀ u v, doublingSympBilin (Fin 2) K u v = 0 →
        doublingSympBilin (Fin 2) K v u = 0 := fun _ _ h ↦ by rw [symp_skew, h, neg_zero]
    rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
      simp [M, doublingSympJ, Matrix.fromBlocks, symp_self, he01, hf01, he0f0, he0f1, he1f0,
        he1f1, hsk1 _ _ he0f0, hsk1 _ _ he1f1, hsk0 _ _ he01, hsk0 _ _ hf01,
        hsk0 _ _ he0f1, hsk0 _ _ he1f0]
  (⟨Mᵀ, by simpa [Matrix.transpose_transpose] using hright⟩ : DoublingSp4 K).transpose

private lemma sp4OfSympRows_rows (e₀ e₁ f₀ f₁ : DoublingVec4 K)
    (he01 hf01 he0f0 he0f1 he1f0 he1f1) :
    let h := sp4OfSympRows e₀ e₁ f₀ f₁ he01 hf01 he0f0 he0f1 he1f0 he1f1
    Matrix.vecMul (Pi.single (Sum.inl 0) 1) h.val = e₀ ∧
      Matrix.vecMul (Pi.single (Sum.inl 1) 1) h.val = e₁ ∧
      Matrix.vecMul (Pi.single (Sum.inr 0) 1) h.val = f₀ ∧
      Matrix.vecMul (Pi.single (Sum.inr 1) 1) h.val = f₁ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext j; simp [sp4OfSympRows, DoublingSp.transpose,
    Matrix.vecMul, dotProduct, Pi.single_apply]; rfl)

private lemma exists_sp4_extending_one {f₁ : DoublingVec4 K} (hf₁ : f₁ ≠ 0) :
    ∃ (e₀ f₀ : DoublingVec4 K) (h : DoublingSp4 K),
      doublingSympBilin (Fin 2) K f₀ f₁ = 0 ∧ doublingSympBilin (Fin 2) K e₀ f₀ = 1 ∧
      doublingSympBilin (Fin 2) K e₀ f₁ = 0 ∧
      Matrix.vecMul (Pi.single (Sum.inl 0) 1) h.val = e₀ ∧
      Matrix.vecMul (Pi.single (Sum.inr 0) 1) h.val = f₀ ∧
      Matrix.vecMul (Pi.single (Sum.inr 1) 1) h.val = f₁ := by
  obtain ⟨e₁, he1f1⟩ := exists_symp_dual hf₁
  let ψ : DoublingVec4 K →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v ↦ ![doublingSympBilin (Fin 2) K v e₁, doublingSympBilin (Fin 2) K v f₁]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  have h4 : Module.finrank K (DoublingVec4 K) = 4 := finrank_vec4
  have h2 : Module.finrank K (LinearMap.range ψ) ≤ 2 :=
    (Submodule.finrank_le _).trans finrank_vec2.le
  have hker_ne : LinearMap.ker ψ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hrk; omega
  obtain ⟨f₀, hf0_mem, hf0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hf0e1 : doublingSympBilin (Fin 2) K f₀ e₁ = 0 := congrFun hf0_mem 0
  have hf0f1 : doublingSympBilin (Fin 2) K f₀ f₁ = 0 := congrFun hf0_mem 1
  have he1f0 : doublingSympBilin (Fin 2) K e₁ f₀ = 0 := by rw [symp_skew, hf0e1, neg_zero]
  obtain ⟨w₀, hw0⟩ := exists_symp_dual hf0_ne
  set e₀ : DoublingVec4 K :=
    w₀ - doublingSympBilin (Fin 2) K w₀ f₁ • e₁ + doublingSympBilin (Fin 2) K w₀ e₁ • f₁
  have hf1e1 : doublingSympBilin (Fin 2) K f₁ e₁ = -1 := by rw [symp_skew, he1f1]
  have he0f0 : doublingSympBilin (Fin 2) K e₀ f₀ = 1 := by
    simp only [e₀, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hw0, he1f0, symp_skew f₁ f₀, hf0f1]; ring
  have he0e1 : doublingSympBilin (Fin 2) K e₀ e₁ = 0 := by
    simp only [e₀, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, symp_self, hf1e1]; ring
  have he0f1 : doublingSympBilin (Fin 2) K e₀ f₁ = 0 := by
    simp only [e₀, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, symp_self, he1f1]; ring
  have hr := sp4OfSympRows_rows e₀ e₁ f₀ f₁ he0e1 hf0f1 he0f0 he0f1 he1f0 he1f1
  exact ⟨e₀, f₀, sp4OfSympRows e₀ e₁ f₀ f₁ he0e1 hf0f1 he0f0 he0f1 he1f0 he1f1,
    hf0f1, he0f0, he0f1, hr.1, hr.2.2.1, hr.2.2.2⟩

private lemma exists_sp4_extending_pair {f₀ f₁ : DoublingVec4 K}
    (hf₀ : f₀ ≠ 0) (hind : ∀ c : K, f₁ ≠ c • f₀) (hiso : doublingSympBilin (Fin 2) K f₀ f₁ = 0) :
    ∃ h : DoublingSp4 K,
      Matrix.vecMul (Pi.single (Sum.inr 0) 1) h.val = f₀ ∧
      Matrix.vecMul (Pi.single (Sum.inr 1) 1) h.val = f₁ := by
  obtain ⟨w₀, hw0⟩ := exists_symp_dual hf₀
  have hex : ∃ v₁, doublingSympBilin (Fin 2) K v₁ f₀ = 0 ∧
      doublingSympBilin (Fin 2) K v₁ f₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : ∀ v, doublingSympBilin (Fin 2) K v
        (f₁ - doublingSympBilin (Fin 2) K w₀ f₁ • f₀) = 0 := fun v ↦ by
      have h0 := hall (v - doublingSympBilin (Fin 2) K v f₀ • w₀) (by
        simp [hw0])
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h0 ⊢
      linear_combination h0
    have hsub0 : f₁ - doublingSympBilin (Fin 2) K w₀ f₁ • f₀ = 0 := by
      by_contra hne; obtain ⟨u, hu⟩ := exists_symp_dual hne
      exact one_ne_zero (hu.symm.trans (hzero u))
    exact hind _ (sub_eq_zero.mp hsub0)
  obtain ⟨v₁, hv1f0, hv1f1⟩ := hex
  set u₁ : DoublingVec4 K := (doublingSympBilin (Fin 2) K v₁ f₁)⁻¹ • v₁
  have hu1f0 : doublingSympBilin (Fin 2) K u₁ f₀ = 0 := by simp [u₁, hv1f0]
  have hu1f1 : doublingSympBilin (Fin 2) K u₁ f₁ = 1 := by simp [u₁, inv_mul_cancel₀ hv1f1]
  set e₀ : DoublingVec4 K := w₀ - doublingSympBilin (Fin 2) K w₀ f₁ • u₁
  have he0f0 : doublingSympBilin (Fin 2) K e₀ f₀ = 1 := by simp [e₀, hw0, hu1f0]
  have he0f1 : doublingSympBilin (Fin 2) K e₀ f₁ = 0 := by simp [e₀, hu1f1]
  set e₁ : DoublingVec4 K := u₁ - doublingSympBilin (Fin 2) K e₀ u₁ • f₀
  have he0e1 : doublingSympBilin (Fin 2) K e₀ e₁ = 0 := by simp [e₁, he0f0]
  have he1f0 : doublingSympBilin (Fin 2) K e₁ f₀ = 0 := by simp [e₁, hu1f0, symp_self]
  have he1f1 : doublingSympBilin (Fin 2) K e₁ f₁ = 1 := by simp [e₁, hu1f1, hiso]
  have hm := sp4OfSympRows_rows e₀ e₁ f₀ f₁ he0e1 hiso he0f0 he0f1 he1f0 he1f1
  exact ⟨sp4OfSympRows e₀ e₁ f₀ f₁ he0e1 hiso he0f0 he0f1 he1f0 he1f1, hm.2.2.1, hm.2.2.2⟩

private lemma lag_eq_rep_of_four_mem (g : DoublingSp8 K) (r : Fin 3) (h₁ h₂ : DoublingSp4 K)
    (m0 : doublingPairVec (Matrix.vecMul (Pi.single (Sum.inr 0) 1) h₁.val)
      (Matrix.vecMul (fun | Sum.inl j => doublingOrbitBlock (R := K) r 0 j | Sum.inr _ => 0)
        h₂.val) ∈ doublingLagrangian g)
    (m1 : doublingPairVec (Matrix.vecMul (Pi.single (Sum.inr 1) 1) h₁.val)
      (Matrix.vecMul (fun | Sum.inl j => doublingOrbitBlock (R := K) r 1 j | Sum.inr _ => 0)
        h₂.val) ∈ doublingLagrangian g)
    (m2 : doublingPairVec
      (Matrix.vecMul (fun | Sum.inl j => doublingOrbitBlock (R := K) r 0 j | Sum.inr _ => 0)
        h₁.val)
      (Matrix.vecMul (Pi.single (Sum.inr 0) 1) h₂.val) ∈ doublingLagrangian g)
    (m3 : doublingPairVec
      (Matrix.vecMul (fun | Sum.inl j => doublingOrbitBlock (R := K) r 1 j | Sum.inr _ => 0)
        h₁.val)
      (Matrix.vecMul (Pi.single (Sum.inr 1) 1) h₂.val) ∈ doublingLagrangian g) :
    doublingLagrangian g =
      doublingLagrangian (doublingOrbitRep K r * doublingDiagEmbed K (h₁, h₂)) := by
  set g' := doublingOrbitRep K r * doublingDiagEmbed K (h₁, h₂)
  have hrow : ∀ (b : Fin 2 ⊕ Fin 2), Matrix.vecMul (Pi.single (Sum.inr b) 1) g'.val ∈
      doublingLagrangian g := fun b ↦ by
    rw [DoublingSp.val_mul, ← Matrix.vecMul_vecMul]
    let v₁ : DoublingVec4 K := match b with
      | Sum.inl j => Pi.single (Sum.inr j) 1
      | Sum.inr j => fun | Sum.inl k => doublingOrbitBlock (R := K) r j k | Sum.inr _ => 0
    let v₂ : DoublingVec4 K := match b with
      | Sum.inr j => Pi.single (Sum.inr j) 1
      | Sum.inl j => fun | Sum.inl k => doublingOrbitBlock (R := K) r j k | Sum.inr _ => 0
    have heq : Matrix.vecMul (Pi.single (Sum.inr b) 1) (doublingOrbitRep K r).val =
        doublingPairVec v₁ v₂ := by
      ext x; rcases b with j | j <;> rcases x with (_ | _) | (_ | _) <;>
        simp [v₁, v₂, Matrix.vecMul, dotProduct, doublingOrbitRep, DoublingSp.ofBlocks,
          Matrix.fromBlocks, doublingPairVec, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [heq, pair_vecMul_diagEmbed]
    rcases b with j | j <;> fin_cases j <;> assumption
  symm; apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨w, hw, rfl⟩
    have hw_exp : w = ∑ b : Fin 2 ⊕ Fin 2, w (Sum.inr b) • Pi.single (Sum.inr b) (1 : K) := by
      ext x; rcases x with i | b
      · simp [hw i]
      · simp [Pi.single_apply]
    change Matrix.vecMul w g'.val ∈ doublingLagrangian g
    rw [hw_exp, Matrix.sum_vecMul]
    exact Submodule.sum_mem _ fun b _ ↦ by
      rw [Matrix.smul_vecMul]; exact Submodule.smul_mem _ _ (hrow b)
  · rw [finrank_doublingLagrangian, finrank_doublingLagrangian]

/-- **Complete Double-Coset Decomposition $P_4(K) \backslash \mathrm{Sp}_8(K) /
(\mathrm{Sp}_4(K) \times \mathrm{Sp}_4(K))$**:
over any field $K$, every $g \in \mathrm{Sp}_8(K)$ decomposes as
$g = p \cdot \delta_r \cdot \iota_{\mathrm{GB}}(h_1, h_2)$ for a unique orbit index
$r \in \mathrm{Fin}\,3$ (equal to the Lagrangian corank $r(g)$), $p \in P_4(K)$, and
$(h_1, h_2) \in \mathrm{Sp}_4(K) \times \mathrm{Sp}_4(K)$. -/
theorem doubling_doubleCoset_decomposition (g : DoublingSp8 K) :
    ∃! r : Fin 3, ∃ (p : DoublingSp8 K) (h₁ h₂ : DoublingSp4 K),
      p ∈ doublingSiegelParabolic (Fin 2 ⊕ Fin 2) K ∧
      g = p * doublingOrbitRep K r * doublingDiagEmbed K (h₁, h₂) := by
  obtain ⟨hsymm, hle2⟩ := doublingOrbitCorank_symm_and_le_two g
  have hexist : ∃ r : Fin 3, ∃ (p : DoublingSp8 K) (h₁ h₂ : DoublingSp4 K),
      p ∈ doublingSiegelParabolic (Fin 2 ⊕ Fin 2) K ∧
      g = p * doublingOrbitRep K r * doublingDiagEmbed K (h₁, h₂) := by
    have hcases : doublingOrbitCorank g = 0 ∨ doublingOrbitCorank g = 1 ∨
        doublingOrbitCorank g = 2 := by omega
    rcases hcases with hr0 | hr1 | hr2
    · -- Case r = 0: unique open orbit
      let p1 : doublingLagrangian g →ₗ[K] DoublingVec4 K :=
        doublingProj1.comp (doublingLagrangian g).subtype
      have hp1_inj : Function.Injective p1 := LinearMap.ker_eq_bot.mp <|
        eq_bot_iff.mpr fun ⟨w, hwL⟩ hw1 ↦ Subtype.ext <| by
          have hbot : doublingLagrangian g ⊓ doublingV2 K = ⊥ :=
            Submodule.finrank_eq_zero.mp (hsymm.symm.trans hr0)
          exact (Submodule.mem_bot K).mp (hbot ▸ ⟨hwL, hw1⟩)
      have hp1_surj : Function.Surjective p1 :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [finrank_doublingLagrangian, finrank_vec4])).mp hp1_inj
      let e1 : doublingLagrangian g ≃ₗ[K] DoublingVec4 K :=
        LinearEquiv.ofBijective p1 ⟨hp1_inj, hp1_surj⟩
      let φ : DoublingVec4 K →ₗ[K] DoublingVec4 K :=
        doublingProj2.comp ((doublingLagrangian g).subtype.comp e1.symm.toLinearMap)
      have hφ_mem : ∀ v, doublingPairVec v (φ v) ∈ doublingLagrangian g := fun v ↦ by
        set z := (e1.symm v).1
        have hp : doublingProj1 z = v := e1.apply_symm_apply v
        change doublingPairVec v (doublingProj2 z) ∈ doublingLagrangian g
        rw [← hp, pair_proj]
        exact (e1.symm v).2
      have hφ_anti : ∀ u v, doublingSympBilin (Fin 2) K (φ u) (φ v) =
          -doublingSympBilin (Fin 2) K u v := fun u v ↦ by
        have h0 := lag_isotropic g (hφ_mem u) (hφ_mem v)
        rw [symp_split, proj1_pair, proj1_pair, proj2_pair, proj2_pair] at h0
        linear_combination h0
      let se0 : DoublingVec4 K := Pi.single (Sum.inl 0) 1
      let se1 : DoublingVec4 K := Pi.single (Sum.inl 1) 1
      let sf0 : DoublingVec4 K := Pi.single (Sum.inr 0) 1
      let sf1 : DoublingVec4 K := Pi.single (Sum.inr 1) 1
      have hsp : doublingSympBilin (Fin 2) K (φ sf0) (φ sf1) = 0 ∧
          doublingSympBilin (Fin 2) K (φ se0) (φ se1) = 0 ∧
          doublingSympBilin (Fin 2) K (φ sf0) (φ se0) = 1 ∧
          doublingSympBilin (Fin 2) K (φ sf0) (φ se1) = 0 ∧
          doublingSympBilin (Fin 2) K (φ sf1) (φ se0) = 0 ∧
          doublingSympBilin (Fin 2) K (φ sf1) (φ se1) = 1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (rw [hφ_anti, symp_apply]; simp [se0, se1, sf0, sf1, Pi.single_apply])
      let h₂ := sp4OfSympRows (φ sf0) (φ sf1) (φ se0) (φ se1)
        hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2
      have h₂r := sp4OfSympRows_rows (φ sf0) (φ sf1) (φ se0) (φ se1)
        hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2
      have ha : ∀ k : Fin 2, (fun x : Fin 2 ⊕ Fin 2 ↦ match x with
          | Sum.inl j => doublingOrbitBlock (R := K) 0 k j
          | Sum.inr _ => 0) = Pi.single (Sum.inl k) 1 := fun k ↦ by
        ext x; rcases x with i | i
        · fin_cases k <;> fin_cases i <;> simp [doublingOrbitBlock]
        · simp
      have hL := lag_eq_rep_of_four_mem g 0 1 h₂
        (by rw [DoublingSp.val_one, Matrix.vecMul_one, ha 0, h₂r.1]; exact hφ_mem sf0)
        (by rw [DoublingSp.val_one, Matrix.vecMul_one, ha 1, h₂r.2.1]; exact hφ_mem sf1)
        (by rw [DoublingSp.val_one, Matrix.vecMul_one, ha 0, h₂r.2.2.1]; exact hφ_mem se0)
        (by rw [DoublingSp.val_one, Matrix.vecMul_one, ha 1, h₂r.2.2.2]; exact hφ_mem se1)
      exact ⟨0, g * (doublingOrbitRep K 0 * doublingDiagEmbed K (1, h₂))⁻¹, 1, h₂,
        (doublingLagrangian_eq_iff_left_parabolic _ _).mpr hL, by simp [mul_assoc]⟩
    · -- Case r = 1: rank-1 negligible orbit
      have hne1 : doublingLagrangian g ⊓ doublingV1 K ≠ ⊥ := fun h ↦ by
        rw [doublingOrbitCorank, h, finrank_bot] at hr1; omega
      have hne2 : doublingLagrangian g ⊓ doublingV2 K ≠ ⊥ := fun h ↦ by
        have h1 := hsymm.symm.trans hr1; rw [h, finrank_bot] at h1; omega
      obtain ⟨w₁, hw1_mem, hw1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
      obtain ⟨w₂, hw2_mem, hw2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne2
      set f₁ := doublingProj1 w₁; set f'₁ := doublingProj2 w₂
      have hw1_eq : doublingPairVec f₁ 0 = w₁ := by
        rw [← show doublingProj2 w₁ = 0 from hw1_mem.2]; exact pair_proj w₁
      have hw2_eq : doublingPairVec 0 f'₁ = w₂ := by
        rw [← show doublingProj1 w₂ = 0 from hw2_mem.2]; exact pair_proj w₂
      have hf1_ne : f₁ ≠ 0 := fun h ↦ hw1_ne (by
        rw [← hw1_eq, h]; ext x; rcases x with (_ | _) | (_ | _) <;> rfl)
      have hf'1_ne : f'₁ ≠ 0 := fun h ↦ hw2_ne (by
        rw [← hw2_eq, h]; ext x; rcases x with (_ | _) | (_ | _) <;> rfl)
      obtain ⟨e₀, f₀, h₁, hf0f1, he0f0, he0f1, h1e0, h1f0, h1f1⟩ := exists_sp4_extending_one hf1_ne
      have hproj_mem : ∀ u, doublingSympBilin (Fin 2) K u f₁ = 0 →
          ∃ v, doublingPairVec u v ∈ doublingLagrangian g := by
        intro u huf1
        let p1 : doublingLagrangian g →ₗ[K] DoublingVec4 K :=
          doublingProj1.comp (doublingLagrangian g).subtype
        let φf1 : DoublingVec4 K →ₗ[K] K := (doublingSympBilin (Fin 2) K).flip f₁
        have hle_ker : LinearMap.range p1 ≤ LinearMap.ker φf1 := by
          rintro _ ⟨⟨z, hzL⟩, rfl⟩
          have h0 := lag_isotropic g hzL hw1_mem.1
          rw [symp_split, show doublingProj2 w₁ = 0 from hw1_mem.2, map_zero, add_zero] at h0
          exact h0
        have hrk := LinearMap.finrank_range_add_finrank_ker p1
        have hkd : Module.finrank K (LinearMap.ker p1) = 1 := by
          rw [({ toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
                 map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
                 left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
                LinearMap.ker p1 ≃ₗ[K] ↥(doublingLagrangian g ⊓ doublingV2 K)).finrank_eq,
              ← hsymm]
          exact hr1
        rw [finrank_doublingLagrangian, hkd] at hrk
        obtain ⟨q, hq⟩ := exists_symp_dual hf1_ne
        have hsurj : Function.Surjective φf1 := fun c ↦ ⟨c • q, by simp [φf1, hq]⟩
        have hrk2 := LinearMap.finrank_range_add_finrank_ker φf1
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, finrank_vec4]
          at hrk2
        have hu_mem : u ∈ LinearMap.range p1 :=
          (Submodule.eq_of_le_of_finrank_eq hle_ker (by omega)).symm ▸ huf1
        rcases hu_mem with ⟨⟨z, hzL⟩, hz1⟩
        exact ⟨doublingProj2 z, by
          change doublingProj1 z = u at hz1; rw [← hz1, pair_proj]; exact hzL⟩
      obtain ⟨f'₀, hf'0_mem⟩ := hproj_mem e₀ he0f1
      obtain ⟨e'₀, he'0_mem⟩ := hproj_mem f₀ hf0f1
      have he'0f'0 : doublingSympBilin (Fin 2) K e'₀ f'₀ = 1 := by
        have h0 := lag_isotropic g he'0_mem hf'0_mem
        rw [symp_split, proj1_pair, proj1_pair, proj2_pair, proj2_pair,
          symp_skew f₀ e₀, he0f0] at h0
        linear_combination h0
      have he'0f'1 : doublingSympBilin (Fin 2) K e'₀ f'₁ = 0 := by
        have h0 := lag_isotropic g he'0_mem (hw2_eq.symm ▸ hw2_mem.1)
        rw [symp_split, proj1_pair, proj1_pair, proj2_pair, proj2_pair, map_zero, zero_add] at h0
        exact h0
      have hf'0f'1 : doublingSympBilin (Fin 2) K f'₀ f'₁ = 0 := by
        have h0 := lag_isotropic g hf'0_mem (hw2_eq.symm ▸ hw2_mem.1)
        rw [symp_split, proj1_pair, proj1_pair, proj2_pair, proj2_pair, map_zero, zero_add] at h0
        exact h0
      obtain ⟨w', hw'⟩ := exists_symp_dual hf'1_ne
      set e'₁ : DoublingVec4 K :=
        w' - doublingSympBilin (Fin 2) K w' f'₀ • e'₀ + doublingSympBilin (Fin 2) K w' e'₀ • f'₀
      have hf'0e'0 : doublingSympBilin (Fin 2) K f'₀ e'₀ = -1 := by rw [symp_skew, he'0f'0]
      have he'1f'1 : doublingSympBilin (Fin 2) K e'₁ f'₁ = 1 := by
        simp only [e'₁, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, hw', he'0f'1, hf'0f'1]; ring
      have he'0e'1 : doublingSympBilin (Fin 2) K e'₀ e'₁ = 0 := by
        rw [symp_skew]; simp only [e'₁, map_add, map_sub, map_smul, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, symp_self, hf'0e'0]; ring
      have he'1f'0 : doublingSympBilin (Fin 2) K e'₁ f'₀ = 0 := by
        simp only [e'₁, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, symp_self, he'0f'0]; ring
      let h₂ := sp4OfSympRows e'₀ e'₁ f'₀ f'₁ he'0e'1 hf'0f'1 he'0f'0 he'0f'1 he'1f'0 he'1f'1
      have h₂r := sp4OfSympRows_rows e'₀ e'₁ f'₀ f'₁ he'0e'1 hf'0f'1 he'0f'0 he'0f'1 he'1f'0 he'1f'1
      have ha0 : (fun x : Fin 2 ⊕ Fin 2 ↦ match x with
          | Sum.inl j => doublingOrbitBlock (R := K) 1 0 j | Sum.inr _ => 0) =
          Pi.single (Sum.inl 0) 1 := by
        ext x; rcases x with i | i; · fin_cases i <;> simp [doublingOrbitBlock_values.2.1]
        · simp
      have ha1 : (fun x : Fin 2 ⊕ Fin 2 ↦ match x with
          | Sum.inl j => doublingOrbitBlock (R := K) 1 1 j | Sum.inr _ => 0) = 0 := by
        ext x; rcases x with i | i; · fin_cases i <;> simp [doublingOrbitBlock_values.2.1]
        · rfl
      have hL := lag_eq_rep_of_four_mem g 1 h₁ h₂
        (by rw [ha0, h1f0, h₂r.1]; exact he'0_mem)
        (by rw [ha1, h1f1, Matrix.zero_vecMul, hw1_eq]; exact hw1_mem.1)
        (by rw [ha0, h1e0, h₂r.2.2.1]; exact hf'0_mem)
        (by rw [ha1, Matrix.zero_vecMul, h₂r.2.2.2, hw2_eq]; exact hw2_mem.1)
      exact ⟨1, g * (doublingOrbitRep K 1 * doublingDiagEmbed K (h₁, h₂))⁻¹, h₁, h₂,
        (doublingLagrangian_eq_iff_left_parabolic _ _).mpr hL, by simp [mul_assoc]⟩
    · -- Case r = 2: closed negligible orbit
      have htwo : ∀ {U : Submodule K (DoublingVec8 K)}, Module.finrank K U = 2 →
          ∃ u₀ u₁, u₀ ∈ U ∧ u₁ ∈ U ∧ u₀ ≠ 0 ∧ ∀ c : K, u₁ ≠ c • u₀ := fun {U} hf ↦ by
        obtain ⟨u₀, hu0, hu0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (show U ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hf; omega)
        have hneq : Submodule.span K {u₀} ≠ U := fun h ↦ by
          have hs := finrank_span_singleton (K := K) hu0_ne; rw [h] at hs; omega
        have hex : ∃ u₁ ∈ U, u₁ ∉ Submodule.span K {u₀} := by
          by_contra h; push Not at h
          exact hneq (le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu0)) h)
        obtain ⟨u₁, hu1, hnot⟩ := hex
        exact ⟨u₀, u₁, hu0, hu1, hu0_ne, fun c hc ↦ hnot (hc ▸ Submodule.smul_mem _ c
          (Submodule.subset_span rfl))⟩
      obtain ⟨u₀, u₁, hu0, hu1, hu0_ne, hu_ind⟩ := htwo hr2
      obtain ⟨v₀, v₁, hv0, hv1, hv0_ne, hv_ind⟩ := htwo (hsymm.symm.trans hr2)
      set f₀ := doublingProj1 u₀; set f₁ := doublingProj1 u₁
      set f'₀ := doublingProj2 v₀; set f'₁ := doublingProj2 v₁
      have hu0p : doublingPairVec f₀ 0 = u₀ :=
        (show doublingProj2 u₀ = 0 from hu0.2) ▸ pair_proj u₀
      have hu1p : doublingPairVec f₁ 0 = u₁ :=
        (show doublingProj2 u₁ = 0 from hu1.2) ▸ pair_proj u₁
      have hv0p : doublingPairVec 0 f'₀ = v₀ :=
        (show doublingProj1 v₀ = 0 from hv0.2) ▸ pair_proj v₀
      have hv1p : doublingPairVec 0 f'₁ = v₁ :=
        (show doublingProj1 v₁ = 0 from hv1.2) ▸ pair_proj v₁
      have hf0_ne : f₀ ≠ 0 := fun h ↦ hu0_ne (by
        rw [← hu0p, h]; ext x; rcases x with (_ | _) | (_ | _) <;> rfl)
      have hf_ind : ∀ c : K, f₁ ≠ c • f₀ := fun c hc ↦ hu_ind c (by
        rw [← hu1p, ← hu0p, hc]; ext x; rcases x with (_ | _) | (_ | _) <;> simp [doublingPairVec])
      have hf_iso : doublingSympBilin (Fin 2) K f₀ f₁ = 0 := by
        have h0 := lag_isotropic g hu0.1 hu1.1
        rw [symp_split, show doublingProj2 u₀ = 0 from hu0.2, map_zero, LinearMap.zero_apply,
          add_zero] at h0; exact h0
      have hf'0_ne : f'₀ ≠ 0 := fun h ↦ hv0_ne (by
        rw [← hv0p, h]; ext x; rcases x with (_ | _) | (_ | _) <;> rfl)
      have hf'_ind : ∀ c : K, f'₁ ≠ c • f'₀ := fun c hc ↦ hv_ind c (by
        rw [← hv1p, ← hv0p, hc]; ext x; rcases x with (_ | _) | (_ | _) <;> simp [doublingPairVec])
      have hf'_iso : doublingSympBilin (Fin 2) K f'₀ f'₁ = 0 := by
        have h0 := lag_isotropic g hv0.1 hv1.1
        rw [symp_split, show doublingProj1 v₀ = 0 from hv0.2, map_zero, LinearMap.zero_apply,
          zero_add] at h0; exact h0
      obtain ⟨h₁, h1f0, h1f1⟩ := exists_sp4_extending_pair hf0_ne hf_ind hf_iso
      obtain ⟨h₂, h2f0, h2f1⟩ := exists_sp4_extending_pair hf'0_ne hf'_ind hf'_iso
      have hz : ∀ k : Fin 2, (fun x : Fin 2 ⊕ Fin 2 ↦ match x with
          | Sum.inl j => doublingOrbitBlock (R := K) 2 k j | Sum.inr _ => 0) = 0 := fun _ ↦ by
        ext x; rcases x with _ | _ <;> rfl
      have hL := lag_eq_rep_of_four_mem g 2 h₁ h₂
        (by rw [hz 0, h1f0, Matrix.zero_vecMul, hu0p]; exact hu0.1)
        (by rw [hz 1, h1f1, Matrix.zero_vecMul, hu1p]; exact hu1.1)
        (by rw [hz 0, Matrix.zero_vecMul, h2f0, hv0p]; exact hv0.1)
        (by rw [hz 1, Matrix.zero_vecMul, h2f1, hv1p]; exact hv1.1)
      exact ⟨2, g * (doublingOrbitRep K 2 * doublingDiagEmbed K (h₁, h₂))⁻¹, h₁, h₂,
        (doublingLagrangian_eq_iff_left_parabolic _ _).mpr hL, by simp [mul_assoc]⟩
  obtain ⟨r, hr⟩ := hexist
  refine ⟨r, hr, fun r' ⟨p', a', b', hp', hg'⟩ ↦ ?_⟩
  rcases hr with ⟨p, a, b, hp, hg⟩
  have h1 : doublingOrbitCorank g = r'.val := by
    rw [hg', doublingOrbitCorank_doubleCoset_inv _ hp', doublingOrbitCorank_rep]
  have h2 : doublingOrbitCorank g = r.val := by
    rw [hg, doublingOrbitCorank_doubleCoset_inv _ hp, doublingOrbitCorank_rep]
  exact Fin.ext (h1.symm.trans h2)

end FieldDoubleCosetSection

end DoubleCosetSection

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
