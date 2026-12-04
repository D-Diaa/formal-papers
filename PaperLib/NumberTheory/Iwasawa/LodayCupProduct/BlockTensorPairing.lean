/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kronecker Block-Tensor Pairing, Loday Cup Product, and Bockstein Compatibility

Textbook foundations for Jean-Louis Loday's algebraic $K$-theory cup product (Loday 1976, §2,
Theorem 2.1.11) and its mod-$r^m$ Bockstein compatibility (Browder 1978, Soulé 1979, §II.1).

For commutative rings $R, S$, the Kronecker matrix tensor product defines group homomorphisms
$\mathrm{GL}_m(R) \times \mathrm{GL}_n(S) \to \mathrm{GL}_{mn}(R \otimes_{\mathbb{Z}} S)$ and, when
$R = S$, $\mathrm{GL}_m(R) \times \mathrm{GL}_n(R) \to \mathrm{GL}_{mn}(R)$. We establish trace and
determinant identities, block-sum distributivity $(A_1 \oplus A_2) \otimes B \sim (A_1 \otimes B)
\oplus (A_2 \otimes B)$, swap, and associativity up to explicit permutation-matrix conjugation,
preservation of elementary subgroups $E_m(R) \otimes E_n(S) \subseteq E_{mn}(R \otimes_{\mathbb{Z}}
S)$, Steinberg commutator factorization $(e_{ik}(a) \otimes B)(I_m \otimes B)^{-1} \in [E_{mn},
E_{mn}]$ ($m \ge 3$), Koszul graded commutativity $x \cup y = (-1)^{pq}(y \cup x)$, mod-$r^m$
Bockstein exact triangles, and the tame Steinberg symbol with ground witnesses over $\mathbb{Z}$,
$\mathbb{Z}[1/5]$, and $\mathbb{Z}/5\mathbb{Z}$.

## Main definitions & results

* `matExternalTensor`, `glKroneckerTensor`, `matInternalTensor`, `glInternalTensor`,
  `det_glKroneckerTensor`, `det_glInternalTensor`, `mulRingHom_glKroneckerTensor`.
* `equivPermGL`, `glBlockDiagSum`, `leftDistribPermGL`, `rightDistribPermGL`, `tensorSwapPermGL`,
  `assocPermGL`, `glKroneckerTensor_blockSum_left`, `glKroneckerTensor_blockSum_right`,
  `glInternalTensor_conj_swap`, `glKroneckerTensor_conj_swap`, `glInternalTensor_conj_assoc`.
* `glTransvection`, `elementaryGLSubgroup`, `blockOffDiagGL`, `glKroneckerTensor_elem_mem_elem`,
  `glKroneckerTensor_reduced_elem_comm`.
* `LodayCupPairing`, `GradedCupAlgebra`, `ModBocksteinTriangle`, `BocksteinCupBridge`,
  `cup_self_two_torsion_of_odd`, `cup_self_eq_zero_of_odd`, `bockstein_cup_bott_boundary`.
* `ValuedUnitGroup`, `tameSteinbergSymbol`, `koszulTruncCupAlgebra`,
  `tameSteinberg_self_neg_eq_one`, `gl4_kronecker_ground`, `loday_cup_and_mod5_sharpness`.

## References

* J.-L. Loday, *Ann. Sci. École Norm. Sup.* (4) **9** (1976), 309–377, §2.1, Théorème 2.1.11.
* W. Browder, *Lecture Notes in Math.*, Vol. 657, Springer, 1978, pp. 40–84.
* C. Soulé, *Invent. Math.* **55** (1979), 251–295; J. Milnor, *Ann. of Math. Stud.* 72, 1971.
-/

public section

universe u v w

open scoped Kronecker TensorProduct commutatorElement
open Algebra.TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.LodayCupProduct.BlockTensorPairing

/-! ### 1. Kronecker Matrix Tensor Homomorphisms `GL_m(R) × GL_n(S) →* GL_{mn}(R ⊗_ℤ S)` -/

private theorem reindex_equiv_mul {α β γ : Type*} [Fintype α] [Fintype β] [Semiring γ]
    (e : α ≃ β) (M N : Matrix α α γ) :
    M.reindex e e * N.reindex e e = (M * N).reindex e e := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private theorem reindex_equiv_one {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [Zero γ] [One γ] (e : α ≃ β) :
    (1 : Matrix α α γ).reindex e e = (1 : Matrix β β γ) := by
  ext i j
  simp [Matrix.one_apply, e.symm.injective.eq_iff]

/-- External Kronecker tensor product of square matrices $A \in M_m(R)$ and $B \in M_n(S)$,
reindexed along `finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)` into $M_{mn}(R \otimes_{\mathbb{Z}}
S)$. -/
noncomputable def matExternalTensor {R S : Type*} [CommRing R] [CommRing S] (m n : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) S) :
    Matrix (Fin (m * n)) (Fin (m * n)) (R ⊗[ℤ] S) :=
  (A ⊗ₖₜ[ℤ] B).reindex finProdFinEquiv finProdFinEquiv

theorem matExternalTensor_entry {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) S)
    (i j : Fin m) (k l : Fin n) :
    matExternalTensor m n A B (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      A i j ⊗ₜ[ℤ] B k l := by
  simp [matExternalTensor]

theorem matExternalTensor_one {R S : Type*} [CommRing R] [CommRing S] (m n : ℕ) :
    matExternalTensor m n (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) S) = 1 := by
  dsimp only [matExternalTensor]
  rw [Matrix.one_kroneckerTMul_one, reindex_equiv_one]

theorem matExternalTensor_mul {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) R) (B₁ B₂ : Matrix (Fin n) (Fin n) S) :
    matExternalTensor m n (A₁ * A₂) (B₁ * B₂) =
      matExternalTensor m n A₁ B₁ * matExternalTensor m n A₂ B₂ := by
  dsimp only [matExternalTensor]
  rw [reindex_equiv_mul, Matrix.mul_kroneckerTMul_mul]

theorem trace_matExternalTensor {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) S) :
    (matExternalTensor m n A B).trace = A.trace ⊗ₜ[ℤ] B.trace := by
  simp only [Matrix.trace, Matrix.diag, matExternalTensor, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [finProdFinEquiv.symm_apply_apply]
  exact Matrix.trace_kroneckerTMul ℤ A B

/-- **External Kronecker Tensor Group Homomorphism** (Loday 1976, §2.1.1):
$\otimes : \mathrm{GL}_m(R) \times \mathrm{GL}_n(S) \to* \mathrm{GL}_{mn}(R \otimes_{\mathbb{Z}} S)$
sending $(A, B) \mapsto A \otimes B$. -/
noncomputable def glKroneckerTensor (R S : Type*) [CommRing R] [CommRing S] (m n : ℕ) :
    Matrix.GeneralLinearGroup (Fin m) R × Matrix.GeneralLinearGroup (Fin n) S →*
      Matrix.GeneralLinearGroup (Fin (m * n)) (R ⊗[ℤ] S) where
  toFun p :=
    { val := matExternalTensor m n p.1.val p.2.val
      inv := matExternalTensor m n (↑p.1⁻¹ : Matrix (Fin m) (Fin m) R)
        (↑p.2⁻¹ : Matrix (Fin n) (Fin n) S)
      val_inv := by
        rw [← matExternalTensor_mul, p.1.mul_inv, p.2.mul_inv, matExternalTensor_one]
      inv_val := by
        rw [← matExternalTensor_mul, p.1.inv_mul, p.2.inv_mul, matExternalTensor_one] }
  map_one' := Units.ext (matExternalTensor_one m n)
  map_mul' p q := Units.ext (matExternalTensor_mul p.1.val q.1.val p.2.val q.2.val)

/-- Determinant formula for the external Kronecker tensor product:
$\det(A \otimes B) = (\det A)^n \otimes_{\mathbb{Z}} (\det B)^m$. -/
theorem det_glKroneckerTensor {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) R) (B : Matrix.GeneralLinearGroup (Fin n) S) :
    (glKroneckerTensor R S m n (A, B)).val.det =
      (A.val.det ^ n) ⊗ₜ[ℤ] (B.val.det ^ m) := by
  change (matExternalTensor m n A.val B.val).det = _
  dsimp only [matExternalTensor]
  rw [Matrix.det_reindex_self, Matrix.det_kroneckerTMul, Fintype.card_fin, Fintype.card_fin]

/-- Internal Kronecker matrix product $A \otimes_R B \in M_{mn}(R)$ over a commutative ring $R$. -/
def matInternalTensor {R : Type*} [CommRing R] (m n : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin (m * n)) R :=
  (A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv

theorem matInternalTensor_entry {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (i j : Fin m) (k l : Fin n) :
    matInternalTensor m n A B (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      A i j * B k l := by
  simp [matInternalTensor]

theorem matInternalTensor_one {R : Type*} [CommRing R] (m n : ℕ) :
    matInternalTensor m n (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  dsimp only [matInternalTensor]
  rw [Matrix.one_kronecker_one, reindex_equiv_one]

theorem matInternalTensor_mul {R : Type*} [CommRing R] {m n : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) R) (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    matInternalTensor m n (A₁ * A₂) (B₁ * B₂) =
      matInternalTensor m n A₁ B₁ * matInternalTensor m n A₂ B₂ := by
  dsimp only [matInternalTensor]
  rw [reindex_equiv_mul, Matrix.mul_kronecker_mul]

/-- **Internal Kronecker Tensor Group Homomorphism** over a commutative ring $R$:
$\otimes_R : \mathrm{GL}_m(R) \times \mathrm{GL}_n(R) \to* \mathrm{GL}_{mn}(R)$. -/
@[expose] def glInternalTensor (R : Type*) [CommRing R] (m n : ℕ) :
    Matrix.GeneralLinearGroup (Fin m) R × Matrix.GeneralLinearGroup (Fin n) R →*
      Matrix.GeneralLinearGroup (Fin (m * n)) R where
  toFun p :=
    { val := matInternalTensor m n p.1.val p.2.val
      inv := matInternalTensor m n (↑p.1⁻¹ : Matrix (Fin m) (Fin m) R)
        (↑p.2⁻¹ : Matrix (Fin n) (Fin n) R)
      val_inv := by
        rw [← matInternalTensor_mul, p.1.mul_inv, p.2.mul_inv, matInternalTensor_one]
      inv_val := by
        rw [← matInternalTensor_mul, p.1.inv_mul, p.2.inv_mul, matInternalTensor_one] }
  map_one' := Units.ext (matInternalTensor_one m n)
  map_mul' p q := Units.ext (matInternalTensor_mul p.1.val q.1.val p.2.val q.2.val)

theorem det_glInternalTensor {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) R) (B : Matrix.GeneralLinearGroup (Fin n) R) :
    (glInternalTensor R m n (A, B)).val.det = A.val.det ^ n * B.val.det ^ m := by
  change (matInternalTensor m n A.val B.val).det = _
  dsimp only [matInternalTensor]
  rw [Matrix.det_reindex_self, Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]

/-- **Compatibility of External and Internal Kronecker Pairings**:
for a commutative ring $R$, pushing `glKroneckerTensor R R m n` forward along the multiplication
homomorphism $\mu : R \otimes_{\mathbb{Z}} R \to+* R$ recovers `glInternalTensor R m n`. -/
theorem mulRingHom_glKroneckerTensor {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) R) (B : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.lmul' ℤ (S := R)).toRingHom
        (glKroneckerTensor R R m n (A, B)) =
      glInternalTensor R m n (A, B) := by
  apply Units.ext
  ext u v
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective v
  change (Algebra.TensorProduct.lmul' ℤ (S := R)).toRingHom
      (matExternalTensor m n A.val B.val (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l))) =
    matInternalTensor m n A.val B.val (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l))
  rw [matExternalTensor_entry, matInternalTensor_entry]
  exact Algebra.TensorProduct.lmul'_apply_tmul (R := ℤ) (S := R) (A.val i j) (B.val k l)

/-! ### 2. Biadditivity Up to Permutation Conjugation, Swap, and Associativity -/

/-- Invertible permutation matrix in $\mathrm{GL}_k(T)$ associated to $\sigma \in \mathrm{Perm}
(\mathrm{Fin}\,k)$, satisfying $(P_\sigma^{-1} g P_\sigma)_{u, v} = g_{\sigma^{-1}(u),
\sigma^{-1}(v)}$. -/
def equivPermGL (T : Type*) [CommRing T] {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Matrix.GeneralLinearGroup (Fin k) T where
  val := σ.permMatrix T
  inv := (σ⁻¹).permMatrix T
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

theorem equivPermGL_conj_val {T : Type*} [CommRing T] {k : ℕ} (σ : Equiv.Perm (Fin k))
    (g : Matrix.GeneralLinearGroup (Fin k) T) :
    ((equivPermGL T σ)⁻¹ * g * equivPermGL T σ).val = g.val.reindex σ σ := by
  change (σ⁻¹).toPEquiv.toMatrix * g.val * σ.toPEquiv.toMatrix = g.val.reindex σ σ
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- Block-diagonal direct sum $\oplus : \mathrm{GL}_{m_1}(R) \times \mathrm{GL}_{m_2}(R) \to*
\mathrm{GL}_{m_1 + m_2}(R)$ sending $(A_1, A_2) \mapsto \mathrm{diag}(A_1, A_2)$. -/
def glBlockDiagSum {R : Type*} [CommRing R] (m₁ m₂ : ℕ) :
    Matrix.GeneralLinearGroup (Fin m₁) R × Matrix.GeneralLinearGroup (Fin m₂) R →*
      Matrix.GeneralLinearGroup (Fin (m₁ + m₂)) R where
  toFun p :=
    { val := (Matrix.fromBlocks p.1.val 0 0 p.2.val).reindex finSumFinEquiv finSumFinEquiv
      inv := (Matrix.fromBlocks (↑p.1⁻¹ : Matrix (Fin m₁) (Fin m₁) R) 0 0
          (↑p.2⁻¹ : Matrix (Fin m₂) (Fin m₂) R)).reindex finSumFinEquiv finSumFinEquiv
      val_inv := by
        rw [reindex_equiv_mul, Matrix.fromBlocks_multiply]
        simp [Matrix.fromBlocks_one]
      inv_val := by
        rw [reindex_equiv_mul, Matrix.fromBlocks_multiply]
        simp [Matrix.fromBlocks_one] }
  map_one' := Units.ext (by simp [Matrix.fromBlocks_one])
  map_mul' p q := Units.ext (by
    change (Matrix.fromBlocks (p.1.val * q.1.val) 0 0 (p.2.val * q.2.val)).reindex
        finSumFinEquiv finSumFinEquiv =
      (Matrix.fromBlocks p.1.val 0 0 p.2.val).reindex finSumFinEquiv finSumFinEquiv *
        (Matrix.fromBlocks q.1.val 0 0 q.2.val).reindex finSumFinEquiv finSumFinEquiv
    rw [reindex_equiv_mul, Matrix.fromBlocks_multiply]
    simp)

/-- Index permutation on $\mathrm{Fin}((m_1 + m_2)n)$ transporting $(A_1 \oplus A_2) \otimes B$ to
$(A_1 \otimes B) \oplus (A_2 \otimes B)$ along $(\mathrm{Fin}\,m_1 \oplus \mathrm{Fin}\,m_2) \times
\mathrm{Fin}\,n \simeq (\mathrm{Fin}\,m_1 \times \mathrm{Fin}\,n) \oplus (\mathrm{Fin}\,m_2 \times
\mathrm{Fin}\,n)$. -/
def leftDistribPermEquiv (m₁ m₂ n : ℕ) : Equiv.Perm (Fin ((m₁ + m₂) * n)) :=
  finProdFinEquiv.symm.trans
    (((finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin n))).trans
      (Equiv.sumProdDistrib (Fin m₁) (Fin m₂) (Fin n))).trans
      ((finProdFinEquiv.sumCongr finProdFinEquiv).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_mul m₁ m₂ n)).symm)))

/-- Invertible permutation matrix $P^{\mathrm{L}}_{m_1, m_2, n} \in \mathrm{GL}_{(m_1 + m_2)n}(T)$
conjugating $(A_1 \oplus A_2) \otimes B$ to $(A_1 \otimes B) \oplus (A_2 \otimes B)$. -/
def leftDistribPermGL (T : Type*) [CommRing T] (m₁ m₂ n : ℕ) :
    Matrix.GeneralLinearGroup (Fin ((m₁ + m₂) * n)) T :=
  equivPermGL T (leftDistribPermEquiv m₁ m₂ n)

/-- **Left Block-Sum Distributivity of `glKroneckerTensor` up to Permutation Conjugation**
(Loday 1976, §2.1.3):
$$(P^{\mathrm{L}})^{-1} ((A_1 \oplus A_2) \otimes B) P^{\mathrm{L}} =
  (A_1 \otimes B) \oplus (A_2 \otimes B)$$
(reindexed along $m_1 n + m_2 n = (m_1 + m_2)n$). -/
theorem glKroneckerTensor_blockSum_left {R S : Type*} [CommRing R] [CommRing S] {m₁ m₂ n : ℕ}
    (A₁ : Matrix.GeneralLinearGroup (Fin m₁) R) (A₂ : Matrix.GeneralLinearGroup (Fin m₂) R)
    (B : Matrix.GeneralLinearGroup (Fin n) S) :
    ((leftDistribPermGL (R ⊗[ℤ] S) m₁ m₂ n)⁻¹ *
        glKroneckerTensor R S (m₁ + m₂) n (glBlockDiagSum m₁ m₂ (A₁, A₂), B) *
        leftDistribPermGL (R ⊗[ℤ] S) m₁ m₂ n).val =
      (glBlockDiagSum (m₁ * n) (m₂ * n)
        (glKroneckerTensor R S m₁ n (A₁, B), glKroneckerTensor R S m₂ n (A₂, B))).val.reindex
        (finCongr (Nat.add_mul m₁ m₂ n)).symm (finCongr (Nat.add_mul m₁ m₂ n)).symm := by
  dsimp only [leftDistribPermGL]
  rw [equivPermGL_conj_val]
  change (matExternalTensor (m₁ + m₂) n
        ((Matrix.fromBlocks A₁.val 0 0 A₂.val).reindex finSumFinEquiv finSumFinEquiv) B.val).reindex
      (leftDistribPermEquiv m₁ m₂ n) (leftDistribPermEquiv m₁ m₂ n) =
    ((Matrix.fromBlocks (matExternalTensor m₁ n A₁.val B.val) 0 0
        (matExternalTensor m₂ n A₂.val B.val)).reindex finSumFinEquiv finSumFinEquiv).reindex
      (finCongr (Nat.add_mul m₁ m₂ n)).symm (finCongr (Nat.add_mul m₁ m₂ n)).symm
  ext u v
  obtain ⟨su, rfl⟩ :=
    (finSumFinEquiv.trans (finCongr (Nat.add_mul m₁ m₂ n)).symm).surjective u
  obtain ⟨sv, rfl⟩ :=
    (finSumFinEquiv.trans (finCongr (Nat.add_mul m₁ m₂ n)).symm).surjective v
  rcases su with u₁ | u₂
  · obtain ⟨⟨i₁, k₁⟩, rfl⟩ := finProdFinEquiv.surjective u₁
    rcases sv with v₁ | v₂
    · obtain ⟨⟨j₁, l₁⟩, rfl⟩ := finProdFinEquiv.surjective v₁
      simp [leftDistribPermEquiv, matExternalTensor, Equiv.sumProdDistrib]
    · obtain ⟨⟨j₂, l₂⟩, rfl⟩ := finProdFinEquiv.surjective v₂
      simp [leftDistribPermEquiv, matExternalTensor, Equiv.sumProdDistrib]
  · obtain ⟨⟨i₂, k₂⟩, rfl⟩ := finProdFinEquiv.surjective u₂
    rcases sv with v₁ | v₂
    · obtain ⟨⟨j₁, l₁⟩, rfl⟩ := finProdFinEquiv.surjective v₁
      simp [leftDistribPermEquiv, matExternalTensor, Equiv.sumProdDistrib]
    · obtain ⟨⟨j₂, l₂⟩, rfl⟩ := finProdFinEquiv.surjective v₂
      simp [leftDistribPermEquiv, matExternalTensor, Equiv.sumProdDistrib]

/-- Index permutation on $\mathrm{Fin}(m(n_1 + n_2))$ transporting $A \otimes (B_1 \oplus B_2)$ to
$(A \otimes B_1) \oplus (A \otimes B_2)$. -/
def rightDistribPermEquiv (m n₁ n₂ : ℕ) : Equiv.Perm (Fin (m * (n₁ + n₂))) :=
  finProdFinEquiv.symm.trans
    ((((Equiv.refl (Fin m)).prodCongr finSumFinEquiv.symm).trans
      (Equiv.prodSumDistrib (Fin m) (Fin n₁) (Fin n₂))).trans
      ((finProdFinEquiv.sumCongr finProdFinEquiv).trans
        (finSumFinEquiv.trans (finCongr (Nat.mul_add m n₁ n₂)).symm)))

/-- Invertible permutation matrix $P^{\mathrm{R}}_{m, n_1, n_2} \in \mathrm{GL}_{m(n_1 + n_2)}(T)$
conjugating $A \otimes (B_1 \oplus B_2)$ to $(A \otimes B_1) \oplus (A \otimes B_2)$. -/
def rightDistribPermGL (T : Type*) [CommRing T] (m n₁ n₂ : ℕ) :
    Matrix.GeneralLinearGroup (Fin (m * (n₁ + n₂))) T :=
  equivPermGL T (rightDistribPermEquiv m n₁ n₂)

/-- **Right Block-Sum Distributivity of `glKroneckerTensor` up to Permutation Conjugation**
(Loday 1976, §2.1.3): $(P^{\mathrm{R}})^{-1} (A \otimes (B_1 \oplus B_2)) P^{\mathrm{R}} =
(A \otimes B_1) \oplus (A \otimes B_2)$. -/
theorem glKroneckerTensor_blockSum_right {R S : Type*} [CommRing R] [CommRing S] {m n₁ n₂ : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) R)
    (B₁ : Matrix.GeneralLinearGroup (Fin n₁) S) (B₂ : Matrix.GeneralLinearGroup (Fin n₂) S) :
    ((rightDistribPermGL (R ⊗[ℤ] S) m n₁ n₂)⁻¹ *
        glKroneckerTensor R S m (n₁ + n₂) (A, glBlockDiagSum n₁ n₂ (B₁, B₂)) *
        rightDistribPermGL (R ⊗[ℤ] S) m n₁ n₂).val =
      (glBlockDiagSum (m * n₁) (m * n₂)
        (glKroneckerTensor R S m n₁ (A, B₁), glKroneckerTensor R S m n₂ (A, B₂))).val.reindex
        (finCongr (Nat.mul_add m n₁ n₂)).symm (finCongr (Nat.mul_add m n₁ n₂)).symm := by
  dsimp only [rightDistribPermGL]
  rw [equivPermGL_conj_val]
  change (matExternalTensor m (n₁ + n₂) A.val
        ((Matrix.fromBlocks B₁.val 0 0 B₂.val).reindex finSumFinEquiv finSumFinEquiv)).reindex
      (rightDistribPermEquiv m n₁ n₂) (rightDistribPermEquiv m n₁ n₂) =
    ((Matrix.fromBlocks (matExternalTensor m n₁ A.val B₁.val) 0 0
        (matExternalTensor m n₂ A.val B₂.val)).reindex finSumFinEquiv finSumFinEquiv).reindex
      (finCongr (Nat.mul_add m n₁ n₂)).symm (finCongr (Nat.mul_add m n₁ n₂)).symm
  ext u v
  obtain ⟨su, rfl⟩ :=
    (finSumFinEquiv.trans (finCongr (Nat.mul_add m n₁ n₂)).symm).surjective u
  obtain ⟨sv, rfl⟩ :=
    (finSumFinEquiv.trans (finCongr (Nat.mul_add m n₁ n₂)).symm).surjective v
  rcases su with u₁ | u₂
  · obtain ⟨⟨i₁, k₁⟩, rfl⟩ := finProdFinEquiv.surjective u₁
    rcases sv with v₁ | v₂
    · obtain ⟨⟨j₁, l₁⟩, rfl⟩ := finProdFinEquiv.surjective v₁
      simp [rightDistribPermEquiv, matExternalTensor, Equiv.prodSumDistrib]
    · obtain ⟨⟨j₂, l₂⟩, rfl⟩ := finProdFinEquiv.surjective v₂
      simp [rightDistribPermEquiv, matExternalTensor, Equiv.prodSumDistrib]
  · obtain ⟨⟨i₂, k₂⟩, rfl⟩ := finProdFinEquiv.surjective u₂
    rcases sv with v₁ | v₂
    · obtain ⟨⟨j₁, l₁⟩, rfl⟩ := finProdFinEquiv.surjective v₁
      simp [rightDistribPermEquiv, matExternalTensor, Equiv.prodSumDistrib]
    · obtain ⟨⟨j₂, l₂⟩, rfl⟩ := finProdFinEquiv.surjective v₂
      simp [rightDistribPermEquiv, matExternalTensor, Equiv.prodSumDistrib]

/-- Tensor-factor swap permutation on $\mathrm{Fin}(mn)$ transporting $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ to $\mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
def tensorSwapPermEquiv (m n : ℕ) : Equiv.Perm (Fin (m * n)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodComm (Fin m) (Fin n)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))))

/-- Invertible permutation matrix $P^{\mathrm{swap}}_{m, n} \in \mathrm{GL}_{mn}(T)$ exchanging the
two Kronecker tensor factors. -/
def tensorSwapPermGL (T : Type*) [CommRing T] (m n : ℕ) :
    Matrix.GeneralLinearGroup (Fin (m * n)) T :=
  equivPermGL T (tensorSwapPermEquiv m n)

/-- **Internal Kronecker Swap Conjugacy** (Loday 1976, Lemme 2.1.5):
conjugating $A \otimes_R B$ by `tensorSwapPermGL R m n` yields $B \otimes_R A$. -/
theorem glInternalTensor_conj_swap {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) R) (B : Matrix.GeneralLinearGroup (Fin n) R) :
    ((tensorSwapPermGL R m n)⁻¹ * glInternalTensor R m n (A, B) * tensorSwapPermGL R m n).val =
      (glInternalTensor R n m (B, A)).val.reindex
        (finCongr (Nat.mul_comm n m)) (finCongr (Nat.mul_comm n m)) := by
  dsimp only [tensorSwapPermGL]
  rw [equivPermGL_conj_val]
  change (matInternalTensor m n A.val B.val).reindex
      (tensorSwapPermEquiv m n) (tensorSwapPermEquiv m n) =
    (matInternalTensor n m B.val A.val).reindex
      (finCongr (Nat.mul_comm n m)) (finCongr (Nat.mul_comm n m))
  ext u v
  obtain ⟨⟨k, i⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))).surjective u
  obtain ⟨⟨l, j⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))).surjective v
  simp [tensorSwapPermEquiv, matInternalTensor, Equiv.prodComm, mul_comm]

/-- **External Kronecker Swap Conjugacy** (Loday 1976, Lemme 2.1.5):
transporting along $\tau_{R,S} : R \otimes_{\mathbb{Z}} S \simeq S \otimes_{\mathbb{Z}} R$ and
conjugating by `tensorSwapPermGL (S ⊗[ℤ] R) m n` transforms $A \otimes B$ into $B \otimes A$. -/
theorem glKroneckerTensor_conj_swap {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) R) (B : Matrix.GeneralLinearGroup (Fin n) S) :
    ((tensorSwapPermGL (S ⊗[ℤ] R) m n)⁻¹ *
        Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.comm ℤ R S).toRingHom
          (glKroneckerTensor R S m n (A, B)) *
        tensorSwapPermGL (S ⊗[ℤ] R) m n).val =
      (glKroneckerTensor S R n m (B, A)).val.reindex
        (finCongr (Nat.mul_comm n m)) (finCongr (Nat.mul_comm n m)) := by
  dsimp only [tensorSwapPermGL]
  rw [equivPermGL_conj_val]
  change ((matExternalTensor m n A.val B.val).map
        (Algebra.TensorProduct.comm ℤ R S).toRingHom).reindex
      (tensorSwapPermEquiv m n) (tensorSwapPermEquiv m n) =
    (matExternalTensor n m B.val A.val).reindex
      (finCongr (Nat.mul_comm n m)) (finCongr (Nat.mul_comm n m))
  ext u v
  obtain ⟨⟨k, i⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))).surjective u
  obtain ⟨⟨l, j⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))).surjective v
  simp [tensorSwapPermEquiv, matExternalTensor, Equiv.prodComm]

/-- Associator index permutation on $\mathrm{Fin}((mn)p)$ transporting
$(\mathrm{Fin}\,m \times \mathrm{Fin}\,n) \times \mathrm{Fin}\,p$ to
$\mathrm{Fin}\,m \times (\mathrm{Fin}\,n \times \mathrm{Fin}\,p)$. -/
def assocPermEquiv (m n p : ℕ) : Equiv.Perm (Fin (m * n * p)) :=
  finProdFinEquiv.symm.trans
    (((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin p))).trans
      (Equiv.prodAssoc (Fin m) (Fin n) (Fin p))).trans
      (((Equiv.refl (Fin m)).prodCongr finProdFinEquiv).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_assoc m n p)).symm)))

/-- Invertible associator permutation matrix $P^{\mathrm{assoc}}_{m,n,p} \in
\mathrm{GL}_{(mn)p}(T)$ conjugating $(A \otimes_T B) \otimes_T C$ to $A \otimes_T (B \otimes_T C)$.
-/
def assocPermGL (T : Type*) [CommRing T] (m n p : ℕ) :
    Matrix.GeneralLinearGroup (Fin (m * n * p)) T :=
  equivPermGL T (assocPermEquiv m n p)

/-- **Associativity of `glInternalTensor` up to Permutation Conjugation** (Loday 1976, Prop 2.1.8):
$(P^{\mathrm{assoc}})^{-1} ((A \otimes_R B) \otimes_R C) P^{\mathrm{assoc}} =
A \otimes_R (B \otimes_R C)$. -/
theorem glInternalTensor_conj_assoc {R : Type*} [CommRing R] {m n p : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) R) (B : Matrix.GeneralLinearGroup (Fin n) R)
    (C : Matrix.GeneralLinearGroup (Fin p) R) :
    ((assocPermGL R m n p)⁻¹ *
        glInternalTensor R (m * n) p (glInternalTensor R m n (A, B), C) *
        assocPermGL R m n p).val =
      (glInternalTensor R m (n * p) (A, glInternalTensor R n p (B, C))).val.reindex
        (finCongr (Nat.mul_assoc m n p)).symm (finCongr (Nat.mul_assoc m n p)).symm := by
  dsimp only [assocPermGL]
  rw [equivPermGL_conj_val]
  change (matInternalTensor (m * n) p (matInternalTensor m n A.val B.val) C.val).reindex
      (assocPermEquiv m n p) (assocPermEquiv m n p) =
    (matInternalTensor m (n * p) A.val (matInternalTensor n p B.val C.val)).reindex
      (finCongr (Nat.mul_assoc m n p)).symm (finCongr (Nat.mul_assoc m n p)).symm
  ext u v
  obtain ⟨⟨i, qr⟩, rfl⟩ :=
    (finProdFinEquiv.trans (finCongr (Nat.mul_assoc m n p)).symm).surjective u
  obtain ⟨⟨j, ls⟩, rfl⟩ :=
    (finProdFinEquiv.trans (finCongr (Nat.mul_assoc m n p)).symm).surjective v
  obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective qr
  obtain ⟨⟨l, s⟩, rfl⟩ := finProdFinEquiv.surjective ls
  simp [assocPermEquiv, matInternalTensor, mul_assoc]

/-- Rank-$1$ scalar compatibility: on $\mathrm{GL}_1(R)$, `glInternalTensor R 1 1` sends scalar
units $(u, v) \in R^\times \times R^\times$ to the product scalar $uv \in \mathrm{GL}_1(R)$. -/
theorem glInternalTensor_rankOne_scalar {R : Type*} [CommRing R] (u v : Rˣ) :
    glInternalTensor R 1 1
        (Matrix.GeneralLinearGroup.scalar (Fin 1) u,
          Matrix.GeneralLinearGroup.scalar (Fin 1) v) =
      Matrix.GeneralLinearGroup.scalar (Fin 1) (u * v) := by
  apply Units.ext
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  change matInternalTensor 1 1
      (Matrix.GeneralLinearGroup.scalar (Fin 1) u).val
      (Matrix.GeneralLinearGroup.scalar (Fin 1) v).val
      (finProdFinEquiv (0, 0)) (finProdFinEquiv (0, 0)) =
    (Matrix.GeneralLinearGroup.scalar (Fin 1) (u * v)).val 0 0
  rw [matInternalTensor_entry]
  simp

/-! ### 3. Elementary Subgroups, Block Off-Diagonal Shears, and Steinberg Tensor Commutators -/

/-- Elementary transvection $e_{ij}(c) = I_m + c E_{ij} \in \mathrm{GL}_m(R)$ for $i \ne j$. -/
def glTransvection {R : Type*} [CommRing R] {m : ℕ} (i j : Fin m) (hij : i ≠ j) (c : R) :
    Matrix.GeneralLinearGroup (Fin m) R where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
    Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel,
    Matrix.transvection_zero]

theorem glTransvection_mul_same {R : Type*} [CommRing R] {m : ℕ}
    (i j : Fin m) (hij : i ≠ j) (c d : R) :
    glTransvection i j hij c * glTransvection i j hij d = glTransvection i j hij (c + d) :=
  Units.ext (Matrix.transvection_mul_transvection_same i j hij c d)

theorem glTransvection_zero_eq_one {R : Type*} [CommRing R] {m : ℕ}
    (i j : Fin m) (hij : i ≠ j) :
    glTransvection i j hij (0 : R) = 1 :=
  Units.ext (Matrix.transvection_zero i j)

/-- Elementary subgroup $E_m(R) \le \mathrm{GL}_m(R)$ generated by all transvections $e_{ij}(c)$
($i \ne j$). -/
def elementaryGLSubgroup (m : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) R) :=
  Subgroup.closure {g | ∃ (i j : Fin m) (hij : i ≠ j) (c : R), glTransvection i j hij c = g}

theorem glTransvection_mem_elementary {R : Type*} [CommRing R] {m : ℕ}
    (i j : Fin m) (hij : i ≠ j) (c : R) :
    glTransvection i j hij c ∈ elementaryGLSubgroup m R :=
  Subgroup.subset_closure ⟨i, j, hij, c, rfl⟩

private theorem matrix_commutator_nilpotent {A : Type*} [Ring A] (X Y Z : A)
    (hXX : X * X = 0) (hYY : Y * Y = 0) (hYX : Y * X = 0)
    (hXY : X * Y = Z) (hZX : Z * X = 0) (hZY : Z * Y = 0) :
    (1 + X) * (1 + Y) * (1 + (-X)) * (1 + (-Y)) = 1 + Z := by
  have h12 : (1 + X) * (1 + Y) = 1 + X + Y + Z := by
    simp only [add_mul, mul_add, one_mul, mul_one, hXY]
    abel
  have h123 : (1 + X + Y + Z) * (1 + (-X)) = 1 + Y + Z := by
    simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, hXX, hYX, hZX, add_zero]
    abel
  have h1234 : (1 + Y + Z) * (1 + (-Y)) = 1 + Z := by
    simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, hYY, hZY, add_zero]
    abel
  rw [h12, h123, h1234]

/-- **Steinberg Commutator Relation**: for pairwise distinct $i, j, k \in \mathrm{Fin}\,m$,
$[e_{ij}(a), e_{jk}(b)] = e_{ik}(ab)$. -/
theorem glTransvection_comm_steinberg {R : Type*} [CommRing R] {m : ℕ}
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅glTransvection i j hij a, glTransvection j k hjk b⁆ = glTransvection i k hik (a * b) := by
  apply Units.ext
  change (1 + Matrix.single i j a) * (1 + Matrix.single j k b) *
      (1 + Matrix.single i j (-a)) * (1 + Matrix.single j k (-b)) =
    1 + Matrix.single i k (a * b)
  rw [← Matrix.single_neg, ← Matrix.single_neg]
  exact matrix_commutator_nilpotent
    (Matrix.single i j a) (Matrix.single j k b) (Matrix.single i k (a * b))
    (Matrix.single_mul_single_of_ne a i j i hij.symm a)
    (Matrix.single_mul_single_of_ne b j k j hjk.symm b)
    (Matrix.single_mul_single_of_ne b j k i hik.symm a)
    (Matrix.single_mul_single_same a i j k b)
    (Matrix.single_mul_single_of_ne (a * b) i k i hik.symm a)
    (Matrix.single_mul_single_of_ne (a * b) i k j hjk.symm b)

private theorem single_kronecker_mul_of_ne {T : Type*} [CommRing T] {m n : ℕ}
    {p q r s : Fin m} (hqr : q ≠ r) (M N : Matrix (Fin n) (Fin n) T) :
    ((Matrix.single p q (1 : T) ⊗ₖ M).reindex finProdFinEquiv finProdFinEquiv) *
        ((Matrix.single r s (1 : T) ⊗ₖ N).reindex finProdFinEquiv finProdFinEquiv) = 0 := by
  rw [reindex_equiv_mul, ← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_of_ne (1 : T) p q r hqr (1 : T), Matrix.zero_kronecker]
  rfl

private theorem single_kronecker_neg {T : Type*} [CommRing T] {m n : ℕ}
    (i k : Fin m) (M : Matrix (Fin n) (Fin n) T) :
    (Matrix.single i k (1 : T) ⊗ₖ (-M)).reindex finProdFinEquiv finProdFinEquiv =
      -((Matrix.single i k (1 : T) ⊗ₖ M).reindex finProdFinEquiv finProdFinEquiv) := by
  ext u v
  obtain ⟨⟨p, r⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective v
  simp

private theorem blockOffDiag_mul_neg {T : Type*} [CommRing T] {m n : ℕ}
    {i k : Fin m} (hik : i ≠ k) (M : Matrix (Fin n) (Fin n) T) :
    (1 + (Matrix.single i k (1 : T) ⊗ₖ M).reindex finProdFinEquiv finProdFinEquiv) *
        (1 + (Matrix.single i k (1 : T) ⊗ₖ (-M)).reindex finProdFinEquiv finProdFinEquiv) = 1 := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    single_kronecker_mul_of_ne hik.symm]
  rw [single_kronecker_neg]
  abel

/-- Block off-diagonal shear $U_{i,k}(M) = I_{mn} + E_{ik} \otimes M \in \mathrm{GL}_{mn}(T)$ for
$i \ne k \in \mathrm{Fin}\,m$ and any $M \in M_n(T)$. -/
def blockOffDiagGL {T : Type*} [CommRing T] {m n : ℕ} (i k : Fin m) (hik : i ≠ k)
    (M : Matrix (Fin n) (Fin n) T) : Matrix.GeneralLinearGroup (Fin (m * n)) T where
  val := 1 + (Matrix.single i k (1 : T) ⊗ₖ M).reindex finProdFinEquiv finProdFinEquiv
  inv := 1 + (Matrix.single i k (1 : T) ⊗ₖ (-M)).reindex finProdFinEquiv finProdFinEquiv
  val_inv := blockOffDiag_mul_neg hik M
  inv_val := by simpa only [neg_neg] using blockOffDiag_mul_neg hik (-M)

private theorem nilpotent_sum_unit_mem {α T : Type*} [CommRing T] {K : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin K) T))
    (N : α → Matrix (Fin K) (Fin K) T)
    (hzero : ∀ a b : α, N a * N b = 0)
    (hmem : ∀ a : α, ∃ g ∈ H, g.val = 1 + N a)
    (s : Finset α) :
    ∃ g ∈ H, g.val = 1 + ∑ a ∈ s, N a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, H.one_mem, by simp⟩
  | insert a t hat ih =>
    obtain ⟨ga, hga, hva⟩ := hmem a
    obtain ⟨gt, hgt, hvt⟩ := ih
    refine ⟨ga * gt, H.mul_mem hga hgt, ?_⟩
    rw [Units.val_mul, hva, hvt, Finset.sum_insert hat]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    have hmul0 : N a * (∑ b ∈ t, N b) = 0 := by
      rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero fun b _ ↦ hzero a b
    rw [hmul0, add_zero]
    abel

/-- Every block off-diagonal shear $U_{i,k}(M)$ ($i \ne k$) belongs to $E_{mn}(T)$ as a product of
commuting elementary transvections $e_{(i,r),(k,s)}(M_{r,s})$. -/
theorem blockOffDiagGL_mem_elem {T : Type*} [CommRing T] {m n : ℕ}
    (i k : Fin m) (hik : i ≠ k) (M : Matrix (Fin n) (Fin n) T) :
    blockOffDiagGL i k hik M ∈ elementaryGLSubgroup (m * n) T := by
  let N : Fin n × Fin n → Matrix (Fin (m * n)) (Fin (m * n)) T :=
    fun p ↦ Matrix.single (finProdFinEquiv (i, p.1)) (finProdFinEquiv (k, p.2)) (M p.1 p.2)
  have hzero : ∀ p q : Fin n × Fin n, N p * N q = 0 := fun p q ↦
    Matrix.single_mul_single_of_ne (M p.1 p.2) _ _ _
      (fun h ↦ hik.symm (congrArg Prod.fst (finProdFinEquiv.injective h))) (M q.1 q.2)
  have hmem : ∀ p : Fin n × Fin n,
      ∃ g ∈ elementaryGLSubgroup (m * n) T, g.val = 1 + N p := fun p ↦ by
    have huv : finProdFinEquiv (i, p.1) ≠ finProdFinEquiv (k, p.2) :=
      fun h ↦ hik (congrArg Prod.fst (finProdFinEquiv.injective h))
    exact ⟨glTransvection _ _ huv (M p.1 p.2),
      glTransvection_mem_elementary _ _ huv (M p.1 p.2), rfl⟩
  obtain ⟨g, hg, hgv⟩ := nilpotent_sum_unit_mem (elementaryGLSubgroup (m * n) T) N hzero hmem
    Finset.univ
  have heq : blockOffDiagGL i k hik M = g := by
    apply Units.ext
    rw [hgv]
    dsimp only [blockOffDiagGL, N]
    congr 1
    ext u v
    obtain ⟨⟨ia, ra⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨kb, sb⟩, rfl⟩ := finProdFinEquiv.surjective v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply,
      Matrix.kronecker_apply, Matrix.sum_apply, Matrix.single]
    rw [Finset.sum_eq_single (ra, sb)]
    · by_cases h1 : i = ia ∧ k = kb
      · rcases h1 with ⟨rfl, rfl⟩
        simp
      · simp [h1]
    · intro p _ hp
      have hp_ne : ¬ (p.1 = ra ∧ p.2 = sb) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      by_cases h1 : i = ia
      · by_cases h2 : p.1 = ra
        · have h3 : p.2 ≠ sb := fun h3 ↦ hp_ne ⟨h2, h3⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    · exact fun habs ↦ absurd (Finset.mem_univ (ra, sb)) habs
  rwa [heq]

/-- **Block Steinberg Commutator Identity** (Loday 1976, Lemme 2.1.6):
for pairwise distinct $i, j, k \in \mathrm{Fin}\,m$ and any $M, N \in M_n(T)$,
$[U_{i,j}(M),\, U_{j,k}(N)] = U_{i,k}(MN)$. -/
theorem blockOffDiagGL_comm {T : Type*} [CommRing T] {m n : ℕ}
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (M N : Matrix (Fin n) (Fin n) T) :
    ⁅blockOffDiagGL i j hij M, blockOffDiagGL j k hjk N⁆ = blockOffDiagGL i k hik (M * N) := by
  let E1 := (Matrix.single i j (1 : T) ⊗ₖ M).reindex finProdFinEquiv finProdFinEquiv
  let E2 := (Matrix.single j k (1 : T) ⊗ₖ N).reindex finProdFinEquiv finProdFinEquiv
  let E3 := (Matrix.single i k (1 : T) ⊗ₖ (M * N)).reindex finProdFinEquiv finProdFinEquiv
  have h12 : E1 * E2 = E3 := by
    dsimp only [E1, E2, E3]
    rw [reindex_equiv_mul, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same, one_mul]
  apply Units.ext
  change (1 + E1) * (1 + E2) *
      (1 + (Matrix.single i j (1 : T) ⊗ₖ (-M)).reindex finProdFinEquiv finProdFinEquiv) *
      (1 + (Matrix.single j k (1 : T) ⊗ₖ (-N)).reindex finProdFinEquiv finProdFinEquiv) =
    1 + E3
  rw [single_kronecker_neg i j M, single_kronecker_neg j k N]
  exact matrix_commutator_nilpotent E1 E2 E3
    (single_kronecker_mul_of_ne hij.symm M M)
    (single_kronecker_mul_of_ne hjk.symm N N)
    (single_kronecker_mul_of_ne hik.symm N M)
    h12
    (single_kronecker_mul_of_ne hik.symm (M * N) M)
    (single_kronecker_mul_of_ne hjk.symm (M * N) N)

theorem glKroneckerTensor_transvection_one {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    (i k : Fin m) (hik : i ≠ k) (a : R) :
    glKroneckerTensor R S m n (glTransvection i k hik a, 1) =
      blockOffDiagGL i k hik ((a ⊗ₜ[ℤ] (1 : S)) • (1 : Matrix (Fin n) (Fin n) (R ⊗[ℤ] S))) := by
  apply Units.ext
  ext u v
  obtain ⟨⟨ia, ra⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨kb, sb⟩, rfl⟩ := finProdFinEquiv.surjective v
  change matExternalTensor m n (Matrix.transvection i k a) (1 : Matrix (Fin n) (Fin n) S)
      (finProdFinEquiv (ia, ra)) (finProdFinEquiv (kb, sb)) =
    ((1 : Matrix (Fin (m * n)) (Fin (m * n)) (R ⊗[ℤ] S)) +
      (Matrix.single i k (1 : R ⊗[ℤ] S) ⊗ₖ
        ((a ⊗ₜ[ℤ] (1 : S)) • (1 : Matrix (Fin n) (Fin n) (R ⊗[ℤ] S)))).reindex
        finProdFinEquiv finProdFinEquiv)
      (finProdFinEquiv (ia, ra)) (finProdFinEquiv (kb, sb))
  rw [matExternalTensor_entry]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply, Matrix.kronecker_apply,
    Matrix.smul_apply, smul_eq_mul, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Matrix.single]
  by_cases hr : ra = sb
  · subst hr
    by_cases hi : ia = kb
    · subst hi
      have hnot : ¬ (i = ia ∧ k = ia) := fun ⟨h1, h2⟩ ↦ hik (h1.trans h2.symm)
      simp [hnot, Algebra.TensorProduct.one_def]
    · by_cases hik_ab : i = ia ∧ k = kb
      · rcases hik_ab with ⟨rfl, rfl⟩
        simp [hi]
      · simp [hi, hik_ab]
  · simp [hr]

/-- **Preservation of Elementary Subgroups under `glKroneckerTensor`** (Loday 1976, §2.1.6):
for all $A \in E_m(R)$ and $B \in E_n(S)$, $A \otimes B \in E_{mn}(R \otimes_{\mathbb{Z}} S)$. -/
theorem glKroneckerTensor_elem_mem_elem {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin m) R} {B : Matrix.GeneralLinearGroup (Fin n) S}
    (hA : A ∈ elementaryGLSubgroup m R) (hB : B ∈ elementaryGLSubgroup n S) :
    glKroneckerTensor R S m n (A, B) ∈ elementaryGLSubgroup (m * n) (R ⊗[ℤ] S) := by
  have hsplit : glKroneckerTensor R S m n (A, B) =
      glKroneckerTensor R S m n (A, 1) * glKroneckerTensor R S m n (1, B) := by
    rw [← map_mul]
    simp
  have hleft : elementaryGLSubgroup m R ≤
      (elementaryGLSubgroup (m * n) (R ⊗[ℤ] S)).comap
        ((glKroneckerTensor R S m n).comp (MonoidHom.inl _ _)) := by
    rw [elementaryGLSubgroup, Subgroup.closure_le]
    rintro _ ⟨i, k, hik, a, rfl⟩
    change glKroneckerTensor R S m n (glTransvection i k hik a, 1) ∈
      elementaryGLSubgroup (m * n) (R ⊗[ℤ] S)
    rw [glKroneckerTensor_transvection_one]
    exact blockOffDiagGL_mem_elem i k hik _
  have hright : elementaryGLSubgroup n S ≤
      (elementaryGLSubgroup (m * n) (R ⊗[ℤ] S)).comap
        ((glKroneckerTensor R S m n).comp (MonoidHom.inr _ _)) := by
    rw [elementaryGLSubgroup, Subgroup.closure_le]
    rintro _ ⟨r, s, hrs, b, rfl⟩
    change glKroneckerTensor R S m n (1, glTransvection r s hrs b) ∈
      elementaryGLSubgroup (m * n) (R ⊗[ℤ] S)
    let N : Fin m → Matrix (Fin (m * n)) (Fin (m * n)) (R ⊗[ℤ] S) :=
      fun i ↦ Matrix.single (finProdFinEquiv (i, r)) (finProdFinEquiv (i, s)) ((1 : R) ⊗ₜ[ℤ] b)
    have hzero : ∀ i j : Fin m, N i * N j = 0 := fun i j ↦ by
      refine Matrix.single_mul_single_of_ne ((1 : R) ⊗ₜ[ℤ] b) _ _ _ (fun h ↦ ?_) ((1 : R) ⊗ₜ[ℤ] b)
      have hp := finProdFinEquiv.injective h
      by_cases hij : i = j
      · exact hrs (congrArg Prod.snd hp).symm
      · exact hij (congrArg Prod.fst hp)
    have hmem : ∀ i : Fin m,
        ∃ g ∈ elementaryGLSubgroup (m * n) (R ⊗[ℤ] S), g.val = 1 + N i := fun i ↦ by
      have huv : finProdFinEquiv (i, r) ≠ finProdFinEquiv (i, s) :=
        fun h ↦ hrs (congrArg Prod.snd (finProdFinEquiv.injective h))
      exact ⟨glTransvection _ _ huv ((1 : R) ⊗ₜ[ℤ] b),
        glTransvection_mem_elementary _ _ huv ((1 : R) ⊗ₜ[ℤ] b), rfl⟩
    obtain ⟨g, hg, hgv⟩ := nilpotent_sum_unit_mem
      (elementaryGLSubgroup (m * n) (R ⊗[ℤ] S)) N hzero hmem Finset.univ
    have heq : glKroneckerTensor R S m n (1, glTransvection r s hrs b) = g := by
      apply Units.ext
      rw [hgv]
      ext u v
      obtain ⟨⟨ia, ra⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨⟨kb, sb⟩, rfl⟩ := finProdFinEquiv.surjective v
      change matExternalTensor m n (1 : Matrix (Fin m) (Fin m) R) (Matrix.transvection r s b)
          (finProdFinEquiv (ia, ra)) (finProdFinEquiv (kb, sb)) =
        ((1 : Matrix (Fin (m * n)) (Fin (m * n)) (R ⊗[ℤ] S)) + ∑ i : Fin m, N i)
          (finProdFinEquiv (ia, ra)) (finProdFinEquiv (kb, sb))
      rw [matExternalTensor_entry]
      simp only [N, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply,
        Matrix.single, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
      rw [Finset.sum_eq_single ia]
      · by_cases hi : ia = kb
        · subst hi
          by_cases hr_eq : ra = sb
          · subst hr_eq
            have hnot : ¬ (r = ra ∧ s = ra) := fun ⟨h1, h2⟩ ↦ hrs (h1.trans h2.symm)
            simp [hnot, Algebra.TensorProduct.one_def]
          · by_cases hrs_eq : r = ra ∧ s = sb
            · rcases hrs_eq with ⟨rfl, rfl⟩
              simp [hr_eq]
            · simp [hr_eq, hrs_eq]
        · simp [hi]
      · intro i _ hne
        simp [hne]
      · exact fun habs ↦ absurd (Finset.mem_univ ia) habs
    rwa [heq]
  rw [hsplit]
  exact Subgroup.mul_mem _ (hleft hA) (hright hB)

/-- **Reduced Smash-Factor Steinberg Commutator Factorization** (Loday 1976, Lemme 2.1.6):
for $m \ge 3$, every elementary transvection $e_{ik}(a) \in E_m(R)$ and *arbitrary*
$B \in \mathrm{GL}_n(S)$ satisfy
$$(e_{ik}(a) \otimes B)(I_m \otimes B)^{-1} \in
  [E_{mn}(R \otimes_{\mathbb{Z}} S),\, E_{mn}(R \otimes_{\mathbb{Z}} S)],$$
witnessing that the reduced Loday pairing kills $E_m(R) \times \mathrm{GL}_n(S)$ in homology. -/
theorem glKroneckerTensor_reduced_elem_comm {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    (hm : 3 ≤ m) (i k : Fin m) (hik : i ≠ k) (a : R)
    (B : Matrix.GeneralLinearGroup (Fin n) S) :
    glKroneckerTensor R S m n (glTransvection i k hik a, B) *
        (glKroneckerTensor R S m n (1, B))⁻¹ ∈
      ⁅elementaryGLSubgroup (m * n) (R ⊗[ℤ] S),
        elementaryGLSubgroup (m * n) (R ⊗[ℤ] S)⁆ := by
  have hred : glKroneckerTensor R S m n (glTransvection i k hik a, B) *
      (glKroneckerTensor R S m n (1, B))⁻¹ =
      glKroneckerTensor R S m n (glTransvection i k hik a, 1) := by
    rw [← map_inv, ← map_mul]
    simp
  rw [hred, glKroneckerTensor_transvection_one]
  have hcard : ({i, k} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
    have hc : ({i, k} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, _, hjik⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hij : i ≠ j := fun h ↦ hjik (h ▸ Finset.mem_insert_self i {k})
  have hjk : j ≠ k :=
    fun h ↦ hjik (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))
  let MB : Matrix (Fin n) (Fin n) (R ⊗[ℤ] S) := B.val.map fun s ↦ a ⊗ₜ[ℤ] s
  let MBinv : Matrix (Fin n) (Fin n) (R ⊗[ℤ] S) :=
    (↑B⁻¹ : Matrix (Fin n) (Fin n) S).map fun s ↦ (1 : R) ⊗ₜ[ℤ] s
  have hprod_B : MB * MBinv = (a ⊗ₜ[ℤ] (1 : S)) • (1 : Matrix (Fin n) (Fin n) (R ⊗[ℤ] S)) := by
    ext r s
    simp only [MB, MBinv, Matrix.mul_apply, Matrix.map_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← TensorProduct.tmul_sum]
    have hmul_rs : (∑ w : Fin n, B.val r w * (↑B⁻¹ : Matrix (Fin n) (Fin n) S) w s) =
        (1 : Matrix (Fin n) (Fin n) S) r s := by
      rw [← Matrix.mul_apply, B.mul_inv]
    rw [hmul_rs]
    by_cases hrs : r = s
    · subst hrs
      simp
    · simp [hrs]
  rw [← hprod_B, ← blockOffDiagGL_comm hij hjk hik MB MBinv]
  exact Subgroup.commutator_mem_commutator (blockOffDiagGL_mem_elem i j hij MB)
    (blockOffDiagGL_mem_elem j k hjk MBinv)

/-! ### 4. Graded-Commutative Loday Cup Product and Mod-`r^m` Bockstein Compatibility -/

/-- Canonical additive-group degree cast $A_m \simeq_+ A_n$ along $m = n$. -/
@[expose]
def degCastAddGroup (A : ℕ → Type u) [∀ q, AddCommGroup (A q)] {m n : ℕ} (h : m = n) :
    A m ≃+ A n :=
  h ▸ AddEquiv.refl (A m)

theorem degCastAddGroup_rfl (A : ℕ → Type u) [∀ q, AddCommGroup (A q)] {m : ℕ} (x : A m) :
    degCastAddGroup A rfl x = x := rfl

theorem degCastAddGroup_cancel (A : ℕ → Type u) [∀ q, AddCommGroup (A q)] {m n : ℕ}
    (h : m = n) (x : A n) :
    degCastAddGroup A h (degCastAddGroup A h.symm x) = x := by
  subst h
  rfl

/-- Bilinear $\mathbb{N}$-graded Loday cup-product pairing
$\cup_{p, q} : K_p(R) \to_+ K_q(S) \to_+ K_{p+q}(R \otimes_{\mathbb{Z}} S)$. -/
structure LodayCupPairing (KR : ℕ → Type u) (KS : ℕ → Type v) (KRS : ℕ → Type w)
    [∀ p, AddCommGroup (KR p)] [∀ q, AddCommGroup (KS q)] [∀ n, AddCommGroup (KRS n)] where
  /-- Bilinear cup product $\cup_{p,q} : K_p(R) \to_+ K_q(S) \to_+ K_{p+q}(R \otimes S)$. -/
  cup : ∀ p q : ℕ, KR p →+ KS q →+ KRS (p + q)

/-- Internal $\mathbb{N}$-graded cup algebra on $K_*(R)$ for a commutative ring $R$, carrying a
degree-$0$ identity class $1_0 \in K_0(R)$ and bilinear cup products $\cup_{p,q}$. -/
structure GradedCupAlgebra (K : ℕ → Type u) [∀ p, AddCommGroup (K p)] where
  /-- Degree-$0$ multiplicative identity class $1_0 \in K_0(R)$. -/
  unitZero : K 0
  /-- Internal bilinear cup product $\cup_{p,q} : K_p(R) \to_+ K_q(R) \to_+ K_{p+q}(R)$. -/
  cup : ∀ p q : ℕ, K p →+ K q →+ K (p + q)

/-- Underlying `LodayCupPairing` of a `GradedCupAlgebra`. -/
def GradedCupAlgebra.toPairing {K : ℕ → Type u} [∀ p, AddCommGroup (K p)]
    (A : GradedCupAlgebra K) : LodayCupPairing K K K where
  cup := A.cup

/-- **Koszul Graded Commutativity** (Loday 1976, Théorème 2.1.11):
$x \cup y = (-1)^{pq} (y \cup x)$ for all $x \in K_p(R)$ and $y \in K_q(R)$. -/
@[expose] def IsKoszulGradedComm {K : ℕ → Type u} [∀ p, AddCommGroup (K p)]
    (A : GradedCupAlgebra K) : Prop :=
  ∀ (p q : ℕ) (x : K p) (y : K q),
    A.cup p q x y = (-1 : ℤ) ^ (p * q) • degCastAddGroup K (Nat.add_comm q p) (A.cup q p y x)

/-- Two-sided unitality and graded associativity $(x \cup y) \cup z = x \cup (y \cup z)$. -/
@[expose] def IsGradedUnitalAssoc {K : ℕ → Type u} [∀ p, AddCommGroup (K p)]
    (A : GradedCupAlgebra K) : Prop :=
  (∀ (q : ℕ) (x : K q), A.cup 0 q A.unitZero x = degCastAddGroup K (Nat.zero_add q).symm x) ∧
    (∀ (p : ℕ) (x : K p), A.cup p 0 x A.unitZero = degCastAddGroup K (Nat.add_zero p).symm x) ∧
    ∀ (p q r : ℕ) (x : K p) (y : K q) (z : K r),
      degCastAddGroup K (Nat.add_assoc p q r) (A.cup (p + q) r (A.cup p q x y) z) =
        A.cup p (q + r) x (A.cup q r y z)

/-- Whenever $p$ or $q$ is even, Koszul graded commutativity reduces to strict commutativity
$x \cup y = y \cup x$. -/
theorem cup_comm_of_even_mul {K : ℕ → Type u} [∀ p, AddCommGroup (K p)]
    {A : GradedCupAlgebra K} (hcomm : IsKoszulGradedComm A) {p q : ℕ}
    (heven : Even (p * q)) (x : K p) (y : K q) :
    A.cup p q x y = degCastAddGroup K (Nat.add_comm q p) (A.cup q p y x) := by
  rw [hcomm p q x y, heven.neg_one_pow, one_smul]

/-- Whenever both $p$ and $q$ are odd, $x \cup y = -(y \cup x)$ (graded skew-symmetry). -/
theorem cup_anticomm_of_odd {K : ℕ → Type u} [∀ p, AddCommGroup (K p)]
    {A : GradedCupAlgebra K} (hcomm : IsKoszulGradedComm A) {p q : ℕ}
    (hp : Odd p) (hq : Odd q) (x : K p) (y : K q) :
    A.cup p q x y = -(degCastAddGroup K (Nat.add_comm q p) (A.cup q p y x)) := by
  rw [hcomm p q x y, (hp.mul hq).neg_one_pow, neg_one_smul]

/-- **Odd-Degree Cup Squares Are $2$-Torsion** (Loday 1976, Corollaire 2.1.11):
for every odd degree $p$ and $x \in K_p(R)$, $2 (x \cup x) = 0$. -/
theorem cup_self_two_torsion_of_odd {K : ℕ → Type u} [∀ p, AddCommGroup (K p)]
    {A : GradedCupAlgebra K} (hcomm : IsKoszulGradedComm A) {p : ℕ}
    (hp : Odd p) (x : K p) :
    (2 : ℤ) • (A.cup p p x x) = 0 := by
  have hanti := cup_anticomm_of_odd hcomm hp hp x x
  have hcast : degCastAddGroup K (Nat.add_comm p p) (A.cup p p x x) = A.cup p p x x := rfl
  rw [hcast] at hanti
  rw [two_zsmul]
  conv_lhs =>
    lhs
    rw [hanti]
  exact neg_add_cancel (A.cup p p x x)

/-- In any graded cup algebra whose degree-$(p+p)$ group has odd-exponent torsion ($m \cdot z = 0$
with `Odd m`, e.g., $K_*(R; \mathbb{Z}/r^k\mathbb{Z})$ for odd prime $r$), every odd-degree class
$x \in K_p$ satisfies $x \cup x = 0$. -/
theorem cup_self_eq_zero_of_odd {K : ℕ → Type u} [∀ p, AddCommGroup (K p)]
    {A : GradedCupAlgebra K} (hcomm : IsKoszulGradedComm A) {p m : ℕ}
    (hp : Odd p) (hm : Odd m) (x : K p) (htors : (m : ℤ) • (A.cup p p x x) = 0) :
    A.cup p p x x = 0 := by
  obtain ⟨k, rfl⟩ := hm
  have h2 := cup_self_two_torsion_of_odd hcomm hp x
  have h2k : ((2 * k : ℕ) : ℤ) • (A.cup p p x x) = 0 := by
    rw [Nat.cast_mul, mul_comm, mul_smul, Nat.cast_two, h2, smul_zero]
  have hsplit : ((2 * k + 1 : ℕ) : ℤ) • (A.cup p p x x) =
      ((2 * k : ℕ) : ℤ) • (A.cup p p x x) + A.cup p p x x := by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  rw [htors, h2k, zero_add] at hsplit
  exact hsplit.symm

/-- Mod-$N$ Bockstein triangle relating integral $K_*(R)$ and mod-$N$ $K_*(R; \mathbb{Z}/N)$ via
reduction $\rho_p : K_p \to K^{\mathrm{mod}}_p$ and Bockstein boundary
$\partial_p : K^{\mathrm{mod}}_{p+1} \to K_p$. -/
structure ModBocksteinTriangle (K KMod : ℕ → Type u)
    [∀ p, AddCommGroup (K p)] [∀ p, AddCommGroup (KMod p)] where
  /-- Modulus $N \in \mathbb{N}$ of the mod-$N$ reduction and Bockstein sequence. -/
  modulus : ℕ
  /-- Degree-$p$ mod-$N$ reduction homomorphism $\rho_p : K_p \to_+ K^{\mathrm{mod}}_p$. -/
  reduce : ∀ p : ℕ, K p →+ KMod p
  /-- Degree-lowering Bockstein boundary $\partial_p : K^{\mathrm{mod}}_{p+1} \to_+ K_p$. -/
  bockstein : ∀ p : ℕ, KMod (p + 1) →+ K p

/-- Exactness of the mod-$N$ Bockstein sequence
$K_{p+1} \xrightarrow{\cdot N} K_{p+1} \xrightarrow{\rho_{p+1}} K^{\mathrm{mod}}_{p+1}
\xrightarrow{\partial_p} K_p \xrightarrow{\cdot N} K_p$. -/
@[expose] def IsExactBocksteinTriangle {K KMod : ℕ → Type u}
    [∀ p, AddCommGroup (K p)] [∀ p, AddCommGroup (KMod p)]
    (T : ModBocksteinTriangle K KMod) : Prop :=
  (∀ (p : ℕ) (x : K p), T.reduce p (T.modulus • x) = 0) ∧
    (∀ (p : ℕ) (y : KMod (p + 1)),
      T.bockstein p y = 0 ↔ ∃ x : K (p + 1), T.reduce (p + 1) x = y) ∧
    ∀ (p : ℕ) (x : K p),
      (∃ y : KMod (p + 1), T.bockstein p y = x) ↔ T.modulus • x = 0

/-- Combined integral and mod-$N$ cup-product bridge pairing $K_*(R)$ with both $K_*(S)$ and
$K_*(S; \mathbb{Z}/N\mathbb{Z})$ across Bockstein triangles on $S$ and $R \otimes_{\mathbb{Z}} S$.
-/
structure BocksteinCupBridge (KR KS KRS KModS KModRS : ℕ → Type u)
    [∀ p, AddCommGroup (KR p)] [∀ q, AddCommGroup (KS q)] [∀ n, AddCommGroup (KRS n)]
    [∀ q, AddCommGroup (KModS q)] [∀ n, AddCommGroup (KModRS n)] where
  /-- Integral Loday cup pairing $K_*(R) \times K_*(S) \to K_*(R \otimes S)$. -/
  intPairing : LodayCupPairing KR KS KRS
  /-- Mod-$N$ Loday cup pairing between $K_*(R)$ and $K^{\mathrm{mod}}_*(S)$. -/
  modPairing : LodayCupPairing KR KModS KModRS
  /-- Mod-$N$ Bockstein triangle on the right factor $(K_*(S), K^{\mathrm{mod}}_*(S))$. -/
  rightTriangle : ModBocksteinTriangle KS KModS
  /-- Mod-$N$ Bockstein triangle on the tensor target $R \otimes_{\mathbb{Z}} S$. -/
  targetTriangle : ModBocksteinTriangle KRS KModRS

/-- **Mod-$N$ Reduction and Signed Bockstein Derivation Compatibility** (Browder 1978, Soulé 1979):
$\rho_{p+q}(x \cup y) = x \cup \rho_q(y)$ and
$\partial_{p+q}(x \cup z) = (-1)^p (x \cup \partial_q(z))$ for $x \in K_p(R)$, $z \in K_{q+1}(S;
\mathbb{Z}/N\mathbb{Z})$. -/
@[expose] def IsBocksteinCupCompatible {KR KS KRS KModS KModRS : ℕ → Type u}
    [∀ p, AddCommGroup (KR p)] [∀ q, AddCommGroup (KS q)] [∀ n, AddCommGroup (KRS n)]
    [∀ q, AddCommGroup (KModS q)] [∀ n, AddCommGroup (KModRS n)]
    (B : BocksteinCupBridge KR KS KRS KModS KModRS) : Prop :=
  (∀ (p q : ℕ) (x : KR p) (y : KS q),
      B.targetTriangle.reduce (p + q) (B.intPairing.cup p q x y) =
        B.modPairing.cup p q x (B.rightTriangle.reduce q y)) ∧
    ∀ (p q : ℕ) (x : KR p) (z : KModS (q + 1)),
      B.targetTriangle.bockstein (p + q)
          (degCastAddGroup KModRS (Nat.add_assoc p q 1).symm (B.modPairing.cup p (q + 1) x z)) =
        (-1 : ℤ) ^ p • (B.intPairing.cup p q x (B.rightTriangle.bockstein q z))

/-- **Bockstein Boundary on Bott-Type Cup Products** (Soulé 1979, §II.1):
if $\beta \in K_2(S; \mathbb{Z}/r^m\mathbb{Z})$ has Bockstein boundary
$\partial_1(\beta) = \zeta \in K_1(S)[r^m]$, then for every $x \in K_p(R)$,
$\partial_{p+1}(x \cup \beta) = (-1)^p (x \cup \zeta)$, and $\partial_{p+q}(x \cup z) = 0$ whenever
$\partial_q(z) = 0$. -/
theorem bockstein_cup_bott_boundary {KR KS KRS KModS KModRS : ℕ → Type u}
    [∀ p, AddCommGroup (KR p)] [∀ q, AddCommGroup (KS q)] [∀ n, AddCommGroup (KRS n)]
    [∀ q, AddCommGroup (KModS q)] [∀ n, AddCommGroup (KModRS n)]
    {B : BocksteinCupBridge KR KS KRS KModS KModRS} (hB : IsBocksteinCupCompatible B)
    (p : ℕ) (x : KR p) (β : KModS 2) (ζ : KS 1) (hβ : B.rightTriangle.bockstein 1 β = ζ) :
    B.targetTriangle.bockstein (p + 1)
        (degCastAddGroup KModRS (Nat.add_assoc p 1 1).symm (B.modPairing.cup p 2 x β)) =
      (-1 : ℤ) ^ p • (B.intPairing.cup p 1 x ζ) := by
  rw [hB.2 p 1 x β, hβ]

theorem bockstein_cup_cycle_closed {KR KS KRS KModS KModRS : ℕ → Type u}
    [∀ p, AddCommGroup (KR p)] [∀ q, AddCommGroup (KS q)] [∀ n, AddCommGroup (KRS n)]
    [∀ q, AddCommGroup (KModS q)] [∀ n, AddCommGroup (KModRS n)]
    {B : BocksteinCupBridge KR KS KRS KModS KModRS} (hB : IsBocksteinCupCompatible B)
    {p q : ℕ} (x : KR p) {z : KModS (q + 1)} (hz : B.rightTriangle.bockstein q z = 0) :
    B.targetTriangle.bockstein (p + q)
      (degCastAddGroup KModRS (Nat.add_assoc p q 1).symm (B.modPairing.cup p (q + 1) x z)) = 0 := by
  rw [hB.2 p q x z, hz, map_zero, smul_zero]

/-! ### 5. Concrete Ground Models (`GL_4(ℤ)`, `ℤ[1/p]`, Tame Steinberg, `ℤ/5ℤ` Sharpness) -/

/-- Valued unit group $\mathbb{Z} \times R^\times$ modeling $K_1(\mathbb{Z}[1/p]) \simeq
p^{\mathbb{Z}} \times R^\times$ with uniformizer valuation $v_p \in \mathbb{Z}$ and residue unit
$u \in R^\times$. -/
@[ext]
structure ValuedUnitGroup (R : Type u) [CommRing R] where
  /-- Uniformizer valuation component $v_p \in \mathbb{Z}$. -/
  ord : ℤ
  /-- Residue unit component $u \in R^\times$. -/
  unitPart : Rˣ

instance instCommGroupValuedUnitGroup (R : Type u) [CommRing R] :
    CommGroup (ValuedUnitGroup R) where
  mul x y := ⟨x.ord + y.ord, x.unitPart * y.unitPart⟩
  one := ⟨0, 1⟩
  inv x := ⟨-x.ord, x.unitPart⁻¹⟩
  mul_assoc x y z := ValuedUnitGroup.ext (add_assoc _ _ _) (mul_assoc _ _ _)
  one_mul x := ValuedUnitGroup.ext (zero_add _) (one_mul _)
  mul_one x := ValuedUnitGroup.ext (add_zero _) (mul_one _)
  inv_mul_cancel x := ValuedUnitGroup.ext (neg_add_cancel _) (inv_mul_cancel _)
  mul_comm x y := ValuedUnitGroup.ext (add_comm _ _) (mul_comm _ _)

/-- Formal negation $(-x)$ in $\mathbb{Z} \times R^\times$: multiplying by $-1$ preserves the
uniformizer valuation `ord` and negates `unitPart`. -/
def ValuedUnitGroup.negElem {R : Type u} [CommRing R] (x : ValuedUnitGroup R) :
    ValuedUnitGroup R where
  ord := x.ord
  unitPart := -x.unitPart

/-- **Tame Steinberg Symbol Pairing** (Milnor 1971, §11; Bass–Tate 1973):
$$\{ (a, u),\, (b, v) \} := (-1)^{ab} \cdot u^b \cdot v^{-a} \in R^\times.$$ -/
def tameSteinbergSymbol {R : Type u} [CommRing R] (x y : ValuedUnitGroup R) : Rˣ :=
  ((-1 : Rˣ) ^ (x.ord * y.ord)) * (x.unitPart ^ y.ord) * (y.unitPart ^ (-x.ord))

/-- Left multiplicativity of the tame Steinberg symbol:
$\{x_1 x_2, y\} = \{x_1, y\} \cdot \{x_2, y\}$. -/
theorem tameSteinberg_mul_left {R : Type u} [CommRing R]
    (x₁ x₂ y : ValuedUnitGroup R) :
    tameSteinbergSymbol (x₁ * x₂) y =
      tameSteinbergSymbol x₁ y * tameSteinbergSymbol x₂ y := by
  dsimp only [tameSteinbergSymbol]
  change ((-1 : Rˣ) ^ ((x₁.ord + x₂.ord) * y.ord)) *
      ((x₁.unitPart * x₂.unitPart) ^ y.ord) * (y.unitPart ^ (-(x₁.ord + x₂.ord))) = _
  rw [add_mul, zpow_add, mul_zpow, neg_add_rev, zpow_add]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- Right multiplicativity of the tame Steinberg symbol:
$\{x, y_1 y_2\} = \{x, y_1\} \cdot \{x, y_2\}$. -/
theorem tameSteinberg_mul_right {R : Type u} [CommRing R]
    (x y₁ y₂ : ValuedUnitGroup R) :
    tameSteinbergSymbol x (y₁ * y₂) =
      tameSteinbergSymbol x y₁ * tameSteinbergSymbol x y₂ := by
  dsimp only [tameSteinbergSymbol]
  change ((-1 : Rˣ) ^ (x.ord * (y₁.ord + y₂.ord))) *
      (x.unitPart ^ (y₁.ord + y₂.ord)) * ((y₁.unitPart * y₂.unitPart) ^ (-x.ord)) = _
  rw [mul_add, zpow_add, zpow_add, mul_zpow]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- Unramified vanishing: when both factors have uniformizer order $0$, $\{x, y\} = 1$. -/
theorem tameSteinberg_unramified_eq_one {R : Type u} [CommRing R]
    {x y : ValuedUnitGroup R} (hx : x.ord = 0) (hy : y.ord = 0) :
    tameSteinbergSymbol x y = 1 := by
  dsimp only [tameSteinbergSymbol]
  rw [hx, hy]
  simp

/-- Skew-symmetry of the tame Steinberg symbol: $\{y, x\} = \{x, y\}^{-1}$. -/
theorem tameSteinberg_skew {R : Type u} [CommRing R] (x y : ValuedUnitGroup R) :
    tameSteinbergSymbol y x = (tameSteinbergSymbol x y)⁻¹ := by
  dsimp only [tameSteinbergSymbol]
  have hneg1 : (-1 : Rˣ)⁻¹ = (-1 : Rˣ) := Units.ext (by simp)
  rw [mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_neg, ← inv_zpow, hneg1,
    mul_comm y.ord x.ord, neg_neg]
  simp only [mul_comm, mul_left_comm]

/-- Diagonal $2$-torsion law: $\{x, x\}^2 = 1$ for every $x \in \mathrm{ValuedUnitGroup}\;R$. -/
theorem tameSteinberg_self_sq_eq_one {R : Type u} [CommRing R] (x : ValuedUnitGroup R) :
    (tameSteinbergSymbol x x) ^ 2 = 1 := by
  rw [sq]
  conv_lhs =>
    lhs
    rw [tameSteinberg_skew x x]
  exact inv_mul_cancel (tameSteinbergSymbol x x)

/-- **Steinberg Identity $\{x, -x\} = 1$** for the tame symbol over any commutative ring $R$. -/
theorem tameSteinberg_self_neg_eq_one {R : Type u} [CommRing R] (x : ValuedUnitGroup R) :
    tameSteinbergSymbol x x.negElem = 1 := by
  dsimp only [tameSteinbergSymbol, ValuedUnitGroup.negElem]
  have hsplit_neg : (-x.unitPart) ^ (-x.ord) =
      ((-1 : Rˣ) ^ (-x.ord)) * (x.unitPart ^ (-x.ord)) := by
    have hmul : (-x.unitPart : Rˣ) = (-1 : Rˣ) * x.unitPart := Units.ext (by simp)
    rw [hmul, mul_zpow]
  rw [hsplit_neg]
  have hcancel_u : ((-1 : Rˣ) ^ (x.ord * x.ord)) * (x.unitPart ^ x.ord) *
      (((-1 : Rˣ) ^ (-x.ord)) * (x.unitPart ^ (-x.ord))) =
      (-1 : Rˣ) ^ (x.ord * x.ord - x.ord) := by
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero, mul_one,
      sub_eq_add_neg]
  rw [hcancel_u]
  have hsq1 : (-1 : Rˣ) ^ (2 : ℤ) = 1 := Units.ext (by
    change (-1 : R) ^ (2 : ℕ) = 1
    ring)
  rcases Int.even_or_odd x.ord with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hexp : x.ord * x.ord - x.ord = 2 * (2 * k * k - k) := by
      rw [hk]
      ring
    rw [hexp, zpow_mul, hsq1, one_zpow]
  · have hexp : x.ord * x.ord - x.ord = 2 * (2 * k * k + k) := by
      rw [hk]
      ring
    rw [hexp, zpow_mul, hsq1, one_zpow]

/-- Bott-periodic exterior graded carrier $K_p = R \times R$ in every degree $p \in \mathbb{N}$,
modeling $\Lambda_R^0 \oplus \Lambda_R^2 = R[\varepsilon]/(\varepsilon^2)$ in even degrees and
$\Lambda_R^1 = R e_1 \oplus R f_1$ in odd degrees. -/
@[expose, reducible]
def KoszulTruncCarrier (R : Type u) (_ : ℕ) : Type u := R × R

private def parZero {R : Type u} [CommRing R] (n : ℕ) : R :=
  if n % 2 = 0 then 1 else 0

private theorem parZero_even {R : Type u} [CommRing R] {n : ℕ} (h : n % 2 = 0) :
    (parZero n : R) = 1 := by
  dsimp only [parZero]
  rw [h]
  rfl

private theorem parZero_odd {R : Type u} [CommRing R] {n : ℕ} (h : n % 2 = 1) :
    (parZero n : R) = 0 := by
  dsimp only [parZero]
  rw [h]
  rfl

private theorem parZero_add {R : Type u} [CommRing R] (m n : ℕ) :
    (parZero (m + n) : R) = 1 - parZero m - parZero n + 2 * parZero m * parZero n := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [parZero_even hm, parZero_even hn, parZero_even (by omega)]
      ring
    · rw [parZero_even hm, parZero_odd hn, parZero_odd (by omega)]
      ring
  · rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [parZero_odd hm, parZero_even hn, parZero_odd (by omega)]
      ring
    · rw [parZero_odd hm, parZero_odd hn, parZero_even (by omega)]
      ring

private def koszulPairMul {R : Type u} [CommRing R] (p q : ℕ) (x y : R × R) : R × R :=
  ((1 - (1 - parZero p) * (1 - parZero q)) * (x.1 * y.1),
    (parZero p + (1 - parZero p) * (1 - parZero q)) * (x.1 * y.2) +
      (parZero q - (1 - parZero p) * (1 - parZero q)) * (x.2 * y.1))

private theorem degCast_const {M : Type u} [AddCommGroup M] {m n : ℕ} (h : m = n) (z : M) :
    degCastAddGroup (fun _ ↦ M) h z = z := by
  subst h
  rfl

/-- Concrete Koszul graded-commutative cup algebra on `KoszulTruncCarrier R` modeling
$\Lambda_R^*(R^2)[v_2]$ across degrees $(1,1)$ (skew-symmetric) and $(1,2)$ / $(2,2)$ (commutative).
-/
def koszulTruncCupAlgebra (R : Type u) [CommRing R] :
    GradedCupAlgebra (KoszulTruncCarrier R) where
  unitZero := (1, 0)
  cup p q :=
    { toFun := fun x ↦
        { toFun := fun y ↦ koszulPairMul p q x y
          map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
            refine Prod.ext ?_ ?_
            · change (koszulPairMul p q x (a₁ + a₂, b₁ + b₂)).1 =
                (koszulPairMul p q x (a₁, b₁)).1 + (koszulPairMul p q x (a₂, b₂)).1
              dsimp only [koszulPairMul]
              ring
            · change (koszulPairMul p q x (a₁ + a₂, b₁ + b₂)).2 =
                (koszulPairMul p q x (a₁, b₁)).2 + (koszulPairMul p q x (a₂, b₂)).2
              dsimp only [koszulPairMul]
              ring
          map_zero' := by
            refine Prod.ext ?_ ?_
            · change (koszulPairMul p q x (0, 0)).1 = 0
              dsimp only [koszulPairMul]
              ring
            · change (koszulPairMul p q x (0, 0)).2 = 0
              dsimp only [koszulPairMul]
              ring }
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ AddMonoidHom.ext fun ⟨c, d⟩ ↦ by
        refine Prod.ext ?_ ?_
        · change (koszulPairMul p q (x₁ + x₂, y₁ + y₂) (c, d)).1 =
            (koszulPairMul p q (x₁, y₁) (c, d)).1 + (koszulPairMul p q (x₂, y₂) (c, d)).1
          dsimp only [koszulPairMul]
          ring
        · change (koszulPairMul p q (x₁ + x₂, y₁ + y₂) (c, d)).2 =
            (koszulPairMul p q (x₁, y₁) (c, d)).2 + (koszulPairMul p q (x₂, y₂) (c, d)).2
          dsimp only [koszulPairMul]
          ring
      map_zero' := AddMonoidHom.ext fun ⟨c, d⟩ ↦ by
        refine Prod.ext ?_ ?_
        · change (koszulPairMul p q (0, 0) (c, d)).1 = 0
          dsimp only [koszulPairMul]
          ring
        · change (koszulPairMul p q (0, 0) (c, d)).2 = 0
          dsimp only [koszulPairMul]
          ring }

/-- `koszulTruncCupAlgebra R` satisfies `IsKoszulGradedComm` and `IsGradedUnitalAssoc` for every
commutative ring $R$. -/
theorem koszulCupAlgebra_koszul_unital (R : Type u) [CommRing R] :
    IsKoszulGradedComm (koszulTruncCupAlgebra R) ∧
      IsGradedUnitalAssoc (koszulTruncCupAlgebra R) := by
  refine ⟨fun p q ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦ ?_,
    ⟨fun q ⟨x₁, x₂⟩ ↦ ?_, fun p ⟨x₁, x₂⟩ ↦ ?_, fun p q r ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ ↦ ?_⟩⟩
  · rw [degCast_const]
    change koszulPairMul p q (x₁, x₂) (y₁, y₂) =
      (-1 : ℤ) ^ (p * q) • koszulPairMul q p (y₁, y₂) (x₁, x₂)
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · have hev : Even (p * q) := (Nat.even_iff.mpr hp).mul_right q
      rw [hev.neg_one_pow, one_smul]
      dsimp only [koszulPairMul]
      rw [parZero_even hp]
      exact Prod.ext (by ring) (by ring)
    · rcases Nat.mod_two_eq_zero_or_one q with hq | hq
      · have hev : Even (p * q) := (Nat.even_iff.mpr hq).mul_left p
        rw [hev.neg_one_pow, one_smul]
        dsimp only [koszulPairMul]
        rw [parZero_odd hp, parZero_even hq]
        exact Prod.ext (by ring) (by ring)
      · have hodd : Odd (p * q) := (Nat.odd_iff.mpr hp).mul (Nat.odd_iff.mpr hq)
        rw [hodd.neg_one_pow, neg_one_smul]
        refine Prod.ext ?_ ?_
        · change (koszulPairMul p q (x₁, x₂) (y₁, y₂)).1 =
            -(koszulPairMul q p (y₁, y₂) (x₁, x₂)).1
          dsimp only [koszulPairMul]
          rw [parZero_odd hp, parZero_odd hq]
          ring
        · change (koszulPairMul p q (x₁, x₂) (y₁, y₂)).2 =
            -(koszulPairMul q p (y₁, y₂) (x₁, x₂)).2
          dsimp only [koszulPairMul]
          rw [parZero_odd hp, parZero_odd hq]
          ring
  · rw [degCast_const]
    change koszulPairMul 0 q (1, 0) (x₁, x₂) = (x₁, x₂)
    dsimp only [koszulPairMul]
    rw [parZero_even (Nat.zero_mod 2)]
    exact Prod.ext (by ring) (by ring)
  · rw [degCast_const]
    change koszulPairMul p 0 (x₁, x₂) (1, 0) = (x₁, x₂)
    dsimp only [koszulPairMul]
    rw [parZero_even (Nat.zero_mod 2)]
    exact Prod.ext (by ring) (by ring)
  · rw [degCast_const]
    change koszulPairMul (p + q) r (koszulPairMul p q (x₁, x₂) (y₁, y₂)) (z₁, z₂) =
      koszulPairMul p (q + r) (x₁, x₂) (koszulPairMul q r (y₁, y₂) (z₁, z₂))
    dsimp only [koszulPairMul]
    rw [parZero_add p q, parZero_add q r]
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · rw [parZero_even hp]
      rcases Nat.mod_two_eq_zero_or_one q with hq | hq
      · rw [parZero_even hq]
        exact Prod.ext (by ring) (by ring)
      · rw [parZero_odd hq]
        rcases Nat.mod_two_eq_zero_or_one r with hr | hr
        · rw [parZero_even hr]
          exact Prod.ext (by ring) (by ring)
        · rw [parZero_odd hr]
          exact Prod.ext (by ring) (by ring)
    · rw [parZero_odd hp]
      rcases Nat.mod_two_eq_zero_or_one q with hq | hq
      · rw [parZero_even hq]
        rcases Nat.mod_two_eq_zero_or_one r with hr | hr
        · rw [parZero_even hr]
          exact Prod.ext (by ring) (by ring)
        · rw [parZero_odd hr]
          exact Prod.ext (by ring) (by ring)
      · rw [parZero_odd hq]
        rcases Nat.mod_two_eq_zero_or_one r with hr | hr
        · rw [parZero_even hr]
          exact Prod.ext (by ring) (by ring)
        · rw [parZero_odd hr]
          exact Prod.ext (by ring) (by ring)

/-- Constant mod-$N$ torsion Bockstein triangle on $K_p = \mathbb{Z}/N\mathbb{Z}$,
$K^{\mathrm{mod}}_p = \mathbb{Z}/N\mathbb{Z}$ with reduction $0$ and non-trivial Bockstein boundary
$\partial_p = \mathrm{id}$ (modeling pure $N$-torsion $\mu_N \subset F^\times$). -/
def pureTorsionBocksteinTriangle (N : ℕ) :
    ModBocksteinTriangle (fun _ ↦ ZMod N) (fun _ ↦ ZMod N) where
  modulus := N
  reduce _ := 0
  bockstein _ := AddMonoidHom.id (ZMod N)

/-- Concrete `BocksteinCupBridge` pairing integral `ℤ` weights (with Koszul sign $(-1)^p$) against
`pureTorsionBocksteinTriangle N`, exhibiting a non-zero Bockstein boundary
$\partial_{p+1}(x \cup \beta) = (-1)^p (x \cdot \partial_1(\beta))$. -/
def cyclicBocksteinCupBridge (N : ℕ) :
    BocksteinCupBridge (fun _ ↦ ℤ) (fun _ ↦ ZMod N) (fun _ ↦ ZMod N)
      (fun _ ↦ ZMod N) (fun _ ↦ ZMod N) where
  intPairing :=
    { cup := fun _ _ ↦
        { toFun := fun a ↦
            { toFun := fun b ↦ a • b
              map_add' := fun b₁ b₂ ↦ smul_add a b₁ b₂
              map_zero' := smul_zero a }
          map_add' := fun a₁ a₂ ↦ AddMonoidHom.ext fun b ↦ add_smul a₁ a₂ b
          map_zero' := AddMonoidHom.ext fun b ↦ zero_smul ℤ b } }
  modPairing :=
    { cup := fun p _ ↦
        { toFun := fun a ↦
            { toFun := fun z ↦ ((-1 : ℤ) ^ p * a) • z
              map_add' := fun z₁ z₂ ↦ smul_add _ z₁ z₂
              map_zero' := smul_zero _ }
          map_add' := fun a₁ a₂ ↦ AddMonoidHom.ext fun z ↦ by
            change ((-1 : ℤ) ^ p * (a₁ + a₂)) • z =
              ((-1 : ℤ) ^ p * a₁) • z + ((-1 : ℤ) ^ p * a₂) • z
            rw [mul_add, add_smul]
          map_zero' := AddMonoidHom.ext fun z ↦ by simp } }
  rightTriangle := pureTorsionBocksteinTriangle N
  targetTriangle := pureTorsionBocksteinTriangle N

theorem cyclicBocksteinBridge_compatible (N : ℕ) :
    IsExactBocksteinTriangle (pureTorsionBocksteinTriangle N) ∧
      IsBocksteinCupCompatible (cyclicBocksteinCupBridge N) := by
  refine ⟨⟨fun _ _ ↦ rfl, fun _ y ↦ ?_, fun _ x ↦ ?_⟩,
    ⟨fun p _ x _ ↦ ?_, fun p _ x z ↦ ?_⟩⟩
  · exact ⟨fun hy ↦ ⟨0, hy.symm⟩, fun ⟨_, hx⟩ ↦ hx.symm⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨x, rfl⟩⟩
    change N • x = 0
    simp
  · change (0 : ZMod N) = ((-1 : ℤ) ^ p * x) • (0 : ZMod N)
    exact (smul_zero _).symm
  · change ((-1 : ℤ) ^ p * x) • z = (-1 : ℤ) ^ p • (x • z)
    exact mul_smul ((-1 : ℤ) ^ p) x z

/-- **Closed Concrete Ground Witness for `GL_2(ℤ) × GL_2(ℤ) → GL_4(ℤ)`**:
explicit transvections $e_{01}(2), e_{10}(3) \in E_2(\mathbb{Z}) \le \mathrm{GL}_2(\mathbb{Z})$ map
into $E_4(\mathbb{Z} \otimes_{\mathbb{Z}} \mathbb{Z})$ and $E_4(\mathbb{Z})$ with determinant $1$,
while `leftDistribPermGL`, `rightDistribPermGL`, `tensorSwapPermGL`, and `assocPermGL` have unit
determinants. -/
theorem gl4_kronecker_ground :
    let e01 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
      glTransvection 0 1 (fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)) (2 : ℤ)
    let e10 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
      glTransvection 1 0 (fun h ↦ Nat.zero_ne_one (congrArg Fin.val h.symm)) (3 : ℤ)
    (glInternalTensor ℤ 2 2 (e01, e10)).val.det = 1 ∧
      glKroneckerTensor ℤ ℤ 2 2 (e01, e10) ∈ elementaryGLSubgroup 4 (ℤ ⊗[ℤ] ℤ) ∧
      (glBlockDiagSum 1 1
        (Matrix.GeneralLinearGroup.scalar (Fin 1) (-1 : ℤˣ),
          Matrix.GeneralLinearGroup.scalar (Fin 1) (1 : ℤˣ))).val.det *
        (leftDistribPermGL ℤ 1 1 1).val.det *
        (rightDistribPermGL ℤ 1 1 1).val.det *
        (tensorSwapPermGL ℤ 2 2).val.det *
        (assocPermGL ℤ 1 2 1).val.det ≠ 0 := by
  intro e01 e10
  have he01_det : e01.val.det = 1 :=
    Matrix.det_transvection_of_ne 0 1 (fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)) (2 : ℤ)
  have he10_det : e10.val.det = 1 :=
    Matrix.det_transvection_of_ne 1 0 (fun h ↦ Nat.zero_ne_one (congrArg Fin.val h.symm)) (3 : ℤ)
  refine ⟨?_, ?_, ?_⟩
  · rw [det_glInternalTensor, he01_det, he10_det]
    norm_num
  · exact glKroneckerTensor_elem_mem_elem
      (glTransvection_mem_elementary (0 : Fin 2) (1 : Fin 2) _ (2 : ℤ))
      (glTransvection_mem_elementary (1 : Fin 2) (0 : Fin 2) _ (3 : ℤ))
  · have hnz : ∀ {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℤ), M.val.det ≠ 0 :=
      fun M ↦ Matrix.GeneralLinearGroup.det_ne_zero M
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hnz _) (hnz _)) (hnz _))
      (hnz _)) (hnz _)

/-- **Closed Concrete Ground Model over $\mathbb{Z}[1/5]$ and Sharpness Counterexample over
$\mathbb{Z}/5\mathbb{Z}$**:
over $\mathbb{Z}[1/5]$, `koszulTruncCupAlgebra` is Koszul graded-commutative and
`cyclicBocksteinCupBridge 5` has Bott boundary $-1 \ne 0$; over $\mathbb{Z}/5\mathbb{Z}$ ($p = q =
1$), $(-1)^1 = -1 \ne 1$, $(1, 0) \cup (0, 1) \ne (0, 1) \cup (1, 0)$, and $\{\pi_5, \pi_5\} = -1
\ne 1$ is $2$-torsion while $\{\pi_5, -\pi_5\} = 1$. -/
theorem loday_cup_and_mod5_sharpness :
    let R5 := Localization.Away (5 : ℤ)
    let A5 := koszulTruncCupAlgebra (ZMod 5)
    let π5 : ValuedUnitGroup (ZMod 5) := ⟨1, 1⟩
    (IsKoszulGradedComm (koszulTruncCupAlgebra R5) ∧
      (cyclicBocksteinCupBridge 5).targetTriangle.bockstein 2
        (degCastAddGroup (fun _ ↦ ZMod 5) (Nat.add_assoc 1 1 1).symm
          ((cyclicBocksteinCupBridge 5).modPairing.cup 1 2 (1 : ℤ) (1 : ZMod 5))) =
        (-1 : ZMod 5)) ∧
    ((-1 : ZMod 5) ^ (1 * 1) ≠ (1 : ZMod 5) ∧
      A5.toPairing.cup 1 1 ((1 : ZMod 5), 0) (0, (1 : ZMod 5)) ≠
        A5.toPairing.cup 1 1 (0, (1 : ZMod 5)) ((1 : ZMod 5), 0)) ∧
    (tameSteinbergSymbol π5 π5 ≠ 1 ∧
      (tameSteinbergSymbol π5 π5) ^ 2 = 1 ∧
      tameSteinbergSymbol π5 π5.negElem = 1) := by
  intro R5 A5 π5
  refine ⟨⟨(koszulCupAlgebra_koszul_unital R5).1, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have hb := bockstein_cup_bott_boundary (cyclicBocksteinBridge_compatible 5).2
      1 (1 : ℤ) (1 : ZMod 5) (1 : ZMod 5) rfl
    simpa [cyclicBocksteinCupBridge, pureTorsionBocksteinTriangle] using hb
  · intro h1
    have hv := congrArg ZMod.val h1
    change 4 = 1 at hv
    omega
  · intro heq
    have hval : (1 : ZMod 5) = -1 := by
      simpa [A5, GradedCupAlgebra.toPairing, koszulTruncCupAlgebra, koszulPairMul, parZero] using
        congrArg Prod.snd heq
    have hv := congrArg ZMod.val hval
    change 1 = 4 at hv
    omega
  · intro h1
    have htame : (tameSteinbergSymbol π5 π5 : ZMod 5) = -1 := by
      dsimp only [tameSteinbergSymbol, π5]
      norm_num
    have hv1 : (tameSteinbergSymbol π5 π5 : ZMod 5) = 1 := congrArg Units.val h1
    rw [htame] at hv1
    have hv := congrArg ZMod.val hv1
    change 4 = 1 at hv
    omega
  · exact tameSteinberg_self_sq_eq_one π5
  · exact tameSteinberg_self_neg_eq_one π5

end PaperLib.NumberTheory.Iwasawa.LodayCupProduct.BlockTensorPairing
