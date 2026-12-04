/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Block Direct Sums on `GL_N(R)`, `E_N(R)`, `E_∞(R)` and Whitehead Conjugation

This module develops finite-rank and stable block direct sums on general linear and elementary
matrix groups together with Whitehead's stabilization conjugation identities:

* **Finite-Rank Block Direct Sums**: Defines permutation matrices `permGL`, block direct sums
  `blockDiagGL : GL_N(R) × GL_M(R) →* GL_{N+M}(R)` and `blockDiagHom : E_N(R) × E_M(R) →*
  E_{N+M}(R)`, stabilization `elementaryStabilize`, stable inclusions `elementaryToStable`, and
  Whitehead conjugators `whiteheadConjElem`.
* **Whitehead Conjugation and Stable Interleaving**: Proves that swapping, reassociating, and
  right-uniting block direct sums are realized by inner conjugation after Whitehead stabilization
  (`diag(P, P⁻¹) ∈ E_{2K}(R)`), and defines the interleaved stable direct sum
  `stableBlockSumElementary : E_∞(R) × E_∞(R) →* E_∞(R)`.

## Main definitions

* `permGL`, `blockDiagGL`, `blockDiagHom`, `elementaryStabilize`, `elementaryToStable`,
  `reindexElementaryEquiv`, `whiteheadConjElem`, `conjHom`, `blockSwapPerm`, `blockSwapGL`,
  `stabilizedBlockDiagHom`, `interleaveEquiv`, `interleaveGL`, `stableBlockSumGL`,
  `stableBlockSumElementary`

## Main results

* `whitehead_conj_blockDiagHom_swap`, `whitehead_conj_blockDiagHom_swap_self`,
  `blockDiagHom_assoc`, `stabilizeGL_interleaveGL`
* `exists_conj_stableBlockSumElementary_comm`, `exists_conj_stableBlockSumElementary_assoc`,
  `exists_conj_stableBlockSumElementary_one_right`

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Ann. of Math. Studies 72, Princeton, 1971.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, GSM 145, AMS, 2013, Ch. IV.
-/

public section

noncomputable section

open Matrix TauCeti

namespace PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpaceStructure

section BlockDirectSum

/-- Invertible permutation matrix in `GL α R` for `τ : Equiv.Perm α`, satisfying
`(permGL R τ * M * (permGL R τ)⁻¹) i j = M (τ i) (τ j)`. -/
def permGL {α : Type*} [DecidableEq α] [Fintype α] (R : Type*) [Ring R] (τ : Equiv.Perm α) :
    GL α R where
  val := (1 : Matrix α α R).submatrix τ id
  inv := (1 : Matrix α α R).submatrix τ.symm id
  val_inv := by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]
  inv_val := by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, ← Equiv.eq_symm_apply]

/-- Conjugating a matrix `M : GL α R` by `permGL R τ` reindexes rows and columns by `τ`. -/
theorem coe_permGL_conj {α : Type*} [DecidableEq α] [Fintype α] {R : Type*} [Ring R]
    (τ : Equiv.Perm α) (M : GL α R) (i j : α) :
    ((permGL R τ * M * (permGL R τ)⁻¹ : GL α R) : Matrix α α R) i j =
      (M : Matrix α α R) (τ i) (τ j) := by
  simp only [Units.val_mul, Matrix.mul_apply, permGL, Matrix.submatrix_apply]
  simp [Matrix.one_apply, Equiv.symm_apply_eq]

/-- Conjugation by `permGL R τ` equals reindexing along `τ.symm : α ≃ α`. -/
theorem permGL_conj_eq_reindexGL {α : Type*} [DecidableEq α] [Fintype α] {R : Type*} [Ring R]
    (τ : Equiv.Perm α) (M : GL α R) :
    permGL R τ * M * (permGL R τ)⁻¹ = τ.symm.reindexGL R M := by
  ext i j; rw [coe_permGL_conj, Equiv.coe_reindexGL, Matrix.submatrix_apply, Equiv.symm_symm]

/-- Block direct sum homomorphism `GL_N(R) × GL_M(R) →* GL_{N+M}(R)`. -/
def blockDiagGL (N M : ℕ) (R : Type*) [Ring R] :
    GL (Fin N) R × GL (Fin M) R →* GL (Fin (N + M)) R :=
  (finSumFinEquiv.reindexGL R).toMonoidHom.comp TauCeti.fromBlocksGL

/-- Placing `1` in the right block of `blockDiagGL` recovers `TauCeti.stabilizeGL`. -/
@[simp]
theorem blockDiagGL_one_right {R : Type*} [Ring R] (N M : ℕ) (u : GL (Fin N) R) :
    blockDiagGL N M R (u, 1) = TauCeti.stabilizeGL R (Nat.le_add_right N M) u :=
  (TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL N M u).symm

/-- `blockDiagGL N M R` is injective on `GL_N(R) × GL_M(R)`. -/
theorem blockDiagGL_injective (N M : ℕ) (R : Type*) [Ring R] :
    Function.Injective (blockDiagGL N M R) := fun p q hpq ↦ by
  have hfb : TauCeti.fromBlocksGL p = TauCeti.fromBlocksGL q :=
    (finSumFinEquiv.reindexGL R).injective hpq
  have hv : (TauCeti.fromBlocksGL p : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) R) =
      (TauCeti.fromBlocksGL q : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) R) :=
    congrArg Units.val hfb
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · ext i j
    simpa [TauCeti.coe_fromBlocksGL] using congrFun (congrFun hv (Sum.inl i)) (Sum.inl j)
  · ext i j
    simpa [TauCeti.coe_fromBlocksGL] using congrFun (congrFun hv (Sum.inr i)) (Sum.inr j)

private lemma fromBlocksGL_one_left_mem_elementary {m k : Type*} [DecidableEq m] [Fintype m]
    [DecidableEq k] [Fintype k] {R : Type*} [Ring R] {v : GL k R}
    (hv : v ∈ TauCeti.elementarySubgroup k R) :
    TauCeti.fromBlocksGL ((1 : GL m R), v) ∈ TauCeti.elementarySubgroup (m ⊕ k) R := by
  have hswap : TauCeti.fromBlocksGL ((1 : GL m R), v) =
      (Equiv.sumComm k m).reindexGL R (TauCeti.fromBlocksGL (v, (1 : GL m R))) := by
    ext (i | i) (j | j) <;> simp [Equiv.coe_reindexGL, Matrix.submatrix_apply]
  rw [hswap]
  exact (Equiv.sumComm k m).map_reindexGL_elementarySubgroup (A := R) ▸
    ⟨_, TauCeti.map_elementarySubgroup_le_elementarySubgroup ⟨v, hv, rfl⟩, rfl⟩

/-- `blockDiagGL N M R` sends pairs of elementary matrices into `E_{N+M}(R)`. -/
theorem blockDiagGL_mem_elementarySubgroup {N M : ℕ} {R : Type*} [Ring R] {u : GL (Fin N) R}
    {v : GL (Fin M) R} (hu : u ∈ TauCeti.elementarySubgroup (Fin N) R)
    (hv : v ∈ TauCeti.elementarySubgroup (Fin M) R) :
    blockDiagGL N M R (u, v) ∈ TauCeti.elementarySubgroup (Fin (N + M)) R := by
  rw [show (u, v) = (u, 1) * (1, v) by ext <;> simp, map_mul]
  refine mul_mem ?_ ((finSumFinEquiv.map_reindexGL_elementarySubgroup (A := R)) ▸
    ⟨_, fromBlocksGL_one_left_mem_elementary hv, rfl⟩)
  rw [blockDiagGL_one_right]
  exact TauCeti.map_stabilizeGL_elementarySubgroup_le (Nat.le_add_right N M) ⟨u, hu, rfl⟩

/-- Block direct sum homomorphism `blockDiagHom : E_N(R) × E_M(R) →* E_{N+M}(R)`. -/
def blockDiagHom (N M : ℕ) (R : Type*) [Ring R] :
    TauCeti.elementarySubgroup (Fin N) R × TauCeti.elementarySubgroup (Fin M) R →*
      TauCeti.elementarySubgroup (Fin (N + M)) R :=
  ((blockDiagGL N M R).comp
    ((TauCeti.elementarySubgroup (Fin N) R).subtype.prodMap
      (TauCeti.elementarySubgroup (Fin M) R).subtype)).codRestrict
    (TauCeti.elementarySubgroup (Fin (N + M)) R)
    fun p ↦ blockDiagGL_mem_elementarySubgroup p.1.2 p.2.2

/-- `blockDiagHom N M R` is injective. -/
theorem blockDiagHom_injective (N M : ℕ) (R : Type*) [Ring R] :
    Function.Injective (blockDiagHom N M R) := fun _ _ hpq ↦ by
  have h := blockDiagGL_injective N M R (congrArg Subtype.val hpq)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- Stabilization homomorphism `E_m(R) →* E_n(R)` (`m ≤ n`) induced by `TauCeti.stabilizeGL`. -/
def elementaryStabilize {m n : ℕ} (R : Type*) [Ring R] (h : m ≤ n) :
    TauCeti.elementarySubgroup (Fin m) R →* TauCeti.elementarySubgroup (Fin n) R :=
  ((TauCeti.stabilizeGL R h).comp (TauCeti.elementarySubgroup (Fin m) R).subtype).codRestrict
    (TauCeti.elementarySubgroup (Fin n) R)
    fun a ↦ TauCeti.map_stabilizeGL_elementarySubgroup_le h ⟨a.1, a.2, rfl⟩

/-- `elementaryStabilize` at `m = n` is the identity homomorphism. -/
@[simp]
theorem elementaryStabilize_refl (n : ℕ) (R : Type*) [Ring R] :
    elementaryStabilize R (le_refl n) = MonoidHom.id (TauCeti.elementarySubgroup (Fin n) R) := by
  ext a : 1; exact Subtype.ext (DFunLike.congr_fun (TauCeti.stabilizeGL_refl (A := R) n) a.1)

/-- Composition law for `elementaryStabilize`. -/
theorem elementaryStabilize_comp {k m n : ℕ} (R : Type*) [Ring R]
    (hkm : k ≤ m) (hmn : m ≤ n) :
    (elementaryStabilize R hmn).comp (elementaryStabilize R hkm) =
      elementaryStabilize R (hkm.trans hmn) := by
  ext a : 1; exact Subtype.ext (TauCeti.stabilizeGL_stabilizeGL hkm hmn a.1)

/-- `elementaryStabilize` is injective. -/
theorem elementaryStabilize_injective {m n : ℕ} (R : Type*) [Ring R] (h : m ≤ n) :
    Function.Injective (elementaryStabilize R h) := fun _ _ hab ↦
  Subtype.ext (TauCeti.stabilizeGL_injective h (congrArg Subtype.val hab))

/-- Placing `1` in the right factor of `blockDiagHom` yields `elementaryStabilize`. -/
@[simp]
theorem blockDiagHom_one_right {R : Type*} [Ring R] (N M : ℕ)
    (a : TauCeti.elementarySubgroup (Fin N) R) :
    blockDiagHom N M R (a, 1) = elementaryStabilize R (Nat.le_add_right N M) a :=
  Subtype.ext (blockDiagGL_one_right N M a.1)

/-- Canonical inclusion `E_n(R) →* E_∞(R)` into the stable elementary subgroup. -/
def elementaryToStable (n : ℕ) (R : Type*) [Ring R] :
    TauCeti.elementarySubgroup (Fin n) R →*
      TauCeti.StableGeneralLinearGroup.elementarySubgroup R :=
  ((TauCeti.StableGeneralLinearGroup.of R n).comp
    (TauCeti.elementarySubgroup (Fin n) R).subtype).codRestrict
    (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)
    fun a ↦ TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup a.2

/-- Underlying stable matrix of `elementaryToStable n R a`. -/
@[simp]
theorem elementaryToStable_val (n : ℕ) (R : Type*) [Ring R]
    (a : TauCeti.elementarySubgroup (Fin n) R) :
    (elementaryToStable n R a : TauCeti.StableGeneralLinearGroup R) =
      TauCeti.StableGeneralLinearGroup.of R n a.1 := by
  unfold elementaryToStable; rfl

/-- `elementaryToStable` is injective for every `n : ℕ`. -/
theorem elementaryToStable_injective (n : ℕ) (R : Type*) [Ring R] :
    Function.Injective (elementaryToStable n R) := fun _ _ hab ↦
  Subtype.ext (TauCeti.StableGeneralLinearGroup.of_injective n (congrArg Subtype.val hab))

/-- `elementaryToStable` is compatible with `elementaryStabilize`. -/
@[simp]
theorem elementaryToStable_comp_stabilize {m n : ℕ} (R : Type*) [Ring R] (h : m ≤ n) :
    (elementaryToStable n R).comp (elementaryStabilize R h) = elementaryToStable m R := by
  ext a : 1; exact Subtype.ext (TauCeti.StableGeneralLinearGroup.of_stabilizeGL h a.1)

/-- Reindexing isomorphism `E_n(R) ≃* E_m(R)` induced by `e : Fin n ≃ Fin m`. -/
def reindexElementaryEquiv {n m : ℕ} (R : Type*) [Ring R] (e : Fin n ≃ Fin m) :
    TauCeti.elementarySubgroup (Fin n) R ≃* TauCeti.elementarySubgroup (Fin m) R :=
  ((e.reindexGL R).subgroupMap (TauCeti.elementarySubgroup (Fin n) R)).trans
    (MulEquiv.subgroupCongr (e.map_reindexGL_elementarySubgroup (A := R)))

/-- Whitehead elementary matrix `diag(P, P⁻¹) ∈ E_{K+K}(R)` for any `P ∈ GL_K(R)`. -/
def whiteheadConjElem {K : ℕ} (R : Type*) [Ring R] (P : GL (Fin K) R) :
    TauCeti.elementarySubgroup (Fin (K + K)) R :=
  ⟨blockDiagGL K K R (P, P⁻¹),
    finSumFinEquiv.map_reindexGL_elementarySubgroup (A := R) ▸
      ⟨_, TauCeti.fromBlocksGL_inv_mem_elementarySubgroup P, rfl⟩⟩

/-- Inner conjugation homomorphism `c_g : G →* G`, `x ↦ g * x * g⁻¹`. -/
def conjHom {G : Type*} [Group G] (g : G) : G →* G :=
  (MulAut.conj g).toMonoidHom

/-- Evaluation formula for inner conjugation `conjHom g`. -/
@[simp]
theorem conjHom_apply {G : Type*} [Group G] (g x : G) : conjHom g x = g * x * g⁻¹ := by
  unfold conjHom
  exact MulAut.conj_apply g x

/-- Conjugation by `whiteheadConjElem R P` in `E_{K+K}(R)` sends `u ⊕ 1` to
`(P u P⁻¹) ⊕ 1`. -/
theorem whiteheadConjElem_conj {K : ℕ} {R : Type*} [Ring R] (P : GL (Fin K) R)
    (u v : TauCeti.elementarySubgroup (Fin K) R) (huv : P * u.1 * P⁻¹ = v.1) :
    conjHom (whiteheadConjElem R P) (elementaryStabilize R (Nat.le_add_right K K) u) =
      elementaryStabilize R (Nat.le_add_right K K) v := by
  apply Subtype.ext
  have hu : (elementaryStabilize R (Nat.le_add_right K K) u : GL (Fin (K + K)) R) =
      blockDiagGL K K R (u.1, 1) := (blockDiagGL_one_right K K u.1).symm
  have hv : (elementaryStabilize R (Nat.le_add_right K K) v : GL (Fin (K + K)) R) =
      blockDiagGL K K R (v.1, 1) := (blockDiagGL_one_right K K v.1).symm
  change (whiteheadConjElem R P).1 * (elementaryStabilize R (Nat.le_add_right K K) u).1 *
      ((whiteheadConjElem R P).1)⁻¹ = _
  rw [hu, hv, whiteheadConjElem, ← map_inv, ← map_mul, ← map_mul]
  congr 1; ext <;> simp [huv]

/-- Permutation of `Fin (N + M)` swapping the leading `N` block and trailing `M` block. -/
def blockSwapPerm (N M : ℕ) : Equiv.Perm (Fin (N + M)) :=
  ((finSumFinEquiv (m := M) (n := N)).trans (finCongr (Nat.add_comm M N))).symm.trans
    ((Equiv.sumComm (Fin M) (Fin N)).trans finSumFinEquiv)

/-- Invertible block-swap permutation matrix in `GL_{N+M}(R)`. -/
def blockSwapGL (N M : ℕ) (R : Type*) [Ring R] : GL (Fin (N + M)) R :=
  permGL R (blockSwapPerm N M)

/-- Determinant of the `1 + 1` block-swap matrix `blockSwapGL 1 1 R` is `-1`. -/
theorem det_blockSwapGL_one (R : Type*) [CommRing R] :
    (blockSwapGL 1 1 R : Matrix (Fin (1 + 1)) (Fin (1 + 1)) R).det = -1 := by
  have h0 : finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0) = 0 := by
    rw [finSumFinEquiv_apply_left]; rfl
  have h1 : finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0) = 1 := by
    rw [finSumFinEquiv_apply_right]; rfl
  have hs0 : blockSwapPerm 1 1 0 = 1 := by simp [blockSwapPerm, ← h0, h1]
  have hs1 : blockSwapPerm 1 1 1 = 0 := by simp [blockSwapPerm, ← h1, h0]
  have he : ∀ i j : Fin 2, (blockSwapGL 1 1 R : Matrix (Fin 2) (Fin 2) R) i j =
      if blockSwapPerm 1 1 i = j then 1 else 0 := fun i j ↦ by
    simp [blockSwapGL, permGL, Matrix.submatrix_apply, Matrix.one_apply]
  rw [Matrix.det_fin_two, he 0 0, he 0 1, he 1 0, he 1 1, hs0, hs1]
  simp

/-- Inner conjugation by `blockSwapGL N M R` swaps the two blocks of `blockDiagGL N M R`. -/
theorem blockSwapGL_conj_blockDiagGL {R : Type*} [Ring R] (N M : ℕ) (u : GL (Fin N) R)
    (v : GL (Fin M) R) :
    conjHom (blockSwapGL N M R) (blockDiagGL N M R (u, v)) =
      (finCongr (Nat.add_comm M N)).reindexGL R (blockDiagGL M N R (v, u)) := by
  change permGL R (blockSwapPerm N M) * blockDiagGL N M R (u, v) *
      (permGL R (blockSwapPerm N M))⁻¹ = _
  rw [permGL_conj_eq_reindexGL]
  let e : Fin M ⊕ Fin N ≃ Fin (N + M) := finSumFinEquiv.trans (finCongr (Nat.add_comm M N))
  have hsw : ∀ x : Fin M ⊕ Fin N,
      finSumFinEquiv.symm (blockSwapPerm N M (e x)) = x.swap := fun x ↦ by
    simp [blockSwapPerm, e]
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  simp only [blockDiagGL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.coe_reindexGL,
    Matrix.submatrix_apply, Equiv.symm_symm, TauCeti.coe_fromBlocksGL, hsw]
  rcases a with a | a <;> rcases b with b | b <;> simp [e]

/-- Stabilized block direct sum `E_N(R) × E_M(R) →* E_{(N+M)+(N+M)}(R)`. -/
def stabilizedBlockDiagHom (N M : ℕ) (R : Type*) [Ring R] :
    TauCeti.elementarySubgroup (Fin N) R × TauCeti.elementarySubgroup (Fin M) R →*
      TauCeti.elementarySubgroup (Fin (N + M + (N + M))) R :=
  (elementaryStabilize R (Nat.le_add_right (N + M) (N + M))).comp (blockDiagHom N M R)

/-- **Whitehead Commutativity of Stabilized Block Direct Sum**: after stabilizing
`E_N × E_M → E_{N+M} ↪ E_{2(N+M)}`, swapping factors is inner conjugation by
`whiteheadConjElem R (blockSwapGL N M R)`. -/
theorem whitehead_conj_blockDiagHom_swap (N M : ℕ) (R : Type*) [Ring R] :
    (conjHom (whiteheadConjElem R (blockSwapGL N M R))).comp (stabilizedBlockDiagHom N M R) =
      (elementaryStabilize R (Nat.le_add_right (N + M) (N + M))).comp
        (((reindexElementaryEquiv R (finCongr (Nat.add_comm M N))).toMonoidHom.comp
          (blockDiagHom M N R)).comp MulEquiv.prodComm.toMonoidHom) := by
  ext ⟨a, b⟩ : 1
  exact whiteheadConjElem_conj (blockSwapGL N M R) (blockDiagHom N M R (a, b))
    (reindexElementaryEquiv R (finCongr (Nat.add_comm M N)) (blockDiagHom M N R (b, a)))
    (blockSwapGL_conj_blockDiagGL N M a.1 b.1)

private lemma val_reindexElementaryEquiv {n m : ℕ} {R : Type*} [Ring R] (e : Fin n ≃ Fin m)
    (a : TauCeti.elementarySubgroup (Fin n) R) :
    (reindexElementaryEquiv R e a : GL (Fin m) R) = e.reindexGL R a.1 :=
  rfl

/-- Equal-rank Whitehead commutativity on `E_N(R) × E_N(R) →* E_{4N}(R)`. -/
theorem whitehead_conj_blockDiagHom_swap_self (N : ℕ) (R : Type*) [Ring R] :
    (conjHom (whiteheadConjElem R (blockSwapGL N N R))).comp (stabilizedBlockDiagHom N N R) =
      (stabilizedBlockDiagHom N N R).comp MulEquiv.prodComm.toMonoidHom := by
  ext ⟨a, b⟩ : 1
  have h := DFunLike.congr_fun (whitehead_conj_blockDiagHom_swap N N R) (a, b)
  have hre : reindexElementaryEquiv R (finCongr (Nat.add_comm N N)) (blockDiagHom N N R (b, a)) =
      blockDiagHom N N R (b, a) := Subtype.ext (by rw [val_reindexElementaryEquiv]; ext i j; simp)
  exact h.trans (congrArg (elementaryStabilize R (Nat.le_add_right (N + N) (N + N))) hre)

/-- **Strict Associativity of Block Direct Sum**: `(A ⊕ B) ⊕ C` and `A ⊕ (B ⊕ C)` agree
strictly under `finCongr (Nat.add_assoc N M K)`. -/
theorem blockDiagHom_assoc (N M K : ℕ) (R : Type*) [Ring R]
    (a : TauCeti.elementarySubgroup (Fin N) R) (b : TauCeti.elementarySubgroup (Fin M) R)
    (c : TauCeti.elementarySubgroup (Fin K) R) :
    reindexElementaryEquiv R (finCongr (Nat.add_assoc N M K))
        (blockDiagHom (N + M) K R (blockDiagHom N M R (a, b), c)) =
      blockDiagHom N (M + K) R (a, blockDiagHom M K R (b, c)) := by
  apply Subtype.ext; rw [val_reindexElementaryEquiv]; ext i j
  let e := (Equiv.sumAssoc (Fin N) (Fin M) (Fin K)).trans
    (((Equiv.refl (Fin N)).sumCongr finSumFinEquiv).trans finSumFinEquiv)
  obtain ⟨x, rfl⟩ := e.surjective i; obtain ⟨y, rfl⟩ := e.surjective j
  have heL : ∀ u : (Fin N ⊕ Fin M) ⊕ Fin K,
      finSumFinEquiv.symm ((finCongr (Nat.add_assoc N M K)).symm (e u)) =
        Sum.map finSumFinEquiv id u := fun u ↦ by
    apply finSumFinEquiv.injective; rcases u with (u | u) | u <;> ext <;> simp [e, Nat.add_assoc]
  change ((finCongr (Nat.add_assoc N M K)).reindexGL R
      (blockDiagGL (N + M) K R (blockDiagGL N M R (a.1, b.1), c.1)) : Matrix _ _ R) (e x) (e y) =
    (blockDiagGL N (M + K) R (a.1, blockDiagGL M K R (b.1, c.1)) : Matrix _ _ R) (e x) (e y)
  simp only [blockDiagGL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.coe_reindexGL,
    Matrix.submatrix_apply, TauCeti.coe_fromBlocksGL, heL]
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> simp [e]

/-- Even-odd interleaving bijection `Fin N ⊕ Fin N ≃ Fin (2 * N)`. -/
def interleaveEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) where
  toFun
    | Sum.inl i => ⟨2 * i.1, by omega⟩
    | Sum.inr i => ⟨2 * i.1 + 1, by omega⟩
  invFun k :=
    if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv
    | Sum.inl i => by simp
    | Sum.inr i => by simp [show (2 * i.1 + 1) / 2 = i.1 by omega]
  right_inv k := by by_cases h : k.1 % 2 = 0 <;> ext <;> simp [h] <;> omega

/-- Finite-rank interleaved direct sum `GL_N(R) × GL_N(R) →* GL_{2N}(R)`. -/
def interleaveGL (N : ℕ) (R : Type*) [Ring R] :
    GL (Fin N) R × GL (Fin N) R →* GL (Fin (2 * N)) R :=
  ((interleaveEquiv N).reindexGL R).toMonoidHom.comp TauCeti.fromBlocksGL

/-- Interleaved direct sum commutes strictly with stabilization `m ≤ n`. -/
theorem stabilizeGL_interleaveGL {m n : ℕ} {R : Type*} [Ring R] (h : m ≤ n)
    (u v : GL (Fin m) R) :
    TauCeti.stabilizeGL R (by omega : 2 * m ≤ 2 * n) (interleaveGL m R (u, v)) =
      interleaveGL n R (TauCeti.stabilizeGL R h u, TauCeti.stabilizeGL R h v) := by
  have hL : ∀ (k : Fin n) (hk : (interleaveEquiv n (Sum.inl k)).1 < 2 * m),
      (interleaveEquiv m).symm ⟨(interleaveEquiv n (Sum.inl k)).1, hk⟩ =
        Sum.inl ⟨k.1, by dsimp [interleaveEquiv] at hk; omega⟩ := fun k hk ↦ by
    simp [interleaveEquiv]
  have hR : ∀ (k : Fin n) (hk : (interleaveEquiv n (Sum.inr k)).1 < 2 * m),
      (interleaveEquiv m).symm ⟨(interleaveEquiv n (Sum.inr k)).1, hk⟩ =
        Sum.inr ⟨k.1, by dsimp [interleaveEquiv] at hk; omega⟩ := fun k hk ↦ by
    simp [interleaveEquiv, show (2 * k.1 + 1) / 2 = k.1 by omega]
  have hval : ∀ {k : ℕ} (M₁ M₂ : GL (Fin k) R) (p q : Fin (2 * k)),
      (interleaveGL k R (M₁, M₂) : Matrix (Fin (2 * k)) (Fin (2 * k)) R) p q =
        Matrix.fromBlocks (M₁ : Matrix _ _ R) 0 0 (M₂ : Matrix _ _ R)
          ((interleaveEquiv k).symm p) ((interleaveEquiv k).symm q) := fun _ _ _ _ ↦ by
    simp [interleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply]
  ext i j
  obtain ⟨a, rfl⟩ := (interleaveEquiv n).surjective i
  obtain ⟨b, rfl⟩ := (interleaveEquiv n).surjective j
  rw [TauCeti.coe_stabilizeGL_apply, hval, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  · rw [Matrix.fromBlocks_apply₁₁, TauCeti.coe_stabilizeGL_apply]
    split_ifs with h1 h2
    · rw [hval, hL a h1.1, hL b h1.2, Matrix.fromBlocks_apply₁₁]
    · exact False.elim (h2 ⟨by dsimp [interleaveEquiv] at h1; omega,
        by dsimp [interleaveEquiv] at h1; omega⟩)
    · exact False.elim (h1 ⟨by dsimp [interleaveEquiv]; omega,
        by dsimp [interleaveEquiv]; omega⟩)
    · simp [Matrix.one_apply, Fin.ext_iff, interleaveEquiv]
  · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    split_ifs with h1
    · rw [hval, hL a h1.1, hR b h1.2, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · simp [Matrix.one_apply, Fin.ext_iff, interleaveEquiv, show 2 * a.1 ≠ 2 * b.1 + 1 by omega]
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    split_ifs with h1
    · rw [hval, hR a h1.1, hL b h1.2, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · simp [Matrix.one_apply, Fin.ext_iff, interleaveEquiv, show 2 * a.1 + 1 ≠ 2 * b.1 by omega]
  · rw [Matrix.fromBlocks_apply₂₂, TauCeti.coe_stabilizeGL_apply]
    split_ifs with h1 h2
    · rw [hval, hR a h1.1, hR b h1.2, Matrix.fromBlocks_apply₂₂]
    · exact False.elim (h2 ⟨by dsimp [interleaveEquiv] at h1; omega,
        by dsimp [interleaveEquiv] at h1; omega⟩)
    · exact False.elim (h1 ⟨by dsimp [interleaveEquiv]; omega,
        by dsimp [interleaveEquiv]; omega⟩)
    · simp [Matrix.one_apply, Fin.ext_iff, interleaveEquiv]

/-- Interleaved direct sum maps `E_N(R) × E_N(R)` into `E_{2N}(R)`. -/
theorem interleaveGL_mem_elementarySubgroup {N : ℕ} {R : Type*} [Ring R] {u v : GL (Fin N) R}
    (hu : u ∈ TauCeti.elementarySubgroup (Fin N) R)
    (hv : v ∈ TauCeti.elementarySubgroup (Fin N) R) :
    interleaveGL N R (u, v) ∈ TauCeti.elementarySubgroup (Fin (2 * N)) R := by
  rw [show (u, v) = (u, 1) * (1, v) by ext <;> simp, map_mul]
  exact mul_mem
    ((interleaveEquiv N).map_reindexGL_elementarySubgroup (A := R) ▸
      ⟨_, TauCeti.map_elementarySubgroup_le_elementarySubgroup ⟨u, hu, rfl⟩, rfl⟩)
    ((interleaveEquiv N).map_reindexGL_elementarySubgroup (A := R) ▸
      ⟨_, fromBlocksGL_one_left_mem_elementary hv, rfl⟩)

private def stableEvenInclGL (R : Type*) [Ring R] :
    TauCeti.StableGeneralLinearGroup R →* TauCeti.StableGeneralLinearGroup R :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦ (TauCeti.StableGeneralLinearGroup.of R (2 * n)).comp
      ((interleaveGL n R).comp (MonoidHom.inl _ _)))
    fun m n h u ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply]
      rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (by omega : 2 * m ≤ 2 * n),
        stabilizeGL_interleaveGL h u 1, map_one]

private def stableOddInclGL (R : Type*) [Ring R] :
    TauCeti.StableGeneralLinearGroup R →* TauCeti.StableGeneralLinearGroup R :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦ (TauCeti.StableGeneralLinearGroup.of R (2 * n)).comp
      ((interleaveGL n R).comp (MonoidHom.inr _ _)))
    fun m n h v ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.inr_apply]
      rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (by omega : 2 * m ≤ 2 * n),
        stabilizeGL_interleaveGL h 1 v, map_one]

/-- Interleaved stable block direct sum `GL_∞(R) × GL_∞(R) →* GL_∞(R)`. -/
def stableBlockSumGL (R : Type*) [Ring R] :
    TauCeti.StableGeneralLinearGroup R × TauCeti.StableGeneralLinearGroup R →*
      TauCeti.StableGeneralLinearGroup R where
  toFun p := stableEvenInclGL R p.1 * stableOddInclGL R p.2
  map_one' := by simp
  map_mul' p q := by
    have hc : stableEvenInclGL R q.1 * stableOddInclGL R p.2 =
        stableOddInclGL R p.2 * stableEvenInclGL R q.1 := by
      obtain ⟨n, u, v, h1, h2⟩ := TauCeti.StableGeneralLinearGroup.exists_of₂ q.1 p.2
      rw [← h1, ← h2]
      simp only [stableEvenInclGL, stableOddInclGL, TauCeti.StableGeneralLinearGroup.lift_of,
        MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply, ← map_mul]
      congr 2; ext <;> simp
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc stableEvenInclGL R p.1 * stableEvenInclGL R q.1 *
          (stableOddInclGL R p.2 * stableOddInclGL R q.2)
        = stableEvenInclGL R p.1 * (stableEvenInclGL R q.1 * stableOddInclGL R p.2) *
            stableOddInclGL R q.2 := by group
      _ = stableEvenInclGL R p.1 * (stableOddInclGL R p.2 * stableEvenInclGL R q.1) *
            stableOddInclGL R q.2 := by rw [hc]
      _ = _ := by group

/-- Evaluation of `stableBlockSumGL R` on finite-rank matrices of common size `n`. -/
theorem stableBlockSumGL_of {R : Type*} [Ring R] (n : ℕ) (u v : GL (Fin n) R) :
    stableBlockSumGL R
        (TauCeti.StableGeneralLinearGroup.of R n u, TauCeti.StableGeneralLinearGroup.of R n v) =
      TauCeti.StableGeneralLinearGroup.of R (2 * n) (interleaveGL n R (u, v)) := by
  simp only [stableBlockSumGL, MonoidHom.coe_mk, OneHom.coe_mk, stableEvenInclGL, stableOddInclGL,
    TauCeti.StableGeneralLinearGroup.lift_of, MonoidHom.comp_apply, MonoidHom.inl_apply,
    MonoidHom.inr_apply, ← map_mul]
  congr 2; ext <;> simp

/-- Interleaved stable block direct sum `E_∞(R) × E_∞(R) →* E_∞(R)`. -/
def stableBlockSumElementary (R : Type*) [Ring R] :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup R ×
        TauCeti.StableGeneralLinearGroup.elementarySubgroup R →*
      TauCeti.StableGeneralLinearGroup.elementarySubgroup R :=
  ((stableBlockSumGL R).comp
    ((TauCeti.StableGeneralLinearGroup.elementarySubgroup R).subtype.prodMap
      (TauCeti.StableGeneralLinearGroup.elementarySubgroup R).subtype)).codRestrict
    (TauCeti.StableGeneralLinearGroup.elementarySubgroup R) fun ⟨x, y⟩ ↦ by
      obtain ⟨m, u, hu, hux⟩ :=
        TauCeti.StableGeneralLinearGroup.mem_elementarySubgroup_iff.1 x.2
      obtain ⟨n, v, hv, hvy⟩ :=
        TauCeti.StableGeneralLinearGroup.mem_elementarySubgroup_iff.1 y.2
      obtain ⟨k, hmk, hnk⟩ := exists_ge_ge m n
      change stableBlockSumGL R (x.1, y.1) ∈ _
      rw [← hux, ← hvy, ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL hmk u,
        ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL hnk v, stableBlockSumGL_of]
      exact TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup
        (interleaveGL_mem_elementarySubgroup
          (TauCeti.map_stabilizeGL_elementarySubgroup_le hmk ⟨u, hu, rfl⟩)
          (TauCeti.map_stabilizeGL_elementarySubgroup_le hnk ⟨v, hv, rfl⟩))

private lemma stableConj_of_perm {K : ℕ} {R : Type*} [Ring R] (τ : Equiv.Perm (Fin K))
    {u v : GL (Fin K) R} (hu : u ∈ TauCeti.elementarySubgroup (Fin K) R)
    (hv : v ∈ TauCeti.elementarySubgroup (Fin K) R)
    (h : τ.symm.reindexGL R u = v) :
    TauCeti.StableGeneralLinearGroup.of R (K + K) (whiteheadConjElem R (permGL R τ)).1 *
        TauCeti.StableGeneralLinearGroup.of R K u *
        (TauCeti.StableGeneralLinearGroup.of R (K + K) (whiteheadConjElem R (permGL R τ)).1)⁻¹ =
      TauCeti.StableGeneralLinearGroup.of R K v := by
  rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (Nat.le_add_right K K) u,
    ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (Nat.le_add_right K K) v,
    ← map_inv, ← map_mul, ← map_mul]
  congr 1
  simpa [conjHom, elementaryStabilize] using congrArg Subtype.val
    (whiteheadConjElem_conj (permGL R τ) ⟨u, hu⟩ ⟨v, hv⟩
      ((permGL_conj_eq_reindexGL τ u).trans h))

/-- On finite rank `N`, swapping factors of `stableBlockSumElementary` is conjugation in `E_∞(R)`.
-/
theorem exists_conj_stableBlockSumElementary_comm (N : ℕ) (R : Type*) [Ring R] :
    ∃ w : TauCeti.StableGeneralLinearGroup.elementarySubgroup R,
      ∀ a b : TauCeti.elementarySubgroup (Fin N) R,
        conjHom w (stableBlockSumElementary R
            (elementaryToStable N R a, elementaryToStable N R b)) =
          stableBlockSumElementary R (elementaryToStable N R b, elementaryToStable N R a) := by
  let τ : Equiv.Perm (Fin (2 * N)) :=
    (interleaveEquiv N).symm.trans ((Equiv.sumComm (Fin N) (Fin N)).trans (interleaveEquiv N))
  refine ⟨elementaryToStable (2 * N + 2 * N) R (whiteheadConjElem R (permGL R τ)),
    fun a b ↦ Subtype.ext ?_⟩
  change TauCeti.StableGeneralLinearGroup.of R _ _ *
      stableBlockSumGL R (TauCeti.StableGeneralLinearGroup.of R N a.1,
        TauCeti.StableGeneralLinearGroup.of R N b.1) * _ =
    stableBlockSumGL R (TauCeti.StableGeneralLinearGroup.of R N b.1,
      TauCeti.StableGeneralLinearGroup.of R N a.1)
  rw [stableBlockSumGL_of, stableBlockSumGL_of]
  refine stableConj_of_perm τ (interleaveGL_mem_elementarySubgroup a.2 b.2)
    (interleaveGL_mem_elementarySubgroup b.2 a.2) ?_
  ext i j
  obtain ⟨x, rfl⟩ := (interleaveEquiv N).surjective i
  obtain ⟨y, rfl⟩ := (interleaveEquiv N).surjective j
  rcases x with x | x <;> rcases y with y | y <;>
    simp [τ, interleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply]

/-- On finite rank `N`, `stableBlockSumElementary` is associative up to conjugation in `E_∞(R)`.
-/
theorem exists_conj_stableBlockSumElementary_assoc (N : ℕ) (R : Type*) [Ring R] :
    ∃ w : TauCeti.StableGeneralLinearGroup.elementarySubgroup R,
      ∀ a b c : TauCeti.elementarySubgroup (Fin N) R,
        conjHom w (stableBlockSumElementary R
            (stableBlockSumElementary R (elementaryToStable N R a, elementaryToStable N R b),
              elementaryToStable N R c)) =
          stableBlockSumElementary R (elementaryToStable N R a,
            stableBlockSumElementary R (elementaryToStable N R b, elementaryToStable N R c)) := by
  let eL : (Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N) ≃ Fin (2 * (2 * N)) :=
    ((interleaveEquiv N).sumCongr (finSumFinEquiv.trans (finCongr (by omega)))).trans
      (interleaveEquiv (2 * N))
  let eR : (Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N) ≃ Fin (2 * (2 * N)) :=
    ((finSumFinEquiv.trans (finCongr (by omega))).sumCongr (interleaveEquiv N)).trans
      (interleaveEquiv (2 * N))
  let sw : (Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N) ≃ (Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N) :=
    { toFun := fun p ↦ match p with
        | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
        | Sum.inl (Sum.inr x) => Sum.inr (Sum.inl x)
        | Sum.inr (Sum.inl x) => Sum.inr (Sum.inr x)
        | Sum.inr (Sum.inr x) => Sum.inl (Sum.inr x)
      invFun := fun p ↦ match p with
        | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
        | Sum.inl (Sum.inr x) => Sum.inr (Sum.inr x)
        | Sum.inr (Sum.inl x) => Sum.inl (Sum.inr x)
        | Sum.inr (Sum.inr x) => Sum.inr (Sum.inl x)
      left_inv := fun p ↦ by rcases p with (x | x) | (x | x) <;> rfl
      right_inv := fun p ↦ by rcases p with (x | x) | (x | x) <;> rfl }
  let τ : Equiv.Perm (Fin (2 * (2 * N))) := eR.symm.trans (sw.symm.trans eL)
  refine ⟨elementaryToStable (2 * (2 * N) + 2 * (2 * N)) R (whiteheadConjElem R (permGL R τ)),
    fun a b c ↦ Subtype.ext ?_⟩
  let uL : GL (Fin (2 * (2 * N))) R := interleaveGL (2 * N) R
    (interleaveGL N R (a.1, b.1), TauCeti.stabilizeGL R (by omega : N ≤ 2 * N) c.1)
  let uR : GL (Fin (2 * (2 * N))) R := interleaveGL (2 * N) R
    (TauCeti.stabilizeGL R (by omega : N ≤ 2 * N) a.1, interleaveGL N R (b.1, c.1))
  have hL : (stableBlockSumElementary R (stableBlockSumElementary R
      (elementaryToStable N R a, elementaryToStable N R b), elementaryToStable N R c)).1 =
      TauCeti.StableGeneralLinearGroup.of R (2 * (2 * N)) uL := by
    change stableBlockSumGL R (stableBlockSumGL R (TauCeti.StableGeneralLinearGroup.of R N a.1,
      TauCeti.StableGeneralLinearGroup.of R N b.1),
      TauCeti.StableGeneralLinearGroup.of R N c.1) = _
    rw [stableBlockSumGL_of, ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL
      (by omega : N ≤ 2 * N) c.1, stableBlockSumGL_of]
  have hR : (stableBlockSumElementary R (elementaryToStable N R a, stableBlockSumElementary R
      (elementaryToStable N R b, elementaryToStable N R c))).1 =
      TauCeti.StableGeneralLinearGroup.of R (2 * (2 * N)) uR := by
    change stableBlockSumGL R (TauCeti.StableGeneralLinearGroup.of R N a.1,
      stableBlockSumGL R (TauCeti.StableGeneralLinearGroup.of R N b.1,
        TauCeti.StableGeneralLinearGroup.of R N c.1)) = _
    rw [stableBlockSumGL_of, ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL
      (by omega : N ≤ 2 * N) a.1, stableBlockSumGL_of]
  change TauCeti.StableGeneralLinearGroup.of R _ _ * _ * _ = _
  rw [hL, hR]
  refine stableConj_of_perm τ
    (interleaveGL_mem_elementarySubgroup (interleaveGL_mem_elementarySubgroup a.2 b.2)
      (TauCeti.map_stabilizeGL_elementarySubgroup_le (by omega) ⟨c.1, c.2, rfl⟩))
    (interleaveGL_mem_elementarySubgroup
      (TauCeti.map_stabilizeGL_elementarySubgroup_le (by omega) ⟨a.1, a.2, rfl⟩)
      (interleaveGL_mem_elementarySubgroup b.2 c.2)) ?_
  have hstab : ∀ (M : GL (Fin N) R), TauCeti.stabilizeGL R (by omega : N ≤ 2 * N) M =
      (finCongr (by omega : N + N = 2 * N)).reindexGL R (blockDiagGL N N R (M, 1)) := fun M ↦ by
    ext i j
    simp [TauCeti.coe_stabilizeGL_apply, Equiv.coe_reindexGL, Matrix.submatrix_apply,
      blockDiagGL_one_right, Matrix.one_apply, Fin.ext_iff]
  have hsymL : ∀ x : Fin N, finSumFinEquiv.symm (Fin.castAdd N x) = Sum.inl x := fun x ↦ by
    rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
  have hsymR : ∀ x : Fin N, finSumFinEquiv.symm (Fin.natAdd N x) = Sum.inr x := fun x ↦ by
    rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
  have hsymR' : ∀ x : Fin N, finSumFinEquiv.symm (Fin.addNat x N) = Sum.inr x := fun x ↦ by
    have : Fin.addNat x N = Fin.natAdd N x := Fin.ext (Nat.add_comm _ _)
    rw [this, hsymR]
  ext i j
  obtain ⟨x, rfl⟩ := eR.surjective i
  obtain ⟨y, rfl⟩ := eR.surjective j
  have hτ : ∀ p, τ (eR p) = eL (sw.symm p) := fun p ↦ by simp [τ]
  simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply, Equiv.symm_symm, hτ]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [uL, uR, hstab, eL, eR, sw, interleaveGL, blockDiagGL, Equiv.coe_reindexGL,
      Matrix.submatrix_apply, hsymL, hsymR']

/-- On finite rank `N`, `a ↦ stableBlockSumElementary R (ι_N a, 1)` is conjugate in `E_∞(R)` to
`ι_N`. -/
theorem exists_conj_stableBlockSumElementary_one_right (N : ℕ) (R : Type*) [Ring R] :
    ∃ w : TauCeti.StableGeneralLinearGroup.elementarySubgroup R,
      ∀ a : TauCeti.elementarySubgroup (Fin N) R,
        conjHom w (stableBlockSumElementary R (elementaryToStable N R a, 1)) =
          elementaryToStable N R a := by
  let τ : Equiv.Perm (Fin (2 * N)) :=
    (finSumFinEquiv.trans (finCongr (by omega : N + N = 2 * N))).symm.trans (interleaveEquiv N)
  refine ⟨elementaryToStable (2 * N + 2 * N) R (whiteheadConjElem R (permGL R τ)),
    fun a ↦ Subtype.ext ?_⟩
  have h1 : (1 : TauCeti.StableGeneralLinearGroup.elementarySubgroup R) =
      elementaryToStable N R 1 := (map_one _).symm
  change TauCeti.StableGeneralLinearGroup.of R _ _ *
      (stableBlockSumElementary R (elementaryToStable N R a, 1)).1 * _ =
    TauCeti.StableGeneralLinearGroup.of R N a.1
  rw [h1]
  change TauCeti.StableGeneralLinearGroup.of R _ _ *
      stableBlockSumGL R (TauCeti.StableGeneralLinearGroup.of R N a.1,
        TauCeti.StableGeneralLinearGroup.of R N 1) * _ = _
  rw [stableBlockSumGL_of,
    ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (by omega : N ≤ 2 * N) a.1]
  refine stableConj_of_perm τ (interleaveGL_mem_elementarySubgroup a.2 (one_mem _))
    (TauCeti.map_stabilizeGL_elementarySubgroup_le (by omega) ⟨a.1, a.2, rfl⟩) ?_
  have hsymR' : ∀ x : Fin N, finSumFinEquiv.symm (Fin.addNat x N) = Sum.inr x := fun x ↦ by
    have : Fin.addNat x N = Fin.natAdd N x := Fin.ext (Nat.add_comm _ _)
    rw [this, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
  ext i j
  obtain ⟨x, rfl⟩ := (finSumFinEquiv.trans (finCongr (by omega : N + N = 2 * N))).surjective i
  obtain ⟨y, rfl⟩ := (finSumFinEquiv.trans (finCongr (by omega : N + N = 2 * N))).surjective j
  rcases x with x | x <;> rcases y with y | y <;>
    simp [τ, interleaveGL, Equiv.coe_reindexGL, Matrix.submatrix_apply,
      TauCeti.coe_stabilizeGL_apply, Matrix.one_apply, Fin.ext_iff, hsymR',
      show x.1 ≠ y.1 + N by omega, show x.1 + N ≠ y.1 by omega,
      show ¬ (x.1 + N < N) by omega, show ¬ (y.1 + N < N) by omega]

end BlockDirectSum

end PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpaceStructure
