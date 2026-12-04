module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.GeneralizedMatrixAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Diagonal Compatibility and Partition Trace Ideals for Generalized Matrix Algebras

This file develops compatibility of determinant laws with generalized matrix algebra (GMA)
structures, defines partition trace ideals and reducibility along binary block partitions modulo
an ideal, and establishes the diagonal evaluation and cross-block vanishing identities used in the
characteristic-free reducibility ideal theorem (Bellaïche–Chenevier 2009, Chapter 1, §1.5).

## Main Definitions

* `GeneralizedMatrixAlgebra.GMAStructure.diagEmbedding`: the diagonal block algebra embedding
  `∏ i, M_{d i}(A) →ₐ[A] R`.
* `GeneralizedMatrixAlgebra.GMAStructure.diagEmbeddingBaseChange`: base-changed diagonal block
  embedding `(∀ i, M_{d i}(B)) →ₐ[B] (B ⊗[A] R)`.
* `GeneralizedMatrixAlgebra.diagDetLaw`: the canonical degree-`∑ d_i` determinant law on
  `∏ i, M_{d i}(B)`.
* `GeneralizedMatrixAlgebra.partitionDeg`: total block degree `∑_{P i = b} d_i` of a binary
  partition part.
* `GeneralizedMatrixAlgebra.diagDetLawPart`: partial block-diagonal determinant law
  `M ↦ ∏_{P i = b} det(M i)`.
* `GeneralizedMatrixAlgebra.IsCompatibleDetLaw`: compatibility of a determinant law with an
  intrinsic GMA structure on the diagonal block subalgebra.
* `GeneralizedMatrixAlgebra.GMAStructure.partitionTraceIdeal`: the supremum
  `⨆_{P i ≠ P j} I_{i,j}` of cross-partition trace ideals.
* `GeneralizedMatrixAlgebra.IsReducibleAlong`: reducibility of a GMA determinant law along a
  binary partition modulo an ideal `I : Ideal A`.

## Main Results

* `GeneralizedMatrixAlgebra.partitionDeg_add`: the two partition degrees sum to `∑ i, d i`.
* `GeneralizedMatrixAlgebra.eval_diagDetLawPart_one_add_single`: evaluation of `diagDetLawPart` on
  elementary rank-one perturbations.
* `GeneralizedMatrixAlgebra.eval_diagDetLaw_scale_part`: evaluation of a compatible determinant law
  on partition-scaled idempotent combinations.
* `GeneralizedMatrixAlgebra.eval_baseChange_cut_diagEmbeddingBaseChange`: diagonal compatibility of
  the partition-cut determinant law `z ↦ D_B(e_b z e_b + e_{!b})`.
* `GeneralizedMatrixAlgebra.cross_block_mul_eq_zero` and
  `GeneralizedMatrixAlgebra.eval_one_add_cross_eq_one`: vanishing of cross-partition products and
  unipotence invariance modulo ideals containing the partition trace ideal.
-/

open scoped TensorProduct Matrix
open TensorProduct

namespace GeneralizedMatrixAlgebra

public noncomputable section

universe u v w

/-! ### 1. Internal Matrix and Base-Change Helpers -/

section SharedHelpers

private lemma baseChange_one_eq {B : Type w} [CommRing B] {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    [Algebra B R₁] [Algebra B R₂] {S : Type*} [CommRing S] [Algebra B S] (f : R₁ →ₐ[B] R₂) :
    f.toLinearMap.baseChange S (1 : S ⊗[B] R₁) = 1 := by
  change (1 : S) ⊗ₜ[B] f 1 = (1 : S) ⊗ₜ[B] (1 : R₂); rw [map_one]

private lemma matrixEquivTensor_symm_tmul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Type w} [CommRing B] {S : Type*} [CommRing S] [Algebra B S]
    (s : S) (M : Matrix ι ι B) (k l : ι) :
    (matrixEquivTensor ι B S).symm (s ⊗ₜ[B] M) k l = s * algebraMap B S (M k l) := by
  rw [matrixEquivTensor_apply_symm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

private lemma reindexAlgEquiv_apply_entry {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {B : Type w} [CommRing B] (e : m ≃ n)
    (M : Matrix m m B) (k l : n) :
    (Matrix.reindexAlgEquiv B B e).toAlgHom M k l = M (e.symm k) (e.symm l) := by
  change (Matrix.reindexAlgEquiv B B e) M k l = _
  rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]

end SharedHelpers

/-! ### 2. Diagonal Embeddings, Partial Determinant Laws, and Compatibility -/

section DiagonalCompatibility

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {r : ℕ} {d : Fin r → ℕ}

/-- The diagonal block algebra `∏ i : Fin r, M_{d i}(A)` embedded into `R` via a GMA datum `E`. -/
def GMAStructure.diagEmbedding (E : GMAStructure A R d) :
    (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) A) →ₐ[A] R where
  toFun M := ∑ i : Fin r, ((E.blockEquiv i).symm (M i)).1
  map_one' := by
    simp only [Pi.one_apply, map_one, IsIdempotentElem.Corner.val_one]
    exact E.completeOrthogonal.complete
  map_mul' M N := by
    symm; simp only [Pi.mul_apply, map_mul, IsIdempotentElem.Corner.val_mul]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [← (E.completeOrthogonal.idem i).corner_val_mul ((E.blockEquiv i).symm (M i)),
      ← (E.completeOrthogonal.idem j).mul_corner_val ((E.blockEquiv j).symm (N j)),
      mul_assoc, ← mul_assoc (E.idem i), E.completeOrthogonal.ortho hji.symm, zero_mul, mul_zero]
  map_zero' := by simp
  map_add' M N := by
    simp only [Pi.add_apply, map_add, IsIdempotentElem.Corner.val_add, Finset.sum_add_distrib]
  commutes' a := by
    simp only [Pi.algebraMap_apply, AlgEquiv.commutes]
    simp only [Algebra.algebraMap_eq_smul_one, IsIdempotentElem.Corner.val_smul,
      IsIdempotentElem.Corner.val_one, ← Finset.smul_sum, E.completeOrthogonal.complete]

theorem GMAStructure.diagEmbedding_apply (E : GMAStructure A R d)
    (M : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) A) :
    E.diagEmbedding M = ∑ i : Fin r, ((E.blockEquiv i).symm (M i)).1 := by rfl

@[simp]
theorem GMAStructure.diagEmbedding_single_one (E : GMAStructure A R d) (i : Fin r) :
    E.diagEmbedding (Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) A)) = E.idem i := by
  classical
  rw [GMAStructure.diagEmbedding_apply,
    Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

@[simp]
theorem GMAStructure.diagEmbedding_single_matrixSingle (E : GMAStructure A R d) (i : Fin r)
    (a b : Fin (d i)) :
    E.diagEmbedding (Pi.single i (Matrix.single a b (1 : A))) = E.matrixUnit i a b := by
  classical
  rw [GMAStructure.diagEmbedding_apply,
    Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Pi.single_eq_same, E.matrixUnit_def]

/-- Base-changed diagonal block embedding `(∀ i, M_{d i}(B)) →ₐ[B] (B ⊗[A] R)`. -/
def GMAStructure.diagEmbeddingBaseChange (E : GMAStructure A R d) (B : Type w) [CommRing B]
    [Algebra A B] :
    (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B) →ₐ[B] (B ⊗[A] R) where
  toFun M := ∑ i : Fin r, ∑ a : Fin (d i), ∑ b : Fin (d i), M i a b ⊗ₜ[A] E.matrixUnit i a b
  map_one' := by
    have h1 : ∀ i : Fin r, (∑ a : Fin (d i), ∑ b : Fin (d i),
        (1 : Matrix (Fin (d i)) (Fin (d i)) B) a b ⊗ₜ[A] E.matrixUnit i a b) =
        (1 : B) ⊗ₜ[A] E.idem i := fun i ↦ by
      rw [← E.sum_matrixUnit_diag i, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm])
        (fun ha ↦ absurd (Finset.mem_univ a) ha), Matrix.one_apply_eq]
    simp_rw [Pi.one_apply, h1]; rw [← TensorProduct.tmul_sum, E.completeOrthogonal.complete]; rfl
  map_mul' M N := by
    have hterm : ∀ (i : Fin r) (a b : Fin (d i)),
        (M i a b ⊗ₜ[A] E.matrixUnit i a b) *
          (∑ j : Fin r, ∑ c : Fin (d j), ∑ f : Fin (d j),
            N j c f ⊗ₜ[A] E.matrixUnit j c f) =
        ∑ f : Fin (d i), (M i a b * N i b f) ⊗ₜ[A] E.matrixUnit i a f := fun i a b ↦ by
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [Finset.mul_sum, Finset.sum_eq_single b]
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by
            rw [Algebra.TensorProduct.tmul_mul_tmul, E.matrixUnit_mul_same]
        · intro c _ hcb; rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun f _ ↦ by
            rw [Algebra.TensorProduct.tmul_mul_tmul, E.matrixUnit_mul_of_ne_col i a hcb.symm f,
              TensorProduct.tmul_zero]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro j _ hji; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun f _ ↦ by
          rw [Algebra.TensorProduct.tmul_mul_tmul, E.matrixUnit_mul_of_ne_idx hji.symm,
            TensorProduct.tmul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    symm; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]; simp_rw [hterm i a]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Pi.mul_apply, Matrix.mul_apply, TensorProduct.sum_tmul]
  map_zero' := by simp
  map_add' M N := by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
  commutes' b := by
    have h1 : ∀ i : Fin r, (∑ a : Fin (d i), ∑ c : Fin (d i),
        (algebraMap B (Matrix (Fin (d i)) (Fin (d i)) B) b) a c ⊗ₜ[A] E.matrixUnit i a c) =
        b ⊗ₜ[A] E.idem i := fun i ↦ by
      rw [← E.sum_matrixUnit_diag i, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [Matrix.algebraMap_matrix_apply, hca.symm])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      simp [Matrix.algebraMap_matrix_apply]
    simp_rw [Pi.algebraMap_apply, h1]
    rw [← TensorProduct.tmul_sum, E.completeOrthogonal.complete]; rfl

theorem GMAStructure.diagEmbeddingBaseChange_apply (E : GMAStructure A R d) (B : Type w)
    [CommRing B] [Algebra A B] (M : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B) :
    E.diagEmbeddingBaseChange B M =
      ∑ i : Fin r, ∑ a : Fin (d i), ∑ b : Fin (d i), M i a b ⊗ₜ[A] E.matrixUnit i a b := by rfl

@[simp]
theorem GMAStructure.diagEmbeddingBaseChange_single_matrixSingle (E : GMAStructure A R d)
    (B : Type w) [CommRing B] [Algebra A B] (i : Fin r) (a b : Fin (d i)) :
    E.diagEmbeddingBaseChange B (Pi.single i (Matrix.single a b (1 : B))) =
      (1 : B) ⊗ₜ[A] E.matrixUnit i a b := by
  classical
  rw [GMAStructure.diagEmbeddingBaseChange_apply,
    Finset.sum_eq_single i (fun l _ hli ↦ by simp [Pi.single_eq_of_ne hli])
      (fun h ↦ absurd (Finset.mem_univ i) h),
    Pi.single_eq_same,
    Finset.sum_eq_single a (fun p _ hp ↦ by simp [hp.symm])
      (fun h ↦ absurd (Finset.mem_univ a) h),
    Finset.sum_eq_single b (fun q _ hq ↦ by simp [hq.symm])
      (fun h ↦ absurd (Finset.mem_univ b) h),
    Matrix.single_apply_same]

private def ofMatrixDetFin (B : Type w) [CommRing B] (n : ℕ) :
    PolynomialLaw.DeterminantLaw B (Matrix (Fin n) (Fin n) B) n where
  toPolynomialLaw := (PolynomialLaw.DeterminantLaw.ofMatrixDet B (Fin n)).toPolynomialLaw
  isHomogeneous := by
    simpa [Fintype.card_fin] using
      (PolynomialLaw.DeterminantLaw.ofMatrixDet B (Fin n)).isHomogeneous
  isMultiplicative := (PolynomialLaw.DeterminantLaw.ofMatrixDet B (Fin n)).isMultiplicative

private lemma eval_ofMatrixDetFin (B : Type w) [CommRing B] (n : ℕ)
    (S : Type*) [CommRing S] [Algebra B S] (z : S ⊗[B] Matrix (Fin n) (Fin n) B) :
    (ofMatrixDetFin B n).eval S z = ((matrixEquivTensor (Fin n) B S).symm z).det := by
  rw [PolynomialLaw.DeterminantLaw.eval_def]
  change TensorProduct.rid B S
    ((PolynomialLaw.DeterminantLaw.ofMatrixDet B (Fin n)).toPolynomialLaw.toFun S z) = _
  rw [← PolynomialLaw.DeterminantLaw.eval_def, PolynomialLaw.DeterminantLaw.eval_ofMatrixDet]

private def blockDiagMat {B : Type w} [CommRing B]
    (M : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B) :
    Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) B :=
  Matrix.of fun p q ↦ if h : p.1 = q.1 then M p.1 p.2 (h ▸ q.2) else 0

private def blockDiagAlgHom (B : Type w) [CommRing B] (d : Fin r → ℕ) :
    (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B) →ₐ[B]
      Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) B where
  toFun := blockDiagMat
  map_one' := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp only [blockDiagMat, Matrix.of_apply, Pi.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  map_mul' M N := by
    ext ⟨i, a⟩ ⟨k, c⟩
    simp only [blockDiagMat, Matrix.of_apply, Pi.mul_apply, Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  map_zero' := by ext ⟨i, a⟩ ⟨j, b⟩; simp [blockDiagMat]
  map_add' M N := by ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [blockDiagMat, h]
  commutes' b := by
    ext ⟨i, a⟩ ⟨j, c⟩
    simp only [blockDiagMat, Matrix.of_apply, Pi.algebraMap_apply, Matrix.algebraMap_matrix_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]

private noncomputable def sigmaFinEquiv (d : Fin r → ℕ) :
    (Σ i : Fin r, Fin (d i)) ≃ Fin (∑ i : Fin r, d i) :=
  (Fintype.equivFin (Σ i : Fin r, Fin (d i))).trans (finCongr (by rw [Fintype.card_sigma]; simp))

/-- The canonical degree-`∑ d_i` determinant law on the diagonal block algebra `∏ i, M_{d_i}(A)`. -/
def diagDetLaw (B : Type w) [CommRing B] (d : Fin r → ℕ) :
    PolynomialLaw.DeterminantLaw B (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B)
      (∑ i : Fin r, d i) :=
  (ofMatrixDetFin B (∑ i : Fin r, d i)).compAlgHom <|
    (Matrix.reindexAlgEquiv B B (sigmaFinEquiv d)).toAlgHom.comp (blockDiagAlgHom B d)

/-- Evaluating `diagDetLaw B d` on `z` equals the determinant of the corresponding block-diagonal
matrix over `S` indexed by `Σ i, Fin (d i)`. -/
theorem eval_diagDetLaw_eq_det_sigma (B : Type w) [CommRing B] (d : Fin r → ℕ)
    (S : Type*) [CommRing S] [Algebra B S]
    (z : S ⊗[B] (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B)) :
    (diagDetLaw B d).eval S z =
      (Matrix.of fun (p q : Σ i : Fin r, Fin (d i)) ↦
        if h : p.1 = q.1 then
          ((matrixEquivTensor (Fin (d p.1)) B S).symm
            ((Pi.evalAlgHom B (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) B) p.1).toLinearMap.baseChange
              S z)) p.2 (h ▸ q.2)
        else 0).det := by
  classical
  rw [diagDetLaw, PolynomialLaw.DeterminantLaw.eval_compAlgHom, eval_ofMatrixDetFin]
  rw [← Matrix.det_reindex_self (sigmaFinEquiv d).symm]
  congr 1
  ext p q
  induction z using TensorProduct.inductionOn with
  | tmul s M =>
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, matrixEquivTensor_symm_tmul_apply,
      AlgHom.comp_apply, reindexAlgEquiv_apply_entry, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    change s * algebraMap B S (blockDiagMat M p q) = _
    simp only [blockDiagMat, Matrix.of_apply, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply,
      Pi.evalAlgHom_apply, matrixEquivTensor_symm_tmul_apply]
    split_ifs <;> simp
  | add x y hx hy =>
    simp only [map_add, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.of_apply] at hx hy ⊢
    rw [hx, hy]
    split_ifs <;> simp

/-- Total degree of the blocks selected by `P i = b` in a binary partition `P : Fin r → Bool`. -/
def partitionDeg (d : Fin r → ℕ) (P : Fin r → Bool) (b : Bool) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), d i

theorem partitionDeg_def (d : Fin r → ℕ) (P : Fin r → Bool) (b : Bool) :
    partitionDeg d P b = ∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), d i := by rfl

theorem partitionDeg_add (d : Fin r → ℕ) (P : Fin r → Bool) :
    partitionDeg d P true + partitionDeg d P false = ∑ i : Fin r, d i := by
  have h : Finset.univ.filter (fun i : Fin r ↦ P i = false) =
      Finset.univ.filter (fun i : Fin r ↦ ¬ P i = true) := by ext i; cases P i <;> simp
  rw [partitionDeg, partitionDeg, h, Finset.sum_filter_add_sum_filter_not]

private noncomputable def partSigmaEquiv (d : Fin r → ℕ) (P : Fin r → Bool) (b : Bool) :
    (Σ i : {i : Fin r // P i = b}, Fin (d i.1)) ≃ Fin (partitionDeg d P b) :=
  (Fintype.equivFin _).trans <| finCongr <| by
    rw [Fintype.card_sigma, partitionDeg]; simp only [Fintype.card_fin]
    exact (Finset.sum_subtype (Finset.univ.filter fun i ↦ P i = b) (fun _ ↦ by simp) d).symm

private noncomputable def blockDiagPartAlgHom (B : Type w) [CommRing B] (d : Fin r → ℕ)
    (P : Fin r → Bool) (b : Bool) :
    (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B) →ₐ[B]
      Matrix (Fin (partitionDeg d P b)) (Fin (partitionDeg d P b)) B :=
  (Matrix.reindexAlgEquiv B B (partSigmaEquiv d P b)).toAlgHom.comp
    { toFun := fun M ↦ Matrix.of fun p q ↦ if h : p.1 = q.1 then M p.1.1 p.2 (h ▸ q.2) else 0
      map_one' := by
        ext ⟨i, a⟩ ⟨j, c⟩; simp only [Matrix.of_apply, Pi.one_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      map_mul' := fun M N ↦ by
        ext ⟨i, a⟩ ⟨k, c⟩
        simp only [Matrix.of_apply, Pi.mul_apply, Matrix.mul_apply, Fintype.sum_sigma]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      map_zero' := by ext ⟨i, a⟩ ⟨j, c⟩; simp
      map_add' := fun M N ↦ by ext ⟨i, a⟩ ⟨j, c⟩; by_cases h : i = j <;> simp [h]
      commutes' := fun c ↦ by
        ext ⟨i, a⟩ ⟨j, e⟩
        simp only [Matrix.of_apply, Pi.algebraMap_apply, Matrix.algebraMap_matrix_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h] }

private lemma blockDiagPartAlgHom_apply_entry {B : Type w} [CommRing B] (P : Fin r → Bool)
    (b : Bool) (M : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B)
    (k l : Fin (partitionDeg d P b)) :
    let e := partSigmaEquiv d P b
    blockDiagPartAlgHom B d P b M k l =
      if h : (e.symm k).1 = (e.symm l).1 then M (e.symm k).1.1 (e.symm k).2 (h ▸ (e.symm l).2)
      else 0 := by
  intro e; dsimp only [blockDiagPartAlgHom, AlgHom.comp_apply]
  rw [reindexAlgEquiv_apply_entry]; rfl

/-- The partial diagonal determinant law `M ↦ ∏_{P i = b} det(M i)` of degree
`partitionDeg d P b`. -/
def diagDetLawPart (B : Type w) [CommRing B] (d : Fin r → ℕ) (P : Fin r → Bool) (b : Bool) :
    PolynomialLaw.DeterminantLaw B (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B)
      (partitionDeg d P b) :=
  (ofMatrixDetFin B (partitionDeg d P b)).compAlgHom (blockDiagPartAlgHom B d P b)

/-- Compatibility of a determinant law `D` with an intrinsic GMA structure `E`: restricting `D`
to the diagonal block subalgebra `∏ i, M_{d_i}(A)` yields the block-diagonal determinant law. -/
def IsCompatibleDetLaw (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) : Prop :=
  D.compAlgHom E.diagEmbedding = diagDetLaw A d

@[simp]
theorem isCompatibleDetLaw_iff (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) :
    IsCompatibleDetLaw D E ↔ D.compAlgHom E.diagEmbedding = diagDetLaw A d := by rfl

/-- The reducibility ideal attached to a binary block partition `P : Fin r → Bool`, defined as
the supremum of all cross-partition trace ideals `I_{i,j}` with `P i ≠ P j`. -/
def GMAStructure.partitionTraceIdeal (E : GMAStructure A R d) (hd : ∀ i, 0 < d i)
    (P : Fin r → Bool) : Ideal A :=
  ⨆ (i : Fin r) (j : Fin r) (_ : P i ≠ P j), E.traceIdeal hd i j

theorem GMAStructure.partitionTraceIdeal_def (E : GMAStructure A R d) (hd : ∀ i, 0 < d i)
    (P : Fin r → Bool) :
    E.partitionTraceIdeal hd P =
      ⨆ (i : Fin r) (j : Fin r) (_ : P i ≠ P j), E.traceIdeal hd i j := by rfl

@[simp]
theorem GMAStructure.partitionTraceIdeal_le_iff (E : GMAStructure A R d) (hd : ∀ i, 0 < d i)
    (P : Fin r → Bool) (I : Ideal A) :
    E.partitionTraceIdeal hd P ≤ I ↔ ∀ i j : Fin r, P i ≠ P j → E.traceIdeal hd i j ≤ I := by
  simp only [partitionTraceIdeal, iSup_le_iff]

/-- Reducibility of a GMA determinant law `(D, E)` along a binary partition `P` modulo an ideal
`I : Ideal A`: over `A ⧸ I`, `D` factors as `D₁ · D₂` with `D₁`, `D₂` adapted to the `true` and
`false` parts of `P` on the diagonal block subalgebra. -/
def IsReducibleAlong (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (P : Fin r → Bool) (I : Ideal A) : Prop :=
  ∃ (D₁ : PolynomialLaw.DeterminantLaw (A ⧸ I) ((A ⧸ I) ⊗[A] R) (partitionDeg d P true))
    (D₂ : PolynomialLaw.DeterminantLaw (A ⧸ I) ((A ⧸ I) ⊗[A] R) (partitionDeg d P false)),
    (D.baseChange (A ⧸ I)).toPolynomialLaw = (D₁.mul D₂).toPolynomialLaw ∧
    D₁.compAlgHom (E.diagEmbeddingBaseChange (A ⧸ I)) = diagDetLawPart (A ⧸ I) d P true ∧
    D₂.compAlgHom (E.diagEmbeddingBaseChange (A ⧸ I)) = diagDetLawPart (A ⧸ I) d P false

theorem isReducibleAlong_iff (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (E : GMAStructure A R d) (P : Fin r → Bool) (I : Ideal A) :
    IsReducibleAlong D E P I ↔
      ∃ (D₁ : PolynomialLaw.DeterminantLaw (A ⧸ I) ((A ⧸ I) ⊗[A] R) (partitionDeg d P true))
        (D₂ : PolynomialLaw.DeterminantLaw (A ⧸ I) ((A ⧸ I) ⊗[A] R) (partitionDeg d P false)),
        (D.baseChange (A ⧸ I)).toPolynomialLaw = (D₁.mul D₂).toPolynomialLaw ∧
        D₁.compAlgHom (E.diagEmbeddingBaseChange (A ⧸ I)) = diagDetLawPart (A ⧸ I) d P true ∧
        D₂.compAlgHom (E.diagEmbeddingBaseChange (A ⧸ I)) =
          diagDetLawPart (A ⧸ I) d P false := by rfl

/-! ### 3. Diagonal Evaluation and Cross-Block Vanishing Identities -/

/-- Evaluation of `diagDetLawPart` on a single diagonal rank-one perturbation `1 + s ⊗ E_{i; a,a}`:
returns `1 + s` if `P i = b` and `1` otherwise. -/
@[simp]
theorem eval_diagDetLawPart_one_add_single {B : Type w} [CommRing B]
    {S : Type*} [CommRing S] [Algebra B S] (P : Fin r → Bool) (b : Bool)
    (i : Fin r) (a : Fin (d i)) (s : S) :
    (diagDetLawPart B d P b).eval S
        (1 + s ⊗ₜ[B] Pi.single i (Matrix.single a a (1 : B))) =
      if P i = b then 1 + s else 1 := by
  classical
  rw [diagDetLawPart, PolynomialLaw.DeterminantLaw.eval_compAlgHom, eval_ofMatrixDetFin, map_add,
    baseChange_one_eq, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply]
  let e := partSigmaEquiv d P b
  rw [← Matrix.det_reindex_self e.symm]
  by_cases hPi : P i = b
  · let p₀ : Σ j : {j : Fin r // P j = b}, Fin (d j.1) := ⟨⟨i, hPi⟩, a⟩
    have hdiag : Matrix.reindex e.symm e.symm
        ((matrixEquivTensor (Fin (partitionDeg d P b)) B S).symm
          (1 + s ⊗ₜ[B] blockDiagPartAlgHom B d P b (Pi.single i (Matrix.single a a (1 : B))))) =
        Matrix.diagonal fun p ↦ if p = p₀ then 1 + s else 1 := by
      ext ⟨⟨i₁, hi₁⟩, a₁⟩ ⟨⟨i₂, hi₂⟩, a₂⟩
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, map_add, map_one,
        Matrix.add_apply, Matrix.one_apply, matrixEquivTensor_symm_tmul_apply,
        blockDiagPartAlgHom_apply_entry, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Matrix.diagonal_apply]
      by_cases h12 : i₁ = i₂
      · subst h12
        have heq : (⟨i₁, hi₁⟩ : {j : Fin r // P j = b}) = ⟨i₁, hi₂⟩ := rfl
        simp only [heq, ↓reduceDIte]
        by_cases hi : i₁ = i
        · subst hi
          by_cases ha1 : a₁ = a <;> by_cases ha2 : a₂ = a
          · subst ha1; subst ha2; simp [p₀]
          · subst ha1; simp [Ne.symm ha2]
          · subst ha2; simp [ha1, Ne.symm ha1]
          · by_cases ha12 : a₁ = a₂
            · subst ha12; simp [p₀, ha1, Ne.symm ha1]
            · simp [Ne.symm ha1, ha12]
        · by_cases ha12 : a₁ = a₂
          · subst ha12; simp [p₀, hi]
          · simp [hi, ha12]
      · have hne_sub : (⟨i₁, hi₁⟩ : {j : Fin r // P j = b}) ≠ ⟨i₂, hi₂⟩ :=
          fun h ↦ h12 (congrArg Subtype.val h)
        have hne_sig : (⟨⟨i₁, hi₁⟩, a₁⟩ : Σ j : {j : Fin r // P j = b}, Fin (d j.1)) ≠
            ⟨⟨i₂, hi₂⟩, a₂⟩ := fun h ↦ hne_sub (congrArg Sigma.fst h)
        have hne_e : e ⟨⟨i₁, hi₁⟩, a₁⟩ ≠ e ⟨⟨i₂, hi₂⟩, a₂⟩ := fun h ↦ hne_sig (e.injective h)
        simp [hne_sub, hne_sig, hne_e]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_single p₀ (fun p _ hp ↦ by simp [hp])
      (fun h ↦ absurd (Finset.mem_univ p₀) h)]
    simp [hPi]
  · have hzero : Matrix.reindex e.symm e.symm
        ((matrixEquivTensor (Fin (partitionDeg d P b)) B S).symm
          (1 + s ⊗ₜ[B] blockDiagPartAlgHom B d P b (Pi.single i (Matrix.single a a (1 : B))))) =
        1 := by
      ext ⟨⟨i₁, hi₁⟩, a₁⟩ ⟨⟨i₂, hi₂⟩, a₂⟩
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, map_add, map_one,
        Matrix.add_apply, Matrix.one_apply, Matrix.one_apply, matrixEquivTensor_symm_tmul_apply,
        blockDiagPartAlgHom_apply_entry, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hne : i₁ ≠ i := fun h ↦ hPi (h ▸ hi₁)
      have heiff : e ⟨⟨i₁, hi₁⟩, a₁⟩ = e ⟨⟨i₂, hi₂⟩, a₂⟩ ↔
          (⟨⟨i₁, hi₁⟩, a₁⟩ : Σ j : {j : Fin r // P j = b}, Fin (d j.1)) = ⟨⟨i₂, hi₂⟩, a₂⟩ :=
        e.injective.eq_iff
      by_cases h12 : i₁ = i₂
      · subst h12
        simp [heiff, Pi.single_eq_of_ne hne]
      · have hne_sub : (⟨i₁, hi₁⟩ : {j : Fin r // P j = b}) ≠ ⟨i₂, hi₂⟩ :=
          fun h ↦ h12 (congrArg Subtype.val h)
        simp [heiff, hne_sub]
    rw [hzero, Matrix.det_one]
    simp [hPi]

/-- Evaluating a compatible determinant law on `s • e_b + e_{!b}` yields
`s ^ partitionDeg d P b`. -/
theorem eval_diagDetLaw_scale_part (E : GMAStructure A R d)
    {D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i)} (hD : IsCompatibleDetLaw D E)
    (P : Fin r → Bool) (b : Bool) (S : Type*) [CommRing S] [Algebra A S] (s : S) :
    D.eval S (s • (∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), (1 : S) ⊗ₜ[A] E.idem i) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b), (1 : S) ⊗ₜ[A] E.idem j)) =
      s ^ partitionDeg d P b := by
  classical
  let z : S ⊗[A] (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) A) :=
    (∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), s ⊗ₜ[A] Pi.single i 1) +
      (∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b), (1 : S) ⊗ₜ[A] Pi.single j 1)
  have hz : E.diagEmbedding.toLinearMap.baseChange S z =
      s • (∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), (1 : S) ⊗ₜ[A] E.idem i) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b), (1 : S) ⊗ₜ[A] E.idem j) := by
    simp only [z, map_add, map_sum, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply,
      GMAStructure.diagEmbedding_single_one, Finset.smul_sum, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  rw [← hz, ← D.eval_compAlgHom E.diagEmbedding S z, (isCompatibleDetLaw_iff D E).mp hD,
    eval_diagDetLaw_eq_det_sigma]
  have hmat : (Matrix.of fun (p q : Σ i : Fin r, Fin (d i)) ↦
        if h : p.1 = q.1 then
          ((matrixEquivTensor (Fin (d p.1)) A S).symm
            ((Pi.evalAlgHom A (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) A)
              p.1).toLinearMap.baseChange S z)) p.2 (h ▸ q.2)
        else 0) =
      Matrix.diagonal fun p : Σ i : Fin r, Fin (d i) ↦ if P p.1 = b then s else 1 := by
    ext ⟨i, a⟩ ⟨j, c⟩
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, z, map_add, map_sum, LinearMap.baseChange_tmul,
        AlgHom.toLinearMap_apply, Pi.evalAlgHom_apply, Matrix.add_apply, Matrix.sum_apply,
        matrixEquivTensor_symm_tmul_apply]
      by_cases hPb : P i = b
      · have hnot : P i ≠ !b := by rw [hPb]; cases b <;> decide
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne (Ne.symm hki)])
            (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPb⟩) h),
          Finset.sum_eq_zero (fun k hk ↦ by
            have hki : k ≠ i := fun h ↦ hnot (h ▸ (Finset.mem_filter.mp hk).2)
            simp [Pi.single_eq_of_ne (Ne.symm hki)]),
          add_zero, Pi.single_eq_same, ite_eq_left_iff.mpr (fun h ↦ absurd hPb h)]
        by_cases hac : a = c
        · subst hac; simp
        · have hne : (⟨i, a⟩ : Σ k : Fin r, Fin (d k)) ≠ ⟨i, c⟩ :=
            fun h ↦ hac (by cases h; rfl)
          simp [hac, hne]
      · have hnot : P i = !b := by cases h1 : P i <;> cases b <;> simp_all
        rw [Finset.sum_eq_zero (fun k hk ↦ by
            have hki : k ≠ i := fun h ↦ hPb (h ▸ (Finset.mem_filter.mp hk).2)
            simp [Pi.single_eq_of_ne (Ne.symm hki)]),
          zero_add,
          Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne (Ne.symm hki)])
            (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩) h),
          Pi.single_eq_same, ite_eq_right_iff.mpr (fun h ↦ absurd h hPb)]
        by_cases hac : a = c
        · subst hac; simp
        · have hne : (⟨i, a⟩ : Σ k : Fin r, Fin (d k)) ≠ ⟨i, c⟩ :=
            fun h ↦ hac (by cases h; rfl)
          simp [hac, hne]
    · have hne : (⟨i, a⟩ : Σ k : Fin r, Fin (d k)) ≠ ⟨j, c⟩ :=
        fun h ↦ hij (congrArg Sigma.fst h)
      simp [hij, hne]
  rw [hmat, Matrix.det_diagonal]
  have hcard : (Finset.univ.filter fun p : Σ i : Fin r, Fin (d i) ↦ P p.1 = b).card =
      partitionDeg d P b := by
    rw [partitionDeg, Finset.card_filter, Fintype.sum_sigma, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p ↦ P p.1 = b),
    Finset.prod_congr rfl (g := fun _ ↦ s) fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2],
    Finset.prod_const, hcard, Finset.prod_eq_one fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2],
    mul_one]

/-- Diagonal compatibility of the partition-cut evaluation: for any commutative `A`-algebra `B`,
any commutative `B`-algebra `S`, and any `z ∈ S ⊗_B ∏_i M_{d_i}(B)`, evaluating `D_B` on
`e_b · ι_{E,B}(z) · e_b + e_{!b}` recovers `(diagDetLawPart B d P b).eval S z`. -/
theorem eval_baseChange_cut_diagEmbeddingBaseChange (E : GMAStructure A R d)
    {D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i)} (hD : IsCompatibleDetLaw D E)
    (P : Fin r → Bool) (b : Bool)
    (B : Type w) [CommRing B] [Algebra A B]
    (S : Type*) [CommRing S] [Algebra A S] [Algebra B S] [IsScalarTower A B S]
    (z : S ⊗[B] (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B)) :
    let ePart (c : Bool) : B ⊗[A] R :=
      ∑ i ∈ Finset.univ.filter (fun i ↦ P i = c), (1 : B) ⊗ₜ[A] E.idem i
    (D.baseChange B).eval S
        (((1 : S) ⊗ₜ[B] ePart b) *
            (E.diagEmbeddingBaseChange B).toLinearMap.baseChange S z *
            ((1 : S) ⊗ₜ[B] ePart b) +
          (1 : S) ⊗ₜ[B] ePart (!b)) =
      (diagDetLawPart B d P b).eval S z := by
  classical
  intro ePart
  rw [PolynomialLaw.DeterminantLaw.eval_baseChange]
  let liftPart : S ⊗[B] (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B) →ₗ[B]
      S ⊗[A] (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) A) :=
    TensorProduct.lift <| LinearMap.mk₂ B
      (fun s M ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ P i = b),
        ∑ a : Fin (d i), ∑ c : Fin (d i),
          (s * algebraMap B S (M i a c)) ⊗ₜ[A] Pi.single i (Matrix.single a c (1 : A)))
      (fun _ _ _ ↦ by simp [add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib])
      (fun c s M ↦ by
        simp only [Finset.smul_sum, TensorProduct.smul_tmul']
        simp only [Algebra.smul_def, mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
      (fun c s M ↦ by
        simp only [Finset.smul_sum, TensorProduct.smul_tmul']
        simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1; ring)
  let zA : S ⊗[A] (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) A) :=
    liftPart z + ∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b),
      (1 : S) ⊗ₜ[A] Pi.single j (1 : Matrix (Fin (d j)) (Fin (d j)) A)
  have hzA_emb : E.diagEmbedding.toLinearMap.baseChange S zA =
      TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R
        (((1 : S) ⊗ₜ[B] ePart b) *
            (E.diagEmbeddingBaseChange B).toLinearMap.baseChange S z *
            ((1 : S) ⊗ₜ[B] ePart b) +
          (1 : S) ⊗ₜ[B] ePart (!b)) := by
    rw [map_add, map_add]; congr 1
    · induction z using TensorProduct.inductionOn with
      | tmul s M =>
        have hcut : ePart b * E.diagEmbeddingBaseChange B M * ePart b =
            ∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), ∑ a : Fin (d i), ∑ c : Fin (d i),
              M i a c ⊗ₜ[A] E.matrixUnit i a c := by
          have hmid : ∀ (i : Fin r) (a c : Fin (d i)),
              ePart b * (M i a c ⊗ₜ[A] E.matrixUnit i a c) * ePart b =
                if P i = b then M i a c ⊗ₜ[A] E.matrixUnit i a c else 0 := fun i a c ↦ by
            have hleft : ∀ k, k ≠ i → E.idem k * E.matrixUnit i a c = 0 := fun k hki ↦ by
              rw [← E.idem_mul_matrixUnit i a c, ← mul_assoc,
                E.completeOrthogonal.ortho hki, zero_mul]
            have hright : ∀ k, k ≠ i → E.matrixUnit i a c * E.idem k = 0 := fun k hki ↦ by
              rw [← E.matrixUnit_mul_idem i a c, mul_assoc,
                E.completeOrthogonal.ortho hki.symm, mul_zero]
            dsimp only [ePart]
            rw [Finset.sum_mul, Finset.sum_mul]
            simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
            split_ifs with hi
            · rw [Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun _ _ ↦ by
                  rw [hleft k hki, zero_mul, TensorProduct.tmul_zero])
                (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h),
                Finset.sum_eq_single i (fun l _ hli ↦ by
                  rw [E.idem_mul_matrixUnit, hright l hli, TensorProduct.tmul_zero])
                (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h),
                E.idem_mul_matrixUnit, E.matrixUnit_mul_idem]
            · exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
                rw [hleft k (fun h ↦ hi (h ▸ (Finset.mem_filter.mp hk).2)), zero_mul,
                  TensorProduct.tmul_zero]
          rw [GMAStructure.diagEmbeddingBaseChange_apply]
          simp only [Finset.mul_sum, Finset.sum_mul, hmid]; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
        have hLHS : E.diagEmbedding.toLinearMap.baseChange S (liftPart (s ⊗ₜ[B] M)) =
            ∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), ∑ a : Fin (d i), ∑ c : Fin (d i),
              (s * algebraMap B S (M i a c)) ⊗ₜ[A] E.matrixUnit i a c := by
          change E.diagEmbedding.toLinearMap.baseChange S
            (∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), ∑ a : Fin (d i), ∑ c : Fin (d i),
              (s * algebraMap B S (M i a c)) ⊗ₜ[A] Pi.single i (Matrix.single a c (1 : A))) = _
          simp only [map_sum, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply,
            GMAStructure.diagEmbedding_single_matrixSingle]
        rw [hLHS, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply]
        have hmul_s : ((1 : S) ⊗ₜ[B] ePart b) * (s ⊗ₜ[B] E.diagEmbeddingBaseChange B M) *
            ((1 : S) ⊗ₜ[B] ePart b) =
            s ⊗ₜ[B] (ePart b * E.diagEmbeddingBaseChange B M * ePart b) := by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [hmul_s, hcut]
        simp only [TensorProduct.tmul_sum, map_sum,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_comm]
      | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
    · simp only [ePart, map_sum, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply,
        GMAStructure.diagEmbedding_single_one, TensorProduct.tmul_sum,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, map_one, one_mul]
  rw [← hzA_emb, ← D.eval_compAlgHom E.diagEmbedding S zA, (isCompatibleDetLaw_iff D E).mp hD,
    eval_diagDetLaw_eq_det_sigma, diagDetLawPart, PolynomialLaw.DeterminantLaw.eval_compAlgHom,
    eval_ofMatrixDetFin]
  let ePartEq := partSigmaEquiv d P b
  let M_full : Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) S :=
    Matrix.of fun (p q : Σ i : Fin r, Fin (d i)) ↦
      if h : p.1 = q.1 then
        ((matrixEquivTensor (Fin (d p.1)) A S).symm
          ((Pi.evalAlgHom A (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) A) p.1).toLinearMap.baseChange
            S zA)) p.2 (h ▸ q.2)
      else 0
  let M_part : Matrix (Σ i : {i : Fin r // P i = b}, Fin (d i.1))
      (Σ i : {i : Fin r // P i = b}, Fin (d i.1)) S :=
    Matrix.reindex ePartEq.symm ePartEq.symm <|
      (matrixEquivTensor (Fin (partitionDeg d P b)) B S).symm <|
        (blockDiagPartAlgHom B d P b).toLinearMap.baseChange S z
  rw [← Matrix.det_reindex_self ePartEq.symm]
  change M_full.det = M_part.det
  let splitEquiv : (Σ i : Fin r, Fin (d i)) ≃
      (Σ i : {i : Fin r // P i = b}, Fin (d i.1)) ⊕
        (Σ i : {i : Fin r // P i = !b}, Fin (d i.1)) :=
    { toFun := fun p ↦ if h : P p.1 = b then Sum.inl ⟨⟨p.1, h⟩, p.2⟩
        else Sum.inr ⟨⟨p.1, by cases hP : P p.1 <;> cases b <;> simp_all⟩, p.2⟩
      invFun := Sum.elim (fun p ↦ ⟨p.1.1, p.2⟩) (fun p ↦ ⟨p.1.1, p.2⟩)
      left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun q ↦ by
        rcases q with ⟨⟨i, hi⟩, a⟩ | ⟨⟨i, hi⟩, a⟩
        · simp [hi]
        · have hne : P i ≠ b := by rw [hi]; cases b <;> decide
          simp [hne] }
  have hM_full_entry : ∀ (p q : Σ i : Fin r, Fin (d i)),
      M_full p q =
        (if h : p.1 = q.1 then
          ((matrixEquivTensor (Fin (d p.1)) A S).symm
            ((Pi.evalAlgHom A (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) A)
              p.1).toLinearMap.baseChange S (liftPart z))) p.2 (h ▸ q.2)
        else 0) +
        (if P p.1 = !b ∧ p = q then (1 : S) else 0) := fun ⟨i, a⟩ ⟨j, c⟩ ↦ by
    simp only [M_full, Matrix.of_apply, zA]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, map_add, map_sum, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply,
        Pi.evalAlgHom_apply, Matrix.add_apply, Matrix.sum_apply, matrixEquivTensor_symm_tmul_apply,
        one_mul]
      congr 1
      by_cases hpi : P i = !b
      · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne (Ne.symm hki)])
            (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi⟩) h),
          Pi.single_eq_same]
        by_cases hac : a = c
        · subst hac; simp [hpi]
        · have hne : (⟨i, a⟩ : Σ k : Fin r, Fin (d k)) ≠ ⟨i, c⟩ :=
            fun h ↦ hac (by cases h; rfl)
          simp [hpi, hac, hne]
      · rw [Finset.sum_eq_zero fun k hk ↦ by
            have hki : k ≠ i := fun h ↦ hpi (h ▸ (Finset.mem_filter.mp hk).2)
            simp [Pi.single_eq_of_ne (Ne.symm hki)]]
        simp [hpi]
    · have hne : (⟨i, a⟩ : Σ k : Fin r, Fin (d k)) ≠ ⟨j, c⟩ :=
        fun h ↦ hij (congrArg Sigma.fst h)
      simp [hij, hne]
  have hlift_entry : ∀ (z' : S ⊗[B] (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B))
      (i : Fin r) (a c : Fin (d i)),
      ((matrixEquivTensor (Fin (d i)) A S).symm
        ((Pi.evalAlgHom A (fun k ↦ Matrix (Fin (d k)) (Fin (d k)) A) i).toLinearMap.baseChange S
          (liftPart z'))) a c =
        if h : P i = b then
          ((matrixEquivTensor (Fin (partitionDeg d P b)) B S).symm
            ((blockDiagPartAlgHom B d P b).toLinearMap.baseChange S z'))
            (ePartEq ⟨⟨i, h⟩, a⟩) (ePartEq ⟨⟨i, h⟩, c⟩)
        else 0 := fun z' i a c ↦ by
    induction z' using TensorProduct.inductionOn with
    | tmul s M =>
      change ((matrixEquivTensor (Fin (d i)) A S).symm
        ((Pi.evalAlgHom A (fun k ↦ Matrix (Fin (d k)) (Fin (d k)) A) i).toLinearMap.baseChange S
          (∑ k ∈ Finset.univ.filter (fun k ↦ P k = b), ∑ p : Fin (d k), ∑ q : Fin (d k),
            (s * algebraMap B S (M k p q)) ⊗ₜ[A] Pi.single k (Matrix.single p q (1 : A))))) a c = _
      simp only [map_sum, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, Pi.evalAlgHom_apply,
        Matrix.sum_apply, matrixEquivTensor_symm_tmul_apply, blockDiagPartAlgHom_apply_entry]
      by_cases hi : P i = b
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hki)])
            (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h),
          Finset.sum_eq_single a (fun p _ hpa ↦ Finset.sum_eq_zero fun _ _ ↦ by
              simp [Pi.single_eq_same, hpa])
            (fun h ↦ absurd (Finset.mem_univ a) h),
          Finset.sum_eq_single c (fun q _ hqc ↦ by
              simp [Pi.single_eq_same, hqc])
            (fun h ↦ absurd (Finset.mem_univ c) h)]
        dsimp only [ePartEq]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp
      · simp only [hi, ↓reduceDIte]
        exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by
            have hki : i ≠ k := fun h ↦ hi (h ▸ (Finset.mem_filter.mp hk).2)
            simp [Pi.single_eq_of_ne hki]
    | add _ _ hu hv =>
      simp only [map_add, Matrix.add_apply, hu, hv]
      split_ifs <;> simp
  have hM_part_off : ∀ (z' : S ⊗[B] (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) B))
      (i j : Fin r) (hi : P i = b) (hj : P j = b) (a : Fin (d i)) (c : Fin (d j)), i ≠ j →
      (matrixEquivTensor (Fin (partitionDeg d P b)) B S).symm
        ((blockDiagPartAlgHom B d P b).toLinearMap.baseChange S z')
        (ePartEq ⟨⟨i, hi⟩, a⟩) (ePartEq ⟨⟨j, hj⟩, c⟩) = 0 := fun z' i j hi hj a c hij ↦ by
    induction z' using TensorProduct.inductionOn with
    | tmul s M =>
      rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, matrixEquivTensor_symm_tmul_apply,
        blockDiagPartAlgHom_apply_entry]
      dsimp only [ePartEq]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hne : (⟨i, hi⟩ : {k : Fin r // P k = b}) ≠ ⟨j, hj⟩ :=
        fun h ↦ hij (congrArg Subtype.val h)
      simp [hne]
    | add _ _ h₁ h₂ => simp only [map_add, Matrix.add_apply, h₁, h₂, add_zero]
  have hblocks : Matrix.reindex splitEquiv splitEquiv M_full =
      Matrix.fromBlocks M_part 0 0 1 := by
    ext p q
    rcases p with ⟨⟨i, hi⟩, a⟩ | ⟨⟨i, hi⟩, a⟩ <;> rcases q with ⟨⟨j, hj⟩, c⟩ | ⟨⟨j, hj⟩, c⟩
    · have hni : ¬ P i = !b := by rw [hi]; cases b <;> decide
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitEquiv, Equiv.coe_fn_symm_mk,
        Sum.elim_inl, hM_full_entry, hni, false_and, ↓reduceIte, add_zero,
        Matrix.fromBlocks_apply₁₁]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceDIte, hlift_entry, hi]
        rfl
      · simp only [hij, ↓reduceDIte]
        exact (hM_part_off z i j hi hj a c hij).symm
    · have hni : ¬ P i = !b := by rw [hi]; cases b <;> decide
      have hij : i ≠ j := fun h ↦ hni (h ▸ hj)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitEquiv, Equiv.coe_fn_symm_mk,
        Sum.elim_inl, Sum.elim_inr, hM_full_entry, hij, ↓reduceDIte, hni, false_and, ↓reduceIte,
        add_zero, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · have hni : ¬ P i = b := by rw [hi]; cases b <;> decide
      have hij : i ≠ j := fun h ↦ hni (h ▸ hj)
      have hsig : (⟨i, a⟩ : Σ k : Fin r, Fin (d k)) ≠ ⟨j, c⟩ :=
        fun h ↦ hij (congrArg Sigma.fst h)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitEquiv, Equiv.coe_fn_symm_mk,
        Sum.elim_inr, Sum.elim_inl, hM_full_entry, hij, ↓reduceDIte, hsig, and_false, ↓reduceIte,
        add_zero, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · have hni : ¬ P i = b := by rw [hi]; cases b <;> decide
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitEquiv, Equiv.coe_fn_symm_mk,
        Sum.elim_inr, hM_full_entry, hi, true_and, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      have hzero : (if h : i = j then
          ((matrixEquivTensor (Fin (d i)) A S).symm
            ((Pi.evalAlgHom A (fun k ↦ Matrix (Fin (d k)) (Fin (d k)) A) i).toLinearMap.baseChange
              S (liftPart z))) a (h ▸ c)
        else 0) = 0 := by
        split_ifs with hij
        · rw [hlift_entry]; simp [hni]
        · rfl
      rw [hzero, zero_add]
      by_cases h : (⟨⟨i, hi⟩, a⟩ : Σ k : {k : Fin r // P k = !b}, Fin (d k.1)) = ⟨⟨j, hj⟩, c⟩
      · cases h; simp
      · have h' : (⟨i, a⟩ : Σ k : Fin r, Fin (d k)) ≠ ⟨j, c⟩ := fun h0 ↦ h <| by
          cases h0; rfl
        simp [h, h']
  rw [← Matrix.det_reindex_self splitEquiv M_full, hblocks, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

/-- When an ideal `I` contains the partition trace ideal `E.partitionTraceIdeal hd P`, every
cross-partition product `(e_i u e_j)(e_j v e_i)` vanishes over any `(A ⧸ I)`-algebra `T`. -/
theorem cross_block_mul_eq_zero (E : GMAStructure A R d) (hd : ∀ i, 0 < d i)
    (P : Fin r → Bool) {I : Ideal A} (hI : E.partitionTraceIdeal hd P ≤ I)
    {T : Type*} [CommRing T] [Algebra (A ⧸ I) T] {i j : Fin r} (hij : P i ≠ P j)
    (u v : T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R)) :
    let ei : T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R) := (1 : T) ⊗ₜ[A ⧸ I] ((1 : A ⧸ I) ⊗ₜ[A] E.idem i)
    let ej : T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R) := (1 : T) ⊗ₜ[A ⧸ I] ((1 : A ⧸ I) ⊗ₜ[A] E.idem j)
    (ei * u * ej) * (ej * v * ei) = 0 := by
  intro ei ej
  have hbase : ∀ r₁ r₂ : R,
      (1 : A ⧸ I) ⊗ₜ[A] ((E.idem i * r₁ * E.idem j) * (E.idem j * r₂ * E.idem i)) = 0 := by
    intro r₁ r₂
    rw [← E.sum_matrixUnit_diag i, ← E.sum_matrixUnit_diag j]
    simp only [Finset.sum_mul, Finset.mul_sum, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun b' _ ↦
      Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hbb : b = b'
    · subst hbb
      let x : E.blockModule hd i j :=
        ⟨E.matrixUnit i ⟨0, hd i⟩ a * r₁ * E.matrixUnit j b ⟨0, hd j⟩, by
          rw [E.mem_blockModule_iff, E.rankOneIdem_def, E.rankOneIdem_def, ← mul_assoc, ← mul_assoc,
            E.matrixUnit_mul_same, mul_assoc, mul_assoc, E.matrixUnit_mul_same, ← mul_assoc]⟩
      let y : E.blockModule hd j i :=
        ⟨E.matrixUnit j ⟨0, hd j⟩ b * r₂ * E.matrixUnit i c ⟨0, hd i⟩, by
          rw [E.mem_blockModule_iff, E.rankOneIdem_def, E.rankOneIdem_def, ← mul_assoc, ← mul_assoc,
            E.matrixUnit_mul_same, mul_assoc, mul_assoc, E.matrixUnit_mul_same, ← mul_assoc]⟩
      let m : A := E.diagBlockEquiv hd i (E.structMap hd i j i (x ⊗ₜ[A] y))
      have hm_mem : m ∈ I :=
        ((E.partitionTraceIdeal_le_iff hd P I).mp hI i j hij)
          (by rw [E.traceIdeal_def]; exact ⟨x ⊗ₜ[A] y, rfl⟩)
      have hxy : x.1 * y.1 = m • E.rankOneIdem hd i := by
        have h := congrArg Subtype.val ((E.diagBlockEquiv hd i).symm_apply_apply
          (E.structMap hd i j i (x ⊗ₜ[A] y)))
        rw [E.val_diagBlockEquiv_symm, E.val_structMap_tmul] at h; exact h.symm
      have hfact : E.matrixUnit i a a * r₁ * E.matrixUnit j b b *
          (E.matrixUnit j b b * r₂ * E.matrixUnit i c c) =
          m • (E.matrixUnit i a ⟨0, hd i⟩ * E.rankOneIdem hd i * E.matrixUnit i ⟨0, hd i⟩ c) := by
        calc
          E.matrixUnit i a a * r₁ * E.matrixUnit j b b *
              (E.matrixUnit j b b * r₂ * E.matrixUnit i c c)
              = (E.matrixUnit i a ⟨0, hd i⟩ * E.matrixUnit i ⟨0, hd i⟩ a) * r₁ *
                  (E.matrixUnit j b ⟨0, hd j⟩ * E.matrixUnit j ⟨0, hd j⟩ b) * r₂ *
                  (E.matrixUnit i c ⟨0, hd i⟩ * E.matrixUnit i ⟨0, hd i⟩ c) := by
                simp only [E.matrixUnit_mul_same, ← mul_assoc]
                rw [mul_assoc (E.matrixUnit i a a * r₁), E.matrixUnit_mul_same]
          _ = E.matrixUnit i a ⟨0, hd i⟩ * (x.1 * y.1) * E.matrixUnit i ⟨0, hd i⟩ c := by
                simp only [x, y, mul_assoc]
          _ = m • (E.matrixUnit i a ⟨0, hd i⟩ * E.rankOneIdem hd i *
                E.matrixUnit i ⟨0, hd i⟩ c) := by
                rw [hxy, mul_smul_comm, smul_mul_assoc]
      rw [hfact, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      change Ideal.Quotient.mk I m ⊗ₜ[A] _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm_mem, TensorProduct.zero_tmul]
    · have hprod : E.matrixUnit i a a * r₁ * E.matrixUnit j b b *
          (E.matrixUnit j b' b' * r₂ * E.matrixUnit i c c) = 0 := by
        rw [mul_assoc (E.matrixUnit i a a * r₁), ← mul_assoc (E.matrixUnit j b b),
          ← mul_assoc (E.matrixUnit j b b), E.matrixUnit_mul_of_ne_col j b hbb b',
          zero_mul, zero_mul, mul_zero]
      rw [hprod, TensorProduct.tmul_zero]
  induction u using TensorProduct.inductionOn with
  | tmul t₁ z₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul t₂ z₂ =>
      induction z₁ using TensorProduct.inductionOn with
      | tmul b₁ r₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul b₂ r₂ =>
          have h1 : (ei * (t₁ ⊗ₜ[A ⧸ I] (b₁ ⊗ₜ[A] r₁)) * ej) *
              (ej * (t₂ ⊗ₜ[A ⧸ I] (b₂ ⊗ₜ[A] r₂)) * ei) =
              (t₁ * t₂) ⊗ₜ[A ⧸ I] ((b₁ * b₂) • ((1 : A ⧸ I) ⊗ₜ[A]
                ((E.idem i * r₁ * E.idem j) * (E.idem j * r₂ * E.idem i)))) := by
            simp only [ei, ej, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
              TensorProduct.smul_tmul', smul_eq_mul]
          rw [h1, hbase r₁ r₂, smul_zero, TensorProduct.tmul_zero]
        | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, mul_add, add_mul, h₁, h₂, add_zero]
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, mul_add, add_mul, h₁, h₂, add_zero]
    | add _ _ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂, add_zero]
  | add _ _ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂, add_zero]

/-- Cross-partition unipotence invariance: modulo an ideal `I` containing `partitionTraceIdeal`,
any determinant law `D` satisfies `D_{A ⧸ I}(1 + (e_b u e_{!b})(e_{!b} v e_b)) = 1`. -/
theorem eval_one_add_cross_eq_one (E : GMAStructure A R d) (hd : ∀ i, 0 < d i)
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (P : Fin r → Bool) {I : Ideal A} (hI : E.partitionTraceIdeal hd P ≤ I) (b : Bool)
    (T : Type*) [CommRing T] [Algebra (A ⧸ I) T]
    (u v : T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R)) :
    let eI : T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R) :=
      ∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), (1 : T) ⊗ₜ[A ⧸ I] ((1 : A ⧸ I) ⊗ₜ[A] E.idem i)
    let eJ : T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R) :=
      ∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b), (1 : T) ⊗ₜ[A ⧸ I] ((1 : A ⧸ I) ⊗ₜ[A] E.idem j)
    (D.baseChange (A ⧸ I)).eval T (1 + (eI * u * eJ) * (eJ * v * eI)) = 1 := by
  classical
  intro eI eJ
  let e_ (k : Fin r) : T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R) :=
    (1 : T) ⊗ₜ[A ⧸ I] ((1 : A ⧸ I) ⊗ₜ[A] E.idem k)
  have he_mul : ∀ k l, e_ k * e_ l = if k = l then e_ k else 0 := fun k l ↦ by
    simp only [e_, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    split_ifs with hkl
    · subst hkl; rw [(E.completeOrthogonal.idem k).eq]
    · rw [E.completeOrthogonal.ortho hkl, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  have he_self : ∀ k, e_ k * e_ k = e_ k := fun k ↦ (he_mul k k).trans (by simp)
  have he_ne : ∀ {k l}, k ≠ l → e_ k * e_ l = 0 := fun hkl ↦ (he_mul _ _).trans (by simp [hkl])
  have hstep : ∀ (s : Finset (Fin r × Fin r)), (∀ p ∈ s, P p.1 = b ∧ P p.2 = !b) →
      ∀ (a c : Fin r × Fin r → T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R)),
        (∀ p ∈ s, e_ p.1 * a p = a p ∧ a p * e_ p.2 = a p) →
        (∀ p ∈ s, e_ p.2 * c p = c p ∧ c p * eI = c p) →
        (D.baseChange (A ⧸ I)).eval T (1 + ∑ p ∈ s, a p * c p) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ _ _ _; simp [(D.baseChange (A ⧸ I)).eval_one]
    | insert p s hp ih =>
      intro hs a c ha hc
      obtain ⟨hp1, hp2⟩ := hs p (Finset.mem_insert_self p s)
      obtain ⟨ha1, ha2⟩ := ha p (Finset.mem_insert_self p s)
      obtain ⟨hc1, hc2⟩ := hc p (Finset.mem_insert_self p s)
      have hne : P p.2 ≠ P p.1 := by rw [hp1, hp2]; cases b <;> decide
      have hca0 : c p * a p = 0 := by
        rw [show c p * a p = (e_ p.2 * c p * e_ p.1) * (e_ p.1 * a p * e_ p.2) by
          rw [hc1, ha1, ha2, mul_assoc (c p), ha1]]
        exact cross_block_mul_eq_zero E hd P hI hne (c p) (a p)
      let w := a p * c p
      have hww : w * w = 0 := by
        change (a p * c p) * (a p * c p) = 0
        rw [mul_assoc (a p), ← mul_assoc (c p), hca0, zero_mul, mul_zero]
      have hDw : (D.baseChange (A ⧸ I)).eval T (1 + w) = 1 := by
        rw [eval_one_add_mul_comm, hca0, add_zero, (D.baseChange (A ⧸ I)).eval_one]
      let c' : Fin r × Fin r → T ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R) := fun q ↦ c q - c q * w
      have hfact : 1 + ∑ q ∈ insert p s, a q * c q = (1 + ∑ q ∈ s, a q * c' q) * (1 + w) := by
        have hterm : ∀ q ∈ s, a q * c' q + a q * c' q * w = a q * c q := fun q _ ↦ by
          simp only [c', mul_sub, sub_mul, mul_assoc, hww, mul_zero, sub_zero, sub_add_cancel]
        have hsum_eq : ∑ q ∈ s, a q * c q =
            ∑ q ∈ s, a q * c' q + ∑ q ∈ s, a q * c' q * w := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q hq ↦ (hterm q hq).symm
        rw [Finset.sum_insert hp, hsum_eq, add_mul, one_mul, mul_add, mul_one, Finset.sum_mul]
        change 1 + (w + (∑ q ∈ s, a q * c' q + ∑ q ∈ s, a q * c' q * w)) = _
        abel
      rw [hfact, (D.baseChange (A ⧸ I)).eval_mul, hDw, mul_one]
      refine ih (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)) a c'
        (fun q hq ↦ ha q (Finset.mem_insert_of_mem hq)) fun q hq ↦ ?_
      obtain ⟨h1, h2⟩ := hc q (Finset.mem_insert_of_mem hq)
      exact ⟨by simp only [c', mul_sub, ← mul_assoc, h1],
        by simp only [c', sub_mul, mul_assoc, w, hc2, h2]⟩
  have hsum : (eI * u * eJ) * (eJ * v * eI) =
      ∑ p ∈ (Finset.univ.filter fun i ↦ P i = b) ×ˢ (Finset.univ.filter fun j ↦ P j = !b),
        (e_ p.1 * u * e_ p.2) * (e_ p.2 * v * eI) := by
    rw [Finset.sum_product]
    calc (eI * u * eJ) * (eJ * v * eI)
        = (∑ i ∈ Finset.univ.filter (fun i ↦ P i = b),
            ∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b), e_ i * u * e_ j) *
            (∑ j' ∈ Finset.univ.filter (fun j ↦ P j = !b), e_ j' * v * eI) := by
          congr 1
          · change ((∑ i ∈ Finset.univ.filter (fun i ↦ P i = b), e_ i) * u) *
                (∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b), e_ j) = _
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
          · change ((∑ j' ∈ Finset.univ.filter (fun j ↦ P j = !b), e_ j') * v) * eI = _
            rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ i ∈ Finset.univ.filter (fun i ↦ P i = b),
            ∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b),
              ∑ j' ∈ Finset.univ.filter (fun j ↦ P j = !b),
                (e_ i * u * e_ j) * (e_ j' * v * eI) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i ∈ Finset.univ.filter (fun i ↦ P i = b),
            ∑ j ∈ Finset.univ.filter (fun j ↦ P j = !b),
              (e_ i * u * e_ j) * (e_ j * v * eI) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
            Finset.sum_eq_single j (fun j' _ hjj' ↦ ?_) (fun h ↦ absurd hj h)
          rw [mul_assoc (e_ i * u), ← mul_assoc (e_ j), ← mul_assoc (e_ j), he_ne hjj'.symm,
            zero_mul, zero_mul, mul_zero]
  rw [hsum]
  refine hstep _ (fun p hp ↦ by simpa [Finset.mem_product] using hp)
    (fun p ↦ e_ p.1 * u * e_ p.2) (fun p ↦ e_ p.2 * v * eI) (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · exact ⟨by rw [← mul_assoc, ← mul_assoc, he_self], by rw [mul_assoc, he_self]⟩
  · have heI2 : eI * eI = eI := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun k _ hki ↦ he_ne hki.symm)
        (fun h ↦ absurd hi h), he_self]
    exact ⟨by rw [← mul_assoc, ← mul_assoc, he_self], by rw [mul_assoc, heI2]⟩

end DiagonalCompatibility

end

end GeneralizedMatrixAlgebra
