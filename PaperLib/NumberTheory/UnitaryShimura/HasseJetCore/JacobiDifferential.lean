module

public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.LogTorusDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Jacobi Determinant Derivative, Corank-1 Adjugate Pairing, and Transversality

Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Matrix derivation calculus, unconditional proof of Jacobi's determinant derivative formula over
arbitrary commutative rings, specialization to formal Serre--Tate matrix deformations, and the
corank-$1$ vs. higher-corank jet transversality dichotomy underlying generalized Hasse invariants
(N. M. Katz 1973, Springer LNM 350, pp. 69--190, N. Katz 1981, Springer LNM 868, pp. 138--202,
W. Goldring and J.-S. Koskivirta 2019, *Invent. Math.* 217, pp. 887--984):

1. **Entrywise matrix derivations** (`mapMatrix`, `mapMatrixLinearMap`): entrywise action of any
   $R$-derivation $\delta : \mathrm{Derivation}\,R\,A\,A$ on matrices, matrix Leibniz product law
   $\delta(MN) = \delta(M)N + M\delta(N)$, $\mathrm{GL}_n$ inverse derivative
   $\delta(g^{-1}) = -g^{-1}\delta(g)g^{-1}$, characteristic-$p$ Frobenius twist annihilation
   $\delta(P^{(p)} N) = P^{(p)} \delta(N)$, and trace commutation $\mathrm{tr}(\delta M) =
   \delta(\mathrm{tr}\,M)$.
2. **Jacobi's determinant derivative formula** (`det_updateCol_eq_sum_adjugate_mul`,
   `det_updateRow_eq_sum_adjugate_mul`, `derivation_det_eq_sum_det_updateRow`,
   `derivation_det_eq_sum_adjugate`, `derivation_det_eq_trace_adjugate_mul`, `derivation_det_gl`):
   unconditional proof over any commutative ring $R$, commutative $R$-algebra $A$, and finite
   decidable index type $\iota$ that $\delta(\det M) = \mathrm{tr}(\mathrm{adj}(M)\,\delta(M)) =
   \sum_{i, j} \mathrm{adj}(M)_{j, i}\,\delta(M_{i, j})$.
3. **Formal Serre--Tate matrix deformations and determinant jets** (`originEvalMatrix`,
   `serreTateMatrixDeriv`, `serreTateMatrixJet`, `constMatrix`, `rayMatrixFamily`,
   `affineMatrixFamily`, `originEval_serreTateDeriv_det`,
   `originEval_serreTateDeriv_det_affineMatrixFamily`): special-fiber origin specialization
   $\mathrm{ev}_0(D_a(\det M)) = \mathrm{tr}(\mathrm{adj}(\mathrm{ev}_0 M)\,\mathrm{ev}_0(D_a M))$
   and affine Taylor jet extraction $\mathrm{coeff}_{e_a}(\det(M_0 + \sum_b X_b M_b)) =
   \mathrm{tr}(\mathrm{adj}(M_0) M_a)$.
4. **Corank-1 transversality, rank-1 Kodaira--Spencer adjugate factorization, and higher-corank
   vanishing** (`adjugateTracePairing`, `adjugateTracePairing_surjective_of_adjugate_ne_zero`,
   `mul_adjugate_eq_zero_of_det_eq_zero`, `adjugate_mul_eq_zero_of_det_eq_zero`,
   `adjugate_entry_mul_comm_of_det_eq_zero`,
   `exists_rank_one_adjugate_factorization_of_corank_one`, `higher_corank_det_and_jet_eq_zero`,
   `two_zero_rows_det_and_jet_eq_zero`, `X_sq_dvd_det_of_adjugate_originEvalMatrix_eq_zero`):
   surjectivity of $B \mapsto \mathrm{tr}(\mathrm{adj}(M_0) B)$ in corank $1$, rank-$1$ outer
   product factorization $\mathrm{adj}(M_0) = v w^T$ identifying the linear determinant jet with
   $w^T \mathrm{ev}_0(D_a M) v$, and universal quadratic vanishing $X_0^2 \mid \det M$ when
   $\mathrm{adj}(M_0) = 0$ (in particular when two rows or columns vanish).
5. **Concrete $2 \times 2$ and $3 \times 3$ Verschiebung witnesses and sharpness counterexamples**
   (`corankOne2x2Family_transverse`, `corankOne3x3UnitaryFamily_transverse`,
   `corankTwo2x2Counterexample_vanishing`, `corankOneTangentialCounterexample_vanishing`).

## Main declarations

* `NumberTheory.UnitaryShimura.HasseJetTransversality.mapMatrix`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.mapMatrix_mul`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.trace_mapMatrix`
* `NumberTheory.UnitaryShimura.HasseJetTransversality.derivation_det_eq_sum_adjugate`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.derivation_det_eq_trace_adjugate_mul`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.derivation_det_gl`
* `NumberTheory.UnitaryShimura.HasseJetTransversality.originEvalMatrix`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateMatrixDeriv`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateMatrixJet`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.originEval_serreTateDeriv_det`
* `NumberTheory.UnitaryShimura.HasseJetTransversality.adjugateTracePairing`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.adjugate_entry_mul_comm_of_det_eq_zero`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.higher_corank_det_and_jet_eq_zero`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.HasseJetTransversality

open Equiv Finset Finsupp Matrix MvPowerSeries

/-! ### Part 1: Entrywise Matrix Derivations, Leibniz Rule, and Trace Commutation -/

section EntrywiseMatrixDerivation

/-- Entrywise action of an $R$-derivation $\delta : \mathrm{Derivation}\,R\,A\,A$ on an
$m \times n$ matrix $M \in M_{m \times n}(A)$. -/
def mapMatrix {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (M : Matrix m n A) : Matrix m n A :=
  M.map δ

/-- Definitional unfolding of `mapMatrix` as `Matrix.map δ`. -/
theorem mapMatrix_def {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (M : Matrix m n A) :
    mapMatrix δ M = M.map δ := rfl

/-- Entrywise evaluation of `mapMatrix δ M`. -/
@[scoped simp] theorem mapMatrix_apply {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (M : Matrix m n A) (i : m) (j : n) :
    mapMatrix δ M i j = δ (M i j) := rfl

/-- Bundled $R$-linear endomorphism $M \mapsto \delta(M)$ on $M_{m \times n}(A)$. -/
def mapMatrixLinearMap {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) : Matrix m n A →ₗ[R] Matrix m n A where
  toFun := mapMatrix δ
  map_add' M N := by
    ext i j
    exact map_add δ (M i j) (N i j)
  map_smul' c M := by
    ext i j
    exact δ.map_smul c (M i j)

/-- Evaluation of `mapMatrixLinearMap` as `mapMatrix`. -/
@[scoped simp] theorem mapMatrixLinearMap_apply {R A m n : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (δ : Derivation R A A) (M : Matrix m n A) :
    mapMatrixLinearMap δ M = mapMatrix δ M := rfl

@[scoped simp] theorem mapMatrix_zero {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) : mapMatrix δ (0 : Matrix m n A) = 0 := by
  ext i j
  exact map_zero δ

@[scoped simp] theorem mapMatrix_add {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (M N : Matrix m n A) :
    mapMatrix δ (M + N) = mapMatrix δ M + mapMatrix δ N := by
  ext i j
  exact map_add δ (M i j) (N i j)

@[scoped simp] theorem mapMatrix_neg {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (M : Matrix m n A) :
    mapMatrix δ (-M) = -mapMatrix δ M := by
  ext i j
  exact map_neg δ (M i j)

@[scoped simp] theorem mapMatrix_sub {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (M N : Matrix m n A) :
    mapMatrix δ (M - N) = mapMatrix δ M - mapMatrix δ N := by
  ext i j
  exact map_sub δ (M i j) (N i j)

@[scoped simp] theorem mapMatrix_smul {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (c : R) (M : Matrix m n A) :
    mapMatrix δ (c • M) = c • mapMatrix δ M := by
  ext i j
  exact δ.map_smul c (M i j)

/-- Algebra-scalar Leibniz rule $\delta(a \cdot M) = \delta(a) \cdot M + a \cdot \delta(M)$ for
$a \in A$ and $M \in M_{m \times n}(A)$. -/
theorem mapMatrix_smul_algebra {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (a : A) (M : Matrix m n A) :
    mapMatrix δ (a • M) = δ a • M + a • mapMatrix δ M := by
  ext i j
  simp only [mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, δ.leibniz]
  ring

/-- Finite-sum linearity of `mapMatrix`. -/
theorem mapMatrix_sum {R A m n α : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (s : Finset α) (F : α → Matrix m n A) :
    mapMatrix δ (∑ x ∈ s, F x) = ∑ x ∈ s, mapMatrix δ (F x) :=
  map_sum (mapMatrixLinearMap δ) F s

@[scoped simp] theorem mapMatrix_transpose {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (M : Matrix m n A) :
    mapMatrix δ Mᵀ = (mapMatrix δ M)ᵀ := rfl

@[scoped simp] theorem mapMatrix_submatrix {R A m n m' n' : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (δ : Derivation R A A) (M : Matrix m n A) (f : m' → m) (g : n' → n) :
    mapMatrix δ (M.submatrix f g) = (mapMatrix δ M).submatrix f g := rfl

@[scoped simp] theorem mapMatrix_reindex {R A m n m' n' : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (δ : Derivation R A A) (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n A) :
    mapMatrix δ (Matrix.reindex e₁ e₂ M) = Matrix.reindex e₁ e₂ (mapMatrix δ M) := rfl

@[scoped simp] theorem mapMatrix_diagonal {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq ι] (δ : Derivation R A A) (d : ι → A) :
    mapMatrix δ (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ δ (d i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij]

@[scoped simp] theorem mapMatrix_one {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq ι] (δ : Derivation R A A) :
    mapMatrix δ (1 : Matrix ι ι A) = 0 := by
  rw [← Matrix.diagonal_one, mapMatrix_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem mapMatrix_scalar {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (δ : Derivation R A A) (a : A) :
    mapMatrix δ (Matrix.scalar ι a) = Matrix.scalar ι (δ a) := by
  rw [Matrix.scalar_apply, mapMatrix_diagonal, Matrix.scalar_apply]

@[scoped simp] theorem mapMatrix_single {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq m] [DecidableEq n] (δ : Derivation R A A) (i : m) (j : n) (a : A) :
    mapMatrix δ (Matrix.single i j a) = Matrix.single i j (δ a) :=
  Matrix.map_single i j a δ

/-- **Matrix Leibniz product rule**: $\delta(MN) = \delta(M)N + M\delta(N)$ for conformable
matrices over any commutative $R$-algebra $A$. -/
theorem mapMatrix_mul {R A l m n : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype m]
    (δ : Derivation R A A) (M : Matrix l m A) (N : Matrix m n A) :
    mapMatrix δ (M * N) = mapMatrix δ M * N + M * mapMatrix δ N := by
  ext i k
  rw [mapMatrix_apply, Matrix.mul_apply, map_sum, Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mapMatrix_apply, mapMatrix_apply]
  ring

/-- Square Leibniz rule $\delta(M^2) = \delta(M)M + M\delta(M)$. -/
theorem mapMatrix_pow_two {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι]
    [DecidableEq ι] (δ : Derivation R A A) (M : Matrix ι ι A) :
    mapMatrix δ (M ^ 2) = mapMatrix δ M * M + M * mapMatrix δ M := by
  rw [sq, mapMatrix_mul]

/-- Derivative of the matrix inverse for $g \in \mathrm{GL}_\iota(A)$:
$\delta(g^{-1}) = -g^{-1}\,\delta(g)\,g^{-1}$. -/
theorem mapMatrix_gl_inv {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι]
    [DecidableEq ι] (δ : Derivation R A A) (g : Matrix.GeneralLinearGroup ι A) :
    mapMatrix δ (↑g⁻¹ : Matrix ι ι A) =
      -(↑g⁻¹ : Matrix ι ι A) * mapMatrix δ (g : Matrix ι ι A) * (↑g⁻¹ : Matrix ι ι A) := by
  have hmul : (g : Matrix ι ι A) * (↑g⁻¹ : Matrix ι ι A) = 1 := g.val_inv
  have h0 : mapMatrix δ ((g : Matrix ι ι A) * (↑g⁻¹ : Matrix ι ι A)) = 0 := by
    rw [hmul, mapMatrix_one]
  rw [mapMatrix_mul] at h0
  have hsum : (g : Matrix ι ι A) * mapMatrix δ (↑g⁻¹ : Matrix ι ι A) =
      -(mapMatrix δ (g : Matrix ι ι A) * (↑g⁻¹ : Matrix ι ι A)) :=
    eq_neg_of_add_eq_zero_right h0
  calc
    mapMatrix δ (↑g⁻¹ : Matrix ι ι A) =
        ((↑g⁻¹ : Matrix ι ι A) * (g : Matrix ι ι A)) * mapMatrix δ (↑g⁻¹ : Matrix ι ι A) := by
      rw [Units.inv_mul, Matrix.one_mul]
    _ = (↑g⁻¹ : Matrix ι ι A) * ((g : Matrix ι ι A) * mapMatrix δ (↑g⁻¹ : Matrix ι ι A)) := by
      rw [Matrix.mul_assoc]
    _ = -(↑g⁻¹ : Matrix ι ι A) * mapMatrix δ (g : Matrix ι ι A) * (↑g⁻¹ : Matrix ι ι A) := by
      rw [hsum, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.neg_mul]

/-- Entrywise $p$-th power matrices are annihilated by every $R$-derivation in characteristic
$p$. -/
theorem mapMatrix_pow_charP_eq_zero {R A m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] (δ : Derivation R A A) (P : Matrix m n A) :
    mapMatrix δ (P.map fun x ↦ x ^ p) = 0 := by
  ext i j
  rw [mapMatrix_apply, Matrix.map_apply, derivation_map_pow_charP p δ (P i j), Matrix.zero_apply]

/-- Frobenius-twisted left factors commute past `mapMatrix δ` in characteristic $p$:
$\delta(P^{(p)} N) = P^{(p)} \delta(N)$. -/
theorem mapMatrix_frob_mul_charP {R A l m n : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype m] (p : ℕ) [CharP R p] (δ : Derivation R A A)
    (P : Matrix l m A) (N : Matrix m n A) :
    mapMatrix δ ((P.map fun x ↦ x ^ p) * N) = (P.map fun x ↦ x ^ p) * mapMatrix δ N := by
  rw [mapMatrix_mul, mapMatrix_pow_charP_eq_zero p δ P, Matrix.zero_mul, zero_add]

/-- **Trace commutation**: $\mathrm{tr}(\delta M) = \delta(\mathrm{tr}\,M)$. -/
@[scoped simp] theorem trace_mapMatrix {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] (δ : Derivation R A A) (M : Matrix ι ι A) :
    (mapMatrix δ M).trace = δ M.trace := by
  rw [Matrix.trace, Matrix.trace, map_sum]
  rfl

end EntrywiseMatrixDerivation

/-! ### Part 2: Unconditional Jacobi Determinant Derivative Formula -/

section JacobiFormula

/-- Cramer--adjugate column-replacement expansion:
$\det(\mathrm{updateCol}\,M\,j\,v) = \sum_{k \in \iota} \mathrm{adj}(M)_{j, k}\,v_k$. -/
theorem det_updateCol_eq_sum_adjugate_mul {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) (j : ι) (v : ι → A) :
    (M.updateCol j v).det = ∑ k : ι, M.adjugate j k * v k := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]

/-- Cramer--adjugate row-replacement expansion:
$\det(\mathrm{updateRow}\,M\,i\,v) = \sum_{k \in \iota} \mathrm{adj}(M)_{k, i}\,v_k$. -/
theorem det_updateRow_eq_sum_adjugate_mul {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) (i : ι) (v : ι → A) :
    (M.updateRow i v).det = ∑ k : ι, M.adjugate k i * v k := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_apply, det_updateCol_eq_sum_adjugate_mul]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [← Matrix.adjugate_transpose, Matrix.transpose_apply]

/-- **Multilinear row-derivative expansion of the determinant**:
$\delta(\det M) = \sum_{i \in \iota} \det(\mathrm{updateRow}\,M\,i\,(\delta M_i))$. -/
theorem derivation_det_eq_sum_det_updateRow {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] (δ : Derivation R A A) (M : Matrix ι ι A) :
    δ M.det = ∑ i : ι, (M.updateRow i (fun j ↦ δ (M i j))).det := by
  rw [Matrix.det_apply', map_sum]
  simp_rw [Matrix.det_apply']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, δ.map_intCast, mul_zero, add_zero,
    derivation_prod, Finset.mul_sum]
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl ?_
  intro i _
  congr 1
  have hmem : σ.symm i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ _ hmem]
  congr 1
  · rw [Matrix.updateRow_apply, Equiv.apply_symm_apply, ite_eq_left rfl]
  · refine Finset.prod_congr rfl ?_
    intro k hk
    have hkne : k ≠ σ.symm i := (Finset.mem_erase.mp hk).1
    have hσne : σ k ≠ i := by
      intro heq
      apply hkne
      rw [← heq, Equiv.symm_apply_apply]
    rw [Matrix.updateRow_ne hσne]

/-- Multilinear column-derivative expansion of the determinant:
$\delta(\det M) = \sum_{j \in \iota} \det(\mathrm{updateCol}\,M\,j\,(\delta M_{\bullet, j}))$. -/
theorem derivation_det_eq_sum_det_updateCol {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] (δ : Derivation R A A) (M : Matrix ι ι A) :
    δ M.det = ∑ j : ι, (M.updateCol j (fun i ↦ δ (M i j))).det := by
  rw [← Matrix.det_transpose M, derivation_det_eq_sum_det_updateRow δ Mᵀ]
  refine Finset.sum_congr rfl ?_
  intro j _
  have htr : Mᵀ.updateRow j (fun i ↦ δ (Mᵀ j i)) = (M.updateCol j (fun i ↦ δ (M i j)))ᵀ :=
    Matrix.updateRow_transpose
  rw [htr, Matrix.det_transpose]

/-- **Jacobi's Determinant Derivative Formula (entrywise cofactor sum)**:
over any commutative ring $R$, commutative $R$-algebra $A$, and finite decidable index type
$\iota$, $\delta(\det M) = \sum_{i, j \in \iota} \mathrm{adj}(M)_{j, i}\,\delta(M_{i, j})$. -/
theorem derivation_det_eq_sum_adjugate {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (δ : Derivation R A A) (M : Matrix ι ι A) :
    δ M.det = ∑ i : ι, ∑ j : ι, M.adjugate j i * δ (M i j) := by
  rw [derivation_det_eq_sum_det_updateRow]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact det_updateRow_eq_sum_adjugate_mul M i (fun j ↦ δ (M i j))

/-- **Jacobi's Determinant Derivative Formula (trace-adjugate form)**:
$\delta(\det M) = \mathrm{tr}(\mathrm{adj}(M) \cdot \delta(M))$. -/
theorem derivation_det_eq_trace_adjugate_mul {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] (δ : Derivation R A A) (M : Matrix ι ι A) :
    δ M.det = (M.adjugate * mapMatrix δ M).trace := by
  rw [derivation_det_eq_sum_adjugate, Finset.sum_comm]
  rfl

/-- Symmetric trace-adjugate form of Jacobi's formula:
$\delta(\det M) = \mathrm{tr}(\delta(M) \cdot \mathrm{adj}(M))$. -/
theorem derivation_det_eq_trace_mul_adjugate {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] (δ : Derivation R A A) (M : Matrix ι ι A) :
    δ M.det = (mapMatrix δ M * M.adjugate).trace := by
  rw [derivation_det_eq_trace_adjugate_mul, Matrix.trace_mul_comm]

/-- Invertible logarithmic Jacobi formula for $g \in \mathrm{GL}_\iota(A)$:
$\delta(\det g) = (\det g)\,\mathrm{tr}(g^{-1} \delta(g))$. -/
theorem derivation_det_gl {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι]
    [DecidableEq ι] (δ : Derivation R A A) (g : Matrix.GeneralLinearGroup ι A) :
    δ (g : Matrix ι ι A).det =
      (g : Matrix ι ι A).det *
        ((↑g⁻¹ : Matrix ι ι A) * mapMatrix δ (g : Matrix ι ι A)).trace := by
  have hadj : (g : Matrix ι ι A).adjugate =
      (g : Matrix ι ι A).det • (↑g⁻¹ : Matrix ι ι A) := by
    calc
      (g : Matrix ι ι A).adjugate =
          ((↑g⁻¹ : Matrix ι ι A) * (g : Matrix ι ι A)) * (g : Matrix ι ι A).adjugate := by
        rw [Units.inv_mul, Matrix.one_mul]
      _ = (↑g⁻¹ : Matrix ι ι A) * ((g : Matrix ι ι A) * (g : Matrix ι ι A).adjugate) := by
        rw [Matrix.mul_assoc]
      _ = (g : Matrix ι ι A).det • (↑g⁻¹ : Matrix ι ι A) := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [derivation_det_eq_trace_adjugate_mul, hadj, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

end JacobiFormula

/-! ### Part 3: Formal Serre--Tate Matrix Deformations and First-Order Determinant Jets -/

section SerreTateMatrixJets

/-- Special-fiber origin evaluation $\mathrm{ev}_0(M) \in M_{m \times n}(R)$ of a formal
Serre--Tate matrix family $M \in M_{m \times n}(R[\![ X_\sigma ]\!])$. -/
noncomputable def originEvalMatrix {σ R m n : Type*} [CommRing R]
    (M : Matrix m n (MvPowerSeries σ R)) : Matrix m n R :=
  M.map (originEval (σ := σ) (R := R))

/-- Definitional unfolding of `originEvalMatrix`. -/
theorem originEvalMatrix_def {σ R m n : Type*} [CommRing R]
    (M : Matrix m n (MvPowerSeries σ R)) :
    originEvalMatrix M = M.map (originEval (σ := σ) (R := R)) := rfl

/-- Entrywise evaluation of `originEvalMatrix`. -/
@[scoped simp] theorem originEvalMatrix_apply {σ R m n : Type*} [CommRing R]
    (M : Matrix m n (MvPowerSeries σ R)) (i : m) (j : n) :
    originEvalMatrix M i j = originEval (M i j) := rfl

/-- Entrywise action $D_a(M)$ of the $a$-th Katz--Serre--Tate derivation on a formal matrix family
$M \in M_{m \times n}(R[\![ X_\sigma ]\!])$. -/
noncomputable def serreTateMatrixDeriv {σ R m n : Type*} [CommRing R] (a : σ)
    (M : Matrix m n (MvPowerSeries σ R)) : Matrix m n (MvPowerSeries σ R) :=
  mapMatrix (serreTateDeriv a) M

/-- Definitional unfolding of `serreTateMatrixDeriv`. -/
theorem serreTateMatrixDeriv_def {σ R m n : Type*} [CommRing R] (a : σ)
    (M : Matrix m n (MvPowerSeries σ R)) :
    serreTateMatrixDeriv a M = mapMatrix (serreTateDeriv a) M := rfl

/-- Entrywise evaluation of `serreTateMatrixDeriv`. -/
@[scoped simp] theorem serreTateMatrixDeriv_apply {σ R m n : Type*} [CommRing R] (a : σ)
    (M : Matrix m n (MvPowerSeries σ R)) (i : m) (j : n) :
    serreTateMatrixDeriv a M i j = serreTateDeriv a (M i j) := rfl

/-- First-order Serre--Tate tangent matrix $\mathrm{ev}_0(D_a M) \in M_{m \times n}(R)$ of a formal
matrix family at the origin $X = 0$. -/
noncomputable def serreTateMatrixJet {σ R m n : Type*} [CommRing R] (a : σ)
    (M : Matrix m n (MvPowerSeries σ R)) : Matrix m n R :=
  originEvalMatrix (serreTateMatrixDeriv a M)

/-- Definitional unfolding of `serreTateMatrixJet`. -/
theorem serreTateMatrixJet_def {σ R m n : Type*} [CommRing R] (a : σ)
    (M : Matrix m n (MvPowerSeries σ R)) :
    serreTateMatrixJet a M = originEvalMatrix (serreTateMatrixDeriv a M) := rfl

/-- Constant formal matrix family $M_0 \in M_{m \times n}(R[\![ X_\sigma ]\!])$
induced by $M_0 \in M_{m \times n}(R)$. -/
noncomputable def constMatrix {σ R m n : Type*} [CommRing R] (M₀ : Matrix m n R) :
    Matrix m n (MvPowerSeries σ R) :=
  M₀.map MvPowerSeries.C

@[scoped simp] theorem constMatrix_apply {σ R m n : Type*} [CommRing R] (M₀ : Matrix m n R)
    (i : m) (j : n) :
    constMatrix (σ := σ) M₀ i j = MvPowerSeries.C (M₀ i j) := rfl

/-- Single-coordinate ray deformation $M(X) = M_0 + X_a M_1$ in
$M_{m \times n}(R[\![ X_\sigma ]\!])$. -/
noncomputable def rayMatrixFamily {σ R m n : Type*} [CommRing R] (a : σ)
    (M₀ M₁ : Matrix m n R) : Matrix m n (MvPowerSeries σ R) :=
  Matrix.of fun i j ↦
    MvPowerSeries.C (M₀ i j) + MvPowerSeries.X a * MvPowerSeries.C (M₁ i j)

@[scoped simp] theorem rayMatrixFamily_apply {σ R m n : Type*} [CommRing R] (a : σ)
    (M₀ M₁ : Matrix m n R) (i : m) (j : n) :
    rayMatrixFamily a M₀ M₁ i j =
      MvPowerSeries.C (M₀ i j) + MvPowerSeries.X a * MvPowerSeries.C (M₁ i j) := rfl

/-- Multi-parameter affine-linear formal Serre--Tate deformation
$M(X) = M_0 + \sum_{a \in \sigma} X_a M_a$ over a finite coordinate index set $\sigma$. -/
noncomputable def affineMatrixFamily {σ R m n : Type*} [CommRing R] [Fintype σ]
    (M₀ : Matrix m n R) (M₁ : σ → Matrix m n R) : Matrix m n (MvPowerSeries σ R) :=
  Matrix.of fun i j ↦
    MvPowerSeries.C (M₀ i j) +
      ∑ a : σ, MvPowerSeries.X a * MvPowerSeries.C (M₁ a i j)

@[scoped simp] theorem affineMatrixFamily_apply {σ R m n : Type*} [CommRing R] [Fintype σ]
    (M₀ : Matrix m n R) (M₁ : σ → Matrix m n R) (i : m) (j : n) :
    affineMatrixFamily M₀ M₁ i j =
      MvPowerSeries.C (M₀ i j) +
        ∑ a : σ, MvPowerSeries.X a * MvPowerSeries.C (M₁ a i j) := rfl

@[scoped simp] theorem originEvalMatrix_zero {σ R m n : Type*} [CommRing R] :
    originEvalMatrix (0 : Matrix m n (MvPowerSeries σ R)) = 0 := by
  ext i j
  simp

@[scoped simp] theorem originEvalMatrix_one {σ R ι : Type*} [CommRing R] [DecidableEq ι] :
    originEvalMatrix (1 : Matrix ι ι (MvPowerSeries σ R)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]

@[scoped simp] theorem originEvalMatrix_add {σ R m n : Type*} [CommRing R]
    (M N : Matrix m n (MvPowerSeries σ R)) :
    originEvalMatrix (M + N) = originEvalMatrix M + originEvalMatrix N := by
  ext i j
  exact map_add originEval (M i j) (N i j)

@[scoped simp] theorem originEvalMatrix_mul {σ R l m n : Type*} [CommRing R] [Fintype m]
    (M : Matrix l m (MvPowerSeries σ R)) (N : Matrix m n (MvPowerSeries σ R)) :
    originEvalMatrix (M * N) = originEvalMatrix M * originEvalMatrix N := by
  ext i k
  simp [Matrix.mul_apply]

@[scoped simp] theorem trace_originEvalMatrix {σ R ι : Type*} [CommRing R] [Fintype ι]
    (M : Matrix ι ι (MvPowerSeries σ R)) :
    (originEvalMatrix M).trace = originEval M.trace := by
  rw [Matrix.trace, Matrix.trace, map_sum]
  rfl

/-- Origin evaluation commutes with determinant: $\det(\mathrm{ev}_0 M) = \mathrm{ev}_0(\det M)$. -/
@[scoped simp] theorem det_originEvalMatrix {σ R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPowerSeries σ R)) :
    (originEvalMatrix M).det = originEval M.det :=
  ((originEval (σ := σ) (R := R)).map_det M).symm

/-- Origin evaluation commutes with adjugate:
$\mathrm{adj}(\mathrm{ev}_0 M) = \mathrm{ev}_0(\mathrm{adj}\,M)$. -/
@[scoped simp] theorem adjugate_originEvalMatrix {σ R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι (MvPowerSeries σ R)) :
    (originEvalMatrix M).adjugate = originEvalMatrix M.adjugate :=
  ((originEval (σ := σ) (R := R)).map_adjugate M).symm

/-- Matrix Leibniz rule for `serreTateMatrixDeriv`. -/
theorem serreTateMatrixDeriv_mul {σ R l m n : Type*} [CommRing R] [Fintype m] (a : σ)
    (M : Matrix l m (MvPowerSeries σ R)) (N : Matrix m n (MvPowerSeries σ R)) :
    serreTateMatrixDeriv a (M * N) =
      serreTateMatrixDeriv a M * N + M * serreTateMatrixDeriv a N :=
  mapMatrix_mul (R := R) (serreTateDeriv a) M N

/-- Pairwise commutativity $D_a(D_b M) = D_b(D_a M)$ on formal matrix families. -/
theorem serreTateMatrixDeriv_comm {σ R m n : Type*} [CommRing R] (a b : σ)
    (M : Matrix m n (MvPowerSeries σ R)) :
    serreTateMatrixDeriv a (serreTateMatrixDeriv b M) =
      serreTateMatrixDeriv b (serreTateMatrixDeriv a M) :=
  Matrix.ext fun i j ↦ serreTateDeriv_comm a b (M i j)

/-- Entrywise Taylor jet $(\mathrm{ev}_0(D_a M))_{i, j} = \mathrm{coeff}_{e_a}(M_{i, j})$. -/
@[scoped simp] theorem serreTateMatrixJet_apply {σ R m n : Type*} [CommRing R] (a : σ)
    (M : Matrix m n (MvPowerSeries σ R)) (i : m) (j : n) :
    serreTateMatrixJet a M i j = MvPowerSeries.coeff (Finsupp.single a 1) (M i j) := by
  rw [serreTateMatrixJet_def, originEvalMatrix_apply, serreTateMatrixDeriv_apply,
    originEval_serreTateDeriv]

/-- Jacobi formula for the $a$-th Serre--Tate invariant derivative of $\det M$. -/
theorem serreTateDeriv_det {σ R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (a : σ)
    (M : Matrix ι ι (MvPowerSeries σ R)) :
    serreTateDeriv a M.det = (M.adjugate * serreTateMatrixDeriv a M).trace :=
  derivation_det_eq_trace_adjugate_mul (serreTateDeriv a) M

/-- **First-order Serre--Tate determinant jet at the origin**:
$\mathrm{ev}_0(D_a(\det M)) = \mathrm{tr}(\mathrm{adj}(\mathrm{ev}_0 M) \cdot
\mathrm{ev}_0(D_a M))$. -/
theorem originEval_serreTateDeriv_det {σ R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a : σ) (M : Matrix ι ι (MvPowerSeries σ R)) :
    originEval (serreTateDeriv a M.det) =
      ((originEvalMatrix M).adjugate * serreTateMatrixJet a M).trace := by
  rw [serreTateDeriv_det, ← trace_originEvalMatrix, originEvalMatrix_mul,
    adjugate_originEvalMatrix, serreTateMatrixJet_def]

/-- Linear monomial coefficient $\mathrm{coeff}_{e_a}(\det M)$ of a formal matrix determinant. -/
theorem coeff_single_one_det {σ R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a : σ) (M : Matrix ι ι (MvPowerSeries σ R)) :
    MvPowerSeries.coeff (Finsupp.single a 1) M.det =
      ((originEvalMatrix M).adjugate * serreTateMatrixJet a M).trace := by
  rw [← originEval_serreTateDeriv, originEval_serreTateDeriv_det]

@[scoped simp] theorem originEvalMatrix_constMatrix {σ R m n : Type*} [CommRing R]
    (M₀ : Matrix m n R) :
    originEvalMatrix (constMatrix (σ := σ) M₀) = M₀ := by
  ext i j
  simp

@[scoped simp] theorem serreTateMatrixDeriv_constMatrix {σ R m n : Type*} [CommRing R] (a : σ)
    (M₀ : Matrix m n R) :
    serreTateMatrixDeriv a (constMatrix (σ := σ) M₀) = 0 := by
  ext i j
  simp

@[scoped simp] theorem serreTateMatrixJet_constMatrix {σ R m n : Type*} [CommRing R] (a : σ)
    (M₀ : Matrix m n R) :
    serreTateMatrixJet a (constMatrix (σ := σ) M₀) = 0 := by
  ext i j
  rw [serreTateMatrixJet_def, serreTateMatrixDeriv_constMatrix, originEvalMatrix_zero,
    Matrix.zero_apply]

@[scoped simp] theorem originEvalMatrix_rayMatrixFamily {σ R m n : Type*} [CommRing R] (a : σ)
    (M₀ M₁ : Matrix m n R) :
    originEvalMatrix (rayMatrixFamily a M₀ M₁) = M₀ := by
  ext i j
  simp

@[scoped simp]
theorem serreTateMatrixJet_rayMatrixFamily_self {σ R m n : Type*} [CommRing R] (a : σ)
    (M₀ M₁ : Matrix m n R) :
    serreTateMatrixJet a (rayMatrixFamily a M₀ M₁) = M₁ := by
  ext i j
  rw [serreTateMatrixJet_def, originEvalMatrix_apply, serreTateMatrixDeriv_apply,
    rayMatrixFamily_apply, serreTateDeriv_add, serreTateDeriv_C, zero_add,
    serreTateDeriv_mul, serreTateDeriv_X_self, serreTateDeriv_C, mul_zero, add_zero,
    map_mul, originEval_torusParam, originEval_C, one_mul]

@[scoped simp] theorem serreTateMatrixJet_rayMatrixFamily_of_ne {σ R m n : Type*} [CommRing R]
    {a b : σ} (h : b ≠ a) (M₀ M₁ : Matrix m n R) :
    serreTateMatrixJet a (rayMatrixFamily b M₀ M₁) = 0 := by
  ext i j
  rw [serreTateMatrixJet_def, originEvalMatrix_apply, serreTateMatrixDeriv_apply,
    rayMatrixFamily_apply, serreTateDeriv_add, serreTateDeriv_C, zero_add,
    serreTateDeriv_mul, serreTateDeriv_X_of_ne h, serreTateDeriv_C, zero_mul, mul_zero,
    add_zero, map_zero, Matrix.zero_apply]

/-- First-order determinant jet of a coordinate-ray deformation $M_0 + X_a M_1$:
$\mathrm{ev}_0(D_a(\det(M_0 + X_a M_1))) = \mathrm{tr}(\mathrm{adj}(M_0) M_1)$. -/
theorem originEval_serreTateDeriv_det_rayMatrixFamily {σ R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (a : σ) (M₀ M₁ : Matrix ι ι R) :
    originEval (serreTateDeriv a (rayMatrixFamily a M₀ M₁).det) =
      (M₀.adjugate * M₁).trace := by
  rw [originEval_serreTateDeriv_det, originEvalMatrix_rayMatrixFamily,
    serreTateMatrixJet_rayMatrixFamily_self]

@[scoped simp]
theorem originEvalMatrix_affineMatrixFamily {σ R m n : Type*} [CommRing R] [Fintype σ]
    (M₀ : Matrix m n R) (M₁ : σ → Matrix m n R) :
    originEvalMatrix (affineMatrixFamily M₀ M₁) = M₀ := by
  ext i j
  rw [originEvalMatrix_apply, affineMatrixFamily_apply, map_add, originEval_C, map_sum]
  have hsum : ∑ a : σ, originEval (MvPowerSeries.X a * MvPowerSeries.C (M₁ a i j)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro a _
    rw [map_mul, originEval_X, zero_mul]
  rw [hsum, add_zero]

@[scoped simp]
theorem serreTateMatrixJet_affineMatrixFamily {σ R m n : Type*} [CommRing R] [Fintype σ]
    (a : σ) (M₀ : Matrix m n R) (M₁ : σ → Matrix m n R) :
    serreTateMatrixJet a (affineMatrixFamily M₀ M₁) = M₁ a := by
  classical
  ext i j
  rw [serreTateMatrixJet_def, originEvalMatrix_apply, serreTateMatrixDeriv_apply,
    affineMatrixFamily_apply, serreTateDeriv_add, serreTateDeriv_C, zero_add,
    serreTateDeriv_sum, map_sum]
  rw [Finset.sum_eq_single a]
  · rw [serreTateDeriv_mul, serreTateDeriv_X_self, serreTateDeriv_C, mul_zero, add_zero,
      map_mul, originEval_torusParam, originEval_C, one_mul]
  · intro b _ hba
    rw [serreTateDeriv_mul, serreTateDeriv_X_of_ne hba, serreTateDeriv_C, zero_mul,
      mul_zero, add_zero, map_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Linear Taylor coefficient $\mathrm{coeff}_{e_a}(\det(M_0 + \sum_b X_b M_b)) =
\mathrm{tr}(\mathrm{adj}(M_0) M_a)$ of an affine-linear formal matrix family. -/
theorem coeff_single_one_det_affineMatrixFamily {σ R ι : Type*} [CommRing R] [Fintype σ]
    [Fintype ι] [DecidableEq ι] (a : σ) (M₀ : Matrix ι ι R) (M₁ : σ → Matrix ι ι R) :
    MvPowerSeries.coeff (Finsupp.single a 1) (affineMatrixFamily M₀ M₁).det =
      (M₀.adjugate * M₁ a).trace := by
  rw [coeff_single_one_det, originEvalMatrix_affineMatrixFamily,
    serreTateMatrixJet_affineMatrixFamily]

/-- First-order Serre--Tate derivative $\mathrm{ev}_0(D_a(\det(M_0 + \sum_b X_b M_b))) =
\mathrm{tr}(\mathrm{adj}(M_0) M_a)$ of an affine-linear formal matrix family. -/
theorem originEval_serreTateDeriv_det_affineMatrixFamily {σ R ι : Type*} [CommRing R]
    [Fintype σ] [Fintype ι] [DecidableEq ι] (a : σ) (M₀ : Matrix ι ι R)
    (M₁ : σ → Matrix ι ι R) :
    originEval (serreTateDeriv a (affineMatrixFamily M₀ M₁).det) =
      (M₀.adjugate * M₁ a).trace := by
  rw [originEval_serreTateDeriv, coeff_single_one_det_affineMatrixFamily]

end SerreTateMatrixJets

/-! ### Part 4: Corank-1 Transversality, Rank-1 Factorization, and Higher-Corank Vanishing -/

section CorankTransversality

/-- The adjugate--trace $R$-linear functional $\Lambda_{M_0}(B) = \mathrm{tr}(\mathrm{adj}(M_0) B)$
governing the first-order determinant differential at $M_0 \in M_\iota(R)$. -/
def adjugateTracePairing {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M₀ : Matrix ι ι R) : Matrix ι ι R →ₗ[R] R where
  toFun B := (M₀.adjugate * B).trace
  map_add' B₁ B₂ := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c B := by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]

/-- Evaluation of `adjugateTracePairing M₀ B` as `(M₀.adjugate * B).trace`. -/
theorem adjugateTracePairing_apply {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M₀ B : Matrix ι ι R) :
    adjugateTracePairing M₀ B = (M₀.adjugate * B).trace := rfl

/-- Explicit entrywise sum expansion $\Lambda_{M_0}(B) = \sum_{i, j} \mathrm{adj}(M_0)_{j, i}
B_{i, j}$. -/
theorem adjugateTracePairing_eq_sum {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M₀ B : Matrix ι ι R) :
    adjugateTracePairing M₀ B = ∑ i : ι, ∑ j : ι, M₀.adjugate j i * B i j := by
  rw [adjugateTracePairing_apply, Finset.sum_comm]
  rfl

/-- Evaluation of `adjugateTracePairing` on an elementary matrix `Matrix.single i j c`. -/
@[scoped simp] theorem adjugateTracePairing_single {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (M₀ : Matrix ι ι R) (i j : ι) (c : R) :
    adjugateTracePairing M₀ (Matrix.single i j c) = M₀.adjugate j i * c := by
  rw [adjugateTracePairing_eq_sum]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Matrix.single_apply_same]
    · intro q _ hqj
      rw [Matrix.single_apply_of_col_ne i i hqj.symm c, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro p _ hpi
    refine Finset.sum_eq_zero ?_
    intro q _
    rw [Matrix.single_apply_of_row_ne hpi.symm j q c, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Over any commutative ring, $\Lambda_{M_0} = 0$ if and only if $\mathrm{adj}(M_0) = 0$. -/
@[scoped simp] theorem adjugateTracePairing_eq_zero_iff {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (M₀ : Matrix ι ι R) :
    adjugateTracePairing M₀ = 0 ↔ M₀.adjugate = 0 := by
  constructor
  · intro h
    ext j i
    have hij := LinearMap.congr_fun h (Matrix.single i j 1)
    rw [adjugateTracePairing_single, mul_one, LinearMap.zero_apply] at hij
    exact hij
  · intro h
    ext B
    rw [adjugateTracePairing_apply, h, Matrix.zero_mul, Matrix.trace_zero, LinearMap.zero_apply]

/-- Nonvanishing equivalence $\Lambda_{M_0} \ne 0 \iff \mathrm{adj}(M_0) \ne 0$. -/
theorem adjugateTracePairing_ne_zero_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M₀ : Matrix ι ι R) :
    adjugateTracePairing M₀ ≠ 0 ↔ M₀.adjugate ≠ 0 :=
  not_congr (adjugateTracePairing_eq_zero_iff M₀)

/-- **Corank-$1$ functional surjectivity over a field**: if $\mathrm{adj}(M_0) \ne 0$ over a field
$k$, then $\Lambda_{M_0} : M_\iota(k) \to k$ is surjective. -/
theorem adjugateTracePairing_surjective_of_adjugate_ne_zero {k ι : Type*} [Field k] [Fintype ι]
    [DecidableEq ι] {M₀ : Matrix ι ι k} (hadj : M₀.adjugate ≠ 0) :
    Function.Surjective (adjugateTracePairing M₀) := by
  intro x
  obtain ⟨j₀, i₀, hij⟩ : ∃ j₀ i₀ : ι, M₀.adjugate j₀ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hadj
    ext j i
    exact hall j i
  refine ⟨Matrix.single i₀ j₀ ((M₀.adjugate j₀ i₀)⁻¹ * x), ?_⟩
  rw [adjugateTracePairing_single, ← mul_assoc, mul_inv_cancel₀ hij, one_mul]

/-- Over a field $k$, whenever $\mathrm{adj}(M_0) \ne 0$ and $a \in \sigma$, there exists a tangent
perturbation $M_1 \in M_\iota(k)$ whose ray deformation $M_0 + X_a M_1$ has unit first-order
determinant jet $\mathrm{ev}_0(D_a(\det(M_0 + X_a M_1))) = 1$. -/
theorem exists_ray_det_jet_eq_one_of_adjugate_ne_zero {σ k ι : Type*} [Field k] [Fintype ι]
    [DecidableEq ι] {M₀ : Matrix ι ι k} (hadj : M₀.adjugate ≠ 0) (a : σ) :
    ∃ M₁ : Matrix ι ι k,
      originEval (serreTateDeriv a (rayMatrixFamily a M₀ M₁).det) = 1 := by
  obtain ⟨M₁, hM₁⟩ := adjugateTracePairing_surjective_of_adjugate_ne_zero hadj 1
  refine ⟨M₁, ?_⟩
  rw [originEval_serreTateDeriv_det_rayMatrixFamily, ← adjugateTracePairing_apply, hM₁]

/-- **First-order Serre--Tate transversality criterion**: $\mathrm{ev}_0(D_a(\det M)) \ne 0$ if and
only if $\Lambda_{\mathrm{ev}_0 M}(\mathrm{ev}_0(D_a M)) \ne 0$. -/
theorem originEval_serreTateDeriv_det_ne_zero_iff {σ R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (a : σ) (M : Matrix ι ι (MvPowerSeries σ R)) :
    originEval (serreTateDeriv a M.det) ≠ 0 ↔
      adjugateTracePairing (originEvalMatrix M) (serreTateMatrixJet a M) ≠ 0 := by
  rw [originEval_serreTateDeriv_det, adjugateTracePairing_apply]

/-- First-order ray transversality equivalence:
$\mathrm{ev}_0(D_a(\det(M_0 + X_a M_1))) \ne 0 \iff \mathrm{tr}(\mathrm{adj}(M_0) M_1) \ne 0$. -/
theorem originEval_serreTateDeriv_det_rayMatrixFamily_ne_zero_iff {σ R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (a : σ) (M₀ M₁ : Matrix ι ι R) :
    originEval (serreTateDeriv a (rayMatrixFamily a M₀ M₁).det) ≠ 0 ↔
      (M₀.adjugate * M₁).trace ≠ 0 := by
  rw [originEval_serreTateDeriv_det_rayMatrixFamily]

/-- Transverse first-order jet obstructs divisibility by $X_a^2$: if
$\Lambda_{\mathrm{ev}_0 M}(\mathrm{ev}_0(D_a M)) \ne 0$, then $X_a^2 \nmid \det M$. -/
theorem not_X_sq_dvd_det_of_adjugateTracePairing_ne_zero {σ R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {a : σ} {M : Matrix ι ι (MvPowerSeries σ R)}
    (htr : adjugateTracePairing (originEvalMatrix M) (serreTateMatrixJet a M) ≠ 0) :
    ¬ ((MvPowerSeries.X a : MvPowerSeries σ R) ^ 2 ∣ M.det) := by
  intro hdvd
  rw [MvPowerSeries.X_pow_dvd_iff] at hdvd
  have hlt : (Finsupp.single a 1 : σ →₀ ℕ) a < 2 := by
    rw [Finsupp.single_eq_same]
    omega
  have hcf0 := hdvd (Finsupp.single a 1) hlt
  rw [coeff_single_one_det, ← adjugateTracePairing_apply] at hcf0
  exact htr hcf0

/-- For $1$-parameter families over $\sigma = \mathrm{Fin}\,1$, vanishing of $\det(\mathrm{ev}_0 M)$
is equivalent to $X_0 \mid \det M$. -/
theorem X_dvd_det_of_det_originEvalMatrix_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι (MvPowerSeries (Fin 1) R)}
    (hdet : (originEvalMatrix M).det = 0) :
    (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) R) ∣ M.det := by
  rw [MvPowerSeries.X_dvd_iff]
  intro m hm0
  have hm : m = 0 := by
    refine Finsupp.ext fun i ↦ ?_
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact hm0
  rw [hm, coeff_zero_eq_constantCoeff_apply, ← originEval_apply, ← det_originEvalMatrix, hdet]

/-- Right adjugate annihilation $M_0 \cdot \mathrm{adj}(M_0) = 0$ when $\det M_0 = 0$. -/
theorem mul_adjugate_eq_zero_of_det_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M₀ : Matrix ι ι R} (hdet : M₀.det = 0) :
    M₀ * M₀.adjugate = 0 := by
  rw [Matrix.mul_adjugate, hdet, zero_smul]

/-- Left adjugate annihilation $\mathrm{adj}(M_0) \cdot M_0 = 0$ when $\det M_0 = 0$. -/
theorem adjugate_mul_eq_zero_of_det_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M₀ : Matrix ι ι R} (hdet : M₀.det = 0) :
    M₀.adjugate * M₀ = 0 := by
  rw [Matrix.adjugate_mul, hdet, zero_smul]

/-- Every column of $\mathrm{adj}(M_0)$ lies in $\ker(M_0)$ when $\det M_0 = 0$. -/
theorem mulVec_adjugate_col_eq_zero {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M₀ : Matrix ι ι R} (hdet : M₀.det = 0) (j : ι) :
    M₀ *ᵥ (fun i ↦ M₀.adjugate i j) = 0 := by
  ext i
  change (M₀ * M₀.adjugate) i j = 0
  rw [mul_adjugate_eq_zero_of_det_eq_zero hdet, Matrix.zero_apply]

/-- Every row of $\mathrm{adj}(M_0)$ lies in $\ker(M_0^T)$ when $\det M_0 = 0$. -/
theorem transpose_mulVec_adjugate_row_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M₀ : Matrix ι ι R} (hdet : M₀.det = 0) (i : ι) :
    M₀ᵀ *ᵥ (fun j ↦ M₀.adjugate i j) = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
  have hprod : (M₀.adjugate * M₀) i j = 0 := by
    rw [adjugate_mul_eq_zero_of_det_eq_zero hdet, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hprod
  simpa only [mul_comm] using hprod

/-- When $\det M_0 = 0$, the differential functional $\Lambda_{M_0}$ vanishes identically on the
two-sided determinantal orbit tangent space $M_0 C + D M_0$. -/
theorem adjugateTracePairing_orbit_tangent_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M₀ : Matrix ι ι R} (hdet : M₀.det = 0) (C D : Matrix ι ι R) :
    adjugateTracePairing M₀ (M₀ * C + D * M₀) = 0 := by
  rw [map_add, adjugateTracePairing_apply, adjugateTracePairing_apply, ← Matrix.mul_assoc,
    adjugate_mul_eq_zero_of_det_eq_zero hdet, Matrix.zero_mul, Matrix.trace_zero, zero_add,
    Matrix.trace_mul_comm, Matrix.mul_assoc, mul_adjugate_eq_zero_of_det_eq_zero hdet,
    Matrix.mul_zero, Matrix.trace_zero]

/-- Trace pairing of a rank-$1$ outer product $v w^T$ (`Matrix.vecMulVec v w`) against $B$ reduces
to the bilinear evaluation $w^T B v$. -/
theorem trace_vecMulVec_mul {R ι : Type*} [CommRing R] [Fintype ι] (v w : ι → R)
    (B : Matrix ι ι R) :
    (Matrix.vecMulVec v w * B).trace = dotProduct w (B *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

/-- Helper: if $\sigma \in \mathrm{Perm}\,\iota$ fixes every element outside $\{j_0, j\}$ with
$j_0 \ne j$, then $\sigma = 1$ or $\sigma = \mathrm{swap}(j_0, j)$. -/
private lemma perm_eq_one_or_swap_of_fix_compl {ι : Type*} [DecidableEq ι] {j₀ j : ι}
    (hj : j₀ ≠ j) {σ : Equiv.Perm ι} (hfix : ∀ k : ι, k ≠ j₀ → k ≠ j → σ k = k) :
    σ = 1 ∨ σ = Equiv.swap j₀ j := by
  have hmem_j0 : σ j₀ = j₀ ∨ σ j₀ = j := by
    by_contra hnot
    push Not at hnot
    have hfix2 := hfix (σ j₀) hnot.1 hnot.2
    exact hnot.1 (σ.injective hfix2)
  have hmem_j : σ j = j₀ ∨ σ j = j := by
    by_contra hnot
    push Not at hnot
    have hfix2 := hfix (σ j) hnot.1 hnot.2
    exact hnot.2 (σ.injective hfix2)
  rcases hmem_j0 with h0 | h0
  · left
    ext k
    by_cases hk0 : k = j₀
    · subst hk0
      exact h0
    · by_cases hkj : k = j
      · subst hkj
        rcases hmem_j with hj0 | hjj
        · exact absurd (σ.injective (hj0.trans h0.symm)) hj.symm
        · exact hjj
      · exact hfix k hk0 hkj
  · right
    ext k
    by_cases hk0 : k = j₀
    · subst hk0
      rw [h0, Equiv.swap_apply_left]
    · by_cases hkj : k = j
      · subst hkj
        rw [Equiv.swap_apply_right]
        rcases hmem_j with hj0 | hjj
        · exact hj0
        · exact absurd (σ.injective (h0.trans hjj.symm)) hj
      · rw [hfix k hk0 hkj, Equiv.swap_apply_of_ne_of_ne hk0 hkj]

/-- Helper: determinant of the identity matrix with two distinct columns $j_0 \ne j$ replaced by
$u$ and $v$ equals the $2 \times 2$ minor $u_{j_0} v_j - u_j v_{j_0}$. -/
private lemma det_one_updateCol_pair {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
    {j₀ j : ι} (hj : j₀ ≠ j) (u v : ι → S) :
    (((1 : Matrix ι ι S).updateCol j₀ u).updateCol j v).det = u j₀ * v j - u j * v j₀ := by
  set N := ((1 : Matrix ι ι S).updateCol j₀ u).updateCol j v
  rw [Matrix.det_apply']
  have hsub :
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : S) * ∏ k : ι, N (σ k) k =
        ∑ σ ∈ ({1, Equiv.swap j₀ j} : Finset (Equiv.Perm ι)),
          ((Equiv.Perm.sign σ : ℤ) : S) * ∏ k : ι, N (σ k) k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro σ _ hnot
    rw [Finset.mem_insert, Finset.mem_singleton] at hnot
    push Not at hnot
    have hex : ∃ k : ι, k ≠ j₀ ∧ k ≠ j ∧ σ k ≠ k := by
      by_contra hall
      push Not at hall
      rcases perm_eq_one_or_swap_of_fix_compl hj hall with h1 | hsw
      · exact hnot.1 h1
      · exact hnot.2 hsw
    obtain ⟨k, hk0, hkj, hσk⟩ := hex
    have hprod0 : ∏ c : ι, N (σ c) c = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [N, Matrix.updateCol_ne hkj, Matrix.updateCol_ne hk0, Matrix.one_apply_ne hσk]
    rw [hprod0, mul_zero]
  have hne_perm : (1 : Equiv.Perm ι) ≠ Equiv.swap j₀ j := by
    intro heq
    have hval := Equiv.congr_fun heq j₀
    rw [Equiv.Perm.one_apply, Equiv.swap_apply_left] at hval
    exact hj hval
  rw [hsub, Finset.sum_pair hne_perm]
  have hmem0 : j₀ ∈ (Finset.univ : Finset ι) := Finset.mem_univ j₀
  have hmemj : j ∈ (Finset.univ : Finset ι).erase j₀ :=
    Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j⟩
  have hprod1 : ∏ k : ι, N k k = u j₀ * v j := by
    rw [← Finset.mul_prod_erase Finset.univ _ hmem0,
      ← Finset.mul_prod_erase (Finset.univ.erase j₀) _ hmemj]
    have hrest : ∏ k ∈ (Finset.univ.erase j₀).erase j, N k k = 1 := by
      refine Finset.prod_eq_one ?_
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [N, Matrix.updateCol_ne hkj, Matrix.updateCol_ne hk0]
    have hj0_val : N j₀ j₀ = u j₀ := by
      simp [N, Matrix.updateCol_ne hj]
    have hj_val : N j j = v j := by
      simp [N]
    rw [hrest, mul_one, hj0_val, hj_val]
  have hprod_sw : ∏ k : ι, N (Equiv.swap j₀ j k) k = u j * v j₀ := by
    rw [← Finset.mul_prod_erase Finset.univ _ hmem0,
      ← Finset.mul_prod_erase (Finset.univ.erase j₀) _ hmemj]
    have hrest :
        ∏ k ∈ (Finset.univ.erase j₀).erase j, N (Equiv.swap j₀ j k) k = 1 := by
      refine Finset.prod_eq_one ?_
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hk0 hkj]
      simp [N, Matrix.updateCol_ne hkj, Matrix.updateCol_ne hk0]
    have hj0_val : N (Equiv.swap j₀ j j₀) j₀ = u j := by
      rw [Equiv.swap_apply_left]
      simp [N, Matrix.updateCol_ne hj]
    have hj_val : N (Equiv.swap j₀ j j) j = v j₀ := by
      rw [Equiv.swap_apply_right]
      simp [N]
    rw [hrest, mul_one, hj0_val, hj_val]
  simp only [Equiv.Perm.one_apply, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hj, hprod1, hprod_sw]
  simp [sub_eq_add_neg]

/-- **Universal $2 \times 2$ minor vanishing of $\mathrm{adj}(M_0)$ when $\det M_0 = 0$**: over
every commutative ring $R$, $\det M_0 = 0$ implies
$\mathrm{adj}(M_0)_{j_0, i_0}\,\mathrm{adj}(M_0)_{j, i} =
\mathrm{adj}(M_0)_{j, i_0}\,\mathrm{adj}(M_0)_{j_0, i}$ for all $i, j, i_0, j_0 \in \iota$. -/
theorem adjugate_entry_mul_comm_of_det_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M₀ : Matrix ι ι R} (hdet : M₀.det = 0) (i j i₀ j₀ : ι) :
    M₀.adjugate j₀ i₀ * M₀.adjugate j i = M₀.adjugate j i₀ * M₀.adjugate j₀ i := by
  by_cases hj : j₀ = j
  · subst hj
    rfl
  · by_cases hi : i₀ = i
    · subst hi
      exact mul_comm _ _
    · let A' := Matrix.mvPolynomialX ι ι ℤ
      let u : ι → MvPolynomial (ι × ι) ℤ := fun k ↦ A'.adjugate k i₀
      let v : ι → MvPolynomial (ι × ι) ℤ := fun k ↦ A'.adjugate k i
      let N' := ((1 : Matrix ι ι (MvPolynomial (ι × ι) ℤ)).updateCol j₀ u).updateCol j v
      have hAN :
          A' * N' =
            (A'.updateCol j₀ (A'.det • Pi.single i₀ 1)).updateCol j
              (A'.det • Pi.single i 1) := by
        refine Matrix.ext fun r c ↦ ?_
        by_cases hcj : c = j
        · subst hcj
          have hcol : (fun k ↦ N' k c) = v := by
            ext k
            simp [N']
          change (A' *ᵥ (fun k ↦ N' k c)) r = _
          rw [hcol]
          change (A' * A'.adjugate) r i = _
          rw [Matrix.mul_adjugate]
          simp [Matrix.one_apply, Pi.single_apply, eq_comm]
        · by_cases hcj0 : c = j₀
          · subst hcj0
            have hcol : (fun k ↦ N' k c) = u := by
              ext k
              simp [N', Matrix.updateCol_ne hcj]
            change (A' *ᵥ (fun k ↦ N' k c)) r = _
            rw [hcol]
            change (A' * A'.adjugate) r i₀ = _
            rw [Matrix.mul_adjugate]
            simp [Matrix.updateCol_ne hcj, Matrix.one_apply, Pi.single_apply, eq_comm]
          · have hcol : (fun k ↦ N' k c) = Pi.single c 1 := by
              ext k
              simp [N', Matrix.updateCol_ne hcj, Matrix.updateCol_ne hcj0,
                Matrix.one_apply, Pi.single_apply, eq_comm]
            change (A' *ᵥ (fun k ↦ N' k c)) r = _
            rw [hcol, Matrix.mulVec_single_one]
            simp [Matrix.updateCol_ne hcj, Matrix.updateCol_ne hcj0]
      let Q' := (A'.updateCol j (Pi.single i 1)).updateCol j₀ (Pi.single i₀ 1)
      have hdetAN : (A' * N').det = A'.det * (A'.det * Q'.det) := by
        rw [hAN, Matrix.det_updateCol_smul, Matrix.updateCol_comm A' hj,
          Matrix.det_updateCol_smul]
      have hcancel : N'.det = A'.det * Q'.det := by
        apply mul_left_cancel₀ (Matrix.det_mvPolynomialX_ne_zero ι ℤ)
        rw [← Matrix.det_mul, hdetAN]
      have hminor :
          A'.adjugate j₀ i₀ * A'.adjugate j i - A'.adjugate j i₀ * A'.adjugate j₀ i =
            A'.det * Q'.det := by
        rw [← det_one_updateCol_pair hj u v]
        exact hcancel
      let φ : MvPolynomial (ι × ι) ℤ →ₐ[ℤ] R :=
        MvPolynomial.aeval (fun p : ι × ι ↦ M₀ p.1 p.2)
      have hmapM : φ.mapMatrix A' = M₀ := Matrix.mvPolynomialX_mapMatrix_aeval ℤ M₀
      have hmapAdj : ∀ p q : ι, φ (A'.adjugate p q) = M₀.adjugate p q := by
        intro p q
        change (φ.mapMatrix A'.adjugate) p q = M₀.adjugate p q
        rw [AlgHom.map_adjugate, hmapM]
      have hmapDet : φ A'.det = 0 := by
        rw [AlgHom.map_det, hmapM, hdet]
      have heval := congrArg φ hminor
      rw [map_sub, map_mul, map_mul, map_mul, hmapAdj, hmapAdj, hmapAdj, hmapAdj,
        hmapDet, zero_mul] at heval
      exact sub_eq_zero.mp heval

/-- **Corank-$1$ Rank-$1$ Kodaira--Spencer Factorization over a Field**: if $\det M_0 = 0$ and
$\mathrm{adj}(M_0) \ne 0$ over a field $k$, there exist nonzero vectors $v, w \in k^\iota$ such
that $M_0 v = 0$, $M_0^T w = 0$, $\mathrm{adj}(M_0) = v w^T$, and for every formal family $M$ with
$\mathrm{ev}_0(M) = M_0$ and every $a \in \sigma$,
$\mathrm{ev}_0(D_a(\det M)) = w \mathbin{\bullet} (\mathrm{ev}_0(D_a M) *_{\mathrm v} v)$. -/
theorem exists_rank_one_adjugate_factorization_of_corank_one {k ι : Type*} [Field k] [Fintype ι]
    [DecidableEq ι] {M₀ : Matrix ι ι k} (hdet : M₀.det = 0) (hadj : M₀.adjugate ≠ 0) :
    ∃ v w : ι → k,
      v ≠ 0 ∧
      w ≠ 0 ∧
      M₀ *ᵥ v = 0 ∧
      M₀ᵀ *ᵥ w = 0 ∧
      M₀.adjugate = Matrix.vecMulVec v w ∧
      ∀ {σ : Type*} (a : σ) (M : Matrix ι ι (MvPowerSeries σ k)),
        originEvalMatrix M = M₀ →
        originEval (serreTateDeriv a M.det) =
          dotProduct w (serreTateMatrixJet a M *ᵥ v) := by
  obtain ⟨j₀, i₀, hc⟩ : ∃ j₀ i₀ : ι, M₀.adjugate j₀ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hadj
    ext j i
    exact hall j i
  let v : ι → k := fun j ↦ M₀.adjugate j i₀
  let w : ι → k := fun i ↦ (M₀.adjugate j₀ i₀)⁻¹ * M₀.adjugate j₀ i
  have hv_ne : v ≠ 0 := by
    intro hv0
    exact hc (congrFun hv0 j₀)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hw_i0 : w i₀ = 0 := congrFun hw0 i₀
    dsimp [w] at hw_i0
    rw [inv_mul_cancel₀ hc] at hw_i0
    exact one_ne_zero hw_i0
  have hMv : M₀ *ᵥ v = 0 := mulVec_adjugate_col_eq_zero hdet i₀
  have hMw : M₀ᵀ *ᵥ w = 0 := by
    have hrow : w = (M₀.adjugate j₀ i₀)⁻¹ • (fun i ↦ M₀.adjugate j₀ i) := rfl
    rw [hrow, Matrix.mulVec_smul, transpose_mulVec_adjugate_row_eq_zero hdet j₀, smul_zero]
  have hfact : M₀.adjugate = Matrix.vecMulVec v w := by
    ext j i
    rw [Matrix.vecMulVec_apply]
    dsimp [v, w]
    have hcomm := adjugate_entry_mul_comm_of_det_eq_zero hdet i j i₀ j₀
    calc
      M₀.adjugate j i =
          (M₀.adjugate j₀ i₀)⁻¹ * (M₀.adjugate j₀ i₀ * M₀.adjugate j i) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ = (M₀.adjugate j₀ i₀)⁻¹ * (M₀.adjugate j i₀ * M₀.adjugate j₀ i) := by
        rw [hcomm]
      _ = M₀.adjugate j i₀ * ((M₀.adjugate j₀ i₀)⁻¹ * M₀.adjugate j₀ i) := by
        ring
  refine ⟨v, w, hv_ne, hw_ne, hMv, hMw, hfact, ?_⟩
  intro σ a M hM₀
  rw [originEval_serreTateDeriv_det, hM₀, hfact, trace_vecMulVec_mul]

/-- Over any nonempty finite index set $\iota$, $\mathrm{adj}(M_0) = 0$ implies $\det M_0 = 0$. -/
theorem det_eq_zero_of_adjugate_eq_zero {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M₀ : Matrix ι ι R} (hadj : M₀.adjugate = 0) :
    M₀.det = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h := congrArg (fun N : Matrix ι ι R ↦ N i₀ i₀) (Matrix.mul_adjugate M₀)
  rw [hadj, Matrix.mul_zero, Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h
  exact h.symm

/-- **Higher-Corank Vanishing Theorem**: if $\iota$ is nonempty and
$\mathrm{adj}(\mathrm{ev}_0 M) = 0$, then $\mathrm{ev}_0(\det M) = 0$ and
$\mathrm{ev}_0(D_a(\det M)) = \mathrm{coeff}_{e_a}(\det M) = 0$ for every formal deformation $M$
and every coordinate $a \in \sigma$. -/
theorem higher_corank_det_and_jet_eq_zero {σ R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι (MvPowerSeries σ R)}
    (hadj : (originEvalMatrix M).adjugate = 0) (a : σ) :
    originEval M.det = 0 ∧
      originEval (serreTateDeriv a M.det) = 0 ∧
      MvPowerSeries.coeff (Finsupp.single a 1) M.det = 0 := by
  have hdet0 : originEval M.det = 0 := by
    rw [← det_originEvalMatrix]
    exact det_eq_zero_of_adjugate_eq_zero hadj
  have hjet0 : originEval (serreTateDeriv a M.det) = 0 := by
    rw [originEval_serreTateDeriv_det, hadj, Matrix.zero_mul, Matrix.trace_zero]
  have hcf0 : MvPowerSeries.coeff (Finsupp.single a 1) M.det = 0 := by
    rw [← originEval_serreTateDeriv, hjet0]
  exact ⟨hdet0, hjet0, hcf0⟩

/-- If two distinct rows $r_1 \ne r_2$ of $M_0$ vanish, then $\mathrm{adj}(M_0) = 0$. -/
theorem adjugate_eq_zero_of_two_rows_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M₀ : Matrix ι ι R} {r₁ r₂ : ι} (hr : r₁ ≠ r₂)
    (h₁ : ∀ j : ι, M₀ r₁ j = 0) (h₂ : ∀ j : ι, M₀ r₂ j = 0) :
    M₀.adjugate = 0 := by
  ext i j
  rw [Matrix.adjugate_apply, Matrix.zero_apply]
  by_cases hj1 : r₁ = j
  · have hj2 : r₂ ≠ j := by
      intro heq
      exact hr (hj1.trans heq.symm)
    refine Matrix.det_eq_zero_of_row_eq_zero r₂ ?_
    intro k
    rw [Matrix.updateRow_ne hj2, h₂ k]
  · refine Matrix.det_eq_zero_of_row_eq_zero r₁ ?_
    intro k
    rw [Matrix.updateRow_ne hj1, h₁ k]

/-- If two distinct columns $c_1 \ne c_2$ of $M_0$ vanish, then $\mathrm{adj}(M_0) = 0$. -/
theorem adjugate_eq_zero_of_two_cols_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M₀ : Matrix ι ι R} {c₁ c₂ : ι} (hc : c₁ ≠ c₂)
    (h₁ : ∀ i : ι, M₀ i c₁ = 0) (h₂ : ∀ i : ι, M₀ i c₂ = 0) :
    M₀.adjugate = 0 := by
  rw [← Matrix.transpose_transpose M₀.adjugate, Matrix.adjugate_transpose]
  have hT : M₀ᵀ.adjugate = 0 :=
    adjugate_eq_zero_of_two_rows_eq_zero hc h₁ h₂
  rw [hT, Matrix.transpose_zero]

/-- Two-zero-rows higher-corank vanishing of $\det M$ and all first-order Serre--Tate jets
$D_a(\det M)$ at the origin. -/
theorem two_zero_rows_det_and_jet_eq_zero {σ R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι (MvPowerSeries σ R)} {r₁ r₂ : ι} (hr : r₁ ≠ r₂)
    (h₁ : ∀ j : ι, originEvalMatrix M r₁ j = 0)
    (h₂ : ∀ j : ι, originEvalMatrix M r₂ j = 0) (a : σ) :
    originEval M.det = 0 ∧
      originEval (serreTateDeriv a M.det) = 0 ∧
      MvPowerSeries.coeff (Finsupp.single a 1) M.det = 0 := by
  have hne : Nonempty ι := ⟨r₁⟩
  exact higher_corank_det_and_jet_eq_zero
    (adjugate_eq_zero_of_two_rows_eq_zero hr h₁ h₂) a

/-- Two-zero-columns higher-corank vanishing of $\det M$ and all first-order Serre--Tate jets
$D_a(\det M)$ at the origin. -/
theorem two_zero_cols_det_and_jet_eq_zero {σ R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι (MvPowerSeries σ R)} {c₁ c₂ : ι} (hc : c₁ ≠ c₂)
    (h₁ : ∀ i : ι, originEvalMatrix M i c₁ = 0)
    (h₂ : ∀ i : ι, originEvalMatrix M i c₂ = 0) (a : σ) :
    originEval M.det = 0 ∧
      originEval (serreTateDeriv a M.det) = 0 ∧
      MvPowerSeries.coeff (Finsupp.single a 1) M.det = 0 := by
  have hne : Nonempty ι := ⟨c₁⟩
  exact higher_corank_det_and_jet_eq_zero
    (adjugate_eq_zero_of_two_cols_eq_zero hc h₁ h₂) a

/-- **Quadratic vanishing in higher corank**: for any $1$-parameter formal deformation
$M \in M_\iota(R[\![ X_{\mathrm{Fin}\,1} ]\!])$ whose special fiber satisfies
$\mathrm{adj}(\mathrm{ev}_0 M) = 0$, one has $X_0^2 \mid \det M$. -/
theorem X_sq_dvd_det_of_adjugate_originEvalMatrix_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι (MvPowerSeries (Fin 1) R)}
    (hadj : (originEvalMatrix M).adjugate = 0) :
    (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) R) ^ 2 ∣ M.det := by
  obtain ⟨h0, _, h1⟩ := higher_corank_det_and_jet_eq_zero hadj (0 : Fin 1)
  rw [MvPowerSeries.X_pow_dvd_iff]
  intro m hm
  have hm_cases : m 0 = 0 ∨ m 0 = 1 := by omega
  rcases hm_cases with hm0 | hm1
  · have hmeq : m = 0 := by
      refine Finsupp.ext fun i ↦ ?_
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact hm0
    rw [hmeq, coeff_zero_eq_constantCoeff_apply, ← originEval_apply, h0]
  · have hmeq : m = Finsupp.single (0 : Fin 1) 1 := by
      refine Finsupp.ext fun i ↦ ?_
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      rw [hm1, Finsupp.single_eq_same]
    rw [hmeq, h1]

end CorankTransversality

/-! ### Part 5: Concrete Verschiebung Witnesses and Corank-2 Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- $2 \times 2$ corank-$1$ base Verschiebung matrix $\mathrm{diag}(1, 0)$ over
$\mathbb{Z}/p\mathbb{Z}$. -/
def corankOne2x2Base (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- $2 \times 2$ complementary tangent direction $\mathrm{diag}(0, 1)$ over
$\mathbb{Z}/p\mathbb{Z}$. -/
def corankOne2x2Dir (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of ![![0, 0], ![0, 1]]

/-- $2 \times 2$ corank-$1$ formal Serre--Tate Verschiebung family
$M(X) = \mathrm{diag}(1, 0) + X_0\,\mathrm{diag}(0, 1)$ over $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def corankOne2x2Family (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 1) (ZMod p)) :=
  rayMatrixFamily 0 (corankOne2x2Base p) (corankOne2x2Dir p)

/-- Non-vacuity witness 1: over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), `corankOne2x2Family p` has
singular special fiber $\det M_0 = 0$, nonzero adjugate, unit linear Serre--Tate jet
$\mathrm{ev}_0(D_0(\det M)) = 1 \ne 0$, and exact first-order divisibility
$X_0 \mid \det M$, $X_0^2 \nmid \det M$. -/
theorem corankOne2x2Family_transverse (p : ℕ) [Fact p.Prime] :
    (corankOne2x2Base p).det = 0 ∧
      (corankOne2x2Base p).adjugate ≠ 0 ∧
      originEvalMatrix (constMatrix (σ := Fin 1) (corankOne2x2Base p)) = corankOne2x2Base p ∧
      originEval (serreTateDeriv 0 (corankOne2x2Family p).det) = 1 ∧
      (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ∣
        (corankOne2x2Family p).det ∧
      ¬ ((MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ 2 ∣
        (corankOne2x2Family p).det) := by
  have hdet0 : (corankOne2x2Base p).det = 0 := by
    rw [corankOne2x2Base, Matrix.det_fin_two]
    simp
  have htr1 : ((corankOne2x2Base p).adjugate * corankOne2x2Dir p).trace = 1 := by
    rw [corankOne2x2Base, corankOne2x2Dir, Matrix.adjugate_fin_two]
    simp [Matrix.trace, Fin.sum_univ_two]
  have hadj_ne : (corankOne2x2Base p).adjugate ≠ 0 := by
    intro hz
    rw [hz, Matrix.zero_mul, Matrix.trace_zero] at htr1
    exact zero_ne_one htr1
  have hjet : originEval (serreTateDeriv 0 (corankOne2x2Family p).det) = 1 := by
    rw [corankOne2x2Family, originEval_serreTateDeriv_det_rayMatrixFamily, htr1]
  have hdvd1 :
      (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ∣
        (corankOne2x2Family p).det := by
    apply X_dvd_det_of_det_originEvalMatrix_eq_zero
    rw [corankOne2x2Family, originEvalMatrix_rayMatrixFamily, hdet0]
  have hndvd2 :
      ¬ ((MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ 2 ∣
        (corankOne2x2Family p).det) := by
    apply not_X_sq_dvd_det_of_adjugateTracePairing_ne_zero (a := (0 : Fin 1))
    rw [corankOne2x2Family, originEvalMatrix_rayMatrixFamily,
      serreTateMatrixJet_rayMatrixFamily_self, adjugateTracePairing_apply, htr1]
    exact one_ne_zero
  exact ⟨hdet0, hadj_ne, originEvalMatrix_constMatrix (corankOne2x2Base p), hjet, hdvd1, hndvd2⟩

/-- $3 \times 3$ corank-$1$ base Verschiebung matrix $\mathrm{diag}(1, 1, 0)$ over
$\mathbb{Z}/p\mathbb{Z}$. -/
def corankOne3x3Base (p : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  Matrix.diagonal ![1, 1, 0]

/-- $3 \times 3$ directional perturbation family on `UnitarySerreTateIdx 2 1` activating
$(0, 0)$ along the $(2, 2)$ corank-$1$ slot and vanishing along $(1, 0)$. -/
def corankOne3x3Dir (p : ℕ) :
    UnitarySerreTateIdx 2 1 → Matrix (Fin 3) (Fin 3) (ZMod p) :=
  fun ab ↦ if ab = (0, 0) then Matrix.diagonal ![0, 0, 1] else 0

/-- $3 \times 3$ corank-$1$ unitary signature-$(2, 1)$ formal Verschiebung family over
$\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def corankOne3x3UnitaryFamily (p : ℕ) :
    Matrix (Fin 3) (Fin 3) (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) :=
  affineMatrixFamily (corankOne3x3Base p) (corankOne3x3Dir p)

/-- Non-vacuity witness 2: on `UnitarySerreTateIdx 2 1` over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime),
`corankOne3x3UnitaryFamily p` has corank-$1$ special fiber, nonvanishing linear jet $= 1$ along
$(0, 0)$ (so $X_{(0,0)}^2 \nmid \det M$), and vanishing linear jet $= 0$ along $(1, 0)$. -/
theorem corankOne3x3UnitaryFamily_transverse (p : ℕ) [Fact p.Prime] :
    (corankOne3x3Base p).det = 0 ∧
      (corankOne3x3Base p).adjugate ≠ 0 ∧
      originEvalMatrix (constMatrix (σ := UnitarySerreTateIdx 2 1) (corankOne3x3Base p)) =
        corankOne3x3Base p ∧
      mapMatrixLinearMap (serreTateDeriv ((0 : Fin 2), (0 : Fin 1)))
        (corankOne3x3UnitaryFamily p) =
          serreTateMatrixDeriv ((0 : Fin 2), (0 : Fin 1)) (corankOne3x3UnitaryFamily p) ∧
      originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 1))
        (corankOne3x3UnitaryFamily p).det) = 1 ∧
      originEval (serreTateDeriv ((1 : Fin 2), (0 : Fin 1))
        (corankOne3x3UnitaryFamily p).det) = 0 ∧
      ¬ ((MvPowerSeries.X ((0 : Fin 2), (0 : Fin 1)) :
          MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) ^ 2 ∣
        (corankOne3x3UnitaryFamily p).det) := by
  have hdet0 : (corankOne3x3Base p).det = 0 := by
    rw [corankOne3x3Base, Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  have hadj22 : (corankOne3x3Base p).adjugate 2 2 = 1 := by
    rw [corankOne3x3Base, Matrix.adjugate_diagonal, Matrix.diagonal_apply_eq]
    have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [herase]
    simp
  have hadj_ne : (corankOne3x3Base p).adjugate ≠ 0 := by
    intro hz
    rw [hz, Matrix.zero_apply] at hadj22
    exact zero_ne_one hadj22
  have htr00 : ((corankOne3x3Base p).adjugate * corankOne3x3Dir p (0, 0)).trace = 1 := by
    have hdir0 : corankOne3x3Dir p (0, 0) = Matrix.diagonal ![0, 0, 1] := by
      rw [corankOne3x3Dir, ite_eq_left rfl]
    rw [hdir0, corankOne3x3Base, Matrix.adjugate_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_three]
    have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    simp [herase]
  have hjet00 :
      originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 1))
        (corankOne3x3UnitaryFamily p).det) = 1 := by
    rw [corankOne3x3UnitaryFamily, originEval_serreTateDeriv_det_affineMatrixFamily, htr00]
  have hjet10 :
      originEval (serreTateDeriv ((1 : Fin 2), (0 : Fin 1))
        (corankOne3x3UnitaryFamily p).det) = 0 := by
    have hne : ((1 : Fin 2), (0 : Fin 1)) ≠ ((0 : Fin 2), (0 : Fin 1)) := by decide
    have hdir1 : corankOne3x3Dir p (1, 0) = 0 := by
      rw [corankOne3x3Dir, ite_eq_right hne]
    rw [corankOne3x3UnitaryFamily, originEval_serreTateDeriv_det_affineMatrixFamily,
      hdir1, Matrix.mul_zero, Matrix.trace_zero]
  have hndvd :
      ¬ ((MvPowerSeries.X ((0 : Fin 2), (0 : Fin 1)) :
          MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) ^ 2 ∣
        (corankOne3x3UnitaryFamily p).det) := by
    apply not_X_sq_dvd_det_of_adjugateTracePairing_ne_zero (a := ((0 : Fin 2), (0 : Fin 1)))
    rw [corankOne3x3UnitaryFamily, originEvalMatrix_affineMatrixFamily,
      serreTateMatrixJet_affineMatrixFamily, adjugateTracePairing_apply, htr00]
    exact one_ne_zero
  exact ⟨hdet0, hadj_ne, originEvalMatrix_constMatrix (corankOne3x3Base p), rfl,
    hjet00, hjet10, hndvd⟩

/-- Corank-$2$ counterexample family $M(X) = 0 + X_0 I_2 \in
M_2((\mathbb{Z}/p\mathbb{Z})[\![ X_{\mathrm{Fin}\,1} ]\!])$ with invertible tangent
direction $M_1 = I_2$. -/
noncomputable def corankTwo2x2Counterexample (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 1) (ZMod p)) :=
  rayMatrixFamily 0 0 1

/-- **Sharpness Theorem 1 (Necessity of $\mathrm{adj}(M_0) \ne 0$ / corank $1$)**: for
$M(X) = 0 + X_0 I_2$ over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), the deformation direction
$M_1 = I_2$ has $\det M_1 = 1 \ne 0$ and $\det M(X) = X_0^2 \ne 0$, yet $\mathrm{adj}(M_0) = 0$
forces $\mathrm{ev}_0(\det M) = 0$, $\mathrm{ev}_0(D_0(\det M)) = 0$, and $X_0^2 \mid \det M$. -/
theorem corankTwo2x2Counterexample_vanishing (p : ℕ) [Fact p.Prime] :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∧
      (originEvalMatrix (corankTwo2x2Counterexample p)).adjugate = 0 ∧
      (corankTwo2x2Counterexample p).det =
        (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ 2 ∧
      (corankTwo2x2Counterexample p).det ≠ 0 ∧
      originEval (corankTwo2x2Counterexample p).det = 0 ∧
      originEval (serreTateDeriv 0 (corankTwo2x2Counterexample p).det) = 0 ∧
      (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ 2 ∣
        (corankTwo2x2Counterexample p).det := by
  have hadj0 : (originEvalMatrix (corankTwo2x2Counterexample p)).adjugate = 0 := by
    rw [corankTwo2x2Counterexample, originEvalMatrix_rayMatrixFamily, Matrix.adjugate_zero]
  have hdetX :
      (corankTwo2x2Counterexample p).det =
        (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ 2 := by
    rw [corankTwo2x2Counterexample, Matrix.det_fin_two]
    simp
    ring
  have hdet_ne : (corankTwo2x2Counterexample p).det ≠ 0 := by
    rw [hdetX]
    intro hz
    have hcf := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)) hz
    rw [MvPowerSeries.coeff_X_pow, ite_eq_left rfl, coeff_zero] at hcf
    exact one_ne_zero hcf
  obtain ⟨hev0, hjet0, _⟩ := higher_corank_det_and_jet_eq_zero hadj0 (0 : Fin 1)
  exact ⟨Matrix.det_one, hadj0, hdetX, hdet_ne, hev0, hjet0,
    X_sq_dvd_det_of_adjugate_originEvalMatrix_eq_zero hadj0⟩

/-- Invertible off-diagonal perturbation $M_1 = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$ over $\mathbb{Z}/p\mathbb{Z}$ in $\ker(\Lambda_{\mathrm{diag}(1, 0)})$. -/
def corankOneTangentialDir (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Corank-$1$ tangential deformation family $M(X) = \mathrm{diag}(1, 0) + X_0 M_1$ with
$\det M(X) = -X_0^2$. -/
noncomputable def corankOneTangentialCounterexample (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 1) (ZMod p)) :=
  rayMatrixFamily 0 (corankOne2x2Base p) (corankOneTangentialDir p)

/-- **Sharpness Theorem 2 (Sharpness of $\Lambda_{M_0}(M_1) \ne 0$ in corank $1$)**: even when
$\det M_0 = 0$, $\mathrm{adj}(M_0) \ne 0$, and $M_1$ is invertible ($\det M_1 = -1 \ne 0$), a
tangential direction satisfying $\Lambda_{M_0}(M_1) = 0$ produces $\det M(X) = -X_0^2 \ne 0$ with
vanishing linear jet $\mathrm{ev}_0(D_0(\det M)) = 0$ and $X_0^2 \mid \det M$. -/
theorem corankOneTangentialCounterexample_vanishing (p : ℕ) [Fact p.Prime] :
    (corankOne2x2Base p).adjugate ≠ 0 ∧
      (corankOneTangentialDir p).det = -1 ∧
      adjugateTracePairing (corankOne2x2Base p) (corankOneTangentialDir p) = 0 ∧
      mapMatrixLinearMap (serreTateDeriv (0 : Fin 1)) (corankOneTangentialCounterexample p) =
        serreTateMatrixDeriv 0 (corankOneTangentialCounterexample p) ∧
      (corankOneTangentialCounterexample p).det ≠ 0 ∧
      originEval (serreTateDeriv 0 (corankOneTangentialCounterexample p).det) = 0 ∧
      (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ 2 ∣
        (corankOneTangentialCounterexample p).det := by
  have hadj_ne : (corankOne2x2Base p).adjugate ≠ 0 :=
    (corankOne2x2Family_transverse p).2.1
  have hdet1 : (corankOneTangentialDir p).det = -1 := by
    rw [corankOneTangentialDir, Matrix.det_fin_two]
    simp
  have hpair0 : adjugateTracePairing (corankOne2x2Base p) (corankOneTangentialDir p) = 0 := by
    rw [adjugateTracePairing_apply, corankOne2x2Base, corankOneTangentialDir,
      Matrix.adjugate_fin_two]
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdetX :
      (corankOneTangentialCounterexample p).det =
        -((MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ 2) := by
    rw [corankOneTangentialCounterexample, corankOne2x2Base, corankOneTangentialDir,
      Matrix.det_fin_two]
    simp
    ring
  have hdet_ne : (corankOneTangentialCounterexample p).det ≠ 0 := by
    rw [hdetX, neg_ne_zero]
    intro hz
    have hcf := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)) hz
    rw [MvPowerSeries.coeff_X_pow, ite_eq_left rfl, coeff_zero] at hcf
    exact one_ne_zero hcf
  have hjet0 :
      originEval (serreTateDeriv 0 (corankOneTangentialCounterexample p).det) = 0 := by
    rw [corankOneTangentialCounterexample, originEval_serreTateDeriv_det_rayMatrixFamily,
      ← adjugateTracePairing_apply, hpair0]
  have hdvd2 :
      (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ 2 ∣
        (corankOneTangentialCounterexample p).det := by
    rw [hdetX]
    exact ⟨-1, by ring⟩
  exact ⟨hadj_ne, hdet1, hpair0, rfl, hdet_ne, hjet0, hdvd2⟩

end ConcreteWitnessesAndSharpness

end NumberTheory.UnitaryShimura.HasseJetTransversality
