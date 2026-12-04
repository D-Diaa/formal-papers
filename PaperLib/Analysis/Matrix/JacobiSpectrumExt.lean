module

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Matrix.UnreducedTridiagonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spectral Simplicity and Diagonalizability of Unreduced Jacobi and Tridiagonal Matrices

This module develops spectral simplicity, similarity diagonalizability, characteristic polynomial
factorization, and zero-diagonal sign-symmetry for real symmetric tridiagonal matrices
(`Matrix.symTridiag`) and general unreduced Jacobi / tridiagonal matrices
(`Matrix.tridiagonalMatrix`), proved using standard Lean axioms:

1. **Diagonalizability criteria**: any square matrix over a field `K` with a full system of
   eigenvectors attached to pairwise distinct eigenvalues is diagonalizable
   (`Matrix.IsDiagonalizable.of_distinct_eigenvalues`), and every finite Hermitian matrix over an
   `RCLike` field (in particular every real symmetric matrix) is diagonalizable
   (`Matrix.IsHermitian.isDiagonalizable`).
2. **Characteristic polynomial splitting and simple spectrum of `Matrix.symTridiag`**:
   characteristic polynomial splitting into linear factors over eigenvalues for general symmetric
   tridiagonal matrices (`Matrix.IsHermitian.symTridiag_charpoly_eq_prod`), and, via
   `PaperLib.Analysis.Matrix.UnreducedTridiagonal`, strictly increasing real eigenvalues with
   nonzero eigenvectors (`Matrix.IsHermitian.symTridiag_exists_distinct_eigenvalues`) and
   squarefree characteristic polynomial (`Matrix.IsHermitian.symTridiag_squarefree_charpoly`).
3. **Jacobi symmetrization and real simple spectrum**: when all subdiagonal/superdiagonal products
   satisfy `a k * c k > 0`, a positive diagonal similarity transforms `Matrix.tridiagonalMatrix`
   into an unreduced `Matrix.symTridiag` (`Matrix.tridiagonalMatrix_symm_similarity`), yielding
   real similarity diagonalizability (`Matrix.tridiagonalMatrix_isDiagonalizable_of_pos_mul`) and
   strictly increasing real eigenvalues splitting the characteristic polynomial with eigenvectors
   (`Matrix.tridiagonalMatrix_exists_distinct_real_eigenvalues`).
4. **Zero-diagonal sign symmetry and odd-order singularity**: alternating sign conjugation negates
   any zero-diagonal tridiagonal matrix over any ring
   (`Matrix.tridiagonalMatrix_neg_conj_of_zero_diag`), preserving the characteristic polynomial
   (`Matrix.tridiagonalMatrix_neg_charpoly_of_zero_diag`) and forcing odd-order determinants to
   vanish over any commutative ring (`Matrix.det_tridiagonalMatrix_zero_diag_odd`).
5. **Witnesses**: explicit `2 × 2` symmetric tridiagonal distinct-vs-degenerate sharpness witness,
   `2 × 2` negative-off-diagonal Jacobi similarity and eigenvalue witness, a `2 × 2` degenerate
   non-diagonalizable witness (`a 0 * c 0 = 0`), and a `3 × 3` / `2 × 2` zero-diagonal odd/even
   determinant witness.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Polynomial

namespace Matrix

open PaperLib.Matrix (IsDiagonalizable isDiagonalizable_iff isDiagonalizable_iff_exists_basis
  isDiagonalizable_conj_iff isDiagonalizable_sub_smul_one_iff)

/-! ### 1. General Diagonalizability Criteria -/

section DiagonalizableCriteria

/-- Over any field `K`, a square matrix `A : Matrix n n K` admitting nonzero eigenvectors for an
injective family of eigenvalues `μ : n → K` is similarity diagonalizable. -/
theorem IsDiagonalizable.of_distinct_eigenvalues {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {A : Matrix n n K} {μ : n → K} (hμ : Function.Injective μ)
    (hv : ∀ i, ∃ v : n → K, v ≠ 0 ∧ A *ᵥ v = μ i • v) :
    IsDiagonalizable A := by
  choose v hv0 hveq using hv
  have hEig : ∀ i : n, Module.End.HasEigenvector A.mulVecLin (μ i) (v i) := by
    intro i
    refine Module.End.hasEigenvector_iff.mpr ⟨?_, hv0 i⟩
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
    exact hveq i
  have hli : LinearIndependent K v :=
    Module.End.eigenvectors_linearIndependent' A.mulVecLin μ hμ v hEig
  have hcard : Fintype.card n = Module.finrank K (n → K) := by
    rw [Module.finrank_pi]
  let b : Module.Basis n K (n → K) := basisOfLinearIndependentOfCardEqFinrank' v hli hcard
  rw [isDiagonalizable_iff_exists_basis]
  refine ⟨b, μ, fun i ↦ ?_⟩
  have hbi : b i = v i := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
  rw [hbi]
  exact hveq i

/-- Every finite Hermitian matrix over an `RCLike` scalar field `𝕜` is similarity diagonalizable.
-/
theorem IsHermitian.isDiagonalizable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    IsDiagonalizable A := by
  rw [isDiagonalizable_iff]
  let P : (Matrix n n 𝕜)ˣ := Unitary.toUnits hA.eigenvectorUnitary
  refine ⟨P, fun i ↦ (hA.eigenvalues i : 𝕜), ?_⟩
  have hconj := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at hconj
  simpa [P, Function.comp_def, RCLike.algebraMap_eq_ofReal] using hconj

end DiagonalizableCriteria

/-! ### 2. Characteristic Polynomial Splitting and Simple Spectrum of `Matrix.symTridiag` -/

section SymTridiagSpectrum

/-- Characteristic polynomial factorization of any real symmetric tridiagonal matrix into linear
factors over its eigenvalues. -/
theorem IsHermitian.symTridiag_charpoly_eq_prod {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (symTridiag N a b).charpoly =
      ∏ i : Fin N,
        (Polynomial.X - Polynomial.C ((isHermitian_symTridiag N a b).eigenvalues i)) := by
  simpa using (isHermitian_symTridiag N a b).charpoly_eq

/-- Every unreduced real symmetric tridiagonal matrix `symTridiag N a b` admits a strictly
increasing sequence of `N` real eigenvalues splitting its characteristic polynomial into linear
factors together with nonzero eigenvectors. -/
theorem IsHermitian.symTridiag_exists_distinct_eigenvalues {N : ℕ} (a : Fin N → ℝ)
    {b : Fin (N - 1) → ℝ} (hb : ∀ i : Fin (N - 1), b i ≠ 0) :
    ∃ μ : Fin N → ℝ, StrictMono μ ∧
      (symTridiag N a b).charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (μ i)) ∧
      ∀ i, ∃ v : Fin N → ℝ, v ≠ 0 ∧ symTridiag N a b *ᵥ v = μ i • v := by
  let hJ := isHermitian_symTridiag N a b
  let e₀ : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let e : Fin N ≃ Fin N :=
    (Fin.revPerm.trans (finCongr (Fintype.card_fin N).symm)).trans e₀
  let μ : Fin N → ℝ := fun i ↦ hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm i)
  have hμ_val : ∀ i : Fin N, μ i = hJ.eigenvalues (e i) := fun i ↦ by
    dsimp only [μ, e, e₀, IsHermitian.eigenvalues, Equiv.trans_apply, Fin.revPerm_apply,
      finCongr_eq_equivCast, Equiv.cast_apply]
    rw [IsHermitian.eigenvaluesInc_def, Equiv.symm_apply_apply]
    congr 1
    ext
    simp [Fin.val_rev]
  refine ⟨μ,
    fun _ _ hij ↦ symTridiag_strictMono_eigenvaluesInc a hb (Fin.cast_strictMono _ hij),
    ?_, fun i ↦ ?_⟩
  · rw [IsHermitian.symTridiag_charpoly_eq_prod]
    exact (Fintype.prod_equiv e (fun i ↦ Polynomial.X - Polynomial.C (μ i))
      (fun j ↦ Polynomial.X - Polynomial.C (hJ.eigenvalues j)) fun i ↦ by
        rw [hμ_val i]).symm
  · refine ⟨⇑(hJ.eigenvectorBasis (e i)), ?_, ?_⟩
    · intro h0
      exact hJ.eigenvectorBasis.orthonormal.ne_zero (e i)
        (WithLp.ofLp_injective 2 (by simpa using h0))
    · simpa [hμ_val i] using hJ.mulVec_eigenvectorBasis (e i)

/-- The characteristic polynomial of an unreduced real symmetric tridiagonal matrix is
squarefree (has no repeated roots). -/
theorem IsHermitian.symTridiag_squarefree_charpoly {N : ℕ} (a : Fin N → ℝ)
    {b : Fin (N - 1) → ℝ} (hb : ∀ i : Fin (N - 1), b i ≠ 0) :
    Squarefree (symTridiag N a b).charpoly := by
  rw [IsHermitian.symTridiag_charpoly_eq_prod]
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro i _ j _ hij
    have hne : (isHermitian_symTridiag N a b).eigenvalues i ≠
        (isHermitian_symTridiag N a b).eigenvalues j :=
      fun h ↦ hij (symTridiag_injective_eigenvalues a hb h)
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr hne))).isRelPrime
  · intro i _
    exact (Polynomial.irreducible_X_sub_C _).squarefree

end SymTridiagSpectrum

/-! ### 3. Symmetrization of General Jacobi Matrices (`0 < a k * c k`) -/

section JacobiSimilarity

private noncomputable def jacobiScaleNat (a c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => jacobiScaleNat a c k * Real.sqrt (a k / c k)

private lemma jacobiScaleNat_pos {n : ℕ} {a c : ℕ → ℝ}
    (hac : ∀ k : ℕ, k + 1 < n → 0 < a k * c k) :
    ∀ k : ℕ, k < n → 0 < jacobiScaleNat a c k := by
  intro k hk
  induction k with
  | zero => simp [jacobiScaleNat]
  | succ m ih =>
    have hm : m < n := by omega
    have hacm : 0 < a m * c m := hac m hk
    have hdiv : 0 < a m / c m := by
      rcases mul_pos_iff.mp hacm with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · exact div_pos ha hc
      · exact div_pos_of_neg_of_neg ha hc
    exact mul_pos (ih hm) (Real.sqrt_pos.mpr hdiv)

private lemma mul_sqrt_div_eq_div_sqrt_div {x y : ℝ} (hxy : 0 < x * y) :
    y * Real.sqrt (x / y) = x / Real.sqrt (x / y) := by
  have hy : y ≠ 0 := right_ne_zero_of_mul hxy.ne'
  have hdiv : 0 < x / y := by
    rcases mul_pos_iff.mp hxy with ⟨hx, hy'⟩ | ⟨hx, hy'⟩
    · exact div_pos hx hy'
    · exact div_pos_of_neg_of_neg hx hy'
  have hr : 0 < Real.sqrt (x / y) := Real.sqrt_pos.mpr hdiv
  have hsq : Real.sqrt (x / y) * Real.sqrt (x / y) = x / y := Real.mul_self_sqrt hdiv.le
  apply mul_right_cancel₀ hr.ne'
  calc
    y * Real.sqrt (x / y) * Real.sqrt (x / y) = y * (Real.sqrt (x / y) * Real.sqrt (x / y)) := by
      ring
    _ = y * (x / y) := by rw [hsq]
    _ = x := mul_div_cancel₀ x hy
    _ = (x / Real.sqrt (x / y)) * Real.sqrt (x / y) := (div_mul_cancel₀ x hr.ne').symm

/-- **Symmetrizing diagonal similarity for unreduced Jacobi matrices**: if `a k * c k > 0` for all
`k + 1 < n`, then there exist a positive diagonal scaling `d : Fin n → ℝ`, a matrix unit
`P : (Matrix (Fin n) (Fin n) ℝ)ˣ` with `(P : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d`,
and nonzero off-diagonal entries `b' : Fin (n - 1) → ℝ` such that
`P⁻¹ * tridiagonalMatrix a b c n * P = symTridiag n (fun i ↦ b i.1) b'`. -/
theorem tridiagonalMatrix_symm_similarity (n : ℕ) (a b c : ℕ → ℝ)
    (hac : ∀ k : ℕ, k + 1 < n → 0 < a k * c k) :
    ∃ (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (d : Fin n → ℝ) (b' : Fin (n - 1) → ℝ),
      (∀ i, 0 < d i) ∧ (P : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d ∧
        (Matrix.diagonal d).det ≠ 0 ∧ (∀ i, b' i ≠ 0) ∧
        (↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * tridiagonalMatrix a b c n *
            (P : Matrix (Fin n) (Fin n) ℝ) =
          symTridiag n (fun i ↦ b i.1) b' := by
  let d : Fin n → ℝ := fun i ↦ jacobiScaleNat a c i.1
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ jacobiScaleNat_pos hac i.1 i.isLt
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (d i)⁻¹
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hd_pos i).ne']
    · simp [hij]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (hd_pos i).ne']
    · simp [hij]
  let P : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨D, Dinv, hDDinv, hDinvD⟩
  let b' : Fin (n - 1) → ℝ := fun i ↦ c i.1 * Real.sqrt (a i.1 / c i.1)
  have hb'_ne : ∀ i : Fin (n - 1), b' i ≠ 0 := by
    intro i
    have hi : i.1 + 1 < n := by omega
    have haci : 0 < a i.1 * c i.1 := hac i.1 hi
    have hci : c i.1 ≠ 0 := right_ne_zero_of_mul haci.ne'
    have hdiv : 0 < a i.1 / c i.1 := by
      rcases mul_pos_iff.mp haci with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · exact div_pos ha hc
      · exact div_pos_of_neg_of_neg ha hc
    exact mul_ne_zero hci (Real.sqrt_pos.mpr hdiv).ne'
  have hdet : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne'
  refine ⟨P, d, b', hd_pos, rfl, hdet, hb'_ne, ?_⟩
  ext i j
  change (Dinv * tridiagonalMatrix a b c n * D) i j = symTridiag n (fun i ↦ b i.1) b' i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, tridiagonalMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, symTridiag_apply_self]
    rw [mul_assoc, mul_comm (b i.1), ← mul_assoc, inv_mul_cancel₀ (hd_pos i).ne', one_mul]
  · have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    by_cases hsucc : i.1 + 1 = j.1
    · have hk : i.1 < n - 1 := by omega
      have hsym : symTridiag n (fun i ↦ b i.1) b' i j = b' ⟨i.1, hk⟩ := by
        have h1 := symTridiag_succ (fun r : Fin n ↦ b r.1) b' ⟨i.1, hk⟩
        have hi_eq : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
        have hj_eq : (⟨i.1 + 1, by omega⟩ : Fin n) = j := Fin.ext hsucc
        simpa [hi_eq, hj_eq] using h1
      have hd_succ : d j = d i * Real.sqrt (a i.1 / c i.1) := by
        have hj_val : j.1 = i.1 + 1 := hsucc.symm
        simp only [d, hj_val, jacobiScaleNat]
      simp only [hij_val, hsucc, ↓reduceIte]
      rw [hsym, hd_succ]
      calc
        (d i)⁻¹ * c i.1 * (d i * Real.sqrt (a i.1 / c i.1))
            = ((d i)⁻¹ * d i) * (c i.1 * Real.sqrt (a i.1 / c i.1)) := by ring
        _ = c i.1 * Real.sqrt (a i.1 / c i.1) := by
            rw [inv_mul_cancel₀ (hd_pos i).ne', one_mul]
    · by_cases hpred : i.1 = j.1 + 1
      · have hk : j.1 < n - 1 := by omega
        have hsym : symTridiag n (fun i ↦ b i.1) b' i j = b' ⟨j.1, hk⟩ := by
          have h1 := symTridiag_pred (fun r : Fin n ↦ b r.1) b' ⟨j.1, hk⟩
          have hi_eq : (⟨j.1 + 1, by omega⟩ : Fin n) = i := Fin.ext hpred.symm
          have hj_eq : (⟨j.1, by omega⟩ : Fin n) = j := Fin.ext rfl
          simpa [hi_eq, hj_eq] using h1
        have hd_pred : d i = d j * Real.sqrt (a j.1 / c j.1) := by
          simp only [d, hpred, jacobiScaleNat]
        have hacj : 0 < a j.1 * c j.1 := hac j.1 (by omega)
        have htri : (if (i : ℕ) = ↑j then b ↑i else if (i : ℕ) + 1 = ↑j then c ↑i else
            if (i : ℕ) = (j : ℕ) + 1 then a ↑j else 0) = a j.1 := by
          split_ifs <;> first | rfl | omega
        rw [htri, hsym, hd_pred]
        calc
          (d j * Real.sqrt (a j.1 / c j.1))⁻¹ * a j.1 * d j
              = ((d j)⁻¹ * d j) * (a j.1 / Real.sqrt (a j.1 / c j.1)) := by
                rw [mul_inv]
                ring
          _ = a j.1 / Real.sqrt (a j.1 / c j.1) := by
              rw [inv_mul_cancel₀ (hd_pos j).ne', one_mul]
          _ = c j.1 * Real.sqrt (a j.1 / c j.1) :=
              (mul_sqrt_div_eq_div_sqrt_div hacj).symm
      · have hsym : symTridiag n (fun i ↦ b i.1) b' i j = 0 :=
          symTridiag_eq_zero_of_dist_gt_one _ _ hij hsucc (Ne.symm hpred)
        simp only [hij_val, hsucc, hpred, ↓reduceIte]
        rw [hsym, mul_zero, zero_mul]

/-- Any real tridiagonal matrix with `0 < a k * c k` for all `k + 1 < n` is similarity
diagonalizable over `ℝ`. -/
theorem tridiagonalMatrix_isDiagonalizable_of_pos_mul (n : ℕ) (a b c : ℕ → ℝ)
    (hac : ∀ k : ℕ, k + 1 < n → 0 < a k * c k) :
    IsDiagonalizable (tridiagonalMatrix a b c n) := by
  obtain ⟨P, d, b', _, _, _, _, hconj⟩ := tridiagonalMatrix_symm_similarity n a b c hac
  rw [← isDiagonalizable_conj_iff (tridiagonalMatrix a b c n) P, hconj]
  exact (isHermitian_symTridiag n (fun i ↦ b i.1) b').isDiagonalizable

/-- Any real tridiagonal matrix with `0 < a k * c k` for all `k + 1 < n` has `n` strictly
increasing real eigenvalues splitting its characteristic polynomial into linear factors together
with nonzero eigenvectors. -/
theorem tridiagonalMatrix_exists_distinct_real_eigenvalues (n : ℕ) (a b c : ℕ → ℝ)
    (hac : ∀ k : ℕ, k + 1 < n → 0 < a k * c k) :
    ∃ μ : Fin n → ℝ, StrictMono μ ∧
      (tridiagonalMatrix a b c n).charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i)) ∧
      ∀ i, ∃ v : Fin n → ℝ, v ≠ 0 ∧ tridiagonalMatrix a b c n *ᵥ v = μ i • v := by
  obtain ⟨P, d, b', _, _, _, hb', hconj⟩ := tridiagonalMatrix_symm_similarity n a b c hac
  let S : Matrix (Fin n) (Fin n) ℝ := symTridiag n (fun i ↦ b i.1) b'
  obtain ⟨μ, hμ_mono, hchar_S, heig_S⟩ :=
    IsHermitian.symTridiag_exists_distinct_eigenvalues (fun i : Fin n ↦ b i.1) hb'
  have hchar_T : (tridiagonalMatrix a b c n).charpoly = S.charpoly := by
    dsimp only [S]
    rw [← hconj, Matrix.coe_units_inv P]
    exact (Matrix.charpoly_units_conj' P (tridiagonalMatrix a b c n)).symm
  have hTP : tridiagonalMatrix a b c n * (P : Matrix (Fin n) (Fin n) ℝ) =
      (P : Matrix (Fin n) (Fin n) ℝ) * S := by
    calc
      tridiagonalMatrix a b c n * (P : Matrix (Fin n) (Fin n) ℝ)
          = (P : Matrix (Fin n) (Fin n) ℝ) *
              ((↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * tridiagonalMatrix a b c n *
                (P : Matrix (Fin n) (Fin n) ℝ)) := by
            simp [Matrix.mul_assoc]
      _ = (P : Matrix (Fin n) (Fin n) ℝ) * S := by rw [hconj]
  refine ⟨μ, hμ_mono, hchar_T.trans hchar_S, fun i ↦ ?_⟩
  obtain ⟨w, hw0, hweq⟩ := heig_S i
  refine ⟨(P : Matrix (Fin n) (Fin n) ℝ) *ᵥ w, ?_, ?_⟩
  · intro hv0
    apply hw0
    calc
      w = (↑P⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) := by
          rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      _ = 0 := by rw [hv0, mulVec_zero]
  · calc
      tridiagonalMatrix a b c n *ᵥ ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ w)
          = (tridiagonalMatrix a b c n * (P : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w := mulVec_mulVec ..
      _ = ((P : Matrix (Fin n) (Fin n) ℝ) * S) *ᵥ w := by rw [hTP]
      _ = (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ (S *ᵥ w) := (mulVec_mulVec ..).symm
      _ = (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ (μ i • w) := by rw [hweq]
      _ = μ i • ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) := mulVec_smul ..

end JacobiSimilarity

/-! ### 4. Zero-Diagonal Sign Symmetry and Odd-Order Singularity -/

section ZeroDiagonal

private lemma neg_one_pow_mul_neg_one_pow_succ {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ (k + 1) = -1 := by
  rw [pow_succ, ← mul_assoc, ← sq, ← pow_mul, mul_comm k 2, pow_mul]
  simp

private lemma neg_one_pow_succ_mul_neg_one_pow {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ (k + 1) * (-1 : R) ^ k = -1 := by
  rw [pow_succ', mul_assoc, ← sq, ← pow_mul, mul_comm k 2, pow_mul]
  simp

/-- Conjugating a zero-diagonal tridiagonal matrix `tridiagonalMatrix a 0 c n` over any ring
`R` by the alternating sign matrix `diagonal (fun i ↦ (-1) ^ i.1)` negates it. -/
theorem tridiagonalMatrix_neg_conj_of_zero_diag {R : Type*} [Ring R] (a c : ℕ → R) (n : ℕ) :
    Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ i.1) * tridiagonalMatrix a 0 c n *
        Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ i.1) =
      -tridiagonalMatrix a 0 c n := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, tridiagonalMatrix_apply]
  by_cases hij : i.1 = j.1
  · simp [hij]
  · by_cases hsucc : i.1 + 1 = j.1
    · simp only [hij, hsucc, ↓reduceIte]
      rw [← hsucc]
      have hcomm : Commute (c i.1) ((-1 : R) ^ (i.1 + 1)) :=
        (Commute.neg_one_right (c i.1)).pow_right (i.1 + 1)
      calc
        (-1 : R) ^ i.1 * c i.1 * (-1 : R) ^ (i.1 + 1)
            = (-1 : R) ^ i.1 * (c i.1 * (-1 : R) ^ (i.1 + 1)) := mul_assoc ..
        _ = (-1 : R) ^ i.1 * ((-1 : R) ^ (i.1 + 1) * c i.1) := by rw [hcomm.eq]
        _ = ((-1 : R) ^ i.1 * (-1 : R) ^ (i.1 + 1)) * c i.1 := (mul_assoc ..).symm
        _ = -c i.1 := by rw [neg_one_pow_mul_neg_one_pow_succ, neg_one_mul]
    · by_cases hpred : i.1 = j.1 + 1
      · have htri : (if (i : ℕ) = ↑j then (0 : ℕ → R) ↑i else if (i : ℕ) + 1 = ↑j then c ↑i else
            if (i : ℕ) = (j : ℕ) + 1 then a ↑j else 0) = a j.1 := by
          split_ifs; rfl
        rw [htri, hpred]
        have hcomm : Commute (a j.1) ((-1 : R) ^ j.1) :=
          (Commute.neg_one_right (a j.1)).pow_right j.1
        calc
          (-1 : R) ^ (j.1 + 1) * a j.1 * (-1 : R) ^ j.1
              = (-1 : R) ^ (j.1 + 1) * (a j.1 * (-1 : R) ^ j.1) := mul_assoc ..
          _ = (-1 : R) ^ (j.1 + 1) * ((-1 : R) ^ j.1 * a j.1) := by rw [hcomm.eq]
          _ = ((-1 : R) ^ (j.1 + 1) * (-1 : R) ^ j.1) * a j.1 := (mul_assoc ..).symm
          _ = -a j.1 := by rw [neg_one_pow_succ_mul_neg_one_pow, neg_one_mul]
      · simp [hij, hsucc, hpred]

/-- Over any commutative ring `R`, a zero-diagonal tridiagonal matrix `tridiagonalMatrix a 0 c n`
and its negation have the same characteristic polynomial. -/
theorem tridiagonalMatrix_neg_charpoly_of_zero_diag {R : Type*} [CommRing R]
    (a c : ℕ → R) (n : ℕ) :
    (-tridiagonalMatrix a 0 c n).charpoly = (tridiagonalMatrix a 0 c n).charpoly := by
  let s : Fin n → R := fun i ↦ (-1 : R) ^ i.1
  let S : Matrix (Fin n) (Fin n) R := Matrix.diagonal s
  have hS_sq : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [s, ← mul_pow]
    · simp [hij]
  let U : (Matrix (Fin n) (Fin n) R)ˣ := ⟨S, S, hS_sq, hS_sq⟩
  have hconj : (↑U⁻¹ : Matrix (Fin n) (Fin n) R) * tridiagonalMatrix a 0 c n *
      (U : Matrix (Fin n) (Fin n) R) = -tridiagonalMatrix a 0 c n :=
    tridiagonalMatrix_neg_conj_of_zero_diag a c n
  rw [← hconj, Matrix.coe_units_inv U]
  exact Matrix.charpoly_units_conj' U (tridiagonalMatrix a 0 c n)

/-- Over any commutative ring `R`, every odd-order zero-diagonal tridiagonal matrix
`tridiagonalMatrix a 0 c n` has determinant `0`. -/
theorem det_tridiagonalMatrix_zero_diag_odd {R : Type*} [CommRing R] (a c : ℕ → R)
    {n : ℕ} (hn : Odd n) :
    (tridiagonalMatrix a 0 c n).det = 0 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have hstep := Matrix.det_tridiagonalMatrix_add_two a (0 : ℕ → R) c (2 * m + 1)
    simp only [Pi.zero_apply, zero_mul, zero_sub] at hstep
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, hstep, ih, mul_zero, neg_zero]

end ZeroDiagonal

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- **Symmetric tridiagonal simplicity and reducibility sharpness witness**:
`J = symTridiag 2 ![1, 1] ![2]` has strictly ordered eigenvalues `eigenvalues₀ 1 < eigenvalues₀ 0`,
squarefree characteristic polynomial `(X - C (-1)) * (X - C 3)`, whereas the reducible matrix
`J₀ = symTridiag 2 ![1, 1] ![0] = 1` has characteristic polynomial `(X - C 1) ^ 2` (not
squarefree) and two-dimensional `1`-eigenspace. -/
theorem symTridiag_fin_two_sharpness_witness :
    let J := symTridiag 2 ![1, 1] ![2]
    let J₀ := symTridiag 2 ![1, 1] ![0]
    (isHermitian_symTridiag 2 ![1, 1] ![2]).eigenvalues₀ 1 <
        (isHermitian_symTridiag 2 ![1, 1] ![2]).eigenvalues₀ 0 ∧
      J.charpoly = (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C 3) ∧
      Squarefree J.charpoly ∧ J₀.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 ∧
      ¬ Squarefree J₀.charpoly ∧
      Module.finrank ℝ (Module.End.eigenspace J₀.mulVecLin 1) = 2 := by
  dsimp only
  set J := symTridiag 2 ![1, 1] ![2]
  set J₀ := symTridiag 2 ![1, 1] ![0]
  have hb : ∀ i : Fin 1, (![2] : Fin 1 → ℝ) i ≠ 0 := fun i ↦ by fin_cases i; norm_num
  have hanti : StrictAnti (isHermitian_symTridiag 2 ![1, 1] ![2]).eigenvalues₀ :=
    symTridiag_strictAnti_eigenvalues₀ ![1, 1] hb
  have hchar : J.charpoly =
      (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C 3) := by
    rw [Matrix.charpoly_fin_two]
    have htr : J.trace = 2 := by
      simp [J, Matrix.trace, symTridiag_def]
      norm_num
    have hdet : J.det = -3 := by
      rw [Matrix.det_fin_two]
      simp [J, symTridiag_def]
      norm_num
    rw [htr, hdet]
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hsq : Squarefree J.charpoly :=
    IsHermitian.symTridiag_squarefree_charpoly ![1, 1] hb
  have hJ₀_eq : J₀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J₀, symTridiag_def]
  have hchar₀ : J₀.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [hJ₀_eq, Matrix.charpoly_one]
    simp
  have hnsq₀ : ¬ Squarefree J₀.charpoly := by
    rw [hchar₀, sq]
    intro h
    have hunit : IsUnit (Polynomial.X - Polynomial.C (1 : ℝ)) :=
      h (Polynomial.X - Polynomial.C 1) (dvd_refl _)
    have hdeg0 : (Polynomial.X - Polynomial.C (1 : ℝ)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_X_sub_C] at hdeg0
    exact one_ne_zero hdeg0
  have hdim₀ : Module.finrank ℝ (Module.End.eigenspace J₀.mulVecLin 1) = 2 := by
    rw [hJ₀_eq, Matrix.mulVecLin_one,
      show Module.End.eigenspace (LinearMap.id : Module.End ℝ (Fin 2 → ℝ)) 1 = ⊤ by ext v; simp]
    simp
  exact ⟨hanti (by decide : (0 : Fin (Fintype.card (Fin 2))) < 1), hchar, hsq, hchar₀, hnsq₀,
    hdim₀⟩

/-- **Negative-off-diagonal `2 × 2` Jacobi witness**: for `a = fun _ ↦ -1`, `b = fun _ ↦ 1`,
and `c = fun _ ↦ -4`, the non-symmetric matrix `T₂ = tridiagonalMatrix a b c 2` satisfies
`a 0 * c 0 = 4 > 0`, is similar to `symTridiag 2 ![1, 1] ![-2]` via `diagonal ![1, 1 / 2]`, is
diagonalizable, and has characteristic polynomial `(X - C (-1)) * (X - C 3)` with eigenvalues
`-1 < 3` and explicit eigenvectors `![2, 1]` and `![2, -1]`. -/
theorem jacobi_neg_offDiag_fin_two_witness :
    let a : ℕ → ℝ := fun _ ↦ -1
    let b : ℕ → ℝ := fun _ ↦ 1
    let c : ℕ → ℝ := fun _ ↦ -4
    let T₂ : Matrix (Fin 2) (Fin 2) ℝ := tridiagonalMatrix a b c 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
    ¬ T₂.IsSymm ∧ (∀ k : ℕ, k + 1 < 2 → 0 < a k * c k) ∧ IsDiagonalizable T₂ ∧
      Matrix.diagonal ![1, 2] * T₂ * D = symTridiag 2 ![1, 1] ![-2] ∧
      T₂.charpoly = (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C 3) ∧
      T₂ *ᵥ ![2, 1] = (-1 : ℝ) • ![2, 1] ∧ T₂ *ᵥ ![2, -1] = (3 : ℝ) • ![2, -1] := by
  dsimp only
  let a : ℕ → ℝ := fun _ ↦ -1
  let b : ℕ → ℝ := fun _ ↦ 1
  let c : ℕ → ℝ := fun _ ↦ -4
  let T₂ : Matrix (Fin 2) (Fin 2) ℝ := tridiagonalMatrix a b c 2
  have hnsym : ¬ T₂.IsSymm := by
    intro hsym
    have h01 : T₂ᵀ 0 1 = T₂ 0 1 := congrFun (congrFun hsym 0) 1
    simp [T₂, a, c] at h01
  have hac : ∀ k : ℕ, k + 1 < 2 → 0 < a k * c k := fun k _ ↦ by
    norm_num [a, c]
  have hdiag : IsDiagonalizable T₂ :=
    tridiagonalMatrix_isDiagonalizable_of_pos_mul 2 a b c hac
  have hsim : Matrix.diagonal ![1, (2 : ℝ)] * T₂ * Matrix.diagonal ![1, 1 / 2] =
      symTridiag 2 ![1, 1] ![-2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T₂, a, b, c, Matrix.mul_diagonal, Matrix.diagonal_mul, symTridiag_def]; norm_num
  have hchar : T₂.charpoly =
      (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C 3) := by
    rw [Matrix.charpoly_fin_two]
    have htr : T₂.trace = 2 := by
      simp [T₂, b, Matrix.trace]
    have hdet : T₂.det = -3 := by
      rw [Matrix.det_fin_two]
      simp [T₂, a, b, c]
      norm_num
    rw [htr, hdet]
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hv1 : T₂ *ᵥ ![2, 1] = (-1 : ℝ) • ![2, 1] := by
    ext i
    fin_cases i <;>
      simp [T₂, a, b, c, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hv2 : T₂ *ᵥ ![2, -1] = (3 : ℝ) • ![2, -1] := by
    ext i
    fin_cases i <;>
      simp [T₂, a, b, c, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact ⟨hnsym, hac, hdiag, hsim, hchar, hv1, hv2⟩

/-- **Sharpness witness for `a k * c k > 0`**: setting `a = 0`, `b = 1`, `c = 1` yields the
non-diagonalizable `2 × 2` Jordan block `tridiagonalMatrix a b c 2 = ![![1, 1], ![0, 1]]`. -/
theorem tridiagonalMatrix_zero_subdiag_not_isDiagonalizable_witness :
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun _ ↦ 1
    let c : ℕ → ℝ := fun _ ↦ 1
    let T : Matrix (Fin 2) (Fin 2) ℝ := tridiagonalMatrix a b c 2
    ¬ IsDiagonalizable T ∧ T.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 := by
  dsimp only
  let a : ℕ → ℝ := fun _ ↦ 0
  let b : ℕ → ℝ := fun _ ↦ 1
  let c : ℕ → ℝ := fun _ ↦ 1
  let T : Matrix (Fin 2) (Fin 2) ℝ := tridiagonalMatrix a b c 2
  have hT_nd : ¬ IsDiagonalizable T := by
    intro h
    have hsub := (isDiagonalizable_sub_smul_one_iff T (1 : ℝ)).mpr h
    have hsq : (T - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 = 0 := by
      rw [sq]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;> simp [T, a, b, c]
    have h0 := hsub.eq_zero_of_isNilpotent ⟨2, hsq⟩
    have h01 : (T - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 = 0 := by rw [h0]; rfl
    simp [T, a, b, c] at h01
  have hchar : T.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    have htr : T.trace = 2 := by
      simp [T, b, Matrix.trace]
    have hdet : T.det = 1 := by
      rw [Matrix.det_fin_two]
      simp [T, a, b, c]
    rw [htr, hdet]
    simp only [map_one, map_ofNat]
    ring
  exact ⟨hT_nd, hchar⟩

/-- **Zero-diagonal odd/even determinant witness**: for `a = fun k ↦ (k : ℤ) + 2` and
`c = fun k ↦ (k : ℤ) + 1`, the `3 × 3` zero-diagonal matrix `tridiagonalMatrix a 0 c 3` has
determinant `0` and `(-T).charpoly = T.charpoly`, whereas the `2 × 2` truncation has
determinant `-2 ≠ 0` (confirming that `Odd n` is sharp). -/
theorem tridiagonalMatrix_zero_diag_odd_even_witness :
    let a : ℕ → ℤ := fun k ↦ (k : ℤ) + 2
    let c : ℕ → ℤ := fun k ↦ (k : ℤ) + 1
    let T₃ : Matrix (Fin 3) (Fin 3) ℤ := tridiagonalMatrix a 0 c 3
    let T₂ : Matrix (Fin 2) (Fin 2) ℤ := tridiagonalMatrix a 0 c 2
    T₃.det = 0 ∧ (-T₃).charpoly = T₃.charpoly ∧ T₂.det = -2 ∧ T₂.det ≠ 0 := by
  dsimp only
  let a : ℕ → ℤ := fun k ↦ (k : ℤ) + 2
  let c : ℕ → ℤ := fun k ↦ (k : ℤ) + 1
  let T₂ : Matrix (Fin 2) (Fin 2) ℤ := tridiagonalMatrix a 0 c 2
  have h3 : (tridiagonalMatrix a 0 c 3).det = 0 :=
    det_tridiagonalMatrix_zero_diag_odd a c (by decide : Odd 3)
  have hcp : (-tridiagonalMatrix a 0 c 3).charpoly = (tridiagonalMatrix a 0 c 3).charpoly :=
    tridiagonalMatrix_neg_charpoly_of_zero_diag a c 3
  have h2 : T₂.det = -2 := by
    rw [Matrix.det_fin_two]
    simp [T₂, a, c]
  exact ⟨h3, hcp, h2, by rw [h2]; norm_num⟩

end Witnesses

end Matrix
