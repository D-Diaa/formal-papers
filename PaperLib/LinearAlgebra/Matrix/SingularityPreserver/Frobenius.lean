module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Normalized Complex-Linear Frobenius Determinant-Preserver Theorem

This module proves Frobenius's 1897 determinant-preserver theorem on `Matrix n n ℂ` in its
normalized form (`T 1 = 1` and `(T A).det = A.det`), together with the polynomial-determinant
perturbation and rank-one characterization lemmas reused in the real-linear singularity-preserver
classification.

## Main declarations

- `Matrix.eval_det_add_X_smul`: evaluation of the polynomial determinant
  `(W.map C + X • V.map C).det` at `t : ℂ` equals `(W + t • V).det`.
- `Matrix.exists_coeff_one_det_add_X_smul_ne_zero`: every nonzero complex matrix `V₀` admits a
  matrix `W` for which the linear coefficient of `t ↦ (W + t • V₀).det` is nonzero.
- `Matrix.bijective_of_det_map_eq_mul`: any `ℂ`-linear map on `Matrix n n ℂ` scaling determinants
  by a nonzero scalar is bijective.
- `Matrix.apply_eq_zero_of_det_add_eq`: if `(F U + G V).det = V.det` for all `U, V` and `G` is
  surjective, then `F = 0`.
- `Matrix.rank_le_one_iff_natDegree_det_le_one`: polynomial-determinant degree characterization of
  complex matrices of rank at most `1`.
- `Matrix.exists_eq_mul_mul_or_transpose_of_linearMap_map_one_det_eq`: normalized `ℂ`-linear
  Frobenius theorem (`T 1 = 1` and `∀ A, (T A).det = A.det` implies similarity or transposed
  similarity).
-/

@[expose] public section

namespace Matrix

open Polynomial

section PolynomialDeterminant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Evaluating the polynomial determinant `(W.map C + X • V.map C).det` at `t : ℂ` yields
`(W + t • V).det`. -/
theorem eval_det_add_X_smul (W V : Matrix n n ℂ) (t : ℂ) :
    ((W.map C + (Polynomial.X : ℂ[X]) • V.map C).det).eval t = (W + t • V).det := by
  have hm : (evalRingHom t).mapMatrix (W.map C + (Polynomial.X : ℂ[X]) • V.map C) = W + t • V := by
    ext a b; rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_C,
      eval_mul, eval_X, eval_C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← coe_evalRingHom, RingHom.map_det, hm]

/-- Every nonzero matrix `V₀ : Matrix n n ℂ` admits a matrix `W` such that `t ↦ (W + t • V₀).det`
has nonzero linear coefficient in `t`. -/
theorem exists_coeff_one_det_add_X_smul_ne_zero {V₀ : Matrix n n ℂ} (hV₀ : V₀ ≠ 0) :
    ∃ W : Matrix n n ℂ, ((W.map C + (Polynomial.X : ℂ[X]) • V₀.map C).det).coeff 1 ≠ 0 := by
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀ : n, V₀ i₀ j₀ ≠ 0 := by
    by_contra! h; exact hV₀ (Matrix.ext h)
  let P : Matrix n n ℂ := (Equiv.swap i₀ j₀).permMatrix ℂ
  let B : Matrix n n ℂ := P * V₀
  have hBjj : B j₀ j₀ ≠ 0 := by
    rwa [show B j₀ j₀ = V₀ i₀ j₀ by simp [B, P, Equiv.Perm.permMatrix, Matrix.mul_apply]]
  let W₀ : Matrix n n ℂ := diagonal (Function.update (fun _ : n ↦ (1 : ℂ)) j₀ 0)
  have hcoeff_B : ((W₀.map C + (Polynomial.X : ℂ[X]) • B.map C).det).coeff 1 = B j₀ j₀ := by
    let M : Matrix n n ℂ[X] := W₀.map C + (Polynomial.X : ℂ[X]) • B.map C
    change M.det.coeff 1 = B j₀ j₀
    rw [det_apply', finsetSum_coeff, Finset.sum_eq_single (1 : Equiv.Perm n)]
    · rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
      simp only [Equiv.Perm.coe_one, id_eq]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hMj₀ : M j₀ j₀ = C (B j₀ j₀) * Polynomial.X := by
        dsimp only [M]; rw [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
          show W₀ j₀ j₀ = 0 by simp [W₀], map_zero, zero_add, Matrix.map_apply, smul_eq_mul,
          mul_comm]
      rw [hMj₀, mul_assoc, coeff_C_mul, mul_comm Polynomial.X, coeff_mul_X,
        coeff_zero_eq_eval_zero, ← coe_evalRingHom, map_prod, coe_evalRingHom,
        Finset.prod_eq_one (fun k hk ↦ ?_), mul_one]
      dsimp only [M]; rw [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, show W₀ k k = 1 by simp [W₀, Finset.ne_of_mem_erase hk], map_one, eval_add,
        eval_one, eval_mul, eval_X, zero_mul, add_zero]
    · intro σ _ hσ1
      obtain ⟨k, hkj, hσk⟩ : ∃ k : n, k ≠ j₀ ∧ σ k ≠ k := by
        by_contra! hall; apply hσ1; ext k
        by_cases hkj : k = j₀
        · subst hkj; exact Classical.not_not.mp fun hne ↦ hne (σ.injective (hall (σ k) hne))
        · exact hall k hkj
      have hM0 : ∀ l : n, W₀ (σ l) l = 0 → M (σ l) l = Polynomial.X * C (B (σ l) l) := by
        intro l hw; dsimp only [M]
        rw [Matrix.add_apply, Matrix.map_apply, hw, map_zero, zero_add, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul]
      have hMj₀ : M (σ j₀) j₀ = Polynomial.X * C (B (σ j₀) j₀) :=
        hM0 j₀ (by by_cases h : σ j₀ = j₀ <;> simp [W₀, h])
      have hMk : M (σ k) k = Polynomial.X * C (B (σ k) k) := hM0 k (by simp [W₀, hσk])
      obtain ⟨q, hq⟩ : (Polynomial.X : ℂ[X]) ^ 2 ∣ ∏ l : n, M (σ l) l := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩), hMj₀, hMk]
        exact ⟨C (B (σ j₀) j₀) * C (B (σ k) k) *
          ∏ x ∈ (Finset.univ.erase j₀).erase k, M (σ x) x, by ring⟩
      have hsmul : ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) * ∏ l : n, M (σ l) l =
          (Equiv.Perm.sign σ : ℤ) • (q * Polynomial.X * Polynomial.X) := by
        rw [hq, zsmul_eq_mul]; ring
      rw [hsmul, AddMonoidAlgebra.coeff_smul_apply, coeff_mul_X, coeff_mul_X_zero, smul_zero]
    · simp
  have hPP : P * P = 1 := by
    ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i₀ j₀ a)]
    · simp [P, Equiv.Perm.permMatrix, Matrix.one_apply]
    · intro k _ hka; simp [P, Equiv.Perm.permMatrix, hka.symm]
    · simp
  have hdetP : P.det ≠ 0 := fun h0 ↦
    zero_ne_one (by have := congrArg det hPP; rwa [det_mul, h0, mul_zero, det_one] at this)
  refine ⟨P * W₀, ?_⟩
  have hPW : (P * W₀).map C + (Polynomial.X : ℂ[X]) • V₀.map C =
      P.map C * (W₀.map C + (Polynomial.X : ℂ[X]) • B.map C) := by
    have hPV : P * B = V₀ := by dsimp only [B]; rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    conv_lhs => rw [← hPV]
    rw [Matrix.mul_add, Matrix.map_mul, Matrix.map_mul, Matrix.mul_smul]
  rw [hPW, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, coeff_C_mul]
  exact mul_ne_zero hdetP (by rwa [hcoeff_B])

/-- Any `ℂ`-linear map `L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ` scaling determinants by a nonzero
constant `γ ≠ 0` is bijective. -/
theorem bijective_of_det_map_eq_mul {L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {γ : ℂ}
    (hγ : γ ≠ 0) (hdet : ∀ U : Matrix n n ℂ, (L U).det = γ * U.det) :
    Function.Bijective L := by
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro V₀ hLV₀; by_contra hV₀
    obtain ⟨W, hW⟩ := exists_coeff_one_det_add_X_smul_ne_zero hV₀
    have hpoly : C γ * (W.map C + (Polynomial.X : ℂ[X]) • V₀.map C).det = C (γ * W.det) :=
      Polynomial.funext fun t ↦ by
        rw [eval_mul, eval_C, eval_C, eval_det_add_X_smul, ← hdet (W + t • V₀), map_add, map_smul,
          LinearMap.mem_ker.mp hLV₀, smul_zero, add_zero, hdet W]
    have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpoly
    rw [coeff_C_mul, coeff_C_of_ne_zero one_ne_zero] at hc1
    exact mul_ne_zero hγ hW hc1
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- If `(F U + G V).det = V.det` for all `U, V : Matrix n n ℂ` and `G` is surjective, then
`F U = 0` for all `U`. -/
theorem apply_eq_zero_of_det_add_eq {F G : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hsurj : Function.Surjective G)
    (hdet : ∀ U V : Matrix n n ℂ, (F U + G V).det = V.det) (U : Matrix n n ℂ) : F U = 0 := by
  by_contra hU
  obtain ⟨W, hW⟩ := exists_coeff_one_det_add_X_smul_ne_zero hU
  obtain ⟨V, hV⟩ := hsurj W
  have hpoly : (W.map C + (Polynomial.X : ℂ[X]) • (F U).map C).det = C V.det :=
    Polynomial.funext fun t ↦ by
      rw [eval_det_add_X_smul, eval_C, ← hV, add_comm, ← map_smul, hdet (t • U) V]
  have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpoly
  rw [coeff_C_of_ne_zero one_ne_zero] at hc1
  exact hW hc1

/-- Polynomial determinant characterization of matrices of rank at most `1`: a matrix
`A : Matrix n n ℂ` has `A.rank ≤ 1` if and only if `(B.map C + X • A.map C).det` has degree at
most `1` for every `B : Matrix n n ℂ`. -/
theorem rank_le_one_iff_natDegree_det_le_one (A : Matrix n n ℂ) :
    A.rank ≤ 1 ↔
      ∀ B : Matrix n n ℂ, ((B.map C + (Polynomial.X : ℂ[X]) • A.map C).det).natDegree ≤ 1 := by
  obtain ⟨V, U, e, hV, hU, hNF⟩ := A.exists_rank_normal_form
  have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det _).mp hV
  have hUdet : IsUnit U.det := (isUnit_iff_isUnit_det _).mp hU
  let NF : Matrix n n ℂ := (fromBlocks 1 0 0 0).submatrix e e
  have hNF_diag : NF = diagonal (fun k ↦ match e k with | Sum.inl _ => 1 | Sum.inr _ => 0) := by
    dsimp only [NF]
    rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv]
    congr 1; ext k; rw [Function.comp_apply]; cases e k <;> rfl
  have hA_eq : A = V⁻¹ * NF * U⁻¹ := by
    have h1 : V⁻¹ * (V * A * U) * U⁻¹ = V⁻¹ * NF * U⁻¹ := by rw [hNF]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hVdet, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hUdet, Matrix.mul_one] at h1
    exact h1
  refine ⟨fun hr B ↦ ?_, fun hdeg ↦ ?_⟩
  · let B' : Matrix n n ℂ := V * B * U
    have hB_eq : B = V⁻¹ * B' * U⁻¹ := by
      dsimp only [B']
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hVdet, Matrix.one_mul,
        Matrix.mul_assoc, mul_nonsing_inv _ hUdet, Matrix.mul_one]
    have hfactor : B.map C + (Polynomial.X : ℂ[X]) • A.map C =
        V⁻¹.map C * (B'.map C + (Polynomial.X : ℂ[X]) • NF.map C) * U⁻¹.map C := by
      conv_lhs => rw [hB_eq, hA_eq]
      rw [Matrix.map_mul (L := V⁻¹ * B'), Matrix.map_mul (L := V⁻¹) (M := B'),
        Matrix.map_mul (L := V⁻¹ * NF), Matrix.map_mul (L := V⁻¹) (M := NF),
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hdet_eq : (B.map C + (Polynomial.X : ℂ[X]) • A.map C).det =
        C (V⁻¹.det * U⁻¹.det) * (B'.map C + (Polynomial.X : ℂ[X]) • NF.map C).det := by
      rw [hfactor, det_mul, det_mul, ← RingHom.mapMatrix_apply C V⁻¹,
        ← RingHom.mapMatrix_apply C U⁻¹, ← RingHom.map_det, ← RingHom.map_det, mul_right_comm,
        ← C_mul]
    rw [hdet_eq]
    refine (natDegree_C_mul_le _ _).trans ?_
    let colDeg : n → ℕ := fun j ↦ match e j with | Sum.inl _ => 1 | Sum.inr _ => 0
    have hcol : ∀ i j : n,
        ((B'.map C + (Polynomial.X : ℂ[X]) • NF.map C) i j).natDegree ≤ colDeg j := by
      intro i j
      rw [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        hNF_diag, diagonal_apply]
      dsimp only [colDeg]
      cases h : e j with
      | inl _ =>
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, h, map_one, mul_one]
          exact (natDegree_add_le _ _).trans (by simp)
        · simp [hij]
      | inr _ =>
        by_cases hij : i = j <;> simp [hij, h]
    refine (natDegree_det_le_of_natDegree_le _ colDeg hcol).trans ?_
    have hsum : ∑ j : n, colDeg j = A.rank := by
      rw [← e.symm.sum_comp]; simp [colDeg, Fintype.sum_sum_type]
    omega
  · by_contra! hgt
    let B' : Matrix n n ℂ := diagonal (fun k ↦ match e k with | Sum.inl _ => 0 | Sum.inr _ => 1)
    let B : Matrix n n ℂ := V⁻¹ * B' * U⁻¹
    have hVB : V * B * U = B' := by
      dsimp only [B]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hVdet, Matrix.one_mul,
        Matrix.mul_assoc, nonsing_inv_mul _ hUdet, Matrix.mul_one]
    have hfactor : V.map C * (B.map C + (Polynomial.X : ℂ[X]) • A.map C) * U.map C =
        B'.map C + (Polynomial.X : ℂ[X]) • NF.map C := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, hVB, hNF]
    have hdiag_sum : B'.map C + (Polynomial.X : ℂ[X]) • NF.map C =
        diagonal (fun k ↦ match e k with | Sum.inl _ => Polynomial.X | Sum.inr _ => 1) := by
      ext i j
      rw [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        hNF_diag]
      by_cases hij : i = j
      · subst hij; cases h : e i <;> simp [B', h]
      · simp [B', hij]
    have hdet_eq : C (V.det * U.det) * (B.map C + (Polynomial.X : ℂ[X]) • A.map C).det =
        (Polynomial.X : ℂ[X]) ^ A.rank := by
      have h1 := congrArg det hfactor
      rw [det_mul, det_mul, ← RingHom.mapMatrix_apply C V, ← RingHom.mapMatrix_apply C U,
        ← RingHom.map_det, ← RingHom.map_det, mul_right_comm, ← C_mul, hdiag_sum,
        det_diagonal] at h1
      rw [h1, ← e.symm.prod_comp]
      simp [Fintype.prod_sum_type]
    have hdeg_lhs :
        (C (V.det * U.det) * (B.map C + (Polynomial.X : ℂ[X]) • A.map C).det).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (hdeg B)
    rw [hdet_eq, natDegree_X_pow] at hdeg_lhs
    omega

end PolynomialDeterminant

section NormalizedFrobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma mul_self_eq_trace_smul_of_rank_le_one {A : Matrix n n ℂ} (hr : A.rank ≤ 1) :
    A * A = A.trace • A := by
  classical
  obtain ⟨L, R, rfl⟩ := (A.rank_le_iff_exists_eq_mul 1).mp hr
  have hRL : R * L = of fun _ _ ↦ (L * R).trace := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.trace_mul_comm L R]; simp [trace, Matrix.mul_apply]
  calc (L * R) * (L * R) = L * (R * L) * R := by simp [Matrix.mul_assoc]
    _ = (L * R).trace • (L * R) := by
      ext a b; simp [hRL, Matrix.mul_apply, mul_assoc, mul_left_comm]

omit [DecidableEq n] in
private lemma isIdempotentElem_iff_trace_eq_one_of_rank_eq_one {A : Matrix n n ℂ}
    (hr : A.rank = 1) : A * A = A ↔ A.trace = 1 := by
  have hsq : A * A = A.trace • A := mul_self_eq_trace_smul_of_rank_le_one hr.le
  have hne : A ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, rank_zero] at hr)
  rw [hsq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_smul]⟩
  obtain ⟨i, j, hij⟩ : ∃ i j : n, A i j ≠ 0 := by
    by_contra! hall; exact hne (Matrix.ext hall)
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h1
  exact mul_right_cancel₀ hij (by simpa using h1)

omit [Fintype n] in
private lemma vecMulVec_single_single (i j : n) :
    vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) = single i j 1 := by
  ext a b; rw [vecMulVec_apply, single_apply]
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb, eq_comm]

omit [DecidableEq n] in
private lemma rank_eq_one_and_trace_eq_one_of_vecMulVec {u v : n → ℂ} (hvu : v ⬝ᵥ u = 1) :
    (vecMulVec u v).rank = 1 ∧ (vecMulVec u v).trace = 1 := by
  have htr : (vecMulVec u v).trace = 1 := by
    rw [trace, diag_vecMulVec]
    exact (dotProduct_comm u v).trans hvu
  have hle : (vecMulVec u v).rank ≤ 1 := by
    rw [rank_le_iff_exists_eq_mul]
    refine ⟨of fun i _ ↦ u i, of fun _ j ↦ v j, ?_⟩
    ext i j; simp [vecMulVec_apply, Matrix.mul_apply]
  have hne : vecMulVec u v ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, trace_zero] at htr)
  have hpos : 0 < (vecMulVec u v).rank := by
    by_contra! hr0
    obtain ⟨L, R, hLR⟩ := ((vecMulVec u v).rank_le_iff_exists_eq_mul 0).mp hr0
    exact hne (by rw [hLR]; ext i j; simp [Matrix.mul_apply])
  exact ⟨by omega, htr⟩

/-- Given the Jordan-type matrix-unit relations and an oriented base edge `(i₀, j₁)`, recover a
diagonal similarity `A ↦ D * A * D⁻¹`. -/
private lemma exists_diagonal_conj_of_matrix_unit_relations {i₀ j₁ : n} (hij₁ : i₀ ≠ j₁)
    (S₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hS₀_diag : ∀ i : n, S₀ (single i i 1) = single i i 1)
    (hS₀_decomp : ∀ {i j : n}, i ≠ j →
      S₀ (single i j 1) =
          S₀ (single i j 1) i j • single i j 1 + S₀ (single i j 1) j i • single j i 1 ∧
        S₀ (single i j 1) i j * S₀ (single i j 1) j i = 0)
    (hS₀_pair : ∀ {i j : n}, i ≠ j →
      S₀ (single i j 1) i j ≠ 0 ∧ S₀ (single i j 1) j i = 0 ∧
        S₀ (single j i 1) j i = (S₀ (single i j 1) i j)⁻¹ ∧ S₀ (single j i 1) i j = 0 ∨
      S₀ (single i j 1) i j = 0 ∧ S₀ (single i j 1) j i ≠ 0 ∧
        S₀ (single j i 1) j i = 0 ∧ S₀ (single j i 1) i j = (S₀ (single i j 1) j i)⁻¹)
    (hS₀_triple : ∀ {i j k : n}, i ≠ j → i ≠ k → j ≠ k →
      S₀ (single j i 1) * S₀ (single i k 1) + S₀ (single i k 1) * S₀ (single j i 1) =
        S₀ (single j k 1))
    (hα₀_ne : S₀ (single i₀ j₁ 1) i₀ j₁ ≠ 0) :
    ∃ D : Matrix n n ℂ, IsUnit D ∧ ∀ A : Matrix n n ℂ, S₀ A = D * A * D⁻¹ := by
  let E (i j : n) : Matrix n n ℂ := single i j 1
  let a (i j : n) : ℂ := S₀ (E i j) i j
  let b (i j : n) : ℂ := S₀ (E i j) j i
  have hi₀_row : ∀ {k : n}, i₀ ≠ k →
      a i₀ k ≠ 0 ∧ b i₀ k = 0 ∧ a k i₀ = (a i₀ k)⁻¹ ∧ b k i₀ = 0 := by
    intro k hik
    by_cases hkj₁ : k = j₁
    · subst hkj₁
      exact (hS₀_pair hij₁).resolve_right fun ⟨h0, _, _, _⟩ ↦ hα₀_ne h0
    · have hjk : j₁ ≠ k := Ne.symm hkj₁
      have htr := hS₀_triple hij₁.symm hjk hik
      have hb_i₀j₁ : b i₀ j₁ = 0 :=
        ((hS₀_pair hij₁).resolve_right fun ⟨ha0, _, _, _⟩ ↦ hα₀_ne ha0).2.1
      have h1 : S₀ (E i₀ j₁) = a i₀ j₁ • E i₀ j₁ := by
        simpa [a, b, E, hb_i₀j₁] using (hS₀_decomp hij₁).1
      rw [h1, (hS₀_decomp hjk).1, (hS₀_decomp hik).1] at htr
      have hki₀ := congrFun (congrFun htr k) i₀
      have hlhs : ((a i₀ j₁ • E i₀ j₁) * (a j₁ k • E j₁ k + b j₁ k • E k j₁) +
          (a j₁ k • E j₁ k + b j₁ k • E k j₁) * (a i₀ j₁ • E i₀ j₁)) k i₀ = 0 := by
        simp [E, Matrix.mul_add, Matrix.add_mul, single_mul_single_of_ne _ _ _ _ hjk, hik, hij₁]
      have hrhs : (a i₀ k • E i₀ k + b i₀ k • E k i₀) k i₀ = b i₀ k := by
        simp [a, b, E, hik]
      rw [hlhs, hrhs] at hki₀
      exact (hS₀_pair hik).resolve_right fun ⟨_, hb_ne, _, _⟩ ↦ hb_ne hki₀.symm
  have hall_offdiag : ∀ {j k : n}, j ≠ k → S₀ (E j k) = a j k • E j k := by
    intro j k hjk
    by_cases hji₀ : j = i₀
    · subst hji₀; simpa [a, b, E, (hi₀_row hjk).2.1] using (hS₀_decomp hjk).1
    · by_cases hki₀ : k = i₀
      · subst hki₀; simpa [a, b, E, (hi₀_row (Ne.symm hji₀)).2.2.2] using (hS₀_decomp hjk).1
      · have hij := Ne.symm hji₀
        have hik := Ne.symm hki₀
        have htr := hS₀_triple hij hik hjk
        have hji₀_eq : S₀ (E j i₀) = a j i₀ • E j i₀ := by
          simpa [a, b, E, (hi₀_row hij).2.2.2] using (hS₀_decomp hij.symm).1
        have hi₀k_eq : S₀ (E i₀ k) = a i₀ k • E i₀ k := by
          simpa [a, b, E, (hi₀_row hik).2.1] using (hS₀_decomp hik).1
        rw [hji₀_eq, hi₀k_eq] at htr
        have hprod : (a j i₀ • E j i₀) * (a i₀ k • E i₀ k) +
            (a i₀ k • E i₀ k) * (a j i₀ • E j i₀) = (a j i₀ * a i₀ k) • E j k := by
          simp [E, single_mul_single_of_ne _ _ _ _ hjk.symm]
        rw [hprod] at htr
        have hajk : a j k = a j i₀ * a i₀ k := by
          simpa [a, E] using (congrFun (congrFun htr j) k).symm
        rw [← htr, hajk]
  let d (k : n) : ℂ := if k = i₀ then 1 else (a i₀ k)⁻¹
  have hd_ne : ∀ k : n, d k ≠ 0 := fun k ↦ by
    by_cases hk : k = i₀
    · simp [d, hk]
    · simp [d, hk, (hi₀_row (Ne.symm hk)).1]
  have hd_cocycle : ∀ {j k : n}, j ≠ k → a j k = d j * (d k)⁻¹ := by
    intro j k hjk
    by_cases hji₀ : j = i₀
    · subst hji₀; simp [d, hjk.symm]
    · by_cases hki₀ : k = i₀
      · subst hki₀; simp [d, hji₀, (hi₀_row (Ne.symm hji₀)).2.2.1]
      · have hij := Ne.symm hji₀
        have hik := Ne.symm hki₀
        have htr := hS₀_triple hij hik hjk
        rw [hall_offdiag hij.symm, hall_offdiag hik, hall_offdiag hjk] at htr
        have h := congrFun (congrFun htr j) k
        simp only [E, Matrix.add_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          single_mul_single_same, mul_one, single_mul_single_of_ne _ _ _ _ hjk.symm,
          smul_zero, Matrix.smul_apply, single_apply_same, smul_eq_mul, Matrix.zero_apply,
          add_zero] at h
        rw [← h, (hi₀_row hij).2.2.1]
        simp [d, hji₀, hki₀, mul_comm]
  let D : Matrix n n ℂ := diagonal d
  let D_inv : Matrix n n ℂ := diagonal fun k ↦ (d k)⁻¹
  have hDD_inv : D * D_inv = 1 := by
    dsimp only [D, D_inv]
    rw [diagonal_mul_diagonal, show (fun k ↦ d k * (d k)⁻¹) = fun _ ↦ 1 from
      funext fun k ↦ mul_inv_cancel₀ (hd_ne k), diagonal_one]
  have hD_unit : IsUnit D := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hDD_inv)
  refine ⟨D, hD_unit, fun A ↦ ?_⟩
  rw [inv_eq_right_inv hDD_inv]
  have hA_sum : A = ∑ j : n, ∑ k : n, A j k • E j k := by
    ext x y
    simp only [E, Matrix.sum_apply, Matrix.smul_apply, single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp
    · intro k _ hky; simp [hky]
    · simp
    · intro j _ hjx; exact Finset.sum_eq_zero fun k _ ↦ by simp [hjx]
    · simp
  have hSE_all : ∀ j k : n, S₀ (E j k) = D * E j k * D_inv := by
    intro j k
    have hDE : D * E j k * D_inv = (d j * (d k)⁻¹) • E j k := by
      ext x y
      simp only [D, D_inv, E, diagonal_mul, mul_diagonal, Matrix.smul_apply, single_apply,
        smul_eq_mul]
      by_cases hx : j = x <;> by_cases hy : k = y <;> simp [hx, hy, mul_comm]
    rw [hDE]
    by_cases hjk : j = k
    · subst hjk; rw [hS₀_diag, mul_inv_cancel₀ (hd_ne j), one_smul]
    · rw [hall_offdiag hjk, hd_cocycle hjk]
  conv_lhs => rw [hA_sum]
  simp only [map_sum, map_smul, hSE_all]
  conv_rhs => rw [hA_sum]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Normalized matrix-unit classification: if `S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ` sends every
rank-`1` trace-`1` matrix to an idempotent and fixes all diagonal matrix units `single i i 1`,
then `S` is conjugation or transposed conjugation by an invertible diagonal matrix `D`. -/
private lemma exists_diagonal_conj_or_transpose_of_fixes_diag
    (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hS_idem : ∀ P : Matrix n n ℂ, P.rank = 1 → P.trace = 1 → S P * S P = S P)
    (hS_diag : ∀ i : n, S (single i i 1) = single i i 1) :
    ∃ D : Matrix n n ℂ, IsUnit D ∧
      ((∀ A : Matrix n n ℂ, S A = D * A * D⁻¹) ∨
       (∀ A : Matrix n n ℂ, S A = D * A.transpose * D⁻¹)) := by
  by_cases hn0 : IsEmpty n
  · exact ⟨1, isUnit_one, Or.inl fun A ↦ by ext i; exact hn0.elim i⟩
  have hne_n : Nonempty n := not_isEmpty_iff.mp hn0
  obtain ⟨i₀⟩ := hne_n
  by_cases hn1 : Subsingleton n
  · refine ⟨1, isUnit_one, Or.inl fun A ↦ ?_⟩
    have hA : A = A i₀ i₀ • single i₀ i₀ 1 := by
      ext a b; rw [Subsingleton.elim a i₀, Subsingleton.elim b i₀]; simp
    rw [hA, map_smul, hS_diag]
    ext a b; rw [Subsingleton.elim a i₀, Subsingleton.elim b i₀]; simp
  have : Nontrivial n := not_subsingleton_iff_nontrivial.mp hn1
  let e (i : n) : n → ℂ := Pi.single i 1
  let E (i j : n) : Matrix n n ℂ := single i j 1
  have heE : ∀ i j : n, vecMulVec (e i) (e j) = E i j := vecMulVec_single_single
  have hSE_diag : ∀ i : n, S (E i i) = E i i := hS_diag
  have hS_vec : ∀ u v : n → ℂ, v ⬝ᵥ u = 1 → S (vecMulVec u v) * S (vecMulVec u v) =
      S (vecMulVec u v) := fun u v hvu ↦
    let ⟨hr, htr⟩ := rank_eq_one_and_trace_eq_one_of_vecMulVec hvu
    hS_idem _ hr htr
  have hSE_sq_and_left : ∀ {i j : n}, i ≠ j →
      S (E i j) * S (E i j) = 0 ∧ E i i * S (E i j) + S (E i j) * E i i = S (E i j) := by
    intro i j hij
    have hv1 : (e i + e j) ⬝ᵥ e i = 1 := by simp [e, hij.symm]
    have hm1 : vecMulVec (e i) (e i + e j) = E i i + E i j := by rw [vecMulVec_add, heE, heE]
    have hv2 : (e i - e j) ⬝ᵥ e i = 1 := by simp [e, hij.symm]
    have hm2 : vecMulVec (e i) (e i - e j) = E i i - E i j := by rw [vecMulVec_sub, heE, heE]
    have eq1 := hS_vec _ _ hv1; rw [hm1, map_add, hSE_diag] at eq1
    have eq2 := hS_vec _ _ hv2; rw [hm2, map_sub, hSE_diag] at eq2
    have hEii_sq : E i i * E i i = E i i := by simp [E]
    have exp1 : E i i + (E i i * S (E i j) + S (E i j) * E i i) + S (E i j) * S (E i j) =
        E i i + S (E i j) := by
      have h : (E i i + S (E i j)) * (E i i + S (E i j)) =
          E i i + (E i i * S (E i j) + S (E i j) * E i i) + S (E i j) * S (E i j) := by
        simp only [Matrix.mul_add, Matrix.add_mul, hEii_sq]; abel
      rwa [← h]
    have exp2 : E i i - (E i i * S (E i j) + S (E i j) * E i i) + S (E i j) * S (E i j) =
        E i i - S (E i j) := by
      have h : (E i i - S (E i j)) * (E i i - S (E i j)) =
          E i i - (E i i * S (E i j) + S (E i j) * E i i) + S (E i j) * S (E i j) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, hEii_sq]; abel
      rwa [← h]
    have hsq0 : S (E i j) * S (E i j) = 0 := by
      ext a b
      have e1 := congrFun (congrFun exp1 a) b
      have e2 := congrFun (congrFun exp2 a) b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at e1 e2 ⊢
      linear_combination (e1 + e2) / 2
    rw [hsq0, add_zero] at exp1
    exact ⟨hsq0, add_left_cancel exp1⟩
  have hSE_right : ∀ {i j : n}, i ≠ j →
      E j j * S (E i j) + S (E i j) * E j j = S (E i j) := by
    intro i j hij
    have hv1 : e j ⬝ᵥ (e j + e i) = 1 := by simp [e, hij.symm]
    have hm1 : vecMulVec (e j + e i) (e j) = E j j + E i j := by rw [add_vecMulVec, heE, heE]
    have eq1 := hS_vec _ _ hv1; rw [hm1, map_add, hSE_diag] at eq1
    have hEjj_sq : E j j * E j j = E j j := by simp [E]
    have h : (E j j + S (E i j)) * (E j j + S (E i j)) =
        E j j + (E j j * S (E i j) + S (E i j) * E j j) + S (E i j) * S (E i j) := by
      simp only [Matrix.mul_add, Matrix.add_mul, hEjj_sq]; abel
    rw [h, (hSE_sq_and_left hij).1, add_zero] at eq1
    exact add_left_cancel eq1
  let α (i j : n) : ℂ := S (E i j) i j
  let β (i j : n) : ℂ := S (E i j) j i
  have hSE_decomp : ∀ {i j : n}, i ≠ j →
      S (E i j) = α i j • E i j + β i j • E j i ∧ α i j * β i j = 0 := by
    intro i j hij
    have hL := (hSE_sq_and_left hij).2
    have hR := hSE_right hij
    have hsq := (hSE_sq_and_left hij).1
    have hentry_k : ∀ k : n, E k k * S (E i j) + S (E i j) * E k k = S (E i j) →
        ∀ a b : n, ((if a = k then (1 : ℂ) else 0) + (if b = k then 1 else 0)) * S (E i j) a b =
          S (E i j) a b := by
      intro k hk a b
      have h := congrFun (congrFun hk a) b
      simp only [E, Matrix.add_apply, Matrix.mul_apply, single_apply] at h
      rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at h
      · have h1 : (if k = a ∧ k = k then (1 : ℂ) else 0) = if a = k then 1 else 0 := by
          simp [eq_comm]
        have h2 : (if k = k ∧ k = b then (1 : ℂ) else 0) = if b = k then 1 else 0 := by
          simp [eq_comm]
        rw [h1, h2] at h
        by_cases hak : a = k <;> by_cases hbk : b = k
        · subst hak hbk; linear_combination h
        · subst hak; simp only [↓reduceIte, hbk] at h ⊢; linear_combination h
        · subst hbk; simp only [↓reduceIte, hak] at h ⊢; linear_combination h
        · simp only [↓reduceIte, hak, hbk] at h ⊢; linear_combination h
      · intro l _ hlk; simp [Ne.symm hlk]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · simp
    have hdecomp : S (E i j) = α i j • E i j + β i j • E j i := by
      ext a b
      have hi := hentry_k i hL a b
      have hj := hentry_k j hR a b
      by_cases hab_ij : a = i ∧ b = j
      · rcases hab_ij with ⟨rfl, rfl⟩; simp [α, E, hij]
      · by_cases hab_ji : a = j ∧ b = i
        · rcases hab_ji with ⟨rfl, rfl⟩; simp [β, E, hij]
        · have h0 : S (E i j) a b = 0 := by
            by_cases hai : a = i
            · subst hai
              by_cases hbi : b = a
              · subst hbi; simp only [↓reduceIte] at hi; linear_combination hi
              · have hbj : b ≠ j := fun h ↦ hab_ij ⟨rfl, h⟩
                simp only [hij, hbj, ↓reduceIte, add_zero, zero_mul] at hj
                exact hj.symm
            · by_cases hbi : b = i
              · subst hbi
                have haj : a ≠ j := fun h ↦ hab_ji ⟨h, rfl⟩
                simp only [haj, hij, ↓reduceIte, add_zero, zero_mul] at hj
                exact hj.symm
              · simp only [hai, hbi, ↓reduceIte, add_zero, zero_mul] at hi
                exact hi.symm
          have h1 : ¬(i = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ hab_ij ⟨h1.symm, h2.symm⟩
          have h2 : ¬(j = a ∧ i = b) := fun ⟨h1, h2⟩ ↦ hab_ji ⟨h1.symm, h2.symm⟩
          rw [h0]; simp [E, h1, h2]
    refine ⟨hdecomp, ?_⟩
    have hsq' : (α i j • E i j + β i j • E j i) * (α i j • E i j + β i j • E j i) = 0 := by
      rwa [← hdecomp]
    have hexpand : (α i j • E i j + β i j • E j i) * (α i j • E i j + β i j • E j i) =
        (α i j * β i j) • (E i i + E j j) := by
      simp only [E, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        single_mul_single_same, mul_one, single_mul_single_of_ne _ _ _ _ hij,
        single_mul_single_of_ne _ _ _ _ hij.symm, smul_zero, add_zero, zero_add, smul_add]
      rw [mul_comm (β i j) (α i j), add_comm ((α i j * β i j) • single j j 1)]
    rw [hexpand] at hsq'
    have hii := congrFun (congrFun hsq' i) i
    simpa [E, hij.symm] using hii
  have hSE_pair : ∀ {i j : n}, i ≠ j →
      S (E i j) * S (E j i) + S (E j i) * S (E i j) = E i i + E j j := by
    intro i j hij
    have hv1 : ((2⁻¹ : ℂ) • (e i + e j)) ⬝ᵥ (e i + e j) = 1 := by
      simp [e, dotProduct_add, hij, hij.symm]; norm_num
    have hm1 : vecMulVec (e i + e j) ((2⁻¹ : ℂ) • (e i + e j)) =
        (2⁻¹ : ℂ) • ((E i i + E j j) + (E i j + E j i)) := by
      rw [vecMulVec_smul, add_vecMulVec, vecMulVec_add, vecMulVec_add, heE, heE, heE, heE]
      congr 1; abel
    have hv2 : ((2⁻¹ : ℂ) • (e i - e j)) ⬝ᵥ (e i - e j) = 1 := by
      simp [e, dotProduct_sub, hij, hij.symm]; norm_num
    have hm2 : vecMulVec (e i - e j) ((2⁻¹ : ℂ) • (e i - e j)) =
        (2⁻¹ : ℂ) • ((E i i + E j j) - (E i j + E j i)) := by
      rw [vecMulVec_smul, sub_vecMulVec, vecMulVec_sub, vecMulVec_sub, heE, heE, heE, heE]
      congr 1; abel
    let A₀ : Matrix n n ℂ := E i i + E j j
    let B₀ : Matrix n n ℂ := S (E i j) + S (E j i)
    have hA₀_sq : A₀ * A₀ = A₀ := by
      dsimp only [A₀]
      simp [E, Matrix.mul_add, Matrix.add_mul, single_mul_single_of_ne _ _ _ _ hij,
        single_mul_single_of_ne _ _ _ _ hij.symm]
    have eq1 := hS_vec _ _ hv1
    rw [hm1, map_smul, map_add, map_add, map_add, hSE_diag, hSE_diag] at eq1
    have eq2 := hS_vec _ _ hv2
    rw [hm2, map_smul, map_sub, map_add, map_add, hSE_diag, hSE_diag] at eq2
    change (2⁻¹ : ℂ) • (A₀ + B₀) * ((2⁻¹ : ℂ) • (A₀ + B₀)) = (2⁻¹ : ℂ) • (A₀ + B₀) at eq1
    change (2⁻¹ : ℂ) • (A₀ - B₀) * ((2⁻¹ : ℂ) • (A₀ - B₀)) = (2⁻¹ : ℂ) • (A₀ - B₀) at eq2
    have hB₀_sq : B₀ * B₀ = A₀ := by
      ext a b
      have e1 := congrFun (congrFun eq1 a) b
      have e2 := congrFun (congrFun eq2 a) b
      have h1 : ((A₀ + B₀) * (A₀ + B₀)) a b =
          (A₀ * A₀) a b + ((A₀ * B₀) a b + (B₀ * A₀) a b) + (B₀ * B₀) a b := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; ring
      have h2 : ((A₀ - B₀) * (A₀ - B₀)) a b =
          (A₀ * A₀) a b - ((A₀ * B₀) a b + (B₀ * A₀) a b) + (B₀ * B₀) a b := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]; ring
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, h1, hA₀_sq, Matrix.add_apply] at e1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, h2, hA₀_sq, Matrix.sub_apply] at e2
      linear_combination 2 * e1 + 2 * e2
    have hB₀_exp : B₀ * B₀ = S (E i j) * S (E j i) + S (E j i) * S (E i j) := by
      dsimp only [B₀]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, (hSE_sq_and_left hij).1,
        (hSE_sq_and_left hij.symm).1, zero_add, add_zero, add_comm]
    rwa [hB₀_exp] at hB₀_sq
  have hSE_triple : ∀ {i j k : n}, i ≠ j → i ≠ k → j ≠ k →
      S (E j i) * S (E i k) + S (E i k) * S (E j i) = S (E j k) := by
    intro i j k hij hik hjk
    have hv : ∀ s t : ℂ, (e i + t • e k) ⬝ᵥ (e i + s • e j) = 1 := fun s t ↦ by
      simp [e, dotProduct_add, hij, hik.symm, hjk]
    have hm : ∀ s t : ℂ, vecMulVec (e i + s • e j) (e i + t • e k) =
        E i i + t • E i k + s • E j i + (s * t) • E j k := fun s t ↦ by
      rw [add_vecMulVec, vecMulVec_add, vecMulVec_add, vecMulVec_smul, vecMulVec_smul,
        smul_vecMulVec, smul_vecMulVec, smul_smul, mul_comm t s, heE, heE, heE, heE, ← add_assoc]
    have hEii_orth : E i i * S (E j k) + S (E j k) * E i i = 0 := by
      rw [(hSE_decomp hjk).1]
      simp [E, Matrix.mul_add, Matrix.add_mul, single_mul_single_of_ne _ _ _ _ hij,
        single_mul_single_of_ne _ _ _ _ hik, single_mul_single_of_ne _ _ _ _ hik.symm,
        single_mul_single_of_ne _ _ _ _ hij.symm]
    let Q (s t : ℂ) : Matrix n n ℂ := E i i + t • S (E i k) + s • S (E j i) + (s * t) • S (E j k)
    have hQ : ∀ s t : ℂ, Q s t * Q s t = Q s t := fun s t ↦ by
      have eq := hS_vec _ _ (hv s t)
      rwa [hm s t, map_add, map_add, map_add, map_smul, map_smul, map_smul, hSE_diag] at eq
    ext a b
    have e11 := congrFun (congrFun (hQ 1 1) a) b
    have e1m := congrFun (congrFun (hQ 1 (-1)) a) b
    have em1 := congrFun (congrFun (hQ (-1) 1) a) b
    have emm := congrFun (congrFun (hQ (-1) (-1)) a) b
    have hcomb_lhs :
        (Q 1 1 * Q 1 1) a b - (Q 1 (-1) * Q 1 (-1)) a b -
          (Q (-1) 1 * Q (-1) 1) a b + (Q (-1) (-1) * Q (-1) (-1)) a b =
        4 * ((E i i * S (E j k) + S (E j k) * E i i) a b +
          (S (E j i) * S (E i k) + S (E i k) * S (E j i)) a b) := by
      have hexp : ∀ s t : ℂ, Q s t * Q s t =
          E i i * E i i +
          t • (E i i * S (E i k) + S (E i k) * E i i) +
          s • (E i i * S (E j i) + S (E j i) * E i i) +
          (t * t) • (S (E i k) * S (E i k)) +
          (s * s) • (S (E j i) * S (E j i)) +
          (s * t) • ((E i i * S (E j k) + S (E j k) * E i i) +
            (S (E j i) * S (E i k) + S (E i k) * S (E j i))) +
          (s * t * t) • (S (E i k) * S (E j k) + S (E j k) * S (E i k)) +
          (s * s * t) • (S (E j i) * S (E j k) + S (E j k) * S (E j i)) +
          (s * s * t * t) • (S (E j k) * S (E j k)) := by
        intro s t; dsimp only [Q]; ext x y
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hexp 1 1, hexp 1 (-1), hexp (-1) 1, hexp (-1) (-1)]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hcomb_rhs :
        Q 1 1 a b - Q 1 (-1) a b - Q (-1) 1 a b + Q (-1) (-1) a b = 4 * S (E j k) a b := by
      dsimp only [Q]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h0 := congrFun (congrFun hEii_orth a) b
    rw [Matrix.zero_apply] at h0
    linear_combination (e11 - e1m - em1 + emm - hcomb_lhs + hcomb_rhs) / 4 - h0
  obtain ⟨j₁, hj₁⟩ := exists_ne i₀
  have hij₁ : i₀ ≠ j₁ := hj₁.symm
  have hpair_eq : ∀ {i j : n}, i ≠ j →
      (α i j ≠ 0 ∧ β i j = 0 ∧ α j i = (α i j)⁻¹ ∧ β j i = 0 ∨
       α i j = 0 ∧ β i j ≠ 0 ∧ α j i = 0 ∧ β j i = (β i j)⁻¹) := by
    intro i j hij
    obtain ⟨hd_ij, hprod_ij⟩ := hSE_decomp hij
    obtain ⟨hd_ji, hprod_ji⟩ := hSE_decomp hij.symm
    have hp := hSE_pair hij
    rw [hd_ij, hd_ji] at hp
    have hexpand : (α i j • E i j + β i j • E j i) * (α j i • E j i + β j i • E i j) +
        (α j i • E j i + β j i • E i j) * (α i j • E i j + β i j • E j i) =
        (α i j * α j i + β i j * β j i) • (E i i + E j j) := by
      ext a b
      simp only [E, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        single_mul_single_same, mul_one, single_mul_single_of_ne _ _ _ _ hij,
        single_mul_single_of_ne _ _ _ _ hij.symm, smul_zero, add_zero, zero_add,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexpand] at hp
    have hsum_eq : α i j * α j i + β i j * β j i = 1 := by
      have hp_ii := congrFun (congrFun hp i) i
      simpa [E, hij.symm] using hp_ii
    rcases mul_eq_zero.mp hprod_ij with hα0 | hβ0
    · right
      have hβ_mul : β i j * β j i = 1 := by rw [hα0, zero_mul, zero_add] at hsum_eq; exact hsum_eq
      have hβ_ne : β i j ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, zero_mul] at hβ_mul)
      have hβji_ne : β j i ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, mul_zero] at hβ_mul)
      exact ⟨hα0, hβ_ne, (mul_eq_zero.mp hprod_ji).resolve_right hβji_ne,
        eq_inv_of_mul_eq_one_right hβ_mul⟩
    · left
      have hα_mul : α i j * α j i = 1 := by rw [hβ0, zero_mul, add_zero] at hsum_eq; exact hsum_eq
      have hα_ne : α i j ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, zero_mul] at hα_mul)
      have hαji_ne : α j i ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, mul_zero] at hα_mul)
      exact ⟨hα_ne, hβ0, eq_inv_of_mul_eq_one_right hα_mul,
        (mul_eq_zero.mp hprod_ji).resolve_left hαji_ne⟩
  rcases hpair_eq hij₁ with ⟨hα_ne, _, _, _⟩ | ⟨_, hβ_ne, _, _⟩
  · obtain ⟨D, hD, hSD⟩ := exists_diagonal_conj_of_matrix_unit_relations hij₁ S hSE_diag
      (fun hij ↦ hSE_decomp hij) (fun hij ↦ hpair_eq hij)
      (fun hij hik hjk ↦ hSE_triple hij hik hjk) hα_ne
    exact ⟨D, hD, Or.inl hSD⟩
  · let Str : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
      S.comp (transposeLinearEquiv n n ℂ ℂ).toLinearMap
    have hStr_apply : ∀ A : Matrix n n ℂ, Str A = S A.transpose := fun _ ↦ rfl
    have hStr_diag : ∀ i : n, Str (E i i) = E i i := fun i ↦ by
      simp [hStr_apply, E, transpose_single, hSE_diag]
    have hStr_decomp : ∀ {i j : n}, i ≠ j →
        Str (E i j) = Str (E i j) i j • E i j + Str (E i j) j i • E j i ∧
        Str (E i j) i j * Str (E i j) j i = 0 := by
      intro i j hij
      have hE : (E i j).transpose = E j i := by simp [E, transpose_single]
      obtain ⟨hd, hp⟩ := hSE_decomp hij.symm
      rw [hStr_apply, hE]
      exact ⟨by simpa [α, β, add_comm] using hd, by simpa [α, β, mul_comm] using hp⟩
    have hStr_pair : ∀ {i j : n}, i ≠ j →
        Str (E i j) i j ≠ 0 ∧ Str (E i j) j i = 0 ∧
          Str (E j i) j i = (Str (E i j) i j)⁻¹ ∧ Str (E j i) i j = 0 ∨
        Str (E i j) i j = 0 ∧ Str (E i j) j i ≠ 0 ∧
          Str (E j i) j i = 0 ∧ Str (E j i) i j = (Str (E i j) j i)⁻¹ := by
      intro i j hij
      have hE1 : (E i j).transpose = E j i := by simp [E, transpose_single]
      have hE2 : (E j i).transpose = E i j := by simp [E, transpose_single]
      simp only [hStr_apply, hE1, hE2]
      rcases hpair_eq hij.symm with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h2, h1, h4, h3⟩
      · exact Or.inl ⟨h2, h1, h4, h3⟩
    have hStr_triple : ∀ {i j k : n}, i ≠ j → i ≠ k → j ≠ k →
        Str (E j i) * Str (E i k) + Str (E i k) * Str (E j i) = Str (E j k) := by
      intro i j k hij hik hjk
      have h1 : (E j i).transpose = E i j := by simp [E, transpose_single]
      have h2 : (E i k).transpose = E k i := by simp [E, transpose_single]
      have h3 : (E j k).transpose = E k j := by simp [E, transpose_single]
      simp only [hStr_apply, h1, h2, h3]
      rw [add_comm]
      exact hSE_triple hik hij hjk.symm
    have hStr_ne : Str (E i₀ j₁) i₀ j₁ ≠ 0 := by
      have h1 : (E i₀ j₁).transpose = E j₁ i₀ := by simp [E, transpose_single]
      rw [hStr_apply, h1]
      rcases hpair_eq hij₁ with ⟨_, h0, _, _⟩ | ⟨_, _, _, hinv⟩
      · exact absurd h0 hβ_ne
      · rw [show S (E j₁ i₀) i₀ j₁ = β j₁ i₀ from rfl, hinv]
        exact inv_ne_zero hβ_ne
    obtain ⟨D, hD, hStrD⟩ := exists_diagonal_conj_of_matrix_unit_relations hij₁ Str hStr_diag
      (fun hij ↦ hStr_decomp hij) (fun hij ↦ hStr_pair hij)
      (fun hij hik hjk ↦ hStr_triple hij hik hjk) hStr_ne
    exact ⟨D, hD, Or.inr fun A ↦ by simpa [hStr_apply] using hStrD A.transpose⟩

/-- Normalized `ℂ`-linear Frobenius theorem: if `T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ` satisfies
`T 1 = 1` and `(T A).det = A.det` for all `A`, then `T` is either conjugation `A ↦ P * A * P⁻¹`
or transposed conjugation `A ↦ P * A.transpose * P⁻¹` for an invertible matrix `P`. -/
theorem exists_eq_mul_mul_or_transpose_of_linearMap_map_one_det_eq
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hT1 : T 1 = 1)
    (hTdet : ∀ A : Matrix n n ℂ, (T A).det = A.det) :
    ∃ P : Matrix n n ℂ, IsUnit P ∧
      ((∀ A : Matrix n n ℂ, T A = P * A * P⁻¹) ∨
       (∀ A : Matrix n n ℂ, T A = P * A.transpose * P⁻¹)) := by
  by_cases hn0 : IsEmpty n
  · exact ⟨1, isUnit_one, Or.inl fun A ↦ by ext i; exact hn0.elim i⟩
  have hne_n : Nonempty n := not_isEmpty_iff.mp hn0
  by_cases hn1 : Subsingleton n
  · obtain ⟨i₀⟩ := hne_n
    refine ⟨1, isUnit_one, Or.inl fun A ↦ ?_⟩
    have hA : A = A i₀ i₀ • (1 : Matrix n n ℂ) := by
      ext a b; rw [Subsingleton.elim a i₀, Subsingleton.elim b i₀]; simp
    rw [hA, map_smul, hT1]
    ext a b; rw [Subsingleton.elim a i₀, Subsingleton.elim b i₀]; simp
  have : Nontrivial n := not_subsingleton_iff_nontrivial.mp hn1
  have hbij : Function.Bijective T :=
    bijective_of_det_map_eq_mul one_ne_zero fun U ↦ by simp [hTdet U]
  have htrace : ∀ A : Matrix n n ℂ, (T A).trace = A.trace := by
    intro A
    have hpoly : (1 + (Polynomial.X : ℂ[X]) • (T A).map C).det =
        (1 + (Polynomial.X : ℂ[X]) • A.map C).det := by
      apply Polynomial.funext; intro t
      have hm1 : (1 : Matrix n n ℂ).map C = (1 : Matrix n n ℂ[X]) := by
        ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      have h1 : ((1 + (Polynomial.X : ℂ[X]) • (T A).map C).det).eval t = (1 + t • T A).det := by
        rw [← hm1, eval_det_add_X_smul]
      have h2 : ((1 + (Polynomial.X : ℂ[X]) • A.map C).det).eval t = (1 + t • A).det := by
        rw [← hm1, eval_det_add_X_smul]
      rw [h1, h2]
      conv_lhs => rw [← hT1, ← map_smul, ← map_add, hTdet]
    have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpoly
    rwa [coeff_det_one_add_X_smul_one, coeff_det_one_add_X_smul_one] at hc1
  have hrank_le_one : ∀ A : Matrix n n ℂ, (T A).rank ≤ 1 ↔ A.rank ≤ 1 := by
    intro A
    rw [rank_le_one_iff_natDegree_det_le_one, rank_le_one_iff_natDegree_det_le_one]
    have hpoly_eq : ∀ B₀ : Matrix n n ℂ,
        (((T B₀).map C + (Polynomial.X : ℂ[X]) • (T A).map C).det) =
          (B₀.map C + (Polynomial.X : ℂ[X]) • A.map C).det := fun B₀ ↦ by
      apply Polynomial.funext; intro t
      rw [eval_det_add_X_smul, eval_det_add_X_smul, ← map_smul, ← map_add, hTdet]
    refine ⟨fun h B₀ ↦ by rw [← hpoly_eq B₀]; exact h (T B₀), fun h B ↦ ?_⟩
    obtain ⟨B₀, rfl⟩ := hbij.2 B
    rw [hpoly_eq B₀]; exact h B₀
  have hrank_eq_one : ∀ A : Matrix n n ℂ, (T A).rank = 1 ↔ A.rank = 1 := by
    intro A
    have h0 : ∀ M : Matrix n n ℂ, M.rank = 0 ↔ M = 0 := fun M ↦
      ⟨fun hr0 ↦ by
        obtain ⟨L, R, hLR⟩ := (M.rank_le_iff_exists_eq_mul 0).mp hr0.le
        rw [hLR]; ext i j; simp [Matrix.mul_apply],
       fun hM ↦ by rw [hM, rank_zero]⟩
    have hTA0 : (T A).rank = 0 ↔ A.rank = 0 := by
      rw [h0, h0]
      exact ⟨fun h ↦ hbij.1 (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩
    have hle := hrank_le_one A
    omega
  have hT_idem : ∀ P : Matrix n n ℂ, P.rank = 1 → P.trace = 1 → T P * T P = T P := fun P hr htr ↦
    (isIdempotentElem_iff_trace_eq_one_of_rank_eq_one ((hrank_eq_one P).mpr hr)).mpr
      (by rw [htrace P, htr])
  let F (i : n) : Matrix n n ℂ := T (single i i 1)
  have hF_idem_rank : ∀ i : n, (F i).rank = 1 ∧ F i * F i = F i := by
    intro i
    have hsingle : (single i i (1 : ℂ)).rank = 1 ∧ (single i i (1 : ℂ)).trace = 1 := by
      rw [← vecMulVec_single_single]
      exact rank_eq_one_and_trace_eq_one_of_vecMulVec (by simp)
    exact ⟨(hrank_eq_one _).mpr hsingle.1, hT_idem _ hsingle.1 hsingle.2⟩
  have hF_sum : ∑ i : n, F i = 1 := by
    have h1 : (∑ i : n, single i i (1 : ℂ)) = 1 := by
      ext a b
      rw [Matrix.sum_apply, Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      · intro k _ hka; simp [hka]
      · simp
    dsimp only [F]; rw [← map_sum, h1, hT1]
  have hv_exists : ∀ i : n, ∃ v : n → ℂ, ∀ w : n → ℂ, ∃ c : ℂ, F i *ᵥ w = c • v := by
    intro i
    obtain ⟨hrF, _⟩ := hF_idem_rank i
    obtain ⟨L, R, hLR⟩ := ((F i).rank_le_iff_exists_eq_mul 1).mp hrF.le
    refine ⟨fun a ↦ L a 0, fun w ↦ ⟨(R *ᵥ w) 0, ?_⟩⟩
    ext a
    rw [hLR, ← mulVec_mulVec, mulVec, dotProduct, Fintype.sum_unique]
    simp [mul_comm]
  choose v hv_span using hv_exists
  have hsum_mulVec : ∀ w : n → ℂ, (∑ i : n, F i) *ᵥ w = ∑ i : n, F i *ᵥ w :=
    sum_mulVec Finset.univ F
  have htop_le : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    have hx : x = ∑ i : n, F i *ᵥ x := by
      rw [← hsum_mulVec x, hF_sum, one_mulVec]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨c, hc⟩ := hv_span i x
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  have hv_li : LinearIndependent ℂ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop_le (Module.finrank_pi ℂ).symm
  have hFv_orth : ∀ i j : n, F i *ᵥ v j = if i = j then v i else 0 := by
    intro i j
    choose c hc using fun k ↦ hv_span k (v j)
    have hsum_zero : ∑ k : n, (c k - if k = j then (1 : ℂ) else 0) • v k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      calc ∑ k : n, c k • v k = ∑ k : n, F k *ᵥ v j :=
            Finset.sum_congr rfl fun k _ ↦ (hc k).symm
        _ = (∑ k : n, F k) *ᵥ v j := (hsum_mulVec (v j)).symm
        _ = v j := by rw [hF_sum, one_mulVec]
        _ = ∑ k : n, (if k = j then (1 : ℂ) else 0) • v k := by simp
    have hci : c i = if i = j then 1 else 0 :=
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv_li _ hsum_zero i)
    rw [hc i, hci]
    split_ifs <;> simp
  let Q : Matrix n n ℂ := of fun a j ↦ v j a
  have hQ_col : Q.col = v := by ext j a; rfl
  have hQ_unit : IsUnit Q := linearIndependent_col_iff_isUnit.mp (hQ_col ▸ hv_li)
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det _).mp hQ_unit
  have hFQ : ∀ i : n, F i * Q = Q * single i i 1 := by
    intro i
    ext a j
    have h1 : (F i * Q) a j = (F i *ᵥ v j) a := by simp [Q, Matrix.mul_apply, mulVec, dotProduct]
    have h2 : (Q * single i i (1 : ℂ)) a j = if i = j then v i a else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [Q, hij]
      · intro k _ hki; simp [hki.symm]
      · simp
    rw [h1, hFv_orth i j, h2]
    split_ifs with hij
    · subst hij; rfl
    · rfl
  let S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun A ↦ Q⁻¹ * T A * Q
      map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by simp }
  have hS_apply : ∀ A : Matrix n n ℂ, S A = Q⁻¹ * T A * Q := fun _ ↦ rfl
  have hS_idem : ∀ P : Matrix n n ℂ, P.rank = 1 → P.trace = 1 → S P * S P = S P := by
    intro P hr htr
    rw [hS_apply]
    calc (Q⁻¹ * T P * Q) * (Q⁻¹ * T P * Q)
        = Q⁻¹ * (T P * (Q * Q⁻¹) * T P) * Q := by simp [Matrix.mul_assoc]
      _ = Q⁻¹ * T P * Q := by rw [mul_nonsing_inv _ hQ_det, Matrix.mul_one, hT_idem P hr htr]
  have hS_diag : ∀ i : n, S (single i i 1) = single i i 1 := by
    intro i
    rw [hS_apply, Matrix.mul_assoc, hFQ i, ← Matrix.mul_assoc, nonsing_inv_mul _ hQ_det,
      Matrix.one_mul]
  obtain ⟨D, hD_unit, hSD⟩ := exists_diagonal_conj_or_transpose_of_fixes_diag S hS_idem hS_diag
  have hD_det : IsUnit D.det := (isUnit_iff_isUnit_det _).mp hD_unit
  have hQD_unit : IsUnit (Q * D) := hQ_unit.mul hD_unit
  have hQD_inv : (Q * D)⁻¹ = D⁻¹ * Q⁻¹ := inv_eq_right_inv (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D D⁻¹, mul_nonsing_inv _ hD_det, Matrix.one_mul,
      mul_nonsing_inv _ hQ_det])
  have hunwrap : ∀ A B : Matrix n n ℂ, S A = D * B * D⁻¹ → T A = (Q * D) * B * (Q * D)⁻¹ := by
    intro A B hAB
    have h := congrArg (fun M ↦ Q * M * Q⁻¹) hAB
    have hlhs : Q * S A * Q⁻¹ = T A := by
      rw [hS_apply, ← Matrix.mul_assoc Q (Q⁻¹ * T A) Q, ← Matrix.mul_assoc Q Q⁻¹ (T A),
        mul_nonsing_inv _ hQ_det, Matrix.one_mul, Matrix.mul_assoc (T A) Q Q⁻¹,
        mul_nonsing_inv _ hQ_det, Matrix.mul_one]
    rw [hlhs] at h
    rw [h, hQD_inv]
    simp [Matrix.mul_assoc]
  refine ⟨Q * D, hQD_unit, ?_⟩
  rcases hSD with hSD | hSD
  · exact Or.inl fun A ↦ hunwrap A A (hSD A)
  · exact Or.inr fun A ↦ hunwrap A A.transpose (hSD A)

end NormalizedFrobenius

end Matrix
