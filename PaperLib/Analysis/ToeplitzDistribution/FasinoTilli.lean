module

public import PaperLib.Analysis.ToeplitzDistribution.BlockMatrix
public import PaperLib.Analysis.Matrix.WeylDistribution.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment

/-!
# The Fasino–Tilli Zero-Distribution Theorem for Block Hankel Matrices

This module establishes the one-dimensional Fasino–Tilli theorem
(`Matrix.isWeylZeroDistributed_blockHankelSymbol`): for any block dimensions `s, t ≥ 1` and any
Lebesgue-integrable matrix-valued symbol `f : ℝ → Matrix (Fin s) (Fin t) ℂ` on `[-π, π]`, the
sequence of square block Hankel matrices `n ↦ Matrix.blockHankelSymbol n n f` is
zero-distributed (`PaperLib.Matrix.IsWeylZeroDistributed`).

The proof proceeds in three steps:

1. **Schatten-1 norm bound for block Hankel matrices
   (`Matrix.schattenNorm_one_blockHankelSymbol_le`)**: expressing `H_n(g)` as
   `(2π)⁻¹ ∫_{-π}^{π} M_n(θ) dθ` where each rank-1 Hankel kernel `M_n(θ)` factors as
   `(v_n(θ) ⊗ₖ I_s) (I_1 ⊗ₖ g(θ)) (w_n(θ) ⊗ₖ I_t)ᴴ` with `‖v_n(θ)‖_F = ‖w_n(θ)‖_F = √n`,
   yielding `‖H_n(g)‖₁ ≤ n min(s, t) (2π)⁻¹ ∫_{-π}^{π} ‖g(θ)‖ dθ`.
2. **Density of matrix-valued trigonometric polynomials
   (`Matrix.exists_trigPoly_integral_norm_sub_lt`)**: entrywise `L¹` density of trigonometric
   polynomials on `AddCircle (2π)` combined with the bound `‖A‖ ≤ ∑_{a,b} ‖A_{a,b}‖`
   approximates any `L¹` matrix symbol in `L¹((-π, π], ℂ^{s × t})`.
3. **Fasino–Tilli theorem (`Matrix.isWeylZeroDistributed_blockHankelSymbol`)**:
   splitting `H_n(f) = H_n(P) + H_n(f - P)` where `P` is a trigonometric polynomial of degree `≤ K`
   gives `rank(H_n(P)) ≤ K min(s, t)` (`Matrix.rank_blockHankelSymbol_trig_le`) while
   `‖H_n(f - P)‖₁` is arbitrarily small compared to `n min(s, t)`.

## Main declarations

- `Matrix.schattenNorm_one_blockHankelSymbol_le`: trace-norm bound
  `‖H_n(g)‖₁ ≤ n min(s, t) (2π)⁻¹ ∫_{-π}^{π} ‖g(θ)‖ dθ`.
- `Matrix.exists_trigPoly_integral_norm_sub_lt`: `L¹` density of matrix-valued trigonometric
  polynomials on `[-π, π]`.
- `Matrix.isWeylZeroDistributed_blockHankelSymbol`: zero-distribution of `n ↦ H_n(f)` for every
  `L¹` matrix-valued symbol `f` with `s, t ≥ 1`.
- `Matrix.isWeylZeroDistributed_blockHankelSymbol_symbolReverse`: zero-distribution of
  `n ↦ H_n(f^R)` for the reversed symbol `f^R(θ) = f(-θ)`.
- `Matrix.fasinoTilliWitnessSymbol`, `Matrix.fasinoTilliWitnessSymbol_def`,
  `Matrix.fasinoTilliWitnessSymbol_apply`, `Matrix.isWeylZeroDistributed_fasinoTilliWitnessSymbol`:
  concrete `2 × 2` non-trigonometric-polynomial witness verifying
  `PaperLib.Matrix.IsWeylZeroDistributed`.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped ENNReal Kronecker Matrix Matrix.Norms.L2Operator Real

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Schatten-1 Norm Bound for Block Hankel Matrices -/

section SchattenOneBound

private lemma neg_pi_lt_pi : -Real.pi < Real.pi := neg_lt_self Real.pi_pos

private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := neg_pi_lt_pi.le

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos

private def entryL2OpCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (p : m) (q : n) : Matrix m n ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A p q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp }
    1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A p q

private lemma entryL2OpCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (p : m) (q : n) (A : Matrix m n ℂ) : entryL2OpCLM p q A = A p q := rfl

private def singleEntryL2OpCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (p : m) (q : n) :
    ℂ →L[ℝ] Matrix m n ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ Matrix.single p q z
      map_add' := fun z w ↦ by
        ext i j; simp only [Matrix.single_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun r z ↦ by
        ext i j
        simp only [Matrix.single_apply, Matrix.smul_apply, RingHom.id_apply, Complex.real_smul]
        split_ifs <;> simp }
    1 fun z ↦ by
      rw [one_mul, Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg z) (norm_nonneg x))).mp ?_
      change ‖((Matrix.single p q z).toEuclideanLin x)‖ ^ 2 ≤ (‖z‖ * ‖x‖) ^ 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : m, ‖((Matrix.single p q z).toEuclideanLin x).ofLp i‖ ^ 2 =
          ‖z‖ ^ 2 * ‖x.ofLp q‖ ^ 2 := by
        rw [Finset.sum_eq_single p]
        · simp only [toLpLin_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single q]
          · simp [mul_pow]
          · intro k _ hkq; simp [hkq.symm]
          · intro hmem; exact (hmem (Finset.mem_univ q)).elim
        · intro i _ hip
          have h0 : (∑ k : n, Matrix.single p q z i k * x.ofLp k) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [hip.symm]
          simp [toLpLin_apply, Matrix.mulVec, dotProduct, h0]
        · intro hmem; exact (hmem (Finset.mem_univ p)).elim
      rw [hsum]
      gcongr
      exact PiLp.norm_apply_le x q

private lemma singleEntryL2OpCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (p : m) (q : n) (z : ℂ) :
    singleEntryL2OpCLM p q z = Matrix.single p q z := rfl

private lemma intervalIntegrable_matrix_of_entry {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {F : ℝ → Matrix m n ℂ}
    (hF : ∀ p q, IntervalIntegrable (fun θ ↦ F θ p q) volume (-Real.pi) Real.pi) :
    IntervalIntegrable F volume (-Real.pi) Real.pi := by
  classical
  have hsum : F = ∑ p : m, ∑ q : n, fun θ ↦ singleEntryL2OpCLM p q (F θ p q) := by
    ext θ i j
    simp only [Finset.sum_apply, Matrix.sum_apply, singleEntryL2OpCLM_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    · intro a _ hai; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [hai]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  rw [hsum]
  refine ⟨integrable_finsetSum' Finset.univ fun p _ ↦
      integrable_finsetSum' Finset.univ fun q _ ↦
        (singleEntryL2OpCLM p q).integrable_comp (hF p q).1,
    integrable_finsetSum' Finset.univ fun p _ ↦
      integrable_finsetSum' Finset.univ fun q _ ↦
        (singleEntryL2OpCLM p q).integrable_comp (hF p q).2⟩

private lemma norm_exp_real_coeff_mul_I (z : ℂ) (hz : z.im = 0) (θ : ℝ) :
    ‖Complex.exp (z * Complex.I * θ)‖ = 1 := by
  have heq : z * Complex.I * θ = ((z.re * θ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz, mul_comm]
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private def hankelKernel (n s t : ℕ) (g : ℝ → Matrix (Fin s) (Fin t) ℂ) (θ : ℝ) :
    Matrix (Fin n × Fin s) (Fin n × Fin t) ℂ :=
  Matrix.of fun p q ↦
    Complex.exp (-((p.1 : ℤ) + (q.1 : ℤ) + 1 : ℂ) * Complex.I * θ) * g θ p.2 q.2

private def hankelLeftVec (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ Complex.exp (-((i : ℂ) + 1) * Complex.I * θ)

private def hankelRightVec (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin 1) ℂ :=
  Matrix.of fun j _ ↦ Complex.exp ((j : ℂ) * Complex.I * θ)

private lemma hankelKernel_eq_mul (n s t : ℕ) (g : ℝ → Matrix (Fin s) (Fin t) ℂ) (θ : ℝ) :
    hankelKernel n s t g θ =
      (hankelLeftVec n θ ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) *
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ g θ) *
        (hankelRightVec n θ ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ))ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [hankelKernel, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, hankelLeftVec, hankelRightVec, Matrix.one_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (0 : Fin 1)]
  · rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (0 : Fin 1)]
      · rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one, one_mul]
          rw [RCLike.star_def, ← Complex.exp_conj]
          have hconj : starRingEnd ℂ ((j : ℂ) * Complex.I * θ) = -(j : ℂ) * Complex.I * θ := by
            simp [mul_comm]
          rw [hconj, mul_comm (Complex.exp (-((i : ℂ) + 1) * Complex.I * θ) * g θ a b),
            ← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        · intro c _ hca; simp [hca.symm]
        · intro hmem; exact (hmem (Finset.mem_univ a)).elim
      · intro k _ hk; exact absurd (Subsingleton.elim k 0) hk
      · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
    · intro d _ hdb; rw [ite_eq_right_iff.mpr (fun h ↦ (hdb h.symm).elim)]; simp
    · intro hmem; exact (hmem (Finset.mem_univ b)).elim
  · intro l _ hl; exact absurd (Subsingleton.elim l 0) hl
  · intro hmem; exact (hmem (Finset.mem_univ 0)).elim

private lemma norm_hankelLeftVec_kronecker_apply_le (n s : ℕ) (θ : ℝ)
    (x : EuclideanSpace ℂ (Fin 1 × Fin s)) :
    ‖(hankelLeftVec n θ ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)).toEuclideanLin x‖ ≤
      Real.sqrt n * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hrow (i : Fin n) (a : Fin s) :
      ‖((hankelLeftVec n θ ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)).toEuclideanLin x).ofLp (i, a)‖ ^ 2 =
        ‖x.ofLp (0, a)‖ ^ 2 := by
    simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, hankelLeftVec, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (0 : Fin 1), Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one, norm_mul]
      rw [norm_exp_real_coeff_mul_I _ (by simp) θ, one_mul]
    · intro b _ hba; simp [hba.symm]
    · intro hmem; exact (hmem (Finset.mem_univ a)).elim
    · intro k _ hk; exact absurd (Subsingleton.elim k 0) hk
    · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_eq_single (0 : Fin 1)]
  · intro k _ hk; exact absurd (Subsingleton.elim k 0) hk
  · intro hmem; exact (hmem (Finset.mem_univ 0)).elim

private lemma norm_conjTranspose_hankelRightVec_kronecker_apply_le (n t : ℕ) (θ : ℝ)
    (y : EuclideanSpace ℂ (Fin n × Fin t)) :
    ‖((hankelRightVec n θ ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ))ᴴ).toEuclideanLin y‖ ≤
      Real.sqrt n * ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin 1)]
  · have hcol (b : Fin t) :
        ‖(((hankelRightVec n θ ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ))ᴴ).toEuclideanLin y).ofLp
            (0, b)‖ ^ 2 ≤
          (n : ℝ) * ∑ j : Fin n, ‖y.ofLp (j, b)‖ ^ 2 := by
      have hentry :
          (((hankelRightVec n θ ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ))ᴴ).toEuclideanLin y).ofLp
            (0, b) =
            ∑ j : Fin n, star (Complex.exp ((j : ℂ) * Complex.I * θ)) * y.ofLp (j, b) := by
        simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hankelRightVec,
          Matrix.of_apply, Matrix.one_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb; rw [ite_eq_right_iff.mpr (fun h ↦ (hcb h).elim)]; simp
        · intro hmem; exact (hmem (Finset.mem_univ b)).elim
      rw [hentry]
      have hnorm_le :
          ‖∑ j : Fin n, star (Complex.exp ((j : ℂ) * Complex.I * θ)) * y.ofLp (j, b)‖ ≤
            ∑ j : Fin n, (1 : ℝ) * ‖y.ofLp (j, b)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, norm_star, norm_exp_real_coeff_mul_I _ (by simp) θ]
      calc ‖∑ j : Fin n, star (Complex.exp ((j : ℂ) * Complex.I * θ)) * y.ofLp (j, b)‖ ^ 2
          ≤ (∑ j : Fin n, (1 : ℝ) * ‖y.ofLp (j, b)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ (∑ _j : Fin n, (1 : ℝ) ^ 2) * ∑ j : Fin n, ‖y.ofLp (j, b)‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖y.ofLp (j, b)‖)
        _ = (n : ℝ) * ∑ j : Fin n, ‖y.ofLp (j, b)‖ ^ 2 := by simp
    calc ∑ b : Fin t,
          ‖(((hankelRightVec n θ ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ))ᴴ).toEuclideanLin y).ofLp
            (0, b)‖ ^ 2
        ≤ ∑ b : Fin t, (n : ℝ) * ∑ j : Fin n, ‖y.ofLp (j, b)‖ ^ 2 :=
          Finset.sum_le_sum fun b _ ↦ hcol b
      _ = (n : ℝ) * ∑ j : Fin n, ∑ b : Fin t, ‖y.ofLp (j, b)‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  · intro k _ hk; exact absurd (Subsingleton.elim k 0) hk
  · intro hmem; exact (hmem (Finset.mem_univ 0)).elim

private noncomputable def euclideanSpaceEquiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toFun x := WithLp.toLp 2 (x.ofLp ∘ e.symm)
  invFun y := WithLp.toLp 2 (y.ofLp ∘ e)
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [EuclideanSpace.norm_sq_eq]; exact e.symm.sum_comp fun i ↦ ‖x.ofLp i‖ ^ 2

private lemma schattenNorm_one_kronecker_one_left {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℂ) :
    schattenNorm 1 ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ A) = schattenNorm 1 A := by
  let e₁ : Fin s ≃ Fin 1 × Fin s := (Equiv.uniqueProd (Fin s) (Fin 1)).symm
  let e₂ : Fin t ≃ Fin 1 × Fin t := (Equiv.uniqueProd (Fin t) (Fin 1)).symm
  have hsub : ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ A).submatrix e₁ e₂ = A := by
    ext a b; simp [e₁, e₂]
  have hlin : toEuclideanLin (((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ A).submatrix e₁ e₂) =
      (euclideanSpaceEquiv e₁).symm.toLinearMap ∘ₗ
        (toEuclideanLin ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ A) ∘ₗ
          (euclideanSpaceEquiv e₂).toLinearMap) := by
    ext x i'
    simp only [toLpLin_apply, mulVec, dotProduct, submatrix_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    exact (Finset.sum_congr rfl fun j' _ ↦ by simp).trans
      (e₂.sum_comp fun j ↦ ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ A) (e₁ i') j * x.ofLp (e₂.symm j))
  have hsv : (toEuclideanLin A).singularValues =
      (toEuclideanLin ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ A)).singularValues := by
    conv_lhs => rw [← hsub]
    rw [hlin]
    change (((euclideanSpaceEquiv e₁).symm :
        EuclideanSpace ℂ (Fin 1 × Fin s) →ₗ[ℂ] EuclideanSpace ℂ (Fin s)) ∘ₗ
      (toEuclideanLin ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ A) ∘ₗ
        ((euclideanSpaceEquiv e₂ :
          EuclideanSpace ℂ (Fin t) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1 × Fin t))))).singularValues = _
    rw [LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  rw [schattenNorm_one, schattenNorm_one]
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e₂)).symm
    (fun i : Fin (Fintype.card (Fin 1 × Fin t)) ↦
      (toEuclideanLin ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ A)).singularValues (i : ℕ))
    (fun i : Fin (Fintype.card (Fin t)) ↦ (toEuclideanLin A).singularValues (i : ℕ))
    fun _ ↦ by simp [hsv]

private lemma schattenNorm_one_le_min_mul_l2_opNorm {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℂ) :
    schattenNorm 1 A ≤ ((min s t : ℕ) : ℝ) * ‖A‖ := by
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, ← schattenNorm_conjTranspose zero_lt_one A, ← l2_opNorm_conjTranspose A]
    simpa using schattenNorm_le_card_rpow_mul_l2_opNorm zero_lt_one Aᴴ
  · rw [min_eq_right hts]
    simpa using schattenNorm_le_card_rpow_mul_l2_opNorm zero_lt_one A

private lemma schattenNorm_one_hankelKernel_le (n s t : ℕ)
    (g : ℝ → Matrix (Fin s) (Fin t) ℂ) (θ : ℝ) :
    schattenNorm 1 (hankelKernel n s t g θ) ≤ (n : ℝ) * ((min s t : ℕ) : ℝ) * ‖g θ‖ := by
  let C := hankelLeftVec n θ ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)
  let A := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ g θ
  let D := (hankelRightVec n θ ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℂ))ᴴ
  have hcomp : (hankelKernel n s t g θ).toEuclideanLin =
      C.toEuclideanLin ∘ₗ A.toEuclideanLin ∘ₗ D.toEuclideanLin := by
    rw [hankelKernel_eq_mul, Matrix.mul_assoc]
    ext x i
    simp [C, A, D, toLpLin_apply, mulVec_mulVec]
  have h1 : schattenNorm 1 (hankelKernel n s t g θ) =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℂ
        (EuclideanSpace ℂ (Fin n × Fin t)) (EuclideanSpace ℂ (Fin n × Fin s)) 1
        (C.toEuclideanLin ∘ₗ A.toEuclideanLin ∘ₗ D.toEuclideanLin) := by
    rw [← hcomp]
    simpa using schattenNorm_eq_tauCeti_schatten (p := 1) ENNReal.one_ne_top
      (hankelKernel n s t g θ)
  have h2 : schattenNorm 1 A =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℂ
        (EuclideanSpace ℂ (Fin 1 × Fin t)) (EuclideanSpace ℂ (Fin 1 × Fin s)) 1
        A.toEuclideanLin := by
    simpa using schattenNorm_eq_tauCeti_schatten (p := 1) ENNReal.one_ne_top A
  have hideal := TauCeti.UnitarilyInvariantSeminorm.schatten_comp_comp_le 1
    C.toEuclideanLin A.toEuclideanLin D.toEuclideanLin
    (norm_hankelLeftVec_kronecker_apply_le n s θ) (Real.sqrt_nonneg n)
    (norm_conjTranspose_hankelRightVec_kronecker_apply_le n t θ)
  rw [← h1, ← h2, Real.mul_self_sqrt (Nat.cast_nonneg n),
    schattenNorm_one_kronecker_one_left] at hideal
  calc schattenNorm 1 (hankelKernel n s t g θ)
      ≤ (n : ℝ) * schattenNorm 1 (g θ) := hideal
    _ ≤ (n : ℝ) * (((min s t : ℕ) : ℝ) * ‖g θ‖) :=
        mul_le_mul_of_nonneg_left (schattenNorm_one_le_min_mul_l2_opNorm (g θ)) (Nat.cast_nonneg n)
    _ = (n : ℝ) * ((min s t : ℕ) : ℝ) * ‖g θ‖ := by ring

private lemma continuous_schattenNorm_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Continuous (schattenNorm 1 : Matrix m n ℂ → ℝ) := by
  refine Metric.continuous_iff.mpr fun A ε hε ↦ ?_
  refine ⟨ε / ((Fintype.card n : ℝ) + 1), div_pos hε (by positivity), fun B hBA ↦ ?_⟩
  have hsub1 : schattenNorm 1 B - schattenNorm 1 A ≤ schattenNorm 1 (B - A) := by
    have htri := schattenNorm_add_le (le_refl (1 : ℝ)) (B - A) A
    rw [sub_add_cancel] at htri; linarith
  have hsub2 : schattenNorm 1 A - schattenNorm 1 B ≤ schattenNorm 1 (B - A) := by
    have htri := schattenNorm_add_le (le_refl (1 : ℝ)) (A - B) B
    rw [sub_add_cancel, ← neg_sub B A, ← neg_one_smul ℂ (B - A),
      schattenNorm_smul zero_lt_one, norm_neg, norm_one, one_mul] at htri
    linarith
  have hbd : schattenNorm 1 (B - A) ≤ (Fintype.card n : ℝ) * ‖B - A‖ := by
    simpa using schattenNorm_le_card_rpow_mul_l2_opNorm zero_lt_one (B - A)
  rw [Real.dist_eq, abs_lt]
  rw [dist_eq_norm] at hBA
  have hmul : (Fintype.card n : ℝ) * ‖B - A‖ < ε := by
    calc (Fintype.card n : ℝ) * ‖B - A‖
        ≤ ((Fintype.card n : ℝ) + 1) * ‖B - A‖ := by gcongr; linarith
      _ < ((Fintype.card n : ℝ) + 1) * (ε / ((Fintype.card n : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hBA (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  constructor <;> linarith

private lemma convexOn_schattenNorm_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    ConvexOn ℝ Set.univ (schattenNorm 1 : Matrix m n ℂ → ℝ) := by
  have hsmul (r : ℝ) (hr : 0 ≤ r) (X : Matrix m n ℂ) :
      schattenNorm 1 (r • X) = r * schattenNorm 1 X := by
    rw [← Complex.coe_smul, schattenNorm_smul zero_lt_one, Complex.norm_real,
      Real.norm_of_nonneg hr]
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  calc schattenNorm 1 (a • A + b • B)
      ≤ schattenNorm 1 (a • A) + schattenNorm 1 (b • B) := schattenNorm_add_le le_rfl _ _
    _ = a * schattenNorm 1 A + b * schattenNorm 1 B := by rw [hsmul a ha A, hsmul b hb B]

/-- **Schatten-1 norm bound for block Hankel matrices**: for any `n, s, t : ℕ` and any
interval-integrable symbol `g : ℝ → Matrix (Fin s) (Fin t) ℂ` on `[-π, π]`,
`‖H_n(g)‖₁ ≤ n min(s, t) (2π)⁻¹ ∫_{-π}^{π} ‖g(θ)‖ dθ`. -/
theorem schattenNorm_one_blockHankelSymbol_le (n : ℕ) {s t : ℕ}
    {g : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) :
    schattenNorm 1 (blockHankelSymbol n n g) ≤
      (n : ℝ) * ((min s t : ℕ) : ℝ) * ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖g θ‖) := by
  have hg_entry := intervalIntegrable_matrix_iff_entry.mp hg
  have hker_int : IntervalIntegrable (hankelKernel n s t g) volume (-Real.pi) Real.pi := by
    refine intervalIntegrable_matrix_of_entry fun (p : Fin n × Fin s) (q : Fin n × Fin t) ↦ ?_
    have hcont : Continuous fun θ : ℝ ↦
        Complex.exp (-((p.1 : ℤ) + (q.1 : ℤ) + 1 : ℂ) * Complex.I * θ) := by fun_prop
    exact (hg_entry p.2 q.2).continuousOn_smul hcont.continuousOn
  have hbox : blockHankelSymbol n n g =
      ((2 * Real.pi)⁻¹ : ℂ) • ∫ θ in -Real.pi..Real.pi, hankelKernel n s t g θ := by
    ext p q
    rw [blockHankelSymbol_apply, fourierCoeffMat_apply_eq_integral, Matrix.smul_apply, smul_eq_mul]
    congr 1
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (entryL2OpCLM p q) hker_int
    rw [← entryL2OpCLM_apply p q (∫ θ in -Real.pi..Real.pi, hankelKernel n s t g θ), ← hcomm]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [entryL2OpCLM_apply, hankelKernel, Matrix.of_apply]
    push_cast; rfl
  have hsch_int :
      IntervalIntegrable (fun θ ↦ schattenNorm 1 (hankelKernel n s t g θ))
        volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi]
    have hdom : IntegrableOn (fun θ ↦ (n : ℝ) * ((min s t : ℕ) : ℝ) * ‖g θ‖)
        (Set.Ioc (-Real.pi) Real.pi) volume :=
      (hg.norm.1).const_mul _
    refine hdom.mono' (continuous_schattenNorm_one.comp_aestronglyMeasurable
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mp hker_int).1) ?_
    refine Eventually.of_forall fun θ ↦ ?_
    rw [Real.norm_of_nonneg (schattenNorm_nonneg 1 _)]
    exact schattenNorm_one_hankelKernel_le n s t g θ
  have hmeas0 : volume (Set.Ioc (-Real.pi) Real.pi) ≠ 0 := by
    rw [Real.volume_Ioc, sub_neg_eq_add, ← two_mul]
    exact (ENNReal.ofReal_pos.mpr two_pi_pos).ne'
  have hmeastop : volume (Set.Ioc (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hjensen := convexOn_schattenNorm_one.map_set_average_le
    continuous_schattenNorm_one.continuousOn isClosed_univ hmeas0 hmeastop
    (Eventually.of_forall fun _ ↦ Set.mem_univ _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mp hker_int)
    (by simpa only [Function.comp_def] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mp hsch_int)
  have hvol_real : volume.real (Set.Ioc (-Real.pi) Real.pi) = 2 * Real.pi := by
    rw [Measure.real, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal two_pi_pos.le]
  rw [setAverage_eq, setAverage_eq, hvol_real, smul_eq_mul,
    ← intervalIntegral.integral_of_le neg_pi_le_pi,
    ← intervalIntegral.integral_of_le neg_pi_le_pi] at hjensen
  have hscale : schattenNorm 1 (blockHankelSymbol n n g) ≤
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, schattenNorm 1 (hankelKernel n s t g θ) := by
    have hcoeff : ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hbox, hcoeff, Complex.coe_smul]
    exact hjensen
  have hint_mono := intervalIntegral.integral_mono_on neg_pi_le_pi hsch_int
    (hg.norm.const_mul ((n : ℝ) * ((min s t : ℕ) : ℝ)))
    fun θ _ ↦ schattenNorm_one_hankelKernel_le n s t g θ
  rw [intervalIntegral.integral_const_mul] at hint_mono
  calc schattenNorm 1 (blockHankelSymbol n n g)
      ≤ (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, schattenNorm 1 (hankelKernel n s t g θ) :=
        hscale
    _ ≤ (2 * Real.pi)⁻¹ *
          ((n : ℝ) * ((min s t : ℕ) : ℝ) * ∫ θ in -Real.pi..Real.pi, ‖g θ‖) :=
        mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr two_pi_pos.le)
    _ = (n : ℝ) * ((min s t : ℕ) : ℝ) * ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖g θ‖) := by
        ring

end SchattenOneBound

/-! ### 2. Density of Matrix-Valued Trigonometric Polynomials in `L¹` -/

section TrigPolyDensity

private lemma l2_opNorm_le_sum_norm_apply {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℂ) :
    ‖A‖ ≤ ∑ a : Fin s, ∑ b : Fin t, ‖A a b‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow (a : Fin s) :
      ‖(A.toEuclideanLin x).ofLp a‖ ^ 2 ≤
        (∑ b : Fin t, ‖A a b‖ ^ 2) * ∑ b : Fin t, ‖x.ofLp b‖ ^ 2 := by
    simp only [toLpLin_apply, Matrix.mulVec, dotProduct]
    calc ‖∑ b : Fin t, A a b * x.ofLp b‖ ^ 2
        ≤ (∑ b : Fin t, ‖A a b‖ * ‖x.ofLp b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ (norm_mul _ _).le)) 2
      _ ≤ (∑ b : Fin t, ‖A a b‖ ^ 2) * ∑ b : Fin t, ‖x.ofLp b‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ ‖A a b‖) (fun b ↦ ‖x.ofLp b‖)
  calc ∑ a : Fin s, ‖(A.toEuclideanLin x).ofLp a‖ ^ 2
      ≤ ∑ a : Fin s, (∑ b : Fin t, ‖A a b‖ ^ 2) * ∑ b : Fin t, ‖x.ofLp b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ hrow a
    _ = (∑ p : Fin s × Fin t, ‖A p.1 p.2‖ ^ 2) * ∑ b : Fin t, ‖x.ofLp b‖ ^ 2 := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type]
    _ ≤ (∑ p : Fin s × Fin t, ‖A p.1 p.2‖) ^ 2 * ∑ b : Fin t, ‖x.ofLp b‖ ^ 2 := by
        gcongr
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun p _ ↦ norm_nonneg _
    _ = (∑ a : Fin s, ∑ b : Fin t, ‖A a b‖) ^ 2 * ∑ b : Fin t, ‖x.ofLp b‖ ^ 2 := by
        rw [Fintype.sum_prod_type]

private lemma fourier_two_pi_coe_eq (j : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) j (θ : AddCircle (2 * Real.pi)) =
      Complex.exp ((j : ℂ) * Complex.I * θ) := by
  rw [fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; field_simp

private lemma exists_scalar_trigPoly_integral_norm_sub_lt {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℕ) (c : ℤ → ℂ),
      ∫ θ in -Real.pi..Real.pi,
        ‖g θ - ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          Complex.exp ((j : ℂ) * Complex.I * θ) * c j‖ < η := by
  let T : ℝ := 2 * Real.pi
  have hT : Fact (0 < T) := ⟨two_pi_pos⟩
  have hpiT : -Real.pi + T = Real.pi := by dsimp [T]; ring
  have hgIoc : MemLp g 1 (volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + T))) := by
    rw [hpiT]
    exact memLp_one_iff_integrable.mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mp hg)
  have hG₀ : MemLp (AddCircle.liftIoc T (-Real.pi) g) 1 (@AddCircle.haarAddCircle T hT) :=
    hgIoc.memLp_liftIoc.haarAddCircle
  let G : Lp ℂ 1 (@AddCircle.haarAddCircle T hT) := hG₀.toLp
  have hdense : G ∈ (Submodule.span ℂ (Set.range (@fourierLp T hT 1 _))).topologicalClosure := by
    rw [span_fourierLp_closure_eq_top (T := T) (p := 1) ENNReal.one_ne_top]
    exact Submodule.mem_top
  change G ∈ closure (Submodule.span ℂ (Set.range (@fourierLp T hT 1 _)) :
    Set (Lp ℂ 1 (@AddCircle.haarAddCircle T hT))) at hdense
  rw [Metric.mem_closure_iff] at hdense
  obtain ⟨H, hHspan, hGH⟩ := hdense (η / T) (div_pos hη two_pi_pos)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hHspan
  obtain ⟨w, rfl⟩ := hHspan
  let K : ℕ := w.support.sup Int.natAbs
  let c : ℤ → ℂ := fun j ↦ if j ∈ w.support then w j else 0
  have hsum_eq : w.sum (fun j a ↦ a • @fourierLp T hT 1 _ j) =
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c j • @fourierLp T hT 1 _ j := by
    rw [Finsupp.sum]
    calc ∑ j ∈ w.support, w j • @fourierLp T hT 1 _ j
        = ∑ j ∈ w.support, c j • @fourierLp T hT 1 _ j :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hcj : c j = w j := by dsimp only [c]; split_ifs; rfl
            rw [hcj]
      _ = ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c j • @fourierLp T hT 1 _ j := by
          refine Finset.sum_subset (fun j hj ↦ ?_) fun j _ hj ↦ ?_
          · have habs : j.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hj
            rw [Finset.mem_Icc]; omega
          · have hcj : c j = 0 := by dsimp only [c]; split_ifs; rfl
            rw [hcj, zero_smul]
  rw [hsum_eq] at hGH
  let S := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hae : (G - ∑ j ∈ S, c j • @fourierLp T hT 1 _ j :
        Lp ℂ 1 (@AddCircle.haarAddCircle T hT)) =ᵐ[@AddCircle.haarAddCircle T hT]
      fun x : AddCircle T ↦
        AddCircle.liftIoc T (-Real.pi) g x - ∑ j ∈ S, c j * fourier (T := T) j x := by
    have h1 := Lp.coeFn_sub G (∑ j ∈ S, c j • @fourierLp T hT 1 _ j)
    have h2 := hG₀.coeFn_toLp
    have h3 : (∑ j ∈ S, c j • @fourierLp T hT 1 _ j :
          Lp ℂ 1 (@AddCircle.haarAddCircle T hT)) =ᵐ[@AddCircle.haarAddCircle T hT]
        fun x : AddCircle T ↦ ∑ j ∈ S, c j * fourier (T := T) j x := by
      classical
      induction S using Finset.induction_on with
      | empty =>
        exact Lp.coeFn_zero ℂ (1 : ℝ≥0∞) (@AddCircle.haarAddCircle T hT)
      | insert j s hj ih =>
        rw [Finset.sum_insert hj]
        have hadd := Lp.coeFn_add (c j • @fourierLp T hT 1 _ j)
          (∑ i ∈ s, c i • @fourierLp T hT 1 _ i)
        have hsmul :
            (↑(c j • @fourierLp T hT 1 _ j) : AddCircle T → ℂ) =ᵐ[@AddCircle.haarAddCircle T hT]
              fun x ↦ c j * fourier (T := T) j x := by
          filter_upwards [Lp.coeFn_smul (c j) (@fourierLp T hT 1 _ j),
            coeFn_fourierLp (T := T) 1 j] with x hx1 hx2
          rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
        filter_upwards [hadd, hsmul, ih] with x hx1 hx2 hx3
        rw [hx1, Pi.add_apply, hx2, hx3, Finset.sum_insert hj]
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  have hnorm_eq : dist G (∑ j ∈ S, c j • @fourierLp T hT 1 _ j) =
      T⁻¹ * ∫ θ in -Real.pi..Real.pi,
        ‖g θ - ∑ j ∈ S, Complex.exp ((j : ℂ) * Complex.I * θ) * c j‖ := by
    rw [dist_eq_norm, L1.norm_eq_integral_norm, integral_congr_ae (hae.mono fun x hx ↦ by rw [hx]),
      AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T (-Real.pi),
      smul_eq_mul]
    congr 1
    have hint_eq :
        ∫ a in -Real.pi..-Real.pi + T,
          ‖AddCircle.liftIoc T (-Real.pi) g (a : AddCircle T) -
            ∑ j ∈ S, c j * fourier (T := T) j (a : AddCircle T)‖ =
        ∫ θ in -Real.pi..Real.pi,
          ‖g θ - ∑ j ∈ S, Complex.exp ((j : ℂ) * Complex.I * θ) * c j‖ := by
      rw [hpiT]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
      rw [Set.uIoc_of_le (by linarith [two_pi_pos])] at hθ
      have hθ' : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + T) := by rwa [hpiT]
      rw [AddCircle.liftIoc_coe_apply hθ']
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fourier_two_pi_coe_eq, mul_comm]
    exact hint_eq
  rw [hnorm_eq, inv_mul_lt_iff₀ two_pi_pos] at hGH
  dsimp only [T] at hGH
  rw [mul_div_cancel₀ _ two_pi_pos.ne'] at hGH
  exact ⟨K, c, hGH⟩

private lemma finset_sum_matrix_apply {ι : Type*} {s t : ℕ} (S : Finset ι)
    (M : ι → Matrix (Fin s) (Fin t) ℂ) (a : Fin s) (b : Fin t) :
    (∑ j ∈ S, M j) a b = ∑ j ∈ S, M j a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj _ => simp [Finset.sum_insert hj]

/-- **Density of matrix-valued trigonometric polynomials in `L¹`**: for every
interval-integrable matrix-valued symbol `f : ℝ → Matrix (Fin s) (Fin t) ℂ` on `[-π, π]` and
every `ε > 0`, there exist `K : ℕ` and coefficients `C : ℤ → Matrix (Fin s) (Fin t) ℂ` such that
`∫_{-π}^{π} ‖f(θ) - ∑_{j=-K}^{K} e^{ijθ} C_j‖ dθ < ε`. -/
theorem exists_trigPoly_integral_norm_sub_lt {s t : ℕ}
    {f : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (C : ℤ → Matrix (Fin s) (Fin t) ℂ),
      ∫ θ in -Real.pi..Real.pi,
        ‖f θ - ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          Complex.exp ((j : ℂ) * Complex.I * θ) • C j‖ < ε := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨0, 0, ?_⟩
    have hzero : ∫ θ in -Real.pi..Real.pi,
        ‖f θ - ∑ j ∈ Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ),
          Complex.exp ((j : ℂ) * Complex.I * θ) • (0 : ℤ → Matrix (Fin 0) (Fin t) ℂ) j‖ = 0 := by
      have hfn : (fun θ : ℝ ↦
          ‖f θ - ∑ j ∈ Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ),
            Complex.exp ((j : ℂ) * Complex.I * θ) • (0 : ℤ → Matrix (Fin 0) (Fin t) ℂ) j‖) =
          fun _ ↦ 0 := funext fun θ ↦ by rw [Subsingleton.elim (f θ - _) 0, norm_zero]
      rw [hfn]; simp
    rw [hzero]; exact hε
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨0, 0, ?_⟩
    have hzero : ∫ θ in -Real.pi..Real.pi,
        ‖f θ - ∑ j ∈ Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ),
          Complex.exp ((j : ℂ) * Complex.I * θ) • (0 : ℤ → Matrix (Fin s) (Fin 0) ℂ) j‖ = 0 := by
      have hfn : (fun θ : ℝ ↦
          ‖f θ - ∑ j ∈ Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ),
            Complex.exp ((j : ℂ) * Complex.I * θ) • (0 : ℤ → Matrix (Fin s) (Fin 0) ℂ) j‖) =
          fun _ ↦ 0 := funext fun θ ↦ by rw [Subsingleton.elim (f θ - _) 0, norm_zero]
      rw [hfn]; simp
    rw [hzero]; exact hε
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  have hf_entry := intervalIntegrable_matrix_iff_entry.mp hf
  have hst_pos : (0 : ℝ) < (s : ℝ) * (t : ℝ) := by positivity
  let η : ℝ := ε / ((s : ℝ) * (t : ℝ))
  have hη : 0 < η := div_pos hε hst_pos
  choose K_ab c_ab hc_ab using fun p : Fin s × Fin t ↦
    exists_scalar_trigPoly_integral_norm_sub_lt (hf_entry p.1 p.2) hη
  let K : ℕ := Finset.univ.sup fun p : Fin s × Fin t ↦ K_ab p
  let C : ℤ → Matrix (Fin s) (Fin t) ℂ := fun j ↦
    Matrix.of fun a b ↦
      if j ∈ Finset.Icc (-(K_ab (a, b) : ℤ)) (K_ab (a, b) : ℤ) then c_ab (a, b) j else 0
  refine ⟨K, C, ?_⟩
  let P : ℝ → Matrix (Fin s) (Fin t) ℂ := fun θ ↦
    ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Complex.exp ((j : ℂ) * Complex.I * θ) • C j
  have hP_entry (θ : ℝ) (a : Fin s) (b : Fin t) :
      P θ a b = ∑ j ∈ Finset.Icc (-(K_ab (a, b) : ℤ)) (K_ab (a, b) : ℤ),
        Complex.exp ((j : ℂ) * Complex.I * θ) * c_ab (a, b) j := by
    dsimp only [P]
    rw [finset_sum_matrix_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, C, Matrix.of_apply]
    symm
    calc ∑ j ∈ Finset.Icc (-(K_ab (a, b) : ℤ)) (K_ab (a, b) : ℤ),
          Complex.exp ((j : ℂ) * Complex.I * θ) * c_ab (a, b) j
        = ∑ j ∈ Finset.Icc (-(K_ab (a, b) : ℤ)) (K_ab (a, b) : ℤ),
            Complex.exp ((j : ℂ) * Complex.I * θ) *
              if j ∈ Finset.Icc (-(K_ab (a, b) : ℤ)) (K_ab (a, b) : ℤ) then c_ab (a, b) j
              else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      _ = ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            Complex.exp ((j : ℂ) * Complex.I * θ) *
              if j ∈ Finset.Icc (-(K_ab (a, b) : ℤ)) (K_ab (a, b) : ℤ) then c_ab (a, b) j
              else 0 := by
          refine Finset.sum_subset (fun j hj ↦ ?_) (fun j _ hj ↦ by simp [hj])
          have hle : K_ab (a, b) ≤ K := Finset.le_sup (Finset.mem_univ (a, b))
          rw [Finset.mem_Icc] at hj ⊢; omega
  have hP_int : IntervalIntegrable P volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_entry (a : Fin s) (b : Fin t) :
      IntervalIntegrable (fun θ ↦ ‖f θ a b - P θ a b‖) volume (-Real.pi) Real.pi := by
    have hcont : Continuous fun θ : ℝ ↦ P θ a b := by simp_rw [hP_entry]; fun_prop
    exact ((hf_entry a b).sub (hcont.intervalIntegrable _ _)).norm
  have hint_row (a : Fin s) :
      IntervalIntegrable (fun θ ↦ ∑ b : Fin t, ‖f θ a b - P θ a b‖) volume (-Real.pi) Real.pi := by
    have hfn : (fun θ ↦ ∑ b : Fin t, ‖f θ a b - P θ a b‖) =
        ∑ b : Fin t, fun θ ↦ ‖f θ a b - P θ a b‖ := by ext θ; simp
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun b _ ↦ hint_entry a b
  have hint_dom : IntervalIntegrable
      (fun θ ↦ ∑ a : Fin s, ∑ b : Fin t, ‖f θ a b - P θ a b‖) volume (-Real.pi) Real.pi := by
    have hfn : (fun θ ↦ ∑ a : Fin s, ∑ b : Fin t, ‖f θ a b - P θ a b‖) =
        ∑ a : Fin s, fun θ ↦ ∑ b : Fin t, ‖f θ a b - P θ a b‖ := by ext θ; simp
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun a _ ↦ hint_row a
  have hmono := intervalIntegral.integral_mono_on neg_pi_le_pi (hf.sub hP_int).norm hint_dom
    fun θ _ ↦ l2_opNorm_le_sum_norm_apply (f θ - P θ)
  have hsum_int :
      ∫ θ in -Real.pi..Real.pi, ∑ a : Fin s, ∑ b : Fin t, ‖f θ a b - P θ a b‖ =
        ∑ a : Fin s, ∑ b : Fin t, ∫ θ in -Real.pi..Real.pi, ‖f θ a b - P θ a b‖ := by
    have h1 := intervalIntegral.integral_finsetSum (a := -Real.pi) (b := Real.pi)
      (s := Finset.univ) fun a _ ↦ hint_row a
    rw [h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact intervalIntegral.integral_finsetSum (a := -Real.pi) (b := Real.pi)
      (s := Finset.univ) fun b _ ↦ hint_entry a b
  have hconst : (∑ _a : Fin s, ∑ _b : Fin t, η) = (s : ℝ) * ((t : ℝ) * η) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  calc ∫ θ in -Real.pi..Real.pi, ‖f θ - P θ‖
      ≤ ∑ a : Fin s, ∑ b : Fin t, ∫ θ in -Real.pi..Real.pi, ‖f θ a b - P θ a b‖ := by
        rwa [hsum_int] at hmono
    _ < ∑ _a : Fin s, ∑ _b : Fin t, η := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ ?_
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ ?_
        simpa only [hP_entry] using hc_ab (a, b)
    _ = ε := by
        rw [hconst]
        dsimp only [η]
        rw [← mul_assoc, mul_div_cancel₀ _ hst_pos.ne']

end TrigPolyDensity

/-! ### 3. The Fasino–Tilli Zero-Distribution Theorem -/

section FasinoTilliTheorem

private lemma finrank_range_toEuclideanLin_eq_rank {m n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    Module.finrank ℂ (LinearMap.range (toEuclideanLin A)) = A.rank := by
  have hlin : toEuclideanLin A =
      (WithLp.linearEquiv 2 ℂ (m → ℂ)).symm.toLinearMap ∘ₗ
        A.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℂ (n → ℂ)).toLinearMap := by
    ext x i; simp [toLpLin_apply]
  rw [hlin, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range (WithLp.linearEquiv 2 ℂ (n → ℂ)), Submodule.map_top,
    LinearEquiv.finrank_map_eq]
  rfl

private lemma card_singularValues_ge_le_rank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) {ε : ℝ} (hε : 0 < ε) :
    (Finset.univ.filter fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
      ε ≤ (toEuclideanLin A).singularValues j).card ≤ A.rank := by
  let S := Finset.univ.filter fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
    (j : ℕ) < A.rank
  let f : S → Fin A.rank := fun j ↦ ⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩
  refine (Finset.card_le_card (fun j hj ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hpos : 0 < (toEuclideanLin A).singularValues j := hε.trans_le hj
    rwa [LinearMap.singularValues_pos_iff_lt_finrank_range,
      finrank_range_toEuclideanLin_eq_rank] at hpos :
      Finset.univ.filter (fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        ε ≤ (toEuclideanLin A).singularValues j) ⊆ S)).trans ?_
  rw [← Fintype.card_coe]
  exact (Fintype.card_le_of_injective f fun _ _ h ↦
    Subtype.ext (Fin.ext (congrArg (fun z : Fin A.rank ↦ z.val) h))).trans_eq (Fintype.card_fin _)

private lemma card_singularValues_ge_le_inv_mul_schattenNorm_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) {ε : ℝ} (hε : 0 < ε) :
    ((Finset.univ.filter fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
      ε ≤ (toEuclideanLin A).singularValues j).card : ℝ) ≤ ε⁻¹ * schattenNorm 1 A := by
  set d := min (Fintype.card m) (Fintype.card n)
  let emb : Fin d ↪ Fin (Fintype.card n) := ⟨Fin.castLE (min_le_right _ _), Fin.castLE_injective _⟩
  rw [le_inv_mul_iff₀ hε, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, schattenNorm_one]
  refine (Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      (toEuclideanLin A).singularValues_nonneg _).trans ?_)
  change ∑ x, (toEuclideanLin A).singularValues (emb x) ≤ _
  rw [← Finset.sum_map (Finset.univ : Finset (Fin d)) emb
    (fun i : Fin (Fintype.card n) ↦ (toEuclideanLin A).singularValues (i : ℕ))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
    (toEuclideanLin A).singularValues_nonneg _

private lemma singularValues_lt_of_card_filter_lt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) {ε : ℝ} {r : ℕ}
    (hr : r = (Finset.univ.filter fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
      ε ≤ (toEuclideanLin A).singularValues j).card)
    (hlt : r < min (Fintype.card m) (Fintype.card n)) :
    (toEuclideanLin A).singularValues r < ε := by
  by_contra hge; push Not at hge
  have hc := (Finset.card_le_card (fun j hj ↦ by
    simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hge.trans ((toEuclideanLin A).singularValues_antitone hj) :
      Finset.Iic (⟨r, hlt⟩ : Fin (min (Fintype.card m) (Fintype.card n))) ⊆
        Finset.univ.filter fun j ↦ ε ≤ (toEuclideanLin A).singularValues j)).trans_eq hr.symm
  simp only [Fin.card_Iic] at hc; omega

private lemma singularValues_toRectCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : ℕ) :
    ((LinearMap.toContinuousLinearMap (toEuclideanLin A)).singularValue i : ℝ) =
      (toEuclideanLin A).singularValues i := by
  simpa using ContinuousLinearMap.singularValue_eq_linearMap_singularValues
    (LinearMap.toContinuousLinearMap (toEuclideanLin A)) i

private lemma card_singularValues_add_ge_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n ℂ) (ε : ℝ) :
    (Finset.univ.filter fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
      ε ≤ (toEuclideanLin (A + B)).singularValues j).card ≤
      (Finset.univ.filter fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        ε / 2 ≤ (toEuclideanLin A).singularValues j).card +
      (Finset.univ.filter fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        ε / 2 ≤ (toEuclideanLin B).singularValues j).card := by
  set d := min (Fintype.card m) (Fintype.card n)
  set r₁ := (Finset.univ.filter fun j : Fin d ↦
    ε / 2 ≤ (toEuclideanLin A).singularValues j).card
  set r₂ := (Finset.univ.filter fun j : Fin d ↦
    ε / 2 ≤ (toEuclideanLin B).singularValues j).card
  by_cases hsum : d ≤ r₁ + r₂
  · exact (Finset.card_filter_le _ _).trans (by simpa [Finset.card_fin] using hsum)
  · push Not at hsum
    have h1 := singularValues_lt_of_card_filter_lt A rfl
      (lt_of_le_of_lt (Nat.le_add_right _ _) hsum)
    have h2 := singularValues_lt_of_card_filter_lt B rfl
      (lt_of_le_of_lt (Nat.le_add_left _ _) hsum)
    have hadd : ((LinearMap.toContinuousLinearMap (toEuclideanLin (A + B))).singularValue
          (r₁ + r₂) : ℝ) ≤
        ((LinearMap.toContinuousLinearMap (toEuclideanLin A)).singularValue r₁ : ℝ) +
          ((LinearMap.toContinuousLinearMap (toEuclideanLin B)).singularValue r₂ : ℝ) := by
      have hlin : LinearMap.toContinuousLinearMap (toEuclideanLin (A + B)) =
          LinearMap.toContinuousLinearMap (toEuclideanLin A) +
            LinearMap.toContinuousLinearMap (toEuclideanLin B) := by
        ext x; simp
      rw [hlin]
      exact_mod_cast (LinearMap.toContinuousLinearMap (toEuclideanLin A)).singularValue_add_index_le
        (LinearMap.toContinuousLinearMap (toEuclideanLin B)) r₁ r₂
    rw [singularValues_toRectCLM, singularValues_toRectCLM, singularValues_toRectCLM] at hadd
    have hlt : (toEuclideanLin (A + B)).singularValues (r₁ + r₂) < ε := by linarith
    let S := Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < r₁ + r₂
    let f : S → Fin (r₁ + r₂) := fun j ↦ ⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩
    refine (Finset.card_le_card (fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hnot; push Not at hnot
      linarith [hlt, (toEuclideanLin (A + B)).singularValues_antitone hnot] :
        Finset.univ.filter (fun j : Fin d ↦
          ε ≤ (toEuclideanLin (A + B)).singularValues j) ⊆ S)).trans ?_
    rw [← Fintype.card_coe]
    exact (Fintype.card_le_of_injective f fun _ _ h ↦
      Subtype.ext (Fin.ext (congrArg (fun z : Fin (r₁ + r₂) ↦ z.val) h))).trans_eq
        (Fintype.card_fin _)

/-- **Fasino–Tilli theorem (`d = 1`)**: for any block dimensions `s, t ≥ 1` and any
interval-integrable matrix-valued symbol `f : ℝ → Matrix (Fin s) (Fin t) ℂ` on `[-π, π]`,
the sequence of square block Hankel matrices `n ↦ blockHankelSymbol n n f` is
zero-distributed (`PaperLib.Matrix.IsWeylZeroDistributed`). -/
theorem isWeylZeroDistributed_blockHankelSymbol {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    {f : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    IsWeylZeroDistributed (fun n ↦ blockHankelSymbol n n f) := by
  let m₀ : ℕ := min s t
  have hm₀ : 0 < m₀ := lt_min hs ht
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  have hm₀_ge_one : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hcard (n : ℕ) :
      min (Fintype.card (Fin n × Fin s)) (Fintype.card (Fin n × Fin t)) = n * m₀ := by
    simp only [Fintype.card_prod, Fintype.card_fin, m₀]
    exact (mul_min_of_nonneg s t (Nat.zero_le n)).symm
  refine ⟨?_, fun ε hε ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  · simp_rw [hcard]
    exact tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hm₀) tendsto_id
  · let η : ℝ := (2 * Real.pi) * (ε * δ / (4 * (m₀ : ℝ)))
    have hη : 0 < η := mul_pos two_pi_pos (div_pos (mul_pos hε hδ) (by positivity))
    obtain ⟨K, C, htrig⟩ := exists_trigPoly_integral_norm_sub_lt hf hη
    let P : ℝ → Matrix (Fin s) (Fin t) ℂ := fun θ ↦
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Complex.exp ((j : ℂ) * Complex.I * θ) • C j
    have hP_int : IntervalIntegrable P volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hsub_int : IntervalIntegrable (f - P) volume (-Real.pi) Real.pi := hf.sub hP_int
    refine ⟨max 1 (Nat.ceil (2 * (K : ℝ) / δ) + 1), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans_le hn1)
    have hsplit : blockHankelSymbol n n f =
        blockHankelSymbol n n P + blockHankelSymbol n n (f - P) := by
      rw [← blockHankelSymbol_add n n hP_int hsub_int, add_sub_cancel]
    have hsch_rem : schattenNorm 1 (blockHankelSymbol n n (f - P)) ≤
        (n : ℝ) * (ε * δ / 4) := by
      have h1 := schattenNorm_one_blockHankelSymbol_le n hsub_int
      have h2 : (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖(f - P) θ‖ ≤
          ε * δ / (4 * (m₀ : ℝ)) := by
        rw [inv_mul_le_iff₀ two_pi_pos]
        exact htrig.le
      calc schattenNorm 1 (blockHankelSymbol n n (f - P))
          ≤ (n : ℝ) * (m₀ : ℝ) * ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖(f - P) θ‖) := h1
        _ ≤ (n : ℝ) * (m₀ : ℝ) * (ε * δ / (4 * (m₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (n : ℝ) * (ε * δ / 4) := by
            have hm₀_ne : (m₀ : ℝ) ≠ 0 := hm₀_pos.ne'
            field_simp [hm₀_ne]
    set d := min (Fintype.card (Fin n × Fin s)) (Fintype.card (Fin n × Fin t))
    have hd_eq : (d : ℝ) = (n : ℝ) * (m₀ : ℝ) := by
      rw [show d = n * m₀ from hcard n, Nat.cast_mul]
    have hd_pos : (0 : ℝ) < d := by rw [hd_eq]; positivity
    have hcard_add := card_singularValues_add_ge_le
      (blockHankelSymbol n n P) (blockHankelSymbol n n (f - P)) ε
    have hrk_P : ((Finset.univ.filter fun j : Fin d ↦
        ε / 2 ≤ (toEuclideanLin (blockHankelSymbol n n P)).singularValues j).card : ℝ) ≤
        (K : ℝ) * (m₀ : ℝ) := by
      have hle : (Finset.univ.filter fun j : Fin d ↦
          ε / 2 ≤ (toEuclideanLin (blockHankelSymbol n n P)).singularValues j).card ≤ K * m₀ :=
        (card_singularValues_ge_le_rank (blockHankelSymbol n n P) (half_pos hε)).trans
          (rank_blockHankelSymbol_trig_le n n K C)
      exact_mod_cast hle
    have hsch_B : ((Finset.univ.filter fun j : Fin d ↦
        ε / 2 ≤ (toEuclideanLin (blockHankelSymbol n n (f - P))).singularValues j).card : ℝ) ≤
        (n : ℝ) * (δ / 2) := by
      have h1 := card_singularValues_ge_le_inv_mul_schattenNorm_one
        (blockHankelSymbol n n (f - P)) (half_pos hε)
      calc _ ≤ (ε / 2)⁻¹ * schattenNorm 1 (blockHankelSymbol n n (f - P)) := h1
        _ ≤ (ε / 2)⁻¹ * ((n : ℝ) * (ε * δ / 4)) :=
            mul_le_mul_of_nonneg_left hsch_rem (by positivity)
        _ = (n : ℝ) * (δ / 2) := by field_simp [hε.ne']; norm_num
    have hK_lt : (K : ℝ) / (n : ℝ) < δ / 2 := by
      have hn_gt : 2 * (K : ℝ) / δ < (n : ℝ) := by
        have hceil : (Nat.ceil (2 * (K : ℝ) / δ) + 1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_max_right _ _).trans hn
        linarith [Nat.le_ceil (2 * (K : ℝ) / δ)]
      rw [div_lt_iff₀ hn_pos]
      have hmul := (div_lt_iff₀ hδ).mp hn_gt
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    dsimp only
    simp only [hsplit]
    calc ((d : ℝ)⁻¹ *
            ((Finset.univ.filter fun j : Fin d ↦
              ε ≤ (toEuclideanLin (blockHankelSymbol n n P +
                blockHankelSymbol n n (f - P))).singularValues j).card : ℝ))
        ≤ (d : ℝ)⁻¹ * ((K : ℝ) * (m₀ : ℝ) + (n : ℝ) * (δ / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd_pos.le)
          have hcast : ((Finset.univ.filter fun j : Fin d ↦
              ε ≤ (toEuclideanLin (blockHankelSymbol n n P +
                blockHankelSymbol n n (f - P))).singularValues j).card : ℝ) ≤
              ((Finset.univ.filter fun j : Fin d ↦
                ε / 2 ≤ (toEuclideanLin (blockHankelSymbol n n P)).singularValues j).card : ℝ) +
              ((Finset.univ.filter fun j : Fin d ↦
                ε / 2 ≤ (toEuclideanLin (blockHankelSymbol n n (f - P))).singularValues j).card :
                ℝ) := by exact_mod_cast hcard_add
          linarith
      _ = ((n : ℝ) * (m₀ : ℝ))⁻¹ * ((K : ℝ) * (m₀ : ℝ)) +
            ((n : ℝ) * (m₀ : ℝ))⁻¹ * ((n : ℝ) * (δ / 2)) := by
          rw [hd_eq, mul_add]
      _ ≤ (K : ℝ) / (n : ℝ) + δ / 2 := by
          have hm₀_ne : (m₀ : ℝ) ≠ 0 := hm₀_pos.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          have hterm1 : ((n : ℝ) * (m₀ : ℝ))⁻¹ * ((K : ℝ) * (m₀ : ℝ)) = (K : ℝ) / (n : ℝ) := by
            field_simp [hm₀_ne, hn_ne]
          have hterm2 : ((n : ℝ) * (m₀ : ℝ))⁻¹ * ((n : ℝ) * (δ / 2)) ≤ δ / 2 := by
            have heq : ((n : ℝ) * (m₀ : ℝ))⁻¹ * ((n : ℝ) * (δ / 2)) = (m₀ : ℝ)⁻¹ * (δ / 2) := by
              field_simp [hm₀_ne, hn_ne]
            rw [heq]
            calc (m₀ : ℝ)⁻¹ * (δ / 2) ≤ 1 * (δ / 2) :=
                  mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hm₀_ge_one) (by positivity)
              _ = δ / 2 := one_mul _
          linarith
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := add_halves δ

/-- **Fasino–Tilli theorem for the reversed symbol**: if `f : ℝ → Matrix (Fin s) (Fin t) ℂ` is
interval-integrable on `[-π, π]` with `s, t ≥ 1`, then `n ↦ blockHankelSymbol n n (symbolReverse f)`
is also zero-distributed. -/
theorem isWeylZeroDistributed_blockHankelSymbol_symbolReverse {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    {f : ℝ → Matrix (Fin s) (Fin t) ℂ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    IsWeylZeroDistributed (fun n ↦ blockHankelSymbol n n (symbolReverse f)) :=
  isWeylZeroDistributed_blockHankelSymbol hs ht ((intervalIntegrable_symbolReverse_iff f).mpr hf)

end FasinoTilliTheorem

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Concrete non-Hermitian `2 × 2` continuous matrix-valued symbol
`θ ↦ [[|θ|, e^{iθ}], [1, |θ|]]` used as a non-trigonometric-polynomial witness for the
Fasino–Tilli theorem. -/
@[expose] def fasinoTilliWitnessSymbol (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦
    if a = b then ((|θ| : ℝ) : ℂ) else if a = 0 then Complex.exp (Complex.I * θ) else 1

/-- Definitional expansion of `Matrix.fasinoTilliWitnessSymbol`. -/
theorem fasinoTilliWitnessSymbol_def (θ : ℝ) :
    fasinoTilliWitnessSymbol θ =
      Matrix.of fun a b ↦
        if a = b then ((|θ| : ℝ) : ℂ) else if a = 0 then Complex.exp (Complex.I * θ) else 1 := rfl

/-- Entry formula for `Matrix.fasinoTilliWitnessSymbol`. -/
@[simp, grind =]
theorem fasinoTilliWitnessSymbol_apply (θ : ℝ) (a b : Fin 2) :
    fasinoTilliWitnessSymbol θ a b =
      if a = b then ((|θ| : ℝ) : ℂ) else if a = 0 then Complex.exp (Complex.I * θ) else 1 := rfl

/-- Non-vacuity witness: `n ↦ blockHankelSymbol n n fasinoTilliWitnessSymbol` is zero-distributed
while its leading `1 × 1` block Hankel matrix has nonzero `(0, 0), (0, 1)` entry `1`. -/
theorem isWeylZeroDistributed_fasinoTilliWitnessSymbol :
    IsWeylZeroDistributed (fun n ↦ blockHankelSymbol n n fasinoTilliWitnessSymbol) ∧
      blockHankelSymbol 1 1 fasinoTilliWitnessSymbol (0, 0) (0, 1) = 1 := by
  have hint : IntervalIntegrable fasinoTilliWitnessSymbol volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_matrix_iff_entry]
    intro a b
    simp only [fasinoTilliWitnessSymbol_apply]
    split_ifs <;> exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hentry : blockHankelSymbol 1 1 fasinoTilliWitnessSymbol (0, 0) (0, 1) = 1 := by
    rw [blockHankelSymbol_apply, fourierCoeffMat_apply]
    have hfun : (fun θ : ℝ ↦ fasinoTilliWitnessSymbol θ 0 1) =
        fun θ : ℝ ↦
          (Complex.exp (((1 : ℤ) : ℂ) * Complex.I * θ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 := by
      ext θ; simp
    rw [hfun, ← fourierCoeffMat_apply, fourierCoeffMat_exp_smul]
    simp
  exact ⟨isWeylZeroDistributed_blockHankelSymbol zero_lt_two zero_lt_two hint, hentry⟩

end Witnesses

end Matrix
