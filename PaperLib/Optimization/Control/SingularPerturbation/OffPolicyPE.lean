/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Optimization.Control.SingularPerturbation.KleinmanIteration
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kronecker Off-Policy Kleinman Regression and Persistence of Excitation

This module formalizes Kronecker-vectorized model-free off-policy evaluation and policy-improvement
identities for primal and terminal Kleinman–Newton sequences, the sharp symmetric-tensor
persistence-of-excitation (PE) rank bound `|n|(|n|+1)/2 + |m||n|`, unique recovery of
`(P_k, K_{k+1})` and `(P_b^k, K_b^{k+1})` under full PE rank, perturbed-trajectory off-policy
defect identities, and concrete `Fin 1` and `Fin 2` witnesses over `ℝ`:

1. **Kronecker vectorization and model-free off-policy identities**:
   - Quadratic and bilinear vectorization identities (`Matrix.dotProduct_mulVec_eq_vec_dotProduct`,
     `Matrix.dotProduct_mul_mulVec_eq_kronecker_vecMul`, `Matrix.offPolicy_bilinear_kronecker`).
   - Along-trajectory differential and interval-integral identities independent of `A` and `B`
     (`Matrix.hasDerivAt_offPolicy_quadForm`, `Matrix.hasDerivAt_offPolicy_quadForm_kronecker`,
     `Matrix.hasDerivAt_kleinman_offPolicy`, `Matrix.hasDerivAt_antiKleinman_offPolicy`,
     `Matrix.intervalIntegral_offPolicy_quadForm`, `Matrix.intervalIntegral_kleinman_offPolicy`,
     `Matrix.intervalIntegral_antiKleinman_offPolicy`, plus perturbed-dynamics defect
     `Matrix.intervalIntegral_offPolicy_quadForm_perturbed`).
2. **Persistence-of-excitation data matrices, rank bound, and unique recovery**:
   - Data matrices `Matrix.offPolicyStateDiffMatrix`, `Matrix.offPolicyStateQuadMatrix`,
     `Matrix.offPolicyStateInputMatrix`, and regression matrix `Matrix.offPolicyCoeffMatrix`.
   - Exact linear equations for primal and terminal Kleinman iterates
     (`Matrix.offPolicyCoeffMatrix_mulVec_eq`, `Matrix.offPolicyCoeffMatrix_mulVec_kleinman`,
     `Matrix.offPolicyCoeffMatrix_mulVec_antiKleinman`).
   - Sharp symmetric-tensor rank upper bounds (`Matrix.rank_fromCols_offPolicyStateQuadMatrix_le`,
     `Matrix.rank_fromCols_offPolicyStateQuadMatrix_zero_le`) and unique recovery under full PE rank
     (`Matrix.eq_of_offPolicyCoeffMatrix_mulVec_eq`,
     `Matrix.eq_kleinman_of_offPolicyCoeffMatrix_mulVec_eq`,
     `Matrix.eq_antiKleinman_of_offPolicyCoeffMatrix_mulVec_eq`).
3. **Concrete `Fin 1` and `Fin 2` witnesses**:
   - Full PE rank attainment, zero-input rank deficiency, and exact recovery of both primal and
     terminal Kleinman iterates on `Fin 1`
     (`Matrix.offPolicy_recovery_and_pe_rank_fin_one_witness`), and full 5-dimensional PE rank
     attainment vs zero-input rank deficiency on `Fin 2`
     (`Matrix.offPolicy_pe_rank_fin_two_witness`).

## Main declarations

- `Matrix.dotProduct_mulVec_eq_vec_dotProduct`,
  `Matrix.dotProduct_mul_mulVec_eq_kronecker_vecMul`, `Matrix.offPolicy_bilinear_kronecker`,
  `Matrix.hasDerivAt_offPolicy_quadForm`, `Matrix.hasDerivAt_offPolicy_quadForm_kronecker`,
  `Matrix.hasDerivAt_kleinman_offPolicy`, `Matrix.hasDerivAt_antiKleinman_offPolicy`,
  `Matrix.intervalIntegral_offPolicy_quadForm`,
  `Matrix.intervalIntegral_offPolicy_quadForm_perturbed`,
  `Matrix.intervalIntegral_kleinman_offPolicy`, `Matrix.intervalIntegral_antiKleinman_offPolicy`.
- `Matrix.offPolicyStateDiffMatrix`, `Matrix.offPolicyStateDiffMatrix_def`,
  `Matrix.offPolicyStateDiffMatrix_apply`, `Matrix.offPolicyStateQuadMatrix`,
  `Matrix.offPolicyStateQuadMatrix_def`, `Matrix.offPolicyStateQuadMatrix_apply`,
  `Matrix.offPolicyStateQuadMatrix_swap`, `Matrix.offPolicyStateInputMatrix`,
  `Matrix.offPolicyStateInputMatrix_def`, `Matrix.offPolicyStateInputMatrix_apply`,
  `Matrix.offPolicyStateInputMatrix_zero`, `Matrix.offPolicyCoeffMatrix`,
  `Matrix.offPolicyCoeffMatrix_def`, `Matrix.offPolicyCoeffMatrix_apply_inl`,
  `Matrix.offPolicyCoeffMatrix_apply_inr`.
- `Matrix.offPolicyCoeffMatrix_mulVec_eq`, `Matrix.offPolicyCoeffMatrix_mulVec_kleinman`,
  `Matrix.offPolicyCoeffMatrix_mulVec_antiKleinman`,
  `Matrix.rank_fromCols_offPolicyStateQuadMatrix_le`,
  `Matrix.rank_fromCols_offPolicyStateQuadMatrix_zero_le`,
  `Matrix.eq_of_offPolicyCoeffMatrix_mulVec_eq`,
  `Matrix.eq_kleinman_of_offPolicyCoeffMatrix_mulVec_eq`,
  `Matrix.eq_antiKleinman_of_offPolicyCoeffMatrix_mulVec_eq`.
- `Matrix.offPolicy_recovery_and_pe_rank_fin_one_witness`,
  `Matrix.offPolicy_pe_rank_fin_two_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Kronecker Matrix MatrixOrder Topology

namespace Matrix

section PrivateHelpers

variable {n m p : Type*}

private lemma matrix_isSymm_neg {A : Matrix n n ℝ} : (-A).IsSymm ↔ A.IsSymm := by
  simp [IsSymm]

private lemma dotProduct_mulVec_symm [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct [Fintype n] [Fintype m] (M : Matrix n m ℝ) (x : n → ℝ)
    (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma mulVec_dotProduct_mulVec [Fintype n] [Fintype m] [Fintype p] (A : Matrix m n ℝ)
    (B : Matrix m p ℝ) (x : n → ℝ) (y : p → ℝ) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  calc (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = (Aᵀ)ᵀ *ᵥ x ⬝ᵥ (B *ᵥ y) := by rw [transpose_transpose]
    _ = x ⬝ᵥ (Aᵀ *ᵥ (B *ᵥ y)) := transpose_mulVec_dotProduct Aᵀ x (B *ᵥ y)
    _ = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by rw [mulVec_mulVec]

private lemma hasDerivAt_quadForm_const [Fintype n] {z : ℝ → n → ℝ} {dz : n → ℝ}
    {P : Matrix n n ℝ} {t : ℝ} (hPsymm : P.IsSymm) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun τ ↦ z τ ⬝ᵥ (P *ᵥ z τ)) (2 * (dz ⬝ᵥ (P *ᵥ z t))) t := by
  have hPz : HasDerivAt (fun τ ↦ P *ᵥ z τ) (P *ᵥ dz) t := hasDerivAt_pi.mpr fun i ↦ by
    simpa only [mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp hz j).const_mul (P i j)
  have hdot : HasDerivAt (fun τ ↦ z τ ⬝ᵥ (P *ᵥ z τ))
      (dz ⬝ᵥ (P *ᵥ z t) + z t ⬝ᵥ (P *ᵥ dz)) t := by
    simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hz i).mul (hasDerivAt_pi.mp hPz i)
  convert hdot using 1; rw [dotProduct_mulVec_symm hPsymm (z t) dz]; ring

private lemma careGain_mul_left [Fintype n] [Fintype m] [DecidableEq m] {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.PosDef) (P : Matrix n n ℝ) : R * careGain B R P = Bᵀ * P := by
  rw [careGain_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit), Matrix.one_mul]

private lemma continuousOn_of_hasDerivAt_uIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {a b : ℝ} (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t) :
    ContinuousOn f (uIcc a b) :=
  fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt

private lemma intervalIntegrable_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    have hhead := hf i (Finset.mem_insert_self i s)
    have htail := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using hhead.add htail

private lemma intervalIntegrable_state_prod {x : ℝ → n → ℝ} {a b : ℝ}
    (hx_cont : ContinuousOn x (uIcc a b)) (i j : n) :
    IntervalIntegrable (fun t ↦ x t i * x t j) volume a b :=
  (((continuous_apply i).comp_continuousOn hx_cont).mul
    ((continuous_apply j).comp_continuousOn hx_cont)).intervalIntegrable

private lemma intervalIntegrable_state_input_prod [Fintype m] {x : ℝ → n → ℝ}
    {u₀ : ℝ → m → ℝ} {a b : ℝ} (hx_cont : ContinuousOn x (uIcc a b))
    (hu₀ : IntervalIntegrable u₀ volume a b) (i : n) (j : m) :
    IntervalIntegrable (fun t ↦ x t i * u₀ t j) volume a b :=
  (intervalIntegrable_iff.mpr
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) j).integrable_comp
      hu₀.def')).continuousOn_mul ((continuous_apply i).comp_continuousOn hx_cont)

private lemma intervalIntegrable_dotProduct_mulVec [Fintype n] {x : ℝ → n → ℝ} {a b : ℝ}
    (hx_cont : ContinuousOn x (uIcc a b)) (M : Matrix n n ℝ) :
    IntervalIntegrable (fun t ↦ x t ⬝ᵥ (M *ᵥ x t)) volume a b := by
  classical
  have heq : (fun t ↦ x t ⬝ᵥ (M *ᵥ x t)) =
      fun t ↦ ∑ i : n, ∑ j : n, M i j * (x t i * x t j) := by
    ext t; simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]; exact intervalIntegrable_sum_apply Finset.univ _ fun i _ ↦
    intervalIntegrable_sum_apply Finset.univ _ fun j _ ↦
      (intervalIntegrable_state_prod hx_cont i j).const_mul (M i j)

private lemma intervalIntegrable_coupled_bilinear [Fintype n] [Fintype m] {x : ℝ → n → ℝ}
    {u₀ : ℝ → m → ℝ} {a b : ℝ} (hx_cont : ContinuousOn x (uIcc a b))
    (hu₀ : IntervalIntegrable u₀ volume a b) (K : Matrix m n ℝ) (M : Matrix m n ℝ) :
    IntervalIntegrable (fun t ↦ (u₀ t + K *ᵥ x t) ⬝ᵥ (M *ᵥ x t)) volume a b := by
  classical
  have heq : (fun t ↦ (u₀ t + K *ᵥ x t) ⬝ᵥ (M *ᵥ x t)) =
      fun t ↦ x t ⬝ᵥ ((Kᵀ * M) *ᵥ x t) + ∑ j : m, ∑ i : n, M j i * (x t i * u₀ t j) := by
    ext t; rw [add_dotProduct, add_comm, mulVec_dotProduct_mulVec]
    congr 1; simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]; exact (intervalIntegrable_dotProduct_mulVec hx_cont (Kᵀ * M)).add
    (intervalIntegrable_sum_apply Finset.univ _ fun j _ ↦
      intervalIntegrable_sum_apply Finset.univ _ fun i _ ↦
        (intervalIntegrable_state_input_prod hx_cont hu₀ i j).const_mul (M j i))

end PrivateHelpers

/-! ### 1. Kronecker Vectorization and Model-Free Off-Policy Identities -/

section KroneckerOffPolicy

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Quadratic-form Kronecker vectorization identity**:
`x ⬝ᵥ (M *ᵥ x) = (fun ij : n × n ↦ x ij.1 * x ij.2) ⬝ᵥ M.vec`. -/
theorem dotProduct_mulVec_eq_vec_dotProduct {R : Type*} [CommSemiring R] (x : n → R)
    (M : Matrix n n R) : x ⬝ᵥ (M *ᵥ x) = (fun ij : n × n ↦ x ij.1 * x ij.2) ⬝ᵥ M.vec := by
  simp only [dotProduct, mulVec, vec, ← Finset.univ_product_univ, Finset.sum_product,
    Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Bilinear Kronecker vectorization identity**:
`v ⬝ᵥ (R *ᵥ (K *ᵥ x)) = (Matrix.vecMul (fun jl : n × m ↦ x jl.1 * v jl.2) (1 ⊗ₖ R)) ⬝ᵥ K.vec`. -/
theorem dotProduct_mul_mulVec_eq_kronecker_vecMul [DecidableEq n] (v : m → ℝ) (R : Matrix m m ℝ)
    (K : Matrix m n ℝ) (x : n → ℝ) :
    v ⬝ᵥ (R *ᵥ (K *ᵥ x)) =
      (Matrix.vecMul (fun jl : n × m ↦ x jl.1 * v jl.2) ((1 : Matrix n n ℝ) ⊗ₖ R)) ⬝ᵥ K.vec := by
  simp only [dotProduct, vecMul, mulVec, vec, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (j' : n) _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (l' : m) _ ↦ ?_
  have hcollapse :
      (∑ j : n, ∑ l : m, x j * v l * ((if j = j' then (1 : ℝ) else 0) * R l l') * K l' j') =
        ∑ l : m, x j' * v l * R l l' * K l' j' := by
    refine (Finset.sum_eq_single j' (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ j')).elim)).trans
      ?_
    · exact Finset.sum_eq_zero fun l _ ↦ by
        split_ifs with h
        · exact (hj h).elim
        · simp
    · exact Finset.sum_congr rfl fun l _ ↦ by simp
  rw [hcollapse]; exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma vecMul_kronecker_transpose_mul [DecidableEq n] (K : Matrix m n ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) :
    Matrix.vecMul (fun ij : n × n ↦ x ij.1 * x ij.2) ((1 : Matrix n n ℝ) ⊗ₖ (Kᵀ * R)) =
      Matrix.vecMul (fun jl : n × m ↦ x jl.1 * (K *ᵥ x) jl.2) ((1 : Matrix n n ℝ) ⊗ₖ R) := by
  have hkron : (1 : Matrix n n ℝ) ⊗ₖ (Kᵀ * R) =
      ((1 : Matrix n n ℝ) ⊗ₖ Kᵀ) * ((1 : Matrix n n ℝ) ⊗ₖ R) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hstep : Matrix.vecMul (fun ij : n × n ↦ x ij.1 * x ij.2) ((1 : Matrix n n ℝ) ⊗ₖ Kᵀ) =
      fun jl : n × m ↦ x jl.1 * (K *ᵥ x) jl.2 := by
    ext ⟨j', l'⟩
    simp only [vecMul, dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply,
      Matrix.one_apply, transpose_apply, Finset.mul_sum]
    refine (Finset.sum_eq_single j' (fun i _ hi ↦ ?_) (fun h ↦ (h (Finset.mem_univ j')).elim)).trans
      ?_
    · exact Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with h
        · exact (hi h).elim
        · simp
    · exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
  rw [hkron, ← Matrix.vecMul_vecMul, hstep]

/-- **Model-free off-policy Kronecker bilinear identity**. -/
theorem offPolicy_bilinear_kronecker [DecidableEq n] (u₀ : m → ℝ) (K_k K_next : Matrix m n ℝ)
    (R : Matrix m m ℝ) (x : n → ℝ) :
    (u₀ + K_k *ᵥ x) ⬝ᵥ (R *ᵥ (K_next *ᵥ x)) =
      (Matrix.vecMul (fun ij : n × n ↦ x ij.1 * x ij.2) ((1 : Matrix n n ℝ) ⊗ₖ (K_kᵀ * R)) +
        Matrix.vecMul (fun jl : n × m ↦ x jl.1 * u₀ jl.2) ((1 : Matrix n n ℝ) ⊗ₖ R)) ⬝ᵥ
        K_next.vec := by
  rw [add_dotProduct, add_comm (u₀ ⬝ᵥ _),
    dotProduct_mul_mulVec_eq_kronecker_vecMul (K_k *ᵥ x) R K_next x,
    dotProduct_mul_mulVec_eq_kronecker_vecMul u₀ R K_next x,
    ← vecMul_kronecker_transpose_mul K_k R x, add_dotProduct]

private lemma quadForm_deriv_split (A : Matrix n n ℝ) (B : Matrix n m ℝ) {P : Matrix n n ℝ}
    (hP : P.IsSymm) (K : Matrix m n ℝ) (x : n → ℝ) (u₀ : m → ℝ) :
    2 * ((A *ᵥ x + B *ᵥ u₀) ⬝ᵥ (P *ᵥ x)) =
      x ⬝ᵥ (((A - B * K)ᵀ * P + P * (A - B * K)) *ᵥ x) +
        2 * ((u₀ + K *ᵥ x) ⬝ᵥ ((Bᵀ * P) *ᵥ x)) := by
  have hsplit : A *ᵥ x + B *ᵥ u₀ = (A - B * K) *ᵥ x + B *ᵥ (u₀ + K *ᵥ x) := by
    rw [sub_mulVec, mulVec_add, mulVec_mulVec]; abel
  rw [hsplit, add_dotProduct]
  have h1 : ((A - B * K) *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (((A - B * K)ᵀ * P) *ᵥ x) := by
    calc ((A - B * K) *ᵥ x) ⬝ᵥ (P *ᵥ x) = ((A - B * K)ᵀ)ᵀ *ᵥ x ⬝ᵥ (P *ᵥ x) := by
          rw [transpose_transpose]
      _ = x ⬝ᵥ (((A - B * K)ᵀ * P) *ᵥ x) := by rw [transpose_mulVec_dotProduct, mulVec_mulVec]
  have h2 : ((A - B * K) *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ ((P * (A - B * K)) *ᵥ x) := by
    rw [dotProduct_mulVec_symm hP, mulVec_mulVec]
  have h3 : (B *ᵥ (u₀ + K *ᵥ x)) ⬝ᵥ (P *ᵥ x) = (u₀ + K *ᵥ x) ⬝ᵥ ((Bᵀ * P) *ᵥ x) := by
    calc (B *ᵥ (u₀ + K *ᵥ x)) ⬝ᵥ (P *ᵥ x) = (Bᵀ)ᵀ *ᵥ (u₀ + K *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
          rw [transpose_transpose]
      _ = (u₀ + K *ᵥ x) ⬝ᵥ ((Bᵀ * P) *ᵥ x) := by rw [transpose_mulVec_dotProduct, mulVec_mulVec]
  rw [h3, add_mulVec, dotProduct_add, ← h1, ← h2]; ring

/-- **General model-free off-policy differential identity** along `x' t = A *ᵥ x t + B *ᵥ u₀ t`. -/
theorem hasDerivAt_offPolicy_quadForm {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {K K_next : Matrix m n ℝ} {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t) (hP : P.IsSymm)
    (hlyap : (A - B * K)ᵀ * P + P * (A - B * K) + Q + Kᵀ * R * K = 0)
    (hKnext : R * K_next = Bᵀ * P) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ))
      (-(x t ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t)) +
        2 * ((u₀ t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (K_next *ᵥ x t)))) t := by
  refine (hasDerivAt_quadForm_const hP hx).congr_deriv ?_
  rw [quadForm_deriv_split A B hP K (x t) (u₀ t)]
  have hlyap' : (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hlyap)
  rw [hlyap', neg_mulVec, dotProduct_neg, ← hKnext, mulVec_mulVec]

/-- **Kronecker-vectorized off-policy differential identity** along
`x' t = A *ᵥ x t + B *ᵥ u₀ t`. -/
theorem hasDerivAt_offPolicy_quadForm_kronecker [DecidableEq n] {A P Q : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K K_next : Matrix m n ℝ} {x : ℝ → n → ℝ}
    {u₀ : ℝ → m → ℝ} {t : ℝ} (hx : HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t) (hP : P.IsSymm)
    (hlyap : (A - B * K)ᵀ * P + P * (A - B * K) + Q + Kᵀ * R * K = 0)
    (hKnext : R * K_next = Bᵀ * P) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ))
      (-((fun ij : n × n ↦ x t ij.1 * x t ij.2) ⬝ᵥ (Q + Kᵀ * R * K).vec) +
        2 * ((Matrix.vecMul (fun ij : n × n ↦ x t ij.1 * x t ij.2)
              ((1 : Matrix n n ℝ) ⊗ₖ (Kᵀ * R)) +
            Matrix.vecMul (fun jl : n × m ↦ x t jl.1 * u₀ t jl.2) ((1 : Matrix n n ℝ) ⊗ₖ R)) ⬝ᵥ
          K_next.vec)) t := by
  refine (hasDerivAt_offPolicy_quadForm hx hP hlyap hKnext).congr_deriv ?_
  rw [dotProduct_mulVec_eq_vec_dotProduct (x t) (Q + Kᵀ * R * K),
    offPolicy_bilinear_kronecker (u₀ t) K K_next R (x t)]

/-- **Primal Kleinman–Newton off-policy differential identity** for `(P_k, K_{k+1})`. -/
theorem hasDerivAt_kleinman_offPolicy [DecidableEq n] [DecidableEq m] {A Q : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable)
    (k : ℕ) {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ (kleinmanPSeq A B Q R K₀ k *ᵥ x τ))
      (-(x t ⬝ᵥ ((Q + (kleinmanKSeq A B Q R K₀ k)ᵀ * R * kleinmanKSeq A B Q R K₀ k) *ᵥ x t)) +
        2 * ((u₀ t + kleinmanKSeq A B Q R K₀ k *ᵥ x t) ⬝ᵥ
          (R *ᵥ (kleinmanKSeq A B Q R K₀ (k + 1) *ᵥ x t)))) t :=
  hasDerivAt_offPolicy_quadForm hx (posDef_kleinmanPSeq hQ hR hobs hK₀ k).isHermitian.isSymm
    (kleinman_lyapunov_eq hQ hR hobs hK₀ k)
    (by rw [kleinmanKSeq_succ, careGain_mul_left hR])

/-- **Terminal Kleinman–Newton off-policy differential identity** for `(P_b^k, K_b^{k+1})`. -/
theorem hasDerivAt_antiKleinman_offPolicy [DecidableEq n] [DecidableEq m] {A Q : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (-(A - B * K₀)).IsHurwitzStable)
    (k : ℕ) {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ (antiKleinmanPSeq A B Q R K₀ k *ᵥ x τ))
      (-(x t ⬝ᵥ ((Q + (antiKleinmanKSeq A B Q R K₀ k)ᵀ * R *
            antiKleinmanKSeq A B Q R K₀ k) *ᵥ x t)) +
        2 * ((u₀ t + antiKleinmanKSeq A B Q R K₀ k *ᵥ x t) ⬝ᵥ
          (R *ᵥ (antiKleinmanKSeq A B Q R K₀ (k + 1) *ᵥ x t)))) t :=
  hasDerivAt_offPolicy_quadForm hx
    (matrix_isSymm_neg.mp (posDef_neg_antiKleinmanPSeq hQ hR hobs hK₀ k).isHermitian.isSymm)
    (antiKleinman_lyapunov_eq hQ hR hobs hK₀ k)
    (by rw [antiKleinmanKSeq_succ, careGain_mul_left hR])

/-- **General model-free off-policy interval-integral identity** on `[a, b]`. -/
theorem intervalIntegral_offPolicy_quadForm {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {K K_next : Matrix m n ℝ} {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ} {a b : ℝ}
    (hx : ∀ t ∈ uIcc a b, HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t)
    (hu₀ : IntervalIntegrable u₀ volume a b) (hP : P.IsSymm)
    (hlyap : (A - B * K)ᵀ * P + P * (A - B * K) + Q + Kᵀ * R * K = 0)
    (hKnext : R * K_next = Bᵀ * P) :
    x b ⬝ᵥ (P *ᵥ x b) - x a ⬝ᵥ (P *ᵥ x a) -
        2 * ∫ t in a..b, (u₀ t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (K_next *ᵥ x t)) =
      -∫ t in a..b, x t ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t) := by
  have hx_cont : ContinuousOn x (uIcc a b) := continuousOn_of_hasDerivAt_uIcc hx
  have hint_q : IntervalIntegrable (fun t ↦ x t ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t)) volume a b :=
    intervalIntegrable_dotProduct_mulVec hx_cont (Q + Kᵀ * R * K)
  have hint_q_neg :
      IntervalIntegrable (fun t ↦ -(x t ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t))) volume a b :=
    hint_q.neg
  have hint_b :
      IntervalIntegrable (fun t ↦ (u₀ t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (K_next *ᵥ x t))) volume a b := by
    simpa only [mulVec_mulVec] using intervalIntegrable_coupled_bilinear hx_cont hu₀ K (R * K_next)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_offPolicy_quadForm (hx t ht) hP hlyap hKnext)
    (hint_q_neg.add (hint_b.const_mul 2))
  rw [intervalIntegral.integral_add hint_q_neg (hint_b.const_mul 2),
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- **Perturbed-dynamics off-policy interval-integral identity**: along a trajectory
`x' t = A *ᵥ x t + B *ᵥ u₀ t + δ t` with continuous disturbance `δ`, the off-policy integral
equation holds up to the explicit disturbance pairing `2 * ∫ t in a..b, δ t ⬝ᵥ (P *ᵥ x t)`. -/
theorem intervalIntegral_offPolicy_quadForm_perturbed {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {K K_next : Matrix m n ℝ} {x δ : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ} {a b : ℝ}
    (hx : ∀ t ∈ uIcc a b, HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t + δ t) t)
    (hu₀ : IntervalIntegrable u₀ volume a b) (hδ : ContinuousOn δ (uIcc a b)) (hP : P.IsSymm)
    (hlyap : (A - B * K)ᵀ * P + P * (A - B * K) + Q + Kᵀ * R * K = 0)
    (hKnext : R * K_next = Bᵀ * P) :
    x b ⬝ᵥ (P *ᵥ x b) - x a ⬝ᵥ (P *ᵥ x a) -
        2 * ∫ t in a..b, (u₀ t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (K_next *ᵥ x t)) =
      -(∫ t in a..b, x t ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t)) +
        2 * ∫ t in a..b, δ t ⬝ᵥ (P *ᵥ x t) := by
  have hx_cont : ContinuousOn x (uIcc a b) := continuousOn_of_hasDerivAt_uIcc hx
  have hint_q : IntervalIntegrable (fun t ↦ x t ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t)) volume a b :=
    intervalIntegrable_dotProduct_mulVec hx_cont (Q + Kᵀ * R * K)
  have hint_b :
      IntervalIntegrable (fun t ↦ (u₀ t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (K_next *ᵥ x t))) volume a b := by
    simpa only [mulVec_mulVec] using intervalIntegrable_coupled_bilinear hx_cont hu₀ K (R * K_next)
  have hint_δ : IntervalIntegrable (fun t ↦ δ t ⬝ᵥ (P *ᵥ x t)) volume a b := by
    classical
    have heq : (fun t ↦ δ t ⬝ᵥ (P *ᵥ x t)) =
        fun t ↦ ∑ i : n, ∑ j : n, P i j * (δ t i * x t j) := by
      ext t; simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; refine intervalIntegrable_sum_apply Finset.univ _ fun i _ ↦
      intervalIntegrable_sum_apply Finset.univ _ fun j _ ↦ ?_
    exact (((continuous_apply i).comp_continuousOn hδ).mul
      ((continuous_apply j).comp_continuousOn hx_cont)).intervalIntegrable.const_mul (P i j)
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ))
      (-(x t ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t)) +
        2 * ((u₀ t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (K_next *ᵥ x t))) +
        2 * (δ t ⬝ᵥ (P *ᵥ x t))) t := fun t ht ↦ by
    refine (hasDerivAt_quadForm_const hP (hx t ht)).congr_deriv ?_
    rw [add_dotProduct, mul_add, quadForm_deriv_split A B hP K (x t) (u₀ t)]
    have hlyap' : (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K) :=
      eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hlyap)
    rw [hlyap', neg_mulVec, dotProduct_neg, ← hKnext, mulVec_mulVec]
  have hint_q_neg :
      IntervalIntegrable (fun t ↦ -(x t ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t))) volume a b := hint_q.neg
  have hint_b2 : IntervalIntegrable
      (fun t ↦ 2 * ((u₀ t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (K_next *ᵥ x t)))) volume a b :=
    hint_b.const_mul 2
  have hint_δ2 : IntervalIntegrable (fun t ↦ 2 * (δ t ⬝ᵥ (P *ᵥ x t))) volume a b :=
    hint_δ.const_mul 2
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hint_q_neg.add hint_b2).add hint_δ2)
  rw [intervalIntegral.integral_add (hint_q_neg.add hint_b2) hint_δ2,
    intervalIntegral.integral_add hint_q_neg hint_b2,
    intervalIntegral.integral_neg (f := fun t ↦ x t ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- **Primal Kleinman–Newton off-policy interval-integral identity** on `[a, b]`. -/
theorem intervalIntegral_kleinman_offPolicy [DecidableEq n] [DecidableEq m] {A Q : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable)
    (k : ℕ) {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ} {a b : ℝ}
    (hx : ∀ t ∈ uIcc a b, HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t)
    (hu₀ : IntervalIntegrable u₀ volume a b) :
    x b ⬝ᵥ (kleinmanPSeq A B Q R K₀ k *ᵥ x b) - x a ⬝ᵥ (kleinmanPSeq A B Q R K₀ k *ᵥ x a) -
        2 * ∫ t in a..b, (u₀ t + kleinmanKSeq A B Q R K₀ k *ᵥ x t) ⬝ᵥ
          (R *ᵥ (kleinmanKSeq A B Q R K₀ (k + 1) *ᵥ x t)) =
      -∫ t in a..b, x t ⬝ᵥ ((Q + (kleinmanKSeq A B Q R K₀ k)ᵀ * R *
        kleinmanKSeq A B Q R K₀ k) *ᵥ x t) :=
  intervalIntegral_offPolicy_quadForm hx hu₀
    (posDef_kleinmanPSeq hQ hR hobs hK₀ k).isHermitian.isSymm
    (kleinman_lyapunov_eq hQ hR hobs hK₀ k)
    (by rw [kleinmanKSeq_succ, careGain_mul_left hR])

/-- **Terminal Kleinman–Newton off-policy interval-integral identity** on `[a, b]`. -/
theorem intervalIntegral_antiKleinman_offPolicy [DecidableEq n] [DecidableEq m]
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q))
    (hK₀ : (-(A - B * K₀)).IsHurwitzStable) (k : ℕ) {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ}
    {a b : ℝ} (hx : ∀ t ∈ uIcc a b, HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t)
    (hu₀ : IntervalIntegrable u₀ volume a b) :
    x b ⬝ᵥ (antiKleinmanPSeq A B Q R K₀ k *ᵥ x b) -
        x a ⬝ᵥ (antiKleinmanPSeq A B Q R K₀ k *ᵥ x a) -
        2 * ∫ t in a..b, (u₀ t + antiKleinmanKSeq A B Q R K₀ k *ᵥ x t) ⬝ᵥ
          (R *ᵥ (antiKleinmanKSeq A B Q R K₀ (k + 1) *ᵥ x t)) =
      -∫ t in a..b, x t ⬝ᵥ ((Q + (antiKleinmanKSeq A B Q R K₀ k)ᵀ * R *
        antiKleinmanKSeq A B Q R K₀ k) *ᵥ x t) :=
  intervalIntegral_offPolicy_quadForm hx hu₀
    (matrix_isSymm_neg.mp (posDef_neg_antiKleinmanPSeq hQ hR hobs hK₀ k).isHermitian.isSymm)
    (antiKleinman_lyapunov_eq hQ hR hobs hK₀ k)
    (by rw [antiKleinmanKSeq_succ, careGain_mul_left hR])

end KroneckerOffPolicy

/-! ### 2. Off-Policy Data Matrices, Persistence-of-Excitation Rank Bound, and Uniqueness -/

section PersistenceOfExcitation

/-- State Kronecker-difference data matrix `δ_xx` on sampling intervals `[a l, b l]`. -/
def offPolicyStateDiffMatrix {n : Type*} {L : ℕ} (x : ℝ → n → ℝ) (a b : Fin L → ℝ) :
    Matrix (Fin L) (n × n) ℝ :=
  Matrix.of fun l ij ↦ x (b l) ij.1 * x (b l) ij.2 - x (a l) ij.1 * x (a l) ij.2

/-- Definitional unfolding of `Matrix.offPolicyStateDiffMatrix`. -/
theorem offPolicyStateDiffMatrix_def {n : Type*} {L : ℕ} (x : ℝ → n → ℝ) (a b : Fin L → ℝ) :
    offPolicyStateDiffMatrix x a b =
      Matrix.of fun l ij ↦ x (b l) ij.1 * x (b l) ij.2 - x (a l) ij.1 * x (a l) ij.2 := rfl

/-- Entrywise evaluation of `Matrix.offPolicyStateDiffMatrix`. -/
@[simp, grind =]
theorem offPolicyStateDiffMatrix_apply {n : Type*} {L : ℕ} (x : ℝ → n → ℝ) (a b : Fin L → ℝ)
    (l : Fin L) (ij : n × n) :
    offPolicyStateDiffMatrix x a b l ij =
      x (b l) ij.1 * x (b l) ij.2 - x (a l) ij.1 * x (a l) ij.2 := rfl

/-- State Kronecker-integral data matrix `I_xx` on sampling intervals `[a l, b l]`. -/
noncomputable def offPolicyStateQuadMatrix {n : Type*} {L : ℕ} (x : ℝ → n → ℝ)
    (a b : Fin L → ℝ) : Matrix (Fin L) (n × n) ℝ :=
  Matrix.of fun l ij ↦ ∫ t in (a l)..(b l), x t ij.1 * x t ij.2

/-- Definitional unfolding of `Matrix.offPolicyStateQuadMatrix`. -/
theorem offPolicyStateQuadMatrix_def {n : Type*} {L : ℕ} (x : ℝ → n → ℝ) (a b : Fin L → ℝ) :
    offPolicyStateQuadMatrix x a b =
      Matrix.of fun l ij ↦ ∫ t in (a l)..(b l), x t ij.1 * x t ij.2 := rfl

/-- Entrywise evaluation of `Matrix.offPolicyStateQuadMatrix`. -/
@[simp, grind =]
theorem offPolicyStateQuadMatrix_apply {n : Type*} {L : ℕ} (x : ℝ → n → ℝ) (a b : Fin L → ℝ)
    (l : Fin L) (ij : n × n) :
    offPolicyStateQuadMatrix x a b l ij = ∫ t in (a l)..(b l), x t ij.1 * x t ij.2 := rfl

/-- Index-swap symmetry of `Matrix.offPolicyStateQuadMatrix`. -/
theorem offPolicyStateQuadMatrix_swap {n : Type*} {L : ℕ} (x : ℝ → n → ℝ) (a b : Fin L → ℝ)
    (l : Fin L) (i j : n) :
    offPolicyStateQuadMatrix x a b l (i, j) = offPolicyStateQuadMatrix x a b l (j, i) := by
  simp only [offPolicyStateQuadMatrix_apply]
  exact intervalIntegral.integral_congr fun t _ ↦ mul_comm (x t i) (x t j)

/-- State-input Kronecker-integral data matrix `I_xu₀` on sampling intervals `[a l, b l]`. -/
noncomputable def offPolicyStateInputMatrix {n m : Type*} {L : ℕ} (x : ℝ → n → ℝ)
    (u₀ : ℝ → m → ℝ) (a b : Fin L → ℝ) : Matrix (Fin L) (n × m) ℝ :=
  Matrix.of fun l jl ↦ ∫ t in (a l)..(b l), x t jl.1 * u₀ t jl.2

/-- Definitional unfolding of `Matrix.offPolicyStateInputMatrix`. -/
theorem offPolicyStateInputMatrix_def {n m : Type*} {L : ℕ} (x : ℝ → n → ℝ) (u₀ : ℝ → m → ℝ)
    (a b : Fin L → ℝ) :
    offPolicyStateInputMatrix x u₀ a b =
      Matrix.of fun l jl ↦ ∫ t in (a l)..(b l), x t jl.1 * u₀ t jl.2 := rfl

/-- Entrywise evaluation of `Matrix.offPolicyStateInputMatrix`. -/
@[simp, grind =]
theorem offPolicyStateInputMatrix_apply {n m : Type*} {L : ℕ} (x : ℝ → n → ℝ)
    (u₀ : ℝ → m → ℝ) (a b : Fin L → ℝ) (l : Fin L) (jl : n × m) :
    offPolicyStateInputMatrix x u₀ a b l jl = ∫ t in (a l)..(b l), x t jl.1 * u₀ t jl.2 := rfl

/-- Zero exploration input yields `offPolicyStateInputMatrix x 0 a b = 0`. -/
@[simp, grind =]
theorem offPolicyStateInputMatrix_zero {n m : Type*} {L : ℕ} (x : ℝ → n → ℝ) (a b : Fin L → ℝ) :
    offPolicyStateInputMatrix x (0 : ℝ → m → ℝ) a b = 0 := by
  ext l jl; simp

/-- Model-free off-policy regression coefficient matrix
`[δ_xx, -2 • (I_xx * (1 ⊗ₖ (Kᵀ * R)) + I_xu₀ * (1 ⊗ₖ R))]`. -/
def offPolicyCoeffMatrix {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] {L : ℕ}
    (δ_xx I_xx : Matrix (Fin L) (n × n) ℝ) (I_xu₀ : Matrix (Fin L) (n × m) ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) : Matrix (Fin L) ((n × n) ⊕ (n × m)) ℝ :=
  Matrix.fromCols δ_xx ((-2 : ℝ) • (I_xx * ((1 : Matrix n n ℝ) ⊗ₖ (Kᵀ * R)) +
    I_xu₀ * ((1 : Matrix n n ℝ) ⊗ₖ R)))

/-- Definitional unfolding of `Matrix.offPolicyCoeffMatrix`. -/
theorem offPolicyCoeffMatrix_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] {L : ℕ}
    (δ_xx I_xx : Matrix (Fin L) (n × n) ℝ) (I_xu₀ : Matrix (Fin L) (n × m) ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) :
    offPolicyCoeffMatrix δ_xx I_xx I_xu₀ R K =
      Matrix.fromCols δ_xx ((-2 : ℝ) • (I_xx * ((1 : Matrix n n ℝ) ⊗ₖ (Kᵀ * R)) +
        I_xu₀ * ((1 : Matrix n n ℝ) ⊗ₖ R))) := rfl

/-- Left-block entry evaluation of `Matrix.offPolicyCoeffMatrix`. -/
@[simp, grind =]
theorem offPolicyCoeffMatrix_apply_inl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {L : ℕ} (δ_xx I_xx : Matrix (Fin L) (n × n) ℝ) (I_xu₀ : Matrix (Fin L) (n × m) ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) (l : Fin L) (ij : n × n) :
    offPolicyCoeffMatrix δ_xx I_xx I_xu₀ R K l (Sum.inl ij) = δ_xx l ij := rfl

/-- Right-block entry evaluation of `Matrix.offPolicyCoeffMatrix`. -/
@[simp, grind =]
theorem offPolicyCoeffMatrix_apply_inr {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {L : ℕ} (δ_xx I_xx : Matrix (Fin L) (n × n) ℝ) (I_xu₀ : Matrix (Fin L) (n × m) ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) (l : Fin L) (jl : n × m) :
    offPolicyCoeffMatrix δ_xx I_xx I_xu₀ R K l (Sum.inr jl) =
      (-2 : ℝ) * (I_xx * ((1 : Matrix n n ℝ) ⊗ₖ (Kᵀ * R)) +
        I_xu₀ * ((1 : Matrix n n ℝ) ⊗ₖ R)) l jl := rfl

section OffPolicyLinearSystem

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] {L : ℕ}

omit [DecidableEq n] in
private lemma offPolicyStateDiffMatrix_mulVec (x : ℝ → n → ℝ) (a b : Fin L → ℝ)
    (M : Matrix n n ℝ) (l : Fin L) :
    (offPolicyStateDiffMatrix x a b *ᵥ M.vec) l =
      x (b l) ⬝ᵥ (M *ᵥ x (b l)) - x (a l) ⬝ᵥ (M *ᵥ x (a l)) := by
  rw [dotProduct_mulVec_eq_vec_dotProduct, dotProduct_mulVec_eq_vec_dotProduct]
  simp only [mulVec, dotProduct, offPolicyStateDiffMatrix_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq n] in
private lemma offPolicyStateQuadMatrix_mulVec {x : ℝ → n → ℝ} {a b : Fin L → ℝ}
    (hx_cont : ∀ l : Fin L, ContinuousOn x (uIcc (a l) (b l))) (M : Matrix n n ℝ) (l : Fin L) :
    (offPolicyStateQuadMatrix x a b *ᵥ M.vec) l = ∫ t in (a l)..(b l), x t ⬝ᵥ (M *ᵥ x t) := by
  simp_rw [dotProduct_mulVec_eq_vec_dotProduct]
  simp only [mulVec, dotProduct, offPolicyStateQuadMatrix_apply]
  simp_rw [← intervalIntegral.integral_mul_const]; rw [← intervalIntegral.integral_finsetSum]
  exact fun ij _ ↦ (intervalIntegrable_state_prod (hx_cont l) ij.1 ij.2).mul_const (M.vec ij)

omit [DecidableEq n] in
private lemma offPolicyStateInputMatrix_mulVec {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ}
    {a b : Fin L → ℝ} (hx_cont : ∀ l : Fin L, ContinuousOn x (uIcc (a l) (b l)))
    (hu₀ : ∀ l : Fin L, IntervalIntegrable u₀ volume (a l) (b l)) (Y : Matrix m n ℝ) (l : Fin L) :
    (offPolicyStateInputMatrix x u₀ a b *ᵥ Y.vec) l =
      ∫ t in (a l)..(b l), (fun jl : n × m ↦ x t jl.1 * u₀ t jl.2) ⬝ᵥ Y.vec := by
  simp only [mulVec, dotProduct, offPolicyStateInputMatrix_apply]
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum]; exact fun jl _ ↦
    (intervalIntegrable_state_input_prod (hx_cont l) (hu₀ l) jl.1 jl.2).mul_const (Y.vec jl)

private lemma offPolicy_kronecker_right_mulVec {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ}
    {a b : Fin L → ℝ} (hx_cont : ∀ l : Fin L, ContinuousOn x (uIcc (a l) (b l)))
    (hu₀ : ∀ l : Fin L, IntervalIntegrable u₀ volume (a l) (b l)) (R : Matrix m m ℝ)
    (K K_next : Matrix m n ℝ) (l : Fin L) :
    ((offPolicyStateQuadMatrix x a b * ((1 : Matrix n n ℝ) ⊗ₖ (Kᵀ * R)) +
        offPolicyStateInputMatrix x u₀ a b * ((1 : Matrix n n ℝ) ⊗ₖ R)) *ᵥ K_next.vec) l =
      ∫ t in (a l)..(b l), (u₀ t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (K_next *ᵥ x t)) := by
  let M₁ : Matrix (n × n) (n × m) ℝ := (1 : Matrix n n ℝ) ⊗ₖ (Kᵀ * R)
  let M₂ : Matrix (n × m) (n × m) ℝ := (1 : Matrix n n ℝ) ⊗ₖ R
  change ((offPolicyStateQuadMatrix x a b * M₁ +
    offPolicyStateInputMatrix x u₀ a b * M₂) *ᵥ K_next.vec) l = _
  have hint_prod : ∀ (M : Matrix (n × n) (n × m) ℝ) (ij : n × n), IntervalIntegrable
        (fun t ↦ (x t ij.1 * x t ij.2) * ∑ k, M ij k * K_next.vec k) volume (a l) (b l) :=
    fun M ij ↦ (intervalIntegrable_state_prod (hx_cont l) ij.1 ij.2).mul_const _
  have hint_inp : ∀ (M : Matrix (n × m) (n × m) ℝ) (jl : n × m), IntervalIntegrable
        (fun t ↦ (x t jl.1 * u₀ t jl.2) * ∑ k, M jl k * K_next.vec k) volume (a l) (b l) :=
    fun M jl ↦ (intervalIntegrable_state_input_prod (hx_cont l) (hu₀ l) jl.1 jl.2).mul_const _
  rw [add_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [mulVec, dotProduct, offPolicyStateQuadMatrix_apply, offPolicyStateInputMatrix_apply]
  simp_rw [← intervalIntegral.integral_mul_const]
  have hint1 : IntervalIntegrable
      (∑ ij : n × n, fun t ↦ (x t ij.1 * x t ij.2) * ∑ k, M₁ ij k * K_next.vec k)
      volume (a l) (b l) :=
    IntervalIntegrable.sum Finset.univ fun ij _ ↦ hint_prod M₁ ij
  have hint2 : IntervalIntegrable
      (∑ jl : n × m, fun t ↦ (x t jl.1 * u₀ t jl.2) * ∑ k, M₂ jl k * K_next.vec k)
      volume (a l) (b l) :=
    IntervalIntegrable.sum Finset.univ fun jl _ ↦ hint_inp M₂ jl
  have hsum1 :
      (∑ ij : n × n, ∫ t in (a l)..(b l),
        (x t ij.1 * x t ij.2) * ∑ k, M₁ ij k * K_next.vec k) =
      ∫ t in (a l)..(b l),
        (∑ ij : n × n, fun t ↦ (x t ij.1 * x t ij.2) * ∑ k, M₁ ij k * K_next.vec k) t := by
    simp only [Finset.sum_apply]
    exact (intervalIntegral.integral_finsetSum (fun ij _ ↦ hint_prod M₁ ij)).symm
  have hsum2 :
      (∑ jl : n × m, ∫ t in (a l)..(b l),
        (x t jl.1 * u₀ t jl.2) * ∑ k, M₂ jl k * K_next.vec k) =
      ∫ t in (a l)..(b l),
        (∑ jl : n × m, fun t ↦ (x t jl.1 * u₀ t jl.2) * ∑ k, M₂ jl k * K_next.vec k) t := by
    simp only [Finset.sum_apply]
    exact (intervalIntegral.integral_finsetSum (fun jl _ ↦ hint_inp M₂ jl)).symm
  rw [hsum1, hsum2]
  refine (intervalIntegral.integral_add hint1 hint2).symm.trans ?_
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Finset.sum_apply]
  have hmid :
      (∑ c : n × n, x t c.1 * x t c.2 * ∑ k, M₁ c k * K_next.vec k) +
        (∑ c : n × m, x t c.1 * u₀ t c.2 * ∑ k, M₂ c k * K_next.vec k) =
      (Matrix.vecMul (fun ij : n × n ↦ x t ij.1 * x t ij.2) M₁ +
        Matrix.vecMul (fun jl : n × m ↦ x t jl.1 * u₀ t jl.2) M₂) ⬝ᵥ
          K_next.vec := by
    simp only [dotProduct, Pi.add_apply, vecMul, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    congr 1 <;> rw [Finset.sum_comm]
  exact hmid.trans ((offPolicy_bilinear_kronecker (u₀ t) K K_next R (x t)).symm.trans rfl)

/-- **General model-free off-policy linear system** for any `(P, K_next)` satisfying
`P.IsSymm`, `(A - B * K)ᵀ * P + P * (A - B * K) + Q + Kᵀ * R * K = 0`, and `R * K_next = Bᵀ * P`. -/
theorem offPolicyCoeffMatrix_mulVec_eq {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {K K_next : Matrix m n ℝ} {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ}
    {a b : Fin L → ℝ}
    (hx : ∀ l : Fin L, ∀ t ∈ uIcc (a l) (b l), HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t)
    (hu₀ : ∀ l : Fin L, IntervalIntegrable u₀ volume (a l) (b l)) (hP : P.IsSymm)
    (hlyap : (A - B * K)ᵀ * P + P * (A - B * K) + Q + Kᵀ * R * K = 0)
    (hKnext : R * K_next = Bᵀ * P) :
    offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b) (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b) R K *ᵥ Sum.elim P.vec K_next.vec =
      -(offPolicyStateQuadMatrix x a b *ᵥ (Q + Kᵀ * R * K).vec) := by
  have hx_cont : ∀ l : Fin L, ContinuousOn x (uIcc (a l) (b l)) :=
    fun l ↦ continuousOn_of_hasDerivAt_uIcc (hx l)
  ext l; rw [offPolicyCoeffMatrix_def, fromCols_mulVec_sumElim, Pi.add_apply, Pi.neg_apply,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, offPolicyStateDiffMatrix_mulVec,
    offPolicy_kronecker_right_mulVec hx_cont hu₀ R K K_next l,
    offPolicyStateQuadMatrix_mulVec hx_cont (Q + Kᵀ * R * K) l]
  have hint := intervalIntegral_offPolicy_quadForm (hx l) (hu₀ l) hP hlyap hKnext
  linarith

/-- **Primal Kleinman–Newton off-policy linear system** for
`(kleinmanPSeq ... k, kleinmanKSeq ... (k + 1))`. -/
theorem offPolicyCoeffMatrix_mulVec_kleinman [DecidableEq m] {A Q : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable)
    (k : ℕ) {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ} {a b : Fin L → ℝ}
    (hx : ∀ l : Fin L, ∀ t ∈ uIcc (a l) (b l), HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t)
    (hu₀ : ∀ l : Fin L, IntervalIntegrable u₀ volume (a l) (b l)) :
    offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b) (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b) R (kleinmanKSeq A B Q R K₀ k) *ᵥ
        Sum.elim (kleinmanPSeq A B Q R K₀ k).vec (kleinmanKSeq A B Q R K₀ (k + 1)).vec =
      -(offPolicyStateQuadMatrix x a b *ᵥ
        (Q + (kleinmanKSeq A B Q R K₀ k)ᵀ * R * kleinmanKSeq A B Q R K₀ k).vec) :=
  offPolicyCoeffMatrix_mulVec_eq hx hu₀ (posDef_kleinmanPSeq hQ hR hobs hK₀ k).isHermitian.isSymm
    (kleinman_lyapunov_eq hQ hR hobs hK₀ k)
    (by rw [kleinmanKSeq_succ, careGain_mul_left hR])

/-- **Terminal Kleinman–Newton off-policy linear system** for
`(antiKleinmanPSeq ... k, antiKleinmanKSeq ... (k + 1))`. -/
theorem offPolicyCoeffMatrix_mulVec_antiKleinman [DecidableEq m] {A Q : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q))
    (hK₀ : (-(A - B * K₀)).IsHurwitzStable) (k : ℕ) {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ}
    {a b : Fin L → ℝ}
    (hx : ∀ l : Fin L, ∀ t ∈ uIcc (a l) (b l), HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t)
    (hu₀ : ∀ l : Fin L, IntervalIntegrable u₀ volume (a l) (b l)) :
    offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b) (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b) R (antiKleinmanKSeq A B Q R K₀ k) *ᵥ
        Sum.elim (antiKleinmanPSeq A B Q R K₀ k).vec (antiKleinmanKSeq A B Q R K₀ (k + 1)).vec =
      -(offPolicyStateQuadMatrix x a b *ᵥ
        (Q + (antiKleinmanKSeq A B Q R K₀ k)ᵀ * R * antiKleinmanKSeq A B Q R K₀ k).vec) :=
  offPolicyCoeffMatrix_mulVec_eq hx hu₀
    (matrix_isSymm_neg.mp (posDef_neg_antiKleinmanPSeq hQ hR hobs hK₀ k).isHermitian.isSymm)
    (antiKleinman_lyapunov_eq hQ hR hobs hK₀ k)
    (by rw [antiKleinmanKSeq_succ, careGain_mul_left hR])

end OffPolicyLinearSystem

section RankAndUniqueness

variable {n m : Type*} [Fintype n] [Fintype m] {L : ℕ}

private def symMatrixSubmodule (n : Type*) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {S : Matrix n n ℝ | S.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.smul c

private def symMatrixLinearEquiv (n : Type*) : symMatrixSubmodule n ≃ₗ[ℝ] (Sym2 n → ℝ) where
  toFun S := Sym2.lift ⟨fun i j ↦ S.1 i j, fun i j ↦ (S.2.apply i j).symm⟩
  invFun g := ⟨Matrix.of fun i j ↦ g s(i, j), by ext i j; simp [Sym2.eq_swap]⟩
  map_add' _ _ := by ext z; induction z using Sym2.ind; rfl
  map_smul' _ _ := by ext z; induction z using Sym2.ind; rfl
  left_inv S := by ext i j; rfl
  right_inv g := by ext z; induction z using Sym2.ind; rfl

private lemma finrank_symMatrixSubmodule :
    Module.finrank ℝ (symMatrixSubmodule n) = Fintype.card n * (Fintype.card n + 1) / 2 := by
  rw [(symMatrixLinearEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

private lemma finrank_matrix_mn :
    Module.finrank ℝ (Matrix m n ℝ) = Fintype.card m * Fintype.card n := by
  rw [(vecLinearEquiv ℝ m n).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Nat.mul_comm]

private lemma symm_quad_mulVec_eq_self {I_xx : Matrix (Fin L) (n × n) ℝ}
    (hI : ∀ l i j, I_xx l (i, j) = I_xx l (j, i)) (X : Matrix n n ℝ) :
    I_xx *ᵥ ((1 / 2 : ℝ) • (X + Xᵀ)).vec = I_xx *ᵥ X.vec := by
  have htr : I_xx *ᵥ Xᵀ.vec = I_xx *ᵥ X.vec := by
    ext l; simp only [mulVec, dotProduct, vec, transpose_apply, ← Finset.univ_product_univ,
      Finset.sum_product]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hI l i j]
  rw [vec_smul, vec_add, Matrix.mulVec_smul, mulVec_add, htr, ← two_smul ℝ, smul_smul]; norm_num

private def peSymmLinearMap (I_xx : Matrix (Fin L) (n × n) ℝ)
    (I_xu₀ : Matrix (Fin L) (n × m) ℝ) :
    symMatrixSubmodule n × Matrix m n ℝ →ₗ[ℝ] (Fin L → ℝ) where
  toFun p := (Matrix.fromCols I_xx I_xu₀).mulVecLin (Sum.elim p.1.1.vec p.2.vec)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, vec_add]
    have helim : Sum.elim (p.1.1.vec + q.1.1.vec) (p.2.vec + q.2.vec) =
        Sum.elim p.1.1.vec p.2.vec + Sum.elim q.1.1.vec q.2.vec := by
      ext (ij | jl) <;> rfl
    rw [helim, map_add]
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, vec_smul,
      RingHom.id_apply]
    have helim : Sum.elim (c • p.1.1.vec) (c • p.2.vec) = c • Sum.elim p.1.1.vec p.2.vec := by
      ext (ij | jl) <;> rfl
    rw [helim, map_smul]

private lemma range_peSymmLinearMap_eq {I_xx : Matrix (Fin L) (n × n) ℝ}
    (hI : ∀ l i j, I_xx l (i, j) = I_xx l (j, i)) (I_xu₀ : Matrix (Fin L) (n × m) ℝ) :
    LinearMap.range (peSymmLinearMap I_xx I_xu₀) =
      LinearMap.range (Matrix.fromCols I_xx I_xu₀).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩; exact ⟨Sum.elim p.1.1.vec p.2.vec, rfl⟩
  · rintro _ ⟨z, rfl⟩
    let X : Matrix n n ℝ := Matrix.of fun i j ↦ z (Sum.inl (j, i))
    let Y : Matrix m n ℝ := Matrix.of fun l j ↦ z (Sum.inr (j, l))
    let S : Matrix n n ℝ := (1 / 2 : ℝ) • (X + Xᵀ)
    have hS : S.IsSymm := by
      rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]
    refine ⟨(⟨S, hS⟩, Y), ?_⟩
    change (Matrix.fromCols I_xx I_xu₀) *ᵥ Sum.elim S.vec Y.vec = (Matrix.fromCols I_xx I_xu₀) *ᵥ z
    have hz : z = Sum.elim X.vec Y.vec := by ext (⟨j, i⟩ | ⟨j, l⟩) <;> rfl
    rw [hz, fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, symm_quad_mulVec_eq_self hI X]

/-- **Persistence-of-excitation rank upper bound**: `[I_xx  I_xu₀]` has rank at most
`|n| (|n| + 1) / 2 + |m| |n|`. -/
theorem rank_fromCols_offPolicyStateQuadMatrix_le (x : ℝ → n → ℝ) (u₀ : ℝ → m → ℝ)
    (a b : Fin L → ℝ) :
    (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b)).rank ≤
      Fintype.card n * (Fintype.card n + 1) / 2 + Fintype.card m * Fintype.card n := by
  let I_xx := offPolicyStateQuadMatrix x a b
  let I_xu₀ := offPolicyStateInputMatrix x u₀ a b
  rw [Matrix.rank, ← range_peSymmLinearMap_eq (offPolicyStateQuadMatrix_swap x a b) I_xu₀]
  calc Module.finrank ℝ (LinearMap.range (peSymmLinearMap I_xx I_xu₀))
      ≤ Module.finrank ℝ (symMatrixSubmodule n × Matrix m n ℝ) := LinearMap.finrank_range_le _
    _ = Fintype.card n * (Fintype.card n + 1) / 2 + Fintype.card m * Fintype.card n := by
        rw [Module.finrank_prod, finrank_symMatrixSubmodule, finrank_matrix_mn]

/-- **Rank upper bound under zero exploration input**: when `I_xu₀ = 0`, `[I_xx  0]` has rank at
most `|n| (|n| + 1) / 2`. -/
theorem rank_fromCols_offPolicyStateQuadMatrix_zero_le (x : ℝ → n → ℝ) (a b : Fin L → ℝ) :
    (Matrix.fromCols (offPolicyStateQuadMatrix x a b) (0 : Matrix (Fin L) (n × m) ℝ)).rank ≤
      Fintype.card n * (Fintype.card n + 1) / 2 := by
  let I_xx := offPolicyStateQuadMatrix x a b
  let T₀ : symMatrixSubmodule n →ₗ[ℝ] (Fin L → ℝ) :=
    (peSymmLinearMap I_xx (0 : Matrix (Fin L) (n × m) ℝ)).comp (LinearMap.inl ℝ _ _)
  have hrange : LinearMap.range T₀ =
      LinearMap.range (Matrix.fromCols I_xx (0 : Matrix (Fin L) (n × m) ℝ)).mulVecLin := by
    rw [← range_peSymmLinearMap_eq (offPolicyStateQuadMatrix_swap x a b)
      (0 : Matrix (Fin L) (n × m) ℝ)]
    refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨⟨S, Y⟩, rfl⟩; refine ⟨S, ?_⟩
    change (Matrix.fromCols I_xx (0 : Matrix (Fin L) (n × m) ℝ)) *ᵥ Sum.elim S.1.vec 0 =
      (Matrix.fromCols I_xx (0 : Matrix (Fin L) (n × m) ℝ)) *ᵥ Sum.elim S.1.vec Y.vec
    rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, mulVec_zero, zero_mulVec]
  rw [Matrix.rank, ← hrange]
  exact (LinearMap.finrank_range_le T₀).trans_eq finrank_symMatrixSubmodule

private lemma eq_zero_of_fromCols_offPolicy_mulVec_eq_zero {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ}
    {a b : Fin L → ℝ}
    (hpe : (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b)).rank =
      Fintype.card n * (Fintype.card n + 1) / 2 + Fintype.card m * Fintype.card n)
    {S : Matrix n n ℝ} (hS : S.IsSymm) {Y : Matrix m n ℝ}
    (hzero : Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b) *ᵥ Sum.elim S.vec Y.vec = 0) :
    S = 0 ∧ Y = 0 := by
  let I_xx := offPolicyStateQuadMatrix x a b
  let I_xu₀ := offPolicyStateInputMatrix x u₀ a b
  let T := peSymmLinearMap I_xx I_xu₀
  have hrank : Module.finrank ℝ (LinearMap.range T) =
      Fintype.card n * (Fintype.card n + 1) / 2 + Fintype.card m * Fintype.card n := by
    rw [range_peSymmLinearMap_eq (offPolicyStateQuadMatrix_swap x a b) I_xu₀, ← Matrix.rank]
    exact hpe
  have hfn := T.finrank_range_add_finrank_ker
  rw [hrank, Module.finrank_prod, finrank_symMatrixSubmodule, finrank_matrix_mn] at hfn
  have hker_zero : Module.finrank ℝ (LinearMap.ker T) = 0 := by omega
  have hinj : Function.Injective T :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker_zero)
  have hTeq : T (⟨S, hS⟩, Y) = T 0 := hzero.trans (map_zero T).symm
  have hp := Prod.mk.inj (hinj hTeq)
  exact ⟨congrArg Subtype.val hp.1, hp.2⟩

private lemma difference_offPolicy_reduction [DecidableEq n] {A P : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K K_next : Matrix m n ℝ}
    {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ} {a b : Fin L → ℝ}
    (hx : ∀ l : Fin L, ∀ t ∈ uIcc (a l) (b l), HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t)
    (hu₀ : ∀ l : Fin L, IntervalIntegrable u₀ volume (a l) (b l)) (hP : P.IsSymm)
    (hzero : offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b)
        (offPolicyStateQuadMatrix x a b) (offPolicyStateInputMatrix x u₀ a b) R K *ᵥ
      Sum.elim P.vec K_next.vec = 0) :
    let N_K := Bᵀ * P - R * K_next
    let S := (A - B * K)ᵀ * P + P * (A - B * K) + (Kᵀ * N_K + N_Kᵀ * K)
    S.IsSymm ∧ Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b) *ᵥ Sum.elim S.vec ((2 : ℝ) • N_K).vec = 0 := by
  classical
  intro N_K S
  have hS_symm : S.IsSymm := by
    dsimp only [S]
    rw [IsSymm, transpose_add, transpose_add, transpose_add, transpose_mul, transpose_mul,
      transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, hP.eq]
    abel
  refine ⟨hS_symm, ?_⟩
  have hx_cont : ∀ l : Fin L, ContinuousOn x (uIcc (a l) (b l)) :=
    fun l ↦ continuousOn_of_hasDerivAt_uIcc (hx l)
  ext l
  have hl := congrFun hzero l
  rw [offPolicyCoeffMatrix_def, fromCols_mulVec_sumElim, Pi.add_apply, Pi.zero_apply,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, offPolicyStateDiffMatrix_mulVec,
    offPolicy_kronecker_right_mulVec hx_cont hu₀ R K K_next l] at hl
  have hint_a : IntervalIntegrable (fun t ↦ x t ⬝ᵥ (((A - B * K)ᵀ * P + P * (A - B * K)) *ᵥ x t) +
        2 * ((u₀ t + K *ᵥ x t) ⬝ᵥ ((Bᵀ * P) *ᵥ x t))) volume (a l) (b l) :=
    (intervalIntegrable_dotProduct_mulVec (hx_cont l) ((A - B * K)ᵀ * P + P * (A - B * K))).add
      ((intervalIntegrable_coupled_bilinear (hx_cont l) (hu₀ l) K (Bᵀ * P)).const_mul 2)
  have hint_b : IntervalIntegrable
      (fun t ↦ (-2 : ℝ) * ((u₀ t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (K_next *ᵥ x t)))) volume (a l) (b l) := by
    simpa only [mulVec_mulVec] using
      (intervalIntegrable_coupled_bilinear (hx_cont l) (hu₀ l) K (R * K_next)).const_mul (-2)
  have hftc : x (b l) ⬝ᵥ (P *ᵥ x (b l)) - x (a l) ⬝ᵥ (P *ᵥ x (a l)) = ∫ t in (a l)..(b l),
        (x t ⬝ᵥ (((A - B * K)ᵀ * P + P * (A - B * K)) *ᵥ x t) +
          2 * ((u₀ t + K *ᵥ x t) ⬝ᵥ ((Bᵀ * P) *ᵥ x t))) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hasDerivAt_quadForm_const hP (hx l t ht)).congr_deriv
        (quadForm_deriv_split A B hP K (x t) (u₀ t))) hint_a).symm
  have hint_u : IntervalIntegrable
      (fun t ↦ (fun jl : n × m ↦ x t jl.1 * u₀ t jl.2) ⬝ᵥ ((2 : ℝ) • N_K).vec)
      volume (a l) (b l) := by
    have heq : (fun t ↦ (fun jl : n × m ↦ x t jl.1 * u₀ t jl.2) ⬝ᵥ ((2 : ℝ) • N_K).vec) =
        fun t ↦ ∑ j : m, ∑ i : n, (2 * N_K j i) * (x t i * u₀ t j) := by
      ext t; simp only [dotProduct, vec, Matrix.smul_apply, smul_eq_mul,
        ← Finset.univ_product_univ, Finset.sum_product]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]; exact intervalIntegrable_sum_apply Finset.univ _ fun j _ ↦
      intervalIntegrable_sum_apply Finset.univ _ fun i _ ↦
        (intervalIntegrable_state_input_prod (hx_cont l) (hu₀ l) i j).const_mul (2 * N_K j i)
  rw [fromCols_mulVec_sumElim, Pi.add_apply, Pi.zero_apply,
    offPolicyStateQuadMatrix_mulVec hx_cont S l, offPolicyStateInputMatrix_mulVec hx_cont hu₀ _ l,
    ← intervalIntegral.integral_add
      (intervalIntegrable_dotProduct_mulVec (hx_cont l) S) hint_u]
  rw [hftc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_a
    hint_b] at hl
  rw [← hl]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hK_symm : x t ⬝ᵥ ((N_Kᵀ * K) *ᵥ x t) = x t ⬝ᵥ ((Kᵀ * N_K) *ᵥ x t) := by
    rw [← mulVec_dotProduct_mulVec N_K K (x t) (x t), dotProduct_comm,
      mulVec_dotProduct_mulVec K N_K (x t) (x t)]
  have hS_quad : x t ⬝ᵥ (S *ᵥ x t) = x t ⬝ᵥ (((A - B * K)ᵀ * P + P * (A - B * K)) *ᵥ x t) +
        2 * ((K *ᵥ x t) ⬝ᵥ (N_K *ᵥ x t)) := by
    dsimp only [S]; simp only [add_mulVec, dotProduct_add]
    rw [hK_symm, ← mulVec_dotProduct_mulVec K N_K (x t) (x t)]; ring
  have hu_term : (fun jl : n × m ↦ x t jl.1 * u₀ t jl.2) ⬝ᵥ ((2 : ℝ) • N_K).vec =
      2 * (u₀ t ⬝ᵥ (N_K *ᵥ x t)) := by
    simp only [dotProduct, mulVec, vec, Matrix.smul_apply, smul_eq_mul,
      ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hNK_vec : N_K *ᵥ x t = (Bᵀ * P) *ᵥ x t - R *ᵥ (K_next *ᵥ x t) := by
    dsimp only [N_K]; rw [sub_mulVec, mulVec_mulVec]
  simp only [hS_quad, hu_term, add_dotProduct, hNK_vec, dotProduct_sub]; ring

/-- **General uniqueness of symmetric solutions to the off-policy regression system under
persistence of excitation**. -/
theorem eq_of_offPolicyCoeffMatrix_mulVec_eq [DecidableEq n] {A P₁ P₂ : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K K₁ K₂ : Matrix m n ℝ} {x : ℝ → n → ℝ}
    {u₀ : ℝ → m → ℝ} {a b : Fin L → ℝ}
    (hx : ∀ l : Fin L, ∀ t ∈ uIcc (a l) (b l), HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t)
    (hu₀ : ∀ l : Fin L, IntervalIntegrable u₀ volume (a l) (b l)) (hR : R.PosDef)
    (hlyap_uniq : ∀ X : Matrix n n ℝ, (A - B * K)ᵀ * X + X * (A - B * K) = 0 → X = 0)
    (hpe : (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b)).rank =
      Fintype.card n * (Fintype.card n + 1) / 2 + Fintype.card m * Fintype.card n)
    (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm)
    (heq : offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b) (offPolicyStateQuadMatrix x a b)
          (offPolicyStateInputMatrix x u₀ a b) R K *ᵥ Sum.elim P₁.vec K₁.vec =
        offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b) (offPolicyStateQuadMatrix x a b)
          (offPolicyStateInputMatrix x u₀ a b) R K *ᵥ Sum.elim P₂.vec K₂.vec) :
    P₁ = P₂ ∧ K₁ = K₂ := by
  classical
  let ΔP := P₁ - P₂
  let ΔK := K₁ - K₂
  have hzero : offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b)
      (offPolicyStateQuadMatrix x a b) (offPolicyStateInputMatrix x u₀ a b) R K *ᵥ
      Sum.elim ΔP.vec ΔK.vec = 0 := by
    have helim : Sum.elim ΔP.vec ΔK.vec = Sum.elim P₁.vec K₁.vec - Sum.elim P₂.vec K₂.vec := by
      ext (ij | jl) <;> rfl
    rw [helim, mulVec_sub, heq, sub_self]
  obtain ⟨hS_symm, hS_zero⟩ := difference_offPolicy_reduction hx hu₀ (hP₁.sub hP₂) hzero
  obtain ⟨hS_eq, hN_eq⟩ := eq_zero_of_fromCols_offPolicy_mulVec_eq_zero hpe hS_symm hS_zero
  have hNK : Bᵀ * ΔP - R * ΔK = 0 := (smul_eq_zero.mp hN_eq).resolve_left (by norm_num)
  have hMP : (A - B * K)ᵀ * ΔP + ΔP * (A - B * K) = 0 := by
    change (A - B * K)ᵀ * ΔP + ΔP * (A - B * K) +
      (Kᵀ * (Bᵀ * ΔP - R * ΔK) + (Bᵀ * ΔP - R * ΔK)ᵀ * K) = 0 at hS_eq
    simpa only [hNK, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero] using hS_eq
  have hΔP_zero : ΔP = 0 := hlyap_uniq ΔP hMP
  have hΔK_zero : ΔK = 0 := by
    have hRΔK : R * ΔK = 0 := by
      have h1 : Bᵀ * ΔP = R * ΔK := sub_eq_zero.mp hNK
      rw [← h1, hΔP_zero, Matrix.mul_zero]
    have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
    calc ΔK = (R⁻¹ * R) * ΔK := by rw [hRinvR, Matrix.one_mul]
      _ = R⁻¹ * (R * ΔK) := Matrix.mul_assoc R⁻¹ R ΔK
      _ = 0 := by rw [hRΔK, Matrix.mul_zero]
  exact ⟨sub_eq_zero.mp hΔP_zero, sub_eq_zero.mp hΔK_zero⟩

/-- **Primal Kleinman–Newton persistence-of-excitation uniqueness and recovery**. -/
theorem eq_kleinman_of_offPolicyCoeffMatrix_mulVec_eq [DecidableEq n] [DecidableEq m]
    {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ}
    {K_next : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ)
    {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ} {a b : Fin L → ℝ}
    (hx : ∀ l : Fin L, ∀ t ∈ uIcc (a l) (b l), HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t)
    (hu₀ : ∀ l : Fin L, IntervalIntegrable u₀ volume (a l) (b l))
    (hpe : (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b)).rank =
      Fintype.card n * (Fintype.card n + 1) / 2 + Fintype.card m * Fintype.card n)
    (hP : P.IsSymm)
    (hsol : offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b) (offPolicyStateQuadMatrix x a b)
          (offPolicyStateInputMatrix x u₀ a b) R (kleinmanKSeq A B Q R K₀ k) *ᵥ
          Sum.elim P.vec K_next.vec =
        -(offPolicyStateQuadMatrix x a b *ᵥ
          (Q + (kleinmanKSeq A B Q R K₀ k)ᵀ * R * kleinmanKSeq A B Q R K₀ k).vec)) :
    P = kleinmanPSeq A B Q R K₀ k ∧ K_next = kleinmanKSeq A B Q R K₀ (k + 1) := by
  have hK_hurw := isHurwitzStable_kleinman_closedLoop hQ hR hobs hK₀ k
  have hPk_symm : (kleinmanPSeq A B Q R K₀ k).IsSymm :=
    (posDef_kleinmanPSeq hQ hR hobs hK₀ k).isHermitian.isSymm
  have hlyap_uniq : ∀ X : Matrix n n ℝ,
      (A - B * kleinmanKSeq A B Q R K₀ k)ᵀ * X + X * (A - B * kleinmanKSeq A B Q R K₀ k) = 0 →
      X = 0 := fun X hX ↦ by
    have hX' : (A - B * kleinmanKSeq A B Q R K₀ k)ᵀ * X +
        X * ((A - B * kleinmanKSeq A B Q R K₀ k)ᵀ)ᵀ = 0 := by rwa [transpose_transpose]
    exact hK_hurw.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero hX'
  exact eq_of_offPolicyCoeffMatrix_mulVec_eq hx hu₀ hR hlyap_uniq hpe hP hPk_symm
    (hsol.trans (offPolicyCoeffMatrix_mulVec_kleinman hQ hR hobs hK₀ k hx hu₀).symm)

/-- **Terminal Kleinman–Newton persistence-of-excitation uniqueness and recovery**. -/
theorem eq_antiKleinman_of_offPolicyCoeffMatrix_mulVec_eq [DecidableEq n] [DecidableEq m]
    {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ}
    {K_next : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (-(A - B * K₀)).IsHurwitzStable) (k : ℕ)
    {x : ℝ → n → ℝ} {u₀ : ℝ → m → ℝ} {a b : Fin L → ℝ}
    (hx : ∀ l : Fin L, ∀ t ∈ uIcc (a l) (b l), HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t)
    (hu₀ : ∀ l : Fin L, IntervalIntegrable u₀ volume (a l) (b l))
    (hpe : (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b)).rank =
      Fintype.card n * (Fintype.card n + 1) / 2 + Fintype.card m * Fintype.card n)
    (hP : P.IsSymm)
    (hsol : offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b) (offPolicyStateQuadMatrix x a b)
          (offPolicyStateInputMatrix x u₀ a b) R (antiKleinmanKSeq A B Q R K₀ k) *ᵥ
          Sum.elim P.vec K_next.vec =
        -(offPolicyStateQuadMatrix x a b *ᵥ
          (Q + (antiKleinmanKSeq A B Q R K₀ k)ᵀ * R * antiKleinmanKSeq A B Q R K₀ k).vec)) :
    P = antiKleinmanPSeq A B Q R K₀ k ∧ K_next = antiKleinmanKSeq A B Q R K₀ (k + 1) := by
  have hK_hurw := isHurwitzStable_neg_antiKleinman_closedLoop hQ hR hobs hK₀ k
  have hPk_symm : (antiKleinmanPSeq A B Q R K₀ k).IsSymm :=
    matrix_isSymm_neg.mp (posDef_neg_antiKleinmanPSeq hQ hR hobs hK₀ k).isHermitian.isSymm
  have hlyap_uniq : ∀ X : Matrix n n ℝ,
      (A - B * antiKleinmanKSeq A B Q R K₀ k)ᵀ * X +
        X * (A - B * antiKleinmanKSeq A B Q R K₀ k) = 0 →
      X = 0 := fun X hX ↦ by
    have hX' : (-(A - B * antiKleinmanKSeq A B Q R K₀ k))ᵀ * X +
        X * (-(A - B * antiKleinmanKSeq A B Q R K₀ k))ᵀᵀ = 0 := by
      rw [transpose_transpose, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, hX,
        neg_zero]
    exact hK_hurw.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero hX'
  exact eq_of_offPolicyCoeffMatrix_mulVec_eq hx hu₀ hR hlyap_uniq hpe hP hPk_symm
    (hsol.trans (offPolicyCoeffMatrix_mulVec_antiKleinman hQ hR hobs hK₀ k hx hu₀).symm)

end RankAndUniqueness

end PersistenceOfExcitation

/-! ### 3. Concrete `Fin 1` and `Fin 2` Witnesses -/

section ConcreteWitnesses

private lemma isHurwitzStable_smul_one_of_neg_pe {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ}
    (hc : c < 0) : (c • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  have h := isHurwitzStable_add_smul_one_iff (0 : Matrix n n ℝ) c
  rw [zero_add] at h
  refine h.mpr fun μ v hv h0v ↦ ?_
  have hμ : μ • v = 0 := by simpa using h0v.symm
  rcases smul_eq_zero.mp hμ with rfl | rfl
  · simpa using hc
  · exact (hv rfl).elim

private lemma kleinmanLyapunovMatrix_smul_one_pe {n : Type*} [Fintype n] [DecidableEq n] {s b : ℝ}
    (hsb : s - b < 0) :
    kleinmanLyapunovMatrix (s • (1 : Matrix n n ℝ)) (1 : Matrix n n ℝ) (1 : Matrix n n ℝ)
        (1 : Matrix n n ℝ) (b • (1 : Matrix n n ℝ)) =
      ((1 + b ^ 2) / (-2 * (s - b))) • (1 : Matrix n n ℝ) := by
  have hcl_eq : (s • (1 : Matrix n n ℝ)) - 1 * (b • 1) = (s - b) • 1 := by
    rw [Matrix.one_mul, sub_smul]
  have hcl : ((s • (1 : Matrix n n ℝ)) - 1 * (b • 1)).IsHurwitzStable := by
    rw [hcl_eq]; exact isHurwitzStable_smul_one_of_neg_pe hsb
  refine (eq_kleinmanLyapunovMatrix_of_lyapunov_eq_zero PosDef.one.posSemidef
    PosDef.one.posSemidef hcl ?_).symm
  rw [hcl_eq]
  simp only [transpose_smul, transpose_one, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have h1 : (1 : Matrix n n ℝ) = (1 : ℝ) • 1 := (one_smul ℝ (1 : Matrix n n ℝ)).symm
  nth_rw 3 [h1]; rw [← add_smul, ← add_smul, ← add_smul]
  have hcoeff : ((1 + b ^ 2) / (-2 * (s - b))) * (s - b) +
      (s - b) * ((1 + b ^ 2) / (-2 * (s - b))) + 1 + b * b = 0 := by
    have hne : s - b ≠ 0 := hsb.ne; field_simp; ring
  rw [hcoeff, zero_smul]

private lemma isObservable_one_one_pe {n : Type*} [Fintype n] [DecidableEq n] :
    IsObservable (1 : Matrix n n ℝ) (CFC.sqrt (1 : Matrix n n ℝ)) := by
  rw [isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 : CFC.sqrt (1 : Matrix n n ℝ) *ᵥ x = 0 := by simpa using hx 0
  have h1 := congrArg (fun v ↦ (CFC.sqrt (1 : Matrix n n ℝ))ᵀ *ᵥ v) h0
  have hsqrt : (CFC.sqrt (1 : Matrix n n ℝ))ᵀ * CFC.sqrt (1 : Matrix n n ℝ) = 1 := by
    have hsymm : (CFC.sqrt (1 : Matrix n n ℝ))ᵀ = CFC.sqrt (1 : Matrix n n ℝ) :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (1 : Matrix n n ℝ))).isHermitian.isSymm.eq
    calc (CFC.sqrt (1 : Matrix n n ℝ))ᵀ * CFC.sqrt (1 : Matrix n n ℝ)
        = CFC.sqrt (1 : Matrix n n ℝ) * CFC.sqrt (1 : Matrix n n ℝ) := by rw [hsymm]
      _ = CFC.sqrt (1 : Matrix n n ℝ) * (CFC.sqrt (1 : Matrix n n ℝ))ᵀ := by rw [hsymm]
      _ = 1 := PosDef.one.posSemidef.sqrt_mul_transpose_sqrt
  simpa [mulVec_mulVec, hsqrt] using h1

private lemma integral_deg6_poly (c₆ c₅ c₄ c₃ c₂ c₁ c₀ a b : ℝ) :
    ∫ t in a..b,
      (c₆ * t ^ 6 + c₅ * t ^ 5 + c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) =
      c₆ * (b ^ 7 - a ^ 7) / 7 + c₅ * (b ^ 6 - a ^ 6) / 6 + c₄ * (b ^ 5 - a ^ 5) / 5 +
        c₃ * (b ^ 4 - a ^ 4) / 4 + c₂ * (b ^ 3 - a ^ 3) / 3 + c₁ * (b ^ 2 - a ^ 2) / 2 +
        c₀ * (b - a) := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt
      (fun τ : ℝ ↦ c₆ * τ ^ 7 / 7 + c₅ * τ ^ 6 / 6 + c₄ * τ ^ 5 / 5 + c₃ * τ ^ 4 / 4 +
        c₂ * τ ^ 3 / 3 + c₁ * τ ^ 2 / 2 + c₀ * τ)
      (c₆ * t ^ 6 + c₅ * t ^ 5 + c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) t := by
    intro t _
    refine (((((((((hasDerivAt_pow 7 t).const_mul c₆).div_const 7).add
      (((hasDerivAt_pow 6 t).const_mul c₅).div_const 6)).add
      (((hasDerivAt_pow 5 t).const_mul c₄).div_const 5)).add
      (((hasDerivAt_pow 4 t).const_mul c₃).div_const 4)).add
      (((hasDerivAt_pow 3 t).const_mul c₂).div_const 3)).add
      (((hasDerivAt_pow 2 t).const_mul c₁).div_const 2)).add
      ((hasDerivAt_id t).const_mul c₀)).congr_deriv ?_
    norm_num
    ring
  have hc : Continuous (fun t : ℝ ↦
      c₆ * t ^ 6 + c₅ * t ^ 5 + c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)]
  ring

private lemma integral_poly_eq {f : ℝ → ℝ} {c₆ c₅ c₄ c₃ c₂ c₁ c₀ a b : ℝ}
    (hf : ∀ t : ℝ, f t =
      c₆ * t ^ 6 + c₅ * t ^ 5 + c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) :
    ∫ t in a..b, f t =
      c₆ * (b ^ 7 - a ^ 7) / 7 + c₅ * (b ^ 6 - a ^ 6) / 6 + c₄ * (b ^ 5 - a ^ 5) / 5 +
        c₃ * (b ^ 4 - a ^ 4) / 4 + c₂ * (b ^ 3 - a ^ 3) / 3 + c₁ * (b ^ 2 - a ^ 2) / 2 +
        c₀ * (b - a) := by
  rw [show f = _ from funext hf, integral_deg6_poly]

/-- **Concrete `Fin 1` off-policy recovery and persistence-of-excitation witness**. -/
theorem offPolicy_recovery_and_pe_rank_fin_one_witness :
    let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : ℝ → Fin 1 → ℝ := fun t _ ↦ t + 1
    let u₀ : ℝ → Fin 1 → ℝ := fun t _ ↦ -t
    let a : Fin 2 → ℝ := ![0, 1]
    let b : Fin 2 → ℝ := ![1, 2]
    Nontrivial (Matrix (Fin 1) (Fin 1) ℝ) ∧
      (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b)).rank =
        Fintype.card (Fin 1) * (Fintype.card (Fin 1) + 1) / 2 +
          Fintype.card (Fin 1) * Fintype.card (Fin 1) ∧
      (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x (0 : ℝ → Fin 1 → ℝ) a b)).rank <
        Fintype.card (Fin 1) * (Fintype.card (Fin 1) + 1) / 2 +
          Fintype.card (Fin 1) * Fintype.card (Fin 1) ∧
      (∀ (P K_next : Matrix (Fin 1) (Fin 1) ℝ), P.IsSymm →
        offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b)
            (offPolicyStateQuadMatrix x a b) (offPolicyStateInputMatrix x u₀ a b) I1
            ((2 : ℝ) • I1) *ᵥ Sum.elim P.vec K_next.vec =
          -(offPolicyStateQuadMatrix x a b *ᵥ
            (I1 + ((2 : ℝ) • I1)ᵀ * I1 * ((2 : ℝ) • I1)).vec) →
        P = (5 / 2 : ℝ) • I1 ∧ K_next = (5 / 2 : ℝ) • I1) ∧
      (∀ (P K_next : Matrix (Fin 1) (Fin 1) ℝ), P.IsSymm →
        offPolicyCoeffMatrix (offPolicyStateDiffMatrix x a b)
            (offPolicyStateQuadMatrix x a b) (offPolicyStateInputMatrix x u₀ a b) I1 0 *ᵥ
          Sum.elim P.vec K_next.vec =
          -(offPolicyStateQuadMatrix x a b *ᵥ (I1 + (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * I1 * 0).vec) →
        P = (-1 / 2 : ℝ) • I1 ∧ K_next = (-1 / 2 : ℝ) • I1) := by
  intro I1 x u₀ a b
  have hnt : Nontrivial (Matrix (Fin 1) (Fin 1) ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 1) (0 : Fin 1))⟩⟩
  have hquad_eval : ∀ r s : ℝ, ∫ t in r..s, (t + 1) * (t + 1) =
      (s ^ 3 - r ^ 3) / 3 + (s ^ 2 - r ^ 2) + (s - r) := fun r s ↦ by
    rw [integral_poly_eq (c₆ := 0) (c₅ := 0) (c₄ := 0) (c₃ := 0) (c₂ := 1) (c₁ := 2) (c₀ := 1)
      fun t ↦ by ring]; ring
  have hinp_eval : ∀ r s : ℝ, ∫ t in r..s, (t + 1) * t =
      (s ^ 3 - r ^ 3) / 3 + (s ^ 2 - r ^ 2) / 2 := fun r s ↦ by
    rw [integral_poly_eq (c₆ := 0) (c₅ := 0) (c₄ := 0) (c₃ := 0) (c₂ := 1) (c₁ := 1) (c₀ := 0)
      fun t ↦ by ring]; ring
  have hcard : Fintype.card (Fin 1) * (Fintype.card (Fin 1) + 1) / 2 +
      Fintype.card (Fin 1) * Fintype.card (Fin 1) = 2 := by decide
  have hpe : (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
      (offPolicyStateInputMatrix x u₀ a b)).rank =
      Fintype.card (Fin 1) * (Fintype.card (Fin 1) + 1) / 2 +
        Fintype.card (Fin 1) * Fintype.card (Fin 1) := by
    apply le_antisymm (rank_fromCols_offPolicyStateQuadMatrix_le x u₀ a b)
    rw [hcard, le_rank_iff_exists_det_submatrix_ne_zero]
    let c : Fin 2 ↪ (Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1) :=
      ⟨fun i ↦ if i = 0 then Sum.inl (0, 0) else Sum.inr (0, 0),
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    have hc0 : c 0 = Sum.inl (0, 0) := rfl
    have hc1 : c 1 = Sum.inr (0, 0) := rfl
    refine ⟨Function.Embedding.refl (Fin 2), c, ?_⟩
    rw [det_fin_two]
    simp only [Matrix.submatrix_apply, Function.Embedding.refl_apply, hc0, hc1]
    simp [fromCols_apply_inl, fromCols_apply_inr,
      offPolicyStateQuadMatrix_apply, offPolicyStateInputMatrix_apply,
      x, u₀, a, b, hquad_eval, hinp_eval]
    norm_num
  have hdefic : (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
      (offPolicyStateInputMatrix x (0 : ℝ → Fin 1 → ℝ) a b)).rank <
      Fintype.card (Fin 1) * (Fintype.card (Fin 1) + 1) / 2 +
        Fintype.card (Fin 1) * Fintype.card (Fin 1) := by
    rw [offPolicyStateInputMatrix_zero]
    exact lt_of_le_of_lt (rank_fromCols_offPolicyStateQuadMatrix_zero_le x a b) (by decide)
  have hx : ∀ l : Fin 2, ∀ t ∈ uIcc (a l) (b l),
      HasDerivAt x (I1 *ᵥ x t + I1 *ᵥ u₀ t) t := by
    intro l t _; rw [hasDerivAt_pi]; intro i; fin_cases i
    refine ((hasDerivAt_id t).add_const (1 : ℝ)).congr_deriv ?_
    simp [I1, x, u₀, Matrix.one_mulVec]
  have hu₀ : ∀ l : Fin 2, IntervalIntegrable u₀ volume (a l) (b l) :=
    fun l ↦ (continuous_pi fun _ : Fin 1 ↦ continuous_neg).intervalIntegrable (a l) (b l)
  have hK₀_stab : (I1 - I1 * ((2 : ℝ) • I1)).IsHurwitzStable := by
    have heq : I1 - I1 * ((2 : ℝ) • I1) = (-1 : ℝ) • I1 := by
      dsimp only [I1]; ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [heq]; exact isHurwitzStable_smul_one_of_neg_pe (by norm_num)
  have hK₀_anti : (-(I1 - I1 * 0)).IsHurwitzStable := by
    dsimp only [I1]; simpa using isHurwitzStable_smul_one_of_neg_pe (n := Fin 1) (c := -1) (by
      norm_num)
  have h1 : I1 = (1 : ℝ) • I1 := (one_smul ℝ I1).symm
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = (0 : ℝ) • I1 := (zero_smul ℝ I1).symm
  have hP0_eq : kleinmanPSeq I1 I1 I1 I1 ((2 : ℝ) • I1) 0 = (5 / 2 : ℝ) • I1 := by
    rw [kleinmanPSeq_zero]; nth_rw 1 [h1]; dsimp only [I1]
    rw [kleinmanLyapunovMatrix_smul_one_pe (by norm_num)]; congr 1; norm_num
  have hK1_eq : kleinmanKSeq I1 I1 I1 I1 ((2 : ℝ) • I1) 1 = (5 / 2 : ℝ) • I1 := by
    rw [kleinmanKSeq_succ, hP0_eq, careGain_def]; dsimp only [I1]; simp
  have hnegB (K : Matrix (Fin 1) (Fin 1) ℝ) :
      kleinmanLyapunovMatrix (-1 : Matrix (Fin 1) (Fin 1) ℝ) (-1) 1 1 K =
        kleinmanLyapunovMatrix ((-1 : ℝ) • 1) 1 1 1 (-K) := by
    simp only [kleinmanLyapunovMatrix_def, neg_one_smul, Matrix.neg_mul, Matrix.mul_neg,
      transpose_neg, neg_neg]
  have hPb0_eq : antiKleinmanPSeq I1 I1 I1 I1 0 0 = (-1 / 2 : ℝ) • I1 := by
    rw [antiKleinmanPSeq_zero]; dsimp only [I1]; rw [hnegB, neg_zero, h0]
    rw [kleinmanLyapunovMatrix_smul_one_pe (by norm_num), ← neg_smul]; congr 1; norm_num
  have hKb1_eq : antiKleinmanKSeq I1 I1 I1 I1 0 1 = (-1 / 2 : ℝ) • I1 := by
    rw [antiKleinmanKSeq_succ, hPb0_eq, careGain_def]; dsimp only [I1]; simp
  refine ⟨hnt, hpe, hdefic, fun P K_next hP hsol ↦ ?_, fun P K_next hP hsol ↦ ?_⟩
  · have hrec := eq_kleinman_of_offPolicyCoeffMatrix_mulVec_eq PosDef.one.posSemidef PosDef.one
      isObservable_one_one_pe hK₀_stab 0 hx hu₀ hpe hP (by simpa [I1] using hsol)
    rwa [hP0_eq, hK1_eq] at hrec
  · have hrec := eq_antiKleinman_of_offPolicyCoeffMatrix_mulVec_eq PosDef.one.posSemidef PosDef.one
      isObservable_one_one_pe hK₀_anti 0 hx hu₀ hpe hP (by simpa [I1] using hsol)
    rwa [hPb0_eq, hKb1_eq] at hrec

/-- **Concrete `Fin 2` persistence-of-excitation rank attainment and deficiency witness**. -/
theorem offPolicy_pe_rank_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![t ^ 3 + t, 3 * t ^ 2 + 1]
    let u₀ : ℝ → Fin 1 → ℝ := fun t ↦ ![6 * t]
    let a : Fin 5 → ℝ := ![-1, -2, -3, 0, 0]
    let b : Fin 5 → ℝ := ![1, 2, 3, 1, 2]
    Nontrivial (Matrix (Fin 2) (Fin 1) ℝ) ∧
      (∀ l : Fin 5, ∀ t ∈ uIcc (a l) (b l), HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t) ∧
      (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b)).rank =
        Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) / 2 +
          Fintype.card (Fin 1) * Fintype.card (Fin 2) ∧
      (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x (0 : ℝ → Fin 1 → ℝ) a b)).rank <
        Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) / 2 +
          Fintype.card (Fin 1) * Fintype.card (Fin 2) := by
  intro A B x u₀ a b
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 1) ℝ) :=
    ⟨⟨(0 : Matrix (Fin 2) (Fin 1) ℝ), Matrix.of fun _ _ ↦ 1,
      fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 2) (0 : Fin 1))⟩⟩
  have hx : ∀ l : Fin 5, ∀ t ∈ uIcc (a l) (b l), HasDerivAt x (A *ᵥ x t + B *ᵥ u₀ t) t := by
    intro l t _; rw [hasDerivAt_pi]; intro i; fin_cases i
    · refine ((hasDerivAt_pow 3 t).add (hasDerivAt_id t)).congr_deriv ?_
      simp [A, B, x, u₀]
    · refine (((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).add_const (1 : ℝ)).congr_deriv ?_
      simp [A, B, x, u₀]; ring
  have hdefic : (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
      (offPolicyStateInputMatrix x (0 : ℝ → Fin 1 → ℝ) a b)).rank <
      Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) / 2 +
        Fintype.card (Fin 1) * Fintype.card (Fin 2) := by
    rw [offPolicyStateInputMatrix_zero]
    exact lt_of_le_of_lt (rank_fromCols_offPolicyStateQuadMatrix_zero_le x a b) (by decide)
  have hi00 : ∀ r s : ℝ, ∫ t in r..s, (t ^ 3 + t) * (t ^ 3 + t) =
      (s ^ 7 - r ^ 7) / 7 + 2 * (s ^ 5 - r ^ 5) / 5 + (s ^ 3 - r ^ 3) / 3 := fun r s ↦ by
    rw [integral_poly_eq (c₆ := 1) (c₅ := 0) (c₄ := 2) (c₃ := 0) (c₂ := 1) (c₁ := 0) (c₀ := 0)
      fun t ↦ by ring]; ring
  have hi01 : ∀ r s : ℝ, ∫ t in r..s, (t ^ 3 + t) * (3 * t ^ 2 + 1) =
      3 * (s ^ 6 - r ^ 6) / 6 + 4 * (s ^ 4 - r ^ 4) / 4 + (s ^ 2 - r ^ 2) / 2 := fun r s ↦ by
    rw [integral_poly_eq (c₆ := 0) (c₅ := 3) (c₄ := 0) (c₃ := 4) (c₂ := 0) (c₁ := 1) (c₀ := 0)
      fun t ↦ by ring]; ring
  have hi11 : ∀ r s : ℝ, ∫ t in r..s, (3 * t ^ 2 + 1) * (3 * t ^ 2 + 1) =
      9 * (s ^ 5 - r ^ 5) / 5 + 6 * (s ^ 3 - r ^ 3) / 3 + (s - r) := fun r s ↦ by
    rw [integral_poly_eq (c₆ := 0) (c₅ := 0) (c₄ := 9) (c₃ := 0) (c₂ := 6) (c₁ := 0) (c₀ := 1)
      fun t ↦ by ring]; ring
  have hu0 : ∀ r s : ℝ, ∫ t in r..s, (t ^ 3 + t) * (6 * t) =
      6 * (s ^ 5 - r ^ 5) / 5 + 6 * (s ^ 3 - r ^ 3) / 3 := fun r s ↦ by
    rw [integral_poly_eq (c₆ := 0) (c₅ := 0) (c₄ := 6) (c₃ := 0) (c₂ := 6) (c₁ := 0) (c₀ := 0)
      fun t ↦ by ring]; ring
  have hu1 : ∀ r s : ℝ, ∫ t in r..s, (3 * t ^ 2 + 1) * (6 * t) =
      18 * (s ^ 4 - r ^ 4) / 4 + 6 * (s ^ 2 - r ^ 2) / 2 := fun r s ↦ by
    rw [integral_poly_eq (c₆ := 0) (c₅ := 0) (c₄ := 0) (c₃ := 18) (c₂ := 0) (c₁ := 6) (c₀ := 0)
      fun t ↦ by ring]; ring
  have hcard : Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) / 2 +
      Fintype.card (Fin 1) * Fintype.card (Fin 2) = 5 := by decide
  have hpe : (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
      (offPolicyStateInputMatrix x u₀ a b)).rank =
      Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) / 2 +
        Fintype.card (Fin 1) * Fintype.card (Fin 2) := by
    apply le_antisymm (rank_fromCols_offPolicyStateQuadMatrix_le x u₀ a b)
    rw [hcard, le_rank_iff_exists_det_submatrix_ne_zero]
    let colFun : Fin 3 ⊕ Fin 2 → (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 1) := Sum.elim
      (fun i ↦ if i = 0 then Sum.inl (0, 0) else if i = 1 then Sum.inl (1, 1) else Sum.inr (0, 0))
      (fun j ↦ if j = 0 then Sum.inl (0, 1) else Sum.inr (1, 0))
    have hcol_inj : Function.Injective colFun := by
      intro p q hpq
      rcases p with p | p <;> rcases q with q | q <;>
        fin_cases p <;> fin_cases q <;> simp [colFun] at hpq ⊢
    let e : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
    let c : Fin 5 ↪ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 1) :=
      ⟨colFun ∘ e.symm, hcol_inj.comp e.symm.injective⟩
    refine ⟨Function.Embedding.refl (Fin 5), c, ?_⟩
    let M₅ : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
      ((Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b)).submatrix (Function.Embedding.refl (Fin 5))
          c).submatrix
        e e
    have hsub_eq : (Matrix.fromCols (offPolicyStateQuadMatrix x a b)
        (offPolicyStateInputMatrix x u₀ a b)).submatrix (Function.Embedding.refl (Fin 5)) c =
        M₅.submatrix e.symm e.symm := by
      ext i j; simp [M₅]
    rw [hsub_eq, det_submatrix_equiv_self e.symm M₅, ← fromBlocks_toBlocks M₅]
    have h12 : M₅.toBlocks₁₂ = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [M₅, toBlocks₁₂, c, colFun, e, fromCols_apply_inl, fromCols_apply_inr,
          offPolicyStateQuadMatrix_apply, offPolicyStateInputMatrix_apply, x, u₀, a, b,
          hi01, hu1]; norm_num [finSumFinEquiv])
    rw [h12, det_fromBlocks_zero₁₂]
    have hdet11 : M₅.toBlocks₁₁.det ≠ 0 := by
      rw [det_fin_three]
      simp [M₅, toBlocks₁₁, c, colFun, e, fromCols_apply_inl,
        fromCols_apply_inr, offPolicyStateQuadMatrix_apply, offPolicyStateInputMatrix_apply,
        x, u₀, a, b, hi00, hi11, hu0]
      norm_num [finSumFinEquiv]
    have hdet22 : M₅.toBlocks₂₂.det ≠ 0 := by
      rw [det_fin_two]
      simp [M₅, toBlocks₂₂, c, colFun, e, fromCols_apply_inl,
        fromCols_apply_inr, offPolicyStateQuadMatrix_apply, offPolicyStateInputMatrix_apply,
        x, u₀, a, b, hi01, hu1]
      norm_num [finSumFinEquiv]
    exact mul_ne_zero hdet11 hdet22
  exact ⟨hnt, hx, hpe, hdefic⟩

end ConcreteWitnesses

end Matrix
