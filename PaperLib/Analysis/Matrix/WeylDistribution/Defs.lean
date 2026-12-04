/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import TauCeti.Analysis.Matrix.SpectralMeasure.SingularValues

import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Topology.Instances.Matrix

/-!
# Weyl Singular-Value and Eigenvalue Distributions and Zero-Distributed Sequences

Foundational theory of normalized Weyl singular-value and eigenvalue averages, Weyl singular-value
and eigenvalue distributions (`A_k ∼_σ f` and `A_k ∼_λ f`) for growing-dimension complex matrices,
zero-distributed matrix sequences (`Z_k ∼_σ 0`), invariance and Hermitian reduction properties,
sufficient criteria and algebraic closure, and low-rank-plus-small-norm splitting characterizations
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Matrix.weylSingularValueAvg`: normalized average of a test function over the
  `min (card m) (card n)` leading singular values of a complex matrix.
- `PaperLib.Matrix.weylEigenvalueAvg`: normalized average of a test function over the
  characteristic roots of a square complex matrix counted with algebraic multiplicity.
- `PaperLib.Matrix.weylSingularValueSymbolAvg`, `PaperLib.Matrix.weylEigenvalueSymbolAvg`:
  symbol-side integral Weyl averages over `(Ω, μ)`.
- `PaperLib.Matrix.IsWeylSingularValueDist`: Weyl singular-value distribution (`A_k ∼_σ f`).
- `PaperLib.Matrix.IsWeylEigenvalueDist`: Weyl eigenvalue distribution (`A_k ∼_λ f`).
- `PaperLib.Matrix.IsWeylZeroDistributed`: zero-distributed matrix sequence (`Z_k ∼_σ 0`).

## Main results

- **Invariance, continuity, and Hermitian reduction**:
  `PaperLib.Matrix.weylSingularValueAvg_conjTranspose`,
  `PaperLib.Matrix.weylSingularValueAvg_unitary_mul`,
  `PaperLib.Matrix.weylSingularValueAvg_mul_unitary`,
  `PaperLib.Matrix.weylEigenvalueAvg_units_conj`,
  `PaperLib.Matrix.weylSingularValueAvg_eq_weylEigenvalueAvg_of_isHermitian`,
  `PaperLib.Matrix.continuous_weylSingularValueAvg`,
  `PaperLib.Matrix.continuous_weylEigenvalueAvg`,
  `PaperLib.Matrix.IsWeylEigenvalueDist.isWeylSingularValueDist_of_isHermitian`.
- **Zero-distributed equivalence, criteria, and algebraic closure**:
  `PaperLib.Matrix.isWeylZeroDistributed_iff_isWeylSingularValueDist_zero`,
  `PaperLib.Matrix.isWeylZeroDistributed_of_l2OpNorm_tendsto_zero`,
  `PaperLib.Matrix.isWeylZeroDistributed_of_rank_isLittleO`,
  `PaperLib.Matrix.isWeylZeroDistributed_of_schattenOne_isLittleO`,
  `PaperLib.Matrix.isWeylZeroDistributed_of_schattenTwo_sq_isLittleO`,
  `PaperLib.Matrix.isWeylZeroDistributed_add`, `PaperLib.Matrix.isWeylZeroDistributed_sub`,
  `PaperLib.Matrix.isWeylZeroDistributed_smul`,
  `PaperLib.Matrix.isWeylZeroDistributed_conjTranspose`,
  `PaperLib.Matrix.isWeylZeroDistributed_mul_left`,
  `PaperLib.Matrix.isWeylZeroDistributed_mul_left_square`,
  `PaperLib.Matrix.isWeylZeroDistributed_mul_right_square`.
- **Splitting characterizations**:
  `PaperLib.Matrix.exists_add_rank_le_l2_opNorm_le`,
  `PaperLib.Matrix.exists_isHermitian_add_rank_le_l2_opNorm_le`,
  `PaperLib.Matrix.IsWeylZeroDistributed.exists_splitting`,
  `PaperLib.Matrix.isWeylZeroDistributed_iff_exists_splitting`,
  `PaperLib.Matrix.IsWeylZeroDistributed.exists_hermitian_splitting`.

## References

- U. Grenander and G. Szegő, *Toeplitz Forms and Their Applications*, University of California
  Press, 1958, `doi:10.1525/9780520355408`.
- A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, Springer, 1990,
  `doi:10.1007/978-3-662-02652-6`.
- C. Garoni and S. Serra-Capizzano, *Generalized Locally Toeplitz Sequences: Theory and
  Applications*, Springer, 2017, `doi:10.1007/978-3-319-53679-8`.
- P. Tilli, *Locally Toeplitz sequences: spectral properties and applications*, Linear Algebra
  Appl. **278** (1998), no. 1–3, 91–120, `doi:10.1016/s0024-3795(97)10079-9`.
- S. Serra-Capizzano, *Generalized locally Toeplitz sequences: spectral analysis and applications
  to discretized partial differential equations*, Linear Algebra Appl. **366** (2003), 371–402,
  `doi:10.1016/s0024-3795(02)00504-9`.
- S. V. Parter, *On the distribution of the singular values of Toeplitz matrices*, Linear Algebra
  Appl. **80** (1986), 115–130, `doi:10.1016/0024-3795(86)90280-6`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Topology _root_.Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace PaperLib.Matrix

/-! ### Private Helpers -/

section Helpers

open scoped Matrix.Norms.L2Operator

private def toRectCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
  LinearMap.toContinuousLinearMap A.toEuclideanLin

private lemma singularValues_toRectCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : ℕ) :
    ((toRectCLM A).singularValue i : ℝ) = (toEuclideanLin A).singularValues i := by
  simpa [toRectCLM] using
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues (toRectCLM A) i

private lemma singularValues_add_index_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) (i j : ℕ) :
    (toEuclideanLin (A + B)).singularValues (i + j) ≤
      (toEuclideanLin A).singularValues i + (toEuclideanLin B).singularValues j := by
  have hadd : toRectCLM (A + B) = toRectCLM A + toRectCLM B := by ext x; simp [toRectCLM]
  have h : ((toRectCLM (A + B)).singularValue (i + j) : ℝ) ≤
      ((toRectCLM A).singularValue i : ℝ) + ((toRectCLM B).singularValue j : ℝ) := by
    exact_mod_cast hadd ▸ (toRectCLM A).singularValue_add_index_le (toRectCLM B) i j
  simpa only [singularValues_toRectCLM] using h

private lemma singularValues_add_rank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A R : Matrix m n ℂ) (i : ℕ) :
    (toEuclideanLin (A + R)).singularValues (i + R.rank) ≤ (toEuclideanLin A).singularValues i := by
  have hrk : (toRectCLM R).rank = (R.rank : Cardinal) := by
    change Module.rank ℂ (LinearMap.range R.toEuclideanLin) = (R.rank : Cardinal)
    rw [rank_eq_finrank_range_toEuclideanLin, Module.finrank_eq_rank]
  have h0 : (toEuclideanLin R).singularValues R.rank = 0 := by
    rw [← singularValues_toRectCLM,
      ContinuousLinearMap.singularValue_eq_zero_of_rank_le (le_of_eq hrk), NNReal.coe_zero]
  simpa [h0] using singularValues_add_index_le A R i R.rank

private lemma singularValues_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : (toEuclideanLin (-A)).singularValues = (toEuclideanLin A).singularValues :=
  LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by simp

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

private lemma singularValues_submatrix_equiv {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n ℂ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (toEuclideanLin (A.submatrix e₁ e₂)).singularValues = (toEuclideanLin A).singularValues := by
  have hlin : toEuclideanLin (A.submatrix e₁ e₂) =
      (euclideanSpaceEquiv e₁).symm.toLinearMap ∘ₗ
        (toEuclideanLin A ∘ₗ (euclideanSpaceEquiv e₂).toLinearMap) := by
    ext x i'
    simp only [toLpLin_apply, mulVec, dotProduct, submatrix_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    exact (Finset.sum_congr rfl fun j' _ ↦ by simp).trans
      (e₂.sum_comp fun j ↦ A (e₁ i') j * x.ofLp (e₂.symm j))
  rw [hlin]
  change (((euclideanSpaceEquiv e₁).symm : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m') ∘ₗ
    (toEuclideanLin A ∘ₗ ((euclideanSpaceEquiv e₂ :
      EuclideanSpace ℂ n' →ₗ[ℂ] EuclideanSpace ℂ n)))).singularValues = _
  rw [LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma exists_abs_le_of_compactSupport {X : Type*} [TopologicalSpace X] {F : X → ℝ}
    (hFc : Continuous F) (hFs : HasCompactSupport F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, |F x| ≤ C := by
  rcases Set.eq_empty_or_nonempty (Set.range F) with hne | _
  · exact ⟨0, le_rfl, fun x ↦ absurd ⟨x, rfl⟩ (hne ▸ Set.notMem_empty (F x))⟩
  · obtain ⟨C₁, hC₁⟩ := (hFs.isCompact_range hFc).bddAbove
    obtain ⟨C₂, hC₂⟩ := (hFs.isCompact_range hFc).bddBelow
    refine ⟨max 0 (max C₁ (-C₂)), le_max_left _ _, fun x ↦ abs_le.mpr
      ⟨neg_le.mp (((neg_le_neg (hC₂ ⟨x, rfl⟩)).trans (le_max_right _ _)).trans (le_max_right _ _)),
       (hC₁ ⟨x, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))⟩⟩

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
      ← rank_eq_finrank_range_toEuclideanLin] at hpos :
      Finset.univ.filter (fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        ε ≤ (toEuclideanLin A).singularValues j) ⊆ S)).trans ?_
  rw [← Fintype.card_coe]
  exact (Fintype.card_le_of_injective f fun _ _ h ↦
    Subtype.ext (Fin.ext (congrArg (fun z : Fin A.rank ↦ z.val) h))).trans_eq (Fintype.card_fin _)

private lemma singularValues_eq_abs_eigenvalues_perm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ π : Fin (Fintype.card n) ≃ n, ∀ j : Fin (Fintype.card n),
      (toEuclideanLin A).singularValues j = |hA.eigenvalues (π j)| := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let π : Fin (Fintype.card n) ≃ n := (Tuple.sortDesc fun i ↦ |hA.eigenvalues (e i)|).trans e
  refine ⟨π, fun j ↦ ?_⟩
  have hspec : A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, _root_.Matrix.star_eq_conjTranspose,
      Function.comp_def] using
      hA.spectral_theorem
  have hsv : (toEuclideanLin A).singularValues =
      (toEuclideanLin (diagonal fun i : n ↦ (hA.eigenvalues i : ℂ))).singularValues := by
    conv_lhs => rw [hspec]
    rw [show (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ =
        ((star hA.eigenvectorUnitary : unitaryGroup n ℂ) : Matrix n n ℂ) by rfl,
      singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul]
  rw [hsv]
  have hdiag := _root_.Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun n ℂ)
    (fun i : n ↦ (hA.eigenvalues i : ℂ)) π (fun a b hab ↦ by
      simpa [π, Complex.norm_real] using Tuple.antitone_sortDesc
        (fun i ↦ |hA.eigenvalues (e i)|) hab) j
  rw [← toEuclideanLin_eq_toLin_orthonormal] at hdiag
  simpa [Complex.norm_real] using hdiag

end Helpers

/-! ### Section 1: Normalized Weyl Averages and Symbol Integrability -/

section Averages

/-- Normalized average of `F : ℝ → ℝ` over the `min (card m) (card n)` leading singular values
of `A : Matrix m n ℂ`. Totalizes to `0` when `min (card m) (card n) = 0`. -/
@[expose] def weylSingularValueAvg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (F : ℝ → ℝ) : ℝ :=
  ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ *
    ∑ j : Fin (min (Fintype.card m) (Fintype.card n)), F ((toEuclideanLin A).singularValues j)

theorem weylSingularValueAvg_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (F : ℝ → ℝ) :
    weylSingularValueAvg A F = ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin (min (Fintype.card m) (Fintype.card n)),
        F ((toEuclideanLin A).singularValues j) := rfl

@[simp] theorem weylSingularValueAvg_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) (F : ℝ → ℝ) :
    weylSingularValueAvg Aᴴ F = weylSingularValueAvg A F := by
  have hmin := min_comm (Fintype.card n) (Fintype.card m)
  have hsv : (toEuclideanLin Aᴴ).singularValues = (toEuclideanLin A).singularValues := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [weylSingularValueAvg_def, weylSingularValueAvg_def, hsv]
  congr 1; · rw [hmin]
  · exact Fintype.sum_equiv (finCongr hmin) _ _ fun j ↦ by simp

@[simp] theorem weylSingularValueAvg_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (U : unitaryGroup m ℂ) (A : Matrix m n ℂ) (F : ℝ → ℝ) :
    weylSingularValueAvg ((U : Matrix m m ℂ) * A) F = weylSingularValueAvg A F := by
  simp only [weylSingularValueAvg_def, singularValues_toEuclideanLin_unitary_mul]

@[simp] theorem weylSingularValueAvg_mul_unitary {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (U : unitaryGroup n ℂ) (F : ℝ → ℝ) :
    weylSingularValueAvg (A * (U : Matrix n n ℂ)) F = weylSingularValueAvg A F := by
  simp only [weylSingularValueAvg_def, singularValues_toEuclideanLin_mul_unitary]

@[simp] theorem weylSingularValueAvg_submatrix {m n m' n' : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n ℂ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) (F : ℝ → ℝ) :
    weylSingularValueAvg (A.submatrix e₁ e₂) F = weylSingularValueAvg A F := by
  rw [weylSingularValueAvg_def, weylSingularValueAvg_def,
    singularValues_submatrix_equiv A e₁ e₂, Fintype.card_congr e₁, Fintype.card_congr e₂]

theorem weylSingularValueAvg_sub_fun {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (F G : ℝ → ℝ) :
    weylSingularValueAvg A (F - G) = weylSingularValueAvg A F - weylSingularValueAvg A G := by
  simp only [weylSingularValueAvg_def, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

theorem abs_weylSingularValueAvg_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ x : ℝ, |F x| ≤ C) :
    |weylSingularValueAvg A F| ≤ C := by
  rw [weylSingularValueAvg_def, abs_mul, abs_inv, Nat.abs_cast]
  rcases eq_or_ne (min (Fintype.card m) (Fintype.card n)) 0 with h0 | hne
  · simpa [h0] using hC
  · have hpos : (0 : ℝ) < min (Fintype.card m) (Fintype.card n) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hF _).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))) (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])

@[simp] theorem weylSingularValueAvg_zero_matrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty m] [Nonempty n] (F : ℝ → ℝ) :
    weylSingularValueAvg (0 : Matrix m n ℂ) F = F 0 := by
  have hpos : ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_min Fintype.card_pos Fintype.card_pos).ne'
  rw [weylSingularValueAvg_def]
  simp only [map_zero, LinearMap.singularValues_zero, Finsupp.zero_apply, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

theorem weylSingularValueAvg_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (F : ℝ → ℝ) :
    weylSingularValueAvg (diagonal d) F = ((Fintype.card n : ℕ) : ℝ)⁻¹ * ∑ i : n, F ‖d i‖ := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let π : Fin (Fintype.card n) ≃ n := (Tuple.sortDesc fun j ↦ ‖d (e j)‖).trans e
  rw [weylSingularValueAvg_def, min_self]; congr 1
  have hterm : ∀ j : Fin (Fintype.card n),
      (toEuclideanLin (diagonal d)).singularValues j = ‖d (π j)‖ := fun j ↦ by
    have hdiag := _root_.Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun n ℂ) d π
      (fun a b hab ↦ Tuple.antitone_sortDesc (fun j ↦ ‖d (e j)‖) hab) j
    rwa [← toEuclideanLin_eq_toLin_orthonormal] at hdiag
  simp_rw [hterm]; exact π.sum_comp fun i ↦ F ‖d i‖

theorem weylSingularValueAvg_eq_integral_singularValueMeasure {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n] (hle : Fintype.card n ≤ Fintype.card m)
    (A : Matrix m n ℂ) (F : ℝ → ℝ) :
    weylSingularValueAvg A F = ∫ x, F x ∂(A.singularValueMeasure : Measure ℝ) := by
  rw [integral_singularValueMeasure, smul_eq_mul, weylSingularValueAvg_def, min_eq_right hle]

@[continuity, fun_prop]
theorem continuous_weylSingularValueAvg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {F : ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun A : Matrix m n ℂ ↦ weylSingularValueAvg A F) := by
  classical
  let bd : Matrix m n ℂ → {B : Matrix (m ⊕ n) (m ⊕ n) ℂ // B.IsHermitian} :=
    fun A ↦ ⟨blockDilation A, isHermitian_blockDilation A⟩
  have hbd : Continuous bd := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    rcases i with i | i <;> rcases j with j | j
    · simp only [blockDilation_apply_inl_inl]; exact continuous_const
    · simp only [blockDilation_apply_inl_inr]; exact continuous_id.matrix_elem i j
    · simp only [blockDilation_apply_inr_inl]; exact (continuous_id.matrix_elem j i).star
    · simp only [blockDilation_apply_inr_inr]; exact continuous_const) _
  have hsv : ∀ k : Fin (min (Fintype.card m) (Fintype.card n)),
      Continuous fun A : Matrix m n ℂ ↦ (toEuclideanLin A).singularValues k := fun k ↦ by
    let k' : Fin (Fintype.card (m ⊕ n)) :=
      k.castLE (by rw [Fintype.card_sum]; exact (min_le_left _ _).trans (Nat.le_add_right _ _))
    rw [show (fun A : Matrix m n ℂ ↦ (toEuclideanLin A).singularValues k) =
      fun A ↦ (bd A).2.eigenvalues₀ k' from funext fun A ↦
        (eigenvalues₀_blockDilation_of_lt_min A (k := k') k.isLt).symm]
    exact (continuous_apply k').comp (continuous_eigenvalues₀.comp hbd)
  simp_rw [weylSingularValueAvg_def]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦ hF.comp (hsv k))

/-- Normalized average of `F : ℂ → ℝ` over the characteristic roots of `A : Matrix n n ℂ`,
counted with algebraic multiplicity. Totalizes to `0` when `Fintype.card n = 0`. -/
@[expose] def weylEigenvalueAvg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (F : ℂ → ℝ) : ℝ :=
  ((Fintype.card n : ℕ) : ℝ)⁻¹ * (A.charpoly.roots.map F).sum

theorem weylEigenvalueAvg_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (F : ℂ → ℝ) :
    weylEigenvalueAvg A F = ((Fintype.card n : ℕ) : ℝ)⁻¹ * (A.charpoly.roots.map F).sum := rfl

@[simp] theorem weylEigenvalueAvg_of_isEmpty {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n]
    (A : Matrix n n ℂ) (F : ℂ → ℝ) : weylEigenvalueAvg A F = 0 := by simp [weylEigenvalueAvg_def]

theorem weylEigenvalueAvg_eq_integral_eigenvalueMeasure {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix n n ℂ) (F : ℂ → ℝ) :
    weylEigenvalueAvg A F = ∫ z, F z ∂(A.eigenvalueMeasure : Measure ℂ) := by
  rw [integral_eigenvalueMeasure, smul_eq_mul, weylEigenvalueAvg_def]

theorem weylEigenvalueAvg_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (F : ℂ → ℝ) :
    weylEigenvalueAvg A F = ((Fintype.card n : ℕ) : ℝ)⁻¹ * ∑ i : n, F (hA.eigenvalues i) := by
  rw [weylEigenvalueAvg_def, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map,
    Finset.sum_eq_multiset_sum]; rfl

theorem weylEigenvalueAvg_eq_sum_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (F : ℂ → ℝ) :
    weylEigenvalueAvg A F =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ * ∑ i : Fin (Fintype.card n), F (hA.eigenvalues₀ i) := by
  rw [weylEigenvalueAvg_eq_sum_eigenvalues hA]; congr 1
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  exact (e.sum_comp fun i ↦ F (hA.eigenvalues i)).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [hA.eigenvalues_apply_equivOfCardEq])

theorem weylSingularValueAvg_eq_weylEigenvalueAvg_of_isHermitian {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) (F : ℝ → ℝ) :
    weylSingularValueAvg A F = weylEigenvalueAvg A (fun z ↦ F ‖z‖) := by
  obtain ⟨π, hπ⟩ := singularValues_eq_abs_eigenvalues_perm hA
  rw [weylSingularValueAvg_def, min_self, weylEigenvalueAvg_eq_sum_eigenvalues hA]; congr 1
  simp_rw [hπ]; simpa [Complex.norm_real] using π.sum_comp fun i ↦ F |hA.eigenvalues i|

@[simp] theorem weylEigenvalueAvg_units_conj {n : Type*} [Fintype n] [DecidableEq n]
    (M : (Matrix n n ℂ)ˣ) (A : Matrix n n ℂ) (F : ℂ → ℝ) :
    weylEigenvalueAvg (M.val * A * M.val⁻¹) F = weylEigenvalueAvg A F := by
  simp only [weylEigenvalueAvg_def, charpoly_units_conj]

@[simp] theorem weylEigenvalueAvg_submatrix {n n' : Type*} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] (e : n' ≃ n) (A : Matrix n n ℂ) (F : ℂ → ℝ) :
    weylEigenvalueAvg (A.submatrix e e) F = weylEigenvalueAvg A F := by
  have hsub : A.submatrix e e = reindex e.symm e.symm A := rfl
  rw [weylEigenvalueAvg_def, weylEigenvalueAvg_def, hsub, charpoly_reindex, Fintype.card_congr e]

@[simp] theorem weylEigenvalueAvg_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (F : ℂ → ℝ) :
    weylEigenvalueAvg Aᴴ F = weylEigenvalueAvg A (fun z ↦ F (star z)) := by
  have hchar : Aᴴ.charpoly = ((A.charpoly.roots.map (starRingEnd ℂ)).map fun a ↦ X - C a).prod := by
    rw [show Aᴴ = (A.map (starRingEnd ℂ))ᵀ from rfl, charpoly_transpose, charpoly_map]
    conv_lhs => rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic,
      Polynomial.map_multiset_prod, Multiset.map_map]
    simp [Multiset.map_map]
  rw [weylEigenvalueAvg_def, weylEigenvalueAvg_def, hchar, Polynomial.roots_multiset_prod_X_sub_C,
    Multiset.map_map]; rfl

theorem weylEigenvalueAvg_sub_fun {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (F G : ℂ → ℝ) :
    weylEigenvalueAvg A (F - G) = weylEigenvalueAvg A F - weylEigenvalueAvg A G := by
  simp only [weylEigenvalueAvg_def, Pi.sub_apply, ← mul_sub]; congr 1
  induction A.charpoly.roots using Multiset.induction_on with
  | empty => simp
  | cons z m ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

theorem abs_weylEigenvalueAvg_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {F : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ z : ℂ, |F z| ≤ C) :
    |weylEigenvalueAvg A F| ≤ C := by
  rw [weylEigenvalueAvg_def, abs_mul, abs_inv, Nat.abs_cast]
  rcases eq_or_ne (Fintype.card n) 0 with h0 | hne
  · simpa [h0] using hC
  · have hpos : (0 : ℝ) < Fintype.card n := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hcard : Multiset.card ((A.charpoly.roots.map F).map abs) = Fintype.card n := by
      rw [Multiset.card_map, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree,
        charpoly_natDegree_eq_dim]
    exact (mul_le_mul_of_nonneg_left (Multiset.abs_sum_le_sum_abs.trans
      ((Multiset.sum_le_card_nsmul _ C fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
        rcases Multiset.mem_map.mp hy with ⟨z, _, rfl⟩; exact hF z).trans_eq
          (by rw [hcard, nsmul_eq_mul]))) (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])

@[simp] theorem weylEigenvalueAvg_zero_matrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (F : ℂ → ℝ) : weylEigenvalueAvg (0 : Matrix n n ℂ) F = F 0 := by
  have hpos : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [weylEigenvalueAvg_def, charpoly_zero, roots_X_pow, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hpos, one_mul]

theorem weylEigenvalueAvg_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (F : ℂ → ℝ) :
    weylEigenvalueAvg (diagonal d) F = ((Fintype.card n : ℕ) : ℝ)⁻¹ * ∑ i : n, F (d i) := by
  have hroots : (diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [charpoly_diagonal, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [weylEigenvalueAvg_def, hroots, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl

@[continuity, fun_prop]
theorem continuous_weylEigenvalueAvg {n : Type*} [Fintype n] [DecidableEq n]
    {F : ℂ → ℝ} (hF : Continuous F) :
    Continuous (fun A : Matrix n n ℂ ↦ weylEigenvalueAvg A F) := by
  let φ : Sym ℂ (Fintype.card n) → ℝ := fun t ↦
    ((Fintype.card n : ℕ) : ℝ)⁻¹ * ((t : Multiset ℂ).map F).sum
  have hφ : Continuous φ := by
    rw [Sym.continuous_iff_comp_ofFn, show φ ∘ Sym.ofFn = fun v : Fin (Fintype.card n) → ℂ ↦
        ((Fintype.card n : ℕ) : ℝ)⁻¹ * ∑ i, F (v i) from funext fun v ↦ by
      change ((Fintype.card n : ℕ) : ℝ)⁻¹ * ((↑(Sym.ofFn v) : Multiset ℂ).map F).sum = _
      rw [Sym.coe_ofFn, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]; rfl]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hF.comp (continuous_apply i))
  rw [show (fun A : Matrix n n ℂ ↦ weylEigenvalueAvg A F) = fun A ↦
      φ ((Sym.coeffHomeomorph ℂ (Fintype.card n)).symm (fun i ↦ A.charpoly.coeff i)) from
    funext fun A ↦ by
      have hroots : (((Sym.coeffHomeomorph ℂ (Fintype.card n)).symm
          (fun i ↦ A.charpoly.coeff i) : Sym ℂ (Fintype.card n)) : Multiset ℂ) =
          A.charpoly.roots := by
        rw [Sym.coeffHomeomorph_symm_apply,
          Sym.coeffEquiv_symm_coeff_of_monic A.charpoly_monic (charpoly_natDegree_eq_dim A)]
      change weylEigenvalueAvg A F = ((Fintype.card n : ℕ) : ℝ)⁻¹ * (Multiset.map F _).sum
      rw [hroots]; rfl]
  exact hφ.comp ((Sym.coeffHomeomorph ℂ (Fintype.card n)).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_charpoly_coeff i))

/-- Symbol-side Weyl average for singular values:
`(μ.real Ω)⁻¹ * ∫ θ in Ω, weylSingularValueAvg (f θ) F ∂μ`. -/
@[expose] def weylSingularValueSymbolAvg {α : Type*} {s t : ℕ} [MeasurableSpace α]
    (μ : Measure α) (Ω : Set α) (f : α → Matrix (Fin s) (Fin t) ℂ) (F : ℝ → ℝ) : ℝ :=
  (μ.real Ω)⁻¹ * ∫ θ in Ω, weylSingularValueAvg (f θ) F ∂μ

theorem weylSingularValueSymbolAvg_def {α : Type*} {s t : ℕ} [MeasurableSpace α]
    (μ : Measure α) (Ω : Set α) (f : α → Matrix (Fin s) (Fin t) ℂ) (F : ℝ → ℝ) :
    weylSingularValueSymbolAvg μ Ω f F =
      (μ.real Ω)⁻¹ * ∫ θ in Ω, weylSingularValueAvg (f θ) F ∂μ := rfl

/-- Symbol-side Weyl average for eigenvalues:
`(μ.real Ω)⁻¹ * ∫ θ in Ω, weylEigenvalueAvg (f θ) F ∂μ`. -/
@[expose] def weylEigenvalueSymbolAvg {α : Type*} {s : ℕ} [MeasurableSpace α]
    (μ : Measure α) (Ω : Set α) (f : α → Matrix (Fin s) (Fin s) ℂ) (F : ℂ → ℝ) : ℝ :=
  (μ.real Ω)⁻¹ * ∫ θ in Ω, weylEigenvalueAvg (f θ) F ∂μ

theorem weylEigenvalueSymbolAvg_def {α : Type*} {s : ℕ} [MeasurableSpace α]
    (μ : Measure α) (Ω : Set α) (f : α → Matrix (Fin s) (Fin s) ℂ) (F : ℂ → ℝ) :
    weylEigenvalueSymbolAvg μ Ω f F =
      (μ.real Ω)⁻¹ * ∫ θ in Ω, weylEigenvalueAvg (f θ) F ∂μ := rfl

theorem integrableOn_weylSingularValueAvg_symbol {α : Type*} {s t : ℕ} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} (hμ : μ Ω < ⊤)
    {f : α → Matrix (Fin s) (Fin t) ℂ} (hf : AEStronglyMeasurable f (μ.restrict Ω))
    {F : ℝ → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F) :
    IntegrableOn (fun θ ↦ weylSingularValueAvg (f θ) F) Ω μ := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hμ⟩
  obtain ⟨C, hC0, hFC⟩ := exists_abs_le_of_compactSupport hFc hFs
  exact Integrable.of_bound ((continuous_weylSingularValueAvg hFc).comp_aestronglyMeasurable hf) C
    (Eventually.of_forall fun θ ↦ by
      simpa [Real.norm_eq_abs] using abs_weylSingularValueAvg_le (f θ) hC0 hFC)

theorem integrableOn_weylEigenvalueAvg_symbol {α : Type*} {s : ℕ} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} (hμ : μ Ω < ⊤)
    {f : α → Matrix (Fin s) (Fin s) ℂ} (hf : AEStronglyMeasurable f (μ.restrict Ω))
    {F : ℂ → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F) :
    IntegrableOn (fun θ ↦ weylEigenvalueAvg (f θ) F) Ω μ := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hμ⟩
  obtain ⟨C, hC0, hFC⟩ := exists_abs_le_of_compactSupport hFc hFs
  exact Integrable.of_bound ((continuous_weylEigenvalueAvg hFc).comp_aestronglyMeasurable hf) C
    (Eventually.of_forall fun θ ↦ by
      simpa [Real.norm_eq_abs] using abs_weylEigenvalueAvg_le (f θ) hC0 hFC)

@[simp] theorem weylSingularValueSymbolAvg_zero {α : Type*} {s t : ℕ} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} (hμ0 : 0 < μ Ω) (hμtop : μ Ω < ⊤)
    (hs : 0 < s) (ht : 0 < t) (F : ℝ → ℝ) :
    weylSingularValueSymbolAvg μ Ω (fun _ ↦ (0 : Matrix (Fin s) (Fin t) ℂ)) F = F 0 := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  have hreal : 0 < μ.real Ω := ENNReal.toReal_pos hμ0.ne' hμtop.ne
  rw [weylSingularValueSymbolAvg_def]; simp_rw [weylSingularValueAvg_zero_matrix]
  rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hreal.ne', one_mul]

@[simp] theorem weylEigenvalueSymbolAvg_zero {α : Type*} {s : ℕ} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} (hμ0 : 0 < μ Ω) (hμtop : μ Ω < ⊤)
    (hs : 0 < s) (F : ℂ → ℝ) :
    weylEigenvalueSymbolAvg μ Ω (fun _ ↦ (0 : Matrix (Fin s) (Fin s) ℂ)) F = F 0 := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  have hreal : 0 < μ.real Ω := ENNReal.toReal_pos hμ0.ne' hμtop.ne
  rw [weylEigenvalueSymbolAvg_def]; simp_rw [weylEigenvalueAvg_zero_matrix]
  rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hreal.ne', one_mul]

theorem weylSingularValueSymbolAvg_eq_weylEigenvalueSymbolAvg_of_isHermitian {α : Type*} {s : ℕ}
    [MeasurableSpace α] {μ : Measure α} {Ω : Set α} {f : α → Matrix (Fin s) (Fin s) ℂ}
    (hf : ∀ᵐ θ ∂μ.restrict Ω, (f θ).IsHermitian) (F : ℝ → ℝ) :
    weylSingularValueSymbolAvg μ Ω f F = weylEigenvalueSymbolAvg μ Ω f (fun z ↦ F ‖z‖) := by
  rw [weylSingularValueSymbolAvg_def, weylEigenvalueSymbolAvg_def]; congr 1
  exact integral_congr_ae (hf.mono fun θ hθ ↦
    weylSingularValueAvg_eq_weylEigenvalueAvg_of_isHermitian hθ F)

@[simp] theorem weylSingularValueAvg_fin_one (z : ℂ) (F : ℝ → ℝ) :
    weylSingularValueAvg (_root_.Matrix.of fun _ _ : Fin 1 ↦ z) F = F ‖z‖ := by
  rw [show (_root_.Matrix.of fun _ _ : Fin 1 ↦ z) = diagonal (fun _ : Fin 1 ↦ z) by
    ext i j; fin_cases i; fin_cases j; rfl, weylSingularValueAvg_diagonal]; simp

@[simp] theorem weylEigenvalueAvg_fin_one (z : ℂ) (F : ℂ → ℝ) :
    weylEigenvalueAvg (_root_.Matrix.of fun _ _ : Fin 1 ↦ z) F = F z := by
  rw [show (_root_.Matrix.of fun _ _ : Fin 1 ↦ z) = diagonal (fun _ : Fin 1 ↦ z) by
    ext i j; fin_cases i; fin_cases j; rfl, weylEigenvalueAvg_diagonal]; simp

end Averages

/-! ### Section 2: Weyl Distributions and Zero-Distributed Sequences -/

section Distributions

/-- A sequence `A_k : Matrix (m k) (n k) ℂ` has **Weyl singular-value distribution** `f` on
`(Ω, μ)` (`A_k ∼_σ f`) if `0 < μ Ω < ⊤`, `0 < s, t`, `min (card (m k)) (card (n k)) → ∞`,
`f` is `a.e.` strongly measurable on `Ω`, and `weylSingularValueAvg (A k) F` converges to
`weylSingularValueSymbolAvg μ Ω f F` for all continuous compactly supported `F : ℝ → ℝ`. -/
@[expose] def IsWeylSingularValueDist {α : Type*} [MeasurableSpace α]
    {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s t : ℕ} (A : ∀ k, Matrix (m k) (n k) ℂ) (μ : Measure α) (Ω : Set α)
    (f : α → Matrix (Fin s) (Fin t) ℂ) : Prop :=
  0 < μ Ω ∧ μ Ω < ⊤ ∧ 0 < s ∧ 0 < t ∧
    Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop ∧
    AEStronglyMeasurable f (μ.restrict Ω) ∧
    ∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun k ↦ weylSingularValueAvg (A k) F) atTop
        (𝓝 (weylSingularValueSymbolAvg μ Ω f F))

theorem isWeylSingularValueDist_def {α : Type*} [MeasurableSpace α]
    {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s t : ℕ} (A : ∀ k, Matrix (m k) (n k) ℂ) (μ : Measure α) (Ω : Set α)
    (f : α → Matrix (Fin s) (Fin t) ℂ) :
    IsWeylSingularValueDist A μ Ω f ↔
      0 < μ Ω ∧ μ Ω < ⊤ ∧ 0 < s ∧ 0 < t ∧
        Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop ∧
        AEStronglyMeasurable f (μ.restrict Ω) ∧
        ∀ F : ℝ → ℝ, Continuous F → HasCompactSupport F →
          Tendsto (fun k ↦ weylSingularValueAvg (A k) F) atTop
            (𝓝 (weylSingularValueSymbolAvg μ Ω f F)) := Iff.rfl

/-- A sequence `A_k : Matrix (n k) (n k) ℂ` has **Weyl eigenvalue distribution** `f` on `(Ω, μ)`
(`A_k ∼_λ f`) if `0 < μ Ω < ⊤`, `0 < s`, `card (n k) → ∞`, `f` is `a.e.` strongly measurable on
`Ω`, and `weylEigenvalueAvg (A k) F` converges to `weylEigenvalueSymbolAvg μ Ω f F` for all
continuous compactly supported `F : ℂ → ℝ`. -/
@[expose] def IsWeylEigenvalueDist {α : Type*} [MeasurableSpace α]
    {n : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s : ℕ} (A : ∀ k, Matrix (n k) (n k) ℂ) (μ : Measure α) (Ω : Set α)
    (f : α → Matrix (Fin s) (Fin s) ℂ) : Prop :=
  0 < μ Ω ∧ μ Ω < ⊤ ∧ 0 < s ∧
    Tendsto (fun k ↦ Fintype.card (n k)) atTop atTop ∧
    AEStronglyMeasurable f (μ.restrict Ω) ∧
    ∀ F : ℂ → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun k ↦ weylEigenvalueAvg (A k) F) atTop
        (𝓝 (weylEigenvalueSymbolAvg μ Ω f F))

theorem isWeylEigenvalueDist_def {α : Type*} [MeasurableSpace α]
    {n : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s : ℕ} (A : ∀ k, Matrix (n k) (n k) ℂ) (μ : Measure α) (Ω : Set α)
    (f : α → Matrix (Fin s) (Fin s) ℂ) :
    IsWeylEigenvalueDist A μ Ω f ↔
      0 < μ Ω ∧ μ Ω < ⊤ ∧ 0 < s ∧
        Tendsto (fun k ↦ Fintype.card (n k)) atTop atTop ∧
        AEStronglyMeasurable f (μ.restrict Ω) ∧
        ∀ F : ℂ → ℝ, Continuous F → HasCompactSupport F →
          Tendsto (fun k ↦ weylEigenvalueAvg (A k) F) atTop
            (𝓝 (weylEigenvalueSymbolAvg μ Ω f F)) := Iff.rfl

/-- A rectangular matrix sequence `Z_k : Matrix (m k) (n k) ℂ` over arbitrary finite index types
is **Weyl zero-distributed** (`Z_k ∼_σ 0`) if `min (card (m k)) (card (n k)) → ∞` and for every
`ε > 0`, the fraction of singular values `σ_j(Z_k) ≥ ε` converges to `0` (distinguished from
square fixed-filter `Matrix.IsZeroDistributed` in `PaperLib.Analysis.Toeplitz.ZeroDistributed`
by rectangularity, arbitrary `Fintype` indices, and mandatory dimension divergence). -/
@[expose] def IsWeylZeroDistributed {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]
    [∀ k, DecidableEq (n k)] (Z : ∀ k, Matrix (m k) (n k) ℂ) : Prop :=
  Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ ((min (Fintype.card (m k)) (Fintype.card (n k)) : ℕ) : ℝ)⁻¹ *
        ((Finset.univ.filter fun j : Fin (min (Fintype.card (m k)) (Fintype.card (n k))) ↦
          ε ≤ (toEuclideanLin (Z k)).singularValues j).card : ℝ)) atTop (𝓝 0)

theorem isWeylZeroDistributed_def {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]
    [∀ k, DecidableEq (n k)] (Z : ∀ k, Matrix (m k) (n k) ℂ) :
    IsWeylZeroDistributed Z ↔
      Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun k ↦ ((min (Fintype.card (m k)) (Fintype.card (n k)) : ℕ) : ℝ)⁻¹ *
            ((Finset.univ.filter fun j : Fin (min (Fintype.card (m k)) (Fintype.card (n k))) ↦
              ε ≤ (toEuclideanLin (Z k)).singularValues j).card : ℝ)) atTop (𝓝 0) := Iff.rfl

theorem IsWeylSingularValueDist.congr_ae {α : Type*} [MeasurableSpace α]
    {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s t : ℕ} {A : ∀ k, Matrix (m k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f g : α → Matrix (Fin s) (Fin t) ℂ} (hA : IsWeylSingularValueDist A μ Ω f)
    (hfg : f =ᵐ[μ.restrict Ω] g) (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    IsWeylSingularValueDist A μ Ω g :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hg, fun F hFc hFs ↦ by
    rw [show weylSingularValueSymbolAvg μ Ω g F = weylSingularValueSymbolAvg μ Ω f F from by
      simp only [weylSingularValueSymbolAvg_def]
      rw [integral_congr_ae (hfg.symm.mono fun _ h ↦ congrArg (weylSingularValueAvg · F) h)]]
    exact hA.2.2.2.2.2.2 F hFc hFs⟩

theorem IsWeylEigenvalueDist.congr_ae {α : Type*} [MeasurableSpace α]
    {n : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s : ℕ} {A : ∀ k, Matrix (n k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f g : α → Matrix (Fin s) (Fin s) ℂ} (hA : IsWeylEigenvalueDist A μ Ω f)
    (hfg : f =ᵐ[μ.restrict Ω] g) (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    IsWeylEigenvalueDist A μ Ω g :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hg, fun F hFc hFs ↦ by
    rw [show weylEigenvalueSymbolAvg μ Ω g F = weylEigenvalueSymbolAvg μ Ω f F from by
      simp only [weylEigenvalueSymbolAvg_def]
      rw [integral_congr_ae (hfg.symm.mono fun _ h ↦ congrArg (weylEigenvalueAvg · F) h)]]
    exact hA.2.2.2.2.2 F hFc hFs⟩

theorem IsWeylSingularValueDist.conjTranspose {α : Type*} [MeasurableSpace α]
    {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s t : ℕ} {A : ∀ k, Matrix (m k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin t) ℂ} (hA : IsWeylSingularValueDist A μ Ω f) :
    IsWeylSingularValueDist (fun k ↦ (A k)ᴴ) μ Ω (fun θ ↦ (f θ)ᴴ) :=
  ⟨hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.1, by simpa only [min_comm] using hA.2.2.2.2.1,
    (continuous_matrix fun i j ↦ (continuous_apply_apply j i).star).comp_aestronglyMeasurable
      hA.2.2.2.2.2.1, fun F hFc hFs ↦ by
    simpa only [weylSingularValueAvg_conjTranspose, weylSingularValueSymbolAvg_def] using
      hA.2.2.2.2.2.2 F hFc hFs⟩

theorem IsWeylSingularValueDist.unitary_mul {α : Type*} [MeasurableSpace α]
    {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s t : ℕ} {A : ∀ k, Matrix (m k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin t) ℂ} (hA : IsWeylSingularValueDist A μ Ω f)
    (U : ∀ k, unitaryGroup (m k) ℂ) :
    IsWeylSingularValueDist (fun k ↦ (U k : Matrix (m k) (m k) ℂ) * A k) μ Ω f :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, fun F hFc hFs ↦ by
    simpa only [weylSingularValueAvg_unitary_mul] using hA.2.2.2.2.2.2 F hFc hFs⟩

theorem IsWeylSingularValueDist.mul_unitary {α : Type*} [MeasurableSpace α]
    {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s t : ℕ} {A : ∀ k, Matrix (m k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin t) ℂ} (hA : IsWeylSingularValueDist A μ Ω f)
    (U : ∀ k, unitaryGroup (n k) ℂ) :
    IsWeylSingularValueDist (fun k ↦ A k * (U k : Matrix (n k) (n k) ℂ)) μ Ω f :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, fun F hFc hFs ↦ by
    simpa only [weylSingularValueAvg_mul_unitary] using hA.2.2.2.2.2.2 F hFc hFs⟩

theorem IsWeylSingularValueDist.submatrix {α : Type*} [MeasurableSpace α]
    {m n m' n' : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (m' k)] [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s t : ℕ} {A : ∀ k, Matrix (m k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin t) ℂ} (hA : IsWeylSingularValueDist A μ Ω f)
    (e₁ : ∀ k, m' k ≃ m k) (e₂ : ∀ k, n' k ≃ n k) :
    IsWeylSingularValueDist (fun k ↦ (A k).submatrix (e₁ k) (e₂ k)) μ Ω f :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1,
    by simpa only [Fintype.card_congr (e₁ _), Fintype.card_congr (e₂ _)] using hA.2.2.2.2.1,
    hA.2.2.2.2.2.1, fun F hFc hFs ↦ by
      simpa only [weylSingularValueAvg_submatrix] using hA.2.2.2.2.2.2 F hFc hFs⟩

theorem IsWeylEigenvalueDist.units_conj {α : Type*} [MeasurableSpace α]
    {n : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s : ℕ} {A : ∀ k, Matrix (n k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin s) ℂ} (hA : IsWeylEigenvalueDist A μ Ω f)
    (M : ∀ k, (Matrix (n k) (n k) ℂ)ˣ) :
    IsWeylEigenvalueDist (fun k ↦ (M k).val * A k * (M k).val⁻¹) μ Ω f :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, fun F hFc hFs ↦ by
    simpa only [weylEigenvalueAvg_units_conj] using hA.2.2.2.2.2 F hFc hFs⟩

theorem IsWeylEigenvalueDist.submatrix {α : Type*} [MeasurableSpace α]
    {n n' : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s : ℕ} {A : ∀ k, Matrix (n k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin s) ℂ} (hA : IsWeylEigenvalueDist A μ Ω f)
    (e : ∀ k, n' k ≃ n k) :
    IsWeylEigenvalueDist (fun k ↦ (A k).submatrix (e k) (e k)) μ Ω f :=
  ⟨hA.1, hA.2.1, hA.2.2.1, by simpa only [Fintype.card_congr (e _)] using hA.2.2.2.1,
    hA.2.2.2.2.1, fun F hFc hFs ↦ by
      simpa only [weylEigenvalueAvg_submatrix] using hA.2.2.2.2.2 F hFc hFs⟩

theorem IsWeylEigenvalueDist.conjTranspose {α : Type*} [MeasurableSpace α]
    {n : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s : ℕ} {A : ∀ k, Matrix (n k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin s) ℂ} (hA : IsWeylEigenvalueDist A μ Ω f) :
    IsWeylEigenvalueDist (fun k ↦ (A k)ᴴ) μ Ω (fun θ ↦ (f θ)ᴴ) :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1,
    (continuous_matrix fun i j ↦ (continuous_apply_apply j i).star).comp_aestronglyMeasurable
      hA.2.2.2.2.1, fun F hFc hFs ↦ by
    obtain ⟨R, hR⟩ := hFs.isCompact.isBounded.subset_closedBall (0 : ℂ)
    have hFs' : HasCompactSupport (fun z ↦ F (star z)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) fun z hz ↦ by
        by_contra hnot; refine hz (image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_)
        have hb := hR hmem
        simp only [Metric.mem_closedBall, dist_zero_right, norm_star] at hb hnot; exact hnot hb
    simpa only [weylEigenvalueAvg_conjTranspose, weylEigenvalueSymbolAvg_def] using
      hA.2.2.2.2.2 (fun z ↦ F (star z)) (hFc.comp continuous_star) hFs'⟩

theorem IsWeylEigenvalueDist.isWeylSingularValueDist_of_isHermitian {α : Type*}
    [MeasurableSpace α] {n : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s : ℕ} {A : ∀ k, Matrix (n k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin s) ℂ} (hdist : IsWeylEigenvalueDist A μ Ω f)
    (hA : ∀ᶠ k in atTop, (A k).IsHermitian) (hf : ∀ᵐ θ ∂μ.restrict Ω, (f θ).IsHermitian) :
    IsWeylSingularValueDist A μ Ω f := by
  refine ⟨hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.1, by simpa using hdist.2.2.2.1,
    hdist.2.2.2.2.1, fun F hFc hFs ↦ ?_⟩
  obtain ⟨R, hR⟩ := hFs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hFs' : HasCompactSupport (fun z : ℂ ↦ F ‖z‖) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) fun z hz ↦ by
      by_contra hnot; refine hz (image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_)
      have hb := hR hmem
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z)] at hb hnot; exact hnot hb
  rw [weylSingularValueSymbolAvg_eq_weylEigenvalueSymbolAvg_of_isHermitian hf F]
  exact (hdist.2.2.2.2.2 (fun z : ℂ ↦ F ‖z‖) (hFc.comp continuous_norm) hFs').congr'
    (hA.mono fun k hk ↦ (weylSingularValueAvg_eq_weylEigenvalueAvg_of_isHermitian hk F).symm)

end Distributions

/-! ### Section 3: Zero-Distributed Equivalences, Criteria, and Closure -/

section ZeroDistributed

open scoped Matrix.Norms.L2Operator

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

private lemma card_filter_le_inv_rpow_mul_sum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {ε : ℝ} (hε : 0 < ε) {p : ℕ} (S : ℝ)
    (hS : ∑ i : Fin (Fintype.card n), (toEuclideanLin A).singularValues i ^ p ≤ S) :
    ((Finset.univ.filter fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
      ε ≤ (toEuclideanLin A).singularValues j).card : ℝ) ≤ (ε ^ p)⁻¹ * S := by
  set d := min (Fintype.card m) (Fintype.card n)
  let emb : Fin d ↪ Fin (Fintype.card n) := ⟨Fin.castLE (min_le_right _ _), Fin.castLE_injective _⟩
  rw [le_inv_mul_iff₀ (pow_pos hε p), mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun j hj ↦
    pow_le_pow_left₀ hε.le (Finset.mem_filter.mp hj).2 p).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      pow_nonneg ((toEuclideanLin A).singularValues_nonneg _) _).trans ?_)
  change ∑ x, (toEuclideanLin A).singularValues (emb x) ^ p ≤ S
  rw [← Finset.sum_map (Finset.univ : Finset (Fin d)) emb
    (fun i : Fin (Fintype.card n) ↦ (toEuclideanLin A).singularValues (i : ℕ) ^ p)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
    pow_nonneg ((toEuclideanLin A).singularValues_nonneg _) _).trans hS

/-- A sequence `Z_k` is zero-distributed if and only if `Z_k ∼_σ 0` on `([0, 1], volume)`. -/
theorem isWeylZeroDistributed_iff_isWeylSingularValueDist_zero {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    (Z : ∀ k, Matrix (m k) (n k) ℂ) :
    IsWeylZeroDistributed Z ↔
      IsWeylSingularValueDist Z volume (Set.Icc (0 : ℝ) 1)
        (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have hμ0 : (0 : ENNReal) < volume (Set.Icc (0 : ℝ) 1) := by simp
  have hμtop : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
  constructor
  · rintro ⟨hdim, hcount⟩
    refine ⟨hμ0, hμtop, zero_lt_one, zero_lt_one, hdim, aestronglyMeasurable_const,
      fun F hFc hFs ↦ ?_⟩
    rw [weylSingularValueSymbolAvg_zero hμ0 hμtop zero_lt_one zero_lt_one F, Metric.tendsto_atTop]
    intro η hη
    obtain ⟨C, _, hFC⟩ := exists_abs_le_of_compactSupport hFc hFs
    obtain ⟨ε, hε, hF_near⟩ :=
      Metric.continuousAt_iff.mp (hFc.continuousAt (x := 0)) (η / 2) (half_pos hη)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (hcount ε hε)
      ((η / 2) / (2 * C + 1)) (div_pos (half_pos hη) (by positivity))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hdim.eventually_ge_atTop 1)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    set d := min (Fintype.card (m k)) (Fintype.card (n k))
    have hdk : (0 : ℝ) < d := by
      exact_mod_cast zero_lt_one.trans_le (hK₂ k (le_max_right _ _ |>.trans hk))
    have hc := hK₁ k (le_max_left _ _ |>.trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hc
    let S := Finset.univ.filter fun j : Fin d ↦ ε ≤ (toEuclideanLin (Z k)).singularValues j
    have hsum_le : |∑ j : Fin d, (F ((toEuclideanLin (Z k)).singularValues j) - F 0)| ≤
        (S.card : ℝ) * (2 * C + 1) + d * (η / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin d ↦ ε ≤ (toEuclideanLin (Z k)).singularValues j)]
      refine add_le_add ((Finset.sum_le_sum (f := fun j : Fin d ↦
          |F ((toEuclideanLin (Z k)).singularValues j) - F 0|) (g := fun _ ↦ 2 * C + 1)
        fun j _ ↦ ((abs_sub _ _).trans (add_le_add (hFC _) (hFC 0))).trans
          (by linarith)).trans_eq (by simp [S, nsmul_eq_mul]; ring))
        ((Finset.sum_le_sum fun j hj ↦ (hF_near (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
          rwa [Real.dist_eq, sub_zero,
            abs_of_nonneg ((toEuclideanLin (Z k)).singularValues_nonneg j)])).le).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (half_pos hη).le
          exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin d)))
    have hdiff : weylSingularValueAvg (Z k) F - F 0 =
        (d : ℝ)⁻¹ * ∑ j : Fin d, (F ((toEuclideanLin (Z k)).singularValues j) - F 0) := by
      rw [weylSingularValueAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hdk.ne', one_mul]
    rw [Real.dist_eq, hdiff, abs_mul, abs_inv, Nat.abs_cast]
    have h1 := (mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)).trans_eq
      (by
        rw [mul_add, ← mul_assoc _ (d : ℝ) (η / 2), inv_mul_cancel₀ hdk.ne', one_mul, ← mul_assoc])
    simp only [d, S, Nat.cast_min] at hc h1 hdiff ⊢
    linarith [(mul_lt_mul_of_pos_right hc (by positivity : 0 < 2 * C + 1)).trans_eq
      (div_mul_cancel₀ _ (by positivity))]
  · intro hdist
    refine ⟨hdist.2.2.2.2.1, fun ε hε ↦ ?_⟩
    let F : ℝ → ℝ := fun x ↦ max 0 (min 1 (1 - |x| / ε))
    have hFs : HasCompactSupport F :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) ε) fun x hx ↦ by
        by_contra hnot
        have hgt : ε < |x| := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
        exact hx (by
          simp only [F, max_eq_left_iff, min_le_iff]; right
          have := (one_lt_div hε).mpr hgt; linarith)
    have hlim := hdist.2.2.2.2.2.2 F (by fun_prop) hFs
    rw [weylSingularValueSymbolAvg_zero hμ0 hμtop zero_lt_one zero_lt_one F,
      show F 0 = 1 by simp [F]] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim)
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hdist.2.2.2.2.1.eventually_ge_atTop 1] with k hk
    set d := min (Fintype.card (m k)) (Fintype.card (n k))
    have hdk : (0 : ℝ) < d := by exact_mod_cast zero_lt_one.trans_le hk
    rw [show (1 : ℝ) = (d : ℝ)⁻¹ * ∑ _j : Fin d, (1 : ℝ) from by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hdk.ne'],
      weylSingularValueAvg_def, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (by
      rw [← nsmul_one, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ by
          have : F ((toEuclideanLin (Z k)).singularValues j) ≤ 1 :=
            max_le zero_le_one (min_le_left _ _)
          linarith)
      have h0 : F ((toEuclideanLin (Z k)).singularValues j) = 0 := by
        simp only [F, max_eq_left_iff, min_le_iff]; right
        rw [abs_of_nonneg ((toEuclideanLin (Z k)).singularValues_nonneg j)]
        linarith [(one_le_div hε).mpr (Finset.mem_filter.mp hj).2]
      rw [h0, sub_zero]) (by positivity)

theorem isWeylZeroDistributed_zero {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]
    [∀ k, DecidableEq (n k)]
    (hdim : Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop) :
    IsWeylZeroDistributed (fun k ↦ (0 : Matrix (m k) (n k) ℂ)) :=
  ⟨hdim, fun ε hε ↦ tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ by
    have he : Finset.univ.filter (fun j : Fin (min (Fintype.card (m k)) (Fintype.card (n k))) ↦
        ε ≤ (toEuclideanLin (0 : Matrix (m k) (n k) ℂ)).singularValues j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ by simpa using hε
    dsimp only; rw [Finset.card_eq_zero.mpr he, Nat.cast_zero, mul_zero])⟩

theorem isWeylZeroDistributed_of_l2OpNorm_tendsto_zero {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Z : ∀ k, Matrix (m k) (n k) ℂ}
    (hdim : Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop)
    (hnorm : Tendsto (fun k ↦ ‖Z k‖) atTop (𝓝 0)) : IsWeylZeroDistributed Z := by
  refine ⟨hdim, fun ε hε ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hnorm ε hε)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
  have hempty : Finset.univ.filter (fun j : Fin (min (Fintype.card (m k)) (Fintype.card (n k))) ↦
      ε ≤ (toEuclideanLin (Z k)).singularValues j) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_le.mpr <|
      (((toEuclideanLin (Z k)).singularValues_antitone (Nat.zero_le _)).trans_eq (by
        rw [← singularValues_toRectCLM, ContinuousLinearMap.singularValue_zero]
        exact (_root_.Matrix.l2_opNorm_def (Z k)).symm)).trans_lt hk
  rw [Finset.card_eq_zero.mpr hempty, Nat.cast_zero, mul_zero]

theorem isWeylZeroDistributed_of_rank_isLittleO {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Z : ∀ k, Matrix (m k) (n k) ℂ}
    (hdim : Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop)
    (hrank : (fun k ↦ ((Z k).rank : ℝ)) =o[atTop]
      (fun k ↦ (min (Fintype.card (m k)) (Fintype.card (n k)) : ℝ))) : IsWeylZeroDistributed Z :=
  ⟨hdim, fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hrank.tendsto_div_nhds_zero (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun k ↦ by
      rw [div_eq_inv_mul, ← Nat.cast_min]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast card_singularValues_ge_le_rank (Z k) hε) (by positivity))⟩

theorem isWeylZeroDistributed_of_schattenOne_isLittleO {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Z : ∀ k, Matrix (m k) (n k) ℂ}
    (hdim : Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop)
    (hsch : (fun k ↦ schattenNorm 1 (Z k)) =o[atTop]
      (fun k ↦ (min (Fintype.card (m k)) (Fintype.card (n k)) : ℝ))) : IsWeylZeroDistributed Z :=
  ⟨hdim, fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hsch.tendsto_div_nhds_zero.const_mul ε⁻¹)
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ by
      have hc := card_filter_le_inv_rpow_mul_sum (Z k) hε (p := 1) (schattenNorm 1 (Z k))
        (by simp [schattenNorm_one])
      rw [div_eq_inv_mul, ← Nat.cast_min, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by simpa using hc) (by positivity))⟩

theorem isWeylZeroDistributed_of_schattenTwo_sq_isLittleO {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Z : ∀ k, Matrix (m k) (n k) ℂ}
    (hdim : Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop)
    (hsch : (fun k ↦ schattenNorm 2 (Z k) ^ 2) =o[atTop]
      (fun k ↦ (min (Fintype.card (m k)) (Fintype.card (n k)) : ℝ))) : IsWeylZeroDistributed Z :=
  ⟨hdim, fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hsch.tendsto_div_nhds_zero.const_mul (ε ^ 2)⁻¹)
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ by
      have hc := card_filter_le_inv_rpow_mul_sum (Z k) hε (p := 2) (schattenNorm 2 (Z k) ^ 2)
        (by rw [schattenNorm_two_sq])
      rw [div_eq_inv_mul, ← Nat.cast_min, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hc (by positivity))⟩

theorem isWeylZeroDistributed_neg {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]
    [∀ k, DecidableEq (n k)] {Z : ∀ k, Matrix (m k) (n k) ℂ} (hZ : IsWeylZeroDistributed Z) :
    IsWeylZeroDistributed (fun k ↦ -Z k) :=
  ⟨hZ.1, fun ε hε ↦ by simpa only [singularValues_neg] using hZ.2 ε hε⟩

theorem isWeylZeroDistributed_add {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]
    [∀ k, DecidableEq (n k)] {Z₁ Z₂ : ∀ k, Matrix (m k) (n k) ℂ}
    (hZ₁ : IsWeylZeroDistributed Z₁) (hZ₂ : IsWeylZeroDistributed Z₂) :
    IsWeylZeroDistributed (fun k ↦ Z₁ k + Z₂ k) := by
  refine ⟨hZ₁.1, fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hZ₁.2 (ε / 2) (half_pos hε)).add (hZ₂.2 (ε / 2) (half_pos hε)))
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)⟩
  set d := min (Fintype.card (m k)) (Fintype.card (n k))
  set r₁ := (Finset.univ.filter fun j : Fin d ↦
    ε / 2 ≤ (toEuclideanLin (Z₁ k)).singularValues j).card
  set r₂ := (Finset.univ.filter fun j : Fin d ↦
    ε / 2 ≤ (toEuclideanLin (Z₂ k)).singularValues j).card
  have hcard : (Finset.univ.filter fun j : Fin d ↦
      ε ≤ (toEuclideanLin (Z₁ k + Z₂ k)).singularValues j).card ≤ r₁ + r₂ := by
    by_cases hsum : d ≤ r₁ + r₂
    · exact (Finset.card_filter_le _ _).trans (by simpa [Finset.card_fin] using hsum)
    · push Not at hsum
      have h1 := singularValues_lt_of_card_filter_lt (Z₁ k) rfl
        (lt_of_le_of_lt (Nat.le_add_right _ _) hsum)
      have h2 := singularValues_lt_of_card_filter_lt (Z₂ k) rfl
        (lt_of_le_of_lt (Nat.le_add_left _ _) hsum)
      have hlt : (toEuclideanLin (Z₁ k + Z₂ k)).singularValues (r₁ + r₂) < ε := by
        have := singularValues_add_index_le (Z₁ k) (Z₂ k) r₁ r₂; linarith
      let S := Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < r₁ + r₂
      let f : S → Fin (r₁ + r₂) := fun j ↦ ⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩
      refine (Finset.card_le_card (fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hnot; push Not at hnot
        have := (toEuclideanLin (Z₁ k + Z₂ k)).singularValues_antitone hnot; linarith :
          Finset.univ.filter (fun j : Fin d ↦
            ε ≤ (toEuclideanLin (Z₁ k + Z₂ k)).singularValues j) ⊆ S)).trans ?_
      rw [← Fintype.card_coe]
      exact (Fintype.card_le_of_injective f fun _ _ h ↦
        Subtype.ext (Fin.ext (congrArg (fun z : Fin (r₁ + r₂) ↦ z.val) h))).trans_eq
          (Fintype.card_fin _)
  simp only [← Nat.cast_min (Fintype.card (m k)) (Fintype.card (n k)), ← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

theorem isWeylZeroDistributed_sub {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]
    [∀ k, DecidableEq (n k)] {Z₁ Z₂ : ∀ k, Matrix (m k) (n k) ℂ}
    (hZ₁ : IsWeylZeroDistributed Z₁) (hZ₂ : IsWeylZeroDistributed Z₂) :
    IsWeylZeroDistributed (fun k ↦ Z₁ k - Z₂ k) := by
  simpa only [sub_eq_add_neg] using isWeylZeroDistributed_add hZ₁ (isWeylZeroDistributed_neg hZ₂)

theorem isWeylZeroDistributed_smul {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]
    [∀ k, DecidableEq (n k)] (c : ℂ) {Z : ∀ k, Matrix (m k) (n k) ℂ}
    (hZ : IsWeylZeroDistributed Z) :
    IsWeylZeroDistributed (fun k ↦ c • Z k) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using isWeylZeroDistributed_zero hZ.1
  · refine ⟨hZ.1, fun ε hε ↦ (hZ.2 (ε / ‖c‖) (div_pos hε (norm_pos_iff.mpr hc))).congr'
      (Eventually.of_forall fun k ↦ ?_)⟩
    congr 3; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_smul,
      LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [← div_le_iff₀' (norm_pos_iff.mpr hc)]

theorem isWeylZeroDistributed_conjTranspose {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Z : ∀ k, Matrix (m k) (n k) ℂ} (hZ : IsWeylZeroDistributed Z) :
    IsWeylZeroDistributed (fun k ↦ (Z k)ᴴ) := by
  refine ⟨by simpa only [min_comm] using hZ.1, fun ε hε ↦ (hZ.2 ε hε).congr'
    (Eventually.of_forall fun k ↦ ?_)⟩
  have hmin := min_comm (Fintype.card (m k)) (Fintype.card (n k))
  have hsv : (toEuclideanLin (Z k)ᴴ).singularValues = (toEuclideanLin (Z k)).singularValues := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  dsimp only; rw [hsv, hmin]

theorem isWeylZeroDistributed_mul_left {p m n : ℕ → Type*}
    [∀ k, Fintype (p k)] [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {B : ∀ k, Matrix (p k) (m k) ℂ} {Z : ∀ k, Matrix (m k) (n k) ℂ}
    (hZ : IsWeylZeroDistributed Z)
    (hdim : Tendsto (fun k ↦ min (Fintype.card (p k)) (Fintype.card (n k))) atTop atTop)
    (hB : ∃ M : ℝ, ∀ᶠ k in atTop, ‖B k‖ ≤ M)
    (hratio : ∃ C : ℝ, ∀ᶠ k in atTop, (min (Fintype.card (m k)) (Fintype.card (n k)) : ℝ) ≤
      C * min (Fintype.card (p k)) (Fintype.card (n k))) :
    IsWeylZeroDistributed (fun k ↦ B k * Z k) := by
  obtain ⟨M₀, hM₀⟩ := hB; obtain ⟨C₀, hC₀⟩ := hratio
  set M := max M₀ 1; set C := max C₀ 0; have hM : 0 < M := by positivity
  refine ⟨hdim, fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hZ.2 (ε / M) (div_pos hε hM)).const_mul C)
    (Eventually.of_forall fun _ ↦ by positivity) ?_⟩
  filter_upwards [hM₀, hC₀, hdim.eventually_ge_atTop 1, hZ.1.eventually_ge_atTop 1] with
      k hkM hkC hkpn hkmn
  set d₁ := min (Fintype.card (p k)) (Fintype.card (n k))
  set d₂ := min (Fintype.card (m k)) (Fintype.card (n k))
  have hd₁ : (0 : ℝ) < d₁ := by exact_mod_cast lt_of_lt_of_le zero_lt_one hkpn
  have hd₂ : (0 : ℝ) < d₂ := by exact_mod_cast lt_of_lt_of_le zero_lt_one hkmn
  have hcomp : ∀ j : ℕ, (toEuclideanLin (B k * Z k)).singularValues j ≤
      M * (toEuclideanLin (Z k)).singularValues j := fun j ↦ by
    have hmul : toRectCLM (B k * Z k) = (toRectCLM (B k)).comp (toRectCLM (Z k)) := by
      ext x i; simp [toRectCLM, toLpLin_apply, mulVec_mulVec]
    have hler : ((toRectCLM (B k * Z k)).singularValue j : ℝ) ≤
        ‖toRectCLM (B k)‖ * ((toRectCLM (Z k)).singularValue j : ℝ) := by
      exact_mod_cast hmul ▸ (toRectCLM (B k)).singularValue_comp_le_left (toRectCLM (Z k)) j
    rw [singularValues_toRectCLM, singularValues_toRectCLM,
      show ‖toRectCLM (B k)‖ = ‖B k‖ from (_root_.Matrix.l2_opNorm_def (B k)).symm] at hler
    exact hler.trans (mul_le_mul_of_nonneg_right (hkM.trans (le_max_left _ _))
      ((toEuclideanLin (Z k)).singularValues_nonneg j))
  let S₁ := Finset.univ.filter fun j : Fin d₁ ↦ ε ≤ (toEuclideanLin (B k * Z k)).singularValues j
  let S₂ := Finset.univ.filter fun j : Fin d₂ ↦ ε / M ≤ (toEuclideanLin (Z k)).singularValues j
  let f : S₁ → S₂ := fun j ↦
    have hjZ : ε / M ≤ (toEuclideanLin (Z k)).singularValues j.1 :=
      (div_le_iff₀' hM).mpr ((Finset.mem_filter.mp j.2).2.trans (hcomp j.1))
    ⟨⟨j.1.val, lt_min_card_of_singularValues_ne_zero (X := Z k)
      ((div_pos hε hM).trans_le hjZ).ne'⟩, by simpa [S₂] using hjZ⟩
  have hsub : S₁.card ≤ S₂.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective f fun _ _ h ↦
      Subtype.ext (Fin.ext (congrArg (fun x ↦ x.1.val) h))
  have hkC' : (d₂ : ℝ) ≤ C * d₁ := by
    simpa only [d₁, d₂, Nat.cast_min] using
      hkC.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
  have hinv : (d₁ : ℝ)⁻¹ ≤ C * (d₂ : ℝ)⁻¹ := by
    rw [← one_div, le_mul_inv_iff₀ hd₂, one_div_mul_eq_div, div_le_iff₀ hd₁]; linarith
  simpa only [d₁, d₂, Nat.cast_min, mul_assoc] using
    mul_le_mul hinv (by exact_mod_cast hsub : (S₁.card : ℝ) ≤ S₂.card) (by positivity)
      (by positivity)

theorem isWeylZeroDistributed_mul_left_square {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {B : ∀ k, Matrix (m k) (m k) ℂ} {Z : ∀ k, Matrix (m k) (n k) ℂ}
    (hZ : IsWeylZeroDistributed Z) (hB : ∃ M : ℝ, ∀ᶠ k in atTop, ‖B k‖ ≤ M) :
    IsWeylZeroDistributed (fun k ↦ B k * Z k) :=
  isWeylZeroDistributed_mul_left hZ hZ.1 hB ⟨1, Eventually.of_forall fun _ ↦ by simp⟩

theorem isWeylZeroDistributed_mul_right_square {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Z : ∀ k, Matrix (m k) (n k) ℂ} {B : ∀ k, Matrix (n k) (n k) ℂ}
    (hZ : IsWeylZeroDistributed Z) (hB : ∃ M : ℝ, ∀ᶠ k in atTop, ‖B k‖ ≤ M) :
    IsWeylZeroDistributed (fun k ↦ Z k * B k) := by
  classical
  have hconj := isWeylZeroDistributed_mul_left_square (isWeylZeroDistributed_conjTranspose hZ)
    (B := fun k ↦ (B k)ᴴ) ⟨hB.choose, hB.choose_spec.mono fun k hk ↦ by
      simpa only [l2_opNorm_conjTranspose] using hk⟩
  simpa only [← conjTranspose_mul, conjTranspose_conjTranspose] using
    isWeylZeroDistributed_conjTranspose hconj

end ZeroDistributed

/-! ### Section 4: Splitting Characterization and Perturbation Stability -/

section SplittingAndPerturbation

open scoped Matrix.Norms.L2Operator

/-- Exact low-rank plus small-norm splitting of any matrix at singular-value cutoff `r`. -/
theorem exists_add_rank_le_l2_opNorm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Z : Matrix m n ℂ) (r : ℕ) :
    ∃ R E : Matrix m n ℂ, Z = R + E ∧ R.rank ≤ r ∧
      ‖E‖ ≤ (toEuclideanLin Z).singularValues r := by
  obtain ⟨R_clm, hRrk, hRnorm⟩ := (toRectCLM Z).exists_rank_le_nnnorm_sub_eq_singularValue r
  let R : Matrix m n ℂ := LinearMap.toMatrix (EuclideanSpace.basisFun n ℂ).toBasis
    (EuclideanSpace.basisFun m ℂ).toBasis (R_clm : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m)
  have hlin : R.toEuclideanLin = (R_clm : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m) := by
    rw [toEuclideanLin_eq_toLin_orthonormal, _root_.Matrix.toLin_toMatrix]
  refine ⟨R, Z - R, (add_sub_cancel R Z).symm, ?_, ?_⟩
  · rw [rank_eq_finrank_range_toEuclideanLin, hlin]
    exact Nat.cast_le.mp (by rw [Module.finrank_eq_rank]; exact hRrk)
  · have hE : (toRectCLM (Z - R) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m) =
        toRectCLM Z - R_clm := by ext x; simp [toRectCLM, hlin]
    rw [_root_.Matrix.l2_opNorm_def]; change ‖toRectCLM (Z - R)‖ ≤ _
    rw [hE, ← coe_nnNorm, hRnorm, singularValues_toRectCLM]

/-- Exact Hermitian low-rank plus small-norm splitting at singular-value cutoff `r`. -/
theorem exists_isHermitian_add_rank_le_l2_opNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (r : ℕ) :
    ∃ R E : Matrix n n ℂ, Z = R + E ∧ R.IsHermitian ∧ E.IsHermitian ∧ R.rank ≤ r ∧
      ‖E‖ ≤ (toEuclideanLin Z).singularValues r := by
  classical
  obtain ⟨π, hπ⟩ := singularValues_eq_abs_eigenvalues_perm hZ
  let dR : n → ℂ := fun i ↦ if (π.symm i : ℕ) < r then (hZ.eigenvalues i : ℂ) else 0
  let dE : n → ℂ := fun i ↦ if r ≤ (π.symm i : ℕ) then (hZ.eigenvalues i : ℂ) else 0
  let U := (hZ.eigenvectorUnitary : Matrix n n ℂ)
  have hdiag_herm : ∀ f : n → ℂ, (∀ i, star (f i) = f i) →
      (U * diagonal f * Uᴴ).IsHermitian := fun f hf ↦ by
    change (U * diagonal f * Uᴴ)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, show star f = f from funext hf, mul_assoc]
  refine ⟨U * diagonal dR * Uᴴ, U * diagonal dE * Uᴴ, ?_,
    hdiag_herm dR fun i ↦ by dsimp [dR]; split_ifs <;> simp,
    hdiag_herm dE fun i ↦ by dsimp [dE]; split_ifs <;> simp, ?_, ?_⟩
  · have hsum : (fun i ↦ dR i + dE i) = fun i ↦ (hZ.eigenvalues i : ℂ) := funext fun i ↦ by
      dsimp [dR, dE]; split_ifs <;> first | omega | simp
    have hspec : Z = U * diagonal (fun i ↦ (hZ.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, _root_.Matrix.star_eq_conjTranspose,
        Function.comp_def]
        using hZ.spectral_theorem
    rw [hspec, ← hsum, ← diagonal_add, mul_add, add_mul]
  · refine ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans ?_
    rw [_root_.Matrix.rank_diagonal]
    let f : {i : n // dR i ≠ 0} → Fin r := fun i ↦ ⟨(π.symm i.1).val, by
      by_contra hnot; exact i.2 (by simp [dR, hnot])⟩
    exact (Fintype.card_le_of_injective f fun a b h ↦ Subtype.ext <| π.symm.injective <|
      Fin.ext (congrArg (fun z : Fin r ↦ z.val) h)).trans_eq (Fintype.card_fin r)
  · have hnormE : ‖U * diagonal dE * Uᴴ‖ = ‖diagonal dE‖ := by
      rw [_root_.Matrix.l2_opNorm_def, _root_.Matrix.l2_opNorm_def]
      change ‖LinearMap.toContinuousLinearMap (toEuclideanLin (U * diagonal dE * Uᴴ))‖ =
        ‖LinearMap.toContinuousLinearMap (toEuclideanLin (diagonal dE))‖
      rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
        LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
      dsimp [U]
      rw [show (hZ.eigenvectorUnitary : Matrix n n ℂ)ᴴ =
        ((star hZ.eigenvectorUnitary : unitaryGroup n ℂ) : Matrix n n ℂ) by rfl,
        singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul]
    rw [hnormE, _root_.Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ ((toEuclideanLin Z).singularValues_nonneg r)
      fun x ↦ (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg ((toEuclideanLin Z).singularValues_nonneg r) (norm_nonneg x))).mp (by
      change ‖(diagonal dE).toEuclideanLin x‖ ^ 2 ≤ ((toEuclideanLin Z).singularValues r * ‖x‖) ^ 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [toLpLin_apply, mulVec_diagonal]
      have hterm : ‖dE i‖ ≤ (toEuclideanLin Z).singularValues r := by
        dsimp [dE]; split_ifs with hi
        · simpa [Complex.norm_real, hπ (π.symm i)] using
            (toEuclideanLin Z).singularValues_antitone hi
        · simp [(toEuclideanLin Z).singularValues_nonneg r]
      calc ‖dE i * x.ofLp i‖ ^ 2 = ‖dE i‖ ^ 2 * ‖x.ofLp i‖ ^ 2 := by rw [norm_mul, mul_pow]
        _ ≤ (toEuclideanLin Z).singularValues r ^ 2 * ‖x.ofLp i‖ ^ 2 := by gcongr)

private lemma singularValues_card_filter_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Z : Matrix m n ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (toEuclideanLin Z).singularValues ((Finset.univ.filter fun j : Fin (min (Fintype.card m)
      (Fintype.card n)) ↦ δ ≤ (toEuclideanLin Z).singularValues j).card) ≤ δ := by
  set d := min (Fintype.card m) (Fintype.card n)
  set r := (Finset.univ.filter fun j : Fin d ↦ δ ≤ (toEuclideanLin Z).singularValues j).card
  by_cases hlt : r < d
  · exact (singularValues_lt_of_card_filter_lt Z rfl hlt).le
  · push Not at hlt
    have hrk : (toRectCLM Z).rank ≤ (r : Cardinal) := by
      change Module.rank ℂ (LinearMap.range (toEuclideanLin Z)) ≤ (r : Cardinal)
      rw [← Module.finrank_eq_rank, ← rank_eq_finrank_range_toEuclideanLin]
      exact Nat.cast_le.mpr ((le_min Z.rank_le_card_height Z.rank_le_card_width).trans hlt)
    have h0 : (toEuclideanLin Z).singularValues r = 0 := by
      rw [← singularValues_toRectCLM, ContinuousLinearMap.singularValue_eq_zero_of_rank_le hrk,
        NNReal.coe_zero]
    exact h0.symm ▸ hδ.le

private lemma isLittleO_and_tendsto_of_thresh_bounds {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Z : ∀ k, Matrix (m k) (n k) ℂ} (P : ∀ k, Matrix (m k) (n k) ℂ → Matrix (m k) (n k) ℂ → Prop)
    (hZ : IsWeylZeroDistributed Z)
    (hstep : ∀ k (m₀ : ℕ), ∃ R E : Matrix (m k) (n k) ℂ, Z k = R + E ∧ P k R E ∧
      R.rank ≤ (Finset.univ.filter fun j : Fin (min (Fintype.card (m k)) (Fintype.card (n k))) ↦
        ((m₀ + 1 : ℕ) : ℝ)⁻¹ ≤ (toEuclideanLin (Z k)).singularValues j).card ∧
      ‖E‖ ≤ ((m₀ + 1 : ℕ) : ℝ)⁻¹) :
    ∃ R E : ∀ k, Matrix (m k) (n k) ℂ, (∀ k, Z k = R k + E k) ∧ (∀ k, P k (R k) (E k)) ∧
      (fun k ↦ ((R k).rank : ℝ)) =o[atTop]
        (fun k ↦ (min (Fintype.card (m k)) (Fintype.card (n k)) : ℝ)) ∧
      Tendsto (fun k ↦ ‖E k‖) atTop (𝓝 0) := by
  classical
  have hK : ∀ p : ℕ, ∃ K : ℕ, ∀ k ≥ K, 1 ≤ min (Fintype.card (m k)) (Fintype.card (n k)) ∧
      ((min (Fintype.card (m k)) (Fintype.card (n k)) : ℕ) : ℝ)⁻¹ *
        ((Finset.univ.filter fun j : Fin (min (Fintype.card (m k)) (Fintype.card (n k))) ↦
          ((p + 1 : ℕ) : ℝ)⁻¹ ≤ (toEuclideanLin (Z k)).singularValues j).card : ℝ) ≤
        ((p + 1 : ℕ) : ℝ)⁻¹ := fun p ↦ by
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hZ.1.eventually_ge_atTop 1)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hZ.2 ((p + 1 : ℕ) : ℝ)⁻¹ (by positivity))
      ((p + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    refine ⟨max K₁ K₂, fun k hk ↦ ⟨hK₁ k (le_of_max_le_left hk), ?_⟩⟩
    have := hK₂ k (le_of_max_le_right hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this.le
  let N : ℕ → ℕ := Nat.rec (Classical.choose (hK 0))
    fun p prev ↦ max (prev + 1) (Classical.choose (hK (p + 1)))
  have hN : StrictMono N := strictMono_nat_of_lt_succ fun p ↦
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  let idx (k : ℕ) : ℕ :=
    Nat.find (⟨k, (hN.id_le k).trans_lt (hN (Nat.lt_succ_self k))⟩ : ∃ p, k < N (p + 1))
  have hidx_lim : Tendsto idx atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨N (b + 1), fun k hk ↦ by
      by_contra hlt; push Not at hlt
      exact absurd (Nat.find_spec (⟨k, (hN.id_le k).trans_lt (hN (Nat.lt_succ_self k))⟩ :
        ∃ p, k < N (p + 1)))
        (not_lt.mpr ((hN.monotone (by omega : idx k + 1 ≤ b + 1)).trans hk))⟩
  choose R_raw E_raw hsplit hP hrank hnorm using fun k ↦ hstep k (idx k)
  refine ⟨R_raw, E_raw, hsplit, hP, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨K, hK'⟩ := eventually_atTop.mp (tendsto_atTop.mp hidx_lim (Nat.ceil c⁻¹))
    filter_upwards [eventually_ge_atTop (max (N 0) K)] with k hk
    have hkN : N (idx k) ≤ k := by
      cases hp : idx k with
      | zero => exact (le_max_left _ _).trans hk
      | succ q => exact Nat.not_lt.mp (Nat.find_min
          (⟨k, (hN.id_le k).trans_lt (hN (Nat.lt_succ_self k))⟩ : ∃ p, k < N (p + 1))
          (show q < idx k by omega))
    have hKp : Classical.choose (hK (idx k)) ≤ k := by
      cases hp : idx k with
      | zero => rw [hp] at hkN; exact hkN
      | succ q => exact (le_max_right _ _).trans (hp ▸ hkN)
    obtain ⟨hd1, hfrac⟩ := Classical.choose_spec (hK (idx k)) k hKp
    have hle : ((idx k + 1 : ℕ) : ℝ)⁻¹ ≤ c := inv_le_of_inv_le₀ hc ((Nat.le_ceil c⁻¹).trans
      (by exact_mod_cast (hK' k ((le_max_right _ _).trans hk)).trans (Nat.le_succ _)))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      ← Nat.cast_min]
    set d := min (Fintype.card (m k)) (Fintype.card (n k))
    have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    calc ((R_raw k).rank : ℝ)
        ≤ ((Finset.univ.filter fun j : Fin d ↦
            ((idx k + 1 : ℕ) : ℝ)⁻¹ ≤ (toEuclideanLin (Z k)).singularValues j).card : ℝ) := by
          exact_mod_cast hrank k
      _ = (d : ℝ) * ((d : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin d ↦
            ((idx k + 1 : ℕ) : ℝ)⁻¹ ≤ (toEuclideanLin (Z k)).singularValues j).card : ℝ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul]
      _ ≤ (d : ℝ) * ((idx k + 1 : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hfrac hdpos.le
      _ ≤ c * (d : ℝ) := by rw [mul_comm]; gcongr
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop.mpr fun b ↦ (tendsto_atTop.mp hidx_lim b).mono
          fun _ h ↦ h.trans (Nat.le_succ _))))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hnorm)

/-- **Splitting characterization (forward)**: every zero-distributed sequence `Z_k` splits as
`Z_k = R_k + E_k` with `(R_k).rank = o(min (card (m k)) (card (n k)))` and `‖E_k‖ → 0`. -/
theorem IsWeylZeroDistributed.exists_splitting {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Z : ∀ k, Matrix (m k) (n k) ℂ} (hZ : IsWeylZeroDistributed Z) :
    ∃ R E : ∀ k, Matrix (m k) (n k) ℂ, (∀ k, Z k = R k + E k) ∧
      (fun k ↦ ((R k).rank : ℝ)) =o[atTop]
        (fun k ↦ (min (Fintype.card (m k)) (Fintype.card (n k)) : ℝ)) ∧
      Tendsto (fun k ↦ ‖E k‖) atTop (𝓝 0) := by
  obtain ⟨R, E, hRE, _, hR, hE⟩ := isLittleO_and_tendsto_of_thresh_bounds
    (fun _ _ _ ↦ True) hZ fun k p ↦ by
      obtain ⟨R, E, hZE, hrk, hEn⟩ := exists_add_rank_le_l2_opNorm_le (Z k) _
      exact ⟨R, E, hZE, trivial, hrk,
        hEn.trans (singularValues_card_filter_le (Z k) (by positivity))⟩
  exact ⟨R, E, hRE, hR, hE⟩

/-- **Splitting characterization**: `Z_k` is zero-distributed iff `Z_k = R_k + E_k` with
`(R_k).rank = o(min (card (m k)) (card (n k)))` and `‖E_k‖ → 0`. -/
theorem isWeylZeroDistributed_iff_exists_splitting {m n : ℕ → Type*}
    [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Z : ∀ k, Matrix (m k) (n k) ℂ}
    (hdim : Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop) :
    IsWeylZeroDistributed Z ↔
      ∃ R E : ∀ k, Matrix (m k) (n k) ℂ, (∀ k, Z k = R k + E k) ∧
        (fun k ↦ ((R k).rank : ℝ)) =o[atTop]
          (fun k ↦ (min (Fintype.card (m k)) (Fintype.card (n k)) : ℝ)) ∧
        Tendsto (fun k ↦ ‖E k‖) atTop (𝓝 0) :=
  ⟨fun h ↦ h.exists_splitting, fun ⟨R, E, hRE, hR, hE⟩ ↦ by
    simpa only [← funext hRE] using isWeylZeroDistributed_add
      (isWeylZeroDistributed_of_rank_isLittleO hdim hR)
      (isWeylZeroDistributed_of_l2OpNorm_tendsto_zero hdim hE)⟩

/-- Hermitian zero-distributed sequences admit a Hermitian splitting `Z_k = R_k + E_k` with
`(R_k).rank = o(card (n k))` and `‖E_k‖ → 0`. -/
theorem IsWeylZeroDistributed.exists_hermitian_splitting {n : ℕ → Type*}
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Z : ∀ k, Matrix (n k) (n k) ℂ} (hZ : IsWeylZeroDistributed Z)
    (hZherm : ∀ k, (Z k).IsHermitian) :
    ∃ R E : ∀ k, Matrix (n k) (n k) ℂ, (∀ k, Z k = R k + E k) ∧
      (∀ k, (R k).IsHermitian) ∧ (∀ k, (E k).IsHermitian) ∧
      (fun k ↦ ((R k).rank : ℝ)) =o[atTop] (fun k ↦ (Fintype.card (n k) : ℝ)) ∧
      Tendsto (fun k ↦ ‖E k‖) atTop (𝓝 0) := by
  obtain ⟨R, E, hRE, hP, hR, hE⟩ := isLittleO_and_tendsto_of_thresh_bounds
    (fun _ R E ↦ R.IsHermitian ∧ E.IsHermitian) hZ fun k p ↦ by
      obtain ⟨R, E, hZE, hRh, hEh, hrk, hEn⟩ :=
        exists_isHermitian_add_rank_le_l2_opNorm_le (hZherm k) _
      exact ⟨R, E, hZE, ⟨hRh, hEh⟩, hrk,
        hEn.trans (singularValues_card_filter_le (Z k) (by positivity))⟩
  exact ⟨R, E, hRE, fun k ↦ (hP k).1, fun k ↦ (hP k).2, by simpa using hR, hE⟩

end SplittingAndPerturbation

end PaperLib.Matrix

