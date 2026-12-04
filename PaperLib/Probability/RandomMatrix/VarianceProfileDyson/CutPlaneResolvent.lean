module

public import PaperLib.Analysis.CompletelyMonotone.SectorialStieltjes
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Cut-Plane Geometry, Variance Profiles, and Gram Resolvent Duality

Deterministic matrix and complex-analytic foundations for Gram resolvents on the cut complex
plane `ℂ \ [0, ∞)` (`TauCeti.extNonnegReals`):

* Topology and Euclidean distance geometry of `ℂ \ [0, ∞)` (`Complex.isPreconnected_extNonnegReals`,
  `Complex.nonnegDist`, ball stability).
* Row-sum operators `Matrix.rowSumDiag` and variance profile matrices
  (`Matrix.colVarDiag`, `Matrix.rowVarDiag`, `Matrix.popDiagCov`, `Matrix.varianceProfileMul`,
  `Matrix.varianceSqMat`).
* Feature-space and sample-space sample Gram matrices `Matrix.sampleGramRight` and
  `Matrix.sampleGramLeft` and their resolvents `Matrix.gramRightRes` and `Matrix.gramLeftRes`,
  with cut-plane spectral-norm bounds, holomorphy, derivatives `Q'(z) = Q(z)²`, push-through
  duality `X Q_p(z) = Q̃_n(z) X`, and exact trace duality identities.

## Main declarations

* `Complex.isPreconnected_extNonnegReals`, `Complex.nonnegDist`, `Complex.nonnegDist_def`,
  `Complex.nonnegDist_pos_iff`, `Complex.nonnegDist_le_norm_ofReal_sub`,
  `Complex.exists_pos_forall_mem_ball_nonnegDist`.
* `Matrix.rowSumDiag`, `Matrix.colVarDiag`, `Matrix.rowVarDiag`,
  `Matrix.popDiagCov`, `Matrix.varianceProfileMul`, `Matrix.varianceSqMat`.
* `Matrix.sampleGramRight`, `Matrix.sampleGramLeft`, `Matrix.gramRightRes`,
  `Matrix.gramLeftRes`, `Matrix.PosSemidef.notMem_spectrum_of_mem_extNonnegReals`,
  `Matrix.PosSemidef.l2_opNorm_inv_sub_smul_one_le_of_mem_extNonnegReals`,
  `Matrix.hasDerivAt_gramRightRes`, `Matrix.hasDerivAt_gramRightRes_sq`,
  `Matrix.analyticOnNhd_gramRightRes`, `Matrix.mul_gramRightRes_eq_gramLeftRes_mul`,
  `Matrix.neg_mul_trace_gramLeftRes_sub_gramRightRes`,
  `Matrix.neg_sq_mul_trace_gramLeftRes_sq_sub_gramRightRes_sq`.
-/

public section
noncomputable section

open Complex Filter Set Topology
open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Cut-plane geometry for `ℂ \ [0, ∞)` -/

namespace Complex

/-- The cut plane `ℂ \ [0, ∞)` (`TauCeti.extNonnegReals`) is preconnected. -/
theorem isPreconnected_extNonnegReals : IsPreconnected TauCeti.extNonnegReals := by
  let L : Set ℂ := {z : ℂ | z.re < 0}
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  let D : Set ℂ := {z : ℂ | z.im < 0}
  have hL_conv : Convex ℝ L := convex_halfSpace_lt Complex.reCLM.isLinear 0
  have hU_conv : Convex ℝ U := convex_halfSpace_gt Complex.imCLM.isLinear 0
  have hD_conv : Convex ℝ D := convex_halfSpace_lt Complex.imCLM.isLinear 0
  have hLU : (L ∩ U).Nonempty := ⟨-1 + I, by simp [L], by simp [U]⟩
  have hLD : ((L ∪ U) ∩ D).Nonempty := ⟨-1 - I, Or.inl (by simp [L]), by simp [D]⟩
  have hLUD_conn : IsPreconnected ((L ∪ U) ∪ D) :=
    (hL_conv.isPreconnected.union' hLU hU_conv.isPreconnected).union' hLD hD_conv.isPreconnected
  have heq : (L ∪ U) ∪ D = TauCeti.extNonnegReals := by
    ext z
    simp only [mem_union, mem_ofPred_eq, TauCeti.mem_extNonnegReals_iff, L, U, D]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.imp id ne_of_gt) (fun h2 ↦ Or.inr h2.ne),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl h1))
        fun h2 ↦ h2.lt_or_gt.elim (fun hlt ↦ Or.inr hlt) (fun hgt ↦ Or.inl (Or.inr hgt))⟩
  exact heq ▸ hLUD_conn

/-- Exact Euclidean distance from `z : ℂ` to the closed nonnegative real half-axis `[0, ∞)`. -/
def nonnegDist (z : ℂ) : ℝ := if 0 ≤ z.re then |z.im| else ‖z‖

/-- Definitional expansion of `Complex.nonnegDist`. -/
theorem nonnegDist_def (z : ℂ) : nonnegDist z = if 0 ≤ z.re then |z.im| else ‖z‖ := by rfl

/-- `Complex.nonnegDist` is always nonnegative. -/
theorem nonnegDist_nonneg (z : ℂ) : 0 ≤ nonnegDist z := by
  rw [nonnegDist_def]; split_ifs <;> positivity

/-- `Complex.nonnegDist z` is bounded below by `|z.im|`. -/
theorem abs_im_le_nonnegDist (z : ℂ) : |z.im| ≤ nonnegDist z := by
  rw [nonnegDist_def]; split_ifs
  · exact le_rfl
  · exact Complex.abs_im_le_norm z

/-- `Complex.nonnegDist z` is at most `‖z‖`. -/
theorem nonnegDist_le_norm (z : ℂ) : nonnegDist z ≤ ‖z‖ := by
  rw [nonnegDist_def]; split_ifs
  · exact Complex.abs_im_le_norm z
  · exact le_rfl

/-- `0 < Complex.nonnegDist z` if and only if `z ∈ TauCeti.extNonnegReals`. -/
@[simp, grind =]
theorem nonnegDist_pos_iff {z : ℂ} : 0 < nonnegDist z ↔ z ∈ TauCeti.extNonnegReals := by
  rw [nonnegDist_def, TauCeti.mem_extNonnegReals_iff]
  split_ifs with hre
  · exact ⟨fun him ↦ Or.inr (abs_pos.mp him), fun h ↦ abs_pos.mpr (h.resolve_left (not_lt.mpr hre))⟩
  · have hz_lt : z.re < 0 := not_le.mp hre
    exact ⟨fun _ ↦ Or.inl hz_lt, fun _ ↦ norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hz_lt⟩

/-- Strict positivity of `Complex.nonnegDist z` on `TauCeti.extNonnegReals`. -/
theorem nonnegDist_pos {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) : 0 < nonnegDist z :=
  nonnegDist_pos_iff.mpr hz

/-- `Complex.nonnegDist z` lower-bounds `‖(t : ℂ) - z‖` for every `t ≥ 0`. -/
theorem nonnegDist_le_norm_ofReal_sub {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    nonnegDist z ≤ ‖(t : ℂ) - z‖ := by
  rw [nonnegDist_def]
  split_ifs with hre
  · simpa using Complex.abs_im_le_norm ((t : ℂ) - z)
  · rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    have hre_lt : z.re < 0 := not_le.mp hre
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
      mul_neg]
    nlinarith [sq_nonneg t]

/-- On `ℂ \ [0, ∞)`, `Complex.nonnegDist (conj z) = Complex.nonnegDist z`. -/
@[simp] theorem nonnegDist_conj (z : ℂ) : nonnegDist (conj z) = nonnegDist z := by
  simp [nonnegDist_def]

/-- For `0 ≤ lam`, `Complex.nonnegDist (-lam : ℂ) = lam`. -/
@[simp] theorem nonnegDist_neg_ofReal {lam : ℝ} (hlam : 0 ≤ lam) :
    nonnegDist (-(lam : ℂ)) = lam := by
  rcases hlam.eq_or_lt with rfl | hpos
  · simp [nonnegDist_def]
  · rw [nonnegDist_def, Complex.neg_re, Complex.ofReal_re]
    split_ifs with h
    · linarith
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le]

private lemma norm_ofReal_max_re_zero_sub (z : ℂ) :
    ‖((max z.re 0 : ℝ) : ℂ) - z‖ = nonnegDist z := by
  rw [nonnegDist_def]
  rcases le_or_gt 0 z.re with hre | hre
  · simp [hre, show (z.re : ℂ) - z = -((z.im : ℂ) * I) from
      Complex.ext (by simp) (by simp)]
  · simp [not_le.mpr hre, max_eq_right hre.le]

/-- `Complex.nonnegDist` is 1-Lipschitz, hence continuous. -/
theorem nonnegDist_le_add_dist (z w : ℂ) : nonnegDist z ≤ nonnegDist w + ‖z - w‖ := by
  have h1 := nonnegDist_le_norm_ofReal_sub (le_max_right w.re 0) z
  have h2 := norm_add_le (((max w.re 0 : ℝ) : ℂ) - w) (w - z)
  rw [show (((max w.re 0 : ℝ) : ℂ) - w) + (w - z) = ((max w.re 0 : ℝ) : ℂ) - z by ring,
    norm_ofReal_max_re_zero_sub, norm_sub_rev w z] at h2
  exact h1.trans h2

/-- Locally uniform positive lower bound for `nonnegDist` on a ball inside `extNonnegReals`. -/
theorem exists_pos_forall_mem_ball_nonnegDist {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    ∃ c > 0, ∀ w ∈ Metric.ball z c, c ≤ nonnegDist w := by
  refine ⟨nonnegDist z / 2, half_pos (nonnegDist_pos hz), fun w hw ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hw
  linarith [nonnegDist_le_add_dist z w]

end Complex

/-! ### Row-sum operators, variance profiles, and Gram resolvents -/

namespace Matrix

section DiagOps

/-- Row-sum diagonal operator `deg(A) = diag(∑_j A_{ij})`. -/
def rowSumDiag {m n α : Type*} [Fintype n] [AddCommMonoid α] [DecidableEq m]
    (A : Matrix m n α) : Matrix m m α :=
  Matrix.diagonal fun i ↦ ∑ j : n, A i j

/-- Definitional expansion of `Matrix.rowSumDiag`. -/
theorem rowSumDiag_def {m n α : Type*} [Fintype n] [AddCommMonoid α] [DecidableEq m]
    (A : Matrix m n α) : A.rowSumDiag = Matrix.diagonal fun i ↦ ∑ j : n, A i j := by rfl

@[simp, grind =] theorem rowSumDiag_apply_same {m n α : Type*} [Fintype n] [AddCommMonoid α]
    [DecidableEq m] (A : Matrix m n α) (i : m) :
    A.rowSumDiag i i = ∑ j : n, A i j := by simp [rowSumDiag_def]

@[simp, grind =] theorem rowSumDiag_apply_ne {m n α : Type*} [Fintype n] [AddCommMonoid α]
    [DecidableEq m] (A : Matrix m n α) {i k : m} (h : i ≠ k) :
    A.rowSumDiag i k = 0 := by simp [rowSumDiag_def, h]

end DiagOps

section VarianceProfileMatrices

/-- Column variance profile diagonal matrix `D̃_j = diag(γ_{0 j}², ..., γ_{n-1, j}²)`. -/
def colVarDiag (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ (((γ i j) ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `Matrix.colVarDiag`. -/
theorem colVarDiag_def (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    colVarDiag n p γ j = Matrix.diagonal fun i ↦ (((γ i j) ^ 2 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem colVarDiag_apply_same (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) (i : Fin n) : colVarDiag n p γ j i i = (((γ i j) ^ 2 : ℝ) : ℂ) := by
  simp [colVarDiag_def]

@[simp, grind =] theorem colVarDiag_apply_ne (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) {i k : Fin n} (hik : i ≠ k) : colVarDiag n p γ j i k = 0 := by
  simp [colVarDiag_def, hik]

/-- Trace of `colVarDiag n p γ j * A`. -/
theorem trace_colVarDiag_mul (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (colVarDiag n p γ j * A).trace = ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * A i i := by
  rw [colVarDiag_def]
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- Row variance profile diagonal matrix `D_i = diag(γ_{i 0}², ..., γ_{i, p-1}²)`. -/
def rowVarDiag (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal fun j ↦ (((γ i j) ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `Matrix.rowVarDiag`. -/
theorem rowVarDiag_def (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    rowVarDiag n p γ i = Matrix.diagonal fun j ↦ (((γ i j) ^ 2 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem rowVarDiag_apply_same (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) : rowVarDiag n p γ i j j = (((γ i j) ^ 2 : ℝ) : ℂ) := by
  simp [rowVarDiag_def]

@[simp, grind =] theorem rowVarDiag_apply_ne (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) {j l : Fin p} (hjl : j ≠ l) : rowVarDiag n p γ i j l = 0 := by
  simp [rowVarDiag_def, hjl]

/-- Trace of `rowVarDiag n p γ i * B`. -/
theorem trace_rowVarDiag_mul (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n)
    (B : Matrix (Fin p) (Fin p) ℂ) :
    (rowVarDiag n p γ i * B).trace = ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * B j j := by
  rw [rowVarDiag_def]
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- Diagonal population covariance matrix `Σ_n = n⁻¹ diag(∑_i γ_{ij}²)`. -/
def popDiagCov (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal fun j ↦ (((n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `Matrix.popDiagCov`. -/
theorem popDiagCov_def (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ) :
    popDiagCov n p γ =
      Matrix.diagonal fun j ↦ (((n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem popDiagCov_apply_same (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : popDiagCov n p γ j j = (((n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 : ℝ) : ℂ) := by
  simp [popDiagCov_def]

@[simp, grind =] theorem popDiagCov_apply_ne (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ)
    {j l : Fin p} (hjl : j ≠ l) : popDiagCov n p γ j l = 0 := by
  simp [popDiagCov_def, hjl]

/-- `Matrix.popDiagCov` is always positive semidefinite. -/
theorem posSemidef_popDiagCov (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ) :
    (popDiagCov n p γ).PosSemidef := by
  rw [popDiagCov_def, Matrix.posSemidef_diagonal_iff]
  intro j
  rw [Complex.nonneg_iff]
  exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), rfl⟩

/-- `(popDiagCov n p γ) j j` equals `n⁻¹ * (colVarDiag n p γ j).trace`. -/
theorem popDiagCov_apply_eq_trace (n p : ℕ) (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    popDiagCov n p γ j j = ((n : ℝ)⁻¹ : ℂ) * (colVarDiag n p γ j).trace := by
  simp [colVarDiag_def, Matrix.trace_diagonal, Complex.ofReal_sum]

/-- Hadamard product with a deterministic variance profile `Υ ⊙ Z`. -/
def varianceProfileMul {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℂ) : Matrix (Fin n) (Fin p) ℂ :=
  Matrix.of (fun i j ↦ (γ i j : ℂ)) ⊙ Z

/-- Definitional expansion of `Matrix.varianceProfileMul`. -/
theorem varianceProfileMul_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℂ) :
    varianceProfileMul γ Z = Matrix.of (fun i j ↦ (γ i j : ℂ)) ⊙ Z := by rfl

/-- Entrywise evaluation of `Matrix.varianceProfileMul`. -/
@[simp, grind =] theorem varianceProfileMul_apply {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℂ) (i : Fin n) (j : Fin p) :
    varianceProfileMul γ Z i j = (γ i j : ℂ) * Z i j := by rfl

/-- Squared variance-profile matrix `Γ = (γ_{ij}²)`. -/
def varianceSqMat {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (γ i j) ^ 2

/-- Definitional expansion of `Matrix.varianceSqMat`. -/
theorem varianceSqMat_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    varianceSqMat γ = Matrix.of fun i j ↦ (γ i j) ^ 2 := by rfl

/-- Entrywise evaluation of `Matrix.varianceSqMat`. -/
@[simp, grind =] theorem varianceSqMat_apply {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) : varianceSqMat γ i j = (γ i j) ^ 2 := by rfl

end VarianceProfileMatrices

section SampleGrams

variable {n p : ℕ}

/-- Feature-space sample covariance Gram matrix `Σ̂_n = n⁻¹ Xᴴ X` (`p × p`). -/
def sampleGramRight (X : Matrix (Fin n) (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  ((n : ℝ)⁻¹ : ℂ) • (Xᴴ * X)

/-- Definitional expansion of `Matrix.sampleGramRight`. -/
theorem sampleGramRight_def (X : Matrix (Fin n) (Fin p) ℂ) :
    sampleGramRight X = ((n : ℝ)⁻¹ : ℂ) • (Xᴴ * X) := by rfl

/-- Sample-space companion Gram matrix `Σ̃_n = n⁻¹ X Xᴴ` (`n × n`). -/
def sampleGramLeft (X : Matrix (Fin n) (Fin p) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((n : ℝ)⁻¹ : ℂ) • (X * Xᴴ)

/-- Definitional expansion of `Matrix.sampleGramLeft`. -/
theorem sampleGramLeft_def (X : Matrix (Fin n) (Fin p) ℂ) :
    sampleGramLeft X = ((n : ℝ)⁻¹ : ℂ) • (X * Xᴴ) := by rfl

/-- `Matrix.sampleGramRight` coincides with `Matrix.sampleCovariance Xᴴ`. -/
theorem sampleGramRight_eq_sampleCovariance (X : Matrix (Fin n) (Fin p) ℂ) :
    sampleGramRight X = Matrix.sampleCovariance Xᴴ := by
  ext i j
  simp [sampleGramRight_def, Matrix.sampleCovariance_apply, Matrix.mul_apply, Complex.real_smul,
    Complex.ofReal_inv]

/-- `Matrix.sampleGramRight` is positive semidefinite. -/
theorem posSemidef_sampleGramRight (X : Matrix (Fin n) (Fin p) ℂ) :
    (sampleGramRight X).PosSemidef :=
  sampleGramRight_eq_sampleCovariance X ▸ Matrix.posSemidef_sampleCovariance Xᴴ

/-- `Matrix.sampleGramRight` is Hermitian. -/
theorem isHermitian_sampleGramRight (X : Matrix (Fin n) (Fin p) ℂ) :
    (sampleGramRight X).IsHermitian :=
  (posSemidef_sampleGramRight X).isHermitian

/-- `Matrix.sampleGramLeft` is positive semidefinite. -/
theorem posSemidef_sampleGramLeft (X : Matrix (Fin n) (Fin p) ℂ) :
    (sampleGramLeft X).PosSemidef := by
  have heq : sampleGramLeft X = ((n : ℝ)⁻¹ : ℝ) • (X * Xᴴ) := by
    ext i j
    simp [sampleGramLeft_def, Complex.real_smul]
  rw [heq]
  exact (Matrix.posSemidef_self_mul_conjTranspose X).smul (by positivity)

/-- `Matrix.sampleGramLeft` is Hermitian. -/
theorem isHermitian_sampleGramLeft (X : Matrix (Fin n) (Fin p) ℂ) :
    (sampleGramLeft X).IsHermitian :=
  (posSemidef_sampleGramLeft X).isHermitian

/-- For square matrices, `sampleGramLeft Xᴴ = sampleGramRight X`. -/
@[simp] theorem sampleGramLeft_conjTranspose (X : Matrix (Fin n) (Fin n) ℂ) :
    sampleGramLeft Xᴴ = sampleGramRight X := by
  rw [sampleGramLeft_def, Matrix.conjTranspose_conjTranspose, sampleGramRight_def]

/-- Rectangular Gram scaling relation
`(p : ℂ) • sampleGramLeft Xᴴ = (n : ℂ) • sampleGramRight X`. -/
theorem natCast_smul_sampleGramLeft_conjTranspose (X : Matrix (Fin n) (Fin p) ℂ) :
    (p : ℂ) • sampleGramLeft Xᴴ = (n : ℂ) • sampleGramRight X := by
  rw [sampleGramLeft_def, sampleGramRight_def, Matrix.conjTranspose_conjTranspose, smul_smul,
    smul_smul]
  by_cases hp : p = 0
  · subst hp
    have h0 : Xᴴ * X = 0 := by ext i; exact i.elim0
    simp [h0]
  · by_cases hn : n = 0
    · subst hn
      have h0 : Xᴴ * X = 0 := by ext i j; simp [Matrix.mul_apply]
      simp [h0]
    · have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [show (p : ℂ) * ((p : ℝ)⁻¹ : ℂ) = 1 by push_cast; exact mul_inv_cancel₀ hp',
        show (n : ℂ) * ((n : ℝ)⁻¹ : ℂ) = 1 by push_cast; exact mul_inv_cancel₀ hn']

/-- Feature-space resolvent `Q_p(z) = (Σ̂_n - z I_p)⁻¹`. -/
def gramRightRes (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  (sampleGramRight X - z • 1)⁻¹

/-- Definitional expansion of `Matrix.gramRightRes`. -/
theorem gramRightRes_def (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) :
    gramRightRes X z = (sampleGramRight X - z • 1)⁻¹ := by rfl

/-- Sample-space companion resolvent `Q̃_n(z) = (Σ̃_n - z I_n)⁻¹`. -/
def gramLeftRes (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (sampleGramLeft X - z • 1)⁻¹

/-- Definitional expansion of `Matrix.gramLeftRes`. -/
theorem gramLeftRes_def (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) :
    gramLeftRes X z = (sampleGramLeft X - z • 1)⁻¹ := by rfl

/-- For `A.PosSemidef` and `z ∈ TauCeti.extNonnegReals`, `z ∉ spectrum ℂ A`. -/
theorem PosSemidef.notMem_spectrum_of_mem_extNonnegReals {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    z ∉ spectrum ℂ A := by
  rw [hA.isHermitian.spectrum_eq_image_range]
  rintro ⟨_, ⟨j, rfl⟩, hj⟩
  have hle : 0 ≤ hA.isHermitian.eigenvalues j := hA.eigenvalues_nonneg j
  rw [TauCeti.mem_extNonnegReals_iff] at hz
  have hre : hA.isHermitian.eigenvalues j = z.re := by simpa using congrArg Complex.re hj
  have him : z.im = 0 := by simpa using (congrArg Complex.im hj).symm
  rcases hz with hlt | hne
  · linarith
  · exact hne him

/-- For `A.PosSemidef` and `z ∈ TauCeti.extNonnegReals`, `A - z I` is invertible. -/
theorem PosSemidef.isUnit_sub_smul_one_of_mem_extNonnegReals {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) : IsUnit (A - z • 1) := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    (spectrum.notMem_iff.1 (hA.notMem_spectrum_of_mem_extNonnegReals hz)).neg

section L2Norm

open scoped Matrix.Norms.L2Operator

/-- Derivative of `w ↦ (A - w I)⁻¹` on `TauCeti.extNonnegReals` for `A.PosSemidef`. -/
theorem PosSemidef.hasDerivAt_inv_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    HasDerivAt (fun w : ℂ ↦ (A - w • (1 : Matrix ι ι ℂ))⁻¹)
      ((A - z • 1)⁻¹ * (A - z • 1)⁻¹) z := by
  obtain ⟨u, hu⟩ := hA.isUnit_sub_smul_one_of_mem_extNonnegReals hz
  have hd : HasDerivAt (fun w : ℂ ↦ A - w • (1 : Matrix ι ι ℂ)) (-1) z := by
    simpa only [one_smul] using! (((hasDerivAt_id z).smul_const (1 : Matrix ι ι ℂ)).const_sub A)
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq z hd hu
  simpa [Matrix.nonsing_inv_eq_ringInverse, hu, ContinuousLinearMap.mulLeftRight_apply] using! hi

/-- Holomorphy of `w ↦ (A - w I)⁻¹` on `TauCeti.extNonnegReals` for `A.PosSemidef`. -/
theorem PosSemidef.analyticOnNhd_inv_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ (A - w • (1 : Matrix ι ι ℂ))⁻¹) TauCeti.extNonnegReals :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hA.hasDerivAt_inv_sub_smul_one hz).differentiableAt.differentiableWithinAt)
    TauCeti.isOpen_extNonnegReals

/-- Cut-plane resolvent norm bound: `‖(A - z I)⁻¹‖ ≤ (Complex.nonnegDist z)⁻¹` for
`A.PosSemidef` and `z ∈ TauCeti.extNonnegReals`. -/
theorem PosSemidef.l2_opNorm_inv_sub_smul_one_le_of_mem_extNonnegReals {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    ‖(A - z • 1)⁻¹‖ ≤ (Complex.nonnegDist z)⁻¹ := by
  rw [hA.isHermitian.l2_opNorm_inv_sub_smul_one (hA.notMem_spectrum_of_mem_extNonnegReals hz)]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Complex.nonnegDist_nonneg z))).2 fun j ↦ ?_
  rw [norm_inv]
  exact inv_anti₀ (Complex.nonnegDist_pos hz)
    (Complex.nonnegDist_le_norm_ofReal_sub (hA.eigenvalues_nonneg j) z)

/-- Entrywise cut-plane resolvent norm bound: `‖(A - z I)⁻¹ i j‖ ≤ (Complex.nonnegDist z)⁻¹`. -/
theorem PosSemidef.norm_inv_sub_smul_one_apply_le_of_mem_extNonnegReals {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i j : ι) :
    ‖(A - z • 1)⁻¹ i j‖ ≤ (Complex.nonnegDist z)⁻¹ :=
  (Matrix.norm_apply_le_l2_opNorm _ i j).trans
    (hA.l2_opNorm_inv_sub_smul_one_le_of_mem_extNonnegReals hz)

/-- Norm bound `‖gramRightRes X z‖ ≤ (Complex.nonnegDist z)⁻¹` on `extNonnegReals`. -/
theorem l2_opNorm_gramRightRes_le (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    ‖gramRightRes X z‖ ≤ (Complex.nonnegDist z)⁻¹ :=
  (posSemidef_sampleGramRight X).l2_opNorm_inv_sub_smul_one_le_of_mem_extNonnegReals hz

/-- Entrywise bound `‖gramRightRes X z i j‖ ≤ (Complex.nonnegDist z)⁻¹` on `extNonnegReals`. -/
theorem norm_gramRightRes_apply_le (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i j : Fin p) :
    ‖gramRightRes X z i j‖ ≤ (Complex.nonnegDist z)⁻¹ :=
  (posSemidef_sampleGramRight X).norm_inv_sub_smul_one_apply_le_of_mem_extNonnegReals hz i j

/-- Norm bound `‖gramLeftRes X z‖ ≤ (Complex.nonnegDist z)⁻¹` on `extNonnegReals`. -/
theorem l2_opNorm_gramLeftRes_le (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    ‖gramLeftRes X z‖ ≤ (Complex.nonnegDist z)⁻¹ :=
  (posSemidef_sampleGramLeft X).l2_opNorm_inv_sub_smul_one_le_of_mem_extNonnegReals hz

/-- Entrywise bound `‖gramLeftRes X z i j‖ ≤ (Complex.nonnegDist z)⁻¹` on `extNonnegReals`. -/
theorem norm_gramLeftRes_apply_le (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i j : Fin n) :
    ‖gramLeftRes X z i j‖ ≤ (Complex.nonnegDist z)⁻¹ :=
  (posSemidef_sampleGramLeft X).norm_inv_sub_smul_one_apply_le_of_mem_extNonnegReals hz i j

/-- Complex derivative of `gramRightRes X` on `extNonnegReals` is `gramRightRes X z ^ 2`. -/
theorem hasDerivAt_gramRightRes (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    HasDerivAt (gramRightRes X) (gramRightRes X z ^ 2) z := by
  have heq : gramRightRes X = fun w ↦ (sampleGramRight X - w • 1)⁻¹ :=
    funext fun w ↦ gramRightRes_def X w
  rw [heq]; dsimp only; rw [sq]
  exact (posSemidef_sampleGramRight X).hasDerivAt_inv_sub_smul_one hz

/-- Complex derivative of `gramRightRes X ^ 2` on `extNonnegReals` is `2 • gramRightRes X z ^ 3`. -/
theorem hasDerivAt_gramRightRes_sq (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    HasDerivAt (fun w ↦ gramRightRes X w ^ 2) (2 • (gramRightRes X z ^ 3)) z := by
  have h := (hasDerivAt_gramRightRes X hz).mul (hasDerivAt_gramRightRes X hz)
  have hfun : (fun w ↦ gramRightRes X w * gramRightRes X w) = fun w ↦ gramRightRes X w ^ 2 :=
    funext fun w ↦ (sq _).symm
  have hder : gramRightRes X z ^ 2 * gramRightRes X z +
      gramRightRes X z * gramRightRes X z ^ 2 = 2 • gramRightRes X z ^ 3 := by
    rw [← pow_succ, ← pow_succ', two_smul]
  rw [← hfun, ← hder]
  exact h

/-- `gramRightRes X` is holomorphic on `extNonnegReals`. -/
theorem analyticOnNhd_gramRightRes (X : Matrix (Fin n) (Fin p) ℂ) :
    AnalyticOnNhd ℂ (gramRightRes X) TauCeti.extNonnegReals :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_gramRightRes X hz).differentiableAt.differentiableWithinAt)
    TauCeti.isOpen_extNonnegReals

/-- Complex derivative of `gramLeftRes X` on `extNonnegReals` is `gramLeftRes X z ^ 2`. -/
theorem hasDerivAt_gramLeftRes (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    HasDerivAt (gramLeftRes X) (gramLeftRes X z ^ 2) z := by
  have heq : gramLeftRes X = fun w ↦ (sampleGramLeft X - w • 1)⁻¹ :=
    funext fun w ↦ gramLeftRes_def X w
  rw [heq]; dsimp only; rw [sq]
  exact (posSemidef_sampleGramLeft X).hasDerivAt_inv_sub_smul_one hz

/-- `gramLeftRes X` is holomorphic on `extNonnegReals`. -/
theorem analyticOnNhd_gramLeftRes (X : Matrix (Fin n) (Fin p) ℂ) :
    AnalyticOnNhd ℂ (gramLeftRes X) TauCeti.extNonnegReals :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_gramLeftRes X hz).differentiableAt.differentiableWithinAt)
    TauCeti.isOpen_extNonnegReals

/-- Entrywise derivative of `gramRightRes X` on `extNonnegReals` is `(gramRightRes X z ^ 2) i j`. -/
theorem hasDerivAt_gramRightRes_apply (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i j : Fin p) :
    HasDerivAt (fun w ↦ gramRightRes X w i j) ((gramRightRes X z ^ 2) i j) z := by
  have h := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z
    (by simpa using! hasDerivAt_gramRightRes X hz)
  simpa using! h

/-- Entrywise `deriv (fun w ↦ gramRightRes X w i j) z = (gramRightRes X z ^ 2) i j`. -/
theorem deriv_gramRightRes_apply (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i j : Fin p) :
    deriv (fun w ↦ gramRightRes X w i j) z = (gramRightRes X z ^ 2) i j :=
  (hasDerivAt_gramRightRes_apply X hz i j).deriv

/-- Entrywise holomorphy of `gramRightRes X` on `extNonnegReals`. -/
theorem analyticOnNhd_gramRightRes_apply (X : Matrix (Fin n) (Fin p) ℂ) (i j : Fin p) :
    AnalyticOnNhd ℂ (fun w ↦ gramRightRes X w i j) TauCeti.extNonnegReals :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_gramRightRes_apply X hz i j).differentiableAt.differentiableWithinAt)
    TauCeti.isOpen_extNonnegReals

/-- Entrywise derivative of `gramLeftRes X` on `extNonnegReals` is `(gramLeftRes X z ^ 2) i j`. -/
theorem hasDerivAt_gramLeftRes_apply (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i j : Fin n) :
    HasDerivAt (fun w ↦ gramLeftRes X w i j) ((gramLeftRes X z ^ 2) i j) z := by
  have h := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z
    (by simpa using! hasDerivAt_gramLeftRes X hz)
  simpa using! h

/-- Entrywise holomorphy of `gramLeftRes X` on `extNonnegReals`. -/
theorem analyticOnNhd_gramLeftRes_apply (X : Matrix (Fin n) (Fin p) ℂ) (i j : Fin n) :
    AnalyticOnNhd ℂ (fun w ↦ gramLeftRes X w i j) TauCeti.extNonnegReals :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_gramLeftRes_apply X hz i j).differentiableAt.differentiableWithinAt)
    TauCeti.isOpen_extNonnegReals

end L2Norm

/-- Conjugate transpose of `gramRightRes X z` is `gramRightRes X (conj z)`. -/
@[simp] theorem gramRightRes_conjTranspose (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) :
    (gramRightRes X z)ᴴ = gramRightRes X (conj z) :=
  (isHermitian_sampleGramRight X).conjTranspose_inv_sub_smul_one z

/-- Conjugate transpose of `gramLeftRes X z` is `gramLeftRes X (conj z)`. -/
@[simp] theorem gramLeftRes_conjTranspose (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) :
    (gramLeftRes X z)ᴴ = gramLeftRes X (conj z) :=
  (isHermitian_sampleGramLeft X).conjTranspose_inv_sub_smul_one z

/-- Push-through resolvent duality: `X * Q_p(z) = Q̃_n(z) * X` for `z ∈ extNonnegReals`. -/
theorem mul_gramRightRes_eq_gramLeftRes_mul (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    X * gramRightRes X z = gramLeftRes X z * X := by
  have huR := (isUnit_iff_isUnit_det _).mp
    ((posSemidef_sampleGramRight X).isUnit_sub_smul_one_of_mem_extNonnegReals hz)
  have huL := (isUnit_iff_isUnit_det _).mp
    ((posSemidef_sampleGramLeft X).isUnit_sub_smul_one_of_mem_extNonnegReals hz)
  have hinter : (sampleGramLeft X - z • 1) * X = X * (sampleGramRight X - z • 1) := by
    simp only [sampleGramLeft_def, sampleGramRight_def, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc X * gramRightRes X z
      = (gramLeftRes X z * (sampleGramLeft X - z • 1)) * (X * gramRightRes X z) := by
        rw [gramLeftRes_def, Matrix.nonsing_inv_mul _ huL, Matrix.one_mul]
    _ = gramLeftRes X z * ((sampleGramLeft X - z • 1) * X * gramRightRes X z) := by
        simp only [Matrix.mul_assoc]
    _ = gramLeftRes X z * (X * ((sampleGramRight X - z • 1) * gramRightRes X z)) := by
        rw [hinter]; simp only [Matrix.mul_assoc]
    _ = gramLeftRes X z * X := by
        rw [gramRightRes_def, Matrix.mul_nonsing_inv _ huR, Matrix.mul_one]

/-- Adjoint push-through duality: `Xᴴ * Q̃_n(z) = Q_p(z) * Xᴴ` for `z ∈ extNonnegReals`. -/
theorem conjTranspose_mul_gramLeftRes_eq (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    Xᴴ * gramLeftRes X z = gramRightRes X z * Xᴴ := by
  have hzc : conj z ∈ TauCeti.extNonnegReals := by
    rw [TauCeti.mem_extNonnegReals_iff] at hz ⊢; simpa using hz
  have h := congrArg Matrix.conjTranspose (mul_gramRightRes_eq_gramLeftRes_mul X hzc)
  simpa only [Matrix.conjTranspose_mul, gramRightRes_conjTranspose, gramLeftRes_conjTranspose,
    RingHomCompTriple.comp_apply, RingHom.id_apply, conj_conj] using h.symm

/-- Trace product identity `Tr[Σ̃_n Q̃_n(z)] = Tr[Σ̂_n Q_p(z)]`. -/
theorem trace_sampleGramLeft_mul_gramLeftRes (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    (sampleGramLeft X * gramLeftRes X z).trace =
      (sampleGramRight X * gramRightRes X z).trace := by
  rw [sampleGramLeft_def, sampleGramRight_def, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.smul_mul, Matrix.trace_smul]
  congr 1
  rw [Matrix.mul_assoc, conjTranspose_mul_gramLeftRes_eq X hz, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- Resolvent identity `Σ̂_n * Q_p(z) = 1 + z • Q_p(z)` for `z ∈ extNonnegReals`. -/
theorem sampleGramRight_mul_gramRightRes (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    sampleGramRight X * gramRightRes X z = 1 + z • gramRightRes X z := by
  have huR := (isUnit_iff_isUnit_det _).mp
    ((posSemidef_sampleGramRight X).isUnit_sub_smul_one_of_mem_extNonnegReals hz)
  have hr := Matrix.mul_nonsing_inv _ huR
  rw [← gramRightRes_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hr
  exact sub_eq_iff_eq_add.mp hr

/-- Resolvent identity `Σ̃_n * Q̃_n(z) = 1 + z • Q̃_n(z)` for `z ∈ extNonnegReals`. -/
theorem sampleGramLeft_mul_gramLeftRes (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    sampleGramLeft X * gramLeftRes X z = 1 + z • gramLeftRes X z := by
  have huL := (isUnit_iff_isUnit_det _).mp
    ((posSemidef_sampleGramLeft X).isUnit_sub_smul_one_of_mem_extNonnegReals hz)
  have hl := Matrix.mul_nonsing_inv _ huL
  rw [← gramLeftRes_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hl
  exact sub_eq_iff_eq_add.mp hl

/-- Exact resolvent trace duality `(-z) * (Tr[Q̃_n(z)] - Tr[Q_p(z)]) = n - p`. -/
theorem neg_mul_trace_gramLeftRes_sub_gramRightRes (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    (-z) * ((gramLeftRes X z).trace - (gramRightRes X z).trace) = (n : ℂ) - (p : ℂ) := by
  have htr := congrArg Matrix.trace (sampleGramLeft_mul_gramLeftRes X hz)
  rw [trace_sampleGramLeft_mul_gramLeftRes X hz, sampleGramRight_mul_gramRightRes X hz] at htr
  simp only [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
    smul_eq_mul] at htr
  linear_combination htr

/-- Resolvent identity `Σ̂_n * Q_p(z)² = Q_p(z) + z • Q_p(z)²` for `z ∈ extNonnegReals`. -/
theorem sampleGramRight_mul_gramRightRes_sq (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    sampleGramRight X * gramRightRes X z ^ 2 = gramRightRes X z + z • gramRightRes X z ^ 2 := by
  have hmul := congrArg (· * gramRightRes X z) (sampleGramRight_mul_gramRightRes X hz)
  rwa [Matrix.mul_assoc, ← sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← sq] at hmul

private lemma trace_sampleGramLeft_mul_gramLeftRes_sq (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    (sampleGramLeft X * gramLeftRes X z ^ 2).trace =
      (sampleGramRight X * gramRightRes X z ^ 2).trace := by
  have hpush : Xᴴ * gramLeftRes X z ^ 2 = gramRightRes X z ^ 2 * Xᴴ := by
    calc Xᴴ * gramLeftRes X z ^ 2
        = (Xᴴ * gramLeftRes X z) * gramLeftRes X z := by rw [sq, Matrix.mul_assoc]
      _ = (gramRightRes X z * Xᴴ) * gramLeftRes X z := by
          rw [conjTranspose_mul_gramLeftRes_eq X hz]
      _ = gramRightRes X z * (Xᴴ * gramLeftRes X z) := by rw [Matrix.mul_assoc]
      _ = gramRightRes X z ^ 2 * Xᴴ := by
          rw [conjTranspose_mul_gramLeftRes_eq X hz, ← Matrix.mul_assoc, ← sq]
  rw [sampleGramLeft_def, sampleGramRight_def, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.smul_mul, Matrix.trace_smul]
  congr 1
  rw [Matrix.mul_assoc, hpush, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- Trace duality for squared resolvents `(-z)² * (Tr[Q̃_n(z)²] - Tr[Q_p(z)²]) = n - p`. -/
theorem neg_sq_mul_trace_gramLeftRes_sq_sub_gramRightRes_sq (X : Matrix (Fin n) (Fin p) ℂ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    (-z) ^ 2 * ((gramLeftRes X z ^ 2).trace - (gramRightRes X z ^ 2).trace) =
      (n : ℂ) - (p : ℂ) := by
  have hL : sampleGramLeft X * gramLeftRes X z ^ 2 =
      gramLeftRes X z + z • gramLeftRes X z ^ 2 := by
    have hmul := congrArg (· * gramLeftRes X z) (sampleGramLeft_mul_gramLeftRes X hz)
    rwa [Matrix.mul_assoc, ← sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← sq] at hmul
  have htr := congrArg Matrix.trace hL
  rw [trace_sampleGramLeft_mul_gramLeftRes_sq X hz, sampleGramRight_mul_gramRightRes_sq X hz] at htr
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htr
  have hstep : (-z) * ((gramLeftRes X z ^ 2).trace - (gramRightRes X z ^ 2).trace) =
      (gramLeftRes X z).trace - (gramRightRes X z).trace := by linear_combination htr
  calc (-z) ^ 2 * ((gramLeftRes X z ^ 2).trace - (gramRightRes X z ^ 2).trace)
      = (-z) * ((-z) * ((gramLeftRes X z ^ 2).trace - (gramRightRes X z ^ 2).trace)) := by ring
    _ = (-z) * ((gramLeftRes X z).trace - (gramRightRes X z).trace) := by rw [hstep]
    _ = (n : ℂ) - (p : ℂ) := neg_mul_trace_gramLeftRes_sub_gramRightRes X hz

end SampleGrams

end Matrix
