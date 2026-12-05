module

public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix Causal Wiener Invertibility and Causal Operator Convolutions

This module establishes matrix causal Wiener--Gelfand invertibility over
`DiscreteConvolution.NatLpOneAlgebra` via closed-disk determinants alongside uniform
$\ell^1$--$\ell^\infty$ norm bounds and $\ell^1 * c_0 \to 0$ asymptotic decay for operator-valued
(`DiscreteConvolution.causalCLMConv`) and scalar-valued (`DiscreteConvolution.causalSMulConv`)
causal convolutions on normed spaces.

## Main declarations

* `DiscreteConvolution.NatLpOneAlgebra.diskEval_det`,
  `DiscreteConvolution.NatLpOneAlgebra.isUnit_matrix_iff_forall_det_ne_zero`,
  `DiscreteConvolution.NatLpOneAlgebra.upperShiftMatrix`,
  `DiscreteConvolution.NatLpOneAlgebra.isUnit_upperShiftMatrix_iff`:
  closed-disk determinant commutation, matrix causal Wiener--Gelfand invertibility, and a worked
  $2 \times 2$ non-diagonal shift-resolvent matrix example.
* `DiscreteConvolution.causalCLMConv`, `DiscreteConvolution.norm_causalCLMConv_le_sum`,
  `DiscreteConvolution.norm_causalCLMConv_le_of_le`, `DiscreteConvolution.norm_causalCLMConv_le`,
  `DiscreteConvolution.tendsto_causalCLMConv_zero`:
  operator-sequence causal convolution, uniform $\ell^1$--$\ell^\infty$ bounds, and
  $\ell^1 * c_0 \subseteq c_0$ decay.
* `DiscreteConvolution.causalSMulConv`, `DiscreteConvolution.norm_causalSMulConv_le_sum`,
  `DiscreteConvolution.norm_causalSMulConv_le_of_le`, `DiscreteConvolution.norm_causalSMulConv_le`,
  `DiscreteConvolution.tendsto_causalSMulConv_zero`:
  scalar--vector causal convolution, uniform $\ell^1$--$\ell^\infty$ bounds, and
  $\ell^1 * c_0 \subseteq c_0$ decay.

## References

* A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, Springer, 1990,
  DOI `10.1007/978-3-662-02652-6`.
* J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  DOI `10.1007/978-1-4757-3828-5`.
* J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007,
  DOI `10.1007/0-387-49763-3`.
* M. Izumi and S.-I. Izumi, "On absolute convergence of Fourier series", *Arkiv för Matematik*,
  **7**(2) (1967), 177–184, DOI `10.1007/bf02591034`.
* E. Liflyand, S. Samko, and R. Trigub, "The Wiener algebra of absolutely convergent Fourier
  integrals: an overview", *Analysis and Mathematical Physics*, **2**(1) (2012), 1–68,
  DOI `10.1007/s13324-012-0025-6`.
-/

public section
noncomputable section

open Filter Metric Set Topology

namespace DiscreteConvolution

namespace NatLpOneAlgebra

/-! ### Matrix causal Wiener invertibility -/

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On `‖z‖ ≤ 1`, `diskEval z` commutes with matrix determinants over `NatLpOneAlgebra`. -/
theorem diskEval_det {z : ℂ} (hz : ‖z‖ ≤ 1) (M : Matrix ι ι NatLpOneAlgebra) :
    diskEval z M.det = (M.map (diskEval z)).det := by
  have hcoe : ⇑(diskEvalAlgHom hz) = diskEval z := funext (diskEvalAlgHom_apply hz)
  simpa [RingHom.mapMatrix_apply, hcoe] using (diskEvalAlgHom hz).toRingHom.map_det M

/-- **Matrix causal Wiener--Gelfand invertibility theorem.** A square matrix
`M : Matrix ι ι NatLpOneAlgebra` is invertible in `Matrix ι ι NatLpOneAlgebra` if and only if
`(M.map (diskEval z)).det ≠ 0` for every `z ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem isUnit_matrix_iff_forall_det_ne_zero (M : Matrix ι ι NatLpOneAlgebra) :
    IsUnit M ↔ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (M.map (diskEval z)).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_forall_diskEval_ne_zero]
  exact forall₂_congr fun z hz ↦ by rw [diskEval_det (mem_closedBall_zero_iff.mp hz)]

end Matrix

/-- Worked example: the $2 \times 2$ non-diagonal upper-triangular shift matrix
$\begin{pmatrix} c\mathbf{1} - S & S \\ 0 & c\mathbf{1} - S \end{pmatrix}$ over
`NatLpOneAlgebra`. -/
def upperShiftMatrix (c : ℂ) : Matrix (Fin 2) (Fin 2) NatLpOneAlgebra :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then algebraMap ℂ NatLpOneAlgebra c - shift
    else if i = 0 ∧ j = 1 then shift
    else if i = 1 ∧ j = 1 then algebraMap ℂ NatLpOneAlgebra c - shift
    else 0

/-- Entrywise characterization of `upperShiftMatrix c`. -/
@[simp, grind =] theorem upperShiftMatrix_apply (c : ℂ) (i j : Fin 2) :
    upperShiftMatrix c i j =
      if i = 0 ∧ j = 0 then algebraMap ℂ NatLpOneAlgebra c - shift
      else if i = 0 ∧ j = 1 then shift
      else if i = 1 ∧ j = 1 then algebraMap ℂ NatLpOneAlgebra c - shift
      else 0 := (rfl)

/-- Worked example: sharp causal invertibility threshold `1 < ‖c‖` for `upperShiftMatrix c` in
`Matrix (Fin 2) (Fin 2) NatLpOneAlgebra`. -/
theorem isUnit_upperShiftMatrix_iff (c : ℂ) : IsUnit (upperShiftMatrix c) ↔ 1 < ‖c‖ := by
  rw [isUnit_matrix_iff_forall_det_ne_zero]
  have hdet : ∀ {z : ℂ}, ‖z‖ ≤ 1 →
      ((upperShiftMatrix c).map (diskEval z)).det = (c - z) ^ 2 := fun {z} hz ↦ by
    rw [Matrix.det_fin_two]
    simp [diskEval_sub hz, sq]
  refine ⟨fun h ↦ lt_of_not_ge fun hc ↦ ?_, fun hc z hz ↦ ?_⟩
  · refine h c (mem_closedBall_zero_iff.mpr hc) ?_
    rw [hdet hc, sub_self, sq, zero_mul]
  · rw [hdet (mem_closedBall_zero_iff.mp hz), pow_ne_zero_iff two_ne_zero, sub_ne_zero]
    rintro rfl
    exact hc.not_ge (mem_closedBall_zero_iff.mp hz)

end NatLpOneAlgebra

/-! ### Causal operator-sequence and scalar-vector convolutions and $\ell^1 * c_0 \to 0$ decay -/

section CausalCLMConv
variable {𝕜 E F : Type*}

section Algebraic
variable [Semiring 𝕜] [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
  [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]

/-- Causal convolution of a sequence of continuous linear maps `K : ℕ → E →L[𝕜] F` with a vector
sequence `u : ℕ → E`: `(causalCLMConv K u) n = ∑ j ∈ Finset.range (n + 1), K j (u (n - j))`. -/
def causalCLMConv (K : ℕ → E →L[𝕜] F) (u : ℕ → E) (n : ℕ) : F :=
  ∑ j ∈ Finset.range (n + 1), K j (u (n - j))

/-- Definitional formula for `causalCLMConv K u n`. -/
theorem causalCLMConv_def (K : ℕ → E →L[𝕜] F) (u : ℕ → E) (n : ℕ) :
    causalCLMConv K u n = ∑ j ∈ Finset.range (n + 1), K j (u (n - j)) := (rfl)

/-- At `n = 0`, `causalCLMConv K u 0 = K 0 (u 0)`. -/
@[simp, grind =] theorem causalCLMConv_zero_apply (K : ℕ → E →L[𝕜] F) (u : ℕ → E) :
    causalCLMConv K u 0 = K 0 (u 0) := by simp [causalCLMConv_def]

/-- `causalCLMConv` with the zero operator kernel vanishes identically. -/
@[simp] theorem causalCLMConv_zero_left (u : ℕ → E) :
    causalCLMConv (0 : ℕ → E →L[𝕜] F) u = 0 := by ext n; simp [causalCLMConv_def]

/-- `causalCLMConv` applied to the zero sequence vanishes identically. -/
@[simp] theorem causalCLMConv_zero_right (K : ℕ → E →L[𝕜] F) :
    causalCLMConv K (0 : ℕ → E) = 0 := by ext n; simp [causalCLMConv_def]

/-- `causalCLMConv` is additive in the operator-sequence kernel `K` when `F` has continuous
addition. -/
theorem causalCLMConv_add_left [ContinuousAdd F] (K₁ K₂ : ℕ → E →L[𝕜] F) (u : ℕ → E) :
    causalCLMConv (K₁ + K₂) u = causalCLMConv K₁ u + causalCLMConv K₂ u := by
  ext n; simp [causalCLMConv_def, Finset.sum_add_distrib]

/-- `causalCLMConv` is additive in the input sequence `u`. -/
theorem causalCLMConv_add_right (K : ℕ → E →L[𝕜] F) (u₁ u₂ : ℕ → E) :
    causalCLMConv K (u₁ + u₂) = causalCLMConv K u₁ + causalCLMConv K u₂ := by
  ext n; simp [causalCLMConv_def, Finset.sum_add_distrib]
end Algebraic

section Normed
variable [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pointwise finite triangle/operator-norm bound on `causalCLMConv K u n`. -/
theorem norm_causalCLMConv_le_sum (K : ℕ → E →L[𝕜] F) (u : ℕ → E) (n : ℕ) :
    ‖causalCLMConv K u n‖ ≤ ∑ j ∈ Finset.range (n + 1), ‖K j‖ * ‖u (n - j)‖ :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ (K j).le_opNorm (u (n - j))

/-- If `∑' k, ‖K k‖ < ∞` and `‖u j‖ ≤ B` for all `j ≤ n`, then
`‖causalCLMConv K u n‖ ≤ (∑' k, ‖K k‖) * B`. -/
theorem norm_causalCLMConv_le_of_le {K : ℕ → E →L[𝕜] F} (hK : Summable fun k : ℕ ↦ ‖K k‖)
    {u : ℕ → E} {B : ℝ} {n : ℕ} (hB : ∀ j ≤ n, ‖u j‖ ≤ B) :
    ‖causalCLMConv K u n‖ ≤ (∑' k : ℕ, ‖K k‖) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0 (Nat.zero_le n))
  calc
    ‖causalCLMConv K u n‖
      ≤ ∑ j ∈ Finset.range (n + 1), ‖K j‖ * ‖u (n - j)‖ := norm_causalCLMConv_le_sum K u n
    _ ≤ ∑ j ∈ Finset.range (n + 1), ‖K j‖ * B :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hB (n - j) (Nat.sub_le n j))
          (norm_nonneg _)
    _ = (∑ j ∈ Finset.range (n + 1), ‖K j‖) * B := (Finset.sum_mul _ _ B).symm
    _ ≤ (∑' k : ℕ, ‖K k‖) * B :=
        mul_le_mul_of_nonneg_right (hK.sum_le_tsum _ fun _ _ ↦ norm_nonneg _) hB0

/-- Uniform causal $\ell^1$--$\ell^\infty$ bound: if `∑' k, ‖K k‖ < ∞`, then
`‖causalCLMConv K u n‖ ≤ (∑' k : ℕ, ‖K k‖) * max_{j ≤ n} ‖u j‖`. -/
theorem norm_causalCLMConv_le {K : ℕ → E →L[𝕜] F} (hK : Summable fun k : ℕ ↦ ‖K k‖)
    (u : ℕ → E) (n : ℕ) :
    ‖causalCLMConv K u n‖ ≤ (∑' k : ℕ, ‖K k‖) *
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ ‖u j‖) :=
  norm_causalCLMConv_le_of_le hK fun j hj ↦
    Finset.le_sup' (fun i ↦ ‖u i‖) (b := j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- **Causal $\ell^1 * c_0 \subseteq c_0$ decay for operator sequences.** If
`∑' k, ‖K k‖ < ∞` and `u n → 0` as `n → ∞`, then `causalCLMConv K u n → 0` as `n → ∞`. -/
theorem tendsto_causalCLMConv_zero {K : ℕ → E →L[𝕜] F} (hK : Summable fun k : ℕ ↦ ‖K k‖)
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (causalCLMConv K u) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  have hu_norm : Tendsto (fun k : ℕ ↦ ‖u k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hu
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hu_norm) 1 zero_lt_one
  let M : ℝ := 1 + ∑ k ∈ Finset.range N₁, ‖u k‖
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hu_le (k : ℕ) : ‖u k‖ ≤ M := by
    by_cases hk : k < N₁
    · have hsum : ‖u k‖ ≤ ∑ j ∈ Finset.range N₁, ‖u j‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 hk)
      linarith
    · have h1 : ‖u k‖ < 1 := by simpa [Real.dist_eq] using hN₁ k (Nat.le_of_not_lt hk)
      have hsum0 : 0 ≤ ∑ j ∈ Finset.range N₁, ‖u j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  let S : ℝ := ∑' k : ℕ, ‖K k‖
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  let C : ℝ := 1 + S
  have hC_pos : 0 < C := by linarith
  intro ε hε
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hK.hasSum.tendsto_sum_nat) (ε / (2 * M))
    (by positivity)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hu_norm) (ε / (2 * C)) (by positivity)
  refine ⟨J + N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hJn : J ≤ n + 1 := by omega
  have hsplit := (norm_causalCLMConv_le_sum K u n).trans_eq
    (Finset.sum_range_add_sum_Ico (fun j ↦ ‖K j‖ * ‖u (n - j)‖) hJn).symm
  have hhead : ∑ j ∈ Finset.range J, ‖K j‖ * ‖u (n - j)‖ < ε / 2 := by
    have hle1 : ∑ j ∈ Finset.range J, ‖K j‖ * ‖u (n - j)‖ ≤
        (∑ j ∈ Finset.range J, ‖K j‖) * (ε / (2 * C)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hj' : j < J := Finset.mem_range.mp hj
      have hmn : N₀ ≤ n - j := by omega
      have hmn_lt : ‖u (n - j)‖ < ε / (2 * C) := by
        simpa [Real.dist_eq] using hN₀ (n - j) hmn
      exact hmn_lt.le
    have hle2 : ∑ j ∈ Finset.range J, ‖K j‖ ≤ S := hK.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    have hlt3 : S * (ε / (2 * C)) < C * (ε / (2 * C)) :=
      mul_lt_mul_of_pos_right (by linarith : S < C) (by positivity)
    have hCeq : C * (ε / (2 * C)) = ε / 2 := by field_simp
    exact (hle1.trans (mul_le_mul_of_nonneg_right hle2 (by positivity))).trans_lt
      (hlt3.trans_eq hCeq)
  have htail : ∑ j ∈ Finset.Ico J (n + 1), ‖K j‖ * ‖u (n - j)‖ < ε / 2 := by
    have hle1 : ∑ j ∈ Finset.Ico J (n + 1), ‖K j‖ * ‖u (n - j)‖ ≤
        (∑ j ∈ Finset.Ico J (n + 1), ‖K j‖) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu_le (n - j)) (norm_nonneg _)
    have htot : ∑ j ∈ Finset.range J, ‖K j‖ + ∑ j ∈ Finset.Ico J (n + 1), ‖K j‖ ≤ S := by
      rw [Finset.sum_range_add_sum_Ico _ hJn]
      exact hK.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    have hJdist : S - ∑ j ∈ Finset.range J, ‖K j‖ < ε / (2 * M) := by
      have hd := hJ J le_rfl
      rw [Real.dist_eq] at hd
      exact (le_abs_self _).trans_lt (by rwa [abs_sub_comm] at hd)
    have hico_lt : ∑ j ∈ Finset.Ico J (n + 1), ‖K j‖ < ε / (2 * M) := by linarith
    have hMeq : ε / (2 * M) * M = ε / 2 := by field_simp
    exact hle1.trans_lt ((mul_lt_mul_of_pos_right hico_lt hM_pos).trans_eq hMeq)
  linarith

end Normed

end CausalCLMConv

section CausalSMulConv
variable {𝕜 E : Type*}

section Algebraic
variable [AddCommMonoid E] [SMul 𝕜 E]

/-- Causal convolution of a scalar sequence `a : ℕ → 𝕜` with a vector sequence `u : ℕ → E`:
`(causalSMulConv a u) n = ∑ j ∈ Finset.range (n + 1), a j • u (n - j)`. -/
def causalSMulConv (a : ℕ → 𝕜) (u : ℕ → E) (n : ℕ) : E :=
  ∑ j ∈ Finset.range (n + 1), a j • u (n - j)

/-- Definitional formula for `causalSMulConv a u n`. -/
theorem causalSMulConv_def (a : ℕ → 𝕜) (u : ℕ → E) (n : ℕ) :
    causalSMulConv a u n = ∑ j ∈ Finset.range (n + 1), a j • u (n - j) := (rfl)

/-- At `n = 0`, `causalSMulConv a u 0 = a 0 • u 0`. -/
@[simp, grind =] theorem causalSMulConv_zero_apply (a : ℕ → 𝕜) (u : ℕ → E) :
    causalSMulConv a u 0 = a 0 • u 0 := by simp [causalSMulConv_def]
end Algebraic

section Module
variable [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- `causalSMulConv` with the zero scalar kernel vanishes identically. -/
@[simp] theorem causalSMulConv_zero_left (u : ℕ → E) :
    causalSMulConv (0 : ℕ → 𝕜) u = 0 := by ext n; simp [causalSMulConv_def]

/-- `causalSMulConv` applied to the zero vector sequence vanishes identically. -/
@[simp] theorem causalSMulConv_zero_right (a : ℕ → 𝕜) :
    causalSMulConv a (0 : ℕ → E) = 0 := by ext n; simp [causalSMulConv_def]

/-- `causalSMulConv` is additive in the scalar kernel `a`. -/
theorem causalSMulConv_add_left (a₁ a₂ : ℕ → 𝕜) (u : ℕ → E) :
    causalSMulConv (a₁ + a₂) u = causalSMulConv a₁ u + causalSMulConv a₂ u := by
  ext n; simp [causalSMulConv_def, add_smul, Finset.sum_add_distrib]

/-- `causalSMulConv` is additive in the vector sequence `u`. -/
theorem causalSMulConv_add_right (a : ℕ → 𝕜) (u₁ u₂ : ℕ → E) :
    causalSMulConv a (u₁ + u₂) = causalSMulConv a u₁ + causalSMulConv a u₂ := by
  ext n; simp [causalSMulConv_def, smul_add, Finset.sum_add_distrib]
end Module

section Normed
variable [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- `causalSMulConv a u` coincides with `causalCLMConv` applied to the scalar multiplication
operators `j ↦ ContinuousLinearMap.lsmul 𝕜 𝕜 (a j)`. -/
theorem causalSMulConv_eq_causalCLMConv (a : ℕ → 𝕜) (u : ℕ → E) :
    causalSMulConv a u =
      causalCLMConv (fun j ↦ (ContinuousLinearMap.lsmul 𝕜 𝕜 (a j) : E →L[𝕜] E)) u := (rfl)

/-- Pointwise finite triangle bound on `causalSMulConv a u n`. -/
theorem norm_causalSMulConv_le_sum (a : ℕ → 𝕜) (u : ℕ → E) (n : ℕ) :
    ‖causalSMulConv a u n‖ ≤ ∑ j ∈ Finset.range (n + 1), ‖a j‖ * ‖u (n - j)‖ :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ (norm_smul (a j) (u (n - j))).le

/-- If `∑' k, ‖a k‖ < ∞` and `‖u j‖ ≤ B` for all `j ≤ n`, then
`‖causalSMulConv a u n‖ ≤ (∑' k, ‖a k‖) * B`. -/
theorem norm_causalSMulConv_le_of_le {a : ℕ → 𝕜} (ha : Summable fun k : ℕ ↦ ‖a k‖)
    {u : ℕ → E} {B : ℝ} {n : ℕ} (hB : ∀ j ≤ n, ‖u j‖ ≤ B) :
    ‖causalSMulConv a u n‖ ≤ (∑' k : ℕ, ‖a k‖) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0 (Nat.zero_le n))
  calc
    ‖causalSMulConv a u n‖
      ≤ ∑ j ∈ Finset.range (n + 1), ‖a j‖ * ‖u (n - j)‖ := norm_causalSMulConv_le_sum a u n
    _ ≤ ∑ j ∈ Finset.range (n + 1), ‖a j‖ * B :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hB (n - j) (Nat.sub_le n j))
          (norm_nonneg _)
    _ = (∑ j ∈ Finset.range (n + 1), ‖a j‖) * B := (Finset.sum_mul _ _ B).symm
    _ ≤ (∑' k : ℕ, ‖a k‖) * B :=
        mul_le_mul_of_nonneg_right (ha.sum_le_tsum _ fun _ _ ↦ norm_nonneg _) hB0

/-- Uniform scalar causal $\ell^1$--$\ell^\infty$ bound: if `∑' k, ‖a k‖ < ∞`, then
`‖causalSMulConv a u n‖ ≤ (∑' k : ℕ, ‖a k‖) * max_{j ≤ n} ‖u j‖`. -/
theorem norm_causalSMulConv_le {a : ℕ → 𝕜} (ha : Summable fun k : ℕ ↦ ‖a k‖)
    (u : ℕ → E) (n : ℕ) :
    ‖causalSMulConv a u n‖ ≤ (∑' k : ℕ, ‖a k‖) *
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ ‖u j‖) :=
  norm_causalSMulConv_le_of_le ha fun j hj ↦
    Finset.le_sup' (fun i ↦ ‖u i‖) (b := j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- **Causal $\ell^1 * c_0 \subseteq c_0$ decay for scalar--vector convolutions.** If
`∑' k, ‖a k‖ < ∞` and `u n → 0` as `n → ∞`, then `causalSMulConv a u n → 0` as `n → ∞`. -/
theorem tendsto_causalSMulConv_zero {a : ℕ → 𝕜} (ha : Summable fun k : ℕ ↦ ‖a k‖)
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (causalSMulConv a u) atTop (𝓝 0) := by
  rw [causalSMulConv_eq_causalCLMConv]
  refine tendsto_causalCLMConv_zero ?_ hu
  refine ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (a k)) fun x ↦ (norm_smul (a k) x).le
end Normed
end CausalSMulConv

end DiscreteConvolution
