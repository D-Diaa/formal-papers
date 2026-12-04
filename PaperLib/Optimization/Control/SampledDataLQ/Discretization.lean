module

public import PaperLib.Optimization.Control.ZeroOrderHold
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sampled-Data Linear-Quadratic Integral Discretization

This module develops exact zero-order hold (ZOH) integral discretization of continuous-time
linear-quadratic (LQ) output-tracking optimal control problems over finite-dimensional real state,
input, and output spaces:

1. **Intra-sample output propagation and exact sampled-data LQ weights**:
   `PaperLib.Dynamics.zohOutputPropMat` $\Psi(\tau) = [C_c \Phi(\tau) \;\; C_c B_d(\tau) + D_c]$,
   the exact sampled-data discrete quadratic weight matrix `PaperLib.Dynamics.sampledLQWeight`
   $Q_d(h) = \int_0^h \Psi(\tau)^\top Q_c \Psi(\tau)\,d\tau$, the reference cross-term matrix
   `PaperLib.Dynamics.sampledLQRefMat` $M_d(h) = -\int_0^h \Psi(\tau)^\top Q_c\,d\tau$, and the
   extended quadratic stage cost `PaperLib.Dynamics.sampledLQStageCost`.
2. **Matrix differential equations, symmetry, block structure, and positive semidefiniteness**:
   continuity of $\tau \mapsto \Psi(\tau)$, step-size matrix ODEs
   `PaperLib.Dynamics.hasDerivAt_sampledLQWeight` and
   `PaperLib.Dynamics.hasDerivAt_sampledLQRefMat`, symmetry
   `PaperLib.Dynamics.isSymm_sampledLQWeight`, off-diagonal block transpose identity
   `PaperLib.Dynamics.toBlocks₂₁_sampledLQWeight`, and positive semidefiniteness
   `PaperLib.Dynamics.posSemidef_sampledLQWeight` and
   `PaperLib.Dynamics.posSemidef_sampledLQWeight_transpose_mul_self`.
3. **Single-step and multi-step exact sampled-data LQ cost equivalence**:
   single-interval exactness `PaperLib.Dynamics.integral_half_quad_output_sub_eq_sampledLQStageCost`
   and uniform-grid multi-step exactness
   `PaperLib.Dynamics.integral_sampled_lq_eq_sum_sampledLQStageCost` on $[a, b]$ as well as
   `PaperLib.Dynamics.integral_sampled_lq_horizon_eq_sum_sampledLQStageCost` on
   $[t_0, t_0 + N T_s]$ for all $N \in \mathbb{N}$ and $T_s \ge 0$.
4. **Small-step $h \to 0$ asymptotics and scalar integrator evaluation**:
   divided-difference limits `PaperLib.Dynamics.tendsto_inv_smul_sampledLQWeight` and
   `PaperLib.Dynamics.tendsto_inv_smul_sampledLQRefMat` recovering the naive Euler / Riemann
   integrand at $\tau = 0$, contrasted with `PaperLib.Dynamics.sampledLQWeight_fin_one_integrator`
   showing that the scalar integrator develops strictly nonzero state-input cross-coupling
   $(h^2 / 2) I_1$ for every $h > 0$ despite zero continuous-time feedthrough $D_c = 0$.

## Main definitions

- `PaperLib.Dynamics.zohOutputPropMat`: intra-sample ZOH state-input-to-output propagation matrix.
- `PaperLib.Dynamics.sampledLQWeight`: exact sampled-data discrete quadratic weight matrix.
- `PaperLib.Dynamics.sampledLQRefMat`: exact sampled-data discrete reference cross-term matrix.
- `PaperLib.Dynamics.sampledLQStageCost`: discrete extended linear-quadratic stage cost.

## Main results

- `PaperLib.Dynamics.zohOutputPropMat_def`, `PaperLib.Dynamics.zohOutputPropMat_zero`,
  `PaperLib.Dynamics.zohOutputPropMat_mulVec_sumElim`,
  `PaperLib.Dynamics.continuous_zohOutputPropMat`,
  `PaperLib.Dynamics.hasDerivAt_zohOutputPropMat`.
- `PaperLib.Dynamics.sampledLQWeight_def`, `PaperLib.Dynamics.sampledLQWeight_zero`,
  `PaperLib.Dynamics.sampledLQWeight_zero_weight`, `PaperLib.Dynamics.sampledLQWeight_apply`.
- `PaperLib.Dynamics.sampledLQRefMat_def`, `PaperLib.Dynamics.sampledLQRefMat_zero`,
  `PaperLib.Dynamics.sampledLQRefMat_zero_weight`, `PaperLib.Dynamics.sampledLQRefMat_apply`.
- `PaperLib.Dynamics.sampledLQStageCost_def`,
  `PaperLib.Dynamics.sampledLQStageCost_zero_state_zero_input`,
  `PaperLib.Dynamics.sampledLQStageCost_zero_params`,
  `PaperLib.Dynamics.sampledLQStageCost_eq_toBlocks_of_isSymm`.
- `PaperLib.Dynamics.hasDerivAt_sampledLQWeight`, `PaperLib.Dynamics.hasDerivAt_sampledLQRefMat`,
  `PaperLib.Dynamics.isSymm_sampledLQWeight`, `PaperLib.Dynamics.toBlocks₁₁_sampledLQWeight`,
  `PaperLib.Dynamics.toBlocks₁₂_sampledLQWeight`, `PaperLib.Dynamics.toBlocks₂₁_sampledLQWeight`,
  `PaperLib.Dynamics.toBlocks₂₂_sampledLQWeight`,
  `PaperLib.Dynamics.dotProduct_sampledLQWeight_mulVec`,
  `PaperLib.Dynamics.dotProduct_sampledLQRefMat_mulVec`,
  `PaperLib.Dynamics.posSemidef_sampledLQWeight`,
  `PaperLib.Dynamics.posSemidef_sampledLQWeight_transpose_mul_self`.
- `PaperLib.Dynamics.integral_half_quad_output_sub_eq_sampledLQStageCost`,
  `PaperLib.Dynamics.integral_sampled_lq_eq_sum_sampledLQStageCost_timeGridNode`,
  `PaperLib.Dynamics.integral_sampled_lq_eq_sum_sampledLQStageCost`,
  `PaperLib.Dynamics.integral_sampled_lq_horizon_eq_sum_sampledLQStageCost`,
  `PaperLib.Dynamics.integral_sampled_lq_linearVariationOfConstants_eq_sum`.
- `PaperLib.Dynamics.tendsto_inv_smul_sampledLQWeight`,
  `PaperLib.Dynamics.tendsto_inv_smul_sampledLQRefMat`,
  `PaperLib.Dynamics.sampledLQWeight_fin_one_integrator`.

## References

- C. F. Van Loan, *Computing integrals involving the matrix exponential*,
  IEEE Trans. Automat. Control 23 (1978), no. 3, 395–404,
  doi:10.1109/TAC.1978.1101743.
- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank,
  *Matrix Riccati Equations in Control and Systems Theory*,
  Systems & Control: Foundations & Applications, Birkhäuser, Basel, 2003,
  doi:10.1007/978-3-0348-8081-7.
-/

public section

open MeasureTheory Dynamics
open scoped Matrix

namespace PaperLib.Dynamics

section MatrixPiHelpers

private def piToMatrixCLM (m n : Type*) : (m → n → ℝ) →L[ℝ] Matrix m n ℝ where
  toFun f := Matrix.of f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)

private lemma tendsto_matrix_nhds_iff {α m n : Type*} {l : Filter α} {F : α → Matrix m n ℝ}
    {M : Matrix m n ℝ} :
    Filter.Tendsto F l (nhds M) ↔
      ∀ (i : m) (j : n), Filter.Tendsto (fun a ↦ F a i j) l (nhds (M i j)) := by
  refine ⟨fun h i j ↦ ((continuous_id.matrix_elem i j).tendsto M).comp h, fun h ↦ ?_⟩
  have hpi := tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j
  have hcomp := ((piToMatrixCLM m n).continuous.tendsto (fun i j ↦ M i j)).comp hpi
  have hM : piToMatrixCLM m n (fun i j ↦ M i j) = M := by ext; rfl
  have hF : (piToMatrixCLM m n ∘ fun a i j ↦ F a i j) = F := by funext a; ext; rfl
  rwa [hM, hF] at hcomp

private lemma hasDerivAt_tvs_iff_tendsto_inv_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {f : ℝ → E} {f' : E} {t : ℝ} :
    HasDerivAt f f' t ↔
      Filter.Tendsto (fun p : ℝ × ℝ ↦ (p.1 - p.2)⁻¹ • (f p.1 - f p.2 - (p.1 - p.2) • f'))
        (nhds t ×ˢ pure t) (nhds 0) := by
  rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  simp only [ContinuousLinearMap.toSpanSingleton_apply]
  refine Asymptotics.isLittleOTVS_iff_tendsto_inv_smul <| Filter.Eventually.of_forall fun p hp ↦ ?_
  rw [sub_eq_zero.mp hp, sub_self, sub_self, zero_smul, sub_zero]

private lemma hasDerivAt_matrix_iff {m n : Type*} {F : ℝ → Matrix m n ℝ} {F' : Matrix m n ℝ}
    {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ (i : m) (j : n), HasDerivAt (fun s ↦ F s i j) (F' i j) t := by
  rw [hasDerivAt_tvs_iff_tendsto_inv_smul, tendsto_matrix_nhds_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [hasDerivAt_tvs_iff_tendsto_inv_smul]
  rfl

end MatrixPiHelpers

/-! ### 1. Intra-sample ZOH output propagation, sampled-data weights, and stage cost -/

section OutputPropMat

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx]

/-- Intra-sample ZOH state-input-to-output propagation matrix
$\Psi(\tau) = [C_c \Phi(\tau) \;\; C_c B_d(\tau) + D_c]$ in
$M_{n_y \times (n_x \oplus n_u)}(\mathbb{R})$ at elapsed time $\tau \in \mathbb{R}$. -/
noncomputable def zohOutputPropMat (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (τ : ℝ) : Matrix ny (nx ⊕ nu) ℝ :=
  Matrix.fromCols (Cc * zohStateMat Ac τ) (Cc * zohInputMat Ac Bc τ + Dc)

/-- Definitional column-block expression for `PaperLib.Dynamics.zohOutputPropMat`. -/
theorem zohOutputPropMat_def (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (τ : ℝ) :
    zohOutputPropMat Ac Bc Cc Dc τ =
      Matrix.fromCols (Cc * zohStateMat Ac τ) (Cc * zohInputMat Ac Bc τ + Dc) := by rfl

@[simp, grind =]
lemma zohOutputPropMat_apply_inl (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (τ : ℝ) (i : ny) (j : nx) :
    zohOutputPropMat Ac Bc Cc Dc τ i (Sum.inl j) = (Cc * zohStateMat Ac τ) i j := by rfl

@[simp, grind =]
lemma zohOutputPropMat_apply_inr (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (τ : ℝ) (i : ny) (j : nu) :
    zohOutputPropMat Ac Bc Cc Dc τ i (Sum.inr j) = (Cc * zohInputMat Ac Bc τ + Dc) i j := by rfl

/-- At elapsed time $\tau = 0$, `PaperLib.Dynamics.zohOutputPropMat` reduces to $[C_c \;\; D_c]$. -/
@[simp, grind =]
lemma zohOutputPropMat_zero (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) :
    zohOutputPropMat Ac Bc Cc Dc 0 = Matrix.fromCols Cc Dc := by
  rw [zohOutputPropMat_def, zohStateMat_zero, zohInputMat_zero, Matrix.mul_one, Matrix.mul_zero,
    zero_add]

/-- When both output matrices $C_c = 0$ and $D_c = 0$,
`PaperLib.Dynamics.zohOutputPropMat` vanishes. -/
@[simp, grind =]
lemma zohOutputPropMat_zero_output (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ) (τ : ℝ) :
    zohOutputPropMat Ac Bc (0 : Matrix ny nx ℝ) (0 : Matrix ny nu ℝ) τ = 0 := by
  ext i (j | j) <;> simp

/-- Continuity of the ZOH input matrix $\tau \mapsto B_d(\tau)$ on $\mathbb{R}$. -/
theorem continuous_zohInputMat (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ) :
    Continuous (zohInputMat Ac Bc) :=
  continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr fun τ ↦
    ((hasDerivAt_matrix_iff.mp (hasDerivAt_zohInputMat Ac Bc τ)) i j).continuousAt

/-- Continuity of $\tau \mapsto \Psi(\tau)$ (`PaperLib.Dynamics.zohOutputPropMat`) on
$\mathbb{R}$. -/
theorem continuous_zohOutputPropMat (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) :
    Continuous (zohOutputPropMat Ac Bc Cc Dc) := by
  have hL : Continuous fun τ : ℝ ↦ Cc * zohStateMat Ac τ :=
    continuous_const.matrix_mul (continuous_zohStateMat Ac)
  have hR : Continuous fun τ : ℝ ↦ Cc * zohInputMat Ac Bc τ + Dc :=
    (continuous_const.matrix_mul (continuous_zohInputMat Ac Bc)).add continuous_const
  refine continuous_matrix fun i j ↦ ?_
  cases j with
  | inl k => exact hL.matrix_elem i k
  | inr k => exact hR.matrix_elem i k

/-- Derivative of `PaperLib.Dynamics.zohOutputPropMat` with respect to elapsed time $\tau$:
$\frac{d}{d\tau}\Psi(\tau) = [C_c \Phi(\tau) A_c \;\; C_c \Phi(\tau) B_c]$. -/
theorem hasDerivAt_zohOutputPropMat (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (τ : ℝ) :
    HasDerivAt (zohOutputPropMat Ac Bc Cc Dc)
      (Matrix.fromCols (Cc * (zohStateMat Ac τ * Ac)) (Cc * (zohStateMat Ac τ * Bc))) τ := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  cases j with
  | inl k =>
    change HasDerivAt (fun s : ℝ ↦ ∑ l : nx, Cc i l * zohStateMat Ac s l k)
      (∑ l : nx, Cc i l * (zohStateMat Ac τ * Ac) l k) τ
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    exact ((hasDerivAt_matrix_iff.mp (hasDerivAt_zohStateMat_right Ac τ)) l k).const_mul (Cc i l)
  | inr k =>
    change HasDerivAt (fun s : ℝ ↦ (∑ l : nx, Cc i l * zohInputMat Ac Bc s l k) + Dc i k)
      (∑ l : nx, Cc i l * (zohStateMat Ac τ * Bc) l k) τ
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ l : nx, Cc i l * zohInputMat Ac Bc s l k)
        (∑ l : nx, Cc i l * (zohStateMat Ac τ * Bc) l k) τ :=
      HasDerivAt.fun_sum fun l _ ↦
        ((hasDerivAt_matrix_iff.mp (hasDerivAt_zohInputMat Ac Bc τ)) l k).const_mul (Cc i l)
    simpa using hsum.add_const (Dc i k)

end OutputPropMat

section OutputPropMatMulVec

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]

/-- Action of `PaperLib.Dynamics.zohOutputPropMat` on a stacked state-input vector `Sum.elim x u`:
$\Psi(\tau)\begin{bmatrix} x \\ u \end{bmatrix} = C_c(\Phi(\tau) x + B_d(\tau) u) + D_c u$. -/
theorem zohOutputPropMat_mulVec_sumElim (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (τ : ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    zohOutputPropMat Ac Bc Cc Dc τ *ᵥ Sum.elim x u =
      Cc *ᵥ (zohStateMat Ac τ *ᵥ x + zohInputMat Ac Bc τ *ᵥ u) + Dc *ᵥ u := by
  rw [zohOutputPropMat_def, Matrix.fromCols_mulVec_sumElim, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← add_assoc, ← Matrix.mulVec_add]

end OutputPropMatMulVec

section StageCost

variable {nx nu : Type*} [Fintype nx] [Fintype nu]

/-- Discrete extended linear-quadratic stage cost
$\ell(x, u) = \frac{1}{2} \begin{bmatrix} x \\ u \end{bmatrix}^\top Q
\begin{bmatrix} x \\ u \end{bmatrix} + q^\top \begin{bmatrix} x \\ u \end{bmatrix} + \rho$. -/
noncomputable def sampledLQStageCost (Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (q : nx ⊕ nu → ℝ)
    (ρ : ℝ) (x : nx → ℝ) (u : nu → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Sum.elim x u ⬝ᵥ (Q *ᵥ Sum.elim x u)) + q ⬝ᵥ Sum.elim x u + ρ

/-- Definitional expression for `PaperLib.Dynamics.sampledLQStageCost`. -/
theorem sampledLQStageCost_def (Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (q : nx ⊕ nu → ℝ) (ρ : ℝ)
    (x : nx → ℝ) (u : nu → ℝ) :
    sampledLQStageCost Q q ρ x u =
      (1 / 2 : ℝ) * (Sum.elim x u ⬝ᵥ (Q *ᵥ Sum.elim x u)) + q ⬝ᵥ Sum.elim x u + ρ := by rfl

@[simp, grind =]
lemma sampledLQStageCost_zero_state_zero_input (Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ)
    (q : nx ⊕ nu → ℝ) (ρ : ℝ) :
    sampledLQStageCost Q q ρ 0 0 = ρ := by
  simp [sampledLQStageCost]

@[simp, grind =]
lemma sampledLQStageCost_zero_params (x : nx → ℝ) (u : nu → ℝ) :
    sampledLQStageCost (0 : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) 0 0 x u = 0 := by
  simp [sampledLQStageCost]

/-- Block expansion of `PaperLib.Dynamics.sampledLQStageCost` into state, cross, and input terms
for a symmetric joint weight matrix $Q$. -/
theorem sampledLQStageCost_eq_toBlocks_of_isSymm {Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ}
    (hQ : Q.IsSymm) (q : nx ⊕ nu → ℝ) (ρ : ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    sampledLQStageCost Q q ρ x u =
      (1 / 2 : ℝ) * (x ⬝ᵥ (Q.toBlocks₁₁ *ᵥ x)) + x ⬝ᵥ (Q.toBlocks₁₂ *ᵥ u) +
        (1 / 2 : ℝ) * (u ⬝ᵥ (Q.toBlocks₂₂ *ᵥ u)) +
        (q ∘ Sum.inl) ⬝ᵥ x + (q ∘ Sum.inr) ⬝ᵥ u + ρ := by
  have h21 : Q.toBlocks₂₁ = Q.toBlocks₁₂ᵀ := by
    ext i j
    exact congr_fun (congr_fun hQ.symm (Sum.inr i)) (Sum.inl j)
  have hquad : Sum.elim x u ⬝ᵥ (Q *ᵥ Sum.elim x u) =
      x ⬝ᵥ (Q.toBlocks₁₁ *ᵥ x) + x ⬝ᵥ (Q.toBlocks₁₂ *ᵥ u) +
        u ⬝ᵥ (Q.toBlocks₂₁ *ᵥ x) + u ⬝ᵥ (Q.toBlocks₂₂ *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply,
      mul_add, Finset.sum_add_distrib]
    ring
  have hcross : u ⬝ᵥ (Q.toBlocks₂₁ *ᵥ x) = x ⬝ᵥ (Q.toBlocks₁₂ *ᵥ u) := by
    rw [h21, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hlin : q ⬝ᵥ Sum.elim x u = (q ∘ Sum.inl) ⬝ᵥ x + (q ∘ Sum.inr) ⬝ᵥ u := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [sampledLQStageCost_def, hquad, hcross, hlin]
  ring

end StageCost

/-! ### 2. Matrix ODEs, symmetry, positive semidefiniteness, and block structure -/

section SampledWeights

open scoped Matrix.Norms.Elementwise

private lemma elementwise_integral_map {m n : Type*} [Fintype m] [Fintype n]
    {F : ℝ → Matrix m n ℝ} (hF : Continuous F) (a b : ℝ)
    (L : Matrix m n ℝ →ₗ[ℝ] ℝ) (hL : Continuous fun M : m → n → ℝ ↦ L (Matrix.of M)) :
    L (∫ τ in a..b, F τ) = ∫ τ in a..b, L (F τ) := by
  let _ : TopologicalSpace (Matrix m n ℝ) :=
    (Matrix.normedAddCommGroup (m := m) (n := n) (α := ℝ)).toUniformSpace.toTopologicalSpace
  have hF' : Continuous F := continuous_pi fun r ↦ continuous_pi fun s ↦ hF.matrix_elem r s
  let L' : Matrix m n ℝ →L[ℝ] ℝ := { L with cont := hL }
  exact (L'.intervalIntegral_comp_comm (hF'.intervalIntegrable a b)).symm

private lemma elementwise_integral_apply {m n : Type*} [Fintype m] [Fintype n]
    {F : ℝ → Matrix m n ℝ} (hF : Continuous F) (a b : ℝ) (i : m) (j : n) :
    (∫ τ in a..b, F τ) i j = ∫ τ in a..b, F τ i j :=
  elementwise_integral_map hF a b
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ((continuous_apply j).comp (continuous_apply i))

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny]

/-- Exact sampled-data discrete quadratic weight matrix
$Q_d(h) = \int_0^h \Psi(\tau)^\top Q_c \Psi(\tau)\,d\tau
\in M_{(n_x \oplus n_u) \times (n_x \oplus n_u)}(\mathbb{R})$. -/
noncomputable def sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ) :
    Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ :=
  ∫ τ in (0 : ℝ)..h, (zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc * zohOutputPropMat Ac Bc Cc Dc τ

/-- Definitional integral expression for `PaperLib.Dynamics.sampledLQWeight`. -/
theorem sampledLQWeight_def (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ) :
    sampledLQWeight Ac Bc Cc Dc Qc h =
      ∫ τ in (0 : ℝ)..h,
        (zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc * zohOutputPropMat Ac Bc Cc Dc τ := by rfl

@[simp, grind =]
lemma sampledLQWeight_zero (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) :
    sampledLQWeight Ac Bc Cc Dc Qc 0 = 0 := by simp [sampledLQWeight]

@[simp, grind =]
lemma sampledLQWeight_zero_weight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (h : ℝ) :
    sampledLQWeight Ac Bc Cc Dc (0 : Matrix ny ny ℝ) h = 0 := by simp [sampledLQWeight]

/-- Exact sampled-data discrete reference cross-term matrix
$M_d(h) = -\int_0^h \Psi(\tau)^\top Q_c\,d\tau \in M_{(n_x \oplus n_u) \times n_y}(\mathbb{R})$. -/
noncomputable def sampledLQRefMat (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ) :
    Matrix (nx ⊕ nu) ny ℝ :=
  -(∫ τ in (0 : ℝ)..h, (zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc)

/-- Definitional integral expression for `PaperLib.Dynamics.sampledLQRefMat`. -/
theorem sampledLQRefMat_def (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ) :
    sampledLQRefMat Ac Bc Cc Dc Qc h =
      -(∫ τ in (0 : ℝ)..h, (zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc) := by rfl

@[simp, grind =]
lemma sampledLQRefMat_zero (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) :
    sampledLQRefMat Ac Bc Cc Dc Qc 0 = 0 := by simp [sampledLQRefMat]

@[simp, grind =]
lemma sampledLQRefMat_zero_weight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (h : ℝ) :
    sampledLQRefMat Ac Bc Cc Dc (0 : Matrix ny ny ℝ) h = 0 := by simp [sampledLQRefMat]

omit [Fintype nu] in
private lemma continuous_sampledLQWeightIntegrand (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) :
    Continuous fun τ : ℝ ↦
      (zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc * zohOutputPropMat Ac Bc Cc Dc τ := by
  have hΨ := continuous_zohOutputPropMat Ac Bc Cc Dc
  exact (hΨ.matrix_transpose.matrix_mul continuous_const).matrix_mul hΨ

omit [Fintype nu] in
private lemma continuous_sampledLQRefIntegrand (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) :
    Continuous fun τ : ℝ ↦ (zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc :=
  (continuous_zohOutputPropMat Ac Bc Cc Dc).matrix_transpose.matrix_mul continuous_const

omit [Fintype nu] in
private lemma zohOutputPropMat_quad_eq_fromBlocks (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (τ : ℝ) :
    (zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc * zohOutputPropMat Ac Bc Cc Dc τ =
      Matrix.fromBlocks
        ((Cc * zohStateMat Ac τ)ᵀ * Qc * (Cc * zohStateMat Ac τ))
        ((Cc * zohStateMat Ac τ)ᵀ * Qc * (Cc * zohInputMat Ac Bc τ + Dc))
        ((Cc * zohInputMat Ac Bc τ + Dc)ᵀ * Qc * (Cc * zohStateMat Ac τ))
        ((Cc * zohInputMat Ac Bc τ + Dc)ᵀ * Qc * (Cc * zohInputMat Ac Bc τ + Dc)) := by
  rw [zohOutputPropMat_def, Matrix.transpose_fromCols, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols]

/-- Entrywise scalar interval-integral representation of `PaperLib.Dynamics.sampledLQWeight`. -/
theorem sampledLQWeight_apply (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ)
    (i j : nx ⊕ nu) :
    sampledLQWeight Ac Bc Cc Dc Qc h i j =
      ∫ τ in (0 : ℝ)..h,
        ((zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc * zohOutputPropMat Ac Bc Cc Dc τ) i j :=
  elementwise_integral_apply (continuous_sampledLQWeightIntegrand Ac Bc Cc Dc Qc) 0 h i j

/-- Entrywise scalar interval-integral representation of `PaperLib.Dynamics.sampledLQRefMat`. -/
theorem sampledLQRefMat_apply (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ)
    (i : nx ⊕ nu) (j : ny) :
    sampledLQRefMat Ac Bc Cc Dc Qc h i j =
      -(∫ τ in (0 : ℝ)..h, ((zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc) i j) := by
  rw [sampledLQRefMat_def, Matrix.neg_apply,
    elementwise_integral_apply (continuous_sampledLQRefIntegrand Ac Bc Cc Dc Qc) 0 h i j]

/-- Step-size matrix differential equation for `PaperLib.Dynamics.sampledLQWeight`:
$\frac{d}{dh} Q_d(h) = \Psi(h)^\top Q_c \Psi(h)$. -/
theorem hasDerivAt_sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ) :
    HasDerivAt (sampledLQWeight Ac Bc Cc Dc Qc)
      ((zohOutputPropMat Ac Bc Cc Dc h)ᵀ * Qc * zohOutputPropMat Ac Bc Cc Dc h) h := by
  rw [hasDerivAt_matrix_iff]; intro i j
  have hentry := (continuous_sampledLQWeightIntegrand Ac Bc Cc Dc Qc).matrix_elem i j
  exact (intervalIntegral.integral_hasDerivAt_right (hentry.intervalIntegrable 0 h)
    (hentry.stronglyMeasurableAtFilter volume (nhds h)) hentry.continuousAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ sampledLQWeight_apply Ac Bc Cc Dc Qc s i j)

/-- Continuity of $h \mapsto Q_d(h)$ (`PaperLib.Dynamics.sampledLQWeight`) on $\mathbb{R}$. -/
theorem continuous_sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) :
    Continuous (sampledLQWeight Ac Bc Cc Dc Qc) :=
  continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr fun h ↦
    ((hasDerivAt_matrix_iff.mp (hasDerivAt_sampledLQWeight Ac Bc Cc Dc Qc h)) i j).continuousAt

/-- Step-size matrix differential equation for `PaperLib.Dynamics.sampledLQRefMat`:
$\frac{d}{dh} M_d(h) = -\Psi(h)^\top Q_c$. -/
theorem hasDerivAt_sampledLQRefMat (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ) :
    HasDerivAt (sampledLQRefMat Ac Bc Cc Dc Qc)
      (-((zohOutputPropMat Ac Bc Cc Dc h)ᵀ * Qc)) h := by
  rw [hasDerivAt_matrix_iff]; intro i j
  have hentry := (continuous_sampledLQRefIntegrand Ac Bc Cc Dc Qc).matrix_elem i j
  exact (intervalIntegral.integral_hasDerivAt_right (hentry.intervalIntegrable 0 h)
    (hentry.stronglyMeasurableAtFilter volume (nhds h)) hentry.continuousAt).neg
    |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ sampledLQRefMat_apply Ac Bc Cc Dc Qc s i j)

/-- Continuity of $h \mapsto M_d(h)$ (`PaperLib.Dynamics.sampledLQRefMat`) on $\mathbb{R}$. -/
theorem continuous_sampledLQRefMat (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) :
    Continuous (sampledLQRefMat Ac Bc Cc Dc Qc) :=
  continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr fun h ↦
    ((hasDerivAt_matrix_iff.mp (hasDerivAt_sampledLQRefMat Ac Bc Cc Dc Qc h)) i j).continuousAt

/-- Transpose invariance of `PaperLib.Dynamics.sampledLQWeight` whenever $Q_c$ is symmetric, for
every $h \in \mathbb{R}$. -/
theorem transpose_sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) {Qc : Matrix ny ny ℝ}
    (hQc : Qc.IsSymm) (h : ℝ) :
    (sampledLQWeight Ac Bc Cc Dc Qc h)ᵀ = sampledLQWeight Ac Bc Cc Dc Qc h := by
  ext i j
  rw [Matrix.transpose_apply, sampledLQWeight_apply, sampledLQWeight_apply]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hsymm : ((zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc * zohOutputPropMat Ac Bc Cc Dc τ)ᵀ =
      (zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc * zohOutputPropMat Ac Bc Cc Dc τ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQc.eq,
      Matrix.mul_assoc]
  exact congr_fun (congr_fun hsymm i) j

/-- Whenever $Q_c$ is symmetric, `PaperLib.Dynamics.sampledLQWeight Ac Bc Cc Dc Qc h` is symmetric
for every $h \in \mathbb{R}$. -/
theorem isSymm_sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) {Qc : Matrix ny ny ℝ}
    (hQc : Qc.IsSymm) (h : ℝ) :
    (sampledLQWeight Ac Bc Cc Dc Qc h).IsSymm :=
  transpose_sampledLQWeight Ac Bc Cc Dc hQc h

/-- Top-left state-state block $Q_{xx}(h)$ of `PaperLib.Dynamics.sampledLQWeight`:
$Q_{xx}(h) = \int_0^h (C_c \Phi(\tau))^\top Q_c (C_c \Phi(\tau))\,d\tau$. -/
theorem toBlocks₁₁_sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ) :
    (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₁₁ =
      ∫ τ in (0 : ℝ)..h, (Cc * zohStateMat Ac τ)ᵀ * Qc * (Cc * zohStateMat Ac τ) := by
  have hL : Continuous fun τ : ℝ ↦ Cc * zohStateMat Ac τ :=
    continuous_const.matrix_mul (continuous_zohStateMat Ac)
  ext i j; change sampledLQWeight Ac Bc Cc Dc Qc h (Sum.inl i) (Sum.inl j) = _
  rw [sampledLQWeight_apply,
    elementwise_integral_apply ((hL.matrix_transpose.matrix_mul continuous_const).matrix_mul hL)
      0 h i j]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [zohOutputPropMat_quad_eq_fromBlocks]; rfl

/-- Top-right state-input cross-coupling block $S_{xu}(h)$ of `PaperLib.Dynamics.sampledLQWeight`:
$S_{xu}(h) = \int_0^h (C_c \Phi(\tau))^\top Q_c (C_c B_d(\tau) + D_c)\,d\tau$. -/
theorem toBlocks₁₂_sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ) :
    (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₁₂ =
      ∫ τ in (0 : ℝ)..h, (Cc * zohStateMat Ac τ)ᵀ * Qc * (Cc * zohInputMat Ac Bc τ + Dc) := by
  have hL : Continuous fun τ : ℝ ↦ Cc * zohStateMat Ac τ :=
    continuous_const.matrix_mul (continuous_zohStateMat Ac)
  have hR : Continuous fun τ : ℝ ↦ Cc * zohInputMat Ac Bc τ + Dc :=
    (continuous_const.matrix_mul (continuous_zohInputMat Ac Bc)).add continuous_const
  ext i j; change sampledLQWeight Ac Bc Cc Dc Qc h (Sum.inl i) (Sum.inr j) = _
  rw [sampledLQWeight_apply,
    elementwise_integral_apply ((hL.matrix_transpose.matrix_mul continuous_const).matrix_mul hR)
      0 h i j]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [zohOutputPropMat_quad_eq_fromBlocks]; rfl

/-- Bottom-right input-input block $R_{uu}(h)$ of `PaperLib.Dynamics.sampledLQWeight`:
$R_{uu}(h) = \int_0^h (C_c B_d(\tau) + D_c)^\top Q_c (C_c B_d(\tau) + D_c)\,d\tau$. -/
theorem toBlocks₂₂_sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ) :
    (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₂₂ =
      ∫ τ in (0 : ℝ)..h,
        (Cc * zohInputMat Ac Bc τ + Dc)ᵀ * Qc * (Cc * zohInputMat Ac Bc τ + Dc) := by
  have hR : Continuous fun τ : ℝ ↦ Cc * zohInputMat Ac Bc τ + Dc :=
    (continuous_const.matrix_mul (continuous_zohInputMat Ac Bc)).add continuous_const
  ext i j; change sampledLQWeight Ac Bc Cc Dc Qc h (Sum.inr i) (Sum.inr j) = _
  rw [sampledLQWeight_apply,
    elementwise_integral_apply ((hR.matrix_transpose.matrix_mul continuous_const).matrix_mul hR)
      0 h i j]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [zohOutputPropMat_quad_eq_fromBlocks]; rfl

/-- Off-diagonal block transpose identity for `PaperLib.Dynamics.sampledLQWeight`: whenever $Q_c$ is
symmetric, the lower-left block equals the transpose of the upper-right cross-coupling block. -/
theorem toBlocks₂₁_sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) {Qc : Matrix ny ny ℝ}
    (hQc : Qc.IsSymm) (h : ℝ) :
    (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₂₁ =
      (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₁₂ᵀ := by
  have hsymm := transpose_sampledLQWeight Ac Bc Cc Dc hQc h
  ext i j
  exact congr_fun (congr_fun hsymm.symm (Sum.inr i)) (Sum.inl j)

/-- Integral quadratic-form identity for `PaperLib.Dynamics.sampledLQWeight`: for every
$z \in \mathbb{R}^{n_x \oplus n_u}$ and $h \in \mathbb{R}$,
$z^\top Q_d(h) z = \int_0^h (\Psi(\tau) z)^\top Q_c (\Psi(\tau) z)\,d\tau$. -/
theorem dotProduct_sampledLQWeight_mulVec (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ)
    (z : nx ⊕ nu → ℝ) :
    z ⬝ᵥ (sampledLQWeight Ac Bc Cc Dc Qc h *ᵥ z) =
      ∫ τ in (0 : ℝ)..h,
        (zohOutputPropMat Ac Bc Cc Dc τ *ᵥ z) ⬝ᵥ
          (Qc *ᵥ (zohOutputPropMat Ac Bc Cc Dc τ *ᵥ z)) := by
  let qL : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ z ⬝ᵥ (M *ᵥ z)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hqL : Continuous fun M : (nx ⊕ nu) → (nx ⊕ nu) → ℝ ↦ qL (Matrix.of M) := by
    change Continuous fun M : (nx ⊕ nu) → (nx ⊕ nu) → ℝ ↦
      ∑ i : nx ⊕ nu, z i * ∑ j : nx ⊕ nu, M i j * z j
    fun_prop
  rw [sampledLQWeight_def]
  exact (elementwise_integral_map
    (continuous_sampledLQWeightIntegrand Ac Bc Cc Dc Qc) 0 h qL hqL).trans <|
    intervalIntegral.integral_congr fun τ _ ↦ by
      change z ⬝ᵥ (((zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc *
        zohOutputPropMat Ac Bc Cc Dc τ) *ᵥ z) = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Integral bilinear identity for `PaperLib.Dynamics.sampledLQRefMat`: for every
$r \in \mathbb{R}^{n_y}$, $z \in \mathbb{R}^{n_x \oplus n_u}$, and $h \in \mathbb{R}$,
$(M_d(h) r)^\top z = -\int_0^h (\Psi(\tau) z)^\top (Q_c r)\,d\tau$. -/
theorem dotProduct_sampledLQRefMat_mulVec (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) (h : ℝ)
    (r : ny → ℝ) (z : nx ⊕ nu → ℝ) :
    (sampledLQRefMat Ac Bc Cc Dc Qc h *ᵥ r) ⬝ᵥ z =
      -(∫ τ in (0 : ℝ)..h, (zohOutputPropMat Ac Bc Cc Dc τ *ᵥ z) ⬝ᵥ (Qc *ᵥ r)) := by
  let bL : Matrix (nx ⊕ nu) ny ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (M *ᵥ r) ⬝ᵥ z
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, add_dotProduct]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, smul_dotProduct] }
  have hbL : Continuous fun M : (nx ⊕ nu) → ny → ℝ ↦ bL (Matrix.of M) := by
    change Continuous fun M : (nx ⊕ nu) → ny → ℝ ↦
      ∑ i : nx ⊕ nu, (∑ j : ny, M i j * r j) * z i
    fun_prop
  change bL (sampledLQRefMat Ac Bc Cc Dc Qc h) = _
  rw [sampledLQRefMat_def, map_neg,
    elementwise_integral_map (continuous_sampledLQRefIntegrand Ac Bc Cc Dc Qc) 0 h bL hbL]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change (((zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc) *ᵥ r) ⬝ᵥ z = _
  rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- When $Q_c$ is positive semidefinite and $0 \le h$, the exact sampled-data weight matrix
`PaperLib.Dynamics.sampledLQWeight Ac Bc Cc Dc Qc h` is positive semidefinite. -/
theorem posSemidef_sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) {Qc : Matrix ny ny ℝ} {h : ℝ}
    (hQc : Qc.PosSemidef) (hh : 0 ≤ h) :
    (sampledLQWeight Ac Bc Cc Dc Qc h).PosSemidef := by
  have hQc_symm : Qc.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQc.1
  have hQc_nonneg : ∀ w : ny → ℝ, 0 ≤ w ⬝ᵥ (Qc *ᵥ w) := fun w ↦ by
    simpa [star_trivial] using hQc.dotProduct_mulVec_nonneg w
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_sampledLQWeight Ac Bc Cc Dc hQc_symm h)) fun z ↦ ?_
  rw [star_trivial, dotProduct_sampledLQWeight_mulVec]
  exact intervalIntegral.integral_nonneg hh fun τ _ ↦ hQc_nonneg _

/-- Factored output-weight corollary: for any matrix factor $W \in M_{n_w \times n_y}(\mathbb{R})$
and $0 \le h$, `PaperLib.Dynamics.sampledLQWeight Ac Bc Cc Dc (Wᵀ * W) h` is positive
semidefinite. -/
theorem posSemidef_sampledLQWeight_transpose_mul_self {nw : Type*} [Fintype nw]
    (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ) (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ)
    (W : Matrix nw ny ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (sampledLQWeight Ac Bc Cc Dc (Wᵀ * W) h).PosSemidef := by
  have hpsd : (Wᵀ * W).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self W
  exact posSemidef_sampledLQWeight Ac Bc Cc Dc hpsd hh

end SampledWeights

/-! ### 3. Single-step and multi-step exact sampled-data LQ cost equivalence -/

section ExactCostEquivalence

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny]

omit [Fintype ny] in
private lemma continuous_outputQuadVec (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (z : nx ⊕ nu → ℝ) :
    Continuous fun τ : ℝ ↦ zohOutputPropMat Ac Bc Cc Dc τ *ᵥ z :=
  (continuous_zohOutputPropMat Ac Bc Cc Dc).matrix_mulVec continuous_const

/-- **Single-step exact sampled-data LQ cost equivalence**: if $a \le b$, $Q_c$ is symmetric, and
$x : \mathbb{R} \to \mathbb{R}^{n_x}$ is continuous on $[a, b]$ and satisfies
$x'(t) = A_c x(t) + B_c u$ on $(a, b)$ under constant input $u$ and constant reference $r$, then
the continuous-time quadratic output-tracking integral on $[a, b]$ equals
`PaperLib.Dynamics.sampledLQStageCost` at step $b - a$. -/
theorem integral_half_quad_output_sub_eq_sampledLQStageCost
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx nu ℝ}
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) {Qc : Matrix ny ny ℝ}
    {x : ℝ → nx → ℝ} {u : nu → ℝ} (r : ny → ℝ) {a b : ℝ}
    (hab : a ≤ b) (hQc : Qc.IsSymm) (hx : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ u) t) :
    (∫ t in a..b,
        (1 / 2 : ℝ) * (((Cc *ᵥ x t + Dc *ᵥ u) - r) ⬝ᵥ (Qc *ᵥ ((Cc *ᵥ x t + Dc *ᵥ u) - r)))) =
      sampledLQStageCost (sampledLQWeight Ac Bc Cc Dc Qc (b - a))
        (sampledLQRefMat Ac Bc Cc Dc Qc (b - a) *ᵥ r)
        ((1 / 2 : ℝ) * (r ⬝ᵥ (Qc *ᵥ r)) * (b - a)) (x a) u := by
  have htraj := eq_zohStateMat_mulVec_add_zohInputMat_on_Icc_of_hasDerivAt hab hx hderiv
  set z : nx ⊕ nu → ℝ := Sum.elim (x a) u
  set w : ℝ → ny → ℝ := fun τ ↦ zohOutputPropMat Ac Bc Cc Dc τ *ᵥ z
  have hy_eq : ∀ t ∈ Set.uIcc a b, Cc *ᵥ x t + Dc *ᵥ u = w (t - a) := by
    rw [Set.uIcc_of_le hab]; intro t ht; rw [htraj t ht, ← zohOutputPropMat_mulVec_sumElim]
  have hcongr : (∫ t in a..b,
        (1 / 2 : ℝ) * (((Cc *ᵥ x t + Dc *ᵥ u) - r) ⬝ᵥ (Qc *ᵥ ((Cc *ᵥ x t + Dc *ᵥ u) - r)))) =
      ∫ t in a..b, (1 / 2 : ℝ) * ((w (t - a) - r) ⬝ᵥ (Qc *ᵥ (w (t - a) - r))) :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [hy_eq t ht]
  have hshift :
      (∫ t in a..b, (1 / 2 : ℝ) * ((w (t - a) - r) ⬝ᵥ (Qc *ᵥ (w (t - a) - r)))) =
        ∫ τ in (0 : ℝ)..(b - a), (1 / 2 : ℝ) * ((w τ - r) ⬝ᵥ (Qc *ᵥ (w τ - r))) := by
    simpa [sub_self] using intervalIntegral.integral_comp_sub_right
      (fun τ : ℝ ↦ (1 / 2 : ℝ) * ((w τ - r) ⬝ᵥ (Qc *ᵥ (w τ - r)))) a (a := a) (b := b)
  have hexpand : ∀ τ : ℝ,
      (1 / 2 : ℝ) * ((w τ - r) ⬝ᵥ (Qc *ᵥ (w τ - r))) =
        ((1 / 2 : ℝ) * (w τ ⬝ᵥ (Qc *ᵥ w τ)) - w τ ⬝ᵥ (Qc *ᵥ r)) +
          (1 / 2 : ℝ) * (r ⬝ᵥ (Qc *ᵥ r)) := fun τ ↦ by
    have hsym : r ⬝ᵥ (Qc *ᵥ w τ) = w τ ⬝ᵥ (Qc *ᵥ r) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQc.eq, dotProduct_comm]
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]; ring
  have hw_cont : Continuous w := continuous_outputQuadVec Ac Bc Cc Dc z
  have hq_cont : Continuous fun τ : ℝ ↦ (1 / 2 : ℝ) * (w τ ⬝ᵥ (Qc *ᵥ w τ)) :=
    continuous_const.mul (hw_cont.dotProduct (continuous_const.matrix_mulVec hw_cont))
  have hl_cont : Continuous fun τ : ℝ ↦ w τ ⬝ᵥ (Qc *ᵥ r) := hw_cont.dotProduct continuous_const
  rw [hcongr, hshift, show (fun τ : ℝ ↦ (1 / 2 : ℝ) * ((w τ - r) ⬝ᵥ (Qc *ᵥ (w τ - r)))) =
      fun τ : ℝ ↦ ((1 / 2 : ℝ) * (w τ ⬝ᵥ (Qc *ᵥ w τ)) - w τ ⬝ᵥ (Qc *ᵥ r)) +
        (1 / 2 : ℝ) * (r ⬝ᵥ (Qc *ᵥ r)) from funext hexpand,
    intervalIntegral.integral_add
      ((hq_cont.intervalIntegrable 0 (b - a)).sub (hl_cont.intervalIntegrable 0 (b - a)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub (hq_cont.intervalIntegrable 0 (b - a))
      (hl_cont.intervalIntegrable 0 (b - a)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    ← dotProduct_sampledLQWeight_mulVec Ac Bc Cc Dc Qc (b - a) z, sub_eq_add_neg,
    ← dotProduct_sampledLQRefMat_mulVec Ac Bc Cc Dc Qc (b - a) r z, sampledLQStageCost_def]
  ring

/-- **Multi-step exact sampled-data LQ cost equivalence (grid-node form)**: on $[a, b]$ ($a \le b$,
with $0 < N$ whenever $a < b$), under ZOH staircase control `piecewiseConstFun a b N u` and
staircase reference `piecewiseConstFun a b N r`, the continuous-time tracking cost equals the sum
of discrete stage costs evaluated at the grid states `x (timeGridNode a b N k)`. -/
theorem integral_sampled_lq_eq_sum_sampledLQStageCost_timeGridNode
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx nu ℝ}
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) {Qc : Matrix ny ny ℝ}
    {x : ℝ → nx → ℝ} {u : ℕ → nu → ℝ} (r : ℕ → ny → ℝ) {a b : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : a < b → 0 < N) (hQc : Qc.IsSymm)
    (hx : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b \ (gridNodesFinset a b N : Set ℝ),
      HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ piecewiseConstFun a b N u t) t) :
    (∫ t in a..b,
        (1 / 2 : ℝ) *
          (((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun a b N u t) - piecewiseConstFun a b N r t) ⬝ᵥ
            (Qc *ᵥ ((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun a b N u t) -
              piecewiseConstFun a b N r t)))) =
      ∑ k ∈ Finset.range N,
        sampledLQStageCost
          (sampledLQWeight Ac Bc Cc Dc Qc (timeGridStep a b N))
          (sampledLQRefMat Ac Bc Cc Dc Qc (timeGridStep a b N) *ᵥ r k)
          ((1 / 2 : ℝ) * (r k ⬝ᵥ (Qc *ᵥ r k)) * timeGridStep a b N)
          (x (timeGridNode a b N k)) (u k) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [timeGridStep_apply]
  · have hNpos : 0 < N := hN hlt
    let quadMap : (ny → ℝ) → ℝ := fun e ↦ (1 / 2 : ℝ) * (e ⬝ᵥ (Qc *ᵥ e))
    have hquad_cont : Continuous quadMap :=
      continuous_const.mul (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
    let f : ℝ → ℝ := fun t ↦
      quadMap ((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun a b N u t) - piecewiseConstFun a b N r t)
    let g : ℕ → ℝ → ℝ := fun k t ↦ quadMap ((Cc *ᵥ x t + Dc *ᵥ u k) - r k)
    have hfg_eq : ∀ k < N,
        Set.EqOn f (g k) (Set.uIoo (timeGridNode a b N k) (timeGridNode a b N (k + 1))) :=
      fun k _ t ht ↦ by
        dsimp only [f, g]
        rw [piecewiseConstFun_apply_of_mem_uIoo hlt.ne hNpos u ht,
          piecewiseConstFun_apply_of_mem_uIoo hlt.ne hNpos r ht]
    have hf_int : ∀ k < N,
        IntervalIntegrable f volume (timeGridNode a b N k) (timeGridNode a b N (k + 1)) := by
      intro k hk
      have htk := timeGridNode_mem_Icc hlt.le hk.le
      have htk1 := timeGridNode_mem_Icc hlt.le hk
      have hx_sub := hx.mono (Set.Icc_subset_Icc htk.1 htk1.2)
      have herr_cont : ContinuousOn (fun t ↦ (Cc *ᵥ x t + Dc *ᵥ u k) - r k)
          (Set.Icc (timeGridNode a b N k) (timeGridNode a b N (k + 1))) :=
        ((Cc.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hx_sub).add
          continuousOn_const).sub continuousOn_const
      exact ((hquad_cont.comp_continuousOn herr_cont).intervalIntegrable_of_Icc
        (monotone_timeGridNode hlt.le N (Nat.le_succ k))).congr_uIoo (hfg_eq k hk).symm
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := f) (μ := volume) (a := timeGridNode a b N) (n := N) hf_int
    rw [timeGridNode_zero, timeGridNode_eq_right a b hNpos.ne'] at hsum
    change (∫ t in a..b, f t) = _
    rw [← hsum]
    refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
    have hk : k < N := Finset.mem_range.mp hk_mem
    have htk := timeGridNode_mem_Icc hlt.le hk.le
    have htk1 := timeGridNode_mem_Icc hlt.le hk
    have hcell := monotone_timeGridNode hlt.le N (Nat.le_succ k)
    have hx_cell := hx.mono (Set.Icc_subset_Icc htk.1 htk1.2)
    have hd_cell :
        ∀ t ∈ Set.Ioo (timeGridNode a b N k) (timeGridNode a b N (k + 1)),
          HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ u k) t := by
      intro t ht
      have htab : t ∈ Set.Ioo a b := ⟨lt_of_le_of_lt htk.1 ht.1, lt_of_lt_of_le ht.2 htk1.2⟩
      have ht_not_node : t ∉ (gridNodesFinset a b N : Set ℝ) := fun hmem ↦ by
        rcases mem_gridNodesFinset_iff.mp (Finset.mem_coe.mp hmem) with ⟨j, _, hj⟩
        have hstrict := strictMono_timeGridNode hlt hNpos
        rcases le_or_gt j k with hjk | hjk
        · exact (hstrict.monotone hjk).not_gt (hj ▸ ht.1)
        · exact (hstrict.monotone hjk).not_gt (hj ▸ ht.2)
      simpa only [piecewiseConstFun_apply_of_mem_Ico hlt hNpos u (Set.Ioo_subset_Ico_self ht)]
        using hderiv t ⟨htab, ht_not_node⟩
    rw [intervalIntegral.integral_congr_uIoo (hfg_eq k hk),
      integral_half_quad_output_sub_eq_sampledLQStageCost Cc Dc (r k) hcell hQc hx_cell hd_cell,
      timeGridNode_succ_sub]

/-- **Multi-step exact sampled-data LQ cost equivalence (`Matrix.controlTrajectory` form)**:
on $[a, b]$ ($a \le b$, with $0 < N$ whenever $a < b$), under ZOH staircase control
`piecewiseConstFun a b N u` and staircase reference `piecewiseConstFun a b N r`, the
continuous-time tracking integral equals the discrete-time LQ stage-cost sum along
`Matrix.controlTrajectory (zohStateMat Ac h) (zohInputMat Ac Bc h) (x a) u`. -/
theorem integral_sampled_lq_eq_sum_sampledLQStageCost
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx nu ℝ}
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) {Qc : Matrix ny ny ℝ}
    {x : ℝ → nx → ℝ} {u : ℕ → nu → ℝ} (r : ℕ → ny → ℝ) {a b : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : a < b → 0 < N) (hQc : Qc.IsSymm)
    (hx : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b \ (gridNodesFinset a b N : Set ℝ),
      HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ piecewiseConstFun a b N u t) t) :
    (∫ t in a..b,
        (1 / 2 : ℝ) *
          (((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun a b N u t) - piecewiseConstFun a b N r t) ⬝ᵥ
            (Qc *ᵥ ((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun a b N u t) -
              piecewiseConstFun a b N r t)))) =
      ∑ k ∈ Finset.range N,
        sampledLQStageCost
          (sampledLQWeight Ac Bc Cc Dc Qc (timeGridStep a b N))
          (sampledLQRefMat Ac Bc Cc Dc Qc (timeGridStep a b N) *ᵥ r k)
          ((1 / 2 : ℝ) * (r k ⬝ᵥ (Qc *ᵥ r k)) * timeGridStep a b N)
          (Matrix.controlTrajectory (zohStateMat Ac (timeGridStep a b N))
            (zohInputMat Ac Bc (timeGridStep a b N)) (x a) u k) (u k) := by
  rw [integral_sampled_lq_eq_sum_sampledLQStageCost_timeGridNode Cc Dc r hab hN hQc hx hderiv]
  have htraj := eq_zoh_trajectory_of_piecewiseConstFun hab hx hderiv
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [htraj k (Finset.mem_range.mp hk).le]

/-- **Multi-step exact sampled-data LQ cost equivalence on $[t_0, t_0 + N T_s]$**: valid
unconditionally for all $N \in \mathbb{N}$ (including $N = 0$) and all $T_s \ge 0$. -/
theorem integral_sampled_lq_horizon_eq_sum_sampledLQStageCost
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx nu ℝ}
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) {Qc : Matrix ny ny ℝ}
    {x : ℝ → nx → ℝ} {u : ℕ → nu → ℝ} (r : ℕ → ny → ℝ) {t₀ Ts : ℝ} (N : ℕ)
    (hTs : 0 ≤ Ts) (hQc : Qc.IsSymm)
    (hx : ContinuousOn x (Set.Icc t₀ (t₀ + (N : ℝ) * Ts)))
    (hderiv : ∀ t ∈ Set.Ioo t₀ (t₀ + (N : ℝ) * Ts) \
        (gridNodesFinset t₀ (t₀ + (N : ℝ) * Ts) N : Set ℝ),
      HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) t) :
    (∫ t in t₀..(t₀ + (N : ℝ) * Ts),
        (1 / 2 : ℝ) *
          (((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
              piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N r t) ⬝ᵥ
            (Qc *ᵥ ((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
              piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N r t)))) =
      ∑ k ∈ Finset.range N,
        sampledLQStageCost
          (sampledLQWeight Ac Bc Cc Dc Qc Ts)
          (sampledLQRefMat Ac Bc Cc Dc Qc Ts *ᵥ r k)
          ((1 / 2 : ℝ) * (r k ⬝ᵥ (Qc *ᵥ r k)) * Ts)
          (Matrix.controlTrajectory (zohStateMat Ac Ts) (zohInputMat Ac Bc Ts) (x t₀) u k)
          (u k) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hab : t₀ ≤ t₀ + (N : ℝ) * Ts :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) hTs)
    have hstep : timeGridStep t₀ (t₀ + (N : ℝ) * Ts) N = Ts := by
      rw [timeGridStep_apply, add_sub_cancel_left,
        mul_div_cancel_left₀ Ts (Nat.cast_ne_zero.mpr hN)]
    have hmain := integral_sampled_lq_eq_sum_sampledLQStageCost Cc Dc r hab
      (fun _ ↦ Nat.pos_of_ne_zero hN) hQc hx hderiv
    rwa [hstep] at hmain

/-- **Variation-of-constants sampled-data LQ cost equivalence on $[t_0, t_0 + N T_s]$**: for any
initial state $x_0$, discrete control $u$, discrete reference $r$, $N \in \mathbb{N}$, and
$T_s \ge 0$, the variation-of-constants state trajectory under `piecewiseConstFun` achieves the
exact discrete LQ cost sum without requiring separate continuity or differentiability proofs. -/
theorem integral_sampled_lq_linearVariationOfConstants_eq_sum
    (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) {Qc : Matrix ny ny ℝ} (hQc : Qc.IsSymm)
    (t₀ : ℝ) {Ts : ℝ} (hTs : 0 ≤ Ts) (N : ℕ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) (r : ℕ → ny → ℝ) :
    let tf : ℝ := t₀ + (N : ℝ) * Ts
    let x : ℝ → nx → ℝ :=
      Matrix.linearVariationOfConstants Ac (fun t ↦ Bc *ᵥ piecewiseConstFun t₀ tf N u t) t₀ x₀
    (∫ t in t₀..tf,
        (1 / 2 : ℝ) *
          (((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun t₀ tf N u t) -
              piecewiseConstFun t₀ tf N r t) ⬝ᵥ
            (Qc *ᵥ ((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun t₀ tf N u t) -
              piecewiseConstFun t₀ tf N r t)))) =
      ∑ k ∈ Finset.range N,
        sampledLQStageCost
          (sampledLQWeight Ac Bc Cc Dc Qc Ts)
          (sampledLQRefMat Ac Bc Cc Dc Qc Ts *ᵥ r k)
          ((1 / 2 : ℝ) * (r k ⬝ᵥ (Qc *ᵥ r k)) * Ts)
          (Matrix.controlTrajectory (zohStateMat Ac Ts) (zohInputMat Ac Bc Ts) x₀ u k)
          (u k) := by
  intro tf x
  have hab : t₀ ≤ tf := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) hTs)
  obtain ⟨hx_cont, hx_deriv, _⟩ :=
    hasDerivAt_linearVariationOfConstants_piecewiseConstFun Ac Bc hab N x₀ u
  have hmain :=
    integral_sampled_lq_horizon_eq_sum_sampledLQStageCost Cc Dc r N hTs hQc hx_cont hx_deriv
  simpa only [x, tf, Matrix.linearVariationOfConstants_self] using hmain

end ExactCostEquivalence

/-! ### 4. Small-step $h \to 0$ asymptotics and scalar integrator cross-coupling witness -/

section SmallStepAsymptoticsAndWitness

section Asymptotics

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny]

/-- **Small-step $h \to 0$ asymptotics of `PaperLib.Dynamics.sampledLQWeight`**: the divided weight
matrix $h^{-1} Q_d(h)$ converges as $h \to 0$ ($h \ne 0$) to
$[C_c \;\; D_c]^\top Q_c [C_c \;\; D_c]$. -/
theorem tendsto_inv_smul_sampledLQWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) :
    Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • sampledLQWeight Ac Bc Cc Dc Qc h)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((Matrix.fromCols Cc Dc)ᵀ * Qc * Matrix.fromCols Cc Dc)) := by
  rw [tendsto_matrix_nhds_iff]; intro i j
  simpa only [zero_add, sampledLQWeight_zero, Matrix.zero_apply, sub_zero, zohOutputPropMat_zero,
    Matrix.smul_apply, smul_eq_mul] using
    ((hasDerivAt_matrix_iff.mp (hasDerivAt_sampledLQWeight Ac Bc Cc Dc Qc 0)) i j)
      |>.tendsto_slope_zero

/-- **Small-step $h \to 0$ asymptotics of `PaperLib.Dynamics.sampledLQRefMat`**: the divided
reference matrix $h^{-1} M_d(h)$ converges as $h \to 0$ ($h \ne 0$) to
$-[C_c \;\; D_c]^\top Q_c$. -/
theorem tendsto_inv_smul_sampledLQRefMat (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix ny nx ℝ) (Dc : Matrix ny nu ℝ) (Qc : Matrix ny ny ℝ) :
    Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • sampledLQRefMat Ac Bc Cc Dc Qc h)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (-((Matrix.fromCols Cc Dc)ᵀ * Qc))) := by
  rw [tendsto_matrix_nhds_iff]; intro i j
  simpa only [zero_add, sampledLQRefMat_zero, Matrix.zero_apply, sub_zero, zohOutputPropMat_zero,
    Matrix.smul_apply, smul_eq_mul] using
    ((hasDerivAt_matrix_iff.mp (hasDerivAt_sampledLQRefMat Ac Bc Cc Dc Qc 0)) i j)
      |>.tendsto_slope_zero

end Asymptotics

section Witness

private lemma zohInputMat_zero_generator {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    (Bc : Matrix nx nu ℝ) (h : ℝ) :
    zohInputMat (0 : Matrix nx nx ℝ) Bc h = h • Bc := by
  ext i j
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun r : ℝ ↦ zohInputMat (0 : Matrix nx nx ℝ) Bc r i j) (Bc i j) s := fun s _ ↦ by
    have h2 := (hasDerivAt_matrix_iff.mp (hasDerivAt_zohInputMat (0 : Matrix nx nx ℝ) Bc s)) i j
    rwa [zohStateMat_zero_mat, Matrix.one_mul] at h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  rw [zohInputMat_zero, Matrix.zero_apply, sub_zero, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hftc
  rw [Matrix.smul_apply, smul_eq_mul, hftc]

/-- Closed-form evaluation of all four blocks of `PaperLib.Dynamics.sampledLQWeight` for the scalar
continuous-time integrator ($\dot x = u$, $y = x$, $Q_c = 1$) at step size $h \in \mathbb{R}$:
$Q_{xx}(h) = h I_1$, $S_{xu}(h) = \frac{h^2}{2} I_1$, $S_{ux}(h) = \frac{h^2}{2} I_1$, and
$R_{uu}(h) = \frac{h^3}{3} I_1$. -/
theorem sampledLQWeight_fin_one_integrator (h : ℝ) :
    let Ac : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Bc : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cc : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Dc : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Qc : Matrix (Fin 1) (Fin 1) ℝ := 1
    (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₁₁ = h • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₁₂ =
        (h ^ 2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₂₁ =
        (h ^ 2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₂₂ =
        (h ^ 3 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro Ac Bc Cc Dc Qc
  have hint_id : (∫ τ in (0 : ℝ)..h, τ) = h ^ 2 / 2 := by
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) τ τ :=
      fun τ _ ↦ by simpa using (hasDerivAt_pow 2 τ).div_const 2
    simpa only [zero_pow two_ne_zero, zero_div, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 h)
  have hint_sq : (∫ τ in (0 : ℝ)..h, τ * τ) = h ^ 3 / 3 := by
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3) (τ * τ) τ :=
      fun τ _ ↦ ((hasDerivAt_pow 3 τ).div_const 3).congr_deriv (by ring)
    simpa only [zero_pow (by decide : 3 ≠ 0), zero_div, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.mul continuous_id).intervalIntegrable 0 h)
  have h11 : (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₁₁ =
      h • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    change sampledLQWeight Ac Bc Cc Dc Qc h (Sum.inl 0) (Sum.inl 0) = _
    rw [sampledLQWeight_apply]; simp [Ac, Cc, Qc, Matrix.mul_apply, zohStateMat_zero_mat]
  have h12 : (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₁₂ =
      (h ^ 2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    change sampledLQWeight Ac Bc Cc Dc Qc h (Sum.inl 0) (Sum.inr 0) = _
    rw [sampledLQWeight_apply, show (∫ τ in (0 : ℝ)..h,
        ((zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc * zohOutputPropMat Ac Bc Cc Dc τ)
          (Sum.inl 0) (Sum.inr 0)) = ∫ τ in (0 : ℝ)..h, τ from
      intervalIntegral.integral_congr fun τ _ ↦ by
        simp [Ac, Bc, Cc, Dc, Qc, Matrix.mul_apply, zohStateMat_zero_mat,
          zohInputMat_zero_generator], hint_id]
    simp
  have h21 : (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₂₁ =
      (h ^ 2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [toBlocks₂₁_sampledLQWeight Ac Bc Cc Dc Matrix.isSymm_one h, h12, Matrix.transpose_smul,
      Matrix.transpose_one]
  have h22 : (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₂₂ =
      (h ^ 3 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    change sampledLQWeight Ac Bc Cc Dc Qc h (Sum.inr 0) (Sum.inr 0) = _
    rw [sampledLQWeight_apply, show (∫ τ in (0 : ℝ)..h,
        ((zohOutputPropMat Ac Bc Cc Dc τ)ᵀ * Qc * zohOutputPropMat Ac Bc Cc Dc τ)
          (Sum.inr 0) (Sum.inr 0)) = ∫ τ in (0 : ℝ)..h, τ * τ from
      intervalIntegral.integral_congr fun τ _ ↦ by
        simp [Ac, Bc, Cc, Dc, Qc, Matrix.mul_apply, zohInputMat_zero_generator], hint_sq]
    simp
  exact ⟨h11, h12, h21, h22⟩

/-- **Concrete scalar integrator cross-coupling witness**: for the scalar integrator on `Fin 1`
($A_c = 0$, $B_c = 1$, $C_c = 1$, $D_c = 0$, $Q_c = 1$) at any strictly positive sampling period
$0 < h$, even though $D_c = 0$ makes the naive forward-Euler cross-coupling $h C_c^\top Q_c D_c$
identically zero, the exact sampled-data state-input weight block equals
$(h^2 / 2) \cdot I_1 \ne 0$. -/
private theorem witness_sampledLQWeight_cross_term_ne_zero {h : ℝ} (hh : 0 < h) :
    let Ac : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Bc : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cc : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Dc : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Qc : Matrix (Fin 1) (Fin 1) ℝ := 1
    (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₁₂ =
        (h ^ 2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (sampledLQWeight Ac Bc Cc Dc Qc h).toBlocks₁₂ ≠ 0 := by
  intro Ac Bc Cc Dc Qc
  have h12 := (sampledLQWeight_fin_one_integrator h).2.1
  refine ⟨h12, fun hzero ↦ ?_⟩
  have hentry : ((h ^ 2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = 0 :=
    congr_fun (congr_fun (h12 ▸ hzero) 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
  linarith [show 0 < h ^ 2 / 2 by positivity]

end Witness

end SmallStepAsymptoticsAndWitness

end PaperLib.Dynamics
