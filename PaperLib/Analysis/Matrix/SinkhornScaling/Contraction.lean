module

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Analysis.Matrix.SinkhornScaling.Operator
public import PaperLib.Analysis.Matrix.SinkhornScaling.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Global Bregman Contraction of Sinkhorn Scaling and Mixed Operator Norms

This module establishes the first-order Fréchet and Taylor expansion of the Sinkhorn scaling
operator at the origin, the global symmetrized-KL (Bregman) contraction inequality onto the
doubly centered subspace, the mixed `ℓ_{1,∞}` matrix norm with Schur's spectral bound, and
closed-form `2 × 2` contraction and sharpness witnesses:

1. **First-order Taylor expansion of `Matrix.sinkhorn` at `0`**: identification of
   `Matrix.sinkhornFDerivZeroCLM` with `(Fintype.card ι : ℝ)⁻¹ • doublyCenteredProjCLM ι`,
   the directional derivative `(t • Y).sinkhorn` at `t = 0`, and the little-o expansion
   `(t • Y).sinkhorn = completeConsensus ι + (t / n) • doublyCenteredProj Y + o(t)`.
2. **Global symmetrized-KL / Bregman contraction inequality**: definition and bounds for
   `Matrix.bregmanContractionFactor n = (n - 1) / (n * Real.log n)` (in `(0, 1)` for `n ≥ 2`),
   the scalar logarithmic secant inequality via strict concavity of `Real.log` on `(0, ∞)`, and
   the global Frobenius and Euclidean spectral contraction bounds
   `‖A.sinkhorn - completeConsensus ι‖ ≤ matrixFrobNorm (A.sinkhorn - completeConsensus ι) ≤
   bregmanContractionFactor (Fintype.card ι) * matrixFrobNorm (doublyCenteredProj A)`
   (as well as the uniform factor-`1` bound valid for all finite index types `ι`).
3. **Mixed `ℓ_{1,∞}` matrix norm and Schur spectral bound**: `Matrix.l1InfNorm`, algebraic and
   transpose/conjugate-transpose invariances, submultiplicativity of `Matrix.maxColL1Norm`, the
   `C*`-algebraic bound `‖A‖ ^ 2 ≤ maxColL1Norm (Aᴴ * A)`, Schur's inequality
   `‖A‖ ≤ l1InfNorm A`, and unit-norm identities for doubly stochastic matrices.
4. **Closed-form `2 × 2` Sinkhorn formula and witnesses**: `Matrix.symmZeroTraceFinTwo`, its
   doubly centered projection and closed-form hyperbolic Sinkhorn scaling, and explicit `Fin 2`
   witnesses for strict Bregman contraction and for equality/strict inequality in Schur's bound.

## Main declarations

- `Matrix.sinkhornFDerivZeroCLM_eq`, `Matrix.hasFDerivAt_sinkhorn_zero_proj`,
  `Matrix.hasDerivAt_smul_sinkhorn_zero`, `Matrix.isLittleO_smul_sinkhorn_zero`.
- `Matrix.bregmanContractionFactor`, `Matrix.bregmanContractionFactor_def`,
  `Matrix.bregmanContractionFactor_nonneg`, `Matrix.bregmanContractionFactor_pos`,
  `Matrix.bregmanContractionFactor_le_one`, `Matrix.bregmanContractionFactor_lt_one`,
  `Matrix.matrixFrobNorm_sinkhorn_sub_completeConsensus_le`,
  `Matrix.l2_opNorm_sinkhorn_sub_completeConsensus_le`,
  `Matrix.matrixFrobNorm_sinkhorn_sub_completeConsensus_le_self`,
  `Matrix.l2_opNorm_sinkhorn_sub_completeConsensus_le_self`.
- `Matrix.l1InfNorm`, `Matrix.l1InfNorm_def`, `Matrix.l1InfNorm_nonneg`, `Matrix.l1InfNorm_zero`,
  `Matrix.l1InfNorm_neg`, `Matrix.l1InfNorm_smul`, `Matrix.l1InfNorm_conjTranspose`,
  `Matrix.l1InfNorm_transpose`, `Matrix.l2_opNorm_sq_le_maxColL1Norm_conjTranspose_mul`,
  `Matrix.l2_opNorm_le_l1InfNorm`, `Matrix.maxRowL1Norm_eq_one_of_mem_doublyStochastic`,
  `Matrix.maxColL1Norm_eq_one_of_mem_doublyStochastic`,
  `Matrix.l1InfNorm_eq_one_of_mem_doublyStochastic`,
  `Matrix.l2_opNorm_eq_one_of_mem_doublyStochastic`, `Matrix.l1InfNorm_sinkhorn`,
  `Matrix.l2_opNorm_sinkhorn`.
- `Matrix.symmZeroTraceFinTwo`, `Matrix.symmZeroTraceFinTwo_def`,
  `Matrix.symmZeroTraceFinTwo_apply`, `Matrix.doublyCenteredProj_symmZeroTraceFinTwo`,
  `Matrix.sinkhorn_symmZeroTraceFinTwo`, `Matrix.sinkhorn_bregmanContraction_witness_finTwo`,
  `Matrix.l1InfNorm_schurSharpWitness`, `Matrix.l1InfNormStrictWitness`,
  `Matrix.l1InfNormStrictWitness_def`, `Matrix.l1InfNormStrictWitness_apply`,
  `Matrix.l1InfNormStrictWitness_spec`.
-/

@[expose] public section

namespace Matrix

open Filter Real Topology
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. First-Order Taylor Expansion of `Matrix.sinkhorn` at `0` -/

section TaylorExpansion

private lemma l2OpTopologicalSpace_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Matrix.instL2OpMetricSpace (𝕜 := ℝ) (m := ι) (n := ι)).toUniformSpace.toTopologicalSpace =
      Pi.topologicalSpace := by
  let Φ := toEuclideanCLM (n := ι) (𝕜 := ℝ)
  have hΦ : Isometry Φ := Isometry.of_dist_eq fun A B ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, l2_opNorm_toEuclideanCLM]
  let e : (ι → ι → ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    { toFun := Φ
      invFun := Φ.symm
      left_inv := Φ.left_inv
      right_inv := Φ.right_inv
      map_add' := Φ.map_add
      map_smul' := fun c A ↦ map_smul Φ c A }
  exact hΦ.isUniformInducing.isInducing.eq_induced.trans
    e.toContinuousLinearEquiv.toHomeomorph.isInducing.eq_induced.symm

/-- Identification of the Fréchet derivative `sinkhornFDerivZeroCLM ι` with `(card ι)⁻¹` times the
doubly centered tangent projection `doublyCenteredProjCLM ι`. -/
theorem sinkhornFDerivZeroCLM_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    sinkhornFDerivZeroCLM ι = (Fintype.card ι : ℝ)⁻¹ • doublyCenteredProjCLM ι := by
  ext V i j
  simp only [sinkhornFDerivZeroCLM_apply, smul_apply, doublyCenteredProjCLM_apply,
    doublyCenteredProj_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.of_apply, smul_eq_mul]
  ring

/-- Fréchet derivative of `Matrix.sinkhorn` at `0` expressed via `doublyCenteredProjCLM`. -/
theorem hasFDerivAt_sinkhorn_zero_proj {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasFDerivAt (Matrix.sinkhorn : Matrix ι ι ℝ → Matrix ι ι ℝ)
      ((Fintype.card ι : ℝ)⁻¹ • doublyCenteredProjCLM ι) 0 := by
  rw [← sinkhornFDerivZeroCLM_eq]
  exact hasFDerivAt_sinkhorn_zero

/-- Directional derivative of `t ↦ (t • Y).sinkhorn` at `t = 0`:
`d/dt|_{t=0} (t • Y).sinkhorn = (Fintype.card ι : ℝ)⁻¹ • doublyCenteredProj Y`. -/
theorem hasDerivAt_smul_sinkhorn_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t • Y).sinkhorn)
      ((Fintype.card ι : ℝ)⁻¹ • doublyCenteredProj Y) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  have h0 : HasFDerivAt (Matrix.sinkhorn : Matrix ι ι ℝ → Matrix ι ι ℝ)
      ((Fintype.card ι : ℝ)⁻¹ • doublyCenteredProjCLM ι) ((0 : ℝ) • Y) := by
    simpa only [zero_smul] using (hasFDerivAt_sinkhorn_zero_proj (ι := ι))
  have hcomp := h0.comp_hasDerivAt 0 hline
  have htop := l2OpTopologicalSpace_eq ι
  convert hcomp
  · rfl
  · simp

/-- First-order Taylor expansion of `t ↦ (t • Y).sinkhorn` at `t = 0`:
`(t • Y).sinkhorn = completeConsensus ι + (t / card ι) • doublyCenteredProj Y + o(t)`. -/
theorem isLittleO_smul_sinkhorn_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι ℝ) :
    (fun t : ℝ ↦
      (t • Y).sinkhorn -
        (completeConsensus ι + (t / (Fintype.card ι : ℝ)) • doublyCenteredProj Y)) =o[𝓝 0]
      id := by
  refine (hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_smul_sinkhorn_zero Y)).congr_left
    fun t ↦ ?_
  rw [zero_add, zero_smul, sinkhorn_zero, smul_smul, div_eq_mul_inv, sub_sub]

end TaylorExpansion

/-! ### 2. Global Symmetrized-KL / Bregman Contraction Inequality -/

section BregmanContraction

/-- The Bregman contraction factor `(n - 1) / (n * log n)` for Sinkhorn scaling on `n × n`
matrices (taking value `0` for `n ≤ 1` by division totalization). -/
noncomputable def bregmanContractionFactor (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) / ((n : ℝ) * Real.log n)

/-- Definitional expansion of `Matrix.bregmanContractionFactor`. -/
theorem bregmanContractionFactor_def (n : ℕ) :
    bregmanContractionFactor n = ((n : ℝ) - 1) / ((n : ℝ) * Real.log n) :=
  rfl

/-- `Matrix.bregmanContractionFactor` is nonnegative for all `n : ℕ`. -/
theorem bregmanContractionFactor_nonneg (n : ℕ) : 0 ≤ bregmanContractionFactor n := by
  rcases n with _ | _ | n
  · simp [bregmanContractionFactor_def]
  · simp [bregmanContractionFactor_def]
  · rw [bregmanContractionFactor_def]
    have h1 : (1 : ℝ) ≤ (n + 2 : ℕ) := Nat.one_le_cast.mpr (by omega)
    exact div_nonneg (sub_nonneg.mpr h1) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1))

/-- `Matrix.bregmanContractionFactor n` is strictly positive for all `n ≥ 2`. -/
theorem bregmanContractionFactor_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < bregmanContractionFactor n := by
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
  rw [bregmanContractionFactor_def]
  exact div_pos (sub_pos.mpr hn1) (mul_pos (by positivity) (Real.log_pos hn1))

/-- `Matrix.bregmanContractionFactor n` is strictly less than `1` for all `n ≥ 2`. -/
theorem bregmanContractionFactor_lt_one {n : ℕ} (hn : 2 ≤ n) :
    bregmanContractionFactor n < 1 := by
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
  have hden : 0 < (n : ℝ) * Real.log n := mul_pos (by positivity) (Real.log_pos hn1)
  rw [bregmanContractionFactor_def, div_lt_one hden]
  exact Real.self_sub_one_lt_mul_log (Nat.cast_nonneg n) hn1.ne'

/-- `Matrix.bregmanContractionFactor n` is at most `1` for all `n : ℕ`. -/
theorem bregmanContractionFactor_le_one (n : ℕ) : bregmanContractionFactor n ≤ 1 := by
  rcases le_or_gt 2 n with hn | hn
  · exact (bregmanContractionFactor_lt_one hn).le
  · have hle : n ≤ 1 := Nat.lt_succ_iff.mp hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl <;>
      simp [bregmanContractionFactor_def]

/-- Pointwise symmetrized-KL quadratic lower bound: for `n ≥ 2` and `s ∈ (0, 1]` with `p = n⁻¹`,
`((n * Real.log n) / (n - 1)) * (s - p) ^ 2 ≤ (s - p) * Real.log (n * s)`. -/
private lemma mul_log_mul_ge_sq_sub {n s : ℝ} (hn : 2 ≤ n) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ((n * Real.log n) / (n - 1)) * (s - n⁻¹) ^ 2 ≤ (s - n⁻¹) * Real.log (n * s) := by
  set p : ℝ := n⁻¹
  set x : ℝ := n * s
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hlog_n : 0 < Real.log n := Real.log_pos (by linarith)
  have hx0 : 0 < x := mul_pos hn0 hs0
  have hxn : x ≤ n := by simpa [x] using mul_le_mul_of_nonneg_left hs1 hn0.le
  have hsp : s - p = (x - 1) / n := by
    simp only [p, x]
    field_simp [hn0.ne']
  rcases lt_trichotomy x 1 with hxlt | hx1 | hxgt
  · have hnx : 0 < n - x := by linarith
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr hx0) (Set.mem_Ioi.mpr hn0)
      (div_nonneg hn1.le hnx.le) (div_nonneg (sub_nonneg.mpr hxlt.le) hnx.le)
      (by field_simp [hnx.ne']; ring)
    have hcomb : ((n - 1) / (n - x)) • x + ((1 - x) / (n - x)) • n = 1 := by
      simp only [smul_eq_mul]
      field_simp [hnx.ne']
      ring
    rw [hcomb, Real.log_one, smul_eq_mul, smul_eq_mul] at hconc
    have hlog_bound : ((1 - x) / (n - 1)) * Real.log n ≤ -Real.log x := by
      have hmul : (n - 1) * Real.log x + (1 - x) * Real.log n ≤ 0 := by
        have h1 : (n - x) * (((n - 1) / (n - x)) * Real.log x +
            ((1 - x) / (n - x)) * Real.log n) ≤ (n - x) * 0 :=
          mul_le_mul_of_nonneg_left hconc hnx.le
        have h2 : (n - x) * (((n - 1) / (n - x)) * Real.log x +
            ((1 - x) / (n - x)) * Real.log n) =
            (n - 1) * Real.log x + (1 - x) * Real.log n := by
          field_simp [hnx.ne']
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hn1]
      linarith
    have hps_pos : 0 < p - s := by
      rw [← neg_sub s p, hsp]
      exact neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) hn0)
    have hmul_ps : (p - s) * (((1 - x) / (n - 1)) * Real.log n) ≤ (p - s) * (-Real.log x) :=
      mul_le_mul_of_nonneg_left hlog_bound hps_pos.le
    have hlhs : (p - s) * (((1 - x) / (n - 1)) * Real.log n) =
        ((n * Real.log n) / (n - 1)) * (s - p) ^ 2 := by
      rw [← neg_sub s p, hsp]
      field_simp [hn0.ne', hn1.ne']
      ring
    have hrhs : (p - s) * (-Real.log x) = (s - p) * Real.log (n * s) := by
      simp only [x]
      ring
    linarith
  · have hsp0 : s - p = 0 := by rw [hsp, hx1, sub_self, zero_div]
    rw [hsp0]
    norm_num
  · have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hn0)
      (div_nonneg (sub_nonneg.mpr hxn) hn1.le) (div_nonneg (sub_nonneg.mpr hxgt.le) hn1.le)
      (by field_simp [hn1.ne']; ring)
    have hcomb : ((n - x) / (n - 1)) • (1 : ℝ) + ((x - 1) / (n - 1)) • n = x := by
      simp only [smul_eq_mul]
      field_simp [hn1.ne']
      ring
    rw [hcomb, Real.log_one, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hconc
    have hsp_pos : 0 < s - p := by rw [hsp]; exact div_pos (by linarith) hn0
    have hmul_sp : (s - p) * (((x - 1) / (n - 1)) * Real.log n) ≤ (s - p) * Real.log x :=
      mul_le_mul_of_nonneg_left hconc hsp_pos.le
    have hlhs : (s - p) * (((x - 1) / (n - 1)) * Real.log n) =
        ((n * Real.log n) / (n - 1)) * (s - p) ^ 2 := by
      rw [hsp]
      field_simp [hn0.ne', hn1.ne']
    linarith

/-- **Global symmetrized-KL / Bregman contraction inequality (Frobenius norm)**:
for `2 ≤ Fintype.card ι` and any `A : Matrix ι ι ℝ`,
`matrixFrobNorm (A.sinkhorn - completeConsensus ι) ≤
  bregmanContractionFactor (Fintype.card ι) * matrixFrobNorm (doublyCenteredProj A)`. -/
theorem matrixFrobNorm_sinkhorn_sub_completeConsensus_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (A : Matrix ι ι ℝ) :
    matrixFrobNorm (A.sinkhorn - completeConsensus ι) ≤
      bregmanContractionFactor (Fintype.card ι) * matrixFrobNorm (doublyCenteredProj A) := by
  let n : ℝ := Fintype.card ι
  have hn2 : 2 ≤ n := Nat.ofNat_le_cast.mpr hcard
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  let S : Matrix ι ι ℝ := A.sinkhorn
  let U : Matrix ι ι ℝ := completeConsensus ι
  let H : Matrix ι ι ℝ := S - U
  have hH_marg : HasMarginals H 0 0 := by
    rw [hasMarginals_def]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [H, S, U, Matrix.sub_apply, completeConsensus_apply, Finset.sum_sub_distrib,
        sum_row_sinkhorn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply]
      change 1 - n * n⁻¹ = 0
      rw [mul_inv_cancel₀ hn0.ne', sub_self]
    · simp only [H, S, U, Matrix.sub_apply, completeConsensus_apply, Finset.sum_sub_distrib,
        sum_col_sinkhorn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply]
      change 1 - n * n⁻¹ = 0
      rw [mul_inv_cancel₀ hn0.ne', sub_self]
  obtain ⟨α, β, hS_exp⟩ := exists_add_eq_log_sinkhorn A
  let f : ι → ℝ := fun i ↦ α i + n⁻¹ * ∑ j', A i j' + Real.log n
  let g : ι → ℝ := fun j ↦
    β j + n⁻¹ * ∑ i', A i' j - (n⁻¹ * n⁻¹) * ∑ i', ∑ j', A i' j'
  have hlog_eq : ∀ i j, Real.log (n * S i j) = doublyCenteredProj A i j + (f i + g j) := by
    intro i j
    have hSij_pos : 0 < S i j := sinkhorn_pos A i j
    rw [Real.log_mul hn0.ne' hSij_pos.ne']
    have hlogS : Real.log (S i j) = A i j + α i + β j := by
      rw [show S i j = Real.exp (A i j + α i + β j) from hS_exp i j, Real.log_exp]
    rw [hlogS, doublyCenteredProj_apply]
    simp only [f, g, n]
    ring
  have hsum_eq : ∑ i, ∑ j, H i j * Real.log (n * S i j) =
      ∑ i, ∑ j, H i j * doublyCenteredProj A i j := by
    have hsplit : ∑ i, ∑ j, H i j * Real.log (n * S i j) =
        (∑ i, ∑ j, H i j * doublyCenteredProj A i j) + ∑ i, ∑ j, H i j * (f i + g j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hlog_eq i j]
      ring
    have horth : ∑ i, ∑ j, H i j * (f i + g j) = 0 := by
      simpa using hH_marg.sum_sum_mul_add f g
    linarith
  have hcs : ∑ i, ∑ j, H i j * doublyCenteredProj A i j ≤
      matrixFrobNorm H * matrixFrobNorm (doublyCenteredProj A) := by
    open scoped Matrix.Norms.Frobenius in
    rw [← frobenius_real_inner_eq_sum_mul, matrixFrobNorm_eq_frobenius_norm,
      matrixFrobNorm_eq_frobenius_norm]
    exact real_inner_le_norm H (doublyCenteredProj A)
  have hlow : ((n * Real.log n) / (n - 1)) * matrixFrobNorm H ^ 2 ≤
      ∑ i, ∑ j, H i j * Real.log (n * S i j) := by
    have hsq : matrixFrobNorm H ^ 2 = ∑ i, ∑ j, H i j ^ 2 := by
      rw [matrixFrobNorm_sq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hHij : H i j = S i j - n⁻¹ := by
      simp [H, U, completeConsensus_apply, n]
    rw [hHij]
    exact mul_log_mul_ge_sq_sub hn2 (sinkhorn_pos A i j) (sinkhorn_le_one A i j)
  have hquad : ((n * Real.log n) / (n - 1)) * matrixFrobNorm H ^ 2 ≤
      matrixFrobNorm (doublyCenteredProj A) * matrixFrobNorm H := by
    linarith
  change matrixFrobNorm H ≤
    bregmanContractionFactor (Fintype.card ι) * matrixFrobNorm (doublyCenteredProj A)
  by_cases hH0 : matrixFrobNorm H = 0
  · rw [hH0]
    exact mul_nonneg (bregmanContractionFactor_nonneg _) (matrixFrobNorm_nonneg _)
  · have hH_pos : 0 < matrixFrobNorm H :=
      lt_of_le_of_ne (matrixFrobNorm_nonneg H) (Ne.symm hH0)
    have hc_pos : 0 < bregmanContractionFactor (Fintype.card ι) :=
      bregmanContractionFactor_pos hcard
    have hinv : (bregmanContractionFactor (Fintype.card ι))⁻¹ = (n * Real.log n) / (n - 1) := by
      rw [bregmanContractionFactor_def, inv_div]
    have hquad' : (bregmanContractionFactor (Fintype.card ι))⁻¹ * matrixFrobNorm H ≤
        matrixFrobNorm (doublyCenteredProj A) := by
      refine le_of_mul_le_mul_right ?_ hH_pos
      simpa only [← hinv, sq, ← mul_assoc] using hquad
    calc matrixFrobNorm H
        = bregmanContractionFactor (Fintype.card ι) *
            ((bregmanContractionFactor (Fintype.card ι))⁻¹ * matrixFrobNorm H) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      _ ≤ bregmanContractionFactor (Fintype.card ι) * matrixFrobNorm (doublyCenteredProj A) :=
          mul_le_mul_of_nonneg_left hquad' hc_pos.le

/-- **Global symmetrized-KL / Bregman contraction inequality (Euclidean spectral norm)**:
for `2 ≤ Fintype.card ι` and any `A : Matrix ι ι ℝ`,
`‖A.sinkhorn - completeConsensus ι‖ ≤
  bregmanContractionFactor (Fintype.card ι) * matrixFrobNorm (doublyCenteredProj A)`. -/
theorem l2_opNorm_sinkhorn_sub_completeConsensus_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (A : Matrix ι ι ℝ) :
    ‖A.sinkhorn - completeConsensus ι‖ ≤
      bregmanContractionFactor (Fintype.card ι) * matrixFrobNorm (doublyCenteredProj A) :=
  (l2_opNorm_le_matrixFrobNorm _).trans (matrixFrobNorm_sinkhorn_sub_completeConsensus_le hcard A)

/-- **Uniform Bregman contraction bound (Frobenius norm)**: for every finite index type `ι`
(including `Fintype.card ι ≤ 1`) and every `A : Matrix ι ι ℝ`,
`matrixFrobNorm (A.sinkhorn - completeConsensus ι) ≤ matrixFrobNorm (doublyCenteredProj A)`. -/
theorem matrixFrobNorm_sinkhorn_sub_completeConsensus_le_self {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) :
    matrixFrobNorm (A.sinkhorn - completeConsensus ι) ≤ matrixFrobNorm (doublyCenteredProj A) := by
  rcases le_or_gt 2 (Fintype.card ι) with hcard | hlt
  · exact (matrixFrobNorm_sinkhorn_sub_completeConsensus_le hcard A).trans
      (mul_le_of_le_one_left (matrixFrobNorm_nonneg _) (bregmanContractionFactor_le_one _))
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp hlt)
    have h_eq : A.sinkhorn = completeConsensus ι := by
      ext i j
      have hcard1 : Fintype.card ι = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨i, fun k ↦ Subsingleton.elim k i⟩
      have hrow := sum_row_sinkhorn A i
      rw [Fintype.sum_eq_single i (fun k hk ↦ absurd (Subsingleton.elim k i) hk)] at hrow
      rw [Subsingleton.elim j i, hrow, completeConsensus_apply, hcard1, Nat.cast_one, inv_one]
    rw [h_eq, sub_self, matrixFrobNorm_zero]
    exact matrixFrobNorm_nonneg _

/-- **Uniform Bregman contraction bound (Euclidean spectral norm)**: for every finite index type `ι`
and every `A : Matrix ι ι ℝ`,
`‖A.sinkhorn - completeConsensus ι‖ ≤ matrixFrobNorm (doublyCenteredProj A)`. -/
theorem l2_opNorm_sinkhorn_sub_completeConsensus_le_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ‖A.sinkhorn - completeConsensus ι‖ ≤ matrixFrobNorm (doublyCenteredProj A) :=
  (l2_opNorm_le_matrixFrobNorm _).trans (matrixFrobNorm_sinkhorn_sub_completeConsensus_le_self A)

end BregmanContraction

/-! ### 3. Mixed `ℓ_{1,∞}` Matrix Norm and Schur Spectral Bound -/

section MixedL1InfNorm

/-- The mixed `ℓ_{1,∞}` matrix norm `√(maxColL1Norm A * maxRowL1Norm A)` (geometric mean of the
induced `ℓ¹ → ℓ¹` and `ℓ∞ → ℓ∞` operator norms). -/
noncomputable def l1InfNorm {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup 𝕜]
    (A : Matrix ι κ 𝕜) : ℝ :=
  Real.sqrt (maxColL1Norm A * maxRowL1Norm A)

/-- Definitional expansion of `Matrix.l1InfNorm`. -/
theorem l1InfNorm_def {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup 𝕜]
    (A : Matrix ι κ 𝕜) :
    l1InfNorm A = Real.sqrt (maxColL1Norm A * maxRowL1Norm A) :=
  rfl

/-- `Matrix.l1InfNorm` is unconditionally nonnegative. -/
theorem l1InfNorm_nonneg {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup 𝕜]
    (A : Matrix ι κ 𝕜) :
    0 ≤ l1InfNorm A :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem l1InfNorm_zero {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup 𝕜] :
    l1InfNorm (0 : Matrix ι κ 𝕜) = 0 := by
  simp [l1InfNorm_def]

@[simp, grind =] theorem l1InfNorm_neg {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup 𝕜] (A : Matrix ι κ 𝕜) :
    l1InfNorm (-A) = l1InfNorm A := by
  simp [l1InfNorm_def]

@[simp, grind =] theorem l1InfNorm_smul {ι κ 𝕜 R : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup 𝕜] [SeminormedRing R] [Module R 𝕜] [NormSMulClass R 𝕜]
    (c : R) (A : Matrix ι κ 𝕜) :
    l1InfNorm (c • A) = ‖c‖ * l1InfNorm A := by
  rw [l1InfNorm_def, l1InfNorm_def, maxColL1Norm_smul, maxRowL1Norm_smul,
    show (‖c‖ * maxColL1Norm A) * (‖c‖ * maxRowL1Norm A) =
      ‖c‖ ^ 2 * (maxColL1Norm A * maxRowL1Norm A) by ring,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

@[simp, grind =] theorem l1InfNorm_conjTranspose {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup 𝕜] [StarAddMonoid 𝕜] [NormedStarGroup 𝕜] (A : Matrix ι κ 𝕜) :
    l1InfNorm Aᴴ = l1InfNorm A := by
  rw [l1InfNorm_def, l1InfNorm_def, maxColL1Norm_conjTranspose, maxRowL1Norm_conjTranspose,
    mul_comm]

@[simp, grind =] theorem l1InfNorm_transpose {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup 𝕜] (A : Matrix ι κ 𝕜) :
    l1InfNorm Aᵀ = l1InfNorm A := by
  rw [l1InfNorm_def, l1InfNorm_def, maxColL1Norm_transpose, maxRowL1Norm_transpose, mul_comm]

/-- Gram `ℓ¹` bound on the squared Euclidean spectral operator norm:
`‖A‖ ^ 2 ≤ maxColL1Norm (Aᴴ * A)`. -/
theorem l2_opNorm_sq_le_maxColL1Norm_conjTranspose_mul {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [RCLike 𝕜] (A : Matrix ι κ 𝕜) :
    ‖A‖ ^ 2 ≤ maxColL1Norm (Aᴴ * A) := by
  have hHerm : (Aᴴ * A).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  calc ‖A‖ ^ 2 = ‖A‖ * ‖A‖ := sq ‖A‖
    _ = ‖Aᴴ * A‖ := (l2_opNorm_conjTranspose_mul_self A).symm
    _ ≤ maxRowL1Norm (Aᴴ * A) := l2_opNorm_le_maxRowL1_of_isHermitian hHerm
    _ = maxColL1Norm (Aᴴ * A) := (maxColL1Norm_eq_maxRowL1Norm_of_isHermitian hHerm).symm

/-- **Schur's spectral bound**: the Euclidean operator norm is bounded above by `Matrix.l1InfNorm`,
`‖A‖ ≤ l1InfNorm A`. -/
theorem l2_opNorm_le_l1InfNorm {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
    (A : Matrix ι κ 𝕜) :
    ‖A‖ ≤ l1InfNorm A := by
  rw [l1InfNorm_def, mul_comm]
  exact l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 A

/-- Every doubly stochastic matrix on a nonempty finite index type has `maxRowL1Norm P = 1`. -/
theorem maxRowL1Norm_eq_one_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ doublyStochastic ℝ ι) :
    maxRowL1Norm P = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrow : ∀ i, rowL1Norm P i = 1 := fun i ↦ by
    rw [rowL1Norm_def]
    simp_rw [Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hP)]
    exact sum_row_of_mem_doublyStochastic hP i
  exact le_antisymm ((maxRowL1Norm_le_iff P).mpr ⟨zero_le_one, fun i ↦ (hrow i).le⟩)
    (hrow i₀ ▸ rowL1Norm_le_maxRowL1Norm P i₀)

/-- Every doubly stochastic matrix on a nonempty finite index type has `maxColL1Norm P = 1`. -/
theorem maxColL1Norm_eq_one_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ doublyStochastic ℝ ι) :
    maxColL1Norm P = 1 := by
  rw [maxColL1Norm_eq_maxRowL1Norm_transpose]
  exact maxRowL1Norm_eq_one_of_mem_doublyStochastic (transpose_mem_doublyStochastic_iff.mpr hP)

/-- Every doubly stochastic matrix on a nonempty finite index type has `l1InfNorm P = 1`. -/
theorem l1InfNorm_eq_one_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ doublyStochastic ℝ ι) :
    l1InfNorm P = 1 := by
  rw [l1InfNorm_def, maxColL1Norm_eq_one_of_mem_doublyStochastic hP,
    maxRowL1Norm_eq_one_of_mem_doublyStochastic hP, mul_one, Real.sqrt_one]

/-- Every doubly stochastic matrix on a nonempty finite index type has Euclidean spectral norm
`‖P‖ = 1`. -/
theorem l2_opNorm_eq_one_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ doublyStochastic ℝ ι) :
    ‖P‖ = 1 := by
  refine le_antisymm
    ((l2_opNorm_le_l1InfNorm P).trans_eq (l1InfNorm_eq_one_of_mem_doublyStochastic hP)) ?_
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (Real.sqrt (Fintype.card ι))⁻¹)
  have hx_sq : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, Real.sq_sqrt hcard.le, hcard.ne']
  have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have hPx : (EuclideanSpace.equiv ι ℝ).symm (P *ᵥ x) = x := by
    ext i
    simp [x, mulVec, dotProduct, ← Finset.sum_mul, sum_row_of_mem_doublyStochastic hP i]
  have hle := P.l2_opNorm_mulVec x
  rwa [hPx, hx, mul_one] at hle

/-- For every `A : Matrix ι ι ℝ` on a nonempty finite index type, `l1InfNorm A.sinkhorn = 1`. -/
@[simp] theorem l1InfNorm_sinkhorn {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) :
    l1InfNorm A.sinkhorn = 1 :=
  l1InfNorm_eq_one_of_mem_doublyStochastic (sinkhorn_mem_doublyStochastic A)

/-- For every `A : Matrix ι ι ℝ` on a nonempty finite index type, `‖A.sinkhorn‖ = 1`. -/
@[simp] theorem l2_opNorm_sinkhorn {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) :
    ‖A.sinkhorn‖ = 1 :=
  l2_opNorm_eq_one_of_mem_doublyStochastic (sinkhorn_mem_doublyStochastic A)

end MixedL1InfNorm

/-! ### 4. Closed-Form `2 × 2` Sinkhorn Formula and Contraction / Schur Witnesses -/

section Witnesses

/-- Symmetric zero-trace `2 × 2` real matrix `[[a, -a], [-a, a]]`. -/
noncomputable def symmZeroTraceFinTwo (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then a else -a

/-- Definitional expansion of `Matrix.symmZeroTraceFinTwo`. -/
theorem symmZeroTraceFinTwo_def (a : ℝ) :
    symmZeroTraceFinTwo a = Matrix.of fun i j ↦ if i = j then a else -a :=
  rfl

/-- Entrywise evaluation of `Matrix.symmZeroTraceFinTwo`. -/
@[simp, grind =]
theorem symmZeroTraceFinTwo_apply (a : ℝ) (i j : Fin 2) :
    symmZeroTraceFinTwo a i j = if i = j then a else -a :=
  rfl

/-- `Matrix.symmZeroTraceFinTwo a` lies in the zero-marginal subspace and is fixed by
`Matrix.doublyCenteredProj`. -/
@[simp]
theorem doublyCenteredProj_symmZeroTraceFinTwo (a : ℝ) :
    doublyCenteredProj (symmZeroTraceFinTwo a) = symmZeroTraceFinTwo a := by
  rw [doublyCenteredProj_eq_self_iff, hasMarginals_def]
  exact ⟨fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two],
    fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_two]⟩

/-- Closed-form Sinkhorn scaling of `symmZeroTraceFinTwo a`:
diagonal entries equal `exp a / (exp a + exp (-a))` and off-diagonal entries equal
`exp (-a) / (exp a + exp (-a))`. -/
theorem sinkhorn_symmZeroTraceFinTwo (a : ℝ) (i j : Fin 2) :
    (symmZeroTraceFinTwo a).sinkhorn i j =
      if i = j then Real.exp a / (Real.exp a + Real.exp (-a))
      else Real.exp (-a) / (Real.exp a + Real.exp (-a)) := by
  let d : ℝ := Real.exp a + Real.exp (-a)
  have hd : d ≠ 0 := by positivity
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r c ↦ if r = c then Real.exp a / d else Real.exp (-a) / d
  have hS_ds : S ∈ doublyStochastic ℝ (Fin 2) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun r c ↦ ?_, fun r ↦ ?_, fun c ↦ ?_⟩
    · dsimp only [S]
      rw [Matrix.of_apply]
      split_ifs <;> positivity
    · fin_cases r <;> simp [S, Fin.sum_univ_two] <;> field_simp [hd] <;> ring
    · fin_cases c <;> simp [S, Fin.sum_univ_two] <;> field_simp [hd] <;> ring
  have hS_eq : (symmZeroTraceFinTwo a).sinkhorn = S := by
    refine (eq_sinkhorn_iff.mpr ⟨hS_ds, fun _ ↦ -Real.log d, 0, fun r c ↦ ?_⟩).symm
    have hlogd : Real.exp (-Real.log d) = d⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    by_cases hrc : r = c
    · simp [S, hrc, Real.exp_add, hlogd, div_eq_mul_inv]
    · simp [S, hrc, Real.exp_add, hlogd, div_eq_mul_inv]
  rw [hS_eq]
  rfl

/-- Nontrivial `2 × 2` Bregman contraction witness: for `A = symmZeroTraceFinTwo (Real.log 2)`,
`‖A.sinkhorn - completeConsensus (Fin 2)‖ = matrixFrobNorm (A.sinkhorn - completeConsensus (Fin 2))
= 3 / 5 < 1 = bregmanContractionFactor 2 * matrixFrobNorm (doublyCenteredProj A) < 2 * Real.log 2
= matrixFrobNorm (doublyCenteredProj A)`. -/
theorem sinkhorn_bregmanContraction_witness_finTwo :
    let A := symmZeroTraceFinTwo (Real.log 2)
    ‖A.sinkhorn - completeConsensus (Fin 2)‖ = 3 / 5 ∧
    matrixFrobNorm (A.sinkhorn - completeConsensus (Fin 2)) = 3 / 5 ∧
    bregmanContractionFactor 2 * matrixFrobNorm (doublyCenteredProj A) = 1 ∧
    matrixFrobNorm (doublyCenteredProj A) = 2 * Real.log 2 ∧
    0 < ‖A.sinkhorn - completeConsensus (Fin 2)‖ ∧
    matrixFrobNorm (A.sinkhorn - completeConsensus (Fin 2)) <
      bregmanContractionFactor 2 * matrixFrobNorm (doublyCenteredProj A) ∧
    bregmanContractionFactor 2 * matrixFrobNorm (doublyCenteredProj A) <
      matrixFrobNorm (doublyCenteredProj A) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := symmZeroTraceFinTwo (Real.log 2)
  set H : Matrix (Fin 2) (Fin 2) ℝ := A.sinkhorn - completeConsensus (Fin 2)
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have hexp_neg2 : Real.exp (-Real.log 2) = 2⁻¹ := by rw [Real.exp_neg, hexp2]
  have hH_entry : ∀ i j : Fin 2, H i j = if i = j then 3 / 10 else -(3 / 10) := fun i j ↦ by
    simp only [H, A, Matrix.sub_apply, sinkhorn_symmZeroTraceFinTwo, completeConsensus_apply,
      Fintype.card_fin, Nat.cast_ofNat, hexp2, hexp_neg2]
    split_ifs <;> norm_num
  have hsqrt925 : Real.sqrt (9 / 25 : ℝ) = 3 / 5 := by
    rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hFrobH : matrixFrobNorm H = 3 / 5 := by
    rw [matrixFrobNorm_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, hH_entry, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    have hsum : ‖(3 / 10 : ℝ)‖ ^ 2 + ‖-(3 / 10 : ℝ)‖ ^ 2 +
        (‖-(3 / 10 : ℝ)‖ ^ 2 + ‖(3 / 10 : ℝ)‖ ^ 2) = 9 / 25 := by norm_num
    rw [hsum, hsqrt925]
  have hl1InfH : l1InfNorm H ≤ 3 / 5 := by
    have hrow : maxRowL1Norm H ≤ 3 / 5 := (maxRowL1Norm_le_iff H).mpr
      ⟨by norm_num, fun i ↦ by
        fin_cases i <;> simp [rowL1Norm_def, Fin.sum_univ_two, hH_entry] <;> norm_num⟩
    have hcol : maxColL1Norm H ≤ 3 / 5 := (maxColL1Norm_le_iff H).mpr
      ⟨by norm_num, fun j ↦ by
        fin_cases j <;> simp [colL1Norm_def, Fin.sum_univ_two, hH_entry] <;> norm_num⟩
    rw [l1InfNorm_def]
    calc Real.sqrt (maxColL1Norm H * maxRowL1Norm H)
        ≤ Real.sqrt ((3 / 5) * (3 / 5)) :=
          Real.sqrt_le_sqrt (mul_le_mul hcol hrow (maxRowL1Norm_nonneg H) (by norm_num))
      _ = 3 / 5 := by norm_num [hsqrt925]
  have hopH : ‖H‖ = 3 / 5 := by
    refine le_antisymm ((l2_opNorm_le_l1InfNorm H).trans hl1InfH) ?_
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hx : ‖x‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x]
      norm_num
    have hHx : (18 / 25 : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (H *ᵥ x)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [mulVec, dotProduct, Fin.sum_univ_two, x, hH_entry]
      norm_num
    have hsq : (18 / 25 : ℝ) ≤ ‖H‖ ^ 2 * 2 := by
      calc (18 / 25 : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (H *ᵥ x)‖ ^ 2 := hHx
        _ ≤ (‖H‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (H.l2_opNorm_mulVec x) 2
        _ = ‖H‖ ^ 2 * 2 := by rw [mul_pow, hx]
    exact hsqrt925 ▸ (Real.sqrt_le_sqrt (by linarith : (9 / 25 : ℝ) ≤ ‖H‖ ^ 2)).trans_eq
      (Real.sqrt_sq (norm_nonneg H))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hFrobQA : matrixFrobNorm (doublyCenteredProj A) = 2 * Real.log 2 := by
    rw [doublyCenteredProj_symmZeroTraceFinTwo, matrixFrobNorm_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, symmZeroTraceFinTwo_apply, ↓reduceIte, Fin.isValue,
      Fin.reduceEq, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [show Real.log 2 ^ 2 + Real.log 2 ^ 2 + (Real.log 2 ^ 2 + Real.log 2 ^ 2) =
        (2 * Real.log 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hprod : bregmanContractionFactor 2 * matrixFrobNorm (doublyCenteredProj A) = 1 := by
    rw [hFrobQA, bregmanContractionFactor_def, Nat.cast_ofNat]
    field_simp [hlog2_pos.ne']
    ring
  have h1_lt : 1 < 2 * Real.log 2 := by
    have hhalf : (2 : ℝ)⁻¹ < (Real.exp (1 / 2))⁻¹ := by
      have h1 := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
      rw [Real.exp_neg] at h1
      linarith
    have hexp_half : Real.exp (1 / 2) < 2 := by
      rw [← inv_inv (Real.exp (1 / 2))]
      exact inv_lt_of_inv_lt₀ (by norm_num) hhalf
    have hexp1 : Real.exp 1 < (2 : ℝ) ^ 2 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add, sq]
      exact mul_lt_mul hexp_half hexp_half.le (Real.exp_pos _) (by norm_num)
    have hlog4 := Real.log_lt_log (Real.exp_pos 1) hexp1
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog4
    exact hlog4
  refine ⟨hopH, hFrobH, hprod, hFrobQA, by linarith, by linarith, by linarith⟩

/-- Equality witness for `Matrix.l1InfNorm`: `schurSharpWitness` achieves
`‖schurSharpWitness‖ = l1InfNorm schurSharpWitness = √2`. -/
theorem l1InfNorm_schurSharpWitness :
    l1InfNorm schurSharpWitness = Real.sqrt 2 ∧
      ‖schurSharpWitness‖ = l1InfNorm schurSharpWitness := by
  obtain ⟨hR, hC, hN⟩ := schurSharpWitness_bounds
  rw [l1InfNorm_def, hC, hR, one_mul]
  rw [hR, hC, mul_one] at hN
  exact ⟨rfl, hN⟩

/-- Explicit `2 × 2` upper-triangular matrix `[[1, 2], [0, 1]]` demonstrating strict inequality
`0 < ‖B‖ < l1InfNorm B = 3` in Schur's spectral bound. -/
noncomputable def l1InfNormStrictWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then 2 else 0

/-- Definitional expansion of `Matrix.l1InfNormStrictWitness`. -/
theorem l1InfNormStrictWitness_def :
    l1InfNormStrictWitness =
      Matrix.of fun i j ↦ if i = j then (1 : ℝ) else if i = 0 then 2 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.l1InfNormStrictWitness`. -/
@[simp, grind =]
theorem l1InfNormStrictWitness_apply (i j : Fin 2) :
    l1InfNormStrictWitness i j = if i = j then 1 else if i = 0 then 2 else 0 :=
  rfl

/-- Strict-inequality witness for `Matrix.l1InfNorm`: `l1InfNormStrictWitness` satisfies
`0 < ‖l1InfNormStrictWitness‖ < l1InfNorm l1InfNormStrictWitness = 3`. -/
theorem l1InfNormStrictWitness_spec :
    0 < ‖l1InfNormStrictWitness‖ ∧
      ‖l1InfNormStrictWitness‖ < l1InfNorm l1InfNormStrictWitness ∧
      l1InfNorm l1InfNormStrictWitness = 3 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := l1InfNormStrictWitness
  have hrow0 : rowL1Norm B 0 = 3 := by
    simp [B, rowL1Norm_def, Fin.sum_univ_two]
    norm_num
  have hrow1 : rowL1Norm B 1 = 1 := by
    simp [B, rowL1Norm_def, Fin.sum_univ_two]
  have hmaxR : maxRowL1Norm B = 3 :=
    le_antisymm
      ((maxRowL1Norm_le_iff B).mpr ⟨by norm_num, fun i ↦ by fin_cases i <;> simp [hrow0, hrow1]⟩)
      (hrow0 ▸ rowL1Norm_le_maxRowL1Norm B 0)
  have hcol0 : colL1Norm B 0 = 1 := by
    simp [B, colL1Norm_def, Fin.sum_univ_two]
  have hcol1 : colL1Norm B 1 = 3 := by
    simp [B, colL1Norm_def, Fin.sum_univ_two]
    norm_num
  have hmaxC : maxColL1Norm B = 3 :=
    le_antisymm
      ((maxColL1Norm_le_iff B).mpr ⟨by norm_num, fun j ↦ by fin_cases j <;> simp [hcol0, hcol1]⟩)
      (hcol1 ▸ colL1Norm_le_maxColL1Norm B 1)
  have hl1inf : l1InfNorm B = 3 := by
    rw [l1InfNorm_def, hmaxC, hmaxR, show (3 : ℝ) * 3 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hgram : maxColL1Norm (Bᴴ * B) ≤ 7 := by
    refine (maxColL1Norm_le_iff (Bᴴ * B)).mpr ⟨by norm_num, fun j ↦ ?_⟩
    fin_cases j
    · simp [B, colL1Norm_def, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · simp [B, colL1Norm_def, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
  have hlt3 : ‖B‖ < 3 := by
    have hsq : ‖B‖ ^ 2 < 3 ^ 2 :=
      (l2_opNorm_sq_le_maxColL1Norm_conjTranspose_mul B).trans_lt (hgram.trans_lt (by norm_num))
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hpos : 0 < ‖B‖ := by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hx_sq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x]
    have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
    have hBx_sq : (0 : ℝ) < ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (B *ᵥ x)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [B, mulVec, dotProduct, Fin.sum_univ_two, x]
      norm_num
    have hBx : 0 < ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (B *ᵥ x)‖ := by
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm (B *ᵥ x))]
    have hle := B.l2_opNorm_mulVec x
    rw [hx, mul_one] at hle
    exact hBx.trans_le hle
  exact ⟨hpos, hl1inf ▸ hlt3, hl1inf⟩

end Witnesses

end Matrix

end
