module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# The Golden–Thompson Trace Inequality

For Hermitian matrices $A, B \in M_n(\mathbb{K})$ over an `RCLike` field $\mathbb{K}$
($\mathbb{R}$ or $\mathbb{C}$), with explicit real specializations to `Matrix n n ℝ`, this module
proves the Golden–Thompson trace inequality
$$\mathrm{Re}\,\mathrm{tr}(\exp(A + B)) \le \mathrm{Re}\,\mathrm{tr}(\exp(A)\exp(B))$$
by differentiating Lieb's concavity functional
$t \mapsto \mathrm{Re}\,\mathrm{tr}(\exp(A + \log((1 - t)I + t\exp(B))))$ at $t = 0$.

## Main declarations

- `Matrix.IsHermitian.re_trace_exp_add_le`: the Golden–Thompson trace inequality for Hermitian
  matrices over an `RCLike` field `𝕜`.
- `Matrix.IsSymm.trace_exp_add_le_trace_exp_mul_exp`: real symmetric specialization of the
  Golden–Thompson trace inequality.
- `Matrix.IsHermitian.re_trace_exp_sub_le`: difference form of the Golden–Thompson trace
  inequality for Hermitian matrices.
- `Matrix.IsHermitian.re_trace_exp_add_eq_of_commute`: equality case for commuting matrices.
- `Matrix.goldenThompson_witness_fin_two`, `Matrix.goldenThompson_strict_witness_fin_two`:
  concrete `2 × 2` witnesses on non-commuting real symmetric matrices.

## Source correspondence

- `\label{thm:an-matrix-golden-thompson}` (S. Golden, *Lower bounds for the Helmholtz function*,
  Phys. Rev. 137 (1965), B1127–B1128; C. J. Thompson, *Inequality with applications in statistical
  mechanics*, J. Math. Phys. 6 (1965), 1812–1813): `Matrix.IsHermitian.re_trace_exp_add_le`,
  `Matrix.IsSymm.trace_exp_add_le_trace_exp_mul_exp`,
  `Matrix.IsHermitian.re_trace_exp_sub_le`,
  `Matrix.IsHermitian.re_trace_exp_add_eq_of_commute`.
- `\label{rem:an-matrix-golden-thompson-witnesses}`: `Matrix.goldenThompson_witness_fin_two`,
  `Matrix.goldenThompson_strict_witness_fin_two`.
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ComplexOrder

namespace Matrix

section Main

open scoped Matrix.Norms.L2Operator

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

private lemma trace_expFDeriv (A H : Matrix n n 𝕜) :
    (TauCeti.expFDeriv 𝕜 A H).trace = (exp A * H).trace := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := 𝕜)]
  let trCLM : Matrix n n 𝕜 →L[ℝ] 𝕜 :=
    ((Matrix.traceLinearMap n 𝕜 𝕜).restrictScalars ℝ).toContinuousLinearMap
  have htrCLM : ∀ M : Matrix n n 𝕜, trCLM M = M.trace := fun M ↦ rfl
  rw [← htrCLM, ← trCLM.intervalIntegral_comp_comm
    (TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul A H A)]
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
      trCLM (exp ((1 - t) • A) * H * exp (t • A)) = (exp A * H).trace := by
    intro t _
    have hcomm : Commute (t • A) ((1 - t) • A) := by
      rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm t (1 - t)]
    rw [htrCLM, Matrix.trace_mul_cycle, ← NormedSpace.exp_add_of_commute hcomm,
      ← add_smul, add_sub_cancel, one_smul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
    sub_zero, one_smul]

private lemma cfc_log_one_eq_zero : cfc Real.log (1 : Matrix n n 𝕜) = 0 := by
  rw [← NormedSpace.exp_zero]; exact Matrix.isHermitian_zero.cfc_log_exp

private lemma hasDerivWithinAt_cfc_log_segment {B : Matrix n n 𝕜} (hB : B.IsHermitian) :
    HasDerivWithinAt (fun t : ℝ ↦ cfc Real.log ((1 - t) • (1 : Matrix n n 𝕜) + t • exp B))
      (exp B - 1) (Set.Icc 0 1) 0 := by
  let _ : NormedSpace ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal.toNormedSpace
  let X : ℝ → Matrix n n 𝕜 := fun t ↦ (1 - t) • (1 : Matrix n n 𝕜) + t • exp B
  have hX0 : X 0 = 1 := by simp [X]
  have hX_mem : MapsTo X (Set.Icc 0 1) {P | P.PosDef} := fun t ht ↦
    TauCeti.convex_setOfPred_posDef Matrix.PosDef.one hB.posDef_exp
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hX_deriv : HasDerivWithinAt X (exp B - 1) (Set.Icc 0 1) 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • (1 : Matrix n n 𝕜)) (-1) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ))).smul_const
        (1 : Matrix n n 𝕜)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t • exp B) (exp B) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (exp B)
    have hX_eq : X = (fun t : ℝ ↦ (1 - t) • (1 : Matrix n n 𝕜)) + (fun t : ℝ ↦ t • exp B) := rfl
    rw [hX_eq, ← neg_add_eq_sub]
    exact (hd1.add hd2).hasDerivWithinAt
  have hlog_diff : DifferentiableWithinAt 𝕜 (cfc Real.log : Matrix n n 𝕜 → Matrix n n 𝕜)
      {P | P.PosDef} (X 0) :=
    ((Matrix.contDiffOn_cfc_log (n := n) (𝕜 := 𝕜) (k := 1)).contDiffWithinAt
      (by rw [hX0]; exact Matrix.PosDef.one)).differentiableWithinAt one_ne_zero
  let L : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
    (fderivWithin 𝕜 (cfc Real.log : Matrix n n 𝕜 → Matrix n n 𝕜) {P | P.PosDef}
      (X 0)).restrictScalars ℝ
  set d := L (exp B - 1)
  have hY_deriv : HasDerivWithinAt (fun t ↦ cfc Real.log (X t)) d (Set.Icc 0 1) 0 :=
    (hlog_diff.hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivWithinAt 0 hX_deriv hX_mem
  have hexp_lhs : HasDerivWithinAt (exp ∘ fun t ↦ cfc Real.log (X t))
      (TauCeti.expFDeriv 𝕜 (cfc Real.log (X 0)) d) (Set.Icc 0 1) 0 :=
    HasFDerivAt.comp_hasDerivWithinAt 0
      ((TauCeti.hasFDerivAt_exp (𝕂 := 𝕜) (cfc Real.log (X 0))).restrictScalars ℝ) hY_deriv
  have hexp_rhs : HasDerivWithinAt (exp ∘ fun t ↦ cfc Real.log (X t))
      (exp B - 1) (Set.Icc 0 1) 0 :=
    hX_deriv.congr (fun t ht ↦ (hX_mem ht).exp_cfc_log)
      (hX_mem ⟨le_rfl, zero_le_one⟩).exp_cfc_log
  have hd_eq : TauCeti.expFDeriv 𝕜 (cfc Real.log (X 0)) d = exp B - 1 := by
    have h1 := DFunLike.congr_fun
      (((uniqueDiffOn_Icc zero_lt_one) 0 ⟨le_rfl, zero_le_one⟩).eq hexp_lhs hexp_rhs) 1
    simpa using h1
  rw [hX0, cfc_log_one_eq_zero, TauCeti.expFDeriv_zero, one_apply_eq_self] at hd_eq
  exact hd_eq ▸ hY_deriv

/-- **Golden–Thompson trace inequality** for Hermitian matrices over an `RCLike` field `𝕜`:
$\mathrm{Re}\,\mathrm{tr}(\exp(A + B)) \le \mathrm{Re}\,\mathrm{tr}(\exp(A)\exp(B))$. -/
private theorem IsHermitian.re_trace_exp_add_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (NormedSpace.exp (A + B)).trace ≤
      RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace := by
  let _ : NormedSpace ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal.toNormedSpace
  let X : ℝ → Matrix n n 𝕜 := fun t ↦ (1 - t) • (1 : Matrix n n 𝕜) + t • NormedSpace.exp B
  let g : ℝ → ℝ := fun t ↦ RCLike.re (NormedSpace.exp (A + cfc Real.log (X t))).trace
  have hX0 : X 0 = 1 := by simp [X]
  have hX1 : X 1 = NormedSpace.exp B := by simp [X]
  have hX_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (X t).PosDef := fun t ht ↦
    TauCeti.convex_setOfPred_posDef Matrix.PosDef.one hB.posDef_exp
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hX_aff : X (a * t₁ + b * t₂) = a • X t₁ + b • X t₂ := by
      have h1 : (1 - (a * t₁ + b * t₂)) • (1 : Matrix n n 𝕜) =
          (a * (1 - t₁) + b * (1 - t₂)) • (1 : Matrix n n 𝕜) := by
        congr 1; linear_combination -hab
      simp only [X, h1, add_smul, smul_add, mul_smul]; abel
    simpa only [g, smul_eq_mul, hX_aff] using
      (Matrix.concaveOn_re_trace_exp_add_cfc_log hA).2
        (hX_mem t₁ ht₁) (hX_mem t₂ ht₂) ha hb hab
  have hg_deriv : HasDerivWithinAt g
      (RCLike.re (NormedSpace.exp A * (NormedSpace.exp B - 1)).trace) (Set.Icc 0 1) 0 := by
    have hsum_deriv : HasDerivWithinAt (fun t ↦ A + cfc Real.log (X t))
        (NormedSpace.exp B - 1) (Set.Icc 0 1) 0 :=
      (hasDerivWithinAt_cfc_log_segment hB).const_add A
    have h0 : A + cfc Real.log (X 0) = A := by rw [hX0, cfc_log_one_eq_zero, add_zero]
    have hexp_deriv : HasDerivWithinAt (NormedSpace.exp ∘ fun t ↦ A + cfc Real.log (X t))
        (TauCeti.expFDeriv 𝕜 A (NormedSpace.exp B - 1)) (Set.Icc 0 1) 0 := by
      have hd := HasFDerivAt.comp_hasDerivWithinAt 0
        ((TauCeti.hasFDerivAt_exp (𝕂 := 𝕜) (A + cfc Real.log (X 0))).restrictScalars ℝ) hsum_deriv
      rwa [h0] at hd
    let reTrCLM : Matrix n n 𝕜 →L[ℝ] ℝ :=
      RCLike.reCLM.comp (((Matrix.traceLinearMap n 𝕜 𝕜).restrictScalars ℝ).toContinuousLinearMap)
    have htr_deriv : HasDerivWithinAt (reTrCLM ∘ NormedSpace.exp ∘ fun t ↦ A + cfc Real.log (X t))
        (reTrCLM (TauCeti.expFDeriv 𝕜 A (NormedSpace.exp B - 1))) (Set.Icc 0 1) 0 :=
      HasFDerivAt.comp_hasDerivWithinAt 0 reTrCLM.hasFDerivAt hexp_deriv
    change HasDerivWithinAt g
      (RCLike.re (TauCeti.expFDeriv 𝕜 A (NormedSpace.exp B - 1)).trace)
      (Set.Icc 0 1) 0 at htr_deriv
    rwa [trace_expFDeriv] at htr_deriv
  have hslope_le : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g 1 - g 0 ≤ slope g 0 t := by
    intro t ht
    have hconc := hg_conc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconc
    rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
    linarith
  have htend : Tendsto (slope g 0) (𝓝[Set.Ioc 0 1] 0)
      (𝓝 (RCLike.re (NormedSpace.exp A * (NormedSpace.exp B - 1)).trace)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hg_deriv.mono Set.Ioc_subset_Icc_self)
    rwa [Set.sdiff_singleton_eq_self Set.left_notMem_Ioc] at h
  have : (𝓝[Set.Ioc (0 : ℝ) 1] 0).NeBot :=
    Filter.NeBot.mono (nhdsGT_neBot (0 : ℝ)) (nhdsWithin_le_of_mem (Ioc_mem_nhdsGT zero_lt_one))
  have hdiff_le : g 1 - g 0 ≤ RCLike.re (NormedSpace.exp A * (NormedSpace.exp B - 1)).trace :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall hslope_le)
  have hg0 : g 0 = RCLike.re (NormedSpace.exp A).trace := by
    simp [g, hX0]
  have hg1 : g 1 = RCLike.re (NormedSpace.exp (A + B)).trace := by
    simp [g, hX1, hB.cfc_log_exp]
  have hrhs : RCLike.re (NormedSpace.exp A * (NormedSpace.exp B - 1)).trace =
      RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace -
        RCLike.re (NormedSpace.exp A).trace := by
    rw [mul_sub, mul_one, trace_sub, map_sub]
  linarith

/-- **Golden–Thompson trace inequality** for real symmetric matrices `A, B : Matrix n n ℝ`. -/
theorem IsSymm.trace_exp_add_le_trace_exp_mul_exp' {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  simpa only [RCLike.re_to_real] using
    IsHermitian.re_trace_exp_add_le
      (isHermitian_iff_isSymm.mpr hA) (isHermitian_iff_isSymm.mpr hB)

/-- Difference form of the Golden–Thompson trace inequality for Hermitian matrices `A, B`. -/
theorem IsHermitian.re_trace_exp_sub_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (NormedSpace.exp (A - B)).trace ≤
      RCLike.re (NormedSpace.exp A * NormedSpace.exp (-B)).trace := by
  rw [sub_eq_add_neg]
  exact IsHermitian.re_trace_exp_add_le hA hB.neg

/-- Equality holds in the Golden–Thompson trace inequality whenever `A` and `B` commute. -/
theorem IsHermitian.re_trace_exp_add_eq_of_commute {A B : Matrix n n 𝕜} (hAB : Commute A B) :
    RCLike.re (NormedSpace.exp (A + B)).trace =
      RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  rw [NormedSpace.exp_add_of_commute hAB]

end Main

/-! ### Concrete `2 × 2` Witnesses -/

section Witnesses

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_isSymm {a b d : ℝ} : (mat2 a b b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Concrete non-commuting `2 × 2` real symmetric witness for the Golden–Thompson inequality. -/
theorem goldenThompson_witness_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ B.IsSymm ∧ A * B ≠ B * A ∧
        (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  let A := mat2 1 0 0 0; let B := mat2 0 1 1 0
  refine ⟨A, B, mat2_isSymm, mat2_isSymm, fun h ↦ by
      have := congr_fun₂ h 0 1; simp [A, B, mat2, Matrix.mul_apply, Fin.sum_univ_two] at this,
    IsSymm.trace_exp_add_le_trace_exp_mul_exp' mat2_isSymm mat2_isSymm⟩

/-- Strict Golden–Thompson witness on non-commuting `2 × 2` real symmetric matrices
`A = [[2, 0], [0, -2]]` and `B = [[0, 2], [2, 0]]`. -/
theorem goldenThompson_strict_witness_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ B.IsSymm ∧ A * B ≠ B * A ∧
        (NormedSpace.exp (A + B)).trace < (NormedSpace.exp A * NormedSpace.exp B).trace := by
  let A := mat2 2 0 0 (-2); let B := mat2 0 2 2 0
  refine ⟨A, B, mat2_isSymm, mat2_isSymm, fun h ↦ by
      have := congr_fun₂ h 0 1
      simp [A, B, mat2, Matrix.mul_apply, Fin.sum_univ_two] at this
      linarith, ?_⟩
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c * c = 1 / 2 := by
    simp only [c]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hc_sq : c ^ 2 = 1 / 2 := by rw [sq]; exact hc2
  let U : Matrix (Fin 2) (Fin 2) ℝ := mat2 c c c (-c)
  have hUU : U * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, mat2, Matrix.mul_apply, Fin.sum_univ_two, hc2] <;> ring
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨U, U, hUU, hUU⟩
  have hexpA : exp A = diagonal ![Real.exp 2, Real.exp (-2)] := by
    rw [show A = diagonal ![2, -2] by ext i j; fin_cases i <;> fin_cases j <;> simp [A, mat2],
      Matrix.exp_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  have hexpB : exp B = U * diagonal ![Real.exp 2, Real.exp (-2)] * U := by
    rw [show B = u.val * diagonal ![2, -2] * (u⁻¹).val by
        change B = U * diagonal ![2, -2] * U; ext i j; fin_cases i <;> fin_cases j <;>
          simp [B, U, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hc2],
      Matrix.exp_units_conj u (diagonal ![2, -2]), Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [u, U, mat2, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_eq_exp_ℝ]
  have hrhs : (exp A * exp B).trace = (Real.exp 2 + Real.exp (-2)) ^ 2 / 2 := by
    rw [hexpA, hexpB]
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, U, mat2]
    ring_nf; rw [hc_sq]; ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let r : ℝ := 2 * Real.sqrt 2
  have hr_ne : r ≠ 0 := by positivity
  have hr2 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let a : ℝ := (2 + r) / 4; let b : ℝ := (2 - r) / 4
  let V : Matrix (Fin 2) (Fin 2) ℝ := mat2 (2 * a) (2 * b) 1 1
  let Vinv : Matrix (Fin 2) (Fin 2) ℝ := mat2 r⁻¹ (-(2 * b) * r⁻¹) (-r⁻¹) (2 * a * r⁻¹)
  have hV1 : V * Vinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Vinv, mat2, Matrix.mul_apply, Fin.sum_univ_two, a, b, r] <;>
      field_simp [hr_ne] <;> ring_nf
  have hV2 : Vinv * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Vinv, mat2, Matrix.mul_apply, Fin.sum_univ_two, a, b, r] <;>
      field_simp [hr_ne] <;> ring_nf
  let v : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨V, Vinv, hV1, hV2⟩
  have hAB_conj : A + B = v.val * diagonal ![r, -r] * (v⁻¹).val := by
    change A + B = V * diagonal ![r, -r] * Vinv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, V, Vinv, mat2, Matrix.mul_apply, Fin.sum_univ_two, a, b, r] <;>
      field_simp [hr_ne] <;> ring_nf
    rw [hsq2]; ring
  have hlhs : (exp (A + B)).trace = Real.exp r + Real.exp (-r) := by
    rw [hAB_conj, Matrix.exp_units_conj v (diagonal ![r, -r]), Matrix.exp_diagonal]
    have htr := Matrix.trace_mul_comm (v.val * diagonal (NormedSpace.exp ![r, -r])) (v⁻¹).val
    rw [htr, ← Matrix.mul_assoc, v.inv_mul, Matrix.one_mul]
    simp [Matrix.trace, Fin.sum_univ_two, Real.exp_eq_exp_ℝ]
  rw [hlhs, hrhs]
  have hr_lt : r < 3 := by
    have : r ^ 2 < 3 ^ 2 := by dsimp only [r]; nlinarith [hr2]
    nlinarith [Real.sqrt_nonneg 2]
  have hr_pos : 0 < r := by positivity
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hexp_r : Real.exp r < Real.exp 3 := Real.exp_lt_exp.mpr hr_lt
  have hexp_nr : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp4 : Real.exp 4 = Real.exp 1 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have hexp2_sq : Real.exp 2 ^ 2 = Real.exp 4 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hexp_prod : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  have hpos_e3 : 0 < Real.exp 3 := Real.exp_pos 3
  have hpos_e2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hpos_en2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
  nlinarith [sq_nonneg (Real.exp (-2))]

end Witnesses

end Matrix
