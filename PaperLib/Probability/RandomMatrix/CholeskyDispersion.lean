module

public import PaperLib.Analysis.Matrix.UnitarySVD
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cholesky Random Matrix Conjugation, Frobenius Dispersion, and Trace-Square Inequalities

Probabilistic second-order Frobenius dispersion analysis for Cholesky-conjugated positive-definite
Soize random matrices, together with congruence and mean-preservation properties, the universal
strict trace-square inequality `(Cbar * Cbar).trace < Cbar.trace ^ 2` on dimension `≥ 2`, and an
explicit finite-probability positive-definite dispersion witness, proved under standard Lean axioms.

## Main declarations

- `Matrix.PosDef.transpose_mul_mul_same_of_isUnit`,
  `Matrix.PosDef.choleskyUpper_transpose_mul_mul`,
  `Matrix.trace_mul_transpose_eq_trace_transpose_mul`,
  `Matrix.trace_mul_transpose_mul_self_eq_trace_transpose_mul_mul_self`,
  `Matrix.frobenius_norm_sq_eq_trace_mul_self_of_isSymm`,
  `Matrix.frobenius_norm_sq_transpose_mul_self`,
  `Matrix.PosDef.trace_mul_self_pos`.
- `Matrix.integral_transpose_mul_mul_eq`,
  `Matrix.integral_transpose_mul_mul_eq_of_memLp`,
  `Matrix.integral_frobenius_norm_sq_transpose_mul_mul_sub`,
  `Matrix.integral_frobenius_norm_sq_sub_one_div`,
  `Matrix.integral_frobenius_norm_sq_transpose_mul_mul_sub_div`,
  `Matrix.integral_frobenius_norm_sq_choleskyUpper_sub_div`.
- `Matrix.PosDef.trace_mul_self_lt_trace_sq`,
  `Matrix.PosDef.two_lt_one_add_trace_sq_div_trace_mul_self`,
  `Matrix.PosDef.one_add_trace_sq_div_trace_sq_eq_two`,
  `Matrix.PosDef.one_add_trace_sq_div_trace_sq_lt`,
  `Matrix.trace_mul_self_eq_trace_sq_fin_one`,
  `Matrix.exists_soize_posDef_dispersion_witness_fin_two`.
-/

public section

namespace Matrix

open scoped Matrix.Norms.Frobenius ENNReal
open MeasureTheory

/-! ### Cholesky Congruence and Deterministic Trace Identities -/

section SoizeDeterministic

/-- Real congruence `(Qᵀ * T * Q).PosDef` for a positive-definite matrix `T` and an invertible
matrix `Q`. -/
theorem PosDef.transpose_mul_mul_same_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T Q : Matrix ι ι ℝ} (hT : T.PosDef) (hQ : IsUnit Q) : (Qᵀ * T * Q).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hT.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hQ)

/-- Cholesky upper conjugation `(hC.choleskyUpperᵀ * T * hC.choleskyUpper).PosDef` preserves
positive definiteness. -/
theorem PosDef.choleskyUpper_transpose_mul_mul {ι : Type*} [LinearOrder ι] [Fintype ι]
    {Cbar T : Matrix ι ι ℝ} (hC : Cbar.PosDef) (hT : T.PosDef) :
    (hC.choleskyUpperᵀ * T * hC.choleskyUpper).PosDef :=
  hT.transpose_mul_mul_same_of_isUnit hC.isUnit_choleskyUpper

/-- Trace invariance `(Q * Qᵀ).trace = (Qᵀ * Q).trace` for arbitrary rectangular real matrices. -/
theorem trace_mul_transpose_eq_trace_transpose_mul {m ι : Type*} [Fintype m] [Fintype ι]
    (Q : Matrix m ι ℝ) : (Q * Qᵀ).trace = (Qᵀ * Q).trace :=
  Matrix.trace_mul_comm Q Qᵀ

/-- Squared-Gram trace identity `((Q * Qᵀ) * (Q * Qᵀ)).trace = ((Qᵀ * Q) * (Qᵀ * Q)).trace`. -/
theorem trace_mul_transpose_mul_self_eq_trace_transpose_mul_mul_self {m ι : Type*} [Fintype m]
    [Fintype ι] (Q : Matrix m ι ℝ) :
    ((Q * Qᵀ) * (Q * Qᵀ)).trace = ((Qᵀ * Q) * (Qᵀ * Q)).trace := by
  calc ((Q * Qᵀ) * (Q * Qᵀ)).trace
      = (Q * (Qᵀ * Q * Qᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Qᵀ * Q * Qᵀ) * Q).trace := Matrix.trace_mul_comm Q (Qᵀ * Q * Qᵀ)
    _ = ((Qᵀ * Q) * (Qᵀ * Q)).trace := by simp only [Matrix.mul_assoc]

/-- For a symmetric real matrix `A`, the squared Frobenius norm equals `(A * A).trace`. -/
theorem frobenius_norm_sq_eq_trace_mul_self_of_isSymm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) : ‖A‖ ^ 2 = (A * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- Squared Frobenius norm of `Qᵀ * Q` equals `((Qᵀ * Q) * (Qᵀ * Q)).trace`. -/
theorem frobenius_norm_sq_transpose_mul_self {m ι : Type*} [Fintype m] [Fintype ι]
    (Q : Matrix m ι ℝ) : ‖Qᵀ * Q‖ ^ 2 = ((Qᵀ * Q) * (Qᵀ * Q)).trace :=
  frobenius_norm_sq_eq_trace_mul_self_of_isSymm (by rw [IsSymm, transpose_mul, transpose_transpose])

/-- Every positive-definite real matrix on a nonempty finite index set satisfies
`0 < (Cbar * Cbar).trace`. -/
theorem PosDef.trace_mul_self_pos {ι : Type*} [Fintype ι] [Nonempty ι] {Cbar : Matrix ι ι ℝ}
    (hC : Cbar.PosDef) : 0 < (Cbar * Cbar).trace := by
  rw [← frobenius_norm_sq_eq_trace_mul_self_of_isSymm
    (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian)]
  have hne : Cbar ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hpos : 0 < Cbar i i := hC.diag_pos
    simp [h0] at hpos
  exact pow_pos (norm_pos_iff.mpr hne) 2

end SoizeDeterministic

/-! ### Probabilistic Expectation Preservation and Soize Dispersion -/

section SoizeProbabilistic

/-- Congruence by `Q` preserves the expectation: if `E[T] = 1` entrywise, then
`E[Qᵀ * T * Q] = Qᵀ * Q` entrywise. -/
theorem integral_transpose_mul_mul_eq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] {T : Ω → Matrix ι ι ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ T ω i j) μ)
    (hmean : ∀ i j, ∫ ω, T ω i j ∂μ = (1 : Matrix ι ι ℝ) i j)
    (Q : Matrix ι ι ℝ) (i j : ι) :
    ∫ ω, (Qᵀ * T ω * Q) i j ∂μ = (Qᵀ * Q) i j := by
  have hexpr : (fun ω ↦ (Qᵀ * T ω * Q) i j) =
      fun ω ↦ ∑ b : ι, ∑ a : ι, (Q a i * Q b j) * T ω a b := by
    ext ω
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hexpr, integral_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun a _ ↦ (hint a b).const_mul _]
  calc ∑ b : ι, ∫ ω, ∑ a : ι, (Q a i * Q b j) * T ω a b ∂μ
      = ∑ b : ι, ∑ a : ι, (Q a i * Q b j) * ∫ ω, T ω a b ∂μ := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_finsetSum _ fun a _ ↦ (hint a b).const_mul _]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact integral_const_mul (Q a i * Q b j) (fun ω ↦ T ω a b)
    _ = ∑ b : ι, ∑ a : ι, (Q a i * Q b j) * (1 : Matrix ι ι ℝ) a b := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hmean a b]
    _ = ∑ b : ι, Q b i * Q b j := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro a _ hab; simp [Matrix.one_apply_ne hab]
        · intro hb; exact absurd (Finset.mem_univ b) hb
    _ = (Qᵀ * Q) i j := by
        simp only [Matrix.mul_apply, transpose_apply]

/-- Mean-preservation corollary from `MemLp _ 2 μ` and `∫ ω, (T ω - 1) i j ∂μ = 0`. -/
theorem integral_transpose_mul_mul_eq_of_memLp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] {T : Ω → Matrix ι ι ℝ}
    (hL2 : ∀ i j, MemLp (fun ω ↦ T ω i j) 2 μ)
    (hzero : ∀ i j, ∫ ω, (T ω - 1) i j ∂μ = 0)
    (Q : Matrix ι ι ℝ) (i j : ι) :
    ∫ ω, (Qᵀ * T ω * Q) i j ∂μ = (Qᵀ * Q) i j := by
  have hint : ∀ a b, Integrable (fun ω ↦ T ω a b) μ := fun a b ↦
    (hL2 a b).integrable (by norm_num)
  have hmean : ∀ a b, ∫ ω, T ω a b ∂μ = (1 : Matrix ι ι ℝ) a b := fun a b ↦ by
    have hsub : ∫ ω, T ω a b - (1 : Matrix ι ι ℝ) a b ∂μ = 0 := by
      simpa only [Matrix.sub_apply] using hzero a b
    rw [integral_sub (hint a b) (integrable_const _), integral_const] at hsub
    simpa [sub_eq_zero] using hsub
  exact integral_transpose_mul_mul_eq hint hmean Q i j

/-- **Soize Frobenius Dispersion Trace Identity**: for an a.e. symmetric square-integrable random
matrix `T` with isotropic symmetric-matrix covariance around `1` of dispersion parameter `δT`,
conjugation by `Q` satisfies
`E[‖Qᵀ T Q - Qᵀ Q‖²] = (δT² / (n + 1)) * ((tr(Qᵀ Q))² + tr((Qᵀ Q)²))`. -/
theorem integral_frobenius_norm_sq_transpose_mul_mul_sub {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι]
    {T : Ω → Matrix ι ι ℝ} (hsym : ∀ᵐ ω ∂μ, (T ω).IsSymm)
    (hL2 : ∀ i j, MemLp (fun ω ↦ T ω i j) 2 μ) {δT : ℝ}
    (hcov : ∀ i j k l : ι,
      ∫ ω, (T ω - 1) i j * (T ω - 1) k l ∂μ =
        (δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) *
          ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
            (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)))
    (Q : Matrix ι ι ℝ) :
    ∫ ω, ‖Qᵀ * T ω * Q - Qᵀ * Q‖ ^ 2 ∂μ =
      (δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) *
        ((Qᵀ * Q).trace ^ 2 + ((Qᵀ * Q) * (Qᵀ * Q)).trace) := by
  let P : Matrix ι ι ℝ := Q * Qᵀ
  let Δ : Ω → Matrix ι ι ℝ := fun ω ↦ T ω - 1
  have hPsym : P.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_transpose]
  have hΔL2 : ∀ i j, MemLp (fun ω ↦ Δ ω i j) 2 μ := fun i j ↦ by
    have hsub : (fun ω ↦ Δ ω i j) =
        (fun ω ↦ T ω i j) - (fun _ ↦ (1 : Matrix ι ι ℝ) i j) := funext fun _ ↦ rfl
    rw [hsub]
    exact (hL2 i j).sub (memLp_const _)
  have hΔint : ∀ i j k l : ι, Integrable (fun ω ↦ Δ ω i j * Δ ω k l) μ := fun i j k l ↦
    (hΔL2 i j).integrable_mul (hΔL2 k l)
  have hpoint : ∀ᵐ ω ∂μ,
      ‖Qᵀ * T ω * Q - Qᵀ * Q‖ ^ 2 =
        ∑ i : ι, ∑ j : ι, ∑ l : ι, ∑ k : ι, (P i k * P l j) * (Δ ω k l * Δ ω j i) := by
    filter_upwards [hsym] with ω hTω
    have hΔsym : (Δ ω).IsSymm := hTω.sub isSymm_one
    have hdiff : Qᵀ * T ω * Q - Qᵀ * Q = Qᵀ * Δ ω * Q := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    have hsym_conj : (Qᵀ * Δ ω * Q).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hΔsym.eq, Matrix.mul_assoc]
    rw [hdiff, frobenius_norm_sq_eq_trace_mul_self_of_isSymm hsym_conj]
    have htr : ((Qᵀ * Δ ω * Q) * (Qᵀ * Δ ω * Q)).trace = (P * Δ ω * P * Δ ω).trace := by
      calc ((Qᵀ * Δ ω * Q) * (Qᵀ * Δ ω * Q)).trace
          = (Qᵀ * (Δ ω * P * Δ ω * Q)).trace := by simp only [P, Matrix.mul_assoc]
        _ = ((Δ ω * P * Δ ω * Q) * Qᵀ).trace := Matrix.trace_mul_comm _ _
        _ = ((Δ ω * P * Δ ω) * P).trace := by simp only [P, Matrix.mul_assoc]
        _ = (P * (Δ ω * P * Δ ω)).trace := Matrix.trace_mul_comm _ _
        _ = (P * Δ ω * P * Δ ω).trace := by simp only [Matrix.mul_assoc]
    rw [htr, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [integral_congr_ae hpoint]
  have hint1 : ∀ i : ι,
      Integrable (fun ω ↦ ∑ j : ι, ∑ l : ι, ∑ k : ι,
        (P i k * P l j) * (Δ ω k l * Δ ω j i)) μ := fun i ↦
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun k _ ↦ (hΔint k l j i).const_mul _
  rw [integral_finsetSum _ fun i _ ↦ hint1 i]
  have heval :
      (∑ i : ι, ∫ ω, ∑ j : ι, ∑ l : ι, ∑ k : ι,
        (P i k * P l j) * (Δ ω k l * Δ ω j i) ∂μ) =
      (δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) *
        ((∑ i : ι, ∑ j : ι, P i j * P j i) + (∑ i : ι, ∑ j : ι, P i i * P j j)) := by
    have hstep1 : ∀ i : ι,
        ∫ ω, ∑ j : ι, ∑ l : ι, ∑ k : ι, (P i k * P l j) * (Δ ω k l * Δ ω j i) ∂μ =
          ∑ j : ι, ∑ l : ι, ∑ k : ι,
            (P i k * P l j) * ∫ ω, Δ ω k l * Δ ω j i ∂μ := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
        integrable_finsetSum _ fun k _ ↦ (hΔint k l j i).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦
        (hΔint k l j i).const_mul _]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ (hΔint k l j i).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    simp_rw [hstep1]
    simp_rw [show ∀ k l j i, ∫ ω, Δ ω k l * Δ ω j i ∂μ =
        (δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) *
          ((if k = j then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0) +
            (if k = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0)) from
      fun k l j i ↦ hcov k l j i]
    have hsplit :
        (∑ i : ι, ∑ j : ι, ∑ l : ι, ∑ k : ι,
          (P i k * P l j) * ((δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) *
            ((if k = j then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0) +
              (if k = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0)))) =
        (δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) *
          ((∑ i : ι, ∑ j : ι, ∑ l : ι, ∑ k : ι,
            (P i k * P l j) *
              ((if k = j then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0))) +
           (∑ i : ι, ∑ j : ι, ∑ l : ι, ∑ k : ι,
            (P i k * P l j) *
              ((if k = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0)))) := by
      simp only [mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]; congr 1; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [hPsym.apply i j]
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro l _ hli
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro l _ hlj
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [heval]
  have htr1 : ∑ i : ι, ∑ j : ι, P i j * P j i = (P * P).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  have htr2 : ∑ i : ι, ∑ j : ι, P i i * P j j = P.trace ^ 2 := by
    rw [sq, Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]; rfl
  rw [htr1, htr2, trace_mul_transpose_eq_trace_transpose_mul,
    trace_mul_transpose_mul_self_eq_trace_transpose_mul_mul_self]
  ring

/-- Calibration identity at `Q = 1`: `(∫ ω, ‖T ω - 1‖ ^ 2 ∂μ) / ‖(1 : Matrix ι ι ℝ)‖ ^ 2 = δT ^ 2`
for any nonempty finite index set. -/
theorem integral_frobenius_norm_sq_sub_one_div {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Ω → Matrix ι ι ℝ} (hsym : ∀ᵐ ω ∂μ, (T ω).IsSymm)
    (hL2 : ∀ i j, MemLp (fun ω ↦ T ω i j) 2 μ) {δT : ℝ}
    (hcov : ∀ i j k l : ι,
      ∫ ω, (T ω - 1) i j * (T ω - 1) k l ∂μ =
        (δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) *
          ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
            (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0))) :
    (∫ ω, ‖T ω - 1‖ ^ 2 ∂μ) / ‖(1 : Matrix ι ι ℝ)‖ ^ 2 = δT ^ 2 := by
  have h := integral_frobenius_norm_sq_transpose_mul_mul_sub hsym hL2 hcov (1 : Matrix ι ι ℝ)
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, trace_one] at h
  have hdpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm1 : ‖(1 : Matrix ι ι ℝ)‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_mul_self_of_isSymm isSymm_one, Matrix.one_mul, trace_one]
  rw [h, hnorm1]
  field_simp [hdpos.ne', show (Fintype.card ι : ℝ) + 1 ≠ 0 by positivity]

/-- Guarded relative Soize dispersion identity:
`E[‖Qᵀ T Q - Qᵀ Q‖²] / ‖Qᵀ Q‖² = (δT² / (n + 1)) * (1 + (tr(Qᵀ Q))² / tr((Qᵀ Q)²))`. -/
theorem integral_frobenius_norm_sq_transpose_mul_mul_sub_div {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι]
    {T : Ω → Matrix ι ι ℝ} (hsym : ∀ᵐ ω ∂μ, (T ω).IsSymm)
    (hL2 : ∀ i j, MemLp (fun ω ↦ T ω i j) 2 μ) {δT : ℝ}
    (hcov : ∀ i j k l : ι,
      ∫ ω, (T ω - 1) i j * (T ω - 1) k l ∂μ =
        (δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) *
          ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
            (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)))
    (Q : Matrix ι ι ℝ) (hpos : 0 < ((Qᵀ * Q) * (Qᵀ * Q)).trace) :
    (∫ ω, ‖Qᵀ * T ω * Q - Qᵀ * Q‖ ^ 2 ∂μ) / ‖Qᵀ * Q‖ ^ 2 =
      (δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) *
        (1 + (Qᵀ * Q).trace ^ 2 / ((Qᵀ * Q) * (Qᵀ * Q)).trace) := by
  rw [integral_frobenius_norm_sq_transpose_mul_mul_sub hsym hL2 hcov Q,
    frobenius_norm_sq_transpose_mul_self Q]
  field_simp [hpos.ne']
  ring

/-- Cholesky relative Soize dispersion identity for any positive-definite mean matrix `Cbar` on
a nonempty linearly ordered finite index set, using `hC.choleskyUpper`. -/
theorem integral_frobenius_norm_sq_choleskyUpper_sub_div {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [LinearOrder ι] [Fintype ι] [Nonempty ι]
    {T : Ω → Matrix ι ι ℝ} (hsym : ∀ᵐ ω ∂μ, (T ω).IsSymm)
    (hL2 : ∀ i j, MemLp (fun ω ↦ T ω i j) 2 μ) {δT : ℝ}
    (hcov : ∀ i j k l : ι,
      ∫ ω, (T ω - 1) i j * (T ω - 1) k l ∂μ =
        (δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) *
          ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
            (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)))
    {Cbar : Matrix ι ι ℝ} (hC : Cbar.PosDef) :
    (∫ ω, ‖hC.choleskyUpperᵀ * T ω * hC.choleskyUpper - Cbar‖ ^ 2 ∂μ) / ‖Cbar‖ ^ 2 =
      (δT ^ 2 / ((Fintype.card ι : ℝ) + 1)) * (1 + Cbar.trace ^ 2 / (Cbar * Cbar).trace) := by
  have hpos : 0 < ((hC.choleskyUpperᵀ * hC.choleskyUpper) *
      (hC.choleskyUpperᵀ * hC.choleskyUpper)).trace := by
    rw [hC.transpose_choleskyUpper_mul_self]
    exact hC.trace_mul_self_pos
  simpa only [hC.transpose_choleskyUpper_mul_self] using
    integral_frobenius_norm_sq_transpose_mul_mul_sub_div hsym hL2 hcov hC.choleskyUpper hpos

end SoizeProbabilistic

/-! ### Universal Positive-Definite Trace-Square Inequality -/

section PosDefTraceInequality

/-- **Universal strict trace-square inequality**: for every positive-definite real matrix `Cbar`
of dimension `≥ 2`, `(Cbar * Cbar).trace < Cbar.trace ^ 2`. -/
theorem PosDef.trace_mul_self_lt_trace_sq {ι : Type*} [Fintype ι]
    {Cbar : Matrix ι ι ℝ} (hC : Cbar.PosDef) (hcard : 2 ≤ Fintype.card ι) :
    (Cbar * Cbar).trace < Cbar.trace ^ 2 := by
  classical
  obtain ⟨Q, d, hd, hCeq⟩ := hC.exists_orthogonal_mul_diagonal_mul_transpose
  let Q₀ : Matrix ι ι ℝ := Q
  have hQl : Q₀ᵀ * Q₀ = 1 := by
    simpa only [Q₀, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      ((mem_orthogonalGroup_iff' _ _).mp Q.property)
  have hC_tr : Cbar.trace = ∑ i : ι, d i := by
    calc Cbar.trace
        = (Q₀ * (diagonal d * Q₀ᵀ)).trace := by rw [hCeq, Matrix.mul_assoc]
      _ = ((diagonal d * Q₀ᵀ) * Q₀).trace := Matrix.trace_mul_comm _ _
      _ = (diagonal d * (Q₀ᵀ * Q₀)).trace := by rw [Matrix.mul_assoc]
      _ = ∑ i : ι, d i := by rw [hQl, Matrix.mul_one, trace_diagonal]
  have hCC_eq : Cbar * Cbar = Q₀ * diagonal (fun i ↦ d i ^ 2) * Q₀ᵀ := by
    calc Cbar * Cbar
        = Q₀ * (diagonal d * (Q₀ᵀ * Q₀) * diagonal d) * Q₀ᵀ := by
          rw [hCeq]; simp only [Q₀, Matrix.mul_assoc]
      _ = Q₀ * (diagonal d * diagonal d) * Q₀ᵀ := by
          rw [hQl, Matrix.mul_one]
      _ = Q₀ * diagonal (fun i ↦ d i ^ 2) * Q₀ᵀ := by
          rw [diagonal_mul_diagonal]
          simp only [sq]
  have hCC_tr : (Cbar * Cbar).trace = ∑ i : ι, d i ^ 2 := by
    calc (Cbar * Cbar).trace
        = (Q₀ * (diagonal (fun i ↦ d i ^ 2) * Q₀ᵀ)).trace := by rw [hCC_eq, Matrix.mul_assoc]
      _ = ((diagonal (fun i ↦ d i ^ 2) * Q₀ᵀ) * Q₀).trace := Matrix.trace_mul_comm _ _
      _ = (diagonal (fun i ↦ d i ^ 2) * (Q₀ᵀ * Q₀)).trace := by rw [Matrix.mul_assoc]
      _ = ∑ i : ι, d i ^ 2 := by rw [hQl, Matrix.mul_one, trace_diagonal]
  rw [hC_tr, hCC_tr]
  obtain ⟨i₀, j₀, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  have hsq : (∑ i : ι, d i) ^ 2 =
      (∑ i : ι, d i ^ 2) + ∑ i : ι, ∑ j : ι, (if i = j then (0 : ℝ) else d i * d j) := by
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ i : ι,
        d i * ∑ j : ι, d j = d i ^ 2 + ∑ j : ι, (if i = j then (0 : ℝ) else d i * d j) := by
      intro i
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp [(Finset.mem_erase.mp hj).1.symm]
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hpos_cross : 0 < ∑ i : ι, ∑ j : ι, (if i = j then (0 : ℝ) else d i * d j) := by
    have hnn : ∀ i j : ι, 0 ≤ if i = j then (0 : ℝ) else d i * d j := fun i j ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hd i).le (hd j).le
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j) ?_
    refine ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ hnn i₀ j) ?_⟩
    exact ⟨j₀, Finset.mem_univ j₀, by simp [hij, mul_pos (hd i₀) (hd j₀)]⟩
  linarith

/-- For every positive-definite real matrix `Cbar` of dimension `≥ 2`,
`2 < 1 + Cbar.trace ^ 2 / (Cbar * Cbar).trace`. -/
theorem PosDef.two_lt_one_add_trace_sq_div_trace_mul_self {ι : Type*} [Fintype ι]
    {Cbar : Matrix ι ι ℝ} (hC : Cbar.PosDef) (hcard : 2 ≤ Fintype.card ι) :
    2 < 1 + Cbar.trace ^ 2 / (Cbar * Cbar).trace := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hpos : 0 < (Cbar * Cbar).trace := hC.trace_mul_self_pos
  have hlt : 1 < Cbar.trace ^ 2 / (Cbar * Cbar).trace :=
    (one_lt_div hpos).mpr (hC.trace_mul_self_lt_trace_sq hcard)
  linarith

/-- For a positive-definite real matrix on a nonempty index set, the degenerate ratio
`1 + Cbar.trace ^ 2 / Cbar.trace ^ 2` simplifies identically to `2`. -/
theorem PosDef.one_add_trace_sq_div_trace_sq_eq_two {ι : Type*} [Fintype ι] [Nonempty ι]
    {Cbar : Matrix ι ι ℝ} (hC : Cbar.PosDef) :
    1 + Cbar.trace ^ 2 / Cbar.trace ^ 2 = 2 := by
  have htr : Cbar.trace ≠ 0 := hC.trace_pos.ne'
  rw [div_self (pow_ne_zero 2 htr)]
  norm_num

/-- For every positive-definite real matrix `Cbar` of dimension `≥ 2`, replacing
`(Cbar * Cbar).trace` by `Cbar.trace ^ 2` in the Soize dispersion denominator strictly
underestimates the dispersion factor:
`1 + Cbar.trace ^ 2 / Cbar.trace ^ 2 < 1 + Cbar.trace ^ 2 / (Cbar * Cbar).trace`. -/
theorem PosDef.one_add_trace_sq_div_trace_sq_lt {ι : Type*} [Fintype ι]
    {Cbar : Matrix ι ι ℝ} (hC : Cbar.PosDef) (hcard : 2 ≤ Fintype.card ι) :
    1 + Cbar.trace ^ 2 / Cbar.trace ^ 2 < 1 + Cbar.trace ^ 2 / (Cbar * Cbar).trace := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [hC.one_add_trace_sq_div_trace_sq_eq_two]
  exact hC.two_lt_one_add_trace_sq_div_trace_mul_self hcard

/-- Sharpness at dimension `1`: for `1 × 1` matrices, `(Cbar * Cbar).trace = Cbar.trace ^ 2`. -/
theorem trace_mul_self_eq_trace_sq_fin_one (Cbar : Matrix (Fin 1) (Fin 1) ℝ) :
    (Cbar * Cbar).trace = Cbar.trace ^ 2 := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_one, sq]

end PosDefTraceInequality

/-! ### Finite-Probability Positive-Definite Soize Dispersion Witness -/

section Witnesses

private lemma sum_fin_ten (f : Fin 10 → ℝ) :
    ∑ ω : Fin 10, f ω =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = _
  ring

private lemma posDef_twoByTwo_of_entries {M : Matrix (Fin 2) (Fin 2) ℝ} (hsym : M.IsSymm)
    (ha : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr hsym) fun x hx ↦ ?_
  set a := M 0 0; set b := M 1 1; set c := M 0 1
  have h10 : M 1 0 = c := hsym.apply 0 1
  have hquad : a * (star x ⬝ᵥ (M *ᵥ x)) =
      (a * x 0 + c * x 1) ^ 2 + (a * b - c ^ 2) * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, h10]; ring
  have hpos_rhs : 0 < (a * x 0 + c * x 1) ^ 2 + (a * b - c ^ 2) * x 1 ^ 2 := by
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]; positivity
    · have h1 : 0 < (a * b - c ^ 2) * x 1 ^ 2 := by positivity
      linarith [sq_nonneg (a * x 0 + c * x 1)]
  nlinarith

private noncomputable def soizeB0 : Matrix (Fin 2) (Fin 2) ℝ := of ![![1 / 2, 0], ![0, 0]]

private noncomputable def soizeB1 : Matrix (Fin 2) (Fin 2) ℝ := of ![![0, 0], ![0, 1 / 2]]

private noncomputable def soizeB2 : Matrix (Fin 2) (Fin 2) ℝ :=
  of ![![0, 1 / 2], ![1 / 2, 0]]

private noncomputable def soizeT0p : Matrix (Fin 2) (Fin 2) ℝ := of ![![3 / 2, 0], ![0, 1]]

private noncomputable def soizeT0m : Matrix (Fin 2) (Fin 2) ℝ := of ![![1 / 2, 0], ![0, 1]]

private noncomputable def soizeT1p : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 0], ![0, 3 / 2]]

private noncomputable def soizeT1m : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 0], ![0, 1 / 2]]

private noncomputable def soizeT2p : Matrix (Fin 2) (Fin 2) ℝ :=
  of ![![1, 1 / 2], ![1 / 2, 1]]

private noncomputable def soizeT2m : Matrix (Fin 2) (Fin 2) ℝ :=
  of ![![1, -(1 / 2)], ![-(1 / 2), 1]]

private noncomputable def soizeDelta : Fin 10 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![soizeB0, -soizeB0, soizeB0, -soizeB0, soizeB1, -soizeB1, soizeB1, -soizeB1,
    soizeB2, -soizeB2]

private noncomputable def soizeT : Fin 10 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![soizeT0p, soizeT0m, soizeT0p, soizeT0m, soizeT1p, soizeT1m, soizeT1p, soizeT1m,
    soizeT2p, soizeT2m]

private lemma posDef_twoByTwo_explicit (a b c : ℝ) (ha : 0 < a) (hdet : 0 < a * b - c ^ 2) :
    (of ![![a, c], ![c, b]] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine posDef_twoByTwo_of_entries ?_ ha hdet
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma soizeT_posDef (ω : Fin 10) : (soizeT ω).PosDef := by
  have h0p : soizeT0p.PosDef := posDef_twoByTwo_explicit (3 / 2) 1 0 (by norm_num) (by norm_num)
  have h0m : soizeT0m.PosDef := posDef_twoByTwo_explicit (1 / 2) 1 0 (by norm_num) (by norm_num)
  have h1p : soizeT1p.PosDef := posDef_twoByTwo_explicit 1 (3 / 2) 0 (by norm_num) (by norm_num)
  have h1m : soizeT1m.PosDef := posDef_twoByTwo_explicit 1 (1 / 2) 0 (by norm_num) (by norm_num)
  have h2p : soizeT2p.PosDef := posDef_twoByTwo_explicit 1 1 (1 / 2) (by norm_num) (by norm_num)
  have h2m : soizeT2m.PosDef :=
    posDef_twoByTwo_explicit 1 1 (-(1 / 2)) (by norm_num) (by norm_num)
  fin_cases ω <;>
    first | exact h0p | exact h0m | exact h1p | exact h1m | exact h2p | exact h2m

private lemma soizeT_sub_one (ω : Fin 10) : soizeT ω - 1 = soizeDelta ω := by
  have h0p : soizeT0p - 1 = soizeB0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [soizeT0p, soizeB0]; norm_num
  have h0m : soizeT0m - 1 = -soizeB0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [soizeT0m, soizeB0]; norm_num
  have h1p : soizeT1p - 1 = soizeB1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [soizeT1p, soizeB1]; norm_num
  have h1m : soizeT1m - 1 = -soizeB1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [soizeT1m, soizeB1]; norm_num
  have h2p : soizeT2p - 1 = soizeB2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [soizeT2p, soizeB2]
  have h2m : soizeT2m - 1 = -soizeB2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [soizeT2m, soizeB2]
  fin_cases ω <;>
    first | exact h0p | exact h0m | exact h1p | exact h1m | exact h2p | exact h2m

private lemma soizeDelta_sum (i j : Fin 2) : ∑ ω : Fin 10, soizeDelta ω i j = 0 := by
  rw [sum_fin_ten]
  change soizeB0 i j + (-soizeB0) i j + soizeB0 i j + (-soizeB0) i j +
    soizeB1 i j + (-soizeB1) i j + soizeB1 i j + (-soizeB1) i j +
    soizeB2 i j + (-soizeB2) i j = 0
  simp only [Matrix.neg_apply]; ring

private lemma soizeDelta_cov_sum (i j k l : Fin 2) :
    ∑ ω : Fin 10, soizeDelta ω i j * soizeDelta ω k l =
      (1 / 2 : ℝ) * ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
        (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) := by
  have hred : ∑ ω : Fin 10, soizeDelta ω i j * soizeDelta ω k l =
      4 * (soizeB0 i j * soizeB0 k l) + 4 * (soizeB1 i j * soizeB1 k l) +
        2 * (soizeB2 i j * soizeB2 k l) := by
    rw [sum_fin_ten]
    change soizeB0 i j * soizeB0 k l + (-soizeB0) i j * (-soizeB0) k l +
      soizeB0 i j * soizeB0 k l + (-soizeB0) i j * (-soizeB0) k l +
      soizeB1 i j * soizeB1 k l + (-soizeB1) i j * (-soizeB1) k l +
      soizeB1 i j * soizeB1 k l + (-soizeB1) i j * (-soizeB1) k l +
      soizeB2 i j * soizeB2 k l + (-soizeB2) i j * (-soizeB2) k l = _
    simp only [Matrix.neg_apply]; ring
  rw [hred]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [soizeB0, soizeB1, soizeB2] <;> norm_num

/-- Explicit `Fin 2` non-vacuity witness for the Soize random matrix dispersion theorem:
constructs a genuine probability measure on `Fin 10` and a symmetric strictly positive-definite
`2 × 2` random matrix `T` with unit mean and exact isotropic covariance (`δT² = 3 / 20`),
verifying both `(Qᵀ * T ω * Q).PosDef` everywhere and strict underestimation
`2 < 1 + tr(C̄)² / tr(C̄²) = 14 / 5` on `C̄ = diag(2, 1)`. -/
theorem exists_soize_posDef_dispersion_witness_fin_two :
    ∃ (μ : Measure (Fin 10)) (_ : IsProbabilityMeasure μ)
      (T : Fin 10 → Matrix (Fin 2) (Fin 2) ℝ) (Cbar : Matrix (Fin 2) (Fin 2) ℝ) (δT : ℝ),
      (∀ ω, (T ω).PosDef) ∧
      Cbar.PosDef ∧
      0 < δT ∧
      (∀ i j, ∫ ω, T ω i j ∂μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      (∀ i j k l, ∫ ω, (T ω - 1) i j * (T ω - 1) k l ∂μ =
        (δT ^ 2 / 3) * ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
          (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0))) ∧
      (∀ (hC : Cbar.PosDef),
        (∫ ω, ‖hC.choleskyUpperᵀ * T ω * hC.choleskyUpper - Cbar‖ ^ 2 ∂μ) / ‖Cbar‖ ^ 2 =
          (δT ^ 2 / 3) * (1 + Cbar.trace ^ 2 / (Cbar * Cbar).trace)) ∧
      1 + Cbar.trace ^ 2 / Cbar.trace ^ 2 < 1 + Cbar.trace ^ 2 / (Cbar * Cbar).trace := by
  let μ : Measure (Fin 10) := ((10 : ℝ≥0∞)⁻¹) • Measure.count
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, ENNReal.inv_mul_cancel]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let Cbar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let δT : ℝ := Real.sqrt (3 / 20)
  have hL2_fn : ∀ f : Fin 10 → ℝ, MemLp f 2 μ := fun f ↦
    MemLp.of_bound
      (Measurable.aestronglyMeasurable (measurable_of_countable _))
      (Finset.univ.sup' Finset.univ_nonempty fun x ↦ ‖f x‖)
      (ae_of_all _ fun ω ↦ Finset.le_sup' (fun x ↦ ‖f x‖) (Finset.mem_univ ω))
  have hint_eq : ∀ f : Fin 10 → ℝ, ∫ ω, f ω ∂μ = (10 : ℝ)⁻¹ * ∑ ω : Fin 10, f ω := fun f ↦ by
    simp only [μ, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, smul_eq_mul, integral_count]
  have hTpos : ∀ ω : Fin 10, (soizeT ω).PosDef := soizeT_posDef
  have hCsym : Cbar.IsSymm := isSymm_diagonal ![2, 1]
  have hCpos : Cbar.PosDef :=
    posDef_twoByTwo_of_entries hCsym (by norm_num [Cbar]) (by norm_num [Cbar])
  have hδpos : 0 < δT := Real.sqrt_pos.mpr (by norm_num)
  have hmean : ∀ i j, ∫ ω, soizeT ω i j ∂μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    rw [hint_eq]
    have hsumT : ∑ ω : Fin 10, soizeT ω i j =
        ∑ ω : Fin 10, ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j + soizeDelta ω i j) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← soizeT_sub_one ω]
      simp only [Matrix.sub_apply]
      ring
    rw [hsumT, Finset.sum_add_distrib, soizeDelta_sum i j, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcov : ∀ i j k l : Fin 2,
      ∫ ω, (soizeT ω - 1) i j * (soizeT ω - 1) k l ∂μ =
        (δT ^ 2 / 3) * ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
          (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) := by
    intro i j k l
    have hδsq : δT ^ 2 = 3 / 20 := Real.sq_sqrt (by norm_num)
    rw [hint_eq, hδsq]
    simp_rw [soizeT_sub_one, soizeDelta_cov_sum i j k l]
    ring
  have hsym_ae : ∀ᵐ ω ∂μ, (soizeT ω).IsSymm :=
    ae_of_all _ fun ω ↦ (hTpos ω).isHermitian.eq
  have hL2 : ∀ i j, MemLp (fun ω ↦ soizeT ω i j) 2 μ := fun i j ↦ hL2_fn _
  have hcov' : ∀ i j k l : Fin 2,
      ∫ ω, (soizeT ω - 1) i j * (soizeT ω - 1) k l ∂μ =
        (δT ^ 2 / ((Fintype.card (Fin 2) : ℝ) + 1)) *
          ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
            (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) := by
    intro i j k l
    simpa only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using
      hcov i j k l
  refine ⟨μ, hprob, soizeT, Cbar, δT, hTpos, hCpos, hδpos, hmean, hcov, ?_, ?_⟩
  · intro hC
    simpa only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using
      integral_frobenius_norm_sq_choleskyUpper_sub_div hsym_ae hL2 hcov' hC
  · exact PosDef.one_add_trace_sq_div_trace_sq_lt hCpos (by decide)

end Witnesses

end Matrix
