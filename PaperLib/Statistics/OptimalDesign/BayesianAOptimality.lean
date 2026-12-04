module

public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.LinearAlgebra.Matrix.SpectralPart
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Inversion Calculus and Bayesian $A$-Optimal Experimental Design

This module develops matrix inversion calculus on the positive-definite cone and the theory of
Bayesian $A$-optimal approximate experimental designs:

1. **Matrix inversion calculus and Loewner convexity**:
   Strict trace monotonicity for positive-definite weight matrices, strict Loewner convexity of
   matrix inversion on the positive-definite cone, algebraic first-order tangent inequality and
   directional derivative of $A \mapsto \mathrm{tr}(W A^{-1})$, the Loewner resolvent submodularity
   bound $P^{-1} - (P + M)^{-1} \preceq P^{-1} M P^{-1}$, and exact Sherman–Morrison rank-one
   posterior covariance and trace/log-det gains.
2. **Bayesian $A$-optimality and Kiefer–Wolfowitz equivalence**:
   `ProbabilityTheory.bayesInfoMatrix`, `ProbabilityTheory.bayesACriterion`, and
   `ProbabilityTheory.IsBayesianAOptimal` for discrete designs, with unconditional positive
   definiteness, the directional-derivative equivalence theorem, uniqueness of the optimal
   information matrix under `W.PosDef`, existence on compact spaces without spanning hypotheses, and
   nontrivial `Fin 2` witnesses separating Bayesian $A$-optimality from frequentist $D$-optimality.

## Main declarations

* `Matrix.trace_mul_lt_of_lt`, `Matrix.PosDef.trace_mul_inv_le_of_le`,
  `Matrix.PosDef.inv_one_sub_smul_add_smul_ne`, `Matrix.PosDef.strictConvexOn_trace_mul_inv`,
  `Matrix.PosDef.trace_mul_inv_tangent_le`, `Matrix.PosDef.hasDerivAt_trace_mul_inv_segment`,
  `Matrix.PosDef.inv_sub_add_inv_le`, `Matrix.PosDef.trace_mul_inv_sub_add_inv_le`.
* `ProbabilityTheory.inv_add_smul_elemInfoMatrix`,
  `ProbabilityTheory.trace_mul_inv_sub_add_smul_elemInfoMatrix`,
  `ProbabilityTheory.log_det_add_smul_elemInfoMatrix_sub`.
* `ProbabilityTheory.bayesInfoMatrix`, `ProbabilityTheory.bayesACriterion`,
  `ProbabilityTheory.IsBayesianAOptimal`,
  `ProbabilityTheory.isBayesianAOptimal_iff_quadForm_le_trace`,
  `ProbabilityTheory.isBayesianAOptimal_one_iff_quadForm_le_trace`,
  `ProbabilityTheory.IsBayesianAOptimal.infoMatrix_eq`,
  `ProbabilityTheory.exists_isBayesianAOptimal_of_compact`,
  `ProbabilityTheory.exists_isBayesianAOptimal_witnesses`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Real

/-! ### 1. Matrix Inversion Calculus, Loewner Strict Convexity, and Rank-One Gain -/

namespace Matrix

section TraceMonotonicity

variable {ι : Type*} [Fintype ι]

private lemma trace_mul_le_of_le {W A B : Matrix ι ι ℝ} (hW : W.PosSemidef) (hAB : A ≤ B) :
    (W * A).trace ≤ (W * B).trace := by
  have hnonneg : 0 ≤ (W * (B - A)).trace :=
    Matrix.trace_mul_nonneg_of_posSemidef hW (Matrix.le_iff.mp hAB)
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg] at hnonneg
  exact hnonneg

/-- Strict trace monotonicity: for a positive-definite real weight matrix `W` and `A ≤ B` with
`A ≠ B`, `trace (W * A) < trace (W * B)`. -/
theorem trace_mul_lt_of_lt {W A B : Matrix ι ι ℝ} (hW : W.PosDef) (hAB : A ≤ B) (hne : A ≠ B) :
    (W * A).trace < (W * B).trace := by
  classical
  have hle := trace_mul_le_of_le hW.posSemidef hAB
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hD : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hR_psd : (CFC.sqrt W).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W)
  have hR_sq : CFC.sqrt W * CFC.sqrt W = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hS_psd : (CFC.sqrt W * (B - A) * CFC.sqrt W).PosSemidef := by
    have hsymm : (CFC.sqrt W)ᴴ = CFC.sqrt W := hR_psd.isHermitian.eq
    simpa only [hsymm] using hD.conjTranspose_mul_mul_same (CFC.sqrt W)
  have htr0 : (CFC.sqrt W * (B - A) * CFC.sqrt W).trace = 0 := by
    rw [Matrix.trace_mul_comm (CFC.sqrt W * (B - A)) (CFC.sqrt W), ← Matrix.mul_assoc, hR_sq,
      Matrix.mul_sub, Matrix.trace_sub, ← heq, sub_self]
  have hS0 : CFC.sqrt W * (B - A) * CFC.sqrt W = 0 := hS_psd.trace_eq_zero_iff.mp htr0
  have hR_unit : IsUnit (CFC.sqrt W) := by
    have hdet : (CFC.sqrt W).det ^ 2 = W.det := by rw [sq, ← Matrix.det_mul, hR_sq]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hdet; exact hW.det_pos.ne' hdet.symm
  obtain ⟨u, hu⟩ := hR_unit
  have hBsubA : B - A = 0 := by
    have h1 := congrArg (fun M ↦ (u⁻¹ : Matrix ι ι ℝ) * M * (u⁻¹ : Matrix ι ι ℝ)) hS0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    rw [← hu] at h1
    calc B - A = (u⁻¹ : Matrix ι ι ℝ) * (u : Matrix ι ι ℝ) * (B - A) *
          ((u : Matrix ι ι ℝ) * (u⁻¹ : Matrix ι ι ℝ)) := by simp
      _ = (u⁻¹ : Matrix ι ι ℝ) * ((u : Matrix ι ι ℝ) * (B - A) * (u : Matrix ι ι ℝ)) *
            (u⁻¹ : Matrix ι ι ℝ) := by simp only [Matrix.mul_assoc]
      _ = 0 := h1
  exact (sub_eq_zero.mp hBsubA).symm

end TraceMonotonicity

namespace PosDef

section InversionConvexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Monotonicity of weighted inverse trace under Loewner order: if `A.PosDef`, `W.PosSemidef`,
and `A ≤ B`, then `trace (W * B⁻¹) ≤ trace (W * A⁻¹)`. -/
theorem trace_mul_inv_le_of_le {W A B : Matrix ι ι ℝ} (hA : A.PosDef) (hW : W.PosSemidef)
    (hAB : A ≤ B) : (W * B⁻¹).trace ≤ (W * A⁻¹).trace :=
  Matrix.trace_mul_le_of_le hW (hA.inv_le_inv hAB)

/-- Strict inequality in Loewner convexity of matrix inversion: for distinct positive-definite real
matrices `A ≠ B` and `t ∈ (0, 1)`, `((1 - t) • A + t • B)⁻¹ ≠ (1 - t) • A⁻¹ + t • B⁻¹`. -/
theorem inv_one_sub_smul_add_smul_ne {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hne : A ≠ B) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 - t) • A + t • B)⁻¹ ≠ (1 - t) • A⁻¹ + t • B⁻¹ := by
  intro heq
  have ht_pos : 0 < t := ht.1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hM : ((1 - t) • A + t • B).PosDef := (hA.smul h1t_pos).add (hB.smul ht_pos)
  have hmul : ((1 - t) • A + t • B) * ((1 - t) • A⁻¹ + t • B⁻¹) = 1 := by
    rw [← heq]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hBB : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)
  have hAA' : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hBB' : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)
  have h1 : (1 : Matrix ι ι ℝ) =
      ((1 - t) ^ 2 + t ^ 2) • (1 : Matrix ι ι ℝ) + (t * (1 - t)) • (A * B⁻¹ + B * A⁻¹) := by
    calc (1 : Matrix ι ι ℝ)
        = ((1 - t) • A + t • B) * ((1 - t) • A⁻¹ + t • B⁻¹) := hmul.symm
      _ = ((1 - t) • A) * ((1 - t) • A⁻¹) + ((1 - t) • A) * (t • B⁻¹) +
            ((t • B) * ((1 - t) • A⁻¹) + (t • B) * (t • B⁻¹)) := by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = ((1 - t) ^ 2 + t ^ 2) • (1 : Matrix ι ι ℝ) + (t * (1 - t)) • (A * B⁻¹ + B * A⁻¹) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, hAA, hBB]
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
  have h2 : (1 : Matrix ι ι ℝ) - ((1 - t) ^ 2 + t ^ 2) • (1 : Matrix ι ι ℝ) =
      (t * (1 - t)) • ((2 : ℝ) • (1 : Matrix ι ι ℝ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hexp : (t * (1 - t)) • (A * B⁻¹ + B * A⁻¹ - (2 : ℝ) • (1 : Matrix ι ι ℝ)) = 0 := by
    rw [smul_sub, ← h2]
    have hdiff : (t * (1 - t)) • (A * B⁻¹ + B * A⁻¹) =
        (1 : Matrix ι ι ℝ) - ((1 - t) ^ 2 + t ^ 2) • (1 : Matrix ι ι ℝ) :=
      eq_sub_of_add_eq' h1.symm
    rw [hdiff, sub_self]
  have hAB_eq : A * B⁻¹ + B * A⁻¹ - (2 : ℝ) • (1 : Matrix ι ι ℝ) = 0 :=
    (smul_eq_zero.mp hexp).resolve_left (mul_pos ht_pos h1t_pos).ne'
  let K : Matrix ι ι ℝ := (A - B) * B⁻¹ * (A - B)
  have hKA_id : K * A⁻¹ = A * B⁻¹ + B * A⁻¹ - (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
    calc K * A⁻¹
        = (A * B⁻¹ - B * B⁻¹) * (A * A⁻¹ - B * A⁻¹) := by
            simp only [K, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = (A * B⁻¹ - 1) * (1 - B * A⁻¹) := by rw [hBB, hAA]
      _ = A * B⁻¹ - A * (B⁻¹ * B) * A⁻¹ - 1 + B * A⁻¹ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]
            abel
      _ = A * B⁻¹ + B * A⁻¹ - (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
            rw [hBB', Matrix.mul_one, hAA, two_smul]; abel
  have hKA0 : K * A⁻¹ = 0 := hKA_id.trans hAB_eq
  have hK0 : K = 0 := by
    calc K = K * (A⁻¹ * A) := by rw [hAA', Matrix.mul_one]
      _ = (K * A⁻¹) * A := (Matrix.mul_assoc K A⁻¹ A).symm
      _ = 0 := by rw [hKA0, Matrix.zero_mul]
  have hmulVec0 : ∀ v : ι → ℝ, (A - B) *ᵥ v = 0 := fun v ↦ by
    by_contra hv
    have hpos : 0 < ((A - B) *ᵥ v) ⬝ᵥ (B⁻¹ *ᵥ ((A - B) *ᵥ v)) :=
      hB.inv.dotProduct_mulVec_pos hv
    have hsym : (A - B)ᵀ = A - B := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA.isHermitian.sub hB.isHermitian).eq
    have hzero : ((A - B) *ᵥ v) ⬝ᵥ (B⁻¹ *ᵥ ((A - B) *ᵥ v)) = 0 := by
      calc ((A - B) *ᵥ v) ⬝ᵥ (B⁻¹ *ᵥ ((A - B) *ᵥ v))
          = ((A - B)ᵀ *ᵥ v) ⬝ᵥ (B⁻¹ *ᵥ ((A - B) *ᵥ v)) := by rw [hsym]
        _ = (v ᵥ* (A - B)) ⬝ᵥ (B⁻¹ *ᵥ ((A - B) *ᵥ v)) := by rw [Matrix.mulVec_transpose]
        _ = v ⬝ᵥ ((A - B) *ᵥ (B⁻¹ *ᵥ ((A - B) *ᵥ v))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = v ⬝ᵥ (K *ᵥ v) := by
              simp only [K, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hK0, Matrix.zero_mulVec, dotProduct_zero]
    linarith
  apply hne
  exact sub_eq_zero.mp <| Matrix.ext fun i j ↦ by
    have := congrFun (hmulVec0 (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this

/-- Convexity of weighted inverse trace `A ↦ trace (W * A⁻¹)` on `{A | A.PosDef}` for any
positive-semidefinite weight matrix `W`. -/
theorem convexOn_trace_mul_inv {W : Matrix ι ι ℝ} (hW : W.PosSemidef) :
    ConvexOn ℝ {A : Matrix ι ι ℝ | A.PosDef} (fun A ↦ (W * A⁻¹).trace) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have hinv := hA.inv_one_sub_smul_add_smul_le hB ⟨hb, by linarith⟩
  have htr := Matrix.trace_mul_le_of_le hW hinv
  simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    using htr

/-- **Strict convexity of weighted inverse trace** `A ↦ trace (W * A⁻¹)` on `{A | A.PosDef}` for
any positive-definite weight matrix `W`. -/
theorem strictConvexOn_trace_mul_inv {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    StrictConvexOn ℝ {A : Matrix ι ι ℝ | A.PosDef} (fun A ↦ (W * A⁻¹).trace) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB hne a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have hinv := hA.inv_one_sub_smul_add_smul_le hB ⟨hb.le, by linarith⟩
  have hne_inv := hA.inv_one_sub_smul_add_smul_ne hB hne ⟨hb, by linarith⟩
  have htr := Matrix.trace_mul_lt_of_lt hW hinv hne_inv
  simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    using htr

/-- Pure algebraic second-order remainder identity for matrix inversion:
`B⁻¹ - A⁻¹ + A⁻¹ * (B - A) * A⁻¹ = (A⁻¹ - B⁻¹) * B * (A⁻¹ - B⁻¹)` is positive semidefinite. -/
theorem inv_sub_inv_add_tangent_posSemidef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (B⁻¹ - A⁻¹ + A⁻¹ * (B - A) * A⁻¹).PosSemidef := by
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hBB : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)
  have hBB' : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)
  have hid : B⁻¹ - A⁻¹ + A⁻¹ * (B - A) * A⁻¹ = (A⁻¹ - B⁻¹) * B * (A⁻¹ - B⁻¹) := by
    calc B⁻¹ - A⁻¹ + A⁻¹ * (B - A) * A⁻¹
        = B⁻¹ - A⁻¹ + A⁻¹ * B * A⁻¹ - A⁻¹ * (A * A⁻¹) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = A⁻¹ * B * A⁻¹ - A⁻¹ * (B * B⁻¹) - A⁻¹ + B⁻¹ := by
            rw [hAA, hBB, Matrix.mul_one]; abel
      _ = A⁻¹ * B * (A⁻¹ - B⁻¹) - (B⁻¹ * B) * (A⁻¹ - B⁻¹) := by
            rw [hBB']
            simp only [Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
            abel
      _ = (A⁻¹ * B - B⁻¹ * B) * (A⁻¹ - B⁻¹) := (Matrix.sub_mul _ _ _).symm
      _ = (A⁻¹ - B⁻¹) * B * (A⁻¹ - B⁻¹) := by rw [← Matrix.sub_mul]
  rw [hid]
  have hsym : (A⁻¹ - B⁻¹)ᴴ = A⁻¹ - B⁻¹ := (hA.inv.isHermitian.sub hB.inv.isHermitian).eq
  simpa only [hsym] using hB.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹)

/-- Algebraic first-order tangent lower bound for `A ↦ trace (W * A⁻¹)`:
`trace (W * A⁻¹) - trace (A⁻¹ * W * A⁻¹ * (B - A)) ≤ trace (W * B⁻¹)`. -/
theorem trace_mul_inv_tangent_le {W A B : Matrix ι ι ℝ} (hW : W.PosSemidef) (hA : A.PosDef)
    (hB : B.PosDef) :
    (W * A⁻¹).trace - (A⁻¹ * W * A⁻¹ * (B - A)).trace ≤ (W * B⁻¹).trace := by
  have htr : 0 ≤ (W * (B⁻¹ - A⁻¹ + A⁻¹ * (B - A) * A⁻¹)).trace :=
    Matrix.trace_mul_nonneg_of_posSemidef hW (inv_sub_inv_add_tangent_posSemidef hA hB)
  have hcyc : (W * (A⁻¹ * (B - A) * A⁻¹)).trace = (A⁻¹ * W * A⁻¹ * (B - A)).trace := by
    rw [show W * (A⁻¹ * (B - A) * A⁻¹) = (W * A⁻¹ * (B - A)) * A⁻¹ by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, hcyc] at htr
  linarith

/-- Directional derivative of `t ↦ trace (W * ((1 - t) • A + t • B)⁻¹)` at `t = 0` for
positive-definite `A`. -/
theorem hasDerivAt_trace_mul_inv_segment (W : Matrix ι ι ℝ) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ (W * ((1 - t) • A + t • B)⁻¹).trace)
      (-(A⁻¹ * W * A⁻¹ * (B - A)).trace) 0 := by
  let H : Matrix ι ι ℝ := B - A
  have hseg : ∀ t : ℝ, (1 - t) • A + t • B = A + t • H := fun t ↦ by dsimp only [H]; module
  simp_rw [hseg]
  rw [hasDerivAt_iff_tendsto_slope]
  have hpath_cont : Continuous (fun t : ℝ ↦ A + t • H) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hdet_cont : Continuous (fun t : ℝ ↦ (A + t • H).det) :=
    hpath_cont.matrix_det
  have hdet_ne : ∀ᶠ t : ℝ in nhds 0, (A + t • H).det ≠ 0 :=
    hdet_cont.continuousAt.eventually_ne (by simpa using hA.det_pos.ne')
  have hinv_cont : ContinuousAt (fun t : ℝ ↦ (A + t • H)⁻¹) 0 := by
    have hfun : (fun t : ℝ ↦ (A + t • H)⁻¹) =
        fun t : ℝ ↦ (A + t • H).det⁻¹ • (A + t • H).adjugate := by
      funext t; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hfun]
    exact (hdet_cont.continuousAt.inv₀ (by simpa using hA.det_pos.ne')).smul
      hpath_cont.matrix_adjugate.continuousAt
  have hlim_cont : ContinuousAt (fun M : Matrix ι ι ℝ ↦ -(W * M * H * A⁻¹).trace) A⁻¹ := by
    have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ -(W * M * H * A⁻¹).trace) := by
      have hmul : Continuous (fun M : Matrix ι ι ℝ ↦ W * M * H * A⁻¹) :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul
          continuous_const
      exact hmul.matrix_trace.neg
    exact hcont.continuousAt
  have hslope_tendsto :
      Tendsto (fun t : ℝ ↦ -(W * (A + t • H)⁻¹ * H * A⁻¹).trace) (nhdsWithin 0 {0}ᶜ)
        (nhds (-(A⁻¹ * W * A⁻¹ * H).trace)) := by
    have hlim : Tendsto (fun t : ℝ ↦ -(W * (A + t • H)⁻¹ * H * A⁻¹).trace) (nhds 0)
        (nhds (-(W * A⁻¹ * H * A⁻¹).trace)) :=
      hlim_cont.tendsto.comp (by simpa using hinv_cont.tendsto)
    have hcyc : (W * A⁻¹ * H * A⁻¹).trace = (A⁻¹ * W * A⁻¹ * H).trace := by
      rw [Matrix.trace_mul_comm (W * A⁻¹ * H) A⁻¹]; simp [Matrix.mul_assoc]
    rw [hcyc] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  refine hslope_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hdet_ne] with t ht0 htdet
  have hU_A : IsUnit A := hA.isUnit
  have hU_t : IsUnit (A + t • H) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr htdet)
  have hres : (A + t • H)⁻¹ - A⁻¹ = -(t • ((A + t • H)⁻¹ * H * A⁻¹)) := by
    calc (A + t • H)⁻¹ - A⁻¹
        = (A + t • H)⁻¹ * (A * A⁻¹) - ((A + t • H)⁻¹ * (A + t • H)) * A⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_A),
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_t),
              Matrix.mul_one, Matrix.one_mul]
      _ = (A + t • H)⁻¹ * (A - (A + t • H)) * A⁻¹ := by
            simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = (A + t • H)⁻¹ * (-(t • H)) * A⁻¹ := by congr 2; module
      _ = -(t • ((A + t • H)⁻¹ * H * A⁻¹)) := by simp
  have ht0' : t ≠ 0 := ht0
  rw [slope_def_field, sub_zero, zero_smul, add_zero, ← Matrix.trace_sub, ← Matrix.mul_sub,
    hres, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [neg_div, mul_div_cancel_left₀ _ ht0']

/-- **Loewner resolvent submodularity bound**: for every positive-definite `P` and
positive-semidefinite `M`, `P⁻¹ - (P + M)⁻¹ ≤ P⁻¹ * M * P⁻¹`. -/
theorem inv_sub_add_inv_le {P M : Matrix ι ι ℝ} (hP : P.PosDef) (hM : M.PosSemidef) :
    P⁻¹ - (P + M)⁻¹ ≤ P⁻¹ * M * P⁻¹ := by
  let R : Matrix ι ι ℝ := CFC.sqrt P
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)
  have hR_sq : R * R = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hR_pos : R.PosDef := by
    refine hR_psd.posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
    have hdet : R.det ^ 2 = P.det := by rw [sq, ← Matrix.det_mul, hR_sq]
    rw [h0, zero_pow two_ne_zero] at hdet; exact hP.det_pos.ne' hdet.symm
  have hRR : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR_pos.isUnit)
  have hRR' : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR_pos.isUnit)
  have hPinv : P⁻¹ = R⁻¹ * R⁻¹ := by rw [← hR_sq, Matrix.mul_inv_rev]
  let X : Matrix ι ι ℝ := R⁻¹ * M * R⁻¹
  have hX_psd : X.PosSemidef := by
    have hsym : (R⁻¹)ᴴ = R⁻¹ := hR_pos.inv.isHermitian.eq
    simpa only [X, hsym] using hM.conjTranspose_mul_mul_same R⁻¹
  have h1X_pos : (1 + X).PosDef := Matrix.PosDef.one.add_posSemidef hX_psd
  have hPM_eq : P + M = R * (1 + X) * R := by
    calc P + M
        = R * R + (R * R⁻¹) * M * (R⁻¹ * R) := by
            rw [hR_sq, hRR, hRR', Matrix.one_mul, Matrix.mul_one]
      _ = R * R + R * (R⁻¹ * M * R⁻¹) * R := by simp only [Matrix.mul_assoc]
      _ = R * (1 + X) * R := by simp only [X, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have hPM_inv : (P + M)⁻¹ = R⁻¹ * (1 + X)⁻¹ * R⁻¹ := by
    rw [hPM_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have h1X_mul : (1 + X) * (1 + X)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1X_pos.isUnit)
  have h1X_mul' : (1 + X)⁻¹ * (1 + X) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1X_pos.isUnit)
  have hcomm : X * (1 + X)⁻¹ = (1 + X)⁻¹ * X := by
    have h1 : (1 + X) * (X * (1 + X)⁻¹) = (1 + X) * ((1 + X)⁻¹ * X) := by
      calc (1 + X) * (X * (1 + X)⁻¹)
          = (X * (1 + X)) * (1 + X)⁻¹ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_assoc]
        _ = X := by rw [Matrix.mul_assoc, h1X_mul, Matrix.mul_one]
        _ = ((1 + X) * (1 + X)⁻¹) * X := by rw [h1X_mul, Matrix.one_mul]
        _ = (1 + X) * ((1 + X)⁻¹ * X) := Matrix.mul_assoc _ _ _
    calc X * (1 + X)⁻¹ = ((1 + X)⁻¹ * (1 + X)) * (X * (1 + X)⁻¹) := by
            rw [h1X_mul', Matrix.one_mul]
      _ = (1 + X)⁻¹ * ((1 + X) * (X * (1 + X)⁻¹)) := Matrix.mul_assoc _ _ _
      _ = (1 + X)⁻¹ * ((1 + X) * ((1 + X)⁻¹ * X)) := by rw [h1]
      _ = ((1 + X)⁻¹ * (1 + X)) * ((1 + X)⁻¹ * X) := (Matrix.mul_assoc _ _ _).symm
      _ = (1 + X)⁻¹ * X := by rw [h1X_mul', Matrix.one_mul]
  have hdiff_inner : X - (1 - (1 + X)⁻¹) = X * (1 + X)⁻¹ * X := by
    have h1 : 1 - (1 + X)⁻¹ = X * (1 + X)⁻¹ := by
      calc 1 - (1 + X)⁻¹ = (1 + X) * (1 + X)⁻¹ - (1 + X)⁻¹ := by rw [h1X_mul]
        _ = X * (1 + X)⁻¹ := by rw [Matrix.add_mul, Matrix.one_mul, add_sub_cancel_left]
    calc X - (1 - (1 + X)⁻¹) = X - X * (1 + X)⁻¹ := by rw [h1]
      _ = X * (1 - (1 + X)⁻¹) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = X * (X * (1 + X)⁻¹) := by rw [h1]
      _ = X * ((1 + X)⁻¹ * X) := by rw [hcomm]
      _ = X * (1 + X)⁻¹ * X := (Matrix.mul_assoc _ _ _).symm
  have hdiff_eq : P⁻¹ * M * P⁻¹ - (P⁻¹ - (P + M)⁻¹) =
      R⁻¹ * (X * (1 + X)⁻¹ * X) * R⁻¹ := by
    have hPMP : P⁻¹ * M * P⁻¹ = R⁻¹ * X * R⁻¹ := by
      rw [hPinv]
      calc (R⁻¹ * R⁻¹) * M * (R⁻¹ * R⁻¹) = R⁻¹ * (R⁻¹ * M * R⁻¹) * R⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = R⁻¹ * X * R⁻¹ := rfl
    have hsub : P⁻¹ - (P + M)⁻¹ = R⁻¹ * (1 - (1 + X)⁻¹) * R⁻¹ := by
      rw [hPinv, hPM_inv]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [hPMP, hsub, ← hdiff_inner]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [Matrix.le_iff, hdiff_eq]
  have hinner_psd : (X * (1 + X)⁻¹ * X).PosSemidef := by
    have hX_sym : Xᴴ = X := hX_psd.isHermitian.eq
    simpa only [hX_sym] using h1X_pos.inv.posSemidef.conjTranspose_mul_mul_same X
  have hR_sym : (R⁻¹)ᴴ = R⁻¹ := hR_pos.inv.isHermitian.eq
  simpa only [hR_sym] using hinner_psd.conjTranspose_mul_mul_same R⁻¹

/-- Trace version of the Loewner resolvent submodularity bound: for `P.PosDef`, `M.PosSemidef`,
and `W.PosSemidef`, `trace (W * P⁻¹) - trace (W * (P + M)⁻¹) ≤ trace (W * P⁻¹ * M * P⁻¹)`. -/
theorem trace_mul_inv_sub_add_inv_le {W P M : Matrix ι ι ℝ} (hW : W.PosSemidef) (hP : P.PosDef)
    (hM : M.PosSemidef) :
    (W * P⁻¹).trace - (W * (P + M)⁻¹).trace ≤ (W * P⁻¹ * M * P⁻¹).trace := by
  have htr := Matrix.trace_mul_le_of_le hW (inv_sub_add_inv_le hP hM)
  rw [Matrix.mul_sub, Matrix.trace_sub] at htr
  simpa only [Matrix.mul_assoc] using htr

end InversionConvexity

end PosDef

end Matrix

namespace ProbabilityTheory

section RankOneUpdates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive-definite Sherman–Morrison rank-one posterior covariance update:
`(P + τ • elemInfoMatrix v)⁻¹ =
  P⁻¹ - (τ / (1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v)))) • elemInfoMatrix (P⁻¹ *ᵥ v)`. -/
theorem inv_add_smul_elemInfoMatrix {P : Matrix ι ι ℝ} (hP : P.PosDef) {τ : ℝ} (hτ : 0 ≤ τ)
    (v : ι → ℝ) :
    1 ≤ 1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v)) ∧
      (P + τ • elemInfoMatrix v)⁻¹ =
        P⁻¹ - (τ / (1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v)))) • elemInfoMatrix (P⁻¹ *ᵥ v) := by
  have hq : 0 ≤ v ⬝ᵥ (P⁻¹ *ᵥ v) := by
    simpa only [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg v
  have hden1 : 1 ≤ 1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v)) := le_add_of_nonneg_right (mul_nonneg hτ hq)
  have hden0 : 1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v)) ≠ 0 := (zero_lt_one.trans_le hden1).ne'
  refine ⟨hden1, ?_⟩
  have hsm := Matrix.sherman_morrison_inv_add_smul_vecMulVec hP.isUnit τ hden0 (u := v) (v := v)
  have hsym : (P⁻¹)ᵀ = P⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.inv.isHermitian.eq
  have hvec : (v ᵥ* P⁻¹) = (P⁻¹ *ᵥ v) := by
    rw [← Matrix.mulVec_transpose, hsym]
  rw [elemInfoMatrix_def, elemInfoMatrix_def, hsm, hvec]

/-- Exact weighted trace reduction for a rank-one information update:
`trace (W * P⁻¹) - trace (W * (P + τ • elemInfoMatrix v)⁻¹) =
  τ * ((P⁻¹ *ᵥ v) ⬝ᵥ (W *ᵥ (P⁻¹ *ᵥ v))) / (1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v)))`. -/
theorem trace_mul_inv_sub_add_smul_elemInfoMatrix (W : Matrix ι ι ℝ) {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {τ : ℝ} (hτ : 0 ≤ τ) (v : ι → ℝ) :
    (W * P⁻¹).trace - (W * (P + τ • elemInfoMatrix v)⁻¹).trace =
      τ * ((P⁻¹ *ᵥ v) ⬝ᵥ (W *ᵥ (P⁻¹ *ᵥ v))) / (1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v))) := by
  obtain ⟨_, hinv⟩ := inv_add_smul_elemInfoMatrix hP hτ v
  rw [hinv, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    sub_sub_cancel, trace_mul_elemInfoMatrix]
  ring

/-- Exact log-determinant increment for a rank-one information update:
`Real.log (P + τ • elemInfoMatrix v).det - Real.log P.det =
  Real.log (1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v)))`. -/
theorem log_det_add_smul_elemInfoMatrix_sub {P : Matrix ι ι ℝ} (hP : P.PosDef) {τ : ℝ}
    (hτ : 0 ≤ τ) (v : ι → ℝ) :
    Real.log (P + τ • elemInfoMatrix v).det - Real.log P.det =
      Real.log (1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v))) := by
  have hq : 0 ≤ v ⬝ᵥ (P⁻¹ *ᵥ v) := by
    simpa only [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg v
  have hden_pos : 0 < 1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v)) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hτ hq))
  have hsmul : τ • elemInfoMatrix v = Matrix.vecMulVec (τ • v) v := by
    ext i j
    simp only [Matrix.smul_apply, elemInfoMatrix_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  have hdet : (P + τ • elemInfoMatrix v).det = P.det * (1 + τ * (v ⬝ᵥ (P⁻¹ *ᵥ v))) := by
    rw [hsmul, Matrix.det_add_vecMulVec hP.isUnit (τ • v) v, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul]
  rw [hdet, Real.log_mul hP.det_pos.ne' hden_pos.ne', add_sub_cancel_left]

end RankOneUpdates

/-! ### 2. Bayesian $A$-Optimality, Equivalence Theorem, Existence, and Witnesses -/

section BayesianAOptimality

variable {X ι : Type*}

/-- The Bayesian posterior precision (information) matrix `Λ₀ + τ • infoMatrix f ξ` combining
prior precision `Λ₀` with design Fisher information `τ • infoMatrix f ξ`. -/
def bayesInfoMatrix (Λ₀ : Matrix ι ι ℝ) (τ : ℝ) (f : X → ι → ℝ)
    (ξ : DiscreteDesign X) : Matrix ι ι ℝ :=
  Λ₀ + τ • infoMatrix f ξ

theorem bayesInfoMatrix_def (Λ₀ : Matrix ι ι ℝ) (τ : ℝ) (f : X → ι → ℝ)
    (ξ : DiscreteDesign X) :
    bayesInfoMatrix Λ₀ τ f ξ = Λ₀ + τ • infoMatrix f ξ := rfl

@[simp, grind =]
theorem bayesInfoMatrix_dirac (Λ₀ : Matrix ι ι ℝ) (τ : ℝ) (f : X → ι → ℝ) (x : X) :
    bayesInfoMatrix Λ₀ τ f (DiscreteDesign.dirac x) = Λ₀ + τ • elemInfoMatrix (f x) := by
  rw [bayesInfoMatrix_def, infoMatrix_dirac]

theorem bayesInfoMatrix_mix (Λ₀ : Matrix ι ι ℝ) (τ : ℝ) (f : X → ι → ℝ)
    (ξ₁ ξ₂ : DiscreteDesign X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bayesInfoMatrix Λ₀ τ f (DiscreteDesign.mix ξ₁ ξ₂ ht0 ht1) =
      (1 - t) • bayesInfoMatrix Λ₀ τ f ξ₁ + t • bayesInfoMatrix Λ₀ τ f ξ₂ := by
  rw [bayesInfoMatrix_def, infoMatrix_mix f ξ₁ ξ₂ ht0 ht1, bayesInfoMatrix_def,
    bayesInfoMatrix_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Unconditional positive definiteness of the Bayesian information matrix whenever `Λ₀` is
positive definite and `0 ≤ τ`. -/
theorem posDef_bayesInfoMatrix [Finite ι] {Λ₀ : Matrix ι ι ℝ} (hΛ₀ : Λ₀.PosDef) {τ : ℝ}
    (hτ : 0 ≤ τ) (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    (bayesInfoMatrix Λ₀ τ f ξ).PosDef := by
  let _ := Fintype.ofFinite ι
  rw [bayesInfoMatrix_def]
  exact hΛ₀.add_posSemidef ((infoMatrix_posSemidef f ξ).smul hτ)

/-- The weighted Bayesian $A$-optimality objective `trace (W * (bayesInfoMatrix Λ₀ τ f ξ)⁻¹)`
(specializing at `W = 1` to the posterior variance trace). -/
noncomputable def bayesACriterion [Fintype ι] [DecidableEq ι] (Λ₀ W : Matrix ι ι ℝ) (τ : ℝ)
    (f : X → ι → ℝ) (ξ : DiscreteDesign X) : ℝ :=
  (W * (bayesInfoMatrix Λ₀ τ f ξ)⁻¹).trace

theorem bayesACriterion_def [Fintype ι] [DecidableEq ι] (Λ₀ W : Matrix ι ι ℝ) (τ : ℝ)
    (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    bayesACriterion Λ₀ W τ f ξ = (W * (bayesInfoMatrix Λ₀ τ f ξ)⁻¹).trace := rfl

@[simp]
theorem bayesACriterion_one [Fintype ι] [DecidableEq ι] (Λ₀ : Matrix ι ι ℝ) (τ : ℝ)
    (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    bayesACriterion Λ₀ 1 τ f ξ = (bayesInfoMatrix Λ₀ τ f ξ)⁻¹.trace := by
  rw [bayesACriterion_def, Matrix.one_mul]

theorem bayesACriterion_nonneg [Fintype ι] [DecidableEq ι] {Λ₀ W : Matrix ι ι ℝ}
    (hΛ₀ : Λ₀.PosDef) (hW : W.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) (f : X → ι → ℝ)
    (ξ : DiscreteDesign X) :
    0 ≤ bayesACriterion Λ₀ W τ f ξ :=
  Matrix.trace_mul_nonneg_of_posSemidef hW (posDef_bayesInfoMatrix hΛ₀ hτ f ξ).inv.posSemidef

theorem bayesACriterion_le_prior [Fintype ι] [DecidableEq ι] {Λ₀ W : Matrix ι ι ℝ}
    (hΛ₀ : Λ₀.PosDef) (hW : W.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) (f : X → ι → ℝ)
    (ξ : DiscreteDesign X) :
    bayesACriterion Λ₀ W τ f ξ ≤ (W * Λ₀⁻¹).trace := by
  rw [bayesACriterion_def]
  refine hΛ₀.trace_mul_inv_le_of_le hW ?_
  rw [Matrix.le_iff, bayesInfoMatrix_def, add_sub_cancel_left]
  exact (infoMatrix_posSemidef f ξ).smul hτ

/-- A discrete design `ξ_star` is Bayesian $A$-optimal for prior precision `Λ₀`, weight `W`,
noise precision `τ`, and design map `f` if it minimizes `bayesACriterion Λ₀ W τ f` among all
discrete designs on `X`. -/
def IsBayesianAOptimal [Fintype ι] [DecidableEq ι] (Λ₀ W : Matrix ι ι ℝ) (τ : ℝ) (f : X → ι → ℝ)
    (ξ_star : DiscreteDesign X) : Prop :=
  ∀ ξ : DiscreteDesign X, bayesACriterion Λ₀ W τ f ξ_star ≤ bayesACriterion Λ₀ W τ f ξ

theorem isBayesianAOptimal_def [Fintype ι] [DecidableEq ι] (Λ₀ W : Matrix ι ι ℝ) (τ : ℝ)
    (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsBayesianAOptimal Λ₀ W τ f ξ_star ↔
      ∀ ξ : DiscreteDesign X, bayesACriterion Λ₀ W τ f ξ_star ≤ bayesACriterion Λ₀ W τ f ξ :=
  Iff.rfl

@[simp, grind =]
theorem isBayesianAOptimal_iff [Fintype ι] [DecidableEq ι] (Λ₀ W : Matrix ι ι ℝ) (τ : ℝ)
    (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsBayesianAOptimal Λ₀ W τ f ξ_star ↔
      ∀ ξ : DiscreteDesign X, bayesACriterion Λ₀ W τ f ξ_star ≤ bayesACriterion Λ₀ W τ f ξ :=
  Iff.rfl

/-- **Bayesian $A$-Optimality Equivalence Theorem**: for `Λ₀.PosDef`, `W.PosSemidef`, and `0 < τ`,
let `M_* = bayesInfoMatrix Λ₀ τ f ξ_star` and `G_* = M_*⁻¹ * W * M_*⁻¹`. A discrete design
`ξ_star` is Bayesian $A$-optimal if and only if
`f x ⬝ᵥ (G_* *ᵥ f x) ≤ trace (G_* * infoMatrix f ξ_star)` for every `x : X`. -/
theorem isBayesianAOptimal_iff_quadForm_le_trace [Fintype ι] [DecidableEq ι]
    {Λ₀ W : Matrix ι ι ℝ} (hΛ₀ : Λ₀.PosDef) (hW : W.PosSemidef) {τ : ℝ} (hτ : 0 < τ)
    (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsBayesianAOptimal Λ₀ W τ f ξ_star ↔
      let M := bayesInfoMatrix Λ₀ τ f ξ_star
      let G := M⁻¹ * W * M⁻¹
      ∀ x : X, f x ⬝ᵥ (G *ᵥ f x) ≤ (G * infoMatrix f ξ_star).trace := by
  dsimp only
  set M := bayesInfoMatrix Λ₀ τ f ξ_star
  set G := M⁻¹ * W * M⁻¹
  have hM : M.PosDef := posDef_bayesInfoMatrix hΛ₀ hτ.le f ξ_star
  constructor
  · intro hopt x
    by_contra hlt; push Not at hlt
    let B : Matrix ι ι ℝ := bayesInfoMatrix Λ₀ τ f (DiscreteDesign.dirac x)
    let g : ℝ → ℝ := fun t ↦ (W * ((1 - t) • M + t • B)⁻¹).trace
    have hderiv_at0 : HasDerivAt g (-(G * (B - M)).trace) 0 :=
      Matrix.PosDef.hasDerivAt_trace_mul_inv_segment W hM B
    have hBM : B - M = τ • (elemInfoMatrix (f x) - infoMatrix f ξ_star) := by
      simp only [B, M, bayesInfoMatrix_def]
      rw [infoMatrix_dirac]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hderiv_val : -(G * (B - M)).trace =
        τ * ((G * infoMatrix f ξ_star).trace - f x ⬝ᵥ (G *ᵥ f x)) := by
      rw [hBM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub,
        trace_mul_elemInfoMatrix]
      ring
    have hderiv_neg : -(G * (B - M)).trace < 0 := by
      rw [hderiv_val]
      exact mul_neg_of_pos_of_neg hτ (sub_neg.mpr hlt)
    have hlim : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (nhdsWithin 0 {0}ᶜ)
        (nhds (-(G * (B - M)).trace)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_at0).congr fun t ↦ by
        simp [slope_def_field, sub_zero]
    have hev_neg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (g t - g 0) / t < 0 :=
      (hlim.mono_left (nhdsWithin_mono 0 fun y hy ↦ ne_of_gt hy)).eventually
        (Iio_mem_nhds hderiv_neg)
    have hev_lt1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
      Filter.eventually_and.mpr ⟨self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)⟩
    obtain ⟨t, ht_neg_quot, ht_Ioo⟩ := (hev_neg.and hev_lt1).exists
    have hlt_g : g t < g 0 := by
      have hmul := mul_neg_of_neg_of_pos ht_neg_quot ht_Ioo.1
      rw [div_mul_cancel₀ _ ht_Ioo.1.ne'] at hmul; linarith
    have hopt_mix := hopt (DiscreteDesign.mix ξ_star (DiscreteDesign.dirac x)
      ht_Ioo.1.le ht_Ioo.2.le)
    have hg0 : g 0 = bayesACriterion Λ₀ W τ f ξ_star := by
      simp [g, M, bayesACriterion_def]
    have hgt : g t = bayesACriterion Λ₀ W τ f
        (DiscreteDesign.mix ξ_star (DiscreteDesign.dirac x) ht_Ioo.1.le ht_Ioo.2.le) := by
      simp only [g, bayesACriterion_def]
      rw [bayesInfoMatrix_mix Λ₀ τ f ξ_star (DiscreteDesign.dirac x) ht_Ioo.1.le ht_Ioo.2.le]
    linarith
  · intro hbound ξ
    set N := bayesInfoMatrix Λ₀ τ f ξ
    have hN : N.PosDef := posDef_bayesInfoMatrix hΛ₀ hτ.le f ξ
    have htan := Matrix.PosDef.trace_mul_inv_tangent_le hW hM hN
    have hNM : N - M = τ • (infoMatrix f ξ - infoMatrix f ξ_star) := by
      simp only [N, M, bayesInfoMatrix_def]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have htr_le : 0 ≤ -(G * (N - M)).trace := by
      rw [hNM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub,
        trace_mul_infoMatrix]
      have hsum_le : ∑ x ∈ ξ.support, ξ x * (f x ⬝ᵥ (G *ᵥ f x)) ≤
          ∑ x ∈ ξ.support, ξ x * (G * infoMatrix f ξ_star).trace :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hbound x) (ξ.apply_nonneg x)
      rw [← Finset.sum_mul, ξ.sum_support_eq_one, one_mul] at hsum_le
      nlinarith
    rw [bayesACriterion_def, bayesACriterion_def]
    linarith

/-- Unweighted (`W = 1`) Bayesian $A$-optimality equivalence theorem. -/
theorem isBayesianAOptimal_one_iff_quadForm_le_trace [Fintype ι] [DecidableEq ι]
    {Λ₀ : Matrix ι ι ℝ} (hΛ₀ : Λ₀.PosDef) {τ : ℝ} (hτ : 0 < τ) (f : X → ι → ℝ)
    (ξ_star : DiscreteDesign X) :
    IsBayesianAOptimal Λ₀ 1 τ f ξ_star ↔
      let M := bayesInfoMatrix Λ₀ τ f ξ_star
      ∀ x : X, f x ⬝ᵥ ((M⁻¹ * M⁻¹) *ᵥ f x) ≤ (M⁻¹ * M⁻¹ * infoMatrix f ξ_star).trace := by
  simpa only [Matrix.mul_one] using
    isBayesianAOptimal_iff_quadForm_le_trace hΛ₀ Matrix.PosSemidef.one hτ f ξ_star

/-- **Uniqueness of the Bayesian $A$-optimal information matrix**: when `Λ₀.PosDef`, `W.PosDef`,
and `0 < τ`, any two Bayesian $A$-optimal designs induce the exact same Fisher information
matrix. -/
theorem IsBayesianAOptimal.infoMatrix_eq [Fintype ι] [DecidableEq ι] {Λ₀ W : Matrix ι ι ℝ}
    (hΛ₀ : Λ₀.PosDef) (hW : W.PosDef) {τ : ℝ} (hτ : 0 < τ) {f : X → ι → ℝ}
    {ξ₁ ξ₂ : DiscreteDesign X} (h₁ : IsBayesianAOptimal Λ₀ W τ f ξ₁)
    (h₂ : IsBayesianAOptimal Λ₀ W τ f ξ₂) :
    infoMatrix f ξ₁ = infoMatrix f ξ₂ := by
  by_contra hne
  set M₁ := bayesInfoMatrix Λ₀ τ f ξ₁
  set M₂ := bayesInfoMatrix Λ₀ τ f ξ₂
  have hM₁ : M₁.PosDef := posDef_bayesInfoMatrix hΛ₀ hτ.le f ξ₁
  have hM₂ : M₂.PosDef := posDef_bayesInfoMatrix hΛ₀ hτ.le f ξ₂
  have hM_ne : M₁ ≠ M₂ := fun heq ↦ hne <| by
    dsimp only [M₁, M₂] at heq
    have hsm : τ • infoMatrix f ξ₁ = τ • infoMatrix f ξ₂ := by
      simpa only [bayesInfoMatrix_def] using add_left_cancel (a := Λ₀) heq
    exact smul_right_injective _ hτ.ne' hsm
  have hval_eq : (W * M₁⁻¹).trace = (W * M₂⁻¹).trace := le_antisymm (h₁ ξ₂) (h₂ ξ₁)
  let ξm : DiscreteDesign X :=
    DiscreteDesign.mix ξ₁ ξ₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hMm : bayesInfoMatrix Λ₀ τ f ξm = (1 / 2 : ℝ) • M₁ + (1 / 2 : ℝ) • M₂ := by
    rw [bayesInfoMatrix_mix, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hstrict := (Matrix.PosDef.strictConvexOn_trace_mul_inv hW).2 hM₁ hM₂ hM_ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have hlt : bayesACriterion Λ₀ W τ f ξm < bayesACriterion Λ₀ W τ f ξ₁ := by
    rw [bayesACriterion_def, hMm, bayesACriterion_def]
    linarith
  linarith [h₁ ξm]

/-- **Existence of a Bayesian $A$-optimal design on compact design spaces**: if `X` is compact and
nonempty, `f : X → ι → ℝ` is continuous, `Λ₀.PosDef`, and `0 ≤ τ`, then there exists a Bayesian
$A$-optimal discrete design `ξ_star : DiscreteDesign X` for any weight matrix `W` (with no
spanning assumption needed). -/
theorem exists_isBayesianAOptimal_of_compact [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [Fintype ι] [DecidableEq ι] {Λ₀ : Matrix ι ι ℝ} (hΛ₀ : Λ₀.PosDef) (W : Matrix ι ι ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (f : X → ι → ℝ) (hf : Continuous f) :
    ∃ ξ_star : DiscreteDesign X, IsBayesianAOptimal Λ₀ W τ f ξ_star := by
  classical
  let Φ : X → Matrix ι ι ℝ := fun x ↦ elemInfoMatrix (f x)
  have hΦ_cont : Continuous Φ :=
    continuous_matrix fun i j ↦ ((continuous_apply i).comp hf).mul ((continuous_apply j).comp hf)
  let K : Set (Matrix ι ι ℝ) := convexHull ℝ (Set.range Φ)
  have hK_cpt : IsCompact K := (isCompact_range hΦ_cont).convexHull
  have hK_ne : K.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›; exact ⟨Φ x₀, subset_convexHull ℝ _ ⟨x₀, rfl⟩⟩
  have hM_mem_K : ∀ ξ : DiscreteDesign X, infoMatrix f ξ ∈ K := fun ξ ↦
    (convex_convexHull ℝ _).sum_mem (fun x _ ↦ ξ.apply_nonneg x) ξ.sum_support_eq_one
      fun x _ ↦ subset_convexHull ℝ _ ⟨x, rfl⟩
  have hK_to_design : ∀ B ∈ K, ∃ ξ : DiscreteDesign X, infoMatrix f ξ = B := fun B hB ↦ by
    obtain ⟨κ, _, w, z, hw0, hw1, hz, rfl⟩ :=
      (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hB
    choose x hx using fun i : κ ↦ hz i
    refine ⟨DiscreteDesign.finsetComb Finset.univ w (fun i ↦ DiscreteDesign.dirac (x i))
      (fun i _ ↦ hw0 i) hw1, ?_⟩
    rw [infoMatrix_finsetComb]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [infoMatrix_dirac]; exact congrArg (w i • ·) (hx i)
  have hK_det_ne : ∀ B ∈ K, (Λ₀ + τ • B).det ≠ 0 := fun B hB ↦ by
    obtain ⟨ξ, rfl⟩ := hK_to_design B hB
    exact (posDef_bayesInfoMatrix hΛ₀ hτ f ξ).det_pos.ne'
  have hobj_cont : ContinuousOn (fun B : Matrix ι ι ℝ ↦ (W * (Λ₀ + τ • B)⁻¹).trace) K := by
    intro B hB
    have hshift : Continuous (fun M : Matrix ι ι ℝ ↦ Λ₀ + τ • M) :=
      continuous_const.add (continuous_const_smul τ)
    have hinv : ContinuousAt (fun M : Matrix ι ι ℝ ↦ (Λ₀ + τ • M)⁻¹) B := by
      have hfun : (fun M : Matrix ι ι ℝ ↦ (Λ₀ + τ • M)⁻¹) =
          fun M : Matrix ι ι ℝ ↦ (Λ₀ + τ • M).det⁻¹ • (Λ₀ + τ • M).adjugate := by
        funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [hfun]
      exact (hshift.matrix_det.continuousAt.inv₀ (hK_det_ne B hB)).smul
        hshift.matrix_adjugate.continuousAt
    have hmul : ContinuousAt (fun M : Matrix ι ι ℝ ↦ (W * (Λ₀ + τ • M)⁻¹).trace) B :=
      (continuous_const.matrix_mul continuous_id).matrix_trace.continuousAt.comp hinv
    exact hmul.continuousWithinAt
  obtain ⟨B_star, hB_star_K, hB_star_min⟩ := hK_cpt.exists_isMinOn hK_ne hobj_cont
  obtain ⟨ξ_star, hξ_star_eq⟩ := hK_to_design B_star hB_star_K
  refine ⟨ξ_star, fun ξ ↦ ?_⟩
  simpa only [bayesACriterion_def, bayesInfoMatrix_def, hξ_star_eq] using
    isMinOn_iff.mp hB_star_min _ (hM_mem_K ξ)

/-- `[Nontrivial]` positive and negative witnesses on `Fin 2` for `IsBayesianAOptimal`:
with anisotropic prior precision `Λ₀ = diagonal ![1, 4]`, `W = 1`, `τ = 1`, and standard basis
regressors on `Fin 2`, the rank-one Dirac design at `0` is Bayesian $A$-optimal (even though its
frequentist information matrix is singular) while the uniform empirical design is strictly
suboptimal. -/
theorem exists_isBayesianAOptimal_witnesses :
    ∃ (Λ₀ : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → Fin 2 → ℝ)
      (ξ_opt ξ_bad : DiscreteDesign (Fin 2)),
      Λ₀.PosDef ∧ IsBayesianAOptimal Λ₀ 1 1 f ξ_opt ∧ ¬ IsBayesianAOptimal Λ₀ 1 1 f ξ_bad ∧
        bayesACriterion Λ₀ 1 1 f ξ_opt < bayesACriterion Λ₀ 1 1 f ξ_bad := by
  let Λ₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let f : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  let ξ_opt : DiscreteDesign (Fin 2) := DiscreteDesign.dirac (0 : Fin 2)
  let ξ_bad : DiscreteDesign (Fin 2) := DiscreteDesign.empiricalFin (by norm_num : 0 < 2) id
  have hΛ₀ : Λ₀.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hM_opt : bayesInfoMatrix Λ₀ 1 f ξ_opt = Matrix.diagonal ![2, 4] := by
    rw [bayesInfoMatrix_dirac, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Λ₀, f, elemInfoMatrix_apply]
  have hM_opt_inv : (bayesInfoMatrix Λ₀ 1 f ξ_opt)⁻¹ = Matrix.diagonal ![1 / 2, 1 / 4] :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_opt, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
  have hopt : IsBayesianAOptimal Λ₀ 1 1 f ξ_opt := by
    rw [isBayesianAOptimal_one_iff_quadForm_le_trace hΛ₀ zero_lt_one f ξ_opt]
    dsimp only
    rw [hM_opt_inv, Matrix.diagonal_mul_diagonal]
    have htr : ((Matrix.diagonal fun i : Fin 2 ↦ ![1 / 2, 1 / 4] i * ![1 / 2, 1 / 4] i) *
        infoMatrix f ξ_opt).trace = 1 / 4 := by
      rw [infoMatrix_dirac, trace_mul_elemInfoMatrix]
      norm_num [f, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    rw [htr]
    intro x
    fin_cases x <;> norm_num [f, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hval_opt : bayesACriterion Λ₀ 1 1 f ξ_opt = 3 / 4 := by
    rw [bayesACriterion_one, hM_opt_inv, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hM_bad : bayesInfoMatrix Λ₀ 1 f ξ_bad = Matrix.diagonal ![3 / 2, 9 / 2] := by
    rw [bayesInfoMatrix_def, one_smul, infoMatrix_empiricalFin]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Λ₀, f, elemInfoMatrix_apply, Fin.sum_univ_two]
  have hM_bad_inv : (bayesInfoMatrix Λ₀ 1 f ξ_bad)⁻¹ = Matrix.diagonal ![2 / 3, 2 / 9] :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_bad, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
  have hval_bad : bayesACriterion Λ₀ 1 1 f ξ_bad = 8 / 9 := by
    rw [bayesACriterion_one, hM_bad_inv, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hlt : bayesACriterion Λ₀ 1 1 f ξ_opt < bayesACriterion Λ₀ 1 1 f ξ_bad := by
    rw [hval_opt, hval_bad]; norm_num
  have hbad : ¬ IsBayesianAOptimal Λ₀ 1 1 f ξ_bad := fun h ↦ by
    linarith [h ξ_opt]
  exact ⟨Λ₀, f, ξ_opt, ξ_bad, hΛ₀, hopt, hbad, hlt⟩

end BayesianAOptimality

end ProbabilityTheory
