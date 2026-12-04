module

public import PaperLib.Optimization.Conic.ConvexEnvelope
public import PaperLib.Optimization.Conic.MatrixCompletionCertificate
public import PaperLib.Statistics.HighDimensional.BernoulliMaskLayering
public import PaperLib.Statistics.HighDimensional.PhaseSyncMinimax

import PaperLib.Statistics.HighDimensional.BernoulliMatrixConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Iterative Golfing Construction for Bernoulli Matrix Completion

Modular single-step and inductive bounds for the iterative golfing construction of approximate
dual certificates under layered independent Bernoulli entry sampling:

1. **Exponential-tail and matrix-product row/column `ℓ²` helpers**:
   `PaperLib.Optimization.sq_mul_exp_neg_div_le_pow` and matrix-product norm bounds.
2. **Golfing recursion and state invariant**:
   `PaperLib.Optimization.golfStep`, `PaperLib.Optimization.maskFold_golfStep_fst`,
   `PaperLib.Optimization.maskFold_golfStep_support`, `PaperLib.Optimization.GolfGood`,
   `PaperLib.Optimization.GolfStepOK`, `PaperLib.Optimization.golfGood_init`, and
   `PaperLib.Optimization.golfGood_step`.
3. **Single-step Bernstein union bound**:
   `PaperLib.Optimization.golfStep_bad_prob_le` bounds
   `{mask | ¬ GolfStepOK U V M_mat.incoherence q st mask}` in the Chen incoherence-optimal
   sampling regime.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Optimization.golfStep`, `PaperLib.Optimization.GolfGood`,
  `PaperLib.Optimization.GolfStepOK`.

## Main results

- `PaperLib.Optimization.sq_mul_exp_neg_div_le_pow`
- `PaperLib.Optimization.golfStep_def`, `PaperLib.Optimization.golfStep_fst`,
  `PaperLib.Optimization.golfStep_snd`, `PaperLib.Optimization.maskFold_golfStep_fst`,
  `PaperLib.Optimization.maskFold_golfStep_support`
- `PaperLib.Optimization.golfGood_def`, `PaperLib.Optimization.golfStepOK_def`,
  `PaperLib.Optimization.golfGood_init`, `PaperLib.Optimization.golfGood_step`
- `PaperLib.Optimization.golfStep_bad_prob_le`

## References

* David Gross, *Recovering low-rank matrices from few coefficients in any basis*,
  IEEE Trans. Inform. Theory 57 (2011), no. 3, 1548–1566, doi:10.1109/TIT.2011.2104999.
* Benjamin Recht, *A simpler approach to matrix completion*, J. Mach. Learn. Res. 12 (2011),
  3413–3430.
* Yudong Chen, *Incoherence-optimal matrix completion*, IEEE Trans. Inform. Theory 61 (2015),
  no. 5, 2909–2923, doi:10.1109/TIT.2015.2415195.
-/

public section

noncomputable section

open MeasureTheory Optimization ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace PaperLib.Optimization

/-! ### 1. Exponential-Tail and Row/Column Product Helpers -/

section Helpers

/-- Exponential-to-power tail comparison for `x ^ 2 * exp (-(t ^ 2 / 2) / denom)`. -/
theorem sq_mul_exp_neg_div_le_pow {t denom M_real c : ℝ} {m : ℤ}
    (hM_ge1 : 1 ≤ M_real) (hdenom : 0 < denom) (hc : c * Real.log M_real * denom ≤ t ^ 2 / 2)
    (hm : 2 - c ≤ (m : ℝ)) :
    M_real ^ 2 * Real.exp (-(t ^ 2 / 2) / denom) ≤ M_real ^ m := by
  have hexp : -(t ^ 2 / 2) / denom ≤ -c * Real.log M_real := by
    rw [div_le_iff₀ hdenom]
    nlinarith [hc]
  have hle : M_real ^ 2 * Real.exp (-(t ^ 2 / 2) / denom) ≤
      M_real ^ 2 * Real.exp (-c * Real.log M_real) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (sq_nonneg M_real)
  exact hle.trans (sq_mul_exp_neg_mul_log_le_zpow hM_ge1 hm)

private lemma exp_neg_div_le_pow {t denom M_real c : ℝ} {m : ℤ}
    (hM_ge1 : 1 ≤ M_real) (hdenom : 0 < denom) (hc : c * Real.log M_real * denom ≤ t ^ 2 / 2)
    (hm : -c ≤ (m : ℝ)) :
    Real.exp (-(t ^ 2 / 2) / denom) ≤ M_real ^ m := by
  have hexp : -(t ^ 2 / 2) / denom ≤ -c * Real.log M_real := by
    rw [div_le_iff₀ hdenom]
    nlinarith [hc]
  exact (Real.exp_le_exp.mpr hexp).trans (exp_neg_mul_log_le_zpow hM_ge1 hm)

private lemma mul_exp_neg_div_le_pow {t denom M_real c : ℝ} {m : ℤ}
    (hM_ge1 : 1 ≤ M_real) (hdenom : 0 < denom) (hc : c * Real.log M_real * denom ≤ t ^ 2 / 2)
    (hm : 1 - c ≤ (m : ℝ)) :
    M_real * Real.exp (-(t ^ 2 / 2) / denom) ≤ M_real ^ m := by
  have hexp : -(t ^ 2 / 2) / denom ≤ -c * Real.log M_real := by
    rw [div_le_iff₀ hdenom]
    nlinarith [hc]
  have hle : M_real * Real.exp (-(t ^ 2 / 2) / denom) ≤
      M_real * Real.exp (-c * Real.log M_real) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (zero_le_one.trans hM_ge1)
  exact hle.trans (mul_exp_neg_mul_log_le_zpow hM_ge1 hm)

private lemma tangentProjUV_polar_self {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq r] {U : Matrix p r ℝ} {V : Matrix q r ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    tangentProjUV U V (U * Vᵀ) = U * Vᵀ := by
  rw [tangentProjUV_def]
  have h1 : (U * Uᵀ) * (U * Vᵀ) = U * Vᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have h2 : (U * Vᵀ) * (V * Vᵀ) = U * Vᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
  rw [h1, h2, add_sub_cancel_right]

private lemma sqrt_sum_sq_row_mul_le {p q s : Type*} [Fintype q] [Fintype s]
    [DecidableEq s]
    (A : Matrix p q ℝ) (H : Matrix q s ℝ) (a : p) :
    Real.sqrt (∑ k : s, ((A * H) a k) ^ 2) ≤ ‖H‖ * Real.sqrt (∑ j : q, A a j ^ 2) := by
  classical
  let v : EuclideanSpace ℝ q := WithLp.toLp 2 (fun j ↦ A a j)
  have hv : ‖v‖ = Real.sqrt (∑ j : q, A a j ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [v]
  have hvec : (fun k : s ↦ (A * H) a k) = Hᵀ *ᵥ v.ofLp := by
    ext k
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnorm : Real.sqrt (∑ k : s, ((A * H) a k) ^ 2) =
      ‖(EuclideanSpace.equiv s ℝ).symm (Hᵀ *ᵥ v.ofLp)‖ := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hk := congrFun hvec k
    simp [hk]
  rw [hnorm, ← hv]
  have hmul := Hᵀ.l2_opNorm_mulVec v
  have hct : ‖Hᵀ‖ = ‖H‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.l2_opNorm_conjTranspose H
  rwa [hct] at hmul

private lemma sqrt_sum_sq_col_mul_le {p q s : Type*} [Fintype p] [Fintype q]
    [DecidableEq q]
    (H : Matrix p q ℝ) (B : Matrix q s ℝ) (b : s) :
    Real.sqrt (∑ i : p, ((H * B) i b) ^ 2) ≤ ‖H‖ * Real.sqrt (∑ j : q, B j b ^ 2) := by
  let v : EuclideanSpace ℝ q := WithLp.toLp 2 (fun j ↦ B j b)
  have hv : ‖v‖ = Real.sqrt (∑ j : q, B j b ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [v]
  have hvec : (fun i : p ↦ (H * B) i b) = H *ᵥ v.ofLp := by
    ext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
  have hnorm : Real.sqrt (∑ i : p, ((H * B) i b) ^ 2) =
      ‖(EuclideanSpace.equiv p ℝ).symm (H *ᵥ v.ofLp)‖ := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi := congrFun hvec i
    simp [hi]
  rw [hnorm, ← hv]
  exact H.l2_opNorm_mulVec v

private lemma sqrt_sum_sq_add_sub_le {d : Type*} [Fintype d] (x y z : d → ℝ) :
    Real.sqrt (∑ k : d, (x k + y k - z k) ^ 2) ≤
      Real.sqrt (∑ k : d, x k ^ 2) + Real.sqrt (∑ k : d, y k ^ 2) +
        Real.sqrt (∑ k : d, z k ^ 2) := by
  let vx : EuclideanSpace ℝ d := WithLp.toLp 2 x
  let vy : EuclideanSpace ℝ d := WithLp.toLp 2 y
  let vz : EuclideanSpace ℝ d := WithLp.toLp 2 z
  have hEq (w : d → ℝ) : ‖WithLp.toLp 2 w‖ = Real.sqrt (∑ k : d, w k ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp
  have htri : ‖vx + vy - vz‖ ≤ ‖vx‖ + ‖vy‖ + ‖vz‖ :=
    (norm_sub_le (vx + vy) vz).trans (add_le_add (norm_add_le vx vy) le_rfl)
  have hsum : vx + vy - vz = WithLp.toLp 2 (fun k ↦ x k + y k - z k) := by
    ext k; rfl
  rw [hsum, hEq, hEq, hEq, hEq] at htri
  exact htri

private lemma measureReal_iUnion_fintype_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsFiniteMeasure μ] (S : ι → Set α) :
    μ.real (⋃ i : ι, S i) ≤ ∑ i : ι, μ.real (S i) := by
  rw [measureReal_def]
  have hle : μ (⋃ i : ι, S i) ≤ ∑ i : ι, μ (S i) :=
    (measure_iUnion_le S).trans_eq (tsum_fintype _)
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hle).trans_eq ?_
  exact ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _

end Helpers

/-! ### 2. Golfing Recursion and Inductive State Invariant -/

section GolfingState

/-- Single golfing step updating `(ℓ, W)` along layer `mask` at sampling rate `q`. -/
@[expose]
def golfStep {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (q : ℝ) :
    (ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) → (Fin n₁ × Fin n₂ → Bool) →
      (ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) :=
  fun st mask ↦
    (st.1 + 1, st.2 + q⁻¹ • maskRestrict mask (U * Vᵀ - tangentProjUV U V st.2))

/-- Definitional expansion of `Optimization.golfStep`. -/
theorem golfStep_def {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (q : ℝ)
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (mask : Fin n₁ × Fin n₂ → Bool) :
    golfStep U V q st mask =
      (st.1 + 1, st.2 + q⁻¹ • maskRestrict mask (U * Vᵀ - tangentProjUV U V st.2)) :=
  rfl

/-- First projection of `Optimization.golfStep`. -/
@[simp]
theorem golfStep_fst {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (q : ℝ)
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (mask : Fin n₁ × Fin n₂ → Bool) :
    (golfStep U V q st mask).1 = st.1 + 1 := rfl

/-- Second projection of `Optimization.golfStep`. -/
@[simp]
theorem golfStep_snd {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (q : ℝ)
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (mask : Fin n₁ × Fin n₂ → Bool) :
    (golfStep U V q st mask).2 =
      st.2 + q⁻¹ • maskRestrict mask (U * Vᵀ - tangentProjUV U V st.2) := rfl

/-- The step counter after folding `k` golfing updates equals `k`. -/
theorem maskFold_golfStep_fst {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (q : ℝ)
    (k : ℕ) (masks : Fin k → Fin n₁ × Fin n₂ → Bool) :
    (maskFold (golfStep U V q) (0, 0) k masks).1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [maskFold_succ]
    simp only [golfStep_fst]
    rw [ih (fun i ↦ masks i.castSucc)]

/-- Every golfing iterate vanishes on entries unobserved across all preceding layers. -/
theorem maskFold_golfStep_support {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (q : ℝ)
    (k : ℕ) (masks : Fin k → Fin n₁ × Fin n₂ → Bool) (i : Fin n₁) (j : Fin n₂)
    (hzero : ∀ ℓ : Fin k, masks ℓ (i, j) = false) :
    (maskFold (golfStep U V q) (0, 0) k masks).2 i j = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [maskFold_succ]
    simp only [golfStep_snd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      maskRestrict_apply]
    have hprev := ih (fun ℓ ↦ masks ℓ.castSucc) fun ℓ ↦ hzero ℓ.castSucc
    have hlast := hzero (Fin.last k)
    simp [hprev, hlast]

/-- Dyadic golfing invariant at step `st.1` for residual `Z = U * Vᵀ - P_T(st.2)` and
normal component `P_{T^⊥}(st.2)`. -/
@[expose]
def GolfGood {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (μ₀ : ℝ)
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  let α : ℝ := (1 / 2 : ℝ) ^ st.1
  let Z : Matrix (Fin n₁) (Fin n₂) ℝ := U * Vᵀ - tangentProjUV U V st.2
  Matrix.matrixFrobNorm Z ≤ α * Real.sqrt (r : ℝ) ∧
    ‖normalProjUV U V st.2‖ ≤ (1 / 4 : ℝ) * (1 - α) ∧
    (∀ a : Fin n₁, ∑ b : Fin n₂, Z a b ^ 2 ≤
      (α * Real.sqrt (μ₀ * (r : ℝ) / (n₁ : ℝ))) ^ 2) ∧
    (∀ b : Fin n₂, ∑ a : Fin n₁, Z a b ^ 2 ≤
      (α * Real.sqrt (μ₀ * (r : ℝ) / (n₂ : ℝ))) ^ 2) ∧
    (∀ (a : Fin n₁) (b : Fin n₂),
      |Z a b| ≤ α * (μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))))

/-- Definitional expansion of `Optimization.GolfGood`. -/
theorem golfGood_def {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (μ₀ : ℝ)
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) :
    GolfGood U V μ₀ st ↔
      let α : ℝ := (1 / 2 : ℝ) ^ st.1
      let Z : Matrix (Fin n₁) (Fin n₂) ℝ := U * Vᵀ - tangentProjUV U V st.2
      Matrix.matrixFrobNorm Z ≤ α * Real.sqrt (r : ℝ) ∧
        ‖normalProjUV U V st.2‖ ≤ (1 / 4 : ℝ) * (1 - α) ∧
        (∀ a : Fin n₁, ∑ b : Fin n₂, Z a b ^ 2 ≤
          (α * Real.sqrt (μ₀ * (r : ℝ) / (n₁ : ℝ))) ^ 2) ∧
        (∀ b : Fin n₂, ∑ a : Fin n₁, Z a b ^ 2 ≤
          (α * Real.sqrt (μ₀ * (r : ℝ) / (n₂ : ℝ))) ^ 2) ∧
        (∀ (a : Fin n₁) (b : Fin n₂),
          |Z a b| ≤ α * (μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)))) :=
  Iff.rfl

/-- Per-layer concentration conditions ensuring a golfing step shrinks all residual bounds by
`1 / 2` and increases the normal norm by at most `(1 / 8) * (1 / 2) ^ st.1`. -/
@[expose]
def GolfStepOK {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (μ₀ q : ℝ)
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (mask : Fin n₁ × Fin n₂ → Bool) : Prop :=
  let α : ℝ := (1 / 2 : ℝ) ^ st.1
  let Z : Matrix (Fin n₁) (Fin n₂) ℝ := U * Vᵀ - tangentProjUV U V st.2
  let H : Matrix (Fin n₁) (Fin n₂) ℝ := Z - q⁻¹ • maskRestrict mask Z
  let B_row_Z : ℝ := Real.sqrt (μ₀ * (r : ℝ) / (n₁ : ℝ))
  let B_col_Z : ℝ := Real.sqrt (μ₀ * (r : ℝ) / (n₂ : ℝ))
  let B_inf_Z : ℝ := μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))
  (∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
    Matrix.matrixFrobNorm (tangentProjUV U V X -
        q⁻¹ • tangentProjUV U V (maskRestrict mask (tangentProjUV U V X))) ≤
      (1 / 2) * Matrix.matrixFrobNorm X) ∧
    ‖H‖ ≤ (1 / 8) * α ∧
    (∀ a : Fin n₁, Real.sqrt (∑ k : Fin n₂, ((H * (V * Vᵀ)) a k) ^ 2) ≤ (1 / 4) * α * B_row_Z) ∧
    (∀ b : Fin n₂, Real.sqrt (∑ k : Fin n₁, (((U * Uᵀ) * H) k b) ^ 2) ≤ (1 / 4) * α * B_col_Z) ∧
    (∀ (a : Fin n₁) (b : Fin n₂), |tangentProjUV U V H a b| ≤ (1 / 2) * α * B_inf_Z)

/-- Definitional expansion of `Optimization.GolfStepOK`. -/
theorem golfStepOK_def {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (μ₀ q : ℝ)
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (mask : Fin n₁ × Fin n₂ → Bool) :
    GolfStepOK U V μ₀ q st mask ↔
      let α : ℝ := (1 / 2 : ℝ) ^ st.1
      let Z : Matrix (Fin n₁) (Fin n₂) ℝ := U * Vᵀ - tangentProjUV U V st.2
      let H : Matrix (Fin n₁) (Fin n₂) ℝ := Z - q⁻¹ • maskRestrict mask Z
      let B_row_Z : ℝ := Real.sqrt (μ₀ * (r : ℝ) / (n₁ : ℝ))
      let B_col_Z : ℝ := Real.sqrt (μ₀ * (r : ℝ) / (n₂ : ℝ))
      let B_inf_Z : ℝ := μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))
      (∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
        Matrix.matrixFrobNorm (tangentProjUV U V X -
          q⁻¹ • tangentProjUV U V
            (maskRestrict mask (tangentProjUV U V X))) ≤
          (1 / 2) * Matrix.matrixFrobNorm X) ∧
        ‖H‖ ≤ (1 / 8) * α ∧
        (∀ a : Fin n₁, Real.sqrt (∑ k : Fin n₂, ((H * (V * Vᵀ)) a k) ^ 2) ≤ (1 / 4) * α * B_row_Z) ∧
        (∀ b : Fin n₂, Real.sqrt (∑ k : Fin n₁, (((U * Uᵀ) * H) k b) ^ 2) ≤ (1 / 4) * α * B_col_Z) ∧
        (∀ (a : Fin n₁) (b : Fin n₂), |tangentProjUV U V H a b| ≤ (1 / 2) * α * B_inf_Z) :=
  Iff.rfl

/-- Base case: the initial state `(0, 0)` satisfies `Optimization.GolfGood`. -/
theorem golfGood_init {n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    {M : Matrix (Fin n₁) (Fin n₂) ℝ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hsvd : Matrix.IsPosCompactSVD U σ V M) :
    GolfGood U V M.incoherence (0, 0) := by
  rw [golfGood_def]
  simp only [pow_zero, one_mul, sub_self, mul_zero, tangentProjUV_zero,
    normalProjUV_def, Matrix.mul_zero, Matrix.zero_mul, norm_zero, sub_zero]
  refine ⟨?_, le_rfl, ?_, ?_, ?_⟩
  · rw [Matrix.matrixFrobNorm_def]
    simp only [Real.norm_eq_abs, sq_abs, hsvd.sum_sq_polar_eq]
    exact le_rfl
  · intro a
    rw [Real.sq_sqrt (by
      have h1 := Matrix.one_le_incoherence (X := M) (by rw [hsvd.rank_eq]; exact hr)
      positivity)]
    exact IsPosCompactSVD.sum_sq_polar_row_le_incoherence hsvd hr a
  · intro b
    rw [Real.sq_sqrt (by
      have h1 := Matrix.one_le_incoherence (X := M) (by rw [hsvd.rank_eq]; exact hr)
      positivity)]
    exact IsPosCompactSVD.sum_sq_polar_col_le_incoherence hsvd hr b
  · intro a b
    exact IsPosCompactSVD.abs_polar_le_incoherence hsvd hr a b

/-- Inductive preservation of `Optimization.GolfGood` under `Optimization.golfStep` whenever
`Optimization.GolfStepOK` holds. -/
theorem golfGood_step {n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    {M : Matrix (Fin n₁) (Fin n₂) ℝ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hsvd : Matrix.IsPosCompactSVD U σ V M)
    (q : ℝ) (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (mask : Fin n₁ × Fin n₂ → Bool)
    (hgood : GolfGood U V M.incoherence st) (hok : GolfStepOK U V M.incoherence q st mask) :
    GolfGood U V M.incoherence (golfStep U V q st mask) := by
  have hU := hsvd.1
  have hV := hsvd.2.1
  rw [golfGood_def] at hgood ⊢
  rw [golfStepOK_def] at hok
  rcases hgood with ⟨hZ_frob, hW_perp, _, _, _⟩
  rcases hok with ⟨hRIP_q, hH_op, hH_row, hH_col, hH_inf⟩
  set α : ℝ := (1 / 2 : ℝ) ^ st.1
  set Z : Matrix (Fin n₁) (Fin n₂) ℝ := U * Vᵀ - tangentProjUV U V st.2
  set H : Matrix (Fin n₁) (Fin n₂) ℝ := Z - q⁻¹ • maskRestrict mask Z
  set P_U : Matrix (Fin n₁) (Fin n₁) ℝ := U * Uᵀ
  set P_V : Matrix (Fin n₂) (Fin n₂) ℝ := V * Vᵀ
  have hTZ : tangentProjUV U V Z = Z := by
    simp only [Z, tangentProjUV_sub, tangentProjUV_polar_self hU hV,
      tangentProjUV_idem hU hV st.2]
  have hZ_next : U * Vᵀ - tangentProjUV U V (golfStep U V q st mask).2 =
      tangentProjUV U V H := by
    simp only [golfStep_snd, tangentProjUV_add, tangentProjUV_smul]
    calc U * Vᵀ - (tangentProjUV U V st.2 +
          q⁻¹ • tangentProjUV U V (maskRestrict mask Z))
        = Z - q⁻¹ • tangentProjUV U V (maskRestrict mask Z) := by
            simp only [Z]; abel
      _ = tangentProjUV U V Z -
            q⁻¹ • tangentProjUV U V (maskRestrict mask Z) := by rw [hTZ]
      _ = tangentProjUV U V H := by
            simp only [H, tangentProjUV_sub, tangentProjUV_smul]
  have hZ_next_rip : U * Vᵀ - tangentProjUV U V (golfStep U V q st mask).2 =
      tangentProjUV U V Z -
        q⁻¹ • tangentProjUV U V (maskRestrict mask (tangentProjUV U V Z)) := by
    rw [hZ_next]
    simp only [H, tangentProjUV_sub, tangentProjUV_smul, hTZ]
  have hFrob_next :
      Matrix.matrixFrobNorm (U * Vᵀ - tangentProjUV U V (golfStep U V q st mask).2) ≤
        (1 / 2 : ℝ) ^ (st.1 + 1) * Real.sqrt (r : ℝ) := by
    rw [hZ_next_rip, pow_succ', mul_assoc]
    exact (hRIP_q Z).trans (mul_le_mul_of_nonneg_left hZ_frob (by norm_num))
  have hW_next_perp :
      ‖normalProjUV U V (golfStep U V q st mask).2‖ ≤
        (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (st.1 + 1)) := by
    have hNZ : normalProjUV U V Z = 0 := by
      rw [← hTZ]
      exact normalProjUV_tangentProjUV hU hV Z
    have hnorm_add (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
        normalProjUV U V (A + B) =
          normalProjUV U V A + normalProjUV U V B := by
      simp only [normalProjUV_def, Matrix.mul_add, Matrix.add_mul]
    have hnorm_sub (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
        normalProjUV U V (A - B) =
          normalProjUV U V A - normalProjUV U V B := by
      simp only [normalProjUV_def, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hnorm_smul (c : ℝ) (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
        normalProjUV U V (c • A) = c • normalProjUV U V A := by
      simp only [normalProjUV_def, Matrix.mul_smul, Matrix.smul_mul]
    have hlin : normalProjUV U V (golfStep U V q st mask).2 =
        normalProjUV U V st.2 - normalProjUV U V H := by
      rw [golfStep_snd, hnorm_add,
        show normalProjUV U V (q⁻¹ • maskRestrict mask Z) =
            q⁻¹ • normalProjUV U V (maskRestrict mask Z) from hnorm_smul _ _,
        show normalProjUV U V H =
            normalProjUV U V Z -
              q⁻¹ • normalProjUV U V (maskRestrict mask Z) from by
          simp only [H, hnorm_sub, hnorm_smul],
        hNZ, zero_sub, sub_neg_eq_add]
    have hH_perp_le : ‖normalProjUV U V H‖ ≤ (1 / 8) * α :=
      (l2_opNorm_normalProjUV_le hU hV H).trans hH_op
    calc ‖normalProjUV U V (golfStep U V q st mask).2‖
        = ‖normalProjUV U V st.2 - normalProjUV U V H‖ := by rw [hlin]
      _ ≤ ‖normalProjUV U V st.2‖ + ‖normalProjUV U V H‖ := norm_sub_le _ _
      _ ≤ (1 / 4 : ℝ) * (1 - α) + (1 / 8) * α := add_le_add hW_perp hH_perp_le
      _ = (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (st.1 + 1)) := by
            rw [pow_succ']; ring
  have hPU_diag_sum (a : Fin n₁) :
      Real.sqrt (∑ j : Fin n₁, P_U a j ^ 2) ≤ Real.sqrt (M.incoherence * (r : ℝ) / (n₁ : ℝ)) := by
    have hsq : ∑ j : Fin n₁, P_U a j ^ 2 = P_U a a := by
      have hidem : P_U * P_U = P_U := by
        simp only [P_U, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
      have hsym : ∀ j, P_U a j = P_U j a := fun j ↦ by
        simp [P_U, Matrix.mul_apply, mul_comm]
      conv_rhs => rw [← hidem, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [sq]; conv_rhs => rw [← hsym j]
    rw [hsq]
    exact Real.sqrt_le_sqrt (IsPosCompactSVD.mul_transpose_diag_le_incoherence hsvd hr a)
  have hPV_diag_sum (b : Fin n₂) :
      Real.sqrt (∑ j : Fin n₂, P_V j b ^ 2) ≤ Real.sqrt (M.incoherence * (r : ℝ) / (n₂ : ℝ)) := by
    have hsq : ∑ j : Fin n₂, P_V j b ^ 2 = P_V b b := by
      have hidem : P_V * P_V = P_V := by
        simp only [P_V, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
      have hsym : ∀ j, P_V j b = P_V b j := fun j ↦ by
        simp [P_V, Matrix.mul_apply, mul_comm]
      conv_rhs => rw [← hidem, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [sq]; conv_rhs => rw [← hsym j]
    rw [hsq]
    exact Real.sqrt_le_sqrt (IsPosCompactSVD.mul_transpose_diag_right_le_incoherence hsvd hr b)
  have hPU_op : ‖P_U‖ ≤ 1 := Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hU hU
  have hPV_op : ‖P_V‖ ≤ 1 := Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hV hV
  have hRow_next (a : Fin n₁) :
      ∑ b : Fin n₂, (U * Vᵀ - tangentProjUV U V (golfStep U V q st mask).2) a b ^ 2 ≤
        ((1 / 2 : ℝ) ^ (st.1 + 1) * Real.sqrt (M.incoherence * (r : ℝ) / (n₁ : ℝ))) ^ 2 := by
    rw [hZ_next]
    set B_row_Z : ℝ := Real.sqrt (M.incoherence * (r : ℝ) / (n₁ : ℝ))
    have hPUH_row : Real.sqrt (∑ k : Fin n₂, ((P_U * H) a k) ^ 2) ≤ (1 / 8) * α * B_row_Z :=
      (sqrt_sum_sq_row_mul_le P_U H a).trans <|
        (mul_le_mul hH_op (hPU_diag_sum a) (Real.sqrt_nonneg _) (by positivity)).trans_eq
          (by ring)
    have hPUHPV_row :
        Real.sqrt (∑ k : Fin n₂, ((P_U * H * P_V) a k) ^ 2) ≤ (1 / 8) * α * B_row_Z :=
      (sqrt_sum_sq_row_mul_le (P_U * H) P_V a).trans <|
        (mul_le_mul hPV_op hPUH_row (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hT_sqrt :
        Real.sqrt (∑ k : Fin n₂, (tangentProjUV U V H a k) ^ 2) ≤
          (1 / 2 : ℝ) ^ (st.1 + 1) * B_row_Z := by
      calc Real.sqrt (∑ k : Fin n₂, (tangentProjUV U V H a k) ^ 2)
          ≤ Real.sqrt (∑ k : Fin n₂, ((P_U * H) a k) ^ 2) +
              Real.sqrt (∑ k : Fin n₂, ((H * P_V) a k) ^ 2) +
              Real.sqrt (∑ k : Fin n₂, ((P_U * H * P_V) a k) ^ 2) := by
            simpa only [tangentProjUV_def, Matrix.sub_apply, Matrix.add_apply] using
              sqrt_sum_sq_add_sub_le (fun k ↦ (P_U * H) a k) (fun k ↦ (H * P_V) a k)
                (fun k ↦ (P_U * H * P_V) a k)
        _ ≤ (1 / 8) * α * B_row_Z + (1 / 4) * α * B_row_Z + (1 / 8) * α * B_row_Z :=
            add_le_add (add_le_add hPUH_row (hH_row a)) hPUHPV_row
        _ = (1 / 2 : ℝ) ^ (st.1 + 1) * B_row_Z := by
            rw [pow_succ']; ring
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT_sqrt 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    exact hsq
  have hCol_next (b : Fin n₂) :
      ∑ a : Fin n₁, (U * Vᵀ - tangentProjUV U V (golfStep U V q st mask).2) a b ^ 2 ≤
        ((1 / 2 : ℝ) ^ (st.1 + 1) * Real.sqrt (M.incoherence * (r : ℝ) / (n₂ : ℝ))) ^ 2 := by
    rw [hZ_next]
    set B_col_Z : ℝ := Real.sqrt (M.incoherence * (r : ℝ) / (n₂ : ℝ))
    have hHPV_col : Real.sqrt (∑ k : Fin n₁, ((H * P_V) k b) ^ 2) ≤ (1 / 8) * α * B_col_Z :=
      (sqrt_sum_sq_col_mul_le H P_V b).trans <|
        mul_le_mul hH_op (hPV_diag_sum b) (Real.sqrt_nonneg _) (by positivity)
    have hPUHPV_col :
        Real.sqrt (∑ k : Fin n₁, ((P_U * H * P_V) k b) ^ 2) ≤ (1 / 8) * α * B_col_Z := by
      rw [Matrix.mul_assoc P_U H P_V]
      exact (sqrt_sum_sq_col_mul_le P_U (H * P_V) b).trans <|
        (mul_le_mul hPU_op hHPV_col (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hT_sqrt :
        Real.sqrt (∑ k : Fin n₁, (tangentProjUV U V H k b) ^ 2) ≤
          (1 / 2 : ℝ) ^ (st.1 + 1) * B_col_Z := by
      calc Real.sqrt (∑ k : Fin n₁, (tangentProjUV U V H k b) ^ 2)
          ≤ Real.sqrt (∑ k : Fin n₁, ((P_U * H) k b) ^ 2) +
              Real.sqrt (∑ k : Fin n₁, ((H * P_V) k b) ^ 2) +
              Real.sqrt (∑ k : Fin n₁, ((P_U * H * P_V) k b) ^ 2) := by
            simpa only [tangentProjUV_def, Matrix.sub_apply, Matrix.add_apply] using
              sqrt_sum_sq_add_sub_le (fun k ↦ (P_U * H) k b) (fun k ↦ (H * P_V) k b)
                (fun k ↦ (P_U * H * P_V) k b)
        _ ≤ (1 / 4) * α * B_col_Z + (1 / 8) * α * B_col_Z + (1 / 8) * α * B_col_Z :=
            add_le_add (add_le_add (hH_col b) hHPV_col) hPUHPV_col
        _ = (1 / 2 : ℝ) ^ (st.1 + 1) * B_col_Z := by
            rw [pow_succ']; ring
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT_sqrt 2
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm.trans_le hsq
  have hInf_next (a : Fin n₁) (b : Fin n₂) :
      |(U * Vᵀ - tangentProjUV U V (golfStep U V q st mask).2) a b| ≤
        (1 / 2 : ℝ) ^ (st.1 + 1) * (M.incoherence * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))) := by
    rw [hZ_next, pow_succ']
    exact hH_inf a b
  rw [golfStep_fst]
  exact ⟨hFrob_next, hW_next_perp, hRow_next, hCol_next, hInf_next⟩

end GolfingState

/-! ### 3. Single-Step Bernoulli Matrix Concentration Events -/

section StepProbability

private lemma golf_event1_prob_le {n₁ n₂ r : ℕ}
    (hn₁ : 4800 ≤ n₁) (hn₂ : 4800 ≤ n₂) (hr : 1 ≤ r)
    {M_mat : Matrix (Fin n₁) (Fin n₂) ℝ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hsvd : Matrix.IsPosCompactSVD U σ V M_mat)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hregime : (M_mat.incoherence * (r : ℝ) / (n₁ : ℝ) +
        M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)) / q ≤
      13 / (28800 * Real.log ((max n₁ n₂ : ℕ) : ℝ)))
    (hlog_pos : 0 < Real.log ((max n₁ n₂ : ℕ) : ℝ)) :
    let M : ℕ := max n₁ n₂
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | ∃ X : Matrix (Fin n₁) (Fin n₂) ℝ, (1 / 2 : ℝ) * Matrix.matrixFrobNorm X <
        Matrix.matrixFrobNorm (tangentProjUV U V X -
          q⁻¹ • tangentProjUV U V (maskRestrict mask (tangentProjUV U V X)))} ≤
      2 * (M : ℝ) ^ (-198 : ℤ) := by
  intro M
  have hU := hsvd.1
  have hV := hsvd.2.1
  have hPU_symm : (U * Uᵀ)ᵀ = U * Uᵀ := by simp [Matrix.transpose_mul]
  have hPV_symm : (V * Vᵀ)ᵀ = V * Vᵀ := by simp [Matrix.transpose_mul]
  have hPU_idem : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have hPV_idem : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
  have hn₁_pos : 1 ≤ n₁ := by omega
  have hn₂_pos : 1 ≤ n₂ := by omega
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hM_pos : (0 : ℝ) < M := by positivity
  have hinc_ge1 : 1 ≤ M_mat.incoherence :=
    Matrix.one_le_incoherence (X := M_mat) (by rw [hsvd.rank_eq]; exact hr)
  let B_op : ℝ := M_mat.incoherence * (r : ℝ) / (n₁ : ℝ) +
    M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)
  have hBop_pos : 0 < B_op := by positivity
  let k : ℝ := B_op / q
  have hk_log_le : k * Real.log (M : ℝ) ≤ 13 / 28800 :=
    (mul_le_mul_of_nonneg_right hregime hlog_pos.le).trans_eq (by field_simp [hlog_pos.ne'])
  have hconc := tangentProjOp_bernoulli_concentration hn₁_pos hn₂_pos hq₀ hq₁
    (U * Uᵀ) hPU_symm hPU_idem (V * Vᵀ) hPV_symm hPV_idem hBop_pos.le
    (by norm_num : (0 : ℝ) ≤ 1 / 2) fun i j ↦
    add_le_add (IsPosCompactSVD.mul_transpose_diag_le_incoherence hsvd hr i)
      (IsPosCompactSVD.mul_transpose_diag_right_le_incoherence hsvd hr j)
  have hset :
      {mask | ∃ X : Matrix (Fin n₁) (Fin n₂) ℝ, (1 / 2 : ℝ) * Matrix.matrixFrobNorm X <
        Matrix.matrixFrobNorm (tangentProjUV U V X -
          q⁻¹ • tangentProjUV U V (maskRestrict mask (tangentProjUV U V X)))} =
      {mask | ∃ X : Matrix (Fin n₁) (Fin n₂) ℝ, (1 / 2 : ℝ) * Matrix.matrixFrobNorm X <
        Matrix.matrixFrobNorm
          ((fun X ↦ U * Uᵀ * X + X * (V * Vᵀ) - U * Uᵀ * X * (V * Vᵀ)) X - q⁻¹ •
            (fun X ↦ U * Uᵀ * X + X * (V * Vᵀ) - U * Uᵀ * X * (V * Vᵀ))
              (Matrix.of fun i j ↦ if mask (i, j) then
                (U * Uᵀ * X + X * (V * Vᵀ) - U * Uᵀ * X * (V * Vᵀ)) i j else 0))} := rfl
  rw [hset]
  refine hconc.trans ?_
  have hn_le : ((n₁ * n₂ : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
    push_cast; rw [sq]
    exact mul_le_mul (by exact_mod_cast le_max_left n₁ n₂)
      (by exact_mod_cast le_max_right n₁ n₂) (by positivity) hM_pos.le
  have hdenom : 0 < B_op / q + B_op / q * (1 / 2) / 3 := by positivity
  have hc : 200 * Real.log (M : ℝ) * (B_op / q + B_op / q * (1 / 2) / 3) ≤
      (1 / 2 : ℝ) ^ 2 / 2 := by
    calc 200 * Real.log (M : ℝ) * (k + k * (1 / 2) / 3)
        = (700 / 3 : ℝ) * (k * Real.log (M : ℝ)) := by ring
      _ ≤ (700 / 3 : ℝ) * (13 / 28800) := mul_le_mul_of_nonneg_left hk_log_le (by norm_num)
      _ ≤ (1 / 2 : ℝ) ^ 2 / 2 := by norm_num
  have hexp_pos : 0 ≤ Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (B_op / q + B_op / q * (1 / 2) / 3)) :=
    (Real.exp_pos _).le
  calc 2 * ((n₁ * n₂ : ℕ) : ℝ) *
        Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (B_op / q + B_op / q * (1 / 2) / 3))
      ≤ 2 * ((M : ℝ) ^ 2 *
        Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (B_op / q + B_op / q * (1 / 2) / 3))) := by
        nlinarith [hn_le, hexp_pos]
    _ ≤ 2 * (M : ℝ) ^ (-198 : ℤ) :=
        mul_le_mul_of_nonneg_left
          (sq_mul_exp_neg_div_le_pow hM_ge1 hdenom hc (by norm_num : (2 : ℝ) - 200 ≤ (-198 : ℤ)))
          (by norm_num)

private lemma golf_regime_setup {n₁ n₂ r : ℕ}
    (hn₁ : 4800 ≤ n₁) (hn₂ : 4800 ≤ n₂) (hr : 1 ≤ r)
    {M_mat : Matrix (Fin n₁) (Fin n₂) ℝ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hsvd : Matrix.IsPosCompactSVD U σ V M_mat)
    {q : ℝ}
    (hregime : (M_mat.incoherence * (r : ℝ) / (n₁ : ℝ) +
        M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)) / q ≤
      13 / (28800 * Real.log ((max n₁ n₂ : ℕ) : ℝ)))
    (hlog_pos : 0 < Real.log ((max n₁ n₂ : ℕ) : ℝ)) :
    let M : ℕ := max n₁ n₂
    let B_u : ℝ := M_mat.incoherence * (r : ℝ) / (n₁ : ℝ)
    let B_v : ℝ := M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)
    let B_inf_Z : ℝ := M_mat.incoherence * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))
    1 ≤ n₁ ∧ 1 ≤ n₂ ∧ (0 : ℝ) < n₁ ∧ (0 : ℝ) < n₂ ∧ (1 : ℝ) ≤ (M : ℝ) ∧
      (n₁ : ℝ) ≤ (M : ℝ) ∧ (n₂ : ℝ) ≤ (M : ℝ) ∧ 0 < M_mat.incoherence * (r : ℝ) ∧
      0 < B_u ∧ 0 < B_v ∧ 0 < B_inf_Z ∧
      ((B_u + B_v) / q) * Real.log (M : ℝ) ≤ 13 / 28800 ∧
      B_inf_Z ^ 2 = B_u * B_v ∧ Real.sqrt B_u * Real.sqrt B_v = B_inf_Z := by
  intro M B_u B_v B_inf_Z
  have hn₁_pos : 1 ≤ n₁ := by omega
  have hn₂_pos : 1 ≤ n₂ := by omega
  have hn₁_real_pos : (0 : ℝ) < n₁ := by positivity
  have hn₂_real_pos : (0 : ℝ) < n₂ := by positivity
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hn₁_le_M : (n₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left n₁ n₂
  have hn₂_le_M : (n₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right n₁ n₂
  have hinc_ge1 : 1 ≤ M_mat.incoherence :=
    Matrix.one_le_incoherence (X := M_mat) (by rw [hsvd.rank_eq]; exact hr)
  have hμr_pos : 0 < M_mat.incoherence * (r : ℝ) := by positivity
  have hBu_pos : 0 < B_u := div_pos hμr_pos hn₁_real_pos
  have hBv_pos : 0 < B_v := div_pos hμr_pos hn₂_real_pos
  have hBinf_pos : 0 < B_inf_Z := div_pos hμr_pos (Real.sqrt_pos.mpr (by positivity))
  have hk_log_le : ((B_u + B_v) / q) * Real.log (M : ℝ) ≤ 13 / 28800 :=
    (mul_le_mul_of_nonneg_right hregime hlog_pos.le).trans_eq (by field_simp [hlog_pos.ne'])
  have hBinf_sq_eq : B_inf_Z ^ 2 = B_u * B_v := by
    simp only [B_inf_Z, B_u, B_v, div_pow]
    rw [Real.sq_sqrt (by positivity)]; ring
  have hBrow_Bcol_eq : Real.sqrt B_u * Real.sqrt B_v = B_inf_Z := by
    rw [← Real.sqrt_mul hBu_pos.le, ← hBinf_sq_eq, Real.sqrt_sq hBinf_pos.le]
  exact ⟨hn₁_pos, hn₂_pos, hn₁_real_pos, hn₂_real_pos, hM_ge1, hn₁_le_M, hn₂_le_M, hμr_pos,
    hBu_pos, hBv_pos, hBinf_pos, hk_log_le, hBinf_sq_eq, hBrow_Bcol_eq⟩

private lemma golf_event2_prob_le {n₁ n₂ r : ℕ}
    (hn₁ : 4800 ≤ n₁) (hn₂ : 4800 ≤ n₂) (hr : 1 ≤ r)
    {M_mat : Matrix (Fin n₁) (Fin n₂) ℝ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hsvd : Matrix.IsPosCompactSVD U σ V M_mat)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hregime : (M_mat.incoherence * (r : ℝ) / (n₁ : ℝ) +
        M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)) / q ≤
      13 / (28800 * Real.log ((max n₁ n₂ : ℕ) : ℝ)))
    (hlog_pos : 0 < Real.log ((max n₁ n₂ : ℕ) : ℝ))
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (hgood : GolfGood U V M_mat.incoherence st) :
    let M : ℕ := max n₁ n₂
    let α : ℝ := (1 / 2 : ℝ) ^ st.1
    let Z : Matrix (Fin n₁) (Fin n₂) ℝ := U * Vᵀ - tangentProjUV U V st.2
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | (1 / 8 : ℝ) * α ≤ ‖Z - q⁻¹ • maskRestrict mask Z‖} ≤
      2 * (M : ℝ) ^ (-13 : ℤ) := by
  intro M α Z
  let B_u : ℝ := M_mat.incoherence * (r : ℝ) / (n₁ : ℝ)
  let B_v : ℝ := M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)
  let B_op : ℝ := B_u + B_v
  let B_row_Z : ℝ := Real.sqrt B_u
  let B_col_Z : ℝ := Real.sqrt B_v
  let B_inf_Z : ℝ := M_mat.incoherence * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))
  obtain ⟨hn₁_pos, hn₂_pos, hn₁_real_pos, hn₂_real_pos, hM_ge1, hn₁_le_M, hn₂_le_M, hμr_pos,
    hBu_pos, hBv_pos, hBinf_pos, hk_log_le, _, _⟩ :=
    golf_regime_setup hn₁ hn₂ hr hsvd hregime hlog_pos
  have hα_pos : 0 < α := by positivity
  have hBop_pos : 0 < B_op := add_pos hBu_pos hBv_pos
  have hBrow_pos : 0 < B_row_Z := Real.sqrt_pos.mpr hBu_pos
  have hBcol_pos : 0 < B_col_Z := Real.sqrt_pos.mpr hBv_pos
  let k : ℝ := B_op / q
  have hBinf_le_Bop : B_inf_Z ≤ (1 / 2) * B_op := by
    have hamgm : 2 * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) ≤ (n₁ : ℝ) + (n₂ : ℝ) := by
      nlinarith [sq_nonneg (Real.sqrt (n₁ : ℝ) - Real.sqrt (n₂ : ℝ)),
        Real.sq_sqrt hn₁_real_pos.le, Real.sq_sqrt hn₂_real_pos.le,
        Real.sqrt_mul hn₁_real_pos.le (n₂ : ℝ)]
    have hsqrt_pos : 0 < Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hinv : 1 / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) ≤
        (1 / 2) * (((n₁ : ℝ) + (n₂ : ℝ)) / ((n₁ : ℝ) * (n₂ : ℝ))) := by
      rw [div_le_iff₀ hsqrt_pos]
      calc (1 : ℝ) = ((n₁ : ℝ) * (n₂ : ℝ)) / ((n₁ : ℝ) * (n₂ : ℝ)) :=
        (div_self (by positivity)).symm
        _ = (2 * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))) /
              (2 * ((n₁ : ℝ) * (n₂ : ℝ))) := by
            rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; ring
        _ ≤ (((n₁ : ℝ) + (n₂ : ℝ)) * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))) /
              (2 * ((n₁ : ℝ) * (n₂ : ℝ))) := by gcongr
        _ = (1 / 2) * (((n₁ : ℝ) + (n₂ : ℝ)) / ((n₁ : ℝ) * (n₂ : ℝ))) *
              Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) := by ring
    calc B_inf_Z = (M_mat.incoherence * (r : ℝ)) * (1 / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))) := by
          ring
      _ ≤ (M_mat.incoherence * (r : ℝ)) *
            ((1 / 2) * (((n₁ : ℝ) + (n₂ : ℝ)) / ((n₁ : ℝ) * (n₂ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hinv hμr_pos.le
      _ = (1 / 2) * B_op := by simp only [B_op, B_u, B_v]; field_simp; ring
  rw [golfGood_def] at hgood
  rcases hgood with ⟨_, _, hgood_row, hgood_col, hgood_inf⟩
  have hconc := bernoulli_entrywise_opNorm_concentration hn₁_pos hn₂_pos hq₀ hq₁ Z
    (mul_nonneg hα_pos.le hBrow_pos.le) (mul_nonneg hα_pos.le hBcol_pos.le)
    (mul_nonneg hα_pos.le hBinf_pos.le) (by positivity : 0 ≤ (1 / 8 : ℝ) * α)
    hgood_row hgood_col hgood_inf
  refine hconc.trans ?_
  have hn_le : (n₁ : ℝ) + (n₂ : ℝ) ≤ 2 * (M : ℝ) := by linarith [hn₁_le_M, hn₂_le_M]
  let denom : ℝ := max ((α * B_row_Z) ^ 2 / q) ((α * B_col_Z) ^ 2 / q) +
    (α * B_inf_Z / q) * ((1 / 8) * α) / 3
  have hdenom_pos : 0 < denom := by positivity
  have hdenom_le : denom ≤ α ^ 2 * (49 / 48) * k := by
    have h1 : (α * B_row_Z) ^ 2 / q ≤ α ^ 2 * k := by
      rw [mul_pow, Real.sq_sqrt hBu_pos.le, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [hBv_pos]) hq₀.le)
        (sq_nonneg α)
    have h2 : (α * B_col_Z) ^ 2 / q ≤ α ^ 2 * k := by
      rw [mul_pow, Real.sq_sqrt hBv_pos.le, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [hBu_pos]) hq₀.le)
        (sq_nonneg α)
    have h3 : (α * B_inf_Z / q) * ((1 / 8) * α) / 3 ≤ α ^ 2 * (1 / 48) * k := by
      calc (α * B_inf_Z / q) * ((1 / 8) * α) / 3
          = α ^ 2 * (1 / 24) * (B_inf_Z / q) := by ring
        _ ≤ α ^ 2 * (1 / 24) * (((1 / 2) * B_op) / q) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBinf_le_Bop hq₀.le)
              (by positivity)
        _ = α ^ 2 * (1 / 48) * k := by simp only [k]; ring
    calc denom ≤ α ^ 2 * k + α ^ 2 * (1 / 48) * k := add_le_add (max_le h1 h2) h3
      _ = α ^ 2 * (49 / 48) * k := by ring
  have hc : 14 * Real.log (M : ℝ) * denom ≤ ((1 / 8 : ℝ) * α) ^ 2 / 2 := by
    calc 14 * Real.log (M : ℝ) * denom
        ≤ 14 * Real.log (M : ℝ) * (α ^ 2 * (49 / 48) * k) :=
          mul_le_mul_of_nonneg_left hdenom_le (by positivity)
      _ = α ^ 2 * (14 * (49 / 48) * (k * Real.log (M : ℝ))) := by ring
      _ ≤ α ^ 2 * (14 * (49 / 48) * (13 / 28800)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_log_le (by norm_num))
            (sq_nonneg α)
      _ ≤ ((1 / 8 : ℝ) * α) ^ 2 / 2 := by
          have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
          nlinarith
  have hexp_pos : 0 ≤ Real.exp (-(((1 / 8 : ℝ) * α) ^ 2 / 2) / denom) := (Real.exp_pos _).le
  calc ((n₁ : ℝ) + (n₂ : ℝ)) * Real.exp (-(((1 / 8 : ℝ) * α) ^ 2 / 2) / denom)
      ≤ 2 * ((M : ℝ) * Real.exp (-(((1 / 8 : ℝ) * α) ^ 2 / 2) / denom)) := by
        nlinarith [hn_le, hexp_pos]
    _ ≤ 2 * (M : ℝ) ^ (-13 : ℤ) :=
        mul_le_mul_of_nonneg_left
          (mul_exp_neg_div_le_pow hM_ge1 hdenom_pos hc (by norm_num : (1 : ℝ) - 14 ≤ (-13 : ℤ)))
          (by norm_num)

private lemma golf_event3a_prob_le {n₁ n₂ r : ℕ}
    (hn₁ : 4800 ≤ n₁) (hn₂ : 4800 ≤ n₂) (hr : 1 ≤ r)
    {M_mat : Matrix (Fin n₁) (Fin n₂) ℝ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hsvd : Matrix.IsPosCompactSVD U σ V M_mat)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hregime : (M_mat.incoherence * (r : ℝ) / (n₁ : ℝ) +
        M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)) / q ≤
      13 / (28800 * Real.log ((max n₁ n₂ : ℕ) : ℝ)))
    (hlog_pos : 0 < Real.log ((max n₁ n₂ : ℕ) : ℝ))
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (hgood : GolfGood U V M_mat.incoherence st)
    (a : Fin n₁) :
    let M : ℕ := max n₁ n₂
    let α : ℝ := (1 / 2 : ℝ) ^ st.1
    let Z : Matrix (Fin n₁) (Fin n₂) ℝ := U * Vᵀ - tangentProjUV U V st.2
    let B_row_Z : ℝ := Real.sqrt (M_mat.incoherence * (r : ℝ) / (n₁ : ℝ))
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | (1 / 4 : ℝ) * α * B_row_Z ≤
        Real.sqrt (∑ j : Fin n₂,
          (((Z - q⁻¹ • maskRestrict mask Z) * (V * Vᵀ)) a j) ^ 2)} ≤
      2 * (M : ℝ) ^ (-13 : ℤ) := by
  intro M α Z B_row_Z
  have hV := hsvd.2.1
  have hPV_symm : (V * Vᵀ)ᵀ = V * Vᵀ := by simp [Matrix.transpose_mul]
  have hPV_idem : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
  let B_u : ℝ := M_mat.incoherence * (r : ℝ) / (n₁ : ℝ)
  let B_v : ℝ := M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)
  let B_op : ℝ := B_u + B_v
  let B_col_Z : ℝ := Real.sqrt B_v
  let B_inf_Z : ℝ := M_mat.incoherence * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))
  obtain ⟨hn₁_pos, hn₂_pos, _, _, hM_ge1, _, hn₂_le_M, _, hBu_pos, hBv_pos, hBinf_pos,
    hk_log_le, hBinf_sq_eq, hBrow_Bcol_eq⟩ :=
    golf_regime_setup hn₁ hn₂ hr hsvd hregime hlog_pos
  have hα_pos : 0 < α := by positivity
  have hBrow_pos : 0 < B_row_Z := Real.sqrt_pos.mpr hBu_pos
  let k : ℝ := B_op / q
  rw [golfGood_def] at hgood
  rcases hgood with ⟨_, _, hgood_row, _, hgood_inf⟩
  have hconc := bernoulli_row_proj_norm_concentration hn₁_pos hn₂_pos hq₀ hq₁ Z (V * Vᵀ) hPV_symm
    hPV_idem a (mul_nonneg hα_pos.le hBrow_pos.le) hBv_pos.le
    (mul_nonneg hα_pos.le hBinf_pos.le) (by positivity : 0 ≤ (1 / 4 : ℝ) * α * B_row_Z)
    (hgood_row a) (IsPosCompactSVD.mul_transpose_diag_right_le_incoherence hsvd hr) (hgood_inf a)
  refine hconc.trans ?_
  have hn_le : 1 + (n₂ : ℝ) ≤ 2 * (M : ℝ) := by linarith [hn₂_le_M, hM_ge1]
  let t : ℝ := (1 / 4 : ℝ) * α * B_row_Z
  let denom : ℝ := (α * B_row_Z) ^ 2 * B_v / q +
    (α * B_inf_Z * Real.sqrt B_v / q) * t / 3
  have hdenom_pos : 0 < denom := by positivity
  have hprod_eq : (α * B_inf_Z * Real.sqrt B_v / q) * t / 3 =
      (1 / 12) * ((α * B_row_Z) ^ 2 * B_v / q) := by
    have h1 : Real.sqrt B_v * B_row_Z = B_inf_Z := by
      rw [mul_comm]; exact hBrow_Bcol_eq
    calc (α * B_inf_Z * Real.sqrt B_v / q) * ((1 / 4) * α * B_row_Z) / 3
        = (1 / 12) * (α ^ 2 * (B_inf_Z * (Real.sqrt B_v * B_row_Z)) / q) := by ring
      _ = (1 / 12) * (α ^ 2 * B_inf_Z ^ 2 / q) := by rw [h1, ← sq]
      _ = (1 / 12) * ((α * B_row_Z) ^ 2 * B_v / q) := by
          rw [hBinf_sq_eq, mul_pow, Real.sq_sqrt hBu_pos.le]; ring
  have hdenom_le : denom ≤ (α * B_row_Z) ^ 2 * (13 / 12) * k := by
    calc denom = (13 / 12) * ((α * B_row_Z) ^ 2 * (B_v / q)) := by
          simp only [denom]; rw [hprod_eq]; ring
      _ ≤ (13 / 12) * ((α * B_row_Z) ^ 2 * k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith [hBu_pos]) hq₀.le) (sq_nonneg _))
            (by norm_num)
      _ = (α * B_row_Z) ^ 2 * (13 / 12) * k := by ring
  have hc : 14 * Real.log (M : ℝ) * denom ≤ t ^ 2 / 2 := by
    calc 14 * Real.log (M : ℝ) * denom
        ≤ 14 * Real.log (M : ℝ) * ((α * B_row_Z) ^ 2 * (13 / 12) * k) :=
          mul_le_mul_of_nonneg_left hdenom_le (by positivity)
      _ = (α * B_row_Z) ^ 2 * (14 * (13 / 12) * (k * Real.log (M : ℝ))) := by ring
      _ ≤ (α * B_row_Z) ^ 2 * (14 * (13 / 12) * (13 / 28800)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_log_le (by norm_num))
            (sq_nonneg _)
      _ ≤ ((1 / 4 : ℝ) * α * B_row_Z) ^ 2 / 2 := by
          have hsq_nn : 0 ≤ (α * B_row_Z) ^ 2 := sq_nonneg _
          nlinarith
  have hexp_pos : 0 ≤ Real.exp (-(t ^ 2 / 2) / denom) := (Real.exp_pos _).le
  calc (1 + (n₂ : ℝ)) * Real.exp (-(t ^ 2 / 2) / denom)
      ≤ 2 * ((M : ℝ) * Real.exp (-(t ^ 2 / 2) / denom)) := by nlinarith [hn_le, hexp_pos]
    _ ≤ 2 * (M : ℝ) ^ (-13 : ℤ) :=
        mul_le_mul_of_nonneg_left
          (mul_exp_neg_div_le_pow hM_ge1 hdenom_pos hc (by norm_num : (1 : ℝ) - 14 ≤ (-13 : ℤ)))
          (by norm_num)

private lemma golf_event3b_prob_le {n₁ n₂ r : ℕ}
    (hn₁ : 4800 ≤ n₁) (hn₂ : 4800 ≤ n₂) (hr : 1 ≤ r)
    {M_mat : Matrix (Fin n₁) (Fin n₂) ℝ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hsvd : Matrix.IsPosCompactSVD U σ V M_mat)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hregime : (M_mat.incoherence * (r : ℝ) / (n₁ : ℝ) +
        M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)) / q ≤
      13 / (28800 * Real.log ((max n₁ n₂ : ℕ) : ℝ)))
    (hlog_pos : 0 < Real.log ((max n₁ n₂ : ℕ) : ℝ))
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (hgood : GolfGood U V M_mat.incoherence st)
    (b : Fin n₂) :
    let M : ℕ := max n₁ n₂
    let α : ℝ := (1 / 2 : ℝ) ^ st.1
    let Z : Matrix (Fin n₁) (Fin n₂) ℝ := U * Vᵀ - tangentProjUV U V st.2
    let B_col_Z : ℝ := Real.sqrt (M_mat.incoherence * (r : ℝ) / (n₂ : ℝ))
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | (1 / 4 : ℝ) * α * B_col_Z ≤
        Real.sqrt (∑ i : Fin n₁,
          (((U * Uᵀ) * (Z - q⁻¹ • maskRestrict mask Z)) i b) ^ 2)} ≤
      2 * (M : ℝ) ^ (-13 : ℤ) := by
  intro M α Z B_col_Z
  have hU := hsvd.1
  have hPU_symm : (U * Uᵀ)ᵀ = U * Uᵀ := by simp [Matrix.transpose_mul]
  have hPU_idem : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  let B_u : ℝ := M_mat.incoherence * (r : ℝ) / (n₁ : ℝ)
  let B_v : ℝ := M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)
  let B_op : ℝ := B_u + B_v
  let B_row_Z : ℝ := Real.sqrt B_u
  let B_inf_Z : ℝ := M_mat.incoherence * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))
  obtain ⟨hn₁_pos, hn₂_pos, _, _, hM_ge1, hn₁_le_M, _, _, hBu_pos, hBv_pos, hBinf_pos,
    hk_log_le, hBinf_sq_eq, hBrow_Bcol_eq⟩ :=
    golf_regime_setup hn₁ hn₂ hr hsvd hregime hlog_pos
  have hα_pos : 0 < α := by positivity
  have hBcol_pos : 0 < B_col_Z := Real.sqrt_pos.mpr hBv_pos
  let k : ℝ := B_op / q
  rw [golfGood_def] at hgood
  rcases hgood with ⟨_, _, _, hgood_col, hgood_inf⟩
  have hconc := bernoulli_col_proj_norm_concentration hn₁_pos hn₂_pos hq₀ hq₁ Z (U * Uᵀ) hPU_symm
    hPU_idem b (mul_nonneg hα_pos.le hBcol_pos.le) hBu_pos.le
    (mul_nonneg hα_pos.le hBinf_pos.le) (by positivity : 0 ≤ (1 / 4 : ℝ) * α * B_col_Z)
    (hgood_col b) (IsPosCompactSVD.mul_transpose_diag_le_incoherence hsvd hr)
    (fun i ↦ hgood_inf i b)
  refine hconc.trans ?_
  have hn_le : 1 + (n₁ : ℝ) ≤ 2 * (M : ℝ) := by linarith [hn₁_le_M, hM_ge1]
  let t : ℝ := (1 / 4 : ℝ) * α * B_col_Z
  let denom : ℝ := (α * B_col_Z) ^ 2 * B_u / q +
    (α * B_inf_Z * Real.sqrt B_u / q) * t / 3
  have hdenom_pos : 0 < denom := by positivity
  have hprod_eq : (α * B_inf_Z * Real.sqrt B_u / q) * t / 3 =
      (1 / 12) * ((α * B_col_Z) ^ 2 * B_u / q) := by
    have h1 : Real.sqrt B_u * B_col_Z = B_inf_Z := hBrow_Bcol_eq
    calc (α * B_inf_Z * Real.sqrt B_u / q) * ((1 / 4) * α * B_col_Z) / 3
        = (1 / 12) * (α ^ 2 * (B_inf_Z * (Real.sqrt B_u * B_col_Z)) / q) := by ring
      _ = (1 / 12) * (α ^ 2 * B_inf_Z ^ 2 / q) := by rw [h1, ← sq]
      _ = (1 / 12) * ((α * B_col_Z) ^ 2 * B_u / q) := by
          rw [hBinf_sq_eq, mul_pow, Real.sq_sqrt hBv_pos.le]; ring
  have hdenom_le : denom ≤ (α * B_col_Z) ^ 2 * (13 / 12) * k := by
    calc denom = (13 / 12) * ((α * B_col_Z) ^ 2 * (B_u / q)) := by
          simp only [denom]; rw [hprod_eq]; ring
      _ ≤ (13 / 12) * ((α * B_col_Z) ^ 2 * k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith [hBv_pos]) hq₀.le) (sq_nonneg _))
            (by norm_num)
      _ = (α * B_col_Z) ^ 2 * (13 / 12) * k := by ring
  have hc : 14 * Real.log (M : ℝ) * denom ≤ t ^ 2 / 2 := by
    calc 14 * Real.log (M : ℝ) * denom
        ≤ 14 * Real.log (M : ℝ) * ((α * B_col_Z) ^ 2 * (13 / 12) * k) :=
          mul_le_mul_of_nonneg_left hdenom_le (by positivity)
      _ = (α * B_col_Z) ^ 2 * (14 * (13 / 12) * (k * Real.log (M : ℝ))) := by ring
      _ ≤ (α * B_col_Z) ^ 2 * (14 * (13 / 12) * (13 / 28800)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_log_le (by norm_num))
            (sq_nonneg _)
      _ ≤ ((1 / 4 : ℝ) * α * B_col_Z) ^ 2 / 2 := by
          have hsq_nn : 0 ≤ (α * B_col_Z) ^ 2 := sq_nonneg _
          nlinarith
  have hexp_pos : 0 ≤ Real.exp (-(t ^ 2 / 2) / denom) := (Real.exp_pos _).le
  calc (1 + (n₁ : ℝ)) * Real.exp (-(t ^ 2 / 2) / denom)
      ≤ 2 * ((M : ℝ) * Real.exp (-(t ^ 2 / 2) / denom)) := by nlinarith [hn_le, hexp_pos]
    _ ≤ 2 * (M : ℝ) ^ (-13 : ℤ) :=
        mul_le_mul_of_nonneg_left
          (mul_exp_neg_div_le_pow hM_ge1 hdenom_pos hc (by norm_num : (1 : ℝ) - 14 ≤ (-13 : ℤ)))
          (by norm_num)

private lemma golf_event4_prob_le {n₁ n₂ r : ℕ}
    (hn₁ : 4800 ≤ n₁) (hn₂ : 4800 ≤ n₂) (hr : 1 ≤ r)
    {M_mat : Matrix (Fin n₁) (Fin n₂) ℝ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hsvd : Matrix.IsPosCompactSVD U σ V M_mat)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hregime : (M_mat.incoherence * (r : ℝ) / (n₁ : ℝ) +
        M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)) / q ≤
      13 / (28800 * Real.log ((max n₁ n₂ : ℕ) : ℝ)))
    (hlog_pos : 0 < Real.log ((max n₁ n₂ : ℕ) : ℝ))
    (hinc_r_le : M_mat.incoherence * (r : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ))
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (hgood : GolfGood U V M_mat.incoherence st)
    (p : Fin n₁ × Fin n₂) :
    let M : ℕ := max n₁ n₂
    let α : ℝ := (1 / 2 : ℝ) ^ st.1
    let Z : Matrix (Fin n₁) (Fin n₂) ℝ := U * Vᵀ - tangentProjUV U V st.2
    let B_inf_Z : ℝ := M_mat.incoherence * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | (1 / 2 : ℝ) * α * B_inf_Z ≤
        |tangentProjUV U V (Z - q⁻¹ • maskRestrict mask Z) p.1 p.2|} ≤
      6 * (M : ℝ) ^ (-27 : ℤ) := by
  intro M α Z B_inf_Z
  have hU := hsvd.1
  have hV := hsvd.2.1
  have hPU_symm : (U * Uᵀ)ᵀ = U * Uᵀ := by simp [Matrix.transpose_mul]
  have hPV_symm : (V * Vᵀ)ᵀ = V * Vᵀ := by simp [Matrix.transpose_mul]
  have hPU_idem : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have hPV_idem : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
  let B_u : ℝ := M_mat.incoherence * (r : ℝ) / (n₁ : ℝ)
  let B_v : ℝ := M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)
  let B_op : ℝ := B_u + B_v
  let B_row_Z : ℝ := Real.sqrt B_u
  let B_col_Z : ℝ := Real.sqrt B_v
  obtain ⟨hn₁_pos, hn₂_pos, _, _, hM_ge1, _, _, _, hBu_pos, hBv_pos, hBinf_pos,
    hk_log_le, hBinf_sq_eq, _⟩ :=
    golf_regime_setup hn₁ hn₂ hr hsvd hregime hlog_pos
  have hα_pos : 0 < α := by positivity
  have hBrow_pos : 0 < B_row_Z := Real.sqrt_pos.mpr hBu_pos
  have hBcol_pos : 0 < B_col_Z := Real.sqrt_pos.mpr hBv_pos
  let k : ℝ := B_op / q
  rw [golfGood_def] at hgood
  rcases hgood with ⟨_, _, hgood_row, hgood_col, hgood_inf⟩
  let t : ℝ := (1 / 6 : ℝ) * α * B_inf_Z
  have hconc := bernoulli_tangent_entry_concentration hn₁_pos hn₂_pos hq₀ hq₁ Z
    (U * Uᵀ) hPU_symm hPU_idem (V * Vᵀ) hPV_symm hPV_idem p.1 p.2
    (mul_nonneg hα_pos.le hBrow_pos.le) (mul_nonneg hα_pos.le hBcol_pos.le)
    hBu_pos.le hBv_pos.le (mul_nonneg hα_pos.le hBinf_pos.le) (by positivity : 0 ≤ t)
    (hgood_row p.1) (hgood_col p.2)
    (IsPosCompactSVD.abs_mul_transpose_le_incoherence hsvd hr p.1)
    (fun j ↦ IsPosCompactSVD.abs_mul_transpose_right_le_incoherence hsvd hr j p.2)
    (IsPosCompactSVD.mul_transpose_diag_le_incoherence hsvd hr p.1)
    (IsPosCompactSVD.mul_transpose_diag_right_le_incoherence hsvd hr p.2)
    (IsPosCompactSVD.abs_mul_transpose_le_one hsvd p.1)
    (fun j ↦ IsPosCompactSVD.abs_mul_transpose_right_le_one hsvd j p.2)
    hgood_inf
  have hset :
      {mask | (1 / 2 : ℝ) * α * B_inf_Z ≤
        |tangentProjUV U V (Z - q⁻¹ • maskRestrict mask Z) p.1 p.2|} =
      {mask | 3 * t ≤
        |((fun H : Matrix (Fin n₁) (Fin n₂) ℝ ↦
            U * Uᵀ * H + H * (V * Vᵀ) - U * Uᵀ * H * (V * Vᵀ))
          (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0)) p.1 p.2|} := by
    ext mask; simp only [Set.mem_ofPred_eq, tangentProjUV_def, maskRestrict_def]
    have h3t : 3 * t = (1 / 2) * α * B_inf_Z := by simp only [t]; ring
    rw [h3t]
  rw [hset]
  refine hconc.trans ?_
  let V_max : ℝ := max (max ((α * B_col_Z) ^ 2 * B_u ^ 2 / q) ((α * B_row_Z) ^ 2 * B_v ^ 2 / q))
    ((α * B_inf_Z) ^ 2 * B_u * B_v / q)
  let M_max : ℝ := max (α * B_inf_Z * B_u / q) (α * B_inf_Z * B_v / q)
  have hdenom_pos : 0 < V_max + M_max * t / 3 := by positivity
  have hBu_le : B_u ≤ B_op := by simp only [B_op]; linarith [hBv_pos]
  have hBv_le : B_v ≤ B_op := by simp only [B_op]; linarith [hBu_pos]
  have hBuBv_le : B_u * B_v ≤ B_op := by
    have hinc_sum : M_mat.incoherence * (r : ℝ) ≤ (n₁ : ℝ) + (n₂ : ℝ) :=
      hinc_r_le.trans (by exact_mod_cast (by omega : max n₁ n₂ ≤ n₁ + n₂))
    calc B_u * B_v = (M_mat.incoherence * (r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) *
          (M_mat.incoherence * (r : ℝ)) := by simp only [B_u, B_v]; ring
      _ ≤ (M_mat.incoherence * (r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * ((n₁ : ℝ) + (n₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left hinc_sum (by positivity)
      _ = B_op := by simp only [B_op, B_u, B_v]; field_simp; ring
  have hVmax_le : V_max ≤ (α * B_inf_Z) ^ 2 * k := by
    refine max_le (max_le ?_ ?_) ?_
    · calc (α * B_col_Z) ^ 2 * B_u ^ 2 / q
          = (α * B_inf_Z) ^ 2 * (B_u / q) := by
            rw [mul_pow, Real.sq_sqrt hBv_pos.le, mul_pow, hBinf_sq_eq]; ring
        _ ≤ (α * B_inf_Z) ^ 2 * k :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBu_le hq₀.le) (sq_nonneg _)
    · calc (α * B_row_Z) ^ 2 * B_v ^ 2 / q
          = (α * B_inf_Z) ^ 2 * (B_v / q) := by
            rw [mul_pow, Real.sq_sqrt hBu_pos.le, mul_pow, hBinf_sq_eq]; ring
        _ ≤ (α * B_inf_Z) ^ 2 * k :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBv_le hq₀.le) (sq_nonneg _)
    · calc (α * B_inf_Z) ^ 2 * B_u * B_v / q
          = (α * B_inf_Z) ^ 2 * (B_u * B_v / q) := by ring
        _ ≤ (α * B_inf_Z) ^ 2 * k :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBuBv_le hq₀.le) (sq_nonneg _)
  have hMmax_le : M_max ≤ α * B_inf_Z * k := by
    refine max_le ?_ ?_
    · calc α * B_inf_Z * B_u / q = α * B_inf_Z * (B_u / q) := by ring
        _ ≤ α * B_inf_Z * k :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBu_le hq₀.le) (by positivity)
    · calc α * B_inf_Z * B_v / q = α * B_inf_Z * (B_v / q) := by ring
        _ ≤ α * B_inf_Z * k :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hBv_le hq₀.le) (by positivity)
  have hdenom_le : V_max + M_max * t / 3 ≤ (α * B_inf_Z) ^ 2 * (19 / 18) * k := by
    have hMt : M_max * t / 3 ≤ (α * B_inf_Z) ^ 2 * (1 / 18) * k := by
      calc M_max * t / 3 ≤ (α * B_inf_Z * k) * ((1 / 6) * α * B_inf_Z) / 3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMmax_le (by positivity))
              (by norm_num)
        _ = (α * B_inf_Z) ^ 2 * (1 / 18) * k := by ring
    linarith [hVmax_le, hMt]
  have hc : 27 * Real.log (M : ℝ) * (V_max + M_max * t / 3) ≤ t ^ 2 / 2 := by
    calc 27 * Real.log (M : ℝ) * (V_max + M_max * t / 3)
        ≤ 27 * Real.log (M : ℝ) * ((α * B_inf_Z) ^ 2 * (19 / 18) * k) :=
          mul_le_mul_of_nonneg_left hdenom_le (by positivity)
      _ = (α * B_inf_Z) ^ 2 * (27 * (19 / 18) * (k * Real.log (M : ℝ))) := by ring
      _ ≤ (α * B_inf_Z) ^ 2 * (27 * (19 / 18) * (13 / 28800)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_log_le (by norm_num))
            (sq_nonneg _)
      _ ≤ t ^ 2 / 2 := by
          have hsq_nn : 0 ≤ (α * B_inf_Z) ^ 2 := sq_nonneg _
          simp only [t]; nlinarith
  exact mul_le_mul_of_nonneg_left
    (exp_neg_div_le_pow hM_ge1 hdenom_pos hc (by norm_num : -(27 : ℝ) ≤ (-27 : ℤ)))
    (by norm_num)

/-- Single-step union bound on the probability that a golfing layer violates
`Optimization.GolfStepOK` starting from a `Optimization.GolfGood` state in the Chen regime. -/
theorem golfStep_bad_prob_le {n₁ n₂ r : ℕ}
    (hn₁ : 4800 ≤ n₁) (hn₂ : 4800 ≤ n₂) (hr : 1 ≤ r)
    {M_mat : Matrix (Fin n₁) (Fin n₂) ℝ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hsvd : Matrix.IsPosCompactSVD U σ V M_mat)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hregime : (M_mat.incoherence * (r : ℝ) / (n₁ : ℝ) +
        M_mat.incoherence * (r : ℝ) / (n₂ : ℝ)) / q ≤
      13 / (28800 * Real.log ((max n₁ n₂ : ℕ) : ℝ)))
    (hlog_pos : 0 < Real.log ((max n₁ n₂ : ℕ) : ℝ))
    (hinc_r_le : M_mat.incoherence * (r : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ))
    (st : ℕ × Matrix (Fin n₁) (Fin n₂) ℝ) (hgood : GolfGood U V M_mat.incoherence st) :
    let M : ℕ := max n₁ n₂
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | ¬ GolfStepOK U V M_mat.incoherence q st mask} ≤
      2 * (M : ℝ) ^ (-198 : ℤ) + 2 * (M : ℝ) ^ (-13 : ℤ) +
        4 * (M : ℝ) ^ (-12 : ℤ) + 6 * (M : ℝ) ^ (-25 : ℤ) := by
  intro M
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hn₁_le_M : (n₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left n₁ n₂
  have hn₂_le_M : (n₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right n₁ n₂
  let μ := bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁
  let α : ℝ := (1 / 2 : ℝ) ^ st.1
  let Z : Matrix (Fin n₁) (Fin n₂) ℝ := U * Vᵀ - tangentProjUV U V st.2
  let H : (Fin n₁ × Fin n₂ → Bool) → Matrix (Fin n₁) (Fin n₂) ℝ :=
    fun mask ↦ Z - q⁻¹ • maskRestrict mask Z
  let B_row_Z : ℝ := Real.sqrt (M_mat.incoherence * (r : ℝ) / (n₁ : ℝ))
  let B_col_Z : ℝ := Real.sqrt (M_mat.incoherence * (r : ℝ) / (n₂ : ℝ))
  let B_inf_Z : ℝ := M_mat.incoherence * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))
  let E1 : Set (Fin n₁ × Fin n₂ → Bool) :=
    {mask | ∃ X : Matrix (Fin n₁) (Fin n₂) ℝ, (1 / 2 : ℝ) * Matrix.matrixFrobNorm X <
      Matrix.matrixFrobNorm (tangentProjUV U V X -
        q⁻¹ • tangentProjUV U V (maskRestrict mask (tangentProjUV U V X)))}
  let E2 : Set (Fin n₁ × Fin n₂ → Bool) := {mask | (1 / 8 : ℝ) * α ≤ ‖H mask‖}
  let E3a : Fin n₁ → Set (Fin n₁ × Fin n₂ → Bool) := fun a ↦
    {mask | (1 / 4 : ℝ) * α * B_row_Z ≤
      Real.sqrt (∑ j : Fin n₂, ((H mask * (V * Vᵀ)) a j) ^ 2)}
  let E3b : Fin n₂ → Set (Fin n₁ × Fin n₂ → Bool) := fun b ↦
    {mask | (1 / 4 : ℝ) * α * B_col_Z ≤
      Real.sqrt (∑ i : Fin n₁, (((U * Uᵀ) * H mask) i b) ^ 2)}
  let E4 : Fin n₁ × Fin n₂ → Set (Fin n₁ × Fin n₂ → Bool) := fun p ↦
    {mask | (1 / 2 : ℝ) * α * B_inf_Z ≤ |tangentProjUV U V (H mask) p.1 p.2|}
  have hE1 : μ.real E1 ≤ 2 * (M : ℝ) ^ (-198 : ℤ) :=
    golf_event1_prob_le hn₁ hn₂ hr hsvd hq₀ hq₁ hregime hlog_pos
  have hE2 : μ.real E2 ≤ 2 * (M : ℝ) ^ (-13 : ℤ) :=
    golf_event2_prob_le hn₁ hn₂ hr hsvd hq₀ hq₁ hregime hlog_pos st hgood
  have hE3a (a : Fin n₁) : μ.real (E3a a) ≤ 2 * (M : ℝ) ^ (-13 : ℤ) :=
    golf_event3a_prob_le hn₁ hn₂ hr hsvd hq₀ hq₁ hregime hlog_pos st hgood a
  have hE3b (b : Fin n₂) : μ.real (E3b b) ≤ 2 * (M : ℝ) ^ (-13 : ℤ) :=
    golf_event3b_prob_le hn₁ hn₂ hr hsvd hq₀ hq₁ hregime hlog_pos st hgood b
  have hE4 (p : Fin n₁ × Fin n₂) : μ.real (E4 p) ≤ 6 * (M : ℝ) ^ (-27 : ℤ) :=
    golf_event4_prob_le hn₁ hn₂ hr hsvd hq₀ hq₁ hregime hlog_pos hinc_r_le st hgood p
  have hbad_sub : {mask | ¬ GolfStepOK U V M_mat.incoherence q st mask} ⊆
      E1 ∪ E2 ∪ (⋃ a : Fin n₁, E3a a) ∪ (⋃ b : Fin n₂, E3b b) ∪
        (⋃ p : Fin n₁ × Fin n₂, E4 p) := by
    intro mask hbad
    rw [Set.mem_ofPred_eq, golfStepOK_def] at hbad
    by_contra hnot
    dsimp only [E1, E2, E3a, E3b, E4] at hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_lt, not_le] at hnot
    rcases hnot with ⟨⟨⟨⟨h1, h2⟩, h3a⟩, h3b⟩, h4⟩
    exact hbad ⟨fun X ↦ h1 X, h2.le, fun a ↦ (h3a a).le, fun b ↦ (h3b b).le,
      fun a b ↦ (h4 (a, b)).le⟩
  have hsum_E3a : ∑ _a : Fin n₁, 2 * (M : ℝ) ^ (-13 : ℤ) ≤ 2 * (M : ℝ) ^ (-12 : ℤ) := by
    calc ∑ _a : Fin n₁, 2 * (M : ℝ) ^ (-13 : ℤ)
        = (n₁ : ℝ) * (2 * (M : ℝ) ^ (-13 : ℤ)) := by simp
      _ ≤ (M : ℝ) * (2 * (M : ℝ) ^ (-13 : ℤ)) :=
          mul_le_mul_of_nonneg_right hn₁_le_M (by positivity)
      _ = 2 * ((M : ℝ) ^ (1 : ℤ) * (M : ℝ) ^ (-13 : ℤ)) := by rw [zpow_one]; ring
      _ = 2 * (M : ℝ) ^ (-12 : ℤ) := by rw [← zpow_add₀ hM_ne]; norm_num
  have hsum_E3b : ∑ _b : Fin n₂, 2 * (M : ℝ) ^ (-13 : ℤ) ≤ 2 * (M : ℝ) ^ (-12 : ℤ) := by
    calc ∑ _b : Fin n₂, 2 * (M : ℝ) ^ (-13 : ℤ)
        = (n₂ : ℝ) * (2 * (M : ℝ) ^ (-13 : ℤ)) := by simp
      _ ≤ (M : ℝ) * (2 * (M : ℝ) ^ (-13 : ℤ)) :=
          mul_le_mul_of_nonneg_right hn₂_le_M (by positivity)
      _ = 2 * ((M : ℝ) ^ (1 : ℤ) * (M : ℝ) ^ (-13 : ℤ)) := by rw [zpow_one]; ring
      _ = 2 * (M : ℝ) ^ (-12 : ℤ) := by rw [← zpow_add₀ hM_ne]; norm_num
  have hsum_E4 : ∑ _p : Fin n₁ × Fin n₂, 6 * (M : ℝ) ^ (-27 : ℤ) ≤ 6 * (M : ℝ) ^ (-25 : ℤ) := by
    have hn_le : ((n₁ * n₂ : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
      push_cast; rw [sq]; exact mul_le_mul hn₁_le_M hn₂_le_M (by positivity) hM_pos.le
    calc ∑ _p : Fin n₁ × Fin n₂, 6 * (M : ℝ) ^ (-27 : ℤ)
        = ((n₁ * n₂ : ℕ) : ℝ) * (6 * (M : ℝ) ^ (-27 : ℤ)) := by simp [Fintype.card_prod]
      _ ≤ (M : ℝ) ^ 2 * (6 * (M : ℝ) ^ (-27 : ℤ)) :=
          mul_le_mul_of_nonneg_right hn_le (by positivity)
      _ = 6 * ((M : ℝ) ^ (2 : ℤ) * (M : ℝ) ^ (-27 : ℤ)) := by
          rw [mul_left_comm, zpow_two, sq]
      _ = 6 * (M : ℝ) ^ (-25 : ℤ) := by rw [← zpow_add₀ hM_ne]; norm_num
  have hunion := (measureReal_mono hbad_sub).trans
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add
          ((measureReal_union_le _ _).trans (add_le_add hE1 hE2))
          ((measureReal_iUnion_fintype_le E3a).trans
            ((Finset.sum_le_sum fun a _ ↦ hE3a a).trans hsum_E3a))))
        ((measureReal_iUnion_fintype_le E3b).trans
          ((Finset.sum_le_sum fun b _ ↦ hE3b b).trans hsum_E3b))))
      ((measureReal_iUnion_fintype_le E4).trans
        ((Finset.sum_le_sum fun p _ ↦ hE4 p).trans hsum_E4))))
  linarith

end StepProbability

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Concrete rank-1 `Fin 2 × Fin 2` witness exercising `PaperLib.Optimization.golfGood_init`,
`PaperLib.Optimization.golfStepOK_def`, and `PaperLib.Optimization.golfGood_step` with a
non-trivial step output. -/
private theorem golf_fin_two_witness :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt 2
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt 2
    let M_mat : Matrix (Fin 2) (Fin 2) ℝ := U * Matrix.diagonal σ * Vᵀ
    let mask : Fin 2 × Fin 2 → Bool := fun _ ↦ true
    Matrix.IsPosCompactSVD U σ V M_mat ∧
      M_mat ≠ 0 ∧
      GolfGood U V M_mat.incoherence (0, 0) ∧
      GolfStepOK U V M_mat.incoherence 1 (0, 0) mask ∧
      GolfGood U V M_mat.incoherence (golfStep U V 1 (0, 0) mask) ∧
      (golfStep U V 1 (0, 0) mask).2 ≠ 0 := by
  intro U σ V M_mat mask
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← sq, inv_pow, hsqrt_sq]; norm_num
  have hU : Uᵀ * U = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, hinv]
  have hV : Vᵀ * V = 1 := hU
  have hsvd : Matrix.IsPosCompactSVD U σ V M_mat := ⟨hU, hV, fun _ ↦ one_pos, rfl⟩
  have hM_ne : M_mat ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [M_mat, U, V, σ, Matrix.mul_apply, hinv] at h00
  have hinc : 0 ≤ M_mat.incoherence :=
    zero_le_one.trans (Matrix.one_le_incoherence (X := M_mat) (by rw [hsvd.rank_eq]))
  have hinit : GolfGood U V M_mat.incoherence (0, 0) := golfGood_init le_rfl hsvd
  have hZ0 : U * Vᵀ - tangentProjUV U V (0 : Matrix (Fin 2) (Fin 2) ℝ) = U * Vᵀ := by
    simp [tangentProjUV_zero]
  have hH0 : U * Vᵀ - (1 : ℝ)⁻¹ • maskRestrict mask (U * Vᵀ) = 0 := by
    ext i j; simp [mask, maskRestrict_apply]
  have hstep_ok : GolfStepOK U V M_mat.incoherence 1 (0, 0) mask := by
    rw [golfStepOK_def]
    refine ⟨fun X ↦ ?_, ?_, fun a ↦ ?_, fun b ↦ ?_, fun a b ↦ ?_⟩
    · have h1 : maskRestrict mask (tangentProjUV U V X) =
          tangentProjUV U V X := by
        ext i j; simp [mask, maskRestrict_apply]
      rw [h1, inv_one, one_smul, tangentProjUV_idem hU hV X, sub_self,
        Matrix.matrixFrobNorm_zero]
      exact mul_nonneg (by norm_num) (Matrix.matrixFrobNorm_nonneg X)
    · rw [hZ0, hH0, norm_zero]; norm_num
    · rw [hZ0, hH0, Matrix.zero_mul]
      simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.sqrt_zero]
      positivity
    · rw [hZ0, hH0, Matrix.mul_zero]
      simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.sqrt_zero]
      positivity
    · rw [hZ0, hH0, tangentProjUV_zero]
      simp only [Matrix.zero_apply, abs_zero]
      positivity
  have hgood_next : GolfGood U V M_mat.incoherence (golfStep U V 1 (0, 0) mask) :=
    golfGood_step le_rfl hsvd 1 (0, 0) mask hinit hstep_ok
  have hW_ne : (golfStep U V 1 (0, 0) mask).2 ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [golfStep_snd, tangentProjUV_zero, maskRestrict_apply, mask, U, V,
      Matrix.mul_apply, hinv] at h00
  exact ⟨hsvd, hM_ne, hinit, hstep_ok, hgood_next, hW_ne⟩

end Witness

end PaperLib.Optimization
