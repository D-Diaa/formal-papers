module

public import PaperLib.Analysis.Matrix.AlmostOrthogonal
public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import PaperLib.Probability.RandomMatrix.RandomRoundingNet
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Matrix, Subspace, and Weighted Essential Least Common Denominators

This module develops the matrix, subspace, and weighted essential Least Common Denominators (LCD)
in Euclidean space, built on the Euclidean torus distance `ProbabilityTheory.torusNorm` and the
positive logarithm `Real.posLog`.

## Main declarations

* `ProbabilityTheory.matrixLCD`: essential LCD of a real `m × n` matrix `V` with parameters
  `L₀, α₀`, together with nonnegativity, zero/negation invariance, nonemptiness, infimum
  characterizations, parameter antitonicity, positive rescaling, spectral-norm lower bound
  `ProbabilityTheory.div_le_matrixLCD`, and strict positivity `ProbabilityTheory.matrixLCD_pos`.
* `ProbabilityTheory.subspaceLCD`: essential LCD of a subspace
  `E : Submodule ℝ (EuclideanSpace ℝ (Fin n))`, with nonemptiness, infimum characterizations,
  antitonicity in both `α₀` and `E`, the lower bound `L₀ / α₀ ≤ subspaceLCD L₀ α₀ E`, positivity,
  and isometric identification `ProbabilityTheory.matrixLCD_eq_subspaceLCD_of_isOrthonormalFrame`.
* `ProbabilityTheory.weightedMatrixLCD`: weighted essential LCD for a tuple of vectors with
  positive weights `t`, with nonemptiness, infimum characterizations, parameter antitonicity,
  and two-sided equivalence with `matrixLCD` under `Matrix.IsAlmostOrthogonal`
  (`ProbabilityTheory.weightedMatrixLCD_bounds_of_isAlmostOrthogonal` and
  `ProbabilityTheory.weightedMatrixLCD_bounds_quarter`).
* `ProbabilityTheory.matrixLCD_one_witness`, `ProbabilityTheory.subspaceLCD_top_witness`,
  `ProbabilityTheory.weightedMatrixLCD_basis_witness`: concrete positive and sharpness witnesses
  on `ℝ²`.

## Implementation notes

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace ProbabilityTheory

open scoped Matrix

/-! ### Private Auxiliary Lemmas -/

private lemma toEuclideanLin_eq_toLp_mulVec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (θ : EuclideanSpace ℝ (Fin b)) :
    A.toEuclideanLin θ = WithLp.toLp 2 (A *ᵥ θ.ofLp) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma exists_pos_lt_mul_sqrt_posLog {L₀ α₀ b M : ℝ}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ M < L₀ * Real.sqrt (Real.posLog (α₀ * (c * b) / L₀)) := by
  let t : ℝ := (M / L₀) ^ 2 + 1
  have ht_pos : 0 < t := by positivity
  let c : ℝ := L₀ * Real.exp t / (α₀ * b)
  have hc_pos : 0 < c := div_pos (mul_pos hL₀ (Real.exp_pos t)) (mul_pos hα₀ hb)
  refine ⟨c, hc_pos, ?_⟩
  have harg : α₀ * (c * b) / L₀ = Real.exp t := by
    dsimp only [c]
    field_simp [hL₀.ne', hα₀.ne', hb.ne']
  have hexp_ge : 1 ≤ |Real.exp t| := by
    rw [abs_of_pos (Real.exp_pos t)]
    exact Real.one_le_exp ht_pos.le
  have hposLog : Real.posLog (α₀ * (c * b) / L₀) = t := by
    rw [harg, Real.posLog_eq_log hexp_ge, Real.log_exp]
  rw [hposLog]
  have hdiv_nn : 0 ≤ M / L₀ := div_nonneg hM hL₀.le
  have hlt_sq : (M / L₀) ^ 2 < t := by dsimp only [t]; linarith
  have hlt_sqrt : M / L₀ < Real.sqrt t := by
    rw [← Real.sqrt_sq hdiv_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  have hmul := mul_lt_mul_of_pos_left hlt_sqrt hL₀
  rwa [mul_div_cancel₀ M hL₀.ne'] at hmul

private lemma posLog_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.posLog x ≤ Real.posLog y :=
  Real.posLog_le_posLog (by linarith) hxy

private lemma mul_sqrt_posLog_mono {L₀ x y : ℝ} (hL₀ : 0 < L₀) (hx : 0 ≤ x) (hxy : x ≤ y) :
    L₀ * Real.sqrt (Real.posLog x) ≤ L₀ * Real.sqrt (Real.posLog y) :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (posLog_mono_nonneg hx hxy)) hL₀.le

private lemma posLog_eq_zero_of_nonneg_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.posLog x = 0 :=
  (Real.posLog_eq_zero_iff x).mpr (by rwa [abs_of_nonneg hx0])

private lemma matrix_of_transpose_mulVec {n l : ℕ} (v : Fin l → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin l)) :
    (Matrix.of fun j i ↦ (v j).ofLp i)ᵀ *ᵥ θ.ofLp =
      (∑ j : Fin l, θ.ofLp j • v j).ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma matrix_of_ne_zero_of_vec_ne_zero {n l : ℕ} {v : Fin l → EuclideanSpace ℝ (Fin n)}
    {j₀ : Fin l} (hv : v j₀ ≠ 0) :
    (Matrix.of fun j i ↦ (v j).ofLp i) ≠ 0 := by
  intro h0
  apply hv
  ext i
  have hij := congrFun (congrFun h0 j₀) i
  simpa [Matrix.of_apply] using hij

/-! ### 1. Matrix Essential Least Common Denominator -/

section MatrixLCD

/-- The **matrix essential Least Common Denominator** of a real `m × n` matrix `V` with
parameters `L₀, α₀`. -/
noncomputable def matrixLCD {m n : ℕ} (L₀ α₀ : ℝ) (V : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin m),
    ‖θ‖ = r ∧
    torusNorm (Vᵀ *ᵥ θ.ofLp) <
      L₀ * Real.sqrt (Real.posLog (α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ / L₀))}

/-- Definitional expansion of `ProbabilityTheory.matrixLCD`. -/
theorem matrixLCD_def {m n : ℕ} (L₀ α₀ : ℝ) (V : Matrix (Fin m) (Fin n) ℝ) :
    matrixLCD L₀ α₀ V =
      sInf {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin m),
        ‖θ‖ = r ∧
        torusNorm (Vᵀ *ᵥ θ.ofLp) <
          L₀ * Real.sqrt (Real.posLog (α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ / L₀))} := by
  rfl

private lemma bddBelow_matrixLCD_set {m n : ℕ} (L₀ α₀ : ℝ) (V : Matrix (Fin m) (Fin n) ℝ) :
    BddBelow {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin m),
      ‖θ‖ = r ∧
      torusNorm (Vᵀ *ᵥ θ.ofLp) <
        L₀ * Real.sqrt (Real.posLog (α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ / L₀))} :=
  ⟨0, fun _ ⟨θ, hθ, _⟩ ↦ hθ ▸ norm_nonneg θ⟩

/-- `matrixLCD L₀ α₀ V` is always nonnegative. -/
theorem matrixLCD_nonneg {m n : ℕ} (L₀ α₀ : ℝ) (V : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixLCD L₀ α₀ V :=
  Real.sInf_nonneg fun _ ⟨θ, hθ, _⟩ ↦ hθ ▸ norm_nonneg θ

/-- The matrix essential LCD of the zero matrix is `0`. -/
@[simp, grind =]
theorem matrixLCD_zero {m n : ℕ} (L₀ α₀ : ℝ) :
    matrixLCD L₀ α₀ (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  have hempty : {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin m),
      ‖θ‖ = r ∧
      torusNorm ((0 : Matrix (Fin m) (Fin n) ℝ)ᵀ *ᵥ θ.ofLp) <
        L₀ * Real.sqrt (Real.posLog
          (α₀ * ‖WithLp.toLp 2 ((0 : Matrix (Fin m) (Fin n) ℝ)ᵀ *ᵥ θ.ofLp)‖ / L₀))} = ∅ := by
    ext r
    simp [Real.posLog_zero]
  rw [matrixLCD_def, hempty, Real.sInf_empty]

/-- Negation invariance of `matrixLCD`. -/
@[simp, grind =]
theorem matrixLCD_neg {m n : ℕ} (L₀ α₀ : ℝ) (V : Matrix (Fin m) (Fin n) ℝ) :
    matrixLCD L₀ α₀ (-V) = matrixLCD L₀ α₀ V := by
  rw [matrixLCD_def, matrixLCD_def]
  congr 1
  ext r
  simp [Matrix.transpose_neg, Matrix.neg_mulVec, torusNorm_neg, WithLp.toLp_neg, norm_neg]

/-- When `0 < L₀`, `0 < α₀`, and `V ≠ 0`, the defining set of `matrixLCD L₀ α₀ V` is nonempty. -/
theorem matrixLCD_set_nonempty {m n : ℕ} {L₀ α₀ : ℝ} {V : Matrix (Fin m) (Fin n) ℝ}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hV : V ≠ 0) :
    {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin m),
      ‖θ‖ = r ∧
      torusNorm (Vᵀ *ᵥ θ.ofLp) <
        L₀ * Real.sqrt (Real.posLog (α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ / L₀))}.Nonempty := by
  have hex : ∃ i : Fin m, ∃ j : Fin n, V i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hV (Matrix.ext fun i j ↦ h i j)
  rcases hex with ⟨i₀, j₀, hij⟩
  let θ₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Vᵀ *ᵥ θ₀.ofLp)
  have hw_ne : w ≠ 0 := by
    intro h0
    have hj : w.ofLp j₀ = 0 := by rw [h0]; rfl
    have hval : (Vᵀ *ᵥ θ₀.ofLp) j₀ = V i₀ j₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, θ₀]
      rw [Finset.sum_eq_single i₀]
      · simp [EuclideanSpace.single]
      · intro k _ hki
        simp [EuclideanSpace.single, hki]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i₀))
    exact hij (by simpa [w, hval] using hj)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  obtain ⟨c, hc_pos, hc_lt⟩ := exists_pos_lt_mul_sqrt_posLog hL₀ hα₀ hw_pos
    (div_nonneg (Real.sqrt_nonneg n) zero_le_two)
  refine ⟨‖c • θ₀‖, c • θ₀, rfl, ?_⟩
  have hmul : Vᵀ *ᵥ (c • θ₀).ofLp = c • (Vᵀ *ᵥ θ₀.ofLp) := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul]
  have hnorm : ‖WithLp.toLp 2 (Vᵀ *ᵥ (c • θ₀).ofLp)‖ = c * ‖w‖ := by
    rw [hmul, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc_pos.le]
  have htn : torusNorm (Vᵀ *ᵥ (c • θ₀).ofLp) ≤ Real.sqrt n / 2 := by
    simpa [Fintype.card_fin] using torusNorm_le_sqrt_card_div_two (Vᵀ *ᵥ (c • θ₀).ofLp)
  rw [hnorm]
  exact htn.trans_lt hc_lt

/-- Any vector `θ` witnessing the strict torus-norm inequality bounds `matrixLCD L₀ α₀ V`
from above by `‖θ‖`. -/
theorem matrixLCD_le_of_lt {m n : ℕ} {L₀ α₀ : ℝ} {V : Matrix (Fin m) (Fin n) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)}
    (h : torusNorm (Vᵀ *ᵥ θ.ofLp) <
      L₀ * Real.sqrt (Real.posLog (α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ / L₀))) :
    matrixLCD L₀ α₀ V ≤ ‖θ‖ :=
  csInf_le (bddBelow_matrixLCD_set L₀ α₀ V) ⟨θ, rfl, h⟩

/-- Every vector `θ` with `‖θ‖ < matrixLCD L₀ α₀ V` satisfies the reverse torus-norm bound. -/
theorem le_torusNorm_of_lt_matrixLCD {m n : ℕ} {L₀ α₀ : ℝ} {V : Matrix (Fin m) (Fin n) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : ‖θ‖ < matrixLCD L₀ α₀ V) :
    L₀ * Real.sqrt (Real.posLog (α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ / L₀)) ≤
      torusNorm (Vᵀ *ᵥ θ.ofLp) := by
  by_contra h
  push Not at h
  exact (matrixLCD_le_of_lt h).not_gt hθ

/-- Lower-bound criterion for `matrixLCD L₀ α₀ V` when `0 < L₀`, `0 < α₀`, and `V ≠ 0`. -/
theorem le_matrixLCD_of_forall {m n : ℕ} {L₀ α₀ B : ℝ} {V : Matrix (Fin m) (Fin n) ℝ}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hV : V ≠ 0)
    (h : ∀ θ : EuclideanSpace ℝ (Fin m), ‖θ‖ < B →
      L₀ * Real.sqrt (Real.posLog (α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ / L₀)) ≤
        torusNorm (Vᵀ *ᵥ θ.ofLp)) :
    B ≤ matrixLCD L₀ α₀ V := by
  refine le_csInf (matrixLCD_set_nonempty hL₀ hα₀ hV) ?_
  rintro r ⟨θ, rfl, hlt⟩
  by_contra hltB
  push Not at hltB
  exact (h θ hltB).not_gt hlt

/-- `matrixLCD L₀ α₀ V` is antitone in the parameter `α₀ > 0`. -/
theorem matrixLCD_anti_alpha {m n : ℕ} {L₀ α₁ α₂ : ℝ} {V : Matrix (Fin m) (Fin n) ℝ}
    (hL₀ : 0 < L₀) (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (hV : V ≠ 0) :
    matrixLCD L₀ α₂ V ≤ matrixLCD L₀ α₁ V := by
  refine csInf_le_csInf (bddBelow_matrixLCD_set L₀ α₂ V)
    (matrixLCD_set_nonempty hL₀ hα₁ hV) ?_
  rintro r ⟨θ, rfl, hlt⟩
  refine ⟨θ, rfl, hlt.trans_le ?_⟩
  refine mul_sqrt_posLog_mono hL₀
    (div_nonneg (mul_nonneg hα₁.le (norm_nonneg _)) hL₀.le) ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hα (norm_nonneg _)) hL₀.le

/-- Positive rescaling law `matrixLCD L₀ α₀ (c • V) = c⁻¹ * matrixLCD L₀ α₀ V`. -/
theorem matrixLCD_smul_pos {m n : ℕ} (L₀ α₀ : ℝ) {c : ℝ} (hc : 0 < c)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    matrixLCD L₀ α₀ (c • V) = c⁻¹ * matrixLCD L₀ α₀ V := by
  let S := {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin m),
    ‖θ‖ = r ∧
    torusNorm (Vᵀ *ᵥ θ.ofLp) <
      L₀ * Real.sqrt (Real.posLog (α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ / L₀))}
  let Sc := {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin m),
    ‖θ‖ = r ∧
    torusNorm ((c • V)ᵀ *ᵥ θ.ofLp) <
      L₀ * Real.sqrt (Real.posLog (α₀ * ‖WithLp.toLp 2 ((c • V)ᵀ *ᵥ θ.ofLp)‖ / L₀))}
  have hmem (r : ℝ) : r ∈ Sc ↔ c * r ∈ S := by
    constructor
    · rintro ⟨θ, rfl, hlt⟩
      refine ⟨c • θ, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hc.le]
      · have hmv : (c • V)ᵀ *ᵥ θ.ofLp = Vᵀ *ᵥ (c • θ).ofLp := by
          rw [Matrix.transpose_smul, Matrix.smul_mulVec, WithLp.ofLp_smul, Matrix.mulVec_smul]
        rwa [← hmv]
    · rintro ⟨θ, hθ, hlt⟩
      refine ⟨c⁻¹ • θ, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hθ, inv_mul_cancel_left₀ hc.ne']
      · have hmv : (c • V)ᵀ *ᵥ (c⁻¹ • θ).ofLp = Vᵀ *ᵥ θ.ofLp := by
          rw [Matrix.transpose_smul, Matrix.smul_mulVec, WithLp.ofLp_smul, Matrix.mulVec_smul,
            smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
        rwa [hmv]
  rw [matrixLCD_def, matrixLCD_def]
  change sInf Sc = c⁻¹ * sInf S
  by_cases hne : S.Nonempty
  · have hSc_ne : Sc.Nonempty := by
      rcases hne with ⟨s, hs⟩
      exact ⟨c⁻¹ * s, (hmem _).mpr (by rwa [mul_inv_cancel_left₀ hc.ne'])⟩
    apply le_antisymm
    · rw [le_inv_mul_iff₀ hc]
      refine le_csInf hne fun s hs ↦ ?_
      have hcs : c⁻¹ * s ∈ Sc := (hmem _).mpr (by rwa [mul_inv_cancel_left₀ hc.ne'])
      exact (le_inv_mul_iff₀ hc).mp (csInf_le (bddBelow_matrixLCD_set L₀ α₀ (c • V)) hcs)
    · refine le_csInf hSc_ne fun r hr ↦ ?_
      rw [inv_mul_le_iff₀ hc]
      exact csInf_le (bddBelow_matrixLCD_set L₀ α₀ V) ((hmem r).mp hr)
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hSc0 : Sc = ∅ := by ext r; simp [hmem, hS0]
    simp [hS0, hSc0, Real.sInf_empty]

/-- Spectral-norm lower bound `L₀ / (α₀ * ‖Vᵀ‖) ≤ matrixLCD L₀ α₀ V`. -/
theorem div_le_matrixLCD {m n : ℕ} {L₀ α₀ : ℝ} {V : Matrix (Fin m) (Fin n) ℝ}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hV : V ≠ 0) :
    L₀ / (α₀ * Matrix.spectralNorm Vᵀ) ≤ matrixLCD L₀ α₀ V := by
  have hVt_ne : Vᵀ ≠ 0 := fun h ↦ hV (by simpa using congrArg Matrix.transpose h)
  have hspec_pos : 0 < Matrix.spectralNorm Vᵀ :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg Vᵀ)
      (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff Vᵀ).mp hVt_ne))
  refine le_matrixLCD_of_forall hL₀ hα₀ hV fun θ hθ ↦ ?_
  have hnorm_le : ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ ≤ Matrix.spectralNorm Vᵀ * ‖θ‖ := by
    rw [← toEuclideanLin_eq_toLp_mulVec]
    exact Matrix.norm_toEuclideanLin_le_spectralNorm Vᵀ θ
  have harg_nn : 0 ≤ α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ / L₀ := by positivity
  have harg_le : α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖ / L₀ ≤ 1 := by
    rw [div_le_one hL₀]
    calc
      α₀ * ‖WithLp.toLp 2 (Vᵀ *ᵥ θ.ofLp)‖
        ≤ α₀ * (Matrix.spectralNorm Vᵀ * ‖θ‖) :=
          mul_le_mul_of_nonneg_left hnorm_le hα₀.le
      _ = (α₀ * Matrix.spectralNorm Vᵀ) * ‖θ‖ := (mul_assoc _ _ _).symm
      _ ≤ (α₀ * Matrix.spectralNorm Vᵀ) * (L₀ / (α₀ * Matrix.spectralNorm Vᵀ)) :=
          mul_le_mul_of_nonneg_left hθ.le (mul_pos hα₀ hspec_pos).le
      _ = L₀ := mul_div_cancel₀ L₀ (mul_pos hα₀ hspec_pos).ne'
  rw [posLog_eq_zero_of_nonneg_le_one harg_nn harg_le, Real.sqrt_zero, mul_zero]
  exact torusNorm_nonneg _

/-- Strict positivity of `matrixLCD L₀ α₀ V` when `0 < L₀`, `0 < α₀`, and `V ≠ 0`. -/
theorem matrixLCD_pos {m n : ℕ} {L₀ α₀ : ℝ} {V : Matrix (Fin m) (Fin n) ℝ}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hV : V ≠ 0) :
    0 < matrixLCD L₀ α₀ V := by
  have hVt_ne : Vᵀ ≠ 0 := fun h ↦ hV (by simpa using congrArg Matrix.transpose h)
  have hspec_pos : 0 < Matrix.spectralNorm Vᵀ :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg Vᵀ)
      (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff Vᵀ).mp hVt_ne))
  exact lt_of_lt_of_le (div_pos hL₀ (mul_pos hα₀ hspec_pos)) (div_le_matrixLCD hL₀ hα₀ hV)

end MatrixLCD

/-! ### 2. Subspace Essential Least Common Denominator -/

section SubspaceLCD

/-- The **subspace essential Least Common Denominator** of a linear subspace
`E : Submodule ℝ (EuclideanSpace ℝ (Fin n))` with parameters `L₀, α₀`. -/
noncomputable def subspaceLCD {n : ℕ} (L₀ α₀ : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ y ∈ E, ‖y‖ = r ∧
    torusNorm y.ofLp < L₀ * Real.sqrt (Real.posLog (α₀ * ‖y‖ / L₀))}

/-- Definitional expansion of `ProbabilityTheory.subspaceLCD`. -/
theorem subspaceLCD_def {n : ℕ} (L₀ α₀ : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceLCD L₀ α₀ E =
      sInf {r : ℝ | ∃ y ∈ E, ‖y‖ = r ∧
        torusNorm y.ofLp < L₀ * Real.sqrt (Real.posLog (α₀ * ‖y‖ / L₀))} := by
  rfl

private lemma bddBelow_subspaceLCD_set {n : ℕ} (L₀ α₀ : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    BddBelow {r : ℝ | ∃ y ∈ E, ‖y‖ = r ∧
      torusNorm y.ofLp < L₀ * Real.sqrt (Real.posLog (α₀ * ‖y‖ / L₀))} :=
  ⟨0, fun _ ⟨y, _, hy, _⟩ ↦ hy ▸ norm_nonneg y⟩

/-- `subspaceLCD L₀ α₀ E` is always nonnegative. -/
theorem subspaceLCD_nonneg {n : ℕ} (L₀ α₀ : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ subspaceLCD L₀ α₀ E :=
  Real.sInf_nonneg fun _ ⟨y, _, hy, _⟩ ↦ hy ▸ norm_nonneg y

/-- The subspace essential LCD of the trivial subspace `⊥` is `0`. -/
@[simp, grind =]
theorem subspaceLCD_bot {n : ℕ} (L₀ α₀ : ℝ) :
    subspaceLCD L₀ α₀ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = 0 := by
  have hempty : {r : ℝ | ∃ y ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      ‖y‖ = r ∧ torusNorm y.ofLp < L₀ * Real.sqrt (Real.posLog (α₀ * ‖y‖ / L₀))} = ∅ := by
    ext r
    simp [Real.posLog_zero]
  rw [subspaceLCD_def, hempty, Real.sInf_empty]

/-- When `0 < L₀`, `0 < α₀`, and `E ≠ ⊥`, the defining set of `subspaceLCD L₀ α₀ E` is
nonempty. -/
theorem subspaceLCD_set_nonempty {n : ℕ} {L₀ α₀ : ℝ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hE : E ≠ ⊥) :
    {r : ℝ | ∃ y ∈ E, ‖y‖ = r ∧
      torusNorm y.ofLp < L₀ * Real.sqrt (Real.posLog (α₀ * ‖y‖ / L₀))}.Nonempty := by
  obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀_ne
  obtain ⟨c, hc_pos, hc_lt⟩ := exists_pos_lt_mul_sqrt_posLog hL₀ hα₀ hy₀_pos
    (div_nonneg (Real.sqrt_nonneg n) zero_le_two)
  refine ⟨‖c • y₀‖, c • y₀, E.smul_mem c hy₀_mem, rfl, ?_⟩
  have hnorm : ‖c • y₀‖ = c * ‖y₀‖ := by rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
  have htn : torusNorm (c • y₀).ofLp ≤ Real.sqrt n / 2 := by
    simpa [Fintype.card_fin] using torusNorm_le_sqrt_card_div_two (c • y₀).ofLp
  rw [hnorm]
  exact htn.trans_lt hc_lt

/-- Any vector `y ∈ E` witnessing the strict torus-norm inequality bounds `subspaceLCD L₀ α₀ E`
from above by `‖y‖`. -/
theorem subspaceLCD_le_of_lt {n : ℕ} {L₀ α₀ : ℝ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ E) (h : torusNorm y.ofLp < L₀ * Real.sqrt (Real.posLog (α₀ * ‖y‖ / L₀))) :
    subspaceLCD L₀ α₀ E ≤ ‖y‖ :=
  csInf_le (bddBelow_subspaceLCD_set L₀ α₀ E) ⟨y, hy, rfl, h⟩

/-- Every vector `y ∈ E` with `‖y‖ < subspaceLCD L₀ α₀ E` satisfies the reverse torus-norm
bound. -/
theorem le_torusNorm_of_lt_subspaceLCD {n : ℕ} {L₀ α₀ : ℝ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ E) (hnorm : ‖y‖ < subspaceLCD L₀ α₀ E) :
    L₀ * Real.sqrt (Real.posLog (α₀ * ‖y‖ / L₀)) ≤ torusNorm y.ofLp := by
  by_contra h
  push Not at h
  exact (subspaceLCD_le_of_lt hy h).not_gt hnorm

/-- Lower-bound criterion for `subspaceLCD L₀ α₀ E` when `0 < L₀`, `0 < α₀`, and `E ≠ ⊥`. -/
theorem le_subspaceLCD_of_forall {n : ℕ} {L₀ α₀ B : ℝ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hE : E ≠ ⊥)
    (h : ∀ y ∈ E, ‖y‖ < B → L₀ * Real.sqrt (Real.posLog (α₀ * ‖y‖ / L₀)) ≤ torusNorm y.ofLp) :
    B ≤ subspaceLCD L₀ α₀ E := by
  refine le_csInf (subspaceLCD_set_nonempty hL₀ hα₀ hE) ?_
  rintro r ⟨y, hy, rfl, hlt⟩
  by_contra hltB
  push Not at hltB
  exact (h y hy hltB).not_gt hlt

/-- `subspaceLCD L₀ α₀ E` is antitone in the parameter `α₀ > 0`. -/
theorem subspaceLCD_anti_alpha {n : ℕ} {L₀ α₁ α₂ : ℝ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL₀ : 0 < L₀) (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (hE : E ≠ ⊥) :
    subspaceLCD L₀ α₂ E ≤ subspaceLCD L₀ α₁ E := by
  refine csInf_le_csInf (bddBelow_subspaceLCD_set L₀ α₂ E)
    (subspaceLCD_set_nonempty hL₀ hα₁ hE) ?_
  rintro r ⟨y, hy, rfl, hlt⟩
  refine ⟨y, hy, rfl, hlt.trans_le ?_⟩
  refine mul_sqrt_posLog_mono hL₀
    (div_nonneg (mul_nonneg hα₁.le (norm_nonneg y)) hL₀.le) ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hα (norm_nonneg y)) hL₀.le

/-- `subspaceLCD L₀ α₀ E` is antitone under inclusion of nontrivial subspaces. -/
theorem subspaceLCD_anti_submodule {n : ℕ} {L₀ α₀ : ℝ}
    {E₁ E₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hE : E₁ ≤ E₂) (hE₁ : E₁ ≠ ⊥) :
    subspaceLCD L₀ α₀ E₂ ≤ subspaceLCD L₀ α₀ E₁ := by
  refine csInf_le_csInf (bddBelow_subspaceLCD_set L₀ α₀ E₂)
    (subspaceLCD_set_nonempty hL₀ hα₀ hE₁) ?_
  rintro r ⟨y, hy, rfl, hlt⟩
  exact ⟨y, hE hy, rfl, hlt⟩

/-- Lower bound `L₀ / α₀ ≤ subspaceLCD L₀ α₀ E` for every nontrivial subspace `E`. -/
theorem div_le_subspaceLCD {n : ℕ} {L₀ α₀ : ℝ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hE : E ≠ ⊥) :
    L₀ / α₀ ≤ subspaceLCD L₀ α₀ E := by
  refine le_subspaceLCD_of_forall hL₀ hα₀ hE fun y _ hy ↦ ?_
  have harg_nn : 0 ≤ α₀ * ‖y‖ / L₀ := by positivity
  have harg_le : α₀ * ‖y‖ / L₀ ≤ 1 := by
    rw [div_le_one hL₀]
    calc
      α₀ * ‖y‖ ≤ α₀ * (L₀ / α₀) := mul_le_mul_of_nonneg_left hy.le hα₀.le
      _ = L₀ := mul_div_cancel₀ L₀ hα₀.ne'
  rw [posLog_eq_zero_of_nonneg_le_one harg_nn harg_le, Real.sqrt_zero, mul_zero]
  exact torusNorm_nonneg _

/-- Strict positivity of `subspaceLCD L₀ α₀ E` when `0 < L₀`, `0 < α₀`, and `E ≠ ⊥`. -/
theorem subspaceLCD_pos {n : ℕ} {L₀ α₀ : ℝ}
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hE : E ≠ ⊥) :
    0 < subspaceLCD L₀ α₀ E :=
  lt_of_lt_of_le (div_pos hL₀ hα₀) (div_le_subspaceLCD hL₀ hα₀ hE)

/-- When `Vᵀ` is an orthonormal frame, the matrix essential LCD of `V` equals the subspace
essential LCD of the column space `LinearMap.range Vᵀ.toEuclideanLin`. -/
theorem matrixLCD_eq_subspaceLCD_of_isOrthonormalFrame {m n : ℕ} (L₀ α₀ : ℝ)
    {V : Matrix (Fin m) (Fin n) ℝ} (hV : Vᵀ.IsOrthonormalFrame) :
    matrixLCD L₀ α₀ V = subspaceLCD L₀ α₀ (LinearMap.range Vᵀ.toEuclideanLin) := by
  rw [matrixLCD_def, subspaceLCD_def]
  congr 1
  ext r
  constructor
  · rintro ⟨θ, rfl, hlt⟩
    refine ⟨Vᵀ.toEuclideanLin θ, ⟨θ, rfl⟩, hV.norm_toEuclideanLin θ, ?_⟩
    simpa [toEuclideanLin_eq_toLp_mulVec] using hlt
  · rintro ⟨_, ⟨θ, rfl⟩, hnorm, hlt⟩
    refine ⟨θ, by rwa [← hV.norm_toEuclideanLin θ], ?_⟩
    simpa [toEuclideanLin_eq_toLp_mulVec] using hlt

end SubspaceLCD

/-! ### 3. Weighted Matrix Essential LCD and Almost Orthogonality -/

section WeightedMatrixLCD

/-- The **weighted matrix essential Least Common Denominator** of a vector tuple
`v : Fin l → EuclideanSpace ℝ (Fin n)` with weights `t : Fin l → ℝ` and parameters `L₀, α₀`. -/
noncomputable def weightedMatrixLCD {n l : ℕ} (L₀ α₀ : ℝ)
    (t : Fin l → ℝ) (v : Fin l → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin l),
    ‖θ‖ = r ∧
    torusNorm (∑ j : Fin l, θ.ofLp j • v j).ofLp <
      L₀ * Real.sqrt (Real.posLog
        (α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) / L₀))}

/-- Definitional expansion of `ProbabilityTheory.weightedMatrixLCD`. -/
theorem weightedMatrixLCD_def {n l : ℕ} (L₀ α₀ : ℝ)
    (t : Fin l → ℝ) (v : Fin l → EuclideanSpace ℝ (Fin n)) :
    weightedMatrixLCD L₀ α₀ t v =
      sInf {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin l),
        ‖θ‖ = r ∧
        torusNorm (∑ j : Fin l, θ.ofLp j • v j).ofLp <
          L₀ * Real.sqrt (Real.posLog
            (α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) / L₀))} := by
  rfl

private lemma bddBelow_weightedMatrixLCD_set {n l : ℕ} (L₀ α₀ : ℝ)
    (t : Fin l → ℝ) (v : Fin l → EuclideanSpace ℝ (Fin n)) :
    BddBelow {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin l),
      ‖θ‖ = r ∧
      torusNorm (∑ j : Fin l, θ.ofLp j • v j).ofLp <
        L₀ * Real.sqrt (Real.posLog
          (α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) / L₀))} :=
  ⟨0, fun _ ⟨θ, hθ, _⟩ ↦ hθ ▸ norm_nonneg θ⟩

/-- `weightedMatrixLCD L₀ α₀ t v` is always nonnegative. -/
theorem weightedMatrixLCD_nonneg {n l : ℕ} (L₀ α₀ : ℝ)
    (t : Fin l → ℝ) (v : Fin l → EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedMatrixLCD L₀ α₀ t v :=
  Real.sInf_nonneg fun _ ⟨θ, hθ, _⟩ ↦ hθ ▸ norm_nonneg θ

/-- When `0 < L₀`, `0 < α₀`, `1 ≤ l`, and `∀ j, 0 < t j`, the defining set of
`weightedMatrixLCD L₀ α₀ t v` is nonempty. -/
theorem weightedMatrixLCD_set_nonempty {n l : ℕ} {L₀ α₀ : ℝ}
    {t : Fin l → ℝ} (v : Fin l → EuclideanSpace ℝ (Fin n))
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hl : 1 ≤ l) (ht : ∀ j, 0 < t j) :
    {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin l),
      ‖θ‖ = r ∧
      torusNorm (∑ j : Fin l, θ.ofLp j • v j).ofLp <
        L₀ * Real.sqrt (Real.posLog
          (α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) / L₀))}.Nonempty := by
  let j₀ : Fin l := ⟨0, hl⟩
  have hb_pos : 0 < (t j₀)⁻¹ := inv_pos.mpr (ht j₀)
  obtain ⟨c, hc_pos, hc_lt⟩ := exists_pos_lt_mul_sqrt_posLog hL₀ hα₀ hb_pos
    (div_nonneg (Real.sqrt_nonneg n) zero_le_two)
  let θ : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single j₀ c
  refine ⟨‖θ‖, θ, rfl, ?_⟩
  have hsum : ∑ j : Fin l, (θ.ofLp j / t j) ^ 2 = (c * (t j₀)⁻¹) ^ 2 := by
    rw [Finset.sum_eq_single j₀]
    · simp [θ, EuclideanSpace.single, div_eq_mul_inv]
    · intro k _ hkj
      simp [θ, EuclideanSpace.single, hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j₀))
  have hsqrt : Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) = c * (t j₀)⁻¹ := by
    rw [hsum, Real.sqrt_sq (mul_pos hc_pos hb_pos).le]
  have htn : torusNorm (∑ j : Fin l, θ.ofLp j • v j).ofLp ≤ Real.sqrt n / 2 := by
    simpa [Fintype.card_fin] using
      torusNorm_le_sqrt_card_div_two (∑ j : Fin l, θ.ofLp j • v j).ofLp
  rw [hsqrt]
  exact htn.trans_lt hc_lt

/-- Any vector `θ` witnessing the strict weighted torus-norm inequality bounds
`weightedMatrixLCD L₀ α₀ t v` from above by `‖θ‖`. -/
theorem weightedMatrixLCD_le_of_lt {n l : ℕ} {L₀ α₀ : ℝ}
    {t : Fin l → ℝ} {v : Fin l → EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin l)}
    (h : torusNorm (∑ j : Fin l, θ.ofLp j • v j).ofLp <
      L₀ * Real.sqrt (Real.posLog
        (α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) / L₀))) :
    weightedMatrixLCD L₀ α₀ t v ≤ ‖θ‖ :=
  csInf_le (bddBelow_weightedMatrixLCD_set L₀ α₀ t v) ⟨θ, rfl, h⟩

/-- Every vector `θ` with `‖θ‖ < weightedMatrixLCD L₀ α₀ t v` satisfies the reverse weighted
torus-norm bound. -/
theorem le_torusNorm_of_lt_weightedMatrixLCD {n l : ℕ} {L₀ α₀ : ℝ}
    {t : Fin l → ℝ} {v : Fin l → EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin l)} (hθ : ‖θ‖ < weightedMatrixLCD L₀ α₀ t v) :
    L₀ * Real.sqrt (Real.posLog
      (α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) / L₀)) ≤
      torusNorm (∑ j : Fin l, θ.ofLp j • v j).ofLp := by
  by_contra h
  push Not at h
  exact (weightedMatrixLCD_le_of_lt h).not_gt hθ

/-- Lower-bound criterion for `weightedMatrixLCD L₀ α₀ t v` when `0 < L₀`, `0 < α₀`, `1 ≤ l`,
and `∀ j, 0 < t j`. -/
theorem le_weightedMatrixLCD_of_forall {n l : ℕ} {L₀ α₀ B : ℝ}
    {t : Fin l → ℝ} {v : Fin l → EuclideanSpace ℝ (Fin n)}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hl : 1 ≤ l) (ht : ∀ j, 0 < t j)
    (h : ∀ θ : EuclideanSpace ℝ (Fin l), ‖θ‖ < B →
      L₀ * Real.sqrt (Real.posLog
        (α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) / L₀)) ≤
        torusNorm (∑ j : Fin l, θ.ofLp j • v j).ofLp) :
    B ≤ weightedMatrixLCD L₀ α₀ t v := by
  refine le_csInf (weightedMatrixLCD_set_nonempty v hL₀ hα₀ hl ht) ?_
  rintro r ⟨θ, rfl, hlt⟩
  by_contra hltB
  push Not at hltB
  exact (h θ hltB).not_gt hlt

/-- `weightedMatrixLCD L₀ α₀ t v` is antitone in the parameter `α₀ > 0`. -/
theorem weightedMatrixLCD_anti_alpha {n l : ℕ} {L₀ α₁ α₂ : ℝ}
    {t : Fin l → ℝ} {v : Fin l → EuclideanSpace ℝ (Fin n)}
    (hL₀ : 0 < L₀) (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (hl : 1 ≤ l) (ht : ∀ j, 0 < t j) :
    weightedMatrixLCD L₀ α₂ t v ≤ weightedMatrixLCD L₀ α₁ t v := by
  refine csInf_le_csInf (bddBelow_weightedMatrixLCD_set L₀ α₂ t v)
    (weightedMatrixLCD_set_nonempty v hL₀ hα₁ hl ht) ?_
  rintro r ⟨θ, rfl, hlt⟩
  refine ⟨θ, rfl, hlt.trans_le ?_⟩
  refine mul_sqrt_posLog_mono hL₀
    (div_nonneg (mul_nonneg hα₁.le (Real.sqrt_nonneg _)) hL₀.le) ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hα (Real.sqrt_nonneg _)) hL₀.le

/-- **Equivalence of weighted and unweighted matrix essential LCD under almost orthogonality**:
if `v` is `ν`-almost orthogonal (`0 ≤ ν < 1`) with `‖v j‖ = (t j)⁻¹` (`0 < t j`) and `V` has rows
`v j`, then `weightedMatrixLCD L₀ α₀ t v` is sandwiched between `matrixLCD L₀ (α₀ / (1 - ν)) V`
and `matrixLCD L₀ (α₀ / (1 + ν)) V`. -/
theorem weightedMatrixLCD_bounds_of_isAlmostOrthogonal {n l : ℕ} {L₀ α₀ ν : ℝ}
    {t : Fin l → ℝ} {v : Fin l → EuclideanSpace ℝ (Fin n)} {V : Matrix (Fin l) (Fin n) ℝ}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hl : 1 ≤ l)
    (ht : ∀ j, 0 < t j) (hnorm : ∀ j, ‖v j‖ = (t j)⁻¹)
    (hv : Matrix.IsAlmostOrthogonal ν v)
    (hV : V = Matrix.of fun j i ↦ (v j).ofLp i) :
    matrixLCD L₀ (α₀ / (1 - ν)) V ≤ weightedMatrixLCD L₀ α₀ t v ∧
      weightedMatrixLCD L₀ α₀ t v ≤ matrixLCD L₀ (α₀ / (1 + ν)) V := by
  subst hV
  have h1m : 0 < 1 - ν := by linarith
  have h1p : 0 < 1 + ν := by linarith
  have hV_ne : (Matrix.of fun j i ↦ (v j).ofLp i) ≠ 0 :=
    matrix_of_ne_zero_of_vec_ne_zero (hv.ne_zero ⟨0, hl⟩)
  have hsum_eq (θ : EuclideanSpace ℝ (Fin l)) :
      ∑ j : Fin l, (θ.ofLp j * ‖v j‖) ^ 2 = ∑ j : Fin l, (θ.ofLp j / t j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hnorm j, div_eq_mul_inv]
  constructor
  · refine csInf_le_csInf (bddBelow_matrixLCD_set L₀ (α₀ / (1 - ν)) _)
      (weightedMatrixLCD_set_nonempty v hL₀ hα₀ hl ht) ?_
    rintro r ⟨θ, rfl, hlt⟩
    refine ⟨θ, rfl, ?_⟩
    rw [matrix_of_transpose_mulVec, WithLp.toLp_ofLp]
    refine hlt.trans_le (mul_sqrt_posLog_mono hL₀ (by positivity) ?_)
    have hlow := (hv.norm_linearComb_bounds θ.ofLp).1
    rw [hsum_eq θ] at hlow
    have hle : α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) ≤
        α₀ / (1 - ν) * ‖∑ j : Fin l, θ.ofLp j • v j‖ := by
      have hmul := mul_le_mul_of_nonneg_left hlow (div_pos hα₀ h1m).le
      calc
        α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2)
          = α₀ / (1 - ν) * ((1 - ν) * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2)) := by
            field_simp [h1m.ne']
        _ ≤ α₀ / (1 - ν) * ‖∑ j : Fin l, θ.ofLp j • v j‖ := hmul
    exact div_le_div_of_nonneg_right hle hL₀.le
  · refine csInf_le_csInf (bddBelow_weightedMatrixLCD_set L₀ α₀ t v)
      (matrixLCD_set_nonempty hL₀ (div_pos hα₀ h1p) hV_ne) ?_
    rintro r ⟨θ, rfl, hlt⟩
    refine ⟨θ, rfl, ?_⟩
    rw [matrix_of_transpose_mulVec, WithLp.toLp_ofLp] at hlt
    refine hlt.trans_le (mul_sqrt_posLog_mono hL₀ (by positivity) ?_)
    have hup := (hv.norm_linearComb_bounds θ.ofLp).2
    rw [hsum_eq θ] at hup
    have hle : α₀ / (1 + ν) * ‖∑ j : Fin l, θ.ofLp j • v j‖ ≤
        α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hup (div_pos hα₀ h1p).le
      calc
        α₀ / (1 + ν) * ‖∑ j : Fin l, θ.ofLp j • v j‖
          ≤ α₀ / (1 + ν) * ((1 + ν) * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2)) := hmul
        _ = α₀ * Real.sqrt (∑ j : Fin l, (θ.ofLp j / t j) ^ 2) := by
            field_simp [h1p.ne']
    exact div_le_div_of_nonneg_right hle hL₀.le

/-- Quarter-distortion specialization (`ν = 1 / 4`) of
`ProbabilityTheory.weightedMatrixLCD_bounds_of_isAlmostOrthogonal`, yielding the factor-`4`
sandwich `matrixLCD L₀ (4 * α₀) V ≤ weightedMatrixLCD L₀ α₀ t v ≤ matrixLCD L₀ (α₀ / 4) V`. -/
theorem weightedMatrixLCD_bounds_quarter {n l : ℕ} {L₀ α₀ : ℝ}
    {t : Fin l → ℝ} {v : Fin l → EuclideanSpace ℝ (Fin n)} {V : Matrix (Fin l) (Fin n) ℝ}
    (hL₀ : 0 < L₀) (hα₀ : 0 < α₀) (hl : 1 ≤ l)
    (ht : ∀ j, 0 < t j) (hnorm : ∀ j, ‖v j‖ = (t j)⁻¹)
    (hv : Matrix.IsAlmostOrthogonal (1 / 4) v)
    (hV : V = Matrix.of fun j i ↦ (v j).ofLp i) :
    matrixLCD L₀ (4 * α₀) V ≤ weightedMatrixLCD L₀ α₀ t v ∧
      weightedMatrixLCD L₀ α₀ t v ≤ matrixLCD L₀ (α₀ / 4) V := by
  have hbounds := weightedMatrixLCD_bounds_of_isAlmostOrthogonal hL₀ hα₀
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) hl ht hnorm hv hV
  have hV_ne : V ≠ 0 := by
    rw [hV]
    exact matrix_of_ne_zero_of_vec_ne_zero (hv.ne_zero ⟨0, hl⟩)
  have hlo : α₀ / (1 - (1 / 4 : ℝ)) ≤ 4 * α₀ := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hhi : α₀ / 4 ≤ α₀ / (1 + (1 / 4 : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  constructor
  · exact (matrixLCD_anti_alpha hL₀ (div_pos hα₀ (by norm_num)) hlo hV_ne).trans
      hbounds.1
  · exact hbounds.2.trans
      (matrixLCD_anti_alpha hL₀ (by linarith) hhi hV_ne)

end WeightedMatrixLCD

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Concrete witness for the `2 × 2` identity matrix:
`2 ≤ matrixLCD 1 (1 / 2) 1 ≤ 3`. -/
theorem matrixLCD_one_witness :
    2 ≤ matrixLCD 1 (1 / 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      matrixLCD 1 (1 / 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 3 := by
  have h1_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    norm_num at h00
  constructor
  · have hframe : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.IsOrthonormalFrame := by
      simp
    have hspec_le : Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ≤ 1 := by
      rw [Matrix.spectralNorm_le_iff zero_le_one]
      intro x
      rw [hframe.norm_toEuclideanLin, one_mul]
    have hspec_pos : 0 < Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ :=
      lt_of_le_of_ne (Matrix.spectralNorm_nonneg _)
        (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff _).mp (by simp)))
    have hdiv :
        (2 : ℝ) ≤ 1 / ((1 / 2 : ℝ) * Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) hspec_pos)]
      linarith
    exact hdiv.trans (div_le_matrixLCD zero_lt_one (by norm_num) h1_ne)
  · let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (3 : ℝ)
    have hθ_norm : ‖θ‖ = 3 := by
      simp [θ]
    have hmv : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ θ.ofLp = θ.ofLp := by
      simp
    have htn : torusNorm ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ θ.ofLp) = 0 := by
      rw [hmv, torusNorm_def]
      have hsum : ∑ i : Fin 2, torusDist (θ.ofLp i) ^ 2 = 0 := by
        rw [Fin.sum_univ_two]
        have h0 : θ.ofLp 0 = ((3 : ℤ) : ℝ) := by simp [θ, EuclideanSpace.single]
        have h1 : θ.ofLp 1 = 0 := by simp [θ, EuclideanSpace.single]
        rw [h0, h1, torusDist_int, torusDist_zero]
        norm_num
      rw [hsum, Real.sqrt_zero]
    have hpos : 0 < 1 * Real.sqrt (Real.posLog
        ((1 / 2 : ℝ) * ‖WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ θ.ofLp)‖ / 1)) := by
      rw [hmv, WithLp.toLp_ofLp, hθ_norm, one_mul, div_one]
      have harg : (1 / 2 : ℝ) * 3 = 3 / 2 := by norm_num
      rw [harg, Real.posLog_eq_log (by rw [abs_of_pos (by norm_num)]; norm_num)]
      exact Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
    calc
      matrixLCD 1 (1 / 2) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ≤ ‖θ‖ := matrixLCD_le_of_lt (htn.symm ▸ hpos)
      _ = 3 := hθ_norm

/-- Concrete witness for the full space `⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))`:
`2 ≤ subspaceLCD 1 (1 / 2) ⊤ ≤ 3`. -/
theorem subspaceLCD_top_witness :
    2 ≤ subspaceLCD 1 (1 / 2) (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      subspaceLCD 1 (1 / 2) (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≤ 3 := by
  have hframe : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.IsOrthonormalFrame := by
    simp
  have hrange : LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.toEuclideanLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨y, ?_⟩
    rw [toEuclideanLin_eq_toLp_mulVec]
    simp
  rw [← hrange, ← matrixLCD_eq_subspaceLCD_of_isOrthonormalFrame 1 (1 / 2) hframe]
  exact matrixLCD_one_witness

/-- Concrete witness for the weighted matrix essential LCD on the standard orthonormal basis of
`ℝ²` with unit weights: `2 ≤ weightedMatrixLCD 1 (1 / 2) t v ≤ 3`. -/
theorem weightedMatrixLCD_basis_witness :
    2 ≤ weightedMatrixLCD 1 (1 / 2) (fun _ : Fin 2 ↦ (1 : ℝ))
        (fun j : Fin 2 ↦ EuclideanSpace.single j (1 : ℝ)) ∧
      weightedMatrixLCD 1 (1 / 2) (fun _ : Fin 2 ↦ (1 : ℝ))
        (fun j : Fin 2 ↦ EuclideanSpace.single j (1 : ℝ)) ≤ 3 := by
  let t : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single i]
      · simp [v, EuclideanSpace.single]
      · intro k _ hki
        simp [v, EuclideanSpace.single, hki]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki
        simp [v, EuclideanSpace.single, h]
      · simp [v, EuclideanSpace.single, hki]
  have hv : Matrix.IsAlmostOrthogonal 0 v := Matrix.IsAlmostOrthogonal.of_orthonormal horth le_rfl
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of fun j i ↦ (v j).ofLp i := by
    ext j i
    by_cases hji : j = i
    · subst hji
      simp [v, EuclideanSpace.single]
    · simp [v, EuclideanSpace.single, hji, Ne.symm hji]
  have hnorm : ∀ j : Fin 2, ‖v j‖ = (t j)⁻¹ := fun j ↦ by simp [v, t]
  have hbounds := weightedMatrixLCD_bounds_of_isAlmostOrthogonal zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl zero_lt_one (by decide : 1 ≤ 2)
    (fun _ ↦ zero_lt_one) hnorm hv hV
  have heq : weightedMatrixLCD 1 (1 / 2) t v =
      matrixLCD 1 (1 / 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h1 : (1 / 2 : ℝ) / (1 - 0) = 1 / 2 := by norm_num
    have h2 : (1 / 2 : ℝ) / (1 + 0) = 1 / 2 := by norm_num
    rw [h1, h2] at hbounds
    exact le_antisymm hbounds.2 hbounds.1
  change 2 ≤ weightedMatrixLCD 1 (1 / 2) t v ∧ weightedMatrixLCD 1 (1 / 2) t v ≤ 3
  rw [heq]
  exact matrixLCD_one_witness

end Witnesses

end ProbabilityTheory
