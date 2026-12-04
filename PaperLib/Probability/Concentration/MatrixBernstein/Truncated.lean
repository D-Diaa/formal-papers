module

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Analysis.Matrix.SpectralFunction

/-!
# Rectangular and Truncated Matrix Bernstein Inequalities

This module extends classic Matrix Bernstein concentration under the Euclidean ($\ell^2$) operator
norm to rectangular and unbounded $L^2$ random matrices:

1. **Rectangular Matrix Bernstein Inequality (`Matrix.matrix_bernstein_rect_norm`)**:
   Via Jordan–Wielandt Hermitian block dilation `Matrix.blockDilation`, lifts
   `Matrix.matrix_bernstein_norm` to independent centered rectangular random matrices
   `Z i : Ω → Matrix (Fin m) (Fin n) ℝ` with `‖Z i‖ ≤ M` almost surely and row/column Gram
   variance norms bounded by `v`, together with the empty-dimension-safe strict-threshold form
   `Matrix.matrix_bernstein_rect_norm_of_pos`.
2. **Truncated Rectangular Matrix Bernstein Inequality (`Matrix.matrix_bernstein_truncated_norm`)**:
   Truncates `Z i` at threshold `M` via `Y i ω := if ‖Z i ω‖ ≤ M then Z i ω else 0`, relates
   `∫ Y i` to `- ∫ ω in {ω | M < ‖Z i ω‖}, Z i ω ∂μ`, establishes the Loewner variance domination
   `𝔼[(Y i - 𝔼 Y i)(Y i - 𝔼 Y i)ᵀ] ≤ 𝔼[Y i Y iᵀ] ≤ 𝔼[Z i Z iᵀ]` (and symmetrically for
   `Yᵀ * Y`), and bounds the deviation above `(s.card : ℝ) * M_trunc + t`, together with the
   strict-threshold form `Matrix.matrix_bernstein_truncated_norm_of_pos`.
3. **Concrete `Fin 2` Witnesses**:
   Positive non-symmetric heavy-tailed `Fin 2 × Fin 2` truncated Matrix Bernstein verification
   (`Matrix.truncated_matrix_bernstein_witness_fin_two`) and truncation-bias shift sharpness
   witness (`Matrix.truncation_level_sharpness_witness_fin_two`) under standard Lean axioms.

## Main declarations

* `Matrix.matrix_bernstein_rect_norm`, `Matrix.matrix_bernstein_rect_norm_of_pos`
* `Matrix.matrix_bernstein_truncated_norm`, `Matrix.matrix_bernstein_truncated_norm_of_pos`
* `Matrix.truncated_matrix_bernstein_witness_fin_two`,
  `Matrix.truncation_level_sharpness_witness_fin_two`

## Source correspondence

* J. A. Tropp (2015), *An Introduction to Matrix Concentration Inequalities*, Foundations and
  Trends in Machine Learning 8(1–2), 1–230, Section 1.6.3 and Section 6.5.
* R. Vershynin (2018), *High-Dimensional Probability*, Cambridge University Press, Section 5.4.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Rectangular Matrix Bernstein Inequality via Block Dilation -/

namespace Matrix

section RectHelpers

private def blockDilationCLM (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := blockDilation, map_add' := blockDilation_add
      map_smul' := fun r X ↦ blockDilation_smul r X }

private lemma continuous_mul_transpose_self (m n : Type*) [Fintype n] :
    Continuous (fun A : Matrix m n ℝ ↦ A * Aᵀ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply, transpose_apply]; fun_prop

private lemma continuous_transpose_mul_self (m n : Type*) [Fintype m] :
    Continuous (fun A : Matrix m n ℝ ↦ Aᵀ * A) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply, transpose_apply]; fun_prop

private lemma l2_opNorm_mul_le_rect {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, Matrix.l2_opNorm_def,
    LinearEquiv.trans_apply, Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  have hcomp : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A * B)) =
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).comp
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) := by
    ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hcomp]; exact ContinuousLinearMap.opNorm_comp_le _ _

private lemma l2_opNorm_transpose_rect {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A

private lemma sum_fromBlocks_diag {ι m n : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) :
    ∑ i ∈ s, fromBlocks (A i) 0 0 (B i) =
      fromBlocks (∑ i ∈ s, A i) 0 0 (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction with
  | empty => ext (i | i) (j | j) <;> simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]
    ext (i | i) (j | j) <;> simp

private lemma l2_opNorm_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    ‖fromBlocks A 0 0 B‖ ≤ max ‖A‖ ‖B‖ := by
  set M : ℝ := max ‖A‖ ‖B‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg A)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun w ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg w))).mp ?_
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
  have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    simp [u, v, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hact_sq : ‖(fromBlocks A 0 0 B).toEuclideanLin w‖ ^ 2 =
      ‖A.toEuclideanLin u‖ ^ 2 + ‖B.toEuclideanLin v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ ↦ congrArg (‖·‖ ^ 2) <| by
        simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, u])
      (Finset.sum_congr rfl fun _ _ ↦ congrArg (‖·‖ ^ 2) <| by
        simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, v])
  have hAu : ‖A.toEuclideanLin u‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      ((A.l2_opNorm_mulVec u).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
  have hBv : ‖B.toEuclideanLin v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      ((B.l2_opNorm_mulVec v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
  calc ‖(fromBlocks A 0 0 B).toEuclideanLin w‖ ^ 2
      = ‖A.toEuclideanLin u‖ ^ 2 + ‖B.toEuclideanLin v‖ ^ 2 := hact_sq
    _ ≤ M ^ 2 * ‖u‖ ^ 2 + M ^ 2 * ‖v‖ ^ 2 := add_le_add hAu hBv
    _ = M ^ 2 * ‖w‖ ^ 2 := by rw [← mul_add, hw_sq]
    _ = (M * ‖w‖) ^ 2 := (mul_pow M ‖w‖ 2).symm

private lemma integral_blockDilation_sq {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {X : Ω → Matrix m n ℝ}
    (h1 : Integrable (fun ω ↦ X ω * (X ω)ᵀ) μ) (h2 : Integrable (fun ω ↦ (X ω)ᵀ * X ω) μ) :
    ∫ ω, blockDilation (X ω) ^ 2 ∂μ =
      fromBlocks (∫ ω, X ω * (X ω)ᵀ ∂μ) 0 0 (∫ ω, (X ω)ᵀ * X ω ∂μ) := by
  let L₁ : Matrix m m ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ fromBlocks A 0 0 0
      map_add' := fun A₁ A₂ ↦ by ext (i | i) (j | j) <;> simp
      map_smul' := fun r A ↦ by ext (i | i) (j | j) <;> simp }
  let L₂ : Matrix n n ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ fromBlocks 0 0 0 B
      map_add' := fun B₁ B₂ ↦ by ext (i | i) (j | j) <;> simp
      map_smul' := fun r B ↦ by ext (i | i) (j | j) <;> simp }
  have hsplit (ω : Ω) : blockDilation (X ω) ^ 2 = L₁ (X ω * (X ω)ᵀ) + L₂ ((X ω)ᵀ * X ω) := by
    rw [blockDilation_sq, conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j) <;> simp [L₁, L₂]
  simp_rw [hsplit]
  rw [integral_add (L₁.integrable_comp h1) (L₂.integrable_comp h2),
    L₁.integral_comp_comm h1, L₂.integral_comp_comm h2]
  ext (i | i) (j | j) <;> simp [L₁, L₂]

private lemma integrable_mul_transpose_self {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {X : Ω → Matrix m n ℝ} (hXm : AEMeasurable X μ) {M : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    Integrable (fun ω ↦ X ω * (X ω)ᵀ) μ := by
  refine Integrable.of_bound
    ((continuous_mul_transpose_self m n).measurable.comp_aemeasurable hXm).aestronglyMeasurable
    (M ^ 2) ?_
  filter_upwards [hXb] with ω hω
  have hmul : ‖X ω * (X ω)ᵀ‖ ≤ ‖X ω‖ * ‖(X ω)ᵀ‖ := l2_opNorm_mul_le_rect _ _
  rw [l2_opNorm_transpose_rect] at hmul
  exact hmul.trans (by nlinarith [norm_nonneg (X ω)])

private lemma integrable_transpose_mul_self {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype m] [Fintype n] [DecidableEq n]
    {X : Ω → Matrix m n ℝ} (hXm : AEMeasurable X μ) {M : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    Integrable (fun ω ↦ (X ω)ᵀ * X ω) μ := by
  classical
  let T : Matrix m n ℝ →L[ℝ] Matrix n m ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hTm : AEMeasurable (fun ω ↦ (X ω)ᵀ) μ := T.continuous.measurable.comp_aemeasurable hXm
  have hTb : ∀ᵐ ω ∂μ, ‖(X ω)ᵀ‖ ≤ M := by
    filter_upwards [hXb] with ω hω; simpa only [l2_opNorm_transpose_rect] using hω
  simpa only [transpose_transpose] using integrable_mul_transpose_self hTm hTb

private lemma matrix_bernstein_rect_norm_aux {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {Z : ι → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hZ_ind : iIndepFun Z μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_int : ∀ i ∈ s, Integrable (Z i) μ) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {v : ℝ} (hv1 : ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ‖ ≤ v)
    (hv2 : ‖∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ‖ ≤ v) {t : ℝ} (ht : 0 ≤ t)
    (hdim : 0 < m + n ∨ 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * ((m + n : ℕ) : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by
  classical
  have hv_nn : 0 ≤ v := (norm_nonneg _).trans hv1
  rcases hM.eq_or_lt with rfl | hMpos
  · have hZ0 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω = 0 := fun i hi ↦ by
      filter_upwards [hZ_bdd i hi] with ω hω
      exact norm_eq_zero.mp (le_antisymm hω (norm_nonneg _))
    have hsum0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, Z i ω = 0 := by
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ0] with ω hω
      exact Finset.sum_eq_zero hω
    rcases ht.eq_or_lt with rfl | htpos
    · have hmn : 0 < m + n := hdim.resolve_right (lt_irrefl 0)
      have hmn1 : (1 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast hmn
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
        mul_zero, add_zero, Real.exp_zero, mul_one]
      linarith [measureReal_le_one (μ := μ) (s := {ω : Ω | (0 : ℝ) ≤ ‖∑ i ∈ s, Z i ω‖})]
    · have hnull : μ {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hsum0] with ω hω; simp [hω, not_le.mpr htpos]
      rw [Measure.real, hnull, ENNReal.toReal_zero]; positivity
  · let Z' : ι → Ω → Matrix (Fin m) (Fin n) ℝ := fun i ω ↦ if i ∈ s then Z i ω else 0
    have hZ'_ind : iIndepFun Z' μ :=
      hZ_ind.comp (fun i A ↦ if i ∈ s then A else 0) fun i ↦ by split_ifs <;> fun_prop
    have hZ'_meas : ∀ i, AEMeasurable (Z' i) μ := fun i ↦ by
      by_cases hi : i ∈ s
      · simpa [Z', hi] using (hZ_int i hi).aestronglyMeasurable.aemeasurable
      · simp [Z', hi]
    let D := blockDilationCLM (Fin m) (Fin n)
    let W : ι → Ω → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fun i ω ↦ D (Z' i ω)
    have hW_ind : iIndepFun W μ := hZ'_ind.comp (fun _ ↦ D) fun _ ↦ D.continuous.measurable
    have hW_meas : ∀ i, AEMeasurable (W i) μ := fun i ↦
      D.continuous.measurable.comp_aemeasurable (hZ'_meas i)
    have hW_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (W i ω).IsSymm := fun i _ ↦
      Filter.Eventually.of_forall fun ω ↦
        isHermitian_iff_isSymm.mp (isHermitian_blockDilation (Z' i ω))
    have hW_mean : ∀ i ∈ s, ∫ ω, W i ω ∂μ = 0 := fun i hi ↦ by
      have hZi : Integrable (Z' i) μ := by simpa [Z', hi] using hZ_int i hi
      rw [show (fun ω ↦ W i ω) = fun ω ↦ D (Z' i ω) from rfl, D.integral_comp_comm hZi]
      simp [Z', hi, hZ_mean i hi]
    have hW_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M := fun i hi ↦ by
      filter_upwards [hZ_bdd i hi] with ω hω
      simpa [W, D, blockDilationCLM, Z', hi, l2_opNorm_blockDilation] using hω
    let V : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := ∑ i ∈ s, ∫ ω, W i ω ^ 2 ∂μ
    have hV_eq : V = fromBlocks (∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ) 0 0
        (∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ) := by
      have hterm : ∀ i ∈ s, ∫ ω, W i ω ^ 2 ∂μ =
          fromBlocks (∫ ω, Z i ω * (Z i ω)ᵀ ∂μ) 0 0 (∫ ω, (Z i ω)ᵀ * Z i ω ∂μ) := fun i hi ↦ by
        have hZi_m : AEMeasurable (Z i) μ := (hZ_int i hi).aestronglyMeasurable.aemeasurable
        simpa [W, D, blockDilationCLM, Z', hi] using integral_blockDilation_sq
          (integrable_mul_transpose_self hZi_m (hZ_bdd i hi))
          (integrable_transpose_mul_self hZi_m (hZ_bdd i hi))
      dsimp [V]; rw [Finset.sum_congr rfl hterm, sum_fromBlocks_diag]
    have hV_norm : ‖V‖ ≤ v :=
      hV_eq ▸ (l2_opNorm_fromBlocks_diag _ _).trans (max_le hv1 hv2)
    have hbern : μ.real {ω | t ≤ ‖∑ i ∈ s, W i ω‖} ≤
        2 * (Fintype.card (Fin m ⊕ Fin n) : ℝ) *
          Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
      rcases hdim with hmn | htpos
      · have : Nonempty (Fin m ⊕ Fin n) := Fintype.card_pos_iff.mp (by simpa using hmn)
        exact matrix_bernstein_norm hW_ind hW_meas hM hW_symm hW_mean hW_bdd le_rfl ht
      · exact matrix_bernstein_norm_of_pos hW_ind hW_meas hM hW_symm hW_mean hW_bdd le_rfl htpos
    have hnorm_eq : {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} = {ω | t ≤ ‖∑ i ∈ s, W i ω‖} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      have hsum_eq : ∑ i ∈ s, W i ω = blockDilation (∑ i ∈ s, Z i ω) := by
        have hZs : ∑ i ∈ s, Z' i ω = ∑ i ∈ s, Z i ω :=
          Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hi hn
        rw [← hZs, ← map_sum D]; rfl
      rw [hsum_eq, l2_opNorm_blockDilation]
    have hexp_le : Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) ≤
        Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by
      rcases ht.eq_or_lt with rfl | htpos
      · simp
      · have hden_pos : 0 < ‖V‖ + M * t / 3 := by positivity
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos (add_le_add_left hV_norm _)
    rw [hnorm_eq]
    refine hbern.trans ?_
    have hcard : (Fintype.card (Fin m ⊕ Fin n) : ℝ) = ((m + n : ℕ) : ℝ) := by
      simp [Fintype.card_sum]
    rw [hcard]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

end RectHelpers

/-- **Rectangular Matrix Bernstein Inequality**: for independent centered `m × n` real random
matrices `Z i` (`i ∈ s`, `m + n > 0`) satisfying `‖Z i‖ ≤ M` almost surely,
`‖∑ i ∈ s, ∫ Z i * (Z i)ᵀ‖ ≤ v`, and `‖∑ i ∈ s, ∫ (Z i)ᵀ * Z i‖ ≤ v`,
`μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤ 2 * (m + n) * exp (- (t ^ 2 / 2) / (v + M * t / 3))`
for all `t ≥ 0`. -/
theorem matrix_bernstein_rect_norm {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hmn : 0 < m + n)
    {Z : ι → Ω → Matrix (Fin m) (Fin n) ℝ} (hZ_ind : iIndepFun Z μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M) (hZ_int : ∀ i ∈ s, Integrable (Z i) μ)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {v : ℝ} (hv1 : ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ‖ ≤ v)
    (hv2 : ‖∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ‖ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * ((m + n : ℕ) : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) :=
  matrix_bernstein_rect_norm_aux hZ_ind hM hZ_int hZ_mean hZ_bdd hv1 hv2 ht (Or.inl hmn)

/-- **Rectangular Matrix Bernstein Inequality (strict threshold)**: empty-dimension-safe version of
`Matrix.matrix_bernstein_rect_norm` for strictly positive thresholds `t > 0`. -/
theorem matrix_bernstein_rect_norm_of_pos {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {Z : ι → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hZ_ind : iIndepFun Z μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_int : ∀ i ∈ s, Integrable (Z i) μ) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {v : ℝ} (hv1 : ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ‖ ≤ v)
    (hv2 : ‖∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ‖ ≤ v) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * ((m + n : ℕ) : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) :=
  matrix_bernstein_rect_norm_aux hZ_ind hM hZ_int hZ_mean hZ_bdd hv1 hv2 ht.le (Or.inr ht)

/-! ### 2. Truncated Rectangular Matrix Bernstein Inequality -/

section TruncHelpers

private lemma posSemidef_mul_transpose_self {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) : (A * Aᵀ).PosSemidef := by
  classical
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A

private lemma posSemidef_integral_of_ae {Ω m : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [DecidableEq m] {F : Ω → Matrix m m ℝ} (hF_int : Integrable F μ)
    (hF_psd : ∀ᵐ ω ∂μ, (F ω).PosSemidef) : (∫ ω, F ω ∂μ).PosSemidef := by
  let T : Matrix m m ℝ →L[ℝ] Matrix m m ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hsymm : (∫ ω, F ω ∂μ).IsSymm := by
    have hT : (∫ ω, F ω ∂μ)ᵀ = ∫ ω, (F ω)ᵀ ∂μ := (T.integral_comp_comm hF_int).symm
    change (∫ ω, F ω ∂μ)ᵀ = ∫ ω, F ω ∂μ
    rw [hT]; exact integral_congr_ae (by filter_upwards [hF_psd] with ω hω; exact hω.isHermitian)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
  let L : Matrix m m ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ star x ⬝ᵥ B *ᵥ x
      map_add' := fun B₁ B₂ ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun r B ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hL : star x ⬝ᵥ (∫ ω, F ω ∂μ) *ᵥ x = ∫ ω, star x ⬝ᵥ F ω *ᵥ x ∂μ :=
    (L.integral_comp_comm hF_int).symm
  rw [hL]; exact integral_nonneg_of_ae (by filter_upwards [hF_psd] with ω hω
                                           exact hω.re_dotProduct_nonneg x)

private lemma integral_mono_loewner_ae {Ω m : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [DecidableEq m] {F G : Ω → Matrix m m ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ) (hFG : ∀ᵐ ω ∂μ, F ω ≤ G ω) :
    ∫ ω, F ω ∂μ ≤ ∫ ω, G ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hG hF]
  exact posSemidef_integral_of_ae (hG.sub hF)
    (by filter_upwards [hFG] with ω hω; exact Matrix.le_iff.mp hω)

private lemma integral_sub_mul_transpose_sub_le {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {Y : Ω → Matrix m n ℝ} (hY_int : Integrable Y μ)
    (hY_sq : Integrable (fun ω ↦ Y ω * (Y ω)ᵀ) μ) :
    ∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) * (Y ω - ∫ ω', Y ω' ∂μ)ᵀ ∂μ ≤ ∫ ω, Y ω * (Y ω)ᵀ ∂μ := by
  set μY : Matrix m n ℝ := ∫ ω', Y ω' ∂μ
  let T : Matrix m n ℝ →L[ℝ] Matrix n m ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  let R : Matrix m n ℝ →L[ℝ] Matrix m m ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A * μYᵀ
      map_add' := fun A₁ A₂ ↦ by ext i j; simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by ext i j; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc] }
  let L : Matrix n m ℝ →L[ℝ] Matrix m m ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ μY * B
      map_add' := fun B₁ B₂ ↦ by ext i j; simp [Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r B ↦ by
        ext i j; simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm] }
  have hY_tr : Integrable (fun ω ↦ (Y ω)ᵀ) μ := T.integrable_comp hY_int
  have h1 : Integrable (fun ω ↦ Y ω * μYᵀ) μ := R.integrable_comp hY_int
  have h2 : Integrable (fun ω ↦ μY * (Y ω)ᵀ) μ := L.integrable_comp hY_tr
  have hi12 : Integrable (fun ω ↦ Y ω * (Y ω)ᵀ - Y ω * μYᵀ) μ := hY_sq.sub h1
  have hi123 : Integrable (fun ω ↦ (Y ω * (Y ω)ᵀ - Y ω * μYᵀ) - μY * (Y ω)ᵀ) μ := hi12.sub h2
  have h2_eq : ∫ ω, Y ω * μYᵀ ∂μ = μY * μYᵀ := by simpa [R, μY] using R.integral_comp_comm hY_int
  have h3_eq : ∫ ω, μY * (Y ω)ᵀ ∂μ = μY * μYᵀ :=
    (L.integral_comp_comm hY_tr).trans (congrArg (μY * ·) (T.integral_comp_comm hY_int))
  have hexpand : ∀ ω, (Y ω - μY) * (Y ω - μY)ᵀ =
      ((Y ω * (Y ω)ᵀ - Y ω * μYᵀ) - μY * (Y ω)ᵀ) + μY * μYᵀ := fun ω ↦ by
    ext r c
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  simp_rw [hexpand]
  rw [integral_add hi123 (integrable_const _), integral_sub hi12 h2, integral_sub hY_sq h1,
    h2_eq, h3_eq, integral_const, probReal_univ, one_smul, Matrix.le_iff]
  have hdiff : (∫ ω, Y ω * (Y ω)ᵀ ∂μ) -
      (((∫ ω, Y ω * (Y ω)ᵀ ∂μ) - μY * μYᵀ - μY * μYᵀ) + μY * μYᵀ) = μY * μYᵀ := by abel
  rw [hdiff]; exact posSemidef_mul_transpose_self μY

private lemma l2_opNorm_le_of_nonneg_of_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim A 0, Subsingleton.elim B 0]
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    have hA_psd : A.PosSemidef := by
      simpa only [sub_zero] using
        (Matrix.le_iff (A := (0 : Matrix (Fin m) (Fin m) ℝ)) (B := A)).mp hA
    have hB_psd : B.PosSemidef := by
      simpa only [sub_zero] using
        (Matrix.le_iff (A := (0 : Matrix (Fin m) (Fin m) ℝ)) (B := B)).mp (hA.trans hAB)
    have hB_le : B ≤ ‖B‖ • (1 : Matrix (Fin m) (Fin m) ℝ) :=
      (hB_psd.isHermitian.lambdaMax_le_iff_le_smul_one ‖B‖).mp hB_psd.lambdaMax_eq_norm.le
    rw [← hA_psd.lambdaMax_eq_norm]
    exact (hA_psd.isHermitian.lambdaMax_le_iff_le_smul_one ‖B‖).mpr (hAB.trans hB_le)

private lemma norm_sum_integral_centered_mul_transpose_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ} {s : Finset ι}
    {Y Z : ι → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hY_int : ∀ i ∈ s, Integrable (Y i) μ)
    (hY_sq_int : ∀ i ∈ s, Integrable (fun ω ↦ Y i ω * (Y i ω)ᵀ) μ)
    (hZ_sq_int : ∀ i ∈ s, Integrable (fun ω ↦ Z i ω * (Z i ω)ᵀ) μ)
    (hYZ_le : ∀ i ∈ s, ∀ᵐ ω ∂μ, Y i ω * (Y i ω)ᵀ ≤ Z i ω * (Z i ω)ᵀ)
    {v : ℝ} (hVar : ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ‖ ≤ v) :
    ‖∑ i ∈ s, ∫ ω, (Y i ω - ∫ ω', Y i ω' ∂μ) * (Y i ω - ∫ ω', Y i ω' ∂μ)ᵀ ∂μ‖ ≤ v := by
  have h0 : (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      ∑ i ∈ s, ∫ ω, (Y i ω - ∫ ω', Y i ω' ∂μ) * (Y i ω - ∫ ω', Y i ω' ∂μ)ᵀ ∂μ := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Matrix.le_iff, sub_zero]
    refine posSemidef_integral_of_ae ?_ (Filter.Eventually.of_forall fun ω ↦
      posSemidef_mul_transpose_self (Y i ω - ∫ ω', Y i ω' ∂μ))
    set μY := ∫ ω', Y i ω' ∂μ
    let L : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ A * μYᵀ
          map_add' := fun A₁ A₂ ↦ by
            ext r c; simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r A ↦ by
            ext r c; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc] }
    let R : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ μY * Aᵀ
          map_add' := fun A₁ A₂ ↦ by
            ext r c; simp [Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r A ↦ by
            ext r c; simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm] }
    have hexp : ∀ ω, (Y i ω - μY) * (Y i ω - μY)ᵀ =
        ((Y i ω * (Y i ω)ᵀ - L (Y i ω)) - R (Y i ω)) + μY * μYᵀ := fun ω ↦ by
      ext r c
      simp only [L, R, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    simp_rw [hexp]
    exact (((hY_sq_int i hi).sub (L.integrable_comp (hY_int i hi))).sub
      (R.integrable_comp (hY_int i hi))).add (integrable_const _)
  have hle : (∑ i ∈ s, ∫ ω, (Y i ω - ∫ ω', Y i ω' ∂μ) * (Y i ω - ∫ ω', Y i ω' ∂μ)ᵀ ∂μ) ≤
      ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ :=
    Finset.sum_le_sum fun i hi ↦
      (integral_sub_mul_transpose_sub_le (hY_int i hi) (hY_sq_int i hi)).trans
        (integral_mono_loewner_ae (hY_sq_int i hi) (hZ_sq_int i hi) (hYZ_le i hi))
  exact (l2_opNorm_le_of_nonneg_of_le h0 hle).trans hVar

private lemma integral_trunc_eq_neg_setIntegral {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [Fintype n] [DecidableEq n] {X : Ω → Matrix m n ℝ}
    (hX_int : Integrable X μ) (hX_mean : ∫ ω, X ω ∂μ = 0) (M : ℝ) :
    ∫ ω, (if ‖X ω‖ ≤ M then X ω else 0) ∂μ = -∫ ω in {ω | M < ‖X ω‖}, X ω ∂μ := by
  classical
  let S : Set Ω := {ω | ‖X ω‖ ≤ M}
  have hS : NullMeasurableSet S μ :=
    nullMeasurableSet_le (continuous_norm.measurable.comp_aemeasurable
      hX_int.aestronglyMeasurable.aemeasurable) aemeasurable_const
  have hSc : Sᶜ = {ω | M < ‖X ω‖} := by ext ω; simp [S]
  have hind : (fun ω ↦ if ‖X ω‖ ≤ M then X ω else 0) = S.indicator X := by
    ext ω; simp [Set.indicator, S]
  have hadd := integral_add_compl₀ hS hX_int
  rw [← integral_indicator₀ hS, ← hind, hSc, hX_mean] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

private lemma norm_sum_le_of_trunc {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    (Z W μY : ι → E) (hZ : ∀ i ∈ s, Z i = W i + μY i)
    {M_trunc : ℝ} (hμY : ∀ i ∈ s, ‖μY i‖ ≤ M_trunc) :
    ‖∑ i ∈ s, Z i‖ ≤ ‖∑ i ∈ s, W i‖ + (s.card : ℝ) * M_trunc := by
  have hZY : ∑ i ∈ s, Z i = (∑ i ∈ s, W i) + ∑ i ∈ s, μY i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hZ
  have hbias : ‖∑ i ∈ s, μY i‖ ≤ (s.card : ℝ) * M_trunc :=
    (norm_sum_le s μY).trans ((Finset.sum_le_sum hμY).trans_eq (by simp))
  calc ‖∑ i ∈ s, Z i‖
      = ‖(∑ i ∈ s, W i) + ∑ i ∈ s, μY i‖ := congrArg norm hZY
    _ ≤ ‖∑ i ∈ s, W i‖ + ‖∑ i ∈ s, μY i‖ := norm_add_le _ _
    _ ≤ ‖∑ i ∈ s, W i‖ + (s.card : ℝ) * M_trunc := add_le_add_right hbias _

private lemma matrix_bernstein_truncated_norm_aux {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {Z : ι → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hZ_ind : iIndepFun Z μ) {s : Finset ι} (hZ_L2 : ∀ i ∈ s, MemLp (Z i) 2 μ)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0) {M : ℝ} (hM : 0 ≤ M)
    {p_tail M_trunc : ℝ}
    (hTail : ∀ i ∈ s, μ.real {ω | M < ‖Z i ω‖} ≤ p_tail)
    (hTrunc : ∀ i ∈ s, ‖∫ ω in {ω | M < ‖Z i ω‖}, Z i ω ∂μ‖ ≤ M_trunc)
    {v : ℝ} (hVar1 : ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ‖ ≤ v)
    (hVar2 : ‖∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ‖ ≤ v) {t : ℝ} (ht : 0 ≤ t)
    (hdim : 0 < m + n ∨ 0 < t) :
    μ.real {ω | (s.card : ℝ) * M_trunc + t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      (s.card : ℝ) * p_tail +
        2 * ((m + n : ℕ) : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + 2 * M * t / 3)) := by
  classical
  let Y : ι → Ω → Matrix (Fin m) (Fin n) ℝ := fun i ω ↦ if ‖Z i ω‖ ≤ M then Z i ω else 0
  let μY : ι → Matrix (Fin m) (Fin n) ℝ := fun i ↦ ∫ ω, Y i ω ∂μ
  let W : ι → Ω → Matrix (Fin m) (Fin n) ℝ := fun i ω ↦ if i ∈ s then Y i ω - μY i else 0
  have hZ_int : ∀ i ∈ s, Integrable (Z i) μ := fun i hi ↦ (hZ_L2 i hi).integrable one_le_two
  have hY_meas : ∀ i ∈ s, AEMeasurable (Y i) μ := fun i hi ↦ by
    have hZm := (hZ_int i hi).aestronglyMeasurable.aemeasurable
    obtain ⟨t₀, ht₀_meas, ht₀_ae⟩ := nullMeasurableSet_le
      (continuous_norm.measurable.comp_aemeasurable hZm) aemeasurable_const
    have hYmk : Measurable (fun ω ↦
        if ω ∈ t₀ then hZm.mk (Z i) ω else (0 : Matrix (Fin m) (Fin n) ℝ)) :=
      Measurable.ite ht₀_meas hZm.measurable_mk measurable_const
    refine hYmk.aemeasurable.congr ?_
    filter_upwards [hZm.ae_eq_mk, ht₀_ae] with ω hZω hSω
    have hmem : ‖Z i ω‖ ≤ M ↔ ω ∈ t₀ := by
      simpa only [Function.comp_apply] using hSω
    by_cases h : ω ∈ t₀
    · have hle : ‖Z i ω‖ ≤ M := hmem.mpr h
      exact ((ite_eq_left_iff.mpr fun hn ↦ absurd h hn).trans hZω.symm).trans
        (ite_eq_left_iff.mpr fun hn ↦ absurd hle hn).symm
    · have hnle : ¬ (‖Z i ω‖ ≤ M) := fun hle ↦ h (hmem.mp hle)
      exact (ite_eq_right_iff.mpr fun hp ↦ absurd hp h).trans
        (ite_eq_right_iff.mpr fun hp ↦ absurd hp hnle).symm
  have hY_bdd : ∀ i ∈ s, ∀ ω, ‖Y i ω‖ ≤ M := fun i _ ω ↦ by
    dsimp [Y]; split_ifs with h
    · exact h
    · simpa using hM
  have hY_int : ∀ i ∈ s, Integrable (Y i) μ := fun i hi ↦
    Integrable.of_bound (hY_meas i hi).aestronglyMeasurable M
      (Filter.Eventually.of_forall (hY_bdd i hi))
  have hW_ind : iIndepFun W μ :=
    hZ_ind.comp (fun i A ↦ if i ∈ s then (if ‖A‖ ≤ M then A else 0) - μY i else 0) fun i ↦ by
      split_ifs
      · exact (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
          measurable_id measurable_const).sub measurable_const
      · exact measurable_const
  have hW_int : ∀ i ∈ s, Integrable (W i) μ := fun i hi ↦ by
    simp only [W, hi, ↓reduceIte]; exact (hY_int i hi).sub (integrable_const (μY i))
  have hW_mean : ∀ i ∈ s, ∫ ω, W i ω ∂μ = 0 := fun i hi ↦ by
    simp only [W, hi, ↓reduceIte]
    rw [integral_sub (hY_int i hi) (integrable_const (μY i)), integral_const, probReal_univ,
      one_smul, sub_self]
  have hW_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ 2 * M := fun i hi ↦ by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simp only [W, hi, ↓reduceIte]
    have hμY_le : ‖μY i‖ ≤ M := (norm_integral_le_integral_norm _).trans
      (by simpa using integral_mono (hY_int i hi).norm (integrable_const M) (hY_bdd i hi))
    linarith [norm_sub_le (Y i ω) (μY i), hY_bdd i hi ω]
  have hZ_sq_int : ∀ i ∈ s, Integrable (fun ω ↦ Z i ω * (Z i ω)ᵀ) μ := fun i hi ↦ by
    refine Integrable.mono' (hZ_L2 i hi).norm.integrable_sq
      ((continuous_mul_transpose_self (Fin m) (Fin n)).measurable.comp_aemeasurable
        (hZ_int i hi).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmul : ‖Z i ω * (Z i ω)ᵀ‖ ≤ ‖Z i ω‖ * ‖(Z i ω)ᵀ‖ := l2_opNorm_mul_le_rect _ _
    rwa [l2_opNorm_transpose_rect, ← sq] at hmul
  have hZ_tsq_int : ∀ i ∈ s, Integrable (fun ω ↦ (Z i ω)ᵀ * Z i ω) μ := fun i hi ↦ by
    refine Integrable.mono' (hZ_L2 i hi).norm.integrable_sq
      ((continuous_transpose_mul_self (Fin m) (Fin n)).measurable.comp_aemeasurable
        (hZ_int i hi).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmul : ‖(Z i ω)ᵀ * Z i ω‖ ≤ ‖(Z i ω)ᵀ‖ * ‖Z i ω‖ := l2_opNorm_mul_le_rect _ _
    rwa [l2_opNorm_transpose_rect, ← sq] at hmul
  have hW_var1 : ‖∑ i ∈ s, ∫ ω, W i ω * (W i ω)ᵀ ∂μ‖ ≤ v := by
    have h1 := norm_sum_integral_centered_mul_transpose_le hY_int
      (fun i hi ↦ integrable_mul_transpose_self (hY_meas i hi)
        (Filter.Eventually.of_forall (hY_bdd i hi)))
      hZ_sq_int (fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Matrix.le_iff]; dsimp [Y]; split_ifs
        · rw [sub_self]; exact PosSemidef.zero
        · simp [posSemidef_mul_transpose_self]) hVar1
    refine (le_of_eq ?_).trans h1
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ integral_congr_ae ?_
    filter_upwards with ω; simp [W, hi, μY]
  have hW_var2 : ‖∑ i ∈ s, ∫ ω, (W i ω)ᵀ * W i ω ∂μ‖ ≤ v := by
    let T : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
    have hT_app : ∀ A : Matrix (Fin m) (Fin n) ℝ, T A = Aᵀ := fun _ ↦ rfl
    let Y_tr : ι → Ω → Matrix (Fin n) (Fin m) ℝ := fun i ω ↦ (Y i ω)ᵀ
    let Z_tr : ι → Ω → Matrix (Fin n) (Fin m) ℝ := fun i ω ↦ (Z i ω)ᵀ
    have hY_tr_bdd : ∀ i ∈ s, ∀ ω, ‖Y_tr i ω‖ ≤ M := fun i hi ω ↦ by
      simp [Y_tr, l2_opNorm_transpose_rect, hY_bdd i hi ω]
    have hYZ_tr : ∀ i ∈ s, ∀ᵐ ω ∂μ, Y_tr i ω * (Y_tr i ω)ᵀ ≤ Z_tr i ω * (Z_tr i ω)ᵀ := by
      intro i _; refine Filter.Eventually.of_forall fun ω ↦ ?_; rw [Matrix.le_iff]
      by_cases hle : ‖Z i ω‖ ≤ M
      · have hYeq : Y_tr i ω = Z_tr i ω := by simp [Y_tr, Z_tr, Y, hle]
        rw [hYeq, sub_self]; exact PosSemidef.zero
      · have hY0 : Y_tr i ω = 0 := by simp [Y_tr, Y, hle]
        rw [hY0, Matrix.zero_mul, sub_zero]; exact posSemidef_mul_transpose_self (Z_tr i ω)
    have h1 := norm_sum_integral_centered_mul_transpose_le
      (fun i hi ↦ T.integrable_comp (hY_int i hi))
      (fun i hi ↦ integrable_mul_transpose_self
        (T.continuous.measurable.comp_aemeasurable (hY_meas i hi))
        (Filter.Eventually.of_forall (hY_tr_bdd i hi)))
      (fun i hi ↦ by simpa [Z_tr] using hZ_tsq_int i hi)
      hYZ_tr (by simpa [Z_tr] using hVar2)
    refine (le_of_eq ?_).trans h1
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ integral_congr_ae ?_
    have hYT : ∫ ω', (Y i ω')ᵀ ∂μ = (μY i)ᵀ := T.integral_comp_comm (hY_int i hi)
    filter_upwards with ω
    simp only [W, hi, ↓reduceIte, hT_app, transpose_sub, transpose_transpose]
    rw [hYT, transpose_transpose]
  have hrect := matrix_bernstein_rect_norm_aux hW_ind (by positivity : 0 ≤ 2 * M) hW_int hW_mean
    hW_bdd hW_var1 hW_var2 ht hdim
  have hμY_norm : ∀ i ∈ s, ‖μY i‖ ≤ M_trunc := fun i hi ↦ by
    have heq := integral_trunc_eq_neg_setIntegral (hZ_int i hi) (hZ_mean i hi) M
    dsimp [μY, Y]; rw [heq, norm_neg]; exact hTrunc i hi
  have hsub : {ω | (s.card : ℝ) * M_trunc + t ≤ ‖∑ i ∈ s, Z i ω‖} ⊆
      (⋃ i ∈ s, {ω | M < ‖Z i ω‖}) ∪ {ω | t ≤ ‖∑ i ∈ s, W i ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop] at hω ⊢
    by_cases hbad : ∃ i ∈ s, M < ‖Z i ω‖
    · exact Or.inl hbad
    · right; push Not at hbad
      have htri := norm_sum_le_of_trunc s (fun i ↦ Z i ω) (fun i ↦ W i ω) μY
        (fun i hi ↦ by simp [W, Y, hi, hbad i hi]) hμY_norm
      linarith
  have hunion : μ.real {ω | (s.card : ℝ) * M_trunc + t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      (∑ i ∈ s, μ.real {ω | M < ‖Z i ω‖}) + μ.real {ω | t ≤ ‖∑ i ∈ s, W i ω‖} :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_biUnion_finset_le s fun i ↦ {ω | M < ‖Z i ω‖}) _))
  have htail_sum : (∑ i ∈ s, μ.real {ω | M < ‖Z i ω‖}) ≤ (s.card : ℝ) * p_tail :=
    (Finset.sum_le_sum hTail).trans_eq (by simp)
  linarith

end TruncHelpers

/-- **Truncated Rectangular Matrix Bernstein Inequality**: for independent centered `L²` random
matrices `Z i : Ω → Matrix (Fin m) (Fin n) ℝ` (`i ∈ s`, `m + n > 0`), truncation level `M ≥ 0`,
tail probability bound `p_tail`, truncation expectation norm bound `M_trunc`, and row/column
second-moment norm bound `v`,
`μ.real {ω | s.card * M_trunc + t ≤ ‖∑ i ∈ s, Z i ω‖} ≤`
`s.card * p_tail + 2 * (m + n) * exp (- (t ^ 2 / 2) / (v + 2 * M * t / 3))`
for every `t ≥ 0`. -/
theorem matrix_bernstein_truncated_norm {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hmn : 0 < m + n)
    {Z : ι → Ω → Matrix (Fin m) (Fin n) ℝ} (hZ_ind : iIndepFun Z μ)
    {s : Finset ι} (hZ_L2 : ∀ i ∈ s, MemLp (Z i) 2 μ)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0) {M : ℝ} (hM : 0 ≤ M)
    {p_tail M_trunc : ℝ}
    (hTail : ∀ i ∈ s, μ.real {ω | M < ‖Z i ω‖} ≤ p_tail)
    (hTrunc : ∀ i ∈ s, ‖∫ ω in {ω | M < ‖Z i ω‖}, Z i ω ∂μ‖ ≤ M_trunc)
    {v : ℝ} (hVar1 : ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ‖ ≤ v)
    (hVar2 : ‖∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ‖ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (s.card : ℝ) * M_trunc + t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      (s.card : ℝ) * p_tail +
        2 * ((m + n : ℕ) : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + 2 * M * t / 3)) :=
  matrix_bernstein_truncated_norm_aux hZ_ind hZ_L2 hZ_mean hM hTail hTrunc hVar1 hVar2 ht
    (Or.inl hmn)

/-- **Truncated Rectangular Matrix Bernstein Inequality (strict threshold)**: empty-dimension-safe
version of `Matrix.matrix_bernstein_truncated_norm` for strictly positive thresholds `t > 0`. -/
theorem matrix_bernstein_truncated_norm_of_pos {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {Z : ι → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hZ_ind : iIndepFun Z μ) {s : Finset ι} (hZ_L2 : ∀ i ∈ s, MemLp (Z i) 2 μ)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0) {M : ℝ} (hM : 0 ≤ M)
    {p_tail M_trunc : ℝ}
    (hTail : ∀ i ∈ s, μ.real {ω | M < ‖Z i ω‖} ≤ p_tail)
    (hTrunc : ∀ i ∈ s, ‖∫ ω in {ω | M < ‖Z i ω‖}, Z i ω ∂μ‖ ≤ M_trunc)
    {v : ℝ} (hVar1 : ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ‖ ≤ v)
    (hVar2 : ‖∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ‖ ≤ v) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | (s.card : ℝ) * M_trunc + t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      (s.card : ℝ) * p_tail +
        2 * ((m + n : ℕ) : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + 2 * M * t / 3)) :=
  matrix_bernstein_truncated_norm_aux hZ_ind hZ_L2 hZ_mean hM hTail hTrunc hVar1 hVar2 ht.le
    (Or.inr ht)

/-! ### 3. Concrete `Fin 2` Witnesses -/

private def fin2RankOneOffDiag : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]

private lemma l2_opNorm_diag2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖diagonal (![a, b] : Fin 2 → ℝ)‖ = max a b := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ ?_)
    (max_le ?_ ?_)
  · fin_cases i
    · simp [Real.norm_of_nonneg ha]
    · simp [Real.norm_of_nonneg hb]
  · simpa [Real.norm_of_nonneg ha] using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0
  · simpa [Real.norm_of_nonneg hb] using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1

private lemma l2_opNorm_fin2RankOneOffDiag : ‖fin2RankOneOffDiag‖ = 1 := by
  have hsq : fin2RankOneOffDiagᵀ * fin2RankOneOffDiag = diagonal (![0, 1] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fin2RankOneOffDiag, Matrix.mul_apply]
  have h2 : ‖fin2RankOneOffDiag‖ * ‖fin2RankOneOffDiag‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hsq,
      l2_opNorm_diag2 0 1 le_rfl zero_le_one]
    norm_num
  nlinarith [norm_nonneg fin2RankOneOffDiag]

private lemma integral_fin4_uniform (f : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ ω, f ω ∂((4 : ℝ≥0∞)⁻¹ • Measure.count) = (4 : ℝ)⁻¹ • (f 0 + f 1 + f 2 + f 3) := by
  let μ : Measure (Fin 4) := (4 : ℝ≥0∞)⁻¹ • Measure.count
  have : IsProbabilityMeasure μ := ⟨by
    simp [μ, Measure.count_apply_finite, Finset.card_univ, ENNReal.inv_mul_cancel]⟩
  have hpt : ∀ ω : Fin 4, μ.real {ω} = (4 : ℝ)⁻¹ := fun ω ↦ by
    simp [μ, Measure.real, smul_apply]
  change ∫ ω, f ω ∂μ = _
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
  simp_rw [hpt, ← smul_add]

/-- Positive `Fin 2 × Fin 2` witness for `Matrix.matrix_bernstein_truncated_norm`: on `Ω = Fin 4`
with uniform probability measure, a centered non-symmetric random matrix `Z 0` taking values
`± A₀` (`‖A₀‖ = 1`) and `± 2 A₀` (`‖2 A₀‖ = 2 > 1`) satisfies all hypotheses at truncation level
`M = 1` with `p_tail = 1 / 2`, `M_trunc = 0`, `v = 5 / 2`, and exact tail probability `1 / 2`. -/
theorem truncated_matrix_bernstein_witness_fin_two :
    ∃ (μ : Measure (Fin 4)) (Z : Fin 1 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧
        (∀ i ∈ ({0} : Finset (Fin 1)), MemLp (Z i) 2 μ) ∧
        (∀ i ∈ ({0} : Finset (Fin 1)), ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i ∈ ({0} : Finset (Fin 1)), μ.real {ω | 1 < ‖Z i ω‖} ≤ 1 / 2) ∧
        (∀ i ∈ ({0} : Finset (Fin 1)), ‖∫ ω in {ω | 1 < ‖Z i ω‖}, Z i ω ∂μ‖ ≤ 0) ∧
        ‖∑ i ∈ ({0} : Finset (Fin 1)), ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ‖ ≤ 5 / 2 ∧
        ‖∑ i ∈ ({0} : Finset (Fin 1)), ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ‖ ≤ 5 / 2 ∧
        μ.real {ω : Fin 4 | (({0} : Finset (Fin 1)).card : ℝ) * 0 + 2 ≤
          ‖∑ i ∈ ({0} : Finset (Fin 1)), Z i ω‖} = 1 / 2 ∧
        μ.real {ω : Fin 4 | (({0} : Finset (Fin 1)).card : ℝ) * 0 + 2 ≤
          ‖∑ i ∈ ({0} : Finset (Fin 1)), Z i ω‖} ≤
          (({0} : Finset (Fin 1)).card : ℝ) * (1 / 2) +
            2 * ((2 + 2 : ℕ) : ℝ) * Real.exp (-(2 ^ 2 / 2) / (5 / 2 + 2 * 1 * 2 / 3)) := by
  let μ : Measure (Fin 4) := (4 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp [μ, Measure.count_apply_finite, Finset.card_univ, ENNReal.inv_mul_cancel]⟩
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := fin2RankOneOffDiag
  have hA₀ : ‖A₀‖ = 1 := l2_opNorm_fin2RankOneOffDiag
  let Z : Fin 1 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ ![A₀, -A₀, (2 : ℝ) • A₀, (-2 : ℝ) • A₀]
  have hZ_norm : ∀ ω : Fin 4, ‖Z 0 ω‖ = ![1, 1, 2, 2] ω := fun ω ↦ by
    fin_cases ω <;> simp [Z, norm_neg, norm_smul, hA₀]
  have hZ_mean : ∀ i ∈ ({0} : Finset (Fin 1)), ∫ ω, Z i ω ∂μ = 0 := by
    intro i hi; rw [Finset.mem_singleton.mp hi, integral_fin4_uniform]
    have hsum : Z 0 0 + Z 0 1 + Z 0 2 + Z 0 3 = 0 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [Z, A₀, fin2RankOneOffDiag]
    rw [hsum, smul_zero]
  have hset_tail : {ω : Fin 4 | 1 < ‖Z 0 ω‖} = ({2, 3} : Set (Fin 4)) := by
    ext ω; fin_cases ω <;> simp [hZ_norm]
  have hmeas_tail : μ.real {ω : Fin 4 | 1 < ‖Z 0 ω‖} = 1 / 2 := by
    have hdisj : Disjoint ({2} : Set (Fin 4)) {3} := by simp
    rw [hset_tail, show ({2, 3} : Set (Fin 4)) = {2} ∪ {3} from rfl,
      measureReal_union hdisj MeasurableSet.of_discrete]
    simp [μ, Measure.real, smul_apply]; norm_num
  have hTail : ∀ i ∈ ({0} : Finset (Fin 1)), μ.real {ω | 1 < ‖Z i ω‖} ≤ 1 / 2 := by
    intro i hi; rw [Finset.mem_singleton.mp hi, hmeas_tail]
  have hTrunc : ∀ i ∈ ({0} : Finset (Fin 1)), ‖∫ ω in {ω | 1 < ‖Z i ω‖}, Z i ω ∂μ‖ ≤ 0 := by
    intro i hi; rw [Finset.mem_singleton.mp hi, hset_tail]
    rw [← integral_indicator MeasurableSet.of_discrete, integral_fin4_uniform]
    have hsum : ({2, 3} : Set (Fin 4)).indicator (Z 0) 0 +
        ({2, 3} : Set (Fin 4)).indicator (Z 0) 1 +
        ({2, 3} : Set (Fin 4)).indicator (Z 0) 2 +
        ({2, 3} : Set (Fin 4)).indicator (Z 0) 3 = 0 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [Z, A₀, fin2RankOneOffDiag]
    rw [hsum, smul_zero, norm_zero]
  have hVar1 : ‖∑ i ∈ ({0} : Finset (Fin 1)), ∫ ω, Z i ω * (Z i ω)ᵀ ∂μ‖ ≤ 5 / 2 := by
    rw [Finset.sum_singleton, integral_fin4_uniform]
    have hsum : Z 0 0 * (Z 0 0)ᵀ + Z 0 1 * (Z 0 1)ᵀ + Z 0 2 * (Z 0 2)ᵀ + Z 0 3 * (Z 0 3)ᵀ =
        (10 : ℝ) • diagonal (![1, 0] : Fin 2 → ℝ) := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_two, Z, A₀, fin2RankOneOffDiag] <;>
        norm_num
    rw [hsum, smul_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
      l2_opNorm_diag2 1 0 zero_le_one le_rfl]
    norm_num
  have hVar2 : ‖∑ i ∈ ({0} : Finset (Fin 1)), ∫ ω, (Z i ω)ᵀ * Z i ω ∂μ‖ ≤ 5 / 2 := by
    rw [Finset.sum_singleton, integral_fin4_uniform]
    have hsum : (Z 0 0)ᵀ * Z 0 0 + (Z 0 1)ᵀ * Z 0 1 + (Z 0 2)ᵀ * Z 0 2 + (Z 0 3)ᵀ * Z 0 3 =
        (10 : ℝ) • diagonal (![0, 1] : Fin 2 → ℝ) := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_two, Z, A₀, fin2RankOneOffDiag] <;>
        norm_num
    rw [hsum, smul_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
      l2_opNorm_diag2 0 1 le_rfl zero_le_one]
    norm_num
  have hprob : μ.real {ω : Fin 4 | (({0} : Finset (Fin 1)).card : ℝ) * 0 + 2 ≤
      ‖∑ i ∈ ({0} : Finset (Fin 1)), Z i ω‖} = 1 / 2 := by
    have hset : {ω : Fin 4 | (({0} : Finset (Fin 1)).card : ℝ) * 0 + 2 ≤
        ‖∑ i ∈ ({0} : Finset (Fin 1)), Z i ω‖} = {ω : Fin 4 | 1 < ‖Z 0 ω‖} := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.card_singleton, Nat.cast_one, mul_zero,
        zero_add, Finset.sum_singleton, hZ_norm ω]
      fin_cases ω <;> norm_num
    rw [hset, hmeas_tail]
  have hL2 : ∀ i ∈ ({0} : Finset (Fin 1)), MemLp (Z i) 2 μ := fun i _ ↦
    MemLp.of_bound (Measurable.of_discrete (f := Z i)).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun ω ↦ by
        fin_cases ω <;> simp [Z, norm_neg, norm_smul, hA₀])
  exact ⟨μ, Z, hμ, iIndepFun.of_subsingleton, hL2, hZ_mean, hTail, hTrunc, hVar1, hVar2, hprob,
    matrix_bernstein_truncated_norm (by decide : 0 < 2 + 2) iIndepFun.of_subsingleton
      hL2 hZ_mean zero_le_one hTail hTrunc hVar1 hVar2 (by norm_num)⟩

/-- Negative truncation-level sharpness witness on `Fin 2 × Fin 2`: for skewed centered
`Z 0 : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ` taking `-1` with probability `3 / 4` and `(3 : ℝ) • 1`
with probability `1 / 4`, at truncation level `M = 1` the tail probability is `p_tail = 1 / 4 < 1`
and the truncation expectation norm is `M_trunc = 3 / 4 > 0`. Without the `(s.card : ℝ) * M_trunc`
bias shift on the threshold (`t = 1 / 2`), `{ω | 1 / 2 ≤ ‖Z 0 ω‖}` is all of `Fin 4` (probability
`1`), whereas `{ω | 1 / 2 ≤ ‖Y 0 ω - ∫ Y 0‖}` has probability only `1 / 4`. -/
theorem truncation_level_sharpness_witness_fin_two :
    ∃ (μ : Measure (Fin 4)) (Z : Fin 1 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧
        (∫ ω, Z 0 ω ∂μ = 0) ∧
        μ.real {ω | (1 : ℝ) < ‖Z 0 ω‖} = 1 / 4 ∧
        ‖∫ ω in {ω | (1 : ℝ) < ‖Z 0 ω‖}, Z 0 ω ∂μ‖ = 3 / 4 ∧
        μ.real {ω | (1 / 2 : ℝ) ≤ ‖Z 0 ω‖} = 1 ∧
        μ.real {ω | (1 / 2 : ℝ) ≤
          ‖(if ‖Z 0 ω‖ ≤ 1 then Z 0 ω else 0) -
            ∫ ω', (if ‖Z 0 ω'‖ ≤ 1 then Z 0 ω' else 0) ∂μ‖} = 1 / 4 := by
  let μ : Measure (Fin 4) := (4 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp [μ, Measure.count_apply_finite, Finset.card_univ, ENNReal.inv_mul_cancel]⟩
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hI₂ : ‖I₂‖ = 1 := by
    rw [show I₂ = diagonal (![1, 1] : Fin 2 → ℝ) from by
        ext r c; fin_cases r <;> fin_cases c <;> simp [I₂],
      l2_opNorm_diag2 1 1 zero_le_one zero_le_one, max_self]
  let Z : Fin 1 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ ![-I₂, -I₂, -I₂, (3 : ℝ) • I₂]
  have hZ_norm : ∀ ω : Fin 4, ‖Z 0 ω‖ = ![1, 1, 1, 3] ω := fun ω ↦ by
    fin_cases ω <;> simp [Z, norm_neg, norm_smul, hI₂]
  have hZ_mean : ∫ ω, Z 0 ω ∂μ = 0 := by
    rw [integral_fin4_uniform]
    have hsum : Z 0 0 + Z 0 1 + Z 0 2 + Z 0 3 = 0 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [Z, I₂] <;> ring
    rw [hsum, smul_zero]
  have hset_tail : {ω : Fin 4 | (1 : ℝ) < ‖Z 0 ω‖} = ({3} : Set (Fin 4)) := by
    ext ω; fin_cases ω <;> simp [hZ_norm]
  have hp_tail : μ.real {ω | (1 : ℝ) < ‖Z 0 ω‖} = 1 / 4 := by
    rw [hset_tail, Measure.real, smul_apply, Measure.count_singleton]; norm_num
  have hY_int : ∫ ω, (if ‖Z 0 ω‖ ≤ 1 then Z 0 ω else 0) ∂μ = (-3 / 4 : ℝ) • I₂ := by
    rw [integral_fin4_uniform]
    have hsum : (if ‖Z 0 0‖ ≤ 1 then Z 0 0 else 0) +
        (if ‖Z 0 1‖ ≤ 1 then Z 0 1 else 0) +
        (if ‖Z 0 2‖ ≤ 1 then Z 0 2 else 0) +
        (if ‖Z 0 3‖ ≤ 1 then Z 0 3 else 0) = (-3 : ℝ) • I₂ := by
      have h0 : ‖Z 0 0‖ ≤ 1 := by simp [hZ_norm]
      have h1 : ‖Z 0 1‖ ≤ 1 := by simp [hZ_norm]
      have h2 : ‖Z 0 2‖ ≤ 1 := by simp [hZ_norm]
      have h3 : ¬ (‖Z 0 3‖ ≤ 1) := by simp [hZ_norm]
      simp only [h0, ↓reduceIte, h1, h2, h3, add_zero]
      ext r c; fin_cases r <;> fin_cases c <;> simp [Z, I₂] <;> ring
    rw [hsum, smul_smul]; norm_num
  have hM_trunc : ‖∫ ω in {ω | (1 : ℝ) < ‖Z 0 ω‖}, Z 0 ω ∂μ‖ = 3 / 4 := by
    have heq := integral_trunc_eq_neg_setIntegral (Integrable.of_finite : Integrable (Z 0) μ)
      hZ_mean 1
    have hset_int : ∫ ω in {ω | (1 : ℝ) < ‖Z 0 ω‖}, Z 0 ω ∂μ = (3 / 4 : ℝ) • I₂ := by
      rw [hY_int] at heq
      ext r c
      have hrc := congrFun (congrFun heq r) c
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hrc
      rw [Matrix.smul_apply, smul_eq_mul]
      linarith
    rw [hset_int, norm_smul, Real.norm_of_nonneg (by norm_num), hI₂, mul_one]
  have hfull : μ.real {ω | (1 / 2 : ℝ) ≤ ‖Z 0 ω‖} = 1 := by
    have huniv : {ω : Fin 4 | (1 / 2 : ℝ) ≤ ‖Z 0 ω‖} = Set.univ := by
      ext ω; fin_cases ω <;> simp [hZ_norm] <;> norm_num
    rw [huniv, probReal_univ]
  have hcentered : μ.real {ω | (1 / 2 : ℝ) ≤
      ‖(if ‖Z 0 ω‖ ≤ 1 then Z 0 ω else 0) -
        ∫ ω', (if ‖Z 0 ω'‖ ≤ 1 then Z 0 ω' else 0) ∂μ‖} = 1 / 4 := by
    simp_rw [hY_int]
    have hlt : ∀ ω : Fin 4, ω ≠ 3 →
        ‖(if ‖Z 0 ω‖ ≤ 1 then Z 0 ω else 0) - (-3 / 4 : ℝ) • I₂‖ < 1 / 2 := by
      intro ω hω
      have hle1 : ‖Z 0 ω‖ ≤ 1 := by revert hω; fin_cases ω <;> simp [hZ_norm]
      have hval : Z 0 ω = -I₂ := by revert hω; fin_cases ω <;> simp [Z]
      have hite : (if ‖Z 0 ω‖ ≤ 1 then Z 0 ω else 0) = -I₂ :=
        (ite_eq_left_iff.mpr fun h ↦ absurd hle1 h).trans hval
      rw [hite, show -I₂ - (-3 / 4 : ℝ) • I₂ = (-1 / 4 : ℝ) • I₂ from by
        ext r c; fin_cases r <;> fin_cases c <;> simp [I₂] <;> ring, norm_smul, hI₂]
      norm_num
    have h3 : ¬ (‖Z 0 3‖ ≤ 1) := by simp [hZ_norm]
    have hset : {ω : Fin 4 | (1 / 2 : ℝ) ≤
        ‖(if ‖Z 0 ω‖ ≤ 1 then Z 0 ω else 0) - (-3 / 4 : ℝ) • I₂‖} = ({3} : Set (Fin 4)) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hge; by_contra hne; exact (not_lt_of_ge hge) (hlt ω hne)
      · rintro rfl
        have hite3 : (if ‖Z 0 3‖ ≤ 1 then Z 0 3 else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h h3
        rw [hite3, zero_sub, norm_neg, norm_smul, hI₂]; norm_num
    rw [hset, Measure.real, smul_apply, Measure.count_singleton]; norm_num
  exact ⟨μ, Z, hμ, hZ_mean, hp_tail, hM_trunc, hfull, hcentered⟩

end Matrix

end
