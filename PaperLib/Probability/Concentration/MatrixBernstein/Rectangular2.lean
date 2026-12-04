module

public import PaperLib.Probability.Concentration.MatrixBernstein.Covariance
public import PaperLib.Probability.RandomMatrix.Hermitization

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Rectangular Matrix Bernstein Inequalities via Girko Hermitization

This module extends the effective-variance intrinsic Matrix Bernstein inequality
(`Matrix.intrinsic_matrix_bernstein_norm_effective`) from Hermitian matrices to arbitrary
rectangular matrices `A : Matrix m n 𝕜` over any `RCLike` scalar field (`ℝ` or `ℂ`) via Girko's
block hermitization `PaperLib.Matrix.hermitize`, and derives uniform-variance and logarithmic
high-probability tail bounds.

## Main declarations

* `Matrix.matrix_bernstein_rect_norm_effective`: rectangular effective-variance Matrix Bernstein
  inequality with separate row and column matrix variance bounds `V₁ : Matrix m m 𝕜` and
  `V₂ : Matrix n n 𝕜`, prefactor `8 * ((RCLike.re V₁.trace + RCLike.re V₂.trace) / v)`, and
  threshold condition `2 / 5 ≤ (t ^ 2 / 2) / (v + b * t / 3)`.
* `Matrix.matrix_bernstein_rect_norm`: uniform scalar variance specialization (`V₁ = v • 1`,
  `V₂ = v • 1`) with ambient dimension prefactor `8 * ((Fintype.card m : ℝ) + Fintype.card n)`.
* `Matrix.matrix_bernstein_rect_norm_log`: logarithmic high-probability rectangular Matrix
  Bernstein bound `μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤ N ^ (-γ)` for any `N ≥ 2` and `γ ≥ 0`.
* `Matrix.intrinsic_matrix_bernstein_norm_log`: logarithmic high-probability intrinsic Matrix
  Bernstein bound for Hermitian random matrices with prefactor `8 * (RCLike.re V.trace / v) ≤ N^2`.
* `Matrix.matrix_bernstein_rect_witness_fin_two`: concrete complex `2 × 1` Rademacher witness
  demonstrating joint satisfiability of all hypotheses with strictly positive tail probability.
-/

public section

noncomputable section

open Finset MeasureTheory PaperLib.Matrix ProbabilityTheory Set WithLp
open scoped ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-- `Matrix m n 𝕜` with the `ℓ²` operator norm as a real normed space, extending the standard
entrywise `ℝ`-module structure to avoid scalar-action diamonds. -/
local instance instL2OpNormedSpaceRealRect {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] : NormedSpace ℝ (Matrix m n 𝕜) where
  __ := (inferInstance : Module ℝ (Matrix m n 𝕜))
  norm_smul_le r A := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r A]
    exact (norm_smul_le _ _).trans_eq (by rw [RCLike.norm_ofReal, Real.norm_eq_abs])

/-! ### 1. Block-Diagonal Positivity, Operator-Norm, and Continuity Helpers -/

section Helpers

variable {𝕜 m n p : Type*} [RCLike 𝕜]

private lemma posSemidef_fromBlocks_zero [Finite m] [Finite n]
    {P : Matrix m m 𝕜} {Q : Matrix n n 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) Q).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  have hH : (fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) Q).IsHermitian :=
    IsHermitian.fromBlocks hP.isHermitian (by simp) hQ.isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext (i | j) <;> rfl
  have hmul : fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) Q *ᵥ z =
      Sum.elim (P *ᵥ (z ∘ Sum.inl)) (Q *ᵥ (z ∘ Sum.inr)) := by
    conv_lhs => rw [hz]
    simp [fromBlocks_mulVec]
  rw [hmul, dotProduct, Fintype.sum_sum_type]
  exact add_nonneg (hP.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
    (hQ.dotProduct_mulVec_nonneg (z ∘ Sum.inr))

private lemma fromBlocks_zero_le_fromBlocks_zero [Finite m] [Finite n]
    {P₁ P₂ : Matrix m m 𝕜} {Q₁ Q₂ : Matrix n n 𝕜} (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂) :
    fromBlocks P₁ (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) Q₁ ≤
      fromBlocks P₂ (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) Q₂ := by
  rw [Matrix.le_iff, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [neg_zero, add_zero, ← sub_eq_add_neg]
  exact posSemidef_fromBlocks_zero (Matrix.le_iff.mp hP) (Matrix.le_iff.mp hQ)

private lemma l2_opNorm_fromBlocks_zero_le [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m m 𝕜) (Q : Matrix n n 𝕜) :
    ‖fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) Q‖ ≤ max ‖P‖ ‖Q‖ := by
  let M : ℝ := max ‖P‖ ‖Q‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg P)
  have hPM : ‖P‖ ≤ M := le_max_left _ _
  have hQM : ‖Q‖ ≤ M := le_max_right _ _
  let T := (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
    (fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) Q)
  have hnorm_sum (w : EuclideanSpace 𝕜 (m ⊕ n)) :
      ‖w‖ ^ 2 = ‖toLp 2 (w.ofLp ∘ Sum.inl)‖ ^ 2 + ‖toLp 2 (w.ofLp ∘ Sum.inr)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun w ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  let u : EuclideanSpace 𝕜 m := toLp 2 (w.ofLp ∘ Sum.inl)
  let v' : EuclideanSpace 𝕜 n := toLp 2 (w.ofLp ∘ Sum.inr)
  have hw_apply : (T w).ofLp = Sum.elim (P *ᵥ u.ofLp) (Q *ᵥ v'.ofLp) := by
    have hz : w.ofLp = Sum.elim u.ofLp v'.ofLp := by ext (i | j) <;> rfl
    simp only [T, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', toLpLin_apply]
    conv_lhs => rw [hz]
    simp [fromBlocks_mulVec]
  have hTw : ‖T w‖ ^ 2 = ‖toLp 2 (P *ᵥ u.ofLp)‖ ^ 2 + ‖toLp 2 (Q *ᵥ v'.ofLp)‖ ^ 2 := by
    rw [hnorm_sum (T w), hw_apply]
    simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hu : ‖toLp 2 (P *ᵥ u.ofLp)‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
    calc ‖toLp 2 (P *ᵥ u.ofLp)‖ ^ 2 ≤ (‖P‖ * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (P.l2_opNorm_mulVec u) 2
      _ = ‖P‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
      _ ≤ M ^ 2 * ‖u‖ ^ 2 := by
          gcongr
  have hv' : ‖toLp 2 (Q *ᵥ v'.ofLp)‖ ^ 2 ≤ M ^ 2 * ‖v'‖ ^ 2 := by
    calc ‖toLp 2 (Q *ᵥ v'.ofLp)‖ ^ 2 ≤ (‖Q‖ * ‖v'‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (Q.l2_opNorm_mulVec v') 2
      _ = ‖Q‖ ^ 2 * ‖v'‖ ^ 2 := mul_pow _ _ _
      _ ≤ M ^ 2 * ‖v'‖ ^ 2 := by
          gcongr
  calc ‖T w‖ ^ 2 = ‖toLp 2 (P *ᵥ u.ofLp)‖ ^ 2 + ‖toLp 2 (Q *ᵥ v'.ofLp)‖ ^ 2 := hTw
    _ ≤ M ^ 2 * ‖u‖ ^ 2 + M ^ 2 * ‖v'‖ ^ 2 := add_le_add hu hv'
    _ = M ^ 2 * (‖u‖ ^ 2 + ‖v'‖ ^ 2) := by ring
    _ = (M * ‖w‖) ^ 2 := by rw [← hnorm_sum w, mul_pow]

variable (𝕜 m n) in
private def hermitizeCLM [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Matrix m n 𝕜 →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  LinearMap.mkContinuous
    { toFun := hermitize
      map_add' := hermitize_add
      map_smul' := fun c A ↦ hermitize_real_smul c A }
    1 fun A ↦ by simp [l2_opNorm_hermitize]

variable (𝕜 m n) in
private def fromBlocksInlCLM [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Matrix m m 𝕜 →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun P ↦ fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) 0
      map_add' := fun P₁ P₂ ↦ by simp [fromBlocks_add]
      map_smul' := fun c P ↦ by simp [fromBlocks_smul] }
    1 fun P ↦ by
      simpa [norm_zero, max_eq_left (norm_nonneg P)] using
        l2_opNorm_fromBlocks_zero_le (𝕜 := 𝕜) (n := n) P 0

variable (𝕜 m n) in
private def fromBlocksInrCLM [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Matrix n n 𝕜 →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun Q ↦ fromBlocks (0 : Matrix m m 𝕜) 0 0 Q
      map_add' := fun Q₁ Q₂ ↦ by simp [fromBlocks_add]
      map_smul' := fun c Q ↦ by simp [fromBlocks_smul] }
    1 fun Q ↦ by
      simpa [norm_zero, max_eq_right (norm_nonneg Q)] using
        l2_opNorm_fromBlocks_zero_le (𝕜 := 𝕜) (m := m) 0 Q

private lemma continuous_conjTranspose_l2 :
    Continuous (fun A : Matrix m n 𝕜 ↦ Aᴴ) :=
  Continuous.matrix_conjTranspose continuous_id

private lemma continuous_mul_l2 [Fintype n] :
    Continuous (fun q : Matrix m n 𝕜 × Matrix n p 𝕜 ↦ q.1 * q.2) :=
  Continuous.matrix_mul continuous_fst continuous_snd

private lemma log_threshold_bounds {N γ v b t : ℝ} (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (hb : 0 ≤ b) (hv : 0 < v)
    (ht : max (Real.sqrt (4 * (γ + 2) * v * Real.log N))
      ((4 / 3 : ℝ) * (γ + 2) * b * Real.log N) ≤ t) :
    0 < t ∧ (γ + 2) * Real.log N ≤ (t ^ 2 / 2) / (v + b * t / 3) ∧
      2 / 5 ≤ (t ^ 2 / 2) / (v + b * t / 3) := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  have hlog_pos : 0 < Real.log N := by linarith
  have hu0 : (2 / 5 : ℝ) ≤ (γ + 2) * Real.log N := by nlinarith
  have ht1 : Real.sqrt (4 * (γ + 2) * v * Real.log N) ≤ t := (le_max_left _ _).trans ht
  have ht2 : (4 / 3 : ℝ) * (γ + 2) * b * Real.log N ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t :=
    (Real.sqrt_pos.mpr (by positivity)).trans_le ht1
  have hsq1 : 4 * (γ + 2) * v * Real.log N ≤ t ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht1 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hsq2 : (4 / 3 : ℝ) * (γ + 2) * b * Real.log N * t ≤ t ^ 2 := by
    have := mul_le_mul_of_nonneg_right ht2 ht_pos.le
    simpa [sq] using this
  have hden : 0 < v + b * t / 3 := by positivity
  have hratio : (γ + 2) * Real.log N ≤ (t ^ 2 / 2) / (v + b * t / 3) := by
    rw [le_div_iff₀ hden]
    linarith
  exact ⟨ht_pos, hratio, hu0.trans hratio⟩

private lemma mul_exp_neg_le_rpow_neg {P N γ u : ℝ} (hN : 2 ≤ N)
    (hP : P ≤ N ^ 2) (hu : (γ + 2) * Real.log N ≤ u) :
    P * Real.exp (-u) ≤ N ^ (-γ) := by
  have hN_pos : 0 < N := by linarith
  calc P * Real.exp (-u)
      ≤ N ^ 2 * Real.exp (-((γ + 2) * Real.log N)) :=
        mul_le_mul hP (Real.exp_le_exp.mpr (neg_le_neg hu)) (Real.exp_nonneg _) (by positivity)
    _ = N ^ (2 : ℝ) * N ^ (-(γ + 2)) := by
        rw [Real.rpow_two, Real.rpow_def_of_pos hN_pos]
        congr 2; ring
    _ = N ^ ((2 : ℝ) + -(γ + 2)) := (Real.rpow_add hN_pos _ _).symm
    _ = N ^ (-γ) := by congr 1; ring

end Helpers

/-! ### 2. Rectangular Effective-Variance and Uniform-Variance Matrix Bernstein -/

/-- **Rectangular effective-variance Matrix Bernstein inequality**: for independent centered
bounded rectangular random matrices `Z i : Ω → Matrix m n 𝕜` over an `RCLike` field `𝕜`, with
separate positive-semidefinite row and column second-moment bounds
`∑ i ∈ s_idx, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁` and `∑ i ∈ s_idx, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂`
satisfying `‖V₁‖ ≤ v` and `‖V₂‖ ≤ v` (`0 < v`), whenever `0 < t` and
`2 / 5 ≤ (t ^ 2 / 2) / (v + b * t / 3)`,
`μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤ 8 * ((RCLike.re V₁.trace + RCLike.re V₂.trace) / v) *`
`Real.exp (-(t ^ 2 / 2) / (v + b * t / 3))`. -/
theorem matrix_bernstein_rect_norm_effective {𝕜 m n ι Ω : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix m n 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V₁ : Matrix m m 𝕜} (hV₁ : V₁.PosSemidef)
    {V₂ : Matrix n n 𝕜} (hV₂ : V₂.PosSemidef)
    (hV₁_le : ∑ i ∈ s_idx, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁)
    (hV₂_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂)
    {v t : ℝ} (hv : 0 < v) (hV₁n : ‖V₁‖ ≤ v) (hV₂n : ‖V₂‖ ≤ v)
    (ht : 0 < t) (hu : 2 / 5 ≤ (t ^ 2 / 2) / (v + b * t / 3)) :
    μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      8 * ((RCLike.re V₁.trace + RCLike.re V₂.trace) / v) *
        Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)) := by
  let H := hermitizeCLM 𝕜 m n
  let B₁ := fromBlocksInlCLM 𝕜 m n
  let B₂ := fromBlocksInrCLM 𝕜 m n
  let Z' : ι → Ω → Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fun i ω ↦ H (Z i ω)
  let V : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks V₁ 0 0 V₂
  have hH_apply (A : Matrix m n 𝕜) : H A = hermitize A := rfl
  have hV_psd : V.PosSemidef := posSemidef_fromBlocks_zero hV₁ hV₂
  have hVn : ‖V‖ ≤ v := (l2_opNorm_fromBlocks_zero_le V₁ V₂).trans (max_le hV₁n hV₂n)
  have hV_tr : RCLike.re V.trace = RCLike.re V₁.trace + RCLike.re V₂.trace := by
    simp [V, trace, Fintype.sum_sum_type]
  have hV_le : ∑ i ∈ s_idx, ∫ ω, (Z' i ω) ^ 2 ∂μ ≤ V := by
    have hsq_eq (i : ι) (hi : i ∈ s_idx) :
        ∫ ω, (Z' i ω) ^ 2 ∂μ =
          B₁ (∫ ω, Z i ω * (Z i ω)ᴴ ∂μ) + B₂ (∫ ω, (Z i ω)ᴴ * Z i ω ∂μ) := by
      have hmeas₁ : AEMeasurable (fun ω ↦ Z i ω * (Z i ω)ᴴ) μ :=
        (continuous_mul_l2 (𝕜 := 𝕜)).measurable.comp_aemeasurable
          ((hZ_meas i).prodMk ((continuous_conjTranspose_l2 (𝕜 := 𝕜)).measurable.comp_aemeasurable
            (hZ_meas i)))
      have hmeas₂ : AEMeasurable (fun ω ↦ (Z i ω)ᴴ * Z i ω) μ :=
        (continuous_mul_l2 (𝕜 := 𝕜)).measurable.comp_aemeasurable
          (((continuous_conjTranspose_l2 (𝕜 := 𝕜)).measurable.comp_aemeasurable
            (hZ_meas i)).prodMk (hZ_meas i))
      have hint₁ : Integrable (fun ω ↦ Z i ω * (Z i ω)ᴴ) μ :=
        Integrable.of_bound hmeas₁.aestronglyMeasurable (b ^ 2) (by
          filter_upwards [hZ_bdd i hi] with ω hω
          calc ‖Z i ω * (Z i ω)ᴴ‖ ≤ ‖Z i ω‖ * ‖(Z i ω)ᴴ‖ := l2_opNorm_mul _ _
            _ = ‖Z i ω‖ ^ 2 := by rw [l2_opNorm_conjTranspose, sq]
            _ ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2)
      have hint₂ : Integrable (fun ω ↦ (Z i ω)ᴴ * Z i ω) μ :=
        Integrable.of_bound hmeas₂.aestronglyMeasurable (b ^ 2) (by
          filter_upwards [hZ_bdd i hi] with ω hω
          calc ‖(Z i ω)ᴴ * Z i ω‖ ≤ ‖(Z i ω)ᴴ‖ * ‖Z i ω‖ := l2_opNorm_mul _ _
            _ = ‖Z i ω‖ ^ 2 := by rw [l2_opNorm_conjTranspose, sq]
            _ ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2)
      have hpt : (fun ω ↦ (Z' i ω) ^ 2) =
          fun ω ↦ B₁ (Z i ω * (Z i ω)ᴴ) + B₂ ((Z i ω)ᴴ * Z i ω) := by
        ext ω (r | r) (c | c) <;>
          simp [Z', hH_apply, hermitize_sq, B₁, B₂, fromBlocksInlCLM, fromBlocksInrCLM]
      rw [hpt, integral_add (B₁.integrable_comp hint₁) (B₂.integrable_comp hint₂),
        B₁.integral_comp_comm hint₁, B₂.integral_comp_comm hint₂]
    have hsum_eq : ∑ i ∈ s_idx, ∫ ω, (Z' i ω) ^ 2 ∂μ =
        fromBlocks (∑ i ∈ s_idx, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ) 0 0
          (∑ i ∈ s_idx, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ) := by
      rw [sum_congr rfl hsq_eq, sum_add_distrib, ← map_sum B₁, ← map_sum B₂]
      ext (r | r) (c | c) <;>
        simp [B₁, B₂, fromBlocksInlCLM, fromBlocksInrCLM, Matrix.sum_apply]
    rw [hsum_eq]
    exact fromBlocks_zero_le_fromBlocks_zero hV₁_le hV₂_le
  have hres := intrinsic_matrix_bernstein_norm_effective (Z := Z')
    (hZ_ind.comp (fun _ ↦ H) (fun _ ↦ H.continuous.measurable))
    (fun i ↦ H.continuous.measurable.comp_aemeasurable (hZ_meas i)) hb
    (fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ isHermitian_hermitize (Z i ω))
    (fun i hi ↦ by
      rw [H.integral_comp_comm (Integrable.of_bound (hZ_meas i).aestronglyMeasurable b
        (hZ_bdd i hi)), hZ_mean i hi, map_zero])
    (fun i hi ↦ by
      filter_upwards [hZ_bdd i hi] with ω hω
      simpa only [Z', hH_apply, l2_opNorm_hermitize] using hω)
    hV_psd hV_le hv hVn ht hu
  rw [show {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} = {ω | t ≤ ‖∑ i ∈ s_idx, Z' i ω‖} by
    ext ω
    dsimp only [mem_ofPred_eq, Z']
    rw [← map_sum H, hH_apply, l2_opNorm_hermitize]]
  simpa only [hV_tr] using hres

/-- **Uniform-variance rectangular Matrix Bernstein inequality**: specialization of
`Matrix.matrix_bernstein_rect_norm_effective` to scalar variance bounds `V₁ = v • 1` and
`V₂ = v • 1`, giving prefactor `8 * ((Fintype.card m : ℝ) + Fintype.card n)`. -/
private theorem matrix_bernstein_rect_norm {𝕜 m n ι Ω : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix m n 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {v t : ℝ} (hv : 0 < v)
    (hV₁_le : ∑ i ∈ s_idx, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ v • (1 : Matrix m m 𝕜))
    (hV₂_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ v • (1 : Matrix n n 𝕜))
    (ht : 0 < t) (hu : 2 / 5 ≤ (t ^ 2 / 2) / (v + b * t / 3)) :
    μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      8 * ((Fintype.card m : ℝ) + (Fintype.card n : ℝ)) *
        Real.exp (-(t ^ 2 / 2) / (v + b * t / 3)) := by
  have hV₁ : (v • (1 : Matrix m m 𝕜)).PosSemidef := PosSemidef.one.smul hv.le
  have hV₂ : (v • (1 : Matrix n n 𝕜)).PosSemidef := PosSemidef.one.smul hv.le
  have hV₁n : ‖v • (1 : Matrix m m 𝕜)‖ ≤ v := by
    rw [norm_smul, Real.norm_of_nonneg hv.le]
    exact mul_le_of_le_one_right hv.le l2_opNorm_one_le
  have hV₂n : ‖v • (1 : Matrix n n 𝕜)‖ ≤ v := by
    rw [norm_smul, Real.norm_of_nonneg hv.le]
    exact mul_le_of_le_one_right hv.le l2_opNorm_one_le
  have hres := matrix_bernstein_rect_norm_effective hZ_ind hZ_meas hb hZ_mean hZ_bdd
    hV₁ hV₂ hV₁_le hV₂_le hv hV₁n hV₂n ht hu
  refine hres.trans_eq ?_
  have htr₁ : RCLike.re (v • (1 : Matrix m m 𝕜)).trace = v * (Fintype.card m : ℝ) := by
    simp [trace_smul, trace_one, RCLike.smul_re]
  have htr₂ : RCLike.re (v • (1 : Matrix n n 𝕜)).trace = v * (Fintype.card n : ℝ) := by
    simp [trace_smul, trace_one, RCLike.smul_re]
  rw [htr₁, htr₂]
  have hv0 : v ≠ 0 := hv.ne'
  field_simp [hv0]

/-! ### 3. Logarithmic High-Probability Tail Bounds -/

/-- **Logarithmic high-probability rectangular Matrix Bernstein inequality**: for any base
`N ≥ 2` and exponent `γ ≥ 0` with `8 * ((Fintype.card m : ℝ) + Fintype.card n) ≤ N ^ 2`, whenever
`t ≥ max (Real.sqrt (4 * (γ + 2) * v * Real.log N)) ((4 / 3) * (γ + 2) * b * Real.log N)`,
the tail probability satisfies `μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤ N ^ (-γ)`. -/
theorem matrix_bernstein_rect_norm_log {𝕜 m n ι Ω : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix m n 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b v N γ t : ℝ} (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hv : 0 < v)
    (hdim : 8 * ((Fintype.card m : ℝ) + (Fintype.card n : ℝ)) ≤ N ^ 2)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    (hV₁_le : ∑ i ∈ s_idx, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ v • (1 : Matrix m m 𝕜))
    (hV₂_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ v • (1 : Matrix n n 𝕜))
    (ht : max (Real.sqrt (4 * (γ + 2) * v * Real.log N))
      ((4 / 3 : ℝ) * (γ + 2) * b * Real.log N) ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤ N ^ (-γ) := by
  obtain ⟨ht_pos, hratio, hu⟩ := log_threshold_bounds hN hγ hb hv ht
  have hres := matrix_bernstein_rect_norm hZ_ind hZ_meas hb hZ_mean hZ_bdd hv hV₁_le hV₂_le
    ht_pos hu
  refine hres.trans ?_
  rw [neg_div]
  exact mul_exp_neg_le_rpow_neg hN hdim hratio

/-- **Logarithmic high-probability intrinsic Matrix Bernstein inequality (Hermitian case)**: for
independent centered bounded Hermitian random matrices `Z i : Ω → Matrix d d 𝕜` with
`∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V`, `V.PosSemidef`, `‖V‖ ≤ v` (`0 < v`), and
`8 * (RCLike.re V.trace / v) ≤ N ^ 2` (`2 ≤ N`, `0 ≤ γ`), whenever
`t ≥ max (Real.sqrt (4 * (γ + 2) * v * Real.log N)) ((4 / 3) * (γ + 2) * b * Real.log N)`,
the tail probability satisfies `μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤ N ^ (-γ)`. -/
theorem intrinsic_matrix_bernstein_norm_log {𝕜 d ι Ω : Type*} [RCLike 𝕜]
    [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b v N γ t : ℝ} (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hv : 0 < v)
    (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V : Matrix d d 𝕜} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) (hVn : ‖V‖ ≤ v)
    (hdim : 8 * (RCLike.re V.trace / v) ≤ N ^ 2)
    (ht : max (Real.sqrt (4 * (γ + 2) * v * Real.log N))
      ((4 / 3 : ℝ) * (γ + 2) * b * Real.log N) ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤ N ^ (-γ) := by
  obtain ⟨ht_pos, hratio, hu⟩ := log_threshold_bounds hN hγ hb hv ht
  have hres := intrinsic_matrix_bernstein_norm_effective hZ_ind hZ_meas hb hZ_herm hZ_mean hZ_bdd
    hV hV_le hv hVn ht_pos hu
  refine hres.trans ?_
  rw [neg_div]
  exact mul_exp_neg_le_rpow_neg hN hdim hratio

/-! ### 4. Concrete `Fin 2` Complex Rectangular Rademacher Witness -/

/-- Concrete complex rectangular (`2 × 1`) Rademacher non-vacuity witness for
`Matrix.matrix_bernstein_rect_norm_effective`: two independent Rademacher signs scaling the unit
complex column vector `A = !![3 / 5; (4 / 5) * I]` (`‖A‖ = 1`), satisfying all hypotheses jointly
at `b = 1`, `v = 2`, `t = 2` with strictly positive tail probability `1 / 2`. -/
theorem matrix_bernstein_rect_witness_fin_two :
    ∃ (μ : Measure (Fin 2 → Fin 2)),
      let A : Matrix (Fin 2) (Fin 1) ℂ :=
        Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ) * Complex.I
      let Z : Fin 2 → (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 1) ℂ :=
        fun i ω ↦ (if ω i = 0 then (1 : ℝ) else -1) • A
      let V₁ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ) • (A * Aᴴ)
      let V₂ : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧
        V₁.PosSemidef ∧ V₂.PosSemidef ∧
        (∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁) ∧
        (∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂) ∧
        ‖V₁‖ ≤ (2 : ℝ) ∧ ‖V₂‖ ≤ (2 : ℝ) ∧
        0 < μ.real {ω | (2 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 2)), Z i ω‖} ∧
        μ.real {ω | (2 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 2)), Z i ω‖} ≤
          8 * ((RCLike.re V₁.trace + RCLike.re V₂.trace) / (2 : ℝ)) *
            Real.exp (-((2 : ℝ) ^ 2 / 2) / (2 + 1 * 2 / 3)) := by
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel]⟩
  let μ : Measure (Fin 2 → Fin 2) := Measure.pi fun _ : Fin 2 ↦ ν
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let A : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ) * Complex.I
  let f : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun x ↦ (if x = 0 then (1 : ℝ) else -1) • A
  let Z : Fin 2 → (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 1) ℂ := fun i ω ↦ f (ω i)
  let V₁ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ) • (A * Aᴴ)
  let V₂ : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hA_gram : Aᴴ * A = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [A, Matrix.mul_apply, conjTranspose_apply, of_apply, Fin.sum_univ_two,
      one_apply_eq, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
    norm_num [Complex.star_def, Complex.conj_I]
    rw [show (4 / 5 : ℂ) * Complex.I * ((4 / 5 : ℂ) * Complex.I) = -(16 / 25 : ℂ) by
      linear_combination (16 / 25 : ℂ) * Complex.I_sq]
    norm_num
  have h1_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := norm_one
  have hA_norm : ‖A‖ = 1 := by
    have hsq : ‖A‖ * ‖A‖ = 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hA_gram, h1_norm]
    nlinarith [norm_nonneg A]
  have hf_meas : Measurable f := measurable_of_finite f
  have hZ_ind : iIndepFun Z μ :=
    iIndepFun_pi (X := fun (_ : Fin 2) ↦ f) (fun _ ↦ hf_meas.aemeasurable)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ :=
    fun i ↦ (hf_meas.comp (measurable_pi_apply i)).aemeasurable
  have hZ_mean : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, Z i ω ∂μ = 0 := by
    intro i _
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ ν) i
    change ∫ ω, f (Function.eval i ω) ∂μ = 0
    rw [← integral_map (measurable_pi_apply i).aemeasurable hf_meas.aestronglyMeasurable,
      hmp.map_eq]
    simp [ν, integral_smul_measure, integral_count, Fin.sum_univ_two, f]
  have hZ_bdd : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ) := by
    intro i _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [Z, f]
    rw [norm_smul, hA_norm, mul_one]
    split_ifs <;> norm_num
  have hV₁ : V₁.PosSemidef := (posSemidef_self_mul_conjTranspose A).smul (by norm_num)
  have hV₂ : V₂.PosSemidef := PosSemidef.one.smul (by norm_num)
  have hV₁_le : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ ≤ V₁ := by
    have hpt (i : Fin 2) (ω : Fin 2 → Fin 2) : Z i ω * (Z i ω)ᴴ = A * Aᴴ := by
      dsimp only [Z, f]
      split_ifs <;> simp
    simp only [hpt, integral_const, probReal_univ, one_smul, sum_const, card_univ,
      Fintype.card_fin, V₁]
    rw [two_smul ℕ, two_smul ℝ]
  have hV₂_le : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ ≤ V₂ := by
    have hpt (i : Fin 2) (ω : Fin 2 → Fin 2) :
        (Z i ω)ᴴ * Z i ω = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      dsimp only [Z, f]
      split_ifs <;> simp [hA_gram]
    simp only [hpt, integral_const, probReal_univ, one_smul, sum_const, card_univ,
      Fintype.card_fin, V₂]
    rw [two_smul ℕ, two_smul ℝ]
  have hV₁n : ‖V₁‖ ≤ (2 : ℝ) := by
    dsimp only [V₁]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * ‖A * Aᴴ‖ ≤ 2 * (‖A‖ * ‖Aᴴ‖) := by
          gcongr; exact l2_opNorm_mul A Aᴴ
      _ = 2 := by rw [l2_opNorm_conjTranspose, hA_norm]; ring
  have hV₂n : ‖V₂‖ ≤ (2 : ℝ) := by
    dsimp only [V₂]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), h1_norm, mul_one]
  have hpos : 0 < μ.real {ω | (2 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 2)), Z i ω‖} := by
    have h0 : (fun _ : Fin 2 ↦ (0 : Fin 2)) ∈
        {ω | (2 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 2)), Z i ω‖} := by
      simp only [mem_ofPred_eq, Fin.sum_univ_two, Z, f, ↓reduceIte, one_smul]
      rw [← two_smul ℝ A, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hA_norm,
        mul_one]
    have hsingle : μ.real {(fun _ : Fin 2 ↦ (0 : Fin 2))} ≤
        μ.real {ω | (2 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 2)), Z i ω‖} :=
      measureReal_mono (singleton_subset_iff.mpr h0)
    have hmass : 0 < μ.real {(fun _ : Fin 2 ↦ (0 : Fin 2))} := by
      have hset : ({(fun _ : Fin 2 ↦ (0 : Fin 2))} : Set (Fin 2 → Fin 2)) =
          Set.univ.pi fun _ : Fin 2 ↦ ({(0 : Fin 2)} : Set (Fin 2)) := by
        ext ω
        simp [funext_iff]
      rw [Measure.real, hset, Measure.pi_pi]
      simp [ν]
    exact hmass.trans_le hsingle
  have hbound := matrix_bernstein_rect_norm_effective (t := 2) hZ_ind hZ_meas zero_le_one hZ_mean
    hZ_bdd hV₁ hV₂ hV₁_le hV₂_le (by norm_num) hV₁n hV₂n (by norm_num) (by norm_num)
  exact ⟨μ, hμ_prob, hZ_ind, hZ_meas, hZ_mean, hZ_bdd, hV₁, hV₂, hV₁_le, hV₂_le, hV₁n, hV₂n,
    hpos, hbound⟩

end Matrix

end
