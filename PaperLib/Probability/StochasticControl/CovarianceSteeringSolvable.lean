/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticControl.CovarianceSteering
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Finance.SimpleStrategy.Basic

/-!
# Solvable Finite-Horizon Covariance Steering Cases

This module develops explicit closed-form solvable regimes for finite-horizon optimal covariance
steering of linear Itô SDEs under standard Lean axioms, together with cross-orthogonality of
time-shifted multi-Brownian coordinates:

1. **Scalar (`Fin 1`) closed-form Riccati flow and covariance homeomorphism**:
   explicit Riccati curve `PaperLib.Matrix.isCovarianceRiccati_scalar_const`, closed-loop
   fundamental matrix `PaperLib.Matrix.fundamentalMatrix_scalar_closedLoop`, terminal covariance
   map `PaperLib.ProbabilityTheory.scalarCovarianceMap`, explicit homeomorphism
   `PaperLib.ProbabilityTheory.scalarCovarianceHomeomorph` from `Set.Iio (1 / T)` onto
   `Set.Ioi (0 : ℝ)`, and complete stochastic optimal covariance steering
   `PaperLib.ProbabilityTheory.scalar_covarianceSteering_solvable`.
2. **Arbitrary-dimension deterministic (`σ = 0`, `A = 0, B = 1, R = 1`) square-root steering**:
   explicit matrix square-root construction
   `PaperLib.ProbabilityTheory.covarianceSteering_det_const_solvable`
   for arbitrary symmetric positive definite initial and terminal covariances.
3. **Cross-orthogonality of time-shifted multi-Brownian coordinates**:
   `PaperLib.ProbabilityTheory.isCrossOrthogonalBrownian_shifted_multiWiener` on
   `MultiWienerSpace κ` for any deterministic shift `t₀ : ℝ≥0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

/-! ### Private Calculus, Measurability, Matrix, and Shifted-Brownian Helpers -/

section PrivateCSSHelpers
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

private lemma fin_one_of_eq_smul_one (r : ℝ) :
    !![r] = r • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  simp

private noncomputable def colCLM {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun A i ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun A ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i ↦
        Matrix.norm_apply_le_l2_opNorm A i j

private lemma colCLM_apply {n : Type*} [Fintype n] [DecidableEq n] (j : n)
    (A : Matrix n n ℝ) (i : n) : colCLM j A i = A i j := rfl

private lemma eq_fundamentalMatrix_on_Icc_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    {T : ℝ} (_hT : 0 ≤ T) {M Φ : ℝ → Matrix n n ℝ} {s : ℝ} (hs : s ∈ Set.Icc 0 T)
    (hM : ContinuousOn M (Set.Icc 0 T)) (hΦ_cont : ContinuousOn Φ (Set.Icc 0 T))
    (hΦ_self : Φ s = 1)
    (hΦ_deriv : ∀ u ∈ Set.Icc 0 T, HasDerivAt Φ (M u * Φ u) u) :
    ∀ t ∈ Set.Icc 0 T, Matrix.fundamentalMatrix M t s = Φ t := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  have hM_ae : AEStronglyMeasurable M (volume.restrict (Set.Icc 0 T)) :=
    hM.aestronglyMeasurable measurableSet_Icc
  have hK_ae : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T), ‖M u‖ ≤ K :=
    (ae_restrict_mem measurableSet_Icc).mono hK
  intro t ht
  ext i j
  let x : ℝ → (n → ℝ) := fun u ↦ colCLM j (Φ u)
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    (colCLM j).continuous.comp_continuousOn hΦ_cont
  have hx_s : x s = Pi.single j 1 := by
    ext r; simp [x, colCLM_apply, hΦ_self, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hx_deriv : ∀ u ∈ Set.Icc 0 T, HasDerivAt x (M u *ᵥ x u) u := fun u hu ↦ by
    have hcol : colCLM j (M u * Φ u) = M u *ᵥ x u := by
      ext r; simp only [colCLM_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, x]
    rw [← hcol]
    exact (colCLM j).hasFDerivAt.comp_hasDerivAt u (hΦ_deriv u hu)
  have hMx_cont : ContinuousOn (fun u ↦ M u *ᵥ x u) (Set.Icc 0 T) := by
    have heq : (fun u ↦ M u *ᵥ x u) = fun u ↦ colCLM j (M u * Φ u) := by
      ext u r; simp only [colCLM_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, x]
    rw [heq]
    exact (colCLM j).continuous.comp_continuousOn (hM.mul hΦ_cont)
  have hx_eq : ∀ u ∈ Set.Icc 0 T, x u = x s + ∫ v in s..u, (M v *ᵥ x v + 0) := by
    intro u hu
    have hsub : Set.uIcc s u ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc hs hu
    have hint : IntervalIntegrable (fun v ↦ M v *ᵥ x v) volume s u :=
      (hMx_cont.mono hsub).intervalIntegrable
    simp_rw [add_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv ↦ hx_deriv v (hsub hv)) hint,
      add_sub_cancel]
  have hvoc := Matrix.eq_variationOfConstants_of_eq_integral hM_ae hK_ae
    (IntervalIntegrable.zero : IntervalIntegrable (0 : ℝ → n → ℝ) volume 0 T)
    hx_cont hs hx_eq t ht
  have hvoc_i := congrFun hvoc i
  simp only [Pi.add_apply, hx_s, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Pi.zero_apply, Matrix.mulVec_zero, intervalIntegral.integral_zero,
    add_zero] at hvoc_i
  exact hvoc_i.symm

private lemma sm_indicator_Icc_of_continuousOn {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [Zero E]
    {T : ℝ} (hT : 0 ≤ T) {F : ℝ → E} (hF : ContinuousOn F (Set.Icc 0 T)) :
    StronglyMeasurable ((Set.Icc 0 T).indicator F) := by
  rw [show (Set.Icc 0 T).indicator F = (Set.Icc 0 T).indicator (fun u ↦ F (max 0 (min T u)))
    from by
    ext u
    by_cases hu : u ∈ Set.Icc 0 T
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, min_eq_right hu.2, max_eq_right hu.1]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]]
  exact (hF.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun u ↦ ⟨le_max_left 0 _, max_le hT (min_le_left T u)⟩).stronglyMeasurable.indicator
    measurableSet_Icc

private lemma isCovarianceRiccati_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    {T : ℝ} (hT : 0 ≤ T) {P_ric : ℝ → Matrix n n ℝ}
    (hP_symm : ∀ t ∈ Set.Icc 0 T, (P_ric t).IsSymm)
    (hP_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt P_ric (P_ric t * P_ric t) t) :
    Matrix.IsCovarianceRiccati (0 : ℝ → Matrix n n ℝ) (1 : ℝ → Matrix n n ℝ) 1 T P_ric := by
  have hP_cont : ContinuousOn P_ric (Set.Icc 0 T) :=
    fun t ht ↦ (hP_deriv t ht).continuousAt.continuousWithinAt
  refine Matrix.isCovarianceRiccati_iff.mpr ⟨hP_cont, hP_symm, fun t ht ↦ ?_⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ ht
  have hint : IntervalIntegrable (fun s ↦ P_ric s * P_ric s) volume 0 t :=
    ((hP_cont.mul hP_cont).mono hsub).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hP_deriv s (hsub hs)) hint
  have hsimp : (fun s : ℝ ↦
      -(((0 : ℝ → Matrix n n ℝ) s)ᵀ * P_ric s + P_ric s * (0 : ℝ → Matrix n n ℝ) s -
        P_ric s * (1 : ℝ → Matrix n n ℝ) s * ((1 : ℝ → Matrix n n ℝ) s)⁻¹ *
          ((1 : ℝ → Matrix n n ℝ) s)ᵀ * P_ric s)) =
      fun s ↦ P_ric s * P_ric s := by
    ext s i j
    simp
  rw [hsimp, hftc, add_sub_cancel]

private lemma one_sub_mul_pos_of_lt_inv {T p₀ t : ℝ} (hT : 0 < T) (hp₀ : p₀ < 1 / T)
    (ht : t ∈ Set.Icc 0 T) : 0 < 1 - p₀ * t := by
  rcases le_or_gt p₀ 0 with hp | hp
  · have : p₀ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp ht.1
    linarith
  · have h1 : p₀ * t ≤ p₀ * T := mul_le_mul_of_nonneg_left ht.2 hp.le
    have h2 : p₀ * T < (1 / T) * T := mul_lt_mul_of_pos_right hp₀ hT
    rw [one_div_mul_cancel hT.ne'] at h2
    linarith

private lemma posDef_of_sq_posDef {n : Type*} [Fintype n] {S K : Matrix n n ℝ}
    (hS : S.PosDef) (hpsd : K.PosSemidef) (hsq : K * K = S) : K.PosDef := by
  classical
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.isHermitian, fun {x} hx ↦ ?_⟩
  let R := CFC.sqrt K
  have hR_tr : R * Rᵀ = K := hpsd.sqrt_mul_transpose_sqrt
  have hR_symm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg K)).isHermitian.eq
  have hR_sq : R * R = K := by simpa only [hR_symm] using hR_tr
  have hquad : x ⬝ᵥ (K *ᵥ x) = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
    rw [← hR_tr, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hR_symm]
  rw [star_trivial, hquad]
  have hpos_iff : 0 < (R *ᵥ x) ⬝ᵥ (R *ᵥ x) ↔ R *ᵥ x ≠ 0 := by
    simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff (v := R *ᵥ x)
  refine hpos_iff.mpr fun hRx ↦ ?_
  have hKx : K *ᵥ x = 0 := by rw [← hR_sq, ← Matrix.mulVec_mulVec, hRx, Matrix.mulVec_zero]
  have hSx : S *ᵥ x = 0 := by rw [← hsq, ← Matrix.mulVec_mulVec, hKx, Matrix.mulVec_zero]
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hx
  rw [star_trivial, hSx, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma posDef_conj_of_posDef_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm) (hB_unit : IsUnit B) :
    (B * A * B).PosDef := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hsymm : (B * A * B).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, hB.eq, hA_symm.eq, Matrix.mul_assoc]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun {x} hx ↦ ?_⟩
  have hBx_ne : B *ᵥ x ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v ↦ B⁻¹ *ᵥ v) h0
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB_unit),
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hx this
  have hquad : x ⬝ᵥ ((B * A * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hB.eq]
  rw [star_trivial, hquad]
  simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hBx_ne

private lemma posDef_add_posSemidef {n : Type*} [Finite n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  have := Fintype.ofFinite n
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨hA.isHermitian.add hB.isHermitian, fun {x} hx ↦ ?_⟩
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
  have ha : 0 < x ⬝ᵥ (A *ᵥ x) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx
  have hb : 0 ≤ x ⬝ᵥ (B *ᵥ x) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 x
  linarith

private lemma posSemidef_add_posDef {n : Type*} [Finite n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  rw [add_comm]; exact posDef_add_posSemidef hB hA

private noncomputable def detConstPhiT {n : Type*} [Fintype n] [DecidableEq n]
    (S₀ S_T : Matrix n n ℝ) : Matrix n n ℝ :=
  let M := CFC.sqrt S₀
  M⁻¹ * CFC.sqrt (M * S_T * M) * M⁻¹

private noncomputable def detConstP0 {n : Type*} [Fintype n] [DecidableEq n]
    (T : ℝ) (S₀ S_T : Matrix n n ℝ) : Matrix n n ℝ :=
  T⁻¹ • (1 - detConstPhiT S₀ S_T)

private noncomputable def detConstPric {n : Type*} [Fintype n] [DecidableEq n]
    (T : ℝ) (S₀ S_T : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  detConstP0 T S₀ S_T * (1 - t • detConstP0 T S₀ S_T)⁻¹

private lemma isCovarianceRiccati_det_const_data {n : Type*} [Fintype n] [DecidableEq n]
    {T : ℝ} (hT : 0 < T) {S₀ S_T : Matrix n n ℝ} (hS₀ : S₀.PosDef) (hS_T : S_T.PosDef) :
    (∀ t ∈ Set.Icc 0 T, (1 - t • detConstP0 T S₀ S_T).PosDef) ∧
      Matrix.IsCovarianceRiccati (0 : ℝ → Matrix n n ℝ) (1 : ℝ → Matrix n n ℝ) 1 T
        (detConstPric T S₀ S_T) ∧
      (∀ t ∈ Set.Icc 0 T,
        Matrix.fundamentalMatrix (-detConstPric T S₀ S_T) t 0 = 1 - t • detConstP0 T S₀ S_T) ∧
      detConstPhiT S₀ S_T * S₀ * (detConstPhiT S₀ S_T)ᵀ = S_T ∧
      CFC.sqrt (CFC.sqrt S₀ * S_T * CFC.sqrt S₀) *
          CFC.sqrt (CFC.sqrt S₀ * S_T * CFC.sqrt S₀) =
        CFC.sqrt S₀ * S_T * CFC.sqrt S₀ ∧
      (CFC.sqrt (CFC.sqrt S₀ * S_T * CFC.sqrt S₀)).IsSymm := by
  let M := CFC.sqrt S₀
  let K := CFC.sqrt (M * S_T * M)
  let Φ_T := detConstPhiT S₀ S_T
  let P₀ := detConstP0 T S₀ S_T
  let P_ric := detConstPric T S₀ S_T
  have hM_sq : M * M = S₀ := CFC.sqrt_mul_sqrt_self S₀ hS₀.posSemidef.nonneg
  have hM_pd : M.PosDef :=
    posDef_of_sq_posDef hS₀ (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₀)) hM_sq
  have hM_symm : M.IsSymm := hM_pd.isHermitian.eq
  have hM_unit : IsUnit M := hM_pd.isUnit
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hMinv_unit : IsUnit M⁻¹ :=
    ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hM_det, Matrix.mul_nonsing_inv M hM_det⟩, rfl⟩
  have hMinv_symm : M⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM_symm.eq]
  have hMSM_pd : (M * S_T * M).PosDef := posDef_conj_of_posDef_isSymm hS_T hM_symm hM_unit
  have hK_sq : K * K = M * S_T * M := CFC.sqrt_mul_sqrt_self _ hMSM_pd.posSemidef.nonneg
  have hK_pd : K.PosDef :=
    posDef_of_sq_posDef hMSM_pd (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)) hK_sq
  have hK_symm : K.IsSymm := hK_pd.isHermitian.eq
  have hΦ_pd : Φ_T.PosDef := posDef_conj_of_posDef_isSymm hK_pd hMinv_symm hMinv_unit
  have hΦ_symm : Φ_T.IsSymm := hΦ_pd.isHermitian.eq
  have hP₀_symm : P₀.IsSymm := by
    dsimp only [P₀, detConstP0]
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
      hΦ_symm.eq]
  have hX_eq (t : ℝ) : 1 - t • P₀ = (1 - t / T) • (1 : Matrix n n ℝ) + (t / T) • Φ_T := by
    dsimp only [P₀, detConstP0]
    rw [smul_smul, show t * T⁻¹ = t / T from div_eq_mul_inv t T, smul_sub, sub_smul, one_smul]
    abel
  have hX_pd : ∀ t ∈ Set.Icc 0 T, (1 - t • P₀).PosDef := fun t ht ↦ by
    rw [hX_eq t]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [Matrix.PosDef.one]
    · have h1 : 0 ≤ 1 - t / T := sub_nonneg.mpr ((div_le_one hT).mpr ht.2)
      exact posSemidef_add_posDef (Matrix.PosSemidef.one.smul h1)
        (hΦ_pd.smul (div_pos ht_pos hT))
  have hcomm_X (t : ℝ) : P₀ * (1 - t • P₀) = (1 - t • P₀) * P₀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul P₀ t P₀, Matrix.smul_mul t P₀ P₀]
  have hcomm_Xinv (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      P₀ * (1 - t • P₀)⁻¹ = (1 - t • P₀)⁻¹ * P₀ := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hX_pd t ht).isUnit
    calc P₀ * (1 - t • P₀)⁻¹
        = (1 - t • P₀)⁻¹ * ((1 - t • P₀) * P₀) * (1 - t • P₀)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = (1 - t • P₀)⁻¹ * (P₀ * (1 - t • P₀)) * (1 - t • P₀)⁻¹ := by rw [hcomm_X t]
      _ = (1 - t • P₀)⁻¹ * P₀ := by
          rw [← Matrix.mul_assoc (1 - t • P₀)⁻¹ P₀ (1 - t • P₀),
            Matrix.mul_assoc ((1 - t • P₀)⁻¹ * P₀) (1 - t • P₀),
            Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hP_symm : ∀ t ∈ Set.Icc 0 T, (P_ric t).IsSymm := fun t ht ↦ by
    have hXinv_symm : ((1 - t • P₀)⁻¹).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, (hX_pd t ht).isHermitian.eq]
    dsimp only [P_ric, detConstPric]
    rw [Matrix.IsSymm, Matrix.transpose_mul, hXinv_symm.eq, hP₀_symm.eq, hcomm_Xinv t ht]
  have hP_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt P_ric (P_ric t * P_ric t) t := fun t ht ↦ by
    let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
    have hX_deriv : HasDerivAt (fun u : ℝ ↦ 1 - u • P₀) (-P₀) t :=
      ((hasDerivAt_const t (1 : Matrix n n ℝ)).sub ((hasDerivAt_id t).smul_const P₀)).congr_deriv
        (by simp)
    have hinv_ring : HasDerivAt (fun u : ℝ ↦ Ring.inverse (1 - u • P₀))
        (-((1 - t • P₀)⁻¹ * (-P₀) * (1 - t • P₀)⁻¹)) t := by
      have hu : IsUnit (1 - t • P₀) := (hX_pd t ht).isUnit
      have hunit_inv : (↑(hu.unit⁻¹) : Matrix n n ℝ) = (1 - t • P₀)⁻¹ := by
        rw [← Ring.inverse_unit hu.unit, hu.unit_spec, ← Matrix.nonsing_inv_eq_ringInverse]
      have hf₀ := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
      rw [hu.unit_spec] at hf₀
      have hf := hf₀.comp_hasDerivAt t hX_deriv
      refine hf.congr_deriv ?_
      rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hunit_inv]
    have hinv_deriv : HasDerivAt (fun u : ℝ ↦ (1 - u • P₀)⁻¹)
        ((1 - t • P₀)⁻¹ * P₀ * (1 - t • P₀)⁻¹) t := by
      have hfn : (fun u : ℝ ↦ (1 - u • P₀)⁻¹) = fun u ↦ Ring.inverse (1 - u • P₀) := by
        ext u i j; rw [Matrix.nonsing_inv_eq_ringInverse]
      rw [hfn]
      exact hinv_ring.congr_deriv (by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg])
    have hmul := (hasDerivAt_const t P₀).mul hinv_deriv
    refine hmul.congr_deriv ?_
    dsimp only [P_ric, detConstPric, P₀]
    rw [zero_mul, zero_add]
    simp only [Matrix.mul_assoc]
  have hP_ric := isCovarianceRiccati_of_hasDerivAt hT.le hP_symm hP_deriv
  have hFM : ∀ t ∈ Set.Icc 0 T, Matrix.fundamentalMatrix (-P_ric) t 0 = 1 - t • P₀ := by
    have hAcl_cont : ContinuousOn (-P_ric) (Set.Icc 0 T) :=
      (Matrix.isCovarianceRiccati_iff.mp hP_ric).1.neg
    refine eq_fundamentalMatrix_on_Icc_of_hasDerivAt hT.le ⟨le_rfl, hT.le⟩ hAcl_cont
      ((continuous_const.sub (continuous_id.smul continuous_const)).continuousOn)
      (by simp) fun u hu ↦ ?_
    have hX_d : HasDerivAt (fun t : ℝ ↦ 1 - t • P₀) (-P₀) u :=
      ((hasDerivAt_const u (1 : Matrix n n ℝ)).sub ((hasDerivAt_id u).smul_const P₀)).congr_deriv
        (by simp)
    have hu_unit := (Matrix.isUnit_iff_isUnit_det _).mp (hX_pd u hu).isUnit
    refine hX_d.congr_deriv ?_
    dsimp only [Pi.neg_apply, P_ric, detConstPric]
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu_unit, Matrix.mul_one]
  have hΦ_cov : Φ_T * S₀ * Φ_Tᵀ = S_T := by
    have hMM : M⁻¹ * M = 1 :=
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
    have hMM' : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
    calc Φ_T * S₀ * Φ_Tᵀ
        = (M⁻¹ * K * M⁻¹) * (M * M) * (M⁻¹ * K * M⁻¹) := by
          rw [hΦ_symm.eq, hM_sq]; dsimp only [Φ_T, detConstPhiT]
      _ = M⁻¹ * (K * (M⁻¹ * M) * (M * M⁻¹) * K) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (K * K) * M⁻¹ := by simp only [hMM, hMM', Matrix.mul_one, Matrix.mul_assoc]
      _ = (M⁻¹ * M) * S_T * (M * M⁻¹) := by rw [hK_sq]; simp only [Matrix.mul_assoc]
      _ = S_T := by rw [hMM, hMM', Matrix.one_mul, Matrix.mul_one]
  exact ⟨hX_pd, hP_ric, hFM, hΦ_cov, hK_sq, hK_symm⟩

private lemma integral_mul_tendsto_of_eLpNorm_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ m, MemLp (f m) 2 P) (hg : ∀ m, MemLp (g m) 2 P)
    (hf₀ : MemLp f₀ 2 P) (hg₀ : MemLp g₀ 2 P)
    (htf : Tendsto (fun m ↦ eLpNorm (f m - f₀) 2 P) atTop (𝓝 0))
    (htg : Tendsto (fun m ↦ eLpNorm (g m - g₀) 2 P) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ ω, f m ω * g m ω ∂P) atTop (𝓝 (∫ ω, f₀ ω * g₀ ω ∂P)) := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hf_lp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).mpr htf
  have hg_lp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g₀ hg₀).mpr htg
  have hinner := Filter.Tendsto.inner (𝕜 := ℝ) hf_lp hg_lp
  have heq (u v : Ω → ℝ) (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
      ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ ω, u ω * v ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ω h1 h2
    rw [h1, h2, Real.inner_apply]
  simpa only [heq _ _ (hf _) (hg _), heq f₀ g₀ hf₀ hg₀] using hinner

private lemma covarianceSteering_const_zero_one_one {Ω n ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {X₀ : Ω → (n → ℝ)}
    (hX₀ : ∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    (hm₀ : vecMean P X₀ = 0) {S₀ S_T : Matrix n n ℝ} (hcov₀ : vecCov P X₀ = S₀)
    {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0))
    {P_ric : ℝ → Matrix n n ℝ}
    (hP_ric : Matrix.IsCovarianceRiccati (0 : ℝ → Matrix n n ℝ) (1 : ℝ → Matrix n n ℝ) 1
      (T : ℝ) P_ric)
    (hcov_eq : Matrix.fundamentalMatrix (-P_ric) (T : ℝ) 0 * S₀ *
        (Matrix.fundamentalMatrix (-P_ric) (T : ℝ) 0)ᵀ +
        ∫ s in (0 : ℝ)..(T : ℝ),
          Matrix.fundamentalMatrix (-P_ric) (T : ℝ) s * σ s * (σ s)ᵀ *
            (Matrix.fundamentalMatrix (-P_ric) (T : ℝ) s)ᵀ = S_T) :
    ∃ (U_opt : ℝ≥0 → Ω → (n → ℝ)) (X_opt : ℝ≥0 → Ω → (n → ℝ)),
      (∀ s ω, U_opt s ω = -(P_ric (s : ℝ) *ᵥ X_opt s ω)) ∧
      IsPredictableL2ProcessOn ℱ P T U_opt ∧
      IsLinearItoProcessOn ℱ W P hW T X_opt X₀ 0
        (fun s ω ↦ (1 : Matrix n n ℝ) *ᵥ U_opt s ω) σ ∧
      vecMean P (X_opt T) = 0 ∧
      vecCov P (X_opt T) = S_T ∧
      ∀ (U : ℝ≥0 → Ω → (n → ℝ)) (X : ℝ≥0 → Ω → (n → ℝ)),
        IsPredictableL2ProcessOn ℱ P T U →
        IsLinearItoProcessOn ℱ W P hW T X X₀ 0
          (fun s ω ↦ (1 : Matrix n n ℝ) *ᵥ U s ω) σ →
        vecMean P (X T) = 0 →
        vecCov P (X T) = S_T →
        covarianceSteeringCost P T 1 U_opt ≤ covarianceSteeringCost P T 1 U := by
  have hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator
      (0 : ℝ → Matrix n n ℝ)) := stronglyMeasurable_const.indicator measurableSet_Icc
  have hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ‖(0 : ℝ → Matrix n n ℝ) u‖ ≤ 0 := .of_forall fun _ ↦ by simp
  have h1_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator
      (1 : ℝ → Matrix n n ℝ)) := stronglyMeasurable_const.indicator measurableSet_Icc
  have hK1 : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ‖(1 : ℝ → Matrix n n ℝ) u‖ ≤ 1 := .of_forall fun _ ↦ Matrix.l2_opNorm_one_le
  have hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ((1 : ℝ → Matrix n n ℝ) u).IsSymm := .of_forall fun _ ↦ Matrix.isSymm_one
  have hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ((1 : ℝ → Matrix n n ℝ) u - (1 : ℝ) • (1 : Matrix n n ℝ)).PosSemidef :=
    .of_forall fun _ ↦ by simpa using Matrix.PosSemidef.zero
  have hK_eq : (fun s : ℝ ↦ ((1 : ℝ → Matrix n n ℝ) s)⁻¹ *
      ((1 : ℝ → Matrix n n ℝ) s)ᵀ * P_ric s) = P_ric := by
    ext s i j; simp
  have hK_pt (s : ℝ) : ((1 : ℝ → Matrix n n ℝ) s)⁻¹ *
      ((1 : ℝ → Matrix n n ℝ) s)ᵀ * P_ric s = P_ric s := by simp
  have hAcl_eq : (fun s : ℝ ↦ (0 : ℝ → Matrix n n ℝ) s - (1 : ℝ → Matrix n n ℝ) s *
      (((1 : ℝ → Matrix n n ℝ) s)⁻¹ * ((1 : ℝ → Matrix n n ℝ) s)ᵀ * P_ric s)) = -P_ric := by
    ext s i j; simp
  have hAcl_simp : (fun s : ℝ ↦ (0 : ℝ → Matrix n n ℝ) s -
      (1 : ℝ → Matrix n n ℝ) s * P_ric s) = -P_ric := by
    ext s i j; simp
  have hP_cont : ContinuousOn P_ric (Set.Icc 0 (T : ℝ)) :=
    (Matrix.isCovarianceRiccati_iff.mp hP_ric).1
  have hAcl_cont : ContinuousOn (-P_ric) (Set.Icc 0 (T : ℝ)) := hP_cont.neg
  have hAcl_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator (-P_ric)) :=
    sm_indicator_Icc_of_continuousOn T.coe_nonneg hAcl_cont
  obtain ⟨Kcl, hKcl⟩ := isCompact_Icc.exists_bound_of_continuousOn hAcl_cont
  have hKcl_ae : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖(-P_ric) u‖ ≤ Kcl :=
    (ae_restrict_mem measurableSet_Icc).mono hKcl
  obtain ⟨hU_opt, hX_opt⟩ := isLinearItoProcessOn_covarianceRiccati_closedLoop hW_cont hX₀
    hA_meas hKA h1_meas hK1 h1_meas hR_symm zero_lt_one hR_coerc hP_cont hσ_bi
  rw [hAcl_eq, hK_eq] at hU_opt hX_opt
  let X_opt := linearItoVariation hW T X₀ (-P_ric) 0 σ
  let U_opt : ℝ≥0 → Ω → (n → ℝ) := fun s ω ↦ -(P_ric (s : ℝ) *ᵥ X_opt s ω)
  have hmean : vecMean P (X_opt T) = 0 := by
    rw [vecMean_linearItoVariation hW_cont hX₀ hAcl_meas hKcl_ae
      (.zero ℱ P T) hσ_bi le_rfl, hm₀, Matrix.mulVec_zero, zero_add]
    simp [vecMean_zero]
  have hcov : vecCov P (X_opt T) = S_T := by
    rw [vecCov_linearItoVariation hW_cont hW_orth hX₀ hAcl_meas hKcl_ae hσ_bi le_rfl, hcov₀]
    exact hcov_eq
  refine ⟨U_opt, X_opt, fun _ _ ↦ rfl, hU_opt, hX_opt, hmean, hcov, ?_⟩
  intro U X hU hX hm hcov_X
  have hopt := covarianceSteering_feedback_optimal hW_cont hW_orth hA_meas hKA h1_meas hK1
    h1_meas hK1 hR_symm zero_lt_one hR_coerc hP_ric hU hX
  simp only [hK_pt, hAcl_simp] at hopt
  exact hopt (hm.trans hmean.symm) (hcov_X.trans hcov.symm)

end PrivateCSSHelpers

/-! ### 1. Scalar (`Fin 1`) Explicit Riccati Flow and Covariance Homeomorphism -/

namespace PaperLib.Matrix
section ScalarRiccatiFlow
open scoped _root_.Matrix.Norms.L2Operator

/-- **Explicit scalar (`Fin 1`) covariance Riccati solution**: for `0 < T` and `p₀ < 1 / T`,
$\Pi(t) = \frac{p_0}{1 - p_0 t}$ satisfies `_root_.Matrix.IsCovarianceRiccati 0 1 1 T`. -/
theorem isCovarianceRiccati_scalar_const {T p₀ : ℝ} (hT : 0 < T) (hp₀ : p₀ < 1 / T) :
    _root_.Matrix.IsCovarianceRiccati (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 1 T (fun t ↦ !![p₀ / (1 - p₀ * t)]) := by
  have hsymm : ∀ t ∈ Set.Icc 0 T, (!![p₀ / (1 - p₀ * t)] : Matrix (Fin 1) (Fin 1) ℝ).IsSymm :=
    fun t _ ↦ by ext i j; fin_cases i; fin_cases j; rfl
  refine isCovarianceRiccati_of_hasDerivAt hT.le hsymm fun t ht ↦ ?_
  have hden : 1 - p₀ * t ≠ 0 := (one_sub_mul_pos_of_lt_inv hT hp₀ ht).ne'
  have hd_sub : HasDerivAt (fun u : ℝ ↦ 1 - p₀ * u) (-p₀) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul p₀)).congr_deriv (by ring)
  have hd_div : HasDerivAt (fun u : ℝ ↦ p₀ / (1 - p₀ * u)) ((p₀ / (1 - p₀ * t)) ^ 2) t :=
    ((hasDerivAt_const t p₀).div hd_sub hden).congr_deriv (by field_simp [hden]; ring)
  have hd_mat : HasDerivAt (fun u : ℝ ↦ !![p₀ / (1 - p₀ * u)])
      ((p₀ / (1 - p₀ * t)) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t := by
    simpa only [fin_one_of_eq_smul_one] using hd_div.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
  refine hd_mat.congr_deriv ?_
  ext i j; fin_cases i; fin_cases j; simp [sq]

/-- **Closed-loop scalar (`Fin 1`) fundamental transition matrix**: for `0 < T`, `p₀ < 1 / T`,
and `t, s ∈ [0, T]`, the drift $A_{\mathrm{cl}}(u) = -\frac{p_0}{1 - p_0 u}$ generates the
transition matrix $\Phi_{A_{\mathrm{cl}}}(t, s) = \frac{1 - p_0 t}{1 - p_0 s}$. -/
theorem fundamentalMatrix_scalar_closedLoop {T p₀ : ℝ} (hT : 0 < T) (hp₀ : p₀ < 1 / T)
    {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) :
    _root_.Matrix.fundamentalMatrix (fun u ↦ -!![p₀ / (1 - p₀ * u)]) t s =
      !![(1 - p₀ * t) / (1 - p₀ * s)] := by
  have hden_s : 1 - p₀ * s ≠ 0 := (one_sub_mul_pos_of_lt_inv hT hp₀ hs).ne'
  have hM_cont : ContinuousOn (fun u : ℝ ↦ -!![p₀ / (1 - p₀ * u)]) (Set.Icc 0 T) := by
    simp_rw [fin_one_of_eq_smul_one, ← neg_smul]
    refine (ContinuousOn.neg (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun u hu ↦ (one_sub_mul_pos_of_lt_inv hT hp₀ hu).ne')).smul continuousOn_const
  have hΦ_cont : ContinuousOn (fun u : ℝ ↦ !![(1 - p₀ * u) / (1 - p₀ * s)]) (Set.Icc 0 T) := by
    simp_rw [fin_one_of_eq_smul_one]
    exact (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
      continuousOn_const fun _ _ ↦ hden_s)).smul continuousOn_const
  refine eq_fundamentalMatrix_on_Icc_of_hasDerivAt hT.le hs hM_cont hΦ_cont ?_
    (fun u hu ↦ ?_) t ht
  · ext i j; fin_cases i; fin_cases j; simp [div_self hden_s]
  · have hden_u : 1 - p₀ * u ≠ 0 := (one_sub_mul_pos_of_lt_inv hT hp₀ hu).ne'
    have hd_num : HasDerivAt (fun r : ℝ ↦ (1 - p₀ * r) / (1 - p₀ * s)) (-p₀ / (1 - p₀ * s)) u :=
      (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul p₀)).congr_deriv
        (by ring)).div_const (1 - p₀ * s)
    have hd_mat : HasDerivAt (fun r : ℝ ↦ !![(1 - p₀ * r) / (1 - p₀ * s)])
        ((-p₀ / (1 - p₀ * s)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) u := by
      simpa only [fin_one_of_eq_smul_one] using
        hd_num.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
    refine hd_mat.congr_deriv ?_
    ext i j; fin_cases i; fin_cases j
    simp only [_root_.Matrix.mul_apply, _root_.Matrix.neg_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, _root_.Matrix.of_apply, _root_.Matrix.cons_val',
      _root_.Matrix.cons_val_fin_one, _root_.Matrix.smul_apply, _root_.Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    field_simp [hden_u, hden_s]

end ScalarRiccatiFlow
end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory
section ScalarCovarianceSteering
open scoped _root_.Matrix.Norms.L2Operator

private lemma integral_scalar_closedLoop_sq {T p₀ : ℝ} (hT : 0 < T) (hp₀ : p₀ < 1 / T) :
    ∫ s in (0 : ℝ)..T, ((1 - p₀ * T) / (1 - p₀ * s)) ^ 2 = T * (1 - p₀ * T) := by
  by_cases hp : p₀ = 0
  · subst hp; simp
  · let F : ℝ → ℝ := fun s ↦ (1 - p₀ * T) ^ 2 / (p₀ * (1 - p₀ * s))
    have hderiv : ∀ s ∈ Set.uIcc 0 T,
        HasDerivAt F (((1 - p₀ * T) / (1 - p₀ * s)) ^ 2) s := fun s hs ↦ by
      rw [Set.uIcc_of_le hT.le] at hs
      have hden : 1 - p₀ * s ≠ 0 := (one_sub_mul_pos_of_lt_inv hT hp₀ hs).ne'
      have hden' : p₀ * (1 - p₀ * s) ≠ 0 := mul_ne_zero hp hden
      have hd_den : HasDerivAt (fun u : ℝ ↦ p₀ * (1 - p₀ * u)) (-(p₀ ^ 2)) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - p₀ * u) (-p₀) s :=
          ((hasDerivAt_const s (1 : ℝ)).sub
            ((hasDerivAt_id s).const_mul p₀)).congr_deriv (by ring)
        exact (h1.const_mul p₀).congr_deriv (by ring)
      exact ((hasDerivAt_const s ((1 - p₀ * T) ^ 2)).div hd_den hden').congr_deriv
        (by field_simp [hp, hden]; ring)
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ ((1 - p₀ * T) / (1 - p₀ * s)) ^ 2) volume 0 T := by
      refine (ContinuousOn.pow ?_ 2).intervalIntegrable_of_Icc hT.le
      exact continuousOn_const.div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun s hs ↦ (one_sub_mul_pos_of_lt_inv hT hp₀ hs).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hdenT : 1 - p₀ * T ≠ 0 := (one_sub_mul_pos_of_lt_inv hT hp₀ ⟨hT.le, le_rfl⟩).ne'
    dsimp only [F]
    field_simp [hp, hdenT]
    ring

/-- **Closed-form scalar (`Fin 1`) terminal covariance map** as a function of the initial Riccati
gain $p_0$:
$$\Sigma_T(p_0) = s_0 (1 - p_0 T)^2 + c^2 T (1 - p_0 T).$$ -/
def scalarCovarianceMap (T s₀ c p₀ : ℝ) : ℝ :=
  s₀ * (1 - p₀ * T) ^ 2 + c ^ 2 * T * (1 - p₀ * T)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.scalarCovarianceMap`. -/
theorem scalarCovarianceMap_def (T s₀ c : ℝ) :
    scalarCovarianceMap T s₀ c = fun p₀ ↦ s₀ * (1 - p₀ * T) ^ 2 + c ^ 2 * T * (1 - p₀ * T) := by
  rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.scalarCovarianceMap`. -/
@[simp, grind =]
theorem scalarCovarianceMap_apply (T s₀ c p₀ : ℝ) :
    scalarCovarianceMap T s₀ c p₀ = s₀ * (1 - p₀ * T) ^ 2 + c ^ 2 * T * (1 - p₀ * T) := by
  rfl

private lemma scalarCovarianceMap_pos_of_mem_Iio {T s₀ c p₀ : ℝ} (hT : 0 < T) (hs₀ : 0 ≤ s₀)
    (hne : 0 < s₀ ∨ c ≠ 0) (hp₀ : p₀ ∈ Set.Iio (1 / T)) :
    0 < scalarCovarianceMap T s₀ c p₀ := by
  have hx : 0 < 1 - p₀ * T := one_sub_mul_pos_of_lt_inv hT hp₀ ⟨hT.le, le_rfl⟩
  rw [scalarCovarianceMap_apply]
  rcases hne with hs₀_pos | hc
  · exact add_pos_of_pos_of_nonneg (mul_pos hs₀_pos (sq_pos_of_pos hx)) (by positivity)
  · exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (mul_pos (sq_pos_of_ne_zero hc) hT) hx)

private noncomputable def scalarCovarianceInv (T s₀ c y : ℝ) : ℝ :=
  let x := if s₀ = 0 then y / (c ^ 2 * T)
    else (-c ^ 2 * T + Real.sqrt (c ^ 4 * T ^ 2 + 4 * s₀ * y)) / (2 * s₀)
  (1 - x) / T

private lemma scalarCovarianceInv_eq (T s₀ c y : ℝ) :
    scalarCovarianceInv T s₀ c y =
      (1 - (if s₀ = 0 then y / (c ^ 2 * T)
        else (-c ^ 2 * T + Real.sqrt (c ^ 4 * T ^ 2 + 4 * s₀ * y)) / (2 * s₀))) / T := by
  rfl

private lemma scalarCovarianceInv_lt_inv {T s₀ c y : ℝ} (hT : 0 < T) (hs₀ : 0 ≤ s₀)
    (hne : 0 < s₀ ∨ c ≠ 0) (hy : y ∈ Set.Ioi (0 : ℝ)) :
    scalarCovarianceInv T s₀ c y ∈ Set.Iio (1 / T) := by
  change scalarCovarianceInv T s₀ c y < 1 / T
  have hx_pos : 0 < if s₀ = 0 then y / (c ^ 2 * T)
      else (-c ^ 2 * T + Real.sqrt (c ^ 4 * T ^ 2 + 4 * s₀ * y)) / (2 * s₀) := by
    split_ifs with h0
    · have hc : c ≠ 0 := hne.resolve_left (by simp [h0])
      exact div_pos hy (mul_pos (sq_pos_of_ne_zero hc) hT)
    · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀ (Ne.symm h0)
      have hy_pos : 0 < y := hy
      have hsq_lt : (c ^ 2 * T) ^ 2 < c ^ 4 * T ^ 2 + 4 * s₀ * y := by
        nlinarith [mul_pos hs₀_pos hy_pos]
      have hsqrt_gt : c ^ 2 * T < Real.sqrt (c ^ 4 * T ^ 2 + 4 * s₀ * y) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ c ^ 2 * T)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      exact div_pos (by linarith) (by positivity)
  rw [scalarCovarianceInv_eq, div_lt_div_iff_of_pos_right hT]
  linarith

private lemma scalarCovarianceInv_left_inv {T s₀ c p₀ : ℝ} (hT : 0 < T) (hs₀ : 0 ≤ s₀)
    (hne : 0 < s₀ ∨ c ≠ 0) (hp₀ : p₀ ∈ Set.Iio (1 / T)) :
    scalarCovarianceInv T s₀ c (scalarCovarianceMap T s₀ c p₀) = p₀ := by
  have hx : 0 < 1 - p₀ * T := one_sub_mul_pos_of_lt_inv hT hp₀ ⟨hT.le, le_rfl⟩
  rw [scalarCovarianceInv_eq, scalarCovarianceMap_apply]
  split_ifs with h0
  · subst h0
    have hc : c ≠ 0 := hne.resolve_left (by norm_num)
    simp only [zero_mul, zero_add]
    field_simp [hc, hT.ne']
    ring
  · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀ (Ne.symm h0)
    have hdisc : c ^ 4 * T ^ 2 + 4 * s₀ * (s₀ * (1 - p₀ * T) ^ 2 + c ^ 2 * T * (1 - p₀ * T)) =
        (2 * s₀ * (1 - p₀ * T) + c ^ 2 * T) ^ 2 := by ring
    rw [hdisc, Real.sqrt_sq (by positivity)]
    field_simp [hs₀_pos.ne', hT.ne']
    ring

private lemma scalarCovarianceInv_right_inv {T s₀ c y : ℝ} (hT : 0 < T) (hs₀ : 0 ≤ s₀)
    (hne : 0 < s₀ ∨ c ≠ 0) (hy : y ∈ Set.Ioi (0 : ℝ)) :
    scalarCovarianceMap T s₀ c (scalarCovarianceInv T s₀ c y) = y := by
  have hy_pos : 0 < y := hy
  rw [scalarCovarianceMap_apply, scalarCovarianceInv_eq, div_mul_cancel₀ _ hT.ne', sub_sub_cancel]
  split_ifs with h0
  · subst h0
    have hc : c ≠ 0 := hne.resolve_left (by norm_num)
    simp only [zero_mul, zero_add]
    field_simp [hc, hT.ne']
  · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀ (Ne.symm h0)
    have hnonneg : 0 ≤ c ^ 4 * T ^ 2 + 4 * s₀ * y := by positivity
    have hsq : Real.sqrt (c ^ 4 * T ^ 2 + 4 * s₀ * y) ^ 2 = c ^ 4 * T ^ 2 + 4 * s₀ * y :=
      Real.sq_sqrt hnonneg
    have hnum : s₀ * ((-c ^ 2 * T + Real.sqrt (c ^ 4 * T ^ 2 + 4 * s₀ * y)) / (2 * s₀)) ^ 2 +
        c ^ 2 * T * ((-c ^ 2 * T + Real.sqrt (c ^ 4 * T ^ 2 + 4 * s₀ * y)) / (2 * s₀)) =
        (Real.sqrt (c ^ 4 * T ^ 2 + 4 * s₀ * y) ^ 2 - c ^ 4 * T ^ 2) / (4 * s₀) := by
      field_simp [hs₀_pos.ne']
      ring
    rw [hnum, hsq]
    field_simp [hs₀_pos.ne']
    ring

private lemma continuousOn_scalarCovarianceInv {T s₀ c : ℝ} :
    ContinuousOn (scalarCovarianceInv T s₀ c) (Set.Ioi (0 : ℝ)) := by
  have hfn : scalarCovarianceInv T s₀ c = fun y ↦
      (1 - (if s₀ = 0 then y / (c ^ 2 * T)
        else (-c ^ 2 * T + Real.sqrt (c ^ 4 * T ^ 2 + 4 * s₀ * y)) / (2 * s₀))) / T := rfl
  rw [hfn]
  by_cases h0 : s₀ = 0
  · simp only [h0, ↓reduceIte]
    fun_prop
  · simp only [h0, ↓reduceIte]
    fun_prop

/-- **Explicit homeomorphism** between the non-exploding initial Riccati gains
$p_0 \in (-\infty, 1/T)$ and all positive target variances $s_T \in (0, \infty)$ for the
one-dimensional linear Gaussian system $(A, B, R, \sigma) = (0, 1, 1, c)$ whenever
$s_0 > 0$ or $c \neq 0$. -/
def scalarCovarianceHomeomorph {T s₀ c : ℝ} (hT : 0 < T) (hs₀ : 0 ≤ s₀) (hne : 0 < s₀ ∨ c ≠ 0) :
    Set.Iio (1 / T) ≃ₜ Set.Ioi (0 : ℝ) where
  toFun p := ⟨scalarCovarianceMap T s₀ c p.1, scalarCovarianceMap_pos_of_mem_Iio hT hs₀ hne p.2⟩
  invFun y := ⟨scalarCovarianceInv T s₀ c y.1, scalarCovarianceInv_lt_inv hT hs₀ hne y.2⟩
  left_inv p := Subtype.ext (scalarCovarianceInv_left_inv hT hs₀ hne p.2)
  right_inv y := Subtype.ext (scalarCovarianceInv_right_inv hT hs₀ hne y.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp_rw [scalarCovarianceMap_apply]
    fun_prop
  continuous_invFun :=
    (continuousOn_scalarCovarianceInv.comp_continuous continuous_subtype_val
      fun y ↦ y.2).subtype_mk _

/-- Forward evaluation of `PaperLib.ProbabilityTheory.scalarCovarianceHomeomorph`. -/
theorem scalarCovarianceHomeomorph_apply {T s₀ c : ℝ} (hT : 0 < T) (hs₀ : 0 ≤ s₀)
    (hne : 0 < s₀ ∨ c ≠ 0) (p : Set.Iio (1 / T)) :
    (scalarCovarianceHomeomorph hT hs₀ hne p : ℝ) = scalarCovarianceMap T s₀ c p := by
  rfl

/-- Inverse evaluation of `PaperLib.ProbabilityTheory.scalarCovarianceHomeomorph`. -/
theorem scalarCovarianceMap_scalarCovarianceHomeomorph_symm {T s₀ c : ℝ} (hT : 0 < T)
    (hs₀ : 0 ≤ s₀) (hne : 0 < s₀ ∨ c ≠ 0) (y : Set.Ioi (0 : ℝ)) :
    scalarCovarianceMap T s₀ c ((scalarCovarianceHomeomorph hT hs₀ hne).symm y : ℝ) = y := by
  simpa only [← scalarCovarianceHomeomorph_apply hT hs₀ hne] using
    congrArg Subtype.val ((scalarCovarianceHomeomorph hT hs₀ hne).apply_symm_apply y)

/-- **Solvability of scalar (`Fin 1`) finite-horizon optimal covariance steering**: for any
`T > 0`, zero-mean initial state `X₀` with variance `s₀` satisfying `0 < s₀ ∨ c ≠ 0`, and any
positive target variance `s_T > 0`, there exist an explicit Riccati curve `P_ric`, feedback
control `U_opt`, and state trajectory `X_opt` solving the closed-loop SDE, steering
`X_opt T` to `(0, !![s_T])`, and minimizing `covarianceSteeringCost P T 1` globally among all
admissible pairs steering to `(0, !![s_T])`. -/
theorem scalar_covarianceSteering_solvable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} (hT : 0 < T) {X₀ : Ω → (Fin 1 → ℝ)}
    (hX₀ : ∀ i : Fin 1, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    (hm₀ : vecMean P X₀ = 0) {s₀ : ℝ} (hcov₀ : vecCov P X₀ = !![s₀])
    {c : ℝ} (hne : 0 < s₀ ∨ c ≠ 0) {s_T : ℝ} (hs_T : 0 < s_T) :
    ∃ (P_ric : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (U_opt : ℝ≥0 → Ω → (Fin 1 → ℝ))
      (X_opt : ℝ≥0 → Ω → (Fin 1 → ℝ)),
      _root_.Matrix.IsCovarianceRiccati 0 (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 1 (T : ℝ) P_ric ∧
      (∀ s ω, U_opt s ω = -(P_ric (s : ℝ) *ᵥ X_opt s ω)) ∧
      IsPredictableL2ProcessOn ℱ P T U_opt ∧
      IsLinearItoProcessOn ℱ W P hW T X_opt X₀ 0
        (fun s ω ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ U_opt s ω) (fun _ ↦ !![c]) ∧
      vecMean P (X_opt T) = 0 ∧
      vecCov P (X_opt T) = !![s_T] ∧
      ∀ (U : ℝ≥0 → Ω → (Fin 1 → ℝ)) (X : ℝ≥0 → Ω → (Fin 1 → ℝ)),
        IsPredictableL2ProcessOn ℱ P T U →
        IsLinearItoProcessOn ℱ W P hW T X X₀ 0
          (fun s ω ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ U s ω) (fun _ ↦ !![c]) →
        vecMean P (X T) = 0 →
        vecCov P (X T) = !![s_T] →
        covarianceSteeringCost P T 1 U_opt ≤ covarianceSteeringCost P T 1 U := by
  have hs₀ : 0 ≤ s₀ := by
    have h00 : s₀ = vecCov P X₀ 0 0 := by rw [hcov₀]; simp
    rw [h00, vecCov_apply, covariance_self (hX₀ 0).2.aemeasurable]
    exact variance_nonneg _ _
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  let homeo := scalarCovarianceHomeomorph hT_pos hs₀ hne
  let p₀ : ℝ := (homeo.symm ⟨s_T, hs_T⟩ : ℝ)
  have hp₀ : p₀ < 1 / (T : ℝ) := (homeo.symm ⟨s_T, hs_T⟩).2
  have hmap_eq : scalarCovarianceMap (T : ℝ) s₀ c p₀ = s_T :=
    scalarCovarianceMap_scalarCovarianceHomeomorph_symm hT_pos hs₀ hne ⟨s_T, hs_T⟩
  let P_ric : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ !![p₀ / (1 - p₀ * t)]
  have hP_ric : _root_.Matrix.IsCovarianceRiccati 0
      (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 1 (T : ℝ) P_ric :=
    PaperLib.Matrix.isCovarianceRiccati_scalar_const hT_pos hp₀
  let σ₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![c]
  have hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ₀ (s : ℝ) i j else 0) :=
    fun i j ↦ by
      have hpred := isPredictableL2ProcessOn_of_bounded (m := Fin 1) ℱ P T
        (r := fun _ _ ↦ c) (Kr := |c|) (stronglyMeasurable_const.indicator measurableSet_Icc)
        (.of_forall fun _ ↦ (pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr fun _ ↦ le_rfl)
      have hbi := (isPredictableL2ProcessOn_iff.mp hpred) 0
      fin_cases i; fin_cases j; exact hbi
  have hFM0 := PaperLib.Matrix.fundamentalMatrix_scalar_closedLoop hT_pos hp₀
    ⟨T.coe_nonneg, le_rfl⟩ ⟨le_rfl, T.coe_nonneg⟩
  have hterm1 : _root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) 0 * !![s₀] *
      (_root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) 0)ᵀ = !![s₀ * (1 - p₀ * (T : ℝ)) ^ 2] := by
    change _root_.Matrix.fundamentalMatrix (fun u ↦ -!![p₀ / (1 - p₀ * u)]) (T : ℝ) 0 * !![s₀] *
      (_root_.Matrix.fundamentalMatrix (fun u ↦ -!![p₀ / (1 - p₀ * u)]) (T : ℝ) 0)ᵀ = _
    rw [hFM0]
    ext i j; fin_cases i; fin_cases j
    simp [_root_.Matrix.mul_apply, sq]; ring
  have hint_eq : ∫ s in (0 : ℝ)..(T : ℝ),
      _root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) s * σ₀ s * (σ₀ s)ᵀ *
        (_root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) s)ᵀ =
      !![c ^ 2 * (T : ℝ) * (1 - p₀ * (T : ℝ))] := by
    have hcongr : ∫ s in (0 : ℝ)..(T : ℝ),
        _root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) s * σ₀ s * (σ₀ s)ᵀ *
          (_root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) s)ᵀ =
        ∫ s in (0 : ℝ)..(T : ℝ),
          (((1 - p₀ * (T : ℝ)) / (1 - p₀ * s)) ^ 2 * c ^ 2) •
            (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le T.coe_nonneg] at hs
      have hFMs := PaperLib.Matrix.fundamentalMatrix_scalar_closedLoop hT_pos hp₀
        ⟨T.coe_nonneg, le_rfl⟩ hs
      change _root_.Matrix.fundamentalMatrix (fun u ↦ -!![p₀ / (1 - p₀ * u)]) (T : ℝ) s * σ₀ s *
        (σ₀ s)ᵀ *
          (_root_.Matrix.fundamentalMatrix (fun u ↦ -!![p₀ / (1 - p₀ * u)]) (T : ℝ) s)ᵀ = _
      rw [hFMs]
      ext i j; fin_cases i; fin_cases j
      simp only [σ₀, _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
        _root_.Matrix.smul_apply, _root_.Matrix.one_apply_eq, Fin.sum_univ_one,
        _root_.Matrix.of_apply, _root_.Matrix.cons_val', _root_.Matrix.cons_val_fin_one,
        smul_eq_mul, mul_one, sq]
      ring
    rw [hcongr, intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const,
      integral_scalar_closedLoop_sq hT_pos hp₀]
    ext i j; fin_cases i; fin_cases j
    simp only [_root_.Matrix.smul_apply, _root_.Matrix.one_apply_eq, smul_eq_mul, mul_one,
      _root_.Matrix.of_apply, _root_.Matrix.cons_val', _root_.Matrix.cons_val_fin_one]
    ring
  have hcov_eq : _root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) 0 * !![s₀] *
      (_root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) 0)ᵀ +
      ∫ s in (0 : ℝ)..(T : ℝ),
        _root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) s * σ₀ s * (σ₀ s)ᵀ *
          (_root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) s)ᵀ = !![s_T] := by
    rw [hterm1, hint_eq]
    ext i j; fin_cases i; fin_cases j
    simpa [_root_.Matrix.add_apply] using hmap_eq
  obtain ⟨U_opt, X_opt, hU_eq, hU_opt, hX_opt, hmean, hcov, hopt⟩ :=
    covarianceSteering_const_zero_one_one hW_cont
      (isCrossOrthogonalBrownian_subsingleton ℱ W P hW) hX₀ hm₀ hcov₀ hσ_bi hP_ric hcov_eq
  exact ⟨P_ric, U_opt, X_opt, hP_ric, hU_eq, hU_opt, hX_opt, hmean, hcov, hopt⟩

end ScalarCovarianceSteering

/-! ### 2. Arbitrary-Dimension Deterministic Matrix Square-Root Steering -/

section DetConstCovarianceSteering
open scoped MatrixOrder _root_.Matrix.Norms.L2Operator

/-- **Deterministic finite-horizon optimal covariance steering (`σ = 0`, `A = 0, B = 1, R = 1`)**
in arbitrary finite dimension `n`: given `T > 0`, zero-mean `X₀` with symmetric positive definite
covariance `S₀`, and symmetric positive definite target covariance `S_T`, the closed-loop Riccati
feedback built from the matrix square roots $M = S_0^{1/2}$ and $K = (M S_T M)^{1/2}$ steers
`X_opt T` to `(0, S_T)` and minimizes `covarianceSteeringCost P T 1` globally among all
admissible pairs steering to `(0, S_T)`. -/
theorem covarianceSteering_det_const_solvable {Ω n ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} (hT : 0 < T) {X₀ : Ω → (n → ℝ)}
    (hX₀ : ∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    (hm₀ : vecMean P X₀ = 0) {S₀ S_T : Matrix n n ℝ} (hcov₀ : vecCov P X₀ = S₀)
    (hS₀ : S₀.PosDef) (hS_T : S_T.PosDef) :
    ∃ (P_ric : ℝ → Matrix n n ℝ)
      (U_opt : ℝ≥0 → Ω → (n → ℝ))
      (X_opt : ℝ≥0 → Ω → (n → ℝ)),
      _root_.Matrix.IsCovarianceRiccati 0 (1 : ℝ → Matrix n n ℝ) 1 (T : ℝ) P_ric ∧
      (∀ s ω, U_opt s ω = -(P_ric (s : ℝ) *ᵥ X_opt s ω)) ∧
      IsPredictableL2ProcessOn ℱ P T U_opt ∧
      IsLinearItoProcessOn ℱ W P hW T X_opt X₀ 0
        (fun s ω ↦ (1 : Matrix n n ℝ) *ᵥ U_opt s ω) (0 : ℝ → Matrix n ι ℝ) ∧
      vecMean P (X_opt T) = 0 ∧
      vecCov P (X_opt T) = S_T ∧
      ∀ (U : ℝ≥0 → Ω → (n → ℝ)) (X : ℝ≥0 → Ω → (n → ℝ)),
        IsPredictableL2ProcessOn ℱ P T U →
        IsLinearItoProcessOn ℱ W P hW T X X₀ 0
          (fun s ω ↦ (1 : Matrix n n ℝ) *ᵥ U s ω) (0 : ℝ → Matrix n ι ℝ) →
        vecMean P (X T) = 0 →
        vecCov P (X T) = S_T →
        covarianceSteeringCost P T 1 U_opt ≤ covarianceSteeringCost P T 1 U := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  let Φ_T := detConstPhiT S₀ S_T
  let P₀ := detConstP0 (T : ℝ) S₀ S_T
  let P_ric := detConstPric (T : ℝ) S₀ S_T
  obtain ⟨_, hP_ric, hFM, hΦ_cov, _, _⟩ := isCovarianceRiccati_det_const_data hT_pos hS₀ hS_T
  let σ₀ : ℝ → Matrix n ι ℝ := 0
  have hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ₀ (s : ℝ) i j else 0) :=
    fun _ _ ↦ by
      have h0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
        ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩
      simpa only [σ₀, Pi.zero_apply, _root_.Matrix.zero_apply, ite_self] using h0
  have hFM_T : _root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) 0 = Φ_T := by
    rw [hFM (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩]
    dsimp only [P₀, detConstP0]
    rw [smul_smul, mul_inv_cancel₀ hT_pos.ne', one_smul, sub_sub_cancel]
  have hcov_eq : _root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) 0 * S₀ *
      (_root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) 0)ᵀ +
      ∫ s in (0 : ℝ)..(T : ℝ),
        _root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) s * σ₀ s * (σ₀ s)ᵀ *
          (_root_.Matrix.fundamentalMatrix (-P_ric) (T : ℝ) s)ᵀ = S_T := by
    rw [hFM_T]
    simpa only [σ₀, Pi.zero_apply, _root_.Matrix.mul_zero, _root_.Matrix.zero_mul,
      intervalIntegral.integral_zero, add_zero] using hΦ_cov
  obtain ⟨U_opt, X_opt, hU_eq, hU_opt, hX_opt, hmean, hcov, hopt⟩ :=
    covarianceSteering_const_zero_one_one hW_cont hW_orth hX₀ hm₀ hcov₀ hσ_bi hP_ric hcov_eq
  exact ⟨P_ric, U_opt, X_opt, hP_ric, hU_eq, hU_opt, hX_opt, hmean, hcov, hopt⟩

end DetConstCovarianceSteering

/-! ### 3. Cross-Orthogonality of Time-Shifted Multi-Brownian Coordinates -/

section ShiftedMultiWiener

/-- **Cross-orthogonality of time-shifted multi-Brownian coordinates**: for any deterministic
shift `t₀ : ℝ≥0` and finite index type `κ`, the shifted filtration
`s ↦ multiWienerFiltration κ (s + t₀)` and shifted coordinate processes
`W j t ω = multiWienerCoord j (t + t₀) ω - multiWienerCoord j t₀ ω` form a family of continuous
filtered pre-Brownian motions satisfying `IsCrossOrthogonalBrownian` under
`multiWienerMeasure κ`. -/
theorem isCrossOrthogonalBrownian_shifted_multiWiener {κ : Type*} [Fintype κ] (t₀ : ℝ≥0) :
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (MultiWienerSpace κ)) :=
      { seq := fun s ↦ multiWienerFiltration κ (s + t₀)
        mono' := fun _ _ hst ↦ (multiWienerFiltration κ).mono (add_le_add hst le_rfl)
        le' := fun s ↦ (multiWienerFiltration κ).le (s + t₀) }
    let W : κ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
      fun j t ω ↦ multiWienerCoord j (t + t₀) ω - multiWienerCoord j t₀ ω
    ∃ hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) (multiWienerMeasure κ),
      (∀ j ω, Continuous (fun t ↦ W j t ω)) ∧
      IsCrossOrthogonalBrownian ℱ W (multiWienerMeasure κ) hW := by
  intro ℱ W
  let P := multiWienerMeasure κ
  have hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P := fun j ↦ by
    have had : Adapted ℱ (W j) := fun t ↦ by
      have hm1 : Measurable[ℱ t] (fun ω ↦ multiWienerCoord j (t + t₀) ω) :=
        adapted_multiWienerCoord j (t + t₀)
      have hm2 : Measurable[ℱ t] (fun ω ↦ multiWienerCoord j t₀ ω) :=
        (adapted_multiWienerCoord j t₀).mono ((multiWienerFiltration κ).mono le_add_self) le_rfl
      exact hm1.sub hm2
    refine had.isFilteredPreBrownianReal (.of_forall fun ω ↦ by simp [W]) ?_ ?_
    · intro s t hst
      have heq : W j t - W j s = multiWienerCoord j (t + t₀) - multiWienerCoord j (s + t₀) := by
        ext ω; dsimp only [Pi.sub_apply, W]; ring
      rw [heq, show t - s = (t + t₀) - (s + t₀) from (add_tsub_add_eq_tsub_right t t₀ s).symm]
      exact hasLaw_sub_multiWienerCoord j (add_le_add hst le_rfl)
    · intro s t hst
      have heq : W j t - W j s = multiWienerCoord j (t + t₀) - multiWienerCoord j (s + t₀) := by
        ext ω; dsimp only [Pi.sub_apply, W]; ring
      rw [heq]
      exact (isFilteredPreBrownianReal_multiWienerCoord j).indep_sub (add_le_add hst le_rfl)
  have hW_cont : ∀ j ω, Continuous (fun t ↦ W j t ω) := fun j ω ↦
    ((continuous_multiWienerCoord j ω).comp (continuous_id.add continuous_const)).sub
      continuous_const
  refine ⟨hW, hW_cont, isCrossOrthogonalBrownian_iff.mpr fun j₁ j₂ hne H₁ H₂ hH₁ hH₂ t ↦ ?_⟩
  obtain ⟨n₁, τ₁, a₁, C₁, -, hτ₁, ha₁, hb₁, herr₁⟩ := hH₁.exists_seq_simpleHolding_tendsto_eLpNorm
  obtain ⟨n₂, τ₂, a₂, C₂, -, hτ₂, ha₂, hb₂, herr₂⟩ := hH₂.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₁_lp (m i) (hi : i < n₁ m) : MemLp (a₁ m i) 2 P :=
    MemLp.of_bound ((ha₁ m i hi).mono (ℱ.le _)).aestronglyMeasurable (C₁ m)
      (.of_forall fun ω ↦ hb₁ m i hi ω)
  have ha₂_lp (m i) (hi : i < n₂ m) : MemLp (a₂ m i) 2 P :=
    MemLp.of_bound ((ha₂ m i hi).mono (ℱ.le _)).aestronglyMeasurable (C₂ m)
      (.of_forall fun ω ↦ hb₂ m i hi ω)
  have hc₁ : ∀ᵐ ω ∂P, Continuous (fun s ↦ W j₁ s ω) := .of_forall (hW_cont j₁)
  have hc₂ : ∀ᵐ ω ∂P, Continuous (fun s ↦ W j₂ s ω) := .of_forall (hW_cont j₂)
  have ht₁ := (hW j₁).isBrownianItoIntegral_itoIntegral hc₁ hH₁ |>.tendsto_simpleGains
    t n₁ τ₁ a₁ (fun m ↦ (hτ₁ m).monotoneOn) ha₁ ha₁_lp (herr₁ t)
  have ht₂ := (hW j₂).isBrownianItoIntegral_itoIntegral hc₂ hH₂ |>.tendsto_simpleGains
    t n₂ τ₂ a₂ (fun m ↦ (hτ₂ m).monotoneOn) ha₂ ha₂_lp (herr₂ t)
  have hshift_eq (j : κ) (n : ℕ) (τ : ℕ → ℝ≥0) (hτ : MonotoneOn τ (Set.Iic n))
      (a : ℕ → MultiWienerSpace κ → ℝ)
      (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i))
      (ha_lp : ∀ i < n, MemLp (a i) 2 P) :
      ∃ (τ' : ℕ → ℝ≥0) (a' : ℕ → MultiWienerSpace κ → ℝ),
        MonotoneOn τ' (Set.Iic (n + 1)) ∧
        (∀ i < n + 1, StronglyMeasurable[multiWienerFiltration κ (τ' i)] (a' i)) ∧
        (∀ i < n + 1, MemLp (a' i) 2 P) ∧
        simpleGains τ n a (W j) t = simpleGains τ' (n + 1) a' (multiWienerCoord j) (t + t₀) := by
    let τ' : ℕ → ℝ≥0 := fun i ↦ match i with | 0 => 0 | k + 1 => τ k + t₀
    let a' : ℕ → MultiWienerSpace κ → ℝ := fun i ↦ match i with | 0 => 0 | k + 1 => a k
    refine ⟨τ', a', ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases x with _ | x <;> rcases y with _ | y
      · simp [τ']
      · simp [τ']
      · exact (Nat.not_succ_le_zero x hxy).elim
      · exact add_le_add (hτ (Nat.le_of_succ_le_succ hx) (Nat.le_of_succ_le_succ hy)
          (Nat.le_of_succ_le_succ hxy)) le_rfl
    · rintro (_ | k) hk
      · exact stronglyMeasurable_zero
      · exact ha k (Nat.lt_of_succ_lt_succ hk)
    · rintro (_ | k) hk
      · exact MemLp.zero
      · exact ha_lp k (Nat.lt_of_succ_lt_succ hk)
    · ext ω
      simp only [simpleGains_def, Finset.sum_range_succ', a', Pi.zero_apply, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [τ', W]
      rw [min_add_add_right, min_add_add_right]
      ring
  have hzero (m : ℕ) :
      ∫ ω, simpleGains (τ₁ m) (n₁ m) (a₁ m) (W j₁) t ω *
        simpleGains (τ₂ m) (n₂ m) (a₂ m) (W j₂) t ω ∂P = 0 := by
    obtain ⟨τ₁', a₁', hτ₁', ha₁', ha₁_lp', heq₁⟩ :=
      hshift_eq j₁ (n₁ m) (τ₁ m) (hτ₁ m).monotoneOn (a₁ m) (ha₁ m) (ha₁_lp m)
    obtain ⟨τ₂', a₂', hτ₂', ha₂', ha₂_lp', heq₂⟩ :=
      hshift_eq j₂ (n₂ m) (τ₂ m) (hτ₂ m).monotoneOn (a₂ m) (ha₂ m) (ha₂_lp m)
    have hind₁ :=
      ((isFilteredPreBrownianReal_multiWienerCoord (κ := κ) j₁).itoIntegral_simpleHolding_indist
        (.of_forall (continuous_multiWienerCoord j₁)) hτ₁' ha₁' ha₁_lp').ae_eq_eval (t + t₀)
    have hind₂ :=
      ((isFilteredPreBrownianReal_multiWienerCoord (κ := κ) j₂).itoIntegral_simpleHolding_indist
        (.of_forall (continuous_multiWienerCoord j₂)) hτ₂' ha₂' ha₂_lp').ae_eq_eval (t + t₀)
    have hint_eq : (fun ω ↦ simpleGains (τ₁ m) (n₁ m) (a₁ m) (W j₁) t ω *
        simpleGains (τ₂ m) (n₂ m) (a₂ m) (W j₂) t ω) =ᵐ[P]
        fun ω ↦ (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) j₁).itoIntegral
          (simpleHolding τ₁' (n₁ m + 1) a₁') (t + t₀) ω *
        (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) j₂).itoIntegral
          (simpleHolding τ₂' (n₂ m + 1) a₂') (t + t₀) ω := by
      rw [heq₁, heq₂]
      filter_upwards [hind₁, hind₂] with ω h1 h2
      rw [← h1, ← h2]
    rw [integral_congr_ae hint_eq]
    exact isCrossOrthogonalBrownian_iff.mp (isCrossOrthogonalBrownian_multiWienerCoord (κ := κ))
      j₁ j₂ hne _ _ (TauCeti.Finance.brownianIntegrable_simpleHolding ha₁' ha₁_lp')
      (TauCeti.Finance.brownianIntegrable_simpleHolding ha₂' ha₂_lp') (t + t₀)
  have ht_int := integral_mul_tendsto_of_eLpNorm_two
    (fun m ↦ (hW j₁).memLp_simpleGains (hτ₁ m).monotoneOn (ha₁ m) (ha₁_lp m) t)
    (fun m ↦ (hW j₂).memLp_simpleGains (hτ₂ m).monotoneOn (ha₂ m) (ha₂_lp m) t)
    ((hW j₁).memLp_itoIntegral hc₁ hH₁ t) ((hW j₂).memLp_itoIntegral hc₂ hH₂ t) ht₁ ht₂
  simp_rw [hzero] at ht_int
  dsimp only [P] at ht_int
  exact tendsto_nhds_unique ht_int tendsto_const_nhds

end ShiftedMultiWiener

end PaperLib.ProbabilityTheory
end
