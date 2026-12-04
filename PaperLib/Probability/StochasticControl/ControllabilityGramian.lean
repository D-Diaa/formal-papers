module

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Probability.StochasticControl.FundamentalMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Carathéodory Controllability Gramians and Minimum-Norm Steering

This module develops finite-horizon controllability Gramians, Artstein predictor time-shift
identities, and minimum-norm open-loop steering controls for non-autonomous linear systems
$\dot{x}(t) = A(t) x(t) + B(t) u(t)$ whose state and input matrices are Lebesgue strongly
measurable and locally essentially bounded (Carathéodory regularity):

1. **Carathéodory controllability Gramian (`Matrix.caratheodoryGramian`)**:
   $$G(t_0, t_1) = \int_{t_0}^{t_1} \Phi_A(t_1, s)\,B(s)\,B(s)^\top\,\Phi_A(t_1, s)^\top\,ds,$$
   with unconditional symmetry (`Matrix.transpose_caratheodoryGramian`,
   `Matrix.isSymm_caratheodoryGramian`), transition-matrix factorization
   (`Matrix.caratheodoryGramian_eq_mul_integral_mul`), separate endpoint continuity on $[0, T]$
   (`Matrix.continuousOn_caratheodoryGramian_left`,
   `Matrix.continuousOn_caratheodoryGramian_right`), vanishing terminal limit
   (`Matrix.tendsto_caratheodoryGramian_left_self`), and almost-everywhere congruence
   (`Matrix.caratheodoryGramian_congr_Icc`).
2. **Quadratic form, positive semidefiniteness, monotonicity, and invertibility**:
   the quadratic-form integral identity `Matrix.dotProduct_caratheodoryGramian_mulVec`,
   positive semidefiniteness `Matrix.posSemidef_caratheodoryGramian`, Loewner monotonicity in the
   initial time `Matrix.posSemidef_sub_caratheodoryGramian_of_le`, and equivalence between positive
   definiteness and invertibility `Matrix.posDef_caratheodoryGramian_iff_isUnit`.
3. **Predictor / Artstein time-shift Gramian identity**:
   Carathéodory regularity of the predictor input $s \mapsto \Phi_A(s, s + h) B(s + h)$ on
   $[0, T - h]$ and the exact congruence identity `Matrix.caratheodoryGramian_predictorShift`,
   yielding `Matrix.isUnit_caratheodoryGramian_predictorShift_iff` and
   `Matrix.posDef_caratheodoryGramian_predictorShift_iff`.
4. **Deterministic minimum-norm steering (`Matrix.caratheodorySteeringControl`)**:
   Borel and Carathéodory regularity, exact endpoint steering and Carathéodory ODE trajectory
   verification (`Matrix.variationOfConstants_caratheodorySteeringControl`,
   `Matrix.trajectory_caratheodorySteeringControl`), exact quadratic energy identity
   (`Matrix.integral_dotProduct_caratheodorySteeringControl`), and minimum-$L^2$-norm optimality
   (`Matrix.integral_dotProduct_caratheodorySteeringControl_le`).
5. **Autonomous Kalman bridge and non-autonomous `Fin 2` witness**:
   `Matrix.caratheodoryGramian_const_eq_mul_weightedControllabilityGramian_mul`,
   `Matrix.posDef_caratheodoryGramian_const_of_isControllable`,
   `Matrix.isControllable_iff_posDef_caratheodoryGramian_const`, and
   `Matrix.exists_caratheodoryGramian_steering_fin_two_witness`.
-/

public section

open MeasureTheory Filter Set Finset
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### Carathéodory controllability Gramian -/

section GramianDef

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Carathéodory controllability Gramian on $[t_0, t_1]$ for state generator
$A : \mathbb{R} \to \mathbb{R}^{n \times n}$ and input matrix
$B : \mathbb{R} \to \mathbb{R}^{n \times m}$:
$$G(t_0, t_1) = \int_{t_0}^{t_1} \Phi_A(t_1, s)\,B(s)\,B(s)^\top\,\Phi_A(t_1, s)^\top\,ds.$$ -/
noncomputable def caratheodoryGramian
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) : Matrix n n ℝ :=
  ∫ s in t₀..t₁, fundamentalMatrix A t₁ s * B s * (B s)ᵀ * (fundamentalMatrix A t₁ s)ᵀ

/-- Defining integral formula for `Matrix.caratheodoryGramian`. -/
theorem caratheodoryGramian_def
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) :
    caratheodoryGramian A B t₀ t₁ =
      ∫ s in t₀..t₁,
        fundamentalMatrix A t₁ s * B s * (B s)ᵀ * (fundamentalMatrix A t₁ s)ᵀ := by
  rfl

/-- On a degenerate horizon $[t, t]$, `Matrix.caratheodoryGramian` vanishes. -/
@[simp, grind =]
theorem caratheodoryGramian_self
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t : ℝ) :
    caratheodoryGramian A B t t = 0 := by
  simp [caratheodoryGramian]

/-- Under identically zero input matrix $B = 0$, `Matrix.caratheodoryGramian` vanishes. -/
@[simp, grind =]
theorem caratheodoryGramian_zero_input
    (A : ℝ → Matrix n n ℝ) (t₀ t₁ : ℝ) :
    caratheodoryGramian A (0 : ℝ → Matrix n m ℝ) t₀ t₁ = 0 := by
  simp [caratheodoryGramian]

private noncomputable def transposeLinearIsometry : Matrix n n ℝ →ₗᵢ[ℝ] Matrix n n ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
  norm_map' M := by
    change ‖Mᵀ‖ = ‖M‖
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- Transposing `Matrix.caratheodoryGramian` leaves it unchanged. -/
@[simp]
theorem transpose_caratheodoryGramian
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) :
    (caratheodoryGramian A B t₀ t₁)ᵀ = caratheodoryGramian A B t₀ t₁ := by
  change transposeLinearIsometry (caratheodoryGramian A B t₀ t₁) = _
  rw [caratheodoryGramian_def, ← transposeLinearIsometry.intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change (fundamentalMatrix A t₁ s * B s * (B s)ᵀ * (fundamentalMatrix A t₁ s)ᵀ)ᵀ = _
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `Matrix.caratheodoryGramian` is symmetric for arbitrary $A, B$ and endpoints $t_0, t_1$. -/
theorem isSymm_caratheodoryGramian
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) :
    (caratheodoryGramian A B t₀ t₁).IsSymm :=
  transpose_caratheodoryGramian A B t₀ t₁

end GramianDef

/-! ### Private norm, measurability, and continuous linear helpers -/

section Helpers

private lemma continuous_matrix_mul {p q r : Type*} [Fintype q] :
    Continuous fun pair : Matrix p q ℝ × Matrix q r ℝ ↦ pair.1 * pair.2 := by
  refine continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
  change Continuous fun pair : Matrix p q ℝ × Matrix q r ℝ ↦ ∑ j : q, pair.1 i j * pair.2 j k
  fun_prop

private lemma continuous_matrix_transpose {p q : Type*} :
    Continuous fun M : Matrix p q ℝ ↦ Mᵀ := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun M : Matrix p q ℝ ↦ M j i
  fun_prop

private lemma continuous_matrix_mulVec {p q : Type*} [Fintype q] :
    Continuous fun pair : Matrix p q ℝ × (q → ℝ) ↦ pair.1 *ᵥ pair.2 := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun pair : Matrix p q ℝ × (q → ℝ) ↦ ∑ j : q, pair.1 i j * pair.2 j
  fun_prop

private lemma continuous_vec_dotProduct {p : Type*} [Fintype p] :
    Continuous fun pair : (p → ℝ) × (p → ℝ) ↦ pair.1 ⬝ᵥ pair.2 := by
  change Continuous fun pair : (p → ℝ) × (p → ℝ) ↦ ∑ i : p, pair.1 i * pair.2 i
  fun_prop

private lemma l2_opNorm_transpose {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] (M : Matrix p q ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma norm_mulVec_le_card_mul {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) (v : q → ℝ) :
    ‖M *ᵥ v‖ ≤ (Fintype.card q : ℝ) * ‖M‖ * ‖v‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ ?_
  calc ‖(M *ᵥ v) i‖
      ≤ ∑ j : q, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : q, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (Matrix.norm_apply_le_l2_opNorm M i j) (norm_le_pi_norm v j)
          (norm_nonneg _) (norm_nonneg M)
    _ = (Fintype.card q : ℝ) * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma norm_transpose_mulVec_le_card_mul {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (M : Matrix p q ℝ) (v : p → ℝ) :
    ‖Mᵀ *ᵥ v‖ ≤ (Fintype.card p : ℝ) * ‖M‖ * ‖v‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun j ↦ ?_
  calc ‖(Mᵀ *ᵥ v) j‖
      ≤ ∑ i : p, ‖M i j * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : p, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (Matrix.norm_apply_le_l2_opNorm M i j) (norm_le_pi_norm v i)
          (norm_nonneg _) (norm_nonneg M)
    _ = (Fintype.card p : ℝ) * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private noncomputable def conjTransposeCLM {n : Type*} [Fintype n] (P : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toFun X := P * X * Pᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]
  cont := (continuous_matrix_mul.comp
    ((continuous_matrix_mul.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))

private noncomputable def quadFormCLM {n : Type*} [Fintype n] (x : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ where
  toFun M := x ⬝ᵥ (M *ᵥ x)
  map_add' M N := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c M := by simp [Matrix.smul_mulVec, dotProduct_smul]
  cont := continuous_vec_dotProduct.comp
    (continuous_const.prodMk
      (continuous_matrix_mulVec.comp (continuous_id.prodMk continuous_const)))

private noncomputable def evalMulVecCLM {n : Type*} [Fintype n] (w : n → ℝ) :
    Matrix n n ℝ →L[ℝ] (n → ℝ) where
  toFun M := M *ᵥ w
  map_add' M N := Matrix.add_mulVec M N w
  map_smul' c M := Matrix.smul_mulVec c M w
  cont := continuous_matrix_mulVec.comp (continuous_id.prodMk continuous_const)

private noncomputable def dotLeftCLM {n : Type*} [Fintype n] (w : n → ℝ) :
    (n → ℝ) →L[ℝ] ℝ where
  toFun z := w ⬝ᵥ z
  map_add' y z := dotProduct_add w y z
  map_smul' c z := by simp [dotProduct_smul]
  cont := continuous_vec_dotProduct.comp (continuous_const.prodMk continuous_id)

private lemma integrableOn_of_aestronglyMeasurable_ae_bound {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} {a b C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hbound : ∀ᵐ s ∂volume.restrict (Icc a b), ‖f s‖ ≤ C) :
    IntegrableOn f (Icc a b) volume := by
  refine ⟨hf, HasFiniteIntegral.mono' (g := fun _ ↦ max C 0)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).hasFiniteIntegral ?_⟩
  filter_upwards [hbound] with s hs using hs.trans (le_max_left C 0)

private lemma intervalIntegrable_of_integrableOn_Icc {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} {a b s t : ℝ}
    (hint : IntegrableOn f (Icc a b) volume) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable f volume s t := by
  rcases le_total s t with hst | hts
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)))
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hts).mpr
      (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 hs.2)))).symm

private lemma integrableOn_gramianIntegrand {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T r : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (hr : r ∈ Icc 0 T) :
    IntegrableOn
      (fun s ↦ fundamentalMatrix A r s * B s * (B s)ᵀ * (fundamentalMatrix A r s)ᵀ)
      (Icc 0 T) volume := by
  let Φ : ℝ → Matrix n n ℝ := fun s ↦ fundamentalMatrix A r s
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := continuousOn_fundamentalMatrix_right hA hKA hr
  have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Icc 0 T)) :=
    hΦ_cont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨CΦ, hCΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
  have h1 := continuous_matrix_mul.comp_aestronglyMeasurable (hΦ_meas.prodMk hB)
  have h2 := continuous_matrix_transpose.comp_aestronglyMeasurable hB
  have h3 := continuous_matrix_mul.comp_aestronglyMeasurable (h1.prodMk h2)
  have h4 := continuous_matrix_transpose.comp_aestronglyMeasurable hΦ_meas
  have hmeas := continuous_matrix_mul.comp_aestronglyMeasurable (h3.prodMk h4)
  let CΦ' := max CΦ 0; let KB' := max KB 0
  refine integrableOn_of_aestronglyMeasurable_ae_bound hmeas (C := CΦ' * KB' * KB' * CΦ') ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hKB] with s hs hBs
  have hΦs : ‖Φ s‖ ≤ CΦ' := (hCΦ s hs).trans (le_max_left CΦ 0)
  have hBs' : ‖B s‖ ≤ KB' := hBs.trans (le_max_left KB 0)
  have hCΦ_nn : 0 ≤ CΦ' := le_max_right CΦ 0
  have hKB_nn : 0 ≤ KB' := le_max_right KB 0
  calc ‖Φ s * B s * (B s)ᵀ * (Φ s)ᵀ‖
      ≤ ‖Φ s * B s * (B s)ᵀ‖ * ‖(Φ s)ᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Φ s * B s‖ * ‖(B s)ᵀ‖) * ‖(Φ s)ᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((‖Φ s‖ * ‖B s‖) * ‖(B s)ᵀ‖) * ‖(Φ s)ᵀ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖Φ s‖ * ‖B s‖ * ‖B s‖ * ‖Φ s‖ := by simp only [l2_opNorm_transpose, mul_assoc]
    _ ≤ CΦ' * KB' * KB' * CΦ' := by gcongr

private lemma intervalIntegrable_gramianIntegrand {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T r t₀ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (hr : r ∈ Icc 0 T) (ht₀ : t₀ ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) :
    IntervalIntegrable
      (fun s ↦ fundamentalMatrix A r s * B s * (B s)ᵀ * (fundamentalMatrix A r s)ᵀ)
      volume t₀ t₁ :=
  intervalIntegrable_of_integrableOn_Icc (integrableOn_gramianIntegrand hA hKA hB hKB hr) ht₀ ht₁

private lemma posSemidef_mul_transpose {n : Type*} [Fintype n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (P : Matrix n n ℝ) :
    (P * G * Pᵀ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec] at hG ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · calc (P * G * Pᵀ)ᵀ = P * Gᵀ * Pᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = P * G * Pᵀ := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hG.1.eq]
  · rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm, ← Matrix.mulVec_mulVec]
    simpa [star_trivial] using hG.2 (Pᵀ *ᵥ x)

private lemma posDef_mul_transpose_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {G P Q : Matrix n n ℝ} (hG : G.PosDef) (hPQ : P * Q = 1) :
    (P * G * Pᵀ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec] at hG ⊢
  refine ⟨?_, fun x hx ↦ ?_⟩
  · calc (P * G * Pᵀ)ᵀ = P * Gᵀ * Pᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = P * G * Pᵀ := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hG.1.eq]
  · have hPx : Pᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      calc x = (1 : Matrix n n ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (P * Q)ᵀ *ᵥ x := by rw [hPQ, Matrix.transpose_one]
        _ = Qᵀ *ᵥ (Pᵀ *ᵥ x) := by rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm, ← Matrix.mulVec_mulVec]
    simpa [star_trivial] using hG.2 hPx

private lemma posDef_mul_transpose_iff {n : Type*} [Fintype n] [DecidableEq n]
    {G P Q : Matrix n n ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (P * G * Pᵀ).PosDef ↔ G.PosDef := by
  refine ⟨fun hpd ↦ ?_, fun hpd ↦ posDef_mul_transpose_of_mul_eq_one hpd hPQ⟩
  have hconj := posDef_mul_transpose_of_mul_eq_one hpd hQP
  have heq : Q * (P * G * Pᵀ) * Qᵀ = G := by
    calc Q * (P * G * Pᵀ) * Qᵀ = (Q * P) * G * (Q * P)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G := by rw [hQP, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  rwa [heq] at hconj

private lemma quasiMeasurePreserving_add_right_Icc {T h : ℝ} (hh : 0 ≤ h) :
    QuasiMeasurePreserving (fun s : ℝ ↦ s + h)
      (volume.restrict (Icc 0 (T - h))) (volume.restrict (Icc 0 T)) := by
  let φ : ℝ ≃ᵐ ℝ :=
    { toFun := fun s ↦ s + h, invFun := fun u ↦ u + -h
      left_inv := fun s ↦ add_neg_cancel_right s h, right_inv := fun u ↦ neg_add_cancel_right u h
      measurable_toFun := measurable_id.add measurable_const
      measurable_invFun := measurable_id.add measurable_const }
  have hmp : MeasurePreserving φ.symm volume volume :=
    measurePreserving_add_right volume (-h)
  have hmap : Measure.map φ (volume.restrict (Icc 0 (T - h))) = volume.restrict (Icc h T) := by
    refine Measure.ext fun U hU ↦ ?_
    rw [Measure.map_apply φ.measurable hU, Measure.restrict_apply (φ.measurable hU),
      Measure.restrict_apply hU,
      ← hmp.measure_preimage ((φ.measurable hU).inter measurableSet_Icc).nullMeasurableSet]
    congr 1; ext u
    simp only [φ, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk,
      Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc, neg_add_cancel_right]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  refine ⟨φ.measurable.aemeasurable, ?_⟩
  rw [show (fun s : ℝ ↦ s + h) = φ from rfl, hmap]
  exact (Measure.restrict_mono (Icc_subset_Icc_left hh) le_rfl).absolutelyContinuous

private lemma intervalIntegrable_continuousOn_mulVec_local {n : Type*} [Fintype n]
    {Φ : ℝ → Matrix n n ℝ} {f : ℝ → n → ℝ} {a b : ℝ}
    (hΦ : ContinuousOn Φ (uIcc a b)) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ Φ s *ᵥ f s) volume a b := by
  classical
  have heq : (fun s ↦ Φ s *ᵥ f s) =
      ∑ i : n, ∑ j : n, fun s ↦ Φ s i j • Pi.single i (f s j) := by
    ext s i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hΦij : ContinuousOn (fun s ↦ Φ s i j) (uIcc a b) :=
    ((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℝ ↦ N i))
      |>.comp_continuousOn hΦ
  let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
    (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  have hfij : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : n ↦ ℝ) i (f s j)) volume a b :=
    ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
  exact hfij.continuousOn_smul hΦij

private lemma integral_pos_of_pos_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hnn : ∀ u ∈ Icc a b, 0 ≤ f u)
    (hpos : ∀ u ∈ Ioo a b, 0 < f u) :
    0 < ∫ u in a..b, f u := by
  have hint : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  have h0ae : 0 ≤ᵐ[volume.restrict (uIoc a b)] f := by
    rw [Filter.EventuallyLE, uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun u hu ↦ hnn u (Ioc_subset_Icc_self hu)
  have hsupp : Ioo a b ⊆ Function.support f ∩ Ioc a b := fun u hu ↦
    ⟨Function.mem_support.mpr (hpos u hu).ne', Ioo_subset_Ioc_self hu⟩
  have hmpos : 0 < volume (Function.support f ∩ Ioc a b) := by
    have h1 : 0 < volume (Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact h1.trans_le (measure_mono hsupp)
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h0ae hint).mpr ⟨hab, hmpos⟩

end Helpers

/-! ### Factorization, continuity, and vanishing limit -/

section FactorizationAndContinuity

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Transition-matrix factorization of `Matrix.caratheodoryGramian`** on $[0, T]$:
for any intermediate reference time $r \in [0, T]$,
$$G(t_0, t_1) = \Phi_A(t_1, r)
  \left(\int_{t_0}^{t_1} \Phi_A(r, s)\,B(s)\,B(s)^\top\,\Phi_A(r, s)^\top\,ds\right)
  \Phi_A(t_1, r)^\top.$$ -/
theorem caratheodoryGramian_eq_mul_integral_mul [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₀ t₁ r : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (ht₀ : t₀ ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) (hr : r ∈ Icc 0 T) :
    caratheodoryGramian A B t₀ t₁ =
      fundamentalMatrix A t₁ r *
        (∫ s in t₀..t₁,
          fundamentalMatrix A r s * B s * (B s)ᵀ * (fundamentalMatrix A r s)ᵀ) *
        (fundamentalMatrix A t₁ r)ᵀ := by
  have hint := intervalIntegrable_gramianIntegrand hA hKA hB hKB hr ht₀ ht₁
  have hcomm := (conjTransposeCLM (fundamentalMatrix A t₁ r)).intervalIntegral_comp_comm hint
  rw [caratheodoryGramian_def]
  change _ = conjTransposeCLM (fundamentalMatrix A t₁ r) _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs' : s ∈ Icc 0 T := uIcc_subset_Icc ht₀ ht₁ hs
  have hcoc : fundamentalMatrix A t₁ s = fundamentalMatrix A t₁ r * fundamentalMatrix A r s :=
    (fundamentalMatrix_mul_fundamentalMatrix hA hKA hs' hr ht₁).symm
  change _ = fundamentalMatrix A t₁ r *
    (fundamentalMatrix A r s * B s * (B s)ᵀ * (fundamentalMatrix A r s)ᵀ) *
    (fundamentalMatrix A t₁ r)ᵀ
  rw [hcoc]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Continuity of `Matrix.caratheodoryGramian` in the initial time $t_0 \in [0, T]$. -/
theorem continuousOn_caratheodoryGramian_left [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (ht₁ : t₁ ∈ Icc 0 T) :
    ContinuousOn (fun t₀ ↦ caratheodoryGramian A B t₀ t₁) (Icc 0 T) := by
  have hT : 0 ≤ T := ht₁.1.trans ht₁.2
  have hint := intervalIntegrable_gramianIntegrand hA hKA hB hKB ht₁ ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  have hprim : ContinuousOn
      (fun t₀ ↦ ∫ s in t₁..t₀,
        fundamentalMatrix A t₁ s * B s * (B s)ᵀ * (fundamentalMatrix A t₁ s)ᵀ) (Icc 0 T) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hint (by rwa [uIcc_of_le hT])
    rwa [uIcc_of_le hT] at hc
  refine hprim.neg.congr fun t₀ _ ↦ ?_
  rw [caratheodoryGramian_def, Pi.neg_apply, intervalIntegral.integral_symm t₁ t₀]

/-- Continuity of `Matrix.caratheodoryGramian` in the terminal time $t_1 \in [0, T]$. -/
theorem continuousOn_caratheodoryGramian_right [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₀ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (ht₀ : t₀ ∈ Icc 0 T) :
    ContinuousOn (fun t₁ ↦ caratheodoryGramian A B t₀ t₁) (Icc 0 T) := by
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hint := intervalIntegrable_gramianIntegrand hA hKA hB hKB h0 h0 ⟨hT, le_rfl⟩
  have hprim : ContinuousOn
      (fun t₁ ↦ ∫ s in t₀..t₁,
        fundamentalMatrix A 0 s * B s * (B s)ᵀ * (fundamentalMatrix A 0 s)ᵀ) (Icc 0 T) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hint (a := t₀)
      (by rwa [uIcc_of_le hT])
    rwa [uIcc_of_le hT] at hc
  have hΦ : ContinuousOn (fun t₁ ↦ fundamentalMatrix A t₁ 0) (Icc 0 T) :=
    continuousOn_fundamentalMatrix_left hA hKA h0
  have hΦT := continuous_matrix_transpose.comp_continuousOn hΦ
  have hmul1 := continuous_matrix_mul.comp_continuousOn (hΦ.prodMk hprim)
  have hmul2 := continuous_matrix_mul.comp_continuousOn (hmul1.prodMk hΦT)
  exact hmul2.congr fun t₁ ht₁ ↦
    caratheodoryGramian_eq_mul_integral_mul hA hKA hB hKB ht₀ ht₁ h0

/-- As $\tau \to t_1$ within $[0, T]$, the Carathéodory Gramian $G(\tau, t_1)$ converges to $0$. -/
theorem tendsto_caratheodoryGramian_left_self [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (ht₁ : t₁ ∈ Icc 0 T) :
    Filter.Tendsto (fun τ ↦ caratheodoryGramian A B τ t₁)
      (nhdsWithin t₁ (Icc 0 T)) (nhds 0) := by
  have hcont := (continuousOn_caratheodoryGramian_left hA hKA hB hKB ht₁).continuousWithinAt ht₁
  simpa only [caratheodoryGramian_self] using hcont.tendsto

/-- Almost-everywhere congruence of $A$ and $B$ on $[0, T]$ preserves
`Matrix.caratheodoryGramian` for all $t_0, t_1 \in [0, T]$. -/
theorem caratheodoryGramian_congr_Icc
    {A₁ A₂ : ℝ → Matrix n n ℝ} {B₁ B₂ : ℝ → Matrix n m ℝ} {T t₀ t₁ : ℝ}
    (hA₁ : AEStronglyMeasurable A₁ (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA₁ : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A₁ u‖ ≤ KA)
    (hA_eq : ∀ᵐ u ∂volume.restrict (Icc 0 T), A₁ u = A₂ u)
    (hB_eq : ∀ᵐ u ∂volume.restrict (Icc 0 T), B₁ u = B₂ u)
    (ht₀ : t₀ ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) :
    caratheodoryGramian A₁ B₁ t₀ t₁ = caratheodoryGramian A₂ B₂ t₀ t₁ := by
  rw [caratheodoryGramian_def, caratheodoryGramian_def]
  have hle : volume.restrict (uIoc t₀ t₁) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono (Set.uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ ht₁)) le_rfl
  have hB_sub := (ae_restrict_iff' measurableSet_uIoc).mp (ae_mono hle hB_eq)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hB_sub] with s hs hs_mem
  have hs_Icc : s ∈ Icc 0 T := uIcc_subset_Icc ht₀ ht₁ (Set.uIoc_subset_uIcc hs_mem)
  rw [fundamentalMatrix_congr_Icc hA₁ hKA₁ hA_eq hs_Icc ht₁, hs hs_mem]

end FactorizationAndContinuity

/-! ### Quadratic form, positive semidefiniteness, monotonicity, and invertibility -/

section PosDefAndMonotonicity

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Quadratic-form integral identity for `Matrix.caratheodoryGramian`:
$$x \cdot (G(t_0, t_1) x) = \int_{t_0}^{t_1} \|B(s)^\top \Phi_A(t_1, s)^\top x\|_2^2\,ds.$$ -/
theorem dotProduct_caratheodoryGramian_mulVec
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₀ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (ht₀ : t₀ ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) (x : n → ℝ) :
    x ⬝ᵥ (caratheodoryGramian A B t₀ t₁ *ᵥ x) =
      ∫ s in t₀..t₁,
        ((B s)ᵀ *ᵥ ((fundamentalMatrix A t₁ s)ᵀ *ᵥ x)) ⬝ᵥ
          ((B s)ᵀ *ᵥ ((fundamentalMatrix A t₁ s)ᵀ *ᵥ x)) := by
  have hint := intervalIntegrable_gramianIntegrand hA hKA hB hKB ht₁ ht₀ ht₁
  have hcomm := (quadFormCLM x).intervalIntegral_comp_comm hint
  change quadFormCLM x (caratheodoryGramian A B t₀ t₁) = _
  rw [caratheodoryGramian_def, ← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change x ⬝ᵥ ((fundamentalMatrix A t₁ s * B s * (B s)ᵀ * (fundamentalMatrix A t₁ s)ᵀ) *ᵥ x) = _
  rw [Matrix.mul_assoc (fundamentalMatrix A t₁ s * B s) (B s)ᵀ (fundamentalMatrix A t₁ s)ᵀ,
    ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm,
    Matrix.transpose_mul, ← Matrix.mulVec_mulVec]

/-- When $t_0 \le t_1$ in $[0, T]$, `Matrix.caratheodoryGramian A B t₀ t₁` is positive
semidefinite. -/
theorem posSemidef_caratheodoryGramian
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₀ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (ht₀ : t₀ ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) (hle : t₀ ≤ t₁) :
    (caratheodoryGramian A B t₀ t₁).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isSymm_caratheodoryGramian A B t₀ t₁, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_caratheodoryGramian_mulVec hA hKA hB hKB ht₀ ht₁ x]
  exact intervalIntegral.integral_nonneg hle fun _ _ ↦ dotProduct_self_nonneg _

/-- Loewner monotonicity of `Matrix.caratheodoryGramian` in the initial time: for
$0 \le \tau_1 \le \tau_2 \le t_1 \le T$, the difference
$G(\tau_1, t_1) - G(\tau_2, t_1)$ is positive semidefinite. -/
theorem posSemidef_sub_caratheodoryGramian_of_le
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T τ₁ τ₂ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (h0τ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂t₁ : τ₂ ≤ t₁) (ht₁T : t₁ ≤ T) :
    (caratheodoryGramian A B τ₁ t₁ - caratheodoryGramian A B τ₂ t₁).PosSemidef := by
  have hτ₁ : τ₁ ∈ Icc 0 T := ⟨h0τ₁, (hτ₁₂.trans hτ₂t₁).trans ht₁T⟩
  have hτ₂ : τ₂ ∈ Icc 0 T := ⟨h0τ₁.trans hτ₁₂, hτ₂t₁.trans ht₁T⟩
  have ht₁ : t₁ ∈ Icc 0 T := ⟨(h0τ₁.trans hτ₁₂).trans hτ₂t₁, ht₁T⟩
  have hint₁ := intervalIntegrable_gramianIntegrand hA hKA hB hKB ht₁ hτ₁ hτ₂
  have hint₂ := intervalIntegrable_gramianIntegrand hA hKA hB hKB ht₁ hτ₂ ht₁
  have hsub : caratheodoryGramian A B τ₁ t₁ - caratheodoryGramian A B τ₂ t₁ =
      fundamentalMatrix A t₁ τ₂ * caratheodoryGramian A B τ₁ τ₂ *
        (fundamentalMatrix A t₁ τ₂)ᵀ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
    have hsplit : caratheodoryGramian A B τ₁ t₁ - caratheodoryGramian A B τ₂ t₁ =
        ∫ s in τ₁..τ₂,
          fundamentalMatrix A t₁ s * B s * (B s)ᵀ * (fundamentalMatrix A t₁ s)ᵀ := by
      rw [caratheodoryGramian_def A B τ₁ t₁, caratheodoryGramian_def A B τ₂ t₁, ← hadj,
        add_sub_cancel_right]
    have hint_τ₂ := intervalIntegrable_gramianIntegrand hA hKA hB hKB hτ₂ hτ₁ hτ₂
    have hcomm := (conjTransposeCLM (fundamentalMatrix A t₁ τ₂)).intervalIntegral_comp_comm hint_τ₂
    rw [hsplit, caratheodoryGramian_def A B τ₁ τ₂]
    change _ = conjTransposeCLM (fundamentalMatrix A t₁ τ₂) _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc 0 T := uIcc_subset_Icc hτ₁ hτ₂ hs
    have hcoc : fundamentalMatrix A t₁ s =
        fundamentalMatrix A t₁ τ₂ * fundamentalMatrix A τ₂ s :=
      (fundamentalMatrix_mul_fundamentalMatrix hA hKA hs' hτ₂ ht₁).symm
    change _ = fundamentalMatrix A t₁ τ₂ *
      (fundamentalMatrix A τ₂ s * B s * (B s)ᵀ * (fundamentalMatrix A τ₂ s)ᵀ) *
      (fundamentalMatrix A t₁ τ₂)ᵀ
    rw [hcoc]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hsub]
  exact posSemidef_mul_transpose (posSemidef_caratheodoryGramian hA hKA hB hKB hτ₁ hτ₂ hτ₁₂) _

/-- For $t_0 \le t_1$ in $[0, T]$, `Matrix.caratheodoryGramian A B t₀ t₁` is positive definite if
and only if it is invertible (`IsUnit`). -/
theorem posDef_caratheodoryGramian_iff_isUnit
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₀ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (ht₀ : t₀ ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) (hle : t₀ ≤ t₁) :
    (caratheodoryGramian A B t₀ t₁).PosDef ↔ IsUnit (caratheodoryGramian A B t₀ t₁) := by
  refine ⟨PosDef.isUnit, fun hu ↦ ?_⟩
  let G := caratheodoryGramian A B t₀ t₁
  have hpsd : G.PosSemidef := posSemidef_caratheodoryGramian hA hKA hB hKB ht₀ ht₁ hle
  have hsymm : G.IsSymm := isSymm_caratheodoryGramian A B t₀ t₁
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun hzero ↦ hx ?_
  let y := G *ᵥ x
  have hGx : y = 0 := by
    have hx0 : x ⬝ᵥ y = 0 := by simpa [star_trivial, y] using hzero.symm
    have hyG : 0 ≤ y ⬝ᵥ (G *ᵥ y) := by simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
    let c := (y ⬝ᵥ y) / (y ⬝ᵥ (G *ᵥ y) + 1)
    have hc_nn : 0 ≤ (x - c • y) ⬝ᵥ (G *ᵥ (x - c • y)) := by
      simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (x - c • y)
    have hxGy : x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ y := by
      rw [← Matrix.dotProduct_transpose_mulVec, hsymm.eq]
    have hexp : (x - c • y) ⬝ᵥ (G *ᵥ (x - c • y)) =
        -(2 * c * (y ⬝ᵥ y)) + c ^ 2 * (y ⬝ᵥ (G *ᵥ y)) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [show x ⬝ᵥ (G *ᵥ x) = 0 from hx0, hxGy]
      dsimp only [y]
      ring
    rw [hexp] at hc_nn
    have hden_pos : 0 < y ⬝ᵥ (G *ᵥ y) + 1 := by linarith
    have hmul : 0 ≤ ((x - c • y) ⬝ᵥ (G *ᵥ (x - c • y))) * (y ⬝ᵥ (G *ᵥ y) + 1) ^ 2 := by
      rw [hexp]; exact mul_nonneg hc_nn (sq_nonneg _)
    have hident : (-(2 * c * (y ⬝ᵥ y)) + c ^ 2 * (y ⬝ᵥ (G *ᵥ y))) * (y ⬝ᵥ (G *ᵥ y) + 1) ^ 2 =
        -(y ⬝ᵥ y) ^ 2 * (y ⬝ᵥ (G *ᵥ y) + 2) := by
      dsimp [c]; field_simp [hden_pos.ne']; ring
    rw [hexp, hident] at hmul
    have hyy_le : (y ⬝ᵥ y) ^ 2 ≤ 0 := by nlinarith
    have hyy0 : y ⬝ᵥ y = 0 := by nlinarith [sq_nonneg (y ⬝ᵥ y)]
    exact dotProduct_self_eq_zero.mp hyy0
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hu
  calc x = (G⁻¹ * G) *ᵥ x := by rw [Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec]
    _ = G⁻¹ *ᵥ y := (Matrix.mulVec_mulVec x G⁻¹ G).symm
    _ = 0 := by rw [hGx, Matrix.mulVec_zero]

end PosDefAndMonotonicity

/-! ### Predictor / Artstein time-shift Gramian identity -/

section PredictorShift

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Carathéodory strong measurability of the predictor-shifted input matrix
$s \mapsto \Phi_A(s, s + h)\,B(s + h)$ on $[0, T - h]$. -/
theorem aestronglyMeasurable_fundamentalMatrix_mul_shift
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T h : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    (hh : 0 ≤ h) :
    AEStronglyMeasurable (fun s ↦ fundamentalMatrix A s (s + h) * B (s + h))
      (volume.restrict (Icc 0 (T - h))) := by
  have hpair : ContinuousOn (fun s : ℝ ↦ (s, s + h)) (Icc 0 (T - h)) :=
    (continuous_id.prodMk (continuous_id.add continuous_const)).continuousOn
  have hΦ_cont : ContinuousOn (fun s ↦ fundamentalMatrix A s (s + h)) (Icc 0 (T - h)) :=
    (continuousOn_fundamentalMatrix hA hKA).comp hpair fun s hs ↦
      ⟨⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hΦ_meas : AEStronglyMeasurable (fun s ↦ fundamentalMatrix A s (s + h))
      (volume.restrict (Icc 0 (T - h))) :=
    hΦ_cont.aestronglyMeasurable measurableSet_Icc
  have hB_meas := hB.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_right_Icc hh)
  exact continuous_matrix_mul.comp_aestronglyMeasurable (hΦ_meas.prodMk hB_meas)

/-- Essential boundedness of the predictor-shifted input matrix
$s \mapsto \Phi_A(s, s + h)\,B(s + h)$ on $[0, T - h]$. -/
theorem exists_ae_norm_fundamentalMatrix_mul_shift_le [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T h : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (hh : 0 ≤ h) :
    ∃ K_pred : ℝ, 0 ≤ K_pred ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 (T - h)),
        ‖fundamentalMatrix A s (s + h) * B (s + h)‖ ≤ K_pred := by
  have hpair : ContinuousOn (fun s : ℝ ↦ (s, s + h)) (Icc 0 (T - h)) :=
    (continuous_id.prodMk (continuous_id.add continuous_const)).continuousOn
  have hΦ_cont : ContinuousOn (fun s ↦ fundamentalMatrix A s (s + h)) (Icc 0 (T - h)) :=
    (continuousOn_fundamentalMatrix hA hKA).comp hpair fun s hs ↦
      ⟨⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  obtain ⟨CΦ, hCΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
  let CΦ' := max CΦ 0; let KB' := max KB 0
  refine ⟨CΦ' * KB', mul_nonneg (le_max_right CΦ 0) (le_max_right KB 0), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (quasiMeasurePreserving_add_right_Icc (T := T) hh).ae hKB] with s hs hBs
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul ((hCΦ s hs).trans (le_max_left CΦ 0)) (hBs.trans (le_max_left KB 0))
      (norm_nonneg _) (le_max_right CΦ 0))

/-- **Predictor / Artstein time-shift Gramian identity**: for $0 \le h$, $0 \le \tau \le t_1$, and
$t_1 + h \le T$,
$$G_{A, B_{\mathrm{pred}}}(\tau, t_1)
  = \Phi_A(t_1, t_1 + h)\,G_{A, B}(\tau + h, t_1 + h)\,\Phi_A(t_1, t_1 + h)^\top,$$
where $B_{\mathrm{pred}}(s) = \Phi_A(s, s + h)\,B(s + h)$. -/
theorem caratheodoryGramian_predictorShift [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T h τ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (hh : 0 ≤ h) (h0τ : 0 ≤ τ) (hτt₁ : τ ≤ t₁) (ht₁h : t₁ + h ≤ T) :
    caratheodoryGramian A (fun s ↦ fundamentalMatrix A s (s + h) * B (s + h)) τ t₁ =
      fundamentalMatrix A t₁ (t₁ + h) *
        caratheodoryGramian A B (τ + h) (t₁ + h) *
        (fundamentalMatrix A t₁ (t₁ + h))ᵀ := by
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨h0τ.trans hτt₁, by linarith⟩
  have ht₁h_mem : t₁ + h ∈ Icc 0 T := ⟨by linarith, ht₁h⟩
  have hτh_mem : τ + h ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have hint_shift := intervalIntegrable_gramianIntegrand hA hKA hB hKB ht₁h_mem hτh_mem ht₁h_mem
  let P := fundamentalMatrix A t₁ (t₁ + h)
  have hcomm := (conjTransposeCLM P).intervalIntegral_comp_comm hint_shift
  rw [caratheodoryGramian_def, caratheodoryGramian_def]
  change _ = conjTransposeCLM P _
  rw [← hcomm,
    ← intervalIntegral.integral_comp_add_right
      (fun u ↦ conjTransposeCLM P
        (fundamentalMatrix A (t₁ + h) u * B u * (B u)ᵀ * (fundamentalMatrix A (t₁ + h) u)ᵀ)) h]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hτt₁] at hs
  have hs_mem : s ∈ Icc 0 T := ⟨h0τ.trans hs.1, by linarith [hs.2]⟩
  have hsh_mem : s + h ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 := fundamentalMatrix_mul_fundamentalMatrix hA hKA hsh_mem hs_mem ht₁_mem
  have h2 := fundamentalMatrix_mul_fundamentalMatrix hA hKA hsh_mem ht₁h_mem ht₁_mem
  have hprod : fundamentalMatrix A t₁ s * (fundamentalMatrix A s (s + h) * B (s + h)) =
      P * fundamentalMatrix A (t₁ + h) (s + h) * B (s + h) := by
    rw [← Matrix.mul_assoc, h1, ← h2]
  have htr : (fundamentalMatrix A s (s + h) * B (s + h))ᵀ * (fundamentalMatrix A t₁ s)ᵀ =
      (B (s + h))ᵀ * (fundamentalMatrix A (t₁ + h) (s + h))ᵀ * Pᵀ := by
    rw [← Matrix.transpose_mul, hprod]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  change fundamentalMatrix A t₁ s * (fundamentalMatrix A s (s + h) * B (s + h)) *
      (fundamentalMatrix A s (s + h) * B (s + h))ᵀ * (fundamentalMatrix A t₁ s)ᵀ =
    P * (fundamentalMatrix A (t₁ + h) (s + h) * B (s + h) * (B (s + h))ᵀ *
      (fundamentalMatrix A (t₁ + h) (s + h))ᵀ) * Pᵀ
  rw [Matrix.mul_assoc (fundamentalMatrix A t₁ s * (fundamentalMatrix A s (s + h) * B (s + h))),
    hprod, htr]
  simp only [Matrix.mul_assoc]

/-- Invertibility equivalence between the predictor-shifted Gramian on $[\tau, t_1]$ and the
original Carathéodory Gramian on $[\tau + h, t_1 + h]$. -/
theorem isUnit_caratheodoryGramian_predictorShift_iff [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T h τ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (hh : 0 ≤ h) (h0τ : 0 ≤ τ) (hτt₁ : τ ≤ t₁) (ht₁h : t₁ + h ≤ T) :
    IsUnit (caratheodoryGramian A (fun s ↦ fundamentalMatrix A s (s + h) * B (s + h)) τ t₁) ↔
      IsUnit (caratheodoryGramian A B (τ + h) (t₁ + h)) := by
  rw [caratheodoryGramian_predictorShift hA hKA hB hKB hh h0τ hτt₁ ht₁h]
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨h0τ.trans hτt₁, by linarith⟩
  have ht₁h_mem : t₁ + h ∈ Icc 0 T := ⟨by linarith, ht₁h⟩
  have hP : (fundamentalMatrix A t₁ (t₁ + h)).det ≠ 0 := isUnit_iff_ne_zero.mp <|
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fundamentalMatrix hA hKA ht₁h_mem ht₁_mem)
  simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose,
    isUnit_iff_ne_zero, mul_ne_zero_iff]
  exact ⟨fun ⟨⟨_, hG⟩, _⟩ ↦ hG, fun hG ↦ ⟨⟨hP, hG⟩, hP⟩⟩

/-- Positive-definiteness equivalence between the predictor-shifted Gramian on $[\tau, t_1]$ and
the original Carathéodory Gramian on $[\tau + h, t_1 + h]$. -/
theorem posDef_caratheodoryGramian_predictorShift_iff [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T h τ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (hh : 0 ≤ h) (h0τ : 0 ≤ τ) (hτt₁ : τ ≤ t₁) (ht₁h : t₁ + h ≤ T) :
    (caratheodoryGramian A (fun s ↦ fundamentalMatrix A s (s + h) * B (s + h)) τ t₁).PosDef ↔
      (caratheodoryGramian A B (τ + h) (t₁ + h)).PosDef := by
  rw [caratheodoryGramian_predictorShift hA hKA hB hKB hh h0τ hτt₁ ht₁h]
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨h0τ.trans hτt₁, by linarith⟩
  have ht₁h_mem : t₁ + h ∈ Icc 0 T := ⟨by linarith, ht₁h⟩
  have hPQ : fundamentalMatrix A t₁ (t₁ + h) * fundamentalMatrix A (t₁ + h) t₁ = 1 := by
    rw [fundamentalMatrix_mul_fundamentalMatrix hA hKA ht₁_mem ht₁h_mem ht₁_mem,
      fundamentalMatrix_self]
  have hQP : fundamentalMatrix A (t₁ + h) t₁ * fundamentalMatrix A t₁ (t₁ + h) = 1 := by
    rw [fundamentalMatrix_mul_fundamentalMatrix hA hKA ht₁h_mem ht₁_mem ht₁h_mem,
      fundamentalMatrix_self]
  exact posDef_mul_transpose_iff hPQ hQP

end PredictorShift

/-! ### Deterministic minimum-norm steering control -/

section SteeringControl

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Deterministic minimum-$L^2$-norm open-loop steering control on $[t_0, t_1]$ transferring initial
state $x_0$ at time $t_0$ to target state $x_1$ at time $t_1$ (extended by $0$ outside
$[t_0, t_1]$):
$$u(t) = \mathbf{1}_{[t_0, t_1]}(t)\,B(t)^\top\,\Phi_A(t_1, t)^\top\,
  G(t_0, t_1)^{-1}\bigl(x_1 - \Phi_A(t_1, t_0) x_0\bigr).$$ -/
noncomputable def caratheodorySteeringControl
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : n → ℝ) (t : ℝ) : m → ℝ :=
  if t ∈ Icc t₀ t₁ then
    (B t)ᵀ *ᵥ ((fundamentalMatrix A t₁ t)ᵀ *ᵥ
      ((caratheodoryGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀)))
  else 0

/-- Defining formula for `Matrix.caratheodorySteeringControl`. -/
theorem caratheodorySteeringControl_def
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : n → ℝ) (t : ℝ) :
    caratheodorySteeringControl A B t₀ t₁ x₀ x₁ t =
      if t ∈ Icc t₀ t₁ then
        (B t)ᵀ *ᵥ ((fundamentalMatrix A t₁ t)ᵀ *ᵥ
          ((caratheodoryGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀)))
      else 0 := by
  rfl

/-- Evaluation of `Matrix.caratheodorySteeringControl` inside the active interval $[t_0, t_1]$. -/
theorem caratheodorySteeringControl_of_mem_Icc
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) {t₀ t₁ t : ℝ} (x₀ x₁ : n → ℝ)
    (ht : t ∈ Icc t₀ t₁) :
    caratheodorySteeringControl A B t₀ t₁ x₀ x₁ t =
      (B t)ᵀ *ᵥ ((fundamentalMatrix A t₁ t)ᵀ *ᵥ
        ((caratheodoryGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀))) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Outside $[t_0, t_1]$, `Matrix.caratheodorySteeringControl` vanishes. -/
theorem caratheodorySteeringControl_of_notMem_Icc
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) {t₀ t₁ t : ℝ} (x₀ x₁ : n → ℝ)
    (ht : t ∉ Icc t₀ t₁) :
    caratheodorySteeringControl A B t₀ t₁ x₀ x₁ t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Under identically zero input matrix $B = 0$, `Matrix.caratheodorySteeringControl` vanishes. -/
@[simp, grind =]
theorem caratheodorySteeringControl_zero_input
    (A : ℝ → Matrix n n ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : n → ℝ) (t : ℝ) :
    caratheodorySteeringControl A (0 : ℝ → Matrix n m ℝ) t₀ t₁ x₀ x₁ t = 0 := by
  simp [caratheodorySteeringControl]

/-- **Borel strong measurability** of `Matrix.caratheodorySteeringControl` on $\mathbb{R}$ whenever
$\mathbf{1}_{[0, T]} B$ is Borel strongly measurable and $0 \le t_0 \le t_1 \le T$. -/
theorem stronglyMeasurable_caratheodorySteeringControl
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₀ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : StronglyMeasurable ((Icc 0 T).indicator B))
    (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (x₀ x₁ : n → ℝ) :
    StronglyMeasurable (caratheodorySteeringControl A B t₀ t₁ x₀ x₁) := by
  have hT : 0 ≤ T := (ht₀.trans hle).trans ht₁
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₀.trans hle, ht₁⟩
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 T := fun s ↦
    ⟨le_max_left 0 _, max_le hT (min_le_left T s)⟩
  have hΦ_clamp : Continuous fun s ↦ fundamentalMatrix A t₁ (clamp s) :=
    (continuousOn_fundamentalMatrix_right hA hKA ht₁_mem).comp_continuous hclamp_cont hclamp_mem
  let w : n → ℝ := (caratheodoryGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀)
  have hw_cont : Continuous fun s : ℝ ↦ (fundamentalMatrix A t₁ (clamp s))ᵀ *ᵥ w :=
    continuous_matrix_mulVec.comp
      ((continuous_matrix_transpose.comp hΦ_clamp).prodMk continuous_const)
  have hBT := continuous_matrix_transpose.comp_stronglyMeasurable hB
  have hraw := continuous_matrix_mulVec.comp_stronglyMeasurable
    (hBT.prodMk hw_cont.stronglyMeasurable)
  have heq : caratheodorySteeringControl A B t₀ t₁ x₀ x₁ =
      (Icc t₀ t₁).indicator fun s ↦
        ((Icc 0 T).indicator B s)ᵀ *ᵥ ((fundamentalMatrix A t₁ (clamp s))ᵀ *ᵥ w) := by
    ext s i
    by_cases hs : s ∈ Icc t₀ t₁
    · have hs0T : s ∈ Icc 0 T := ⟨ht₀.trans hs.1, hs.2.trans ht₁⟩
      have hcs : clamp s = s := by
        dsimp [clamp]; rw [min_eq_right hs0T.2, max_eq_right hs0T.1]
      simp [caratheodorySteeringControl, hs, hs0T, hcs, w]
    · simp [caratheodorySteeringControl, hs]
  rw [heq]; exact hraw.indicator measurableSet_Icc

/-- Carathéodory strong measurability of `Matrix.caratheodorySteeringControl` on $[0, T]$. -/
theorem aestronglyMeasurable_caratheodorySteeringControl
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    (t₀ : ℝ) (ht₁ : t₁ ∈ Icc 0 T) (x₀ x₁ : n → ℝ) :
    AEStronglyMeasurable (caratheodorySteeringControl A B t₀ t₁ x₀ x₁)
      (volume.restrict (Icc 0 T)) := by
  let w : n → ℝ := (caratheodoryGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀)
  have hΦ_cont : ContinuousOn (fun s ↦ (fundamentalMatrix A t₁ s)ᵀ *ᵥ w) (Icc 0 T) :=
    continuous_matrix_mulVec.comp_continuousOn
      ((continuous_matrix_transpose.comp_continuousOn
        (continuousOn_fundamentalMatrix_right hA hKA ht₁)).prodMk continuousOn_const)
  have hBT := continuous_matrix_transpose.comp_aestronglyMeasurable hB
  have hbase := continuous_matrix_mulVec.comp_aestronglyMeasurable
    (hBT.prodMk (hΦ_cont.aestronglyMeasurable measurableSet_Icc))
  have heq : caratheodorySteeringControl A B t₀ t₁ x₀ x₁ =
      (Icc t₀ t₁).indicator fun s ↦ (B s)ᵀ *ᵥ ((fundamentalMatrix A t₁ s)ᵀ *ᵥ w) := by
    ext s i; by_cases hs : s ∈ Icc t₀ t₁ <;> simp [caratheodorySteeringControl, hs, w]
  rw [heq]; exact hbase.indicator measurableSet_Icc

/-- Essential boundedness of `Matrix.caratheodorySteeringControl` on $[0, T]$. -/
theorem exists_ae_norm_caratheodorySteeringControl_le [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (t₀ : ℝ) (ht₁ : t₁ ∈ Icc 0 T) (x₀ x₁ : n → ℝ) :
    ∃ Ku : ℝ, 0 ≤ Ku ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 T),
        ‖caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s‖ ≤ Ku := by
  let w : n → ℝ := (caratheodoryGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀)
  obtain ⟨CΦ, hCΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_fundamentalMatrix_right hA hKA ht₁)
  let CΦ' := max CΦ 0; let KB' := max KB 0
  let Ku := (Fintype.card n : ℝ) * KB' * ((Fintype.card n : ℝ) * CΦ' * ‖w‖)
  have hKu_nn : 0 ≤ Ku := by
    dsimp [Ku]
    have h1 : 0 ≤ CΦ' := le_max_right CΦ 0
    have h2 : 0 ≤ KB' := le_max_right KB 0
    positivity
  refine ⟨Ku, hKu_nn, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hKB] with s hs hBs
  by_cases hmem : s ∈ Icc t₀ t₁
  · rw [caratheodorySteeringControl_of_mem_Icc A B x₀ x₁ hmem]
    have hΦs : ‖fundamentalMatrix A t₁ s‖ ≤ CΦ' := (hCΦ s hs).trans (le_max_left CΦ 0)
    have hBs' : ‖B s‖ ≤ KB' := hBs.trans (le_max_left KB 0)
    have hCΦ_nn : 0 ≤ CΦ' := le_max_right CΦ 0
    have hKB_nn : 0 ≤ KB' := le_max_right KB 0
    have hw1 : ‖(fundamentalMatrix A t₁ s)ᵀ *ᵥ w‖ ≤ (Fintype.card n : ℝ) * CΦ' * ‖w‖ :=
      (norm_transpose_mulVec_le_card_mul (fundamentalMatrix A t₁ s) w).trans (by gcongr)
    calc ‖(B s)ᵀ *ᵥ ((fundamentalMatrix A t₁ s)ᵀ *ᵥ w)‖
        ≤ (Fintype.card n : ℝ) * ‖B s‖ * ‖(fundamentalMatrix A t₁ s)ᵀ *ᵥ w‖ :=
          norm_transpose_mulVec_le_card_mul (B s) _
      _ ≤ Ku := by dsimp [Ku]; gcongr
  · rw [caratheodorySteeringControl_of_notMem_Icc A B x₀ x₁ hmem, norm_zero]; exact hKu_nn

/-- Interval integrability of the controlled forcing
$s \mapsto B(s) u(s)$ on $[0, T]$ for `Matrix.caratheodorySteeringControl`. -/
theorem intervalIntegrable_mulVec_caratheodorySteeringControl [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (t₀ : ℝ) (ht₁ : t₁ ∈ Icc 0 T) (x₀ x₁ : n → ℝ) :
    IntervalIntegrable
      (fun s ↦ B s *ᵥ caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s) volume 0 T := by
  have hT : 0 ≤ T := ht₁.1.trans ht₁.2
  have hu_meas := aestronglyMeasurable_caratheodorySteeringControl hA hKA hB t₀ ht₁ x₀ x₁
  obtain ⟨Ku, _, hKu⟩ := exists_ae_norm_caratheodorySteeringControl_le hA hKA hKB t₀ ht₁ x₀ x₁
  have hmeas := continuous_matrix_mulVec.comp_aestronglyMeasurable (hB.prodMk hu_meas)
  let KB' := max KB 0
  have hint : IntegrableOn
      (fun s ↦ B s *ᵥ caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s) (Icc 0 T) volume := by
    refine integrableOn_of_aestronglyMeasurable_ae_bound hmeas
      (C := (Fintype.card m : ℝ) * KB' * Ku) ?_
    filter_upwards [hKB, hKu] with s hBs hus
    have hBs' : ‖B s‖ ≤ KB' := hBs.trans (le_max_left KB 0)
    have hKB_nn : 0 ≤ KB' := le_max_right KB 0
    exact (norm_mulVec_le_card_mul (B s) _).trans (by gcongr)
  exact intervalIntegrable_of_integrableOn_Icc hint ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩

/-- **Exact endpoint steering via `Matrix.caratheodorySteeringControl`**:
whenever $0 \le t_0 \le t_1 \le T$ and `Matrix.caratheodoryGramian A B t₀ t₁` is invertible,
$$\Phi_A(t_1, t_0) x_0
  + \int_{t_0}^{t_1} \Phi_A(t_1, s)\,B(s)\,u(s)\,ds = x_1.$$ -/
theorem variationOfConstants_caratheodorySteeringControl [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₀ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) (ht₁ : t₁ ≤ T)
    (hG : IsUnit (caratheodoryGramian A B t₀ t₁)) (x₀ x₁ : n → ℝ) :
    fundamentalMatrix A t₁ t₀ *ᵥ x₀ +
      ∫ s in t₀..t₁,
        fundamentalMatrix A t₁ s *ᵥ
          (B s *ᵥ caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s) = x₁ := by
  have ht₀_mem : t₀ ∈ Icc 0 T := ⟨ht₀, hle.trans ht₁⟩
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₀.trans hle, ht₁⟩
  let G := caratheodoryGramian A B t₀ t₁
  let δ := x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀
  let w := G⁻¹ *ᵥ δ
  have hint := intervalIntegrable_gramianIntegrand hA hKA hB hKB ht₁_mem ht₀_mem ht₁_mem
  have hcomm := (evalMulVecCLM w).intervalIntegral_comp_comm hint
  have hcongr :
      (∫ s in t₀..t₁,
        fundamentalMatrix A t₁ s *ᵥ
          (B s *ᵥ caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s)) =
      ∫ s in t₀..t₁,
        evalMulVecCLM w
          (fundamentalMatrix A t₁ s * B s * (B s)ᵀ * (fundamentalMatrix A t₁ s)ᵀ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hle] at hs
    rw [caratheodorySteeringControl_of_mem_Icc A B x₀ x₁ hs]
    change fundamentalMatrix A t₁ s *ᵥ (B s *ᵥ ((B s)ᵀ *ᵥ ((fundamentalMatrix A t₁ s)ᵀ *ᵥ w))) =
      (fundamentalMatrix A t₁ s * B s * (B s)ᵀ * (fundamentalMatrix A t₁ s)ᵀ) *ᵥ w
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  rw [hcongr, hcomm, ← caratheodoryGramian_def]
  change fundamentalMatrix A t₁ t₀ *ᵥ x₀ + G *ᵥ (G⁻¹ *ᵥ δ) = x₁
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]
  exact add_sub_cancel _ _

/-- **Controlled Carathéodory trajectory under `Matrix.caratheodorySteeringControl`**:
the variation-of-constants curve
$x(t) = \Phi_A(t, t_0) x_0 + \int_{t_0}^t \Phi_A(t, s) B(s) u(s)\,ds$ is continuous on $[0, T]$,
satisfies $x(t_0) = x_0$ and $x(t_1) = x_1$, and solves the Carathéodory integral equation
$x(t) = x(t_0) + \int_{t_0}^t (A(s) x(s) + B(s) u(s))\,ds$ for every $t \in [0, T]$. -/
theorem trajectory_caratheodorySteeringControl [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₀ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) (ht₁ : t₁ ≤ T)
    (hG : IsUnit (caratheodoryGramian A B t₀ t₁)) (x₀ x₁ : n → ℝ) :
    let u := caratheodorySteeringControl A B t₀ t₁ x₀ x₁
    let x : ℝ → n → ℝ := fun t ↦
      fundamentalMatrix A t t₀ *ᵥ x₀ +
        ∫ s in t₀..t, fundamentalMatrix A t s *ᵥ (B s *ᵥ u s)
    ContinuousOn x (Icc 0 T) ∧
      x t₀ = x₀ ∧
      x t₁ = x₁ ∧
      ∀ t ∈ Icc 0 T, x t = x t₀ + ∫ s in t₀..t, A s *ᵥ x s + B s *ᵥ u s := by
  intro u x
  have ht₀_mem : t₀ ∈ Icc 0 T := ⟨ht₀, hle.trans ht₁⟩
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₀.trans hle, ht₁⟩
  have hf := intervalIntegrable_mulVec_caratheodorySteeringControl hA hKA hB hKB t₀ ht₁_mem x₀ x₁
  obtain ⟨hx_cont, hx_eq⟩ := variationOfConstants_eq_integral hA hKA hf x₀ ht₀_mem
  have hx₀ : x t₀ = x₀ := by
    dsimp [x]
    rw [fundamentalMatrix_self, Matrix.one_mulVec, intervalIntegral.integral_same, add_zero]
  have hx₁ : x t₁ = x₁ :=
    variationOfConstants_caratheodorySteeringControl hA hKA hB hKB ht₀ hle ht₁ hG x₀ x₁
  exact ⟨hx_cont, hx₀, hx₁, fun t ht ↦ by rw [hx₀]; exact hx_eq t ht⟩

/-- **Exact quadratic $L^2$-energy of `Matrix.caratheodorySteeringControl`**:
$$\int_{t_0}^{t_1} \|u(s)\|_2^2\,ds
  = \bigl(x_1 - \Phi_A(t_1, t_0) x_0\bigr) \cdot
    \Bigl(G(t_0, t_1)^{-1}\bigl(x_1 - \Phi_A(t_1, t_0) x_0\bigr)\Bigr).$$ -/
theorem integral_dotProduct_caratheodorySteeringControl [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {T t₀ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) (ht₁ : t₁ ≤ T)
    (hG : IsUnit (caratheodoryGramian A B t₀ t₁)) (x₀ x₁ : n → ℝ) :
    (∫ s in t₀..t₁,
      caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s ⬝ᵥ
        caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s) =
      (x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀) ⬝ᵥ
        ((caratheodoryGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀)) := by
  have ht₀_mem : t₀ ∈ Icc 0 T := ⟨ht₀, hle.trans ht₁⟩
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₀.trans hle, ht₁⟩
  let G := caratheodoryGramian A B t₀ t₁
  let δ := x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀
  let w := G⁻¹ *ᵥ δ
  have hcongr :
      (∫ s in t₀..t₁,
        caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s ⬝ᵥ
          caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s) =
      ∫ s in t₀..t₁,
        ((B s)ᵀ *ᵥ ((fundamentalMatrix A t₁ s)ᵀ *ᵥ w)) ⬝ᵥ
          ((B s)ᵀ *ᵥ ((fundamentalMatrix A t₁ s)ᵀ *ᵥ w)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hle] at hs
    rw [caratheodorySteeringControl_of_mem_Icc A B x₀ x₁ hs]
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  rw [hcongr, ← dotProduct_caratheodoryGramian_mulVec hA hKA hB hKB ht₀_mem ht₁_mem w]
  change w ⬝ᵥ (G *ᵥ (G⁻¹ *ᵥ δ)) = δ ⬝ᵥ w
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec, dotProduct_comm]

/-- **Minimum-$L^2$-norm optimality of `Matrix.caratheodorySteeringControl`**:
for any measurable, essentially bounded control $v : \mathbb{R} \to \mathbb{R}^m$ on $[t_0, t_1]$
that steers $x_0$ to $x_1$,
$$\int_{t_0}^{t_1} \|u(s)\|_2^2\,ds \le \int_{t_0}^{t_1} \|v(s)\|_2^2\,ds.$$ -/
theorem integral_dotProduct_caratheodorySteeringControl_le [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {v : ℝ → m → ℝ} {T t₀ t₁ : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖A u‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖B u‖ ≤ KB)
    (hv : AEStronglyMeasurable v (volume.restrict (Icc 0 T)))
    {Kv : ℝ} (hKv : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖v s‖ ≤ Kv)
    (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) (ht₁ : t₁ ≤ T)
    (hG : IsUnit (caratheodoryGramian A B t₀ t₁)) {x₀ x₁ : n → ℝ}
    (hsteer : fundamentalMatrix A t₁ t₀ *ᵥ x₀ +
      ∫ s in t₀..t₁, fundamentalMatrix A t₁ s *ᵥ (B s *ᵥ v s) = x₁) :
    (∫ s in t₀..t₁,
      caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s ⬝ᵥ
        caratheodorySteeringControl A B t₀ t₁ x₀ x₁ s) ≤
      ∫ s in t₀..t₁, v s ⬝ᵥ v s := by
  have ht₀_mem : t₀ ∈ Icc 0 T := ⟨ht₀, hle.trans ht₁⟩
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₀.trans hle, ht₁⟩
  let u := caratheodorySteeringControl A B t₀ t₁ x₀ x₁
  let G := caratheodoryGramian A B t₀ t₁
  let w := G⁻¹ *ᵥ (x₁ - fundamentalMatrix A t₁ t₀ *ᵥ x₀)
  have hu_meas := aestronglyMeasurable_caratheodorySteeringControl hA hKA hB t₀ ht₁_mem x₀ x₁
  obtain ⟨Ku, _, hKu⟩ := exists_ae_norm_caratheodorySteeringControl_le hA hKA hKB t₀ ht₁_mem x₀ x₁
  have hdot_int : ∀ {f g : ℝ → m → ℝ} {Kf Kg : ℝ},
      AEStronglyMeasurable f (volume.restrict (Icc 0 T)) →
      (∀ᵐ s ∂volume.restrict (Icc 0 T), ‖f s‖ ≤ Kf) →
      AEStronglyMeasurable g (volume.restrict (Icc 0 T)) →
      (∀ᵐ s ∂volume.restrict (Icc 0 T), ‖g s‖ ≤ Kg) →
      IntervalIntegrable (fun s ↦ f s ⬝ᵥ g s) volume t₀ t₁ :=
    fun {f g Kf Kg} hf hKf hg hKg ↦ by
      have hm := continuous_vec_dotProduct.comp_aestronglyMeasurable (hf.prodMk hg)
      let Kf' := max Kf 0; let Kg' := max Kg 0
      refine intervalIntegrable_of_integrableOn_Icc
        (integrableOn_of_aestronglyMeasurable_ae_bound hm
          (C := (Fintype.card m : ℝ) * Kf' * Kg') ?_) ht₀_mem ht₁_mem
      filter_upwards [hKf, hKg] with s hfs hgs
      have hfs' : ‖f s‖ ≤ Kf' := hfs.trans (le_max_left Kf 0)
      have hgs' : ‖g s‖ ≤ Kg' := hgs.trans (le_max_left Kg 0)
      have hKf_nn : 0 ≤ Kf' := le_max_right Kf 0
      calc ‖f s ⬝ᵥ g s‖
          ≤ ∑ j : m, ‖f s j * g s j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : m, Kf' * Kg' := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]
            exact mul_le_mul ((norm_le_pi_norm (f s) j).trans hfs')
              ((norm_le_pi_norm (g s) j).trans hgs') (norm_nonneg _) hKf_nn
        _ = (Fintype.card m : ℝ) * Kf' * Kg' := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hsub_meas : AEStronglyMeasurable (fun s ↦ v s - u s) (volume.restrict (Icc 0 T)) :=
    hv.sub hu_meas
  have hsub_bd : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖v s - u s‖ ≤ Kv + Ku := by
    filter_upwards [hKv, hKu] with s h1 h2 using (norm_sub_le _ _).trans (add_le_add h1 h2)
  have huu_int := hdot_int hu_meas hKu hu_meas hKu
  have huv_int := hdot_int hu_meas hKu hsub_meas hsub_bd
  have hdd_int := hdot_int hsub_meas hsub_bd hsub_meas hsub_bd
  have hBv_int : IntervalIntegrable (fun s ↦ B s *ᵥ v s) volume t₀ t₁ := by
    have hm := continuous_matrix_mulVec.comp_aestronglyMeasurable (hB.prodMk hv)
    let KB' := max KB 0; let Kv' := max Kv 0
    refine intervalIntegrable_of_integrableOn_Icc
      (integrableOn_of_aestronglyMeasurable_ae_bound hm
        (C := (Fintype.card m : ℝ) * KB' * Kv') ?_) ht₀_mem ht₁_mem
    filter_upwards [hKB, hKv] with s hBs hvs
    have hBs' : ‖B s‖ ≤ KB' := hBs.trans (le_max_left KB 0)
    have hvs' : ‖v s‖ ≤ Kv' := hvs.trans (le_max_left Kv 0)
    have hKB_nn : 0 ≤ KB' := le_max_right KB 0
    exact (norm_mulVec_le_card_mul (B s) _).trans (by gcongr)
  have hBu_int : IntervalIntegrable (fun s ↦ B s *ᵥ u s) volume t₀ t₁ :=
    (intervalIntegrable_mulVec_caratheodorySteeringControl hA hKA hB hKB t₀ ht₁_mem x₀ x₁).mono_set
      (by rw [uIcc_of_le (ht₀.trans (hle.trans ht₁))]; exact uIcc_subset_Icc ht₀_mem ht₁_mem)
  have hΦ_cont : ContinuousOn (fun s ↦ fundamentalMatrix A t₁ s) (uIcc t₀ t₁) := by
    rw [uIcc_of_le hle]
    exact (continuousOn_fundamentalMatrix_right hA hKA ht₁_mem).mono
      (Icc_subset_Icc ht₀_mem.1 ht₁_mem.2)
  have hΦBv_int := intervalIntegrable_continuousOn_mulVec_local hΦ_cont hBv_int
  have hΦBu_int := intervalIntegrable_continuousOn_mulVec_local hΦ_cont hBu_int
  have horth : (∫ s in t₀..t₁, u s ⬝ᵥ (v s - u s)) = 0 := by
    have hcongr : (∫ s in t₀..t₁, u s ⬝ᵥ (v s - u s)) =
        ∫ s in t₀..t₁, dotLeftCLM w
          (fundamentalMatrix A t₁ s *ᵥ (B s *ᵥ v s) -
            fundamentalMatrix A t₁ s *ᵥ (B s *ᵥ u s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hle] at hs
      have hus : u s = (B s)ᵀ *ᵥ ((fundamentalMatrix A t₁ s)ᵀ *ᵥ w) :=
        caratheodorySteeringControl_of_mem_Icc A B x₀ x₁ hs
      conv_lhs => arg 1; rw [hus]
      change ((B s)ᵀ *ᵥ ((fundamentalMatrix A t₁ s)ᵀ *ᵥ w)) ⬝ᵥ (v s - u s) =
        w ⬝ᵥ (fundamentalMatrix A t₁ s *ᵥ (B s *ᵥ v s) -
          fundamentalMatrix A t₁ s *ᵥ (B s *ᵥ u s))
      rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm,
        ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mulVec_sub, Matrix.mulVec_sub, dotProduct_comm]
    have hust := variationOfConstants_caratheodorySteeringControl
      hA hKA hB hKB ht₀ hle ht₁ hG x₀ x₁
    have hint_diff : (∫ s in t₀..t₁,
        (fundamentalMatrix A t₁ s *ᵥ (B s *ᵥ v s) -
          fundamentalMatrix A t₁ s *ᵥ (B s *ᵥ u s))) = 0 := by
      rw [intervalIntegral.integral_sub hΦBv_int hΦBu_int, eq_sub_of_add_eq' hsteer,
        eq_sub_of_add_eq' hust, sub_self]
    rw [hcongr, (dotLeftCLM w).intervalIntegral_comp_comm (hΦBv_int.sub hΦBu_int),
      hint_diff, map_zero]
  have hexpand : ∀ s : ℝ, v s ⬝ᵥ v s =
      u s ⬝ᵥ u s + 2 * (u s ⬝ᵥ (v s - u s)) + (v s - u s) ⬝ᵥ (v s - u s) := fun s ↦ by
    conv_lhs => rw [(add_sub_cancel (u s) (v s)).symm]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (v s - u s) (u s)]
    ring
  have hint_2 := huv_int.const_mul 2
  have hsum_eq : (∫ s in t₀..t₁, v s ⬝ᵥ v s) =
      (∫ s in t₀..t₁, u s ⬝ᵥ u s) + ∫ s in t₀..t₁, (v s - u s) ⬝ᵥ (v s - u s) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add (huu_int.add hint_2) hdd_int,
      intervalIntegral.integral_add huu_int hint_2,
      intervalIntegral.integral_const_mul, horth, mul_zero, add_zero]
  have hdd_nn : 0 ≤ ∫ s in t₀..t₁, (v s - u s) ⬝ᵥ (v s - u s) :=
    intervalIntegral.integral_nonneg hle fun _ _ ↦ dotProduct_self_nonneg _
  linarith

end SteeringControl

/-! ### Autonomous Kalman bridge and non-autonomous `Fin 2` witness -/

section KalmanBridgeAndWitness

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- For constant matrices $A_0, B_0$, `Matrix.caratheodoryGramian` factors through
`Matrix.weightedControllabilityGramian` with unit weight:
$G_{A_0, B_0}(t_0, t_1) = e^{t_1 A_0}\,W_c^1(A_0, B_0; t_0, t_1)\,(e^{t_1 A_0})^\top$. -/
theorem caratheodoryGramian_const_eq_mul_weightedControllabilityGramian_mul
    (A₀ : Matrix n n ℝ) (B₀ : Matrix n m ℝ) (t₀ t₁ : ℝ) :
    caratheodoryGramian (fun _ ↦ A₀) (fun _ ↦ B₀) t₀ t₁ =
      NormedSpace.exp (t₁ • A₀) *
        weightedControllabilityGramian A₀ B₀ (fun _ ↦ 1) t₀ t₁ *
        (NormedSpace.exp (t₁ • A₀))ᵀ := by
  let P := NormedSpace.exp (t₁ • A₀)
  have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A₀ s).continuousAt
  have hexpT_cont : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A₀ᵀ) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A₀ᵀ s).continuousAt
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (1 : ℝ) • (NormedSpace.exp ((-s) • A₀) * B₀ * B₀ᵀ *
        NormedSpace.exp ((-s) • A₀ᵀ))) volume t₀ t₁ := by
    have hmul : Continuous fun s : ℝ ↦
        NormedSpace.exp ((-s) • A₀) * (B₀ * B₀ᵀ) * NormedSpace.exp ((-s) • A₀ᵀ) :=
      ((hexp_cont.comp continuous_neg).mul continuous_const).mul (hexpT_cont.comp continuous_neg)
    have heq : (fun s : ℝ ↦
        (1 : ℝ) • (NormedSpace.exp ((-s) • A₀) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • A₀ᵀ))) =
        fun s : ℝ ↦
          NormedSpace.exp ((-s) • A₀) * (B₀ * B₀ᵀ) * NormedSpace.exp ((-s) • A₀ᵀ) := by
      ext s i j
      rw [one_smul, Matrix.mul_assoc (NormedSpace.exp ((-s) • A₀)) B₀ B₀ᵀ]
    rw [heq]
    exact hmul.intervalIntegrable t₀ t₁
  have hcomm := (conjTransposeCLM P).intervalIntegral_comp_comm hint
  rw [caratheodoryGramian_def, weightedControllabilityGramian_def]
  change _ = conjTransposeCLM P _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [fundamentalMatrix_const]
  have hsplit : NormedSpace.exp ((t₁ - s) • A₀) = P * NormedSpace.exp ((-s) • A₀) := by
    rw [sub_eq_add_neg, add_smul]
    exact Matrix.exp_add_of_commute (t₁ • A₀) ((-s) • A₀)
      (((Commute.refl A₀).smul_left t₁).smul_right (-s))
  have htr : (NormedSpace.exp ((t₁ - s) • A₀))ᵀ = NormedSpace.exp ((-s) • A₀ᵀ) * Pᵀ := by
    rw [hsplit, Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul]
  change NormedSpace.exp ((t₁ - s) • A₀) * B₀ * B₀ᵀ * (NormedSpace.exp ((t₁ - s) • A₀))ᵀ =
    P * ((1 : ℝ) • (NormedSpace.exp ((-s) • A₀) * B₀ * B₀ᵀ * NormedSpace.exp ((-s) • A₀ᵀ))) * Pᵀ
  rw [one_smul, htr, hsplit]
  simp only [Matrix.mul_assoc]

/-- **Autonomous Kalman controllability implies positive definiteness** of
`Matrix.caratheodoryGramian (fun _ ↦ A₀) (fun _ ↦ B₀) t₀ t₁` for every $t_0 < t_1$. -/
theorem posDef_caratheodoryGramian_const_of_isControllable
    {A₀ : Matrix n n ℝ} {B₀ : Matrix n m ℝ} {t₀ t₁ : ℝ}
    (hctrl : A₀.IsControllable B₀) (ht : t₀ < t₁) :
    (caratheodoryGramian (fun _ ↦ A₀) (fun _ ↦ B₀) t₀ t₁).PosDef := by
  rw [caratheodoryGramian_const_eq_mul_weightedControllabilityGramian_mul]
  have hW := posDef_weightedControllabilityGramian_of_isControllable hctrl ht continuousOn_const
    (fun _ _ ↦ zero_le_one) ⟨(t₀ + t₁) / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩
  have hPQ : NormedSpace.exp (t₁ • A₀) * NormedSpace.exp ((-t₁) • A₀) = 1 := by
    rw [← Matrix.exp_add_of_commute (t₁ • A₀) ((-t₁) • A₀)
      (((Commute.refl A₀).smul_left t₁).smul_right (-t₁)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  exact posDef_mul_transpose_of_mul_eq_one hW hPQ

/-- **Full autonomous Kalman characterization** for `Matrix.caratheodoryGramian`:
for $t_0 < t_1$, $(A_0, B_0)$ is Kalman controllable if and only if
`Matrix.caratheodoryGramian (fun _ ↦ A₀) (fun _ ↦ B₀) t₀ t₁` is positive definite. -/
theorem isControllable_iff_posDef_caratheodoryGramian_const
    {A₀ : Matrix n n ℝ} {B₀ : Matrix n m ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    A₀.IsControllable B₀ ↔ (caratheodoryGramian (fun _ ↦ A₀) (fun _ ↦ B₀) t₀ t₁).PosDef := by
  refine ⟨fun h ↦ posDef_caratheodoryGramian_const_of_isControllable h ht, fun hpd ↦ ?_⟩
  rw [caratheodoryGramian_const_eq_mul_weightedControllabilityGramian_mul] at hpd
  have hPQ : NormedSpace.exp (t₁ • A₀) * NormedSpace.exp ((-t₁) • A₀) = 1 := by
    rw [← Matrix.exp_add_of_commute (t₁ • A₀) ((-t₁) • A₀)
      (((Commute.refl A₀).smul_left t₁).smul_right (-t₁)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hQP : NormedSpace.exp ((-t₁) • A₀) * NormedSpace.exp (t₁ • A₀) = 1 := by
    rw [← Matrix.exp_add_of_commute ((-t₁) • A₀) (t₁ • A₀)
      (((Commute.refl A₀).smul_left (-t₁)).smul_right t₁),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  exact isControllable_of_posDef_weightedControllabilityGramian ht.le continuousOn_const
    ((posDef_mul_transpose_iff hPQ hQP).mp hpd)

/-- **Non-autonomous, non-commuting, underactuated `Fin 2` controllability and steering witness**:
exhibits a continuous non-commuting state drift $A : \mathbb{R} \to \mathbb{R}^{2 \times 2}$ and
single-input matrix $B : \mathbb{R} \to \mathbb{R}^{2 \times 1}$ on $[0, 1]$ whose Carathéodory
Gramian $G(0, 1)$ is positive definite and whose minimum-norm steering control transfers every
initial state $x_0 \in \mathbb{R}^2$ to every target state $x_1 \in \mathbb{R}^2$. -/
theorem exists_caratheodoryGramian_steering_fin_two_witness :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (B : ℝ → Matrix (Fin 2) (Fin 1) ℝ),
      Continuous A ∧ Continuous B ∧
      A 0 * A 1 ≠ A 1 * A 0 ∧
      (caratheodoryGramian A B 0 1).PosDef ∧
      ∀ x₀ x₁ : Fin 2 → ℝ,
        fundamentalMatrix A 1 0 *ᵥ x₀ +
          ∫ s in (0 : ℝ)..1,
            fundamentalMatrix A 1 s *ᵥ
              (B s *ᵥ caratheodorySteeringControl A B 0 1 x₀ x₁ s) = x₁ := by
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => t | 1, 1 => 0
  let B : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦
    match i with | 0 => 0 | 1 => 1
  have hA_cont : Continuous A := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only [A, Matrix.of_apply] <;> fun_prop
  have hB_cont : Continuous B := continuous_const
  have hnc : A 0 * A 1 ≠ A 1 * A 0 := by
    intro h; have h00 := congrFun (congrFun h 0) 0
    simp only [A, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h00; norm_num at h00
  obtain ⟨KA, hKA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA_cont.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨KB, hKB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB_cont.continuousOn (s := Icc (0 : ℝ) 1))
  have hA_ae : AEStronglyMeasurable A (volume.restrict (Icc (0 : ℝ) 1)) :=
    hA_cont.aestronglyMeasurable.restrict
  have hKA_ae : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), ‖A u‖ ≤ KA :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hKA₀)
  have hB_ae : AEStronglyMeasurable B (volume.restrict (Icc (0 : ℝ) 1)) :=
    hB_cont.aestronglyMeasurable.restrict
  have hKB_ae : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), ‖B u‖ ≤ KB :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hKB₀)
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpd : (caratheodoryGramian A B 0 1).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr
      ⟨isSymm_caratheodoryGramian A B 0 1, fun x hx ↦ ?_⟩
    rw [star_trivial, dotProduct_caratheodoryGramian_mulVec hA_ae hKA_ae hB_ae hKB_ae h0_mem h1_mem]
    let z : ℝ → Fin 2 → ℝ := fun s ↦ (fundamentalMatrix A 1 s)ᵀ *ᵥ x
    let g : ℝ → ℝ := fun s ↦ ((B s)ᵀ *ᵥ z s) ⬝ᵥ ((B s)ᵀ *ᵥ z s)
    have hz_cont : ContinuousOn z (Icc 0 1) :=
      continuous_matrix_mulVec.comp_continuousOn
        ((continuous_matrix_transpose.comp_continuousOn
          (continuousOn_fundamentalMatrix_right hA_ae hKA_ae h1_mem)).prodMk continuousOn_const)
    have hg_cont : ContinuousOn g (Icc 0 1) := by
      have hBz : ContinuousOn (fun s ↦ (B s)ᵀ *ᵥ z s) (Icc 0 1) :=
        continuous_matrix_mulVec.comp_continuousOn (continuousOn_const.prodMk hz_cont)
      exact continuous_vec_dotProduct.comp_continuousOn (hBz.prodMk hBz)
    have hg_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s := fun _ _ ↦ dotProduct_self_nonneg _
    have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc zero_le_one
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one hg_nn) fun hzero ↦ hx ?_
    have hz1_zero : ∀ s ∈ Icc (0 : ℝ) 1, z s 1 = 0 := by
      intro s hs
      have hgs : g s = 0 := by
        by_contra hne
        have hpos : 0 < g s := lt_of_le_of_ne (hg_nn s hs) (Ne.symm hne)
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp hg_cont s hs (g s) hpos
        let a := max (0 : ℝ) (s - δ / 2); let b := min (1 : ℝ) (s + δ / 2)
        have ha0 : 0 ≤ a := le_max_left _ _; have hb1 : b ≤ 1 := min_le_left _ _
        have hab : a < b := lt_min (max_lt zero_lt_one (by linarith [hs.2]))
          (max_lt (by linarith [hs.1]) (by linarith))
        have hpos_ab : 0 < ∫ r in a..b, g r := integral_pos_of_pos_on_Ioo hab
          (hg_cont.mono (Icc_subset_Icc ha0 hb1))
          (fun r hr ↦ hg_nn r ⟨ha0.trans hr.1, hr.2.trans hb1⟩)
          (fun r hr ↦ by
            have hd := hδ r ⟨ha0.trans hr.1.le, hr.2.le.trans hb1⟩ <| by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [(le_max_right 0 (s - δ / 2)).trans hr.1.le],
                by linarith [hr.2.le.trans (min_le_right 1 (s + δ / 2))]⟩
            rw [Real.dist_eq, abs_lt] at hd
            linarith)
        have hint0a : IntervalIntegrable g volume 0 a := hg_int.mono_set (by
          rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le ha0]
          exact Icc_subset_Icc_right (hab.le.trans hb1))
        have hintab : IntervalIntegrable g volume a b := hg_int.mono_set (by
          rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hab.le]
          exact Icc_subset_Icc ha0 hb1)
        have hintb1 : IntervalIntegrable g volume b 1 := hg_int.mono_set (by
          rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hb1]
          exact Icc_subset_Icc_left (ha0.trans hab.le))
        have h0a_nn : 0 ≤ ∫ r in (0 : ℝ)..a, g r := intervalIntegral.integral_nonneg ha0 fun r hr ↦
          hg_nn r ⟨hr.1, hr.2.trans (hab.le.trans hb1)⟩
        have hb1_nn : 0 ≤ ∫ r in b..1, g r := intervalIntegral.integral_nonneg hb1 fun r hr ↦
          hg_nn r ⟨(ha0.trans hab.le).trans hr.1, hr.2⟩
        have hsum1 := intervalIntegral.integral_add_adjacent_intervals hint0a hintab
        have hsum2 := intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintb1
        linarith
      have hBz0 : (B s)ᵀ *ᵥ z s = 0 := dotProduct_self_eq_zero.mp hgs
      simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hBz0 0
    have hx1 : x 1 = 0 := by simpa [z, fundamentalMatrix_self] using hz1_zero 1 h1_mem
    have hint_z0 : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, z u 0 = 0 := fun s hs ↦ by
      have hfm := fundamentalMatrix_eq_integral_right hA_ae hKA_ae hs h1_mem
      have hmul_int : IntervalIntegrable (fun u ↦ fundamentalMatrix A 1 u * A u) volume s 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hs.2]
        exact (continuous_matrix_mul.comp_continuousOn
          ((continuousOn_fundamentalMatrix_right hA_ae hKA_ae h1_mem).prodMk
            hA_cont.continuousOn)).mono (Icc_subset_Icc_left hs.1)
      let L1 : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
          ((evalMulVecCLM x).comp
            (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap)
      have hlhs : z s 1 = x 1 + ∫ u in s..1, L1 (fundamentalMatrix A 1 u * A u) := by
        have hcomm := L1.intervalIntegral_comp_comm hmul_int
        have hL1 : L1 1 = x 1 := by simp [L1, evalMulVecCLM]
        change L1 (fundamentalMatrix A 1 s) = _
        rw [hfm, map_add, hL1, hcomm]
      rw [hz1_zero s hs, hx1, zero_add] at hlhs
      rw [hlhs]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      change z u 0 = ((fundamentalMatrix A 1 u * A u)ᵀ *ᵥ x) 1
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      change z u 0 = ((A u)ᵀ *ᵥ z u) 1
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hx0 : x 0 = 0 := by
      let q : ℝ → ℝ := fun u ↦ x 0 * z u 0
      have hq_cont : ContinuousOn q (Icc 0 1) := continuousOn_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hz_cont)
      by_contra hx0_ne
      have hq1 : 0 < q 1 := by simpa [q, z, fundamentalMatrix_self] using mul_self_pos.mpr hx0_ne
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp hq_cont 1 h1_mem (q 1) hq1
      let s₀ := max (0 : ℝ) (1 - δ / 2)
      have hs₀_mem : s₀ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
      have hs₀_lt : s₀ < 1 := max_lt zero_lt_one (by linarith)
      have hq_pos : ∀ u ∈ Icc s₀ 1, 0 < q u := fun u hu ↦ by
        have hd := hδ u ⟨hs₀_mem.1.trans hu.1, hu.2⟩ <| by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [(le_max_right 0 (1 - δ / 2)).trans hu.1], by linarith [hu.2]⟩
        rw [Real.dist_eq, abs_lt] at hd; linarith
      have hp := integral_pos_of_pos_on_Ioo hs₀_lt (hq_cont.mono (Icc_subset_Icc_left hs₀_mem.1))
        (fun u hu ↦ (hq_pos u hu).le) (fun u hu ↦ hq_pos u (Ioo_subset_Icc_self hu))
      have hz_zero : ∫ u in s₀..1, q u = 0 := by
        dsimp [q]; rw [intervalIntegral.integral_const_mul, hint_z0 s₀ hs₀_mem, mul_zero]
      linarith
    ext i; fin_cases i
    · exact hx0
    · exact hx1
  exact ⟨A, B, hA_cont, hB_cont, hnc, hpd, fun x₀ x₁ ↦
    variationOfConstants_caratheodorySteeringControl
      hA_ae hKA_ae hB_ae hKB_ae le_rfl zero_le_one le_rfl hpd.isUnit x₀ x₁⟩

end KalmanBridgeAndWitness

end Matrix

end
