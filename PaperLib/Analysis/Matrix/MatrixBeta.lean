module

public import PaperLib.Analysis.Matrix.MatrixGammaLimit
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Beta Function and Beta–Gamma Identity

This module defines the Euler beta matrix function `Matrix.beta` on finite square complex matrices
`A B : Matrix ι ι ℂ` via the improper matrix integral
$\mathfrak{B}(A, B) = \int_0^1 t^{A - I} (1 - t)^{B - I}\,\mathrm{d}t$, and establishes its
integrability, algebraic calculus (symmetry, conjugation, commutation, diagonal and scalar
evaluations, scaled power integral), the Beta–Gamma identity
$\mathfrak{B}(A, B) = \Gamma(A)\Gamma(B)\Gamma^{-1}(A + B)$ for commuting positive-stable matrices,
and the shifted Pochhammer ratio identity.

## Main declarations

* `Matrix.beta`, `Matrix.beta_def`: matrix beta integral $\int_0^1 t^{A - I}(1 - t)^{B - I}\,dt$.
* `Matrix.cpow_comm_right`, `Matrix.cpow_comm`: commutation of `Matrix.cpow` with commuting
  matrices.
* `Matrix.intervalIntegrable_beta_integrand`, `Matrix.integrableOn_beta_integrand`,
  `Matrix.beta_eq_setIntegral_Ioc`, `Matrix.beta_eq_setIntegral_Ioo`: Bochner and interval
  integrability for positive-stable `A, B`.
* `Matrix.beta_symm`, `Matrix.beta_comm`, `Matrix.beta_conj`, `Matrix.beta_diagonal`,
  `Matrix.beta_scalar`: structural and equivariance properties.
* `Matrix.integral_cpow_mul_sub_cpow`: scaled integral
  $\int_0^x t^{A - I} (x - t)^{B - I}\,\mathrm{d}t = x^{A + B - I}\mathfrak{B}(A, B)$ for $x > 0$.
* `Matrix.gamma_add_mul_beta`, `Matrix.beta_eq_gamma_mul_invGamma`,
  `Matrix.pochhammer_mul_pochhammer_inv_eq_beta`: Eq. (2.5) Beta–Gamma identity and Pochhammer
  ratio representation.
* `Matrix.matrixBetaJordanWitness`, `Matrix.matrixBetaJordanWitness_props`: non-normal `Fin 2`
  Jordan witness.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Matrix Matrix.Norms.L2Operator

namespace Matrix

open PaperLib.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Definition and Commutativity of Complex Matrix Powers -/

/-- The Euler beta matrix function
$\mathfrak{B}(A, B) = \int_0^1 t^{A - I} (1 - t)^{B - I}\,\mathrm{d}t$. -/
def beta (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ t in (0 : ℝ)..1, cpow t (A - 1) * cpow (1 - t) (B - 1)

/-- Definitional unfolding of `Matrix.beta`. -/
theorem beta_def (A B : Matrix ι ι ℂ) :
    beta A B = ∫ t in (0 : ℝ)..1, cpow t (A - 1) * cpow (1 - t) (B - 1) := by
  rw [beta]

/-- If `A` commutes with `B`, then `Matrix.cpow t A` commutes with `B` for every `t : ℝ`. -/
theorem cpow_comm_right {A B : Matrix ι ι ℂ} (hAB : Commute A B) (t : ℝ) :
    Commute (cpow t A) B := by
  by_cases ht : 0 < t
  · rw [cpow_of_pos ht, ← entireEval_exp, entireEval_eq_analyticCalc Complex.differentiable_exp,
      analyticCalc_eq_holoCalc isOpen_univ (Set.subset_univ _)
        Complex.differentiable_exp.differentiableOn]
    have hX : B * ((Real.log t : ℂ) • A) = ((Real.log t : ℂ) • A) * B := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hAB.eq]
    exact (holoCalc_comm isOpen_univ (Set.subset_univ _)
      Complex.differentiable_exp.differentiableOn hX).symm
  · rw [cpow_of_nonpos (not_lt.mp ht)]
    exact Commute.zero_left B

/-- If `A` and `B` commute, then `Matrix.cpow s A` and `Matrix.cpow t B` commute for all `s, t`. -/
theorem cpow_comm {A B : Matrix ι ι ℂ} (hAB : Commute A B) (s t : ℝ) :
    Commute (cpow s A) (cpow t B) :=
  (cpow_comm_right (cpow_comm_right hAB s).symm t).symm

/-! ### 2. Integrability of the Matrix Beta Integrand -/

private lemma integrableOn_cpow_sub_one_Ioc {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable) :
    IntegrableOn (ε := Matrix ι ι ℂ) (fun t : ℝ ↦ cpow t (A - 1)) (Set.Ioc 0 1) := by
  have hint_g : IntegrableOn (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ Real.exp (-t) • cpow t (A - 1)) (Set.Ioc 0 1) :=
    (integrableOn_gamma_integrand hA).mono_set Set.Ioc_subset_Ioi_self
  have haes : AEStronglyMeasurable (fun t : ℝ ↦ cpow t (A - 1))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((continuousOn_cpow (A - 1)).mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc
  refine (hint_g.norm.const_mul (Real.exp 1)).mono' haes ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
  have ht1 : t ≤ 1 := ht.2
  have hexp : cpow t (A - 1) = Real.exp t • (Real.exp (-t) • cpow t (A - 1)) := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  calc ‖cpow t (A - 1)‖
      = ‖Real.exp t • (Real.exp (-t) • cpow t (A - 1))‖ := by rw [← hexp]
    _ = Real.exp t * ‖Real.exp (-t) • cpow t (A - 1)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp 1 * ‖Real.exp (-t) • cpow t (A - 1)‖ := by
        gcongr

private lemma intervalIntegrable_cpow_mul_half {A B : Matrix ι ι ℂ}
    (hA : A.IsPositiveStable) :
    IntervalIntegrable (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ cpow t (A - 1) * cpow (1 - t) (B - 1)) volume 0 (1 / 2) := by
  have hint_left : IntegrableOn (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ cpow t (A - 1)) (Set.Ioc 0 (1 / 2)) :=
    (integrableOn_cpow_sub_one_Ioc hA).mono_set
      (Set.Ioc_subset_Ioc_right (by norm_num))
  have hcont_right : ContinuousOn (fun t : ℝ ↦ cpow (1 - t) (B - 1)) (Set.Icc 0 (1 / 2)) := by
    refine (continuousOn_cpow (B - 1)).comp (continuous_const.sub continuous_id).continuousOn ?_
    intro t ht
    rw [Set.mem_Ioi]
    linarith [ht.2]
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont_right).isBounded.subset_closedBall 0
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ cpow t (A - 1) * cpow (1 - t) (B - 1))
      (volume.restrict (Set.Ioc 0 (1 / 2))) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ cpow t (A - 1) * cpow (1 - t) (B - 1))
        (Set.Ioc 0 (1 / 2)) := by
      refine ((continuousOn_cpow (A - 1)).mono Set.Ioc_subset_Ioi_self).mul ?_
      exact hcont_right.mono Set.Ioc_subset_Icc_self
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine (hint_left.norm.const_mul M₀).mono' hmeas ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
  have hmem : cpow (1 - t) (B - 1) ∈ Metric.closedBall (0 : Matrix ι ι ℂ) M :=
    hM ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  calc ‖cpow t (A - 1) * cpow (1 - t) (B - 1)‖
      ≤ ‖cpow t (A - 1)‖ * ‖cpow (1 - t) (B - 1)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖cpow t (A - 1)‖ * M₀ := mul_le_mul_of_nonneg_left (hmem.trans (le_max_left _ _))
        (norm_nonneg _)
    _ = M₀ * ‖cpow t (A - 1)‖ := mul_comm _ _

private lemma intervalIntegrable_cpow_mul_half_rev {A B : Matrix ι ι ℂ}
    (hB : B.IsPositiveStable) :
    IntervalIntegrable (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ cpow t (A - 1) * cpow (1 - t) (B - 1)) volume (1 / 2) 1 := by
  have hint_left : IntegrableOn (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ cpow t (B - 1)) (Set.Ioc 0 (1 / 2)) :=
    (integrableOn_cpow_sub_one_Ioc hB).mono_set
      (Set.Ioc_subset_Ioc_right (by norm_num))
  have hcont_right : ContinuousOn (fun t : ℝ ↦ cpow (1 - t) (A - 1)) (Set.Icc 0 (1 / 2)) := by
    refine (continuousOn_cpow (A - 1)).comp (continuous_const.sub continuous_id).continuousOn ?_
    intro t ht
    rw [Set.mem_Ioi]
    linarith [ht.2]
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont_right).isBounded.subset_closedBall 0
  let M₀ : ℝ := max M 0
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ cpow (1 - t) (A - 1) * cpow t (B - 1))
      (volume.restrict (Set.Ioc 0 (1 / 2))) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ cpow (1 - t) (A - 1) * cpow t (B - 1))
        (Set.Ioc 0 (1 / 2)) := by
      refine (hcont_right.mono Set.Ioc_subset_Icc_self).mul ?_
      exact (continuousOn_cpow (B - 1)).mono Set.Ioc_subset_Ioi_self
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hhalf : IntervalIntegrable (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ cpow (1 - t) (A - 1) * cpow t (B - 1)) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine (hint_left.norm.const_mul M₀).mono' hmeas ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have hmem : cpow (1 - t) (A - 1) ∈ Metric.closedBall (0 : Matrix ι ι ℂ) M :=
      hM ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    calc ‖cpow (1 - t) (A - 1) * cpow t (B - 1)‖
        ≤ ‖cpow (1 - t) (A - 1)‖ * ‖cpow t (B - 1)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ M₀ * ‖cpow t (B - 1)‖ := mul_le_mul_of_nonneg_right (hmem.trans (le_max_left _ _))
          (norm_nonneg _)
  have hsub := hhalf.comp_sub_left 1
  simp only [sub_zero] at hsub
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
  have heq : (fun t : ℝ ↦ cpow (1 - (1 - t)) (A - 1) * cpow (1 - t) (B - 1)) =
      fun t : ℝ ↦ cpow t (A - 1) * cpow (1 - t) (B - 1) := by
    ext t; simp [sub_sub_cancel]
  rw [heq] at hsub
  exact hsub.symm

/-- For positive-stable `A, B : Matrix ι ι ℂ`, the matrix beta integrand
$t \mapsto t^{A - I} (1 - t)^{B - I}$ is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_beta_integrand {A B : Matrix ι ι ℂ}
    (hA : A.IsPositiveStable) (hB : B.IsPositiveStable) :
    IntervalIntegrable (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ cpow t (A - 1) * cpow (1 - t) (B - 1)) volume 0 1 :=
  (intervalIntegrable_cpow_mul_half hA).trans (intervalIntegrable_cpow_mul_half_rev hB)

/-- For positive-stable `A, B : Matrix ι ι ℂ`, the matrix beta integrand is Bochner integrable on
`(0, 1)`. -/
theorem integrableOn_beta_integrand {A B : Matrix ι ι ℂ}
    (hA : A.IsPositiveStable) (hB : B.IsPositiveStable) :
    IntegrableOn (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ cpow t (A - 1) * cpow (1 - t) (B - 1)) (Set.Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegrable_beta_integrand hA hB)

/-- Representation of `Matrix.beta` as a set integral over `(0, 1]`. -/
theorem beta_eq_setIntegral_Ioc (A B : Matrix ι ι ℂ) :
    beta A B = ∫ t in Set.Ioc (0 : ℝ) 1, cpow t (A - 1) * cpow (1 - t) (B - 1) := by
  rw [beta_def, intervalIntegral.integral_of_le zero_le_one]

/-- Representation of `Matrix.beta` as a set integral over `(0, 1)`. -/
theorem beta_eq_setIntegral_Ioo (A B : Matrix ι ι ℂ) :
    beta A B = ∫ t in Set.Ioo (0 : ℝ) 1, cpow t (A - 1) * cpow (1 - t) (B - 1) := by
  rw [beta_eq_setIntegral_Ioc, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-! ### 3. Algebraic, Equivariance, and Diagonal Evaluations -/

section BetaAlgebra

/-- Symmetry $\mathfrak{B}(A, B) = \mathfrak{B}(B, A)$ for commuting matrices `A, B`. -/
theorem beta_symm {A B : Matrix ι ι ℂ} (hAB : Commute A B) :
    beta A B = beta B A := by
  rw [beta_def, beta_def]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ cpow t (A - 1) * cpow (1 - t) (B - 1)) 1 (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [sub_sub_cancel]
  have hcomm_sub : Commute (A - 1) (B - 1) :=
    (hAB.sub_right (Commute.one_right A)).sub_left (Commute.one_left (B - 1))
  exact (cpow_comm hcomm_sub (1 - t) t).eq

/-- If `C` commutes with both `A` and `B`, then `Matrix.beta A B` commutes with `C`. -/
theorem beta_comm {A B C : Matrix ι ι ℂ} (hA : A.IsPositiveStable) (hB : B.IsPositiveStable)
    (hAC : Commute A C) (hBC : Commute B C) :
    Commute (beta A B) C := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let L_left : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) C
  let L_right : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip C
  have hint := intervalIntegrable_beta_integrand hA hB
  rw [Commute, SemiconjBy, beta_def]
  change L_right (∫ t in (0 : ℝ)..1, cpow t (A - 1) * cpow (1 - t) (B - 1)) =
    L_left (∫ t in (0 : ℝ)..1, cpow t (A - 1) * cpow (1 - t) (B - 1))
  rw [← L_right.intervalIntegral_comp_comm hint, ← L_left.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change (cpow t (A - 1) * cpow (1 - t) (B - 1)) * C =
    C * (cpow t (A - 1) * cpow (1 - t) (B - 1))
  have hcA : Commute (cpow t (A - 1)) C :=
    cpow_comm_right (hAC.sub_left (Commute.one_left C)) t
  have hcB : Commute (cpow (1 - t) (B - 1)) C :=
    cpow_comm_right (hBC.sub_left (Commute.one_left C)) (1 - t)
  rw [Matrix.mul_assoc, hcB.eq, ← Matrix.mul_assoc, hcA.eq, Matrix.mul_assoc]

/-- Similarity equivariance for `Matrix.beta` on positive-stable matrices. -/
theorem beta_conj {P A B : Matrix ι ι ℂ} (hP : IsUnit P.det)
    (hA : A.IsPositiveStable) (hB : B.IsPositiveStable) :
    beta (P * A * P⁻¹) (P * B * P⁻¹) = P * beta A B * P⁻¹ := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let L_conj : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip P⁻¹).comp
      (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) P)
  have hint := intervalIntegrable_beta_integrand hA hB
  have h1 : P * A * P⁻¹ - 1 = P * (A - 1) * P⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv P hP]
  have h2 : P * B * P⁻¹ - 1 = P * (B - 1) * P⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv P hP]
  rw [beta_def, beta_def]
  change ∫ t in (0 : ℝ)..1, cpow t (P * A * P⁻¹ - 1) * cpow (1 - t) (P * B * P⁻¹ - 1) =
    L_conj (∫ t in (0 : ℝ)..1, cpow t (A - 1) * cpow (1 - t) (B - 1))
  rw [← L_conj.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change cpow t (P * A * P⁻¹ - 1) * cpow (1 - t) (P * B * P⁻¹ - 1) =
    P * (cpow t (A - 1) * cpow (1 - t) (B - 1)) * P⁻¹
  rw [h1, h2, cpow_conj hP, cpow_conj hP]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul P hP, Matrix.one_mul]

/-- Diagonal evaluation of `Matrix.beta` when diagonal entries have positive real part. -/
theorem beta_diagonal {d e : ι → ℂ} (hd : ∀ i, 0 < (d i).re) (he : ∀ i, 0 < (e i).re) :
    beta (diagonal d) (diagonal e) = diagonal (fun i ↦ Complex.betaIntegral (d i) (e i)) := by
  have hA : (diagonal d).IsPositiveStable := isPositiveStable_diagonal_iff.mpr hd
  have hB : (diagonal e).IsPositiveStable := isPositiveStable_diagonal_iff.mpr he
  have hint := integrableOn_beta_integrand hA hB
  have hd_sub : diagonal d - 1 = diagonal (fun i ↦ d i - 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have he_sub : diagonal e - 1 = diagonal (fun i ↦ e i - 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  ext i j
  let evalCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_apply]
      cont := continuous_apply_apply i j }
  have heval (M : Matrix ι ι ℂ) : evalCLM M = M i j := rfl
  have h_lhs : beta (diagonal d) (diagonal e) i j = evalCLM
      (∫ t in Set.Ioo (0 : ℝ) 1, cpow t (diagonal d - 1) * cpow (1 - t) (diagonal e - 1)) := by
    rw [beta_eq_setIntegral_Ioo]; rfl
  rw [h_lhs, ← evalCLM.integral_comp_comm hint]
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    rw [heval, hd_sub, he_sub, cpow_diagonal ht0, cpow_diagonal ht1, Matrix.diagonal_mul_diagonal,
      diagonal_apply_eq, Complex.ofReal_sub, Complex.ofReal_one]
  · rw [diagonal_apply_ne _ hij]
    have hzero : ∫ t in Set.Ioo (0 : ℝ) 1,
        evalCLM (cpow t (diagonal d - 1) * cpow (1 - t) (diagonal e - 1)) =
        ∫ t in Set.Ioo (0 : ℝ) 1, (0 : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      rw [heval, hd_sub, he_sub, cpow_diagonal ht0, cpow_diagonal ht1, Matrix.diagonal_mul_diagonal,
        diagonal_apply_ne _ hij]
    rw [hzero, integral_zero]

/-- Scalar evaluation `beta (a • 1) (b • 1) = Complex.betaIntegral a b • 1` when `0 < a.re` and
`0 < b.re`. -/
theorem beta_scalar {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    beta (a • (1 : Matrix ι ι ℂ)) (b • (1 : Matrix ι ι ℂ)) =
      Complex.betaIntegral a b • (1 : Matrix ι ι ℂ) := by
  have ha' : a • (1 : Matrix ι ι ℂ) = diagonal (fun _ ↦ a) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hb' : b • (1 : Matrix ι ι ℂ) = diagonal (fun _ ↦ b) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [ha', hb', beta_diagonal (fun _ ↦ ha) (fun _ ↦ hb)]
  ext i j; by_cases hij : i = j <;> simp [hij]

end BetaAlgebra

/-! ### 4. Scaled Beta Integral and Beta–Gamma Identity (Eq. (2.5)) -/

section BetaGamma

/-- Scaled matrix beta integral: for commuting positive-stable `A, B : Matrix ι ι ℂ` and `x > 0`,
$\int_0^x t^{A - I} (x - t)^{B - I}\,\mathrm{d}t = x^{A + B - I} \mathfrak{B}(A, B)$. -/
theorem integral_cpow_mul_sub_cpow {A B : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (hB : B.IsPositiveStable) (hAB : Commute A B) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, cpow t (A - 1) * cpow (x - t) (B - 1) =
      cpow x (A + B - 1) * beta A B := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ cpow t (A - 1) * cpow (x - t) (B - 1)) hx.ne' (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one] at hcomp
  have hscale : ∫ t in (0 : ℝ)..x, cpow t (A - 1) * cpow (x - t) (B - 1) =
      x • ∫ u in (0 : ℝ)..1, cpow (x * u) (A - 1) * cpow (x - x * u) (B - 1) := by
    rw [hcomp, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  have hpow : cpow x (A + B - 1) = x • (cpow x (A - 1) * cpow x (B - 1)) := by
    have hsplit : A + B - 1 = ((A - 1) + (B - 1)) + 1 := by abel
    have hcomm1 : Commute ((A - 1) + (B - 1)) (1 : Matrix ι ι ℂ) := Commute.one_right _
    have hcomm2 : Commute (A - 1) (B - 1) :=
      (hAB.sub_right (Commute.one_right A)).sub_left (Commute.one_left (B - 1))
    have hcp_one : cpow x (1 : Matrix ι ι ℂ) = (x : ℂ) • (1 : Matrix ι ι ℂ) := by
      have h1 : cpow x ((1 : ℂ) • (1 : Matrix ι ι ℂ)) = (x : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [cpow_scalar hx 1, Complex.cpow_one]
      simpa only [one_smul] using h1
    rw [hsplit, cpow_add_of_commute hx hcomm1, cpow_add_of_commute hx hcomm2,
      hcp_one, Matrix.mul_smul, Matrix.mul_one]
    ext i j; simp [Complex.real_smul]
  let L_left : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) (cpow x (A - 1) * cpow x (B - 1))
  have hint := intervalIntegrable_beta_integrand hA hB
  rw [hscale, hpow, smul_mul_assoc, beta_def]
  congr 1
  change ∫ u in (0 : ℝ)..1, cpow (x * u) (A - 1) * cpow (x - x * u) (B - 1) =
    L_left (∫ u in (0 : ℝ)..1, cpow u (A - 1) * cpow (1 - u) (B - 1))
  rw [← L_left.intervalIntegral_comp_comm hint, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hcomm_sub : Commute (A - 1) (B - 1) :=
    (hAB.sub_right (Commute.one_right A)).sub_left (Commute.one_left (B - 1))
  change cpow (x * u) (A - 1) * cpow (x - x * u) (B - 1) =
    (cpow x (A - 1) * cpow x (B - 1)) * (cpow u (A - 1) * cpow (1 - u) (B - 1))
  rw [show x - x * u = x * (1 - u) by ring, cpow_mul_of_pos hx hu0, cpow_mul_of_pos hx hu1,
    Matrix.mul_assoc, ← Matrix.mul_assoc (cpow u (A - 1)) (cpow x (B - 1)),
    (cpow_comm hcomm_sub u x).eq, Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Fundamental Gamma–Beta identity: for commuting positive-stable matrices `A, B : Matrix ι ι ℂ`,
$\Gamma(A) \Gamma(B) = \Gamma(A + B) \mathfrak{B}(A, B)$. -/
theorem gamma_add_mul_beta {A B : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (hB : B.IsPositiveStable) (hAB : Commute A B) :
    gamma A * gamma B = gamma (A + B) * beta A B := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)
  have hconv := MeasureTheory.integral_posConvolution
    (integrableOn_gamma_integrand hA) (integrableOn_gamma_integrand hB) L
  change ∫ x in Set.Ioi (0 : ℝ), ∫ t in (0 : ℝ)..x,
      (Real.exp (-t) • cpow t (A - 1)) * (Real.exp (-(x - t)) • cpow (x - t) (B - 1)) =
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) • cpow x (A - 1)) *
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) • cpow x (B - 1)) at hconv
  rw [← gamma_eq_integral hA, ← gamma_eq_integral hB] at hconv
  have hAB_pos : (A + B).IsPositiveStable := hA.add_of_commute hB hAB
  let L_right : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip (beta A B)
  have hrhs : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) • (cpow x (A + B - 1) * beta A B) =
      gamma (A + B) * beta A B := by
    have hcomp := L_right.integral_comp_comm (integrableOn_gamma_integrand hAB_pos)
    change ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) • cpow x (A + B - 1)) * beta A B =
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) • cpow x (A + B - 1)) * beta A B at hcomp
    rw [← gamma_eq_integral hAB_pos] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smul_mul_assoc]
  rw [← hconv, ← hrhs]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := hx
  have hinner : ∫ t in (0 : ℝ)..x,
      (Real.exp (-t) • cpow t (A - 1)) * (Real.exp (-(x - t)) • cpow (x - t) (B - 1)) =
      Real.exp (-x) • ∫ t in (0 : ℝ)..x, cpow t (A - 1) * cpow (x - t) (B - 1) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_mul_smul_comm, ← Real.exp_add]
    congr 2; ring
  rw [hinner, integral_cpow_mul_sub_cpow hA hB hAB hx0]

/-- Eq. (2.5) Beta–Gamma identity: for commuting positive-stable matrices `A, B : Matrix ι ι ℂ`,
$\mathfrak{B}(A, B) = \Gamma(A) \Gamma(B) \Gamma^{-1}(A + B)$. -/
theorem beta_eq_gamma_mul_invGamma {A B : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (hB : B.IsPositiveStable) (hAB : Commute A B) :
    beta A B = gamma A * gamma B * invGamma (A + B) := by
  have hAB_pos : (A + B).IsPositiveStable := hA.add_of_commute hB hAB
  have hspec := hAB_pos.spectrum_ne_neg_natCast
  have hid := congrArg (fun M ↦ invGamma (A + B) * M) (gamma_add_mul_beta hA hB hAB)
  rw [← Matrix.mul_assoc (invGamma (A + B)) (gamma (A + B)) (beta A B),
    invGamma_mul_gamma hspec, Matrix.one_mul] at hid
  rw [← hid]
  have hcA : Commute (invGamma (A + B)) (gamma A) := by
    have h1 : Commute (A + B) A := (Commute.refl A).add_left hAB.symm
    exact (gamma_comm hA.spectrum_ne_neg_natCast (invGamma_comm h1).symm).symm
  have hcB : Commute (invGamma (A + B)) (gamma B) := by
    have h1 : Commute (A + B) B := hAB.add_left (Commute.refl B)
    exact (gamma_comm hB.spectrum_ne_neg_natCast (invGamma_comm h1).symm).symm
  rw [← Matrix.mul_assoc, hcA.eq, Matrix.mul_assoc, hcB.eq, ← Matrix.mul_assoc]

/-- Pochhammer ratio beta-integral identity: for commuting matrices `C, D : Matrix ι ι ℂ` with `C`,
`D`, and `D - C` positive stable and every `n : ℕ`,
$(C)_n (D)_n^{-1} = \mathfrak{B}(C + n I, D - C) \, \Gamma(D) \Gamma^{-1}(C) \Gamma^{-1}(D - C)$.
-/
theorem pochhammer_mul_pochhammer_inv_eq_beta {C D : Matrix ι ι ℂ}
    (hC : C.IsPositiveStable) (hD : D.IsPositiveStable) (hDC : (D - C).IsPositiveStable)
    (hCD : Commute C D) (n : ℕ) :
    pochhammer C n * (pochhammer D n)⁻¹ =
      beta (C + (n : ℂ) • 1) (D - C) * (gamma D * invGamma C * invGamma (D - C)) := by
  have hCn : (C + (n : ℂ) • 1).IsPositiveStable := hC.add_natCast n
  have hDn : (D + (n : ℂ) • 1).IsPositiveStable := hD.add_natCast n
  have hcomm_n : Commute (C + (n : ℂ) • 1) (D - C) :=
    (hCD.sub_right (Commute.refl C)).add_left
      ((Commute.one_left (D - C)).smul_left _)
  have hsum : (C + (n : ℂ) • 1) + (D - C) = D + (n : ℂ) • 1 := by abel
  have hbeta := beta_eq_gamma_mul_invGamma hCn hDC hcomm_n
  rw [hsum] at hbeta
  have hpoch_C := pochhammer_eq_invGamma_mul_gamma hC.spectrum_ne_neg_natCast n
  have hpoch_D := pochhammer_eq_invGamma_mul_gamma hD.spectrum_ne_neg_natCast n
  have hcomm_DC : Commute (D - C) D :=
    (Commute.refl D).sub_left hCD
  have hcomm_DC_C : Commute (D - C) C :=
    hCD.symm.sub_left (Commute.refl C)
  have hcomm_Dn_D : Commute (D + (n : ℂ) • 1) D :=
    (Commute.refl D).add_left (Commute.one_left D |>.smul_left _)
  have hcomm_Dn_C : Commute (D + (n : ℂ) • 1) C :=
    hCD.symm.add_left (Commute.one_left C |>.smul_left _)
  have hcomm_Dn_DC : Commute (D + (n : ℂ) • 1) (D - C) :=
    hcomm_DC.symm.add_left (Commute.one_left _ |>.smul_left _)
  have h1 : Commute (invGamma (D + (n : ℂ) • 1)) (gamma D) :=
    (gamma_comm hD.spectrum_ne_neg_natCast (invGamma_comm hcomm_Dn_D).symm).symm
  have hinv_D : (pochhammer D n)⁻¹ = gamma D * invGamma (D + (n : ℂ) • 1) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hpoch_D, Matrix.mul_assoc, ← h1.eq, ← Matrix.mul_assoc (gamma (D + (n : ℂ) • 1)),
      gamma_mul_invGamma hDn.spectrum_ne_neg_natCast, Matrix.one_mul,
      invGamma_mul_gamma hD.spectrum_ne_neg_natCast]
  have h2 : Commute (invGamma (D + (n : ℂ) • 1)) (invGamma C) :=
    (invGamma_comm (invGamma_comm hcomm_Dn_C).symm).symm
  have h3 : Commute (gamma (D - C)) (gamma D) :=
    (gamma_comm hD.spectrum_ne_neg_natCast
      (gamma_comm hDC.spectrum_ne_neg_natCast hcomm_DC).symm).symm
  have h4 : Commute (gamma (D - C)) (invGamma C) :=
    (invGamma_comm (gamma_comm hDC.spectrum_ne_neg_natCast hcomm_DC_C).symm).symm
  have h5 : Commute (gamma D) (invGamma C) :=
    (invGamma_comm (gamma_comm hD.spectrum_ne_neg_natCast hCD.symm).symm).symm
  calc pochhammer C n * (pochhammer D n)⁻¹
      = (invGamma C * gamma (C + (n : ℂ) • 1)) * (gamma D * invGamma (D + (n : ℂ) • 1)) := by
        rw [hpoch_C, hinv_D]
    _ = gamma (C + (n : ℂ) • 1) * (invGamma C * (gamma D * invGamma (D + (n : ℂ) • 1))) := by
        have hcc : Commute (invGamma C) (gamma (C + (n : ℂ) • 1)) := by
          have hc : Commute C (C + (n : ℂ) • 1) :=
            (Commute.refl C).add_right (Commute.one_right _ |>.smul_right _)
          exact (gamma_comm hCn.spectrum_ne_neg_natCast (invGamma_comm hc).symm).symm
        rw [hcc.eq, Matrix.mul_assoc]
    _ = gamma (C + (n : ℂ) • 1) * (gamma D * invGamma C * invGamma (D + (n : ℂ) • 1)) := by
        rw [← Matrix.mul_assoc (invGamma C), h5.eq, ← Matrix.mul_assoc]
    _ = gamma (C + (n : ℂ) • 1) * invGamma (D + (n : ℂ) • 1) * (gamma D * invGamma C) := by
        have h6 : Commute (invGamma (D + (n : ℂ) • 1)) (gamma D * invGamma C) :=
          h1.mul_right h2
        rw [← h6.eq, ← Matrix.mul_assoc]
    _ = gamma (C + (n : ℂ) • 1) * invGamma (D + (n : ℂ) • 1) *
          ((gamma (D - C) * invGamma (D - C)) * (gamma D * invGamma C)) := by
        rw [gamma_mul_invGamma hDC.spectrum_ne_neg_natCast, Matrix.one_mul]
    _ = beta (C + (n : ℂ) • 1) (D - C) * (gamma D * invGamma C * invGamma (D - C)) := by
        rw [hbeta]
        have h7 : Commute (invGamma (D + (n : ℂ) • 1)) (gamma (D - C)) :=
          (gamma_comm hDC.spectrum_ne_neg_natCast (invGamma_comm hcomm_Dn_DC).symm).symm
        have h9 : Commute (invGamma (D - C)) (gamma D * invGamma C) :=
          (gamma_comm hD.spectrum_ne_neg_natCast
            (invGamma_comm hcomm_DC).symm).symm.mul_right
            ((invGamma_comm (invGamma_comm hcomm_DC_C).symm).symm)
        calc gamma (C + (n : ℂ) • 1) * invGamma (D + (n : ℂ) • 1) *
              (gamma (D - C) * invGamma (D - C) * (gamma D * invGamma C))
            = gamma (C + (n : ℂ) • 1) * invGamma (D + (n : ℂ) • 1) *
                (gamma (D - C) * (gamma D * invGamma C * invGamma (D - C))) := by
              rw [Matrix.mul_assoc (gamma (D - C)), h9.eq, ← Matrix.mul_assoc]
          _ = gamma (C + (n : ℂ) • 1) * (invGamma (D + (n : ℂ) • 1) * gamma (D - C)) *
                (gamma D * invGamma C * invGamma (D - C)) := by
              simp only [Matrix.mul_assoc]
          _ = gamma (C + (n : ℂ) • 1) * gamma (D - C) * invGamma (D + (n : ℂ) • 1) *
                (gamma D * invGamma C * invGamma (D - C)) := by
              rw [h7.eq]; simp only [Matrix.mul_assoc]

end BetaGamma

/-! ### 5. Concrete Non-Normal Positive-Stable Jordan Witness -/

section Witness

/-- Concrete `Fin 2` non-normal beta witness evaluating $\mathfrak{B}(J, J)$ on the Jordan block
$J = I + E_{01}$. -/
def matrixBetaJordanWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  beta matrixGammaJordanWitness matrixGammaJordanWitness

/-- Definitional unfolding of `Matrix.matrixBetaJordanWitness`. -/
theorem matrixBetaJordanWitness_def :
    matrixBetaJordanWitness = beta matrixGammaJordanWitness matrixGammaJordanWitness := by
  rw [matrixBetaJordanWitness]

/-- The Jordan block beta witness `matrixBetaJordanWitness` satisfies
$\mathfrak{B}(J, J) = \Gamma(J)\Gamma(J)\Gamma^{-1}(2J)$ and has invertible determinant. -/
theorem matrixBetaJordanWitness_props :
    matrixBetaJordanWitness =
      gamma matrixGammaJordanWitness * gamma matrixGammaJordanWitness *
        invGamma (matrixGammaJordanWitness + matrixGammaJordanWitness) ∧
      IsUnit matrixBetaJordanWitness.det := by
  let J := matrixGammaJordanWitness
  have hJ : J.IsPositiveStable := matrixGammaJordanWitness_props.1
  have hid : matrixBetaJordanWitness = gamma J * gamma J * invGamma (J + J) := by
    rw [matrixBetaJordanWitness_def]
    exact beta_eq_gamma_mul_invGamma hJ hJ (Commute.refl J)
  have h2J : (J + J).IsPositiveStable := hJ.add_of_commute hJ (Commute.refl J)
  have hdet : IsUnit matrixBetaJordanWitness.det := by
    rw [hid, Matrix.det_mul, Matrix.det_mul]
    have hg := gamma_isUnit_det hJ.spectrum_ne_neg_natCast
    have hi := invGamma_isUnit_det h2J.spectrum_ne_neg_natCast
    exact (hg.mul hg).mul hi
  exact ⟨hid, hdet⟩

end Witness

end Matrix
