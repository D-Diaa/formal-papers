module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszChristCubes
public import PaperLib.Analysis.QuantitativeRectifiability.RieszKernelCalculus

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pillar 1: Carleson Measure Bound and Shell Packing for the Riesz Gradient

This module deduces the localized Carleson square-function estimate
`MeasureTheory.carleson_rieszFieldGrad_of_rieszBound` and bounded-overlap bad-shell packing
`MeasureTheory.sum_measure_badShell_le` from the global $L^2$ off-set Riesz gradient bound.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section CarlesonShellPacking

variable {n : ℕ}

/-- For `E` closed `(n, C)`-ADR and `f = 1_S` on `E`, the Fréchet derivative of
`vectorRieszLayerPotential n E f` at `x ∈ Eᶜ` equals the integral of `rieszKernelDeriv`. -/
lemma fderiv_vectorRieszLayerPotential_indicator {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : MeasurableSet S)
    (hfin : (μH[n].restrict E) S < ⊤) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Eᶜ) :
    fderiv ℝ (vectorRieszLayerPotential n E
        (S.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))) x =
      ∫ y in E ∩ S, rieszKernelDeriv n (x - y) ∂μH[n] := by
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := S.indicator 1
  have hf : MemLp f 2 (μH[n].restrict E) :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ) (Or.inr hfin.ne)
  have hE' : IsADRegularSet n E := ⟨C, hE⟩
  -- Compare coordinatewise on any vector `v`!
  ext v j
  have hL : (fderiv ℝ (vectorRieszLayerPotential n E f) x v) j =
      fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n j) E f) x v := by
    rw [hE'.fderiv_vectorRieszLayerPotential_apply hf hx v]
    simp [Pi.single_apply]
  rw [hL, hE'.fderiv_scalarLayerPotential (isC2OddHomogeneousKernel_rieszCoordKernel n j) hf hx]
  -- Evaluate both Bochner integrals on `(v, j)` using continuous linear maps.
  let eval_v : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ v
  let eval_vj :
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ _ v)
  have hδ_pos : 0 < Metric.infDist x E :=
    (Metric.infDist_pos_iff_notMem_closure hE.nonempty).mp (by rwa [hE.isClosed.closure_eq])
  have hint_sc :
      IntegrableOn (fun y ↦ f y • fderiv ℝ (rieszCoordKernel n j) (x - y)) E μH[n] := by
    have hK := isC2OddHomogeneousKernel_rieszCoordKernel n j
    obtain ⟨M_K, hMK_nn, hMK⟩ := hK.exists_norm_fderiv_le
    have hcont : ContinuousOn (fun y ↦ fderiv ℝ (rieszCoordKernel n j) (x - y)) E :=
      hK.continuousOn_fderiv.comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
    have hmaj : Integrable (S.indicator fun _ ↦ M_K * (Metric.infDist x E) ^ (-(n : ℝ) - 1))
        (μH[n].restrict E) :=
      (integrable_indicator_iff hS).mpr (integrableOn_const hfin.ne)
    refine hmaj.mono'
      ((hf.aestronglyMeasurable).smul (hcont.aestronglyMeasurable hE.isClosed.measurableSet)) ?_
    filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
    by_cases hyS : y ∈ S
    · have hge : Metric.infDist x E ≤ ‖x - y‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy
      have hne : x - y ≠ 0 := norm_pos_iff.mp (hδ_pos.trans_le hge)
      have hbd := (hMK hne).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ_pos hge (by linarith)) hMK_nn)
      simpa [f, hyS, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hMK_nn (Real.rpow_nonneg hδ_pos.le _))] using hbd
    · simp [f, hyS]
  have h1 : (∫ y in E, f y • fderiv ℝ (rieszCoordKernel n j) (x - y) ∂μH[n]) v =
      ∫ y in E, f y * (fderiv ℝ (rieszCoordKernel n j) (x - y) v) ∂μH[n] := by
    change eval_v (∫ y in E, f y • fderiv ℝ (rieszCoordKernel n j) (x - y) ∂μH[n]) = _
    rw [← eval_v.integral_comp_comm hint_sc]
    simp [eval_v]
  rw [h1]
  have hint_vec : IntegrableOn (fun y ↦ rieszKernelDeriv n (x - y)) (E ∩ S) μH[n] := by
    have hcont : ContinuousOn (fun y ↦ rieszKernelDeriv n (x - y)) (E ∩ S) :=
      continuousOn_rieszKernelDeriv.comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ sub_ne_zero.mpr fun h ↦ hx (h ▸ hy.1)
    have hfin' : μH[n] (E ∩ S) < ⊤ := by
      rwa [Measure.restrict_apply hS, inter_comm] at hfin
    refine IntegrableOn.of_bound hfin'
      (hcont.aestronglyMeasurable (hE.isClosed.measurableSet.inter hS))
      (((n : ℝ) + 2) * (Metric.infDist x E) ^ (-(n : ℝ) - 1)) ?_
    filter_upwards [ae_restrict_mem (hE.isClosed.measurableSet.inter hS)] with y hy
    have hge : Metric.infDist x E ≤ ‖x - y‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy.1
    have hne : x - y ≠ 0 := norm_pos_iff.mp (hδ_pos.trans_le hge)
    exact (norm_rieszKernelDeriv_le hne).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ_pos hge (by linarith)) (by positivity))
  have h2 : ((∫ y in E ∩ S, rieszKernelDeriv n (x - y) ∂μH[n]) v) j =
      ∫ y in E ∩ S, (rieszKernelDeriv n (x - y) v) j ∂μH[n] := by
    change eval_vj (∫ y in E ∩ S, rieszKernelDeriv n (x - y) ∂μH[n]) = _
    rw [← eval_vj.integral_comp_comm hint_vec]
    rfl
  rw [h2]
  rw [inter_comm E S, ← Measure.restrict_restrict hS, ← integral_indicator hS]
  have heq : EqOn (fun y ↦ f y * (fderiv ℝ (rieszCoordKernel n j) (x - y) v))
      (S.indicator (fun y ↦ (rieszKernelDeriv n (x - y) v) j)) E := by
    intro y hy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
    have hcoord :
        fderiv ℝ (rieszCoordKernel n j) (x - y) v = (rieszKernelDeriv n (x - y) v) j := by
      have hd : HasFDerivAt (rieszCoordKernel n j)
          ((EuclideanSpace.proj j).comp (rieszKernelDeriv n (x - y))) (x - y) := by
        have hcomp :=
          (EuclideanSpace.proj j).hasFDerivAt.comp (x - y) (hasFDerivAt_rieszLayerKernel hne)
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
        simp [rieszCoordKernel_apply, rieszLayerKernel_coord]
      rw [hd.fderiv]
      rfl
    by_cases hyS : y ∈ S
    · simp [f, hyS, hcoord]
    · simp [f, hyS]
  exact setIntegral_congr_fun hE.isClosed.measurableSet heq

/-- Pillar 1 Carleson bound: if `E ⊆ ℝ^{n+1}` is `(n, C)`-ADR (`n ≥ 1`) and satisfies the
off-set vector Riesz gradient square-function bound with constant `C_Riesz`, then for every
`x₀ ∈ E` and `0 < R`, `H_E = rieszFieldGrad n (μH[n].restrict E)` obeys
`∫⁻ x in ball x₀ R ∩ Eᶜ, ENNReal.ofReal (infDist x E * ‖H_E x‖^2) ≤ C₁ * R^n`. -/
lemma carleson_rieszFieldGrad_of_rieszBound {C C_Riesz : ℝ} (hn : 1 ≤ n)
    (hC_Riesz : 0 < C_Riesz) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ E) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.ball x₀ R ∩ Eᶜ,
        ENNReal.ofReal (Metric.infDist x E *
          ‖rieszFieldGrad n (μH[n].restrict E) x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal
        (2 * C_Riesz * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * (4 : ℝ) ^ n) +
          2 * (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) *
            (2 * (2 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) / 4)) ^ 2 *
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal) *
        ENNReal.ofReal (R ^ n) := by
  have hC : 0 < C := hE.pos_constant
  set C_g : ℝ := (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C
  have hCg_pos : 0 < C_g := by positivity
  have hμ : HasUpperGrowth n C_g (μH[n].restrict E) := hE.hasUpperGrowth_restrict hn
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ (4 * R)
  have hS_meas : MeasurableSet S := measurableSet_ball
  have hS_bound : (μH[n].restrict E) S ≤ ENNReal.ofReal (C_g * (4 * R) ^ n) :=
    hμ.2 x₀ (4 * R) (by positivity)
  have hS_fin : (μH[n].restrict E) S < ⊤ := hS_bound.trans_lt ENNReal.ofReal_lt_top
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := S.indicator 1
  have hf : MemLp f 2 (μH[n].restrict E) :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet (1 : ℝ) (Or.inr hS_fin.ne)
  -- Constant for the tail bound `C_tail / R`.
  set C_tail : ℝ := ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * (2 * (2 : ℝ) ^ n * C_g / 4)
  have hCtail_nn : 0 ≤ C_tail := by positivity
  -- Pointwise splitting on `x ∈ ball x₀ R ∩ Eᶜ`:
  -- `‖H_E x‖^2 ≤ 2 ‖D(R_E f)(x)‖^2 + 2 (C_tail / R)^2`.
  have hpoint : ∀ x ∈ Metric.ball x₀ R ∩ Eᶜ,
      ENNReal.ofReal (Metric.infDist x E * ‖rieszFieldGrad n (μH[n].restrict E) x‖ ^ 2) ≤
        ENNReal.ofReal (2 * (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2)) +
          ENNReal.ofReal (2 * R * (C_tail * R⁻¹) ^ 2) := by
    intro x ⟨hxB, hxEc⟩
    have hδ_pos : 0 < Metric.infDist x E :=
      (Metric.infDist_pos_iff_notMem_closure hE.nonempty).mp (by rwa [hE.isClosed.closure_eq])
    have hball_zero : (μH[n].restrict E) (Metric.ball x (Metric.infDist x E)) = 0 := by
      rw [Measure.restrict_apply measurableSet_ball]
      have hdisj : Metric.ball x (Metric.infDist x E) ∩ E = ∅ := by
        ext y
        simp only [mem_inter_iff, Metric.mem_ball, mem_empty_iff_false, iff_false, not_and]
        intro hyB hyE
        have hle := Metric.infDist_le_dist_of_mem hyE (x := x)
        rw [dist_comm] at hle
        linarith
      rw [hdisj, measure_empty]
    have hint_all : Integrable (fun y ↦ rieszKernelDeriv n (x - y)) (μH[n].restrict E) :=
      integrable_rieszKernelDeriv_of_measure_ball_zero hμ hδ_pos hball_zero
    have hsplit_int : rieszFieldGrad n (μH[n].restrict E) x =
        (∫ y in S, rieszKernelDeriv n (x - y) ∂(μH[n].restrict E)) +
          (∫ y in Sᶜ, rieszKernelDeriv n (x - y) ∂(μH[n].restrict E)) := by
      rw [rieszFieldGrad_def, ← integral_add_compl hS_meas hint_all]
    have hnear_eq : ∫ y in S, rieszKernelDeriv n (x - y) ∂(μH[n].restrict E) =
        fderiv ℝ (vectorRieszLayerPotential n E f) x := by
      rw [Measure.restrict_restrict hS_meas, inter_comm S E,
        fderiv_vectorRieszLayerPotential_indicator hE hS_meas hS_fin hxEc]
    have htail_le : ‖∫ y in Sᶜ, rieszKernelDeriv n (x - y) ∂(μH[n].restrict E)‖ ≤
        C_tail * R⁻¹ := by
      have h := norm_setIntegral_rieszKernelDeriv_tail_le hμ hR hxB
      refine h.trans_eq ?_
      simp only [C_tail]
      field_simp [hR.ne']
    have hnorm_H : ‖rieszFieldGrad n (μH[n].restrict E) x‖ ≤
        ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ + C_tail * R⁻¹ := by
      rw [hsplit_int, hnear_eq]
      exact (norm_add_le _ _).trans (by gcongr)
    have hsq : ‖rieszFieldGrad n (μH[n].restrict E) x‖ ^ 2 ≤
        2 * ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2 +
          2 * (C_tail * R⁻¹) ^ 2 := by
      have h1 : ‖rieszFieldGrad n (μH[n].restrict E) x‖ ^ 2 ≤
          (‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ + C_tail * R⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_H 2
      nlinarith [sq_nonneg (‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ - C_tail * R⁻¹)]
    have hinf_le : Metric.infDist x E ≤ R := by
      calc Metric.infDist x E ≤ dist x x₀ := Metric.infDist_le_dist_of_mem hx₀
        _ ≤ R := (Metric.mem_ball.mp hxB).le
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left hsq hδ_pos.le
    have htail_mul : Metric.infDist x E * (2 * (C_tail * R⁻¹) ^ 2) ≤
        2 * R * (C_tail * R⁻¹) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hinf_le (by positivity : 0 ≤ 2 * (C_tail * R⁻¹) ^ 2)
      linarith
    linarith
  have hdom_meas : MeasurableSet (Metric.ball x₀ R ∩ Eᶜ) :=
    measurableSet_ball.inter hE.isClosed.isOpen_compl.measurableSet
  have hint_le : ∫⁻ x in Metric.ball x₀ R ∩ Eᶜ,
      ENNReal.ofReal (Metric.infDist x E *
        ‖rieszFieldGrad n (μH[n].restrict E) x‖ ^ 2) ∂volume ≤
      (∫⁻ x in Metric.ball x₀ R ∩ Eᶜ,
        ENNReal.ofReal (2 * (Metric.infDist x E *
          ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2)) ∂volume) +
      (∫⁻ _ in Metric.ball x₀ R ∩ Eᶜ,
        ENNReal.ofReal (2 * R * (C_tail * R⁻¹) ^ 2) ∂volume) := by
    refine (setLIntegral_mono' hdom_meas hpoint).trans ?_
    rw [lintegral_add_right _ measurable_const]
  -- Bound the first integral via `hRiesz hf`.
  have hterm1 : ∫⁻ x in Metric.ball x₀ R ∩ Eᶜ,
      ENNReal.ofReal (2 * (Metric.infDist x E *
        ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2)) ∂volume ≤
      ENNReal.ofReal (2 * C_Riesz * (C_g * (4 : ℝ) ^ n)) * ENNReal.ofReal (R ^ n) := by
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmono : ∫⁻ x in Metric.ball x₀ R ∩ Eᶜ,
        ENNReal.ofReal (Metric.infDist x E *
          ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] :=
      (lintegral_mono_set inter_subset_right).trans (hRiesz hf)
    have hf_l2 : ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] ≤
        ENNReal.ofReal (C_g * (4 * R) ^ n) := by
      have heq : ∀ y, ENNReal.ofReal (f y ^ 2) = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
        intro y
        by_cases hy : y ∈ S
        · simp [f, hy]
        · simp [f, hy]
      simp_rw [heq]
      rw [lintegral_indicator hS_meas, setLIntegral_one]
      exact hS_bound
    calc ENNReal.ofReal 2 * ∫⁻ x in Metric.ball x₀ R ∩ Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume
        ≤ ENNReal.ofReal 2 * (ENNReal.ofReal C_Riesz * ENNReal.ofReal (C_g * (4 * R) ^ n)) := by
          gcongr; exact hmono.trans (by gcongr)
      _ = ENNReal.ofReal (2 * C_Riesz * (C_g * (4 : ℝ) ^ n)) * ENNReal.ofReal (R ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_pow]; ring
  -- Bound the second integral via `volume (ball x₀ R) = R^{n+1} * volume (ball 0 1)`.
  have hterm2 : ∫⁻ _ in Metric.ball x₀ R ∩ Eᶜ,
      ENNReal.ofReal (2 * R * (C_tail * R⁻¹) ^ 2) ∂volume ≤
      ENNReal.ofReal (2 * C_tail ^ 2 *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal) *
        ENNReal.ofReal (R ^ n) := by
    rw [setLIntegral_const]
    have hvol : volume (Metric.ball x₀ R ∩ Eᶜ) ≤
        ENNReal.ofReal (R ^ (n + 1)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
      refine (measure_mono inter_subset_left).trans_eq ?_
      rw [Measure.addHaar_ball_of_pos volume x₀ hR, finrank_euclideanSpace_fin]
    have hv_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
        ENNReal.ofReal (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    refine (mul_le_mul_right hvol _).trans_eq ?_
    conv_lhs => rw [hv_eq]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_succ, mul_pow]
    field_simp [hR.ne']
    ring
  refine hint_le.trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Normalized shell Carleson energy of `H_E` on
`{z ∈ ball x (20 * r) | 10^{-M} * r ≤ infDist z E}`. -/
noncomputable def rieszShellSet (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) (M : ℕ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z | z ∈ Metric.ball x (20 * r) ∧ tenScale M * r ≤ Metric.infDist z E}

/-- Scale-normalized off-set Riesz gradient square-function energy on `rieszShellSet E x r M`. -/
noncomputable def rieszShellEnergy (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) (M : ℕ) : ℝ :=
  r ^ (-(n : ℝ)) *
    (∫⁻ z in rieszShellSet E x r M,
      ENNReal.ofReal (Metric.infDist z E *
        ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume).toReal

/-- Bounded overlap of shells across a `NetHierarchy`: every point `z` belongs to
`rieszShellSet E x (10^{-k}) M` for at most `(M + 3) * 41^(n+1)` pairs `(k, x)`. -/
lemma sum_indicator_rieszShellSet_le {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : NetHierarchy K) (hKE : K ⊆ E) (M L : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
      (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
      ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) := by
  by_cases hz : 0 < Metric.infDist z E
  · -- At each scale `k`, if `z ∈ rieszShellSet E x (tenScale k) M`, then:
    -- (1) `tenScale M * tenScale k ≤ infDist z E < 20 * tenScale k`
    -- (so `k` lies in an interval of length `≤ M + 3`), and
    -- (2) `x ∈ closedBall z (20 * tenScale k)`, separated by `tenScale k`.
    let activeK : Finset ℕ := (Finset.range L).filter fun k ↦
      @Decidable.decide
        (tenScale M * tenScale k ≤ Metric.infDist z E ∧
          Metric.infDist z E < 20 * tenScale k) (Classical.propDecidable _)
    have hinner : ∀ k ∈ Finset.range L,
        ∑ x ∈ H.net k,
            (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
          if k ∈ activeK then ENNReal.ofReal ((41 : ℝ) ^ (n + 1)) else 0 := by
      intro k hkL
      by_cases hkA : k ∈ activeK
      · simp only [hkA, ↓reduceIte]
        let nearX : Finset (EuclideanSpace ℝ (Fin (n + 1))) :=
          (H.net k).filter fun x ↦
            @Decidable.decide (z ∈ rieszShellSet E x (tenScale k) M)
              (Classical.propDecidable _)
        have hsum_eq : ∑ x ∈ H.net k,
            (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
            (nearX.card : ℝ≥0∞) := by
          have hind_ite : ∀ x ∈ H.net k,
              (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
              if @Decidable.decide (z ∈ rieszShellSet E x (tenScale k) M)
                  (Classical.propDecidable _) = true then (1 : ℝ≥0∞) else 0 := by
            intro x _
            by_cases hm : z ∈ rieszShellSet E x (tenScale k) M <;> simp [hm]
          rw [Finset.sum_congr rfl hind_ite, ← Finset.sum_filter]
          simp [nearX]
        rw [hsum_eq, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsub : (↑nearX : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
            Metric.closedBall z (20 * tenScale k) := by
          intro x hx
          have hx' : z ∈ rieszShellSet E x (tenScale k) M := by
            simpa [nearX] using (Finset.mem_filter.mp hx).2
          rw [Metric.mem_closedBall, dist_comm]
          exact (Metric.mem_ball.mp hx'.1).le
        have hsep : ∀ a ∈ nearX, ∀ b ∈ nearX, a ≠ b → tenScale k ≤ dist a b :=
          fun a ha b hb ↦
            H.separated k a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        have hcard := card_le_of_separated_subset_closedBall
          (mul_pos (by norm_num) (tenScale_pos k)) (tenScale_pos k) hsub hsep
        refine hcard.trans_eq ?_
        congr 1; field_simp [(tenScale_pos k).ne']; ring
      · simp only [hkA, ↓reduceIte]
        refine (Finset.sum_eq_zero fun x hx ↦ ?_).le
        by_cases hm : z ∈ rieszShellSet E x (tenScale k) M
        · exfalso
          apply hkA
          refine Finset.mem_filter.mpr ⟨hkL, ?_⟩
          have hinf_lt : Metric.infDist z E < 20 * tenScale k := by
            calc Metric.infDist z E
                ≤ dist z x := Metric.infDist_le_dist_of_mem (hKE (H.subset k hx))
              _ < 20 * tenScale k := Metric.mem_ball.mp hm.1
          simp [hm.2, hinf_lt]
        · simp [hm]
    -- Bound `activeK.card ≤ M + 3`: for any `k₁, k₂ ∈ activeK`, `k₂ ≤ k₁ + M + 2`!
    have hcard_K : activeK.card ≤ M + 3 := by
      by_cases hne : activeK.Nonempty
      · let kmin := activeK.min' hne
        have hkmin : kmin ∈ activeK := Finset.min'_mem activeK hne
        have hmin_cond : tenScale M * tenScale kmin ≤ Metric.infDist z E ∧
            Metric.infDist z E < 20 * tenScale kmin := by
          simpa [activeK] using (Finset.mem_filter.mp hkmin).2
        have hsub_Ico : activeK ⊆ Finset.Ico kmin (kmin + M + 3) := by
          intro k hk
          refine Finset.mem_Ico.mpr ⟨Finset.min'_le activeK k hk, ?_⟩
          have hk_cond : tenScale M * tenScale k ≤ Metric.infDist z E ∧
              Metric.infDist z E < 20 * tenScale k := by
            simpa [activeK] using (Finset.mem_filter.mp hk).2
          by_contra hge
          push Not at hge
          -- `k ≥ kmin + M + 3` implies `20 * 10^{-k} < 10^{-M} * 10^{-kmin}`!
          have hpow : tenScale k ≤ tenScale (kmin + M + 3) := dyadicScale_antitone hge
          have hexp : tenScale (kmin + M + 3) =
              tenScale M * tenScale kmin / 1000 := by
            rw [tenScale_succ, tenScale_succ, tenScale_succ, dyadicScale_add]
            ring
          have hpos : 0 < tenScale M * tenScale kmin := by
            have := tenScale_pos M; have := tenScale_pos kmin; positivity
          linarith
        exact (Finset.card_le_card hsub_Ico).trans (by simp [Nat.add_assoc])
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    calc ∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
          (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
        ≤ ∑ k ∈ Finset.range L,
            if k ∈ activeK then ENNReal.ofReal ((41 : ℝ) ^ (n + 1)) else 0 :=
          Finset.sum_le_sum hinner
      _ = (activeK.card : ℝ≥0∞) * ENNReal.ofReal ((41 : ℝ) ^ (n + 1)) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range L).filter (fun k ↦ k ∈ activeK) = activeK := by
            ext k
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro hk; exact (Finset.mem_filter.mp hk).1
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((M : ℝ) + 3) * ENNReal.ofReal ((41 : ℝ) ^ (n + 1)) := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard_K)
      _ = ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  · -- `infDist z E = 0`, so `z ∉ rieszShellSet` for any `k`!
    have h0 : Metric.infDist z E = 0 := le_antisymm (not_lt.mp hz) Metric.infDist_nonneg
    have hzero : ∀ k ∈ Finset.range L, ∀ x ∈ H.net k,
        (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z = 0 := by
      intro k _ x _
      have hnot : z ∉ rieszShellSet E x (tenScale k) M := by
        intro hm
        have hpos : 0 < tenScale M * tenScale k :=
          mul_pos (tenScale_pos M) (tenScale_pos k)
        linarith [hm.2]
      simp [hnot]
    rw [Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun x hx ↦ hzero k hk x hx]
    exact zero_le

/-- Carleson packing of bad `H_E`-shell cubes inside `closedBall 0 4`:
summing `μH[n] (Q)` over all cubes `(k, x)` (`k < L`, `‖x‖ ≤ 3`) with `rieszShellEnergy > η`
is bounded by `C_pack(n, C, C_Riesz, η, M)`! -/
lemma sum_measure_badShell_le {C C_Riesz η : ℝ} (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    (hη : 0 < η) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E) (h0E : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K = E ∩ Metric.closedBall 0 4)
    (H : NetHierarchy K) (M L : ℕ) :
    ∑ k ∈ Finset.range L,
      ∑ x ∈ (H.net k).filter (fun x ↦
        @Decidable.decide (‖x‖ ≤ 3 ∧ η < rieszShellEnergy n E x (tenScale k) M)
          (Classical.propDecidable _)),
        μH[n] (H.cube k x) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ n / η * (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) *
        (2 * C_Riesz * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * (4 : ℝ) ^ n) +
          2 * (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) *
            (2 * (2 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) / 4)) ^ 2 *
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal) *
        (25 : ℝ) ^ n) := by
  have hC : 0 < C := hE.pos_constant
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (Metric.infDist z E * ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2)
  let badNet : ℕ → Finset (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    (H.net k).filter fun x ↦
      @Decidable.decide (‖x‖ ≤ 3 ∧ η < rieszShellEnergy n E x (tenScale k) M)
        (Classical.propDecidable _)
  -- Every shell `rieszShellSet E x (10^{-k}) M` for `‖x‖ ≤ 3` lies in `ball 0 25 ∩ Eᶜ`!
  have hshell_sub : ∀ k (x : EuclideanSpace ℝ (Fin (n + 1))), ‖x‖ ≤ 3 →
      rieszShellSet E x (tenScale k) M ⊆ Metric.ball 0 25 ∩ Eᶜ := by
    intro k x hx3 z ⟨hzB, hzinf⟩
    have hsc : tenScale k ≤ 1 := by
      simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le k)
    refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
    · rw [dist_zero_right]
      have hd : dist z x < 20 * tenScale k := Metric.mem_ball.mp hzB
      have htri : ‖z‖ ≤ ‖x‖ + dist z x := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z x
      linarith
    · intro hzE
      have h0 : Metric.infDist z E = 0 := Metric.infDist_zero_of_mem hzE
      have hpos : 0 < tenScale M * tenScale k :=
        mul_pos (tenScale_pos M) (tenScale_pos k)
      linarith
  have hshell_meas : ∀ k x, MeasurableSet (rieszShellSet E x (tenScale k) M) := fun k x ↦
    measurableSet_ball.inter
      (measurableSet_le measurable_const (Metric.continuous_infDist_pt E).measurable)
  -- For each bad cube `(k, x)`, `μH[n] (Q) ≤ (C * 2^n / η) * ∫⁻_{shell} g`.
  have hbad_term : ∀ k ∈ Finset.range L, ∀ x ∈ badNet k,
      μH[n] (H.cube k x) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
          ∫⁻ z in rieszShellSet E x (tenScale k) M, g z ∂volume := by
    intro k _ x hx
    obtain ⟨hx_net, hx_cond⟩ := Finset.mem_filter.mp hx
    have hcond : ‖x‖ ≤ 3 ∧ η < rieszShellEnergy n E x (tenScale k) M := by
      simpa using hx_cond
    have hupper := (H.hausdorffMeasure_cube_bounds hE hK hdiam k hx_net hcond.1).2
    have hsc_pos : 0 < tenScale k := tenScale_pos k
    have hscn_pos : 0 < (tenScale k) ^ n := pow_pos hsc_pos n
    -- `∫⁻_{shell} g` is finite since `shell ⊆ ball 0 25 ∩ Eᶜ` and Carleson gives finiteness.
    have hcarl25 := carleson_rieszFieldGrad_of_rieszBound hn hC_Riesz hE hRiesz h0E
      (by norm_num : (0 : ℝ) < 25)
    have hshell_fin : (∫⁻ z in rieszShellSet E x (tenScale k) M, g z ∂volume) ≠ ⊤ :=
      ((lintegral_mono_set (hshell_sub k x hcond.1)).trans hcarl25).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) |>.ne
    have hreal_gt : η * (tenScale k) ^ n <
        (∫⁻ z in rieszShellSet E x (tenScale k) M, g z ∂volume).toReal := by
      have hEgt := hcond.2
      unfold rieszShellEnergy at hEgt
      rw [Real.rpow_neg hsc_pos.le, Real.rpow_natCast] at hEgt
      have hmul := mul_lt_mul_of_pos_right hEgt hscn_pos
      have hcancel :
          ((tenScale k) ^ n)⁻¹ *
            (∫⁻ z in rieszShellSet E x (tenScale k) M, g z ∂volume).toReal *
            (tenScale k) ^ n =
          (∫⁻ z in rieszShellSet E x (tenScale k) M, g z ∂volume).toReal := by
        field_simp [hscn_pos.ne']
      exact hmul.trans_eq hcancel
    have henn_le : ENNReal.ofReal ((tenScale k) ^ n) ≤
        ENNReal.ofReal (η⁻¹) *
          ∫⁻ z in rieszShellSet E x (tenScale k) M, g z ∂volume := by
      rw [← ENNReal.ofReal_toReal hshell_fin, ← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hη, mul_comm]
      exact hreal_gt.le
    refine hupper.trans ?_
    rw [mul_pow, show C * ((2 : ℝ) ^ n * (tenScale k) ^ n) =
        (C * (2 : ℝ) ^ n) * (tenScale k) ^ n by ring,
      ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (C * (2 : ℝ) ^ n) * ENNReal.ofReal ((tenScale k) ^ n)
        ≤ ENNReal.ofReal (C * (2 : ℝ) ^ n) *
            (ENNReal.ofReal (η⁻¹) *
              ∫⁻ z in rieszShellSet E x (tenScale k) M, g z ∂volume) := by gcongr
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
            ∫⁻ z in rieszShellSet E x (tenScale k) M, g z ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
  -- Sum over all bad cubes and swap finite sum with `lintegral`!
  have hsum1 : ∑ k ∈ Finset.range L, ∑ x ∈ badNet k, μH[n] (H.cube k x) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
        ∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
          ∫⁻ z in Metric.ball 0 25 ∩ Eᶜ,
            (rieszShellSet E x (tenScale k) M).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) z * g z ∂volume := by
    calc ∑ k ∈ Finset.range L, ∑ x ∈ badNet k, μH[n] (H.cube k x)
        ≤ ∑ k ∈ Finset.range L, ∑ x ∈ badNet k,
            ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
              ∫⁻ z in rieszShellSet E x (tenScale k) M, g z ∂volume :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun x hx ↦ hbad_term k hk x hx
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
            ∑ k ∈ Finset.range L, ∑ x ∈ badNet k,
              ∫⁻ z in rieszShellSet E x (tenScale k) M, g z ∂volume := by
          simp_rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
            ∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
              ∫⁻ z in Metric.ball 0 25 ∩ Eᶜ,
                (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
                  g z ∂volume := by
          gcongr with k _
          refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
          have hx3 : ‖x‖ ≤ 3 := by
            have := (Finset.mem_filter.mp hx).2
            exact (by simpa using this : ‖x‖ ≤ 3 ∧ _).1
          rw [← lintegral_indicator (hshell_meas k x)]
          have hind : ∀ z, (rieszShellSet E x (tenScale k) M).indicator g z =
              (rieszShellSet E x (tenScale k) M).indicator
                (fun _ ↦ (1 : ℝ≥0∞)) z * g z := by
            intro z
            by_cases hz : z ∈ rieszShellSet E x (tenScale k) M <;> simp [hz]
          simp_rw [hind]
          have hsub_ind : ∀ z,
              (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * g z =
              (Metric.ball 0 25 ∩ Eᶜ).indicator
                (fun w ↦ (rieszShellSet E x (tenScale k) M).indicator
                  (fun _ ↦ (1 : ℝ≥0∞)) w * g w) z := by
            intro z
            by_cases hz : z ∈ rieszShellSet E x (tenScale k) M
            · simp [hz, hshell_sub k x hx3 hz]
            · by_cases hB : z ∈ Metric.ball 0 25 ∩ Eᶜ <;> simp [hz, hB]
          rw [lintegral_congr hsub_ind,
            lintegral_indicator (measurableSet_ball.inter hE.isClosed.isOpen_compl.measurableSet)]
  -- Pull the finite double sum inside the integral and apply bounded overlap + Carleson!
  set S_open : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball 0 25 ∩ Eᶜ
  have hS_open : IsOpen S_open := Metric.isOpen_ball.inter hE.isClosed.isOpen_compl
  have hS_meas : MeasurableSet S_open := hS_open.measurableSet
  have hμ_ug : HasUpperGrowth n ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) (μH[n].restrict E) :=
    hE.hasUpperGrowth_restrict hn
  have hg_cont : ContinuousOn g S_open := by
    intro z hz
    have hδ_pos : 0 < Metric.infDist z E :=
      (Metric.infDist_pos_iff_notMem_closure hE.nonempty).mp
        (by rw [hE.isClosed.closure_eq]; exact hz.2)
    have hball_zero : (μH[n].restrict E) (Metric.ball z (Metric.infDist z E)) = 0 := by
      rw [Measure.restrict_apply measurableSet_ball]
      have hdisj : Metric.ball z (Metric.infDist z E) ∩ E = ∅ := by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hyB hyE
        exact (Metric.mem_ball.mp hyB).not_ge
          (by rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hyE)
      rw [hdisj, measure_empty]
    have hH_cont : ContinuousAt (rieszFieldGrad n (μH[n].restrict E)) z :=
      continuousAt_rieszFieldGrad hμ_ug hδ_pos hball_zero
    have hg_at : ContinuousAt g z :=
      ENNReal.continuous_ofReal.continuousAt.comp
        ((Metric.continuous_infDist_pt E).continuousAt.mul ((hH_cont.norm).pow 2))
    exact hg_at.continuousWithinAt
  have hg_aemeas : AEMeasurable g (volume.restrict S_open) :=
    (hg_cont.aestronglyMeasurable hS_meas).aemeasurable
  have hind_aemeas : ∀ k x,
      AEMeasurable (fun z ↦
        (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * g z)
        (volume.restrict S_open) := fun k x ↦
    (measurable_const.indicator (hshell_meas k x)).aemeasurable.mul hg_aemeas
  have hsum_swap :
      ∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
          ∫⁻ z in S_open,
            (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * g z
            ∂volume =
      ∫⁻ z in S_open,
          (∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
            (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) * g z
          ∂volume := by
    have h1 : ∀ k ∈ Finset.range L,
        ∑ x ∈ H.net k,
          ∫⁻ z in S_open,
            (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * g z
            ∂volume =
        ∫⁻ z in S_open,
          ∑ x ∈ H.net k,
            (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * g z
          ∂volume := fun k _ ↦
      (lintegral_finsetSum' (H.net k) fun x _ ↦ hind_aemeas k x).symm
    have houter := (lintegral_finsetSum' (Finset.range L)
      (f := fun k z ↦ ∑ x ∈ H.net k,
        (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * g z)
      fun k _ ↦ by
        convert Finset.aemeasurable_sum (H.net k) fun x _ ↦ hind_aemeas k x using 1
        ext z; simp [Finset.sum_apply]).symm
    rw [Finset.sum_congr rfl h1, houter]
    refine lintegral_congr fun z ↦ ?_
    simp_rw [Finset.sum_mul]
  have hKE : K ⊆ E := hK ▸ inter_subset_left
  have hcarl := carleson_rieszFieldGrad_of_rieszBound hn hC_Riesz hE hRiesz h0E
    (by norm_num : (0 : ℝ) < 25)
  refine hsum1.trans ?_
  rw [hsum_swap]
  have hmono :
      ∫⁻ z in S_open,
          (∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
            (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) * g z
          ∂volume ≤
      ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) *
        ∫⁻ z in S_open, g z ∂volume := by
    calc ∫⁻ z in S_open,
          (∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
            (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) * g z
          ∂volume
        ≤ ∫⁻ z in S_open,
            ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) * g z ∂volume :=
          lintegral_mono fun z ↦ by
            gcongr; exact sum_indicator_rieszShellSet_le H hKE M L z
      _ = ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) *
            ∫⁻ z in S_open, g z ∂volume :=
          lintegral_const_mul'' _ hg_aemeas
  calc ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
        ∫⁻ z in S_open,
          (∑ k ∈ Finset.range L, ∑ x ∈ H.net k,
            (rieszShellSet E x (tenScale k) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) * g z
          ∂volume
      ≤ ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
          (ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) *
            ∫⁻ z in S_open, g z ∂volume) := by gcongr
    _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ n / η) *
          (ENNReal.ofReal (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) *
            (ENNReal.ofReal
              (2 * C_Riesz * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * (4 : ℝ) ^ n) +
                2 * (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) *
                  (2 * (2 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) / 4)) ^ 2 *
                  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal) *
              ENNReal.ofReal ((25 : ℝ) ^ n))) := by
          gcongr
    _ = ENNReal.ofReal (C * (2 : ℝ) ^ n / η * (((M : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) *
          (2 * C_Riesz * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * (4 : ℝ) ^ n) +
            2 * (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) *
              (2 * (2 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) / 4)) ^ 2 *
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal) *
          (25 : ℝ) ^ n) := by
          rw [← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]

end CarlesonShellPacking

end MeasureTheory
