/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoApprox
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Arzelà–Ascoli Compactness & Diagonalization for Approximate Boltzmann Solutions

Establishes uniform $L^\infty$ bounds on phase-space derivatives
(`exists_unif_phasePartialDeriv_bound`) and compact-in-$v$ bounds on `guoPdeRhs`
(`exists_unif_guoPdeRhs_bound_on_ball`) for `IsGuoApproxPdeSolOn` solutions, deduces Lipschitz
equicontinuity on compact boxes `PhaseBox d K`, and extracts via Arzelà–Ascoli and Cantor
diagonalization a subsequence that is uniformly Cauchy on
$[0, K] \times \mathbb{T}^d \times \overline{B}_K$ for every $K \in \mathbb{N}$ and all
phase-space derivatives up to order $m$ (`exists_unif_cauchy_subseq_phaseDerivs`).
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section ArzelaCompact

/-- Unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ i : Fin d, u i ∈ Set.Icc (0 : ℝ) 1}

lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  have hpi : IsCompact (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : e '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = unitCube d := by
    ext u
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, unitCube,
      Set.mem_ofPred_eq, e]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i
    · intro hu
      refine ⟨u, hu, ?_⟩
      ext i; rfl
  rw [← himg]
  exact hpi.image e.continuous

lemma exists_unitCube_toUnitAddTorus {d : ℕ} (x : UnitAddTorus (Fin d)) :
    ∃ u ∈ unitCube d, toUnitAddTorus u = x := by
  let u_raw : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ Quotient.out (x i)
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ Int.fract (u_raw i)
  refine ⟨u, fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  ext i
  rw [toUnitAddTorus_apply]
  have hq : (u_raw i : UnitAddCircle) = x i := by
    dsimp only [u_raw]; exact Quotient.out_eq (x i)
  have hdiff : u i - u_raw i = ((-⌊u_raw i⌋ : ℤ) : ℝ) := by
    dsimp only [u]; rw [Int.fract]; push_cast; ring
  have hmk : (u i : UnitAddCircle) = (u_raw i : UnitAddCircle) := by
    rw [QuotientAddGroup.eq_iff_sub_mem, hdiff]
    exact ⟨(-⌊u_raw i⌋ : ℤ), by simp⟩
  rw [hmk, hq]

lemma continuous_guoGammaPhaseShiftOp_unit_qM {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (a b₀ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) a b₀
        (qM d) (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 v) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    volume.prod (sphereSurfaceMeasure d)
  let F : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun v p ↦
    ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * 1 *
      (qM d (v - p.1) * 1 * 1)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) a b₀
        (qM d) (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 v) = fun v ↦ ∫ p, F v p ∂μ := by
    ext v; rfl
  rw [heq, continuous_iff_continuousAt]
  intro v₀
  let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
  let bound : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    C_exp * (‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| *
      Real.exp (-‖v₀ - p.1‖ ^ 2 / 16))
  refine continuousAt_of_dominated (μ := μ) (F := F) (x₀ := v₀) (bound := bound)
    ?_ ?_ ?_ ?_
  · refine .of_forall fun v ↦ Measurable.aestronglyMeasurable ?_
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ γ) := (continuous_norm.comp continuous_fst).measurable.pow_const γ
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)) :=
      (measurable_symCutoffProfile b).comp
        (continuous_inner.measurable.div (continuous_norm.comp continuous_fst).measurable)
    have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        qM d (v - p.1)) :=
      ((contDiff_qM d).continuous.comp (continuous_const.sub continuous_fst)).measurable
    exact ((hm1.mul hm2).mul measurable_const).mul
      ((hm3.mul measurable_const).mul measurable_const)
  · refine Eventually.mono (Metric.ball_mem_nhds v₀ zero_lt_one)
        fun v hv ↦ .of_forall fun p ↦ ?_
    have hq := qM_ball_le v₀ (w := p.1) hv
    rw [Real.norm_eq_abs]
    dsimp only [F, bound]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_one,
      abs_of_pos (qM_pos _), mul_one, mul_one, mul_one]
    calc ‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| * qM d (v - p.1)
        ≤ ‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| *
            (C_exp * Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) := by gcongr
      _ = C_exp * (‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| *
            Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) := by ring
  · exact (integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁
      (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb) v₀).const_mul _
  · refine .of_forall fun p ↦ Continuous.continuousAt ?_
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ qM d (v - p.1)) :=
      (contDiff_qM d).continuous.comp (continuous_id.sub continuous_const)
    exact by fun_prop

lemma continuous_guoK1Split_unit_qM {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      guoK1Split d γ b (qM d) (qM d) (fun _ ↦ 1) v) := by
  have hint_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      (∫ vStar : EuclideanSpace ℝ (Fin d), ‖v - vStar‖ ^ γ * qM d vStar * 1) =
        ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ γ * qM d (v - w) := fun v ↦ by
    rw [← integral_sub_left_eq_self
      (fun vStar ↦ ‖v - vStar‖ ^ γ * qM d vStar * (1 : ℝ)) volume v]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; rw [sub_sub_cancel, mul_one]
  have heq : (fun v ↦ guoK1Split d γ b (qM d) (qM d) (fun _ ↦ 1) v) =
      fun v ↦ gradCutoffConst d b * qM d v *
        ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ γ * qM d (v - w) := by
    ext v; rw [guoK1Split_def, hint_eq]
  rw [heq]
  refine (continuous_const.mul (contDiff_qM d).continuous).mul
    (continuous_iff_continuousAt.mpr fun v₀ ↦ ?_)
  let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    C_exp * (‖w‖ ^ γ * Real.exp (-‖v₀ - w‖ ^ 2 / 16))
  refine continuousAt_of_dominated (μ := volume)
    (F := fun v w ↦ ‖w‖ ^ γ * qM d (v - w)) (x₀ := v₀) (bound := bound) ?_ ?_ ?_ ?_
  · refine .of_forall fun v ↦ Measurable.aestronglyMeasurable ?_
    exact (continuous_norm.measurable.pow_const γ).mul
      ((contDiff_qM d).continuous.comp (continuous_const.sub continuous_id)).measurable
  · refine Eventually.mono (Metric.ball_mem_nhds v₀ zero_lt_one)
        fun v hv ↦ .of_forall fun w ↦ ?_
    have hq := qM_ball_le v₀ (w := w) hv
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_pos (qM_pos _)]
    calc ‖w‖ ^ γ * qM d (v - w)
        ≤ ‖w‖ ^ γ * (C_exp * Real.exp (-‖v₀ - w‖ ^ 2 / 16)) := by gcongr
      _ = bound w := by dsimp only [bound]; ring
  · exact (integrable_rpow_norm_exp_div_16 hγ₀ hγ₁ v₀).const_mul _
  · refine .of_forall fun w ↦ Continuous.continuousAt ?_
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ qM d (v - w)) :=
      (contDiff_qM d).continuous.comp (continuous_id.sub continuous_const)
    exact continuous_const.mul hc

/-- Uniform collision-operator majorant induced by the unit spatial/velocity weight `qM`. -/
noncomputable def unitMajorantG (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) (gainShiftA d) (gainShiftB d)
    (qM d) (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 v

lemma continuous_unitMajorantG {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    Continuous (unitMajorantG d γ b) :=
  continuous_guoGammaPhaseShiftOp_unit_qM hd hγ₀ hγ₁ hb (gainShiftA d) (gainShiftB d)

private lemma integrable_unitMajorantG_integrand {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * 1 *
        (qM d (v - p.1) * 1 * 1))
      (volume.prod (sphereSurfaceMeasure d)) := by
  let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
  have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ) := (continuous_norm.comp continuous_fst).measurable.pow_const γ
  have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)) :=
    (measurable_symCutoffProfile b).comp
      (continuous_inner.measurable.div (continuous_norm.comp continuous_fst).measurable)
  have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      qM d (v - p.1)) :=
    ((contDiff_qM d).continuous.comp (continuous_const.sub continuous_fst)).measurable
  have hmaj := (integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁
    (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb) v).const_mul C_exp
  refine hmaj.mono'
    ((((hm1.mul hm2).mul measurable_const).mul
      ((hm3.mul measurable_const).mul measurable_const)).aestronglyMeasurable)
    (.of_forall fun p ↦ ?_)
  have hq := qM_ball_le v (w := p.1) (Metric.mem_ball_self zero_lt_one)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_one,
    abs_of_pos (qM_pos _), mul_one, mul_one, mul_one]
  calc ‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| * qM d (v - p.1)
      ≤ ‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| *
          (C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) := by gcongr
    _ = C_exp * (‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| *
          Real.exp (-‖v - p.1‖ ^ 2 / 16)) := by ring

private lemma guoGammaPhaseShiftOp_thetaR_unit_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (R : ℝ)
    (a b₀ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) a b₀
      (qM d) (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 v ≤ unitMajorantG d γ b v := by
  rw [guoGammaPhaseShiftOp_def, unitMajorantG, guoGammaPhaseShiftOp_def]
  refine integral_mono_of_nonneg (.of_forall fun p ↦ ?_)
    (integrable_unitMajorantG_integrand hd hγ₀ hγ₁ hb v) (.of_forall fun p ↦ ?_)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (thetaR_nonneg γ R p.1))
      (mul_nonneg (mul_nonneg (qM_pos _).le zero_le_one) zero_le_one)
  · simp only [mul_one]
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (thetaR_le_one hγ₀ R p.1)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg p.1) γ)
          (symCutoffProfile_nonneg b (inner ℝ p.1 p.2 / ‖p.1‖))))
      (qM_pos _).le

private lemma guoK2GainSplit_unit_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoK2GainSplit d γ (symCutoffProfile b) (qM d)
      (fun w ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w) (fun _ ↦ 1) v ≤ unitMajorantG d γ b v := by
  let f₂₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
  have hf₂₀_bd : ∀ w, 0 ≤ f₂₀ w ∧ f₂₀ w ≤ 1 := fun w ↦ by
    refine ⟨mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos w).le, ?_⟩
    have h1 : (1 + ‖w‖ ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖w‖])
    calc f₂₀ w ≤ 1 * qM d w := mul_le_mul_of_nonneg_right h1 (qM_pos w).le
      _ = qM d w := one_mul _
      _ ≤ 1 := qM_le_one w
  let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    volume.prod (sphereSurfaceMeasure d)
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
      qM d q.1 * f₂₀ (elasticPostVelStar v q.1 q.2) * 1
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * 1 *
      (qM d (v - p.1) * 1 * 1)
  have hG_int : Integrable G μ := integrable_unitMajorantG_integrand hd hγ₀ hγ₁ hb v
  let e : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.subLeft v).prodCongr (MeasurableEquiv.refl _)
  have he_mp : MeasurePreserving e μ μ :=
    (Measure.measurePreserving_sub_left volume v).prod (MeasurePreserving.id _)
  have hG_comp : Integrable (fun q ↦ G (e q)) μ :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hG_int
  have hF_meas : Measurable F := by
    have hm1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - q.1‖ ^ γ) :=
      ((continuous_const.sub continuous_fst).norm.measurable.pow_const γ)
    have hm2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖)) :=
      (measurable_symCutoffProfile b).comp
        (((continuous_const.sub continuous_fst).inner continuous_snd).measurable.div
          (continuous_const.sub continuous_fst).norm.measurable)
    have hm3 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        qM d q.1) := ((contDiff_qM d).continuous.comp continuous_fst).measurable
    have hm4 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f₂₀ (elasticPostVelStar v q.1 q.2)) := by
      have hf20_c : Continuous f₂₀ :=
        ((continuous_const.add (continuous_norm.pow 2)).inv₀
          (fun w ↦ show (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 from ne_of_gt (by positivity))).mul
          (contDiff_qM d).continuous
      have hpost_c : Continuous
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            elasticPostVelStar v q.1 q.2) := by
        simp only [elasticPostVelStar_apply]
        exact continuous_fst.add ((Continuous.inner (𝕜 := ℝ)
          (continuous_const.sub continuous_fst) continuous_snd).smul continuous_snd)
      exact (hf20_c.comp hpost_c).measurable
    exact (((hm1.mul hm2).mul hm3).mul hm4).mul measurable_const
  have hF_int : Integrable F μ := by
    refine hG_comp.mono' hF_meas.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    have hnn : 0 ≤ F q := mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _))
      (qM_pos _).le) (hf₂₀_bd _).1) zero_le_one
    rw [Real.norm_of_nonneg hnn]
    have heq_e : e q = (v - q.1, q.2) := rfl
    dsimp only [F, G]
    rw [heq_e, sub_sub_cancel]
    simp only [mul_one]
    have hcoeff_nn : 0 ≤ ‖v - q.1‖ ^ γ *
        symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) * qM d q.1 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (symCutoffProfile_nonneg b _)) (qM_pos _).le
    calc ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
          qM d q.1 * f₂₀ (elasticPostVelStar v q.1 q.2)
        ≤ ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
            qM d q.1 * 1 := mul_le_mul_of_nonneg_left (hf₂₀_bd _).2 hcoeff_nn
      _ = ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
            qM d q.1 := mul_one _
  rw [guoK2GainSplit_def]
  change (∫ vStar, ∫ uω, F (vStar, uω) ∂sphereSurfaceMeasure d) ≤ unitMajorantG d γ b v
  rw [← integral_prod F hF_int, unitMajorantG, guoGammaPhaseShiftOp_def]
  change (∫ q, F q ∂μ) ≤ ∫ p, G p ∂μ
  rw [← he_mp.integral_comp e.measurableEmbedding G]
  refine integral_mono hF_int hG_comp fun q ↦ ?_
  have heq_e : e q = (v - q.1, q.2) := rfl
  dsimp only [F, G]
  rw [heq_e, sub_sub_cancel]
  simp only [mul_one]
  have hcoeff_nn : 0 ≤ ‖v - q.1‖ ^ γ *
      symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) * qM d q.1 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (qM_pos _).le
  calc ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
        qM d q.1 * f₂₀ (elasticPostVelStar v q.1 q.2)
      ≤ ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
          qM d q.1 * 1 := mul_le_mul_of_nonneg_left (hf₂₀_bd _).2 hcoeff_nn
    _ = ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
          qM d q.1 := mul_one _

private lemma guoK2StarSplit_unit_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoK2StarSplit d γ (symCutoffProfile b) (qM d)
      (fun w ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w) (fun _ ↦ 1) v ≤ unitMajorantG d γ b v := by
  let f₂₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
  have hf₂₀_bd : ∀ w, 0 ≤ f₂₀ w ∧ f₂₀ w ≤ 1 := fun w ↦ by
    refine ⟨mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos w).le, ?_⟩
    have h1 : (1 + ‖w‖ ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖w‖])
    calc f₂₀ w ≤ 1 * qM d w := mul_le_mul_of_nonneg_right h1 (qM_pos w).le
      _ = qM d w := one_mul _
      _ ≤ 1 := qM_le_one w
  let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    volume.prod (sphereSurfaceMeasure d)
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
      qM d q.1 * f₂₀ (elasticPostVel v q.1 q.2) * 1
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * 1 *
      (qM d (v - p.1) * 1 * 1)
  have hG_int : Integrable G μ := integrable_unitMajorantG_integrand hd hγ₀ hγ₁ hb v
  let e : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.subLeft v).prodCongr (MeasurableEquiv.refl _)
  have he_mp : MeasurePreserving e μ μ :=
    (Measure.measurePreserving_sub_left volume v).prod (MeasurePreserving.id _)
  have hG_comp : Integrable (fun q ↦ G (e q)) μ :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hG_int
  have hF_meas : Measurable F := by
    have hm1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - q.1‖ ^ γ) :=
      ((continuous_const.sub continuous_fst).norm.measurable.pow_const γ)
    have hm2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖)) :=
      (measurable_symCutoffProfile b).comp
        (((continuous_const.sub continuous_fst).inner continuous_snd).measurable.div
          (continuous_const.sub continuous_fst).norm.measurable)
    have hm3 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        qM d q.1) := ((contDiff_qM d).continuous.comp continuous_fst).measurable
    have hm4 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f₂₀ (elasticPostVel v q.1 q.2)) := by
      have hf20_c : Continuous f₂₀ :=
        ((continuous_const.add (continuous_norm.pow 2)).inv₀
          (fun w ↦ show (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 from ne_of_gt (by positivity))).mul
          (contDiff_qM d).continuous
      have hpost_c : Continuous
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            elasticPostVel v q.1 q.2) := by
        simp only [elasticPostVel_apply]
        exact continuous_const.sub ((Continuous.inner (𝕜 := ℝ)
          (continuous_const.sub continuous_fst) continuous_snd).smul continuous_snd)
      exact (hf20_c.comp hpost_c).measurable
    exact (((hm1.mul hm2).mul hm3).mul hm4).mul measurable_const
  have hF_int : Integrable F μ := by
    refine hG_comp.mono' hF_meas.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    have hnn : 0 ≤ F q := mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _))
      (qM_pos _).le) (hf₂₀_bd _).1) zero_le_one
    rw [Real.norm_of_nonneg hnn]
    have heq_e : e q = (v - q.1, q.2) := rfl
    dsimp only [F, G]
    rw [heq_e, sub_sub_cancel]
    simp only [mul_one]
    have hcoeff_nn : 0 ≤ ‖v - q.1‖ ^ γ *
        symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) * qM d q.1 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (symCutoffProfile_nonneg b _)) (qM_pos _).le
    calc ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
          qM d q.1 * f₂₀ (elasticPostVel v q.1 q.2)
        ≤ ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
            qM d q.1 * 1 := mul_le_mul_of_nonneg_left (hf₂₀_bd _).2 hcoeff_nn
      _ = ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
            qM d q.1 := mul_one _
  rw [guoK2StarSplit_def]
  change (∫ vStar, ∫ uω, F (vStar, uω) ∂sphereSurfaceMeasure d) ≤ unitMajorantG d γ b v
  rw [← integral_prod F hF_int, unitMajorantG, guoGammaPhaseShiftOp_def]
  change (∫ q, F q ∂μ) ≤ ∫ p, G p ∂μ
  rw [← he_mp.integral_comp e.measurableEmbedding G]
  refine integral_mono hF_int hG_comp fun q ↦ ?_
  have heq_e : e q = (v - q.1, q.2) := rfl
  dsimp only [F, G]
  rw [heq_e, sub_sub_cancel]
  simp only [mul_one]
  have hcoeff_nn : 0 ≤ ‖v - q.1‖ ^ γ *
      symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) * qM d q.1 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (qM_pos _).le
  calc ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
        qM d q.1 * f₂₀ (elasticPostVel v q.1 q.2)
      ≤ ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
          qM d q.1 * 1 := mul_le_mul_of_nonneg_left (hf₂₀_bd _).2 hcoeff_nn
    _ = ‖v - q.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - q.1) q.2 / ‖v - q.1‖) *
          qM d q.1 := mul_one _

private lemma guoK1Split_unit_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoK1Split d γ b (qM d) (fun w ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w) (fun _ ↦ 1) v ≤
      guoK1Split d γ b (qM d) (qM d) (fun _ ↦ 1) v := by
  rw [guoK1Split_def, guoK1Split_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (gradCutoffConst_pos hd hb).le (qM_pos v).le)
  obtain ⟨_, _, hint⟩ := integral_norm_sub_rpow_mul_qM_le hd hγ₀ hγ₁ hb
  simp only [mul_one]
  refine integral_mono_of_nonneg
    (.of_forall fun w ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (inv_nonneg.mpr (by linarith [sq_nonneg ‖w‖] : (0 : ℝ) ≤ 1 + ‖w‖ ^ 2))
        (qM_pos w).le))
    ?_ (.of_forall fun w ↦ ?_)
  · simpa only [mul_one] using (hint v).1
  · have h1 : (1 + ‖w‖ ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖w‖])
    calc ‖v - w‖ ^ γ * ((1 + ‖w‖ ^ 2)⁻¹ * qM d w)
        ≤ ‖v - w‖ ^ γ * (1 * qM d w) := by gcongr; exact (qM_pos w).le
      _ = ‖v - w‖ ^ γ * qM d w := by rw [one_mul]

lemma exists_unif_phasePartialDeriv_bound {d m : ℕ}
    {hSeq : ℕ → ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h_sm : ∀ n, ∀ t ≥ 0, IsPhaseSmooth d ∞ (hSeq n t))
    (h_fin : ∀ n, ∀ t ≥ 0, ∀ k : ℕ, phaseSobolevENorm k (hSeq n t) < ⊤)
    {B : ℝ} (_hB_nn : 0 ≤ B)
    (h_bd : ∀ n, ∀ t ≥ 0, phaseNormSq d (m + (d + 2)) (hSeq n t) ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ t ≥ 0, ∀ α β : Fin d → ℕ,
      ∑ i, α i + ∑ i, β i ≤ m →
        ∀ x v, |phasePartialDeriv α β (hSeq n t) x v| ≤ M := by
  let C_so : ℝ := phaseSobolevLinfConst d * Real.sqrt ((phaseMultiIndices d (d + 2)).card : ℝ)
  let M : ℝ := C_so * Real.sqrt B
  have hC_nn : 0 ≤ C_so := mul_nonneg (phaseSobolevLinfConst_nonneg d) (Real.sqrt_nonneg _)
  refine ⟨M, mul_nonneg hC_nn (Real.sqrt_nonneg B), fun n t ht α β hord x v ↦ ?_⟩
  have h1 := abs_phasePartialDeriv_le_of_phaseNormSq d (h_sm n t ht) (h_fin n t ht) α β x v
  have h2 : phaseNormSq d (∑ i, α i + ∑ i, β i + (d + 2)) (hSeq n t) ≤ B :=
    (phaseNormSq_mono (by omega) (hSeq n t)).trans (h_bd n t ht)
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hC_nn)

lemma exists_unif_guoPdeRhs_bound_on_ball {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (K M_inf : ℝ) (hK_nn : 0 ≤ K) (hM_nn : 0 ≤ M_inf) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ {R : ℝ}, 0 < R →
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ H → (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
        (∀ α' β' : Fin d → ℕ, ∑ i, α' i + ∑ i, β' i ≤ m + 1 →
          ∀ x w, |phasePartialDeriv α' β' H x w| ≤ M_inf) →
        ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
          ∀ x, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
            |phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) H) x v| ≤ C_K := by
  let S_ball : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 K
  have hS_cp : IsCompact S_ball := isCompact_closedBall 0 K
  have hS_ne : S_ball.Nonempty := ⟨0, Metric.mem_closedBall_self hK_nn⟩
  obtain ⟨MG, hMG⟩ := hS_cp.exists_bound_of_continuousOn
    (continuous_unitMajorantG hd hγ₀ hγ₁ hb).continuousOn
  obtain ⟨MK1, hMK1⟩ := hS_cp.exists_bound_of_continuousOn
    (continuous_guoK1Split_unit_qM hγ₀ hγ₁ b).continuousOn
  let MG' : ℝ := max MG 0
  let MK1' : ℝ := max MK1 0
  have hMG_bd : ∀ v ∈ S_ball, unitMajorantG d γ b v ≤ MG' := fun v hv ↦
    (le_abs_self _).trans ((hMG v hv).trans (le_max_left _ _))
  have hMK1_bd : ∀ v ∈ S_ball, guoK1Split d γ b (qM d) (qM d) (fun _ ↦ 1) v ≤ MK1' :=
    fun v hv ↦ (le_abs_self _).trans ((hMK1 v hv).trans (le_max_left _ _))
  have hν_sm : IsPhaseSmooth d ∞ (fun (_ : UnitAddTorus (Fin d)) w ↦
      guoCollisionFreq d γ b w) :=
    fun _ ↦ (contDiff_guoCollisionFreq hγ₀ hγ₁ b).comp contDiff_snd
  let P_m : Finset ((Fin d → ℕ) × (Fin d → ℕ)) := phaseMultiIndices d m
  let nuBound : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    let S := (phasePartialDeriv_velFun_mul (d := d) p.1 p.2).choose
    let c := (phasePartialDeriv_velFun_mul (d := d) p.1 p.2).choose_spec.choose
    let Cν0 := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) K
        ).exists_bound_of_continuousOn
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.continuousOn)).choose
    Cν0 + ∑ q ∈ S, |c q| *
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) K).exists_bound_of_continuousOn
        ((contDiff_velOnlyMultiDeriv (k := 0) q.1
          ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le
            (by simp))).continuous.continuousOn)).choose
  choose C_f hCf_nn hCf_bd using fun q : Fin d → ℕ ↦
    exists_velOnlyMultiDeriv_sqrtM_f2_maj (d := d) q
  have hCf_qM : ∀ q w,
      |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w| ≤
        C_f q * qM d w := fun q w ↦ by
    refine (hCf_bd q w).trans (mul_le_mul_of_nonneg_left ?_ (hCf_nn q))
    have hpos : (1 : ℝ) ≤ 1 + ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
    calc (1 + ‖w‖ ^ 2)⁻¹ * qM d w ≤ 1 * qM d w :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpos) (qM_pos w).le
      _ = qM d w := one_mul _
  let kBound : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    let L_K := (exists_multiDeriv_guoKSplit hd hγ₀ hγ₁ hb p.2).choose
    (C_f 0 * C_f 0 + (L_K.map fun t ↦ C_f t.1 * C_f t.2.1).sum) * (2 * MG' + MK1')
  let gBound : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    if hm : 1 ≤ ∑ i, p.1 i + ∑ i, p.2 i then
      let L_g := (exists_phasePartialDeriv_guoGammaWith (d := d) p.1 p.2 hm).choose
      (2 + (L_g.map fun t ↦ C_f t.1).sum) * (2 * MG')
    else 2 * (2 * MG')
  let perIdx : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    ((d : ℝ) * K + (∑ i, (p.2 i : ℝ))) * M_inf + nuBound p * M_inf +
      M_inf * kBound p + M_inf ^ 2 * gBound p
  let C_K : ℝ := (P_m.sup' ⟨(0, 0), mem_phaseMultiIndices.mpr (by simp)⟩ perIdx) ⊔ 0
  refine ⟨C_K, le_max_right _ _, fun {R} hR {H} hH_sm hH_fin hH_bd α β hord x v hv ↦ ?_⟩
  have hmem : (α, β) ∈ P_m := mem_phaseMultiIndices.mpr hord
  refine (le_trans ?_ ((Finset.le_sup' perIdx hmem).trans (le_max_left _ _)))
  have hH_bdd : ∀ k : ℕ, HasPhaseBoundedDerivs d k H := fun k ↦
    hasPhaseBoundedDerivs_of_infty hH_sm hH_fin k
  have hth_m : Measurable (thetaR (d := d) γ R) := measurable_thetaR γ R
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  have hpde := congrFun (congrFun
    (phasePartialDeriv_guoPdeRhs_eq hd hγ₀ hγ₁ hb hth_m hth_bd α β hH_sm hH_bdd) x) v
  have hK_sm := isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hH_sm hH_fin
  have hL_eq : phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) x v =
      phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v -
        phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v := by
    have heq : (fun y w ↦ guoLinearL d γ b (H y) w) =
        (fun y w ↦ guoCollisionFreq d γ b w * H y w) -
          (fun y w ↦ guoLinearK d γ b (H y) w) := by
      ext y w; dsimp only [Pi.sub_apply]
      linarith [guoLinearK_eq_nu_mul_sub_L d γ b (H y) w]
    rw [heq, phasePartialDeriv_sub α β (hν_sm.mul hH_sm).of_infty hK_sm.of_infty]
    rfl
  rw [hpde, hL_eq]
  -- 1. Transport bound
  have htr_le : |phasePartialDeriv α β (transportOp H) x v| ≤
      ((d : ℝ) * K + (∑ i, (β i : ℝ))) * M_inf := by
    have htr := congrFun (congrFun (phasePartialDeriv_transportOp α β hH_sm.of_infty) x) v
    rw [htr, transportOp_def]
    have hv_norm : ‖v‖ ≤ K := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    have h1 : |∑ i : Fin d, v i * torusDeriv i (phasePartialDeriv α β H) x v| ≤
        (d : ℝ) * K * M_inf := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin d, |v i * torusDeriv i (phasePartialDeriv α β H) x v|
          ≤ ∑ _i : Fin d, K * M_inf := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, ← phasePartialDeriv_add_single_left α β i (hH_sm.of_infty)]
            have hvi : |v i| ≤ K := (PiLp.norm_apply_le v i).trans hv_norm
            have hord' : ∑ r : Fin d, ((α + Pi.single i (1 : ℕ) : Fin d → ℕ) r) +
                ∑ r : Fin d, β r ≤ m + 1 := by
              simp [Pi.add_apply, Finset.sum_add_distrib]; omega
            exact mul_le_mul hvi (hH_bd _ _ hord' x v) (abs_nonneg _) hK_nn
        _ = (d : ℝ) * K * M_inf := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : |∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
          (fun k ↦ if k = i then β k - 1 else β k) H x v| ≤
        (∑ i, (β i : ℝ)) * M_inf := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin d, |(β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
              (fun k ↦ if k = i then β k - 1 else β k) H x v|
          ≤ ∑ i : Fin d, (β i : ℝ) * M_inf := Finset.sum_le_sum fun i _ ↦ by
            by_cases hbi : β i = 0
            · simp [hbi]
            · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hord' : ∑ r : Fin d, ((α + Pi.single i (1 : ℕ) : Fin d → ℕ) r) +
                  ∑ r : Fin d, (if r = i then β r - 1 else β r) ≤ m + 1 := by
                have hs : ∑ r : Fin d, (if r = i then β r - 1 else β r) + 1 =
                    ∑ r, β r := by
                  have hsplit := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
                  have hsplit2 := Finset.add_sum_erase Finset.univ
                    (fun r ↦ if r = i then β r - 1 else β r) (Finset.mem_univ i)
                  have hcongr : ∑ r ∈ Finset.univ.erase i,
                        (if r = i then β r - 1 else β r) =
                      ∑ r ∈ Finset.univ.erase i, β r :=
                    Finset.sum_congr rfl fun r hr ↦ by
                      simp [Finset.mem_erase.mp hr |>.1]
                  have hbi_pos : 1 ≤ β i := Nat.pos_of_ne_zero hbi
                  simp only [↓reduceIte] at hsplit2
                  omega
                have hs1 : ∑ r : Fin d, ((α + Pi.single i (1 : ℕ) : Fin d → ℕ) r) =
                    ∑ r, α r + 1 := by
                  simp [Pi.add_apply, Finset.sum_add_distrib]
                omega
              exact mul_le_mul_of_nonneg_left (hH_bd _ _ hord' x v) (Nat.cast_nonneg _)
        _ = (∑ i, (β i : ℝ)) * M_inf := by rw [← Finset.sum_mul]
    exact (abs_add_le _ _).trans (by linarith)
  -- 2. nu * H bound
  have hnu_le : |phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v| ≤
      nuBound (α, β) * M_inf := by
    have hspec := (phasePartialDeriv_velFun_mul (d := d) α β).choose_spec
    let S := (phasePartialDeriv_velFun_mul (d := d) α β).choose
    let c := hspec.choose
    have hS_lt := hspec.choose_spec.1
    have hS_eq := hspec.choose_spec.2 (contDiff_guoCollisionFreq hγ₀ hγ₁ b) hH_sm x v
    rw [hS_eq]
    have hC0 :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) K).exists_bound_of_continuousOn
        ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.continuousOn)).choose_spec v hv
    have h1 : |guoCollisionFreq d γ b v * phasePartialDeriv α β H x v| ≤
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) K).exists_bound_of_continuousOn
          ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.continuousOn)).choose *
            M_inf := by
      rw [abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul hC0 (hH_bd α β (by omega) x v) (abs_nonneg _)
        ((norm_nonneg _).trans hC0)
    have h2 : |∑ q ∈ S, c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v *
          phasePartialDeriv α q.2 H x v| ≤
        (∑ q ∈ S, |c q| *
          ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) K).exists_bound_of_continuousOn
            ((contDiff_velOnlyMultiDeriv (k := 0) q.1
              ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le
                (by simp))).continuous.continuousOn)).choose)
          * M_inf := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hCq :=
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) K).exists_bound_of_continuousOn
          ((contDiff_velOnlyMultiDeriv (k := 0) q.1
            ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le
              (by simp))).continuous.continuousOn)).choose_spec v hv
      have hq_lt := hS_lt q hq
      have hord' : ∑ i, α i + ∑ i, q.2 i ≤ m + 1 := by omega
      rw [abs_mul, abs_mul, ← Real.norm_eq_abs (velOnlyMultiDeriv _ _ _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hCq (abs_nonneg _))
        (hH_bd α q.2 hord' x v) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans hCq))
    exact (abs_add_le _ _).trans (by dsimp only [nuBound]; linarith)
  -- 3. guoLinearK bound
  have hk_le : |phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v| ≤
      M_inf * kBound (α, β) := by
    let f₂₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
    let E1 : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    let K2G1 := guoK2GainSplit d γ (symCutoffProfile b) (qM d) f₂₀ E1 v
    let K2S1 := guoK2StarSplit d γ (symCutoffProfile b) (qM d) f₂₀ E1 v
    let K1S1 := guoK1Split d γ b (qM d) f₂₀ E1 v
    have hsum_le : K2G1 + K2S1 + K1S1 ≤ 2 * MG' + MK1' := by
      have h1 := (guoK2GainSplit_unit_le hd hγ₀ hγ₁ hb v).trans (hMG_bd v hv)
      have h2 := (guoK2StarSplit_unit_le hd hγ₀ hγ₁ hb v).trans (hMG_bd v hv)
      have h3 := (guoK1Split_unit_le hd hγ₀ hγ₁ hb v).trans (hMK1_bd v hv)
      linarith
    have hK_nn : 0 ≤ K2G1 + K2S1 + K1S1 := by
      have h1 : 0 ≤ K2G1 := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (symCutoffProfile_nonneg b _)) (qM_pos _).le)
          (mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos _).le)) zero_le_one
      have h2 : 0 ≤ K2S1 := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (symCutoffProfile_nonneg b _)) (qM_pos _).le)
          (mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos _).le)) zero_le_one
      have h3 : 0 ≤ K1S1 := mul_nonneg (mul_nonneg (gradCutoffConst_pos hd hb).le (qM_pos v).le)
        (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos _).le)) zero_le_one)
      linarith
    rw [phasePartialDeriv_guoLinearK_vel_eq hd hγ₀ hγ₁ hb α β hH_sm hH_fin x v]
    have hspec := (exists_multiDeriv_guoKSplit hd hγ₀ hγ₁ hb β).choose_spec
    let L_K := (exists_multiDeriv_guoKSplit hd hγ₀ hγ₁ hb β).choose
    have hLK_lt := hspec.1
    have hLK_eq := @hspec.2
    have hg_bd : ∀ β' : Fin d → ℕ, ∑ i, β' i ≤ ∑ i, β i →
        HasBoundedVelDerivs d (phasePartialDeriv α β' H x) ∧
          Measurable (phasePartialDeriv α β' H x) ∧
          ∀ w, |phasePartialDeriv α β' H x w| ≤ M_inf := fun β' hβ' ↦ by
      have hsm_p : IsPhaseSmooth d ∞ (phasePartialDeriv α β' H) := fun y ↦
        contDiff_infty.mpr fun k ↦
          IsPhaseSmooth.phasePartialDeriv_smooth (k := k) α β' hH_sm.of_infty y
      have hfin_p : ∀ j : ℕ, phaseSobolevENorm j (phasePartialDeriv α β' H) < ⊤ := fun j ↦
        phaseSobolevENorm_lt_top_of_l2 hsm_p.of_infty fun q hq ↦ by
          have hq_ord := mem_phaseMultiIndices.mp hq
          have heq : (fun r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (phasePartialDeriv q.1 q.2 (phasePartialDeriv α β' H) r.1 r.2) ^ 2) =
              fun r ↦ (phasePartialDeriv (q.1 + α) (q.2 + β') H r.1 r.2) ^ 2 := by
            ext r; rw [phasePartialDeriv_comp_phasePartialDeriv q.1 q.2 α β' hH_sm.of_infty]
          rw [heq]
          exact integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
            (hH_sm.of_infty (k := j + (∑ i, α i + ∑ i, β' i)))
            (hH_fin (j + (∑ i, α i + ∑ i, β' i)))
            (by simp only [Pi.add_apply, Finset.sum_add_distrib]; omega)
      have hbdd_p := fun j ↦ hasPhaseBoundedDerivs_of_infty hsm_p hfin_p j
      have hb' : HasBoundedVelDerivs d (phasePartialDeriv α β' H x) := by
        have hcd : ContDiff ℝ ∞ (phasePartialDeriv α β' H x) := by
          simpa [Function.comp_def, toUnitAddTorus_zero] using
            (hsm_p x).comp
              ((contDiff_const :
                ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦
                  (0 : EuclideanSpace ℝ (Fin d)))).prodMk contDiff_id)
        refine ⟨hcd, fun δ ↦ ?_⟩
        obtain ⟨C, hC_nn, hC⟩ := (hbdd_p (∑ i, δ i)).2 0 δ (by simp)
        refine ⟨C, hC_nn, fun w ↦ ?_⟩
        rw [velOnlyMultiDeriv_eq_phasePartialDeriv]
        simpa only [zero_add] using hC x w
      exact ⟨hb', hb'.1.continuous.measurable, fun w ↦ hH_bd α β' (by omega) x w⟩
    have hK_eq0 := hLK_eq (hasQMDecay_sqrt_standardMaxwellian d)
      (hasQMDecay_sqrt_standardMaxwellian d) (hg_bd 0 (by simp)).1 v
    have hKS_0 : guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α 0 H x) =
        guoLinearK d γ b (phasePartialDeriv α 0 H x) := by
      ext w; exact guoKSplit_sqrt_maxwellian d γ b (phasePartialDeriv α 0 H x) w
    have hrew1 :
        velOnlyMultiDeriv β (phasePartialDeriv α 0 H x) = phasePartialDeriv α β H x := by
      ext w; rw [velOnlyMultiDeriv_eq_phasePartialDeriv,
        phasePartialDeriv_comp_phasePartialDeriv 0 β α 0 hH_sm.of_infty, zero_add, add_zero]
    have hrew2 : ∀ t : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ),
        velOnlyMultiDeriv t.2.2 (phasePartialDeriv α 0 H x) = phasePartialDeriv α t.2.2 H x :=
      fun t ↦ by
        ext w; rw [velOnlyMultiDeriv_eq_phasePartialDeriv,
          phasePartialDeriv_comp_phasePartialDeriv 0 t.2.2 α 0 hH_sm.of_infty, zero_add, add_zero]
    rw [hKS_0] at hK_eq0
    simp only [hrew1, hrew2] at hK_eq0
    rw [hK_eq0]
    have h_sqrt_meas : ∀ q : Fin d → ℕ,
        Measurable (velOnlyMultiDeriv q (fun w ↦ Real.sqrt (standardMaxwellian d w))) := fun q ↦
      (contDiff_velOnlyMultiDeriv (k := 0) q
        ((contDiff_sqrt_standardMaxwellian d).of_le (by simp))).continuous.measurable
    let EM : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ M_inf
    have hK2G_M : guoK2GainSplit d γ (symCutoffProfile b) (qM d) f₂₀ EM v = M_inf * K2G1 := by
      simp only [guoK2GainSplit_def, K2G1, EM, E1, mul_one, f₂₀]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun vStar ↦ ?_)
      have hin : (∫ uω, ‖v - vStar‖ ^ γ *
            symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
            qM d vStar * ((1 + ‖elasticPostVelStar v vStar uω‖ ^ 2)⁻¹ *
              qM d (elasticPostVelStar v vStar uω)) * M_inf ∂sphereSurfaceMeasure d) =
          M_inf * ∫ uω, ‖v - vStar‖ ^ γ *
            symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
            qM d vStar * ((1 + ‖elasticPostVelStar v vStar uω‖ ^ 2)⁻¹ *
              qM d (elasticPostVelStar v vStar uω)) ∂sphereSurfaceMeasure d := by
        rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun _ ↦ by ring)
      dsimp only; rw [hin]
    have hK2S_M : guoK2StarSplit d γ (symCutoffProfile b) (qM d) f₂₀ EM v = M_inf * K2S1 := by
      simp only [guoK2StarSplit_def, K2S1, EM, E1, mul_one, f₂₀]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun vStar ↦ ?_)
      have hin : (∫ uω, ‖v - vStar‖ ^ γ *
            symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
            qM d vStar * ((1 + ‖elasticPostVel v vStar uω‖ ^ 2)⁻¹ *
              qM d (elasticPostVel v vStar uω)) * M_inf ∂sphereSurfaceMeasure d) =
          M_inf * ∫ uω, ‖v - vStar‖ ^ γ *
            symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
            qM d vStar * ((1 + ‖elasticPostVel v vStar uω‖ ^ 2)⁻¹ *
              qM d (elasticPostVel v vStar uω)) ∂sphereSurfaceMeasure d := by
        rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun _ ↦ by ring)
      dsimp only; rw [hin]
    have hK1S_M : guoK1Split d γ b (qM d) f₂₀ EM v = M_inf * K1S1 := by
      simp only [guoK1Split_def, K1S1, EM, E1, mul_one, f₂₀]
      have heq : (∫ vStar, ‖v - vStar‖ ^ γ *
            ((1 + ‖vStar‖ ^ 2)⁻¹ * qM d vStar) * M_inf) =
          M_inf * ∫ vStar, ‖v - vStar‖ ^ γ * ((1 + ‖vStar‖ ^ 2)⁻¹ * qM d vStar) := by
        rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun _ ↦ by ring)
      rw [heq]; ring
    have hKsum_M : guoK2GainSplit d γ (symCutoffProfile b) (qM d) f₂₀ EM v +
        guoK2StarSplit d γ (symCutoffProfile b) (qM d) f₂₀ EM v +
        guoK1Split d γ b (qM d) f₂₀ EM v = M_inf * (K2G1 + K2S1 + K1S1) := by
      rw [hK2G_M, hK2S_M, hK1S_M]; ring
    have hmain : |guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α β H x) v| ≤
        (C_f 0 * C_f 0) * (M_inf * (K2G1 + K2S1 + K1S1)) := by
      rw [← hKsum_M]
      simpa only [velOnlyMultiDeriv_zero] using
        abs_guoKSplit_le hd hγ₀ hγ₁ hb (hCf_nn 0) (hCf_nn 0) hM_nn
          (h_sqrt_meas 0) (h_sqrt_meas 0) (hg_bd β le_rfl).2.1 measurable_const
          (hCf_qM 0) (hCf_bd 0) (fun _ ↦ hM_nn) (fun _ ↦ le_rfl) (hg_bd β le_rfl).2.2 v
    have hrem : |(L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 H x) v).sum| ≤
        (L_K.map fun t ↦ C_f t.1 * C_f t.2.1).sum * (M_inf * (K2G1 + K2S1 + K1S1)) := by
      have hlist : ∀ L' : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)),
          (∀ t ∈ L', ∑ i, t.2.2 i < ∑ i, β i) →
          |(L'.map fun t ↦ guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H x) v).sum| ≤
          (L'.map fun t ↦ C_f t.1 * C_f t.2.1).sum * (M_inf * (K2G1 + K2S1 + K1S1)) := by
        intro L' hL'
        induction L' with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          have ht_bd := hg_bd t.2.2 (hL' t (by simp)).le
          have ht := abs_guoKSplit_le hd hγ₀ hγ₁ hb (hCf_nn t.1) (hCf_nn t.2.1) hM_nn
            (h_sqrt_meas t.1) (h_sqrt_meas t.2.1) ht_bd.2.1 measurable_const
            (hCf_qM t.1) (hCf_bd t.2.1) (fun _ ↦ hM_nn) (fun _ ↦ le_rfl) ht_bd.2.2 v
          dsimp only at ht
          dsimp only [EM] at hKsum_M
          rw [hKsum_M] at ht
          exact (abs_add_le _ _).trans (add_le_add ht (ih fun u hu ↦ hL' u (by simp [hu])))
      exact hlist L_K hLK_lt
    have hCK_nn : 0 ≤ C_f 0 * C_f 0 + (L_K.map fun t ↦ C_f t.1 * C_f t.2.1).sum :=
      add_nonneg (mul_nonneg (hCf_nn 0) (hCf_nn 0))
        (List.sum_nonneg fun _ hx ↦ by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
          exact mul_nonneg (hCf_nn t.1) (hCf_nn t.2.1))
    calc |guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
            (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α β H x) v +
          (L_K.map fun t ↦ guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H x) v).sum|
        ≤ (C_f 0 * C_f 0 + (L_K.map fun t ↦ C_f t.1 * C_f t.2.1).sum) *
            (M_inf * (K2G1 + K2S1 + K1S1)) := (abs_add_le _ _).trans (by linarith [hmain, hrem])
      _ ≤ (C_f 0 * C_f 0 + (L_K.map fun t ↦ C_f t.1 * C_f t.2.1).sum) *
            (M_inf * (2 * MG' + MK1')) := by
          gcongr
      _ = M_inf * kBound (α, β) := by dsimp only [kBound]; ring
  -- 4. guoGammaWith bound
  have hgam_le : |phasePartialDeriv α β
      (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) x v| ≤
      M_inf ^ 2 * gBound (α, β) := by
    have h_sqrt_meas : ∀ q : Fin d → ℕ,
        Measurable (velOnlyMultiDeriv q (fun w ↦ Real.sqrt (standardMaxwellian d w))) := fun q ↦
      (contDiff_velOnlyMultiDeriv (k := 0) q
        ((contDiff_sqrt_standardMaxwellian d).of_le (by simp))).continuous.measurable
    let EM : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ M_inf
    let EconstM : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ w ↦ EM w
    let Econst1 : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun _ _ ↦ (1 : ℝ)
    have hG_scale : ∀ a₀ b₀ :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) a₀ b₀
          (qM d) EconstM EconstM 0 v ≤ M_inf ^ 2 * unitMajorantG d γ b v := fun a₀ b₀ ↦ by
      have heq : guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) a₀ b₀
            (qM d) EconstM EconstM 0 v =
          M_inf ^ 2 * guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) a₀ b₀
            (qM d) Econst1 Econst1 0 v := by
        rw [guoGammaPhaseShiftOp_def, guoGammaPhaseShiftOp_def, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only [EconstM, Econst1, EM]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (guoGammaPhaseShiftOp_thetaR_unit_le hd hγ₀ hγ₁ hb R a₀ b₀ v) (sq_nonneg M_inf)
    have hG_sum_le :
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d) (qM d) EconstM EconstM 0 v +
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (lossShiftA d) (lossShiftB d) (qM d) EconstM EconstM 0 v ≤
        M_inf ^ 2 * (2 * MG') := by
      have h1 := (hG_scale (gainShiftA d) (gainShiftB d)).trans
        (mul_le_mul_of_nonneg_left (hMG_bd v hv) (sq_nonneg M_inf))
      have h2 := (hG_scale (lossShiftA d) (lossShiftB d)).trans
        (mul_le_mul_of_nonneg_left (hMG_bd v hv) (sq_nonneg M_inf))
      linarith
    have hH_m : ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ ∑ i, α i + ∑ i, β i →
        Measurable (phasePartialDeriv α' β' H x) ∧
        (∀ w, |phasePartialDeriv α' β' H x w| ≤ EM w) := fun α' β' hord' ↦ by
      have hc : Continuous (fun w ↦ phasePartialDeriv α' β' H x w) := by
        simpa [Function.comp_def, toUnitAddTorus_zero] using
          ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α' β'
            hH_sm.of_infty) x).continuous.comp
              ((continuous_const :
                Continuous (fun _ : EuclideanSpace ℝ (Fin d) ↦
                  (0 : EuclideanSpace ℝ (Fin d)))).prodMk continuous_id)
      exact ⟨hc.measurable, fun w ↦ hH_bd α' β' (by omega) x w⟩
    by_cases hm : 1 ≤ ∑ i, α i + ∑ i, β i
    · have hg_eq : gBound (α, β) =
          (2 + ((exists_phasePartialDeriv_guoGammaWith (d := d) α β hm).choose.map
            fun t ↦ C_f t.1).sum) * (2 * MG') := by
        dsimp only [gBound]; simp [hm]
      rw [hg_eq]
      let L_g := (exists_phasePartialDeriv_guoGammaWith (d := d) α β hm).choose
      have hLg_spec := (exists_phasePartialDeriv_guoGammaWith (d := d) α β hm).choose_spec
      have heq := hLg_spec.2 hd hγ₀ hγ₁ hb hth_m hth_bd (hH_bdd _) (hH_bdd _) x v
      rw [heq]
      have h1 := abs_guoGammaWith_le hd hγ₀ hγ₁ hb hR hM_nn measurable_const
        (fun _ ↦ hM_nn) (fun _ ↦ le_rfl)
        (hH_m α β le_rfl).1 (hH_m 0 0 (by simp)).1
        (hH_m α β le_rfl).2
        (by simpa only [phasePartialDeriv_zero_zero] using (hH_m 0 0 (by simp)).2) v
      have h2 := abs_guoGammaWith_le hd hγ₀ hγ₁ hb hR hM_nn measurable_const
        (fun _ ↦ hM_nn) (fun _ ↦ le_rfl)
        (hH_m 0 0 (by simp)).1 (hH_m α β le_rfl).1
        (by simpa only [phasePartialDeriv_zero_zero] using (hH_m 0 0 (by simp)).2)
        (hH_m α β le_rfl).2 v
      rw [phasePartialDeriv_zero_zero] at h1 h2
      have h12 : |guoGammaWith d γ b (thetaR γ R) (phasePartialDeriv α β H x) (H x) v +
            guoGammaWith d γ b (thetaR γ R) (H x) (phasePartialDeriv α β H x) v| ≤
          2 * (M_inf ^ 2 * (2 * MG')) :=
        (abs_add_le _ _).trans (by linarith [h1, h2, hG_sum_le])
      let term : ((Fin d → ℕ) ×
          ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) → ℝ :=
        fun t ↦
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 H)
            (phasePartialDeriv t.2.2.1 t.2.2.2 H) x v -
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (lossShiftA d) (lossShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 H)
            (phasePartialDeriv t.2.2.1 t.2.2.2 H) x v
      have hlist : ∀ L' : List ((Fin d → ℕ) ×
            ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))),
          (∀ t ∈ L', ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i < ∑ i, α i + ∑ i, β i ∧
            ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i < ∑ i, α i + ∑ i, β i) →
          |(L'.map term).sum| ≤
          (L'.map fun t ↦ C_f t.1).sum * (M_inf ^ 2 * (2 * MG')) := by
        intro L' hL'
        induction L' with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          have ht := hL' t (by simp)
          have hgU := hH_m t.2.1.1 t.2.1.2 ht.1.le
          have hgV := hH_m t.2.2.1 t.2.2.2 ht.2.le
          have htg := abs_guoGammaPhaseShiftOp_le hd hγ₀ hγ₁ hb hR
            (continuous_gainShiftA d) (continuous_gainShiftB d) (hCf_nn t.1)
            (h_sqrt_meas t.1) (hCf_qM t.1) hM_nn measurable_const
            (fun _ ↦ hM_nn) (fun _ ↦ le_rfl) hgU.1 hgV.1 hgU.2 hgV.2 v
          have htl := abs_guoGammaPhaseShiftOp_le hd hγ₀ hγ₁ hb hR
            (continuous_lossShiftA d) (continuous_lossShiftB d) (hCf_nn t.1)
            (h_sqrt_meas t.1) (hCf_qM t.1) hM_nn measurable_const
            (fun _ ↦ hM_nn) (fun _ ↦ le_rfl) hgU.1 hgV.1 hgU.2 hgV.2 v
          have hdiff : |term t| ≤ C_f t.1 * (M_inf ^ 2 * (2 * MG')) := by
            have hsum_cf : C_f t.1 *
                (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (gainShiftA d) (gainShiftB d) (qM d) EconstM EconstM 0 v +
                 guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (lossShiftA d) (lossShiftB d) (qM d) EconstM EconstM 0 v) ≤
                C_f t.1 * (M_inf ^ 2 * (2 * MG')) :=
              mul_le_mul_of_nonneg_left hG_sum_le (hCf_nn t.1)
            exact (abs_sub _ _).trans (by linarith [htg, htl, hsum_cf])
          exact (abs_add_le _ _).trans
            (add_le_add hdiff (ih fun u hu ↦ hL' u (by simp [hu])))
      have hrem : |(L_g.map term).sum| ≤
          (L_g.map fun t ↦ C_f t.1).sum * (M_inf ^ 2 * (2 * MG')) :=
        hlist L_g fun t ht ↦ ⟨(hLg_spec.1 t ht).2.2.1, (hLg_spec.1 t ht).2.2.2⟩
      have hhalf : |(1 / 2 : ℝ) * ((L_g.map term).sum + (L_g.map term).sum)| ≤
          (L_g.map fun t ↦ C_f t.1).sum * (M_inf ^ 2 * (2 * MG')) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hs : |(L_g.map term).sum + (L_g.map term).sum| ≤
            2 * ((L_g.map fun t ↦ C_f t.1).sum * (M_inf ^ 2 * (2 * MG'))) :=
          (abs_add_le _ _).trans (by linarith [hrem])
        linarith
      calc |guoGammaWith d γ b (thetaR γ R) (phasePartialDeriv α β H x) (H x) v +
              guoGammaWith d γ b (thetaR γ R) (H x) (phasePartialDeriv α β H x) v +
              (1 / 2 : ℝ) * ((L_g.map term).sum + (L_g.map term).sum)|
          ≤ 2 * (M_inf ^ 2 * (2 * MG')) +
              (L_g.map fun t ↦ C_f t.1).sum * (M_inf ^ 2 * (2 * MG')) :=
            (abs_add_le _ _).trans (add_le_add h12 hhalf)
        _ = M_inf ^ 2 * ((2 + (L_g.map fun t ↦ C_f t.1).sum) * (2 * MG')) := by ring
    · have hg_eq : gBound (α, β) = 2 * (2 * MG') := by dsimp only [gBound]; simp [hm]
      rw [hg_eq]
      have hα0 : α = 0 := by
        ext i; exact (Finset.sum_eq_zero_iff.mp (by omega)) i (Finset.mem_univ i)
      have hβ0 : β = 0 := by
        ext i; exact (Finset.sum_eq_zero_iff.mp (by omega)) i (Finset.mem_univ i)
      subst hα0; subst hβ0
      rw [phasePartialDeriv_zero_zero]
      have h00 := abs_guoGammaWith_le hd hγ₀ hγ₁ hb hR hM_nn measurable_const
        (fun _ ↦ hM_nn) (fun _ ↦ le_rfl)
        (hH_m 0 0 le_rfl).1 (hH_m 0 0 le_rfl).1
        (by simpa only [phasePartialDeriv_zero_zero] using (hH_m 0 0 le_rfl).2)
        (by simpa only [phasePartialDeriv_zero_zero] using (hH_m 0 0 le_rfl).2) v
      rw [phasePartialDeriv_zero_zero] at h00
      have h1 := h00.trans hG_sum_le
      calc |guoGammaWith d γ b (thetaR γ R) (H x) (H x) v|
          ≤ M_inf ^ 2 * (2 * MG') := h1
        _ ≤ M_inf ^ 2 * (2 * (2 * MG')) := by
            have : 0 ≤ M_inf ^ 2 * (2 * MG') := mul_nonneg (sq_nonneg _)
              (mul_nonneg zero_le_two (le_max_right MG 0))
            linarith
  have h1 : |-phasePartialDeriv α β (transportOp H) x v -
      phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v| ≤
      ((d : ℝ) * K + (∑ i, (β i : ℝ))) * M_inf + nuBound (α, β) * M_inf := by
    calc |-phasePartialDeriv α β (transportOp H) x v -
          phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v|
        ≤ |-phasePartialDeriv α β (transportOp H) x v| +
          |phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v| :=
          abs_sub _ _
      _ = |phasePartialDeriv α β (transportOp H) x v| +
          |phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v| := by
          rw [abs_neg]
      _ ≤ _ := add_le_add htr_le hnu_le
  have h2 : |-phasePartialDeriv α β (transportOp H) x v -
      phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v +
      phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v +
      phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) x v| ≤
      perIdx (α, β) := by
    calc |_ + _ + _|
        ≤ |-phasePartialDeriv α β (transportOp H) x v -
            phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v +
            phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v| +
          |phasePartialDeriv α β (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) x v| :=
          abs_add_le _ _
      _ ≤ (|-phasePartialDeriv α β (transportOp H) x v -
              phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v| +
            |phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v|) +
          |phasePartialDeriv α β (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) x v| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add h1 hk_le) hgam_le
  have heq_sub : -phasePartialDeriv α β (transportOp H) x v -
      (phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v -
        phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v) +
      phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) x v =
      -phasePartialDeriv α β (transportOp H) x v -
      phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v +
      phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v +
      phasePartialDeriv α β (fun y w ↦
        guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) x v := by
    ring
  rw [heq_sub]
  exact h2

end ArzelaCompact

section ArzelaDiagonal

/-- Compact phase-space box `[0, K] × [0, 1]^d × closedBall 0 K` for Arzelà–Ascoli extraction. -/
noncomputable def PhaseBox (d : ℕ) (K : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Set.Icc (0 : ℝ) K ×ˢ (unitCube d ×ˢ Metric.closedBall 0 K)

lemma isCompact_phaseBox (d : ℕ) (K : ℝ) : IsCompact (PhaseBox d K) :=
  isCompact_Icc.prod ((isCompact_unitCube d).prod (isCompact_closedBall 0 K))

/-- Coordinate projection `EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ`. -/
noncomputable def phaseCoordCLM (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap

@[simp] lemma phaseCoordCLM_apply (d : ℕ) (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    phaseCoordCLM d i v = v i := rfl

/-- Spatial-lift coordinate projection on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def phaseLiftTorusProj (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (phaseCoordCLM d i).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))

/-- Velocity coordinate projection on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def phaseLiftVelProj (d : ℕ) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (phaseCoordCLM d j).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))

@[simp] lemma phaseLiftTorusProj_apply (d : ℕ) (i : Fin d)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseLiftTorusProj d i q = q.1 i := rfl

@[simp] lemma phaseLiftVelProj_apply (d : ℕ) (j : Fin d)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseLiftVelProj d j q = q.2 j := rfl

lemma norm_phaseLiftTorusProj_le (d : ℕ) (i : Fin d) : ‖phaseLiftTorusProj d i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul, phaseLiftTorusProj_apply, Real.norm_eq_abs]
  exact (PiLp.norm_apply_le q.1 i).trans (norm_fst_le q)

lemma norm_phaseLiftVelProj_le (d : ℕ) (j : Fin d) : ‖phaseLiftVelProj d j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul, phaseLiftVelProj_apply, Real.norm_eq_abs]
  exact (PiLp.norm_apply_le q.2 j).trans (norm_snd_le q)

lemma fderiv_phaseLift_eq_sum {d : ℕ}
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d 1 f) (x₀ : UnitAddTorus (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f (x₀ + toUnitAddTorus p.1) p.2) q =
      (∑ i : Fin d,
        torusDeriv i f (x₀ + toUnitAddTorus q.1) q.2 • phaseLiftTorusProj d i) +
      (∑ j : Fin d,
        velDeriv j f (x₀ + toUnitAddTorus q.1) q.2 • phaseLiftVelProj d j) := by
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  have hdecomp : (du, dv) =
      (∑ i : Fin d,
        du i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) +
      (∑ j : Fin d,
        dv j • ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ))) := by
    ext k
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero, add_zero]
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero,
        Finset.sum_const_zero, zero_add]
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
  let L := fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    f (x₀ + toUnitAddTorus p.1) p.2) q
  have hL : L (du, dv) =
      ∑ i : Fin d, du i * torusDeriv i f (x₀ + toUnitAddTorus q.1) q.2 +
      ∑ j : Fin d, dv j * velDeriv j f (x₀ + toUnitAddTorus q.1) q.2 := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, torusDeriv_eq_fderiv hf i x₀ q.1 q.2]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, velDeriv_eq_fderiv hf j x₀ q.1 q.2]
  rw [show fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f (x₀ + toUnitAddTorus p.1) p.2) q (du, dv) = L (du, dv) from rfl, hL]
  simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    phaseLiftTorusProj_apply, phaseLiftVelProj_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma phasePartialDeriv_lip_on_box {d m : ℕ} {K M_inf C_K : ℝ}
    (_hK_nn : 0 ≤ K) (hM_nn : 0 ≤ M_inf) (hCK_nn : 0 ≤ C_K)
    {γ : ℝ} {b : ℝ → ℝ} {R : ℝ}
    {H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h_sol : IsGuoApproxPdeSolOn d γ b (thetaR γ R) K H)
    (h_bd : ∀ t ∈ Set.Icc (0 : ℝ) K, ∀ α' β' : Fin d → ℕ,
      ∑ i, α' i + ∑ i, β' i ≤ m + 1 →
      ∀ x w, |phasePartialDeriv α' β' (H t) x w| ≤ M_inf)
    (h_rhs : ∀ t ∈ Set.Icc (0 : ℝ) K, ∀ α β : Fin d → ℕ,
      ∑ i, α i + ∑ i, β i ≤ m →
      ∀ x, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
        |phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) (H t)) x v| ≤ C_K)
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ m) :
    ∀ p₁ ∈ PhaseBox d K, ∀ p₂ ∈ PhaseBox d K,
      dist (phasePartialDeriv α β (H p₁.1) (toUnitAddTorus p₁.2.1) p₁.2.2)
           (phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₂.2.1) p₂.2.2) ≤
        (C_K + 2 * (d : ℝ) * M_inf) * dist p₁ p₂ := by
  intro p₁ hp₁ p₂ hp₂
  have h1_t : p₁.1 ∈ Set.Icc (0 : ℝ) K := hp₁.1
  have h2_t : p₂.1 ∈ Set.Icc (0 : ℝ) K := hp₂.1
  have h1_v : p₁.2.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K := hp₁.2.2
  have h2_v : p₂.2.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K := hp₂.2.2
  have ht_lip : ‖phasePartialDeriv α β (H p₁.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
      phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₁.2.1) p₁.2.2‖ ≤
      C_K * ‖p₁.1 - p₂.1‖ := by
    have ht_eq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ phasePartialDeriv α β (H s) (toUnitAddTorus p₁.2.1) p₁.2.2)
      (f' := fun s ↦
        phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) (H s))
          (toUnitAddTorus p₁.2.1) p₁.2.2)
      (s := Set.Icc (0 : ℝ) K) (C := C_K)
      (fun s hs ↦ (h_sol.deriv_and_dom α β).1 s hs (toUnitAddTorus p₁.2.1) p₁.2.2)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact h_rhs s hs α β hord (toUnitAddTorus p₁.2.1) p₁.2.2 h1_v)
      (convex_Icc 0 K) h2_t h1_t
    exact ht_eq
  have huv_lip : ‖phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
      phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₂.2.1) p₂.2.2‖ ≤
      (2 * (d : ℝ) * M_inf) * ‖p₁.2 - p₂.2‖ := by
    let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      phasePartialDeriv α β (H p₂.1) ((0 : UnitAddTorus (Fin d)) + toUnitAddTorus q.1) q.2
    have hsm_p : IsPhaseSmooth d 1 (phasePartialDeriv α β (H p₂.1)) :=
      IsPhaseSmooth.phasePartialDeriv_smooth α β ((h_sol.smooth p₂.1 h2_t).of_infty)
    have hF_diff : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        HasFDerivWithinAt F (fderiv ℝ F q) Set.univ q := fun q ↦ by
      have hcd : ContDiff ℝ 1 F := hsm_p (0 : UnitAddTorus (Fin d))
      exact (hcd.differentiable (by decide) q).hasFDerivAt.hasFDerivWithinAt
    have hF_bd : ∀ q ∈ (Set.univ :
        Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
        ‖fderiv ℝ F q‖ ≤ 2 * (d : ℝ) * M_inf := fun q _ ↦ by
      rw [fderiv_phaseLift_eq_sum hsm_p 0 q]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖∑ i : Fin d, torusDeriv i (phasePartialDeriv α β (H p₂.1))
            (0 + toUnitAddTorus q.1) q.2 • phaseLiftTorusProj d i‖ ≤
          (d : ℝ) * M_inf := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : Fin d, ‖torusDeriv i (phasePartialDeriv α β (H p₂.1))
                (0 + toUnitAddTorus q.1) q.2 • phaseLiftTorusProj d i‖
            ≤ ∑ _i : Fin d, M_inf := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs,
                ← phasePartialDeriv_add_single_left α β i
                  ((h_sol.smooth p₂.1 h2_t).of_infty)]
              have hord' : ∑ r : Fin d, ((α + Pi.single i (1 : ℕ) : Fin d → ℕ) r) +
                  ∑ r : Fin d, β r ≤ m + 1 := by
                simp [Pi.add_apply, Finset.sum_add_distrib]; omega
              have hder := h_bd p₂.1 h2_t _ _ hord' (0 + toUnitAddTorus q.1) q.2
              exact (mul_le_mul hder (norm_phaseLiftTorusProj_le d i) (norm_nonneg _)
                hM_nn).trans (by rw [mul_one])
          _ = (d : ℝ) * M_inf := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : ‖∑ j : Fin d, velDeriv j (phasePartialDeriv α β (H p₂.1))
            (0 + toUnitAddTorus q.1) q.2 • phaseLiftVelProj d j‖ ≤
          (d : ℝ) * M_inf := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin d, ‖velDeriv j (phasePartialDeriv α β (H p₂.1))
                (0 + toUnitAddTorus q.1) q.2 • phaseLiftVelProj d j‖
            ≤ ∑ _j : Fin d, M_inf := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs,
                ← phasePartialDeriv_add_single_right α β j
                  ((h_sol.smooth p₂.1 h2_t).of_infty)]
              have hord' : ∑ r : Fin d, α r +
                  ∑ r : Fin d, ((β + Pi.single j (1 : ℕ) : Fin d → ℕ) r) ≤ m + 1 := by
                simp [Pi.add_apply, Finset.sum_add_distrib]; omega
              have hder := h_bd p₂.1 h2_t _ _ hord' (0 + toUnitAddTorus q.1) q.2
              exact (mul_le_mul hder (norm_phaseLiftVelProj_le d j) (norm_nonneg _)
                hM_nn).trans (by rw [mul_one])
          _ = (d : ℝ) * M_inf := by simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun q _ ↦ hF_diff q)
      hF_bd convex_univ (Set.mem_univ p₂.2) (Set.mem_univ p₁.2)
    simpa only [F, zero_add] using hmv
  have hd1 : ‖p₁.1 - p₂.1‖ ≤ dist p₁ p₂ := by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact le_max_left (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)
  have hd2 : ‖p₁.2 - p₂.2‖ ≤ dist p₁ p₂ := by
    rw [← dist_eq_norm]
    exact le_max_right (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)
  rw [Real.dist_eq]
  have htri : |phasePartialDeriv α β (H p₁.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
      phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₂.2.1) p₂.2.2| ≤
      |phasePartialDeriv α β (H p₁.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₁.2.1) p₁.2.2| +
      |phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₂.2.1) p₂.2.2| := by
    rw [show phasePartialDeriv α β (H p₁.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₂.2.1) p₂.2.2 =
      (phasePartialDeriv α β (H p₁.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₁.2.1) p₁.2.2) +
      (phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₂.2.1) p₂.2.2) by ring]
    exact abs_add_le _ _
  have hm1 : C_K * ‖p₁.1 - p₂.1‖ ≤ C_K * dist p₁ p₂ :=
    mul_le_mul_of_nonneg_left hd1 hCK_nn
  have hm2 : (2 * (d : ℝ) * M_inf) * ‖p₁.2 - p₂.2‖ ≤
      (2 * (d : ℝ) * M_inf) * dist p₁ p₂ :=
    mul_le_mul_of_nonneg_left hd2 (by positivity)
  have htri_norm : |phasePartialDeriv α β (H p₁.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
      phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₂.2.1) p₂.2.2| ≤
      ‖phasePartialDeriv α β (H p₁.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₁.2.1) p₁.2.2‖ +
      ‖phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₂.2.1) p₂.2.2‖ := by
    simpa only [Real.norm_eq_abs] using htri
  calc |phasePartialDeriv α β (H p₁.1) (toUnitAddTorus p₁.2.1) p₁.2.2 -
        phasePartialDeriv α β (H p₂.1) (toUnitAddTorus p₂.2.1) p₂.2.2|
      ≤ C_K * ‖p₁.1 - p₂.1‖ + 2 * (d : ℝ) * M_inf * ‖p₁.2 - p₂.2‖ :=
        htri_norm.trans (by linarith [ht_lip, huv_lip])
    _ ≤ C_K * dist p₁ p₂ + 2 * (d : ℝ) * M_inf * dist p₁ p₂ := by linarith [hm1, hm2]
    _ = (C_K + 2 * (d : ℝ) * M_inf) * dist p₁ p₂ := by ring

private lemma exists_subseq_list {ι : Type*} (L : List ι)
    {P : ι → (ℕ → ℕ) → Prop}
    (hstep : ∀ i ∈ L, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ P i (ψ ∘ χ))
    (hmono : ∀ i (ψ χ : ℕ → ℕ), StrictMono χ → P i ψ → P i (ψ ∘ χ)) :
    ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i ∈ L, P i (ψ ∘ χ) := by
  induction L with
  | nil => intro ψ _; exact ⟨id, strictMono_id, fun _ h ↦ by simp at h⟩
  | cons a t ih =>
    intro ψ hψ
    obtain ⟨χ₁, hχ₁_sm, hχ₁_P⟩ := hstep a (by simp) ψ hψ
    obtain ⟨χ₂, hχ₂_sm, hχ₂_P⟩ :=
      ih (fun i hi ↦ hstep i (by simp [hi])) (ψ ∘ χ₁) (hψ.comp hχ₁_sm)
    refine ⟨χ₁ ∘ χ₂, hχ₁_sm.comp hχ₂_sm, fun i hi ↦ ?_⟩
    rcases List.mem_cons.mp hi with rfl | hit
    · exact hmono i (ψ ∘ χ₁) χ₂ hχ₂_sm hχ₁_P
    · exact hχ₂_P i hit

lemma exists_unif_cauchy_subseq_on_box {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    {hSeq : ℕ → ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h_sol : ∀ n, ∀ T ≥ 0, IsGuoApproxPdeSolOn d γ b (thetaR γ (R n)) T (hSeq n))
    {M_inf : ℝ} (hM_nn : 0 ≤ M_inf)
    (h_bd : ∀ n, ∀ t ≥ 0, ∀ α' β' : Fin d → ℕ,
      ∑ i, α' i + ∑ i, β' i ≤ m + 1 →
      ∀ x w, |phasePartialDeriv α' β' (hSeq n t) x w| ≤ M_inf)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
        ∀ ε > 0, ∃ N₀ : ℕ, ∀ p q : ℕ, N₀ ≤ p → N₀ ≤ q →
          ∀ t ∈ Set.Icc (0 : ℝ) K, ∀ x : UnitAddTorus (Fin d),
            ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
            |phasePartialDeriv α β (hSeq (ψ (χ p)) t) x v -
             phasePartialDeriv α β (hSeq (ψ (χ q)) t) x v| < ε := by
  obtain ⟨C_K, hCK_nn, hC_K⟩ :=
    exists_unif_guoPdeRhs_bound_on_ball (m := m) hd hγ₀ hγ₁ hb K M_inf hK_nn hM_nn
  let L_lip : ℝ := C_K + 2 * (d : ℝ) * M_inf
  have hLip_nn : 0 ≤ L_lip := add_nonneg hCK_nn (by positivity)
  let _hcp : CompactSpace (PhaseBox d K) := isCompact_iff_compactSpace.mp (isCompact_phaseBox d K)
  let mkF : ↥(phaseMultiIndices d m) →
      ℕ → BoundedContinuousFunction (PhaseBox d K) ℝ := fun p n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun q : PhaseBox d K ↦
        phasePartialDeriv p.1.1 p.1.2 (hSeq n q.1.1) (toUnitAddTorus q.1.2.1) q.1.2.2,
      by
        rw [continuous_iff_continuousAt]
        intro q₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε / (L_lip + 1), div_pos hε (by linarith), fun q hq ↦ ?_⟩
        have hlip := phasePartialDeriv_lip_on_box hK_nn hM_nn hCK_nn
          (h_sol n K hK_nn) (fun t ht ↦ h_bd n t ht.1)
          (fun t ht α' β' h' x v hv ↦
            hC_K (hR n) ((h_sol n K hK_nn).smooth t ht)
              ((h_sol n K hK_nn).enorm_fin t ht)
              (fun α'' β'' h'' ↦ h_bd n t ht.1 α'' β'' h'')
              α' β' h' x v hv)
          (mem_phaseMultiIndices.mp p.2) q.1 q.2 q₀.1 q₀.2
        have hd_le : dist q.1 q₀.1 < ε / (L_lip + 1) := hq
        calc dist (phasePartialDeriv p.1.1 p.1.2 (hSeq n q.1.1)
                (toUnitAddTorus q.1.2.1) q.1.2.2)
                (phasePartialDeriv p.1.1 p.1.2 (hSeq n q₀.1.1)
                  (toUnitAddTorus q₀.1.2.1) q₀.1.2.2)
            ≤ L_lip * dist q.1 q₀.1 := hlip
          _ ≤ (L_lip + 1) * dist q.1 q₀.1 := by gcongr; linarith
          _ < (L_lip + 1) * (ε / (L_lip + 1)) := by gcongr
          _ = ε := mul_div_cancel₀ ε (by linarith)⟩
  have hstep : ∀ p : ↥(phaseMultiIndices d m),
      ∀ η : ℕ → ℕ, StrictMono η →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ CauchySeq (fun k ↦ mkF p (η (χ k))) := by
    intro p η _
    let A : Set (BoundedContinuousFunction (PhaseBox d K) ℝ) := Set.range (mkF p)
    have hin_s : ∀ f ∈ A, ∀ q : PhaseBox d K, f q ∈ Set.Icc (-M_inf) M_inf := by
      rintro f ⟨n, rfl⟩ q
      have hord := mem_phaseMultiIndices.mp p.2
      have hnb := h_bd n q.1.1 q.2.1.1 p.1.1 p.1.2 (by omega)
        (toUnitAddTorus q.1.2.1) q.1.2.2
      exact abs_le.mp hnb
    have hequi : Equicontinuous ((↑) : A → PhaseBox d K → ℝ) := by
      refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ L_lip * t) ?_ _ ?_
      · simpa only [mul_zero, id_eq] using
          ((tendsto_const_nhds (x := L_lip)).mul
            (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
      · rintro q₁ q₂ ⟨f, ⟨n, rfl⟩⟩
        exact phasePartialDeriv_lip_on_box hK_nn hM_nn hCK_nn
          (h_sol n K hK_nn) (fun t ht ↦ h_bd n t ht.1)
          (fun t ht α' β' h' x v hv ↦
            hC_K (hR n) ((h_sol n K hK_nn).smooth t ht)
              ((h_sol n K hK_nn).enorm_fin t ht)
              (fun α'' β'' h'' ↦ h_bd n t ht.1 α'' β'' h'')
              α' β' h' x v hv)
          (mem_phaseMultiIndices.mp p.2) q₁.1 q₁.2 q₂.1 q₂.2
    have hcomp : IsCompact (closure A) :=
      BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M_inf) M_inf) isCompact_Icc A
        (fun f q hf ↦ hin_s f hf q) hequi
    have hmem : ∀ k, mkF p (η k) ∈ closure A := fun k ↦
      subset_closure ⟨η k, rfl⟩
    obtain ⟨g, _, χ, hχ_sm, hχ_tend⟩ := hcomp.isSeqCompact hmem
    exact ⟨χ, hχ_sm, hχ_tend.cauchySeq⟩
  have hmono : ∀ (p : ↥(phaseMultiIndices d m))
      (η χ : ℕ → ℕ), StrictMono χ →
      CauchySeq (fun k ↦ mkF p (η k)) → CauchySeq (fun k ↦ mkF p (η (χ k))) :=
    fun p η χ hχ hc ↦ hc.comp_tendsto hχ.tendsto_atTop
  let L_idx : List ↥(phaseMultiIndices d m) := (phaseMultiIndices d m).attach.toList
  obtain ⟨χ, hχ_sm, hχ_cau⟩ :=
    exists_subseq_list L_idx (fun p _ η hη ↦ hstep p η hη) hmono ψ hψ
  refine ⟨χ, hχ_sm, fun α β hord ε hε ↦ ?_⟩
  let pSub : ↥(phaseMultiIndices d m) := ⟨(α, β), mem_phaseMultiIndices.mpr hord⟩
  have hpMem : pSub ∈ L_idx := Finset.mem_toList.mpr (Finset.mem_attach _ pSub)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp (hχ_cau pSub hpMem) ε hε
  refine ⟨N₀, fun p q hp hq t ht x v hv ↦ ?_⟩
  obtain ⟨u, hu, hux⟩ := exists_unitCube_toUnitAddTorus x
  let qBox : PhaseBox d K := ⟨(t, u, v), ⟨ht, ⟨hu, hv⟩⟩⟩
  have hdist := BoundedContinuousFunction.dist_coe_le_dist
    (f := mkF pSub (ψ (χ p))) (g := mkF pSub (ψ (χ q))) qBox
  have hlt := hN₀ p hp q hq
  rw [← hux]
  exact hdist.trans_lt hlt

lemma exists_unif_cauchy_subseq_phaseDerivs {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    {hSeq : ℕ → ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h_sol : ∀ n, ∀ T ≥ 0, IsGuoApproxPdeSolOn d γ b (thetaR γ (R n)) T (hSeq n))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (h_bd : ∀ n, ∀ t ≥ 0, phaseNormSq d (m + 1 + (d + 2)) (hSeq n t) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K : ℕ, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
        ∀ ε > 0, ∃ N₀ : ℕ, ∀ p q : ℕ, N₀ ≤ p → N₀ ≤ q →
          ∀ t ∈ Set.Icc (0 : ℝ) (K : ℝ), ∀ x : UnitAddTorus (Fin d),
            ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K : ℝ),
            |phasePartialDeriv α β (hSeq (φ p) t) x v -
             phasePartialDeriv α β (hSeq (φ q) t) x v| < ε := by
  obtain ⟨M_inf, hM_nn, hM_bd⟩ := exists_unif_phasePartialDeriv_bound
    (fun n t ht ↦ (h_sol n t ht).smooth t ⟨ht, le_rfl⟩)
    (fun n t ht k ↦ (h_sol n t ht).enorm_fin t ⟨ht, le_rfl⟩ k)
    hB_nn h_bd
  let hasBox : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} →
      {χ : ℕ → ℕ // StrictMono χ} :=
    fun K ψ ↦
      ⟨(exists_unif_cauchy_subseq_on_box hd hγ₀ hγ₁ hb hR h_sol hM_nn hM_bd
          (Nat.cast_nonneg K) ψ.1 ψ.2).choose,
       (exists_unif_cauchy_subseq_on_box hd hγ₀ hγ₁ hb hR h_sol hM_nn hM_bd
          (Nat.cast_nonneg K) ψ.1 ψ.2).choose_spec.1⟩
  let seqPair : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun k ↦
    Nat.rec ⟨id, strictMono_id⟩
      (fun k prev ↦
        ⟨prev.1 ∘ (hasBox k prev).1, prev.2.comp (hasBox k prev).2⟩) k
  let φ : ℕ → ℕ := fun n ↦ (seqPair n).1 n
  let lift : ℕ → ℕ → ℕ → ℕ := fun K t ↦
    Nat.rec id (fun j prev ↦ prev ∘ (hasBox (K + j) (seqPair (K + j))).1) t
  have hlift_sm : ∀ K t : ℕ, StrictMono (lift K t) := by
    intro K t
    induction t with
    | zero => exact strictMono_id
    | succ j ih => exact ih.comp (hasBox (K + j) (seqPair (K + j))).2
  have hlift_eq : ∀ K t r : ℕ, (seqPair (K + t)).1 r = (seqPair K).1 (lift K t r) := by
    intro K t
    induction t with
    | zero => intro r; rfl
    | succ j ih =>
      intro r
      have heq : seqPair (K + (j + 1)) =
          ⟨(seqPair (K + j)).1 ∘ (hasBox (K + j) (seqPair (K + j))).1,
           (seqPair (K + j)).2.comp (hasBox (K + j) (seqPair (K + j))).2⟩ := rfl
      rw [heq]
      exact ih ((hasBox (K + j) (seqPair (K + j))).1 r)
  have hφ_sm : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change (seqPair n).1 n < (seqPair (n + 1)).1 (n + 1)
    have heq : (seqPair (n + 1)).1 (n + 1) =
        (seqPair n).1 ((hasBox n (seqPair n)).1 (n + 1)) := rfl
    rw [heq]
    refine (seqPair n).2 ?_
    have hle := (hasBox n (seqPair n)).2.id_le (n + 1)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle
  refine ⟨φ, hφ_sm, fun K α β hord ε hε ↦ ?_⟩
  let χK := (hasBox K (seqPair K)).1
  have hboxSpec := (exists_unif_cauchy_subseq_on_box hd hγ₀ hγ₁ hb hR h_sol hM_nn hM_bd
    (Nat.cast_nonneg K) (seqPair K).1 (seqPair K).2).choose_spec.2
  obtain ⟨N₀, hN₀⟩ := hboxSpec α β hord ε hε
  refine ⟨max N₀ (K + 1), fun p q hp hq t ht x v hv ↦ ?_⟩
  have hpK : K + 1 ≤ p := (le_max_right _ _).trans hp
  have hqK : K + 1 ≤ q := (le_max_right _ _).trans hq
  let tp := p - (K + 1)
  let tq := q - (K + 1)
  have hpeq : p = K + 1 + tp := by omega
  have hqeq : q = K + 1 + tq := by omega
  have hφp : φ p = (seqPair K).1 (χK (lift (K + 1) tp p)) := by
    have hp_lift := hlift_eq (K + 1) tp p
    rw [← hpeq] at hp_lift
    have hsp : (seqPair (K + 1)).1 (lift (K + 1) tp p) =
        (seqPair K).1 (χK (lift (K + 1) tp p)) := rfl
    exact hp_lift.trans hsp
  have hφq : φ q = (seqPair K).1 (χK (lift (K + 1) tq q)) := by
    have hq_lift := hlift_eq (K + 1) tq q
    rw [← hqeq] at hq_lift
    have hsp : (seqPair (K + 1)).1 (lift (K + 1) tq q) =
        (seqPair K).1 (χK (lift (K + 1) tq q)) := rfl
    exact hq_lift.trans hsp
  have hp_idx : N₀ ≤ lift (K + 1) tp p :=
    (le_max_left N₀ (K + 1)).trans (hp.trans ((hlift_sm (K + 1) tp).id_le p))
  have hq_idx : N₀ ≤ lift (K + 1) tq q :=
    (le_max_left N₀ (K + 1)).trans (hq.trans ((hlift_sm (K + 1) tq).id_le q))
  rw [hφp, hφq]
  exact hN₀ (lift (K + 1) tp p) (lift (K + 1) tq q) hp_idx hq_idx t ht x v hv

end ArzelaDiagonal

end MeasureTheory
