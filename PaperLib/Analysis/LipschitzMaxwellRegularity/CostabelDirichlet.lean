module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelStarDomain
public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelPotential
import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelGreen
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Harmonic Rigid-Motion Helpers, Tangential Gradient Agreement, and Dirichlet Principle

This module provides:
1. Harmonicity, gradient, Hessian-norm, and measure-preservation identities under rigid motions
   `q ↦ a + Q.symm q`, together with $L^2$ norm-square / Cauchy--Schwarz / translation-continuity
   helpers.
2. **`tangentialGrad_eq_of_eqOn_frontier`**: if $w \in C^0(\overline{D})$ has gradient $W \in
   C^0(\overline{D})$ and agrees with a $C^1$ function $g$ on $\partial D$, then the tangential
   components of $W$ and $\nabla g$ agree pointwise on $\partial D$.
3. **`dirichlet_principle_smoothStarDomain`**: Dirichlet energy minimality
   $\int_D \|\nabla w - \nabla h\|^2 \le \int_D \|\nabla g - \nabla h\|^2$ on any
   `SmoothStarDomain`.
-/

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian NNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

/-! ### Part 1: Harmonic, Rigid-Motion, and $L^2$ Helpers -/

public lemma harmonicOnNhd_gradReal {ψ : Euclid3 → ℝ} {U : Set Euclid3}
    (hψ : HarmonicOnNhd ψ U) : HarmonicOnNhd (gradReal ψ) U := by
  have hpart : ∀ j : Fin 3, HarmonicOnNhd (partialDerivReal j ψ) U := fun j ↦ by
    have hfun : partialDerivReal j ψ =
        fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j (1 : ℝ)) := by
      ext y; exact partialDerivReal_apply j ψ y
    rw [hfun]
    exact hψ.fderiv_apply (EuclideanSpace.single j (1 : ℝ))
  let L : Fin 3 → (ℝ →L[ℝ] Euclid3) := fun j ↦
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single j (1 : ℝ))
  have hgrad : gradReal ψ = fun y ↦ ∑ j : Fin 3, L j (partialDerivReal j ψ y) := by
    ext y k
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp [gradReal_apply, L, EuclideanSpace.single]
  rw [hgrad]
  exact HarmonicOnNhd.sum fun j _ ↦ (hpart j).comp_CLM (L j)

public lemma harmonicAt_comp_rigid {f : Euclid3 → ℝ} (a : Euclid3)
    (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {q : Euclid3} :
    HarmonicAt (fun y ↦ f (a + Q.symm y)) q ↔ HarmonicAt f (a + Q.symm q) := by
  have hfun : (fun y ↦ f (a + Q.symm y)) = (fun z ↦ f (z + a)) ∘ Q.symm := by
    ext y; simp [add_comm]
  rw [hfun, TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff Q.symm,
    TauCeti.harmonicAt_comp_add_right_iff, add_comm]

public lemma gradReal_comp_rigid {f : Euclid3 → ℝ} (a : Euclid3)
    (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {q : Euclid3}
    (hf : DifferentiableAt ℝ f (a + Q.symm q)) :
    gradReal (fun y ↦ f (a + Q.symm y)) q = Q (gradReal f (a + Q.symm q)) := by
  have haff : HasFDerivAt (fun y : Euclid3 ↦ a + Q.symm y)
      Q.symm.toContinuousLinearEquiv.toContinuousLinearMap q :=
    (Q.symm.toContinuousLinearEquiv.hasFDerivAt (x := q)).const_add a
  have hcomp : HasFDerivAt (fun y ↦ f (a + Q.symm y))
      ((fderiv ℝ f (a + Q.symm q)).comp
        Q.symm.toContinuousLinearEquiv.toContinuousLinearMap) q :=
    hf.hasFDerivAt.comp q haff
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradReal_eq_fderiv, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ← inner_gradReal_eq_fderiv]
  change ⟪gradReal f (a + Q.symm q), Q.symm v⟫_ℝ = ⟪Q (gradReal f (a + Q.symm q)), v⟫_ℝ
  have h := Q.inner_map_map (gradReal f (a + Q.symm q)) (Q.symm v)
  simpa using h.symm

public lemma norm_fderiv_gradReal_comp_rigid {f : Euclid3 → ℝ} (a : Euclid3)
    (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {q : Euclid3}
    (hf : ContDiffAt ℝ 2 f (a + Q.symm q)) :
    ‖fderiv ℝ (gradReal (fun y ↦ f (a + Q.symm y))) q‖ =
      ‖fderiv ℝ (gradReal f) (a + Q.symm q)‖ := by
  have haff_cont : Continuous (fun y : Euclid3 ↦ a + Q.symm y) :=
    continuous_const.add Q.symm.continuous
  have hgrad_ev : gradReal (fun y ↦ f (a + Q.symm y)) =ᶠ[𝓝 q]
      fun y ↦ Q (gradReal f (a + Q.symm y)) := by
    have hev : ∀ᶠ z in 𝓝 (a + Q.symm q), DifferentiableAt ℝ f z :=
      (hf.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
    exact (haff_cont.continuousAt.eventually hev).mono fun y hy ↦ gradReal_comp_rigid a Q hy
  have hgrad_diff : DifferentiableAt ℝ (gradReal f) (a + Q.symm q) := by
    obtain ⟨U, hU_nhd, hU⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hyV⟩ := _root_.mem_nhds_iff.mp hU_nhd
    exact ((contDiffOn_gradReal hVo (hU.mono hVU) (by norm_num)).contDiffAt
      (hVo.mem_nhds hyV)).differentiableAt one_ne_zero
  have haff : HasFDerivAt (fun y : Euclid3 ↦ a + Q.symm y)
      Q.symm.toContinuousLinearEquiv.toContinuousLinearMap q :=
    (Q.symm.toContinuousLinearEquiv.hasFDerivAt (x := q)).const_add a
  have hcomp : HasFDerivAt (fun y ↦ Q (gradReal f (a + Q.symm y)))
      (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ (gradReal f) (a + Q.symm q)).comp
          Q.symm.toContinuousLinearEquiv.toContinuousLinearMap)) q := by
    change HasFDerivAt (Q.toContinuousLinearEquiv ∘ (gradReal f ∘ fun y ↦ a + Q.symm y)) _ q
    exact Q.toContinuousLinearEquiv.hasFDerivAt.comp q (hgrad_diff.hasFDerivAt.comp q haff)
  rw [hgrad_ev.fderiv_eq, hcomp.fderiv]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, Q.norm_map]
    calc ‖fderiv ℝ (gradReal f) (a + Q.symm q) (Q.symm v)‖
        ≤ ‖fderiv ℝ (gradReal f) (a + Q.symm q)‖ * ‖Q.symm v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (gradReal f) (a + Q.symm q)‖ * ‖v‖ := by rw [Q.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h1 := ContinuousLinearMap.le_opNorm
      (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ (gradReal f) (a + Q.symm q)).comp
          Q.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (Q v)
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, Q.norm_map, Q.symm_apply_apply] at h1
    exact h1

public lemma measurePreserving_rigid (a : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) :
    MeasurePreserving (fun y : Euclid3 ↦ a + Q.symm y) volume volume :=
  (measurePreserving_add_left (volume : Measure Euclid3) a).comp Q.symm.measurePreserving

public lemma integral_norm_sq_le_of_eLpNorm_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euclid3} {f : Euclid3 → E} {M : ℝ} (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable f μ) (hle : eLpNorm f 2 μ ≤ ENNReal.ofReal M) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ ∧ ∫ x, ‖f x‖ ^ 2 ∂μ ≤ M ^ 2 := by
  have hmem : MemLp f 2 μ := hle.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hmeas).mp hmem
  refine ⟨hint, ?_⟩
  have hlint : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ ≤ ENNReal.ofReal (M ^ 2) := by
    have hpow : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = (eLpNorm f 2 μ) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    have hfun : (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2)) = fun x ↦ ‖f x‖ₑ ^ (2 : ℝ) := by
      ext x
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_ofNat]
    rw [hfun, hpow]
    calc (eLpNorm f 2 μ) ^ (2 : ℝ)
        ≤ (ENNReal.ofReal M) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
      _ = (ENNReal.ofReal M) ^ (2 : ℕ) := ENNReal.rpow_ofNat _ 2
      _ = ENNReal.ofReal (M ^ 2) := (ENNReal.ofReal_pow hM 2).symm
  have hEq : ∫ x, ‖f x‖ ^ 2 ∂μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint.aestronglyMeasurable
  rw [hEq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans
    (by rw [ENNReal.toReal_ofReal (sq_nonneg M)])

public lemma sq_integral_norm_le_mul_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    {S : Set Euclid3} (hS_fin : volume S ≠ ⊤) {u : Euclid3 → E}
    (hu : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) S volume)
    (hu1 : IntegrableOn (fun x ↦ ‖u x‖) S volume) :
    (∫ x in S, ‖u x‖) ^ 2 ≤ volume.real S * ∫ x in S, ‖u x‖ ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin.lt_top⟩
  by_cases hV : volume.real S = 0
  · have hμ0 : volume S = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hV
      exact hV.resolve_right hS_fin
    have hrest : volume.restrict S = 0 := Measure.restrict_eq_zero.mpr hμ0
    simp [hV, hrest]
  · have hVpos : 0 < volume.real S := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV)
    set c : ℝ := (∫ x in S, ‖u x‖) / volume.real S
    have hquad : 0 ≤ ∫ x in S, (‖u x‖ - c) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (‖u x‖ - c) ^ 2) =
        fun x ↦ ‖u x‖ ^ 2 - (2 * c) * ‖u x‖ + c ^ 2 := by
      ext x; ring
    have hsub_int : IntegrableOn (fun x ↦ ‖u x‖ ^ 2 - (2 * c) * ‖u x‖) S volume :=
      hu.sub (hu1.const_mul (2 * c))
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hu (hu1.const_mul (2 * c)), integral_const_mul, integral_const] at hquad
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hquad
    have hmul : 0 ≤ volume.real S *
        (((∫ x in S, ‖u x‖ ^ 2) - 2 * c * (∫ x in S, ‖u x‖)) + volume.real S * c ^ 2) :=
      mul_nonneg hVpos.le hquad
    have hc : volume.real S * c = ∫ x in S, ‖u x‖ := mul_div_cancel₀ _ hVpos.ne'
    have hsimp : volume.real S *
        (((∫ x in S, ‖u x‖ ^ 2) - 2 * c * (∫ x in S, ‖u x‖)) + volume.real S * c ^ 2) =
        volume.real S * (∫ x in S, ‖u x‖ ^ 2) - (∫ x in S, ‖u x‖) ^ 2 := by
      calc volume.real S *
            (((∫ x in S, ‖u x‖ ^ 2) - 2 * c * (∫ x in S, ‖u x‖)) + volume.real S * c ^ 2)
          = volume.real S * (∫ x in S, ‖u x‖ ^ 2) -
              2 * (volume.real S * c) * (∫ x in S, ‖u x‖) + (volume.real S * c) ^ 2 := by ring
        _ = volume.real S * (∫ x in S, ‖u x‖ ^ 2) - (∫ x in S, ‖u x‖) ^ 2 := by rw [hc]; ring
    linarith

public lemma tendsto_l2_translate_zero {R₁ R₂ : ℝ} (hR : R₁ + 1 ≤ R₂)
    {f : Euclid3 → Euclid3} (hf : MemLp f 2 (volume.restrict (ball (0 : Euclid3) R₂)))
    {v : ℕ → Euclid3} (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in ball (0 : Euclid3) R₁, ‖f (x - v n) - f x‖ ^ 2) atTop (𝓝 0) := by
  set B₂ : Set Euclid3 := ball (0 : Euclid3) R₂
  set B₁ : Set Euclid3 := ball (0 : Euclid3) R₁
  set f₀ : Euclid3 → Euclid3 := B₂.indicator f
  have hf₀ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  set V : ℝ := volume.real B₁ + 1
  have hV_pos : 0 < V := by
    dsimp only [V, Measure.real]; linarith [ENNReal.toReal_nonneg (a := volume B₁)]
  set δ : ℝ := Real.sqrt (ε / 18)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have h9δ : 9 * δ ^ 2 < ε := by
    have hsq : δ ^ 2 = ε / 18 := Real.sq_sqrt (by positivity)
    linarith
  obtain ⟨g, _, hfg_lp, hg_cont, hg_mem⟩ :=
    hf₀.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  obtain ⟨hfg_int, hfg_sq⟩ := integral_norm_sq_le_of_eLpNorm_le hδ_pos.le
    (hf₀.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable) hfg_lp
  have hg_uc : UniformContinuousOn g (closedBall (0 : Euclid3) (R₁ + 1)) :=
    (isCompact_closedBall (0 : Euclid3) (R₁ + 1)).uniformContinuousOn_of_continuous
      hg_cont.continuousOn
  set η : ℝ := δ / Real.sqrt V
  have hη_pos : 0 < η := div_pos hδ_pos (Real.sqrt_pos.mpr hV_pos)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hg_uc η hη_pos
  have hv_ev : ∀ᶠ n in atTop, ‖v n‖ < min 1 ρ := by
    have h1 := (Metric.tendsto_atTop.mp hv) (min 1 ρ) (lt_min one_pos hρ_pos)
    filter_upwards [Filter.eventually_atTop.mpr h1] with n hn
    simpa [dist_zero_right] using hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hv_ev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hvn_lt1 : ‖v n‖ < 1 := lt_of_lt_of_le (hN n hn) (min_le_left _ _)
  have hvn_ltρ : ‖v n‖ < ρ := lt_of_lt_of_le (hN n hn) (min_le_right _ _)
  have htrans_mem : ∀ x ∈ B₁, x ∈ B₂ ∧ x - v n ∈ B₂ := fun x hx ↦ by
    dsimp only [B₁, B₂] at hx ⊢
    rw [mem_ball_zero_iff] at hx
    refine ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr ?_⟩
    calc ‖x - v n‖ ≤ ‖x‖ + ‖v n‖ := norm_sub_le _ _
      _ < R₁ + 1 := by linarith
      _ ≤ R₂ := hR
  have hpt : ∀ x ∈ B₁, ‖f (x - v n) - f x‖ ^ 2 ≤
      3 * (‖(f₀ - g) (x - v n)‖ ^ 2 + ‖g (x - v n) - g x‖ ^ 2 + ‖(f₀ - g) x‖ ^ 2) := fun x hx ↦ by
    have hxB := htrans_mem x hx
    have hfx : f x = f₀ x := (indicator_of_mem hxB.1 f).symm
    have hfxv : f (x - v n) = f₀ (x - v n) := (indicator_of_mem hxB.2 f).symm
    have htri : ‖f (x - v n) - f x‖ ≤
        ‖(f₀ - g) (x - v n)‖ + ‖g (x - v n) - g x‖ + ‖(f₀ - g) x‖ := by
      rw [hfx, hfxv]
      have hdecomp : f₀ (x - v n) - f₀ x =
          (f₀ (x - v n) - g (x - v n)) + (g (x - v n) - g x) + (-(f₀ x - g x)) := by abel
      rw [hdecomp]
      calc ‖(f₀ (x - v n) - g (x - v n)) + (g (x - v n) - g x) + (-(f₀ x - g x))‖
          ≤ ‖(f₀ (x - v n) - g (x - v n)) + (g (x - v n) - g x)‖ + ‖-(f₀ x - g x)‖ :=
            norm_add_le _ _
        _ ≤ ‖f₀ (x - v n) - g (x - v n)‖ + ‖g (x - v n) - g x‖ + ‖f₀ x - g x‖ := by
            rw [norm_neg]; linarith [norm_add_le (f₀ (x - v n) - g (x - v n)) (g (x - v n) - g x)]
    have hsq3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
        (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c _ _ _ ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    calc ‖f (x - v n) - f x‖ ^ 2
        ≤ (‖(f₀ - g) (x - v n)‖ + ‖g (x - v n) - g x‖ + ‖(f₀ - g) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 3 * (‖(f₀ - g) (x - v n)‖ ^ 2 + ‖g (x - v n) - g x‖ ^ 2 + ‖(f₀ - g) x‖ ^ 2) :=
          hsq3 _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have hshift_int : Integrable (fun x : Euclid3 ↦ ‖(f₀ - g) (x - v n)‖ ^ 2) volume :=
    hfg_int.comp_sub_right (v n)
  have hg_diff_int : IntegrableOn (fun x ↦ ‖g (x - v n) - g x‖ ^ 2) B₁ volume := by
    have hc : Continuous (fun x ↦ ‖g (x - v n) - g x‖ ^ 2) :=
      ((hg_cont.comp (continuous_id.sub continuous_const)).sub hg_cont).norm.pow 2
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₁)).mono_set
      ball_subset_closedBall
  have hshift_on : IntegrableOn (fun x ↦ ‖(f₀ - g) (x - v n)‖ ^ 2) B₁ volume :=
    hshift_int.integrableOn
  have hfg_on : IntegrableOn (fun x ↦ ‖(f₀ - g) x‖ ^ 2) B₁ volume := hfg_int.integrableOn
  have hsum12_on : IntegrableOn (fun x ↦ ‖(f₀ - g) (x - v n)‖ ^ 2 + ‖g (x - v n) - g x‖ ^ 2)
      B₁ volume := hshift_on.add hg_diff_int
  have hsum123_on : IntegrableOn
      (fun x ↦ ‖(f₀ - g) (x - v n)‖ ^ 2 + ‖g (x - v n) - g x‖ ^ 2 + ‖(f₀ - g) x‖ ^ 2)
      B₁ volume := hsum12_on.add hfg_on
  have hlhs_int : IntegrableOn (fun x ↦ ‖f (x - v n) - f x‖ ^ 2) B₁ volume := by
    have hfv_meas : AEStronglyMeasurable (fun x ↦ f₀ (x - v n)) (volume.restrict B₁) :=
      (hf₀.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume (v n)).quasiMeasurePreserving).restrict
    have hf_meas : AEStronglyMeasurable (fun x ↦ f (x - v n) - f x) (volume.restrict B₁) := by
      refine (hfv_meas.sub hf₀.aestronglyMeasurable.restrict).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hxB := htrans_mem x hx
      simp [f₀, indicator_of_mem hxB.1, indicator_of_mem hxB.2]
    refine (hsum123_on.const_mul 3).mono' (hf_meas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x hx
  have hI1 : ∫ x in B₁, ‖(f₀ - g) (x - v n)‖ ^ 2 ≤ δ ^ 2 := by
    calc ∫ x in B₁, ‖(f₀ - g) (x - v n)‖ ^ 2
        ≤ ∫ x, ‖(f₀ - g) (x - v n)‖ ^ 2 :=
          setIntegral_le_integral hshift_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ = ∫ x, ‖(f₀ - g) x‖ ^ 2 :=
          (measurePreserving_sub_right (volume : Measure Euclid3) (v n)).integral_comp
            (Homeomorph.subRight (v n)).measurableEmbedding (fun x ↦ ‖(f₀ - g) x‖ ^ 2)
      _ ≤ δ ^ 2 := hfg_sq
  have hI3 : ∫ x in B₁, ‖(f₀ - g) x‖ ^ 2 ≤ δ ^ 2 :=
    (setIntegral_le_integral hfg_int (ae_of_all _ fun _ ↦ sq_nonneg _)).trans hfg_sq
  have hI2 : ∫ x in B₁, ‖g (x - v n) - g x‖ ^ 2 ≤ δ ^ 2 := by
    have hfin : IsFiniteMeasure (volume.restrict B₁) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hbd : ∀ x ∈ B₁, ‖g (x - v n) - g x‖ ^ 2 ≤ η ^ 2 := fun x hx ↦ by
      have hx1 : x ∈ closedBall (0 : Euclid3) (R₁ + 1) := by
        rw [mem_closedBall_zero_iff]; rw [mem_ball_zero_iff] at hx; linarith
      have hx2 : x - v n ∈ closedBall (0 : Euclid3) (R₁ + 1) := by
        rw [mem_closedBall_zero_iff]; rw [mem_ball_zero_iff] at hx
        exact (norm_sub_le _ _).trans (by linarith)
      have hd : dist (x - v n) x < ρ := by
        rw [dist_eq_norm, show x - v n - x = -v n by abel, norm_neg]; exact hvn_ltρ
      have hgv := hρ (x - v n) hx2 x hx1 hd
      rw [dist_eq_norm] at hgv
      exact pow_le_pow_left₀ (norm_nonneg _) hgv.le 2
    calc ∫ x in B₁, ‖g (x - v n) - g x‖ ^ 2
        ≤ ∫ _ in B₁, η ^ 2 :=
          setIntegral_mono_on hg_diff_int (integrable_const _) measurableSet_ball hbd
      _ = volume.real B₁ * η ^ 2 := by simp
      _ ≤ V * η ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [V]; linarith) (sq_nonneg _)
      _ = δ ^ 2 := by
          dsimp only [η]
          rw [div_pow, Real.sq_sqrt hV_pos.le]
          field_simp [hV_pos.ne']
  have htot : ∫ x in B₁, ‖f (x - v n) - f x‖ ^ 2 ≤ 9 * δ ^ 2 := by
    calc ∫ x in B₁, ‖f (x - v n) - f x‖ ^ 2
        ≤ ∫ x in B₁, 3 * (‖(f₀ - g) (x - v n)‖ ^ 2 +
            ‖g (x - v n) - g x‖ ^ 2 + ‖(f₀ - g) x‖ ^ 2) :=
          setIntegral_mono_on hlhs_int (hsum123_on.const_mul 3) measurableSet_ball hpt
      _ = 3 * ((∫ x in B₁, ‖(f₀ - g) (x - v n)‖ ^ 2) +
            (∫ x in B₁, ‖g (x - v n) - g x‖ ^ 2) + (∫ x in B₁, ‖(f₀ - g) x‖ ^ 2)) := by
          rw [integral_const_mul, integral_add hsum12_on hfg_on, integral_add hshift_on hg_diff_int]
      _ ≤ 3 * (δ ^ 2 + δ ^ 2 + δ ^ 2) := by linarith
      _ = 9 * δ ^ 2 := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact htot.trans_lt h9δ

/-! ### Part 2: Tangential Gradient Agreement and Dirichlet Principle -/

private lemma eq_zero_at_zero_of_integral_eq_zero' {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Icc 0 a))
    (hint : ∀ τ ∈ Ioc (0 : ℝ) a, ∫ t in (0 : ℝ)..τ, f t = 0) : f 0 = 0 := by
  by_contra hne
  wlog hpos : 0 < f 0 generalizing f
  · have hneg : 0 < (-f) 0 := by
      simp only [Pi.neg_apply, Left.neg_pos_iff]
      exact lt_of_le_of_ne (not_lt.mp hpos) hne
    exact this hf.neg (fun τ hτ ↦ by simp [intervalIntegral.integral_neg, hint τ hτ])
      (by simp [hne]) hneg
  have hca : ContinuousWithinAt f (Icc 0 a) 0 := hf 0 ⟨le_rfl, ha.le⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hca (f 0 / 2) (by positivity)
  set τ : ℝ := min a (δ / 2)
  have hτ_pos : 0 < τ := lt_min ha (by positivity)
  have hτ_le : τ ≤ a := min_le_left _ _
  have hlow : ∀ t ∈ Icc (0 : ℝ) τ, f 0 / 2 ≤ f t := fun t ht ↦ by
    have h1 := hδ ⟨ht.1, ht.2.trans hτ_le⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (by linarith))
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  have h0 : ∫ t in (0 : ℝ)..τ, f t = 0 := hint τ ⟨hτ_pos, hτ_le⟩
  have hpos_int : (f 0 / 2) * τ ≤ ∫ t in (0 : ℝ)..τ, f t := by
    have hle := intervalIntegral.integral_mono_on hτ_pos.le
      (intervalIntegrable_const (μ := volume))
      ((hf.mono (Icc_subset_Icc_right hτ_le)).intervalIntegrable_of_Icc hτ_pos.le) hlow
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    linarith
  nlinarith

/-- If `w ∈ C⁰(closure D)` is differentiable on `D` with `∇w = W` extending continuously to
`closure D`, and `w = g` on `∂D` for a `C¹` function `g`, then the tangential components of `W`
and `∇g` agree pointwise everywhere on `∂D`. -/
public lemma tangentialGrad_eq_of_eqOn_frontier (D : SmoothStarDomain)
    {w g : Euclid3 → ℝ} {W : Euclid3 → Euclid3}
    (hg : ContDiff ℝ 1 g)
    (hw_diff : ∀ y ∈ D.openSet, DifferentiableAt ℝ w y)
    (hw_cont : ContinuousOn w (closure D.openSet))
    (hW_cont : ContinuousOn W (closure D.openSet))
    (heq_fr : EqOn w g (frontier D.openSet))
    (hgrad_eq : EqOn (gradReal w) W D.openSet)
    {Q : Euclid3} (hQ : Q ∈ frontier D.openSet) :
    W Q - ⟪W Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q =
      gradReal g Q - ⟪gradReal g Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q := by
  let v : Euclid3 → ℝ := fun y ↦ w y - g y
  let V : Euclid3 → Euclid3 := fun y ↦ W y - gradReal g y
  have hQ0 : Q ≠ 0 := D.frontier_subset_compl_zero hQ
  have hν_norm : ‖D.outwardNormal Q‖ = 1 := D.norm_outwardNormal hQ0
  have hv_cont : ContinuousOn v (closure D.openSet) := hw_cont.sub hg.continuous.continuousOn
  have hV_cont : ContinuousOn V (closure D.openSet) :=
    hW_cont.sub (contDiff_gradReal_of_le (m := 0) hg (by simp)).continuous.continuousOn
  have hv_fr : ∀ z ∈ frontier D.openSet, v z = 0 := fun z hz ↦ sub_eq_zero.mpr (heq_fr hz)
  have hv_diff : ∀ y ∈ D.openSet, DifferentiableAt ℝ v y := fun y hy ↦
    (hw_diff y hy).sub (hg.differentiable one_ne_zero y)
  have hgrad_v : ∀ y ∈ D.openSet, gradReal v y = V y := fun y hy ↦ by
    dsimp only [v, V]
    rw [gradReal_sub_at (hw_diff y hy) (hg.differentiable one_ne_zero y), hgrad_eq hy]
  have horth : ∀ τ : Euclid3, ⟪τ, D.outwardNormal Q⟫_ℝ = 0 → ⟪V Q, τ⟫_ℝ = 0 := by
    intro τ hτ_orth
    have hgQ : D.gauge Q = 1 := D.frontier_openSet_eq.subset hQ
    have hfg_τ : fderiv ℝ D.gauge Q τ = 0 := by
      have h1 : ⟪gradReal D.gauge Q, τ⟫_ℝ = 0 := by
        rw [real_inner_comm]
        have h2 : ⟪τ, D.outwardNormal Q⟫_ℝ =
            ‖gradReal D.gauge Q‖⁻¹ * ⟪τ, gradReal D.gauge Q⟫_ℝ := by
          rw [D.outwardNormal_apply, inner_smul_right]
        rw [hτ_orth] at h2
        exact (mul_eq_zero.mp h2.symm).resolve_left
          (inv_ne_zero (D.norm_gradReal_gauge_pos hQ0).ne')
      rwa [← inner_gradReal_eq_fderiv]
    let c : ℝ → Euclid3 := fun t ↦ (D.gauge (Q + t • τ))⁻¹ • (Q + t • τ)
    have hopen_nz : ({(0 : Euclid3)}ᶜ : Set Euclid3) ∈ 𝓝 Q :=
      isOpen_compl_singleton.mem_nhds hQ0
    have hgauge_pos : ∀ z : Euclid3, z ≠ 0 → 0 < D.gauge z := fun z hz ↦ by
      rw [D.gauge_apply]; positivity [norm_pos_iff.mpr hz, D.ρ_pos hz]
    have hη_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Q + t • τ ≠ 0 := by
      have hc0 : ContinuousAt (fun t : ℝ ↦ Q + t • τ) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact hc0.preimage_mem_nhds (by rw [zero_smul, add_zero]; exact hopen_nz)
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.eventually_nhds_iff.mp hη_ev
    have hc_cd : ContDiffOn ℝ 1 c (Ioo (-η) η) := by
      have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ Q + t • τ) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hnz : ∀ t ∈ Ioo (-η) η, Q + t • τ ≠ 0 := fun t ht ↦
        hη_sub (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)
      have hgc : ContDiffOn ℝ 1 (fun t : ℝ ↦ D.gauge (Q + t • τ)) (Ioo (-η) η) :=
        (D.contDiffOn_gauge.of_le (by simp)).comp hlin.contDiffOn fun t ht ↦ hnz t ht
      exact (hgc.inv fun t ht ↦ (hgauge_pos _ (hnz t ht)).ne').smul hlin.contDiffOn
    have hc_mem_fr : ∀ t ∈ Ioo (-η) η, c t ∈ frontier D.openSet := fun t ht ↦ by
      have hnz : Q + t • τ ≠ 0 := hη_sub (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)
      have hgp := hgauge_pos _ hnz
      rw [D.frontier_openSet_eq]
      change D.gauge ((D.gauge (Q + t • τ))⁻¹ • (Q + t • τ)) = 1
      rw [D.gauge_smul (inv_pos.mpr hgp), inv_mul_cancel₀ hgp.ne']
    have hc0 : c 0 = Q := by simp [c, hgQ]
    have hc_deriv0 : HasDerivAt c τ 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ Q + t • τ) τ 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) Q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const τ)
      have hgd : HasDerivAt (fun t : ℝ ↦ D.gauge (Q + t • τ)) 0 0 := by
        have hq0 : Q + (0 : ℝ) • τ = Q := by simp
        have h1 : HasFDerivAt D.gauge (fderiv ℝ D.gauge (Q + (0 : ℝ) • τ)) (Q + (0 : ℝ) • τ) := by
          rw [hq0]
          exact ((D.contDiffOn_gauge.contDiffAt hopen_nz).differentiableAt (by simp)).hasFDerivAt
        have h2 := h1.comp_hasDerivAt 0 hlin
        rwa [hq0, hfg_τ] at h2
      have hinv : HasDerivAt (fun t : ℝ ↦ (D.gauge (Q + t • τ))⁻¹) 0 0 := by
        have h := hgd.fun_inv (by simp [hgQ])
        rwa [neg_zero, zero_div] at h
      simpa [c, hgQ] using hinv.fun_smul hlin
    have hc_cont_Icc : ContinuousOn c (Icc 0 (η / 2)) :=
      hc_cd.continuousOn.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdc_cont_all : ContinuousOn (deriv c) (Icc 0 (η / 2)) :=
      ((hc_cd.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl).congr
        (fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioo ht).symm)).mono
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hsc_inD : ∀ s ∈ Ico (1 / 2 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (η / 2), s • c t ∈ D.openSet := by
      intro s hs t ht
      have hfr := hc_mem_fr t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [D.mem_openSet_iff, D.gauge_smul (by linarith [hs.1]),
        D.frontier_openSet_eq.subset hfr, mul_one]
      exact hs.2
    have hsc_cl : ∀ s ∈ Icc (1 / 2 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (η / 2),
        s • c t ∈ closure D.openSet := by
      intro s hs t ht
      have hfr := hc_mem_fr t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [D.closure_openSet_eq]
      change D.gauge (s • c t) ≤ 1
      rw [D.gauge_smul (by linarith [hs.1]), D.frontier_openSet_eq.subset hfr, mul_one]
      exact hs.2
    have hint_zero : ∀ u ∈ Ioc (0 : ℝ) (η / 2),
        ∫ t in (0 : ℝ)..u, ⟪V (c t), deriv c t⟫_ℝ = 0 := by
      intro u hu
      let sn : ℕ → ℝ := fun n ↦ 1 - 1 / (2 * ((n : ℝ) + 1))
      have hsn_mem : ∀ n, sn n ∈ Ico (1 / 2 : ℝ) 1 := fun n ↦ by
        have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hq : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 :=
          one_div_le_one_div_of_le two_pos (by linarith)
        have hqp : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
        exact ⟨by dsimp [sn]; linarith, by dsimp [sn]; linarith⟩
      have hsn_tend : Tendsto sn atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
        have heq : sn = fun n : ℕ ↦ 1 - (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := by
          ext n; dsimp only [sn]; field_simp
        rw [heq]; simpa using tendsto_const_nhds.sub h0
      have hstep : ∀ n, v (sn n • c u) - v (sn n • c 0) =
          ∫ t in (0 : ℝ)..u, ⟪V (sn n • c t), sn n • deriv c t⟫_ℝ := fun n ↦ by
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
            HasDerivAt (fun s ↦ v (sn n • c s))
              ⟪V (sn n • c t), sn n • deriv c t⟫_ℝ t := fun t ht ↦ by
          rw [uIcc_of_le hu.1.le] at ht
          have htI : t ∈ Ioo (-η) η := ⟨by linarith [ht.1], by linarith [ht.2, hu.2]⟩
          have htC : t ∈ Icc (0 : ℝ) (η / 2) := ⟨ht.1, ht.2.trans hu.2⟩
          have hcd_t : HasDerivAt c (deriv c t) t :=
            ((hc_cd.contDiffAt (isOpen_Ioo.mem_nhds htI)).differentiableAt one_ne_zero).hasDerivAt
          have hmem : sn n • c t ∈ D.openSet := hsc_inD (sn n) (hsn_mem n) t htC
          have hcomp := (hv_diff _ hmem).hasFDerivAt.comp_hasDerivAt t (hcd_t.const_smul (sn n))
          rwa [← inner_gradReal_eq_fderiv, hgrad_v _ hmem] at hcomp
        have hint : IntervalIntegrable
            (fun t ↦ ⟪V (sn n • c t), sn n • deriv c t⟫_ℝ) volume 0 u := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hu.1.le]
          have h1 : ContinuousOn (fun t ↦ V (sn n • c t)) (Icc 0 u) :=
            hV_cont.comp ((hc_cont_Icc.mono (Icc_subset_Icc_right hu.2)).const_smul (sn n))
              fun t ht ↦ hsc_cl (sn n) (Ico_subset_Icc_self (hsn_mem n)) t
                ⟨ht.1, ht.2.trans hu.2⟩
          exact h1.inner ((hdc_cont_all.mono (Icc_subset_Icc_right hu.2)).const_smul (sn n))
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
      have hlhs : Tendsto (fun n ↦ v (sn n • c u) - v (sn n • c 0)) atTop (𝓝 0) := by
        have hlim : ∀ t ∈ Icc (0 : ℝ) (η / 2),
            Tendsto (fun n ↦ v (sn n • c t)) atTop (𝓝 (v (c t))) := fun t ht ↦ by
          have hct : c t ∈ closure D.openSet := by simpa using hsc_cl 1 ⟨by norm_num, le_rfl⟩ t ht
          exact (hv_cont.continuousWithinAt hct).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa using hsn_tend.smul_const (c t))
              (Eventually.of_forall fun n ↦ hsc_cl (sn n) (Ico_subset_Icc_self (hsn_mem n)) t ht))
        have hsub := (hlim u ⟨hu.1.le, hu.2⟩).sub (hlim 0 ⟨le_rfl, by positivity⟩)
        rw [hv_fr _ (hc_mem_fr u ⟨by linarith [hu.1], by linarith [hu.2]⟩),
          hc0, hv_fr _ hQ, sub_self] at hsub
        simpa [hc0] using hsub
      have hrhs : Tendsto
          (fun n ↦ ∫ t in (0 : ℝ)..u, ⟪V (sn n • c t), sn n • deriv c t⟫_ℝ)
          atTop (𝓝 (∫ t in (0 : ℝ)..u, ⟪V (c t), deriv c t⟫_ℝ)) := by
        have hcomp_prod : IsCompact (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) u) :=
          isCompact_Icc.prod isCompact_Icc
        have hV_prod : ContinuousOn (fun p : ℝ × ℝ ↦ V (p.1 • c p.2))
            (Icc (1 / 2 : ℝ) 1 ×ˢ Icc 0 u) :=
          hV_cont.comp (continuousOn_fst.smul (hc_cont_Icc.comp continuousOn_snd
            fun p hp ↦ ⟨hp.2.1, hp.2.2.trans hu.2⟩))
            fun p hp ↦ hsc_cl p.1 hp.1 p.2 ⟨hp.2.1, hp.2.2.trans hu.2⟩
        obtain ⟨MV, hMV⟩ := hcomp_prod.exists_bound_of_continuousOn hV_prod
        have hdc_cont : ContinuousOn (deriv c) (Icc 0 u) :=
          hdc_cont_all.mono (Icc_subset_Icc_right hu.2)
        obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc_cont
        have hMV_nn : 0 ≤ MV :=
          (norm_nonneg _).trans (hMV (1, 0) ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, hu.1.le⟩⟩)
        simp_rw [intervalIntegral.integral_of_le hu.1.le]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ MV * Mc) (fun n ↦ ?_)
          (integrableOn_const (by simp)) (fun n ↦ ?_) ?_
        · have h1 : ContinuousOn (fun t ↦ V (sn n • c t)) (Icc 0 u) :=
            hV_cont.comp ((hc_cont_Icc.mono (Icc_subset_Icc_right hu.2)).const_smul (sn n))
              fun t ht ↦ hsc_cl (sn n) (Ico_subset_Icc_self (hsn_mem n)) t
                ⟨ht.1, ht.2.trans hu.2⟩
          exact ((h1.inner (hdc_cont.const_smul (sn n))).mono Ioc_subset_Icc_self
            ).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht' : t ∈ Icc 0 u := Ioc_subset_Icc_self ht
          calc ‖⟪V (sn n • c t), sn n • deriv c t⟫_ℝ‖
              ≤ ‖V (sn n • c t)‖ * ‖sn n • deriv c t‖ := norm_inner_le_norm _ _
            _ ≤ MV * Mc := by
                have hsn1 : ‖sn n • deriv c t‖ ≤ Mc := by
                  rw [norm_smul, Real.norm_of_nonneg (by linarith [(hsn_mem n).1])]
                  exact (mul_le_mul (hsn_mem n).2.le (hMc t ht') (norm_nonneg _)
                    zero_le_one).trans (by rw [one_mul])
                exact mul_le_mul (hMV (sn n, t) ⟨Ico_subset_Icc_self (hsn_mem n), ht'⟩) hsn1
                  (norm_nonneg _) hMV_nn
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht' : t ∈ Icc 0 u := Ioc_subset_Icc_self ht
          have hct_m : c t ∈ closure D.openSet := by
            simpa using hsc_cl 1 ⟨by norm_num, le_rfl⟩ t ⟨ht'.1, ht'.2.trans hu.2⟩
          have hVt : Tendsto (fun n ↦ V (sn n • c t)) atTop (𝓝 (V (c t))) :=
            (hV_cont.continuousWithinAt hct_m).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by simpa using hsn_tend.smul_const (c t))
                (Eventually.of_forall fun n ↦
                  hsc_cl (sn n) (Ico_subset_Icc_self (hsn_mem n)) t ⟨ht'.1, ht'.2.trans hu.2⟩))
          exact hVt.inner (by simpa using hsn_tend.smul_const (deriv c t))
      rw [funext hstep] at hlhs
      exact tendsto_nhds_unique hrhs hlhs
    have hg_cont : ContinuousOn (fun t ↦ ⟪V (c t), deriv c t⟫_ℝ) (Icc 0 (η / 2)) :=
      (hV_cont.comp hc_cont_Icc fun t ht ↦ by
        simpa using hsc_cl 1 ⟨by norm_num, le_rfl⟩ t ht).inner hdc_cont_all
    have hg0 := eq_zero_at_zero_of_integral_eq_zero' (by positivity) hg_cont hint_zero
    simpa [hc0, hc_deriv0.deriv] using hg0
  let tvec : Euclid3 := V Q - ⟪V Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q
  have ht_orth : ⟪tvec, D.outwardNormal Q⟫_ℝ = 0 := by
    simp only [tvec, inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      hν_norm, one_pow, mul_one, sub_self]
  have ht_sq : ‖tvec‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 : ⟪tvec, tvec⟫_ℝ =
        ⟪V Q, tvec⟫_ℝ - ⟪V Q, D.outwardNormal Q⟫_ℝ * ⟪D.outwardNormal Q, tvec⟫_ℝ := by
      simp only [tvec, inner_sub_left, inner_smul_left, conj_trivial]
    rw [h1, horth tvec ht_orth, real_inner_comm tvec (D.outwardNormal Q), ht_orth,
      mul_zero, sub_self]
  have ht0 : tvec = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ht_sq)
  have hsub : (W Q - ⟪W Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q) -
      (gradReal g Q - ⟪gradReal g Q, D.outwardNormal Q⟫_ℝ • D.outwardNormal Q) = tvec := by
    simp only [tvec, V, inner_sub_left, sub_smul]; abel
  exact sub_eq_zero.mp (hsub.trans ht0)

/-- **Dirichlet principle on a `SmoothStarDomain`**: if `w` is harmonic on `D` with `C¹(closure D)`
extension agreeing with smooth `g` on `∂D`, and `h` is harmonic on a neighborhood of `closure D`,
then `∫_D ‖∇w - ∇h‖² ≤ ∫_D ‖∇g - ∇h‖²`. -/
public lemma dirichlet_principle_smoothStarDomain (D : SmoothStarDomain)
    {w g h : Euclid3 → ℝ} {W : Euclid3 → Euclid3}
    (hg : ContDiff ℝ ∞ g)
    (hw_harm : HarmonicOnNhd w D.openSet)
    (hw_cont : ContinuousOn w (closure D.openSet))
    (hW_cont : ContinuousOn W (closure D.openSet))
    (heq_fr : EqOn w g (frontier D.openSet))
    (hW_eq : EqOn (gradReal w) W D.openSet)
    (hh_harm : ∀ q ∈ closure D.openSet, HarmonicAt h q) :
    ∫ q in D.openSet, ‖gradReal w q - gradReal h q‖ ^ 2 ≤
      ∫ q in D.openSet, ‖gradReal g q - gradReal h q‖ ^ 2 := by
  have hU_open : IsOpen {q : Euclid3 | HarmonicAt h q} := isOpen_setOfPred_harmonicAt h
  have hh_cd : ContDiffOn ℝ ∞ h {q | HarmonicAt h q} := fun q hq ↦
    hq.analyticAt.contDiffAt.contDiffWithinAt
  have hgh_cd : ContDiffOn ℝ 1 (gradReal h) {q | HarmonicAt h q} :=
    contDiffOn_gradReal hU_open hh_cd (by simp)
  have hgh_cont : ContinuousOn (gradReal h) (closure D.openSet) :=
    hgh_cd.continuousOn.mono hh_harm
  have hw_cd : ContDiffOn ℝ ∞ w D.openSet := fun q hq ↦
    (hw_harm q hq).analyticAt.contDiffAt.contDiffWithinAt
  have hgw_cd : ContDiffOn ℝ 1 (gradReal w) D.openSet :=
    contDiffOn_gradReal D.isOpen_openSet hw_cd (by simp)
  have hW_cd : ContDiffOn ℝ 1 W D.openSet := hgw_cd.congr fun q hq ↦ (hW_eq hq).symm
  let F : Euclid3 → Euclid3 := fun q ↦ (w q - g q) • (W q - gradReal h q)
  have hF_cd : ContDiffOn ℝ 1 F D.openSet :=
    ((hw_cd.of_le (by simp)).sub (hg.contDiffOn.of_le (by simp))).smul
      (hW_cd.sub (hgh_cd.mono (subset_closure.trans hh_harm)))
  have hF_cont : ContinuousOn F (closure D.openSet) :=
    (hw_cont.sub hg.continuous.continuousOn).smul (hW_cont.sub hgh_cont)
  have hF_div : ∀ q ∈ D.openSet,
      fderivDivergence F q = ⟪W q - gradReal g q, W q - gradReal h q⟫_ℝ := fun q hq ↦ by
    have hqN : D.openSet ∈ 𝓝 q := D.isOpen_openSet.mem_nhds hq
    have hqH : {z | HarmonicAt h z} ∈ 𝓝 q := hU_open.mem_nhds (hh_harm q (subset_closure hq))
    have hwd : DifferentiableAt ℝ w q := (hw_cd.contDiffAt hqN).differentiableAt (by simp)
    have hgd : DifferentiableAt ℝ g q := hg.differentiable (by simp) q
    have hWd : DifferentiableAt ℝ W q := (hW_cd.contDiffAt hqN).differentiableAt one_ne_zero
    have hghd : DifferentiableAt ℝ (gradReal h) q :=
      (hgh_cd.contDiffAt hqH).differentiableAt one_ne_zero
    have hdiv_W : fderivDivergence W q = 0 := by
      have hev : W =ᶠ[𝓝 q] gradReal w :=
        Filter.eventually_of_mem hqN fun z hz ↦ (hW_eq hz).symm
      rw [fderivDivergence_eq_of_eventuallyEq hev,
        fderivDivergence_gradReal_eq_laplacian ((hw_cd.contDiffAt hqN).of_le (by simp))]
      exact (hw_harm q hq).2.eq_of_nhds
    have hdiv_gh : fderivDivergence (gradReal h) q = 0 := by
      rw [fderivDivergence_gradReal_eq_laplacian ((hh_cd.contDiffAt hqH).of_le (by simp))]
      exact (hh_harm q (subset_closure hq)).2.eq_of_nhds
    rw [show F = fun y ↦ (w y - g y) • (W y - gradReal h y) from rfl,
      fderivDivergence_smul_at (η := fun y ↦ w y - g y) (F := fun y ↦ W y - gradReal h y)
        (hwd.sub hgd) (hWd.sub hghd),
      gradReal_sub_at hwd hgd, hW_eq hq,
      fderivDivergence_sub_at hWd hghd, hdiv_W, hdiv_gh, sub_self, mul_zero, add_zero]
  have hinner_int : IntegrableOn (fun q ↦ ⟪W q - gradReal g q, W q - gradReal h q⟫_ℝ)
      D.openSet volume := by
    have hc : ContinuousOn (fun q ↦ ⟪W q - gradReal g q, W q - gradReal h q⟫_ℝ)
        (closure D.openSet) :=
      (hW_cont.sub (contDiff_gradReal hg).continuous.continuousOn).inner (hW_cont.sub hgh_cont)
    exact (hc.integrableOn_compact D.isCompact_closure_openSet).mono_set subset_closure
  have hdiv_int : IntegrableOn (fderivDivergence F) D.openSet volume :=
    hinner_int.congr_fun (fun q hq ↦ (hF_div q hq).symm) D.isOpen_openSet.measurableSet
  have hgg := D.gaussGreen_of_contDiffOn hF_cd hF_cont hdiv_int
  have hsurf_zero : ∫ q, ⟪F q, D.outwardNormal q⟫_ℝ ∂D.surfaceMeasure = 0 := by
    rw [← D.setIntegral_frontier_eq_integral_surfaceMeasure]
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
    simp [F, heq_fr hq]
  have horth_int : ∫ q in D.openSet, ⟪W q - gradReal g q, W q - gradReal h q⟫_ℝ = 0 := by
    rw [← setIntegral_congr_fun D.isOpen_openSet.measurableSet hF_div, hgg, hsurf_zero]
  have hW_sq_int : IntegrableOn (fun q ↦ ‖W q - gradReal h q‖ ^ 2) D.openSet volume :=
    (((hW_cont.sub hgh_cont).norm.pow 2).integrableOn_compact D.isCompact_closure_openSet).mono_set
      subset_closure
  have hg_sq_int : IntegrableOn (fun q ↦ ‖gradReal g q - gradReal h q‖ ^ 2) D.openSet volume :=
    ((((contDiff_gradReal hg).continuous.continuousOn.sub hgh_cont).norm.pow 2
      ).integrableOn_compact D.isCompact_closure_openSet).mono_set subset_closure
  have hWg_sq_int : IntegrableOn (fun q ↦ ‖W q - gradReal g q‖ ^ 2) D.openSet volume :=
    (((hW_cont.sub (contDiff_gradReal hg).continuous.continuousOn).norm.pow 2
      ).integrableOn_compact D.isCompact_closure_openSet).mono_set subset_closure
  have hident : EqOn (fun q ↦ ‖gradReal g q - gradReal h q‖ ^ 2)
      (fun q ↦ ‖W q - gradReal h q‖ ^ 2 + ‖W q - gradReal g q‖ ^ 2 -
        2 * ⟪W q - gradReal g q, W q - gradReal h q⟫_ℝ) D.openSet := fun q _ ↦ by
    dsimp only
    have hsplit : gradReal g q - gradReal h q = (W q - gradReal h q) - (W q - gradReal g q) := by
      abel
    rw [hsplit, norm_sub_sq_real, real_inner_comm]
    ring
  have hsum_sq_int : IntegrableOn
      (fun q ↦ ‖W q - gradReal h q‖ ^ 2 + ‖W q - gradReal g q‖ ^ 2) D.openSet volume :=
    hW_sq_int.add hWg_sq_int
  have hEq : ∫ q in D.openSet, ‖gradReal g q - gradReal h q‖ ^ 2 =
      (∫ q in D.openSet, ‖W q - gradReal h q‖ ^ 2) +
      (∫ q in D.openSet, ‖W q - gradReal g q‖ ^ 2) := by
    rw [setIntegral_congr_fun D.isOpen_openSet.measurableSet hident,
      integral_sub hsum_sq_int (hinner_int.const_mul 2),
      integral_add hW_sq_int hWg_sq_int, integral_const_mul, horth_int, mul_zero, sub_zero]
  have hcongr : ∫ q in D.openSet, ‖gradReal w q - gradReal h q‖ ^ 2 =
      ∫ q in D.openSet, ‖W q - gradReal h q‖ ^ 2 :=
    setIntegral_congr_fun D.isOpen_openSet.measurableSet fun q hq ↦ by rw [hW_eq hq]
  rw [hcongr, hEq]
  linarith [integral_nonneg (μ := volume.restrict D.openSet)
    fun q ↦ sq_nonneg ‖W q - gradReal g q‖]


end MeasureTheory
