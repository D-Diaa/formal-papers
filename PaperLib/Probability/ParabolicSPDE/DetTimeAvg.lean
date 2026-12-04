module

public import PaperLib.Probability.ParabolicSPDE.StochCutEta
import PaperLib.Probability.ParabolicSPDE.DetTimeCancel
import PaperLib.Probability.ParabolicSPDE.DetTimeKernel
import PaperLib.Probability.ParabolicSPDE.BesselDuality
import PaperLib.Probability.ParabolicSPDE.BesselGradDuality

/-!
# Deterministic Time-Averaging Limits for Weak Parabolic SPDE Solutions

For a fixed realization `ω` satisfying polynomial temperedness of `v` and `L^p((0, t] × ℝ^d)`
integrability of the lifted Bessel potentials `J_{1+δ} κ` and `∇J_{1+δ} f`, this module passes
to the limit as `(r_k, M_k) → (∞, ∞)` in the deterministic terms of the piecewise-linear
time-averaged weak SPDE identity.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Finset Topology TauCeti
open scoped ENNReal NNReal Real Convolution InnerProductSpace Laplacian Gradient

section DetTimeAvgHelpers

variable {d : ℕ}

private lemma tendsto_bessel_conv_interp_of_memLp {T t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T)
    {p δ ε C_χ α_χ : ℝ} (hp : 2 ≤ p) (hδ0 : 0 < δ) (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    {r_seq M_seq : ℕ → ℕ} (hr_seq : Tendsto r_seq atTop atTop)
    (hM_seq : Tendsto M_seq atTop atTop)
    {F : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_am : AEStronglyMeasurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => F q.1 q.2)
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod volume))
    (hF_sec : ∀ r, AEStronglyMeasurable (F r) volume)
    (hF_fin : ∫⁻ r in Set.Ioc (0 : ℝ≥0) t,
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖F r y‖ₑ ^ p ∂volume ∂nnvolume < ⊤) :
    let η (k j : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
      let u := (t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε
      if δ < 1 then besselDualityKernel (1 + δ) ⋆ cutTwoSubLap (χ (r_seq k)) ψ u
      else fun y => cutPhi (χ (r_seq k)) ψ u y - Δ (cutPhi (χ (r_seq k)) ψ u) y
    let Ψ (u : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
      if δ < 1 then besselDualityKernel (1 + δ) ⋆ (heatKernel u ⋆ fun z => 2 * ψ z - Δ ψ z)
      else heatKernel u ⋆ fun z => ψ z - Δ ψ z
    (∀ k j, j ≤ M_seq k + 1 →
      IntegrableOn (fun r => ∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y)
        (Set.Ioc (0 : ℝ≥0) t) nnvolume) ∧
    IntegrableOn (fun r => ∫ y : EuclideanSpace ℝ (Fin d),
        F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) (Set.Ioc (0 : ℝ≥0) t) nnvolume ∧
    Tendsto (fun k =>
      let cM := ((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)
      ∑ j ∈ range (M_seq k + 1),
        ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
          ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
              (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y) +
            (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
              (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k (j + 1) y)) ∂nnvolume)
      atTop (𝓝 (∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∫ y : EuclideanSpace ℝ (Fin d), F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) ∂nnvolume)) := by
  intro η Ψ
  let μt : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht0
  have hp1 : 1 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    have hp_ne : p ≠ 0 := by linarith
    have hp1_ne : p - 1 ≠ 0 := by linarith
    dsimp only [q]; field_simp [hp_ne, hp1_ne]; ring
  have hq1 : 1 < q := hpq.symm.lt
  let N_F (r : ℝ≥0) : ℝ≥0∞ :=
    (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖F r y‖ₑ ^ p ∂volume) ^ (1 / p)
  have hNF_am : AEMeasurable N_F μt :=
    ((hF_am.eNorm.pow_const p).lintegral_prod_right').pow_const (1 / p)
  have hNF_int : ∫⁻ r, N_F r ∂μt < ⊤ := by
    have h1 : ∫⁻ r, N_F r ∂μt = ∫⁻ r, (1 : ℝ≥0∞) * N_F r ∂μt :=
      lintegral_congr fun _ => (one_mul _).symm
    rw [h1]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μt hpq.symm
      (f := fun _ : ℝ≥0 => (1 : ℝ≥0∞)) aemeasurable_const hNF_am
    have hpow : ∀ r, (N_F r) ^ p = ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖F r y‖ₑ ^ p ∂volume :=
      fun r => by
        dsimp only [N_F]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : p ≠ 0), ENNReal.rpow_one]
    simp_rw [hpow] at hhold
    have h1q : ∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ^ q ∂μt < ⊤ := by
      simp only [ENNReal.one_rpow, lintegral_const, one_mul, μt, Measure.restrict_apply_univ,
        TauCeti.nnvolume_Ioc]
      exact ENNReal.coe_lt_top
    exact hhold.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) h1q.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hF_fin.ne))
  have hNF_ae_fin : ∀ᵐ r ∂μt, ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖F r y‖ₑ ^ p ∂volume < ⊤ :=
    ae_lt_top' (hF_am.eNorm.pow_const p).lintegral_prod_right' hF_fin.ne
  let I_G : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-α_χ * ‖z‖ ^ 2)
  let C_R : ℝ := if δ < 1 then
    ∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel (1 + δ) z| else 1
  have hIG_nn : 0 ≤ I_G := integral_nonneg fun _ => (Real.exp_pos _).le
  have hCR_nn : 0 ≤ C_R := by
    by_cases hδlt : δ < 1
    · simp only [C_R, ite_eq_left hδlt]; exact integral_nonneg fun _ => abs_nonneg _
    · simp only [C_R, ite_eq_right hδlt]; exact zero_le_one
  have hC2_nn : 0 ≤ 3 * C_χ * C_R := mul_nonneg (by linarith [hχ.1]) hCR_nn
  have hC1_nn : 0 ≤ 3 * C_χ * C_R * I_G := mul_nonneg hC2_nn hIG_nn
  have hmem_u (k j : ℕ) (hj : j ≤ M_seq k + 1) :
      (t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
    ⟨by linarith [NNReal.coe_le_coe.mpr (weakTimeGrid_le t (M_seq k) hj),
        NNReal.coe_le_coe.mpr htT],
      by linarith [NNReal.coe_nonneg (weakTimeGrid t (M_seq k) j), NNReal.coe_le_coe.mpr htT]⟩
  have hΨ_p := detTargetKernel_props htT hδ0 hε hψ hcψ hχ
  have hη_intOn (k j : ℕ) (hj : j ≤ M_seq k + 1) :
      IntegrableOn (fun r => ∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y)
        (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
    have hbd := detCutKernel_diff_bounds hδ0 hε hψ hcψ hχ (r_seq k) (hmem_u k j hj)
      (hmem_u k j hj) (du := 0) (by simp)
    have ham : AEStronglyMeasurable
        (fun r => ∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y) μt :=
      (hF_am.mul (hbd.1.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable
        ).integral_prod_right'
    refine ⟨ham, ?_⟩
    rw [HasFiniteIntegral]
    set C_q : ℝ≥0∞ := (ENNReal.ofReal (3 * C_χ * C_R) ^ (q - 1) *
      ENNReal.ofReal (3 * C_χ * C_R * I_G)) ^ (1 / q)
    have hCq_lt : C_q < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_lt_top).ne
    calc ∫⁻ r, ‖∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y‖ₑ ∂μt
        ≤ ∫⁻ r, N_F r * C_q ∂μt := lintegral_mono fun r =>
          (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_enorm_mul_le_of_l1_linf hp hC1_nn hC2_nn
              (hF_sec r) hbd.1.aestronglyMeasurable hbd.2.1 hbd.2.2.1)
      _ = (∫⁻ r, N_F r ∂μt) * C_q := lintegral_mul_const' _ _ hCq_lt.ne
      _ < ⊤ := ENNReal.mul_lt_top hNF_int hCq_lt
  have hΨ_intOn : IntegrableOn (fun r => ∫ y : EuclideanSpace ℝ (Fin d),
      F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
    have hcongr : (fun r => ∫ y : EuclideanSpace ℝ (Fin d), F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y)
        =ᵐ[μt] fun r => ∫ y : EuclideanSpace ℝ (Fin d),
          F r y * Ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2))]
    have ham_c : AEStronglyMeasurable (fun r => ∫ y : EuclideanSpace ℝ (Fin d),
        F r y * Ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y) μt :=
      (hF_am.mul hΨ_p.1.aestronglyMeasurable).integral_prod_right'
    refine ⟨ham_c.congr hcongr.symm, ?_⟩
    rw [HasFiniteIntegral]
    set C_q : ℝ≥0∞ := (ENNReal.ofReal (3 * C_χ * C_R) ^ (q - 1) *
      ENNReal.ofReal (3 * C_χ * C_R * I_G)) ^ (1 / q)
    have hCq_lt : C_q < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_lt_top).ne
    calc ∫⁻ r, ‖∫ y : EuclideanSpace ℝ (Fin d), F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y‖ₑ ∂μt
        ≤ ∫⁻ r, N_F r * C_q ∂μt := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hur : (t : ℝ) - (r : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
            ⟨by linarith [NNReal.coe_le_coe.mpr hr.2],
              by linarith [NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr htT]⟩
          have hu := hΨ_p.2 _ hur
          exact (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_enorm_mul_le_of_l1_linf hp hC1_nn hC2_nn
              (hF_sec r) hu.1.aestronglyMeasurable hu.2.1 hu.2.2)
      _ = (∫⁻ r, N_F r ∂μt) * C_q := lintegral_mul_const' _ _ hCq_lt.ne
      _ < ⊤ := ENNReal.mul_lt_top hNF_int hCq_lt
  refine ⟨hη_intOn, hΨ_intOn, ?_⟩
  let I_tail (n : ℕ) : ℝ := ∫ z : EuclideanSpace ℝ (Fin d),
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1))ᶜ.indicator
      (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z
  let C_err (k : ℕ) : ℝ≥0∞ :=
    (ENNReal.ofReal (6 * C_χ * C_R) ^ (q - 1) *
      ENNReal.ofReal (3 * C_χ * C_R *
        (((t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ)) * I_G + I_tail (r_seq k)))) ^ (1 / q)
  have hCerr_tend : Tendsto (fun k => ((∫⁻ r, N_F r ∂μt) * C_err k).toReal) atTop (𝓝 0) := by
    have hΔ_tend : Tendsto (fun k => (t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).comp hM_seq)
    have htail_tend : Tendsto (fun k => I_tail (r_seq k)) atTop (𝓝 0) :=
      (tendsto_integral_gaussian_tail (d := d) hχ.2.1).comp hr_seq
    have hK1_tend : Tendsto (fun k => ENNReal.ofReal (3 * C_χ * C_R *
        (((t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ)) * I_G + I_tail (r_seq k)))) atTop (𝓝 0) := by
      have hr0 : Tendsto (fun k => 3 * C_χ * C_R *
          (((t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ)) * I_G + I_tail (r_seq k))) atTop (𝓝 0) := by
        simpa [zero_mul, add_zero, mul_zero] using
          tendsto_const_nhds.mul ((hΔ_tend.mul_const I_G).add htail_tend)
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr0
    have hCq_tend : Tendsto C_err atTop (𝓝 0) := by
      have hfin : ENNReal.ofReal (6 * C_χ * C_R) ^ (q - 1) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
      have h1 := ENNReal.Tendsto.const_mul hK1_tend (Or.inr hfin)
      rw [mul_zero] at h1
      have h2 := (ENNReal.continuous_rpow_const (y := 1 / q)).continuousAt.tendsto.comp h1
      rwa [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / q)] at h2
    have hprod_tend : Tendsto (fun k => (∫⁻ r, N_F r ∂μt) * C_err k) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul hCq_tend (Or.inr hNF_int.ne)
      rw [mul_zero] at h1; exact h1
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hprod_tend
  rw [Metric.tendsto_nhds]
  intro γ hγ
  filter_upwards [hCerr_tend.eventually (Iio_mem_nhds hγ)] with k hk
  rw [Real.dist_eq]
  let cM : ℝ := ((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)
  let Δ_M : ℝ := (t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ)
  have hcM_nn : 0 ≤ cM := by positivity
  have hM_ne : (((M_seq k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hcM_Δ : cM * Δ_M = 1 := by dsimp only [cM, Δ_M]; field_simp [ht_pos.ne', hM_ne]
  have hsplit := setIntegral_Ioc_eq_sum_weakTimeGrid (M_seq k) hΨ_intOn
  have hCerr_lt : C_err k < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_lt_top).ne
  have hprod_lt : (∫⁻ r, N_F r ∂μt) * C_err k < ⊤ := ENNReal.mul_lt_top hNF_int hCerr_lt
  have hsub_le : ‖(∑ j ∈ range (M_seq k + 1),
        ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
          ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
              (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y) +
            (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
              (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k (j + 1) y)) ∂nnvolume) -
      (∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∫ y : EuclideanSpace ℝ (Fin d), F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) ∂nnvolume)‖ₑ ≤
      (∫⁻ r, N_F r ∂μt) * C_err k := by
    rw [hsplit, ← Finset.sum_sub_distrib]
    have hstep_le (j : ℕ) (hj : j ∈ range (M_seq k + 1)) :
        ‖(∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
                (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
                (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k (j + 1) y)) ∂nnvolume) -
          (∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            (∫ y : EuclideanSpace ℝ (Fin d), F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) ∂nnvolume)‖ₑ ≤
          ∫⁻ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            N_F r * C_err k ∂nnvolume := by
      have hj1 : j + 1 ≤ M_seq k + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
      have hj0 : j ≤ M_seq k + 1 := (Nat.le_succ j).trans hj1
      have hsubI : Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)) ⊆
          Set.Ioc (0 : ℝ≥0) t :=
        Set.Ioc_subset_Ioc zero_le (weakTimeGrid_le t (M_seq k) hj1)
      have hstep : (weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) =
          Δ_M := weakTimeGrid_succ_sub_coe t (M_seq k) j
      have hw_bdd (r : ℝ≥0) (hr : r ∈ Set.Ioc (weakTimeGrid t (M_seq k) j)
          (weakTimeGrid t (M_seq k) (j + 1))) :
          0 ≤ ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM ∧
          0 ≤ ((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM ∧
          ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM +
            ((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM = 1 := by
        refine ⟨mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2)) hcM_nn,
          mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1.le)) hcM_nn, ?_⟩
        rw [← add_mul]
        have hs : ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) +
            ((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) = Δ_M := by linarith [hstep]
        rw [hs, mul_comm, hcM_Δ]
      have hI_int0 : IntegrableOn (fun r : ℝ≥0 =>
          (((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
            (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y))
          (Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) nnvolume := by
        refine ((hη_intOn k j hj0).mono_set hsubI).norm.mono'
          (((continuous_const.sub NNReal.continuous_coe).mul continuous_const
            ).stronglyMeasurable.aestronglyMeasurable.mul
            ((hη_intOn k j hj0).mono_set hsubI).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hw := hw_bdd r hr
        rw [norm_mul, Real.norm_of_nonneg hw.1]
        exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_eq (one_mul _)
      have hI_int1 : IntegrableOn (fun r : ℝ≥0 =>
          (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
            (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k (j + 1) y))
          (Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) nnvolume := by
        refine ((hη_intOn k (j + 1) hj1).mono_set hsubI).norm.mono'
          (((NNReal.continuous_coe.sub continuous_const).mul continuous_const
            ).stronglyMeasurable.aestronglyMeasurable.mul
            ((hη_intOn k (j + 1) hj1).mono_set hsubI).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hw := hw_bdd r hr
        rw [norm_mul, Real.norm_of_nonneg hw.2.1]
        exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_eq (one_mul _)
      have hI_int : IntegrableOn (fun r : ℝ≥0 =>
          (((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
            (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y) +
          (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
            (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k (j + 1) y))
          (Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) nnvolume :=
        hI_int0.add hI_int1
      rw [← integral_sub hI_int (hΨ_intOn.mono_set hsubI)]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
      have hNF_ae_I : ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (weakTimeGrid t (M_seq k) j)
          (weakTimeGrid t (M_seq k) (j + 1)))),
          ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖F r y‖ₑ ^ p ∂volume < ⊤ :=
        ae_mono (Measure.restrict_mono hsubI le_rfl) hNF_ae_fin
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hNF_ae_I] with r hr hFr_fin
      have hw := hw_bdd r hr
      set w0 : ℝ := ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM
      set w1 : ℝ := ((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM
      have hur : (t : ℝ) - (r : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
        ⟨by linarith [NNReal.coe_le_coe.mpr (hr.2.trans (weakTimeGrid_le t (M_seq k) hj1))],
          by linarith [NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr htT]⟩
      have hd0 : |((t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε) -
          ((t : ℝ) - (r : ℝ) + ε)| ≤ Δ_M := by
        have hle : (weakTimeGrid t (M_seq k) j : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.mpr hr.1.le
        have hle2 : (r : ℝ) ≤ (weakTimeGrid t (M_seq k) (j + 1) : ℝ) := NNReal.coe_le_coe.mpr hr.2
        rw [show ((t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε) - ((t : ℝ) - (r : ℝ) + ε) =
          (r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) by ring, abs_of_nonneg (by linarith)]
        linarith
      have hd1 : |((t : ℝ) - (weakTimeGrid t (M_seq k) (j + 1) : ℝ) + ε) -
          ((t : ℝ) - (r : ℝ) + ε)| ≤ Δ_M := by
        have hle : (weakTimeGrid t (M_seq k) j : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.mpr hr.1.le
        have hle2 : (r : ℝ) ≤ (weakTimeGrid t (M_seq k) (j + 1) : ℝ) := NNReal.coe_le_coe.mpr hr.2
        rw [show ((t : ℝ) - (weakTimeGrid t (M_seq k) (j + 1) : ℝ) + ε) -
          ((t : ℝ) - (r : ℝ) + ε) =
          -((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) by ring, abs_neg,
          abs_of_nonneg (by linarith)]
        linarith
      have hpair_diff (l : ℕ) (hl : l ≤ M_seq k + 1)
          (hd : |((t : ℝ) - (weakTimeGrid t (M_seq k) l : ℝ) + ε) -
            ((t : ℝ) - (r : ℝ) + ε)| ≤ Δ_M) :
          ‖(∫ y : EuclideanSpace ℝ (Fin d), F r y * η k l y) -
            (∫ y : EuclideanSpace ℝ (Fin d), F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y)‖ₑ ≤
            N_F r * C_err k := by
        have hdb := detCutKernel_diff_bounds hδ0 hε hψ hcψ hχ (r_seq k) (hmem_u k l hl) hur hd
        have hu := hΨ_p.2 _ hur
        have hi_η : Integrable (fun y : EuclideanSpace ℝ (Fin d) => F r y * η k l y) volume := by
          refine ⟨(hF_sec r).mul hdb.1.aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          refine (lintegral_enorm_mul_le_of_l1_linf hp hC1_nn hC2_nn (hF_sec r)
            hdb.1.aestronglyMeasurable hdb.2.1 hdb.2.2.1).trans_lt ?_
          exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hFr_fin.ne)
            (ENNReal.rpow_lt_top_of_nonneg (by positivity)
              (ENNReal.mul_lt_top
                (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
                ENNReal.ofReal_lt_top).ne)
        have hi_Ψ : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
            F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) volume := by
          refine ⟨(hF_sec r).mul hu.1.aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          refine (lintegral_enorm_mul_le_of_l1_linf hp hC1_nn hC2_nn (hF_sec r)
            hu.1.aestronglyMeasurable hu.2.1 hu.2.2).trans_lt ?_
          exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hFr_fin.ne)
            (ENNReal.rpow_lt_top_of_nonneg (by positivity)
              (ENNReal.mul_lt_top
                (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
                ENNReal.ofReal_lt_top).ne)
        rw [← integral_sub hi_η hi_Ψ]
        have hrew : (fun y : EuclideanSpace ℝ (Fin d) =>
            F r y * η k l y - F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) =
            fun y => F r y * (η k l y - Ψ ((t : ℝ) - (r : ℝ) + ε) y) :=
          funext fun y => (mul_sub _ _ _).symm
        rw [hrew]
        exact (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_enorm_mul_le_of_l1_linf hp
            (mul_nonneg hC2_nn
              (add_nonneg (mul_nonneg (by positivity) hIG_nn)
                (integral_nonneg fun z => by
                  by_cases hz : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
                      ((r_seq k : ℝ) + 1))ᶜ <;> simp [hz, (Real.exp_pos _).le])))
            (mul_nonneg (by linarith [hχ.1]) hCR_nn) (hF_sec r)
            (hdb.1.sub hu.1).aestronglyMeasurable hdb.2.2.2.1 hdb.2.2.2.2)
      have hrew_r : w0 * (∫ y, F r y * η k j y) + w1 * (∫ y, F r y * η k (j + 1) y) -
            (∫ y, F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) =
          w0 * ((∫ y, F r y * η k j y) - (∫ y, F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y)) +
          w1 * ((∫ y, F r y * η k (j + 1) y) -
            (∫ y, F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y)) := by
        linear_combination (∫ y, F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) * hw.2.2
      rw [hrew_r]
      calc ‖w0 * ((∫ y, F r y * η k j y) - (∫ y, F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y)) +
              w1 * ((∫ y, F r y * η k (j + 1) y) -
                (∫ y, F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y))‖ₑ
          ≤ ‖w0‖ₑ * ‖(∫ y, F r y * η k j y) - (∫ y, F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y)‖ₑ +
              ‖w1‖ₑ * ‖(∫ y, F r y * η k (j + 1) y) -
                (∫ y, F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y)‖ₑ :=
            (eNorm_add_le _ _).trans (add_le_add (eNorm_mul _ _).le (eNorm_mul _ _).le)
        _ ≤ ‖w0‖ₑ * (N_F r * C_err k) + ‖w1‖ₑ * (N_F r * C_err k) :=
            add_le_add (mul_le_mul_right (hpair_diff j hj0 hd0) _)
              (mul_le_mul_right (hpair_diff (j + 1) hj1 hd1) _)
        _ = (‖w0‖ₑ + ‖w1‖ₑ) * (N_F r * C_err k) := (add_mul _ _ _).symm
        _ = N_F r * C_err k := by
            rw [Real.eNorm_eq_ofReal hw.1, Real.eNorm_eq_ofReal hw.2.1,
              ← ENNReal.ofReal_add hw.1 hw.2.1, hw.2.2, ENNReal.ofReal_one, one_mul]
    have hsum_lint : (∑ j ∈ range (M_seq k + 1),
        ∫⁻ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
          N_F r * C_err k ∂nnvolume) = ∫⁻ r, N_F r * C_err k ∂μt := by
      have hind (m : ℕ) (hm : m ≤ M_seq k + 1) :
          (∑ j ∈ range m, ∫⁻ r in Set.Ioc (weakTimeGrid t (M_seq k) j)
            (weakTimeGrid t (M_seq k) (j + 1)), N_F r * C_err k ∂nnvolume) =
          ∫⁻ r in Set.Ioc (0 : ℝ≥0) (weakTimeGrid t (M_seq k) m), N_F r * C_err k ∂nnvolume := by
        induction m with
        | zero => simp [weakTimeGrid_zero]
        | succ m ih =>
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm),
            ← lintegral_union measurableSet_Ioc
              (Set.Ioc_disjoint_Ioc_of_le (le_refl (weakTimeGrid t (M_seq k) m))),
            Set.Ioc_union_Ioc_eq_Ioc zero_le
              (weakTimeGrid_mono t (M_seq k) (Nat.le_succ m))]
      simpa only [weakTimeGrid_last, μt] using hind (M_seq k + 1) le_rfl
    calc ‖∑ j ∈ range (M_seq k + 1),
            ((∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
                ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
                    (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y) +
                  (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
                    (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k (j + 1) y)) ∂nnvolume) -
              (∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
                (∫ y : EuclideanSpace ℝ (Fin d),
                  F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) ∂nnvolume))‖ₑ
        ≤ ∑ j ∈ range (M_seq k + 1),
            ‖(∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
                ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
                    (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y) +
                  (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
                    (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k (j + 1) y)) ∂nnvolume) -
              (∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
                (∫ y : EuclideanSpace ℝ (Fin d),
                  F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) ∂nnvolume)‖ₑ :=
          eNorm_sum_le _ _
      _ ≤ ∑ j ∈ range (M_seq k + 1),
            ∫⁻ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
              N_F r * C_err k ∂nnvolume := Finset.sum_le_sum hstep_le
      _ = ∫⁻ r, N_F r * C_err k ∂μt := hsum_lint
      _ = (∫⁻ r, N_F r ∂μt) * C_err k := lintegral_mul_const' _ _ hCerr_lt.ne
  have hreal_le : |(∑ j ∈ range (M_seq k + 1),
        ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
          ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM) *
              (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k j y) +
            (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM) *
              (∫ y : EuclideanSpace ℝ (Fin d), F r y * η k (j + 1) y)) ∂nnvolume) -
      (∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∫ y : EuclideanSpace ℝ (Fin d), F r y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) ∂nnvolume)| ≤
      ((∫⁻ r, N_F r ∂μt) * C_err k).toReal := by
    rw [← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    exact ENNReal.toReal_mono hprod_lt.ne hsub_le
  exact hreal_le.trans_lt hk

end DetTimeAvgHelpers

section DetTimeAvgMain

variable {d : ℕ}

/-- **Deterministic time-averaging limits** for a fixed realization `(v, κ, f)`: along any
sequences `r_seq, M_seq → ∞`, the terminal pairing `∫ v_t · φ_{k, M_k+1}` converges to
`∫ v_t · (K_ε ⋆ ψ)` and the sum of the discrete time-derivative term and the drift/Laplacian
interpolation term converges to the sum of the exact deterministic mild pairings of
`J_{1+δ} κ` and `∇J_{1+δ} f`. -/
theorem tendsto_detTimeAvg_limits {T t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T)
    {p δ ε C_χ α_χ : ℝ} (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    {r_seq M_seq : ℕ → ℕ} (hr_seq : Tendsto r_seq atTop atTop)
    (hM_seq : Tendsto M_seq atTop atTop)
    {v κ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv_sm : StronglyMeasurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => v q.1 q.2))
    (hv_temp : ∃ N_v : ℕ, ∃ C_v : ℝ, ∀ r ≤ t, ∀ x : EuclideanSpace ℝ (Fin d),
      |v r x| ≤ C_v * (1 + ‖x‖ ^ 2) ^ N_v)
    (hκ_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ r ≤ t, Integrable (fun x => κ r x * φ x) volume)
    (hf_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ r ≤ t, Integrable (fun x => fderiv ℝ φ x (f r x)) volume)
    (hκ_ae : ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y => besselKernel (1 + δ) (x - y) * κ r y) volume)
    (hf_ae : ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y => fderiv ℝ (besselKernel (1 + δ)) (x - y) (f r y)) volume)
    (hFκ_am : AEStronglyMeasurable
      (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => besselPotentialOp (1 + δ) (κ q.1) q.2)
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod volume))
    (hFκ_sec : ∀ r, AEStronglyMeasurable (besselPotentialOp (1 + δ) (κ r)) volume)
    (hFκ_fin : ∫⁻ r in Set.Ioc (0 : ℝ≥0) t,
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖besselPotentialOp (1 + δ) (κ r) y‖ₑ ^ p
        ∂volume ∂nnvolume < ⊤)
    (hFf_am : AEStronglyMeasurable
      (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => besselGradPotentialOp (1 + δ) (f q.1) q.2)
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).prod volume))
    (hFf_sec : ∀ r, AEStronglyMeasurable (besselGradPotentialOp (1 + δ) (f r)) volume)
    (hFf_fin : ∫⁻ r in Set.Ioc (0 : ℝ≥0) t,
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖besselGradPotentialOp (1 + δ) (f r) y‖ₑ ^ p
        ∂volume ∂nnvolume < ⊤) :
    let φ (k j : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
      cutPhi (χ (r_seq k)) ψ ((t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε) x
    let cM (k : ℕ) : ℝ := ((M_seq k + 1 : ℕ) : ℝ) / (t : ℝ)
    let Ψ (u : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
      if δ < 1 then besselDualityKernel (1 + δ) ⋆ (heatKernel u ⋆ fun z => 2 * ψ z - Δ ψ z)
      else heatKernel u ⋆ fun z => ψ z - Δ ψ z
    Tendsto (fun k => ∫ x : EuclideanSpace ℝ (Fin d), v t x * φ k (M_seq k + 1) x)
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), v t x * (heatKernel ε ⋆ ψ) x)) ∧
    Tendsto (fun k =>
      (∑ j ∈ range (M_seq k + 1), cM k *
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((∫ x, v r x * φ k (j + 1) x) - (∫ x, v r x * φ k j x)) ∂nnvolume) +
      (∑ j ∈ range (M_seq k + 1),
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                ((∫ x, v r x * Δ (φ k j) x) + (∫ x, κ r x * φ k j x) -
                  (∫ x, fderiv ℝ (φ k j) x (f r x))) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                ((∫ x, v r x * Δ (φ k (j + 1)) x) + (∫ x, κ r x * φ k (j + 1) x) -
                  (∫ x, fderiv ℝ (φ k (j + 1)) x (f r x)))) ∂nnvolume))
      atTop (𝓝 ((∫ r in Set.Ioc (0 : ℝ≥0) t, (∫ y : EuclideanSpace ℝ (Fin d),
          besselPotentialOp (1 + δ) (κ r) y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) ∂nnvolume) +
        (∫ r in Set.Ioc (0 : ℝ≥0) t, (∫ y : EuclideanSpace ℝ (Fin d),
          besselGradPotentialOp (1 + δ) (f r) y * Ψ ((t : ℝ) - (r : ℝ) + ε) y) ∂nnvolume))) := by
  intro φ cM Ψ
  obtain ⟨N_v, C_v, hv_t⟩ := hv_temp
  refine ⟨tendsto_endpoint_pairing htT hε hχ hr_seq hv_sm hv_t, ?_⟩
  have hv_canc := tendsto_v_cancellation ht0 htT hε hχ hr_seq hM_seq hv_sm hv_t
  have hκ_lim := tendsto_bessel_conv_interp_of_memLp ht0 htT hp hδ0 hε hψ hcψ hχ hr_seq hM_seq
    hFκ_am hFκ_sec hFκ_fin
  have hf_lim := tendsto_bessel_conv_interp_of_memLp ht0 htT hp hδ0 hε hψ hcψ hχ hr_seq hM_seq
    hFf_am hFf_sec hFf_fin
  let η (k j : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
    let u := (t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε
    if δ < 1 then besselDualityKernel (1 + δ) ⋆ cutTwoSubLap (χ (r_seq k)) ψ u
    else fun y => cutPhi (χ (r_seq k)) ψ u y - Δ (cutPhi (χ (r_seq k)) ψ u) y
  have hmem_u (k j : ℕ) (hj : j ≤ M_seq k + 1) :
      (t : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
    ⟨by linarith [NNReal.coe_le_coe.mpr (weakTimeGrid_le t (M_seq k) hj),
        NNReal.coe_le_coe.mpr htT],
      by linarith [NNReal.coe_nonneg (weakTimeGrid t (M_seq k) j), NNReal.coe_le_coe.mpr htT]⟩
  have hdual_ae (k j : ℕ) (hj : j ≤ M_seq k + 1) :
      ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)),
        (∫ x, κ r x * φ k j x) =
          ∫ y : EuclideanSpace ℝ (Fin d), besselPotentialOp (1 + δ) (κ r) y * η k j y ∧
        -(∫ x, fderiv ℝ (φ k j) x (f r x)) =
          ∫ y : EuclideanSpace ℝ (Fin d), besselGradPotentialOp (1 + δ) (f r) y * η k j y := by
    have hu := hmem_u k j hj
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ k j) := (hχ.2.2.2 (r_seq k) _ hu).1
    have hφ_cs : HasCompactSupport (φ k j) := (hχ.2.2.2 (r_seq k) _ hu).2.1
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hκ_ae, hf_ae] with r hr hκr hfr
    have hκr_loc : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → Integrable (fun x => κ r x * g x) volume :=
      fun g hg hcg => hκ_loc g hg hcg r hr.2
    have hfr_loc : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
          Integrable (fun x => fderiv ℝ g x (f r x)) volume :=
      fun g hg hcg => hf_loc g hg hcg r hr.2
    by_cases hδlt : δ < 1
    · have h1 := (integral_besselPotentialOp_mul_besselDualityKernel_conv
        (by linarith : 0 < 1 + δ) (by linarith : 1 + δ < 2) hκr_loc hκr hφ_cd hφ_cs).2
      have h2 := (integral_besselGradPotentialOp_mul_besselDualityKernel_conv
        (by linarith : 1 < 1 + δ) (by linarith : 1 + δ < 2) hfr_loc hfr hφ_cd hφ_cs).2
      have hη_eq : η k j = besselDualityKernel (1 + δ) ⋆ fun y => 2 * φ k j y - Δ (φ k j) y := by
        dsimp only [η]; rw [ite_eq_left hδlt]; rfl
      rw [hη_eq]; exact ⟨h1.symm, h2.symm⟩
    · have hδeq : 1 + δ = 2 := by linarith
      rw [hδeq] at hκr hfr ⊢
      have h1 := (integral_besselPotentialOp_two_mul_sub_laplacian hκr_loc hκr hφ_cd hφ_cs).2
      have h2 := (integral_besselGradPotentialOp_two_mul_sub_laplacian hfr_loc hfr hφ_cd hφ_cs).2
      have hη_eq : η k j = fun y => φ k j y - Δ (φ k j) y := by
        dsimp only [η]; rw [ite_eq_right hδlt]
      rw [hη_eq]; exact ⟨h1.symm, h2.symm⟩
  have hsum_eq (k : ℕ) :
      (∑ j ∈ range (M_seq k + 1), cM k *
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((∫ x, v r x * φ k (j + 1) x) - (∫ x, v r x * φ k j x)) ∂nnvolume) +
      (∑ j ∈ range (M_seq k + 1),
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                ((∫ x, v r x * Δ (φ k j) x) + (∫ x, κ r x * φ k j x) -
                  (∫ x, fderiv ℝ (φ k j) x (f r x))) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                ((∫ x, v r x * Δ (φ k (j + 1)) x) + (∫ x, κ r x * φ k (j + 1) x) -
                  (∫ x, fderiv ℝ (φ k (j + 1)) x (f r x)))) ∂nnvolume) =
      ((∑ j ∈ range (M_seq k + 1), cM k *
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((∫ x, v r x * φ k (j + 1) x) - (∫ x, v r x * φ k j x)) ∂nnvolume) +
      (∑ j ∈ range (M_seq k + 1),
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ x, v r x * Δ (φ k j) x) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ x, v r x * Δ (φ k (j + 1)) x)) ∂nnvolume)) +
      ((∑ j ∈ range (M_seq k + 1),
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d), besselPotentialOp (1 + δ) (κ r) y * η k j y) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d),
                  besselPotentialOp (1 + δ) (κ r) y * η k (j + 1) y)) ∂nnvolume) +
      (∑ j ∈ range (M_seq k + 1),
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d), besselGradPotentialOp (1 + δ) (f r) y * η k j y) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d),
                  besselGradPotentialOp (1 + δ) (f r) y * η k (j + 1) y)) ∂nnvolume)) := by
    have hB_split : (∑ j ∈ range (M_seq k + 1),
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                ((∫ x, v r x * Δ (φ k j) x) + (∫ x, κ r x * φ k j x) -
                  (∫ x, fderiv ℝ (φ k j) x (f r x))) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                ((∫ x, v r x * Δ (φ k (j + 1)) x) + (∫ x, κ r x * φ k (j + 1) x) -
                  (∫ x, fderiv ℝ (φ k (j + 1)) x (f r x)))) ∂nnvolume) =
        (∑ j ∈ range (M_seq k + 1),
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ x, v r x * Δ (φ k j) x) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ x, v r x * Δ (φ k (j + 1)) x)) ∂nnvolume) +
        ((∑ j ∈ range (M_seq k + 1),
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d), besselPotentialOp (1 + δ) (κ r) y * η k j y) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d),
                  besselPotentialOp (1 + δ) (κ r) y * η k (j + 1) y)) ∂nnvolume) +
        (∑ j ∈ range (M_seq k + 1),
          ∫ r in Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)),
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d), besselGradPotentialOp (1 + δ) (f r) y * η k j y) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d),
                  besselGradPotentialOp (1 + δ) (f r) y * η k (j + 1) y)) ∂nnvolume)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : j + 1 ≤ M_seq k + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
      have hj0 : j ≤ M_seq k + 1 := (Nat.le_succ j).trans hj1
      have hsubI : Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1)) ⊆
          Set.Ioc (0 : ℝ≥0) t :=
        Set.Ioc_subset_Ioc zero_le (weakTimeGrid_le t (M_seq k) hj1)
      have hstep : (weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ) =
          (t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ) := weakTimeGrid_succ_sub_coe t (M_seq k) j
      have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht0
      have hcM_nn : 0 ≤ cM k := by positivity
      have hM_ne : (((M_seq k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hw_bdd (r : ℝ≥0) (hr : r ∈ Set.Ioc (weakTimeGrid t (M_seq k) j)
          (weakTimeGrid t (M_seq k) (j + 1))) :
          |((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k| ≤ 1 ∧
          |((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k| ≤ 1 := by
        have h1 := mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2)) hcM_nn
        have h2 := mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1.le)) hcM_nn
        have hsum : ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k +
            ((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k = 1 := by
          rw [← add_mul]; dsimp only [cM]
          have hs : ((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) +
              ((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) =
              (t : ℝ) / ((M_seq k + 1 : ℕ) : ℝ) := by linarith [hstep]
          rw [hs]; field_simp [ht_pos.ne', hM_ne]
        rw [abs_of_nonneg h1, abs_of_nonneg h2]; exact ⟨by linarith, by linarith⟩
      have hw_int {g₀ g₁ : ℝ≥0 → ℝ}
          (hg₀ : IntegrableOn g₀ (Set.Ioc (0 : ℝ≥0) t) nnvolume)
          (hg₁ : IntegrableOn g₁ (Set.Ioc (0 : ℝ≥0) t) nnvolume) :
          IntegrableOn (fun r : ℝ≥0 =>
              (((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) * g₀ r +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) * g₁ r)
            (Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) nnvolume := by
        refine Integrable.add ?_ ?_
        · refine (hg₀.mono_set hsubI).norm.mono'
            (((continuous_const.sub NNReal.continuous_coe).mul continuous_const
              ).stronglyMeasurable.aestronglyMeasurable.mul
              (hg₀.mono_set hsubI).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [norm_mul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (hw_bdd r hr).1 (norm_nonneg _)).trans_eq (one_mul _)
        · refine (hg₁.mono_set hsubI).norm.mono'
            (((NNReal.continuous_coe.sub continuous_const).mul continuous_const
              ).stronglyMeasurable.aestronglyMeasurable.mul
              (hg₁.mono_set hsubI).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [norm_mul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (hw_bdd r hr).2 (norm_nonneg _)).trans_eq (one_mul _)
      have hiV : IntegrableOn (fun r : ℝ≥0 =>
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ x, v r x * Δ (φ k j) x) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ x, v r x * Δ (φ k (j + 1)) x)))
          (Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) nnvolume :=
        (hv_canc.1 k j hj).2
      have hiK : IntegrableOn (fun r : ℝ≥0 =>
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d), besselPotentialOp (1 + δ) (κ r) y * η k j y) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d),
                  besselPotentialOp (1 + δ) (κ r) y * η k (j + 1) y)))
          (Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) nnvolume :=
        hw_int (hκ_lim.1 k j hj0) (hκ_lim.1 k (j + 1) hj1)
      have hiF : IntegrableOn (fun r : ℝ≥0 =>
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d), besselGradPotentialOp (1 + δ) (f r) y * η k j y) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d),
                  besselGradPotentialOp (1 + δ) (f r) y * η k (j + 1) y)))
          (Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) nnvolume :=
        hw_int (hf_lim.1 k j hj0) (hf_lim.1 k (j + 1) hj1)
      have hiKF : IntegrableOn (fun r : ℝ≥0 =>
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d), besselPotentialOp (1 + δ) (κ r) y * η k j y) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d),
                  besselPotentialOp (1 + δ) (κ r) y * η k (j + 1) y)) +
            ((((weakTimeGrid t (M_seq k) (j + 1) : ℝ) - (r : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d), besselGradPotentialOp (1 + δ) (f r) y * η k j y) +
              (((r : ℝ) - (weakTimeGrid t (M_seq k) j : ℝ)) * cM k) *
                (∫ y : EuclideanSpace ℝ (Fin d),
                  besselGradPotentialOp (1 + δ) (f r) y * η k (j + 1) y)))
          (Set.Ioc (weakTimeGrid t (M_seq k) j) (weakTimeGrid t (M_seq k) (j + 1))) nnvolume :=
        hiK.add hiF
      rw [← integral_add hiK hiF, ← integral_add hiV hiKF]
      refine integral_congr_ae ?_
      have hd0_I := ae_mono (Measure.restrict_mono hsubI le_rfl) (hdual_ae k j hj0)
      have hd1_I := ae_mono (Measure.restrict_mono hsubI le_rfl) (hdual_ae k (j + 1) hj1)
      filter_upwards [hd0_I, hd1_I] with r ⟨hk0, hf0⟩ ⟨hk1, hf1⟩
      have hf0' : ∫ x, fderiv ℝ (φ k j) x (f r x) =
          -(∫ y : EuclideanSpace ℝ (Fin d), besselGradPotentialOp (1 + δ) (f r) y * η k j y) := by
        linarith
      have hf1' : ∫ x, fderiv ℝ (φ k (j + 1)) x (f r x) =
          -(∫ y : EuclideanSpace ℝ (Fin d),
            besselGradPotentialOp (1 + δ) (f r) y * η k (j + 1) y) := by linarith
      rw [hk0, hk1, hf0', hf1']; ring
    rw [hB_split]; ring
  simp_rw [hsum_eq]
  simpa only [zero_add] using hv_canc.2.add (hκ_lim.2.2.add hf_lim.2.2)

end DetTimeAvgMain

end ProbabilityTheory
