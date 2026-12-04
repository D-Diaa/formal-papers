module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution

import PaperLib.Probability.SPDE.MildMomentGronwall
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildConvolutionFactorization
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.StochasticFactorization
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import TauCeti.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Da Prato–Zabczyk Uniform $L^p$ Mild Moment and Factorization Theorem

Proves the uniform $L^p$ supremum-moment bound and stochastic factorization representation
(Da Prato & Zabczyk, 2014, Theorem 7.5; Da Prato, Kwapień & Zabczyk, 1987) for Burgers-type
spectral mild solutions under linear-growth coefficients, solely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.ProbabilityTheory.mildSolution_moment_factorization_of_isSpectralEmbedding`:
  uniform $L^p$ supremum moment bound and compact factorization decomposition for any
  `IsBurgersWeakMildSolution` under `IsSpectralEmbedding` and `HasLinearGrowth`.

## References

- G. Da Prato, S. Kwapień & J. Zabczyk, "Regularity of solutions of linear stochastic equations in
  Hilbert spaces", *Stochastics* 23(1), 1–23 (1987), DOI `10.1080/17442508708833480`.
- G. Da Prato & J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge Univ.
  Press, 2014, Theorem 7.5, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 2. Stopped Grönwall Moment Estimate -/

section StoppedGronwall

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

private noncomputable def gronwallSupConst (ϑ M_g T p η C_bdg γ C_hs : ℝ) : ℝ :=
  let C_drift : ℝ := T ^ (p * 1 - 1) / (((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1))
  let C_burg : ℝ := ((ϑ / Real.exp 1) ^ ϑ) ^ p *
    (T ^ (p * (1 - ϑ) - 1) / (((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1)))
  let C_fac : ℝ := |Real.sin (η * Real.pi) / Real.pi| ^ p *
    (T ^ (p * η - 1) / (((η - 1) * (p / (p - 1)) + 1) ^ (p - 1)))
  let C_stoch : ℝ := C_bdg * (C_hs * (T ^ γ / γ)) ^ (p / 2)
  let K_gr : ℝ := 4 ^ p * (C_drift + C_burg + C_fac * C_stoch) * (2 * M_g) ^ p
  max (4 ^ p) (K_gr * T) * Real.exp (K_gr * T)

private lemma gronwallSupConst_pos {ϑ M_g T p η C_bdg γ C_hs : ℝ} :
    0 < gronwallSupConst ϑ M_g T p η C_bdg γ C_hs :=
  mul_pos ((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) p).trans_le (le_max_left _ _))
    (Real.exp_pos _)

private lemma stopped_pointwise_mild_bound [BorelSpace H]
    (hev : ∀ k, 0 ≤ ev k)
    {ϑ M_g T p η R : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hT : 0 < T)
    (hp_gt2 : 2 < p) (hp_1ϑ : 1 / (1 - ϑ) < p) (hη_low : 1 / p < η)
    {bDrift FDrift : ℝ → H → H}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {x₀ : H} {X I I_n Z_n : ℝ≥0 → Ω → H} {τ : Ω → ℝ≥0} {M_n : ℝ → Ω → ℝ}
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hM_n_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ ω,
      M_n t ω = sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic (min t.toNNReal (τ ω))))
    (hM_n_nn : ∀ t ω, 0 ≤ M_n t ω)
    (hM_n_bd_ae : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ R)
    (hM_int_t_of : ∀ {t : ℝ} {ω : Ω}, t ≤ T → (∀ s ∈ Icc (0 : ℝ) T, M_n s ω ≤ R) →
      IntegrableOn (fun s ↦ 1 + M_n s ω ^ p) (Ioo 0 t) volume)
    (hZ_n_s_meas : ∀ ω,
      AEStronglyMeasurable (fun s : ℝ ↦ Z_n s.toNNReal ω) (volume.restrict (Ioo 0 T)))
    (hZ_n_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z_n s.toNNReal ω‖ ^ p) (Ioo 0 T) volume)
    (hmild_ae : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
      X t.toNNReal ω =
        b.spectralSemigroupOp ev hev t x₀ +
        factorizationOp b ev hev 1 0 (fun s ↦ bDrift s (X s.toNNReal ω)) t +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X s.toNNReal ω)) t + I t.toNNReal ω)
    (hI_eq_I_n : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ τ ω → I u ω = I_n u ω)
    (hI_n_fac : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
      I_n t.toNNReal ω = (Real.sin (η * Real.pi) / Real.pi) •
        factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) t) :
    let C_drift : ℝ := T ^ (p * 1 - 1) / (((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1))
    let C_burg : ℝ := ((ϑ / Real.exp 1) ^ ϑ) ^ p *
      (T ^ (p * (1 - ϑ) - 1) / (((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1)))
    let C_fac : ℝ := |Real.sin (η * Real.pi) / Real.pi| ^ p *
      (T ^ (p * η - 1) / (((η - 1) * (p / (p - 1)) + 1) ^ (p - 1)))
    let L_g : ℝ := (2 * M_g) ^ p
    ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
      M_n t ω ^ p ≤ 4 ^ p * (‖x₀‖ ^ p +
        C_drift * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) +
        C_burg * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) +
        C_fac * (∫ r in Ioo 0 t, ‖Z_n r.toNNReal ω‖ ^ p)) := by
  intro C_drift C_burg C_fac L_g t ht
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hp_gt1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have hL_g_pos : 0 < L_g := Real.rpow_pos_of_pos (mul_pos zero_lt_two hM) p
  have hC_drift_nn : 0 ≤ C_drift := by dsimp [C_drift]; positivity
  have hden_burg : 0 < (-ϑ) * (p / (p - 1)) + 1 := by
    have h1 := (div_lt_iff₀ (sub_pos.mpr hϑ.2)).mp hp_1ϑ
    rw [show (-ϑ) * (p / (p - 1)) + 1 = (p - 1 - ϑ * p) / (p - 1) by
      field_simp [sub_ne_zero.mpr hp_gt1.ne']; ring]
    exact div_pos (by linarith) (sub_pos.mpr hp_gt1)
  have hC_burg_nn : 0 ≤ C_burg :=
    mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg
      (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) _) _)
      (div_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hden_burg.le _))
  have hden_fac : 0 < (η - 1) * (p / (p - 1)) + 1 := by
    have h1 : 1 < η * p := (div_lt_iff₀ hp_pos).mp hη_low
    rw [show (η - 1) * (p / (p - 1)) + 1 = (η * p - 1) / (p - 1) by
      field_simp [sub_ne_zero.mpr hp_gt1.ne']; ring]
    exact div_pos (by linarith) (sub_pos.mpr hp_gt1)
  have hC_fac_nn : 0 ≤ C_fac := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (div_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hden_fac.le _))
  have hpow_lin : ∀ {s : ℝ} {ω : Ω}, (M_g * (1 + M_n s ω)) ^ p ≤ L_g * (1 + M_n s ω ^ p) :=
    fun {s ω} ↦ by
      rw [Real.mul_rpow hM.le (add_nonneg zero_le_one (hM_n_nn s ω))]
      have h3 := rpow_add_two_le hp_gt1.le zero_le_one (hM_n_nn s ω)
      rw [Real.one_rpow] at h3
      refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hM.le p)).trans_eq ?_
      dsimp [L_g]; rw [Real.mul_rpow zero_le_two hM.le]; ring
  filter_upwards [hmild_ae, hI_eq_I_n, hI_n_fac, hZ_n_ae_int, hM_n_bd_ae] with
    ω hω_mild hω_stop hω_fac hω_Zint hω_Mbd
  have hM_int_t := hM_int_t_of ht.2 hω_Mbd
  have hM_int_nn : 0 ≤ ∫ s in Ioo 0 t, (1 + M_n s ω ^ p) :=
    setIntegral_nonneg measurableSet_Ioo fun s _ ↦
      add_nonneg zero_le_one (Real.rpow_nonneg (hM_n_nn s ω) p)
  have hZ_int_nn : 0 ≤ ∫ r in Ioo 0 t, ‖Z_n r.toNNReal ω‖ ^ p :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hRHS_nn : 0 ≤ 4 ^ p * (‖x₀‖ ^ p +
      C_drift * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) +
      C_burg * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) +
      C_fac * (∫ r in Ioo 0 t, ‖Z_n r.toNNReal ω‖ ^ p)) := by positivity
  rw [hM_n_eq t ht ω]
  have hsup_nn : 0 ≤ sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic (min t.toNNReal (τ ω))) :=
    (norm_nonneg (X 0 ω)).trans (le_csSup
      (((isCompact_Iic_nnreal _).image (hX_cont ω).norm).bddAbove) ⟨0, mem_Iic.mpr bot_le, rfl⟩)
  have hle_rpow : sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic (min t.toNNReal (τ ω))) ≤
      (4 ^ p * (‖x₀‖ ^ p + C_drift * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) +
        C_burg * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) +
        C_fac * (∫ r in Ioo 0 t, ‖Z_n r.toNNReal ω‖ ^ p))) ^ (1 / p) := by
    refine csSup_le ⟨‖X 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_t : (u : ℝ) ≤ t := by
      have := NNReal.coe_le_coe.mpr (hu.trans (min_le_left _ _))
      rwa [Real.coe_toNNReal t ht.1] at this
    have hu_T : (u : ℝ) ∈ Icc (0 : ℝ) T := ⟨NNReal.coe_nonneg u, hu_t.trans ht.2⟩
    have hu_τ : u ≤ τ ω := hu.trans (min_le_right _ _)
    have hX_u := hω_mild (u : ℝ) hu_T
    rw [Real.toNNReal_coe, hω_stop u hu_τ,
      show I_n u ω = (Real.sin (η * Real.pi) / Real.pi) •
        factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) (u : ℝ) by
          simpa only [Real.toNNReal_coe] using hω_fac (u : ℝ) hu_T] at hX_u
    have hpow_u := (Real.rpow_le_rpow (norm_nonneg (X u ω))
      (hX_u ▸ norm_add_four_le _ _ _ _) hp_pos.le).trans
      (rpow_add_four_le hp_gt1.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _))
    have ht1 : ‖b.spectralSemigroupOp ev hev (u : ℝ) x₀‖ ^ p ≤ ‖x₀‖ ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (by
        simpa only [one_mul] using (ContinuousLinearMap.le_opNorm _ x₀).trans
          (mul_le_mul_of_nonneg_right (b.norm_spectralSemigroupOp_le_one ev hev (u : ℝ))
            (norm_nonneg _))) hp_pos.le
    have hpair_m : Measurable (fun s : ℝ ↦ (s, X s.toNNReal ω)) :=
      measurable_id.prodMk ((hX_cont ω).comp continuous_real_toNNReal).measurable
    have hdrift_int : ∀ {g : ℝ → H → H}, Measurable (Function.uncurry g) → HasLinearGrowth M_g g →
        AEStronglyMeasurable (fun s : ℝ ↦ g s (X s.toNNReal ω))
          (volume.restrict (Ioo 0 (u : ℝ))) ∧
        IntegrableOn (fun s : ℝ ↦ ‖g s (X s.toNNReal ω)‖ ^ p) (Ioo 0 (u : ℝ)) volume ∧
        (∫ s in Ioo 0 (u : ℝ), ‖g s (X s.toNNReal ω)‖ ^ p) ≤
          L_g * ∫ s in Ioo 0 t, (1 + M_n s ω ^ p) := fun {g} hg_m hg ↦ by
      have hlin : ∀ s ∈ Ioo (0 : ℝ) (u : ℝ),
          ‖g s (X s.toNNReal ω)‖ ^ p ≤ L_g * (1 + M_n s ω ^ p) := fun s hs ↦ by
        have hX_s : ‖X s.toNNReal ω‖ ≤ M_n s ω := by
          rw [hM_n_eq s ⟨hs.1.le, (hs.2.le.trans hu_t).trans ht.2⟩ ω]
          exact norm_le_sSup_image_Iic (le_min le_rfl ((Real.toNNReal_le_iff_le_coe.mpr
            hs.2.le).trans hu_τ)) (hX_cont ω).continuousOn
        exact (Real.rpow_le_rpow (norm_nonneg _) (((hasLinearGrowth_iff.mp hg).2 s hs.1 _).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right hX_s 1) hM.le)) hp_pos.le).trans hpow_lin
      have hm : AEStronglyMeasurable (fun s : ℝ ↦ g s (X s.toNNReal ω))
          (volume.restrict (Ioo 0 (u : ℝ))) := (hg_m.comp hpair_m).aestronglyMeasurable
      have hdom_u := (hM_int_t.mono_set (Ioo_subset_Ioo_right hu_t)).const_mul L_g
      have hlp : IntegrableOn (fun s : ℝ ↦ ‖g s (X s.toNNReal ω)‖ ^ p) (Ioo 0 (u : ℝ)) volume :=
        hdom_u.mono' (rpow_aestronglyMeasurable hm.norm p)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hlin s hs)
      exact ⟨hm, hlp, ((setIntegral_mono_on hlp hdom_u measurableSet_Ioo hlin).trans_eq
        (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hM_int_t
          (Eventually.of_forall fun s ↦ add_nonneg zero_le_one (Real.rpow_nonneg (hM_n_nn s ω) p))
          (Eventually.of_forall (Ioo_subset_Ioo_right hu_t))) hL_g_pos.le)⟩
    obtain ⟨hb_m_u, hb_lp_u, hb_int_u⟩ := hdrift_int hb_meas hb
    obtain ⟨hF_m_u, hF_lp_u, hF_int_u⟩ := hdrift_int hF_meas hF
    have hnn_int {g : ℝ → H → H} :
        0 ≤ ∫ s in Ioo 0 (u : ℝ), ‖g s (X s.toNNReal ω)‖ ^ p :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    have ht2 : ‖factorizationOp b ev hev 1 0 (fun s ↦ bDrift s (X s.toNNReal ω)) (u : ℝ)‖ ^ p ≤
        C_drift * L_g * ∫ s in Ioo 0 t, (1 + M_n s ω ^ p) :=
      (norm_factorizationOp_rpow_le b hev (α := 1) (lam := 0) (p := p) (T := (u : ℝ))
        (t := (u : ℝ)) hp_gt1 ((div_lt_one hp_pos).mpr hp_gt1) le_rfl (NNReal.coe_nonneg u)
        le_rfl hb_m_u hb_lp_u).trans ((mul_le_mul (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (NNReal.coe_nonneg u) hu_T.2 (by linarith)) (by positivity))
          hb_int_u hnn_int hC_drift_nn).trans_eq (by ring))
    have ht3 : ‖burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X s.toNNReal ω)) (u : ℝ)‖ ^ p ≤
        C_burg * L_g * ∫ s in Ioo 0 t, (1 + M_n s ω ^ p) :=
      (norm_burgersConvOp_rpow_le b hev (ϑ := ϑ) (lam := 0) (p := p) (T := (u : ℝ))
        (t := (u : ℝ)) hϑ hp_1ϑ le_rfl (NNReal.coe_nonneg u) le_rfl hF_m_u hF_lp_u).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (NNReal.coe_nonneg u) hu_T.2
              (by have := (div_lt_iff₀ (sub_pos.mpr hϑ.2)).mp hp_1ϑ; linarith))
            (Real.rpow_nonneg hden_burg.le _))
            (Real.rpow_nonneg (Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) _) _))
          hF_int_u hnn_int hC_burg_nn).trans_eq (by ring))
    have ht4 : ‖(Real.sin (η * Real.pi) / Real.pi) •
        factorizationOp b ev hev η 0 (fun s ↦ Z_n s.toNNReal ω) (u : ℝ)‖ ^ p ≤
        C_fac * ∫ r in Ioo 0 t, ‖Z_n r.toNNReal ω‖ ^ p := by
      rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      have h1 := norm_factorizationOp_rpow_le b hev (α := η) (lam := 0) (p := p) (T := t)
        (t := (u : ℝ)) hp_gt1 hη_low le_rfl (NNReal.coe_nonneg u) hu_t
        ((hZ_n_s_meas ω).mono_set (Ioo_subset_Ioo_right ht.2))
        (hω_Zint.mono_set (Ioo_subset_Ioo_right ht.2))
      refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2
          (by have := (div_lt_iff₀ hp_pos).mp hη_low; nlinarith))
          (Real.rpow_nonneg hden_fac.le _)) hZ_int_nn))
        (Real.rpow_nonneg (abs_nonneg _) p)).trans_eq (by dsimp [C_fac]; ring)
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p)
      (hpow_u.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)
        (Real.rpow_nonneg (by norm_num) p))) (div_nonneg zero_le_one hp_pos.le)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrp
  have hrp := Real.rpow_le_rpow hsup_nn hle_rpow hp_pos.le
  rwa [← Real.rpow_mul hRHS_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hrp

omit [CompleteSpace H] [MeasurableSpace H] in
private lemma stopped_stochastic_factor_integral_bound
    (hev : ∀ k, 0 ≤ ev k) (he₀_bd : ∀ k, ‖e₀ k‖ ≤ M₀)
    {M_g T p η C_bdg r_exp γ C_hs R : ℝ}
    (hM : 0 < M_g) (hT : 0 < T) (hp_gt2 : 2 < p)
    (hC_bdg_pos : 0 < C_bdg) (hγ_pos : 0 < γ)
    (hγ_eq : γ = 1 - 2 * η - r_exp) (hC_hs_pos : 0 < C_hs)
    (hexp_bound : ∀ {u : ℝ}, 0 < u →
      Summable (fun k ↦ Real.exp (-2 * (ev k + 0) * u)) ∧
      M₀ ^ 2 * (∑' k, Real.exp (-2 * (ev k + 0) * u)) ≤ C_hs * u ^ (-r_exp))
    {σ : ℝ → H → (H₀ →L[ℝ] H)} (hσ : HasLinearGrowth M_g σ)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X Z_n : ℝ≥0 → Ω → H} {τ : Ω → ℝ≥0} {M_n : ℝ → Ω → ℝ}
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hM_n_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ ω,
      M_n t ω = sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic (min t.toNNReal (τ ω))))
    (hM_n_nn : ∀ t ω, 0 ≤ M_n t ω)
    (hM_n_prod_meas : Measurable (fun q : ℝ × Ω ↦ M_n q.1 q.2))
    (hM_n_bd_ae : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ R)
    (hM_int_t_of : ∀ {t : ℝ} {ω : Ω}, t ≤ T → (∀ s ∈ Icc (0 : ℝ) T, M_n s ω ≤ R) →
      IntegrableOn (fun s ↦ 1 + M_n s ω ^ p) (Ioo 0 t) volume)
    (hM_sub_swap : ∀ {t : ℝ}, t ≤ T →
      Integrable (fun q : ℝ × Ω ↦ 1 + M_n q.1 q.2 ^ p) ((volume.restrict (Ioo 0 t)).prod P) ∧
      (∫ ω, (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) ∂P) =
        ∫ s in Ioo 0 t, (1 + ∫ ω, M_n s ω ^ p ∂P))
    (hΦ_n_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal
      (fun s ω ↦ (if s ≤ τ ω then σ (s : ℝ) (X s ω) else 0) (e₀ j)))
    (hΦ_n_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T →
      IsSymmetricOnBasis b e₀ (if s ≤ τ ω then σ (s : ℝ) (X s ω) else 0))
    (hZ_n_prod_int : Integrable (fun q : ℝ × Ω ↦ ‖Z_n q.1.toNNReal q.2‖ ^ p)
      ((volume.restrict (Ioo 0 T)).prod P))
    (hZ_n_bdg : ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
        ∑' j, ‖Real.exp (-0 * (t - s)) •
          b.spectralSemigroupOp ev hev (t - s)
            ((if s.toNNReal ≤ τ ω then σ (s.toNNReal : ℝ) (X s.toNNReal ω) else 0)
              (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
      ∫ ω, ‖Z_n t.toNNReal ω‖ ^ p ∂P ≤ C_bdg *
        ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
          ∑' j, ‖Real.exp (-0 * (t - s)) •
            b.spectralSemigroupOp ev hev (t - s)
              ((if s.toNNReal ≤ τ ω then σ (s.toNNReal : ℝ) (X s.toNNReal ω) else 0)
                (e₀ j))‖ ^ 2) ^ (p / 2) ∂P) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ∫ ω, (∫ r in Ioo 0 t, ‖Z_n r.toNNReal ω‖ ^ p) ∂P ≤
        C_bdg * (C_hs * (T ^ γ / γ)) ^ (p / 2) * (2 * M_g) ^ p *
          ∫ s in Ioo 0 t, (1 + ∫ ω, M_n s ω ^ p ∂P) := by
  intro t ht
  let Φ_n : ℝ≥0 → Ω → (H₀ →L[ℝ] H) := fun s ω ↦ if s ≤ τ ω then σ (s : ℝ) (X s ω) else 0
  let L_g : ℝ := (2 * M_g) ^ p
  let g_n : ℝ → ℝ := fun s ↦ ∫ ω, M_n s ω ^ p ∂P
  have hp_gt1 : 1 < p := by linarith
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have hpow_lin : ∀ {s : ℝ} {ω : Ω}, (M_g * (1 + M_n s ω)) ^ p ≤ L_g * (1 + M_n s ω ^ p) :=
    fun {s ω} ↦ by
      rw [Real.mul_rpow hM.le (add_nonneg zero_le_one (hM_n_nn s ω))]
      have h3 := rpow_add_two_le hp_gt1.le zero_le_one (hM_n_nn s ω)
      rw [Real.one_rpow] at h3
      refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hM.le p)).trans_eq ?_
      dsimp [L_g]; rw [Real.mul_rpow zero_le_two hM.le]; ring
  have hae_bd_prod : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 t)).prod P),
      q.1 ∈ Ioo 0 t ∧ ∀ s ∈ Icc (0 : ℝ) T, M_n s q.2 ≤ R :=
    ae_prod_fst_mem_Ioo.and (Measure.quasiMeasurePreserving_snd.ae hM_n_bd_ae)
  have hkern_slice : ∀ {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) {ω : Ω},
      (∀ s ∈ Icc (0 : ℝ) T, M_n s ω ≤ R) →
      IntegrableOn (fun s ↦ (r - s) ^ (γ - 1) * (M_g * (1 + M_n s ω)) ^ 2) (Ioo 0 r) volume ∧
      (∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (M_g * (1 + M_n s ω)) ^ 2) ≤
        (T ^ γ / γ) * (M_g * (1 + R)) ^ 2 := fun {r} hr {ω} hω ↦ by
    have hkern_r := integrableOn_rpow_sub_Ioo (α := 1 - γ) (by linarith) hr.1
    have hdom_c : IntegrableOn (fun s ↦ (r - s) ^ (γ - 1) * (M_g * (1 + R)) ^ 2)
        (Ioo 0 r) volume := by
      have h := hkern_r.1.mul_const ((M_g * (1 + R)) ^ 2)
      rwa [show -(1 - γ) = γ - 1 by ring] at h
    have hpt_s : ∀ s ∈ Ioo 0 r, (r - s) ^ (γ - 1) * (M_g * (1 + M_n s ω)) ^ 2 ≤
        (r - s) ^ (γ - 1) * (M_g * (1 + R)) ^ 2 := fun s hs ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hM.le (add_nonneg zero_le_one
        (hM_n_nn s ω))) (mul_le_mul_of_nonneg_left (add_le_add_right
        (hω s ⟨hs.1.le, hs.2.le.trans hr.2⟩) 1) hM.le) 2)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    have hint_s : IntegrableOn (fun s ↦ (r - s) ^ (γ - 1) * (M_g * (1 + M_n s ω)) ^ 2)
        (Ioo 0 r) volume :=
      hdom_c.mono' ((by fun_prop : Measurable fun s : ℝ ↦ (r - s) ^ (γ - 1)).mul
        ((measurable_const.mul (measurable_const.add
          (hM_n_prod_meas.comp (measurable_id.prodMk measurable_const)))).pow_const 2)
        ).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            (sq_nonneg _))]; exact hpt_s s hs)
    refine ⟨hint_s, ((setIntegral_mono_on hint_s hdom_c measurableSet_Ioo hpt_s).trans_eq (by
      rw [integral_mul_const]; have hval := hkern_r.2
      simp only [show -(1 - γ) = γ - 1 by ring, show 1 - (1 - γ) = γ by ring] at hval
      rw [hval])).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hr.1 hr.2 hγ_pos.le) hγ_pos.le) (sq_nonneg _))⟩
  have hZ_sub : Integrable (fun q : ℝ × Ω ↦ ‖Z_n q.1.toNNReal q.2‖ ^ p)
      ((volume.restrict (Ioo 0 t)).prod P) := hZ_n_prod_int.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
  rw [← integral_integral_swap hZ_sub]
  let H_n : ℝ × Ω → ℝ := fun q ↦
    (∫ s in Ioo 0 q.1, (q.1 - s) ^ (γ - 1) * (M_g * (1 + M_n s q.2)) ^ 2) ^ (p / 2)
  have hslice_bd : ∀ r ∈ Ioo 0 t,
      (∫ ω, ‖Z_n r.toNNReal ω‖ ^ p ∂P) ≤ C_bdg * C_hs ^ (p / 2) * ∫ ω, H_n (r, ω) ∂P := by
    intro r hr
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans ht.2⟩
    obtain ⟨hint_bdg, hbdg_r⟩ := hZ_n_bdg r hrT
    refine hbdg_r.trans ?_
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC_bdg_pos.le; rw [← integral_const_mul]
    have hrhs_int_ω : Integrable (fun ω ↦ C_hs ^ (p / 2) * H_n (r, ω)) P := by
      have hjoint : Measurable (fun q : ℝ × Ω ↦
          (r - q.1) ^ (γ - 1) * (M_g * (1 + M_n q.1 q.2)) ^ 2) :=
        (by fun_prop : Measurable fun q : ℝ × Ω ↦ (r - q.1) ^ (γ - 1)).mul
          ((measurable_const.mul (measurable_const.add hM_n_prod_meas)).pow_const 2)
      refine (integrable_const (C_hs ^ (p / 2) *
        ((T ^ γ / γ) * (M_g * (1 + R)) ^ 2) ^ (p / 2))).mono' (aestronglyMeasurable_const.mul
          (rpow_aestronglyMeasurable (hjoint.stronglyMeasurable.integral_prod_left
            (μ := volume.restrict (Ioo 0 r)) |>.aestronglyMeasurable) (p / 2)))
        (hM_n_bd_ae.mono fun ω hω ↦ by
          have hint_nn : 0 ≤ ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (M_g * (1 + M_n s ω)) ^ 2 :=
            setIntegral_nonneg measurableSet_Ioo fun s hs ↦
              mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hC_hs_pos.le _)
            (Real.rpow_nonneg hint_nn _))]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hint_nn (hkern_slice hrT hω).2
            (by positivity)) (Real.rpow_nonneg hC_hs_pos.le _))
    refine integral_mono_ae hint_bdg hrhs_int_ω (hM_n_bd_ae.mono fun ω hω ↦ ?_)
    have hdom_s := (hkern_slice hrT hω).1
    have hpt_hs : ∀ s ∈ Ioo 0 r, (r - s) ^ (-2 * η) * ∑' j, ‖Real.exp (-0 * (r - s)) •
          b.spectralSemigroupOp ev hev (r - s) (Φ_n s.toNNReal ω (e₀ j))‖ ^ 2 ≤
        C_hs * ((r - s) ^ (γ - 1) * (M_g * (1 + M_n s ω)) ^ 2) := fun s hs ↦
      singular_hs_pointwise_le he₀_bd hγ_eq hC_hs_pos hexp_bound (hΦ_n_symm s.toNNReal ω
        (by simpa [Real.coe_toNNReal s hs.1.le] using hs.1)
        (by simpa [Real.coe_toNNReal s hs.1.le] using hs.2.le.trans hrT.2)) hs.2 (by
          dsimp [Φ_n]; split_ifs with hle
          · rw [max_eq_left hs.1.le]
            refine ((hasLinearGrowth_iff.mp hσ).2 s hs.1 _).trans
              (mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hM.le)
            rw [hM_n_eq s ⟨hs.1.le, hs.2.le.trans hrT.2⟩ ω]
            exact norm_le_sSup_image_Iic (le_min le_rfl hle) (hX_cont ω).continuousOn
          · rw [norm_zero]; exact mul_nonneg hM.le (add_nonneg zero_le_one (hM_n_nn s ω)))
    have hlhs_int_s : IntegrableOn (fun s ↦ (r - s) ^ (-2 * η) *
        ∑' j, ‖Real.exp (-0 * (r - s)) •
          b.spectralSemigroupOp ev hev (r - s) (Φ_n s.toNNReal ω (e₀ j))‖ ^ 2)
        (Ioo 0 r) volume := by
      let Ψ_s : ℝ → ℝ := fun s ↦ (r - s) ^ (-2 * η) * ∑' j : ℕ, ∑' m : ℕ,
        (Real.exp (-ev m * max (r - s) 0)) ^ 2 *
          ⟪b m, Φ_n (min s.toNNReal T.toNNReal) ω (e₀ j)⟫_ℝ ^ 2
      have hmap_m : Measurable (fun s : ℝ ↦
          ((⟨min s.toNNReal T.toNNReal, min_le_right _ _⟩ : Iic T.toNNReal), ω)) :=
        ((measurable_real_toNNReal.min measurable_const).subtype_mk).prodMk measurable_const
      have hΨ_m : Measurable Ψ_s :=
        ((measurable_const.sub measurable_id).pow_const (-2 * η)).mul
        (Measurable.tsum fun j ↦ Measurable.tsum fun m ↦
          (((Real.measurable_exp.comp (measurable_const.mul
            ((measurable_const.sub measurable_id).max measurable_const))).pow_const 2).mul
            ((((innerSL ℝ (b m)).continuous.pow 2).comp_stronglyMeasurable
              (((hΦ_n_prog j T.toNNReal le_rfl).mono
                (MeasurableSpace.prod_mono le_rfl (ℱ.le' T.toNNReal))).comp_measurable
                hmap_m)).measurable)))
      refine (hdom_s.const_mul C_hs).mono' (hΨ_m.aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          have hsT : s.toNNReal ≤ T.toNNReal :=
            Real.toNNReal_le_iff_le_coe.mpr (by rw [hT_coe]; exact hs.2.le.trans hrT.2)
          dsimp [Ψ_s]; rw [min_eq_left hsT]; congr 1
          refine tsum_congr fun j ↦ ?_
          simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
          rw [b.spectralSemigroupOp_def, b.norm_sq_spectralMultiplier]
          exact tsum_congr fun m ↦ by rw [b.repr_apply_apply]))
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            (tsum_nonneg fun _ ↦ sq_nonneg _))]; exact hpt_hs s hs)
    have hstep_int := setIntegral_mono_on hlhs_int_s (hdom_s.const_mul C_hs)
      measurableSet_Ioo hpt_hs
    rw [integral_const_mul] at hstep_int
    have hdom_nn : 0 ≤ ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (M_g * (1 + M_n s ω)) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _)
    have hpow := Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (tsum_nonneg fun _ ↦ sq_nonneg _))
      hstep_int (by positivity : 0 ≤ p / 2)
    rwa [Real.mul_rpow hC_hs_pos.le hdom_nn] at hpow
  have hH_n_prod_int : Integrable H_n ((volume.restrict (Ioo 0 t)).prod P) := by
    let G2 : (ℝ × Ω) × ℝ → ℝ := fun q ↦
      if q.2 < q.1.1 then (q.1.1 - q.2) ^ (γ - 1) * (M_g * (1 + M_n q.2 q.1.2)) ^ 2 else 0
    have hG2_meas : Measurable G2 :=
      Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
        ((by fun_prop : Measurable fun q : (ℝ × Ω) × ℝ ↦ (q.1.1 - q.2) ^ (γ - 1)).mul
          ((measurable_const.mul (measurable_const.add
            (hM_n_prod_meas.comp (measurable_snd.prodMk
              (measurable_snd.comp measurable_fst))))).pow_const 2)) measurable_const
    refine (integrable_const (((T ^ γ / γ) * (M_g * (1 + R)) ^ 2) ^ (p / 2))).mono'
      ((rpow_aestronglyMeasurable (hG2_meas.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioo 0 t)) |>.aestronglyMeasurable) (p / 2)).congr
        (ae_prod_fst_mem_Ioo.mono fun ⟨r, ω⟩ hr ↦ by
          have hsub : Ioo 0 t ∩ Iio r = Ioo 0 r := by
            ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hr.2⟩, h2⟩⟩
          have hind : (fun s ↦ G2 ((r, ω), s)) =
              (Iio r).indicator (fun s ↦ (r - s) ^ (γ - 1) * (M_g * (1 + M_n s ω)) ^ 2) := by
            ext s; dsimp [G2]; by_cases h : s < r <;> simp [h]
          change (∫ s in Ioo 0 t, G2 ((r, ω), s)) ^ (p / 2) = H_n (r, ω)
          dsimp [H_n]; rw [hind, setIntegral_indicator measurableSet_Iio, hsub]))
      (hae_bd_prod.mono fun ⟨r, ω⟩ ⟨hr, hω⟩ ↦ by
        have hint_nn : 0 ≤ ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (M_g * (1 + M_n s ω)) ^ 2 :=
          setIntegral_nonneg measurableSet_Ioo fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hint_nn _)]
        exact Real.rpow_le_rpow hint_nn (hkern_slice ⟨hr.1.le, hr.2.le.trans ht.2⟩ hω).2
          (by positivity))
  have hH_n_step : ∫ r in Ioo 0 t, (∫ ω, H_n (r, ω) ∂P) ≤
      (T ^ γ / γ) ^ (p / 2) * L_g * ∫ s in Ioo 0 t, (1 + g_n s) := by
    rw [integral_integral_swap (f := fun r ω ↦ H_n (r, ω)) hH_n_prod_int,
      ← (hM_sub_swap ht.2).2, ← integral_const_mul]
    refine integral_mono_ae hH_n_prod_int.swap.integral_prod_left
      ((hM_sub_swap ht.2).1.swap.integral_prod_left.const_mul _) (hM_n_bd_ae.mono fun ω hω ↦ ?_)
    have hhf := integral_rpow_kernel_holder_fubini (q := p / 2) (γ := γ) (T := T) (t := t)
      (R := (M_g * (1 + R)) ^ 2) (f := fun s ↦ (M_g * (1 + M_n s ω)) ^ 2)
      (by linarith : 1 < p / 2) hγ_pos hT ht.2 (sq_nonneg _)
      ((measurable_const.mul (measurable_const.add
        (hM_n_prod_meas.comp (measurable_id.prodMk measurable_const)))).pow_const 2)
      (fun _ ↦ sq_nonneg _) (fun s hs ↦ pow_le_pow_left₀
        (mul_nonneg hM.le (add_nonneg zero_le_one (hM_n_nn s ω)))
        (mul_le_mul_of_nonneg_left (add_le_add_right (hω s ⟨hs.1.le, hs.2.le⟩) 1) hM.le) 2)
    refine hhf.trans ?_
    dsimp only; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    rw [← integral_const_mul]
    have hM_int_t := hM_int_t_of ht.2 hω
    have hpt_pow : ∀ s, ((M_g * (1 + M_n s ω)) ^ 2) ^ (p / 2) ≤ L_g * (1 + M_n s ω ^ p) :=
      fun s ↦ by
        rw [← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (mul_nonneg hM.le (add_nonneg zero_le_one (hM_n_nn s ω))),
          show (2 : ℕ) * (p / 2) = p by push_cast; ring]; exact hpow_lin
    exact setIntegral_mono_on ((hM_int_t.const_mul L_g).mono' (((measurable_const.mul
        (measurable_const.add (hM_n_prod_meas.comp (measurable_id.prodMk measurable_const))))
        |>.pow_const 2).pow_const (p / 2)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]; exact hpt_pow s))
      (hM_int_t.const_mul L_g) measurableSet_Ioo fun s _ ↦ hpt_pow s
  exact (((setIntegral_mono_on hZ_sub.integral_prod_left
    (hH_n_prod_int.integral_prod_left.const_mul _) measurableSet_Ioo hslice_bd).trans_eq
    (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hH_n_step
    (mul_nonneg hC_bdg_pos.le (Real.rpow_nonneg hC_hs_pos.le _)))).trans_eq (by
      rw [Real.mul_rpow hC_hs_pos.le (div_nonneg (Real.rpow_nonneg hT.le γ) hγ_pos.le)]
      dsimp [L_g, g_n]; ring)

private lemma stopped_moment_gronwall_bound [BorelSpace H]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g T p η C_bdg r_exp γ C_hs : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hT : 0 < T)
    (hp_gt2 : 2 < p) (hp_1ϑ : 1 / (1 - ϑ) < p)
    (hη_mem : η ∈ Ioo (1 / p) (η₀ / 2)) (hC_bdg_pos : 0 < C_bdg)
    (hγ_pos : 0 < γ) (hγ_eq : γ = 1 - 2 * η - r_exp) (hC_hs_pos : 0 < C_hs)
    (hexp_bound : ∀ {u : ℝ}, 0 < u →
      Summable (fun k ↦ Real.exp (-2 * (ev k + 0) * u)) ∧
      M₀ ^ 2 * (∑' k, Real.exp (-2 * (ev k + 0) * u)) ≤ C_hs * u ^ (-r_exp))
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ) (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X I : ℝ≥0 → Ω → H}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hσ_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal
      (fun s ω ↦ σ (s : ℝ) (X s ω) (e₀ j)))
    (hI_conv : IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (X s ω)) I)
    (hmild_ae : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
      X t.toNNReal ω =
        b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at t x₀ +
        factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at 1 0
          (fun s ↦ bDrift s (X s.toNNReal ω)) t +
        burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ 0
          (fun s ↦ FDrift s (X s.toNNReal ω)) t + I t.toNNReal ω)
    (hfac : ∀ {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ},
      (∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j))) →
      (∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω)) →
      (∀ ω, 0 ≤ M_Φ ω) → Integrable (fun ω ↦ M_Φ ω ^ p) P →
      (∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ s.toNNReal ω‖ ≤ M_Φ ω) →
      (∃ (I_f Z_f : ℝ≥0 → Ω → H),
        IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) I_f ∧
        (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z_f s.toNNReal ω) (volume.restrict (Ioo 0 T))) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z_f s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) ∧
        Integrable (fun q : ℝ × Ω ↦ ‖Z_f q.1.toNNReal q.2‖ ^ p)
          ((volume.restrict (Ioo 0 T)).prod P) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
          I_f t.toNNReal ω = (Real.sin (η * Real.pi) / Real.pi) •
            factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at η 0
              (fun s ↦ Z_f s.toNNReal ω) t) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
            ∑' j, ‖Real.exp (-0 * (t - s)) •
              b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
          ∫ ω, ‖Z_f t.toNNReal ω‖ ^ p ∂P ≤ C_bdg *
            ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
              ∑' j, ‖Real.exp (-0 * (t - s)) •
                b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                  (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P)))
    {R : ℝ} (hR_gt : ‖x₀‖ < R) :
    ∫ ω, (sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic (firstHitTime T.toNNReal R X ω))) ^ p ∂P ≤
      gronwallSupConst ϑ M_g T p η C_bdg γ C_hs * (1 + ‖x₀‖ ^ p) := by
  unfold gronwallSupConst; dsimp only
  let C_drift : ℝ := T ^ (p * 1 - 1) / (((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1))
  let C_burg : ℝ := ((ϑ / Real.exp 1) ^ ϑ) ^ p *
    (T ^ (p * (1 - ϑ) - 1) / (((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1)))
  let C_fac : ℝ := |Real.sin (η * Real.pi) / Real.pi| ^ p *
    (T ^ (p * η - 1) / (((η - 1) * (p / (p - 1)) + 1) ^ (p - 1)))
  let C_stoch : ℝ := C_bdg * (C_hs * (T ^ γ / γ)) ^ (p / 2); let L_g : ℝ := (2 * M_g) ^ p
  let K_gr : ℝ := 4 ^ p * (C_drift + C_burg + C_fac * C_stoch) * L_g
  let A_gr : ℝ := max (4 ^ p) (K_gr * T)
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hemb' := isSpectralEmbedding_iff.mp hemb
  have hev := hemb'.1.nonneg_at
  have he₀_bd : ∀ k, ‖e₀ k‖ ≤ M₀ := hemb'.2.2.2.2
  have hp_gt1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have hR_pos : 0 < R := (norm_nonneg x₀).trans_lt hR_gt
  have hC_drift_nn : 0 ≤ C_drift := by dsimp [C_drift]; positivity
  have hden_burg : 0 < (-ϑ) * (p / (p - 1)) + 1 := by
    have h1 := (div_lt_iff₀ (sub_pos.mpr hϑ.2)).mp hp_1ϑ
    rw [show (-ϑ) * (p / (p - 1)) + 1 = (p - 1 - ϑ * p) / (p - 1) by
      field_simp [sub_ne_zero.mpr hp_gt1.ne']; ring]
    exact div_pos (by linarith) (sub_pos.mpr hp_gt1)
  have hC_burg_nn : 0 ≤ C_burg :=
    mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg
      (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) _) _)
      (div_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hden_burg.le _))
  have hden_fac : 0 < (η - 1) * (p / (p - 1)) + 1 := by
    have h1 : 1 < η * p := (div_lt_iff₀ hp_pos).mp hη_mem.1
    rw [show (η - 1) * (p / (p - 1)) + 1 = (η * p - 1) / (p - 1) by
      field_simp [sub_ne_zero.mpr hp_gt1.ne']; ring]
    exact div_pos (by linarith) (sub_pos.mpr hp_gt1)
  have hC_fac_nn : 0 ≤ C_fac := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (div_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hden_fac.le _))
  have hC_stoch_pos : 0 < C_stoch := mul_pos hC_bdg_pos (Real.rpow_pos_of_pos
    (mul_pos hC_hs_pos (div_pos (Real.rpow_pos_of_pos hT γ) hγ_pos)) _)
  have hL_g_pos : 0 < L_g := Real.rpow_pos_of_pos (mul_pos zero_lt_two hM) p
  have hK_gr_nn : 0 ≤ K_gr := mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (add_nonneg (add_nonneg hC_drift_nn hC_burg_nn) (mul_nonneg hC_fac_nn hC_stoch_pos.le)))
    hL_g_pos.le
  let τ : Ω → ℝ≥0 := firstHitTime T.toNNReal R X
  have hτ_le : ∀ ω, τ ω ≤ T.toNNReal := fun ω ↦ firstHitTime_le T.toNNReal R X ω
  have hτ_stop : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t} := fun t ht ↦
    measurableSet_firstHitTime_le ht R (fun s _ ↦ hX_adapt s) (fun ω ↦ (hX_cont ω).continuousOn)
  have hτ_meas : Measurable τ := measurable_firstHitTime R hX_adapt hX_cont
  have hX_prog : IsStronglyProgressiveOn ℱ T.toNNReal X :=
    isStronglyProgressiveOn_of_continuousOn (fun t _ ↦ hX_adapt t)
      (fun ω ↦ (hX_cont ω).continuousOn)
  let X_τ : ℝ≥0 → Ω → H := fun u ω ↦ X (min u (τ ω)) ω
  have hX_τ_cont : ∀ ω, Continuous (fun u : ℝ≥0 ↦ X_τ u ω) := fun ω ↦
    (hX_cont ω).comp (continuous_id.min continuous_const)
  let M_n : ℝ → Ω → ℝ := fun t ω ↦
    sSup ((fun u : ℝ≥0 ↦ ‖X_τ u ω‖) '' Iic (min t.toNNReal T.toNNReal))
  have hM_n_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ ω,
      M_n t ω = sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic (min t.toNNReal (τ ω))) := fun t ht ω ↦ by
    have htT : t.toNNReal ≤ T.toNNReal :=
      Real.toNNReal_le_iff_le_coe.mpr (by rw [hT_coe]; exact ht.2)
    dsimp [M_n, X_τ]; rw [min_eq_left htT]; congr 1; ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨min u (τ ω), min_le_min_right (τ ω) hu, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have hmv : min v (τ ω) = v := min_eq_left (hv.trans (min_le_right _ _))
      exact ⟨v, hv.trans (min_le_left _ _), by dsimp only; rw [hmv]⟩
  have hM_n_nn : ∀ t ω, 0 ≤ M_n t ω := fun t ω ↦
    (norm_nonneg (X_τ 0 ω)).trans (le_csSup
      (((isCompact_Iic_nnreal _).image (hX_τ_cont ω).norm).bddAbove) ⟨0, mem_Iic.mpr bot_le, rfl⟩)
  have hX_τ_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ ‖X_τ u ω‖) :=
    measurable_stopped_process_norm hX_prog hτ_le hτ_meas
  have hM_n_prod_meas : Measurable (fun q : ℝ × Ω ↦ M_n q.1 q.2) :=
    @measurable_runningSup_prod Ω H mΩ _ T hT X_τ hX_τ_meas hX_τ_cont
  have hX0_ae : ∀ᵐ ω ∂P, X 0 ω = x₀ := hmild_ae.mono fun ω hω ↦ by
    simpa [Real.toNNReal_zero, (isMildStochasticConv_iff.mp hI_conv).2.2.1 ω] using
      hω 0 ⟨le_rfl, hT.le⟩
  have hM_n_le_R_ae : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ τ ω → ‖X u ω‖ ≤ R :=
    norm_le_of_le_firstHitTime_ae hT hR_gt hX_cont hX0_ae
  have hM_n_bd_ae : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ R :=
    hM_n_le_R_ae.mono fun ω hω t ht ↦ by
      rw [hM_n_eq t ht ω]
      refine csSup_le ⟨‖X 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩; exact hω u (hu.trans (min_le_right _ _))
  let Φ_n : ℝ≥0 → Ω → (H₀ →L[ℝ] H) := fun s ω ↦ if s ≤ τ ω then σ (s : ℝ) (X s ω) else 0
  have hΦ_n_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ_n s ω (e₀ j)) :=
    fun j ↦ by
      have heq : (fun s ω ↦ Φ_n s ω (e₀ j)) =
          fun s ω ↦ if s ≤ τ ω then σ (s : ℝ) (X s ω) (e₀ j) else 0 := by
        ext s ω; dsimp [Φ_n]; split_ifs <;> simp
      rw [heq]; exact isStronglyProgressiveOn_indicator_le_stop (hσ_prog j) hτ_stop
  have hΦ_n_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T →
      IsSymmetricOnBasis b e₀ (Φ_n s ω) := fun s ω hs0 _ ↦ by
    dsimp [Φ_n]; split_ifs
    · exact hsymm (s : ℝ) hs0 (X s ω)
    · rw [isSymmetricOnBasis_iff]; intro j k; simp
  have hΦ_n_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ_n s.toNNReal ω‖ ≤ M_g * (1 + R) := by
    filter_upwards [hM_n_le_R_ae] with ω hω s hs
    dsimp [Φ_n]; split_ifs with hle
    · rw [max_eq_left hs.1.le]
      exact ((hasLinearGrowth_iff.mp hσ).2 s hs.1 _).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (hω s.toNNReal hle) 1) hM.le)
    · rw [norm_zero]; positivity
  obtain ⟨I_n, Z_n, hI_n_conv, hZ_n_s_meas, hZ_n_ae_int, hZ_n_prod_int, hI_n_fac, hZ_n_bdg⟩ :=
    hfac hΦ_n_prog hΦ_n_symm (fun _ ↦ by positivity) (integrable_const _) hΦ_n_bd
  have hI_eq_I_n : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ τ ω → I u ω = I_n u ω :=
    isMildStochasticConv_ae_eq_stopped hβ hT hτ_le hτ_stop hI_conv hI_n_conv
  have hM_int_t_of : ∀ {t : ℝ} {ω : Ω}, t ≤ T → (∀ s ∈ Icc (0 : ℝ) T, M_n s ω ≤ R) →
      IntegrableOn (fun s ↦ 1 + M_n s ω ^ p) (Ioo 0 t) volume := fun {t ω} htT hω ↦
    (integrableOn_const (C := 1 + R ^ p) (by simp)).mono'
      (aestronglyMeasurable_const.add ((hM_n_prod_meas.comp
        (measurable_id.prodMk measurable_const)).pow_const p).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (hM_n_nn s ω) p))]
        exact add_le_add_right (Real.rpow_le_rpow (hM_n_nn s ω)
          (hω s ⟨hs.1.le, hs.2.le.trans htT⟩) hp_pos.le) 1)
  have hpt_bound := stopped_pointwise_mild_bound hev hϑ hM hT hp_gt2 hp_1ϑ hη_mem.1
    hb_meas hF_meas hb hF hX_cont hM_n_eq hM_n_nn hM_n_bd_ae hM_int_t_of
    hZ_n_s_meas hZ_n_ae_int hmild_ae hI_eq_I_n hI_n_fac
  let g_n : ℝ → ℝ := fun t ↦ ∫ ω, M_n t ω ^ p ∂P
  have hM_n_int_prod : Integrable (fun q : ℝ × Ω ↦ M_n q.1 q.2 ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) :=
    (integrable_const (R ^ p)).mono' (hM_n_prod_meas.pow_const p).aestronglyMeasurable
      ((ae_prod_fst_mem_Ioo.and (Measure.quasiMeasurePreserving_snd.ae hM_n_bd_ae)).mono
        fun q ⟨hq1, hq2⟩ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn q.1 q.2) p)]
          exact Real.rpow_le_rpow (hM_n_nn q.1 q.2) (hq2 q.1 ⟨hq1.1.le, hq1.2.le⟩) hp_pos.le)
  have hg_n_int : IntegrableOn g_n (Ioo 0 T) volume := hM_n_int_prod.integral_prod_left
  have hM_n_int_ω : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ M_n t ω ^ p) P := fun t ht ↦
    (integrable_const (R ^ p)).mono'
      ((hM_n_prod_meas.comp (measurable_const.prodMk measurable_id)).pow_const p
        |>.aestronglyMeasurable) (hM_n_bd_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn t ω) p)]
        exact Real.rpow_le_rpow (hM_n_nn t ω) (hω t ht) hp_pos.le)
  have hM_sub_swap : ∀ {t : ℝ}, t ≤ T →
      Integrable (fun q : ℝ × Ω ↦ 1 + M_n q.1 q.2 ^ p) ((volume.restrict (Ioo 0 t)).prod P) ∧
      (∫ ω, (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) ∂P) = ∫ s in Ioo 0 t, (1 + g_n s) := by
    intro t htT
    have hM_sub : Integrable (fun q : ℝ × Ω ↦ 1 + M_n q.1 q.2 ^ p)
        ((volume.restrict (Ioo 0 t)).prod P) :=
      (integrable_const 1).add (hM_n_int_prod.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl) le_rfl))
    refine ⟨hM_sub, (integral_integral_swap hM_sub).symm.trans
      (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [integral_add (integrable_const 1) (hM_n_int_ω s ⟨hs.1.le, hs.2.le.trans htT⟩),
          integral_const, probReal_univ, one_smul])⟩
  have hZ_n_bound := stopped_stochastic_factor_integral_bound hev he₀_bd hM hT hp_gt2
    hC_bdg_pos hγ_pos hγ_eq hC_hs_pos hexp_bound hσ hX_cont hM_n_eq hM_n_nn hM_n_prod_meas
    hM_n_bd_ae hM_int_t_of hM_sub_swap hΦ_n_prog hΦ_n_symm hZ_n_prod_int hZ_n_bdg
  have hg_n_gronwall : ∀ t ∈ Icc (0 : ℝ) T,
      g_n t ≤ A_gr * (1 + ‖x₀‖ ^ p) + K_gr * ∫ s in Ioo 0 t, g_n s := by
    intro t ht
    have hM_int_ω : Integrable (fun ω ↦ ∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) P :=
      (hM_sub_swap ht.2).1.swap.integral_prod_left
    have hZ_int_ω : Integrable (fun ω ↦ ∫ r in Ioo 0 t, ‖Z_n r.toNNReal ω‖ ^ p) P :=
      (hZ_n_prod_int.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)).swap.integral_prod_left
    have hint1 : Integrable
        (fun ω ↦ ‖x₀‖ ^ p + C_drift * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p))) P :=
      (integrable_const _).add (hM_int_ω.const_mul _)
    have hint2 : Integrable
        (fun ω ↦ ‖x₀‖ ^ p + C_drift * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) +
          C_burg * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p))) P := hint1.add (hM_int_ω.const_mul _)
    have hint3 : Integrable
        (fun ω ↦ ‖x₀‖ ^ p + C_drift * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) +
          C_burg * L_g * (∫ s in Ioo 0 t, (1 + M_n s ω ^ p)) +
          C_fac * (∫ r in Ioo 0 t, ‖Z_n r.toNNReal ω‖ ^ p)) P := hint2.add (hZ_int_ω.const_mul _)
    have hstep1 := integral_mono_ae (hM_n_int_ω t ht) (hint3.const_mul (4 ^ p)) (hpt_bound t ht)
    rw [integral_const_mul, integral_add hint2 (hZ_int_ω.const_mul _),
      integral_add hint1 (hM_int_ω.const_mul _), integral_add (integrable_const _)
        (hM_int_ω.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, integral_const_mul, (hM_sub_swap ht.2).2] at hstep1
    have h1g_int : ∫ s in Ioo 0 t, (1 + g_n s) = t + ∫ s in Ioo 0 t, g_n s := by
      rw [integral_add (integrableOn_const (by simp))
        (hg_n_int.mono_set (Ioo_subset_Ioo_right ht.2)),
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le ht.1, sub_zero]
    have h2 : g_n t ≤ 4 ^ p * ‖x₀‖ ^ p + K_gr * (t + ∫ s in Ioo 0 t, g_n s) :=
      (hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (hZ_n_bound t ht) hC_fac_nn) _)
        (Real.rpow_nonneg (by norm_num) p))).trans_eq (by rw [← h1g_int]; dsimp [K_gr]; ring)
    have : 4 ^ p ≤ A_gr := le_max_left _ _
    have : K_gr * t ≤ A_gr := (mul_le_mul_of_nonneg_left ht.2 hK_gr_nn).trans (le_max_right _ _)
    nlinarith [Real.rpow_nonneg (norm_nonneg x₀) p]
  have hM_T_eq : ∀ ω, M_n T ω = sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic (τ ω)) := fun ω ↦ by
    rw [hM_n_eq T ⟨hT.le, le_rfl⟩ ω, min_eq_right (hτ_le ω)]
  have hgr := gronwall_integrable_Ioo hT hK_gr_nn hg_n_int hg_n_gronwall T ⟨hT.le, le_rfl⟩
  simp only [g_n, hM_T_eq] at hgr
  exact hgr.trans_eq (by dsimp only [A_gr, K_gr, C_drift, C_burg, C_fac, C_stoch, L_g]; ring)

end StoppedGronwall

/-! ### 3. Da Prato–Zabczyk Uniform $L^p$ Mild Moment and Factorization Theorem -/

section MainTheorem

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma sup_moment_of_stopped_bound [BorelSpace H]
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {T p C_sup : ℝ} {x₀ : H} {X : ℝ≥0 → Ω → H}
    (hT : 0 < T) (hp_pos : 0 < p) (hC_sup_pos : 0 < C_sup)
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_prog : IsStronglyProgressiveOn ℱ T.toNNReal X) (hX0_ae : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (hstopped_bd : ∀ n : ℕ,
      ∫ ω, (sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) ''
        Iic (firstHitTime T.toNNReal (‖x₀‖ + (n : ℝ) + 1) X ω))) ^ p ∂P ≤
        C_sup * (1 + ‖x₀‖ ^ p)) :
    Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p) P ∧
    ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p ∂P ≤
      C_sup * (1 + ‖x₀‖ ^ p) := by
  let S_X : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)
  have hS_X_meas : Measurable S_X := measurable_sSup_norm_image_Iic
    (fun t _ ↦ (hX_adapt t).mono (ℱ.le' t)) (fun ω ↦ (hX_cont ω).continuousOn)
  have hS_X_nn : ∀ ω, 0 ≤ S_X ω := fun ω ↦
    (norm_nonneg (X 0 ω)).trans (norm_le_sSup_image_Iic bot_le (hX_cont ω).continuousOn)
  let S_n : ℕ → Ω → ℝ := fun n ω ↦
    sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic (firstHitTime T.toNNReal (‖x₀‖ + (n : ℝ) + 1) X ω))
  have hS_n_meas : ∀ n, Measurable (S_n n) := fun n ↦ by
    let τ := firstHitTime T.toNNReal (‖x₀‖ + (n : ℝ) + 1) X
    let X_τ : ℝ≥0 → Ω → H := fun u ω ↦ X (min u (τ ω)) ω
    have hτ_le : ∀ ω, τ ω ≤ T.toNNReal := fun ω ↦ firstHitTime_le T.toNNReal _ X ω
    have h1 : ∀ u : ℝ≥0, Measurable (fun ω ↦ ‖X_τ u ω‖) :=
      measurable_stopped_process_norm hX_prog hτ_le (measurable_firstHitTime _ hX_adapt hX_cont)
    have h2 : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X_τ t ω) :=
      fun ω ↦ (hX_cont ω).comp (continuous_id.min continuous_const)
    have h3 := @measurable_runningSup_prod Ω H mΩ _ T hT X_τ h1 h2
    have h4 := h3.comp (measurable_const (a := T).prodMk measurable_id)
    have heq : S_n n = fun ω ↦
        sSup ((fun u : ℝ≥0 ↦ ‖X_τ u ω‖) '' Iic (min T.toNNReal T.toNNReal)) := by
      ext ω; dsimp only [S_n, X_τ]; rw [min_self]; congr 1; ext y; constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv.trans (hτ_le ω), congrArg (fun u ↦ ‖X u ω‖) (min_eq_left (mem_Iic.mp hv))⟩
      · rintro ⟨u, _, rfl⟩; exact ⟨min u (τ ω), mem_Iic.mpr (min_le_right u (τ ω)), rfl⟩
    rw [heq]; exact h4
  have hS_n_nn : ∀ n ω, 0 ≤ S_n n ω := fun n ω ↦ (norm_nonneg (X 0 ω)).trans
    (norm_le_sSup_image_Iic bot_le
      ((hX_cont ω).continuousOn.mono (Iic_subset_Iic.mpr (firstHitTime_le _ _ _ _))))
  have hS_n_mono : ∀ ω, Monotone (fun n ↦ ENNReal.ofReal (S_n n ω ^ p)) := fun ω n m hnm ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hS_n_nn n ω)
      (csSup_le ⟨‖X 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ ?_) hp_pos.le)
    rintro _ ⟨u, hu, rfl⟩
    have hτ_le_τ : firstHitTime T.toNNReal (‖x₀‖ + (n : ℝ) + 1) X ω ≤
        firstHitTime T.toNNReal (‖x₀‖ + (m : ℝ) + 1) X ω := by
      by_contra hlt; push Not at hlt
      have hm_lt_T : firstHitTime T.toNNReal (‖x₀‖ + (m : ℝ) + 1) X ω < T.toNNReal :=
        lt_of_lt_of_le hlt (firstHitTime_le _ _ _ _)
      rcases firstHitTime_mem_of_continuousOn (T := T.toNNReal) (M := ‖x₀‖ + (m : ℝ) + 1)
          (hX_cont ω).continuousOn with ⟨_, hge⟩ | hEq
      · have hlt2 := norm_lt_of_lt_firstHitTime hlt
        have hnm' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
        linarith
      · exact hm_lt_T.ne hEq
    exact norm_le_sSup_image_Iic (hu.trans hτ_le_τ) (hX_cont ω).continuousOn
  have hS_n_sup : ∀ ω, (⨆ n : ℕ, ENNReal.ofReal (S_n n ω ^ p)) = ENNReal.ofReal (S_X ω ^ p) :=
    fun ω ↦ le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hS_n_nn n ω)
      (csSup_le ⟨‖X 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ fun _ ⟨u, hu, heq⟩ ↦ heq ▸
        norm_le_sSup_image_Iic (hu.trans (firstHitTime_le _ _ _ _)) (hX_cont ω).continuousOn)
      hp_pos.le)) (by
        obtain ⟨n, hn⟩ := exists_nat_gt (S_X ω)
        have hτ_eq := firstHitTime_eq_of_sSup_lt (T := T.toNNReal) (M := ‖x₀‖ + (n : ℝ) + 1)
          (hX_cont ω).continuousOn (by linarith [norm_nonneg x₀])
        have heq : S_n n ω = S_X ω := by dsimp only [S_n, S_X]; rw [hτ_eq]
        rw [← heq]; exact le_iSup (fun k ↦ ENNReal.ofReal (S_n k ω ^ p)) n)
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (S_X ω ^ p) ∂P ≤
      ENNReal.ofReal (C_sup * (1 + ‖x₀‖ ^ p)) := by
    simp_rw [← hS_n_sup]
    rw [lintegral_iSup (fun n ↦ ((hS_n_meas n).pow_const p).ennreal_ofReal)
      (fun n m hnm ω ↦ hS_n_mono ω hnm)]
    refine iSup_le fun n ↦ ?_
    have hS_n_int : Integrable (fun ω ↦ S_n n ω ^ p) P :=
      (integrable_const ((‖x₀‖ + (n : ℝ) + 1) ^ p)).mono'
        ((hS_n_meas n).pow_const p).aestronglyMeasurable
        ((norm_le_of_le_firstHitTime_ae hT (R := ‖x₀‖ + (n : ℝ) + 1)
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) hX_cont hX0_ae).mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hS_n_nn n ω) p)]
          exact Real.rpow_le_rpow (hS_n_nn n ω) (csSup_le ⟨‖X 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩
            fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hω u hu) hp_pos.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hS_n_int
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hS_n_nn n ω) p)]
    exact ENNReal.ofReal_le_ofReal (hstopped_bd n)
  have hS_X_int : Integrable (fun ω ↦ S_X ω ^ p) P :=
    ⟨(hS_X_meas.pow_const p).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hS_X_nn ω) p)]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  refine ⟨hS_X_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_sup_pos.le
    (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) p))),
    ofReal_integral_eq_lintegral_ofReal hS_X_int
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hS_X_nn ω) p)]
  exact hlint_le

/-- **Da Prato–Zabczyk Uniform $L^p$ Mild Moment and Factorization Representation Theorem**
(Da Prato & Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge Univ. Press,
2014, Thm. 7.5, DOI `10.1017/CBO9781107295513`; Da Prato, Kwapień & Zabczyk, *Stochastics* 23(1),
1–23, 1987, DOI `10.1080/17442508708833480`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). -/
theorem mildSolution_moment_factorization_of_isSpectralEmbedding [BorelSpace H]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g T p : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hT : 0 < T)
    (hp : max (2 / η₀) (1 / (1 - ϑ)) < p) :
    ∃ C_mom : ℝ, 0 < C_mom ∧ ∃ η ∈ Ioo (1 / p) (η₀ / 2),
      ∀ {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)},
        Measurable (Function.uncurry bDrift) → Measurable (Function.uncurry FDrift) →
        (∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j))) →
        HasLinearGrowth M_g bDrift → HasLinearGrowth M_g FDrift → HasLinearGrowth M_g σ →
        (∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) →
        ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
          {β : ℕ → ℝ≥0 → Ω → ℝ} {x₀ : H} {X : ℝ≥0 → Ω → H},
          IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
            e₀ ϑ bDrift FDrift σ x₀ X →
          (Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p) P ∧
            ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)) ^ p ∂P ≤
              C_mom * (1 + ‖x₀‖ ^ p)) ∧
          ∃ Y : ℝ≥0 → Ω → H,
            Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖bDrift s (X s.toNNReal ω)‖ ^ p) P ∧
            Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖FDrift s (X s.toNNReal ω)‖ ^ p) P ∧
            Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p) P ∧
            (∫ ω, (∫ s in Ioo 0 T, ‖bDrift s (X s.toNNReal ω)‖ ^ p) ∂P ≤
              C_mom * (1 + ‖x₀‖ ^ p)) ∧
            (∫ ω, (∫ s in Ioo 0 T, ‖FDrift s (X s.toNNReal ω)‖ ^ p) ∂P ≤
              C_mom * (1 + ‖x₀‖ ^ p)) ∧
            (∫ ω, (∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p) ∂P ≤
              C_mom * (1 + ‖x₀‖ ^ p)) ∧
            ∀ᵐ ω ∂P,
              AEStronglyMeasurable (fun s : ℝ ↦ bDrift s (X s.toNNReal ω))
                (volume.restrict (Ioo 0 T)) ∧
              IntegrableOn (fun s : ℝ ↦ ‖bDrift s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume ∧
              AEStronglyMeasurable (fun s : ℝ ↦ FDrift s (X s.toNNReal ω))
                (volume.restrict (Ioo 0 T)) ∧
              IntegrableOn (fun s : ℝ ↦ ‖FDrift s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume ∧
              AEStronglyMeasurable (fun s : ℝ ↦ Y s.toNNReal ω) (volume.restrict (Ioo 0 T)) ∧
              IntegrableOn (fun s : ℝ ↦ ‖Y s.toNNReal ω‖ ^ p) (Ioo 0 T) volume ∧
              ∀ t ∈ Icc (0 : ℝ) T,
                X t.toNNReal ω =
                  b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at t x₀ +
                  factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at 1 0
                    (fun s ↦ bDrift s (X s.toNNReal ω)) t +
                  (Real.sin (η * Real.pi) / Real.pi) •
                    factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at η 0
                      (fun s ↦ Y s.toNNReal ω) t +
                  burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ 0
                    (fun s ↦ FDrift s (X s.toNNReal ω)) t := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hemb' := isSpectralEmbedding_iff.mp hemb
  have hgap := hemb'.1; have hev := hgap.nonneg_at
  have hη₀_pos := hgap.2.1; have hη₀_lt1 := hgap.2.2.1; have hM₀_pos := hemb'.2.2.1
  have he₀_bd : ∀ k, ‖e₀ k‖ ≤ M₀ := hemb'.2.2.2.2
  have hp_2η : 2 / η₀ < p := (le_max_left _ _).trans_lt hp
  have hp_1ϑ : 1 / (1 - ϑ) < p := (le_max_right _ _).trans_lt hp
  have hp_gt2 : 2 < p := ((lt_div_iff₀ hη₀_pos).mpr (by linarith)).trans hp_2η
  have hp_ge2 : 2 ≤ p := hp_gt2.le; have hp_gt1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have hinv_lt : 1 / p < η₀ / 2 := by
    rw [div_lt_div_iff₀ hp_pos zero_lt_two]; have := (div_lt_iff₀ hη₀_pos).mp hp_2η; linarith
  let η : ℝ := (1 / p + η₀ / 2) / 2
  have hη_mem : η ∈ Ioo (1 / p) (η₀ / 2) := ⟨by dsimp [η]; linarith, by dsimp [η]; linarith⟩
  have hη_pos : 0 < η := (div_pos zero_lt_one hp_pos).trans hη_mem.1
  obtain ⟨C_bdg, hC_bdg_pos, hfac_stop⟩ :=
    mildConvFactorizationStop_of_isSpectralEmbedding.{u, v} hemb hp_ge2
  let r_exp : ℝ := 1 - (η + η₀ / 2)
  have hr_pos : 0 < r_exp := by dsimp [r_exp]; linarith [hη_mem.2, hη₀_lt1]
  let γ : ℝ := 1 - 2 * η - r_exp
  have hγ_pos : 0 < γ := by dsimp [γ, r_exp]; linarith [hη_mem.2]
  have hsum_ev : Summable (fun k ↦ (ev k) ^ (-r_exp)) :=
    hgap.2.2.2.2 (η + η₀ / 2) ⟨by linarith, by linarith [hη_mem.2]⟩
  let Kr : ℝ := (r_exp / (2 * Real.exp 1)) ^ r_exp
  let C_hs : ℝ := M₀ ^ 2 * Kr * ∑' k, (ev k) ^ (-r_exp)
  have hC_hs_pos : 0 < C_hs := mul_pos (mul_pos (sq_pos_of_pos hM₀_pos)
    (Real.rpow_pos_of_pos (div_pos hr_pos (by positivity)) r_exp))
    (hsum_ev.tsum_pos (fun k ↦ Real.rpow_nonneg (hev k) _) 0
      (Real.rpow_pos_of_pos (hgap.pos_at 0) _))
  have hexp_bound : ∀ {u : ℝ}, 0 < u →
      Summable (fun k ↦ Real.exp (-2 * (ev k + 0) * u)) ∧
      M₀ ^ 2 * (∑' k, Real.exp (-2 * (ev k + 0) * u)) ≤ C_hs * u ^ (-r_exp) := fun {u} hu ↦ by
    have hpt : ∀ k, Real.exp (-2 * (ev k + 0) * u) ≤ (Kr * u ^ (-r_exp)) * (ev k) ^ (-r_exp) :=
      fun k ↦ by
        have hevk := hgap.pos_at k
        have hrp := exp_neg_two_mul_le_rpow hr_pos (mul_pos hevk hu)
        rw [Real.mul_rpow hevk.le hu.le] at hrp
        simpa only [add_zero, mul_assoc] using hrp.trans_eq (by dsimp [Kr]; ring)
    have hsumm := Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hpt (hsum_ev.mul_left _)
    refine ⟨hsumm, ?_⟩
    have hle := mul_le_mul_of_nonneg_left
      (hsumm.tsum_le_tsum hpt (hsum_ev.mul_left _)) (sq_nonneg M₀)
    rw [tsum_mul_left] at hle; exact hle.trans_eq (by dsimp [C_hs]; ring)
  let C_stoch : ℝ := C_bdg * (C_hs * (T ^ γ / γ)) ^ (p / 2); let L_g : ℝ := (2 * M_g) ^ p
  let C_sup : ℝ := gronwallSupConst ϑ M_g T p η C_bdg γ C_hs
  have hC_stoch_pos : 0 < C_stoch := mul_pos hC_bdg_pos (Real.rpow_pos_of_pos
    (mul_pos hC_hs_pos (div_pos (Real.rpow_pos_of_pos hT γ) hγ_pos)) _)
  have hC_sup_pos : 0 < C_sup := gronwallSupConst_pos
  refine ⟨max C_sup (max (T * L_g * (1 + C_sup)) (T * C_stoch * L_g * (1 + C_sup))),
    hC_sup_pos.trans_le (le_max_left _ _), η, hη_mem, ?_⟩
  intro bDrift FDrift σ hb_meas hF_meas hσ_meas hb hF hσ hsymm Ω mΩ ℱ P β x₀ X hX
  obtain ⟨hβ, hX_adapt, hX_cont, I, hI_conv, hmild⟩ := isBurgersWeakMildSolution_iff.mp hX
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hI_cont := (isMildStochasticConv_iff.mp hI_conv).2.1
  have hX_prog : IsStronglyProgressiveOn ℱ T.toNNReal X :=
    isStronglyProgressiveOn_of_continuousOn (fun t _ ↦ hX_adapt t)
      (fun ω ↦ (hX_cont ω).continuousOn)
  have hσ_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal
      (fun s ω ↦ σ (s : ℝ) (X s ω) (e₀ j)) := fun j t ht ↦
    ((hσ_meas j).comp (((NNReal.continuous_coe.comp continuous_subtype_val).measurable.comp
      measurable_fst).prodMk (hX_prog t ht).measurable)).stronglyMeasurable
  have hmild_ae := burgersWeakMildSolution_ae_forall_Icc hemb hϑ hM hT hp_1ϑ hb_meas hF_meas
    hb hF hX_cont hI_cont hmild
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have hX0_ae : ∀ᵐ ω ∂P, X 0 ω = x₀ := hmild_ae.mono fun ω hω ↦ by
    simpa [Real.toNNReal_zero, (isMildStochasticConv_iff.mp hI_conv).2.2.1 ω] using
      hω 0 ⟨le_rfl, hT.le⟩
  obtain ⟨hS_X_int, hS_X_bd⟩ := sup_moment_of_stopped_bound hT hp_pos hC_sup_pos hX_adapt hX_cont
    hX_prog hX0_ae fun n ↦ stopped_moment_gronwall_bound hemb hϑ hM hT hp_gt2 hp_1ϑ hη_mem
      hC_bdg_pos hγ_pos rfl hC_hs_pos hexp_bound hb_meas hF_meas hb hF hσ hsymm hβ hX_adapt hX_cont
      hσ_prog hI_conv hmild_ae (fun {Φ M_Φ} hp_f hs_f hM_f hMi_f hbd_f ↦ by
        obtain ⟨⟨If, Zf, h1, _, h3, h4, h5, h6, h7⟩, _⟩ :=
          hfac_stop hβ hη_mem.1 hη_mem.2 le_rfl hT hp_f hs_f hM_f hMi_f hbd_f
        exact ⟨If, Zf, h1, h3, h4, h5, h6, h7⟩) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let S_X : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T.toNNReal)
  have hS_X_meas : Measurable S_X := measurable_sSup_norm_image_Iic
    (fun t _ ↦ (hX_adapt t).mono (ℱ.le' t)) (fun ω ↦ (hX_cont ω).continuousOn)
  have hS_X_nn : ∀ ω, 0 ≤ S_X ω := fun ω ↦
    (norm_nonneg (X 0 ω)).trans (norm_le_sSup_image_Iic bot_le (hX_cont ω).continuousOn)
  let M_Φ : Ω → ℝ := fun ω ↦ M_g * (1 + S_X ω)
  have hM_Φ_nn : ∀ ω, 0 ≤ M_Φ ω := fun ω ↦ mul_nonneg hM.le (add_nonneg zero_le_one (hS_X_nn ω))
  have hM_Φ_pow_le : ∀ ω, M_Φ ω ^ p ≤ L_g * (1 + S_X ω ^ p) := fun ω ↦ by
    dsimp [M_Φ, L_g]
    rw [Real.mul_rpow hM.le (add_nonneg zero_le_one (hS_X_nn ω)), Real.mul_rpow zero_le_two hM.le]
    have h2 := rpow_add_two_le hp_gt1.le zero_le_one (hS_X_nn ω); rw [Real.one_rpow] at h2
    exact (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hM.le p)).trans_eq (by ring)
  have h1S_int : Integrable (fun ω ↦ 1 + S_X ω ^ p) P := (integrable_const 1).add hS_X_int
  have hM_Φ_int : Integrable (fun ω ↦ M_Φ ω ^ p) P :=
    (h1S_int.const_mul L_g).mono'
      ((measurable_const.mul (measurable_const.add hS_X_meas)).pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_Φ_nn ω) p)]; exact hM_Φ_pow_le ω)
  have hM_Φ_bd_int : ∫ ω, M_Φ ω ^ p ∂P ≤ L_g * (1 + C_sup) * (1 + ‖x₀‖ ^ p) := by
    have h1 := integral_mono hM_Φ_int (h1S_int.const_mul L_g) hM_Φ_pow_le
    rw [integral_const_mul, integral_add (integrable_const 1) hS_X_int, integral_const,
      probReal_univ, one_smul] at h1
    change ∫ ω, S_X ω ^ p ∂P ≤ C_sup * (1 + ‖x₀‖ ^ p) at hS_X_bd
    have hLg_nn : 0 ≤ L_g := Real.rpow_nonneg (by positivity) p
    nlinarith [Real.rpow_nonneg (norm_nonneg x₀) p]
  have hσ_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖σ (s.toNNReal : ℝ) (X s.toNNReal ω)‖ ≤ M_Φ ω :=
    Eventually.of_forall fun ω s hs ↦ by
      rw [Real.coe_toNNReal s hs.1.le]
      exact ((hasLinearGrowth_iff.mp hσ).2 s hs.1 _).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr
          (by rw [hT_coe]; exact hs.2)) (hX_cont ω).continuousOn) 1) hM.le)
  obtain ⟨⟨I_u, Y, hI_u_conv, _, hY_s_meas, hY_ae_int, hY_prod_int, hI_u_fac, hY_bdg⟩, _⟩ :=
    hfac_stop hβ hη_mem.1 hη_mem.2 le_rfl hT hσ_prog
      (fun s ω hs0 _ ↦ hsymm (s : ℝ) hs0 (X s ω)) hM_Φ_nn hM_Φ_int hσ_bd
  have hI_u_stop : IsMildStochasticConv ℱ P β b ev e₀ 0
      (fun s ω ↦ if (s : ℝ) ≤ T then (if s ≤ T.toNNReal then σ (s : ℝ) (X s ω) else 0) else 0)
      I_u := by
    rwa [show (fun (s : ℝ≥0) ω ↦ if (s : ℝ) ≤ T then
        (if s ≤ T.toNNReal then σ (s : ℝ) (X s ω) else 0) else 0) =
        fun (s : ℝ≥0) ω ↦ if (s : ℝ) ≤ T then σ (s : ℝ) (X s ω) else 0 from by
      ext s ω; by_cases hs : (s : ℝ) ≤ T
      · simp [hs, (Real.le_toNNReal_iff_coe_le hT.le).mpr hs]
      · simp [hs]]
  have hI_eq_I_u : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T.toNNReal → I t ω = I_u t ω :=
    isMildStochasticConv_ae_eq_stopped hβ hT (τ := fun _ ↦ T.toNNReal) (fun _ ↦ le_rfl)
      (fun t _ ↦ by
        by_cases h : T.toNNReal ≤ t
        · rw [show {ω : Ω | T.toNNReal ≤ t} = univ from eq_univ_of_forall fun _ ↦ h]
          exact @MeasurableSet.univ Ω (ℱ t)
        · rw [show {ω : Ω | T.toNNReal ≤ t} = ∅ from eq_empty_of_forall_notMem fun _ ↦ h]
          exact @MeasurableSet.empty Ω (ℱ t))
      hI_conv hI_u_stop
  have hdrift_all : ∀ {g : ℝ → H → H}, Measurable (Function.uncurry g) → HasLinearGrowth M_g g →
      Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖g s (X s.toNNReal ω)‖ ^ p) P ∧
      (∫ ω, (∫ s in Ioo 0 T, ‖g s (X s.toNNReal ω)‖ ^ p) ∂P ≤
        T * L_g * (1 + C_sup) * (1 + ‖x₀‖ ^ p)) ∧
      (∀ᵐ ω ∂P,
        AEStronglyMeasurable (fun s : ℝ ↦ g s (X s.toNNReal ω)) (volume.restrict (Ioo 0 T)) ∧
        IntegrableOn (fun s : ℝ ↦ ‖g s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume) :=
    fun {g} hg_m hg ↦ by
    have hg_prod_meas : Measurable (fun q : ℝ × Ω ↦ g q.1 (X q.1.toNNReal q.2)) :=
      hg_m.comp (measurable_fst.prodMk
        (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
          (fun ω ↦ (hX_cont ω).comp continuous_real_toNNReal)
          (fun s ↦ (hX_adapt s.toNNReal).mono (ℱ.le' s.toNNReal))).measurable)
    have hpt_le : ∀ ω, ∀ s ∈ Ioo (0 : ℝ) T, ‖g s (X s.toNNReal ω)‖ ^ p ≤ M_Φ ω ^ p :=
      fun ω s hs ↦ Real.rpow_le_rpow (norm_nonneg _) (((hasLinearGrowth_iff.mp hg).2 s hs.1 _).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (norm_le_sSup_image_Iic
          (Real.toNNReal_le_iff_le_coe.mpr (by rw [hT_coe]; exact hs.2.le))
          (hX_cont ω).continuousOn) 1) hM.le)) hp_pos.le
    have hslice (ω : Ω) : IntegrableOn (fun s ↦ ‖g s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume :=
      (integrableOn_const (C := M_Φ ω ^ p) (by simp)).mono'
        ((hg_prod_meas.comp (measurable_id.prodMk measurable_const)).norm.pow_const p
          |>.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hpt_le ω s hs)
    have hint_ω : Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖g s (X s.toNNReal ω)‖ ^ p) P :=
      (((integrableOn_const (C := (1 : ℝ)) (by simp) |>.mul_prod hM_Φ_int).congr
        (Eventually.of_forall fun _ ↦ one_mul _)).mono'
        (hg_prod_meas.norm.pow_const p).aestronglyMeasurable
        (ae_prod_fst_mem_Ioo.mono fun ⟨s, ω⟩ hs ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hpt_le ω s hs)
        ).swap.integral_prod_left
    refine ⟨hint_ω, ((integral_mono hint_ω (hM_Φ_int.const_mul T) fun ω ↦
      (setIntegral_mono_on (hslice ω) (integrableOn_const (by simp)) measurableSet_Ioo (hpt_le ω))
        |>.trans_eq (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hT.le,
          sub_zero])).trans_eq (integral_const_mul _ _)).trans
        ((mul_le_mul_of_nonneg_left hM_Φ_bd_int hT.le).trans_eq (by ring)),
      Eventually.of_forall fun ω ↦
        ⟨(hg_prod_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
          hslice ω⟩⟩
  obtain ⟨hb_int, hb_bd, hb_ae⟩ := hdrift_all hb_meas hb
  obtain ⟨hF_int, hF_bd, hF_ae⟩ := hdrift_all hF_meas hF
  have hY_int : Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p) P :=
    hY_prod_int.swap.integral_prod_left
  have hY_bd : ∫ ω, (∫ s in Ioo 0 T, ‖Y s.toNNReal ω‖ ^ p) ∂P ≤
      T * C_stoch * L_g * (1 + C_sup) * (1 + ‖x₀‖ ^ p) := by
    rw [← integral_integral_swap hY_prod_int]
    obtain ⟨_, _, _, _, _, hhs_int, _⟩ := integral_singular_semigroup_hilbertSchmidt_le hemb
      ⟨hη_pos, hη_mem.2⟩ le_rfl hT hp_ge2 hσ_prog (fun s ω' hs0 _ ↦ hsymm (s : ℝ) hs0 (X s ω'))
      hM_Φ_nn hM_Φ_int (fun s ω' hs0 hsT ↦ ((hasLinearGrowth_iff.mp hσ).2 (s : ℝ) hs0 _).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (norm_le_sSup_image_Iic
          ((Real.le_toNNReal_iff_coe_le hT.le).mpr hsT) (hX_cont ω').continuousOn) 1) hM.le))
    have hslice_Y : ∀ r ∈ Ioo (0 : ℝ) T,
        (∫ ω, ‖Y r.toNNReal ω‖ ^ p ∂P) ≤ C_stoch * ∫ ω, M_Φ ω ^ p ∂P := fun r hr ↦ by
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le⟩
      obtain ⟨hint_r, hbdg_r⟩ := hY_bdg r hrT
      refine hbdg_r.trans ?_
      dsimp [C_stoch]; rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC_bdg_pos.le
      rw [← integral_const_mul]
      refine integral_mono hint_r (hM_Φ_int.const_mul _) fun ω ↦ ?_
      have hkern_r := integrableOn_rpow_sub_Ioo (α := 1 - γ) (by linarith) hrT.1
      have hdom_s : IntegrableOn (fun s ↦ C_hs * ((r - s) ^ (γ - 1) * M_Φ ω ^ 2))
          (Ioo 0 r) volume := by
        have h := (hkern_r.1.mul_const (M_Φ ω ^ 2)).const_mul C_hs
        rwa [show -(1 - γ) = γ - 1 by ring] at h
      have hstep := setIntegral_mono_on (hhs_int r hrT ω).1 hdom_s measurableSet_Ioo fun s hs ↦
        singular_hs_pointwise_le he₀_bd rfl hC_hs_pos hexp_bound
          (hsymm (s.toNNReal : ℝ) (by simpa [Real.coe_toNNReal s hs.1.le] using hs.1)
            (X s.toNNReal ω)) hs.2 (by
              rw [Real.coe_toNNReal s hs.1.le]
              exact ((hasLinearGrowth_iff.mp hσ).2 s hs.1 _).trans
                (mul_le_mul_of_nonneg_left (add_le_add_right (norm_le_sSup_image_Iic
                  (Real.toNNReal_le_iff_le_coe.mpr (by rw [hT_coe]; exact hs.2.le.trans hrT.2))
                  (hX_cont ω).continuousOn) 1) hM.le))
      rw [integral_const_mul, integral_mul_const] at hstep
      have hval := hkern_r.2
      simp only [show -(1 - γ) = γ - 1 by ring, show 1 - (1 - γ) = γ by ring] at hval
      rw [hval] at hstep
      have hle2 : C_hs * (r ^ γ / γ * M_Φ ω ^ 2) ≤ (C_hs * (T ^ γ / γ)) * M_Φ ω ^ 2 := by
        have := div_le_div_of_nonneg_right (Real.rpow_le_rpow hrT.1 hrT.2 hγ_pos.le) hγ_pos.le
        nlinarith [mul_nonneg hC_hs_pos.le (sq_nonneg (M_Φ ω))]
      have hpow := Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (tsum_nonneg fun _ ↦ sq_nonneg _))
        (hstep.trans hle2) (by positivity : 0 ≤ p / 2)
      rwa [Real.mul_rpow (mul_nonneg hC_hs_pos.le (div_nonneg (Real.rpow_nonneg hT.le γ) hγ_pos.le))
        (sq_nonneg _), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hM_Φ_nn ω),
        show (2 : ℕ) * (p / 2) = p by push_cast; ring] at hpow
    exact ((setIntegral_mono_on hY_prod_int.integral_prod_left (integrableOn_const (by simp))
      measurableSet_Ioo hslice_Y).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hT.le, sub_zero])).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_Φ_bd_int hC_stoch_pos.le)
        hT.le).trans_eq (by ring))
  have h1x_nn : 0 ≤ 1 + ‖x₀‖ ^ p := add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) p)
  refine ⟨⟨hS_X_int, hS_X_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1x_nn)⟩, Y,
    hb_int, hF_int, hY_int,
    hb_bd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h1x_nn),
    hF_bd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h1x_nn),
    hY_bd.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h1x_nn),
    ?_⟩
  filter_upwards [hmild_ae, hI_eq_I_u, hI_u_fac, hb_ae, hF_ae, hY_ae_int] with
    ω hω_mild hω_I hω_fac hω_b hω_F hω_Yint
  refine ⟨hω_b.1, hω_b.2, hω_F.1, hω_F.2, hY_s_meas ω, hω_Yint, fun t ht ↦ ?_⟩
  have h1 := hω_mild t ht
  rw [hω_I t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (by rw [hT_coe]; exact ht.2)),
    hω_fac t ht] at h1; rw [h1]; abel
end MainTheorem
end PaperLib.ProbabilityTheory
