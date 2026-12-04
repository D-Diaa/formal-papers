module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.KernelMoment

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Narrow-Wedge Initial, Drift, and Envelope $L^2$ Bounds

Establishes the uniform-in-`N` weighted $L^2$ bounds for the discrete heat initial propagation
(`narrowWedge_init_sum_le`) and drift Duhamel term (`narrowWedge_drift_sum_le`), and deduces the
uniform Volterra envelope `√r * Q_N(r) ≤ M_Q` via `gronwall_volterra_narrowWedge`
(`narrowWedge_L2_envelope`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff

namespace ProbabilityTheory.MicroscopicLimit

section NarrowWedgeL2Envelope

private lemma isCadlag_restrict_Icc_nw {c d a b : ℝ} (hsub : Icc a b ⊆ Icc c d) (f : ℝ → ℝ)
    (hf : IsCadlag (fun t : Icc c d ↦ f t.1)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  let incl : Icc a b → Icc c d := fun t ↦ ⟨t.1, hsub t.2⟩
  have h_incl : Continuous incl := continuous_subtype_val.subtype_mk _
  exact
    { isRightContinuous := fun u ↦
        (hf.isRightContinuous (incl u)).comp h_incl.continuousWithinAt fun _ hv ↦ hv
      tendsto_nhdsLT := fun u ↦ by
        obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (incl u)
        exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }

/-- Uniform-in-`N` weighted $\ell^2$ bound for the discrete heat initial-layer propagation
`Init_N(x) = ∑' y, p_{N^2 r}(x - y) Z'(0, y)` under exponentially weighted initial $L^2$ moments. -/
lemma narrowWedge_init_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T r β C_init : ℝ} (hα : 0 < α) (hT : 0 < T) (hr : r ∈ Ioc (0 : ℝ) T)
    (hβ : 0 ≤ β) (_hC_init : 0 ≤ C_init) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (hZ0_sum : ∀ᵐ om ∂μ, Summable (fun y : ℤ ↦ Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|))
    (hZ0_int : Integrable (fun om ↦ ((N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2) μ)
    (hZ0_bd : ∫ om, ((N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2 ∂μ ≤ C_init) :
    let Init_N : ℤ → Ω → ℝ := fun x om ↦
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om
    let A_init : ℝ := 4 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) * C_init
    (∀ x : ℤ, AEMeasurable (Init_N x) μ) ∧
      ∑' x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ))) *
          ∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ ≤
        ENNReal.ofReal (A_init * (√r)⁻¹) := by
  intro Init_N A_init
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT.le
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hInit_aem : ∀ x : ℤ, AEMeasurable (Init_N x) μ := fun x ↦ by
    let S_L : ℕ → Ω → ℝ := fun L om ↦ ∑ y ∈ DiscreteHeat.latticeBox L,
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om
    have hS_m : ∀ L : ℕ, Measurable (S_L L) := fun L ↦
      Finset.measurable_sum _ fun y _ ↦ measurable_const.mul
        ((hU.Z'_sm 0 ⟨le_rfl, hTN_nn⟩ y).measurable.mono (𝒢.le 0) le_rfl)
    refine aemeasurable_of_tendsto_metrizable_ae' (fun L ↦ (hS_m L).aemeasurable) ?_
    filter_upwards [hZ0_sum] with om hom
    have hsum : Summable (fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om) := by
      refine Summable.of_norm_bounded hom fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (DiscreteHeat.discreteHeatKernel_le_one _ _ _)).trans
        (le_mul_of_one_le_left (abs_nonneg _)
          (Real.one_le_exp (div_nonneg (mul_nonneg hβ (abs_nonneg _)) hN_pos.le)))
    refine hsum.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun t ↦ ?_)
    refine ⟨t.sup Int.natAbs, fun L hL y hy ↦ DiscreteHeat.mem_latticeBox_of_le ?_⟩
    have h1 : y.natAbs ≤ L := (Finset.le_sup hy).trans hL
    have h2 : (|y| : ℤ) = (y.natAbs : ℤ) := Int.abs_eq_natAbs y
    omega
  refine ⟨hInit_aem, ?_⟩
  let S0 : Ω → ℝ := fun om ↦ (N : ℝ)⁻¹ *
    ∑' y : ℤ, Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|
  have hS0_nn : ∀ om, 0 ≤ S0 om := fun om ↦
    mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (tsum_nonneg fun y ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have hker0 : ∀ w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w ≤
      (N : ℝ)⁻¹ * (2 * √(2 / α) * (√r)⁻¹) := fun w ↦ by
    have h := rescaled_discreteHeatKernel_mul_exp_abs_le hα hr.1 le_rfl hN w
    simp only [zero_mul, zero_div, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one] at h
    calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w
        = (N : ℝ)⁻¹ * ((N : ℝ) * DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w) := by
            field_simp [hN_pos.ne']
      _ ≤ (N : ℝ)⁻¹ * (2 * √(2 / α) * (√r)⁻¹) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hN_pos.le)
  have hInit_pt : ∀ᵐ om ∂μ, ∀ x : ℤ, |Init_N x om| ^ 2 ≤
      (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
        ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om| := by
    filter_upwards [hZ0_sum] with om hom x
    have hsum1 : Summable (fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om) := by
      refine Summable.of_norm_bounded hom fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (DiscreteHeat.discreteHeatKernel_le_one _ _ _)).trans
        (le_mul_of_one_le_left (abs_nonneg _)
          (Real.one_le_exp (div_nonneg (mul_nonneg hβ (abs_nonneg _)) hN_pos.le)))
    have hsum2 : Summable (fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) :=
      hsum1.abs.congr fun y ↦ by
        rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
    have h_abs : |Init_N x om| ≤
        ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om| := by
      have hnt := norm_tsum_le_tsum_norm hsum1.norm
      simp only [Real.norm_eq_abs] at hnt
      refine hnt.trans_eq (tsum_congr fun y ↦ ?_)
      rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
    have h_unif : |Init_N x om| ≤ 2 * √(2 / α) * (√r)⁻¹ * S0 om := by
      refine h_abs.trans ?_
      have hterm : ∀ y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
          |Z' 0 y om| ≤ (2 * √(2 / α) * (√r)⁻¹ * (N : ℝ)⁻¹) *
            (Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) := fun y ↦ by
        calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|
            ≤ ((N : ℝ)⁻¹ * (2 * √(2 / α) * (√r)⁻¹)) * |Z' 0 y om| :=
              mul_le_mul_of_nonneg_right (hker0 (x - y)) (abs_nonneg _)
          _ ≤ ((N : ℝ)⁻¹ * (2 * √(2 / α) * (√r)⁻¹)) *
                (Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) :=
              mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (abs_nonneg _)
                  (Real.one_le_exp (div_nonneg (mul_nonneg hβ (abs_nonneg _)) hN_pos.le)))
                (by positivity)
          _ = _ := by ring
      refine (hsum2.tsum_le_tsum hterm (hom.mul_left _)).trans_eq ?_
      rw [tsum_mul_left]; dsimp only [S0]; ring
    rw [sq]
    exact mul_le_mul h_unif h_abs (abs_nonneg _) (by positivity)
  let w : ℤ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ)))
  have hsq_aem : ∀ x : ℤ, AEMeasurable (fun om ↦ ENNReal.ofReal (|Init_N x om| ^ 2)) μ := fun x ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable (hInit_aem x)).pow_const 2)
  have htsum_swap : ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ =
      ∫⁻ om, ∑' x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ := by
    have haem_w : ∀ x : ℤ, AEMeasurable (fun om ↦ w x * ENNReal.ofReal (|Init_N x om| ^ 2)) μ :=
      fun x ↦ (hsq_aem x).const_mul (w x)
    calc ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ
        = ∑' x : ℤ, ∫⁻ om, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ :=
          tsum_congr fun x ↦ (lintegral_const_mul'' (w x) (hsq_aem x)).symm
      _ = ∫⁻ om, ∑' x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ :=
          (lintegral_tsum haem_w).symm
  rw [htsum_swap]
  have hae_om : ∀ᵐ om ∂μ, ∑' x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ≤
      ENNReal.ofReal (4 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
        (√r)⁻¹ * S0 om ^ 2) := by
    filter_upwards [hZ0_sum, hInit_pt] with om hsum_om hom
    have hx_le : ∀ x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ≤
        ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
          ∑' y : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) :=
      fun x ↦ by
        have hpt := hom x
        have hsum_xy : Summable (fun y : ℤ ↦
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) := by
          refine hsum_om.of_nonneg_of_le
            (fun y ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (abs_nonneg _))
            fun y ↦ ?_
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (DiscreteHeat.discreteHeatKernel_le_one _ _ _)).trans (le_mul_of_one_le_left
              (abs_nonneg _) (Real.one_le_exp (div_nonneg (mul_nonneg hβ (abs_nonneg _))
                hN_pos.le)))
        calc w x * ENNReal.ofReal (|Init_N x om| ^ 2)
            ≤ w x * ENNReal.ofReal ((2 * √(2 / α) * (√r)⁻¹ * S0 om) *
                ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
                  |Z' 0 y om|) :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hpt) zero_le
          _ = ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
                (w x * ENNReal.ofReal (∑' y : ℤ,
                  DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|)) := by
              rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (hS0_nn om))]; ring
          _ = ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
                ∑' y : ℤ, w x * ENNReal.ofReal
                  (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (abs_nonneg _)) hsum_xy,
                ENNReal.tsum_mul_left]
          _ = _ := by
              congr 1; refine tsum_congr fun y ↦ ?_
              dsimp only [w]
              rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hN_pos.le) (Real.exp_pos _).le)]
              congr 1; ring
    calc ∑' x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2)
        ≤ ∑' x : ℤ, ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
            ∑' y : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) :=
          tsum_le_tsum hx_le
      _ = ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
            ∑' y : ℤ, ∑' x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) := by
          rw [ENNReal.tsum_mul_left, tsum_comm]
      _ ≤ ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
            ENNReal.ofReal (2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) * S0 om) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hy_le : ∀ y : ℤ, ∑' x : ℤ,
              ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) ≤
              ENNReal.ofReal (2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                ((N : ℝ)⁻¹ * Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|)) := fun y ↦ by
            have hrew : ∀ x : ℤ,
                ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
                  DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) =
                ENNReal.ofReal (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
                  DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) *
                  ENNReal.ofReal ((N : ℝ)⁻¹ * |Z' 0 y om|) := fun x ↦ by
              rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))]
              congr 1; ring
            simp_rw [hrew, ENNReal.tsum_mul_right]
            have hsum_k : Summable fun x : ℤ ↦ Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) :=
              ((Equiv.subRight y).summable_iff.mpr
                (DiscreteHeat.summable_discreteHeatKernel α ((N : ℝ) ^ 2 * r))).of_nonneg_of_le
                (fun x ↦ mul_nonneg (Real.exp_pos _).le
                  (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
                fun x ↦ mul_le_of_le_one_left (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
                  (Real.exp_le_one_iff.mpr (by
                    rw [div_nonpos_iff]; right
                    exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (abs_nonneg _),
                      hN_pos.le⟩))
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (Real.exp_pos _).le
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)) hsum_k,
              ← ENNReal.ofReal_mul (tsum_nonneg fun x ↦ mul_nonneg (Real.exp_pos _).le
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))]
            refine ENNReal.ofReal_le_ofReal ?_
            have hk_tsum : ∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ≤
                2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                  Real.exp (-β * |(y : ℝ)| / (N : ℝ)) := by
              calc ∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)
                  ≤ 2 * Real.exp (α * β ^ 2 * Real.cosh β * r / 2) *
                      Real.exp (-β * |(y : ℝ)| / (N : ℝ)) :=
                    tsum_discreteHeatKernel_mul_neg_exp_abs_rescaled_le hα hr.1.le hβ hN y
                _ ≤ 2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                      Real.exp (-β * |(y : ℝ)| / (N : ℝ)) := by
                    have hrT : r ≤ T := hr.2
                    have hcb : 0 ≤ Real.cosh β := (Real.cosh_pos β).le
                    gcongr
            have hexp_flip : Real.exp (-β * |(y : ℝ)| / (N : ℝ)) ≤
                Real.exp (β * |(y : ℝ)| / (N : ℝ)) :=
              Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hN_pos.le)
            calc (∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) *
                    ((N : ℝ)⁻¹ * |Z' 0 y om|)
                ≤ (2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                    Real.exp (-β * |(y : ℝ)| / (N : ℝ))) * ((N : ℝ)⁻¹ * |Z' 0 y om|) :=
                  mul_le_mul_of_nonneg_right hk_tsum (by positivity)
              _ ≤ (2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                    Real.exp (β * |(y : ℝ)| / (N : ℝ))) * ((N : ℝ)⁻¹ * |Z' 0 y om|) := by
                  gcongr
              _ = _ := by ring
          refine (tsum_le_tsum hy_le).trans_eq ?_
          have heq_y : ∀ y : ℤ,
              2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                ((N : ℝ)⁻¹ * Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) =
              (2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) * (N : ℝ)⁻¹) *
                (Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) := fun y ↦ by ring
          simp_rw [heq_y]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ by positivity)
              (hsum_om.mul_left _), tsum_mul_left]
          congr 1; dsimp only [S0]; ring
      _ = ENNReal.ofReal (4 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
            (√r)⁻¹ * S0 om ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ∫⁻ om, ∑' x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ
      ≤ ∫⁻ om, ENNReal.ofReal (4 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
          (√r)⁻¹ * S0 om ^ 2) ∂μ := lintegral_mono_ae hae_om
    _ = ENNReal.ofReal (4 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
          (√r)⁻¹ * ∫ om, S0 om ^ 2 ∂μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hZ0_int.const_mul _)
          (.of_forall fun om ↦ by positivity), integral_const_mul]
    _ ≤ ENNReal.ofReal (A_init * (√r)⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc 4 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
              (√r)⁻¹ * ∫ om, S0 om ^ 2 ∂μ
            ≤ 4 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                (√r)⁻¹ * C_init := by
              gcongr
          _ = A_init * (√r)⁻¹ := by dsimp only [A_init]; ring

private lemma intervalIntegrable_tsum_abs_nw {a τ : ℝ} (haτ : a ≤ τ)
    {F : ℤ → ℝ → ℝ} (hF_int : ∀ y : ℤ, IntervalIntegrable (F y) volume a τ)
    (hF_sum : Summable fun y : ℤ ↦ ∫ u in a..τ, |F y u|) :
    IntervalIntegrable (fun u ↦ ∑' y : ℤ, F y u) volume a τ := by
  let ν : Measure ℝ := volume.restrict (Ioc a τ)
  have hν_int : ∀ y : ℤ, Integrable (F y) ν := fun y ↦ (hF_int y).1
  have hν_norm_eq : (fun y : ℤ ↦ ∫ u, ‖F y u‖ ∂ν) = fun y : ℤ ↦ ∫ u in a..τ, |F y u| := by
    ext y; rw [intervalIntegral.integral_of_le haτ]
    exact integral_congr_ae (.of_forall fun _ ↦ Real.norm_eq_abs _)
  have hν_sum : Summable fun y : ℤ ↦ ∫ u, ‖F y u‖ ∂ν := hν_norm_eq.symm ▸ hF_sum
  have hlin : (∑' y : ℤ, ∫⁻ u, ‖F y u‖ₑ ∂ν) ≠ ⊤ := by
    have heq (y : ℤ) : ∫⁻ u, ‖F y u‖ₑ ∂ν = ENNReal.ofReal (∫ u, ‖F y u‖ ∂ν) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hν_int y)).symm
    simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun y ↦ integral_nonneg fun _ ↦ norm_nonneg _) hν_sum]
    exact ENNReal.ofReal_ne_top
  have hlint : ∫⁻ u, (∑' y : ℤ, ‖F y u‖ₑ) ∂ν < ⊤ := by
    rw [lintegral_tsum fun y ↦ (hν_int y).1.eNorm]; exact hlin.lt_top
  have hint_tsum : Integrable (fun u ↦ ∑' y : ℤ, F y u) ν :=
    ⟨AEStronglyMeasurable.tsum fun y ↦ (hν_int y).1,
      lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm) hlint⟩
  exact intervalIntegrable_iff_integrableOn_Ioc_of_le haτ |>.mpr hint_tsum

private lemma integrable_of_bounded_cadlag_ker_nw {α τ C β : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (_hC : 0 ≤ C) (hβ : 0 ≤ β) (x : ℤ) {f : ℝ → ℤ → ℝ}
    (hf_int : ∀ y : ℤ,
      IntervalIntegrable (fun u ↦ DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * f u y)
        volume 0 τ)
    (hf_bd : ∀ u ∈ Icc (0 : ℝ) τ, ∀ y : ℤ, |f u y| ≤ C * Real.exp (β * |(y : ℝ)|)) :
    Summable fun y : ℤ ↦ ∫ u in (0 : ℝ)..τ,
      |DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * f u y| := by
  have hcosh : 0 ≤ Real.cosh β - 1 := sub_nonneg.mpr (Real.one_le_cosh β)
  have hshift_sum : Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|) := by
    have h0 := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α τ β).comp_injective
      (show Function.Injective (fun y : ℤ ↦ x - y) from fun y₁ y₂ h ↦ by dsimp only at h; omega)
    refine Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
      (fun y ↦ ?_) (h0.mul_left (Real.exp (β * |(x : ℝ)|)))
    change DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|) ≤
      Real.exp (β * |(x : ℝ)|) *
        (DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |((x - y : ℤ) : ℝ)|))
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
    have htri : |(y : ℝ)| ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := by
      calc |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by congr 1; push_cast; ring
        _ ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_sub _ _
    nlinarith [hβ]
  let C₁ : ℝ := τ * (Real.exp (α * τ) * C)
  refine Summable.of_nonneg_of_le
    (fun y ↦ intervalIntegral.integral_nonneg hτ fun _ _ ↦ abs_nonneg _) (fun y ↦ ?_)
    (hshift_sum.mul_left C₁)
  have h_u_le : ∀ u ∈ Icc (0 : ℝ) τ,
      |DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * f u y| ≤
        Real.exp (α * τ) * C *
          (DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|)) :=
    fun u hu ↦ by
      have hexp_mono : Real.exp (α * (τ - (τ - u))) ≤ Real.exp (α * τ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hα.le)
      have hk := (discreteHeatKernel_le_exp_mul hα (sub_nonneg.mpr hu.2) (by linarith [hu.1])
        (x - y)).trans (mul_le_mul_of_nonneg_right hexp_mono
          (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
      rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      calc DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * |f u y|
          ≤ (Real.exp (α * τ) * DiscreteHeat.discreteHeatKernel α τ (x - y)) *
              (C * Real.exp (β * |(y : ℝ)|)) :=
            mul_le_mul hk (hf_bd u hu y) (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
        _ = _ := by ring
  calc ∫ u in (0 : ℝ)..τ, |DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * f u y|
      ≤ ∫ _u in (0 : ℝ)..τ, Real.exp (α * τ) * C *
          (DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|)) :=
        intervalIntegral.integral_mono_on hτ (hf_int y).abs intervalIntegrable_const h_u_le
    _ = C₁ * (DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; dsimp only [C₁]; ring

/-- Uniform-in-`N` weighted $\ell^2$ bound for the discrete heat Duhamel drift term
`Drift_N(x) = ∫ u in 0..(N^2 r), ∑' y, p_{N^2 r - u}(x - y) D'(u, y)` in terms of the Volterra
integral $\int_0^r Q_N(s)(r - s)^{-1/2}\,ds$. -/
lemma narrowWedge_drift_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T r β : ℝ} (hα : 0 < α) (hT : 0 < T) (hr : r ∈ Ioc (0 : ℝ) T) (hβ : 0 ≤ β)
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (_hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd_N : ∃ β₀ < β, ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) T, ∀ y : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) y om| ^ 2 ∂μ ≤ B * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ)))
    (hae_duhamel : ∀ᵐ om ∂μ, ∃ Cω : ℝ, 0 ≤ Cω ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
        |Z' τ x om| ≤ Cω * Real.exp ((β / (N : ℝ) + 1) * |(x : ℝ)|) ∧
        |D' τ x om| ≤ Cω * Real.exp ((β / (N : ℝ) + 1) * |(x : ℝ)|) ∧
        |microscopicHeatMartingale α Z' D' τ x om| ≤
          Cω * Real.exp ((β / (N : ℝ) + 1) * |(x : ℝ)|)) ∧
      (∀ a b τ : ℝ, 0 ≤ a → a ≤ τ → τ ≤ b → b ≤ (N : ℝ) ^ 2 * T → ∀ x : ℤ,
        Z' τ x om =
          (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (τ - a) (x - y) * Z' a y om) +
          (∫ u in a..τ, ∑' y : ℤ,
            DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * D' u y om) +
          (microscopicHeatMartingale α Z' D' τ x om -
            microscopicHeatMartingale α Z' D' a x om) +
          ∫ u in a..τ, ∑' y : ℤ,
            (α / 2) * DiscreteHeat.discreteLaplacian
              (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) *
              (microscopicHeatMartingale α Z' D' u y om -
                microscopicHeatMartingale α Z' D' a y om)))
    (hInit_aem : ∀ x : ℤ, AEMeasurable (fun om ↦
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om) μ)
    (hNoise_aem : ∀ x : ℤ, AEMeasurable (fun om ↦
      (microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * r) x om -
        microscopicHeatMartingale α Z' D' 0 x om) +
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * r), ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r - u)) (x - y) *
          (microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' 0 y om)) μ)
    (hQ_aesm : AEStronglyMeasurable (fun s : ℝ ↦ √s * ((N : ℝ)⁻¹ * ∑' y : ℤ,
      Real.exp (-β * |(y : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ))
      (volume.restrict (Ioc 0 T))) :
    let Drift_N : ℤ → Ω → ℝ := fun x om ↦
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * r), ∑' y : ℤ,
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r - u) (x - y) * D' u y om
    let A_drift : ℝ := 2 * C_D ^ 2 * T * √T * Real.exp (α * β ^ 2 * Real.cosh β * T / 2)
    let Q : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑' y : ℤ,
      Real.exp (-β * |(y : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ
    (∀ x : ℤ, AEMeasurable (Drift_N x) μ) ∧
      ∑' x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ))) *
          ∫⁻ om, ENNReal.ofReal (|Drift_N x om| ^ 2) ∂μ ≤
        ENNReal.ofReal (A_drift * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) := by
  intro Drift_N A_drift Q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let τ : ℝ := (N : ℝ) ^ 2 * r
  have hτ_nn : 0 ≤ τ := mul_nonneg (sq_nonneg _) hr.1.le
  have hτ_TN : τ ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hDrift_aem : ∀ x : ℤ, AEMeasurable (Drift_N x) μ := fun x ↦ by
    let Init_N : Ω → ℝ := fun om ↦
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α τ (x - y) * Z' 0 y om
    let Noise_N : Ω → ℝ := fun om ↦
      (microscopicHeatMartingale α Z' D' τ x om -
        microscopicHeatMartingale α Z' D' 0 x om) +
      ∫ u in (0 : ℝ)..τ, ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) *
          (microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' 0 y om)
    have hZτ_m : Measurable (Z' τ x) :=
      (hU.Z'_sm τ ⟨hτ_nn, hτ_TN⟩ x).measurable.mono (𝒢.le τ) le_rfl
    have haem_rhs : AEMeasurable (fun om ↦ Z' τ x om - Init_N om - Noise_N om) μ :=
      (hZτ_m.aemeasurable.sub (hInit_aem x)).sub (hNoise_aem x)
    refine haem_rhs.congr ?_
    filter_upwards [hae_duhamel] with om ⟨_, _, _, hduh⟩
    have hid := hduh 0 τ τ le_rfl hτ_nn le_rfl hτ_TN x
    simp only [sub_zero] at hid
    dsimp only [Drift_N, Init_N, Noise_N, τ] at hid ⊢
    linarith
  refine ⟨hDrift_aem, ?_⟩
  let K_x : ℤ → ℝ → ℤ → ℝ := fun x u y ↦ DiscreteHeat.discreteHeatKernel α (τ - u) (x - y)
  have hK_cont : ∀ (x y : ℤ), ContinuousOn (fun u ↦ K_x x u y) (Icc 0 τ) := fun x y ↦ by
    refine (((DiscreteHeat.continuous_discreteHeatFourier α (x - y)).comp
      ((continuous_const (y := τ)).sub continuous_id)).continuousOn).congr fun u hu ↦ ?_
    simp only [Function.comp_apply, Pi.sub_apply, id_eq, K_x]
    exact DiscreteHeat.discreteHeatKernel_eq_discreteHeatFourier hα (sub_nonneg.mpr hu.2) (x - y)
  have hK_jm : ∀ (x y : ℤ), Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ K_x x p.1.1 y) :=
    fun x y ↦ (continuousOn_iff_continuous_domRestrict.mp (hK_cont x y)).measurable.comp
      measurable_fst
  have hZ_jm : ∀ y : ℤ, Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ Z' p.1.1 y p.2) := fun y ↦
    jointMeasurable_Z'_of_upgraded hU hτ_nn le_rfl hτ_TN y
  let clamp : ℝ → Icc (0 : ℝ) τ := fun u ↦
    ⟨min τ (max 0 u), le_min hτ_nn (le_max_left 0 u), min_le_left τ _⟩
  have hclamp_m : Measurable clamp :=
    ((continuous_const (y := τ)).min ((continuous_const (y := (0 : ℝ))).max
      continuous_id)).subtype_mk _ |>.measurable
  let F : ℤ → ℤ → ℝ × Ω → ℝ≥0∞ := fun x y p ↦
    if p.1 ∈ Ioo (0 : ℝ) τ then
      ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
        (K_x x (clamp p.1).1 y * Z' (clamp p.1).1 y p.2 ^ 2))
    else 0
  have hF_m : ∀ x y : ℤ, Measurable (F x y) := fun x y ↦ by
    refine Measurable.ite (measurableSet_Ioo.preimage measurable_fst) ?_ measurable_const
    have h1 : Measurable (fun p : ℝ × Ω ↦ K_x x (clamp p.1).1 y) :=
      (hK_jm x y).comp (hclamp_m.prodMap measurable_id)
    have h2 : Measurable (fun p : ℝ × Ω ↦ Z' (clamp p.1).1 y p.2 ^ 2) :=
      ((hZ_jm y).comp (hclamp_m.prodMap measurable_id)).pow_const 2
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (h1.mul h2))
  have hDrift_pt : ∀ x : ℤ, ∀ᵐ om ∂μ,
      ENNReal.ofReal (|Drift_N x om| ^ 2) ≤ ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume := by
    intro x
    filter_upwards [hae_duhamel] with om ⟨Cω, hCω, hbd_ω, _⟩
    let β' : ℝ := β / (N : ℝ) + 1
    have hβ' : 0 ≤ β' := by positivity
    have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := Icc_subset_Icc le_rfl hτ_TN
    have hD_int_y : ∀ y : ℤ,
        IntervalIntegrable (fun u ↦ K_x x u y * D' u y om) volume 0 τ := fun y ↦ by
      have hZ_cad_y : IsCadlag (fun t : Icc (0 : ℝ) τ ↦ Z' t.1 y om) :=
        isCadlag_restrict_Icc_nw hsub (fun t ↦ Z' t y om) (hU.Z'_cad om y)
      have hlap_cad : IsCadlag (fun t : Icc (0 : ℝ) τ ↦
          (α / 2) * DiscreteHeat.discreteLaplacian (Z' t.1 · om) y) := by
        have h1 := isCadlag_restrict_Icc_nw hsub (fun t ↦ Z' t (y + 1) om) (hU.Z'_cad om (y + 1))
        have h2 := isCadlag_restrict_Icc_nw hsub (fun t ↦ Z' t (y - 1) om) (hU.Z'_cad om (y - 1))
        have heq : (fun t : Icc (0 : ℝ) τ ↦
            (α / 2) * DiscreteHeat.discreteLaplacian (Z' t.1 · om) y) =
            fun t ↦ (α / 2) * (Z' t.1 (y + 1) om + Z' t.1 (y - 1) om - 2 * Z' t.1 y om) := rfl
        rw [heq]
        exact ((h1.add h2).sub (hZ_cad_y.continuous_comp (continuous_const.mul continuous_id)))
          |>.continuous_comp (continuous_const.mul continuous_id)
      have hlap_int : IntervalIntegrable
          (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y) volume 0 τ :=
        DiscreteHeat.intervalIntegrable_of_isCadlag hlap_cad ⟨le_rfl, hτ_nn⟩ ⟨hτ_nn, le_rfl⟩
      have hsum_int := hU.drift_int om y τ ⟨hτ_nn, hτ_TN⟩
      have hD_int : IntervalIntegrable (fun u ↦ D' u y om) volume 0 τ :=
        (hsum_int.sub hlap_int).congr fun u _ ↦ by ring
      exact hD_int.continuousOn_mul (by rw [uIcc_of_le hτ_nn]; exact hK_cont x y)
    have hZ_int_y : ∀ y : ℤ,
        IntervalIntegrable (fun u ↦ K_x x u y * |Z' u y om|) volume 0 τ := fun y ↦ by
      have hZ_cad_y : IsCadlag (fun t : Icc (0 : ℝ) τ ↦ |Z' t.1 y om|) :=
        (isCadlag_restrict_Icc_nw hsub (fun t ↦ Z' t y om) (hU.Z'_cad om y)).continuous_comp
          continuous_abs
      exact (DiscreteHeat.intervalIntegrable_of_isCadlag hZ_cad_y ⟨le_rfl, hτ_nn⟩
        ⟨hτ_nn, le_rfl⟩).continuousOn_mul (by rw [uIcc_of_le hτ_nn]; exact hK_cont x y)
    have hD_sum : Summable fun y : ℤ ↦ ∫ u in (0 : ℝ)..τ, |K_x x u y * D' u y om| :=
      integrable_of_bounded_cadlag_ker_nw hα hτ_nn hCω hβ' x hD_int_y
        fun u hu y ↦ (hbd_ω u (hsub hu) y).2.1
    have hZ_sum : Summable fun y : ℤ ↦ ∫ u in (0 : ℝ)..τ, |K_x x u y * (|Z' u y om|)| :=
      integrable_of_bounded_cadlag_ker_nw hα hτ_nn hCω hβ' x hZ_int_y
        fun u hu y ↦ by simpa only [abs_abs] using (hbd_ω u (hsub hu) y).1
    have hD_tsum_int : IntervalIntegrable (fun u ↦ ∑' y : ℤ, K_x x u y * D' u y om) volume 0 τ :=
      intervalIntegrable_tsum_abs_nw hτ_nn hD_int_y hD_sum
    have hg_tsum_int :
        IntervalIntegrable (fun u ↦ ∑' y : ℤ, K_x x u y * |Z' u y om|) volume 0 τ :=
      intervalIntegrable_tsum_abs_nw hτ_nn hZ_int_y hZ_sum
    let g : ℝ → ℝ := fun u ↦ ∑' y : ℤ, K_x x u y * |Z' u y om|
    have hpt_u : ∀ u ∈ Icc (0 : ℝ) τ,
        |∑' y : ℤ, K_x x u y * D' u y om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * g u := fun u hu ↦ by
      have huTN := hsub hu
      have hsum_Z : Summable fun y : ℤ ↦ K_x x u y * |Z' u y om| := by
        have hbase :=
          (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α (τ - u) β').comp_injective
            (show Function.Injective (fun y : ℤ ↦ x - y) from
              fun y₁ y₂ h ↦ by dsimp only at h; omega)
        refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg
          (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (abs_nonneg _)) (fun y ↦ ?_)
          (hbase.mul_left (Cω * Real.exp (β' * |(x : ℝ)|)))
        change K_x x u y * |Z' u y om| ≤
          Cω * Real.exp (β' * |(x : ℝ)|) *
            (DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) *
              Real.exp (β' * |((x - y : ℤ) : ℝ)|))
        have htri : |(y : ℝ)| ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := by
          calc |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by congr 1; push_cast; ring
            _ ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_sub _ _
        calc K_x x u y * |Z' u y om|
            ≤ K_x x u y * (Cω * Real.exp (β' * |(y : ℝ)|)) :=
              mul_le_mul_of_nonneg_left (hbd_ω u huTN y).1
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          _ ≤ K_x x u y * (Cω * (Real.exp (β' * |(x : ℝ)|) *
                Real.exp (β' * |((x - y : ℤ) : ℝ)|))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCω)
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [hβ'])
          _ = _ := by dsimp only [K_x]; ring
      have hsum_D : Summable fun y : ℤ ↦ K_x x u y * D' u y om := by
        refine Summable.of_norm_bounded (hsum_Z.mul_left (C_D * ((N : ℝ) ^ 2)⁻¹)) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
        calc K_x x u y * |D' u y om|
            ≤ K_x x u y * (C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' u y om|) :=
              mul_le_mul_of_nonneg_left (hU.D'_bd om y u huTN)
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          _ = _ := by ring
      have hnt := norm_tsum_le_tsum_norm hsum_D.norm
      simp only [Real.norm_eq_abs] at hnt
      refine hnt.trans ?_
      rw [← tsum_mul_left]
      refine hsum_D.abs.tsum_le_tsum (fun y ↦ ?_) (hsum_Z.mul_left _)
      rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      calc K_x x u y * |D' u y om|
          ≤ K_x x u y * (C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' u y om|) :=
            mul_le_mul_of_nonneg_left (hU.D'_bd om y u huTN)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ = _ := by ring
    have hg_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) τ, |g u| ≤ M := by
      have hcosh : 0 ≤ Real.cosh β' - 1 := sub_nonneg.mpr (Real.one_le_cosh β')
      refine ⟨Cω * Real.exp (β' * |(x : ℝ)|) *
          (2 * Real.exp (α * (Real.cosh β' - 1) * τ)), by positivity, fun u hu ↦ ?_⟩
      rw [abs_of_nonneg (tsum_nonneg fun y ↦ mul_nonneg
        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (abs_nonneg _))]
      have hbase :=
        (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α (τ - u) β').comp_injective
          (show Function.Injective (fun y : ℤ ↦ x - y) from
            fun y₁ y₂ h ↦ by dsimp only at h; omega)
      have hterm : ∀ y : ℤ, K_x x u y * |Z' u y om| ≤
          Cω * Real.exp (β' * |(x : ℝ)|) *
            (DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) *
              Real.exp (β' * |((x - y : ℤ) : ℝ)|)) := fun y ↦ by
        have htri : |(y : ℝ)| ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := by
          calc |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by congr 1; push_cast; ring
            _ ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_sub _ _
        calc K_x x u y * |Z' u y om|
            ≤ K_x x u y * (Cω * Real.exp (β' * |(y : ℝ)|)) :=
              mul_le_mul_of_nonneg_left (hbd_ω u (hsub hu) y).1
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          _ ≤ K_x x u y * (Cω * (Real.exp (β' * |(x : ℝ)|) *
                Real.exp (β' * |((x - y : ℤ) : ℝ)|))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCω)
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [hβ'])
          _ = _ := by dsimp only [K_x]; ring
      have hsum_Z : Summable fun y : ℤ ↦ K_x x u y * |Z' u y om| :=
        Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          (abs_nonneg _)) hterm (hbase.mul_left _)
      refine (hsum_Z.tsum_le_tsum hterm (hbase.mul_left _)).trans ?_
      rw [tsum_mul_left, show (∑' y : ℤ,
          DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * Real.exp (β' * |((x - y : ℤ) : ℝ)|)) =
          ∑' z : ℤ, DiscreteHeat.discreteHeatKernel α (τ - u) z * Real.exp (β' * |(z : ℝ)|) from
        (Equiv.subLeft x).tsum_eq fun z ↦ DiscreteHeat.discreteHeatKernel α (τ - u) z *
          Real.exp (β' * |(z : ℝ)|)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (DiscreteHeat.tsum_discreteHeatKernel_mul_exp_abs_le hα (sub_nonneg.mpr hu.2) β').trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith [hu.1]) (mul_nonneg hα.le hcosh))) zero_le_two)
    obtain ⟨M_g, hM_g0, hM_g⟩ := hg_bd
    have hg_sq_int : IntervalIntegrable (fun u ↦ g u ^ 2) volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_nn]
      have hIoc_fin : volume (Ioc (0 : ℝ) τ) ≠ ⊤ := measure_Ioc_lt_top.ne
      refine (integrableOn_const (C := M_g ^ 2) (hs := hIoc_fin)).mono'
        (hg_tsum_int.1.aestronglyMeasurable.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (g u)]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hM_g0, abs_abs]; exact hM_g u ⟨hu.1.le, hu.2⟩)
    have hDrift_abs : |Drift_N x om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * ∫ u in (0 : ℝ)..τ, g u := by
      refine (intervalIntegral.abs_integral_le_integral_abs hτ_nn).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hτ_nn hD_tsum_int.abs
        (hg_tsum_int.const_mul _) hpt_u
    have hDrift_sq : |Drift_N x om| ^ 2 ≤
        (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * ∫ u in (0 : ℝ)..τ, g u ^ 2 := by
      have hsq1 : |Drift_N x om| ^ 2 ≤
          (C_D * ((N : ℝ) ^ 2)⁻¹ * ∫ u in (0 : ℝ)..τ, g u) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hDrift_abs 2
      have hsq2 : (∫ u in (0 : ℝ)..τ, g u) ^ 2 ≤ τ * ∫ u in (0 : ℝ)..τ, g u ^ 2 := by
        simpa only [sub_zero] using
          sq_intervalIntegral_le_sub_mul_integral_sq hτ_nn hg_tsum_int hg_sq_int
      calc |Drift_N x om| ^ 2
          ≤ (C_D * ((N : ℝ) ^ 2)⁻¹) ^ 2 * (∫ u in (0 : ℝ)..τ, g u) ^ 2 := by
              rw [← mul_pow]; exact hsq1
        _ ≤ (C_D * ((N : ℝ) ^ 2)⁻¹) ^ 2 * (τ * ∫ u in (0 : ℝ)..τ, g u ^ 2) :=
              mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
        _ = (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * ∫ u in (0 : ℝ)..τ, g u ^ 2 := by
              dsimp only [τ]; field_simp [hN_ne]
    have hg_sq_pt : ∀ u ∈ Ioo (0 : ℝ) τ,
        ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * g u ^ 2) ≤
          ∑' y : ℤ, F x y (u, om) := fun u hu ↦ by
      have huIcc : u ∈ Icc (0 : ℝ) τ := ⟨hu.1.le, hu.2.le⟩
      have huTN := hsub huIcc
      have hK_nn : ∀ y : ℤ, 0 ≤ K_x x u y := fun y ↦
        DiscreteHeat.discreteHeatKernel_nonneg _ _ _
      have hK_sum : Summable fun y : ℤ ↦ K_x x u y :=
        ((Equiv.subLeft x).summable_iff).mpr
          (DiscreteHeat.summable_discreteHeatKernel α (τ - u))
      have hK_tsum : ∑' y : ℤ, K_x x u y ≤ 1 := by
        rw [show (∑' y : ℤ, K_x x u y) =
            ∑' z : ℤ, DiscreteHeat.discreteHeatKernel α (τ - u) z from
          (Equiv.subLeft x).tsum_eq fun z ↦ DiscreteHeat.discreteHeatKernel α (τ - u) z,
          DiscreteHeat.tsum_discreteHeatKernel hα (sub_nonneg.mpr hu.2.le)]
      have hsum2 : Summable fun y : ℤ ↦ K_x x u y * Z' u y om ^ 2 := by
        have hbase :=
          (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α (τ - u) (2 * β')).comp_injective
            (show Function.Injective (fun y : ℤ ↦ x - y) from
              fun y₁ y₂ h ↦ by dsimp only at h; omega)
        refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hK_nn y) (sq_nonneg _)) (fun y ↦ ?_)
          (hbase.mul_left (Cω ^ 2 * Real.exp (2 * β' * |(x : ℝ)|)))
        change K_x x u y * Z' u y om ^ 2 ≤
          Cω ^ 2 * Real.exp (2 * β' * |(x : ℝ)|) *
            (DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) *
              Real.exp (2 * β' * |((x - y : ℤ) : ℝ)|))
        have htri : |(y : ℝ)| ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := by
          calc |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by congr 1; push_cast; ring
            _ ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_sub _ _
        have hZ2 : Z' u y om ^ 2 ≤ Cω ^ 2 * Real.exp (2 * β' * |(y : ℝ)|) := by
          rw [← sq_abs (Z' u y om)]
          refine (pow_le_pow_left₀ (abs_nonneg _) (hbd_ω u huTN y).1 2).trans_eq ?_
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        calc K_x x u y * Z' u y om ^ 2
            ≤ K_x x u y * (Cω ^ 2 * Real.exp (2 * β' * |(y : ℝ)|)) :=
              mul_le_mul_of_nonneg_left hZ2 (hK_nn y)
          _ ≤ K_x x u y * (Cω ^ 2 * (Real.exp (2 * β' * |(x : ℝ)|) *
                Real.exp (2 * β' * |((x - y : ℤ) : ℝ)|))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
                (hK_nn y)
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [hβ'])
          _ = _ := by dsimp only [K_x]; ring
      have hsum1 : Summable fun y : ℤ ↦ K_x x u y * |Z' u y om| := by
        refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hK_nn y) (abs_nonneg _))
          (fun y ↦ ?_) (hK_sum.add hsum2)
        have h1 : |Z' u y om| ≤ 1 + Z' u y om ^ 2 := by
          nlinarith [sq_nonneg (|Z' u y om| - 1), sq_abs (Z' u y om)]
        calc K_x x u y * |Z' u y om|
            ≤ K_x x u y * (1 + Z' u y om ^ 2) := mul_le_mul_of_nonneg_left h1 (hK_nn y)
          _ = K_x x u y + K_x x u y * Z' u y om ^ 2 := by ring
      have hsq_u : g u ^ 2 ≤ ∑' y : ℤ, K_x x u y * Z' u y om ^ 2 :=
        tsum_mul_abs_sq_le_tsum_mul_sq hK_nn hK_sum hK_tsum hsum1 hsum2
      have hclamp_eq : (clamp u).1 = u := by
        simp [clamp, max_eq_right hu.1.le, min_eq_right hu.2.le]
      have hcoef_nn : 0 ≤ C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) (inv_nonneg.mpr (sq_nonneg _))
      calc ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * g u ^ 2)
          ≤ ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) *
              ∑' y : ℤ, K_x x u y * Z' u y om ^ 2) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq_u hcoef_nn)
        _ = ∑' y : ℤ, ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) *
              (K_x x u y * Z' u y om ^ 2)) := by
            rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
              (fun y ↦ mul_nonneg hcoef_nn (mul_nonneg (hK_nn y) (sq_nonneg _)))
              (hsum2.mul_left _)]
        _ = ∑' y : ℤ, F x y (u, om) := by
            refine tsum_congr fun y ↦ ?_
            have hu' : 0 < u ∧ u < τ := hu
            simp [F, hu', hclamp_eq]
    have hcoef_nn : 0 ≤ C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) (inv_nonneg.mpr (sq_nonneg _))
    calc ENNReal.ofReal (|Drift_N x om| ^ 2)
        ≤ ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * ∫ u in (0 : ℝ)..τ, g u ^ 2) :=
          ENNReal.ofReal_le_ofReal hDrift_sq
      _ = ENNReal.ofReal (∫ u in (0 : ℝ)..τ, (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * g u ^ 2) := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫⁻ u in Ioo (0 : ℝ) τ,
            ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * g u ^ 2) ∂volume := by
          rw [intervalIntegral.integral_of_le hτ_nn, integral_Ioc_eq_integral_Ioo,
            ← ofReal_integral_eq_lintegral_ofReal
              ((hg_sq_int.const_mul _).1.mono_set Ioo_subset_Ioc_self)
              (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦
                mul_nonneg hcoef_nn (sq_nonneg _))]
      _ ≤ ∫⁻ u in Ioo (0 : ℝ) τ, ∑' y : ℤ, F x y (u, om) ∂volume :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hg_sq_pt)
      _ ≤ ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume := setLIntegral_le_lintegral _ _
  let w : ℤ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ)))
  have hsum1 : ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Drift_N x om| ^ 2) ∂μ ≤
      ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ :=
    tsum_le_tsum fun x ↦ mul_le_mul_of_nonneg_left (lintegral_mono_ae (hDrift_pt x)) zero_le
  have hswap : ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ =
      ∫⁻ u, ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ∂volume := by
    have hm_x : ∀ x : ℤ, Measurable (fun om ↦ ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume) :=
      fun x ↦ ((Measurable.tsum fun y ↦ hF_m x y).const_mul (w x)).lintegral_prod_left'
    have hm_tot : Measurable (fun p : Ω × ℝ ↦ ∑' x : ℤ, w x * ∑' y : ℤ, F x y (p.2, p.1)) :=
      Measurable.tsum fun x ↦
        (Measurable.tsum fun y ↦ (hF_m x y).comp measurable_swap).const_mul (w x)
    calc ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ
        = ∑' x : ℤ, ∫⁻ om, ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          refine tsum_congr fun x ↦ ?_
          rw [← lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun om ↦ ?_
          rw [← lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ om, ∑' x : ℤ, ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          rw [← lintegral_tsum fun x ↦ (hm_x x).aemeasurable]
      _ = ∫⁻ om, ∫⁻ u, ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          refine lintegral_congr fun om ↦ ?_
          have hm_u : ∀ x : ℤ, Measurable (fun u ↦ w x * ∑' y : ℤ, F x y (u, om)) := fun x ↦
            measurable_const.mul (Measurable.tsum fun y ↦
              (hF_m x y).comp (measurable_id.prodMk measurable_const))
          rw [← lintegral_tsum fun x ↦ (hm_u x).aemeasurable]
      _ = ∫⁻ u, ∫⁻ om, ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om) ∂μ ∂volume :=
          lintegral_lintegral_swap hm_tot.aemeasurable
      _ = ∫⁻ u, ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ∂volume := by
          refine lintegral_congr fun u ↦ ?_
          have heq_om : (fun om ↦ ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om)) =
              fun om ↦ ∑' y : ℤ, ∑' x : ℤ, w x * F x y (u, om) := by
            ext om
            simp_rw [← ENNReal.tsum_mul_left]
            exact tsum_comm
          have hm_yx : ∀ y x : ℤ, Measurable (fun om ↦ w x * F x y (u, om)) := fun y x ↦
            measurable_const.mul ((hF_m x y).comp (measurable_const.prodMk measurable_id))
          rw [heq_om, lintegral_tsum fun y ↦ (Measurable.tsum fun x ↦ hm_yx y x).aemeasurable]
          refine tsum_congr fun y ↦ ?_
          rw [lintegral_tsum fun x ↦ (hm_yx y x).aemeasurable]
          refine tsum_congr fun x ↦ ?_
          exact lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top
  obtain ⟨β₀, hβ₀_lt, B_N, hB_N_nn, hZ_bd_N'⟩ := hZ_bd_N
  have hsum_diff : Summable fun y : ℤ ↦ Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
    have hc : 0 < (β - β₀) / (N : ℝ) := div_pos (sub_pos.mpr hβ₀_lt) hN_pos
    simpa [neg_div, mul_div_assoc, neg_mul] using
      (summable_exp_neg_abs_int' hc).congr fun y ↦ by congr 1; ring
  have hQ_summ : ∀ s ∈ Icc (0 : ℝ) T, Summable fun y : ℤ ↦
      Real.exp (-β * |(y : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ :=
    fun s hs ↦ by
      refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ sq_nonneg _)) (fun y ↦ ?_) (hsum_diff.mul_left B_N)
      have hbd := hZ_bd_N' s hs y
      simp_rw [sq_abs] at hbd
      have hexp : Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
            (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
          B_N * Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
      exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans_eq hexp
  have hQ_ub : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ Q s ∧
      Q s ≤ B_N * (N : ℝ)⁻¹ * ∑' y : ℤ, Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) :=
    fun s hs ↦ by
      refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (tsum_nonneg fun _ ↦
        mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)), ?_⟩
      have hts := (hQ_summ s hs).tsum_le_tsum (fun y ↦ by
        have hbd := hZ_bd_N' s hs y
        simp_rw [sq_abs] at hbd
        have hexp : Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
              (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
            B_N * Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
        exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans_eq hexp)
        (hsum_diff.mul_left B_N)
      rw [tsum_mul_left] at hts
      exact (mul_le_mul_of_nonneg_left hts (inv_nonneg.mpr hN_pos.le)).trans_eq (by ring)
  have h_u_bd : ∀ u : ℝ,
      ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ≤
        if u ∈ Ioo (0 : ℝ) τ then
          ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
            ENNReal.ofReal (A_drift * Q (u / (N : ℝ) ^ 2) * (√(r - u / (N : ℝ) ^ 2))⁻¹)
        else 0 := fun u ↦ by
    by_cases hu : u ∈ Ioo (0 : ℝ) τ
    · simp only [hu, ↓reduceIte]
      have hclamp_eq : (clamp u).1 = u := by
        simp [clamp, max_eq_right hu.1.le, min_eq_right hu.2.le]
      have hu_s : u / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
        ⟨div_nonneg hu.1.le (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
          (hu.2.le.trans (hτ_TN.trans_eq (mul_comm _ _)))⟩
      have hr'_pos : 0 < r - u / (N : ℝ) ^ 2 := by
        rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hN_pos)]
        exact hu.2.trans_eq (mul_comm _ _)
      have hr'_le : r - u / (N : ℝ) ^ 2 ≤ T :=
        (sub_le_self r (div_nonneg hu.1.le (sq_nonneg _))).trans hr.2
      have h_om : ∀ x y : ℤ, ∫⁻ om, F x y (u, om) ∂μ =
          ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ * K_x x u y) *
            ENNReal.ofReal (∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) :=
        fun x y ↦ by
          have hint_Z : Integrable (fun om ↦ Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2) μ := by
            have hz := hZ_int (u / (N : ℝ) ^ 2) hu_s y
            simpa [sq_abs] using hz
          have hcoef_nn : 0 ≤ C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ :=
            mul_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) (inv_nonneg.mpr (sq_nonneg _))
          have heq_om : (fun om ↦ F x y (u, om)) = fun om ↦
              ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ * K_x x u y) *
                ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2) := by
            ext om
            have hu_eq : (N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2) = u :=
              mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne)
            simp only [F, hu, ↓reduceIte, hclamp_eq, hu_eq]
            rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hcoef_nn
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))]
          rw [heq_om, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal hint_Z (.of_forall fun _ ↦ sq_nonneg _)]
      have hK_tsum : ∀ y : ℤ, ∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * K_x x u y ≤
          2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) * Real.exp (-β * |(y : ℝ)| / (N : ℝ)) :=
        fun y ↦ by
          have hker := tsum_discreteHeatKernel_mul_neg_exp_abs_rescaled_le hα hr'_pos.le hβ hN y
          have heq_τ : (N : ℝ) ^ 2 * (r - u / (N : ℝ) ^ 2) = τ - u := by
            dsimp only [τ]; field_simp [hN_ne]
          simp_rw [K_x, heq_τ] at hker ⊢
          refine hker.trans ?_
          have hcb : 0 ≤ Real.cosh β := (Real.cosh_pos β).le
          gcongr
      have hK_summ : ∀ y : ℤ, Summable fun x : ℤ ↦
          Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * K_x x u y := fun y ↦ by
        have hker_sum : Summable fun x : ℤ ↦
            DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) :=
          ((Equiv.subRight y).summable_iff).mpr
            (DiscreteHeat.summable_discreteHeatKernel α (τ - u))
        refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (Real.exp_pos _).le
          (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)) (fun x ↦ ?_) hker_sum
        exact mul_le_of_le_one_left (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (abs_nonneg _)) hN_pos.le))
      have h1_le_sqrt : 1 ≤ √T * (√(r - u / (N : ℝ) ^ 2))⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hr'_pos)]
        exact Real.sqrt_le_sqrt hr'_le
      have hx_le : ∀ y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ≤
          ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
            ENNReal.ofReal (A_drift * (√(r - u / (N : ℝ) ^ 2))⁻¹) *
            ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) := fun y ↦ by
        simp_rw [h_om]
        have hcoef_nn : 0 ≤ C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ :=
          mul_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) (inv_nonneg.mpr (sq_nonneg _))
        have hrew : ∀ x : ℤ, w x * (ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
              K_x x u y) *
              ENNReal.ofReal (∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ)) =
            ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
              (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * K_x x u y)) *
              ENNReal.ofReal ((N : ℝ)⁻¹ *
                ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) :=
          fun x ↦ by
            dsimp only [w]
            rw [← ENNReal.ofReal_mul (mul_nonneg hcoef_nn
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)),
              ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hN_pos.le) (Real.exp_pos _).le),
              ← ENNReal.ofReal_mul (mul_nonneg hcoef_nn
                (mul_nonneg (Real.exp_pos _).le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)))]
            congr 1; ring
        simp_rw [hrew, ENNReal.tsum_mul_right]
        have hts_x : ∑' x : ℤ, ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
              (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * K_x x u y)) ≤
            ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
              (A_drift * (√(r - u / (N : ℝ) ^ 2))⁻¹) *
              Real.exp (-β * |(y : ℝ)| / (N : ℝ))) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun x ↦ mul_nonneg hcoef_nn (mul_nonneg (Real.exp_pos _).le
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)))
            ((hK_summ y).mul_left _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left]
          calc C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
                ∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * K_x x u y
              ≤ C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
                  (2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                    Real.exp (-β * |(y : ℝ)| / (N : ℝ))) :=
                mul_le_mul_of_nonneg_left (hK_tsum y) hcoef_nn
            _ ≤ C_D ^ 2 * T * ((N : ℝ) ^ 2)⁻¹ *
                  (2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                    Real.exp (-β * |(y : ℝ)| / (N : ℝ))) *
                  (√T * (√(r - u / (N : ℝ) ^ 2))⁻¹) := by
                have h1 := mul_le_mul_of_nonneg_left h1_le_sqrt
                  (by positivity : 0 ≤ C_D ^ 2 * T * ((N : ℝ) ^ 2)⁻¹ *
                    (2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                      Real.exp (-β * |(y : ℝ)| / (N : ℝ))))
                rw [mul_one] at h1
                have hrT : r ≤ T := hr.2
                exact (by gcongr : C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
                    (2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                      Real.exp (-β * |(y : ℝ)| / (N : ℝ))) ≤
                  C_D ^ 2 * T * ((N : ℝ) ^ 2)⁻¹ *
                    (2 * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) *
                      Real.exp (-β * |(y : ℝ)| / (N : ℝ)))).trans h1
            _ = ((N : ℝ) ^ 2)⁻¹ * (A_drift * (√(r - u / (N : ℝ) ^ 2))⁻¹) *
                  Real.exp (-β * |(y : ℝ)| / (N : ℝ)) := by
                dsimp only [A_drift]; ring
        refine (mul_le_mul_of_nonneg_right hts_x zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      refine (tsum_le_tsum hx_le).trans_eq ?_
      rw [ENNReal.tsum_mul_left]
      have hts_y : ∑' y : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
            ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) =
          ENNReal.ofReal (Q (u / (N : ℝ) ^ 2)) := by
        have heq_y : ∀ y : ℤ, (N : ℝ)⁻¹ * Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ =
            (N : ℝ)⁻¹ * (Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) := fun y ↦ mul_assoc _ _ _
        simp_rw [heq_y]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ by positivity)
          ((hQ_summ (u / (N : ℝ) ^ 2) hu_s).mul_left _), tsum_mul_left]
      rw [hts_y, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    · simp only [hu, ↓reduceIte]
      have hnot : ¬(0 < u ∧ u < τ) := hu
      have hzero : ∀ (y x : ℤ), ∫⁻ om, F x y (u, om) ∂μ = 0 := fun y x ↦ by simp [F, hnot]
      simp [hzero]
  refine hsum1.trans (hswap.le.trans ((lintegral_mono h_u_bd).trans ?_))
  have hQ_aesm_Ioo : AEStronglyMeasurable (fun s ↦ Q s * (√(r - s))⁻¹)
      (volume.restrict (Ioo 0 r)) := by
    have hsub : Ioo (0 : ℝ) r ⊆ Ioc 0 T := fun s hs ↦ ⟨hs.1, hs.2.le.trans hr.2⟩
    have h1 : AEStronglyMeasurable (fun s : ℝ ↦ √s * Q s) (volume.restrict (Ioo 0 r)) :=
      hQ_aesm.mono_set hsub
    have h2 : AEStronglyMeasurable (fun s : ℝ ↦ (√s)⁻¹ * (√s * Q s))
        (volume.restrict (Ioo 0 r)) :=
      (Real.continuous_sqrt.measurable.inv.aestronglyMeasurable).mul h1
    have h3 : AEStronglyMeasurable Q (volume.restrict (Ioo 0 r)) := by
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsq : √s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
      field_simp [hsq]
    exact h3.mul ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable.inv
      |>.aestronglyMeasurable)
  let M_Q_bound : ℝ := B_N * (N : ℝ)⁻¹ * ∑' y : ℤ, Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ))
  have hQ_int : IntegrableOn (fun s ↦ Q s * (√(r - s))⁻¹) (Ioo 0 r) volume := by
    refine ((integrableOn_inv_sqrt_sub hr.1.le).const_mul M_Q_bound).mono' hQ_aesm_Ioo ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans hr.2⟩
    have hQ_bd := hQ_ub s hsIcc
    rw [Real.norm_of_nonneg (mul_nonneg hQ_bd.1 (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
    exact mul_le_mul_of_nonneg_right hQ_bd.2 (inv_nonneg.mpr (Real.sqrt_nonneg _))
  let φ : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) r).indicator fun s ↦
    ENNReal.ofReal (A_drift * (Q s * (√(r - s))⁻¹))
  have hφ_aem : AEMeasurable φ volume :=
    (aemeasurable_indicator_iff measurableSet_Ioo).mpr
      ((hQ_aesm_Ioo.const_mul A_drift).aemeasurable.ennreal_ofReal)
  have heq_φ : (fun u : ℝ ↦ if u ∈ Ioo (0 : ℝ) τ then
        ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
          ENNReal.ofReal (A_drift * Q (u / (N : ℝ) ^ 2) * (√(r - u / (N : ℝ) ^ 2))⁻¹)
      else 0) = fun u ↦ ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * φ (u / (N : ℝ) ^ 2) := by
    ext u
    have hmem : u ∈ Ioo (0 : ℝ) τ ↔ u / (N : ℝ) ^ 2 ∈ Ioo (0 : ℝ) r := by
      simp only [mem_Ioo, τ, div_pos_iff_of_pos_right (sq_pos_of_pos hN_pos),
        div_lt_iff₀ (sq_pos_of_pos hN_pos), mul_comm r ((N : ℝ) ^ 2)]
    by_cases hu : u ∈ Ioo (0 : ℝ) τ
    · simp only [hu, ↓reduceIte, φ, Set.indicator_of_mem (hmem.mp hu), mul_assoc]
    · simp only [hu, ↓reduceIte, φ, Set.indicator_of_notMem (hmem.not.mp hu), mul_zero]
  rw [heq_φ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hc_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hsmul : volume = ENNReal.ofReal ((N : ℝ) ^ 2) •
      Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume := by
    simpa [abs_of_pos hc_pos] using (Real.smul_map_volume_mul_left hc_pos.ne').symm
  have hac_div : Measure.map (fun u : ℝ ↦ ((N : ℝ) ^ 2)⁻¹ * u) volume ≪ volume := by
    rw [Real.map_volume_mul_left (inv_ne_zero hc_pos.ne')]
    exact Measure.smul_absolutelyContinuous
  have hm_div : AEMeasurable (fun u ↦ φ (u / (N : ℝ) ^ 2)) volume := by
    have hqmp : MeasureTheory.QuasiMeasurePreserving
        (fun u : ℝ ↦ ((N : ℝ) ^ 2)⁻¹ * u) volume volume :=
      ⟨(measurable_const.mul measurable_id).aemeasurable, hac_div⟩
    convert hφ_aem.comp_quasiMeasurePreserving hqmp using 1
    ext u; simp [div_eq_inv_mul]
  have hmap_aem : AEMeasurable (fun u ↦ φ (u / (N : ℝ) ^ 2))
      (Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume) := by
    have hac_mul : Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume ≪ volume := by
      rw [Real.map_volume_mul_left hc_pos.ne']
      exact Measure.smul_absolutelyContinuous
    exact hm_div.mono_ac hac_mul
  refine le_of_eq ?_
  calc ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * ∫⁻ u, φ (u / (N : ℝ) ^ 2) ∂volume
      = ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * ∫⁻ u, φ (u / (N : ℝ) ^ 2) ∂(ENNReal.ofReal ((N : ℝ) ^ 2) •
          Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume) := by rw [← hsmul]
    _ = ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * (ENNReal.ofReal ((N : ℝ) ^ 2) *
          ∫⁻ u, φ (u / (N : ℝ) ^ 2) ∂(Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume)) := by
        rw [lintegral_smul_measure]; simp only [smul_eq_mul]
    _ = (ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * ENNReal.ofReal ((N : ℝ) ^ 2)) *
          ∫⁻ s, φ (((N : ℝ) ^ 2 * s) / (N : ℝ) ^ 2) ∂volume := by
        rw [mul_assoc, lintegral_map' hmap_aem (measurable_const.mul measurable_id).aemeasurable]
    _ = ∫⁻ s, φ s ∂volume := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
          ENNReal.ofReal_one, one_mul]
        refine lintegral_congr fun s ↦ ?_
        rw [mul_div_cancel_left₀ _ hc_pos.ne']
    _ = ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (A_drift * (Q s * (√(r - s))⁻¹)) ∂volume :=
        lintegral_indicator measurableSet_Ioo _
    _ = ENNReal.ofReal (A_drift * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) := by
        have hA_nn : 0 ≤ A_drift := by dsimp only [A_drift]; positivity
        rw [← ofReal_integral_eq_lintegral_ofReal (hQ_int.const_mul A_drift) ?_,
          integral_const_mul]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact mul_nonneg hA_nn (mul_nonneg (hQ_ub s ⟨hs.1.le, hs.2.le.trans hr.2⟩).1
          (inv_nonneg.mpr (Real.sqrt_nonneg _)))

/-- Auxiliary version of `narrowWedge_L2_envelope` taking an explicit `p = 1` parabolic moment
bound `(κ₁, C₁, hMom₁)` and returning the envelope constant `M_Q` at exponent `β = 2 * κ₁ + 1`. -/
theorem narrowWedge_L2_envelope_of_mom {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    {κ₁ C₁ : ℝ} (hκ₁ : 0 ≤ κ₁) (hC₁ : 0 ≤ C₁)
    (hMom₁ : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * t) x om| ^ (2 * 1)) (P N) ∧
      ∫ om, |Z N ((N : ℝ) ^ 2 * t) x om| ^ (2 * 1) ∂P N ≤
        C₁ * ((t + ((N : ℝ) ^ 2)⁻¹) ^ 1)⁻¹ *
          Real.exp (2 * ((1 : ℕ) : ℝ) * κ₁ * |(x : ℝ)| / (N : ℝ)))
    (hInit : HasMicroscopicNarrowWedgeInit P Z) :
    ∃ (M_Q : ℝ), 0 ≤ M_Q ∧ ∀ᶠ N : ℕ in atTop,
      (1 ≤ N ∧ ∀ r ∈ Ioc (0 : ℝ) T, ∀ x : ℤ,
        Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * r) x om| ^ 2) (P N)) ∧
      ∀ r ∈ Ioc (0 : ℝ) T, √r * ((N : ℝ)⁻¹ * ∑' x : ℤ,
        Real.exp (-(2 * κ₁ + 1) * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N) ≤ M_Q := by
  let β : ℝ := 2 * κ₁ + 1
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  obtain ⟨C_init, hC_init, hInit_β⟩ := hInit.weighted_moments β hβ_pos 1 le_rfl
  obtain ⟨C_D, C_xi, C_E, R, hCD, _hCxi, hCE, hUp⟩ :=
    eventually_exists_upgraded_microscopicHeat hT hSemi
  let A_init : ℝ := 4 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh β * T / 2) * C_init
  let A_drift : ℝ := 2 * C_D ^ 2 * T * √T * Real.exp (α * β ^ 2 * Real.cosh β * T / 2)
  let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
  let A_noise : ℝ := C_cov * 2 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh (2 * β) * T)
  let B_vol : ℝ := 3 * A_init
  let A_vol : ℝ := 3 * (A_drift + A_noise)
  let M_Q : ℝ := B_vol * (1 + Real.pi * A_vol * √T) *
    Real.exp (2 * (Real.pi * A_vol ^ 2 * √T) * √T)
  have hA_init : 0 ≤ A_init := by dsimp only [A_init]; positivity
  have hA_drift : 0 ≤ A_drift := by dsimp only [A_drift]; positivity
  have hC_cov : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
  have hA_noise : 0 ≤ A_noise := by dsimp only [A_noise]; positivity
  have hB_vol : 0 ≤ B_vol := by dsimp only [B_vol]; positivity
  have hA_vol : 0 ≤ A_vol := by dsimp only [A_vol]; positivity
  refine ⟨M_Q, by dsimp only [M_Q]; positivity, ?_⟩
  filter_upwards [hMom₁, hInit_β, hUp] with N hMomN hInitN hUpN
  rcases hMomN with hMomN
  rcases hInitN with ⟨hZ0_sum, hZ0_int, hZ0_bd⟩
  rcases hUpN with ⟨hN, Good, Z', D', E', hU⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT.le
  have hZ_eq_N : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Z' ((N : ℝ) ^ 2 * s) x =ᵐ[P N] Z N ((N : ℝ) ^ 2 * s) x := fun s _ x ↦ by
    filter_upwards [ae_iff.mpr hU.good_null] with om hom
    exact hU.Z'_eq _ _ om (by simpa using hom)
  have hZ_int_Z' : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) (P N) := fun s hs x ↦ by
    have h0 : Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ 2) (P N) := by
      simpa only [mul_one, Nat.cast_one] using (hMomN s hs x).1
    exact h0.congr ((hZ_eq_N s hs x).symm.fun_comp (fun v ↦ |v| ^ 2))
  have hZ_bd_Z' : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N ≤
        C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) := fun s hs x ↦ by
    have heq : ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N =
        ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂P N :=
      integral_congr_ae ((hZ_eq_N s hs x).fun_comp (fun v ↦ |v| ^ 2))
    rw [heq]
    simpa only [pow_one, mul_one, Nat.cast_one] using (hMomN s hs x).2
  have hZ_bd_exp_pt : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) y om| ^ 2 ∂P N ≤
        (C₁ * (N : ℝ) ^ 2) * Real.exp (2 * κ₁ * |(y : ℝ)| / (N : ℝ)) := fun s hs y ↦ by
    have hs_inv : (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ ≤ (N : ℝ) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀
        (add_pos_of_nonneg_of_pos hs.1 (inv_pos.mpr (sq_pos_of_pos hN_pos)))]
      have h0 : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
      nlinarith [hs.1, sq_nonneg (N : ℝ)]
    exact (hZ_bd_Z' s hs y).trans (by gcongr)
  have hZ_bd_exp : ∃ β₀ < β, ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) T, ∀ y : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) y om| ^ 2 ∂P N ≤ B * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ)) := by
    refine ⟨2 * κ₁, ?_, C₁ * (N : ℝ) ^ 2, by positivity, hZ_bd_exp_pt⟩
    dsimp only [β]; linarith
  have hZ_bd_TN : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
      Integrable (fun om ↦ |Z' τ y om| ^ 2) (P N) ∧
      ∫ om, |Z' τ y om| ^ 2 ∂P N ≤ (C₁ * (N : ℝ) ^ 2) *
        Real.exp (2 * (β / (N : ℝ)) * |(y : ℝ)|) := fun τ hτ y ↦ by
    have hs : τ / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
      ⟨div_nonneg hτ.1 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
        (hτ.2.trans_eq (mul_comm _ _))⟩
    have heq_τ : (N : ℝ) ^ 2 * (τ / (N : ℝ) ^ 2) = τ :=
      mul_div_cancel₀ _ (pow_ne_zero 2 hN_pos.ne')
    refine ⟨by simpa [heq_τ] using hZ_int_Z' _ hs y, ?_⟩
    have hbd := hZ_bd_exp_pt _ hs y
    rw [heq_τ] at hbd
    refine hbd.trans ?_
    have hexp : 2 * κ₁ * |(y : ℝ)| / (N : ℝ) ≤ 2 * (β / (N : ℝ)) * |(y : ℝ)| := by
      have hdiv : 2 * κ₁ ≤ 2 * β := by dsimp only [β]; linarith
      calc 2 * κ₁ * |(y : ℝ)| / (N : ℝ) = (2 * κ₁ / (N : ℝ)) * |(y : ℝ)| := by ring
        _ ≤ (2 * β / (N : ℝ)) * |(y : ℝ)| := by gcongr
        _ = 2 * (β / (N : ℝ)) * |(y : ℝ)| := by ring
    gcongr
  have hae_duhamel := exists_ae_exp_growth_and_duhamel_of_upgraded hα hT hN hCD hCE
    hU (by positivity) (div_nonneg hβ_pos.le hN_pos.le)
    (fun τ hτ y ↦ (hZ_bd_TN τ hτ y).1) (fun τ hτ y ↦ (hZ_bd_TN τ hτ y).2)
  have hZ0_sum' : ∀ᵐ om ∂P N,
      Summable (fun y : ℤ ↦ Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) := by
    filter_upwards [hZ0_sum, ae_iff.mpr hU.good_null] with om hom hgood
    exact hom.congr fun y ↦ by rw [hU.Z'_eq 0 y om (by simpa using hgood)]
  have hZ0_int' : Integrable (fun om ↦ ((N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2) (P N) := by
    have h0 : Integrable (fun om ↦ ((N : ℝ)⁻¹ *
        ∑' y : ℤ, Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z N 0 y om|) ^ 2) (P N) := by
      simpa only [mul_one, Nat.cast_one] using hZ0_int
    refine h0.congr ?_
    filter_upwards [ae_iff.mpr hU.good_null] with om hgood
    congr 2; exact tsum_congr fun y ↦ by rw [hU.Z'_eq 0 y om (by simpa using hgood)]
  have hZ0_bd' : ∫ om, ((N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2 ∂P N ≤ C_init := by
    have heq : ∫ om, ((N : ℝ)⁻¹ *
        ∑' y : ℤ, Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2 ∂P N =
        ∫ om, ((N : ℝ)⁻¹ *
        ∑' y : ℤ, Real.exp (β * |(y : ℝ)| / (N : ℝ)) * |Z N 0 y om|) ^ 2 ∂P N := by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hU.good_null] with om hgood
      congr 2; exact tsum_congr fun y ↦ by rw [hU.Z'_eq 0 y om (by simpa using hgood)]
    rw [heq]; simpa only [pow_one, mul_one, Nat.cast_one] using hZ0_bd
  have hQ_props := narrowWedge_Q_props hT hN hU hκ₁ hC₁ hZ_int_Z' hZ_bd_Z'
  have hQ_summ := hQ_props.1
  have hQ_ub := hQ_props.2.1
  have hQ_aesm := hQ_props.2.2
  let Q : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑' x : ℤ,
    Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂P N
  have hQ_eq : ∀ s ∈ Icc (0 : ℝ) T, Q s = (N : ℝ)⁻¹ * ∑' x : ℤ,
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z N ((N : ℝ) ^ 2 * s) x om ^ 2 ∂P N :=
    fun s hs ↦ by
      dsimp only [Q]
      congr 1; refine tsum_congr fun x ↦ ?_; congr 1
      exact integral_congr_ae ((hZ_eq_N s hs x).fun_comp (fun v ↦ v ^ 2))
  have hvolterra : ∀ r ∈ Ioc (0 : ℝ) T,
      √r * Q r ≤ B_vol + A_vol * √r * ∫ s in Ioo (0 : ℝ) r,
        (√s * Q s) * (√((r - s) * s))⁻¹ := fun r hr ↦ by
    have hrIcc : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2⟩
    have hinit := narrowWedge_init_sum_le hα hT hr hβ_pos.le hC_init hN hU hZ0_sum' hZ0_int' hZ0_bd'
    have hnoise := narrowWedge_noise_sum_le hα hT hr hβ_pos.le hN hCE hU hZ_int_Z' hZ_bd_exp
      (hae_duhamel.mono fun om ⟨Cω, hCω, hbd, _⟩ ↦
        ⟨Cω, hCω, fun τ hτ y ↦ (hbd τ hτ y).2.2⟩)
      hQ_aesm
    have hdrift := narrowWedge_drift_sum_le hα hT hr hβ_pos.le hN hCD hU hZ_int_Z' hZ_bd_exp
      hae_duhamel hinit.1 hnoise.1 hQ_aesm
    let Init_N : ℤ → Ω N → ℝ := fun x om ↦
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om
    let Drift_N : ℤ → Ω N → ℝ := fun x om ↦
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * r), ∑' y : ℤ,
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r - u) (x - y) * D' u y om
    let Noise_N : ℤ → Ω N → ℝ := fun x om ↦
      (microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * r) x om -
        microscopicHeatMartingale α Z' D' 0 x om) +
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * r), ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r - u)) (x - y) *
          (microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' 0 y om)
    let w : ℤ → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ)))
    have hZ_sum_tri : ∀ x : ℤ, ∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * r) x om ^ 2) ∂P N ≤
        3 * (∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂P N +
          ∫⁻ om, ENNReal.ofReal (|Drift_N x om| ^ 2) ∂P N +
          ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂P N) := fun x ↦ by
      have hae_pt : ∀ᵐ om ∂P N, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * r) x om ^ 2) ≤
          ENNReal.ofReal (3 * |Init_N x om| ^ 2) + ENNReal.ofReal (3 * |Drift_N x om| ^ 2) +
            ENNReal.ofReal (3 * |Noise_N x om| ^ 2) := by
        filter_upwards [hae_duhamel] with om ⟨_, _, _, hduh⟩
        have hid := hduh 0 ((N : ℝ) ^ 2 * r) ((N : ℝ) ^ 2 * r) le_rfl
          (mul_nonneg (sq_nonneg _) hr.1.le) le_rfl
          (mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)) x
        simp only [sub_zero] at hid
        have htri : Z' ((N : ℝ) ^ 2 * r) x om ^ 2 ≤
            3 * (|Init_N x om| ^ 2 + |Drift_N x om| ^ 2 + |Noise_N x om| ^ 2) := by
          have heq : Z' ((N : ℝ) ^ 2 * r) x om = Init_N x om + Drift_N x om + Noise_N x om := by
            dsimp only [Init_N, Drift_N, Noise_N]; linarith
          rw [heq]
          exact (sq_add_three_le _ _ _).trans_eq (by simp_rw [sq_abs])
        calc ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * r) x om ^ 2)
            ≤ ENNReal.ofReal (3 * |Init_N x om| ^ 2 + 3 * |Drift_N x om| ^ 2 +
                3 * |Noise_N x om| ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal (3 * |Init_N x om| ^ 2) + ENNReal.ofReal (3 * |Drift_N x om| ^ 2) +
                ENNReal.ofReal (3 * |Noise_N x om| ^ 2) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (lintegral_mono_ae hae_pt).trans_eq ?_
      have h1m0 : AEMeasurable (fun om ↦ ENNReal.ofReal (|Init_N x om| ^ 2)) (P N) :=
        ((continuous_abs.measurable.comp_aemeasurable (hinit.1 x)).pow_const 2).ennreal_ofReal
      have h2m0 : AEMeasurable (fun om ↦ ENNReal.ofReal (|Drift_N x om| ^ 2)) (P N) :=
        ((continuous_abs.measurable.comp_aemeasurable (hdrift.1 x)).pow_const 2).ennreal_ofReal
      have h3m0 : AEMeasurable (fun om ↦ ENNReal.ofReal (|Noise_N x om| ^ 2)) (P N) :=
        ((continuous_abs.measurable.comp_aemeasurable (hnoise.1 x)).pow_const 2).ennreal_ofReal
      have h1m : AEMeasurable (fun om ↦ 3 * ENNReal.ofReal (|Init_N x om| ^ 2)) (P N) :=
        h1m0.const_mul 3
      have h2m : AEMeasurable (fun om ↦ 3 * ENNReal.ofReal (|Drift_N x om| ^ 2)) (P N) :=
        h2m0.const_mul 3
      have h12m : AEMeasurable (fun om ↦ 3 * ENNReal.ofReal (|Init_N x om| ^ 2) +
          3 * ENNReal.ofReal (|Drift_N x om| ^ 2)) (P N) := h1m.add h2m
      have hrew : ∀ (f : Ω N → ℝ) (om : Ω N), ENNReal.ofReal (3 * |f om| ^ 2) =
          3 * ENNReal.ofReal (|f om| ^ 2) := fun f om ↦ by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      simp_rw [hrew]
      rw [lintegral_add_left' h12m _, lintegral_add_left' h1m _,
        lintegral_const_mul'' 3 h1m0, lintegral_const_mul'' 3 h2m0, lintegral_const_mul'' 3 h3m0]
      ring
    have hQ_enn : ENNReal.ofReal (Q r) =
        ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * r) x om ^ 2) ∂P N := by
      have hrew : ∀ x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * r) x om ^ 2) ∂P N =
          ENNReal.ofReal ((N : ℝ)⁻¹ * (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
            ∫ om, Z' ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N)) := fun x ↦ by
        have hint := hZ_int_Z' r hrIcc x
        simp_rw [sq_abs] at hint
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
        dsimp only [w]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      simp_rw [hrew]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (inv_nonneg.mpr hN_pos.le)
          (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)))
        ((hQ_summ r hrIcc).mul_left _), tsum_mul_left]
    have hI_nn : 0 ≤ ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹ :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (hQ_ub s ⟨hs.1.le, hs.2.le.trans hr.2⟩).1 (by positivity)
    have hQ_le_enn : ENNReal.ofReal (Q r) ≤
        ENNReal.ofReal (3 * A_init * (√r)⁻¹ +
          3 * (A_drift + A_noise) * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) := by
      rw [hQ_enn]
      calc ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * r) x om ^ 2) ∂P N
          ≤ ∑' x : ℤ, (3 * (w x * ∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂P N) +
              3 * (w x * ∫⁻ om, ENNReal.ofReal (|Drift_N x om| ^ 2) ∂P N) +
              3 * (w x * ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂P N)) :=
            tsum_le_tsum fun x ↦ (mul_le_mul_of_nonneg_left (hZ_sum_tri x) zero_le).trans_eq
              (by ring)
        _ = 3 * (∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂P N) +
              3 * (∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Drift_N x om| ^ 2) ∂P N) +
              3 * (∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂P N) := by
            simp_rw [tsum_add, ← ENNReal.tsum_mul_left]
        _ ≤ 3 * ENNReal.ofReal (A_init * (√r)⁻¹) +
              3 * ENNReal.ofReal (A_drift * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) +
              3 * ENNReal.ofReal (A_noise * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hinit.2 zero_le)
              (mul_le_mul_of_nonneg_left hdrift.2 zero_le))
              (mul_le_mul_of_nonneg_left hnoise.2 zero_le)
        _ = ENNReal.ofReal (3 * A_init * (√r)⁻¹ +
              3 * (A_drift + A_noise) * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) := by
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 from by simp,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hQ_le : Q r ≤ 3 * A_init * (√r)⁻¹ +
        3 * (A_drift + A_noise) * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hQ_le_enn
    have hcongr_int : ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹ =
        ∫ s in Ioo (0 : ℝ) r, (√s * Q s) * (√((r - s) * s))⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [Real.sqrt_mul (sub_nonneg.mpr hs.2.le), mul_inv]
      have hsq : √s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
      field_simp [hsq]
    have hmul_r := mul_le_mul_of_nonneg_left hQ_le (Real.sqrt_nonneg r)
    rw [mul_add] at hmul_r
    conv_rhs at hmul_r =>
      rw [← mul_assoc, mul_comm (√r) (3 * A_init), mul_assoc (3 * A_init),
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hr.1).ne', mul_one, hcongr_int]
    exact hmul_r.trans_eq (by dsimp only [B_vol, A_vol]; ring)
  let M_N : ℝ := √T * (C₁ * (N : ℝ) * ∑' x : ℤ, Real.exp (-|(x : ℝ)| / (N : ℝ)))
  have hgron := gronwall_volterra_narrowWedge (T := T) (B := B_vol) (A := A_vol) (M := M_N)
    hB_vol hA_vol hQ_aesm (fun s hs ↦ mul_nonneg (Real.sqrt_nonneg _)
      (hQ_ub s ⟨hs.1.le, hs.2⟩).1)
    (fun s hs ↦ mul_le_mul (Real.sqrt_le_sqrt hs.2) (hQ_ub s ⟨hs.1.le, hs.2⟩).2
      (hQ_ub s ⟨hs.1.le, hs.2⟩).1 (Real.sqrt_nonneg T))
    hvolterra
  exact ⟨⟨hN, fun r hr x ↦ by
    simpa only [mul_one, Nat.cast_one] using (hMomN r ⟨hr.1.le, hr.2⟩ x).1⟩, fun r hr ↦ by
    rw [← hQ_eq r ⟨hr.1.le, hr.2⟩]
    exact (hgron r hr).trans (by
      dsimp only [M_Q]
      have hsq : √r ≤ √T := Real.sqrt_le_sqrt hr.2
      gcongr)⟩

/-- Uniform-in-`N` narrow-wedge Volterra $L^2$ envelope: if $Z^N$ satisfies the narrow-wedge
parabolic moment bound (with $N$-dependent constant at fixed scale) and exponentially weighted
initial $L^2$ moment bound `C_init`, then $\sup_{r \in (0, T]} \sqrt{r}\,Q_N(r) \le M_Q$
eventually uniformly in `N`. -/
theorem narrowWedge_L2_envelope {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z) :
    ∃ (β M_Q : ℝ), 0 < β ∧ 0 ≤ M_Q ∧ ∀ᶠ N : ℕ in atTop,
      (1 ≤ N ∧ ∀ r ∈ Ioc (0 : ℝ) T, ∀ x : ℤ,
        Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * r) x om| ^ 2) (P N)) ∧
      ∀ r ∈ Ioc (0 : ℝ) T, √r * ((N : ℝ)⁻¹ * ∑' x : ℤ,
        Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z N ((N : ℝ) ^ 2 * r) x om ^ 2 ∂P N) ≤
          M_Q := by
  obtain ⟨κ₁, hκ₁, C₁, hC₁, hMom₁⟩ := hMom 1 le_rfl
  obtain ⟨M_Q, hMQ, hEv⟩ := narrowWedge_L2_envelope_of_mom hα hT hSemi hκ₁ hC₁ hMom₁ hInit
  exact ⟨2 * κ₁ + 1, M_Q, by linarith, hMQ, hEv⟩

end NarrowWedgeL2Envelope

/-- `microscopicDriftPairing` reverses sign under negation of the test function. -/
@[simp] lemma microscopicDriftPairing_neg_test (N : ℕ) (φ : ℝ → ℝ) (d : ℤ → ℝ) :
    microscopicDriftPairing N (-φ) d = -microscopicDriftPairing N φ d := by
  simp only [microscopicDriftPairing_def]
  split_ifs <;> simp [Pi.neg_apply, neg_mul, tsum_neg, mul_neg]

end ProbabilityTheory.MicroscopicLimit
