/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.IncrementBounds

/-!
# Temporal Drift and Initial-Data $L^{32}$ Increment Bounds

Proves the temporal $L^{32}$ Duhamel drift increment bound, an $L^p$ Bochner-integrability
transfer from `lintegral`, a general $k$-th exponentially weighted discrete heat kernel moment
bound, spatial and temporal $L^{32}$ Duhamel initial-data increment bounds under Hölder-type
initial increment hypotheses, and diagonal vanishing of `duhamelDriftTerm`. All results in this
module are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.MicroscopicLimit.duhamelDriftTerm_time_lintegral_rpow32_le`:
  temporal $L^{32}$ `lintegral` bound for `duhamelDriftTerm`.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.integrable_and_integral_pow_le_of_lintegral`:
  transfers a `lintegral` bound on `|f|^p` into Bochner integrability and an integral bound.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.tsum_discreteHeatKernel_pow_mul_exp_le`:
  general $k$-th exponentially weighted spatial moment bound for the rescaled discrete heat
  kernel.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.duhamelInitTerm_space_lintegral_rpow32_of_holder`:
  spatial $L^{32}$ `lintegral` increment bound for `duhamelInitTerm` under Hölder-type initial
  increment bounds.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.duhamelInitTerm_time_lintegral_rpow32_of_holder`:
  temporal $L^{32}$ `lintegral` increment bound for `duhamelInitTerm` under Hölder-type initial
  increment bounds.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.duhamelDriftTerm_self`:
  diagonal vanishing of `duhamelDriftTerm`.

## References

* L. Bertini and G. Giacomin, *Stochastic Burgers and KPZ Equations from Particle Systems*,
  Comm. Math. Phys. 183(3) (1997), 571–607. DOI: 10.1007/s002200050044.
* A. Dembo and L.-C. Tsai, *Weakly Asymmetric Non-Simple Exclusion Process and the
  Kardar–Parisi–Zhang Equation*, Comm. Math. Phys. 341(1) (2015), 219–261.
  DOI: 10.1007/s00220-015-2527-1.
* I. Corwin and H. Shen, *Open ASEP in the Weakly Asymmetric Regime*,
  Comm. Pure Appl. Math. 71(10) (2018), 2065–2128. DOI: 10.1002/cpa.21744.

## Tags

stochastic heat equation, microscopic limit, Duhamel formula, discrete heat kernel, increments
-/

public section

open Filter MeasureTheory Set ProbabilityTheory ProbabilityTheory.MicroscopicLimit
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory.MicroscopicLimit

section DriftTermBounds

private lemma summable_discreteHeatKernel_sub_exp_raw {α τ β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (hN_pos : (0 : ℝ) < N) (x : ℤ) :
    Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|) := by
  refine (summable_discreteHeatKernel_sub_exp (α := α) (τ := τ)
    (mul_nonneg hN_pos.le hβ) hN_pos x).congr fun y ↦ ?_
  congr 2; rw [mul_assoc]; exact mul_div_cancel_left₀ _ hN_pos.ne'

private lemma duhamelDriftTerm_kernel_diff_tsum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T C_D C_xi C_E Cω β : ℝ} {R N : ℕ}
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    (hN_pos : (0 : ℝ) < N) (hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {om : Ω} (_hCω : 0 ≤ Cω) (hβ : 0 ≤ β)
    (hZ : ∀ u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
      |Z' u y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    {u : ℝ} (hu_TN : u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T)) (b₁ b₂ : ℝ) (x : ℤ) :
    (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (b₂ - u) (x - y) * D' u y om) -
      (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (b₁ - u) (x - y) * D' u y om) =
    ∑' y : ℤ, (DiscreteHeat.discreteHeatKernel α (b₂ - u) (x - y) -
      DiscreteHeat.discreteHeatKernel α (b₁ - u) (x - y)) * D' u y om := by
  have hs_t : ∀ b : ℝ, Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α (b - u) (x - y) * D' u y om := fun b ↦ by
    have hbase := summable_discreteHeatKernel_sub_exp_raw (α := α) (τ := b - u) hβ hN_pos x
    refine Summable.of_norm_bounded (hbase.mul_left (C_D * ((N : ℝ) ^ 2)⁻¹ * Cω)) fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
    have hD_le := (hU.D'_bd om y u hu_TN).trans
      (mul_le_mul_of_nonneg_left (hZ u hu_TN y) (by positivity))
    calc DiscreteHeat.discreteHeatKernel α (b - u) (x - y) * |D' u y om|
        ≤ DiscreteHeat.discreteHeatKernel α (b - u) (x - y) *
            (C_D * ((N : ℝ) ^ 2)⁻¹ * (Cω * Real.exp (β * |(y : ℝ)|))) :=
          mul_le_mul_of_nonneg_left hD_le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
      _ = _ := by ring
  rw [← (hs_t b₂).tsum_sub (hs_t b₁)]
  exact tsum_congr fun y ↦ by ring

/-- Temporal $L^{32}$ `lintegral` increment bound for `duhamelDriftTerm` on $[a_0, T]$,
establishing $O((s_2 - s_1)^4)$ regularity with exponential spatial growth weight. -/
lemma duhamelDriftTerm_time_lintegral_rpow32_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a₀ s₁ s₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀s₁ : a₀ ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) (hs₂T : s₂ ≤ T)
    {κ C_32 : ℝ} (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s₂), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' u y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    let a : ℝ := (N : ℝ) ^ 2 * a₀
    let b₁ : ℝ := (N : ℝ) ^ 2 * s₁
    let b₂ : ℝ := (N : ℝ) ^ 2 * s₂
    let Ctm : ℝ := 8 * α ^ (1 / 4 : ℝ) * (min 1 α) ^ (-(3 / 4 : ℝ))
    let Cexp5 : ℝ := 2 * Real.exp (α * (5 * κ + 2) ^ 2 * Real.cosh (5 * κ + 2) * T / 2)
    let C_l1 : ℝ := (19 + 2 * Cexp5) * Ctm ^ (5 / 8 : ℝ) * (max T 1) ^ (1 / 32 : ℝ)
    let A_dr : ℝ := 2 ^ 32 * ((3 * C_D * C_l1) ^ 32 * T ^ 17 * C_32 +
      (C_D * Cexp5) ^ 32 * T ^ 28 * C_32)
    ∫⁻ om, ENNReal.ofReal
      (|duhamelDriftTerm α a b₂ x (D' · · om) -
        duhamelDriftTerm α a b₁ x (D' · · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal
        (A_dr * (s₂ - s₁) ^ 4 * Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) := by
  intro a b₁ b₂ Ctm Cexp5 C_l1 A_dr
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have ha : 0 ≤ a := mul_nonneg hN2_pos.le ha₀
  have hab₁ : a ≤ b₁ := mul_le_mul_of_nonneg_left ha₀s₁ hN2_pos.le
  have hb₁₂ : b₁ ≤ b₂ := mul_le_mul_of_nonneg_left hs₁₂ hN2_pos.le
  have hb₂ : b₂ ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hs₂T hN2_pos.le
  let dt : ℝ := s₂ - s₁
  have hdt_nn : 0 ≤ dt := sub_nonneg.mpr hs₁₂
  let E_hi : ℝ := Real.exp ((5 * κ + 2) * |(x : ℝ)| / (N : ℝ))
  have hEhi_nn : 0 ≤ E_hi := (Real.exp_pos _).le
  have hCtm_nn : 0 ≤ Ctm := by dsimp only [Ctm]; positivity
  have hCexp5_nn : 0 ≤ Cexp5 := by dsimp only [Cexp5]; positivity
  have hCl1_nn : 0 ≤ C_l1 := by dsimp only [C_l1]; positivity
  let K₁ : ℝ → ℤ → ℝ := fun u y ↦
    DiscreteHeat.discreteHeatKernel α (b₂ - u) (x - y) -
      DiscreteHeat.discreteHeatKernel α (b₁ - u) (x - y)
  let K₂ : ℝ → ℤ → ℝ := fun u y ↦
    DiscreteHeat.discreteHeatKernel α (b₂ - u) (x - y)
  let W₁ : ℝ → ℤ → ℝ := fun r y ↦
    C_D * |K₁ ((N : ℝ) ^ 2 * r) y| * Real.exp (κ * |(y : ℝ)| / (N : ℝ))
  let W₂ : ℝ → ℤ → ℝ := fun r y ↦
    C_D * |K₂ ((N : ℝ) ^ 2 * r) y| * Real.exp (κ * |(y : ℝ)| / (N : ℝ))
  let K_W1 : ℝ := 3 * C_D * C_l1 * dt ^ (1 / 8 : ℝ) * (s₁ - a₀) ^ (17 / 32 : ℝ) * E_hi
  let K_W2 : ℝ := C_D * Cexp5 * dt * Real.exp (κ * |(x : ℝ)| / (N : ℝ))
  have hs1a_nn : 0 ≤ s₁ - a₀ := sub_nonneg.mpr ha₀s₁
  have hKW1_nn : 0 ≤ K_W1 := by dsimp only [K_W1]; positivity
  have hKW2_nn : 0 ≤ K_W2 := by dsimp only [K_W2]; positivity
  have hW1_m : ∀ y : ℤ, Measurable (fun r ↦ W₁ r y) := fun y ↦ by
    have hk2 := (measurable_discreteHeatKernel_time hα (x - y)).comp (by fun_prop :
      Measurable fun r ↦ b₂ - (N : ℝ) ^ 2 * r)
    have hk1 := (measurable_discreteHeatKernel_time hα (x - y)).comp (by fun_prop :
      Measurable fun r ↦ b₁ - (N : ℝ) ^ 2 * r)
    exact ((hk2.sub hk1).norm.const_mul C_D).mul measurable_const
  have hW2_m : ∀ y : ℤ, Measurable (fun r ↦ W₂ r y) := fun y ↦ by
    have hk2 := (measurable_discreteHeatKernel_time hα (x - y)).comp (by fun_prop :
      Measurable fun r ↦ b₂ - (N : ℝ) ^ 2 * r)
    exact (hk2.norm.const_mul C_D).mul measurable_const
  have hW1_int :
      (∫⁻ r in Ioc a₀ s₁, ∑' y : ℤ, ENNReal.ofReal (W₁ r y)) ≤
        ENNReal.ofReal K_W1 := by
    have hpt_r : ∀ r ∈ Ioc a₀ s₁,
        (∑' y : ℤ, ENNReal.ofReal (W₁ r y)) ≤
          ENNReal.ofReal (C_D * C_l1 * dt ^ (1 / 8 : ℝ) * E_hi *
            (s₁ - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ))) := fun r hr ↦ by
      have hsr1 : 0 ≤ s₁ - r := sub_nonneg.mpr hr.2
      have hsr12 : s₁ - r ≤ s₂ - r := by linarith
      have hsr2 : s₂ - r ≤ T := by linarith [hr.1]
      have hl1 :=
        tsum_discreteHeatKernel_sub_time_rescaled_l1 (κ := κ) hα hκ hsr1 hsr12 hsr2 hN x
      have hsr_diff : (s₂ - r) - (s₁ - r) = dt := by dsimp only [dt]; ring
      rw [hsr_diff] at hl1
      have hW_eq : ∀ y : ℤ, W₁ r y = C_D *
          (|DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * (s₂ - r)) (x - y) -
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * (s₁ - r)) (x - y)| *
            Real.exp (κ * |(y : ℝ)| / (N : ℝ))) := fun y ↦ by
        dsimp only [W₁, K₁, b₂, b₁]
        rw [show (N : ℝ) ^ 2 * s₂ - (N : ℝ) ^ 2 * r = (N : ℝ) ^ 2 * (s₂ - r) by ring,
          show (N : ℝ) ^ 2 * s₁ - (N : ℝ) ^ 2 * r = (N : ℝ) ^ 2 * (s₁ - r) by ring,
          mul_assoc]
      have hW_nn : ∀ y : ℤ, 0 ≤ W₁ r y := fun y ↦ by dsimp only [W₁]; positivity
      have hW_sum : Summable fun y : ℤ ↦ W₁ r y := by
        simpa only [hW_eq] using hl1.1.mul_left C_D
      refine (ennreal_ofReal_tsum_le hW_nn hW_sum).trans (ENNReal.ofReal_le_ofReal ?_)
      simp_rw [hW_eq, tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left hl1.2 hCD).trans_eq (by
        dsimp only [dt, E_hi, C_l1, Cexp5, Ctm]; ring)
    have hint_g : IntegrableOn
        (fun r ↦ C_D * C_l1 * dt ^ (1 / 8 : ℝ) * E_hi *
          (s₁ - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ))) (Ioc a₀ s₁) volume := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      exact ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const (by fun_prop)
        fun r hr ↦ Or.inl (by
          have : 0 < ((N : ℝ) ^ 2)⁻¹ := inv_pos.mpr hN2_pos
          linarith [hr.2]))
    have hgnn : ∀ r ∈ Ioc a₀ s₁, 0 ≤ C_D * C_l1 * dt ^ (1 / 8 : ℝ) * E_hi *
        (s₁ - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ)) := fun r hr ↦ by
      have : 0 ≤ s₁ - r := sub_nonneg.mpr hr.2
      positivity
    refine (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall hpt_r)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      (ae_restrict_of_forall_mem measurableSet_Ioc hgnn),
      ← intervalIntegral.integral_of_le ha₀s₁, intervalIntegral.integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hftc :=
      integral_sub_add_rpow_neg_15_32_le (a := a₀) (τ := s₁) ha₀s₁ (inv_pos.mpr hN2_pos)
    calc (C_D * C_l1 * dt ^ (1 / 8 : ℝ) * E_hi) *
          ∫ r in a₀..s₁, (s₁ - r + ((N : ℝ) ^ 2)⁻¹) ^ (-(15 / 32 : ℝ))
        ≤ (C_D * C_l1 * dt ^ (1 / 8 : ℝ) * E_hi) *
            (3 * (s₁ - a₀) ^ (17 / 32 : ℝ)) := by gcongr
      _ = K_W1 := by dsimp only [K_W1]; ring
  have hW2_int :
      (∫⁻ r in Ioc s₁ s₂, ∑' y : ℤ, ENNReal.ofReal (W₂ r y)) ≤
        ENNReal.ofReal K_W2 := by
    have hpt_r : ∀ r ∈ Ioc s₁ s₂,
        (∑' y : ℤ, ENNReal.ofReal (W₂ r y)) ≤
          ENNReal.ofReal (C_D * Cexp5 * Real.exp (κ * |(x : ℝ)| / (N : ℝ))) := fun r hr ↦ by
      have hsr2 : 0 ≤ s₂ - r := sub_nonneg.mpr hr.2
      have hsr_T : s₂ - r ≤ T := by linarith [hr.1]
      have hsum_k : Summable fun y : ℤ ↦
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * (s₂ - r)) (x - y) *
            Real.exp (κ * |(y : ℝ)| / (N : ℝ)) :=
        summable_discreteHeatKernel_sub_exp hκ hN_pos x
      have hbd := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hsr2 hκ hN x
      have hCexp : 2 * Real.exp (α * κ ^ 2 * Real.cosh κ * (s₂ - r) / 2) ≤ Cexp5 := by
        dsimp only [Cexp5]
        have h1 : κ ≤ 5 * κ + 2 := by linarith
        have h2 : Real.cosh κ ≤ Real.cosh (5 * κ + 2) := Real.cosh_le_cosh.mpr (by
          rw [abs_of_nonneg hκ, abs_of_nonneg (by linarith)]; exact h1)
        gcongr
      have hW_eq : ∀ y : ℤ, W₂ r y = C_D *
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * (s₂ - r)) (x - y) *
            Real.exp (κ * |(y : ℝ)| / (N : ℝ))) := fun y ↦ by
        dsimp only [W₂, K₂, b₂]
        rw [show (N : ℝ) ^ 2 * s₂ - (N : ℝ) ^ 2 * r = (N : ℝ) ^ 2 * (s₂ - r) by ring,
          abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _), mul_assoc]
      have hW_nn : ∀ y : ℤ, 0 ≤ W₂ r y := fun y ↦ by dsimp only [W₂]; positivity
      have hW_sum : Summable fun y : ℤ ↦ W₂ r y := by
        simpa only [hW_eq] using hsum_k.mul_left C_D
      refine (ennreal_ofReal_tsum_le hW_nn hW_sum).trans (ENNReal.ofReal_le_ofReal ?_)
      simp_rw [hW_eq, tsum_mul_left]
      calc C_D * ∑' y : ℤ,
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * (s₂ - r)) (x - y) *
              Real.exp (κ * |(y : ℝ)| / (N : ℝ))
          ≤ C_D * (2 * Real.exp (α * κ ^ 2 * Real.cosh κ * (s₂ - r) / 2) *
              Real.exp (κ * |(x : ℝ)| / (N : ℝ))) := mul_le_mul_of_nonneg_left hbd hCD
        _ ≤ C_D * (Cexp5 * Real.exp (κ * |(x : ℝ)| / (N : ℝ))) := by gcongr
        _ = C_D * Cexp5 * Real.exp (κ * |(x : ℝ)| / (N : ℝ)) := by ring
    refine (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall hpt_r)).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [K_W2, dt]; ring
  have hK1_sum : ∀ r ∈ Ioc a₀ s₁, ∀ β : ℝ, 0 ≤ β →
      Summable fun y : ℤ ↦ |K₁ ((N : ℝ) ^ 2 * r) y| * Real.exp (β * |(y : ℝ)|) :=
    fun r _ β hβ ↦ by
      have hk2 := summable_discreteHeatKernel_sub_exp_raw (α := α)
        (τ := b₂ - (N : ℝ) ^ 2 * r) hβ hN_pos x
      have hk1 := summable_discreteHeatKernel_sub_exp_raw (α := α)
        (τ := b₁ - (N : ℝ) ^ 2 * r) hβ hN_pos x
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun y ↦ ?_) (hk2.add hk1)
      have h2 := DiscreteHeat.discreteHeatKernel_nonneg α (b₂ - (N : ℝ) ^ 2 * r) (x - y)
      have h1 := DiscreteHeat.discreteHeatKernel_nonneg α (b₁ - (N : ℝ) ^ 2 * r) (x - y)
      have habs : |K₁ ((N : ℝ) ^ 2 * r) y| ≤
          DiscreteHeat.discreteHeatKernel α (b₂ - (N : ℝ) ^ 2 * r) (x - y) +
            DiscreteHeat.discreteHeatKernel α (b₁ - (N : ℝ) ^ 2 * r) (x - y) := by
        dsimp only [K₁]; rw [abs_le]; constructor <;> linarith
      calc |K₁ ((N : ℝ) ^ 2 * r) y| * Real.exp (β * |(y : ℝ)|)
          ≤ (DiscreteHeat.discreteHeatKernel α (b₂ - (N : ℝ) ^ 2 * r) (x - y) +
              DiscreteHeat.discreteHeatKernel α (b₁ - (N : ℝ) ^ 2 * r) (x - y)) *
              Real.exp (β * |(y : ℝ)|) := mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
        _ = _ := by ring
  have hK2_sum : ∀ r ∈ Ioc s₁ s₂, ∀ β : ℝ, 0 ≤ β →
      Summable fun y : ℤ ↦ |K₂ ((N : ℝ) ^ 2 * r) y| * Real.exp (β * |(y : ℝ)|) :=
    fun r _ β hβ ↦ by
      refine (summable_discreteHeatKernel_sub_exp_raw (α := α)
        (τ := b₂ - (N : ℝ) ^ 2 * r) hβ hN_pos x).congr fun y ↦ ?_
      dsimp only [K₂]; rw [abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
  have hI1_ae : ∀ᵐ om ∂μ, IntervalIntegrable
      (fun u ↦ ∑' y : ℤ, K₁ u y * D' u y om) volume a b₁ := by
    filter_upwards [hZ_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩
    have hii2 := (intervalIntegrable_duhamelDriftTerm_integrand hα hN hCD hU ha
      (hab₁.trans hb₁₂) hb₂ om ⟨Cω, β, hCω, hβ, hZ⟩ x).mono_set (by
      rw [uIcc_of_le hab₁, uIcc_of_le (hab₁.trans hb₁₂)]
      exact Icc_subset_Icc_right hb₁₂)
    have hii1 := intervalIntegrable_duhamelDriftTerm_integrand hα hN hCD hU ha
      hab₁ (hb₁₂.trans hb₂) om ⟨Cω, β, hCω, hβ, hZ⟩ x
    refine (hii2.sub hii1).congr fun u hu ↦ ?_
    rw [uIoc_of_le hab₁] at hu
    have hu_TN : u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨ha.trans hu.1.le, hu.2.trans (hb₁₂.trans hb₂)⟩
    exact duhamelDriftTerm_kernel_diff_tsum hN_pos hCD hU hCω hβ hZ hu_TN b₁ b₂ x
  have hI2_ae : ∀ᵐ om ∂μ, IntervalIntegrable
      (fun u ↦ ∑' y : ℤ, K₂ u y * D' u y om) volume b₁ b₂ := by
    filter_upwards [hZ_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩
    exact (intervalIntegrable_duhamelDriftTerm_integrand hα hN hCD hU ha
      (hab₁.trans hb₁₂) hb₂ om ⟨Cω, β, hCω, hβ, hZ⟩ x).mono_set (by
      rw [uIcc_of_le hb₁₂, uIcc_of_le (hab₁.trans hb₁₂)]
      exact Icc_subset_Icc_left hab₁)
  have hZ_32_1 : ∀ u ∈ Icc a b₁, ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
    fun u hu z ↦ hZ_32 u ⟨hu.1, hu.2.trans hb₁₂⟩ z
  have hZ_32_2 : ∀ u ∈ Icc b₁ b₂, ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
    fun u hu z ↦ hZ_32 u ⟨hab₁.trans hu.1, hu.2⟩ z
  obtain ⟨hF1_m, hF1_ae, hF1_lin⟩ :=
    duhamelDrift_piece_ae_and_lintegral hT hN hCD hU ha₀ ha₀s₁
      (hs₁₂.trans hs₂T) hκ hC32 hKW1_nn K₁ hW1_m hW1_int hZ_32_1 hZ_ae hK1_sum hI1_ae
  obtain ⟨hF2_m, hF2_ae, hF2_lin⟩ :=
    duhamelDrift_piece_ae_and_lintegral hT hN hCD hU (ha₀.trans ha₀s₁) hs₁₂
      hs₂T hκ hC32 hKW2_nn K₂ hW2_m hW2_int hZ_32_2 hZ_ae hK2_sum hI2_ae
  let F₁ : Ω → ℝ≥0∞ := fun om ↦ ∫⁻ r in Ioc a₀ s₁, ∑' y : ℤ,
    ENNReal.ofReal (W₁ r y) * ENNReal.ofReal |Real.exp (-κ * |(y : ℝ)| / (N : ℝ)) *
      Z' ((N : ℝ) ^ 2 * r) y om|
  let F₂ : Ω → ℝ≥0∞ := fun om ↦ ∫⁻ r in Ioc s₁ s₂, ∑' y : ℤ,
    ENNReal.ofReal (W₂ r y) * ENNReal.ofReal |Real.exp (-κ * |(y : ℝ)| / (N : ℝ)) *
      Z' ((N : ℝ) ^ 2 * r) y om|
  have hae_pt : ∀ᵐ om ∂μ,
      ENNReal.ofReal
          (|duhamelDriftTerm α a b₂ x (D' · · om) -
            duhamelDriftTerm α a b₁ x (D' · · om)| ^ 32) ≤
        ENNReal.ofReal (2 ^ 32) * (F₁ om ^ (32 : ℝ) + F₂ om ^ (32 : ℝ)) := by
    filter_upwards [hZ_ae, hF1_ae, hF2_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩ hF1_om hF2_om
    have hii2 := intervalIntegrable_duhamelDriftTerm_integrand hα hN hCD hU ha
      (hab₁.trans hb₁₂) hb₂ om ⟨Cω, β, hCω, hβ, hZ⟩ x
    have hii1 := intervalIntegrable_duhamelDriftTerm_integrand hα hN hCD hU ha
      hab₁ (hb₁₂.trans hb₂) om ⟨Cω, β, hCω, hβ, hZ⟩ x
    have hii2_a := hii2.mono_set (by
      rw [uIcc_of_le hab₁, uIcc_of_le (hab₁.trans hb₁₂)]
      exact Icc_subset_Icc_right hb₁₂)
    have hii2_b := hii2.mono_set (by
      rw [uIcc_of_le hb₁₂, uIcc_of_le (hab₁.trans hb₁₂)]
      exact Icc_subset_Icc_left hab₁)
    let P₁ : ℝ := ∫ u in a..b₁, ∑' y : ℤ, K₁ u y * D' u y om
    let P₂ : ℝ := ∫ u in b₁..b₂, ∑' y : ℤ, K₂ u y * D' u y om
    have hsplit : duhamelDriftTerm α a b₂ x (D' · · om) -
        duhamelDriftTerm α a b₁ x (D' · · om) = P₁ + P₂ := by
      rw [duhamelDriftTerm_def, duhamelDriftTerm_def,
        ← intervalIntegral.integral_add_adjacent_intervals hii2_a hii2_b,
        add_sub_right_comm, ← intervalIntegral.integral_sub hii2_a hii1]
      congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hab₁] at hu
      have hu_TN : u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
        ⟨ha.trans hu.1, hu.2.trans (hb₁₂.trans hb₂)⟩
      exact duhamelDriftTerm_kernel_diff_tsum hN_pos hCD hU hCω hβ hZ hu_TN b₁ b₂ x
    have hpt_pow : |P₁ + P₂| ^ 32 ≤ 2 ^ 32 * (|P₁| ^ 32 + |P₂| ^ 32) := by
      have htri : |P₁ + P₂| ≤ 2 * max |P₁| |P₂| :=
        (abs_add_le _ _).trans (by linarith [le_max_left |P₁| |P₂|, le_max_right |P₁| |P₂|])
      have hmax : (max |P₁| |P₂|) ^ 32 ≤ |P₁| ^ 32 + |P₂| ^ 32 := by
        rcases max_cases |P₁| |P₂| with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; linarith [pow_nonneg (abs_nonneg P₂) 32]
        · rw [hm]; linarith [pow_nonneg (abs_nonneg P₁) 32]
      calc |P₁ + P₂| ^ 32 ≤ (2 * max |P₁| |P₂|) ^ 32 :=
            pow_le_pow_left₀ (abs_nonneg _) htri 32
        _ = 2 ^ 32 * (max |P₁| |P₂|) ^ 32 := mul_pow _ _ 32
        _ ≤ 2 ^ 32 * (|P₁| ^ 32 + |P₂| ^ 32) := mul_le_mul_of_nonneg_left hmax (by positivity)
    rw [hsplit]
    refine (ENNReal.ofReal_le_ofReal hpt_pow).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le
    · have hp1 := ENNReal.rpow_le_rpow hF1_om (by norm_num : (0 : ℝ) ≤ 32)
      rwa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 32),
        show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp1
    · have hp2 := ENNReal.rpow_le_rpow hF2_om (by norm_num : (0 : ℝ) ≤ 32)
      rwa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 32),
        show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp2
  have hbound : ∫⁻ om, ENNReal.ofReal (|duhamelDriftTerm α a b₂ x (D' · · om) -
        duhamelDriftTerm α a b₁ x (D' · · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal (2 ^ 32) * (ENNReal.ofReal (K_W1 ^ 32 * C_32) +
        ENNReal.ofReal (K_W2 ^ 32 * C_32)) := by
    calc _ ≤ ∫⁻ om, ENNReal.ofReal (2 ^ 32) *
          (F₁ om ^ (32 : ℝ) + F₂ om ^ (32 : ℝ)) ∂μ := lintegral_mono_ae hae_pt
      _ = ENNReal.ofReal (2 ^ 32) *
            ∫⁻ om, (F₁ om ^ (32 : ℝ) + F₂ om ^ (32 : ℝ)) ∂μ :=
          lintegral_const_mul _ ((hF1_m.pow_const _).add (hF2_m.pow_const _))
      _ ≤ ENNReal.ofReal (2 ^ 32) * (ENNReal.ofReal (K_W1 ^ 32 * C_32) +
            ENNReal.ofReal (K_W2 ^ 32 * C_32)) := by
          gcongr
          rw [lintegral_add_left (hF1_m.pow_const _)]
          exact add_le_add hF1_lin hF2_lin
  refine hbound.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdt_pow4 : (dt ^ (1 / 8 : ℝ)) ^ 32 = dt ^ 4 := by
    rw [← Real.rpow_natCast _ 32, ← Real.rpow_mul hdt_nn]; norm_num
  have hs1a_pow : ((s₁ - a₀) ^ (17 / 32 : ℝ)) ^ 32 ≤ T ^ 17 := by
    rw [← Real.rpow_natCast _ 32, ← Real.rpow_mul hs1a_nn]
    have heq : (17 / 32 : ℝ) * ((32 : ℕ) : ℝ) = (17 : ℕ) := by norm_num
    rw [heq, Real.rpow_natCast]
    exact pow_le_pow_left₀ hs1a_nn (by linarith) 17
  have hEhi_32 : E_hi ^ 32 = Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) := by
    dsimp only [E_hi]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp_k32 : (Real.exp (κ * |(x : ℝ)| / (N : ℝ))) ^ 32 ≤
      Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hmul : (32 : ℕ) * (κ * |(x : ℝ)| / (N : ℝ)) =
        32 * κ * |(x : ℝ)| / (N : ℝ) := by
      push_cast; ring
    rw [hmul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hN_pos.le
  have hdt_32 : dt ^ 32 ≤ T ^ 28 * dt ^ 4 := by
    have hdt_T : dt ≤ T := by dsimp only [dt]; linarith
    calc dt ^ 32 = dt ^ 28 * dt ^ 4 := by ring
      _ ≤ T ^ 28 * dt ^ 4 := by gcongr
  have hKW1_32 : K_W1 ^ 32 = (3 * C_D * C_l1) ^ 32 * (dt ^ (1 / 8 : ℝ)) ^ 32 *
      ((s₁ - a₀) ^ (17 / 32 : ℝ)) ^ 32 * E_hi ^ 32 := by
    dsimp only [K_W1]; simp only [mul_pow]
  have h1 : K_W1 ^ 32 * C_32 ≤
      (3 * C_D * C_l1) ^ 32 * T ^ 17 * C_32 * dt ^ 4 *
        Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) := by
    rw [hKW1_32, hdt_pow4, hEhi_32]
    have hmul : ((3 * C_D * C_l1) ^ 32 * dt ^ 4 * ((s₁ - a₀) ^ (17 / 32 : ℝ)) ^ 32 *
          Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) * C_32 ≤
        ((3 * C_D * C_l1) ^ 32 * dt ^ 4 * T ^ 17 *
          Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) * C_32 := by gcongr
    refine hmul.trans_eq ?_; ring
  have hKW2_32 : K_W2 ^ 32 = (C_D * Cexp5) ^ 32 * dt ^ 32 *
      (Real.exp (κ * |(x : ℝ)| / (N : ℝ))) ^ 32 := by
    dsimp only [K_W2]; simp only [mul_pow]
  have h2 : K_W2 ^ 32 * C_32 ≤
      (C_D * Cexp5) ^ 32 * T ^ 28 * C_32 * dt ^ 4 *
        Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) := by
    rw [hKW2_32]
    have hmul : ((C_D * Cexp5) ^ 32 * dt ^ 32 *
          (Real.exp (κ * |(x : ℝ)| / (N : ℝ))) ^ 32) * C_32 ≤
        ((C_D * Cexp5) ^ 32 * (T ^ 28 * dt ^ 4) *
          Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) * C_32 := by gcongr
    refine hmul.trans_eq ?_; ring
  have htot : 2 ^ 32 * (K_W1 ^ 32 * C_32 + K_W2 ^ 32 * C_32) ≤
      2 ^ 32 * ((3 * C_D * C_l1) ^ 32 * T ^ 17 * C_32 * dt ^ 4 *
          Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) +
        (C_D * Cexp5) ^ 32 * T ^ 28 * C_32 * dt ^ 4 *
          Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ))) := by gcongr
  refine htot.trans_eq ?_
  change _ = A_dr * dt ^ 4 * _
  dsimp only [A_dr]; ring
end DriftTermBounds
section InitTermBounds

/-- Transfers an `ENNReal.ofReal C` `lintegral` bound on `|f| ^ p` (`p : ℕ`) into Bochner
integrability and a real integral bound `∫ om, |f om| ^ p ∂μ ≤ C`. -/
lemma integrable_and_integral_pow_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {C : ℝ} {p : ℕ} (hC : 0 ≤ C)
    (hf_m : AEStronglyMeasurable f μ)
    (hlin : ∫⁻ om, ENNReal.ofReal (|f om| ^ p) ∂μ ≤ ENNReal.ofReal C) :
    Integrable (fun om ↦ |f om| ^ p) μ ∧ ∫ om, |f om| ^ p ∂μ ≤ C := by
  have hint : Integrable (fun om ↦ |f om| ^ p) μ := by
    refine ⟨(continuous_abs.pow p).comp_aestronglyMeasurable hf_m, ?_⟩
    rw [HasFiniteIntegral]
    have h_ab (om : Ω) : |(|f om| ^ p)| = |f om| ^ p := abs_of_nonneg (by positivity)
    simp only [Real.eNorm_eq_ofReal_abs, h_ab]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)] at hlin
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp hlin⟩

private lemma tendsto_sum_latticeBox_tsum {g : ℤ → ℝ} (hg : Summable g) :
    Tendsto (fun L : ℕ ↦ ∑ y ∈ DiscreteHeat.latticeBox L, g y) atTop
      (𝓝 (∑' y : ℤ, g y)) := by
  refine hg.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun t ↦
    ⟨t.sup Int.natAbs, fun L hL y hy ↦ DiscreteHeat.mem_latticeBox_of_le ?_⟩)
  have h1 : y.natAbs ≤ L := (Finset.le_sup hy).trans hL
  have h2 : (|y| : ℤ) = (y.natAbs : ℤ) := Int.abs_eq_natAbs y
  omega

private lemma summable_prod_of_abs_le_mul {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ w, 0 ≤ g w) {F : ℤ → ℤ → ℝ}
    (hF : ∀ y w : ℤ, |F y w| ≤ f y * g w) :
    Summable (Function.uncurry F) := by
  have h_sum_le : ∀ s : Finset (ℤ × ℤ),
      ∑ p ∈ s, f p.1 * g p.2 ≤ (∑' y, f y) * ∑' w, g w := by
    intro s
    have hs_sub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun p _ _ ↦
      mul_nonneg (hf_nn p.1) (hg_nn p.2)
    have h2 : ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 =
        (∑ y ∈ s.image Prod.fst, f y) * ∑ w ∈ s.image Prod.snd, g w := by
      rw [Finset.sum_product, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ ↦ by dsimp only; exact (Finset.mul_sum _ _ _).symm
    exact h1.trans (h2.le.trans (mul_le_mul (hf.sum_le_tsum _ fun _ _ ↦ hf_nn _)
      (hg.sum_le_tsum _ fun _ _ ↦ hg_nn _) (Finset.sum_nonneg fun _ _ ↦ hg_nn _)
      (tsum_nonneg hf_nn)))
  refine Summable.of_norm_bounded
    (summable_of_sum_le (fun p ↦ mul_nonneg (hf_nn p.1) (hg_nn p.2)) h_sum_le) fun p ↦ ?_
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair]; exact hF p.1 p.2

private lemma tsum_discreteHeatKernel_mul_exp_abs_rescaled_zero_le {α r κ : ℝ}
    (hα : 0 < α) (hr : 0 ≤ r) (hκ : 0 ≤ κ) {N : ℕ} (hN : 1 ≤ N) :
    ∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp (κ * |(w : ℝ)| / (N : ℝ)) ≤
      2 * Real.exp (α * κ ^ 2 * Real.cosh κ * r / 2) := by
  have h0 := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hr hκ hN 0
  have h0_eq : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - y) *
        Real.exp (κ * |(y : ℝ)| / (N : ℝ))) =
      ∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp (κ * |(w : ℝ)| / (N : ℝ)) := by
    have hrew : (fun y : ℤ ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - y) *
          Real.exp (κ * |(y : ℝ)| / (N : ℝ))) =
        fun y ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (-y) *
          Real.exp (κ * |((-y : ℤ) : ℝ)| / (N : ℝ)) := by
      ext y; simp only [zero_sub, Int.cast_neg, abs_neg]
    rw [hrew]
    exact (Equiv.neg ℤ).tsum_eq
      (fun w ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp (κ * |(w : ℝ)| / (N : ℝ)))
  rw [h0_eq, show ((0 : ℤ) : ℝ) = 0 by simp, abs_zero, mul_zero, zero_div, Real.exp_zero,
    mul_one] at h0
  exact h0

/-- General $k$-th exponentially weighted spatial moment bound for the rescaled discrete heat
kernel: for `k ≥ 1` and `2 * m ≤ k`, controls `∑' w, p_{N^2 r}(w) (|w|/N)^k exp(b |w|/N)` by
`Ak * r ^ m + Bk * (N ^ (k - 1))⁻¹`. -/
lemma tsum_discreteHeatKernel_pow_mul_exp_le {α T b r : ℝ} (hα : 0 < α) (hb : 0 ≤ b)
    (hr0 : 0 ≤ r) (hrT : r ≤ T) {N k m : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hm : 2 * m ≤ k) :
    let C2k : ℝ := 2 * ((Nat.factorial (2 * k) : ℕ) : ℝ) * Real.exp (α * Real.cosh 1 / 2)
    let C2ks : ℝ :=
      ((Nat.factorial (2 * k) : ℕ) : ℝ) * α * Real.cosh 1 * Real.exp (α * Real.cosh 1)
    let Cexp : ℝ := 2 * Real.exp (α * (2 * b) ^ 2 * Real.cosh (2 * b) * T / 2)
    let Ak : ℝ := √(C2k * 2 ^ k * T ^ (k - 2 * m)) * √Cexp
    let Bk : ℝ := √(C2ks * T) * √Cexp
    Summable (fun w : ℤ ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        (|(w : ℝ)| / (N : ℝ)) ^ k * Real.exp (b * |(w : ℝ)| / (N : ℝ))) ∧
      (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          (|(w : ℝ)| / (N : ℝ)) ^ k * Real.exp (b * |(w : ℝ)| / (N : ℝ))) ≤
        Ak * r ^ m + Bk * ((N : ℝ) ^ (k - 1))⁻¹ := by
  intro C2k C2ks Cexp Ak Bk
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT_nn : 0 ≤ T := hr0.trans hrT
  let p : ℤ → ℝ := fun w ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w
  let f : ℤ → ℝ := fun w ↦ √(p w) * (|(w : ℝ)| / (N : ℝ)) ^ k
  let g : ℤ → ℝ := fun w ↦ √(p w) * Real.exp (b * |(w : ℝ)| / (N : ℝ))
  have hp_nn : ∀ w, 0 ≤ p w := fun w ↦ DiscreteHeat.discreteHeatKernel_nonneg _ _ _
  have hf2_eq : (fun w ↦ f w ^ 2) = fun w ↦ p w * (|(w : ℝ)| / (N : ℝ)) ^ (2 * k) := by
    ext w; dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (hp_nn w), ← pow_mul, mul_comm k 2]
  have hg2_eq : (fun w ↦ g w ^ 2) =
      fun w ↦ p w * Real.exp (2 * b * |(w : ℝ)| / (N : ℝ)) := by
    ext w; dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (hp_nn w), ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hf2_base := tsum_discreteHeatKernel_pow_rescaled_le hα hr0 hN (k := k) hk
  have hf2_sum : Summable (fun w ↦ f w ^ 2) := by rw [hf2_eq]; exact hf2_base.1
  have hg2_sum : Summable (fun w ↦ g w ^ 2) := by
    rw [hg2_eq]
    refine (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * r)
      (2 * b / (N : ℝ))).congr fun w ↦ ?_
    congr 2; ring
  have hcs := summable_and_tsum_mul_le_sqrt_mul_sqrt
    (fun w ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by positivity) k))
    (fun w ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hf2_sum hg2_sum
  have hrew : (fun w : ℤ ↦
        p w * (|(w : ℝ)| / (N : ℝ)) ^ k * Real.exp (b * |(w : ℝ)| / (N : ℝ))) =
      fun w ↦ f w * g w := by
    ext w; dsimp only [f, g]
    calc p w * (|(w : ℝ)| / (N : ℝ)) ^ k * Real.exp (b * |(w : ℝ)| / (N : ℝ))
        = (√(p w) * √(p w)) * (|(w : ℝ)| / (N : ℝ)) ^ k *
            Real.exp (b * |(w : ℝ)| / (N : ℝ)) := by
          rw [Real.mul_self_sqrt (hp_nn w)]
      _ = _ := by ring
  rw [hrew]
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  have hg_bd : ∑' w : ℤ, g w ^ 2 ≤ Cexp := by
    rw [hg2_eq]
    exact (tsum_discreteHeatKernel_mul_exp_abs_rescaled_zero_le hα hr0
      (by positivity : 0 ≤ 2 * b) hN).trans (by dsimp only [Cexp]; gcongr)
  have h2k_sub : 2 * k - 2 = 2 * (k - 1) := by omega
  have hk_sub : k - 2 * m + 2 * m = k := Nat.sub_add_cancel hm
  have hf_bd : ∑' w : ℤ, f w ^ 2 ≤
      C2k * 2 ^ k * T ^ (k - 2 * m) * r ^ (2 * m) +
        C2ks * T * ((N : ℝ) ^ (2 * k - 2))⁻¹ := by
    rw [hf2_eq]
    have h1_nn : 0 ≤ C2k * 2 ^ k * T ^ (k - 2 * m) * r ^ (2 * m) := by
      dsimp only [C2k]; positivity
    have h2_nn : 0 ≤ C2ks * T * ((N : ℝ) ^ (2 * k - 2))⁻¹ := by dsimp only [C2ks]; positivity
    rcases le_or_gt ((N : ℝ) ^ 2 * r) 1 with hsmall | hlarge
    · have hs := tsum_discreteHeatKernel_pow_rescaled_small_le hα hr0 hN hsmall (k := k) hk
      have hbd : C2ks * r * ((N : ℝ) ^ (2 * k - 2))⁻¹ ≤
          C2ks * T * ((N : ℝ) ^ (2 * k - 2))⁻¹ := by
        dsimp only [C2ks]; gcongr
      exact (hs.trans hbd).trans (le_add_of_nonneg_left h1_nn)
    · have hr_pos : 0 < r := by nlinarith [sq_pos_of_pos hN_pos]
      have hN2_inv : ((N : ℝ) ^ 2)⁻¹ ≤ r := by
        rw [inv_le_comm₀ (sq_pos_of_pos hN_pos) hr_pos, inv_le_iff_one_le_mul₀' hr_pos]
        exact hlarge.le.trans_eq (mul_comm _ _)
      have hD_le : (r + ((N : ℝ) ^ 2)⁻¹) ^ k ≤ (2 * r) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      have hrm : r ^ (k - 2 * m) ≤ T ^ (k - 2 * m) := pow_le_pow_left₀ hr0 hrT _
      have hpow_split : r ^ k = r ^ (k - 2 * m) * r ^ (2 * m) := by rw [← pow_add, hk_sub]
      have hbd : C2k * (r + ((N : ℝ) ^ 2)⁻¹) ^ k ≤
          C2k * 2 ^ k * T ^ (k - 2 * m) * r ^ (2 * m) := by
        calc C2k * (r + ((N : ℝ) ^ 2)⁻¹) ^ k
            ≤ C2k * (2 * r) ^ k :=
              mul_le_mul_of_nonneg_left hD_le (by dsimp only [C2k]; positivity)
          _ = C2k * 2 ^ k * r ^ (k - 2 * m) * r ^ (2 * m) := by rw [mul_pow, hpow_split]; ring
          _ ≤ C2k * 2 ^ k * T ^ (k - 2 * m) * r ^ (2 * m) := by gcongr
      exact (hf2_base.2.trans hbd).trans (le_add_of_nonneg_right h2_nn)
  have hsq1 : √(C2k * 2 ^ k * T ^ (k - 2 * m) * r ^ (2 * m)) =
      √(C2k * 2 ^ k * T ^ (k - 2 * m)) * r ^ m := by
    rw [Real.sqrt_mul (by dsimp only [C2k]; positivity),
      show r ^ (2 * m) = (r ^ m) ^ 2 by rw [mul_comm 2 m, pow_mul],
      Real.sqrt_sq (pow_nonneg hr0 m)]
  have hsq2 : √(C2ks * T * ((N : ℝ) ^ (2 * k - 2))⁻¹) =
      √(C2ks * T) * ((N : ℝ) ^ (k - 1))⁻¹ := by
    rw [Real.sqrt_mul (by dsimp only [C2ks]; positivity), Real.sqrt_inv,
      show (N : ℝ) ^ (2 * k - 2) = ((N : ℝ) ^ (k - 1)) ^ 2 by
        rw [h2k_sub, mul_comm 2 (k - 1), pow_mul],
      Real.sqrt_sq (pow_nonneg hN_pos.le (k - 1))]
  have hsqrt_add :
      √(C2k * 2 ^ k * T ^ (k - 2 * m) * r ^ (2 * m) + C2ks * T * ((N : ℝ) ^ (2 * k - 2))⁻¹) ≤
        √(C2k * 2 ^ k * T ^ (k - 2 * m) * r ^ (2 * m)) +
          √(C2ks * T * ((N : ℝ) ^ (2 * k - 2))⁻¹) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (by dsimp only [C2k]; positivity),
      Real.sq_sqrt (by dsimp only [C2ks]; positivity)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (C2k * 2 ^ k * T ^ (k - 2 * m) * r ^ (2 * m)))
      (Real.sqrt_nonneg (C2ks * T * ((N : ℝ) ^ (2 * k - 2))⁻¹))]
  calc √(∑' w : ℤ, f w ^ 2) * √(∑' w : ℤ, g w ^ 2)
      ≤ √(C2k * 2 ^ k * T ^ (k - 2 * m) * r ^ (2 * m) +
          C2ks * T * ((N : ℝ) ^ (2 * k - 2))⁻¹) * √Cexp :=
        mul_le_mul (Real.sqrt_le_sqrt hf_bd) (Real.sqrt_le_sqrt hg_bd)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ (√(C2k * 2 ^ k * T ^ (k - 2 * m) * r ^ (2 * m)) +
          √(C2ks * T * ((N : ℝ) ^ (2 * k - 2))⁻¹)) * √Cexp :=
        mul_le_mul_of_nonneg_right hsqrt_add (Real.sqrt_nonneg _)
    _ = (√(C2k * 2 ^ k * T ^ (k - 2 * m)) * r ^ m +
          √(C2ks * T) * ((N : ℝ) ^ (k - 1))⁻¹) * √Cexp := by
        rw [hsq1, hsq2]
    _ = Ak * r ^ m + Bk * ((N : ℝ) ^ (k - 1))⁻¹ := by dsimp only [Ak, Bk]; ring

/-- Spatial $L^{32}$ `lintegral` increment bound for `duhamelInitTerm` under a Hölder-type
$L^{32}$ initial-data increment hypothesis with exponent `32 * u`. -/
lemma duhamelInitTerm_space_lintegral_rpow32_of_holder {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {s u κ₀ C₀ : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) (_hu : u ∈ Ioo (0 : ℝ) (1 / 2))
    (hκ₀ : 0 ≤ κ₀) (hC₀ : 0 ≤ C₀)
    (hInit_bd : ∀ x y : ℤ,
      Integrable (fun om ↦ |Z 0 x om - Z 0 y om| ^ 32) μ ∧
      ∫ om, |Z 0 x om - Z 0 y om| ^ 32 ∂μ ≤
        C₀ * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) ^ (32 * u) *
          Real.exp (16 * κ₀ * (|(x : ℝ)| + |(y : ℝ)|) / (N : ℝ)))
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (x x' : ℤ) :
    let Kexp : ℝ := 2 * Real.exp (α * κ₀ ^ 2 * Real.cosh κ₀ * T / 2)
    let A_init : ℝ := Kexp ^ 32 * C₀
    ∫⁻ om, ENNReal.ofReal
      (|duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s) x' (Z' 0 · om) -
        duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s) x (Z' 0 · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal
        (A_init * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ (32 * u) *
          (Real.exp (32 * κ₀ * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)))) := by
  intro Kexp A_init
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT.le
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hZ0_m : ∀ z : ℤ, Measurable (Z' 0 z) := fun z ↦
    (hU.Z'_sm 0 ⟨le_rfl, hTN_nn⟩ z).measurable.mono (𝒢.le 0) le_rfl
  let W : ℤ → ℝ := fun w ↦
    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w *
      Real.exp (κ₀ * |(w : ℝ)| / (N : ℝ))
  let G : ℤ → Ω → ℝ := fun w om ↦
    Real.exp (-κ₀ * |(w : ℝ)| / (N : ℝ)) * (Z' 0 (x' - w) om - Z' 0 (x - w) om)
  have hG_m : ∀ w : ℤ, Measurable (G w) := fun w ↦
    measurable_const.mul ((hZ0_m (x' - w)).sub (hZ0_m (x - w)))
  have hW_nn : ∀ w : ℤ, 0 ≤ W w := fun w ↦
    mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le
  have hW_sum_r : Summable W := by
    simpa only [W, mul_div_assoc, div_mul_eq_mul_div] using
      DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs
        α ((N : ℝ) ^ 2 * s) (κ₀ / (N : ℝ))
  have hKexp_nn : 0 ≤ Kexp := by dsimp only [Kexp]; positivity
  have hW_tsum : ∑' w : ℤ, W w ≤ Kexp :=
    (tsum_discreteHeatKernel_mul_exp_abs_rescaled_zero_le hα hs0 hκ₀ hN).trans
      (by dsimp only [Kexp]; gcongr)
  have hW_sum : (∑' w : ℤ, ENNReal.ofReal (W w)) ≤ ENNReal.ofReal Kexp :=
    (ennreal_ofReal_tsum_le hW_nn hW_sum_r).trans (ENNReal.ofReal_le_ofReal hW_tsum)
  let dX : ℝ := |(x' : ℝ) - (x : ℝ)| / (N : ℝ)
  let E_hi : ℝ := Real.exp (32 * κ₀ * |(x' : ℝ)| / (N : ℝ)) +
    Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ))
  have hC_G_nn : 0 ≤ Kexp * C₀ * dX ^ (32 * u) * E_hi := by
    have : 0 ≤ dX := by dsimp only [dX]; positivity
    have : 0 ≤ E_hi := by dsimp only [E_hi]; positivity
    positivity
  have hG_bd : ∀ w : ℤ, ∫⁻ om, ENNReal.ofReal (|G w om| ^ 32) ∂μ ≤
      ENNReal.ofReal (C₀ * dX ^ (32 * u) * E_hi) := fun w ↦ by
    have hinit := hInit_bd (x' - w) (x - w)
    have hae_eq : (fun om ↦ |Z' 0 (x' - w) om - Z' 0 (x - w) om| ^ 32) =ᵐ[μ]
        fun om ↦ |Z 0 (x' - w) om - Z 0 (x - w) om| ^ 32 := by
      have hgood : ∀ᵐ om ∂μ, om ∈ Good := by rw [ae_iff]; exact hU.good_null
      filter_upwards [hgood] with om hom
      rw [hU.Z'_eq 0 (x' - w) om hom, hU.Z'_eq 0 (x - w) om hom]
    have hrew : (fun om ↦ |G w om| ^ 32) = fun om ↦
        Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ))) *
          |Z' 0 (x' - w) om - Z' 0 (x - w) om| ^ 32 := by
      ext om; dsimp only [G]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hint_Z' : Integrable (fun om ↦ |Z' 0 (x' - w) om - Z' 0 (x - w) om| ^ 32) μ :=
      hinit.1.congr hae_eq.symm
    have hint_G : Integrable (fun om ↦ |G w om| ^ 32) μ := by
      rw [hrew]; exact hint_Z'.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_G (.of_forall fun _ ↦ by positivity), hrew,
      integral_const_mul, integral_congr_ae hae_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff_eq : (|(((x' - w) - (x - w) : ℤ) : ℝ)| / (N : ℝ)) = dX := by
      dsimp only [dX]; push_cast; ring_nf
    have htri : |((x' - w : ℤ) : ℝ)| + |((x - w : ℤ) : ℝ)| ≤
        |(x' : ℝ)| + |(x : ℝ)| + 2 * |(w : ℝ)| := by
      push_cast; linarith [abs_sub (x' : ℝ) (w : ℝ), abs_sub (x : ℝ) (w : ℝ)]
    have hexp_tri :
        Real.exp (16 * κ₀ * (|((x' - w : ℤ) : ℝ)| + |((x - w : ℤ) : ℝ)|) / (N : ℝ)) ≤
          Real.exp (32 * κ₀ * |(w : ℝ)| / (N : ℝ)) * E_hi := by
      let a' : ℝ := Real.exp (16 * κ₀ * |(x' : ℝ)| / (N : ℝ))
      let b' : ℝ := Real.exp (16 * κ₀ * |(x : ℝ)| / (N : ℝ))
      have hab_sq : a' * b' ≤ a' ^ 2 + b' ^ 2 := by nlinarith [sq_nonneg (a' - b')]
      have ha2 : a' ^ 2 = Real.exp (32 * κ₀ * |(x' : ℝ)| / (N : ℝ)) := by
        dsimp only [a']; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hb2 : b' ^ 2 = Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)) := by
        dsimp only [b']; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hexp1 := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 16 * κ₀)) hN_pos.le)
      have hsplit :
          Real.exp (16 * κ₀ * (|(x' : ℝ)| + |(x : ℝ)| + 2 * |(w : ℝ)|) / (N : ℝ)) =
            Real.exp (32 * κ₀ * |(w : ℝ)| / (N : ℝ)) * (a' * b') := by
        dsimp only [a', b']; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hsplit] at hexp1
      refine hexp1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      exact hab_sq.trans_eq (by rw [ha2, hb2])
    have hbd_w := hinit.2
    rw [hdiff_eq] at hbd_w
    have hcan : Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ))) *
        Real.exp (32 * κ₀ * |(w : ℝ)| / (N : ℝ)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ))) *
          ∫ om, |Z 0 (x' - w) om - Z 0 (x - w) om| ^ 32 ∂μ
        ≤ Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ))) *
            (C₀ * dX ^ (32 * u) * Real.exp
              (16 * κ₀ * (|((x' - w : ℤ) : ℝ)| + |((x - w : ℤ) : ℝ)|) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hbd_w (Real.exp_pos _).le
      _ ≤ Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ))) *
            (C₀ * dX ^ (32 * u) *
              (Real.exp (32 * κ₀ * |(w : ℝ)| / (N : ℝ)) * E_hi)) := by
          have : 0 ≤ C₀ * dX ^ (32 * u) := by
            have : 0 ≤ dX := by dsimp only [dX]; positivity
            positivity
          gcongr
      _ = (Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ))) *
            Real.exp (32 * κ₀ * |(w : ℝ)| / (N : ℝ))) *
            (C₀ * dX ^ (32 * u) * E_hi) := by ring
      _ = C₀ * dX ^ (32 * u) * E_hi := by rw [hcan, one_mul]
  have hG_sum :
      (∑' w : ℤ, ENNReal.ofReal (W w) * ∫⁻ om, ENNReal.ofReal (|G w om| ^ 32) ∂μ) ≤
        ENNReal.ofReal (Kexp * C₀ * dX ^ (32 * u) * E_hi) := by
    calc ∑' w : ℤ, ENNReal.ofReal (W w) * ∫⁻ om, ENNReal.ofReal (|G w om| ^ 32) ∂μ
        ≤ ∑' w : ℤ, ENNReal.ofReal (W w) * ENNReal.ofReal (C₀ * dX ^ (32 * u) * E_hi) :=
          tsum_le_tsum fun w ↦ mul_le_mul_of_nonneg_left (hG_bd w) zero_le
      _ = (∑' w : ℤ, ENNReal.ofReal (W w)) * ENNReal.ofReal (C₀ * dX ^ (32 * u) * E_hi) :=
          ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal Kexp * ENNReal.ofReal (C₀ * dX ^ (32 * u) * E_hi) := by gcongr
      _ = ENNReal.ofReal (Kexp * C₀ * dX ^ (32 * u) * E_hi) := by
          rw [← ENNReal.ofReal_mul hKexp_nn]; congr 1; ring
  have hlin := lintegral_rpow32_tsum_count_le hKexp_nn hC_G_nn W G hG_m hW_sum hG_sum
  have hae_pt : ∀ᵐ om ∂μ,
      ENNReal.ofReal
          (|duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s) x' (Z' 0 · om) -
            duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s) x (Z' 0 · om)| ^ 32) ≤
        (∑' w : ℤ, ENNReal.ofReal (W w) * ENNReal.ofReal |G w om|) ^ (32 : ℝ) := by
    filter_upwards [hZ_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩
    have hsum_z : ∀ z : ℤ, Summable fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (z - y) * Z' 0 y om := fun z ↦ by
      have hbase := summable_discreteHeatKernel_sub_exp_raw (α := α) (τ := (N : ℝ) ^ 2 * s)
        hβ hN_pos z
      refine Summable.of_norm_bounded (hbase.mul_left Cω) fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (z - y) * |Z' 0 y om|
          ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (z - y) *
              (Cω * Real.exp (β * |(y : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (hZ 0 ⟨le_rfl, hTN_nn⟩ y)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ = _ := by ring
    have heq_w : duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s) x' (Z' 0 · om) -
        duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s) x (Z' 0 · om) =
        ∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w *
          (Z' 0 (x' - w) om - Z' 0 (x - w) om) := by
      simp only [duhamelInitTerm_def, sub_zero]
      have hz_eq : ∀ z : ℤ,
          (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) (z - y) *
            Z' 0 y om) =
            ∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w *
              Z' 0 (z - w) om := fun z ↦ by
        simpa only [Equiv.subLeft_apply, sub_sub_cancel] using
          (Equiv.subLeft z).tsum_eq
            (fun w ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w * Z' 0 (z - w) om)
      have hz_sum : ∀ z : ℤ, Summable fun w : ℤ ↦
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w * Z' 0 (z - w) om := fun z ↦
        ((Equiv.subLeft z).summable_iff (f := fun w ↦
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w * Z' 0 (z - w) om)).mp (by
          simpa only [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel] using hsum_z z)
      rw [hz_eq x', hz_eq x, ← (hz_sum x').tsum_sub (hz_sum x)]
      exact tsum_congr fun w ↦ by ring
    have hWG : ∀ w : ℤ, W w * |G w om| =
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w *
          |Z' 0 (x' - w) om - Z' 0 (x - w) om| := fun w ↦ by
      dsimp only [W, G]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, ← mul_assoc (Real.exp _),
        ← Real.exp_add,
        show κ₀ * |(w : ℝ)| / (N : ℝ) + -κ₀ * |(w : ℝ)| / (N : ℝ) = 0 by ring,
        Real.exp_zero, one_mul]
    have hsum_WG : Summable fun w : ℤ ↦ W w * |G w om| := by
      have hsub : ∀ z : ℤ, Summable fun w : ℤ ↦
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w *
            |Z' 0 (z - w) om| := fun z ↦ by
        have hbase : Summable fun w : ℤ ↦
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w *
              Real.exp (β * |(w : ℝ)|) :=
          DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * s) β
        refine Summable.of_nonneg_of_le
          (fun w ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (abs_nonneg _))
          (fun w ↦ ?_) (hbase.mul_left (Cω * Real.exp (β * |(z : ℝ)|)))
        have hZ_bd := hZ 0 ⟨le_rfl, hTN_nn⟩ (z - w)
        have htri : |((z - w : ℤ) : ℝ)| ≤ |(z : ℝ)| + |(w : ℝ)| := by
          push_cast; exact abs_sub _ _
        have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hβ)
        rw [mul_add, Real.exp_add] at hexp
        calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w * |Z' 0 (z - w) om|
            ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w *
                (Cω * (Real.exp (β * |(z : ℝ)|) * Real.exp (β * |(w : ℝ)|))) :=
              mul_le_mul_of_nonneg_left (hZ_bd.trans (mul_le_mul_of_nonneg_left hexp hCω))
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          _ = _ := by ring
      refine Summable.of_nonneg_of_le (fun w ↦ mul_nonneg (hW_nn w) (abs_nonneg _))
        (fun w ↦ ?_) ((hsub x').add (hsub x))
      rw [hWG w]
      calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w *
            |Z' 0 (x' - w) om - Z' 0 (x - w) om|
          ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w *
              (|Z' 0 (x' - w) om| + |Z' 0 (x - w) om|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ = _ := by ring
    have hnorm : Summable fun w : ℤ ↦
        ‖DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s) w *
          (Z' 0 (x' - w) om - Z' 0 (x - w) om)‖ := by
      refine hsum_WG.congr fun w ↦ ?_
      rw [hWG w, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
    have habs_le : |duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s) x' (Z' 0 · om) -
          duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s) x (Z' 0 · om)| ≤
        ∑' w : ℤ, W w * |G w om| := by
      rw [heq_w, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hnorm).trans_eq (tsum_congr fun w ↦ ?_)
      rw [hWG w, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
    have h1 : ENNReal.ofReal |duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s) x' (Z' 0 · om) -
          duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s) x (Z' 0 · om)| ≤
        ∑' w : ℤ, ENNReal.ofReal (W w) * ENNReal.ofReal |G w om| := by
      refine (ENNReal.ofReal_le_ofReal habs_le).trans ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun w ↦ mul_nonneg (hW_nn w) (abs_nonneg _)) hsum_WG]
      exact le_of_eq (tsum_congr fun w ↦ ENNReal.ofReal_mul (hW_nn w))
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 32)
    rwa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 32),
      show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  refine (lintegral_mono_ae hae_pt).trans (hlin.trans (ENNReal.ofReal_le_ofReal ?_))
  refine le_of_eq ?_
  dsimp only [A_init, dX, E_hi]
  ring

private lemma abs_sum_latticeBox_sub_tsum_le {g b : ℤ → ℝ} {K : ℝ} (L : ℕ)
    (hg : Summable g) (hb : Summable b) (hpt : ∀ v : ℤ, ‖g v‖ ≤ K * b v) :
    |∑ v ∈ DiscreteHeat.latticeBox L, g v - ∑' v : ℤ, g v| ≤
      K * ((∑' v : ℤ, b v) - ∑ v ∈ DiscreteHeat.latticeBox L, b v) := by
  let s := DiscreteHeat.latticeBox L
  have hsplit : ∀ f : ℤ → ℝ, Summable f →
      Summable (fun v ↦ if v ∈ s then 0 else f v) ∧
      (∑' v : ℤ, f v) - ∑ v ∈ s, f v = ∑' v : ℤ, if v ∈ s then 0 else f v := by
    intro f hf
    have hfin : Summable (fun v ↦ if v ∈ s then f v else 0) :=
      summable_of_ne_finset_zero (s := s) fun v hv ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hv
    refine ⟨(hf.sub hfin).congr fun v ↦ by split_ifs <;> ring, ?_⟩
    have hs_eq : ∑ v ∈ s, f v = ∑' v : ℤ, if v ∈ s then f v else 0 := by
      rw [tsum_eq_sum (s := s) fun v hv ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      exact Finset.sum_congr rfl fun v hv ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hv h).symm
    rw [hs_eq, ← hf.tsum_sub hfin]
    exact tsum_congr fun v ↦ by split_ifs <;> ring
  obtain ⟨hgout, hgsub⟩ := hsplit g hg
  obtain ⟨hbout, hbsub⟩ := hsplit b hb
  rw [← abs_neg, neg_sub, hgsub, ← Real.norm_eq_abs, hbsub]
  refine (norm_tsum_le_tsum_norm hgout.norm).trans
    ((hgout.norm.tsum_le_tsum (fun v ↦ ?_) (hbout.mul_left K)).trans_eq (by rw [tsum_mul_left]))
  split_ifs
  · simp
  · exact hpt v

/-- Temporal $L^{32}$ `lintegral` increment bound for `duhamelInitTerm` under an order-$14$
Hölder-type $L^{32}$ initial-data increment hypothesis, yielding $O((s_2 - s_1)^4 + N^{-13})$. -/
lemma duhamelInitTerm_time_lintegral_rpow32_of_holder {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {s₁ s₂ κ₀ C₀ : ℝ} (hs1 : 0 ≤ s₁) (hs12 : s₁ ≤ s₂) (hs2T : s₂ ≤ T)
    (hκ₀ : 0 ≤ κ₀) (hC₀ : 0 ≤ C₀)
    (hInit_bd : ∀ x y : ℤ,
      Integrable (fun om ↦ |Z 0 x om - Z 0 y om| ^ 32) μ ∧
      ∫ om, |Z 0 x om - Z 0 y om| ^ 32 ∂μ ≤
        C₀ * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) ^ (14 : ℝ) *
          Real.exp (16 * κ₀ * (|(x : ℝ)| + |(y : ℝ)|) / (N : ℝ)))
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    let Kexp : ℝ := 2 * Real.exp (α * κ₀ ^ 2 * Real.cosh κ₀ * T / 2)
    let C28 : ℝ := 2 * ((Nat.factorial 28 : ℕ) : ℝ) * Real.exp (α * Real.cosh 1 / 2)
    let C28s : ℝ :=
      ((Nat.factorial 28 : ℕ) : ℝ) * α * Real.cosh 1 * Real.exp (α * Real.cosh 1)
    let Cexp2 : ℝ := 2 * Real.exp (α * (2 * κ₀) ^ 2 * Real.cosh (2 * κ₀) * T / 2)
    let A14 : ℝ := √(C28 * 2 ^ 14 * T ^ 6) * √Cexp2
    let B14 : ℝ := √(C28s * T) * √Cexp2
    let A_it : ℝ := Kexp ^ 63 * C₀ * A14
    let B_it : ℝ := Kexp ^ 63 * C₀ * B14
    ∫⁻ om, ENNReal.ofReal
      (|duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s₂) x (Z' 0 · om) -
        duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s₁) x (Z' 0 · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal
        ((A_it * (s₂ - s₁) ^ 4 + B_it * ((N : ℝ) ^ 13)⁻¹) *
          Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ))) := by
  intro Kexp C28 C28s Cexp2 A14 B14 A_it B_it
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT.le
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hZ0_m : ∀ z : ℤ, Measurable (Z' 0 z) := fun z ↦
    (hU.Z'_sm 0 ⟨le_rfl, hTN_nn⟩ z).measurable.mono (𝒢.le 0) le_rfl
  let dt : ℝ := s₂ - s₁
  have hdt0 : 0 ≤ dt := sub_nonneg.mpr hs12
  have hdtT : dt ≤ T := by dsimp only [dt]; linarith
  let p₁ : ℤ → ℝ := fun w ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * dt) w
  let p₂ : ℤ → ℝ := fun v ↦ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) v
  let F_L : ℕ → Ω → ℝ := fun L om ↦ ∑ w ∈ DiscreteHeat.latticeBox L, p₁ w *
    ∑ v ∈ DiscreteHeat.latticeBox L, p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om)
  let g : Ω → ℝ := fun om ↦
    duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s₂) x (Z' 0 · om) -
      duhamelInitTerm α 0 ((N : ℝ) ^ 2 * s₁) x (Z' 0 · om)
  have hF_m : ∀ L, Measurable (F_L L) := fun L ↦
    Finset.measurable_sum _ fun w _ ↦ measurable_const.mul
      (Finset.measurable_sum _ fun v _ ↦ measurable_const.mul
        ((hZ0_m (x - w - v)).sub (hZ0_m (x - v))))
  have hlim : ∀ᵐ om ∂μ, Tendsto (fun L : ℕ ↦ F_L L om) atTop (𝓝 (g om)) := by
    filter_upwards [hZ_ae] with om ⟨Cω, β, hCω, hβ, hZ⟩
    have hsum_p2_exp : Summable fun v : ℤ ↦ p₂ v * Real.exp (β * |(v : ℝ)|) :=
      DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * s₁) β
    have hsum_p1_exp : Summable fun w : ℤ ↦ p₁ w * Real.exp (β * |(w : ℝ)|) :=
      DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * dt) β
    have hS1_sum : ∀ w : ℤ, Summable fun v : ℤ ↦
        p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om) := fun w ↦ by
      refine Summable.of_norm_bounded
        (hsum_p2_exp.mul_left (Cω * (Real.exp (β * |((x - w : ℤ) : ℝ)|) +
          Real.exp (β * |(x : ℝ)|)))) fun v ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      have htri1 : |((x - w - v : ℤ) : ℝ)| ≤ |((x - w : ℤ) : ℝ)| + |(v : ℝ)| := by
        push_cast; exact abs_sub _ _
      have htri2 : |((x - v : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(v : ℝ)| := by
        push_cast; exact abs_sub _ _
      have hz1 := (hZ 0 ⟨le_rfl, hTN_nn⟩ (x - w - v)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left htri1 hβ)) hCω)
      have hz2 := (hZ 0 ⟨le_rfl, hTN_nn⟩ (x - v)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left htri2 hβ)) hCω)
      rw [mul_add, Real.exp_add] at hz1 hz2
      calc p₂ v * |Z' 0 (x - w - v) om - Z' 0 (x - v) om|
          ≤ p₂ v * (|Z' 0 (x - w - v) om| + |Z' 0 (x - v) om|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ ≤ p₂ v *
              (Cω * (Real.exp (β * |((x - w : ℤ) : ℝ)|) * Real.exp (β * |(v : ℝ)|)) +
                Cω * (Real.exp (β * |(x : ℝ)|) * Real.exp (β * |(v : ℝ)|))) :=
            mul_le_mul_of_nonneg_left (add_le_add hz1 hz2)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ = _ := by ring
    let S_w : ℤ → ℝ :=
      fun w ↦ ∑' v : ℤ, p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om)
    have htri3 : ∀ a b c : ℤ,
        |((a - b - c : ℤ) : ℝ)| ≤ |(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)| := fun a b c ↦ by
      push_cast; exact (abs_sub ((a : ℝ) - b) c).trans (add_le_add (abs_sub _ _) le_rfl)
    have hpt_diff : ∀ w v : ℤ, ‖p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om)‖ ≤
        (2 * Cω * Real.exp (β * |(x : ℝ)|) * Real.exp (β * |(w : ℝ)|)) *
          (p₂ v * Real.exp (β * |(v : ℝ)|)) := fun w v ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      have htri2 : |((x - v : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(w : ℝ)| + |(v : ℝ)| := by
        push_cast; linarith [abs_sub (x : ℝ) (v : ℝ), abs_nonneg (w : ℝ)]
      have hz1 := (hZ 0 ⟨le_rfl, hTN_nn⟩ (x - w - v)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (htri3 x w v) hβ)) hCω)
      have hz2 := (hZ 0 ⟨le_rfl, hTN_nn⟩ (x - v)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left htri2 hβ)) hCω)
      have hexp_eq : Real.exp (β * (|(x : ℝ)| + |(w : ℝ)| + |(v : ℝ)|)) =
          Real.exp (β * |(x : ℝ)|) * Real.exp (β * |(w : ℝ)|) *
            Real.exp (β * |(v : ℝ)|) := by
        rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
      rw [hexp_eq] at hz1 hz2
      calc p₂ v * |Z' 0 (x - w - v) om - Z' 0 (x - v) om|
          ≤ p₂ v * (|Z' 0 (x - w - v) om| + |Z' 0 (x - v) om|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ ≤ p₂ v * (2 * Cω * (Real.exp (β * |(x : ℝ)|) * Real.exp (β * |(w : ℝ)|) *
              Real.exp (β * |(v : ℝ)|))) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ = _ := by ring
    have hS_w_bd : ∀ w : ℤ, |S_w w| ≤
        (2 * Cω * Real.exp (β * |(x : ℝ)|) *
          ∑' v : ℤ, p₂ v * Real.exp (β * |(v : ℝ)|)) *
          Real.exp (β * |(w : ℝ)|) := fun w ↦ by
      have hnorm : Summable fun v : ℤ ↦
          ‖p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om)‖ := (hS1_sum w).norm
      refine (norm_tsum_le_tsum_norm hnorm).trans
        ((hnorm.tsum_le_tsum (hpt_diff w) (hsum_p2_exp.mul_left _)).trans_eq ?_)
      rw [tsum_mul_left]; ring
    have houter_sum : Summable fun w : ℤ ↦ p₁ w * S_w w := by
      refine Summable.of_norm_bounded (g := fun w ↦
          (2 * Cω * Real.exp (β * |(x : ℝ)|) *
            ∑' v : ℤ, p₂ v * Real.exp (β * |(v : ℝ)|)) *
            (p₁ w * Real.exp (β * |(w : ℝ)|))) (hsum_p1_exp.mul_left _) fun w ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      exact (mul_le_mul_of_nonneg_left (hS_w_bd w)
        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)).trans_eq (by ring)
    have hg_eq : g om = ∑' w : ℤ, p₁ w * S_w w := by
      dsimp only [g]; simp only [duhamelInitTerm_def]
      rw [sub_zero, sub_zero]
      let H : ℤ → ℤ → ℝ := fun y w ↦ p₂ ((x - y) - w) * p₁ w * Z' 0 y om
      let H' : ℤ → ℤ → ℝ := fun u w ↦ p₂ u * p₁ w * Z' 0 (x - w - u) om
      have hH'_sum : Summable (Function.uncurry H') := by
        refine summable_prod_of_abs_le_mul
          (hsum_p2_exp.mul_left (Cω * Real.exp (β * |(x : ℝ)|))) hsum_p1_exp
          (fun _ ↦ mul_nonneg (mul_nonneg hCω (Real.exp_pos _).le)
            (mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le))
          (fun _ ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
          fun u w ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _),
          abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
        have hz := (hZ 0 ⟨le_rfl, hTN_nn⟩ (x - w - u)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (htri3 x w u) hβ)) hCω)
        rw [mul_add, mul_add, Real.exp_add, Real.exp_add] at hz
        calc p₂ u * p₁ w * |Z' 0 (x - w - u) om|
            ≤ p₂ u * p₁ w * (Cω * (Real.exp (β * |(x : ℝ)|) *
                Real.exp (β * |(w : ℝ)|) * Real.exp (β * |(u : ℝ)|))) :=
              mul_le_mul_of_nonneg_left hz (mul_nonneg
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
          _ = _ := by ring
      let e_pair : ℤ × ℤ ≃ ℤ × ℤ :=
        { toFun := fun q ↦ (x - q.2 - q.1, q.2)
          invFun := fun p ↦ (x - p.2 - p.1, p.2)
          left_inv := fun q ↦ Prod.ext (by dsimp; omega) rfl
          right_inv := fun p ↦ Prod.ext (by dsimp; omega) rfl }
      have hH_sum : Summable (Function.uncurry H) := by
        rw [← e_pair.summable_iff]
        refine hH'_sum.congr fun q ↦ ?_
        simp only [Function.comp_def, e_pair, Equiv.coe_fn_mk, H, H', Function.uncurry_apply_pair]
        rw [show x - (x - q.2 - q.1) - q.2 = q.1 by omega]; rfl
      have hcomm := hH_sum.tsum_comm
      have hrow_y : ∀ y : ℤ, (∑' w : ℤ, H y w) =
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) * Z' 0 y om :=
        fun y ↦ by
          dsimp only [H]
          rw [show (fun w : ℤ ↦ p₂ ((x - y) - w) * p₁ w * Z' 0 y om) =
              fun w ↦ (p₂ ((x - y) - w) * p₁ w) * Z' 0 y om by rfl, tsum_mul_right]
          congr 1
          exact (DiscreteHeat.tsum_discreteHeatKernel_conv hα
            (mul_nonneg (sq_nonneg _) hs1) (mul_nonneg (sq_nonneg _) hdt0) (x - y)).trans (by
            rw [show (N : ℝ) ^ 2 * s₁ + (N : ℝ) ^ 2 * dt = (N : ℝ) ^ 2 * s₂ by
              dsimp only [dt]; ring])
      have hcol_w : ∀ w : ℤ, (∑' y : ℤ, H y w) =
          p₁ w * ∑' v : ℤ, p₂ v * Z' 0 (x - w - v) om := fun w ↦ by
        dsimp only [H]
        rw [show (fun y : ℤ ↦ p₂ (x - y - w) * p₁ w * Z' 0 y om) =
            fun y ↦ p₁ w * (p₂ ((x - w) - y) * Z' 0 y om) by
          ext y; rw [show x - y - w = x - w - y by omega]; ring, tsum_mul_left]
        congr 1
        simpa only [Equiv.subLeft_apply, sub_sub_cancel] using
          (Equiv.subLeft (x - w)).tsum_eq (fun v ↦ p₂ v * Z' 0 (x - w - v) om)
      have ht2 : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₂) (x - y) *
            Z' 0 y om) = ∑' w : ℤ, p₁ w * ∑' v : ℤ, p₂ v * Z' 0 (x - w - v) om := by
        calc _ = ∑' y : ℤ, ∑' w : ℤ, H y w := tsum_congr fun y ↦ (hrow_y y).symm
          _ = ∑' w : ℤ, ∑' y : ℤ, H y w := hcomm.symm
          _ = _ := tsum_congr hcol_w
      have h_single : ∀ z : ℤ, Summable fun v : ℤ ↦ p₂ v * Z' 0 (z - v) om := fun z ↦ by
        refine Summable.of_norm_bounded (hsum_p2_exp.mul_left (Cω * Real.exp (β * |(z : ℝ)|)))
          fun v ↦ ?_
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
        have htri : |((z - v : ℤ) : ℝ)| ≤ |(z : ℝ)| + |(v : ℝ)| := by
          push_cast; exact abs_sub _ _
        have hz := (hZ 0 ⟨le_rfl, hTN_nn⟩ (z - v)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left htri hβ)) hCω)
        rw [mul_add, Real.exp_add] at hz
        calc p₂ v * |Z' 0 (z - v) om|
            ≤ p₂ v * (Cω * (Real.exp (β * |(z : ℝ)|) * Real.exp (β * |(v : ℝ)|))) :=
              mul_le_mul_of_nonneg_left hz (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          _ = _ := by ring
      have ht1 : (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * s₁) (x - y) *
            Z' 0 y om) = ∑' w : ℤ, p₁ w * ∑' v : ℤ, p₂ v * Z' 0 (x - v) om := by
        rw [tsum_mul_right,
          DiscreteHeat.tsum_discreteHeatKernel hα (mul_nonneg (sq_nonneg _) hdt0), one_mul]
        simpa only [Equiv.subLeft_apply, sub_sub_cancel] using
          (Equiv.subLeft x).tsum_eq (fun v ↦ p₂ v * Z' 0 (x - v) om)
      have hsum_A : Summable fun w : ℤ ↦
          p₁ w * ∑' v : ℤ, p₂ v * Z' 0 (x - w - v) om := by
        have hS_a_bd : ∀ w : ℤ, |∑' v : ℤ, p₂ v * Z' 0 (x - w - v) om| ≤
            (Cω * Real.exp (β * |(x : ℝ)|) *
              ∑' v : ℤ, p₂ v * Real.exp (β * |(v : ℝ)|)) *
              Real.exp (β * |(w : ℝ)|) := fun w ↦ by
          refine (norm_tsum_le_tsum_norm (h_single (x - w)).norm).trans ?_
          refine ((h_single (x - w)).norm.tsum_le_tsum (fun v ↦ ?_)
            (hsum_p2_exp.mul_left (Cω * Real.exp (β * |(x : ℝ)|) *
              Real.exp (β * |(w : ℝ)|)))).trans_eq ?_
          · rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
            have hz := (hZ 0 ⟨le_rfl, hTN_nn⟩ (x - w - v)).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (htri3 x w v) hβ)) hCω)
            rw [mul_add, mul_add, Real.exp_add, Real.exp_add] at hz
            calc p₂ v * |Z' 0 (x - w - v) om|
                ≤ p₂ v * (Cω * (Real.exp (β * |(x : ℝ)|) * Real.exp (β * |(w : ℝ)|) *
                    Real.exp (β * |(v : ℝ)|))) :=
                  mul_le_mul_of_nonneg_left hz (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
              _ = _ := by ring
          · rw [tsum_mul_left]; ring
        refine Summable.of_norm_bounded (hsum_p1_exp.mul_left
          (Cω * Real.exp (β * |(x : ℝ)|) * ∑' v : ℤ, p₂ v * Real.exp (β * |(v : ℝ)|)))
          fun w ↦ ?_
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
        exact (mul_le_mul_of_nonneg_left (hS_a_bd w)
          (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)).trans_eq (by ring)
      have hsum_B : Summable fun w : ℤ ↦ p₁ w * ∑' v : ℤ, p₂ v * Z' 0 (x - v) om :=
        (DiscreteHeat.summable_discreteHeatKernel α _).mul_right _
      rw [ht2, ht1, ← hsum_A.tsum_sub hsum_B]
      exact tsum_congr fun w ↦ by
        rw [← mul_sub, ← (h_single (x - w)).tsum_sub (h_single x)]
        exact congrArg (p₁ w * ·) (tsum_congr fun v ↦ by ring)
    rw [hg_eq]
    have htail1 : Tendsto (fun L : ℕ ↦ ∑ w ∈ DiscreteHeat.latticeBox L, p₁ w *
        (∑ v ∈ DiscreteHeat.latticeBox L,
          p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om) - S_w w)) atTop (𝓝 0) := by
      let C_om : ℝ :=
        2 * Cω * Real.exp (β * |(x : ℝ)|) * ∑' w : ℤ, p₁ w * Real.exp (β * |(w : ℝ)|)
      have hC_om_nn : 0 ≤ C_om := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦
        mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
      let tail_v : ℕ → ℝ := fun L ↦
        (∑' v : ℤ, p₂ v * Real.exp (β * |(v : ℝ)|)) -
          ∑ v ∈ DiscreteHeat.latticeBox L, p₂ v * Real.exp (β * |(v : ℝ)|)
      have htail_v_t : Tendsto tail_v atTop (𝓝 0) := by
        simpa only [tail_v, sub_self] using
          (tendsto_const_nhds (x := ∑' v : ℤ, p₂ v * Real.exp (β * |(v : ℝ)|))).sub
            (tendsto_sum_latticeBox_tsum hsum_p2_exp)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun L ↦ ?_) (by simpa using htail_v_t.const_mul C_om))
      rw [Real.norm_eq_abs]
      have hdiff_v : ∀ w : ℤ,
          |∑ v ∈ DiscreteHeat.latticeBox L,
              p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om) - S_w w| ≤
            2 * Cω * Real.exp (β * |(x : ℝ)|) * Real.exp (β * |(w : ℝ)|) * tail_v L :=
        fun w ↦ abs_sum_latticeBox_sub_tsum_le L (hS1_sum w) hsum_p2_exp (hpt_diff w)
      calc |∑ w ∈ DiscreteHeat.latticeBox L, p₁ w *
              (∑ v ∈ DiscreteHeat.latticeBox L,
                p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om) - S_w w)|
          ≤ ∑ w ∈ DiscreteHeat.latticeBox L, p₁ w *
              |∑ v ∈ DiscreteHeat.latticeBox L,
                p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om) - S_w w| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
        _ ≤ ∑ w ∈ DiscreteHeat.latticeBox L,
              (2 * Cω * Real.exp (β * |(x : ℝ)|) * tail_v L) *
                (p₁ w * Real.exp (β * |(w : ℝ)|)) :=
            Finset.sum_le_sum fun w _ ↦ (mul_le_mul_of_nonneg_left (hdiff_v w)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)).trans_eq (by ring)
        _ = (2 * Cω * Real.exp (β * |(x : ℝ)|) * tail_v L) *
              ∑ w ∈ DiscreteHeat.latticeBox L, p₁ w * Real.exp (β * |(w : ℝ)|) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * Cω * Real.exp (β * |(x : ℝ)|) * tail_v L) *
              ∑' w : ℤ, p₁ w * Real.exp (β * |(w : ℝ)|) := by
            have htail_nn : 0 ≤ tail_v L := by
              dsimp only [tail_v]
              linarith [hsum_p2_exp.sum_le_tsum (DiscreteHeat.latticeBox L) fun _ _ ↦
                mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le]
            gcongr
            exact hsum_p1_exp.sum_le_tsum _ fun _ _ ↦
              mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le
        _ = C_om * tail_v L := by dsimp only [C_om]; ring
    have htail2 : Tendsto (fun L : ℕ ↦ ∑ w ∈ DiscreteHeat.latticeBox L, p₁ w * S_w w)
        atTop (𝓝 (∑' w : ℤ, p₁ w * S_w w)) := tendsto_sum_latticeBox_tsum houter_sum
    have hsum_t : Tendsto (fun L : ℕ ↦
        (∑ w ∈ DiscreteHeat.latticeBox L, p₁ w * (∑ v ∈ DiscreteHeat.latticeBox L,
          p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om) - S_w w)) +
          ∑ w ∈ DiscreteHeat.latticeBox L, p₁ w * S_w w)
        atTop (𝓝 (0 + ∑' w : ℤ, p₁ w * S_w w)) := htail1.add htail2
    rw [zero_add] at hsum_t
    refine hsum_t.congr fun L ↦ ?_
    dsimp only [F_L]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hKexp_nn : 0 ≤ Kexp := by dsimp only [Kexp]; positivity
  have hL_bd : ∀ L : ℕ, Integrable (fun om ↦ |F_L L om| ^ 32) μ ∧
      ∫ om, |F_L L om| ^ 32 ∂μ ≤
        (A_it * dt ^ 4 + B_it * ((N : ℝ) ^ 13)⁻¹) *
          Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)) := fun L ↦ by
    let W : ℤ → ℝ := fun w ↦ p₁ w * Real.exp (κ₀ * |(w : ℝ)| / (N : ℝ))
    let G_L : ℤ → Ω → ℝ := fun w om ↦ Real.exp (-κ₀ * |(w : ℝ)| / (N : ℝ)) *
      ∑ v ∈ DiscreteHeat.latticeBox L, p₂ v * (Z' 0 (x - w - v) om - Z' 0 (x - v) om)
    have hG_m : ∀ w : ℤ, Measurable (G_L w) := fun w ↦
      measurable_const.mul (Finset.measurable_sum _ fun v _ ↦
        measurable_const.mul ((hZ0_m (x - w - v)).sub (hZ0_m (x - v))))
    have hW_nn : ∀ w : ℤ, 0 ≤ W w := fun w ↦
      mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le
    have hW_sum_r : Summable W := by
      simpa only [W, mul_div_assoc, div_mul_eq_mul_div] using
        DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs
          α ((N : ℝ) ^ 2 * dt) (κ₀ / (N : ℝ))
    have hW_tsum : ∑' w : ℤ, W w ≤ Kexp :=
      (tsum_discreteHeatKernel_mul_exp_abs_rescaled_zero_le hα hdt0 hκ₀ hN).trans
        (by dsimp only [Kexp]; gcongr)
    have hW_sum : (∑' w : ℤ, ENNReal.ofReal (W w)) ≤ ENNReal.ofReal Kexp :=
      (ennreal_ofReal_tsum_le hW_nn hW_sum_r).trans (ENNReal.ofReal_le_ofReal hW_tsum)
    have hG_bd : ∀ w : ℤ, ∫⁻ om, ENNReal.ofReal (|G_L w om| ^ 32) ∂μ ≤ ENNReal.ofReal
        (Kexp ^ 32 * C₀ * (|(w : ℝ)| / (N : ℝ)) ^ (14 : ℝ) *
          Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ))) := fun w ↦ by
      let W₂ : ℤ → ℝ := fun v ↦
        if v ∈ DiscreteHeat.latticeBox L then
          p₂ v * Real.exp (κ₀ * |(v : ℝ)| / (N : ℝ)) else 0
      let H₂ : ℤ → Ω → ℝ := fun v om ↦
        Real.exp (-κ₀ * |(v : ℝ)| / (N : ℝ)) * Real.exp (-κ₀ * |(w : ℝ)| / (N : ℝ)) *
          (Z' 0 (x - w - v) om - Z' 0 (x - v) om)
      have hH2_m : ∀ v : ℤ, Measurable (H₂ v) := fun v ↦
        measurable_const.mul ((hZ0_m (x - w - v)).sub (hZ0_m (x - v)))
      have hW2_sum : (∑' v : ℤ, ENNReal.ofReal (W₂ v)) ≤ ENNReal.ofReal Kexp := by
        have hW2_nn : ∀ v, 0 ≤ W₂ v := fun v ↦ by
          dsimp only [W₂]; split_ifs
          · exact mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le
          · exact le_rfl
        have hW2_s : Summable W₂ := summable_of_ne_finset_zero fun v hv ↦ by
          dsimp only [W₂]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hv
        have h0 := tsum_discreteHeatKernel_mul_exp_abs_rescaled_zero_le hα hs1 hκ₀ hN
        have hfin_le : ∑' v : ℤ, W₂ v ≤ Kexp := by
          rw [tsum_eq_sum (s := DiscreteHeat.latticeBox L) fun v hv ↦ by
            dsimp only [W₂]; simp only [hv, ↓reduceIte]]
          have hs2 : Summable fun v : ℤ ↦ p₂ v * Real.exp (κ₀ * |(v : ℝ)| / (N : ℝ)) := by
            simpa only [p₂, mul_div_assoc, div_mul_eq_mul_div] using
              DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs
                α ((N : ℝ) ^ 2 * s₁) (κ₀ / (N : ℝ))
          calc ∑ v ∈ DiscreteHeat.latticeBox L, W₂ v
              = ∑ v ∈ DiscreteHeat.latticeBox L,
                  p₂ v * Real.exp (κ₀ * |(v : ℝ)| / (N : ℝ)) :=
                Finset.sum_congr rfl fun v hv ↦ by dsimp only [W₂]; simp only [hv, ↓reduceIte]
            _ ≤ ∑' v : ℤ, p₂ v * Real.exp (κ₀ * |(v : ℝ)| / (N : ℝ)) :=
                hs2.sum_le_tsum _ fun _ _ ↦ mul_nonneg
                  (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le
            _ ≤ Kexp := h0.trans (by
                dsimp only [Kexp]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
                gcongr; linarith)
        exact (ennreal_ofReal_tsum_le hW2_nn hW2_s).trans (ENNReal.ofReal_le_ofReal hfin_le)
      let C_H2 : ℝ := C₀ * (|(w : ℝ)| / (N : ℝ)) ^ (14 : ℝ) *
        Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ))
      have hH2_bd : ∀ v : ℤ, ∫⁻ om, ENNReal.ofReal (|H₂ v om| ^ 32) ∂μ ≤
          ENNReal.ofReal C_H2 := fun v ↦ by
        have hinit := hInit_bd (x - w - v) (x - v)
        have hae_eq : (fun om ↦ |Z' 0 (x - w - v) om - Z' 0 (x - v) om| ^ 32) =ᵐ[μ]
            fun om ↦ |Z 0 (x - w - v) om - Z 0 (x - v) om| ^ 32 := by
          have hgood : ∀ᵐ om ∂μ, om ∈ Good := by rw [ae_iff]; exact hU.good_null
          filter_upwards [hgood] with om hom
          rw [hU.Z'_eq 0 (x - w - v) om hom, hU.Z'_eq 0 (x - v) om hom]
        have hrew : (fun om ↦ |H₂ v om| ^ 32) = fun om ↦
            (Real.exp (-(32 * κ₀ * |(v : ℝ)| / (N : ℝ))) *
              Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ)))) *
              |Z' 0 (x - w - v) om - Z' 0 (x - v) om| ^ 32 := by
          ext om; dsimp only [H₂]
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
            mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
            (congrArg Real.exp (by push_cast; ring))
            (congrArg Real.exp (by push_cast; ring))) rfl
        have hint_H : Integrable (fun om ↦ |H₂ v om| ^ 32) μ := by
          rw [hrew]; exact (hinit.1.congr hae_eq.symm).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_H (.of_forall fun _ ↦ by positivity),
          hrew, integral_const_mul, integral_congr_ae hae_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiff_eq :
            (|(((x - w - v) - (x - v) : ℤ) : ℝ)| / (N : ℝ)) = |(w : ℝ)| / (N : ℝ) := by
          congr 1; push_cast; ring_nf; rw [abs_neg]
        have htri : |((x - w - v : ℤ) : ℝ)| + |((x - v : ℤ) : ℝ)| ≤
            2 * |(x : ℝ)| + |(w : ℝ)| + 2 * |(v : ℝ)| := by
          push_cast
          linarith [abs_sub ((x : ℝ) - w) v, abs_sub (x : ℝ) w, abs_sub (x : ℝ) v]
        have hbd_v := hinit.2; rw [hdiff_eq] at hbd_v
        have hexp_le : Real.exp (16 * κ₀ * (|((x - w - v : ℤ) : ℝ)| +
              |((x - v : ℤ) : ℝ)|) / (N : ℝ)) ≤
            Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)) *
              Real.exp (32 * κ₀ * |(w : ℝ)| / (N : ℝ)) *
              Real.exp (32 * κ₀ * |(v : ℝ)| / (N : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hdiv := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 16 * κ₀)) hN_pos.le
          have hw_nn : 0 ≤ 16 * κ₀ * |(w : ℝ)| / (N : ℝ) := by positivity
          have heq : (16 * κ₀ * (2 * |(x : ℝ)| + |(w : ℝ)| + 2 * |(v : ℝ)|)) / (N : ℝ) +
                16 * κ₀ * |(w : ℝ)| / (N : ℝ) =
              32 * κ₀ * |(x : ℝ)| / (N : ℝ) + 32 * κ₀ * |(w : ℝ)| / (N : ℝ) +
                32 * κ₀ * |(v : ℝ)| / (N : ℝ) := by ring
          linarith
        have hcan1 : Real.exp (-(32 * κ₀ * |(v : ℝ)| / (N : ℝ))) *
            Real.exp (32 * κ₀ * |(v : ℝ)| / (N : ℝ)) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hcan2 : Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ))) *
            Real.exp (32 * κ₀ * |(w : ℝ)| / (N : ℝ)) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc (Real.exp (-(32 * κ₀ * |(v : ℝ)| / (N : ℝ))) *
              Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ)))) *
              ∫ om, |Z 0 (x - w - v) om - Z 0 (x - v) om| ^ 32 ∂μ
            ≤ (Real.exp (-(32 * κ₀ * |(v : ℝ)| / (N : ℝ))) *
                Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ)))) *
                (C₀ * (|(w : ℝ)| / (N : ℝ)) ^ (14 : ℝ) *
                  (Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)) *
                    Real.exp (32 * κ₀ * |(w : ℝ)| / (N : ℝ)) *
                    Real.exp (32 * κ₀ * |(v : ℝ)| / (N : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (hbd_v.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))) (by positivity)
          _ = (Real.exp (-(32 * κ₀ * |(v : ℝ)| / (N : ℝ))) *
                Real.exp (32 * κ₀ * |(v : ℝ)| / (N : ℝ))) *
                (Real.exp (-(32 * κ₀ * |(w : ℝ)| / (N : ℝ))) *
                  Real.exp (32 * κ₀ * |(w : ℝ)| / (N : ℝ))) * C_H2 := by
              dsimp only [C_H2]; ring
          _ = C_H2 := by rw [hcan1, hcan2, one_mul, one_mul]
      have hH2_sum : (∑' v : ℤ, ENNReal.ofReal (W₂ v) *
            ∫⁻ om, ENNReal.ofReal (|H₂ v om| ^ 32) ∂μ) ≤
          ENNReal.ofReal (Kexp * C_H2) := by
        calc _ ≤ ∑' v : ℤ, ENNReal.ofReal (W₂ v) * ENNReal.ofReal C_H2 :=
              tsum_le_tsum fun v ↦ mul_le_mul_of_nonneg_left (hH2_bd v) zero_le
          _ = (∑' v : ℤ, ENNReal.ofReal (W₂ v)) * ENNReal.ofReal C_H2 :=
              ENNReal.tsum_mul_right
          _ ≤ ENNReal.ofReal Kexp * ENNReal.ofReal C_H2 := by gcongr
          _ = ENNReal.ofReal (Kexp * C_H2) := (ENNReal.ofReal_mul hKexp_nn).symm
      have hlin2 := lintegral_rpow32_tsum_count_le hKexp_nn (by dsimp only [C_H2]; positivity)
        W₂ H₂ hH2_m hW2_sum hH2_sum
      have hpt_G : ∀ om, ENNReal.ofReal (|G_L w om| ^ 32) ≤ (∑' v : ℤ,
            ENNReal.ofReal (W₂ v) * ENNReal.ofReal |H₂ v om|) ^ (32 : ℝ) := fun om ↦ by
        have habs_G : |G_L w om| ≤ ∑' v : ℤ, W₂ v * |H₂ v om| := by
          dsimp only [G_L]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hfin_eq : (∑' v : ℤ, W₂ v * |H₂ v om|) =
              ∑ v ∈ DiscreteHeat.latticeBox L,
                Real.exp (-κ₀ * |(w : ℝ)| / (N : ℝ)) *
                  (p₂ v * |Z' 0 (x - w - v) om - Z' 0 (x - v) om|) := by
            rw [tsum_eq_sum (s := DiscreteHeat.latticeBox L) fun v hv ↦ by
              dsimp only [W₂]; simp only [hv, ↓reduceIte, zero_mul]]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            dsimp only [W₂, H₂]
            simp only [hv, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hcan : Real.exp (κ₀ * |(v : ℝ)| / (N : ℝ)) *
                Real.exp (-κ₀ * |(v : ℝ)| / (N : ℝ)) = 1 := by
              rw [← Real.exp_add]; convert Real.exp_zero; ring
            calc p₂ v * Real.exp (κ₀ * |(v : ℝ)| / (N : ℝ)) *
                  (Real.exp (-κ₀ * |(v : ℝ)| / (N : ℝ)) *
                    Real.exp (-κ₀ * |(w : ℝ)| / (N : ℝ)) *
                    |Z' 0 (x - w - v) om - Z' 0 (x - v) om|)
                = (Real.exp (κ₀ * |(v : ℝ)| / (N : ℝ)) *
                    Real.exp (-κ₀ * |(v : ℝ)| / (N : ℝ))) *
                    Real.exp (-κ₀ * |(w : ℝ)| / (N : ℝ)) *
                    (p₂ v * |Z' 0 (x - w - v) om - Z' 0 (x - v) om|) := by ring
              _ = _ := by rw [hcan, one_mul]
          rw [hfin_eq]
          refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (Real.exp_pos _).le).trans_eq ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by
            rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
        have h1 : ENNReal.ofReal |G_L w om| ≤
            ∑' v : ℤ, ENNReal.ofReal (W₂ v) * ENNReal.ofReal |H₂ v om| := by
          refine (ENNReal.ofReal_le_ofReal habs_G).trans ?_
          have hs_fin : Summable fun v : ℤ ↦ W₂ v * |H₂ v om| :=
            summable_of_ne_finset_zero fun v hv ↦ by
              dsimp only [W₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, zero_mul]
          have hW2_nn : ∀ v, 0 ≤ W₂ v := fun v ↦ by
            dsimp only [W₂]; split_ifs
            · exact mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le
            · exact le_rfl
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun v ↦ mul_nonneg (hW2_nn v) (abs_nonneg _)) hs_fin]
          exact le_of_eq (tsum_congr fun v ↦ ENNReal.ofReal_mul (hW2_nn v))
        have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 32)
        rwa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 32),
          show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      refine (lintegral_mono hpt_G).trans (hlin2.trans (ENNReal.ofReal_le_ofReal ?_))
      dsimp only [C_H2]; ring_nf; exact le_rfl
    have hp14 := tsum_discreteHeatKernel_pow_mul_exp_le hα hκ₀ hdt0 hdtT hN (k := 14) (m := 4)
      (by norm_num) (by norm_num)
    let C_G : ℝ := Kexp ^ 32 * C₀ * (A14 * dt ^ 4 + B14 * ((N : ℝ) ^ 13)⁻¹) *
      Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ))
    have hCG_nn : 0 ≤ C_G := by dsimp only [C_G, A14, B14]; positivity
    have hG_sum : (∑' w : ℤ, ENNReal.ofReal (W w) *
          ∫⁻ om, ENNReal.ofReal (|G_L w om| ^ 32) ∂μ) ≤ ENNReal.ofReal C_G := by
      have hterm_s : ∀ w : ℤ, ENNReal.ofReal (W w) *
            ∫⁻ om, ENNReal.ofReal (|G_L w om| ^ 32) ∂μ ≤ ENNReal.ofReal (Kexp ^ 32 * C₀ *
              Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)) *
                (p₁ w * (|(w : ℝ)| / (N : ℝ)) ^ 14 *
                  Real.exp (κ₀ * |(w : ℝ)| / (N : ℝ)))) := fun w ↦ by
        refine (mul_le_mul_of_nonneg_left (hG_bd w) zero_le).trans ?_
        rw [← ENNReal.ofReal_mul (hW_nn w)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h14 : (|(w : ℝ)| / (N : ℝ)) ^ (14 : ℝ) = (|(w : ℝ)| / (N : ℝ)) ^ 14 :=
          Real.rpow_natCast _ 14
        rw [h14]; dsimp only [W]; ring_nf; exact le_rfl
      refine (tsum_le_tsum hterm_s).trans ?_
      have hnn : ∀ w : ℤ,
          0 ≤ Kexp ^ 32 * C₀ * Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)) *
            (p₁ w * (|(w : ℝ)| / (N : ℝ)) ^ 14 *
              Real.exp (κ₀ * |(w : ℝ)| / (N : ℝ))) := fun w ↦ by
        have := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * dt) w
        positivity
      refine (ennreal_ofReal_tsum_le hnn (hp14.1.mul_left _)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [tsum_mul_left]
      calc Kexp ^ 32 * C₀ * Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)) * ∑' w : ℤ,
              p₁ w * (|(w : ℝ)| / (N : ℝ)) ^ 14 * Real.exp (κ₀ * |(w : ℝ)| / (N : ℝ))
          ≤ Kexp ^ 32 * C₀ * Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)) *
              (A14 * dt ^ 4 + B14 * ((N : ℝ) ^ 13)⁻¹) := by gcongr; exact hp14.2
        _ = C_G := by dsimp only [C_G]; ring
    have hlin := lintegral_rpow32_tsum_count_le hKexp_nn hCG_nn W G_L hG_m hW_sum hG_sum
    have hpt_F : ∀ om, ENNReal.ofReal (|F_L L om| ^ 32) ≤ (∑' w : ℤ,
          ENNReal.ofReal (W w) * ENNReal.ofReal |G_L w om|) ^ (32 : ℝ) := fun om ↦ by
      have habs_F : |F_L L om| ≤ ∑ w ∈ DiscreteHeat.latticeBox L, W w * |G_L w om| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
        dsimp only [W, G_L]
        rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _),
          abs_mul, abs_of_pos (Real.exp_pos _)]
        rw [← one_mul (p₁ w * _), ← (by rw [← Real.exp_add]; convert Real.exp_zero; ring :
          Real.exp (κ₀ * |(w : ℝ)| / (N : ℝ)) * Real.exp (-κ₀ * |(w : ℝ)| / (N : ℝ)) = 1)]
        ring
      have h1 : ENNReal.ofReal |F_L L om| ≤
          ∑' w : ℤ, ENNReal.ofReal (W w) * ENNReal.ofReal |G_L w om| := by
        refine (ENNReal.ofReal_le_ofReal habs_F).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦ mul_nonneg (hW_nn w) (abs_nonneg _)]
        simp_rw [ENNReal.ofReal_mul (hW_nn _)]
        exact CompleteLattice.summable.sum_le_tsum (DiscreteHeat.latticeBox L) fun _ _ ↦ zero_le
      have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 32)
      rwa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 32),
        show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    have hC_nn : 0 ≤ (A_it * dt ^ 4 + B_it * ((N : ℝ) ^ 13)⁻¹) *
        Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)) := by
      dsimp only [A_it, B_it, A14, B14]; positivity
    exact integrable_and_integral_pow_le_of_lintegral hC_nn (hF_m L).aestronglyMeasurable
      ((lintegral_mono hpt_F).trans (hlin.trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [A_it, B_it, C_G]; ring_nf; exact le_rfl))))
  exact lintegral_rpow32_le_of_tendsto_ae (by dsimp only [A_it, B_it, A14, B14]; positivity)
    (fun L ↦ (hL_bd L).1) (fun L ↦ (hL_bd L).2) hlim
end InitTermBounds
/-- `duhamelDriftTerm` vanishes on the diagonal $\tau = a$. -/
@[simp] lemma duhamelDriftTerm_self (α a : ℝ) (x : ℤ) (d : ℝ → ℤ → ℝ) :
    duhamelDriftTerm α a a x d = 0 := by simp [duhamelDriftTerm_def]
end PaperLib.ProbabilityTheory.MicroscopicLimit
