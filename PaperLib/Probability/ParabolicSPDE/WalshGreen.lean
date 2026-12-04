module

public import PaperLib.Probability.ParabolicSPDE.TimeMartingale
public import PaperLib.Probability.ParabolicSPDE.WalshKernel

/-!
# Walsh Green-Kernel Variation-of-Constants Representation

This module proves Part 2 of the Perkins–Walsh martingale-measure calculus
(`walshGreenRepresentation_of_superprocessEnv`): for every `SuperprocessEnv ℱ P μ g X`, the
explicit process
`walshGreenInt μ X t f s ω = ⟨P_{t - min(s, t)} f, X_{min(s, t)}(ω)⟩ - ⟨P_t f, μ⟩`
is a square-integrable `ℱ`-martingale with predictable quadratic variation `rawWalshQuadVar`
for every bounded Borel measurable function `f : ℝ^d → ℝ` and every horizon `t : ℝ≥0`.

The proof proceeds in three stages:
1. Smooth bounded $C^2$ data via backward heat-cutoff test functions (`timeCutoff`) and
   `timeDependentMP_of_superprocessEnv`, passing to the regularization limit `ε = 1/(n+1) → 0`.
2. Bounded continuous data via heat-kernel mollification (`heatKernel_conv_smooth_bounds`,
   `tendsto_heatKernel_conv_inv_succ`) and bilinear polarization.
3. General bounded Borel measurable data via the functional monotone class theorem
   (`monotoneClass_bounded_measurable`) applied to the martingale identity and doubly iterated
   for the bilinear bracket identity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal Convolution

namespace ProbabilityTheory

section WalshGreenProof

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-! ### Stage 1: Smooth Bounded `C^2` Test Data -/

/-- Backward heat-cutoff test function `(r, x) ↦ heatCauchyPotential h (timeCutoff t ε r) x`. -/
private noncomputable def backwardHeatTest (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ≥0) (n : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  heatCauchyPotential h
    (timeCutoff (t : ℝ) (1 / ((n : ℝ) + 1)) t.coe_nonneg (by positivity) r) x

private lemma spaceTimeC12_backwardHeatTest {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ 2 h) {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂)
    (t : ℝ≥0) (n : ℕ) :
    SpaceTimeC12 (backwardHeatTest h t n) := by
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hcd := contDiff_heatCauchyPotential_timeCutoff hh hC₀ hC₁ hC₂ t.coe_nonneg hε
  obtain ⟨hb0, hbt, hbg, hbl⟩ :=
    bounds_heatCauchyPotential_timeCutoff hh hC₀ hC₁ hC₂ t.coe_nonneg hε
  exact ⟨hcd, hb0, hbt, hbg, hbl⟩

omit mΩ in
/-- On `[0, t]`, the backward heat equation cancels the drift of `timeTestMart`. -/
private lemma timeTestMart_backwardHeatTest_eq {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ 2 h) {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂)
    {t s : ℝ≥0} (hst : s ≤ t) (n : ℕ) (ω : Ω) :
    timeTestMart X (backwardHeatTest h t n) s ω =
      (∫ x, heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1) - (s : ℝ)) x ∂(X s ω)) -
        ∫ x, heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1)) x ∂(X 0 ω) := by
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hs_icc : (s : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) := ⟨s.coe_nonneg, by exact_mod_cast hst⟩
  have h0_icc : (0 : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) := ⟨le_rfl, t.coe_nonneg⟩
  have hdrift : ∫ r in Ioc (0 : ℝ≥0) s,
      (∫ x, (deriv (fun u ↦ backwardHeatTest h t n u x) (r : ℝ) +
        Δ (backwardHeatTest h t n (r : ℝ)) x) ∂(X r ω)) ∂nnvolume = 0 := by
    have hcongr : ∫ r in Ioc (0 : ℝ≥0) s,
        (∫ x, (deriv (fun u ↦ backwardHeatTest h t n u x) (r : ℝ) +
          Δ (backwardHeatTest h t n (r : ℝ)) x) ∂(X r ω)) ∂nnvolume =
        ∫ _ in Ioc (0 : ℝ≥0) s, (0 : ℝ) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hr_icc : (r : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) :=
        ⟨r.coe_nonneg, by exact_mod_cast hr.2.trans hst⟩
      have hzero : (fun x ↦ deriv (fun u ↦ backwardHeatTest h t n u x) (r : ℝ) +
          Δ (backwardHeatTest h t n (r : ℝ)) x) = fun _ ↦ 0 := by
        ext x
        exact deriv_add_laplacian_heatCauchyPotential_timeCutoff
          hh hC₀ hC₁ hC₂ t.coe_nonneg hε hr_icc x
      simp [hzero]
    rw [hcongr, integral_zero]
  rw [timeTestMart_def, hdrift, sub_zero]
  have hs_eq : backwardHeatTest h t n (s : ℝ) =
      fun x ↦ heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1) - (s : ℝ)) x := by
    ext x
    simp only [backwardHeatTest, timeCutoff_eq_on_Icc t.coe_nonneg hε hs_icc]
  have h0_eq : backwardHeatTest h t n 0 =
      fun x ↦ heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1)) x := by
    ext x
    simp only [backwardHeatTest, timeCutoff_eq_on_Icc t.coe_nonneg hε h0_icc, sub_zero]
  rw [hs_eq, h0_eq]

/-- Pointwise convergence of `timeTestMart X (backwardHeatTest h t n) s ω` to
`walshGreenInt μ X t h s ω` on `{ω | X 0 ω = μ}`. -/
private lemma tendsto_timeTestMart_backwardHeatTest (hE : SuperprocessEnv ℱ P μ g X)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂)
    {t s : ℝ≥0} (hst : s ≤ t) {ω : Ω} (hω0 : X 0 ω = μ) :
    Tendsto (fun n ↦ timeTestMart X (backwardHeatTest h t n) s ω) atTop
      (𝓝 (walshGreenInt μ X t h s ω)) := by
  have : IsFiniteMeasure (X s ω) := hE.hX_fin s ω
  have : IsFiniteMeasure μ := hE.hμ_fin
  have hC₀_norm : ∀ y, ‖h y‖ ≤ max C₀ 0 := fun y ↦ by
    rw [Real.norm_eq_abs]; exact (hC₀ y).trans (le_max_left _ _)
  have hcont_pot : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      heatCauchyPotential h z.1 z.2) :=
    continuous_heatCauchyPotential hh.continuous hC₀_norm
  have hε0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto
      (fun n : ℕ ↦
        ∫ x, heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1) - (s : ℝ)) x ∂(X s ω))
      atTop (𝓝 (∫ x, rawHeatSemigroup (t - s) h x ∂(X s ω))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max C₀ 0)
      (fun n ↦ (hcont_pot.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (integrable_const (μ := X s ω) _)
      (fun n ↦ Eventually.of_forall fun x ↦ norm_heatCauchyPotential_le hC₀_norm _ x)
      (Eventually.of_forall fun x ↦ ?_)
    have htau : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1) - (s : ℝ)) atTop
        (𝓝 ((t - s : ℝ≥0) : ℝ)) := by
      rw [NNReal.coe_sub hst]
      simpa only [add_zero] using ((tendsto_const_nhds.add hε0).sub tendsto_const_nhds)
    rw [rawHeatSemigroup_eq_heatCauchyPotential]
    exact (hcont_pot.tendsto (((t - s : ℝ≥0) : ℝ), x)).comp (htau.prodMk_nhds tendsto_const_nhds)
  have h2 : Tendsto
      (fun n : ℕ ↦ ∫ x, heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1)) x ∂μ)
      atTop (𝓝 (∫ x, rawHeatSemigroup t h x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max C₀ 0)
      (fun n ↦ (hcont_pot.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (integrable_const (μ := μ) _)
      (fun n ↦ Eventually.of_forall fun x ↦ norm_heatCauchyPotential_le hC₀_norm _ x)
      (Eventually.of_forall fun x ↦ ?_)
    have htau : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hε0
    rw [rawHeatSemigroup_eq_heatCauchyPotential]
    exact (hcont_pot.tendsto ((t : ℝ), x)).comp (htau.prodMk_nhds tendsto_const_nhds)
  have heq : (fun n : ℕ ↦ timeTestMart X (backwardHeatTest h t n) s ω) =
      fun n : ℕ ↦
        (∫ x, heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1) - (s : ℝ)) x ∂(X s ω)) -
        ∫ x, heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1)) x ∂μ := by
    ext n
    rw [timeTestMart_backwardHeatTest_eq hh hC₀ hC₁ hC₂ hst n ω, hω0]
  rw [heq, walshGreenInt_def, min_eq_left hst]
  exact h1.sub h2

/-- Pointwise convergence of `timeQuadVar g X (backwardHeatTest h t n) s ω` to
`rawWalshQuadVar g X t h s ω` for `s ≤ t`. -/
private lemma tendsto_timeQuadVar_backwardHeatTest (hE : SuperprocessEnv ℱ P μ g X)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂)
    {t s : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    Tendsto (fun n ↦ timeQuadVar g X (backwardHeatTest h t n) s ω) atTop
      (𝓝 (rawWalshQuadVar g X t h s ω)) := by
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  let C₀' := max C₀ 0
  let Cg' := max Cg 0
  have hC₀_norm : ∀ y, ‖h y‖ ≤ C₀' := fun y ↦ by
    rw [Real.norm_eq_abs]; exact (hC₀ y).trans (le_max_left _ _)
  have hcont_pot : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      heatCauchyPotential h z.1 z.2) :=
    continuous_heatCauchyPotential hh.continuous hC₀_norm
  have hε0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfin : nnvolume (Ioc (0 : ℝ≥0) s) ≠ ∞ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  rw [rawWalshQuadVar_def, min_eq_left hst]
  refine tendsto_integral_of_dominated_convergence
    (fun _ ↦ (C₀' ^ 2 + Cg' * C₀' ^ 2) * (supMass X t ω + (supMass X t ω) ^ 2))
    (fun n ↦ (((hE.continuousOn_quadVar_time
      (spaceTimeC12_backwardHeatTest hh hC₀ hC₁ hC₂ t n) s ω).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
    (integrableOn_const hfin)
    (fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
      have hrt : r ≤ t := hr.2.trans hst
      have hm : Measurable (backwardHeatTest h t n (r : ℝ)) :=
        (hcont_pot.comp (continuous_const.prodMk continuous_id)).measurable
      have hφ_b : ∀ x, |backwardHeatTest h t n (r : ℝ) x| ≤ C₀' := fun x ↦ by
        rw [← Real.norm_eq_abs]; exact norm_heatCauchyPotential_le hC₀_norm _ x
      have hb1 : |∫ x, (backwardHeatTest h t n (r : ℝ) x) ^ 2 ∂(X r ω)| ≤
          C₀' ^ 2 * supMass X t ω :=
        (abs_integral_le_mul_totalMass (hm.pow_const 2) fun x ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_b x) 2).trans
          (mul_le_mul_of_nonneg_left (hE.le_supMass hrt ω) (sq_nonneg _))
      have hb2 : |∫ x, (∫ y, g (x, y) * backwardHeatTest h t n (r : ℝ) x *
          backwardHeatTest h t n (r : ℝ) y ∂(X r ω)) ∂(X r ω)| ≤
          Cg' * C₀' ^ 2 * (supMass X t ω) ^ 2 := by
        have h0 := abs_double_integral_le_mul_sq_totalMass (ν := X r ω)
          (Cg := Cg') (Cf := C₀') (Ch := C₀') hE.hg_cont.measurable hm hm
          (fun p ↦ (hCg p).trans (le_max_left _ _)) hφ_b hφ_b
          (le_max_right _ _) (le_max_right _ _)
        have hsq : (totalMass X r ω) ^ 2 ≤ (supMass X t ω) ^ 2 :=
          pow_le_pow_left₀ measureReal_nonneg (hE.le_supMass hrt ω) 2
        calc _ ≤ Cg' * C₀' * C₀' * (totalMass X r ω) ^ 2 := h0
          _ = Cg' * C₀' ^ 2 * (totalMass X r ω) ^ 2 := by ring
          _ ≤ Cg' * C₀' ^ 2 * (supMass X t ω) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
      have htri := abs_add_le (∫ x, (backwardHeatTest h t n (r : ℝ) x) ^ 2 ∂(X r ω))
        (∫ x, (∫ y, g (x, y) * backwardHeatTest h t n (r : ℝ) x *
          backwardHeatTest h t n (r : ℝ) y ∂(X r ω)) ∂(X r ω))
      have hsm_nn := hE.supMass_nonneg t ω
      have hc1 : 0 ≤ C₀' ^ 2 * (supMass X t ω) ^ 2 := by positivity
      have hc2 : 0 ≤ Cg' * C₀' ^ 2 * supMass X t ω := by positivity
      rw [Real.norm_eq_abs]; linarith)
    (?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
  have hrt : r ≤ t := hr.2.trans hst
  have hr_icc : (r : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) := ⟨r.coe_nonneg, by exact_mod_cast hrt⟩
  have hpt : ∀ x, Tendsto (fun n ↦ backwardHeatTest h t n (r : ℝ) x) atTop
      (𝓝 (rawHeatSemigroup (t - r) h x)) := fun x ↦ by
    have heq : (fun n : ℕ ↦ backwardHeatTest h t n (r : ℝ) x) =
        fun n : ℕ ↦ heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1) - (r : ℝ)) x := by
      ext n
      simp only [backwardHeatTest,
        timeCutoff_eq_on_Icc t.coe_nonneg (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hr_icc]
    rw [heq, rawHeatSemigroup_eq_heatCauchyPotential]
    have htau : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1) - (r : ℝ)) atTop
        (𝓝 ((t - r : ℝ≥0) : ℝ)) := by
      rw [NNReal.coe_sub hrt]
      simpa only [add_zero] using ((tendsto_const_nhds.add hε0).sub tendsto_const_nhds)
    exact (hcont_pot.tendsto (((t - r : ℝ≥0) : ℝ), x)).comp (htau.prodMk_nhds tendsto_const_nhds)
  have hconv1 : Tendsto (fun n ↦ ∫ x, (backwardHeatTest h t n (r : ℝ) x) ^ 2 ∂(X r ω))
      atTop (𝓝 (∫ x, (rawHeatSemigroup (t - r) h x) ^ 2 ∂(X r ω))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C₀' ^ 2)
      (fun n ↦
        ((hcont_pot.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        have hb : |backwardHeatTest h t n (r : ℝ) x| ≤ C₀' := by
          rw [← Real.norm_eq_abs]; exact norm_heatCauchyPotential_le hC₀_norm _ x
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2)
      (Eventually.of_forall fun x ↦ (hpt x).pow 2)
  have hint_prod_n : ∀ n, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p * backwardHeatTest h t n (r : ℝ) p.1 * backwardHeatTest h t n (r : ℝ) p.2)
      ((X r ω).prod (X r ω)) := fun n ↦
    Integrable.of_bound
      (((hE.hg_cont.measurable.mul
        ((hcont_pot.comp (continuous_const.prodMk continuous_id)).measurable.comp
          measurable_fst)).mul
        ((hcont_pot.comp (continuous_const.prodMk continuous_id)).measurable.comp
          measurable_snd)).aestronglyMeasurable)
      (Cg' * C₀' * C₀') (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hb1 : |backwardHeatTest h t n (r : ℝ) p.1| ≤ C₀' := by
          rw [← Real.norm_eq_abs]; exact norm_heatCauchyPotential_le hC₀_norm _ p.1
        have hb2 : |backwardHeatTest h t n (r : ℝ) p.2| ≤ C₀' := by
          rw [← Real.norm_eq_abs]; exact norm_heatCauchyPotential_le hC₀_norm _ p.2
        exact mul_le_mul
          (mul_le_mul ((hCg p).trans (le_max_left _ _)) hb1 (abs_nonneg _) (le_max_right _ _))
          hb2 (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p * rawHeatSemigroup (t - r) h p.1 * rawHeatSemigroup (t - r) h p.2)
      ((X r ω).prod (X r ω)) :=
    Integrable.of_bound
      (((hE.hg_cont.measurable.mul
        ((measurable_rawHeatSemigroup _ hh.continuous.measurable ⟨C₀, hC₀⟩).comp
          measurable_fst)).mul
        ((measurable_rawHeatSemigroup _ hh.continuous.measurable ⟨C₀, hC₀⟩).comp
          measurable_snd)).aestronglyMeasurable)
      (Cg' * C₀' * C₀') (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hb1 : |rawHeatSemigroup (t - r) h p.1| ≤ C₀' :=
          abs_rawHeatSemigroup_le (t - r) (fun y ↦ (hC₀ y).trans (le_max_left _ _)) p.1
        have hb2 : |rawHeatSemigroup (t - r) h p.2| ≤ C₀' :=
          abs_rawHeatSemigroup_le (t - r) (fun y ↦ (hC₀ y).trans (le_max_left _ _)) p.2
        exact mul_le_mul
          (mul_le_mul ((hCg p).trans (le_max_left _ _)) hb1 (abs_nonneg _) (le_max_right _ _))
          hb2 (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
  have hconv2 : Tendsto
      (fun n ↦ ∫ x, (∫ y, g (x, y) * backwardHeatTest h t n (r : ℝ) x *
        backwardHeatTest h t n (r : ℝ) y ∂(X r ω)) ∂(X r ω))
      atTop
      (𝓝 (∫ x, (∫ y, g (x, y) * rawHeatSemigroup (t - r) h x *
        rawHeatSemigroup (t - r) h y ∂(X r ω)) ∂(X r ω))) := by
    simp_rw [← integral_prod _ (hint_prod_n _), ← integral_prod _ hint_prod]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cg' * C₀' * C₀')
      (fun n ↦ (hint_prod_n n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hb1 : |backwardHeatTest h t n (r : ℝ) p.1| ≤ C₀' := by
          rw [← Real.norm_eq_abs]; exact norm_heatCauchyPotential_le hC₀_norm _ p.1
        have hb2 : |backwardHeatTest h t n (r : ℝ) p.2| ≤ C₀' := by
          rw [← Real.norm_eq_abs]; exact norm_heatCauchyPotential_le hC₀_norm _ p.2
        exact mul_le_mul
          (mul_le_mul ((hCg p).trans (le_max_left _ _)) hb1 (abs_nonneg _) (le_max_right _ _))
          hb2 (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
      (Eventually.of_forall fun p ↦ ((hpt p.1).const_mul (g p)).mul (hpt p.2))
  exact hconv1.add hconv2

/-- Stage 1: set-integral martingale and quadratic-variation identities for smooth bounded `C^2`
test functions. -/
private lemma setIntegral_smooth (hE : SuperprocessEnv ℱ P μ g X)
    {t s₁ s₂ : ℝ≥0} (hs12 : s₁ ≤ s₂) (hs2t : s₂ ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s₁] A)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂) :
    (∫ ω in A, walshGreenInt μ X t h s₁ ω ∂P =
        ∫ ω in A, walshGreenInt μ X t h s₂ ω ∂P) ∧
      (∫ ω in A, ((walshGreenInt μ X t h s₁ ω) ^ 2 - rawWalshQuadVar g X t h s₁ ω) ∂P =
        ∫ ω in A, ((walshGreenInt μ X t h s₂ ω) ^ 2 - rawWalshQuadVar g X t h s₂ ω) ∂P) := by
  have : IsProbabilityMeasure P := hE.hP_prob
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  let C₀' := max C₀ 0
  let Cg' := max Cg 0
  have hC₀_norm : ∀ y, ‖h y‖ ≤ C₀' := fun y ↦ by
    rw [Real.norm_eq_abs]; exact (hC₀ y).trans (le_max_left _ _)
  have hcont_pot : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      heatCauchyPotential h z.1 z.2) :=
    continuous_heatCauchyPotential hh.continuous hC₀_norm
  have htd := fun n ↦ timeDependentMP_of_superprocessEnv hE
    (spaceTimeC12_backwardHeatTest hh hC₀ hC₁ hC₂ t n)
  have hM_bdd : ∀ (n : ℕ) {s : ℝ≥0} (_ : s ≤ t) (ω : Ω),
      |timeTestMart X (backwardHeatTest h t n) s ω| ≤ 2 * C₀' * supMass X t ω := by
    intro n s hst ω
    rw [timeTestMart_backwardHeatTest_eq hh hC₀ hC₁ hC₂ hst n ω]
    have : IsFiniteMeasure (X s ω) := hE.hX_fin s ω
    have : IsFiniteMeasure (X 0 ω) := hE.hX_fin 0 ω
    have hb1 : |∫ x, heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1) - (s : ℝ)) x ∂(X s ω)| ≤
        C₀' * supMass X t ω :=
      (abs_integral_le_mul_totalMass
        (hcont_pot.comp (continuous_const.prodMk continuous_id)).measurable
        fun x ↦ by rw [← Real.norm_eq_abs]; exact norm_heatCauchyPotential_le hC₀_norm _ x).trans
        (mul_le_mul_of_nonneg_left (hE.le_supMass hst ω) (le_max_right _ _))
    have hb2 : |∫ x, heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1)) x ∂(X 0 ω)| ≤
        C₀' * supMass X t ω :=
      (abs_integral_le_mul_totalMass
        (hcont_pot.comp (continuous_const.prodMk continuous_id)).measurable
        fun x ↦ by rw [← Real.norm_eq_abs]; exact norm_heatCauchyPotential_le hC₀_norm _ x).trans
        (mul_le_mul_of_nonneg_left (hE.le_supMass zero_le ω) (le_max_right _ _))
    have htri := abs_sub
      (∫ x, heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1) - (s : ℝ)) x ∂(X s ω))
      (∫ x, heatCauchyPotential h ((t : ℝ) + 1 / ((n : ℝ) + 1)) x ∂(X 0 ω))
    linarith
  have hQ_bdd : ∀ (n : ℕ) {s : ℝ≥0} (_ : s ≤ t) (ω : Ω),
      |timeQuadVar g X (backwardHeatTest h t n) s ω| ≤
        (t : ℝ) * (C₀' ^ 2 + Cg' * C₀' ^ 2) * (supMass X t ω + (supMass X t ω) ^ 2) := by
    intro n s hst ω
    have hint := ((hE.continuousOn_quadVar_time
      (spaceTimeC12_backwardHeatTest hh hC₀ hC₁ hC₂ t n) s ω).integrableOn_compact
        (μ := nnvolume) isCompact_Icc).mono_set Ioc_subset_Icc_self
    let M : ℝ := (C₀' ^ 2 + Cg' * C₀' ^ 2) * (supMass X t ω + (supMass X t ω) ^ 2)
    have hM_nn : 0 ≤ M := by have := hE.supMass_nonneg t ω; positivity
    calc |timeQuadVar g X (backwardHeatTest h t n) s ω|
        ≤ ∫ r in Ioc (0 : ℝ≥0) s, |((∫ x, (backwardHeatTest h t n (r : ℝ) x) ^ 2 ∂(X r ω)) +
            ∫ x, (∫ y, g (x, y) * backwardHeatTest h t n (r : ℝ) x *
              backwardHeatTest h t n (r : ℝ) y ∂(X r ω)) ∂(X r ω))| ∂nnvolume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc (0 : ℝ≥0) s, M ∂nnvolume := by
          refine setIntegral_mono_on hint.abs
            (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun r hr ↦ ?_
          have : IsFiniteMeasure (X r ω) := hE.hX_fin r ω
          have hrt : r ≤ t := hr.2.trans hst
          have hm : Measurable (backwardHeatTest h t n (r : ℝ)) :=
            (hcont_pot.comp (continuous_const.prodMk continuous_id)).measurable
          have hφ_b : ∀ x, |backwardHeatTest h t n (r : ℝ) x| ≤ C₀' := fun x ↦ by
            rw [← Real.norm_eq_abs]; exact norm_heatCauchyPotential_le hC₀_norm _ x
          have hb1 : |∫ x, (backwardHeatTest h t n (r : ℝ) x) ^ 2 ∂(X r ω)| ≤
              C₀' ^ 2 * supMass X t ω :=
            (abs_integral_le_mul_totalMass (hm.pow_const 2) fun x ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_b x) 2).trans
              (mul_le_mul_of_nonneg_left (hE.le_supMass hrt ω) (sq_nonneg _))
          have hb2 : |∫ x, (∫ y, g (x, y) * backwardHeatTest h t n (r : ℝ) x *
              backwardHeatTest h t n (r : ℝ) y ∂(X r ω)) ∂(X r ω)| ≤
              Cg' * C₀' ^ 2 * (supMass X t ω) ^ 2 := by
            have h0 := abs_double_integral_le_mul_sq_totalMass (ν := X r ω)
              (Cg := Cg') (Cf := C₀') (Ch := C₀') hE.hg_cont.measurable hm hm
              (fun p ↦ (hCg p).trans (le_max_left _ _)) hφ_b hφ_b
              (le_max_right _ _) (le_max_right _ _)
            have hsq : (totalMass X r ω) ^ 2 ≤ (supMass X t ω) ^ 2 :=
              pow_le_pow_left₀ measureReal_nonneg (hE.le_supMass hrt ω) 2
            calc _ ≤ Cg' * C₀' * C₀' * (totalMass X r ω) ^ 2 := h0
              _ = Cg' * C₀' ^ 2 * (totalMass X r ω) ^ 2 := by ring
              _ ≤ Cg' * C₀' ^ 2 * (supMass X t ω) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq (by positivity)
          have htri := abs_add_le (∫ x, (backwardHeatTest h t n (r : ℝ) x) ^ 2 ∂(X r ω))
            (∫ x, (∫ y, g (x, y) * backwardHeatTest h t n (r : ℝ) x *
              backwardHeatTest h t n (r : ℝ) y ∂(X r ω)) ∂(X r ω))
          have hsm_nn := hE.supMass_nonneg t ω
          have hc1 : 0 ≤ C₀' ^ 2 * (supMass X t ω) ^ 2 := by positivity
          have hc2 : 0 ≤ Cg' * C₀' ^ 2 * supMass X t ω := by positivity
          dsimp only [M]; linarith
      _ = (s : ℝ) * M := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, TauCeti.nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal]
      _ ≤ (t : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hM_nn
      _ = (t : ℝ) * (C₀' ^ 2 + Cg' * C₀' ^ 2) * (supMass X t ω + (supMass X t ω) ^ 2) := by ring
  have hlim_M : ∀ {s : ℝ≥0} (_ : s ≤ t),
      Tendsto (fun n ↦ ∫ ω in A, timeTestMart X (backwardHeatTest h t n) s ω ∂P) atTop
        (𝓝 (∫ ω in A, walshGreenInt μ X t h s ω ∂P)) := by
    intro s hst
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * C₀' * supMass X t ω)
      (fun n ↦ ((htd n).1.integrable s).integrableOn.aestronglyMeasurable)
      (((hE.integrable_supMass t).const_mul (2 * C₀')).integrableOn)
      (fun n ↦ Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hM_bdd n hst ω)
      (?_)
    filter_upwards [ae_restrict_of_ae hE.hX0] with ω hω0
    exact tendsto_timeTestMart_backwardHeatTest hE hh hC₀ hC₁ hC₂ hst hω0
  have hlim_Q : ∀ {s : ℝ≥0} (_ : s ≤ t),
      Tendsto (fun n ↦ ∫ ω in A, ((timeTestMart X (backwardHeatTest h t n) s ω) ^ 2 -
          timeQuadVar g X (backwardHeatTest h t n) s ω) ∂P) atTop
        (𝓝 (∫ ω in A, ((walshGreenInt μ X t h s ω) ^ 2 - rawWalshQuadVar g X t h s ω) ∂P)) := by
    intro s hst
    let K : ℝ := 4 * C₀' ^ 2 + (t : ℝ) * (C₀' ^ 2 + Cg' * C₀' ^ 2)
    have hdom_Q : Integrable (fun ω ↦ K * (supMass X t ω + (supMass X t ω) ^ 2)) (P.restrict A) :=
      (((hE.integrable_supMass t).add (hE.integrable_sq_supMass t)).const_mul K).integrableOn
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ K * (supMass X t ω + (supMass X t ω) ^ 2))
      (fun n ↦ ((htd n).2.2.integrable s).integrableOn.aestronglyMeasurable)
      hdom_Q
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |(timeTestMart X (backwardHeatTest h t n) s ω) ^ 2| ≤
            4 * C₀' ^ 2 * (supMass X t ω) ^ 2 := by
          rw [abs_pow]
          calc |timeTestMart X (backwardHeatTest h t n) s ω| ^ 2
              ≤ (2 * C₀' * supMass X t ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM_bdd n hst ω) 2
            _ = 4 * C₀' ^ 2 * (supMass X t ω) ^ 2 := by ring
        have h2 := hQ_bdd n hst ω
        have htri := abs_sub ((timeTestMart X (backwardHeatTest h t n) s ω) ^ 2)
          (timeQuadVar g X (backwardHeatTest h t n) s ω)
        have hsm_nn := hE.supMass_nonneg t ω
        have hc : 0 ≤ 4 * C₀' ^ 2 * supMass X t ω := by positivity
        dsimp only [K]; linarith)
      (?_)
    filter_upwards [ae_restrict_of_ae hE.hX0] with ω hω0
    exact ((tendsto_timeTestMart_backwardHeatTest hE hh hC₀ hC₁ hC₂ hst hω0).pow 2).sub
      (tendsto_timeQuadVar_backwardHeatTest hE hh hC₀ hC₁ hC₂ hst ω)
  have heq_M : ∀ n, ∫ ω in A, timeTestMart X (backwardHeatTest h t n) s₁ ω ∂P =
      ∫ ω in A, timeTestMart X (backwardHeatTest h t n) s₂ ω ∂P := fun n ↦
    (htd n).1.setIntegral_eq hs12 hA
  have heq_Q : ∀ n,
      ∫ ω in A, ((timeTestMart X (backwardHeatTest h t n) s₁ ω) ^ 2 -
          timeQuadVar g X (backwardHeatTest h t n) s₁ ω) ∂P =
      ∫ ω in A, ((timeTestMart X (backwardHeatTest h t n) s₂ ω) ^ 2 -
          timeQuadVar g X (backwardHeatTest h t n) s₂ ω) ∂P := fun n ↦
    (htd n).2.2.setIntegral_eq hs12 hA
  constructor
  · exact tendsto_nhds_unique (hlim_M (hs12.trans hs2t))
      (by simpa only [heq_M] using hlim_M hs2t)
  · exact tendsto_nhds_unique (hlim_Q (hs12.trans hs2t))
      (by simpa only [heq_Q] using hlim_Q hs2t)

/-! ### Stage 2: Bounded Continuous Data and Polarization -/

/-- Stage 2a: set-integral martingale and quadratic-variation identities for bounded continuous
test functions via heat-kernel mollification. -/
private lemma setIntegral_continuous (hE : SuperprocessEnv ℱ P μ g X)
    {t s₁ s₂ : ℝ≥0} (hs12 : s₁ ≤ s₂) (hs2t : s₂ ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s₁] A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    (∫ ω in A, walshGreenInt μ X t f s₁ ω ∂P =
        ∫ ω in A, walshGreenInt μ X t f s₂ ω ∂P) ∧
      (∫ ω in A, ((walshGreenInt μ X t f s₁ ω) ^ 2 - walshBilinearQuadVar g X t f f s₁ ω) ∂P =
        ∫ ω in A, ((walshGreenInt μ X t f s₂ ω) ^ 2 - walshBilinearQuadVar g X t f f s₂ ω) ∂P) := by
  have : IsProbabilityMeasure P := hE.hP_prob
  rcases hf_bdd with ⟨C, hC⟩
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  let C' := max C 0
  let Cg' := max Cg 0
  let hn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ heatKernel (1 / ((n : ℝ) + 1)) ⋆ f
  have hsmooth : ∀ n, ContDiff ℝ 2 (hn n) ∧ (∀ x, |hn n x| ≤ C) ∧
      (∃ C₁, ∀ x, ‖fderiv ℝ (hn n) x‖ ≤ C₁) ∧
      (∃ C₂, ∀ x, ‖fderiv ℝ (fderiv ℝ (hn n)) x‖ ≤ C₂) := fun n ↦
    heatKernel_conv_smooth_bounds (by positivity) hf_cont hC
  have hmeas_n : ∀ n, Measurable (hn n) := fun n ↦ (hsmooth n).1.continuous.measurable
  have hbdd_n : ∀ n x, |hn n x| ≤ C := fun n ↦ (hsmooth n).2.1
  have hlim_n : ∀ x, Tendsto (fun n ↦ hn n x) atTop (𝓝 (f x)) := fun x ↦
    tendsto_heatKernel_conv_inv_succ hf_cont hC x
  have hstage1 : ∀ n,
      (∫ ω in A, walshGreenInt μ X t (hn n) s₁ ω ∂P =
        ∫ ω in A, walshGreenInt μ X t (hn n) s₂ ω ∂P) ∧
      (∫ ω in A, ((walshGreenInt μ X t (hn n) s₁ ω) ^ 2 -
          walshBilinearQuadVar g X t (hn n) (hn n) s₁ ω) ∂P =
        ∫ ω in A, ((walshGreenInt μ X t (hn n) s₂ ω) ^ 2 -
          walshBilinearQuadVar g X t (hn n) (hn n) s₂ ω) ∂P) := fun n ↦ by
    rcases hsmooth n with ⟨hh, h0, ⟨C₁, h1⟩, ⟨C₂, h2⟩⟩
    simpa only [rawWalshQuadVar_eq_bilinear] using
      setIntegral_smooth hE hs12 hs2t hA hh h0 h1 h2
  have hlim_M : ∀ s : ℝ≥0,
      Tendsto (fun n ↦ ∫ ω in A, walshGreenInt μ X t (hn n) s ω ∂P) atTop
        (𝓝 (∫ ω in A, walshGreenInt μ X t f s ω ∂P)) := fun s ↦
    tendsto_integral_of_dominated_convergence
      (fun ω ↦ C' * (supMass X t ω + μ.real Set.univ))
      (fun n ↦ ((hE.memLp_walshGreenInt t (hmeas_n n) ⟨C, hbdd_n n⟩ s).integrable
        one_le_two).integrableOn.aestronglyMeasurable)
      ((((hE.integrable_supMass t).add (integrable_const _)).const_mul C').integrableOn)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hE.abs_walshGreenInt_le t (hmeas_n n) (hbdd_n n) s ω)
      (Eventually.of_forall fun ω ↦ hE.tendsto_walshGreenInt t hmeas_n hbdd_n hlim_n s ω)
  have hdom_Q : Integrable
      (fun ω ↦ 2 * C' ^ 2 * ((supMass X t ω) ^ 2 + (μ.real Set.univ) ^ 2) +
        (t : ℝ) * (C' * C' + Cg' * C' * C') * (supMass X t ω + (supMass X t ω) ^ 2))
      (P.restrict A) :=
    ((((hE.integrable_sq_supMass t).add (integrable_const _)).const_mul (2 * C' ^ 2)).add
      (((hE.integrable_supMass t).add (hE.integrable_sq_supMass t)).const_mul _)).integrableOn
  have hlim_Q : ∀ s : ℝ≥0,
      Tendsto (fun n ↦ ∫ ω in A, ((walshGreenInt μ X t (hn n) s ω) ^ 2 -
          walshBilinearQuadVar g X t (hn n) (hn n) s ω) ∂P) atTop
        (𝓝 (∫ ω in A, ((walshGreenInt μ X t f s ω) ^ 2 -
          walshBilinearQuadVar g X t f f s ω) ∂P)) := fun s ↦ by
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (((hE.memLp_walshGreenInt t (hmeas_n n) ⟨C, hbdd_n n⟩ s).integrable_sq).sub
        (hE.integrable_walshBilinearQuadVar t (hmeas_n n) ⟨C, hbdd_n n⟩
          (hmeas_n n) ⟨C, hbdd_n n⟩ s)).integrableOn.aestronglyMeasurable)
      hdom_Q
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have hI := hE.abs_walshGreenInt_le t (hmeas_n n) (hbdd_n n) s ω
        have hI2 : |(walshGreenInt μ X t (hn n) s ω) ^ 2| ≤
            2 * C' ^ 2 * ((supMass X t ω) ^ 2 + (μ.real Set.univ) ^ 2) := by
          rw [abs_pow]
          have h1 : |walshGreenInt μ X t (hn n) s ω| ^ 2 ≤
              (C' * (supMass X t ω + μ.real Set.univ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hI 2
          have h2 : (supMass X t ω + μ.real Set.univ) ^ 2 ≤
              2 * ((supMass X t ω) ^ 2 + (μ.real Set.univ) ^ 2) := by
            nlinarith [sq_nonneg (supMass X t ω - μ.real Set.univ)]
          nlinarith [sq_nonneg C']
        have hQ := hE.abs_walshBilinearQuadVar_le t (hmeas_n n) (hbdd_n n)
          (hmeas_n n) (hbdd_n n) hCg s ω
        have htri := abs_sub ((walshGreenInt μ X t (hn n) s ω) ^ 2)
          (walshBilinearQuadVar g X t (hn n) (hn n) s ω)
        linarith)
      (Eventually.of_forall fun ω ↦
        ((hE.tendsto_walshGreenInt t hmeas_n hbdd_n hlim_n s ω).pow 2).sub
          (hE.tendsto_walshBilinearQuadVar t hmeas_n hbdd_n hlim_n hmeas_n hbdd_n hlim_n s ω))
  constructor
  · exact tendsto_nhds_unique (hlim_M s₁)
      (by simpa only [fun n ↦ (hstage1 n).1] using hlim_M s₂)
  · exact tendsto_nhds_unique (hlim_Q s₁)
      (by simpa only [fun n ↦ (hstage1 n).2] using hlim_Q s₂)

/-- Stage 2b: bilinear bracket set-integral identity for bounded continuous `f, h` via
polarization. -/
private lemma setIntegral_bilinear_continuous (hE : SuperprocessEnv ℱ P μ g X)
    {t s₁ s₂ : ℝ≥0} (hs12 : s₁ ≤ s₂) (hs2t : s₂ ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s₁] A)
    {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hh_cont : Continuous h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) :
    ∫ ω in A, (walshGreenInt μ X t f s₁ ω * walshGreenInt μ X t h s₁ ω -
        walshBilinearQuadVar g X t f h s₁ ω) ∂P =
      ∫ ω in A, (walshGreenInt μ X t f s₂ ω * walshGreenInt μ X t h s₂ ω -
        walshBilinearQuadVar g X t f h s₂ ω) ∂P := by
  rcases hf_bdd with ⟨Cf, hCf⟩
  rcases hh_bdd with ⟨Ch, hCh⟩
  have hadd_cont : Continuous (fun x ↦ f x + h x) := hf_cont.add hh_cont
  have hsub_cont : Continuous (fun x ↦ f x + (-1 : ℝ) * h x) :=
    hf_cont.add (continuous_const.mul hh_cont)
  have hadd_bdd : ∃ C, ∀ x, |f x + h x| ≤ C :=
    ⟨Cf + Ch, fun x ↦ (abs_add_le _ _).trans (add_le_add (hCf x) (hCh x))⟩
  have hsub_bdd : ∃ C, ∀ x, |f x + (-1 : ℝ) * h x| ≤ C :=
    ⟨Cf + Ch, fun x ↦ (abs_add_le _ _).trans
      (by rw [abs_mul, abs_neg, abs_one, one_mul]; exact add_le_add (hCf x) (hCh x))⟩
  have heq_add := (setIntegral_continuous hE hs12 hs2t hA hadd_cont hadd_bdd).2
  have heq_sub := (setIntegral_continuous hE hs12 hs2t hA hsub_cont hsub_bdd).2
  have hpol : ∀ (s : ℝ≥0) (ω : Ω),
      4 * (walshGreenInt μ X t f s ω * walshGreenInt μ X t h s ω -
          walshBilinearQuadVar g X t f h s ω) =
        ((walshGreenInt μ X t (fun x ↦ f x + h x) s ω) ^ 2 -
          walshBilinearQuadVar g X t (fun x ↦ f x + h x) (fun x ↦ f x + h x) s ω) -
        ((walshGreenInt μ X t (fun x ↦ f x + (-1 : ℝ) * h x) s ω) ^ 2 -
          walshBilinearQuadVar g X t (fun x ↦ f x + (-1 : ℝ) * h x)
            (fun x ↦ f x + (-1 : ℝ) * h x) s ω) := by
    intro s ω
    have hneg_m : Measurable (fun x ↦ (-1 : ℝ) * h x) := measurable_const.mul hh_cont.measurable
    have hneg_b : ∃ C, ∀ x, |(-1 : ℝ) * h x| ≤ C :=
      ⟨Ch, fun x ↦ by rw [abs_mul, abs_neg, abs_one, one_mul]; exact hCh x⟩
    have hI_add := hE.walshGreenInt_add t hf_cont.measurable ⟨Cf, hCf⟩
      hh_cont.measurable ⟨Ch, hCh⟩ s ω
    have hI_sub := hE.walshGreenInt_add t hf_cont.measurable ⟨Cf, hCf⟩ hneg_m hneg_b s ω
    rw [walshGreenInt_smul] at hI_sub
    have hQ_add : walshBilinearQuadVar g X t (fun x ↦ f x + h x) (fun x ↦ f x + h x) s ω =
        walshBilinearQuadVar g X t f f s ω + 2 * walshBilinearQuadVar g X t f h s ω +
          walshBilinearQuadVar g X t h h s ω := by
      rw [hE.walshBilinearQuadVar_add_left t hf_cont.measurable ⟨Cf, hCf⟩
            hh_cont.measurable ⟨Ch, hCh⟩ hadd_cont.measurable hadd_bdd,
        hE.walshBilinearQuadVar_symm t hf_cont.measurable ⟨Cf, hCf⟩
            hadd_cont.measurable hadd_bdd,
        hE.walshBilinearQuadVar_add_left t hf_cont.measurable ⟨Cf, hCf⟩
            hh_cont.measurable ⟨Ch, hCh⟩ hf_cont.measurable ⟨Cf, hCf⟩,
        hE.walshBilinearQuadVar_symm t hh_cont.measurable ⟨Ch, hCh⟩
            hadd_cont.measurable hadd_bdd,
        hE.walshBilinearQuadVar_add_left t hf_cont.measurable ⟨Cf, hCf⟩
            hh_cont.measurable ⟨Ch, hCh⟩ hh_cont.measurable ⟨Ch, hCh⟩,
        hE.walshBilinearQuadVar_symm t hh_cont.measurable ⟨Ch, hCh⟩
            hf_cont.measurable ⟨Cf, hCf⟩]
      ring
    have hQ_sub : walshBilinearQuadVar g X t (fun x ↦ f x + (-1 : ℝ) * h x)
          (fun x ↦ f x + (-1 : ℝ) * h x) s ω =
        walshBilinearQuadVar g X t f f s ω - 2 * walshBilinearQuadVar g X t f h s ω +
          walshBilinearQuadVar g X t h h s ω := by
      rw [hE.walshBilinearQuadVar_add_left t hf_cont.measurable ⟨Cf, hCf⟩
            hneg_m hneg_b hsub_cont.measurable hsub_bdd,
        hE.walshBilinearQuadVar_symm t hf_cont.measurable ⟨Cf, hCf⟩
            hsub_cont.measurable hsub_bdd,
        hE.walshBilinearQuadVar_add_left t hf_cont.measurable ⟨Cf, hCf⟩
            hneg_m hneg_b hf_cont.measurable ⟨Cf, hCf⟩,
        hE.walshBilinearQuadVar_symm t hneg_m hneg_b hsub_cont.measurable hsub_bdd,
        hE.walshBilinearQuadVar_add_left t hf_cont.measurable ⟨Cf, hCf⟩
            hneg_m hneg_b hneg_m hneg_b,
        walshBilinearQuadVar_smul_left,
        hE.walshBilinearQuadVar_symm t hf_cont.measurable ⟨Cf, hCf⟩ hneg_m hneg_b,
        walshBilinearQuadVar_smul_left,
        hE.walshBilinearQuadVar_symm t hneg_m hneg_b hneg_m hneg_b,
        walshBilinearQuadVar_smul_left,
        hE.walshBilinearQuadVar_symm t hh_cont.measurable ⟨Ch, hCh⟩ hneg_m hneg_b,
        walshBilinearQuadVar_smul_left,
        hE.walshBilinearQuadVar_symm t hh_cont.measurable ⟨Ch, hCh⟩
            hf_cont.measurable ⟨Cf, hCf⟩]
      ring
    rw [hI_add, hI_sub, hQ_add, hQ_sub]
    ring
  have hint_sq : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable u → (∃ C, ∀ x, |u x| ≤ C) → ∀ s : ℝ≥0,
      IntegrableOn (fun ω ↦ (walshGreenInt μ X t u s ω) ^ 2 -
        walshBilinearQuadVar g X t u u s ω) A P := fun hu_m hu_b s ↦
    (((hE.memLp_walshGreenInt t hu_m hu_b s).integrable_sq).sub
      (hE.integrable_walshBilinearQuadVar t hu_m hu_b hu_m hu_b s)).integrableOn
  have h4 : ∀ s : ℝ≥0,
      4 * ∫ ω in A, (walshGreenInt μ X t f s ω * walshGreenInt μ X t h s ω -
          walshBilinearQuadVar g X t f h s ω) ∂P =
        (∫ ω in A, ((walshGreenInt μ X t (fun x ↦ f x + h x) s ω) ^ 2 -
            walshBilinearQuadVar g X t (fun x ↦ f x + h x) (fun x ↦ f x + h x) s ω) ∂P) -
        ∫ ω in A, ((walshGreenInt μ X t (fun x ↦ f x + (-1 : ℝ) * h x) s ω) ^ 2 -
            walshBilinearQuadVar g X t (fun x ↦ f x + (-1 : ℝ) * h x)
              (fun x ↦ f x + (-1 : ℝ) * h x) s ω) ∂P := fun s ↦ by
    rw [← integral_const_mul,
      ← integral_sub (hint_sq hadd_cont.measurable hadd_bdd s)
        (hint_sq hsub_cont.measurable hsub_bdd s)]
    exact setIntegral_congr_fun (ℱ.le s₁ A hA) fun ω _ ↦ hpol s ω
  have h4_eq : 4 * ∫ ω in A, (walshGreenInt μ X t f s₁ ω * walshGreenInt μ X t h s₁ ω -
        walshBilinearQuadVar g X t f h s₁ ω) ∂P =
      4 * ∫ ω in A, (walshGreenInt μ X t f s₂ ω * walshGreenInt μ X t h s₂ ω -
        walshBilinearQuadVar g X t f h s₂ ω) ∂P := by
    rw [h4 s₁, h4 s₂, heq_add, heq_sub]
  linarith

/-! ### Stage 3: Monotone-Class Extension to Bounded Borel Data -/

/-- Stage 3a: set-integral martingale identity for all bounded Borel measurable `f`. -/
private lemma setIntegral_martingale_measurable (hE : SuperprocessEnv ℱ P μ g X)
    {t s₁ s₂ : ℝ≥0} (hs12 : s₁ ≤ s₂) (hs2t : s₂ ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s₁] A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ ω in A, walshGreenInt μ X t f s₁ ω ∂P =
      ∫ ω in A, walshGreenInt μ X t f s₂ ω ∂P := by
  have : IsProbabilityMeasure P := hE.hP_prob
  refine monotoneClass_bounded_measurable
    (P := fun u : EuclideanSpace ℝ (Fin d) → ℝ ↦
      ∫ ω in A, walshGreenInt μ X t u s₁ ω ∂P =
        ∫ ω in A, walshGreenInt μ X t u s₂ ω ∂P)
    (fun u hu hb ↦ (setIntegral_continuous hE hs12 hs2t hA hu hb).1)
    (?_) (?_) (?_) f hf_meas hf_bdd
  · intro u v hu_m hu_b hv_m hv_b hPu hPv
    have h1 : ∀ s : ℝ≥0, ∫ ω in A, walshGreenInt μ X t (fun x ↦ u x + v x) s ω ∂P =
        (∫ ω in A, walshGreenInt μ X t u s ω ∂P) +
          ∫ ω in A, walshGreenInt μ X t v s ω ∂P := fun s ↦ by
      simp_rw [hE.walshGreenInt_add t hu_m hu_b hv_m hv_b]
      exact integral_add
        ((hE.memLp_walshGreenInt t hu_m hu_b s).integrable one_le_two).integrableOn
        ((hE.memLp_walshGreenInt t hv_m hv_b s).integrable one_le_two).integrableOn
    rw [h1 s₁, h1 s₂, hPu, hPv]
  · intro c u _ _ hPu
    simp_rw [walshGreenInt_smul, integral_const_mul, hPu]
  · intro fn u hmeas ⟨C, hbdd⟩ hPfn hlim
    have hlim_s : ∀ s : ℝ≥0,
        Tendsto (fun n ↦ ∫ ω in A, walshGreenInt μ X t (fn n) s ω ∂P) atTop
          (𝓝 (∫ ω in A, walshGreenInt μ X t u s ω ∂P)) := fun s ↦
      tendsto_integral_of_dominated_convergence
        (fun ω ↦ max C 0 * (supMass X t ω + μ.real Set.univ))
        (fun n ↦ ((hE.memLp_walshGreenInt t (hmeas n) ⟨C, hbdd n⟩ s).integrable
          one_le_two).integrableOn.aestronglyMeasurable)
        ((((hE.integrable_supMass t).add (integrable_const _)).const_mul (max C 0)).integrableOn)
        (fun n ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hE.abs_walshGreenInt_le t (hmeas n) (hbdd n) s ω)
        (Eventually.of_forall fun ω ↦ hE.tendsto_walshGreenInt t hmeas hbdd hlim s ω)
    exact tendsto_nhds_unique (hlim_s s₁) (by simpa only [hPfn] using hlim_s s₂)

/-- Monotone-class closure in the left argument of the bilinear bracket set-integral identity. -/
private lemma setIntegral_bilinear_monotoneClass_left (hE : SuperprocessEnv ℱ P μ g X)
    {t s₁ s₂ : ℝ≥0} {A : Set Ω}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h)
    (hh_bdd : ∃ C, ∀ x, |h x| ≤ C)
    (hbase : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ ω in A, (walshGreenInt μ X t f s₁ ω * walshGreenInt μ X t h s₁ ω -
          walshBilinearQuadVar g X t f h s₁ ω) ∂P =
        ∫ ω in A, (walshGreenInt μ X t f s₂ ω * walshGreenInt μ X t h s₂ ω -
          walshBilinearQuadVar g X t f h s₂ ω) ∂P) :
    ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ ω in A, (walshGreenInt μ X t f s₁ ω * walshGreenInt μ X t h s₁ ω -
          walshBilinearQuadVar g X t f h s₁ ω) ∂P =
        ∫ ω in A, (walshGreenInt μ X t f s₂ ω * walshGreenInt μ X t h s₂ ω -
          walshBilinearQuadVar g X t f h s₂ ω) ∂P := by
  have : IsProbabilityMeasure P := hE.hP_prob
  rcases hh_bdd with ⟨Ch, hCh⟩
  rcases hE.hg_bdd with ⟨Cg, hCg⟩
  let Ch' := max Ch 0
  let Cg' := max Cg 0
  refine monotoneClass_bounded_measurable hbase ?_ ?_ ?_
  · intro u v hu_m hu_b hv_m hv_b hPu hPv
    have hsplit : ∀ s : ℝ≥0,
        ∫ ω in A, (walshGreenInt μ X t (fun x ↦ u x + v x) s ω * walshGreenInt μ X t h s ω -
            walshBilinearQuadVar g X t (fun x ↦ u x + v x) h s ω) ∂P =
          (∫ ω in A, (walshGreenInt μ X t u s ω * walshGreenInt μ X t h s ω -
              walshBilinearQuadVar g X t u h s ω) ∂P) +
          ∫ ω in A, (walshGreenInt μ X t v s ω * walshGreenInt μ X t h s ω -
              walshBilinearQuadVar g X t v h s ω) ∂P := fun s ↦ by
      have hpt : (fun ω ↦ walshGreenInt μ X t (fun x ↦ u x + v x) s ω *
            walshGreenInt μ X t h s ω -
            walshBilinearQuadVar g X t (fun x ↦ u x + v x) h s ω) =
          fun ω ↦ (walshGreenInt μ X t u s ω * walshGreenInt μ X t h s ω -
              walshBilinearQuadVar g X t u h s ω) +
            (walshGreenInt μ X t v s ω * walshGreenInt μ X t h s ω -
              walshBilinearQuadVar g X t v h s ω) := by
        ext ω
        rw [hE.walshGreenInt_add t hu_m hu_b hv_m hv_b,
          hE.walshBilinearQuadVar_add_left t hu_m hu_b hv_m hv_b hh_meas ⟨Ch, hCh⟩]
        ring
      rw [hpt]
      have hi1 : IntegrableOn (fun ω ↦ walshGreenInt μ X t u s ω * walshGreenInt μ X t h s ω -
          walshBilinearQuadVar g X t u h s ω) A P :=
        (((hE.memLp_walshGreenInt t hu_m hu_b s).integrable_mul
          (hE.memLp_walshGreenInt t hh_meas ⟨Ch, hCh⟩ s)).sub
          (hE.integrable_walshBilinearQuadVar t hu_m hu_b hh_meas ⟨Ch, hCh⟩ s)).integrableOn
      have hi2 : IntegrableOn (fun ω ↦ walshGreenInt μ X t v s ω * walshGreenInt μ X t h s ω -
          walshBilinearQuadVar g X t v h s ω) A P :=
        (((hE.memLp_walshGreenInt t hv_m hv_b s).integrable_mul
          (hE.memLp_walshGreenInt t hh_meas ⟨Ch, hCh⟩ s)).sub
          (hE.integrable_walshBilinearQuadVar t hv_m hv_b hh_meas ⟨Ch, hCh⟩ s)).integrableOn
      exact integral_add hi1 hi2
    rw [hsplit s₁, hsplit s₂, hPu, hPv]
  · intro c u _ _ hPu
    have hsm : ∀ s : ℝ≥0,
        (fun ω ↦ walshGreenInt μ X t (fun x ↦ c * u x) s ω * walshGreenInt μ X t h s ω -
            walshBilinearQuadVar g X t (fun x ↦ c * u x) h s ω) =
          fun ω ↦ c * (walshGreenInt μ X t u s ω * walshGreenInt μ X t h s ω -
            walshBilinearQuadVar g X t u h s ω) := fun s ↦ by
      ext ω
      rw [walshGreenInt_smul, walshBilinearQuadVar_smul_left]
      ring
    simp_rw [hsm, integral_const_mul, hPu]
  · intro fn u hmeas ⟨Cf, hbdd⟩ hPfn hlim
    let Cf' := max Cf 0
    have hdom : Integrable
        (fun ω ↦ 2 * (Cf' * Ch') * ((supMass X t ω) ^ 2 + (μ.real Set.univ) ^ 2) +
          (t : ℝ) * (Cf' * Ch' + Cg' * Cf' * Ch') * (supMass X t ω + (supMass X t ω) ^ 2))
        (P.restrict A) :=
      ((((hE.integrable_sq_supMass t).add (integrable_const _)).const_mul (2 * (Cf' * Ch'))).add
        (((hE.integrable_supMass t).add (hE.integrable_sq_supMass t)).const_mul _)).integrableOn
    have hlim_s : ∀ s : ℝ≥0,
        Tendsto (fun n ↦ ∫ ω in A, (walshGreenInt μ X t (fn n) s ω * walshGreenInt μ X t h s ω -
            walshBilinearQuadVar g X t (fn n) h s ω) ∂P) atTop
          (𝓝 (∫ ω in A, (walshGreenInt μ X t u s ω * walshGreenInt μ X t h s ω -
            walshBilinearQuadVar g X t u h s ω) ∂P)) := fun s ↦ by
      refine tendsto_integral_of_dominated_convergence _
        (fun n ↦ (((hE.memLp_walshGreenInt t (hmeas n) ⟨Cf, hbdd n⟩ s).integrable_mul
          (hE.memLp_walshGreenInt t hh_meas ⟨Ch, hCh⟩ s)).sub
          (hE.integrable_walshBilinearQuadVar t (hmeas n) ⟨Cf, hbdd n⟩
            hh_meas ⟨Ch, hCh⟩ s)).integrableOn.aestronglyMeasurable)
        hdom
        (fun n ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          have hIf := hE.abs_walshGreenInt_le t (hmeas n) (hbdd n) s ω
          have hIh := hE.abs_walshGreenInt_le t hh_meas hCh s ω
          have hprod : |walshGreenInt μ X t (fn n) s ω * walshGreenInt μ X t h s ω| ≤
              2 * (Cf' * Ch') * ((supMass X t ω) ^ 2 + (μ.real Set.univ) ^ 2) := by
            rw [abs_mul]
            have h1 : |walshGreenInt μ X t (fn n) s ω| * |walshGreenInt μ X t h s ω| ≤
                (Cf' * (supMass X t ω + μ.real Set.univ)) *
                  (Ch' * (supMass X t ω + μ.real Set.univ)) :=
              mul_le_mul hIf hIh (abs_nonneg _)
                (mul_nonneg (le_max_right _ _)
                  (add_nonneg (hE.supMass_nonneg t ω) measureReal_nonneg))
            have h2 : (supMass X t ω + μ.real Set.univ) ^ 2 ≤
                2 * ((supMass X t ω) ^ 2 + (μ.real Set.univ) ^ 2) := by
              nlinarith [sq_nonneg (supMass X t ω - μ.real Set.univ)]
            have hprod_nn : 0 ≤ Cf' * Ch' := mul_nonneg (le_max_right _ _) (le_max_right _ _)
            nlinarith
          have hQ := hE.abs_walshBilinearQuadVar_le t (hmeas n) (hbdd n)
            hh_meas hCh hCg s ω
          have htri := abs_sub (walshGreenInt μ X t (fn n) s ω * walshGreenInt μ X t h s ω)
            (walshBilinearQuadVar g X t (fn n) h s ω)
          linarith)
        (Eventually.of_forall fun ω ↦
          ((hE.tendsto_walshGreenInt t hmeas hbdd hlim s ω).mul_const _).sub
            (hE.tendsto_walshBilinearQuadVar_left t hmeas hbdd hlim hh_meas ⟨Ch, hCh⟩ s ω))
    exact tendsto_nhds_unique (hlim_s s₁) (by simpa only [hPfn] using hlim_s s₂)

/-- Stage 3b: set-integral quadratic-variation martingale identity for all bounded Borel measurable
`f`, via doubly iterated monotone class on the bilinear bracket. -/
private lemma setIntegral_quadVar_measurable (hE : SuperprocessEnv ℱ P μ g X)
    {t s₁ s₂ : ℝ≥0} (hs12 : s₁ ≤ s₂) (hs2t : s₂ ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s₁] A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ ω in A, ((walshGreenInt μ X t f s₁ ω) ^ 2 - rawWalshQuadVar g X t f s₁ ω) ∂P =
      ∫ ω in A, ((walshGreenInt μ X t f s₂ ω) ^ 2 - rawWalshQuadVar g X t f s₂ ω) ∂P := by
  have hpass1 : ∀ h : EuclideanSpace ℝ (Fin d) → ℝ, Continuous h → (∃ C, ∀ x, |h x| ≤ C) →
      ∫ ω in A, (walshGreenInt μ X t h s₁ ω * walshGreenInt μ X t f s₁ ω -
          walshBilinearQuadVar g X t h f s₁ ω) ∂P =
        ∫ ω in A, (walshGreenInt μ X t h s₂ ω * walshGreenInt μ X t f s₂ ω -
          walshBilinearQuadVar g X t h f s₂ ω) ∂P := by
    intro h hh_cont hh_bdd
    have hfh := setIntegral_bilinear_monotoneClass_left hE hh_cont.measurable hh_bdd
      (fun u hu_cont hu_bdd ↦ setIntegral_bilinear_continuous hE hs12 hs2t hA
        hu_cont hu_bdd hh_cont hh_bdd) f hf_meas hf_bdd
    have hsymm : ∀ s : ℝ≥0,
        (fun ω ↦ walshGreenInt μ X t f s ω * walshGreenInt μ X t h s ω -
            walshBilinearQuadVar g X t f h s ω) =
          fun ω ↦ walshGreenInt μ X t h s ω * walshGreenInt μ X t f s ω -
            walshBilinearQuadVar g X t h f s ω := fun s ↦ by
      ext ω
      rw [mul_comm, hE.walshBilinearQuadVar_symm t hf_meas hf_bdd hh_cont.measurable hh_bdd]
    simpa only [hsymm] using hfh
  have hpass2 := setIntegral_bilinear_monotoneClass_left hE hf_meas hf_bdd hpass1 f hf_meas hf_bdd
  simpa only [sq, rawWalshQuadVar_eq_bilinear] using hpass2

/-! ### Part 2 Assembly -/

/-- **Part 2 of Perkins–Walsh Calculus**: every `SuperprocessEnv` admits the explicit Walsh
Green-kernel stochastic integral representation `walshGreenInt μ X`. -/
theorem walshGreenRepresentation_of_superprocessEnv (hE : SuperprocessEnv ℱ P μ g X) :
    IsProbabilityMeasure P ∧
      ∀ (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        Martingale (walshGreenInt μ X t f) ℱ P ∧
        (∀ᵐ ω ∂P, walshGreenInt μ X t f 0 ω = 0) ∧
        (∀ s : ℝ≥0, t ≤ s → walshGreenInt μ X t f s = walshGreenInt μ X t f t) ∧
        (∀ s : ℝ≥0, MemLp (walshGreenInt μ X t f s) 2 P ∧
          Integrable (rawWalshQuadVar g X t f s) P) ∧
        Martingale (fun s ω ↦ (walshGreenInt μ X t f s ω) ^ 2 -
          rawWalshQuadVar g X t f s ω) ℱ P ∧
        ∀ s : ℝ≥0, s ≤ t → ∀ᵐ ω ∂P,
          ∫ x, rawHeatSemigroup (t - s) f x ∂(X s ω) =
            (∫ x, rawHeatSemigroup t f x ∂μ) + walshGreenInt μ X t f s ω := by
  have : IsProbabilityMeasure P := hE.hP_prob
  refine ⟨hE.hP_prob, fun t f hf_meas hf_bdd ↦ ?_⟩
  have hM : Martingale (walshGreenInt μ X t f) ℱ P :=
    martingale_of_const_above_t
      (hE.stronglyAdapted_walshGreenInt t hf_meas hf_bdd)
      (fun s ↦ (hE.memLp_walshGreenInt t hf_meas hf_bdd s).integrable one_le_two)
      (fun _ hts ↦ walshGreenInt_const_above t f hts)
      (fun _ _ hs12 hs2t _ hA ↦ setIntegral_martingale_measurable hE hs12 hs2t hA hf_meas hf_bdd)
  have hQ_int : ∀ s, Integrable (rawWalshQuadVar g X t f s) P := fun s ↦ by
    have heq : rawWalshQuadVar g X t f s = walshBilinearQuadVar g X t f f s := by
      ext ω; exact rawWalshQuadVar_eq_bilinear t f s ω
    rw [heq]
    exact hE.integrable_walshBilinearQuadVar t hf_meas hf_bdd hf_meas hf_bdd s
  have hQ_adapt : StronglyAdapted ℱ (fun s ω ↦ (walshGreenInt μ X t f s ω) ^ 2 -
      rawWalshQuadVar g X t f s ω) := fun s ↦ by
    have heq : rawWalshQuadVar g X t f s = walshBilinearQuadVar g X t f f s := by
      ext ω; exact rawWalshQuadVar_eq_bilinear t f s ω
    have h1 := ((hE.stronglyAdapted_walshGreenInt t hf_meas hf_bdd s).pow 2)
    have h2 : StronglyMeasurable[ℱ s] (rawWalshQuadVar g X t f s) := by
      rw [heq]; exact hE.stronglyAdapted_walshBilinearQuadVar t hf_meas hf_bdd hf_meas hf_bdd s
    exact h1.sub h2
  have hbr : Martingale (fun s ω ↦ (walshGreenInt μ X t f s ω) ^ 2 -
      rawWalshQuadVar g X t f s ω) ℱ P :=
    martingale_of_const_above_t hQ_adapt
      (fun s ↦ ((hE.memLp_walshGreenInt t hf_meas hf_bdd s).integrable_sq).sub (hQ_int s))
      (fun s hts ↦ by
        ext ω
        simp only [walshGreenInt_const_above t f hts, rawWalshQuadVar_eq_bilinear,
          walshBilinearQuadVar_const_above t f f hts])
      (fun _ _ hs12 hs2t _ hA ↦ setIntegral_quadVar_measurable hE hs12 hs2t hA hf_meas hf_bdd)
  exact ⟨hM,
    hE.walshGreenInt_zero_ae t f,
    fun _ hts ↦ walshGreenInt_const_above t f hts,
    fun s ↦ ⟨hE.memLp_walshGreenInt t hf_meas hf_bdd s, hQ_int s⟩,
    hbr,
    fun s hst ↦ Eventually.of_forall fun ω ↦ walshGreenInt_voc t f hst ω⟩

end WalshGreenProof

end ProbabilityTheory
