module

public import PaperLib.Probability.ParabolicSPDE.DyadicAveraging
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Konno–Shiga Cylindrical Martingale Representation Proof

This module completes the pure-proof under standard Lean axioms of the Konno–Shiga / Da
Prato–Zabczyk cylindrical
martingale representation theorem for 1D branching-plus-environment density processes:

1. **Product/iterated a.e. & Tonelli tools**: `ae_prod_of_measurable_ae_ae`, `ae_ae_of_ae_prod`,
   `measurableSet_tendsto_zero_nat`, and `tonelli_sq_integrable_of_dominated_iterated`.
2. **Spatial Parseval & environment channel bounds**: `parseval_sqrt_pairing` (identifying
   $\sum_k (\int \sqrt{u_s} b_k \phi)(\int \sqrt{u_s} b_k \psi) = \int u_s \phi \psi$ for any
   orthonormal Hilbert basis `b` of $L^2(\mathbb{R})$) and `env_channel_sq_sum_le` (uniform $L^2$
   control of the environment channel $\sum_k (\int u_s h_k \Delta)^2$).
3. **Main representation theorem** (`exists_konnoShiga_density_representation`): assembles raw-`ℱ`
   adapted continuous $L^2$ martingales, predictable two-channel coefficients clipped into $\ell^2$,
   countable smooth-test closure, and `exists_cylindricalMartingaleRepresentation`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Product a.e. bridges, Tonelli square-integrability, and spatial Parseval bounds -/

section SpatialParsevalAndTonelli

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Promotes an iterated `P`-a.e. / `timeMeasure T`-a.e. property on a jointly measurable set to a
product `((timeMeasure T).prod P)`-a.e. property. -/
theorem ae_prod_of_measurable_ae_ae {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {Q : ℝ≥0 → Ω → Prop} (hQ_meas : MeasurableSet {p : ℝ≥0 × Ω | Q p.1 p.2})
    (hQ_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Q s ω) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), Q p.1 p.2 := by
  rw [Measure.ae_prod_iff_ae_ae hQ_meas]
  exact (Measure.ae_ae_comm hQ_meas).mpr hQ_ae

/-- Projects a product `((timeMeasure T).prod P)`-a.e. property to an iterated `P`-a.e. /
`timeMeasure T`-a.e. property (without requiring measurability of `Q`). -/
theorem ae_ae_of_ae_prod {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {Q : ℝ≥0 → Ω → Prop} (hQ : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), Q p.1 p.2) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Q s ω := by
  have hmp : MeasurePreserving Prod.swap (P.prod (timeMeasure T)) ((timeMeasure T).prod P) :=
    Measure.measurePreserving_swap
  have hswap : ∀ᵐ p : Ω × ℝ≥0 ∂(P.prod (timeMeasure T)), Q p.2 p.1 :=
    hmp.quasiMeasurePreserving.ae hQ
  exact Measure.ae_ae_of_ae_prod hswap

/-- The set where a sequence of nonnegative measurable real functions converges to `0` is
measurable. -/
theorem measurableSet_tendsto_zero_nat {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ r, Measurable (f r)) (hnn : ∀ r x, 0 ≤ f r x) :
    MeasurableSet {x : α | Tendsto (fun r ↦ f r x) atTop (𝓝 0)} := by
  have heq : {x : α | Tendsto (fun r ↦ f r x) atTop (𝓝 0)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ r ≥ N, {x : α | f r x < 1 / ((m : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro htend m
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp htend) _ hpos)
      refine ⟨N, fun r hr ↦ ?_⟩
      have h := hN r hr
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnn r x)] at h
    · intro h
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      obtain ⟨N, hN⟩ := h m
      refine Filter.eventually_atTop.mpr ⟨N, fun r hr ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn r x)]
      have hm1 : 1 / ((m : ℝ) + 1) < ε := by
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : 1 < ε * (m : ℝ) := by
          have := (div_lt_iff₀ hε).mp hm
          linarith
        nlinarith
      exact (hN r hr).trans hm1
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.biInter (Set.to_countable _) fun r _ ↦
      measurableSet_lt (hf r) measurable_const

/-- Tonelli square-integrability bridge: if `f k` are strongly predictable and their pointwise
square-sum is dominated iterated-a.e. by an iterated-integrable nonnegative bound `g`, then each
`f k ^ 2` is integrable against `(timeMeasure T).prod P` and `∑_k ∫ f_k^2 < ∞`. -/
theorem tonelli_sq_integrable_of_dominated_iterated {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {f : ℕ → ℝ≥0 → Ω → ℝ} {g : ℝ≥0 → Ω → ℝ}
    (hf_sp : ∀ k, IsStronglyPredictable ℱ (f k))
    (hg_nn : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), 0 ≤ g s ω)
    (hg_int_s : ∀ᵐ ω ∂P, Integrable (fun s ↦ g s ω) (timeMeasure T))
    (hg_int_ω : Integrable (fun ω ↦ ∫ s, g s ω ∂(timeMeasure T)) P)
    (hdom : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
      Summable (fun k ↦ f k s ω ^ 2) ∧ ∑' k, f k s ω ^ 2 ≤ g s ω) :
    (∀ k, Integrable (fun p : ℝ≥0 × Ω ↦ f k p.1 p.2 ^ 2) ((timeMeasure T).prod P)) ∧
      Summable (fun k ↦ ∫ p : ℝ≥0 × Ω, f k p.1 p.2 ^ 2 ∂((timeMeasure T).prod P)) := by
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  have hmeas_sq (k : ℕ) : Measurable (fun p : ℝ≥0 × Ω ↦ f k p.1 p.2 ^ 2) :=
    ((hf_sp k).mono ℱ.predictable_le_prod).measurable.pow_const 2
  let C : ℝ := ∫ ω, (∫ s, g s ω ∂(timeMeasure T)) ∂P
  have hC_nn : 0 ≤ C := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hg_nn] with ω hω
    exact integral_nonneg_of_ae hω
  have hlint_part (N : ℕ) :
      ∫⁻ p : ℝ≥0 × Ω, ENNReal.ofReal (∑ k ∈ Finset.range N, f k p.1 p.2 ^ 2) ∂μ ≤
        ENNReal.ofReal C := by
    have hmeas_sum : Measurable (fun p : ℝ≥0 × Ω ↦
        ENNReal.ofReal (∑ k ∈ Finset.range N, f k p.1 p.2 ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Finset.measurable_sum (Finset.range N) fun k _ ↦ hmeas_sq k)
    rw [lintegral_prod_symm' _ hmeas_sum]
    have hinner : ∀ᵐ ω ∂P,
        ∫⁻ s, ENNReal.ofReal (∑ k ∈ Finset.range N, f k s ω ^ 2) ∂(timeMeasure T) ≤
          ENNReal.ofReal (∫ s, g s ω ∂(timeMeasure T)) := by
      filter_upwards [hg_nn, hg_int_s, hdom] with ω hω_nn hω_int hω_dom
      rw [ofReal_integral_eq_lintegral_ofReal hω_int hω_nn]
      refine lintegral_mono_ae ?_
      filter_upwards [hω_dom] with s ⟨hs_sum, hs_le⟩
      exact ENNReal.ofReal_le_ofReal
        ((hs_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _).trans hs_le)
    calc ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (∑ k ∈ Finset.range N, f k s ω ^ 2) ∂(timeMeasure T) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (∫ s, g s ω ∂(timeMeasure T)) ∂P := lintegral_mono_ae hinner
      _ = ENNReal.ofReal C := by
          rw [← ofReal_integral_eq_lintegral_ofReal hg_int_ω]
          filter_upwards [hg_nn] with ω hω
          exact integral_nonneg_of_ae hω
  have hint_k (k : ℕ) : Integrable (fun p : ℝ≥0 × Ω ↦ f k p.1 p.2 ^ 2) μ := by
    refine ⟨(hmeas_sq k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    have hle : ∫⁻ p : ℝ≥0 × Ω, ENNReal.ofReal (f k p.1 p.2 ^ 2) ∂μ ≤
        ∫⁻ p : ℝ≥0 × Ω, ENNReal.ofReal (∑ j ∈ Finset.range (k + 1), f j p.1 p.2 ^ 2) ∂μ := by
      refine lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_
      exact Finset.single_le_sum (f := fun j ↦ f j p.1 p.2 ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact (hle.trans (hlint_part (k + 1))).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_k, summable_of_sum_range_le (c := C)
    (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun N ↦ ?_⟩
  rw [← integral_finsetSum (Finset.range N) fun k _ ↦ hint_k k]
  have hsum_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ k ∈ Finset.range N, f k p.1 p.2 ^ 2) μ :=
    integrable_finsetSum (Finset.range N) fun k _ ↦ hint_k k
  have hnn_sum : 0 ≤ᵐ[μ] fun p : ℝ≥0 × Ω ↦ ∑ k ∈ Finset.range N, f k p.1 p.2 ^ 2 :=
    .of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hof : ENNReal.ofReal (∫ p : ℝ≥0 × Ω, (∑ k ∈ Finset.range N, f k p.1 p.2 ^ 2) ∂μ) ≤
      ENNReal.ofReal C := by
    rw [ofReal_integral_eq_lintegral_ofReal hsum_int hnn_sum]
    exact hlint_part N
  exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hof

/-- Spatial Parseval identity for any orthonormal Hilbert basis `b` of $L^2(\mathbb{R})$:
$\sum_k (\int \sqrt{f} b_k \phi)(\int \sqrt{f} b_k \psi) = \int f \phi \psi$. -/
theorem parseval_sqrt_pairing {R : ℕ} {f φ ψ : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioo (-(R : ℝ)) (R : ℝ)) volume)
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (hφ_supp : ∀ x, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → φ x = 0)
    (hψ_supp : ∀ x, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → ψ x = 0)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    HasSum (fun k : ℕ ↦
      (∫ x, Real.sqrt (f x) * (b k : ℝ → ℝ) x * φ x) *
        (∫ x, Real.sqrt (f x) * (b k : ℝ → ℝ) x * ψ x))
      (∫ x, f x * φ x * ψ x) := by
  have hmemLp {η : ℝ → ℝ} (hη_cont : Continuous η)
      (hη_supp : ∀ x, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → η x = 0) :
      MemLp (fun x ↦ Real.sqrt (f x) * η x) 2 volume := by
    have hf_ind : Integrable ((Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator f) volume :=
      hf_int.integrable_indicator measurableSet_Ioo
    have heq : (fun x ↦ Real.sqrt (f x) * η x) =
        fun x ↦ Real.sqrt ((Set.Ioo (-(R : ℝ)) (R : ℝ)).indicator f x) * η x := by
      ext x
      by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
      · simp [hx]
      · simp [hx, hη_supp x hx]
    have hsm : AEStronglyMeasurable (fun x ↦ Real.sqrt (f x) * η x) volume := by
      rw [heq]
      exact (Real.continuous_sqrt.comp_aestronglyMeasurable hf_ind.aestronglyMeasurable).mul
        hη_cont.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hsm]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(R : ℝ)) (b := (R : ℝ))).exists_bound_of_continuousOn
      hη_cont.continuousOn
    let C : ℝ := max M 0
    refine (hf_ind.const_mul (C ^ 2)).mono'
      (hsm.norm.pow 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, mul_pow,
      sq_abs, sq_abs, Real.sq_sqrt (hf_nn x)]
    by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
    · rw [Set.indicator_of_mem hx]
      have hηx : |η x| ≤ C := by
        have h := hM x (Set.Ioo_subset_Icc_self hx)
        rw [Real.norm_eq_abs] at h
        exact h.trans (le_max_left M 0)
      have hsq : η x ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs (η x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hηx 2
      nlinarith [hf_nn x]
    · simp [hx, hη_supp x hx]
  have hFφ := hmemLp hφ_cont hφ_supp
  have hFψ := hmemLp hψ_cont hψ_supp
  let Fφ : Lp ℝ 2 (volume : Measure ℝ) := hFφ.toLp (fun x ↦ Real.sqrt (f x) * φ x)
  let Fψ : Lp ℝ 2 (volume : Measure ℝ) := hFψ.toLp (fun x ↦ Real.sqrt (f x) * ψ x)
  have hinner_φ (k : ℕ) :
      ⟪Fφ, b k⟫ = ∫ x, Real.sqrt (f x) * (b k : ℝ → ℝ) x * φ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFφ.coeFn_toLp] with x hx
    rw [hx, real_inner_eq_re_inner, RCLike.re_to_real, real_inner_comm]
    change (Real.sqrt (f x) * φ x) * (b k : ℝ → ℝ) x = _
    ring
  have hinner_ψ (k : ℕ) :
      ⟪b k, Fψ⟫ = ∫ x, Real.sqrt (f x) * (b k : ℝ → ℝ) x * ψ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFψ.coeFn_toLp] with x hx
    rw [hx]
    change (Real.sqrt (f x) * ψ x) * (b k : ℝ → ℝ) x = _
    ring
  have hinner_φψ : ⟪Fφ, Fψ⟫ = ∫ x, f x * φ x * ψ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFφ.coeFn_toLp, hFψ.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    change (Real.sqrt (f x) * ψ x) * (Real.sqrt (f x) * φ x) = _
    have hsq : Real.sqrt (f x) * Real.sqrt (f x) = f x := Real.mul_self_sqrt (hf_nn x)
    calc (Real.sqrt (f x) * ψ x) * (Real.sqrt (f x) * φ x)
        = (Real.sqrt (f x) * Real.sqrt (f x)) * φ x * ψ x := by ring
      _ = f x * φ x * ψ x := by rw [hsq]
  simpa only [hinner_φ, hinner_ψ, hinner_φψ] using b.hasSum_inner_mul_inner Fφ Fψ

/-- Uniform $L^2$ control of the environment channel: if $\sum_k h_k(x)^2 \le M$ everywhere and
`Δ` is bounded by `C` and supported in `(-R, R)`, then
$\sum_k (\int f h_k \Delta)^2 \le M C^2 (\int_{(-R, R)} f)^2$. -/
theorem env_channel_sq_sum_le {R : ℕ} {f : ℝ → ℝ} {h : ℕ → ℝ → ℝ} {M C : ℝ} {Δ : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioo (-(R : ℝ)) (R : ℝ)) volume)
    (hh_meas : ∀ k, Measurable (h k))
    (hh_sum : ∀ x, Summable (fun k ↦ h k x ^ 2))
    (hM : ∀ x, ∑' k, h k x ^ 2 ≤ M)
    (hΔ_meas : Measurable Δ) (hΔ_bd : ∀ x, |Δ x| ≤ C)
    (hΔ_supp : ∀ x, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → Δ x = 0) :
    Summable (fun k : ℕ ↦ (∫ x, f x * h k x * Δ x) ^ 2) ∧
      ∑' k : ℕ, (∫ x, f x * h k x * Δ x) ^ 2 ≤
        M * C ^ 2 * (∫ x in Set.Ioo (-(R : ℝ)) (R : ℝ), f x) ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (-(R : ℝ)) (R : ℝ))
  have ha_L2 : MemLp (fun x ↦ Real.sqrt (f x) * Δ x) 2 μ := by
    have hsm : AEStronglyMeasurable (fun x ↦ Real.sqrt (f x) * Δ x) μ :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).mul
        hΔ_meas.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hsm]
    refine (hf_int.const_mul (C ^ 2)).mono' (hsm.norm.pow 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, mul_pow,
      sq_abs, sq_abs, Real.sq_sqrt (hf_nn x)]
    have hΔsq : Δ x ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs (Δ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd x) 2
    nlinarith [hf_nn x]
  have hb_L2 (k : ℕ) : MemLp (fun x ↦ Real.sqrt (f x) * h k x) 2 μ := by
    have hsm : AEStronglyMeasurable (fun x ↦ Real.sqrt (f x) * h k x) μ :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).mul
        (hh_meas k).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hsm]
    refine (hf_int.const_mul M).mono' (hsm.norm.pow 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, mul_pow,
      sq_abs, sq_abs, Real.sq_sqrt (hf_nn x)]
    have hkle : h k x ^ 2 ≤ M :=
      ((hh_sum x).le_tsum k fun _ _ ↦ sq_nonneg _).trans (hM x)
    nlinarith [hf_nn x]
  have hterm_le (k : ℕ) :
      (∫ x, f x * h k x * Δ x) ^ 2 ≤
        (∫ x in Set.Ioo (-(R : ℝ)) (R : ℝ), f x * Δ x ^ 2) *
          (∫ x in Set.Ioo (-(R : ℝ)) (R : ℝ), f x * h k x ^ 2) := by
    have heq : ∫ x, f x * h k x * Δ x =
        ∫ x, (Real.sqrt (f x) * Δ x) * (Real.sqrt (f x) * h k x) ∂μ := by
      dsimp only [μ]
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext x
      by_cases hx : x ∈ Set.Ioo (-(R : ℝ)) (R : ℝ)
      · rw [Set.indicator_of_mem hx]
        have hsq : Real.sqrt (f x) * Real.sqrt (f x) = f x := Real.mul_self_sqrt (hf_nn x)
        calc f x * h k x * Δ x = (Real.sqrt (f x) * Real.sqrt (f x)) * h k x * Δ x := by rw [hsq]
          _ = (Real.sqrt (f x) * Δ x) * (Real.sqrt (f x) * h k x) := by ring
      · rw [Set.indicator_of_notMem hx, hΔ_supp x hx, mul_zero]
    rw [heq, ← sq_abs]
    have hcs := abs_integral_mul_le_sqrt_sq ha_L2 (hb_L2 k)
    have hsq1 : (fun x ↦ (Real.sqrt (f x) * Δ x) ^ 2) = fun x ↦ f x * Δ x ^ 2 := by
      ext x; rw [mul_pow, Real.sq_sqrt (hf_nn x)]
    have hsq2 : (fun x ↦ (Real.sqrt (f x) * h k x) ^ 2) = fun x ↦ f x * h k x ^ 2 := by
      ext x; rw [mul_pow, Real.sq_sqrt (hf_nn x)]
    rw [hsq1, hsq2] at hcs
    have hnn1 : 0 ≤ ∫ x, f x * Δ x ^ 2 ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (sq_nonneg _)
    have hnn2 : 0 ≤ ∫ x, f x * h k x ^ 2 ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (sq_nonneg _)
    calc |∫ x, (Real.sqrt (f x) * Δ x) * (Real.sqrt (f x) * h k x) ∂μ| ^ 2
        ≤ (Real.sqrt (∫ x, f x * Δ x ^ 2 ∂μ) * Real.sqrt (∫ x, f x * h k x ^ 2 ∂μ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = (∫ x, f x * Δ x ^ 2 ∂μ) * (∫ x, f x * h k x ^ 2 ∂μ) := by
          rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
  have hpart (N : ℕ) :
      ∑ k ∈ Finset.range N, (∫ x, f x * h k x * Δ x) ^ 2 ≤
        M * C ^ 2 * (∫ x in Set.Ioo (-(R : ℝ)) (R : ℝ), f x) ^ 2 := by
    have hint_a : Integrable (fun x ↦ f x * Δ x ^ 2) μ := by
      simpa only [mul_pow, Real.sq_sqrt (hf_nn _)] using ha_L2.integrable_sq
    have hint_b (k : ℕ) : Integrable (fun x ↦ f x * h k x ^ 2) μ := by
      simpa only [mul_pow, Real.sq_sqrt (hf_nn _)] using (hb_L2 k).integrable_sq
    have hA_le : ∫ x, f x * Δ x ^ 2 ∂μ ≤ C ^ 2 * ∫ x, f x ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono hint_a (hf_int.const_mul (C ^ 2)) fun x ↦ ?_
      have hΔsq : Δ x ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs (Δ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd x) 2
      nlinarith [hf_nn x]
    have hB_le : ∑ k ∈ Finset.range N, (∫ x, f x * h k x ^ 2 ∂μ) ≤ M * ∫ x, f x ∂μ := by
      rw [← integral_finsetSum (Finset.range N) fun k _ ↦ hint_b k, ← integral_const_mul]
      refine integral_mono (integrable_finsetSum (Finset.range N) fun k _ ↦ hint_b k)
        (hf_int.const_mul M) fun x ↦ ?_
      rw [← Finset.mul_sum]
      have hsum_le : ∑ k ∈ Finset.range N, h k x ^ 2 ≤ M :=
        ((hh_sum x).sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _).trans (hM x)
      nlinarith [hf_nn x]
    have hA_nn : 0 ≤ ∫ x, f x * Δ x ^ 2 ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (sq_nonneg _)
    have hB_nn : 0 ≤ ∑ k ∈ Finset.range N, ∫ x, f x * h k x ^ 2 ∂μ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (sq_nonneg _)
    calc ∑ k ∈ Finset.range N, (∫ x, f x * h k x * Δ x) ^ 2
        ≤ ∑ k ∈ Finset.range N,
            (∫ x, f x * Δ x ^ 2 ∂μ) * (∫ x, f x * h k x ^ 2 ∂μ) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = (∫ x, f x * Δ x ^ 2 ∂μ) * (∑ k ∈ Finset.range N, ∫ x, f x * h k x ^ 2 ∂μ) := by
          rw [Finset.mul_sum]
      _ ≤ (C ^ 2 * ∫ x, f x ∂μ) * (M * ∫ x, f x ∂μ) :=
          mul_le_mul hA_le hB_le hB_nn (mul_nonneg (sq_nonneg _) (integral_nonneg hf_nn))
      _ = M * C ^ 2 * (∫ x in Set.Ioo (-(R : ℝ)) (R : ℝ), f x) ^ 2 := by ring
  have hsum : Summable (fun k : ℕ ↦ (∫ x, f x * h k x * Δ x) ^ 2) :=
    summable_of_sum_range_le (c := M * C ^ 2 * (∫ x in Set.Ioo (-(R : ℝ)) (R : ℝ), f x) ^ 2)
      (fun _ ↦ sq_nonneg _) hpart
  exact ⟨hsum, le_of_tendsto hsum.hasSum.tendsto_sum_nat (.of_forall hpart)⟩

end SpatialParsevalAndTonelli

/-! ### 2. Main (under standard Lean axioms) Konno–Shiga cylindrical martingale representation
theorem -/

section KonnoShigaRepresentation

/-- **standard Lean axioms Konno–Shiga / Da Prato–Zabczyk Cylindrical Martingale Representation
Theorem**:
raw-predicate assembly producing the nontrivial filtered extension `(Ω', ℱ', P', π)`, mutually
independent continuous cylindrical Brownian motions `(β, w)`, and cylindrical Wiener integrals
`(I₁, I₂)` realizing the weak 1D branching-plus-environment SPDE for all `φ ∈ C_c^\infty(ℝ)`. -/
theorem exists_konnoShiga_density_representation
    {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (hT : 0 < T)
    {u : ℝ≥0 → Ω → ℝ → ℝ} (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ}
    (hh_meas : ∀ k : ℕ, Measurable (h k))
    (hh_sum : ∀ x : ℝ, Summable (fun k : ℕ ↦ (h k x) ^ 2))
    (hh_bd : ∃ M : ℝ, ∀ x : ℝ, ∑' k : ℕ, (h k x) ^ 2 ≤ M)
    (hu_nn : ∀ t ≤ T, ∀ ω x, 0 ≤ u t ω x)
    (hinput : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
      (∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, u t ω x * φ x) ∧
        MemLp (fun ω ↦ ∫ x, u t ω x * φ x) 2 P ∧
        ∀ᵐ ω ∂P, Integrable (fun x ↦ u t ω x * φ x) volume) ∧
      ((∀ t ≤ T,
          MemLp (fun ω ↦ (∫ x, u t ω x * φ x) - (∫ x, u 0 ω x * φ x) -
            ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) 2 P ∧
          Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, ((∫ x, u s ω x * φ x * φ x) +
            ∑' k : ℕ, (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * φ x)) ∂nnvolume) P) ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ (∫ x, u t ω x * φ x) - (∫ x, u 0 ω x * φ x) -
          ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume)
          (Set.Icc 0 T)) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ∫ x, u s ω x * deriv (deriv φ) x)
          (Set.Ioc (0 : ℝ≥0) T) nnvolume)) ∧
      (∀ ⦃s t⦄, s ≤ t → t ≤ T →
        P[(fun ω ↦ (∫ x, u t ω x * φ x) - (∫ x, u 0 ω x * φ x) -
            ∫ r in Set.Ioc (0 : ℝ≥0) t, (∫ x, u r ω x * deriv (deriv φ) x) ∂nnvolume) | ℱ s] =ᵐ[P]
          fun ω ↦ (∫ x, u s ω x * φ x) - (∫ x, u 0 ω x * φ x) -
            ∫ r in Set.Ioc (0 : ℝ≥0) s, (∫ x, u r ω x * deriv (deriv φ) x) ∂nnvolume) ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ →
        (∀ t ≤ T, Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, ((∫ x, u s ω x * φ x * ψ x) +
          ∑' k : ℕ, (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x)) ∂nnvolume) P) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (∫ x, u s ω x * φ x * ψ x) +
          ∑' k : ℕ, (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x))
          (Set.Ioc (0 : ℝ≥0) T) nnvolume) ∧
        (∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
          Integrable (fun x ↦ u s ω x * φ x * ψ x) volume ∧
          (∀ k : ℕ, Integrable (fun x ↦ u s ω x * h k x * φ x) volume ∧
            Integrable (fun x ↦ u s ω x * h k x * ψ x) volume) ∧
          Summable (fun k : ℕ ↦
            (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x))) ∧
        ∀ ⦃s t⦄, s ≤ t → t ≤ T →
          P[(fun ω ↦
              ((∫ x, u t ω x * φ x) - (∫ x, u 0 ω x * φ x) -
                ∫ r in Set.Ioc (0 : ℝ≥0) t, (∫ x, u r ω x * deriv (deriv φ) x) ∂nnvolume) *
              ((∫ x, u t ω x * ψ x) - (∫ x, u 0 ω x * ψ x) -
                ∫ r in Set.Ioc (0 : ℝ≥0) t, (∫ x, u r ω x * deriv (deriv ψ) x) ∂nnvolume) -
              ∫ r in Set.Ioc (0 : ℝ≥0) t, ((∫ x, u r ω x * φ x * ψ x) +
                ∑' k : ℕ, (∫ x, u r ω x * h k x * φ x) *
                  (∫ x, u r ω x * h k x * ψ x)) ∂nnvolume) | ℱ s] =ᵐ[P]
            fun ω ↦
              ((∫ x, u s ω x * φ x) - (∫ x, u 0 ω x * φ x) -
                ∫ r in Set.Ioc (0 : ℝ≥0) s, (∫ x, u r ω x * deriv (deriv φ) x) ∂nnvolume) *
              ((∫ x, u s ω x * ψ x) - (∫ x, u 0 ω x * ψ x) -
                ∫ r in Set.Ioc (0 : ℝ≥0) s, (∫ x, u r ω x * deriv (deriv ψ) x) ∂nnvolume) -
              ∫ r in Set.Ioc (0 : ℝ≥0) s, ((∫ x, u r ω x * φ x * ψ x) +
                ∑' k : ℕ, (∫ x, u r ω x * h k x * φ x) *
                  (∫ x, u r ω x * h k x * ψ x)) ∂nnvolume) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ') (P' : @Measure Ω' mΩ')
      (π : Ω' → Ω) (β w : ℕ → ℝ≥0 → Ω' → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω' → ℝ),
      Nontrivial Ω' ∧
      @IsProbabilityMeasure Ω' mΩ' P' ∧ MeasurePreserving π P' P ∧
      (∀ t : ℝ≥0, (ℱ t).comap π ≤ ℱ' t) ∧
      @IsCylindricalPreBrownian Ω' (ℕ ⊕ ℕ) mΩ' ℱ' (Sum.elim β w) P' ∧
      (∀ k ω', Continuous (fun t ↦ β k t ω') ∧ Continuous (fun t ↦ w k t ω')) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ →
        @IsCylindricalWienerIntegral Ω' mΩ' ℱ' P' T β
          (fun s ω' k ↦ ∫ x, Real.sqrt (u s (π ω') x) * (b k : ℝ → ℝ) x * φ x) (I₁ φ) ∧
        @IsCylindricalWienerIntegral Ω' mΩ' ℱ' P' T w
          (fun s ω' k ↦ ∫ x, u s (π ω') x * h k x * φ x) (I₂ φ) ∧
        ∀ t ≤ T, ∀ᵐ ω' ∂P', (∫ x, u t (π ω') x * φ x) = (∫ x, u 0 (π ω') x * φ x) +
          (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s (π ω') x * deriv (deriv φ) x) ∂nnvolume) +
          I₁ φ t ω' + I₂ φ t ω' := by
  let Mraw (φ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    (∫ x, u t ω x * φ x) - (∫ x, u 0 ω x * φ x) -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume
  let Craw (φ ψ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    ∫ s in Set.Ioc (0 : ℝ≥0) t, ((∫ x, u s ω x * φ x * ψ x) +
      ∑' k : ℕ, (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x)) ∂nnvolume
  obtain ⟨M₀, hM₀⟩ := hh_bd
  let Menv : ℝ := max M₀ 0
  have hMenv_nn : 0 ≤ Menv := le_max_right M₀ 0
  have hMenv : ∀ x : ℝ, ∑' k : ℕ, (h k x) ^ 2 ≤ Menv := fun x ↦
    (hM₀ x).trans (le_max_left M₀ 0)
  have hmem_T : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hs.2
  -- Step 1: Local spatial integrability of `u s ω` on `[-R, R)` for every `R : ℕ`.
  have hu_loc (R : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
      IntegrableOn (u s ω) (Set.Ico (-(R : ℝ)) (R : ℝ)) volume := by
    have hχ := smoothBump1D_smooth_compact R
    have hpair := ((hinput (smoothBump1D R) hχ).2.2.2 (smoothBump1D R) hχ).2.2.1
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [hpair] with ω hω
    filter_upwards [hω] with s hs
    refine (hs.1.integrableOn (s := Set.Ico (-(R : ℝ)) (R : ℝ))).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ico
    have hmem : x ∈ Metric.closedBall (0 : ℝ) (smoothBump1D R).rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      change |x| ≤ (R : ℝ) + 1
      have hax : |x| ≤ (R : ℝ) := abs_le.mpr ⟨hx.1, hx.2.le⟩
      linarith
    dsimp only
    rw [(smoothBump1D R).one_of_mem_closedBall hmem, mul_one, mul_one]
  -- Step 2: Raw-`ℱ` predictable smooth pairings `D φ` on `(0, T]`.
  have hsmooth_step (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) :
      ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
        ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, G s ω = ∫ x, u s ω x * φ x := by
    have hdata := hinput φ hφ
    refine exists_predictable_pairing_smooth hT (fun t ht ↦ (hdata.1 t ht).1) ?_
    filter_upwards [hdata.2.1.2.1, hdata.2.1.2.2] with ω hMcont hdrift
    have hcont_d := continuousOn_setIntegral_Ioc_nnvolume hdrift
    have heq : (fun t : ℝ≥0 ↦ ∫ x, u t ω x * φ x) =
        fun t ↦ Mraw φ t ω + (∫ x, u 0 ω x * φ x) +
          ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume := by
      ext t; dsimp only [Mraw]; ring
    rw [heq]
    exact (hMcont.add continuousOn_const).add hcont_d
  have hsmooth_ae (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) :
      ∃ G : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ G ∧ (∀ s ω, T < s → G s ω = 0) ∧
        ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), G s ω = ∫ x, u s ω x * φ x := by
    obtain ⟨G, hG_sp, hG_0, hG_ae⟩ := hsmooth_step φ hφ
    refine ⟨G, hG_sp, hG_0, ?_⟩
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [hG_ae] with ω hω
    exact ae_restrict_of_forall_mem measurableSet_Ioc hω
  -- Step 3: For every `φ ∈ C_c^\infty(ℝ)`, build raw-`ℱ` continuous `L²` frozen martingale `M̃` and
  -- clipped everywhere-`ℓ²` strongly predictable coefficients `(Ψ₁, Ψ₂)`.
  have hbuild (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) :
      ∃ (Mφ : ℝ≥0 → Ω → ℝ) (Ψ₁ Ψ₂ : ℝ≥0 → Ω → ℕ → ℝ),
        Martingale Mφ ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ Mφ t ω)) ∧
        (Mφ 0 =ᵐ[P] 0) ∧
        (∀ t, MemLp (Mφ t) 2 P) ∧
        (∀ t, Mφ t =ᵐ[P] Mφ (min t T)) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Mφ t ω = Mraw φ (min t T) ω) ∧
        (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ Ψ₁ s ω k)) ∧
        (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ Ψ₂ s ω k)) ∧
        (∀ s ω k, T < s → Ψ₁ s ω k = 0) ∧
        (∀ s ω k, T < s → Ψ₂ s ω k = 0) ∧
        (∀ s ω, Summable fun k ↦ Ψ₁ s ω k ^ 2) ∧
        (∀ s ω, Summable fun k ↦ Ψ₂ s ω k ^ 2) ∧
        Integrable (fun p : ℝ≥0 × Ω ↦ ∑' k, Ψ₁ p.1 p.2 k ^ 2) ((timeMeasure T).prod P) ∧
        Integrable (fun p : ℝ≥0 × Ω ↦ ∑' k, Ψ₂ p.1 p.2 k ^ 2) ((timeMeasure T).prod P) ∧
        (∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), ∀ k : ℕ,
          Ψ₁ s ω k = ∫ x, Real.sqrt (u s ω x) * (b k : ℝ → ℝ) x * φ x) ∧
        (∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), ∀ k : ℕ,
          Ψ₂ s ω k = ∫ x, u s ω x * h k x * φ x) := by
    have hdata := hinput φ hφ
    have hddφ : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv φ)) ∧ HasCompactSupport (deriv (deriv φ)) := by
      have hd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) :=
        (show ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) φ by simpa using hφ.1).deriv'
      have hd2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv φ)) :=
        (show ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (deriv φ) by simpa using hd1).deriv'
      exact ⟨hd2, hφ.2.deriv.deriv⟩
    obtain ⟨Ddd, hDdd_sp, _, hDdd_ae⟩ := hsmooth_step (deriv (deriv φ)) hddφ
    let Mφ (t : ℝ≥0) (ω : Ω) : ℝ :=
      (∫ x, u (min t T) ω x * φ x) - (∫ x, u 0 ω x * φ x) -
        ∫ s in Set.Ioc (0 : ℝ≥0) (min t T), Ddd s ω ∂nnvolume
    have hMφ_adapt : StronglyAdapted ℱ Mφ := fun t ↦ by
      have h1 : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, u (min t T) ω x * φ x) :=
        ((hdata.1 (min t T) (min_le_right t T)).1).mono (ℱ.mono (min_le_left t T))
      have h2 : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, u 0 ω x * φ x) :=
        ((hdata.1 0 bot_le).1).mono (ℱ.mono bot_le)
      have h3 : StronglyMeasurable[ℱ t]
          (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) (min t T), Ddd s ω ∂nnvolume) :=
        ((hDdd_sp.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted (min t T)).mono
          (ℱ.mono (min_le_left t T))
      exact (h1.sub h2).sub h3
    have hMφ_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Mφ t ω = Mraw φ (min t T) ω := by
      filter_upwards [hDdd_ae] with ω hω t
      dsimp only [Mφ, Mraw]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        hω s ⟨hs.1, hs.2.trans (min_le_right t T)⟩
    have hMφ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Mφ t ω) := by
      filter_upwards [hMφ_eq, hdata.2.1.2.1] with ω heq hcont
      have hfun : (fun t : ℝ≥0 ↦ Mφ t ω) = (fun r ↦ Mraw φ r ω) ∘ (fun t ↦ min t T) := by
        ext t; exact heq t
      rw [hfun]
      exact hcont.comp_continuous (continuous_id.min continuous_const) fun t ↦
        ⟨bot_le, min_le_right t T⟩
    have hMφ_0 : Mφ 0 =ᵐ[P] 0 := .of_forall fun ω ↦ by simp [Mφ]
    have hMφ_mem (t : ℝ≥0) : MemLp (Mφ t) 2 P :=
      ((hdata.2.1.1 (min t T) (min_le_right t T)).1).ae_eq
        (hMφ_eq.mono fun ω hω ↦ (hω t).symm)
    have hMφ_froz (t : ℝ≥0) : Mφ t =ᵐ[P] Mφ (min t T) :=
      .of_forall fun ω ↦ by simp [Mφ]
    have hMφ_mart : Martingale Mφ ℱ P := by
      refine ⟨hMφ_adapt, fun s t hst ↦ ?_⟩
      by_cases hsT : s ≤ T
      · have h1 : P[Mφ t | ℱ s] =ᵐ[P] P[Mraw φ (min t T) | ℱ s] :=
          condExp_congr_ae (hMφ_eq.mono fun ω hω ↦ hω t)
        have h2 : P[Mraw φ (min t T) | ℱ s] =ᵐ[P] Mraw φ s :=
          hdata.2.2.1 (le_min hst hsT) (min_le_right t T)
        have h3 : Mraw φ s =ᵐ[P] Mφ s :=
          hMφ_eq.mono fun ω hω ↦ by simpa [min_eq_left hsT] using (hω s).symm
        exact (h1.trans h2).trans h3
      · have hTs : T ≤ s := le_of_not_ge hsT
        have hTt : T ≤ t := hTs.trans hst
        have hpt : Mφ t = Mφ s := by
          ext ω; simp [Mφ, min_eq_right hTt, min_eq_right hTs]
        rw [hpt, condExp_of_stronglyMeasurable (ℱ.le s) (hMφ_adapt s)
          ((hMφ_mem s).integrable one_le_two)]
    -- Support radius `R > 0` with `tsupport φ ⊆ (-R, R)`.
    obtain ⟨r₀, hr₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hφ.2.isBounded
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max r₀ 0)
    let R : ℕ := k₀ + 1
    have hR : 0 < R := by omega
    have hφ_supp : ∀ x : ℝ, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → φ x = 0 := by
      intro x hx
      by_contra hne
      have hmem : x ∈ Metric.closedBall (0 : ℝ) r₀ := hr₀ (subset_tsupport φ hne)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      have habs : |x| < (R : ℝ) := by
        have : (k₀ : ℝ) + 1 = (R : ℝ) := by push_cast [R]; ring
        linarith [le_max_left r₀ 0]
      exact hx (abs_lt.mp habs)
    -- Construct raw predictable spatial pairings `Ψ̃₁ k` and `Ψ̃₂ k`.
    have hdiag := hdata.2.2.2 φ hφ
    have hstep1 (k : ℕ) := exists_predictable_pairing_sqrt R hR hu_nn (hu_loc R) hsmooth_ae
      (b k) hφ.1.continuous hφ_supp
    choose Ψt₁ hΨt₁_sp hΨt₁_0 hΨt₁_ae using hstep1
    have hstep2 (k : ℕ) := exists_predictable_pairing_env R hu_nn
      ((hu_loc R).mono fun _ hω ↦ hω.mono fun _ hs ↦ hs.mono_set Set.Ioo_subset_Ico_self)
      hsmooth_ae (hh_meas k) hφ.1.continuous.measurable hφ_supp
      (by
        rw [timeMeasure_eq_nnvolume_restrict]
        exact hdiag.2.2.1.mono fun _ hω ↦ hω.mono fun _ hs ↦ (hs.2.1 k).1)
    choose Ψt₂ hΨt₂_sp hΨt₂_0 hΨt₂_ae using hstep2
    -- Apply Tonelli square-integrability bridge using the diagonal covariation density `g_diag`.
    let gdiag (s : ℝ≥0) (ω : Ω) : ℝ :=
      (∫ x, u s ω x * φ x * φ x) +
        ∑' k : ℕ, (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * φ x)
    have hg_nn : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), 0 ≤ gdiag s ω :=
      .of_forall fun ω ↦ by
        filter_upwards [hmem_T] with s hsT
        exact add_nonneg (integral_nonneg fun x ↦ by
            have : u s ω x * φ x * φ x = u s ω x * φ x ^ 2 := by ring
            rw [this]; exact mul_nonneg (hu_nn s hsT ω x) (sq_nonneg _))
          (tsum_nonneg fun k ↦ mul_self_nonneg _)
    have hg_int_s : ∀ᵐ ω ∂P, Integrable (fun s ↦ gdiag s ω) (timeMeasure T) := by
      rw [timeMeasure_eq_nnvolume_restrict]; exact hdiag.2.1
    have hg_int_ω : Integrable (fun ω ↦ ∫ s, gdiag s ω ∂(timeMeasure T)) P := by
      simpa only [timeMeasure_eq_nnvolume_restrict] using hdiag.1 T le_rfl
    have hdom1 : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
        Summable (fun k ↦ Ψt₁ k s ω ^ 2) ∧ ∑' k, Ψt₁ k s ω ^ 2 ≤ gdiag s ω := by
      filter_upwards [hu_loc R, ae_all_iff.mpr hΨt₁_ae] with ω hω_loc hω_1
      filter_upwards [hω_loc, ae_all_iff.mpr hω_1, hmem_T] with s hs_loc hs_1 hsT
      have hparse := parseval_sqrt_pairing (hu_nn s hsT ω)
        (hs_loc.mono_set Set.Ioo_subset_Ico_self) hφ.1.continuous hφ.1.continuous
        hφ_supp hφ_supp b
      have hparse' : HasSum (fun k ↦ Ψt₁ k s ω ^ 2) (∫ x, u s ω x * φ x * φ x) := by
        simpa only [hs_1, sq] using hparse
      refine ⟨hparse'.summable, ?_⟩
      rw [hparse'.tsum_eq]
      exact le_add_of_nonneg_right (tsum_nonneg fun k ↦ mul_self_nonneg _)
    have hdom2 : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
        Summable (fun k ↦ Ψt₂ k s ω ^ 2) ∧ ∑' k, Ψt₂ k s ω ^ 2 ≤ gdiag s ω := by
      have hdiag_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
          Summable (fun k ↦ (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * φ x)) := by
        rw [timeMeasure_eq_nnvolume_restrict]
        exact hdiag.2.2.1.mono fun _ hω ↦ hω.mono fun _ hs ↦ hs.2.2
      filter_upwards [hdiag_ae, ae_all_iff.mpr hΨt₂_ae] with ω hω_d hω_2
      filter_upwards [hω_d, ae_all_iff.mpr hω_2, hmem_T] with s hs_d hs_2 hsT
      have heq_f : (fun k ↦ Ψt₂ k s ω ^ 2) =
          fun k ↦ (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * φ x) := by
        ext k; rw [hs_2 k, sq]
      rw [heq_f]
      refine ⟨hs_d, le_add_of_nonneg_left (integral_nonneg fun x ↦ ?_)⟩
      have : u s ω x * φ x * φ x = u s ω x * φ x ^ 2 := by ring
      rw [this]; exact mul_nonneg (hu_nn s hsT ω x) (sq_nonneg _)
    obtain ⟨hΨt₁_int, hΨt₁_sum⟩ := tonelli_sq_integrable_of_dominated_iterated
      hΨt₁_sp hg_nn hg_int_s hg_int_ω hdom1
    obtain ⟨hΨt₂_int, hΨt₂_sum⟩ := tonelli_sq_integrable_of_dominated_iterated
      hΨt₂_sp hg_nn hg_int_s hg_int_ω hdom2
    obtain ⟨Ψ₁, hΨ₁_sp, hΨ₁_0, hΨ₁_sq, _, _, hΨ₁_int, hΨ₁_prod⟩ :=
      exists_clipped_predictable_l2 (f := fun s ω k ↦ Ψt₁ k s ω)
        hΨt₁_sp (fun s ω k hs ↦ hΨt₁_0 k s ω hs) hΨt₁_int hΨt₁_sum
    obtain ⟨Ψ₂, hΨ₂_sp, hΨ₂_0, hΨ₂_sq, _, _, hΨ₂_int, hΨ₂_prod⟩ :=
      exists_clipped_predictable_l2 (f := fun s ω k ↦ Ψt₂ k s ω)
        hΨt₂_sp (fun s ω k hs ↦ hΨt₂_0 k s ω hs) hΨt₂_int hΨt₂_sum
    have hΨ₁_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), ∀ k : ℕ,
        Ψ₁ s ω k = ∫ x, Real.sqrt (u s ω x) * (b k : ℝ → ℝ) x * φ x := by
      filter_upwards [ae_ae_of_ae_prod (Q := fun s ω ↦ ∀ k, Ψ₁ s ω k = Ψt₁ k s ω) hΨ₁_prod,
        ae_all_iff.mpr hΨt₁_ae] with ω hω1 hω2
      filter_upwards [hω1, ae_all_iff.mpr hω2] with s hs1 hs2 k
      rw [hs1 k, hs2 k]
    have hΨ₂_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), ∀ k : ℕ,
        Ψ₂ s ω k = ∫ x, u s ω x * h k x * φ x := by
      filter_upwards [ae_ae_of_ae_prod (Q := fun s ω ↦ ∀ k, Ψ₂ s ω k = Ψt₂ k s ω) hΨ₂_prod,
        ae_all_iff.mpr hΨt₂_ae] with ω hω1 hω2
      filter_upwards [hω1, ae_all_iff.mpr hω2] with s hs1 hs2 k
      rw [hs1 k, hs2 k]
    exact ⟨Mφ, Ψ₁, Ψ₂, hMφ_mart, hMφ_cont, hMφ_0, hMφ_mem, hMφ_froz, hMφ_eq,
      hΨ₁_sp, hΨ₂_sp, hΨ₁_0, hΨ₂_0, hΨ₁_sq, hΨ₂_sq, hΨ₁_int, hΨ₂_int, hΨ₁_ae, hΨ₂_ae⟩
  -- Step 4: Pairwise covariation martingale lemma for any two constructed triples.
  have hcov_mart {φ ψ : ℝ → ℝ}
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ)
      (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ)
      {Mφ Mψ : ℝ≥0 → Ω → ℝ} {Ψφ₁ Ψφ₂ Ψψ₁ Ψψ₂ : ℝ≥0 → Ω → ℕ → ℝ}
      (hMφ_mart : Martingale Mφ ℱ P) (hMψ_mart : Martingale Mψ ℱ P)
      (hMφ_mem : ∀ t, MemLp (Mφ t) 2 P) (hMψ_mem : ∀ t, MemLp (Mψ t) 2 P)
      (hMφ_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Mφ t ω = Mraw φ (min t T) ω)
      (hMψ_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Mψ t ω = Mraw ψ (min t T) ω)
      (hΨφ₁_sp : ∀ k, IsStronglyPredictable ℱ (fun s ω ↦ Ψφ₁ s ω k))
      (hΨφ₂_sp : ∀ k, IsStronglyPredictable ℱ (fun s ω ↦ Ψφ₂ s ω k))
      (hΨψ₁_sp : ∀ k, IsStronglyPredictable ℱ (fun s ω ↦ Ψψ₁ s ω k))
      (hΨψ₂_sp : ∀ k, IsStronglyPredictable ℱ (fun s ω ↦ Ψψ₂ s ω k))
      (hΨφ₁_0 : ∀ s ω k, T < s → Ψφ₁ s ω k = 0)
      (hΨφ₂_0 : ∀ s ω k, T < s → Ψφ₂ s ω k = 0)
      (hΨφ₁_sq : ∀ s ω, Summable fun k ↦ Ψφ₁ s ω k ^ 2)
      (hΨφ₂_sq : ∀ s ω, Summable fun k ↦ Ψφ₂ s ω k ^ 2)
      (hΨψ₁_sq : ∀ s ω, Summable fun k ↦ Ψψ₁ s ω k ^ 2)
      (hΨψ₂_sq : ∀ s ω, Summable fun k ↦ Ψψ₂ s ω k ^ 2)
      (hΨφ₁_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), ∀ k : ℕ,
        Ψφ₁ s ω k = ∫ x, Real.sqrt (u s ω x) * (b k : ℝ → ℝ) x * φ x)
      (hΨφ₂_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), ∀ k : ℕ,
        Ψφ₂ s ω k = ∫ x, u s ω x * h k x * φ x)
      (hΨψ₁_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), ∀ k : ℕ,
        Ψψ₁ s ω k = ∫ x, Real.sqrt (u s ω x) * (b k : ℝ → ℝ) x * ψ x)
      (hΨψ₂_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), ∀ k : ℕ,
        Ψψ₂ s ω k = ∫ x, u s ω x * h k x * ψ x) :
      Martingale (fun t ω ↦ Mφ t ω * Mψ t ω -
        ∫ r in Set.Ioc 0 t,
          ((∑' k, Ψφ₁ r ω k * Ψψ₁ r ω k) + (∑' k, Ψφ₂ r ω k * Ψψ₂ r ω k)) ∂nnvolume) ℱ P := by
    let c (r : ℝ≥0) (ω : Ω) : ℝ :=
      (∑' k, Ψφ₁ r ω k * Ψψ₁ r ω k) + (∑' k, Ψφ₂ r ω k * Ψψ₂ r ω k)
    have hc_sp : IsStronglyPredictable ℱ c :=
      (isStronglyPredictable_tsum_mul_of_sq hΨφ₁_sp hΨψ₁_sp hΨφ₁_sq hΨψ₁_sq).add
        (isStronglyPredictable_tsum_mul_of_sq hΨφ₂_sp hΨψ₂_sp hΨφ₂_sq hΨψ₂_sq)
    have hc_0 (r : ℝ≥0) (ω : Ω) (hr : T < r) : c r ω = 0 := by
      simp [c, hΨφ₁_0 r ω _ hr, hΨφ₂_0 r ω _ hr]
    obtain ⟨r₁, hr₁⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hφ.2.isBounded
    obtain ⟨r₂, hr₂⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hψ.2.isBounded
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max (max r₁ r₂) 0)
    let R : ℕ := k₀ + 1
    have hφ_supp : ∀ x, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → φ x = 0 := by
      intro x hx; by_contra hne
      have hmem := hr₁ (subset_tsupport φ hne)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      have : |x| < (R : ℝ) := by
        have : (k₀ : ℝ) + 1 = (R : ℝ) := by push_cast [R]; ring
        linarith [le_max_left r₁ r₂, le_max_left (max r₁ r₂) 0]
      exact hx (abs_lt.mp this)
    have hψ_supp : ∀ x, x ∉ Set.Ioo (-(R : ℝ)) (R : ℝ) → ψ x = 0 := by
      intro x hx; by_contra hne
      have hmem := hr₂ (subset_tsupport ψ hne)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      have : |x| < (R : ℝ) := by
        have : (k₀ : ℝ) + 1 = (R : ℝ) := by push_cast [R]; ring
        linarith [le_max_right r₁ r₂, le_max_left (max r₁ r₂) 0]
      exact hx (abs_lt.mp this)
    have hc_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume = Craw φ ψ (min t T) ω := by
      filter_upwards [hu_loc R, hΨφ₁_ae, hΨφ₂_ae, hΨψ₁_ae, hΨψ₂_ae] with
        ω hω_loc hω_φ1 hω_φ2 hω_ψ1 hω_ψ2 t
      rw [integral_Ioc_eq_of_eq_zero_gt hc_0 t ω]
      dsimp only [Craw]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hae_sub : ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc 0 (min t T))),
          c r ω = (∫ x, u r ω x * φ x * ψ x) +
            ∑' k, (∫ x, u r ω x * h k x * φ x) * (∫ x, u r ω x * h k x * ψ x) := by
        have hT_ae : ∀ᵐ r ∂(timeMeasure T),
            c r ω = (∫ x, u r ω x * φ x * ψ x) +
              ∑' k, (∫ x, u r ω x * h k x * φ x) * (∫ x, u r ω x * h k x * ψ x) := by
          filter_upwards [hω_loc, hω_φ1, hω_φ2, hω_ψ1, hω_ψ2, hmem_T] with
            r hr_loc hr_φ1 hr_φ2 hr_ψ1 hr_ψ2 hrT
          dsimp only [c]
          have h1 : ∑' k, Ψφ₁ r ω k * Ψψ₁ r ω k = ∫ x, u r ω x * φ x * ψ x := by
            have hparse := parseval_sqrt_pairing (hu_nn r hrT ω)
              (hr_loc.mono_set Set.Ioo_subset_Ico_self) hφ.1.continuous hψ.1.continuous
              hφ_supp hψ_supp b
            simpa only [hr_φ1, hr_ψ1] using hparse.tsum_eq
          have h2 : ∑' k, Ψφ₂ r ω k * Ψψ₂ r ω k =
              ∑' k, (∫ x, u r ω x * h k x * φ x) * (∫ x, u r ω x * h k x * ψ x) := by
            congr 1; ext k; rw [hr_φ2 k, hr_ψ2 k]
          rw [h1, h2]
        rw [timeMeasure_eq_nnvolume_restrict] at hT_ae
        exact ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl)
          hT_ae
      exact (ae_restrict_iff' measurableSet_Ioc).mp hae_sub
    let Z (t : ℝ≥0) (ω : Ω) : ℝ := Mφ t ω * Mψ t ω - ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume
    have hZ_adapt : StronglyAdapted ℱ Z := fun t ↦
      ((hMφ_mart.stronglyAdapted t).mul (hMψ_mart.stronglyAdapted t)).sub
        ((hc_sp.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted t)
    have hpair_data := (hinput φ hφ).2.2.2 ψ hψ
    have hZ_eq (t : ℝ≥0) : Z t =ᵐ[P] fun ω ↦
        Mraw φ (min t T) ω * Mraw ψ (min t T) ω - Craw φ ψ (min t T) ω := by
      filter_upwards [hMφ_eq, hMψ_eq, hc_ae] with ω h1 h2 h3
      dsimp only [Z]; rw [h1 t, h2 t, h3 t]
    have hZ_int (t : ℝ≥0) : Integrable (Z t) P := by
      have h1 : Integrable (fun ω ↦ Mφ t ω * Mψ t ω) P := (hMφ_mem t).integrable_mul (hMψ_mem t)
      have h2 : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume) P :=
        (hpair_data.1 (min t T) (min_le_right t T)).congr (hc_ae.mono fun ω hω ↦ (hω t).symm)
      exact h1.sub h2
    refine ⟨hZ_adapt, fun s t hst ↦ ?_⟩
    by_cases hsT : s ≤ T
    · have h1 : P[Z t | ℱ s] =ᵐ[P] P[(fun ω ↦
          Mraw φ (min t T) ω * Mraw ψ (min t T) ω - Craw φ ψ (min t T) ω) | ℱ s] :=
        condExp_congr_ae (hZ_eq t)
      have h2 : P[(fun ω ↦
          Mraw φ (min t T) ω * Mraw ψ (min t T) ω - Craw φ ψ (min t T) ω) | ℱ s] =ᵐ[P]
          fun ω ↦ Mraw φ s ω * Mraw ψ s ω - Craw φ ψ s ω :=
        hpair_data.2.2.2 (le_min hst hsT) (min_le_right t T)
      have h3 : (fun ω ↦ Mraw φ s ω * Mraw ψ s ω - Craw φ ψ s ω) =ᵐ[P] Z s :=
        (hZ_eq s).symm.mono fun ω hω ↦ by simpa [min_eq_left hsT] using hω
      exact (h1.trans h2).trans h3
    · have hTs : T ≤ s := le_of_not_ge hsT
      have hTt : T ≤ t := hTs.trans hst
      have hZ_ae_eq : Z t =ᵐ[P] Z s := by
        filter_upwards [hZ_eq t, hZ_eq s] with ω h1 h2
        rw [h1, h2, min_eq_right hTt, min_eq_right hTs]
      exact (condExp_congr_ae hZ_ae_eq).trans (EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (ℱ.le s) (hZ_adapt s) (hZ_int s)))
  -- Step 5: Instantiate the countable dense smooth family `denseTestSeq n` and invoke
  -- `exists_cylindricalMartingaleRepresentation`.
  have hdense (n : ℕ) := hbuild (denseTestSeq n) (denseTestSeq_smooth_compact n)
  choose M Φ₁ Φ₂ hM_mart hM_cont hM_0 hM_mem hM_froz hM_eq
    hΦ₁_sp hΦ₂_sp hΦ₁_0 hΦ₂_0 hΦ₁_sq hΦ₂_sq hΦ₁_int hΦ₂_int hΦ₁_ae hΦ₂_ae using hdense
  have hM_cov (m n : ℕ) : Martingale (fun t ω ↦ M m t ω * M n t ω -
      ∫ r in Set.Ioc 0 t,
        ((∑' k, Φ₁ m r ω k * Φ₁ n r ω k) + (∑' k, Φ₂ m r ω k * Φ₂ n r ω k)) ∂nnvolume) ℱ P :=
    hcov_mart (denseTestSeq_smooth_compact m) (denseTestSeq_smooth_compact n)
      (hM_mart m) (hM_mart n) (hM_mem m) (hM_mem n) (hM_eq m) (hM_eq n)
      (hΦ₁_sp m) (hΦ₂_sp m) (hΦ₁_sp n) (hΦ₂_sp n) (hΦ₁_0 m) (hΦ₂_0 m)
      (hΦ₁_sq m) (hΦ₂_sq m) (hΦ₁_sq n) (hΦ₂_sq n)
      (hΦ₁_ae m) (hΦ₂_ae m) (hΦ₁_ae n) (hΦ₂_ae n)
  obtain ⟨Ω', mΩ', ℱ', P', π, β, w, hNontriv, hP', hmp, hcomap, hCyl, hcont, hrep_all⟩ :=
    exists_cylindricalMartingaleRepresentation hM_mart hM_cont hM_0 hM_mem hM_froz
      hΦ₁_sp hΦ₂_sp hΦ₁_0 hΦ₂_0 hΦ₁_sq hΦ₂_sq hΦ₁_int hΦ₂_int hM_cov
  -- Step 6: Represent every test function `φ ∈ C_c^\infty(ℝ)` via `exists_denseTestSeq_approx`
  -- and transfer the cylindrical integrands via `IsCylindricalWienerIntegral.congr_ae_ae`.
  have hphi_rep (φ : ℝ → ℝ) :
      ∃ p : (ℝ≥0 → Ω' → ℝ) × (ℝ≥0 → Ω' → ℝ),
        (ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) →
          @IsCylindricalWienerIntegral Ω' mΩ' ℱ' P' T β
            (fun s ω' k ↦ ∫ x, Real.sqrt (u s (π ω') x) * (b k : ℝ → ℝ) x * φ x) p.1 ∧
          @IsCylindricalWienerIntegral Ω' mΩ' ℱ' P' T w
            (fun s ω' k ↦ ∫ x, u s (π ω') x * h k x * φ x) p.2 ∧
          ∀ t ≤ T, ∀ᵐ ω' ∂P', (∫ x, u t (π ω') x * φ x) = (∫ x, u 0 (π ω') x * φ x) +
            (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s (π ω') x * deriv (deriv φ) x) ∂nnvolume) +
            p.1 t ω' + p.2 t ω' := by
    by_cases hφ : ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ
    · obtain ⟨Mφ, Ψ₁, Ψ₂, hMφ_mart, hMφ_cont, hMφ_0, hMφ_mem, hMφ_froz, hMφ_eq,
        hΨ₁_sp, hΨ₂_sp, hΨ₁_0, hΨ₂_0, hΨ₁_sq, hΨ₂_sq, hΨ₁_int, hΨ₂_int, hΨ₁_ae, hΨ₂_ae⟩ :=
        hbuild φ hφ
      have hX_sq : Martingale (fun t ω ↦ Mφ t ω ^ 2 -
          ∫ r in Set.Ioc 0 t,
            ((∑' k, Ψ₁ r ω k ^ 2) + (∑' k, Ψ₂ r ω k ^ 2)) ∂nnvolume) ℱ P := by
        simpa only [sq] using hcov_mart hφ hφ hMφ_mart hMφ_mart hMφ_mem hMφ_mem hMφ_eq hMφ_eq
          hΨ₁_sp hΨ₂_sp hΨ₁_sp hΨ₂_sp hΨ₁_0 hΨ₂_0 hΨ₁_sq hΨ₂_sq hΨ₁_sq hΨ₂_sq
          hΨ₁_ae hΨ₂_ae hΨ₁_ae hΨ₂_ae
      have hMX_cov (m : ℕ) : Martingale (fun t ω ↦ M m t ω * Mφ t ω -
          ∫ r in Set.Ioc 0 t,
            ((∑' k, Φ₁ m r ω k * Ψ₁ r ω k) + (∑' k, Φ₂ m r ω k * Ψ₂ r ω k)) ∂nnvolume) ℱ P :=
        hcov_mart (denseTestSeq_smooth_compact m) hφ (hM_mart m) hMφ_mart (hM_mem m) hMφ_mem
          (hM_eq m) hMφ_eq (hΦ₁_sp m) (hΦ₂_sp m) hΨ₁_sp hΨ₂_sp (hΦ₁_0 m) (hΦ₂_0 m)
          (hΦ₁_sq m) (hΦ₂_sq m) hΨ₁_sq hΨ₂_sq (hΦ₁_ae m) (hΦ₂_ae m) hΨ₁_ae hΨ₂_ae
      have happrox : ∃ seq : ℕ → ℕ, ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
          Tendsto (fun r ↦ (∑' k, (Ψ₁ p.1 p.2 k - Φ₁ (seq r) p.1 p.2 k) ^ 2) +
            (∑' k, (Ψ₂ p.1 p.2 k - Φ₂ (seq r) p.1 p.2 k) ^ 2)) atTop (𝓝 0) := by
        obtain ⟨R, seq, _, hφ_R, hseq_R, hseq_bd⟩ := exists_denseTestSeq_approx hφ
        refine ⟨seq, ?_⟩
        let d (r : ℕ) (p : ℝ≥0 × Ω) : ℝ :=
          (∑' k, (Ψ₁ p.1 p.2 k - Φ₁ (seq r) p.1 p.2 k) ^ 2) +
            (∑' k, (Ψ₂ p.1 p.2 k - Φ₂ (seq r) p.1 p.2 k) ^ 2)
        have hd_meas (r : ℕ) : Measurable (d r) := by
          have h1 : IsStronglyPredictable ℱ
              (fun s ω ↦ ∑' k, (Ψ₁ s ω k - Φ₁ (seq r) s ω k) ^ 2) :=
            isStronglyPredictable_tsum_nonneg (fun k ↦ ((hΨ₁_sp k).sub (hΦ₁_sp (seq r) k)).pow 2)
              (fun _ _ _ ↦ sq_nonneg _)
          have h2 : IsStronglyPredictable ℱ
              (fun s ω ↦ ∑' k, (Ψ₂ s ω k - Φ₂ (seq r) s ω k) ^ 2) :=
            isStronglyPredictable_tsum_nonneg (fun k ↦ ((hΨ₂_sp k).sub (hΦ₂_sp (seq r) k)).pow 2)
              (fun _ _ _ ↦ sq_nonneg _)
          exact ((h1.add h2).mono ℱ.predictable_le_prod).measurable
        have hd_nn (r : ℕ) (p : ℝ≥0 × Ω) : 0 ≤ d r p :=
          add_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
        refine ae_prod_of_measurable_ae_ae
          (Q := fun s ω ↦ Tendsto (fun r ↦ d r (s, ω)) atTop (𝓝 0))
          (measurableSet_tendsto_zero_nat hd_meas hd_nn) ?_
        have hdiag_φ : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T),
            ∀ k, Integrable (fun x ↦ u s ω x * h k x * φ x) volume := by
          rw [timeMeasure_eq_nnvolume_restrict]
          exact ((hinput φ hφ).2.2.2 φ hφ).2.2.1.mono fun _ hω ↦ hω.mono fun _ hs k ↦ (hs.2.1 k).1
        have hdiag_seq : ∀ᵐ ω ∂P, ∀ r : ℕ, ∀ᵐ s ∂(timeMeasure T),
            ∀ k, Integrable (fun x ↦ u s ω x * h k x * denseTestSeq (seq r) x) volume :=
          ae_all_iff.mpr fun r ↦ by
            rw [timeMeasure_eq_nnvolume_restrict]
            exact ((hinput (denseTestSeq (seq r)) (denseTestSeq_smooth_compact (seq r))).2.2.2
              (denseTestSeq (seq r)) (denseTestSeq_smooth_compact (seq r))).2.2.1.mono
              fun _ hω ↦ hω.mono fun _ hs k ↦ (hs.2.1 k).1
        filter_upwards [hu_loc (R + 1), hΨ₁_ae, hΨ₂_ae,
          ae_all_iff.mpr (fun r ↦ hΦ₁_ae (seq r)),
          ae_all_iff.mpr (fun r ↦ hΦ₂_ae (seq r)),
          hdiag_φ, hdiag_seq] with
          ω hω_loc hω_Ψ1 hω_Ψ2 hω_Φ1 hω_Φ2 hω_dφ hω_dseq
        filter_upwards [hω_loc, hω_Ψ1, hω_Ψ2, ae_all_iff.mpr hω_Φ1, ae_all_iff.mpr hω_Φ2,
          hω_dφ, ae_all_iff.mpr hω_dseq, hmem_T] with
          s hs_loc hs_Ψ1 hs_Ψ2 hs_Φ1 hs_Φ2 hs_dφ hs_dseq hsT
        let R' : ℕ := R + 1
        have hs_int : IntegrableOn (u s ω) (Set.Ioo (-(R' : ℝ)) (R' : ℝ)) volume :=
          hs_loc.mono_set Set.Ioo_subset_Ico_self
        let U : ℝ := ∫ x in Set.Ioo (-(R' : ℝ)) (R' : ℝ), u s ω x
        have hU_nn : 0 ≤ U := setIntegral_nonneg measurableSet_Ioo fun x _ ↦ hu_nn s hsT ω x
        have hbound_r (r : ℕ) :
            d r (s, ω) ≤ (U + Menv * U ^ 2) * (1 / ((r : ℝ) + 1)) ^ 2 := by
          let Δ (x : ℝ) : ℝ := φ x - denseTestSeq (seq r) x
          have hΔ_cont : Continuous Δ :=
            hφ.1.continuous.sub (denseTestSeq_smooth_compact (seq r)).1.continuous
          have hΔ_supp : ∀ x, x ∉ Set.Ioo (-(R' : ℝ)) (R' : ℝ) → Δ x = 0 := by
            intro x hx
            have hgt : (R : ℝ) < |x| := by
              have hge : (R' : ℝ) ≤ |x| := by
                by_contra hlt
                exact hx (abs_lt.mp (lt_of_not_ge hlt))
              have : (R' : ℝ) = (R : ℝ) + 1 := by push_cast [R']; ring
              linarith
            simp [Δ, hφ_R x hgt, hseq_R r x hgt]
          have hΔ_bd (x : ℝ) : |Δ x| ≤ 1 / ((r : ℝ) + 1) := by
            simpa only [Δ, abs_sub_comm] using hseq_bd r x
          -- Channel 1: Parseval on `Δ`
          have hch1 : ∑' k, (Ψ₁ s ω k - Φ₁ (seq r) s ω k) ^ 2 ≤
              U * (1 / ((r : ℝ) + 1)) ^ 2 := by
            have hdiff1 (k : ℕ) : Ψ₁ s ω k - Φ₁ (seq r) s ω k =
                ∫ x, Real.sqrt (u s ω x) * (b k : ℝ → ℝ) x * Δ x := by
              rw [hs_Ψ1 k, hs_Φ1 r k]
              have hint_sub {η : ℝ → ℝ} (hη_cont : Continuous η)
                  (hη_supp : ∀ x, x ∉ Set.Ioo (-(R' : ℝ)) (R' : ℝ) → η x = 0) :
                  Integrable (fun x ↦ Real.sqrt (u s ω x) * (b k : ℝ → ℝ) x * η x) volume := by
                have hf_ind : Integrable ((Set.Ioo (-(R' : ℝ)) (R' : ℝ)).indicator (u s ω))
                    volume := hs_int.integrable_indicator measurableSet_Ioo
                have hsqrt_L2 : MemLp (fun x ↦ Real.sqrt (u s ω x) * η x) 2 volume := by
                  have heq : (fun x ↦ Real.sqrt (u s ω x) * η x) =
                      fun x ↦ Real.sqrt ((Set.Ioo (-(R' : ℝ)) (R' : ℝ)).indicator (u s ω) x) *
                        η x := by
                    ext x; by_cases hx : x ∈ Set.Ioo (-(R' : ℝ)) (R' : ℝ)
                    · simp [hx]
                    · simp [hx, hη_supp x hx]
                  have hsm : AEStronglyMeasurable (fun x ↦ Real.sqrt (u s ω x) * η x) volume := by
                    rw [heq]
                    exact (Real.continuous_sqrt.comp_aestronglyMeasurable
                      hf_ind.aestronglyMeasurable).mul hη_cont.aestronglyMeasurable
                  rw [memLp_two_iff_integrable_sq_norm hsm]
                  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(R' : ℝ))
                    (b := (R' : ℝ))).exists_bound_of_continuousOn hη_cont.continuousOn
                  refine (hf_ind.const_mul (max M 0 ^ 2)).mono' (hsm.norm.pow 2)
                    (.of_forall fun x ↦ ?_)
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
                    mul_pow, sq_abs, sq_abs, Real.sq_sqrt (hu_nn s hsT ω x)]
                  by_cases hx : x ∈ Set.Ioo (-(R' : ℝ)) (R' : ℝ)
                  · rw [Set.indicator_of_mem hx]
                    have hle : |η x| ≤ max M 0 := by
                      have h := hM x (Set.Ioo_subset_Icc_self hx)
                      rw [Real.norm_eq_abs] at h
                      exact h.trans (le_max_left M 0)
                    have hsq : η x ^ 2 ≤ max M 0 ^ 2 := by
                      rw [← sq_abs (η x)]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
                    nlinarith [hu_nn s hsT ω x]
                  · simp [hx, hη_supp x hx]
                have hprod := hsqrt_L2.integrable_mul (Lp.memLp (b k))
                have heq_f : (fun x ↦ Real.sqrt (u s ω x) * (b k : ℝ → ℝ) x * η x) =
                    fun x ↦ (Real.sqrt (u s ω x) * η x) * (b k : ℝ → ℝ) x := by ext x; ring
                rw [heq_f]; exact hprod
              have hφ_supp' : ∀ x, x ∉ Set.Ioo (-(R' : ℝ)) (R' : ℝ) → φ x = 0 := by
                intro x hx
                have hgt : (R : ℝ) < |x| := by
                  have hge : (R' : ℝ) ≤ |x| := by
                    by_contra hlt; exact hx (abs_lt.mp (lt_of_not_ge hlt))
                  have : (R' : ℝ) = (R : ℝ) + 1 := by push_cast [R']; ring
                  linarith
                exact hφ_R x hgt
              have hseq_supp' : ∀ x, x ∉ Set.Ioo (-(R' : ℝ)) (R' : ℝ) →
                  denseTestSeq (seq r) x = 0 := by
                intro x hx
                have hgt : (R : ℝ) < |x| := by
                  have hge : (R' : ℝ) ≤ |x| := by
                    by_contra hlt; exact hx (abs_lt.mp (lt_of_not_ge hlt))
                  have : (R' : ℝ) = (R : ℝ) + 1 := by push_cast [R']; ring
                  linarith
                exact hseq_R r x hgt
              rw [← integral_sub (hint_sub hφ.1.continuous hφ_supp')
                (hint_sub (denseTestSeq_smooth_compact (seq r)).1.continuous hseq_supp')]
              congr 1; ext x; dsimp only [Δ]; ring
            simp_rw [hdiff1]
            have hparse := parseval_sqrt_pairing (hu_nn s hsT ω) hs_int hΔ_cont hΔ_cont
              hΔ_supp hΔ_supp b
            rw [show (∑' k, (∫ x, Real.sqrt (u s ω x) * (b k : ℝ → ℝ) x * Δ x) ^ 2) =
                ∫ x, u s ω x * Δ x * Δ x by simpa only [sq] using hparse.tsum_eq]
            have heq_int : ∫ x, u s ω x * Δ x * Δ x =
                ∫ x in Set.Ioo (-(R' : ℝ)) (R' : ℝ), u s ω x * Δ x ^ 2 := by
              rw [← integral_indicator measurableSet_Ioo]
              congr 1; ext x
              by_cases hx : x ∈ Set.Ioo (-(R' : ℝ)) (R' : ℝ)
              · rw [Set.indicator_of_mem hx]; ring
              · rw [Set.indicator_of_notMem hx, hΔ_supp x hx, mul_zero]
            rw [heq_int, mul_comm U, ← integral_const_mul]
            refine setIntegral_mono_on ?_ (hs_int.const_mul _) measurableSet_Ioo fun x _ ↦ ?_
            · refine (hs_int.const_mul ((1 / ((r : ℝ) + 1)) ^ 2)).mono'
                (hs_int.aestronglyMeasurable.mul (hΔ_cont.pow 2).aestronglyMeasurable)
                (.of_forall fun x ↦ ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu_nn s hsT ω x) (sq_nonneg _))]
              have hsq : Δ x ^ 2 ≤ (1 / ((r : ℝ) + 1)) ^ 2 := by
                rw [← sq_abs (Δ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd x) 2
              nlinarith [hu_nn s hsT ω x]
            · have hsq : Δ x ^ 2 ≤ (1 / ((r : ℝ) + 1)) ^ 2 := by
                rw [← sq_abs (Δ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd x) 2
              nlinarith [hu_nn s hsT ω x]
          -- Channel 2: uniform environment bound on `Δ`
          have hch2 : ∑' k, (Ψ₂ s ω k - Φ₂ (seq r) s ω k) ^ 2 ≤
              Menv * U ^ 2 * (1 / ((r : ℝ) + 1)) ^ 2 := by
            have hdiff2 (k : ℕ) : Ψ₂ s ω k - Φ₂ (seq r) s ω k = ∫ x, u s ω x * h k x * Δ x := by
              rw [hs_Ψ2 k, hs_Φ2 r k, ← integral_sub (hs_dφ k) (hs_dseq r k)]
              congr 1; ext x; dsimp only [Δ]; ring
            simp_rw [hdiff2]
            have hle := (env_channel_sq_sum_le (hu_nn s hsT ω) hs_int hh_meas hh_sum
              hMenv hΔ_cont.measurable hΔ_bd hΔ_supp).2
            linarith
          dsimp only [d]; linarith
        refine squeeze_zero (fun r ↦ hd_nn r (s, ω)) hbound_r ?_
        have h1 : Tendsto (fun r : ℕ ↦ 1 / ((r : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun r : ℕ ↦ (1 / ((r : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
          simpa only [zero_pow two_ne_zero] using h1.pow 2
        simpa only [mul_zero] using h2.const_mul (U + Menv * U ^ 2)
      obtain ⟨I₁φ, I₂φ, hI₁φ, hI₂φ, hXrep⟩ := hrep_all Mφ Ψ₁ Ψ₂
        hMφ_mart hMφ_cont hMφ_0 hMφ_mem hMφ_froz hΨ₁_sp hΨ₂_sp hΨ₁_0 hΨ₂_0 hΨ₁_sq hΨ₂_sq
        hΨ₁_int hΨ₂_int hX_sq hMX_cov happrox
      refine ⟨(I₁φ, I₂φ), fun _ ↦ ⟨?_, ?_, fun t ht ↦ ?_⟩⟩
      · refine hI₁φ.congr_ae_ae ?_
        rw [timeMeasure_eq_nnvolume_restrict] at hΨ₁_ae
        exact hmp.quasiMeasurePreserving.ae hΨ₁_ae
      · refine hI₂φ.congr_ae_ae ?_
        rw [timeMeasure_eq_nnvolume_restrict] at hΨ₂_ae
        exact hmp.quasiMeasurePreserving.ae hΨ₂_ae
      · filter_upwards [hXrep t, hmp.quasiMeasurePreserving.ae hMφ_eq] with ω' h1 h2
        have h2' := h2 t
        rw [min_eq_left ht] at h2'
        dsimp only [Mraw] at h2'
        linarith
    · exact ⟨(0, 0), fun h ↦ absurd h hφ⟩
  choose Ip hIp using hphi_rep
  exact ⟨Ω', mΩ', ℱ', P', π, β, w, (fun φ ↦ (Ip φ).1), (fun φ ↦ (Ip φ).2),
    hNontriv, hP', hmp, hcomap, hCyl, hcont, hIp⟩

end KonnoShigaRepresentation

end ProbabilityTheory
