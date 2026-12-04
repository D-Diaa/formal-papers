module

public import PaperLib.Probability.ParabolicSPDE.ShigaElemInt

import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Dyadic `ℓ²` Approximation and Cauchy Convergence of Elementary Wiener Integrals

This module develops the `L²`/`ℓ²` convergence machinery connecting the dyadic step integrands
`shigaElemStep` and elementary integrals `shigaElemInt` of `ShigaElemInt` to continuous
integrands `Φ : ℝ≥0 → Ω → ℕ → ℝ`:

* `ProbabilityTheory.Shiga.aestronglyMeasurable_sub_of_tendsto_ae`: sub-σ-algebra measurability
  of a.e. limits.
* `ProbabilityTheory.Shiga.tendsto_integral_mul_of_tendsto_eLpNorm_two` and
  `ProbabilityTheory.Shiga.tendsto_setIntegral_mul_of_tendsto_eLpNorm_two`: `L²` product
  continuity.
* `ProbabilityTheory.Shiga.tendsto_tsum_sq_shigaElemStep_sub`: Scheffé-type `ℓ²` convergence of
  dyadic step integrands under modewise continuity and continuity of `r ↦ ∑' k, (Φ r ω k) ^ 2`.
* `ProbabilityTheory.Shiga.aestronglyMeasurable_and_integrable_bracket_inc` and
  `ProbabilityTheory.Shiga.aestronglyMeasurable_and_memLp_modeDrift`: adaptedness and
  integrability of the quadratic variation bracket and modewise covariation drifts.
* `ProbabilityTheory.Shiga.cauchySeq_shigaElemInt`: `L²(P)` Cauchy property of
  `shigaElemInt W Φ_ad m t`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace Topology

namespace ProbabilityTheory.Shiga

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-! ### Section 1: Elementary `L²`, `ℓ²`, and Sub-σ-Algebra Limit Helpers -/

section BasicHelpers

/-- Every `P`-a.e. limit of `m`-strongly measurable real-valued functions is `m`-a.e. strongly
measurable with respect to `P`. -/
lemma aestronglyMeasurable_sub_of_tendsto_ae {m : MeasurableSpace Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, StronglyMeasurable[m] (f n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    AEStronglyMeasurable[m] g P := by
  let g' : Ω → ℝ := fun ω ↦ (liminf (fun n ↦ (f n ω : EReal)) atTop).toReal
  have hm : Measurable[m] g' :=
    (Measurable.liminf fun n ↦ (hf n).measurable.coe_real_ereal).ereal_toReal
  refine ⟨g', hm.stronglyMeasurable, ?_⟩
  filter_upwards [hlim] with ω hω
  have he : Tendsto (fun n ↦ (f n ω : EReal)) atTop (𝓝 (g ω : EReal)) :=
    (continuous_coe_real_ereal.tendsto (g ω)).comp hω
  simp only [g', he.liminf_eq, EReal.toReal_coe]

/-- The squared `L²` norm of `hf.toLp f` equals `∫ ω, (f ω) ^ 2 ∂P`. -/
lemma norm_toLp_sq_eq_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ω hω
  simp [hω, sq]

/-- The `L²` inner product of `hf.toLp f` and `hg.toLp g` equals `∫ ω, f ω * g ω ∂P`. -/
lemma inner_toLp_eq_integral_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  simp [h1, h2, mul_comm]

/-- If `f n → f₀` and `g n → g₀` in `L²(P)`, then `∫ f n * g n ∂P → ∫ f₀ * g₀ ∂P`. -/
lemma tendsto_integral_mul_of_tendsto_eLpNorm_two
    {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hf₀ : MemLp f₀ 2 P)
    (hg : ∀ n, MemLp (g n) 2 P) (hg₀ : MemLp g₀ 2 P)
    (hflim : Tendsto (fun n ↦ eLpNorm (f n - f₀) 2 P) atTop (𝓝 0))
    (hglim : Tendsto (fun n ↦ eLpNorm (g n - g₀) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, f n ω * g n ω ∂P) atTop (𝓝 (∫ ω, f₀ ω * g₀ ω ∂P)) := by
  have h1 : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hf₀.toLp f₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ hf₀).2 hflim
  have h2 : Tendsto (fun n ↦ (hg n).toLp (g n)) atTop (𝓝 (hg₀.toLp g₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hg _ hg₀).2 hglim
  have hinner : Tendsto (fun n ↦ ⟪(hf n).toLp (f n), (hg n).toLp (g n)⟫_ℝ) atTop
      (𝓝 ⟪hf₀.toLp f₀, hg₀.toLp g₀⟫_ℝ) := h1.inner (𝕜 := ℝ) h2
  simp_rw [inner_toLp_eq_integral_mul] at hinner
  exact hinner

/-- Set-integral version of `L²` product convergence over a measurable set `A`. -/
lemma tendsto_setIntegral_mul_of_tendsto_eLpNorm_two
    {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ} {A : Set Ω} (hA : MeasurableSet A)
    (hf : ∀ n, MemLp (f n) 2 P) (hf₀ : MemLp f₀ 2 P)
    (hg : ∀ n, MemLp (g n) 2 P) (hg₀ : MemLp g₀ 2 P)
    (hflim : Tendsto (fun n ↦ eLpNorm (f n - f₀) 2 P) atTop (𝓝 0))
    (hglim : Tendsto (fun n ↦ eLpNorm (g n - g₀) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω in A, f n ω * g n ω ∂P) atTop
      (𝓝 (∫ ω in A, f₀ ω * g₀ ω ∂P)) := by
  have hglim_ind : Tendsto (fun n ↦ eLpNorm (A.indicator (g n) - A.indicator g₀) 2 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglim
      (fun _ ↦ zero_le) fun n ↦ ?_
    refine eLpNorm_mono
      (((hg n).indicator hA.nullMeasurableSet).sub
        (hg₀.indicator hA.nullMeasurableSet)).aestronglyMeasurable fun ω ↦ ?_
    by_cases hω : ω ∈ A <;> simp [hω]
  have h := tendsto_integral_mul_of_tendsto_eLpNorm_two hf hf₀
    (fun n ↦ (hg n).indicator hA.nullMeasurableSet) (hg₀.indicator hA.nullMeasurableSet)
    hflim hglim_ind
  have hrew (u v : Ω → ℝ) :
      ∫ ω, u ω * A.indicator v ω ∂P = ∫ ω in A, u ω * v ω ∂P := by
    rw [← integral_indicator hA]
    congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  simpa only [hrew] using h

/-- Weighted AM-GM inequality: for any `δ > 0`,
`|a * b| ≤ (1 / (2 * δ)) * a ^ 2 + (δ / 2) * b ^ 2`. -/
lemma abs_mul_le_half_weighted_sq {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    |a * b| ≤ (1 / (2 * δ)) * a ^ 2 + (δ / 2) * b ^ 2 := by
  have h1 : 0 ≤ (|a| - δ * |b|) ^ 2 := sq_nonneg _
  have h2 : 2 * δ * |a * b| ≤ a ^ 2 + δ ^ 2 * b ^ 2 := by
    rw [abs_mul]; nlinarith [sq_abs a, sq_abs b]
  have hpos : 0 < 2 * δ := by positivity
  rw [show (1 / (2 * δ)) * a ^ 2 + (δ / 2) * b ^ 2 = (a ^ 2 + δ ^ 2 * b ^ 2) / (2 * δ) by
    field_simp]
  exact (le_div_iff₀ hpos).2 (by linarith)

/-- `ℓ²` pairing convergence: if `∑' k, (a m k) ^ 2 → 0` and `∑' k, (b m k) ^ 2 ≤ C`, then
`∑' k, a m k * b m k → 0`. -/
lemma tendsto_tsum_mul_zero_of_tendsto_tsum_sq
    {a b : ℕ → ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha_sum : ∀ m, Summable (fun k ↦ (a m k) ^ 2))
    (hb_sum : ∀ m, Summable (fun k ↦ (b m k) ^ 2))
    (hb_le : ∀ m, ∑' k, (b m k) ^ 2 ≤ C)
    (ha_lim : Tendsto (fun m ↦ ∑' k, (a m k) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑' k, a m k * b m k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  have hδC : (δ / 2) * C < ε / 2 := by
    have h1 : C < 2 * (C + 1) := by linarith
    calc (δ / 2) * C = (ε / 2) * (C / (2 * (C + 1))) := by simp only [δ]; ring
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 h1) (by positivity)
      _ = ε / 2 := mul_one _
  have hε' : 0 < (ε / 2) * (2 * δ) := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 ha_lim) ((ε / 2) * (2 * δ)) hε'
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hab_dom (k : ℕ) :
      |a m k * b m k| ≤ (1 / (2 * δ)) * (a m k) ^ 2 + (δ / 2) * (b m k) ^ 2 :=
    abs_mul_le_half_weighted_sq hδ (a m k) (b m k)
  have hdom_sum : Summable (fun k ↦ (1 / (2 * δ)) * (a m k) ^ 2 + (δ / 2) * (b m k) ^ 2) :=
    ((ha_sum m).mul_left _).add ((hb_sum m).mul_left _)
  have hab_norm_sum : Summable (fun k ↦ ‖a m k * b m k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hab_dom k) hdom_sum
  have hab_tsum : |∑' k, a m k * b m k| ≤
      (1 / (2 * δ)) * (∑' k, (a m k) ^ 2) + (δ / 2) * (∑' k, (b m k) ^ 2) := by
    calc |∑' k, a m k * b m k|
        = ‖∑' k, a m k * b m k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k, ‖a m k * b m k‖ := norm_tsum_le_tsum_norm hab_norm_sum
      _ ≤ ∑' k, ((1 / (2 * δ)) * (a m k) ^ 2 + (δ / 2) * (b m k) ^ 2) :=
          hab_norm_sum.tsum_le_tsum
            (fun k ↦ by simpa only [Real.norm_eq_abs] using hab_dom k) hdom_sum
      _ = (1 / (2 * δ)) * (∑' k, (a m k) ^ 2) + (δ / 2) * (∑' k, (b m k) ^ 2) := by
          rw [((ha_sum m).mul_left _).tsum_add ((hb_sum m).mul_left _),
            tsum_mul_left, tsum_mul_left]
  have ha_small : ∑' k, (a m k) ^ 2 < (ε / 2) * (2 * δ) := by
    have hdist := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hdist
    exact hdist
  have h1 : (1 / (2 * δ)) * (∑' k, (a m k) ^ 2) < ε / 2 := by
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have h2 : (δ / 2) * (∑' k, (b m k) ^ 2) ≤ (δ / 2) * C :=
    mul_le_mul_of_nonneg_left (hb_le m) (by positivity)
  linarith

end BasicHelpers

/-! ### Section 2: Dyadic Step Approximation and `L²` Cauchy Property -/

section DyadicApprox

/-- Countable simultaneous a.e. equality on all dyadic grid points and modes. -/
lemma ae_forall_dyadicGrid_eq {Φ Φ_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_eq : ∀ r k, (fun ω ↦ Φ_ad r ω k) =ᵐ[P] fun ω ↦ Φ r ω k) :
    ∀ᵐ ω ∂P, ∀ m j k, Φ_ad (dyadicGrid m j) ω k = Φ (dyadicGrid m j) ω k := by
  rw [ae_all_iff]; intro m
  rw [ae_all_iff]; intro j
  rw [ae_all_iff]; intro k
  exact hΦ_eq (dyadicGrid m j) k

/-- Simultaneous a.e. equality of `shigaElemStep Φ_ad` and `shigaElemStep Φ`. -/
lemma ae_shigaElemStep_eq {Φ Φ_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_eq : ∀ r k, (fun ω ↦ Φ_ad r ω k) =ᵐ[P] fun ω ↦ Φ r ω k) :
    ∀ᵐ ω ∂P, ∀ m r k, shigaElemStep Φ_ad m r ω k = shigaElemStep Φ m r ω k := by
  filter_upwards [ae_forall_dyadicGrid_eq hΦ_eq] with ω hω m r k
  exact shigaElemStep_congr fun j _ ↦ hω m j k

/-- Each adapted coordinate `Φ_ad r · k` lies in `L²(P)` under the `ℓ²` domination hypothesis. -/
lemma memLp_Φ_ad_of_dom {Φ Φ_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ_ad r ω k))
    (hΦ_eq : ∀ r k, (fun ω ↦ Φ_ad r ω k) =ᵐ[P] fun ω ↦ Φ r ω k)
    (hΦ_dom : ∀ T : ℝ≥0, ∃ D : Ω → ℝ, MemLp D 2 P ∧
      ∀ᵐ ω ∂P, ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
        ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ (D ω) ^ 2)
    (r : ℝ≥0) (k : ℕ) :
    MemLp (fun ω ↦ Φ_ad r ω k) 2 P := by
  obtain ⟨D, hD_l2, hD_ae⟩ := hΦ_dom r
  refine hD_l2.mono ((hΦ_sm r k).mono (ℱ.le r)).aestronglyMeasurable ?_
  filter_upwards [hΦ_eq r k, hD_ae] with ω hω hdom
  rw [hω, Real.norm_eq_abs, Real.norm_eq_abs]
  exact sq_le_sq.1 (((hdom r le_rfl).1.le_tsum k fun _ _ ↦ sq_nonneg _).trans (hdom r le_rfl).2)

/-- Every `(shigaElemStep Φ m · ω k)^2` is `nnvolume`-integrable on any bounded `(s, t]`. -/
lemma integrableOn_shigaElemStep_sq (Φ : ℝ≥0 → Ω → ℕ → ℝ) (m k : ℕ) (s t : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun r ↦ (shigaElemStep Φ m r ω k) ^ 2) (Set.Ioc s t) nnvolume := by
  have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  refine (integrableOn_const (hs := hmeas_lt)
    (C := (∑ j ∈ range (m * 2 ^ m), |Φ (dyadicGrid m j) ω k|) ^ 2)).mono'
    ((measurable_shigaElemStep Φ m ω k).pow_const 2).aestronglyMeasurable ?_
  refine .of_forall fun r ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.2 ((abs_shigaElemStep_le_sum Φ m r ω k).trans (le_abs_self _))

/-- Pointwise `ℓ²` bound for `shigaElemStep Φ m r ω` when `Φ` is `ℓ²`-bounded by `D ^ 2`. -/
lemma shigaElemStep_sq_tsum_le {Φ : ℝ≥0 → Ω → ℕ → ℝ} {ω : Ω} {T : ℝ≥0} {D : ℝ}
    (hdom : ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
      ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ D ^ 2)
    (m : ℕ) {r : ℝ≥0} (hr : r ≤ T) :
    (Summable (fun k : ℕ ↦ (shigaElemStep Φ m r ω k) ^ 2)) ∧
      (∑' k : ℕ, (shigaElemStep Φ m r ω k) ^ 2 =
        ∑ k ∈ range m, (shigaElemStep Φ m r ω k) ^ 2) ∧
      (∑ k ∈ range m, (shigaElemStep Φ m r ω k) ^ 2 ≤ D ^ 2) := by
  have hzero : ∀ k ∉ range m, (shigaElemStep Φ m r ω k) ^ 2 = 0 := fun k hk ↦ by
    rw [shigaElemStep_eq_zero_of_ge Φ (not_lt.1 (Finset.mem_range.not.1 hk)) r ω,
      zero_pow (by norm_num)]
  refine ⟨summable_of_ne_finset_zero hzero, tsum_eq_sum hzero, ?_⟩
  by_cases hex : ∃ j ∈ range (m * 2 ^ m),
      r ∈ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1))
  · rcases hex with ⟨j, hj, hrj⟩
    have hj_le : dyadicGrid m j ≤ T := hrj.1.le.trans hr
    have hstep : ∑ k ∈ range m, (shigaElemStep Φ m r ω k) ^ 2 =
        ∑ k ∈ range m, (Φ (dyadicGrid m j) ω k) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [shigaElemStep_eq_of_mem_Ioc Φ (Finset.mem_range.1 hj) (Finset.mem_range.1 hk) hrj ω]
    rw [hstep]
    exact ((hdom _ hj_le).1.sum_le_tsum (range m) fun _ _ ↦ sq_nonneg _).trans (hdom _ hj_le).2
  · push Not at hex
    have h0 : ∀ k ∈ range m, (shigaElemStep Φ m r ω k) ^ 2 = 0 := fun k _ ↦ by
      rw [shigaElemStep_eq_zero_of_forall_notMem Φ hex, zero_pow (by norm_num)]
    rw [Finset.sum_eq_zero h0]
    exact sq_nonneg D

/-- Pointwise `ℓ²` convergence of the dyadic step integrand at every `r ∈ (0, T]`. -/
lemma tendsto_tsum_sq_shigaElemStep_sub {Φ : ℝ≥0 → Ω → ℕ → ℝ} {ω : Ω} {T : ℝ≥0} {D : ℝ}
    (hcont : ∀ k, Continuous (fun r ↦ Φ r ω k))
    (hnorm_cont : Continuous (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2))
    (hdom : ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
      ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ D ^ 2)
    {r : ℝ≥0} (hr : r ∈ Set.Ioc (0 : ℝ≥0) T) :
    Tendsto (fun m ↦ ∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) atTop (𝓝 0) := by
  have hΦr_sum : Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) := (hdom r hr.2).1
  let d : ℕ → ℝ≥0 := fun m ↦
    if h : ∃ j < m * 2 ^ m, r ∈ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)) then
      dyadicGrid m h.choose
    else r
  have hd_spec : ∀ m ≥ Nat.ceil (r : ℝ),
      ∃ j < m * 2 ^ m, r ∈ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)) ∧
        d m = dyadicGrid m j := fun m hm ↦ by
    have hrm : r ≤ (m : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact (Nat.le_ceil (r : ℝ)).trans (Nat.cast_le.2 hm)
    have hex := exists_dyadicGrid_mem_Ioc hr.1 hrm
    refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, ?_⟩
    simp only [d, hex, ↓reduceDIte]
  have hd_lim : Tendsto d atTop (𝓝 r) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.1 hpow) ε hε
    refine ⟨max M₁ (Nat.ceil (r : ℝ)), fun m hm ↦ ?_⟩
    obtain ⟨j, _, hrj, hdm⟩ := hd_spec m (le_of_max_le_right hm)
    rw [NNReal.dist_eq, hdm, abs_of_neg (sub_neg.2 (NNReal.coe_lt_coe.2 hrj.1)), neg_sub]
    have hstep : ((r : ℝ) - (dyadicGrid m j : ℝ)) ≤ 1 / (2 : ℝ) ^ m := by
      have hhi : (r : ℝ) ≤ (dyadicGrid m (j + 1) : ℝ) := NNReal.coe_le_coe.2 hrj.2
      linarith [dyadicGrid_succ_sub m j]
    have hlt := hM₁ m (le_of_max_le_left hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hstep.trans_lt hlt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hΦr_sum.hasSum.tendsto_sum_nat) (ε / 8) (by positivity)
  have htail_r : ∑' k : ℕ, (Φ r ω (k + K)) ^ 2 < ε / 8 := by
    have hsplit := hΦr_sum.sum_add_tsum_nat_add K
    have htail_nn : 0 ≤ ∑' k : ℕ, (Φ r ω (k + K)) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    have hdist := hK K le_rfl
    rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub] at hdist
    linarith
  have hhead_lim : Tendsto (fun m ↦ ∑ k ∈ range K, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _k ∈ range K, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hk := (tendsto_shigaElemStep_of_continuous (hcont k) hr.1).sub
      (tendsto_const_nhds (x := Φ r ω k))
    simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using hk.pow 2
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.1 hhead_lim) (ε / 4) (by positivity)
  have htail_cont : Continuous (fun s ↦
      (∑' k : ℕ, (Φ s ω k) ^ 2) - ∑ k ∈ range K, (Φ s ω k) ^ 2) :=
    hnorm_cont.sub (continuous_finsetSum _ fun k _ ↦ (hcont k).pow 2)
  have htail_lim : Tendsto (fun m ↦
      (∑' k : ℕ, (Φ (d m) ω k) ^ 2) - ∑ k ∈ range K, (Φ (d m) ω k) ^ 2)
      atTop (𝓝 ((∑' k : ℕ, (Φ r ω k) ^ 2) - ∑ k ∈ range K, (Φ r ω k) ^ 2)) :=
    (htail_cont.tendsto r).comp hd_lim
  have htail_eq : (∑' k : ℕ, (Φ r ω k) ^ 2) - ∑ k ∈ range K, (Φ r ω k) ^ 2 =
      ∑' k : ℕ, (Φ r ω (k + K)) ^ 2 := by
    linarith [hΦr_sum.sum_add_tsum_nat_add K]
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.1 htail_lim) (ε / 8) (by positivity)
  refine ⟨max (max K (Nat.ceil (r : ℝ))) (max M₁ M₂), fun m hm ↦ ?_⟩
  have hKm : K ≤ m := (le_max_left _ _).trans (le_of_max_le_left hm)
  have hrm : Nat.ceil (r : ℝ) ≤ m := (le_max_right _ _).trans (le_of_max_le_left hm)
  have hm1 : M₁ ≤ m := (le_max_left _ _).trans (le_of_max_le_right hm)
  have hm2 : M₂ ≤ m := (le_max_right _ _).trans (le_of_max_le_right hm)
  obtain ⟨j, hj, hrj, hdm⟩ := hd_spec m hrm
  have hstep_sum : Summable (fun k : ℕ ↦ (shigaElemStep Φ m r ω k) ^ 2) :=
    (shigaElemStep_sq_tsum_le hdom m hr.2).1
  have hdiff_sum : Summable (fun k : ℕ ↦ (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ m r ω k + Φ r ω k)])
      ((hstep_sum.mul_left 2).add (hΦr_sum.mul_left 2))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
    ← hdiff_sum.sum_add_tsum_nat_add K]
  have h1 : ∑ k ∈ range K, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2 < ε / 4 := by
    have hdist := hM₁ m hm1
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hdist
    exact hdist
  have hstep_tail_sum : Summable (fun k : ℕ ↦ (shigaElemStep Φ m r ω (k + K)) ^ 2) :=
    hstep_sum.comp_injective (add_left_injective K)
  have hΦr_tail_sum : Summable (fun k : ℕ ↦ (Φ r ω (k + K)) ^ 2) :=
    hΦr_sum.comp_injective (add_left_injective K)
  have hdiff_tail_sum :
      Summable (fun k : ℕ ↦ (shigaElemStep Φ m r ω (k + K) - Φ r ω (k + K)) ^ 2) :=
    hdiff_sum.comp_injective (add_left_injective K)
  have h2 : ∑' k : ℕ, (shigaElemStep Φ m r ω (k + K) - Φ r ω (k + K)) ^ 2 ≤
      2 * (∑' k : ℕ, (shigaElemStep Φ m r ω (k + K)) ^ 2) +
        2 * (∑' k : ℕ, (Φ r ω (k + K)) ^ 2) := by
    calc ∑' k : ℕ, (shigaElemStep Φ m r ω (k + K) - Φ r ω (k + K)) ^ 2
        ≤ ∑' k : ℕ, (2 * (shigaElemStep Φ m r ω (k + K)) ^ 2 + 2 * (Φ r ω (k + K)) ^ 2) :=
          hdiff_tail_sum.tsum_le_tsum
            (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ m r ω (k + K) + Φ r ω (k + K))])
            ((hstep_tail_sum.mul_left 2).add (hΦr_tail_sum.mul_left 2))
      _ = 2 * (∑' k : ℕ, (shigaElemStep Φ m r ω (k + K)) ^ 2) +
          2 * (∑' k : ℕ, (Φ r ω (k + K)) ^ 2) := by
          rw [(hstep_tail_sum.mul_left 2).tsum_add (hΦr_tail_sum.mul_left 2),
            tsum_mul_left, tsum_mul_left]
  have hstep_tail_le : ∑' k : ℕ, (shigaElemStep Φ m r ω (k + K)) ^ 2 ≤
      (∑' k : ℕ, (Φ (d m) ω k) ^ 2) - ∑ k ∈ range K, (Φ (d m) ω k) ^ 2 := by
    have hsplit := hstep_sum.sum_add_tsum_nat_add K
    have htsum_eq : ∑' k : ℕ, (shigaElemStep Φ m r ω k) ^ 2 =
        ∑ k ∈ range m, (Φ (d m) ω k) ^ 2 := by
      rw [(shigaElemStep_sq_tsum_le hdom m hr.2).2.1]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hdm, shigaElemStep_eq_of_mem_Ioc Φ hj (Finset.mem_range.1 hk) hrj ω]
    have hK_eq : ∑ k ∈ range K, (shigaElemStep Φ m r ω k) ^ 2 =
        ∑ k ∈ range K, (Φ (d m) ω k) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [hdm, shigaElemStep_eq_of_mem_Ioc Φ hj ((Finset.mem_range.1 hk).trans_le hKm) hrj ω]
    have hdm_sum : Summable (fun k : ℕ ↦ (Φ (d m) ω k) ^ 2) :=
      (hdom (d m) (by rw [hdm]; exact hrj.1.le.trans hr.2)).1
    have hm_le : ∑ k ∈ range m, (Φ (d m) ω k) ^ 2 ≤ ∑' k : ℕ, (Φ (d m) ω k) ^ 2 :=
      hdm_sum.sum_le_tsum (range m) fun _ _ ↦ sq_nonneg _
    linarith
  have h3 : (∑' k : ℕ, (Φ (d m) ω k) ^ 2) - ∑ k ∈ range K, (Φ (d m) ω k) ^ 2 < ε / 4 := by
    have hdist := hM₂ m hm2
    rw [Real.dist_eq, htail_eq] at hdist
    linarith [(le_abs_self _).trans_lt hdist]
  linarith

/-- Pointwise time-integral convergence of `∑_{k < m'} (step m' - step m)^2` on `(s, t]` to
`∑' k, (step m - Φ)^2` as `m' → ∞`. -/
lemma tendsto_setIntegral_sum_sq_shigaElemStep_sub_pointwise
    {Φ : ℝ≥0 → Ω → ℕ → ℝ} {ω : Ω} {T : ℝ≥0} {D : ℝ}
    (hcont : ∀ k, Continuous (fun r ↦ Φ r ω k))
    (hnorm_cont : Continuous (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2))
    (hdom : ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
      ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ D ^ 2)
    (m : ℕ) {s t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun m' ↦ ∫ r in Set.Ioc s t,
        (∑ k ∈ range m', (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2) ∂nnvolume)
      atTop (𝓝 (∫ r in Set.Ioc s t,
        (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume)) := by
  have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 4 * D ^ 2) ?_
    (integrableOn_const (hs := hmeas_lt)) ?_ ?_
  · intro m'
    exact (Finset.measurable_sum _ fun k _ ↦
      ((measurable_shigaElemStep Φ m' ω k).sub
        (measurable_shigaElemStep Φ m ω k)).pow_const 2).aestronglyMeasurable
  · intro m'
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
    have hrT : r ≤ T := hr.2.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have h1 := (shigaElemStep_sq_tsum_le hdom m' hrT).2.2
    have h2 : ∑ k ∈ range m', (shigaElemStep Φ m r ω k) ^ 2 ≤ D ^ 2 := by
      calc ∑ k ∈ range m', (shigaElemStep Φ m r ω k) ^ 2
          ≤ ∑' k : ℕ, (shigaElemStep Φ m r ω k) ^ 2 :=
            (shigaElemStep_sq_tsum_le hdom m hrT).1.sum_le_tsum (range m') fun _ _ ↦ sq_nonneg _
        _ = ∑ k ∈ range m, (shigaElemStep Φ m r ω k) ^ 2 :=
            (shigaElemStep_sq_tsum_le hdom m hrT).2.1
        _ ≤ D ^ 2 := (shigaElemStep_sq_tsum_le hdom m hrT).2.2
    calc ∑ k ∈ range m', (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2
        ≤ ∑ k ∈ range m', (2 * (shigaElemStep Φ m' r ω k) ^ 2 +
            2 * (shigaElemStep Φ m r ω k) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by
            nlinarith [sq_nonneg (shigaElemStep Φ m' r ω k + shigaElemStep Φ m r ω k)]
      _ = 2 * (∑ k ∈ range m', (shigaElemStep Φ m' r ω k) ^ 2) +
          2 * (∑ k ∈ range m', (shigaElemStep Φ m r ω k) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * D ^ 2 := by linarith
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
    have hr0 : (0 : ℝ≥0) < r := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1
    have hrT : r ≤ T := hr.2.trans ht
    have hlim_sq := tendsto_tsum_sq_shigaElemStep_sub hcont hnorm_cont hdom ⟨hr0, hrT⟩
    have hΦ_sum := (hdom r hrT).1
    have hm_sum := (shigaElemStep_sq_tsum_le hdom m hrT).1
    have hm_le : ∑' k : ℕ, (shigaElemStep Φ m r ω k) ^ 2 ≤ D ^ 2 := by
      rw [(shigaElemStep_sq_tsum_le hdom m hrT).2.1]
      exact (shigaElemStep_sq_tsum_le hdom m hrT).2.2
    have htarget_sum : Summable (fun k : ℕ ↦ (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ m r ω k + Φ r ω k)])
        ((hm_sum.mul_left 2).add (hΦ_sum.mul_left 2))
    have hpair : Tendsto (fun m' ↦ ∑' k : ℕ,
        (shigaElemStep Φ m' r ω k - Φ r ω k) *
          (shigaElemStep Φ m' r ω k + Φ r ω k - 2 * shigaElemStep Φ m r ω k)) atTop (𝓝 0) := by
      refine tendsto_tsum_mul_zero_of_tendsto_tsum_sq (C := 18 * D ^ 2) (by positivity)
        (fun m' ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ m' r ω k + Φ r ω k)])
          (((shigaElemStep_sq_tsum_le hdom m' hrT).1.mul_left 2).add (hΦ_sum.mul_left 2)))
        (fun m' ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun k ↦ by
            nlinarith [sq_nonneg (shigaElemStep Φ m' r ω k - Φ r ω k),
              sq_nonneg (shigaElemStep Φ m' r ω k + 2 * shigaElemStep Φ m r ω k),
              sq_nonneg (Φ r ω k + 2 * shigaElemStep Φ m r ω k)])
          ((((shigaElemStep_sq_tsum_le hdom m' hrT).1.mul_left 3).add
            (hΦ_sum.mul_left 3)).add (hm_sum.mul_left 12)))
        (fun m' ↦ by
          have hs1 := (shigaElemStep_sq_tsum_le hdom m' hrT).1
          have hl1 : ∑' k : ℕ, (shigaElemStep Φ m' r ω k) ^ 2 ≤ D ^ 2 := by
            rw [(shigaElemStep_sq_tsum_le hdom m' hrT).2.1]
            exact (shigaElemStep_sq_tsum_le hdom m' hrT).2.2
          have hsum_b : Summable (fun k : ℕ ↦
              (shigaElemStep Φ m' r ω k + Φ r ω k - 2 * shigaElemStep Φ m r ω k) ^ 2) :=
            Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
              (fun k ↦ by
                nlinarith [sq_nonneg (shigaElemStep Φ m' r ω k - Φ r ω k),
                  sq_nonneg (shigaElemStep Φ m' r ω k + 2 * shigaElemStep Φ m r ω k),
                  sq_nonneg (Φ r ω k + 2 * shigaElemStep Φ m r ω k)])
              (((hs1.mul_left 3).add (hΦ_sum.mul_left 3)).add (hm_sum.mul_left 12))
          calc ∑' k : ℕ, (shigaElemStep Φ m' r ω k + Φ r ω k - 2 * shigaElemStep Φ m r ω k) ^ 2
              ≤ ∑' k : ℕ, (3 * (shigaElemStep Φ m' r ω k) ^ 2 + 3 * (Φ r ω k) ^ 2 +
                  12 * (shigaElemStep Φ m r ω k) ^ 2) :=
                hsum_b.tsum_le_tsum (fun k ↦ by
                  nlinarith [sq_nonneg (shigaElemStep Φ m' r ω k - Φ r ω k),
                    sq_nonneg (shigaElemStep Φ m' r ω k + 2 * shigaElemStep Φ m r ω k),
                    sq_nonneg (Φ r ω k + 2 * shigaElemStep Φ m r ω k)])
                  (((hs1.mul_left 3).add (hΦ_sum.mul_left 3)).add (hm_sum.mul_left 12))
            _ = 3 * (∑' k : ℕ, (shigaElemStep Φ m' r ω k) ^ 2) +
                3 * (∑' k : ℕ, (Φ r ω k) ^ 2) +
                12 * (∑' k : ℕ, (shigaElemStep Φ m r ω k) ^ 2) := by
                rw [((hs1.mul_left 3).add (hΦ_sum.mul_left 3)).tsum_add (hm_sum.mul_left 12),
                  (hs1.mul_left 3).tsum_add (hΦ_sum.mul_left 3),
                  tsum_mul_left, tsum_mul_left, tsum_mul_left]
            _ ≤ 18 * D ^ 2 := by linarith [(hdom r hrT).2])
        hlim_sq
    have hshift : Tendsto (fun m' ↦ (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) +
        ∑' k : ℕ, (shigaElemStep Φ m' r ω k - Φ r ω k) *
          (shigaElemStep Φ m' r ω k + Φ r ω k - 2 * shigaElemStep Φ m r ω k))
        atTop (𝓝 (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hpair
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop m] with m' hm'
    have hzero : ∀ k ∉ range m',
        (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2 = 0 := fun k hk ↦ by
      have hk1 : m' ≤ k := not_lt.1 (Finset.mem_range.not.1 hk)
      rw [shigaElemStep_eq_zero_of_ge Φ hk1 r ω,
        shigaElemStep_eq_zero_of_ge Φ (hm'.trans hk1) r ω, sub_self, zero_pow (by norm_num)]
    have hlhs_sum : Summable (fun k : ℕ ↦
        (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2) :=
      summable_of_ne_finset_zero hzero
    have hlhs_eq : ∑ k ∈ range m', (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2 =
        ∑' k : ℕ, (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2 :=
      (tsum_eq_sum hzero).symm
    rw [hlhs_eq]
    have hdiff_id : (fun k : ℕ ↦ (shigaElemStep Φ m' r ω k - Φ r ω k) *
        (shigaElemStep Φ m' r ω k + Φ r ω k - 2 * shigaElemStep Φ m r ω k)) =
        fun k : ℕ ↦ (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2 -
          (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2 := by
      ext k; ring
    rw [hdiff_id, hlhs_sum.tsum_sub htarget_sum]; ring

/-- Pathwise `nnvolume`-integrability and bound of `r ↦ ∑' k, (shigaElemStep Φ m r ω k - Φ r ω k)^2`
on `(0, t]` under continuity and domination. -/
lemma integrableOn_tsum_sq_shigaElemStep_sub {Φ : ℝ≥0 → Ω → ℕ → ℝ} {ω : Ω} {t : ℝ≥0} {D : ℝ}
    (hcont : ∀ k, Continuous (fun r ↦ Φ r ω k))
    (hdom : ∀ r ≤ t, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
      ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ D ^ 2)
    (m : ℕ) :
    IntegrableOn (fun r ↦ ∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2)
        (Set.Ioc (0 : ℝ≥0) t) nnvolume ∧
      ∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume ≤ 4 * (t : ℝ) * D ^ 2 := by
  have hmeas_lt : nnvolume (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  have hbd : ∀ r ∈ Set.Ioc (0 : ℝ≥0) t,
      ∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2 ≤ 4 * D ^ 2 := fun r hr ↦ by
    have hs1 := shigaElemStep_sq_tsum_le hdom m hr.2
    have hs2 := hdom r hr.2
    have hdiff_s : Summable (fun k : ℕ ↦ (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ m r ω k + Φ r ω k)])
        ((hs1.1.mul_left 2).add (hs2.1.mul_left 2))
    calc ∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2
        ≤ ∑' k : ℕ, (2 * (shigaElemStep Φ m r ω k) ^ 2 + 2 * (Φ r ω k) ^ 2) :=
          hdiff_s.tsum_le_tsum
            (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ m r ω k + Φ r ω k)])
            ((hs1.1.mul_left 2).add (hs2.1.mul_left 2))
      _ = 2 * (∑' k : ℕ, (shigaElemStep Φ m r ω k) ^ 2) + 2 * (∑' k : ℕ, (Φ r ω k) ^ 2) := by
          rw [(hs1.1.mul_left 2).tsum_add (hs2.1.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ ≤ 4 * D ^ 2 := by rw [hs1.2.1]; linarith [hs1.2.2, hs2.2]
  have hint_r : IntegrableOn (fun r ↦ ∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2)
      (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
    refine (integrableOn_const (hs := hmeas_lt) (C := 4 * D ^ 2)).mono' ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun K r ↦ ∑ k ∈ range K, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2)
        (fun K ↦ (Finset.measurable_sum _ fun k _ ↦
          ((measurable_shigaElemStep Φ m ω k).sub (hcont k).measurable).pow_const
            2).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
      have hs1 := shigaElemStep_sq_tsum_le hdom m hr.2
      have hs2 := hdom r hr.2
      exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ m r ω k + Φ r ω k)])
        ((hs1.1.mul_left 2).add (hs2.1.mul_left 2))).hasSum.tendsto_sum_nat
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
      exact hbd r hr
  refine ⟨hint_r, ?_⟩
  calc ∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume
      ≤ ∫ _r in Set.Ioc (0 : ℝ≥0) t, (4 * D ^ 2) ∂nnvolume :=
        setIntegral_mono_on hint_r (integrableOn_const (hs := hmeas_lt)) measurableSet_Ioc hbd
    _ = 4 * (t : ℝ) * D ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
          ENNReal.coe_toReal, tsub_zero]; ring

/-- `P`-integrability and `ℱ t`-a.e. strong measurability of the squared `ℓ²`-error time integral
`ω ↦ ∫ r in Ioc 0 t, ∑' k, (shigaElemStep Φ m r ω k - Φ r ω k)^2 ∂nnvolume`. -/
lemma integrable_setIntegral_tsum_sq_shigaElemStep_sub
    {Φ Φ_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ_ad r ω k))
    (hΦ_eq : ∀ r k, (fun ω ↦ Φ_ad r ω k) =ᵐ[P] fun ω ↦ Φ r ω k)
    (hΦ_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun r ↦ Φ r ω k))
    (hΦ_norm_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2))
    (hΦ_dom : ∀ T : ℝ≥0, ∃ D : Ω → ℝ, MemLp D 2 P ∧
      ∀ᵐ ω ∂P, ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
        ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ (D ω) ^ 2)
    (m : ℕ) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t,
      (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume) P := by
  obtain ⟨D, hD_l2, hD_ae⟩ := hΦ_dom t
  have hsm_fin (k' : ℕ) : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t,
      (∑ k ∈ range (m + k'),
        (shigaElemStep Φ_ad (m + k') r ω k - shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume) := by
    have hrew : (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∑ k ∈ range (m + k'),
          (shigaElemStep Φ_ad (m + k') r ω k - shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume) =
        fun ω ↦ ∑ j' ∈ range ((m + k') * 2 ^ (m + k')),
          ((max 0 (min t (dyadicGrid (m + k') (j' + 1))) : ℝ) -
            (max 0 (min t (dyadicGrid (m + k') j')) : ℝ)) *
            ∑ k ∈ range (m + k'),
              (clampedCoeff (dyadicGrid (m + k')) 0 t
                (dyadicDiffCoeff Φ_ad m (m + k')) j' k ω) ^ 2 :=
      funext fun ω ↦ setIntegral_sum_sq_shigaElemStep_sub Φ_ad (Nat.le_add_right m k') t ω
    rw [hrew]
    refine Finset.stronglyMeasurable_fun_sum _ fun j' _ ↦
      stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_)
    have hsm_c := clampedCoeff_stronglyMeasurable (τ := dyadicGrid (m + k')) (s := 0) (t := t)
      (dyadicDiffCoeff_stronglyMeasurable hΦ_sm (Nat.le_add_right m k') j' k)
    exact (hsm_c.mono (ℱ.mono (max_le (zero_le : (0 : ℝ≥0) ≤ t) (min_le_left _ _)))).pow 2
  have hlim_k' : ∀ᵐ ω ∂P, Tendsto (fun k' ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t,
      (∑ k ∈ range (m + k'),
        (shigaElemStep Φ_ad (m + k') r ω k - shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume)
      atTop (𝓝 (∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume)) := by
    filter_upwards [ae_all_iff.2 hΦ_cont, hΦ_norm_cont, hD_ae, ae_shigaElemStep_eq hΦ_eq]
      with ω hcont hnorm hdom heq
    have hsub := (tendsto_setIntegral_sum_sq_shigaElemStep_sub_pointwise
      hcont hnorm hdom m le_rfl (s := 0) (t := t)).comp (tendsto_add_atTop_nat m)
    simpa only [Function.comp_def, heq, Nat.add_comm] using hsub
  refine (hD_l2.integrable_sq.const_mul (4 * (t : ℝ))).mono'
    ((aestronglyMeasurable_sub_of_tendsto_ae hsm_fin hlim_k').mono (ℱ.le t)) ?_
  filter_upwards [ae_all_iff.2 hΦ_cont, hD_ae] with ω hcont hdom
  rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
    tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact (integrableOn_tsum_sq_shigaElemStep_sub hcont hdom m).2

/-- The bracket increment `ω ↦ ∫ r in Ioc s t, ∑' k, (Φ r ω k) ^ 2 ∂nnvolume` is
`ℱ t`-a.e. strongly measurable and integrable under the domination hypothesis. -/
lemma aestronglyMeasurable_and_integrable_bracket_inc
    {Φ Φ_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ_ad r ω k))
    (hΦ_eq : ∀ r k, (fun ω ↦ Φ_ad r ω k) =ᵐ[P] fun ω ↦ Φ r ω k)
    (hΦ_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun r ↦ Φ r ω k))
    (hΦ_norm_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2))
    (hΦ_dom : ∀ T : ℝ≥0, ∃ D : Ω → ℝ, MemLp D 2 P ∧
      ∀ᵐ ω ∂P, ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
        ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ (D ω) ^ 2)
    {s t : ℝ≥0} (hst : s ≤ t) :
    AEStronglyMeasurable[ℱ t]
        (fun ω ↦ ∫ r in Set.Ioc s t, ∑' k : ℕ, (Φ r ω k) ^ 2 ∂nnvolume) P ∧
      Integrable (fun ω ↦ ∫ r in Set.Ioc s t, ∑' k : ℕ, (Φ r ω k) ^ 2 ∂nnvolume) P := by
  obtain ⟨D, hD_l2, hD_ae⟩ := hΦ_dom t
  have hstep_sm (m' : ℕ) : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ r in Set.Ioc s t,
      (∑ k ∈ range m', (shigaElemStep Φ_ad m' r ω k) ^ 2) ∂nnvolume) := by
    have hrew : (fun ω ↦ ∫ r in Set.Ioc s t,
        (∑ k ∈ range m', (shigaElemStep Φ_ad m' r ω k) ^ 2) ∂nnvolume) =
        fun ω ↦ ∑ k ∈ range m', ∑ j ∈ range (m' * 2 ^ m'),
          ((max s (min t (dyadicGrid m' (j + 1))) : ℝ) -
            (max s (min t (dyadicGrid m' j)) : ℝ)) *
            (clampedCoeff (dyadicGrid m') s t
              (fun j k ω ↦ Φ_ad (dyadicGrid m' j) ω k) j k ω) ^ 2 := by
      ext ω
      rw [integral_finsetSum _ fun k _ ↦ integrableOn_shigaElemStep_sq Φ_ad m' k s t ω]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [setIntegral_shigaElemStep_sq_eq Φ_ad m' k hst ω]
      simp [Finset.mem_range.1 hk]
    rw [hrew]
    refine Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
      Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    refine stronglyMeasurable_const.mul ?_
    have hsm_c := clampedCoeff_stronglyMeasurable (τ := dyadicGrid m') (s := s) (t := t)
      (a := fun j k ω ↦ Φ_ad (dyadicGrid m' j) ω k) (j := j) (k := k)
      (hΦ_sm (dyadicGrid m' j) k)
    exact (hsm_c.mono (ℱ.mono (max_le hst (min_le_left _ _)))).pow 2
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun m' ↦ ∫ r in Set.Ioc s t,
      (∑ k ∈ range m', (shigaElemStep Φ_ad m' r ω k) ^ 2) ∂nnvolume)
      atTop (𝓝 (∫ r in Set.Ioc s t, ∑' k : ℕ, (Φ r ω k) ^ 2 ∂nnvolume)) := by
    filter_upwards [ae_all_iff.2 hΦ_cont, hΦ_norm_cont, hD_ae, ae_shigaElemStep_eq hΦ_eq]
      with ω hcont hnorm hdom heq
    have h0 := tendsto_setIntegral_sum_sq_shigaElemStep_sub_pointwise hcont hnorm hdom 0 le_rfl
      (s := s) (t := t)
    simpa only [shigaElemStep_zero, sub_zero, zero_sub, neg_sq, heq] using h0
  have haesm_t := aestronglyMeasurable_sub_of_tendsto_ae hstep_sm hlim_ae
  refine ⟨haesm_t, ?_⟩
  refine (hD_l2.integrable_sq.const_mul ((t : ℝ) - (s : ℝ))).mono' (haesm_t.mono (ℱ.le t)) ?_
  filter_upwards [hΦ_norm_cont, hD_ae] with ω hnorm hdom
  have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
    tsum_nonneg fun _ ↦ sq_nonneg _)]
  have hint_t : IntegrableOn (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2) (Set.Ioc s t) nnvolume :=
    hnorm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  calc ∫ r in Set.Ioc s t, ∑' k : ℕ, (Φ r ω k) ^ 2 ∂nnvolume
      ≤ ∫ _r in Set.Ioc s t, (D ω) ^ 2 ∂nnvolume :=
        setIntegral_mono_on hint_t (integrableOn_const (hs := hmeas_lt)) measurableSet_Ioc
          fun r hr ↦ (hdom r hr.2).2
    _ = ((t : ℝ) - (s : ℝ)) * (D ω) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
          ENNReal.coe_toReal, NNReal.coe_sub hst]

/-- Each mode drift `ω ↦ ∫ r in Ioc s t, Φ r ω k ∂nnvolume` is `ℱ t`-a.e. strongly measurable
and belongs to `L²(P)` under the domination hypothesis. -/
lemma aestronglyMeasurable_and_memLp_modeDrift
    {Φ Φ_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ_ad r ω k))
    (hΦ_eq : ∀ r k, (fun ω ↦ Φ_ad r ω k) =ᵐ[P] fun ω ↦ Φ r ω k)
    (hΦ_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun r ↦ Φ r ω k))
    (hΦ_dom : ∀ T : ℝ≥0, ∃ D : Ω → ℝ, MemLp D 2 P ∧
      ∀ᵐ ω ∂P, ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
        ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ (D ω) ^ 2)
    (k : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    AEStronglyMeasurable[ℱ t]
        (fun ω ↦ ∫ r in Set.Ioc s t, Φ r ω k ∂nnvolume) P ∧
      MemLp (fun ω ↦ ∫ r in Set.Ioc s t, Φ r ω k ∂nnvolume) 2 P := by
  obtain ⟨D, hD_l2, hD_ae⟩ := hΦ_dom t
  have hstep_sm (m' : ℕ) : StronglyMeasurable[ℱ t]
      (fun ω ↦ ∫ r in Set.Ioc s t, shigaElemStep Φ_ad m' r ω k ∂nnvolume) := by
    have hrew : (fun ω ↦ ∫ r in Set.Ioc s t, shigaElemStep Φ_ad m' r ω k ∂nnvolume) =
        fun ω ↦ if k < m' then
          ∑ j ∈ range (m' * 2 ^ m'),
            ((max s (min t (dyadicGrid m' (j + 1))) : ℝ) -
              (max s (min t (dyadicGrid m' j)) : ℝ)) *
              clampedCoeff (dyadicGrid m') s t
                (fun j k ω ↦ Φ_ad (dyadicGrid m' j) ω k) j k ω
        else 0 := funext fun ω ↦ setIntegral_shigaElemStep_eq Φ_ad m' k hst ω
    rw [hrew]
    split_ifs
    · refine Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ stronglyMeasurable_const.mul ?_
      have hsm_c := clampedCoeff_stronglyMeasurable (τ := dyadicGrid m') (s := s) (t := t)
        (a := fun j k ω ↦ Φ_ad (dyadicGrid m' j) ω k) (j := j) (k := k)
        (hΦ_sm (dyadicGrid m' j) k)
      exact hsm_c.mono (ℱ.mono (max_le hst (min_le_left _ _)))
    · exact stronglyMeasurable_const
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto
      (fun m' ↦ ∫ r in Set.Ioc s t, shigaElemStep Φ_ad m' r ω k ∂nnvolume)
      atTop (𝓝 (∫ r in Set.Ioc s t, Φ r ω k ∂nnvolume)) := by
    filter_upwards [hΦ_cont k, hD_ae, ae_shigaElemStep_eq hΦ_eq] with ω hcont hdom heq
    have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
      rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
    have hrew_m (m' : ℕ) : (fun r ↦ shigaElemStep Φ_ad m' r ω k) =
        fun r ↦ shigaElemStep Φ m' r ω k := funext fun r ↦ heq m' r k
    simp_rw [hrew_m]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ |D ω|)
      (fun m' ↦ (measurable_shigaElemStep Φ m' ω k).aestronglyMeasurable)
      (integrableOn_const (hs := hmeas_lt)) ?_ ?_
    · intro m'
      refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 := shigaElemStep_sq_tsum_le hdom m' hr.2
      exact sq_le_sq.1 ((h1.1.le_tsum k fun _ _ ↦ sq_nonneg _).trans (h1.2.1 ▸ h1.2.2))
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
      exact tendsto_shigaElemStep_of_continuous hcont
        (lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1)
  have haesm_t := aestronglyMeasurable_sub_of_tendsto_ae hstep_sm hlim_ae
  refine ⟨haesm_t, ?_⟩
  refine (hD_l2.const_mul ((t : ℝ) - (s : ℝ))).mono (haesm_t.mono (ℱ.le t)) ?_
  filter_upwards [hΦ_cont k, hD_ae] with ω hcont hdom
  have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  calc |∫ r in Set.Ioc s t, Φ r ω k ∂nnvolume|
      ≤ ∫ r in Set.Ioc s t, |Φ r ω k| ∂nnvolume := abs_integral_le_integral_abs
    _ ≤ ∫ _r in Set.Ioc s t, |D ω| ∂nnvolume := by
        refine setIntegral_mono_on (hcont.abs.continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) (integrableOn_const (hs := hmeas_lt)) measurableSet_Ioc
          fun r hr ↦ ?_
        exact sq_le_sq.1 (((hdom r hr.2).1.le_tsum k fun _ _ ↦ sq_nonneg _).trans (hdom r hr.2).2)
    _ = ((t : ℝ) - (s : ℝ)) * |D ω| := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
          ENNReal.coe_toReal, NNReal.coe_sub hst]

/-- Global `L²(P × (0, t])` convergence of the dyadic step integrand to `Φ`. -/
lemma tendsto_integral_sq_shigaElemStep_sub
    {Φ Φ_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ_ad r ω k))
    (hΦ_eq : ∀ r k, (fun ω ↦ Φ_ad r ω k) =ᵐ[P] fun ω ↦ Φ r ω k)
    (hΦ_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun r ↦ Φ r ω k))
    (hΦ_norm_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2))
    (hΦ_dom : ∀ T : ℝ≥0, ∃ D : Ω → ℝ, MemLp D 2 P ∧
      ∀ᵐ ω ∂P, ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
        ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ (D ω) ^ 2)
    (t : ℝ≥0) :
    Tendsto (fun m ↦ ∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨D, hD_l2, hD_ae⟩ := hΦ_dom t
  have hmeas_lt : nnvolume (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  have h0 : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ 4 * (t : ℝ) * (D ω) ^ 2)
    (fun m ↦ (integrable_setIntegral_tsum_sq_shigaElemStep_sub
      hΦ_sm hΦ_eq hΦ_cont hΦ_norm_cont hΦ_dom m t).aestronglyMeasurable)
    (hD_l2.integrable_sq.const_mul _) ?_ ?_
  · intro m
    filter_upwards [ae_all_iff.2 hΦ_cont, hD_ae] with ω hcont hdom
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact (integrableOn_tsum_sq_shigaElemStep_sub hcont hdom m).2
  · filter_upwards [ae_all_iff.2 hΦ_cont, hΦ_norm_cont, hD_ae] with ω hcont hnorm hdom
    have h0r : (0 : ℝ) = ∫ _r in Set.Ioc (0 : ℝ≥0) t, (0 : ℝ) ∂nnvolume := by simp
    rw [h0r]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 4 * (D ω) ^ 2)
      (fun m ↦ (integrableOn_tsum_sq_shigaElemStep_sub hcont hdom m).1.aestronglyMeasurable)
      (integrableOn_const (hs := hmeas_lt)) ?_ ?_
    · intro m
      refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
      have hs1 := shigaElemStep_sq_tsum_le hdom m hr.2
      have hs2 := hdom r hr.2
      have hds : Summable (fun k : ℕ ↦ (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ m r ω k + Φ r ω k)])
          ((hs1.1.mul_left 2).add (hs2.1.mul_left 2))
      calc ∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2
          ≤ ∑' k : ℕ, (2 * (shigaElemStep Φ m r ω k) ^ 2 + 2 * (Φ r ω k) ^ 2) :=
            hds.tsum_le_tsum
              (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ m r ω k + Φ r ω k)])
              ((hs1.1.mul_left 2).add (hs2.1.mul_left 2))
        _ = 2 * (∑' k : ℕ, (shigaElemStep Φ m r ω k) ^ 2) + 2 * (∑' k : ℕ, (Φ r ω k) ^ 2) := by
            rw [(hs1.1.mul_left 2).tsum_add (hs2.1.mul_left 2), tsum_mul_left, tsum_mul_left]
        _ ≤ 4 * (D ω) ^ 2 := by rw [hs1.2.1]; linarith [hs1.2.2, hs2.2]
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
      exact tendsto_tsum_sq_shigaElemStep_sub hcont hnorm hdom hr

/-- The dyadic elementary stochastic integrals `shigaElemInt W Φ_ad m t` form an `L²(P)` Cauchy
sequence at every time `t : ℝ≥0`. -/
lemma cauchySeq_shigaElemInt
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : IsCylindricalPreBrownian ℱ W P)
    {Φ Φ_ad : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ_ad r ω k))
    (hΦ_eq : ∀ r k, (fun ω ↦ Φ_ad r ω k) =ᵐ[P] fun ω ↦ Φ r ω k)
    (hΦ_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun r ↦ Φ r ω k))
    (hΦ_norm_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2))
    (hΦ_dom : ∀ T : ℝ≥0, ∃ D : Ω → ℝ, MemLp D 2 P ∧
      ∀ᵐ ω ∂P, ∀ r ≤ T, Summable (fun k : ℕ ↦ (Φ r ω k) ^ 2) ∧
        ∑' k : ℕ, (Φ r ω k) ^ 2 ≤ (D ω) ^ 2)
    (hmem : ∀ m t, MemLp (shigaElemInt W Φ_ad m t) 2 P) (t : ℝ≥0) :
    CauchySeq (fun m ↦ (hmem m t).toLp (shigaElemInt W Φ_ad m t)) := by
  have hL2_lim := tendsto_integral_sq_shigaElemStep_sub hΦ_sm hΦ_eq hΦ_cont hΦ_norm_cont hΦ_dom t
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hL2_lim) (ε ^ 2 / 4) (by positivity)
  have hsq_bound : ∀ m m', m ≤ m' → M ≤ m →
      dist ((hmem m' t).toLp (shigaElemInt W Φ_ad m' t))
        ((hmem m t).toLp (shigaElemInt W Φ_ad m t)) < ε := fun m m' hmm' hMm ↦ by
    have hdiff_l2 : MemLp (shigaElemInt W Φ_ad m' t - shigaElemInt W Φ_ad m t) 2 P :=
      (hmem m' t).sub (hmem m t)
    have hdist_sq : dist ((hmem m' t).toLp (shigaElemInt W Φ_ad m' t))
        ((hmem m t).toLp (shigaElemInt W Φ_ad m t)) ^ 2 =
        ∫ ω, (shigaElemInt W Φ_ad m' t ω - shigaElemInt W Φ_ad m t ω) ^ 2 ∂P := by
      rw [dist_eq_norm, ← MemLp.toLp_sub (hmem m' t) (hmem m t),
        norm_toLp_sq_eq_integral_sq hdiff_l2]
      rfl
    have hΦ_l2 (r : ℝ≥0) (k : ℕ) : MemLp (fun ω ↦ Φ_ad r ω k) 2 P :=
      memLp_Φ_ad_of_dom hΦ_sm hΦ_eq hΦ_dom r k
    have hsq_eq : ∫ ω, (shigaElemInt W Φ_ad m' t ω - shigaElemInt W Φ_ad m t ω) ^ 2 ∂P =
        ∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
          (∑ k ∈ range m',
            (shigaElemStep Φ_ad m' r ω k - shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume) ∂P := by
      have h1 : (fun ω ↦ (shigaElemInt W Φ_ad m' t ω - shigaElemInt W Φ_ad m t ω) ^ 2) =
          fun ω ↦ (gridElemInt W (dyadicGrid m') (m' * 2 ^ m') m'
            (dyadicDiffCoeff Φ_ad m m') t ω) ^ 2 -
            (gridElemInt W (dyadicGrid m') (m' * 2 ^ m') m'
              (dyadicDiffCoeff Φ_ad m m') 0 ω) ^ 2 := by
        ext ω
        rw [shigaElemInt_sub_eq_gridElemInt W Φ_ad hmm' t ω, gridElemInt_zero,
          zero_pow (by norm_num), sub_zero]
      rw [h1, ← setIntegral_univ, setIntegral_gridElemInt_sq_sub_eq hW (dyadicGrid_mono m')
        (m' * 2 ^ m') m'
        (fun j' _ k _ ↦ dyadicDiffCoeff_stronglyMeasurable hΦ_sm hmm' j' k)
        (fun j' _ k _ ↦ dyadicDiffCoeff_memLp hΦ_l2 m m' j' k)
        (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ]
      simp_rw [setIntegral_univ]
      have hterm_int (j' k : ℕ) : Integrable
          (fun ω ↦ (clampedCoeff (dyadicGrid m') 0 t (dyadicDiffCoeff Φ_ad m m') j' k ω) ^ 2) P :=
        (clampedCoeff_memLp (dyadicDiffCoeff_memLp hΦ_l2 m m' j' k)).integrable_sq
      have hswap : (∑ j' ∈ range (m' * 2 ^ m'),
          ((max 0 (min t (dyadicGrid m' (j' + 1))) : ℝ) -
            (max 0 (min t (dyadicGrid m' j')) : ℝ)) *
            ∑ k ∈ range m', ∫ ω,
              (clampedCoeff (dyadicGrid m') 0 t (dyadicDiffCoeff Φ_ad m m') j' k ω) ^ 2 ∂P) =
          ∫ ω, (∑ j' ∈ range (m' * 2 ^ m'),
            ((max 0 (min t (dyadicGrid m' (j' + 1))) : ℝ) -
              (max 0 (min t (dyadicGrid m' j')) : ℝ)) *
              ∑ k ∈ range m',
                (clampedCoeff (dyadicGrid m') 0 t (dyadicDiffCoeff Φ_ad m m') j' k ω) ^ 2) ∂P := by
        rw [integral_finsetSum _ fun j' _ ↦
          (integrable_finsetSum _ fun k _ ↦ hterm_int j' k).const_mul _]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hterm_int j' k]
      simp only [NNReal.coe_zero]
      rw [hswap]
      exact integral_congr_ae (.of_forall fun ω ↦
        (setIntegral_sum_sq_shigaElemStep_sub Φ_ad hmm' t ω).symm)
    obtain ⟨D, _, hD_ae⟩ := hΦ_dom t
    have hmeas_lt : nnvolume (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤ := by
      rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
    have hdom_int (n : ℕ) :=
      integrable_setIntegral_tsum_sq_shigaElemStep_sub hΦ_sm hΦ_eq hΦ_cont hΦ_norm_cont hΦ_dom n t
    have htri : ∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
          (∑ k ∈ range m',
            (shigaElemStep Φ_ad m' r ω k - shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume) ∂P ≤
        2 * (∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
          (∑' k : ℕ, (shigaElemStep Φ m' r ω k - Φ r ω k) ^ 2) ∂nnvolume) ∂P) +
        2 * (∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
          (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume) ∂P) := by
      have hlhs_int : Integrable (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t,
          (∑ k ∈ range m',
            (shigaElemStep Φ_ad m' r ω k - shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume) P := by
        have hrew : (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ≥0) t,
            (∑ k ∈ range m',
              (shigaElemStep Φ_ad m' r ω k - shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume) =
            fun ω ↦ ∑ j' ∈ range (m' * 2 ^ m'),
              ((max 0 (min t (dyadicGrid m' (j' + 1))) : ℝ) -
                (max 0 (min t (dyadicGrid m' j')) : ℝ)) *
                ∑ k ∈ range m',
                  (clampedCoeff (dyadicGrid m') 0 t
                    (dyadicDiffCoeff Φ_ad m m') j' k ω) ^ 2 :=
          funext fun ω ↦ setIntegral_sum_sq_shigaElemStep_sub Φ_ad hmm' t ω
        rw [hrew]
        exact integrable_finsetSum _ fun j' _ ↦
          (integrable_finsetSum _ fun k _ ↦
            (clampedCoeff_memLp (dyadicDiffCoeff_memLp hΦ_l2 m m' j' k)).integrable_sq).const_mul _
      have hrhs_int : Integrable (fun ω ↦
          2 * (∫ r in Set.Ioc (0 : ℝ≥0) t,
            (∑' k : ℕ, (shigaElemStep Φ m' r ω k - Φ r ω k) ^ 2) ∂nnvolume) +
          2 * (∫ r in Set.Ioc (0 : ℝ≥0) t,
            (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume)) P :=
        ((hdom_int m').const_mul 2).add ((hdom_int m).const_mul 2)
      calc ∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
              (∑ k ∈ range m',
                (shigaElemStep Φ_ad m' r ω k - shigaElemStep Φ_ad m r ω k) ^ 2) ∂nnvolume) ∂P
          ≤ ∫ ω, (2 * (∫ r in Set.Ioc (0 : ℝ≥0) t,
                (∑' k : ℕ, (shigaElemStep Φ m' r ω k - Φ r ω k) ^ 2) ∂nnvolume) +
              2 * (∫ r in Set.Ioc (0 : ℝ≥0) t,
                (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume)) ∂P := by
            refine integral_mono_ae hlhs_int hrhs_int ?_
            filter_upwards [ae_all_iff.2 hΦ_cont, hD_ae, ae_shigaElemStep_eq hΦ_eq]
              with ω hcont hdom heq
            have hint_n (n : ℕ) := (integrableOn_tsum_sq_shigaElemStep_sub hcont hdom n).1
            have hint_l : IntegrableOn (fun r ↦ ∑ k ∈ range m',
                (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2)
                (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
              refine (integrableOn_const (hs := hmeas_lt) (C := 4 * (D ω) ^ 2)).mono'
                ((Finset.measurable_sum _ fun k _ ↦
                  ((measurable_shigaElemStep Φ m' ω k).sub
                    (measurable_shigaElemStep Φ m ω k)).pow_const 2).aestronglyMeasurable) ?_
              refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              have h1 := (shigaElemStep_sq_tsum_le hdom m' hr.2).2.2
              have h2 : ∑ k ∈ range m', (shigaElemStep Φ m r ω k) ^ 2 ≤ (D ω) ^ 2 := by
                calc ∑ k ∈ range m', (shigaElemStep Φ m r ω k) ^ 2
                    ≤ ∑' k : ℕ, (shigaElemStep Φ m r ω k) ^ 2 :=
                      (shigaElemStep_sq_tsum_le hdom m hr.2).1.sum_le_tsum (range m')
                        fun _ _ ↦ sq_nonneg _
                  _ = ∑ k ∈ range m, (shigaElemStep Φ m r ω k) ^ 2 :=
                      (shigaElemStep_sq_tsum_le hdom m hr.2).2.1
                  _ ≤ (D ω) ^ 2 := (shigaElemStep_sq_tsum_le hdom m hr.2).2.2
              calc ∑ k ∈ range m', (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2
                  ≤ ∑ k ∈ range m', (2 * (shigaElemStep Φ m' r ω k) ^ 2 +
                      2 * (shigaElemStep Φ m r ω k) ^ 2) :=
                    Finset.sum_le_sum fun k _ ↦ by
                      nlinarith [sq_nonneg (shigaElemStep Φ m' r ω k + shigaElemStep Φ m r ω k)]
                _ = 2 * (∑ k ∈ range m', (shigaElemStep Φ m' r ω k) ^ 2) +
                    2 * (∑ k ∈ range m', (shigaElemStep Φ m r ω k) ^ 2) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                _ ≤ 4 * (D ω) ^ 2 := by linarith
            simp_rw [heq]
            rw [← integral_const_mul, ← integral_const_mul,
              ← integral_add ((hint_n m').const_mul 2) ((hint_n m).const_mul 2)]
            refine setIntegral_mono_on hint_l
              (((hint_n m').const_mul 2).add ((hint_n m).const_mul 2)) measurableSet_Ioc
              fun r hr ↦ ?_
            have hs_n (n : ℕ) : Summable (fun k : ℕ ↦ (shigaElemStep Φ n r ω k - Φ r ω k) ^ 2) :=
              Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
                (fun k ↦ by nlinarith [sq_nonneg (shigaElemStep Φ n r ω k + Φ r ω k)])
                (((shigaElemStep_sq_tsum_le hdom n hr.2).1.mul_left 2).add
                  ((hdom r hr.2).1.mul_left 2))
            calc ∑ k ∈ range m', (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2
                ≤ ∑ k ∈ range m', (2 * (shigaElemStep Φ m' r ω k - Φ r ω k) ^ 2 +
                    2 * (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) :=
                  Finset.sum_le_sum fun k _ ↦ by
                    nlinarith [sq_nonneg ((shigaElemStep Φ m' r ω k - Φ r ω k) +
                      (shigaElemStep Φ m r ω k - Φ r ω k))]
              _ = 2 * (∑ k ∈ range m', (shigaElemStep Φ m' r ω k - Φ r ω k) ^ 2) +
                  2 * (∑ k ∈ range m', (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              _ ≤ 2 * (∑' k : ℕ, (shigaElemStep Φ m' r ω k - Φ r ω k) ^ 2) +
                  2 * (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left ((hs_n m').sum_le_tsum (range m')
                      fun _ _ ↦ sq_nonneg _) (by norm_num))
                    (mul_le_mul_of_nonneg_left ((hs_n m).sum_le_tsum (range m')
                      fun _ _ ↦ sq_nonneg _) (by norm_num))
        _ = 2 * (∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
              (∑' k : ℕ, (shigaElemStep Φ m' r ω k - Φ r ω k) ^ 2) ∂nnvolume) ∂P) +
            2 * (∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
              (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume) ∂P) := by
            rw [integral_add ((hdom_int m').const_mul 2) ((hdom_int m).const_mul 2),
              integral_const_mul, integral_const_mul]
    have hm_sm : ∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∑' k : ℕ, (shigaElemStep Φ m r ω k - Φ r ω k) ^ 2) ∂nnvolume) ∂P < ε ^ 2 / 4 := by
      have h := hM m hMm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)] at h
      exact h
    have hm'_sm : ∫ ω, (∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∑' k : ℕ, (shigaElemStep Φ m' r ω k - Φ r ω k) ^ 2) ∂nnvolume) ∂P < ε ^ 2 / 4 := by
      have h := hM m' (hMm.trans hmm')
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)] at h
      exact h
    have hlt_sq : dist ((hmem m' t).toLp (shigaElemInt W Φ_ad m' t))
        ((hmem m t).toLp (shigaElemInt W Φ_ad m t)) ^ 2 < ε ^ 2 := by
      linarith [hdist_sq, hsq_eq, htri]
    nlinarith [dist_nonneg (x := (hmem m' t).toLp (shigaElemInt W Φ_ad m' t))
      (y := (hmem m t).toLp (shigaElemInt W Φ_ad m t))]
  refine ⟨M, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · rw [dist_comm]; exact hsq_bound m n hmn hm
  · exact hsq_bound n m hnm hn

end DyadicApprox

end ProbabilityTheory.Shiga
