module

public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.FourierKernel
public import Mathlib.Topology.Order.Cadlag

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Deterministic Pathwise Duhamel Formula on `ℤ`

Formalizes the deterministic and pathwise Duhamel variation-of-constants formula on $\mathbb{Z}$
for càdlàg lattice evolutions driven by the nearest-neighbor discrete Laplacian, integrable drift,
and càdlàg martingale or noise increments under sub-Poisson summability and exponential spatial
growth.

For any pathwise family $z, d, m : \mathbb{R} \to \mathbb{Z} \to \mathbb{R}$ on $[a, b]$ with
càdlàg $z(\cdot, y)$ and $m(\cdot, y)$ satisfying
$$z(\tau, y) - z(a, y) = \int_a^\tau \Bigl(\frac{\alpha}{2}\Delta_{\mathrm{disc}} z(u)(y) +
  d(u, y)\Bigr)\,\mathrm{d}u + \bigl(m(\tau, y) - m(a, y)\bigr),$$
Fubini integration by parts in $u$ against the backward lattice heat kernel
$u \mapsto \mathrm{discreteHeatKernel}\,\alpha\,(\tau - u)\,(x - y)$ requires no continuity of $z$,
$d$, or $m$, and discrete summation by parts (`tsum_mul_discreteLaplacian_eq`) cancels the spatial
Laplacian remainder identically across $\mathbb{Z}$, yielding:
$$z(\tau, x) = \sum_{y \in \mathbb{Z}} p_{\tau - a}(x - y)\,z(a, y)
  + \int_a^\tau \Bigl(\sum_{y \in \mathbb{Z}} p_{\tau - u}(x - y)\,d(u, y)\Bigr)\,\mathrm{d}u
  + \sum_{y \in \mathbb{Z}} \Bigl(p_0(x - y)\,\bigl(m(\tau, y) - m(a, y)\bigr)
    + \int_a^\tau \frac{\alpha}{2}(\Delta_{\mathrm{disc}} p_{\tau - u})(x - y)\,
      \bigl(m(u, y) - m(a, y)\bigr)\,\mathrm{d}u\Bigr).$$

## Main declarations

* Càdlàg regularity and Fubini integration by parts: `exists_abs_le_of_isCadlag`,
  `intervalIntegrable_of_isCadlag`, `mul_intervalIntegral_eq_add_integral_deriv_mul`,
  `site_discreteHeat_variation_of_constants`.
* Sub-Poisson and exponential-growth Duhamel formulas: `tsum_discreteHeatKernel_zero_mul`,
  `discreteHeat_duhamel_of_summable`, `discreteHeat_duhamel`, `discreteHeat_duhamel_fubini`,
  `discreteHeat_duhamel_noise_tsum_eq_integral`.
* Noiseless Duhamel, homogeneous uniqueness, and càdlàg jump witnesses:
  `discreteHeat_duhamel_of_zero_martingale`, `eq_tsum_discreteHeatKernel_of_heatEq`,
  `discreteHeat_duhamel_const_one_witness`, `discreteHeat_duhamel_jump_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory.DiscreteHeat

/-! ### 1. Regularity and Interval Integrability of Càdlàg Paths on Compact Intervals -/

section CadlagRegularity

private lemma measurable_clampIcc_ext {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) :
    Measurable (fun x : ℝ ↦ f (min b (max a x))) := by
  let g : ℝ → ℝ := fun x ↦ f (min b (max a x))
  have hg_rc : IsRightContinuous g := fun x ↦ by
    let clampSub : ℝ → Icc a b := fun y ↦
      ⟨min b (max a y), le_min hab (le_max_left a y), min_le_left b _⟩
    have hcont : Continuous clampSub :=
      (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
    have hrc : ContinuousWithinAt (fun t : Icc a b ↦ f t.1) (Ici (clampSub x)) (clampSub x) :=
      continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous (clampSub x))
    exact hrc.comp hcont.continuousWithinAt fun y (hy : y ∈ Ioi x) ↦
      min_le_min_left b (max_le_max_left a hy.out.le)
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (x : ℝ) ↦ g ((⌈x * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1)))
    (fun n ↦ (measurable_of_countable (fun k : ℤ ↦ g ((k : ℝ) / ((n : ℝ) + 1)))).comp
      (measurable_id.mul_const _).ceil)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hupper : Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := x)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hstep : Tendsto (fun n : ℕ ↦ (⌈x * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝[≥] x) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (Int.le_ceil _))
      (fun n ↦ by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), add_mul,
          one_div_mul_cancel (by positivity : ((n : ℝ) + 1) ≠ 0)]
        exact (Int.ceil_lt_add_one _).le),
      Eventually.of_forall fun n ↦
        (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (Int.le_ceil _)⟩
  exact (continuousWithinAt_Ioi_iff_Ici.mp (hg_rc x)).tendsto.comp hstep

/-- A real path whose restriction to $[a, b]$ is càdlàg is uniformly bounded on $[a, b]$. -/
theorem exists_abs_le_of_isCadlag {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc a b, |f u| ≤ M := by
  obtain ⟨C, hC⟩ :=
    (isBounded_image_of_isCadlag_of_isCompact hf isCompact_univ).subset_closedBall 0
  refine ⟨max C 0, le_max_right C 0, fun u hu ↦ ?_⟩
  have hmem : f u ∈ Metric.closedBall (0 : ℝ) C := hC ⟨⟨u, hu⟩, mem_univ _, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  exact hmem.trans (le_max_left C 0)

/-- Every real path whose restriction to $[a, b]$ is càdlàg is interval integrable on `s..τ` for
all `s, τ ∈ [a, b]`. -/
theorem intervalIntegrable_of_isCadlag {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) {s τ : ℝ} (hs : s ∈ Icc a b)
    (hτ : τ ∈ Icc a b) :
    IntervalIntegrable f volume s τ := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_isCadlag hf
  have hsub : uIoc s τ ⊆ Icc a b :=
    uIoc_subset_uIcc.trans (Icc_subset_Icc (le_min hs.1 hτ.1) (max_le hs.2 hτ.2))
  have hasm : AEStronglyMeasurable f (volume.restrict (uIoc s τ)) :=
    ((measurable_clampIcc_ext (hs.1.trans hs.2) hf).aestronglyMeasurable
      (μ := volume.restrict (uIoc s τ))).congr (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        rw [max_eq_right (hsub hu).1, min_eq_right (hsub hu).2])
  refine intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
    (intervalIntegrable_const (μ := volume) (a := s) (b := τ) (c := M))).mono' hasm ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [Real.norm_eq_abs]; exact hM u (hsub hu)

private lemma intervalIntegrable_continuousOn_mul_isCadlag {a b : ℝ} (k f : ℝ → ℝ)
    (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) {s τ : ℝ} (hs : s ∈ Icc a b)
    (hτ : τ ∈ Icc a b) (hk : ContinuousOn k (uIcc s τ)) :
    IntervalIntegrable (fun u ↦ k u * f u) volume s τ :=
  (intervalIntegrable_of_isCadlag (f := f) hf hs hτ).continuousOn_mul hk

private lemma isCadlag_discreteLaplacian {a b : ℝ} {z : ℝ → ℤ → ℝ}
    (hz : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ z t.1 y)) (y : ℤ) :
    IsCadlag (fun t : Icc a b ↦ discreteLaplacian (z t.1) y) := by
  have hcongr : (fun t : Icc a b ↦ discreteLaplacian (z t.1) y) =
      ((fun t : Icc a b ↦ z t.1 (y + 1)) + fun t : Icc a b ↦ z t.1 (y - 1)) -
        (2 : ℝ) • fun t : Icc a b ↦ z t.1 y := by ext t; simp [discreteLaplacian_def]
  rw [hcongr]
  exact ((hz (y + 1)).add (hz (y - 1))).sub ((hz y).const_smul (2 : ℝ))

end CadlagRegularity

/-! ### 2. Fubini Integration by Parts and Pointwise Site-by-Site Variation of Constants -/

section PointwiseSiteIdentity

private lemma intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc {a b s τ : ℝ} (hsτ : s ≤ τ)
    (hsub : Icc s τ ⊆ Icc a b) {k k' : ℝ → ℝ}
    (hk_deriv : ∀ u ∈ Icc a b, HasDerivWithinAt k (k' u) (Icc a b) u)
    (hk'_cont : ContinuousOn k' (Icc a b)) :
    (∫ u in s..τ, k' u) = k τ - k s := by
  have hk_cont : ContinuousOn k (Icc a b) := fun u hu ↦ (hk_deriv u hu).continuousWithinAt
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hsτ (hk_cont.mono hsub)
    (fun u hu ↦ ?_) ((hk'_cont.mono hsub).intervalIntegrable_of_Icc hsτ)
  have hu_mem : u ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (hsub ⟨le_rfl, hsτ⟩).1 hu.1, lt_of_lt_of_le hu.2 (hsub ⟨hsτ, le_rfl⟩).2⟩
  exact ((hk_deriv u ⟨hu_mem.1.le, hu_mem.2.le⟩).hasDerivAt
    (Icc_mem_nhds hu_mem.1 hu_mem.2)).hasDerivWithinAt

/-- Fubini integration-by-parts identity against an indefinite Bochner integral on $[a, \tau]$: if
$k$ has continuous one-sided derivative $k'$ on $[a, \tau]$ and $g$ is interval integrable on
$a..\tau$, then
$k(\tau) \int_a^\tau g(s)\,\mathrm{d}s = \int_a^\tau k(s)\,g(s)\,\mathrm{d}s +
\int_a^\tau k'(u) \bigl(\int_a^u g(s)\,\mathrm{d}s\bigr)\,\mathrm{d}u$ without requiring
differentiability or continuity of $g$. -/
theorem mul_intervalIntegral_eq_add_integral_deriv_mul {a τ : ℝ} (haτ : a ≤ τ) {k k' g : ℝ → ℝ}
    (hk_deriv : ∀ u ∈ Icc a τ, HasDerivWithinAt k (k' u) (Icc a τ) u)
    (hk'_cont : ContinuousOn k' (Icc a τ)) (hg : IntervalIntegrable g volume a τ) :
    k τ * (∫ s in a..τ, g s) =
      (∫ s in a..τ, k s * g s) + ∫ u in a..τ, k' u * (∫ s in a..u, g s) := by
  have hk_cont : ContinuousOn k (Icc a τ) := fun u hu ↦ (hk_deriv u hu).continuousWithinAt
  let μ : Measure ℝ := volume.restrict (Ioc a τ)
  have _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hg_μ : Integrable g μ := hg.1
  have hk'_μ : Integrable k' μ := (hk'_cont.intervalIntegrable_of_Icc haτ).1
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then k' p.2 * g p.1 else 0
  have hK_int : Integrable K (μ.prod μ) := by
    have hK_asm : AEStronglyMeasurable K (μ.prod μ) :=
      ((hk'_μ.aestronglyMeasurable.comp_snd.mul hg_μ.aestronglyMeasurable.comp_fst).indicator
        (measurableSet_lt measurable_fst measurable_snd)).congr
        (Eventually.of_forall fun p ↦ by by_cases h : p.1 < p.2 <;> simp [K, Set.indicator, h])
    refine (hg_μ.norm.mul_prod hk'_μ.norm).mono' hK_asm (Eventually.of_forall fun p ↦ ?_)
    dsimp only [K]; split_ifs with h
    · rw [norm_mul, mul_comm]
    · simp only [norm_zero]; positivity
  have hswap := MeasureTheory.integral_integral_swap (f := fun s u ↦ K (s, u)) hK_int
  have hLHS : (∫ s, (∫ u, K (s, u) ∂μ) ∂μ) = ∫ s in a..τ, (k τ - k s) * g s := by
    rw [intervalIntegral.integral_of_le haτ]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hcongr : ∀ u ∈ Ioc a τ, K (s, u) = (Ioc s τ).indicator (fun u ↦ k' u * g s) u := by
      intro u hu; by_cases hlt : s < u
      · simp [K, hlt, Set.indicator_of_mem (show u ∈ Ioc s τ from ⟨hlt, hu.2⟩)]
      · simp [K, hlt]
    dsimp only [μ]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_left hs.1.le),
      ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const,
      intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hs.2 (Icc_subset_Icc_left hs.1.le)
        hk_deriv hk'_cont]
  have hRHS : (∫ u, (∫ s, K (s, u) ∂μ) ∂μ) = ∫ u in a..τ, k' u * (∫ s in a..u, g s) := by
    rw [intervalIntegral.integral_of_le haτ]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hcongr : ∀ s ∈ Ioc a τ, K (s, u) = (Ioo a u).indicator (fun s ↦ k' u * g s) s := by
      intro s hs; by_cases hlt : s < u
      · simp [K, hlt, Set.indicator_of_mem (show s ∈ Ioo a u from ⟨hs.1, hlt⟩)]
      · simp [K, hlt]
    dsimp only [μ]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hu.2)),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.1.le,
      intervalIntegral.integral_const_mul]
  have hexpand : (∫ s in a..τ, (k τ - k s) * g s) =
      k τ * (∫ s in a..τ, g s) - ∫ s in a..τ, k s * g s := by
    rw [show (fun s ↦ (k τ - k s) * g s) = fun s ↦ k τ * g s - k s * g s by ext s; ring,
      intervalIntegral.integral_sub (hg.const_mul (k τ))
        (hg.continuousOn_mul (by rwa [uIcc_of_le haτ])),
      intervalIntegral.integral_const_mul]
  linarith [hLHS.symm.trans (hswap.trans hRHS)]

private lemma continuousOn_discreteHeatKernel_sub (α a τ : ℝ) (x : ℤ) :
    ContinuousOn (fun u ↦ discreteHeatKernel α (τ - u) x) (Icc a τ) :=
  (continuousOn_discreteHeatKernel_Ici α x).comp
    ((continuous_const (y := τ)).sub continuous_id).continuousOn fun _ hu ↦ sub_nonneg.mpr hu.2

private lemma continuousOn_discreteLaplacian_discreteHeatKernel_sub (α a τ : ℝ) (x : ℤ) :
    ContinuousOn (fun u ↦ discreteLaplacian (discreteHeatKernel α (τ - u)) x) (Icc a τ) := by
  by_cases hα : 0 < α
  · refine (((continuous_discreteLaplacian_discreteHeatFourier α x).comp
      ((continuous_const (y := τ)).sub continuous_id)).continuousOn).congr fun u hu ↦ ?_
    change discreteLaplacian (discreteHeatKernel α (τ - u)) x =
      discreteLaplacian (discreteHeatFourier α (τ - u)) x
    rw [show discreteHeatKernel α (τ - u) = discreteHeatFourier α (τ - u) from
      funext (discreteHeatKernel_eq_discreteHeatFourier hα (sub_nonneg.mpr hu.2))]
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun u _ ↦ ?_
    rw [show discreteHeatKernel α (τ - u) = 0 from
      funext (discreteHeatKernel_of_nonpos_left (not_lt.mp hα) (τ - u)), discreteLaplacian_zero]

/-- **Site-by-site lattice variation-of-constants identity**: for a single site $y \in \mathbb{Z}$,
if $z(\cdot, y)$ and $m(\cdot, y)$ are càdlàg on $[a, b]$ and
$z(u, y) - z(a, y) = \int_a^u ((\alpha / 2)\Delta_{\mathrm{disc}} z(s)(y) + d(s, y))\,\mathrm{d}s +
(m(u, y) - m(a, y))$ for all $u \in [a, \tau]$ ($\tau \in [a, b], \alpha > 0$), then testing against
the backward heat kernel $u \mapsto p_{\tau - u}(x - y)$ yields the exact sitewise Duhamel balance
without continuity assumptions on $z, d, m$. -/
theorem site_discreteHeat_variation_of_constants {α a b τ : ℝ} (hα : 0 < α)
    (hτ : τ ∈ Icc a b) (x y : ℤ) {z d m : ℝ → ℤ → ℝ}
    (hz_cad : IsCadlag (fun t : Icc a b ↦ z t.1 y))
    (hm_cad : IsCadlag (fun t : Icc a b ↦ m t.1 y))
    (hg_int : IntervalIntegrable (fun u ↦ (α / 2) * discreteLaplacian (z u) y + d u y) volume a τ)
    (hevol : ∀ u ∈ Icc a τ, z u y - z a y =
      (∫ s in a..u, ((α / 2) * discreteLaplacian (z s) y + d s y)) + (m u y - m a y)) :
    discreteHeatKernel α 0 (x - y) * z τ y - discreteHeatKernel α (τ - a) (x - y) * z a y =
      (∫ u in a..τ, (discreteHeatKernel α (τ - u) (x - y) *
          ((α / 2) * discreteLaplacian (z u) y + d u y) -
        (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * z u y)) +
      discreteHeatKernel α 0 (x - y) * (m τ y - m a y) +
      ∫ u in a..τ, (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) *
        (m u y - m a y) := by
  have haτ : a ≤ τ := hτ.1
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hτ.1.trans hτ.2⟩
  let k : ℝ → ℝ := fun u ↦ discreteHeatKernel α (τ - u) (x - y)
  let k' : ℝ → ℝ := fun u ↦ -((α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y))
  let g : ℝ → ℝ := fun u ↦ (α / 2) * discreteLaplacian (z u) y + d u y
  have hk_deriv : ∀ u ∈ Icc a τ, HasDerivWithinAt k (k' u) (Icc a τ) u :=
    fun u hu ↦ hasDerivWithinAt_discreteHeatKernel_sub hα hu (x - y)
  have hk'_cont : ContinuousOn k' (Icc a τ) :=
    (continuousOn_const.mul
      (continuousOn_discreteLaplacian_discreteHeatKernel_sub α a τ (x - y))).neg
  have hibp := mul_intervalIntegral_eq_add_integral_deriv_mul haτ hk_deriv hk'_cont hg_int
  have hw_eq : ∀ u ∈ Icc a τ, (∫ s in a..u, g s) = (z u y - z a y) - (m u y - m a y) :=
    fun u hu ↦ by linarith [hevol u hu]
  have hk'_uIcc : ContinuousOn k' (uIcc a τ) := by rwa [uIcc_of_le haτ]
  have hint_kz :=
    intervalIntegrable_continuousOn_mul_isCadlag k' (fun u ↦ z u y) hz_cad ha_mem hτ hk'_uIcc
  have hint_kza := (hk'_cont.intervalIntegrable_of_Icc (μ := volume) haτ).mul_const (z a y)
  have hint_km := intervalIntegrable_continuousOn_mul_isCadlag k' (fun u ↦ m u y - m a y)
    (hm_cad.sub IsCadlag.const) ha_mem hτ hk'_uIcc
  have hk_uIcc : ContinuousOn k (uIcc a τ) := by
    rw [uIcc_of_le haτ]; exact continuousOn_discreteHeatKernel_sub α a τ (x - y)
  have hint_kg := hg_int.continuousOn_mul hk_uIcc
  have hftc_za : (∫ u in a..τ, k' u * z a y) = k τ * z a y - k a * z a y := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc haτ Subset.rfl hk_deriv hk'_cont, sub_mul]
  have hint_w_congr : (∫ u in a..τ, k' u * (∫ s in a..u, g s)) =
      ((∫ u in a..τ, k' u * z u y) - (∫ u in a..τ, k' u * z a y)) -
        ∫ u in a..τ, k' u * (m u y - m a y) := by
    have hcongr : (∫ u in a..τ, k' u * (∫ s in a..u, g s)) =
        ∫ u in a..τ, ((k' u * z u y - k' u * z a y) - k' u * (m u y - m a y)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le haτ] at hu; rw [hw_eq u hu]; ring
    rw [hcongr, intervalIntegral.integral_sub (hint_kz.sub hint_kza) hint_km,
      intervalIntegral.integral_sub hint_kz hint_kza]
  have hkm_neg : -(∫ u in a..τ, k' u * (m u y - m a y)) =
      ∫ u in a..τ, (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) *
        (m u y - m a y) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [k']; ring
  have hk_add_eq : (∫ u in a..τ, k u * g u) + (∫ u in a..τ, k' u * z u y) =
      ∫ u in a..τ, (discreteHeatKernel α (τ - u) (x - y) *
          ((α / 2) * discreteLaplacian (z u) y + d u y) -
        (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * z u y) := by
    rw [← intervalIntegral.integral_add hint_kg hint_kz]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [k, k', g]; ring
  have hwτ : k τ * (∫ s in a..τ, g s) = k τ * z τ y - k τ * z a y - k τ * (m τ y - m a y) := by
    rw [hw_eq τ ⟨haτ, le_rfl⟩]; ring
  have hkτ : k τ = discreteHeatKernel α 0 (x - y) := by simp [k]
  rw [← hkτ, show discreteHeatKernel α (τ - a) (x - y) = k a from rfl]
  linarith [hibp, hwτ, hint_w_congr, hftc_za, hkm_neg, hk_add_eq]

end PointwiseSiteIdentity

/-! ### 3. General Sub-Poisson / Summability-Controlled Lattice Duhamel Formula on `ℤ` -/

section SummabilityControlledDuhamel

private lemma summable_discreteHeatKernel_zero_mul (α : ℝ) (x : ℤ) (f : ℤ → ℝ) :
    Summable fun y : ℤ ↦ discreteHeatKernel α 0 (x - y) * f y := by
  refine summable_of_ne_finset_zero (s := {x}) fun y hy ↦ ?_
  rw [Finset.mem_singleton] at hy
  by_cases hα : 0 < α
  · rw [discreteHeatKernel_zero_time hα, ite_eq_right (sub_ne_zero.mpr (Ne.symm hy)), zero_mul]
  · rw [discreteHeatKernel_of_nonpos_left (not_lt.mp hα), zero_mul]

/-- Spatial convolution against `discreteHeatKernel α 0` at initial lag $0$ evaluates at $x$ for
every $\alpha > 0$ without growth assumptions on $f$. -/
theorem tsum_discreteHeatKernel_zero_mul {α : ℝ} (hα : 0 < α) (x : ℤ) (f : ℤ → ℝ) :
    (∑' y : ℤ, discreteHeatKernel α 0 (x - y) * f y) = f x := by
  have hcongr : (fun y : ℤ ↦ discreteHeatKernel α 0 (x - y) * f y) =
      fun y : ℤ ↦ if y = x then f y else 0 := by
    ext y; rw [discreteHeatKernel_zero_time hα]
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, sub_ne_zero.mpr (Ne.symm hy)]
  rw [hcongr, tsum_ite_eq]

private lemma intervalIntegral_tsum_of_summable_integral_abs {a τ : ℝ} (haτ : a ≤ τ)
    {F : ℤ → ℝ → ℝ} (hF_int : ∀ y : ℤ, IntervalIntegrable (F y) volume a τ)
    (hF_sum : Summable fun y : ℤ ↦ ∫ u in a..τ, |F y u|) :
    (Summable fun y : ℤ ↦ ∫ u in a..τ, F y u) ∧
      IntervalIntegrable (fun u ↦ ∑' y : ℤ, F y u) volume a τ ∧
      (∑' y : ℤ, ∫ u in a..τ, F y u) = ∫ u in a..τ, ∑' y : ℤ, F y u := by
  let μ : Measure ℝ := volume.restrict (Ioc a τ)
  have hμ_int : ∀ y : ℤ, Integrable (F y) μ := fun y ↦ (hF_int y).1
  have hμ_norm_eq : (fun y : ℤ ↦ ∫ u, ‖F y u‖ ∂μ) = fun y : ℤ ↦ ∫ u in a..τ, |F y u| := by
    ext y; rw [intervalIntegral.integral_of_le haτ]
    exact integral_congr_ae (.of_forall fun _ ↦ Real.norm_eq_abs _)
  have hμ_sum : Summable fun y : ℤ ↦ ∫ u, ‖F y u‖ ∂μ := hμ_norm_eq.symm ▸ hF_sum
  have hhasSum := MeasureTheory.hasSum_integral_of_summable_integral_norm hμ_int hμ_sum
  have hlin : (∑' y : ℤ, ∫⁻ u, ‖F y u‖ₑ ∂μ) ≠ ⊤ := by
    have heq (y : ℤ) : ∫⁻ u, ‖F y u‖ₑ ∂μ = ENNReal.ofReal (∫ u, ‖F y u‖ ∂μ) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hμ_int y)).symm
    simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun y ↦ integral_nonneg fun _ ↦ norm_nonneg _) hμ_sum]
    exact ENNReal.ofReal_ne_top
  have hlint : ∫⁻ u, (∑' y : ℤ, ‖F y u‖ₑ) ∂μ < ⊤ := by
    rw [lintegral_tsum fun y ↦ (hμ_int y).1.eNorm]; exact hlin.lt_top
  have hint_tsum : Integrable (fun u ↦ ∑' y : ℤ, F y u) μ :=
    ⟨AEStronglyMeasurable.tsum fun y ↦ (hμ_int y).1,
      lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm) hlint⟩
  exact ⟨by simpa [intervalIntegral.integral_of_le haτ, μ] using hhasSum.summable,
    intervalIntegrable_iff_integrableOn_Ioc_of_le haτ |>.mpr hint_tsum,
    by simpa [intervalIntegral.integral_of_le haτ, μ] using hhasSum.tsum_eq⟩

private lemma intervalIntegrable_laplacian_discreteHeatKernel_mul_isCadlag (α : ℝ) {a b τ : ℝ}
    (hτ : τ ∈ Icc a b) (x y : ℤ) (f : ℝ → ℝ) (hf : IsCadlag (fun t : Icc a b ↦ f t.1)) :
    IntervalIntegrable
      (fun u ↦ (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * f u)
      volume a τ :=
  intervalIntegrable_continuousOn_mul_isCadlag _ f hf ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ (by
    rw [uIcc_of_le hτ.1]
    exact continuousOn_const.mul (continuousOn_discreteLaplacian_discreteHeatKernel_sub α a τ _))

/-- **Sub-Poisson / Summability-Controlled Pathwise Duhamel Formula on `ℤ`**:
let $z, d, m : \mathbb{R} \to \mathbb{Z} \to \mathbb{R}$ on $[a, b]$ satisfy, for every
$y \in \mathbb{Z}$, that $z(\cdot, y)$ and $m(\cdot, y)$ are càdlàg on $[a, b]$ and
$z(u, y) - z(a, y) = \int_a^u ((\alpha / 2)\Delta_{\mathrm{disc}} z(s)(y) + d(s, y))\,\mathrm{d}s +
(m(u, y) - m(a, y))$ on $[a, \tau]$ ($\tau \in [a, b], \alpha > 0$). Under spatial cross-summability
against `discreteHeatKernel` and its discrete Laplacian, discrete summation by parts cancels the
spatial Laplacian terms identically and yields the pathwise Duhamel formula on $\mathbb{Z}$. -/
theorem discreteHeat_duhamel_of_summable {α a b τ : ℝ} (hα : 0 < α) (hτ : τ ∈ Icc a b) (x : ℤ)
    {z d m : ℝ → ℤ → ℝ}
    (hz_cad : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ z t.1 y))
    (hm_cad : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ m t.1 y))
    (hg_int : ∀ y : ℤ,
      IntervalIntegrable (fun u ↦ (α / 2) * discreteLaplacian (z u) y + d u y) volume a τ)
    (hevol : ∀ u ∈ Icc a τ, ∀ y : ℤ, z u y - z a y =
      (∫ s in a..u, ((α / 2) * discreteLaplacian (z s) y + d s y)) + (m u y - m a y))
    (hinit_sum : Summable fun y : ℤ ↦ discreteHeatKernel α (τ - a) (x - y) * z a y)
    (hspatial_sum : ∀ u ∈ Icc a τ,
      Summable (fun y : ℤ ↦ discreteHeatKernel α (τ - u) (x - y) * |z u y|) ∧
      Summable (fun y : ℤ ↦ discreteHeatKernel α (τ - u) (x - (y + 1)) * |z u y|) ∧
      Summable (fun y : ℤ ↦ discreteHeatKernel α (τ - u) (x - (y - 1)) * |z u y|))
    (hrem_sum : Summable fun y : ℤ ↦ ∫ u in a..τ,
      |discreteHeatKernel α (τ - u) (x - y) * ((α / 2) * discreteLaplacian (z u) y) -
        (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * z u y|)
    (hdrift_sum : Summable fun y : ℤ ↦ ∫ u in a..τ,
      |discreteHeatKernel α (τ - u) (x - y) * d u y|)
    (hnoise_sum : Summable fun y : ℤ ↦ ∫ u in a..τ,
      |(α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * (m u y - m a y)|) :
    z τ x = (∑' y : ℤ, discreteHeatKernel α (τ - a) (x - y) * z a y) +
      (∫ u in a..τ, ∑' y : ℤ, discreteHeatKernel α (τ - u) (x - y) * d u y) +
      ∑' y : ℤ, (discreteHeatKernel α 0 (x - y) * (m τ y - m a y) +
        ∫ u in a..τ, (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) *
          (m u y - m a y)) := by
  have haτ : a ≤ τ := hτ.1
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hτ.1.trans hτ.2⟩
  have hlapz_int (y : ℤ) :=
    (intervalIntegrable_of_isCadlag (f := fun u ↦ discreteLaplacian (z u) y)
      (isCadlag_discreteLaplacian hz_cad y) ha_mem hτ).const_mul (α / 2)
  have hd_int (y : ℤ) : IntervalIntegrable (fun u ↦ d u y) volume a τ :=
    ((hg_int y).sub (hlapz_int y)).congr fun _ _ ↦ by simp
  let R : ℤ → ℝ → ℝ := fun y u ↦
    discreteHeatKernel α (τ - u) (x - y) * ((α / 2) * discreteLaplacian (z u) y) -
      (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * z u y
  let D_ker : ℤ → ℝ → ℝ := fun y u ↦ discreteHeatKernel α (τ - u) (x - y) * d u y
  let M_ker : ℤ → ℝ → ℝ := fun y u ↦
    (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * (m u y - m a y)
  have hR_int (y : ℤ) : IntervalIntegrable (R y) volume a τ :=
    ((hlapz_int y).continuousOn_mul
      (by rw [uIcc_of_le haτ]; exact continuousOn_discreteHeatKernel_sub α a τ (x - y))).sub
      (intervalIntegrable_laplacian_discreteHeatKernel_mul_isCadlag α hτ x y (fun u ↦ z u y)
        (hz_cad y))
  have hD_int (y : ℤ) : IntervalIntegrable (D_ker y) volume a τ :=
    (hd_int y).continuousOn_mul
      (by rw [uIcc_of_le haτ]; exact continuousOn_discreteHeatKernel_sub α a τ (x - y))
  have hM_int (y : ℤ) : IntervalIntegrable (M_ker y) volume a τ :=
    intervalIntegrable_laplacian_discreteHeatKernel_mul_isCadlag α hτ x y (fun u ↦ m u y - m a y)
      ((hm_cad y).sub IsCadlag.const)
  obtain ⟨hR_tsum_summ, _, hR_fubini⟩ :=
    intervalIntegral_tsum_of_summable_integral_abs haτ hR_int hrem_sum
  obtain ⟨hD_tsum_summ, _, hD_fubini⟩ :=
    intervalIntegral_tsum_of_summable_integral_abs haτ hD_int hdrift_sum
  obtain ⟨hM_tsum_summ, _, _⟩ :=
    intervalIntegral_tsum_of_summable_integral_abs haτ hM_int hnoise_sum
  have hR_vanish : ∀ u ∈ Icc a τ, (∑' y : ℤ, R y u) = 0 := fun u hu ↦ by
    obtain ⟨hs0, hsp, hsm⟩ := hspatial_sum u hu
    let p_u : ℤ → ℝ := fun y ↦ discreteHeatKernel α (τ - u) (x - y)
    obtain ⟨hsum1, hsum2, hsbp⟩ := tsum_mul_discreteLaplacian_eq (u := p_u) (v := z u)
      (hs0.congr fun y ↦ by dsimp only [p_u]; rw [abs_of_nonneg (discreteHeatKernel_nonneg _ _ _)])
      (hsp.congr fun y ↦ by dsimp only [p_u]; rw [abs_of_nonneg (discreteHeatKernel_nonneg _ _ _)])
      (hsm.congr fun y ↦ by dsimp only [p_u]; rw [abs_of_nonneg (discreteHeatKernel_nonneg _ _ _)])
    have hsum1' := (hsum1.mul_left (α / 2)).congr fun y ↦
      show (α / 2) * (p_u y * discreteLaplacian (z u) y) =
        discreteHeatKernel α (τ - u) (x - y) * ((α / 2) * discreteLaplacian (z u) y) by
          dsimp only [p_u]; ring
    have hsum2' := (hsum2.mul_left (α / 2)).congr fun y ↦
      show (α / 2) * (discreteLaplacian p_u y * z u y) =
        (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * z u y by
          dsimp only [p_u]; rw [discreteLaplacian_discreteHeatKernel_sub_right]; ring
    have h1 : (∑' y : ℤ,
        discreteHeatKernel α (τ - u) (x - y) * ((α / 2) * discreteLaplacian (z u) y)) =
        (α / 2) * ∑' y : ℤ, p_u y * discreteLaplacian (z u) y := by
      rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by dsimp only [p_u]; ring
    have h2 : (∑' y : ℤ,
        (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * z u y) =
        (α / 2) * ∑' y : ℤ, discreteLaplacian p_u y * z u y := by
      rw [← tsum_mul_left]
      exact tsum_congr fun _ ↦ by
        dsimp only [p_u]; rw [discreteLaplacian_discreteHeatKernel_sub_right]; ring
    dsimp only [R]; rw [hsum1'.tsum_sub hsum2', h1, h2, hsbp, sub_self]
  have hR_int_zero : (∑' y : ℤ, ∫ u in a..τ, R y u) = 0 := by
    have hcongr : (∫ u in a..τ, ∑' y : ℤ, R y u) = ∫ _ in a..τ, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le haτ] at hu; exact hR_vanish u hu
    rw [hR_fubini, hcongr, intervalIntegral.integral_zero]
  have hsite (y : ℤ) :
      discreteHeatKernel α 0 (x - y) * z τ y - discreteHeatKernel α (τ - a) (x - y) * z a y =
        (∫ u in a..τ, R y u) + (∫ u in a..τ, D_ker y u) +
          (discreteHeatKernel α 0 (x - y) * (m τ y - m a y) + ∫ u in a..τ, M_ker y u) := by
    have hs := site_discreteHeat_variation_of_constants hα hτ x y (hz_cad y) (hm_cad y) (hg_int y)
      (fun u hu ↦ hevol u hu y)
    have hsplit : (∫ u in a..τ, (discreteHeatKernel α (τ - u) (x - y) *
          ((α / 2) * discreteLaplacian (z u) y + d u y) -
        (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * z u y)) =
        (∫ u in a..τ, R y u) + ∫ u in a..τ, D_ker y u := by
      rw [← intervalIntegral.integral_add (hR_int y) (hD_int y)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [R, D_ker]; ring
    linarith [hs, hsplit]
  have hz0_sum := summable_discreteHeatKernel_zero_mul α x (z τ)
  have hm0_sum := summable_discreteHeatKernel_zero_mul α x (fun y ↦ m τ y - m a y)
  have hlhs_tsum : (∑' y : ℤ,
      (discreteHeatKernel α 0 (x - y) * z τ y - discreteHeatKernel α (τ - a) (x - y) * z a y)) =
      z τ x - ∑' y : ℤ, discreteHeatKernel α (τ - a) (x - y) * z a y := by
    rw [hz0_sum.tsum_sub hinit_sum, tsum_discreteHeatKernel_zero_mul hα]
  have hrhs_tsum : (∑' y : ℤ,
      ((∫ u in a..τ, R y u) + (∫ u in a..τ, D_ker y u) +
        (discreteHeatKernel α 0 (x - y) * (m τ y - m a y) + ∫ u in a..τ, M_ker y u))) =
      (∫ u in a..τ, ∑' y : ℤ, D_ker y u) +
        ∑' y : ℤ, (discreteHeatKernel α 0 (x - y) * (m τ y - m a y) + ∫ u in a..τ, M_ker y u) := by
    rw [(hR_tsum_summ.add hD_tsum_summ).tsum_add (hm0_sum.add hM_tsum_summ),
      hR_tsum_summ.tsum_add hD_tsum_summ, hR_int_zero, zero_add, hD_fubini]
  have htsum_eq := hlhs_tsum.symm.trans ((tsum_congr hsite).trans hrhs_tsum)
  dsimp only [D_ker, M_ker] at htsum_eq
  linarith [htsum_eq]

end SummabilityControlledDuhamel

/-! ### 4. Exponential Spatial Growth Duhamel Formula and Uniqueness Corollaries -/

section ExponentialGrowthDuhamel

private lemma exp_abs_le_mul_exp_abs_sub {β : ℝ} (hβ : 0 ≤ β) (x y : ℤ) :
    Real.exp (β * |(y : ℝ)|) ≤
      Real.exp (β * |(x : ℝ)|) * Real.exp (β * |((x - y : ℤ) : ℝ)|) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have htri : |(y : ℝ)| ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := by
    rw [show (y : ℝ) = (x : ℝ) - ((x - y : ℤ) : ℝ) by push_cast; ring]; exact abs_sub _ _
  nlinarith

private lemma summable_discreteHeatKernel_sub_mul_exp_abs (α τ : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x k : ℤ) :
    Summable fun y : ℤ ↦ discreteHeatKernel α τ (x - (y + k)) * Real.exp (β * |(y : ℝ)|) := by
  have hbase : Summable fun y : ℤ ↦
      discreteHeatKernel α τ ((x - k) - y) *
        (Real.exp (β * |((x - k : ℤ) : ℝ)|) * Real.exp (β * |(((x - k) - y : ℤ) : ℝ)|)) := by
    have h1 := (summable_discreteHeatKernel_mul_exp_abs α τ β).mul_left
      (Real.exp (β * |((x - k : ℤ) : ℝ)|))
    exact ((Equiv.subLeft (x - k)).summable_iff.mpr h1).congr fun y ↦ by
      change Real.exp (β * |((x - k : ℤ) : ℝ)|) *
          (discreteHeatKernel α τ ((x - k) - y) * Real.exp (β * |(((x - k) - y : ℤ) : ℝ)|)) = _
      ring
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
    (fun y ↦ ?_) hbase
  rw [show x - (y + k) = (x - k) - y by omega]
  exact mul_le_mul_of_nonneg_left (exp_abs_le_mul_exp_abs_sub hβ (x - k) y)
    (discreteHeatKernel_nonneg _ _ _)

private lemma summable_discreteHeatKernel_sub_mul_of_exp_le (α τ : ℝ) {C β : ℝ} (hβ : 0 ≤ β)
    (x k : ℤ) {f : ℤ → ℝ} (hf : ∀ y : ℤ, |f y| ≤ C * Real.exp (β * |(y : ℝ)|)) :
    Summable fun y : ℤ ↦ discreteHeatKernel α τ (x - (y + k)) * f y := by
  refine Summable.of_norm_bounded
    ((summable_discreteHeatKernel_sub_mul_exp_abs α τ hβ x k).mul_left C) fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discreteHeatKernel_nonneg _ _ _)]
  calc discreteHeatKernel α τ (x - (y + k)) * |f y|
    _ ≤ discreteHeatKernel α τ (x - (y + k)) * (C * Real.exp (β * |(y : ℝ)|)) :=
      mul_le_mul_of_nonneg_left (hf y) (discreteHeatKernel_nonneg _ _ _)
    _ = C * (discreteHeatKernel α τ (x - (y + k)) * Real.exp (β * |(y : ℝ)|)) := by ring

private lemma summable_integral_nonneg_kernel_exp_abs {a τ C β K_max : ℝ} (haτ : a ≤ τ)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (x : ℤ) {K : ℝ → ℤ → ℝ} {f : ℝ → ℤ → ℝ}
    (hK_nn : ∀ u ∈ Icc a τ, ∀ z : ℤ, 0 ≤ K u z)
    (hK_cont : ∀ z : ℤ, ContinuousOn (fun u ↦ K u z) (Icc a τ))
    (hK_sum : ∀ u ∈ Icc a τ, Summable fun z : ℤ ↦ K u z * Real.exp (β * |(z : ℝ)|))
    (hK_tsum_le : ∀ u ∈ Icc a τ, (∑' z : ℤ, K u z * Real.exp (β * |(z : ℝ)|)) ≤ K_max)
    (hf_int : ∀ y : ℤ, IntervalIntegrable (fun u ↦ K u (x - y) * |f u y|) volume a τ)
    (hf_bd : ∀ u ∈ Icc a τ, ∀ y : ℤ, |f u y| ≤ C * Real.exp (β * |(y : ℝ)|)) :
    Summable fun y : ℤ ↦ ∫ u in a..τ, K u (x - y) * |f u y| := by
  let B : ℤ → ℝ := fun z ↦
    C * Real.exp (β * |(x : ℝ)|) * ∫ u in a..τ, K u z * Real.exp (β * |(z : ℝ)|)
  have hB_cont (z : ℤ) : ContinuousOn (fun u ↦ K u z * Real.exp (β * |(z : ℝ)|)) (Icc a τ) :=
    (hK_cont z).mul continuousOn_const
  have hB_nn (z : ℤ) : 0 ≤ B z :=
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg haτ fun u hu ↦
        mul_nonneg (hK_nn u hu z) (Real.exp_pos _).le)
  have hB_sum : Summable B := by
    refine summable_of_sum_le hB_nn
      (c := C * Real.exp (β * |(x : ℝ)|) * ((τ - a) * K_max)) fun s ↦ ?_
    have hpt : ∀ u ∈ Icc a τ, (∑ z ∈ s, K u z * Real.exp (β * |(z : ℝ)|)) ≤ K_max :=
      fun u hu ↦ ((hK_sum u hu).sum_le_tsum s fun z _ ↦
        mul_nonneg (hK_nn u hu z) (Real.exp_pos _).le).trans (hK_tsum_le u hu)
    have hint_le :
        (∫ u in a..τ, ∑ z ∈ s, K u z * Real.exp (β * |(z : ℝ)|)) ≤ (τ - a) * K_max := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on haτ
          ((IntervalIntegrable.sum s fun z _ ↦
            (hB_cont z).intervalIntegrable_of_Icc (μ := volume) haτ).congr fun u _ ↦
              Finset.sum_apply u s _)
          intervalIntegrable_const hpt
    dsimp only [B]
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun z _ ↦
      (hB_cont z).intervalIntegrable_of_Icc haτ]
    exact mul_le_mul_of_nonneg_left hint_le (mul_nonneg hC (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le
    (fun y ↦ intervalIntegral.integral_nonneg haτ fun u hu ↦
      mul_nonneg (hK_nn u hu (x - y)) (abs_nonneg _))
    (fun y ↦ ?_) ((Equiv.subLeft x).summable_iff.mpr hB_sum)
  dsimp only [Function.comp_apply, Equiv.subLeft_apply, B]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on haτ (hf_int y)
    (((hB_cont (x - y)).intervalIntegrable_of_Icc haτ).const_mul _) fun u hu ↦ ?_
  calc K u (x - y) * |f u y|
    _ ≤ K u (x - y) * (C * (Real.exp (β * |(x : ℝ)|) * Real.exp (β * |((x - y : ℤ) : ℝ)|))) :=
      mul_le_mul_of_nonneg_left ((hf_bd u hu y).trans
        (mul_le_mul_of_nonneg_left (exp_abs_le_mul_exp_abs_sub hβ x y) hC)) (hK_nn u hu (x - y))
    _ = C * Real.exp (β * |(x : ℝ)|) * (K u (x - y) * Real.exp (β * |((x - y : ℤ) : ℝ)|)) := by
      ring

private lemma summable_integral_discreteHeatKernel_exp_abs {α a τ C β : ℝ} (hα : 0 < α)
    (haτ : a ≤ τ) (hC : 0 ≤ C) (hβ : 0 ≤ β) (x : ℤ) {f : ℝ → ℤ → ℝ}
    (hf_int : ∀ y : ℤ,
      IntervalIntegrable (fun u ↦ discreteHeatKernel α (τ - u) (x - y) * f u y) volume a τ)
    (hf_bd : ∀ u ∈ Icc a τ, ∀ y : ℤ, |f u y| ≤ C * Real.exp (β * |(y : ℝ)|)) :
    Summable fun y : ℤ ↦ ∫ u in a..τ, |discreteHeatKernel α (τ - u) (x - y) * f u y| := by
  have hcosh : 0 ≤ Real.cosh β - 1 := sub_nonneg.mpr (Real.one_le_cosh β)
  have h := summable_integral_nonneg_kernel_exp_abs haτ hC hβ
    (K_max := 2 * Real.exp (α * (Real.cosh β - 1) * (τ - a))) x
    (K := fun u z ↦ discreteHeatKernel α (τ - u) z) (f := f)
    (fun _ _ _ ↦ discreteHeatKernel_nonneg _ _ _)
    (continuousOn_discreteHeatKernel_sub α a τ)
    (fun u _ ↦ summable_discreteHeatKernel_mul_exp_abs α (τ - u) β)
    (fun u hu ↦ (tsum_discreteHeatKernel_mul_exp_abs_le hα (sub_nonneg.mpr hu.2) β).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [hu.1]) (mul_nonneg hα.le hcosh))) zero_le_two))
    (fun y ↦ (hf_int y).abs.congr fun u _ ↦ by
      rw [abs_mul, abs_of_nonneg (discreteHeatKernel_nonneg _ _ _)])
    hf_bd
  exact h.congr fun y ↦ intervalIntegral.integral_congr fun u _ ↦ by
    rw [abs_mul, abs_of_nonneg (discreteHeatKernel_nonneg _ _ _)]

private lemma summable_integral_abs_laplacian_discreteHeatKernel_exp_abs {α a τ C β : ℝ}
    (hα : 0 < α) (haτ : a ≤ τ) (hC : 0 ≤ C) (hβ : 0 ≤ β) (x : ℤ) {f : ℝ → ℤ → ℝ}
    (hf_int : ∀ y : ℤ, IntervalIntegrable
      (fun u ↦ (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * f u y)
      volume a τ)
    (hf_bd : ∀ u ∈ Icc a τ, ∀ y : ℤ, |f u y| ≤ C * Real.exp (β * |(y : ℝ)|)) :
    Summable fun y : ℤ ↦ ∫ u in a..τ,
      |(α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * f u y| := by
  have hcosh : 0 ≤ Real.cosh β - 1 := sub_nonneg.mpr (Real.one_le_cosh β)
  have h := summable_integral_nonneg_kernel_exp_abs haτ hC hβ
    (K_max := (α / 2) * (4 * (Real.exp β + 1) * Real.exp (α * (Real.cosh β - 1) * (τ - a)))) x
    (K := fun u z ↦ (α / 2) * |discreteLaplacian (discreteHeatKernel α (τ - u)) z|) (f := f)
    (fun _ _ _ ↦ mul_nonneg (half_pos hα).le (abs_nonneg _))
    (fun z ↦ continuousOn_const.mul
      (continuousOn_discreteLaplacian_discreteHeatKernel_sub α a τ z).abs)
    (fun u _ ↦ ((summable_abs_discreteLaplacian_discreteHeatKernel_mul_exp_abs α (τ - u) β).mul_left
      (α / 2)).congr fun z ↦ by ring)
    (fun u hu ↦ by
      rw [show (fun z : ℤ ↦
          (α / 2) * |discreteLaplacian (discreteHeatKernel α (τ - u)) z| * Real.exp (β * |(z : ℝ)|))
        = fun z ↦ (α / 2) * (|discreteLaplacian (discreteHeatKernel α (τ - u)) z| *
          Real.exp (β * |(z : ℝ)|)) by ext z; ring, tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (half_pos hα).le
      exact (tsum_abs_discreteLaplacian_discreteHeatKernel_mul_exp_abs_le hα hβ
        (sub_nonneg.mpr hu.2)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith [hu.1]) (mul_nonneg hα.le hcosh)))
          (by positivity)))
    (fun y ↦ (hf_int y).abs.congr fun u _ ↦ by rw [abs_mul, abs_mul, abs_of_pos (half_pos hα)])
    hf_bd
  exact h.congr fun y ↦ intervalIntegral.integral_congr fun u _ ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (half_pos hα)]

private lemma laplacian_and_increment_exp_bounds {α a b C β : ℝ} (hα : 0 < α) (hab : a ≤ b)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) {z d m : ℝ → ℤ → ℝ}
    (hg_int : ∀ s ∈ Icc a b, ∀ y : ℤ,
      IntervalIntegrable (fun u ↦ (α / 2) * discreteLaplacian (z u) y + d u y) volume a s)
    (hevol : ∀ s ∈ Icc a b, ∀ y : ℤ, z s y - z a y =
      (∫ u in a..s, ((α / 2) * discreteLaplacian (z u) y + d u y)) + (m s y - m a y))
    (hz_bd : ∀ u ∈ Icc a b, ∀ y : ℤ, |z u y| ≤ C * Real.exp (β * |(y : ℝ)|))
    (hd_bd : ∀ u ∈ Icc a b, ∀ y : ℤ, |d u y| ≤ C * Real.exp (β * |(y : ℝ)|)) :
    ∃ C_lap ≥ (0 : ℝ), ∃ C_m ≥ (0 : ℝ),
      (∀ u ∈ Icc a b, ∀ y : ℤ,
        |(α / 2) * discreteLaplacian (z u) y| ≤ C_lap * Real.exp (β * |(y : ℝ)|)) ∧
      (∀ s ∈ Icc a b, ∀ y : ℤ,
        |m s y - m a y| ≤ C_m * Real.exp (β * |(y : ℝ)|)) := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hexp_shift : ∀ y k : ℤ, |(k : ℝ)| ≤ 1 →
      Real.exp (β * |((y + k : ℤ) : ℝ)|) ≤ Real.exp β * Real.exp (β * |(y : ℝ)|) :=
    fun y k hk ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have htri : |((y + k : ℤ) : ℝ)| ≤ |(y : ℝ)| + 1 := by
        rw [Int.cast_add]; linarith [abs_add_le (y : ℝ) (k : ℝ)]
      nlinarith
  let C_lap : ℝ := (α / 2) * (2 * Real.exp β + 2) * C
  have hC_lap : 0 ≤ C_lap := by positivity
  have hlapz_bd : ∀ u ∈ Icc a b, ∀ y : ℤ,
      |(α / 2) * discreteLaplacian (z u) y| ≤ C_lap * Real.exp (β * |(y : ℝ)|) := fun u hu y ↦ by
    have hp1 := (hz_bd u hu (y + 1)).trans
      (mul_le_mul_of_nonneg_left (hexp_shift y 1 (by norm_num)) hC)
    have hm1 : |z u (y - 1)| ≤ C * (Real.exp β * Real.exp (β * |(y : ℝ)|)) := by
      simpa [sub_eq_add_neg] using (hz_bd u hu (y + (-1))).trans
        (mul_le_mul_of_nonneg_left (hexp_shift y (-1) (by norm_num)) hC)
    have h0 := hz_bd u hu y
    have hlap := abs_discreteLaplacian_le (z u) y
    rw [abs_mul, abs_of_pos (half_pos hα)]; dsimp only [C_lap]
    have hsum : |z u (y + 1)| + |z u (y - 1)| + 2 * |z u y| ≤
        (2 * Real.exp β + 2) * C * Real.exp (β * |(y : ℝ)|) := by linarith
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (hlap.trans hsum) (by positivity : (0 : ℝ) ≤ α / 2)
  let C_m : ℝ := 2 * C + (b - a) * (C_lap + C)
  have hC_m : 0 ≤ C_m := by have hba : 0 ≤ b - a := sub_nonneg.mpr hab; positivity
  refine ⟨C_lap, hC_lap, C_m, hC_m, hlapz_bd, fun s hs y ↦ ?_⟩
  have hms_eq : m s y - m a y =
      (z s y - z a y) - ∫ u in a..s, ((α / 2) * discreteLaplacian (z u) y + d u y) := by
    linarith [hevol s hs y]
  have hg_bd : ∀ u ∈ Icc a s,
      |(α / 2) * discreteLaplacian (z u) y + d u y| ≤
        (C_lap + C) * Real.exp (β * |(y : ℝ)|) := fun u hu ↦ by
    have hu_ab : u ∈ Icc a b := ⟨hu.1, hu.2.trans hs.2⟩
    linarith [abs_add_le ((α / 2) * discreteLaplacian (z u) y) (d u y),
      hlapz_bd u hu_ab y, hd_bd u hu_ab y]
  have hint_abs : |∫ u in a..s, ((α / 2) * discreteLaplacian (z u) y + d u y)| ≤
      (b - a) * (C_lap + C) * Real.exp (β * |(y : ℝ)|) := by
    have h1 := (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
      (intervalIntegral.integral_mono_on hs.1 (hg_int s hs y).abs intervalIntegrable_const hg_bd)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    refine h1.trans ?_
    rw [show (b - a) * (C_lap + C) * Real.exp (β * |(y : ℝ)|) =
      (b - a) * ((C_lap + C) * Real.exp (β * |(y : ℝ)|)) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [hs.2]) (by positivity)
  rw [hms_eq]
  have hzs : |z s y - z a y| ≤ 2 * C * Real.exp (β * |(y : ℝ)|) := by
    linarith [abs_sub (z s y) (z a y), hz_bd s hs y, hz_bd a ha_mem y]
  have htri := abs_sub (z s y - z a y)
    (∫ u in a..s, ((α / 2) * discreteLaplacian (z u) y + d u y))
  dsimp only [C_m]; linarith

/-- **Deterministic / Pathwise Lattice Duhamel Formula on `ℤ`** under exponential spatial growth:
let $\alpha > 0$, $a \le \tau \le b$, and $z, d, m : \mathbb{R} \to \mathbb{Z} \to \mathbb{R}$ be
families on $[a, b]$ such that $z(\cdot, y)$ and $m(\cdot, y)$ are càdlàg on $[a, b]$,
$z(u, y) - z(a, y) = \int_a^u ((\alpha / 2)\Delta_{\mathrm{disc}} z(s)(y) + d(s, y))\,\mathrm{d}s +
(m(u, y) - m(a, y))$ on $[a, b]$, and $|z(u, y)|, |d(u, y)| \le C e^{\beta |y|}$ on $[a, b] \times
\mathbb{Z}$ ($C, \beta \ge 0$). Exponential spatial growth of the increment $m(u, y) - m(a, y)$ is
deduced automatically from the evolution identity, without assuming any bound on $m(a, y)$. Then
for every $x \in \mathbb{Z}$,
$$z(\tau, x) = \sum_{y \in \mathbb{Z}} p_{\tau - a}(x - y)\,z(a, y)
  + \int_a^\tau \Bigl(\sum_{y \in \mathbb{Z}} p_{\tau - u}(x - y)\,d(u, y)\Bigr)\,\mathrm{d}u
  + \sum_{y \in \mathbb{Z}} \Bigl(p_0(x - y)\,(m(\tau, y) - m(a, y))
    + \int_a^\tau \frac{\alpha}{2}(\Delta_{\mathrm{disc}} p_{\tau - u})(x - y)\,
      (m(u, y) - m(a, y))\,\mathrm{d}u\Bigr).$$ -/
theorem discreteHeat_duhamel {α a b τ C β : ℝ} (hα : 0 < α) (hτ : τ ∈ Icc a b)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) {z d m : ℝ → ℤ → ℝ}
    (hz_cad : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ z t.1 y))
    (hm_cad : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ m t.1 y))
    (hg_int : ∀ s ∈ Icc a b, ∀ y : ℤ,
      IntervalIntegrable (fun u ↦ (α / 2) * discreteLaplacian (z u) y + d u y) volume a s)
    (hevol : ∀ s ∈ Icc a b, ∀ y : ℤ, z s y - z a y =
      (∫ u in a..s, ((α / 2) * discreteLaplacian (z u) y + d u y)) + (m s y - m a y))
    (hz_bd : ∀ u ∈ Icc a b, ∀ y : ℤ, |z u y| ≤ C * Real.exp (β * |(y : ℝ)|))
    (hd_bd : ∀ u ∈ Icc a b, ∀ y : ℤ, |d u y| ≤ C * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    z τ x = (∑' y : ℤ, discreteHeatKernel α (τ - a) (x - y) * z a y) +
      (∫ u in a..τ, ∑' y : ℤ, discreteHeatKernel α (τ - u) (x - y) * d u y) +
      ∑' y : ℤ, (discreteHeatKernel α 0 (x - y) * (m τ y - m a y) +
        ∫ u in a..τ, (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) *
          (m u y - m a y)) := by
  have haτ : a ≤ τ := hτ.1
  have hab : a ≤ b := hτ.1.trans hτ.2
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hsub_τ : Icc a τ ⊆ Icc a b := Icc_subset_Icc_right hτ.2
  obtain ⟨C_lap, hC_lap, C_m, hC_m, hlapz_bd, hm_bd⟩ :=
    laplacian_and_increment_exp_bounds hα hab hC hβ hg_int hevol hz_bd hd_bd
  have hinit_sum : Summable fun y : ℤ ↦ discreteHeatKernel α (τ - a) (x - y) * z a y := by
    simpa using summable_discreteHeatKernel_sub_mul_of_exp_le α (τ - a) hβ x 0 (hz_bd a ha_mem)
  have hspatial_sum : ∀ u ∈ Icc a τ,
      Summable (fun y : ℤ ↦ discreteHeatKernel α (τ - u) (x - y) * |z u y|) ∧
      Summable (fun y : ℤ ↦ discreteHeatKernel α (τ - u) (x - (y + 1)) * |z u y|) ∧
      Summable (fun y : ℤ ↦ discreteHeatKernel α (τ - u) (x - (y - 1)) * |z u y|) :=
    fun u hu ↦ by
      have hmk (k : ℤ) := summable_discreteHeatKernel_sub_mul_of_exp_le α (τ - u) hβ x k
        (f := fun y ↦ |z u y|) fun y ↦ by rw [abs_abs]; exact hz_bd u (hsub_τ hu) y
      exact ⟨by simpa using hmk 0, hmk 1, by simpa [sub_eq_add_neg] using hmk (-1)⟩
  have hlapz_int (y : ℤ) :
      IntervalIntegrable (fun u ↦ (α / 2) * discreteLaplacian (z u) y) volume a τ :=
    (intervalIntegrable_of_isCadlag (f := fun u ↦ discreteLaplacian (z u) y)
      (isCadlag_discreteLaplacian hz_cad y) ha_mem hτ).const_mul (α / 2)
  have hd_int (y : ℤ) : IntervalIntegrable (fun u ↦ d u y) volume a τ :=
    ((hg_int τ hτ y).sub (hlapz_int y)).congr fun _ _ ↦ by simp
  have hrem1_int (y : ℤ) := (hlapz_int y).continuousOn_mul
    (by rw [uIcc_of_le haτ]; exact continuousOn_discreteHeatKernel_sub α a τ (x - y))
  have hrem2_int (y : ℤ) :=
    intervalIntegrable_laplacian_discreteHeatKernel_mul_isCadlag α hτ x y (fun u ↦ z u y)
      (hz_cad y)
  have hrem1_sum := summable_integral_discreteHeatKernel_exp_abs hα haτ hC_lap hβ x hrem1_int
    (fun u hu y ↦ hlapz_bd u (hsub_τ hu) y)
  have hrem2_sum := summable_integral_abs_laplacian_discreteHeatKernel_exp_abs hα haτ hC hβ x
    hrem2_int (fun u hu y ↦ hz_bd u (hsub_τ hu) y)
  have hrem_sum : Summable fun y : ℤ ↦ ∫ u in a..τ,
      |discreteHeatKernel α (τ - u) (x - y) * ((α / 2) * discreteLaplacian (z u) y) -
        (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * z u y| := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ intervalIntegral.integral_nonneg haτ fun _ _ ↦ abs_nonneg _)
      (fun y ↦ ?_) (hrem1_sum.add hrem2_sum)
    rw [← intervalIntegral.integral_add (hrem1_int y).abs (hrem2_int y).abs]
    exact intervalIntegral.integral_mono_on haτ ((hrem1_int y).sub (hrem2_int y)).abs
      ((hrem1_int y).abs.add (hrem2_int y).abs) fun _ _ ↦ abs_sub _ _
  have hdrift_int (y : ℤ) := (hd_int y).continuousOn_mul
    (by rw [uIcc_of_le haτ]; exact continuousOn_discreteHeatKernel_sub α a τ (x - y))
  have hdrift_sum := summable_integral_discreteHeatKernel_exp_abs hα haτ hC hβ x hdrift_int
    (fun u hu y ↦ hd_bd u (hsub_τ hu) y)
  have hnoise_int (y : ℤ) :=
    intervalIntegrable_laplacian_discreteHeatKernel_mul_isCadlag α hτ x y (fun u ↦ m u y - m a y)
      ((hm_cad y).sub IsCadlag.const)
  have hnoise_sum := summable_integral_abs_laplacian_discreteHeatKernel_exp_abs hα haτ hC_m hβ x
    hnoise_int (fun u hu y ↦ hm_bd u (hsub_τ hu) y)
  exact discreteHeat_duhamel_of_summable hα hτ x hz_cad hm_cad (hg_int τ hτ)
    (fun u hu ↦ hevol u (hsub_τ hu)) hinit_sum hspatial_sum hrem_sum hdrift_sum hnoise_sum

/-- Standalone Fubini–Tonelli evaluation of the lattice Duhamel noise term under exponential spatial
growth of the martingale/noise increment $m(u, y) - m(a, y)$. -/
theorem discreteHeat_duhamel_noise_tsum_eq_integral {α a b τ C_m β : ℝ} (hα : 0 < α)
    (hτ : τ ∈ Icc a b) (hC_m : 0 ≤ C_m) (hβ : 0 ≤ β) {m : ℝ → ℤ → ℝ}
    (hm_cad : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ m t.1 y))
    (hm_bd : ∀ u ∈ Icc a τ, ∀ y : ℤ, |m u y - m a y| ≤ C_m * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    (∑' y : ℤ, (discreteHeatKernel α 0 (x - y) * (m τ y - m a y) +
        ∫ u in a..τ, (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) *
          (m u y - m a y))) =
      (m τ x - m a x) + ∫ u in a..τ, ∑' y : ℤ,
        (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * (m u y - m a y) := by
  have hnoise_int (y : ℤ) :=
    intervalIntegrable_laplacian_discreteHeatKernel_mul_isCadlag α hτ x y (fun u ↦ m u y - m a y)
      ((hm_cad y).sub IsCadlag.const)
  have hnoise_sum := summable_integral_abs_laplacian_discreteHeatKernel_exp_abs hα hτ.1 hC_m hβ x
    hnoise_int hm_bd
  obtain ⟨hM_summ, _, hM_fubini⟩ :=
    intervalIntegral_tsum_of_summable_integral_abs hτ.1 hnoise_int hnoise_sum
  have hm0_sum := summable_discreteHeatKernel_zero_mul α x (fun y ↦ m τ y - m a y)
  rw [hm0_sum.tsum_add hM_summ, tsum_discreteHeatKernel_zero_mul hα x (fun y ↦ m τ y - m a y),
    hM_fubini]

/-- **Fubini-Swapped Martingale / Noise Representation of the Lattice Duhamel Formula**:
under the hypotheses of `discreteHeat_duhamel`, the lag-$0$ Dirac term collapses to
$m(\tau, x) - m(a, x)$ and the spatial sum and time integral in the noise term commute cleanly via
Fubini–Tonelli. -/
theorem discreteHeat_duhamel_fubini {α a b τ C β : ℝ} (hα : 0 < α) (hτ : τ ∈ Icc a b)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) {z d m : ℝ → ℤ → ℝ}
    (hz_cad : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ z t.1 y))
    (hm_cad : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ m t.1 y))
    (hg_int : ∀ s ∈ Icc a b, ∀ y : ℤ,
      IntervalIntegrable (fun u ↦ (α / 2) * discreteLaplacian (z u) y + d u y) volume a s)
    (hevol : ∀ s ∈ Icc a b, ∀ y : ℤ, z s y - z a y =
      (∫ u in a..s, ((α / 2) * discreteLaplacian (z u) y + d u y)) + (m s y - m a y))
    (hz_bd : ∀ u ∈ Icc a b, ∀ y : ℤ, |z u y| ≤ C * Real.exp (β * |(y : ℝ)|))
    (hd_bd : ∀ u ∈ Icc a b, ∀ y : ℤ, |d u y| ≤ C * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    z τ x = (∑' y : ℤ, discreteHeatKernel α (τ - a) (x - y) * z a y) +
      (∫ u in a..τ, ∑' y : ℤ, discreteHeatKernel α (τ - u) (x - y) * d u y) +
      (m τ x - m a x) +
      ∫ u in a..τ, ∑' y : ℤ,
        (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) * (m u y - m a y) := by
  obtain ⟨_, _, C_m, hC_m, _, hm_bd⟩ :=
    laplacian_and_increment_exp_bounds hα (hτ.1.trans hτ.2) hC hβ hg_int hevol hz_bd hd_bd
  rw [discreteHeat_duhamel hα hτ hC hβ hz_cad hm_cad hg_int hevol hz_bd hd_bd x,
    discreteHeat_duhamel_noise_tsum_eq_integral hα hτ hC_m hβ hm_cad
      (fun u hu y ↦ hm_bd u ⟨hu.1, hu.2.trans hτ.2⟩ y) x]; ring

/-- **Noiseless / Deterministic Lattice Duhamel Formula on `ℤ`**: when $m \equiv 0$, any
exponentially bounded càdlàg solution of
$z(\tau, x) - z(a, x) = \int_a^\tau ((\alpha / 2)\Delta_{\mathrm{disc}} z(u)(x) + d(u, x))\,
\mathrm{d}u$ satisfies
$z(\tau, x) = \sum_{y \in \mathbb{Z}} p_{\tau - a}(x - y)\,z(a, y) +
\int_a^\tau \sum_{y \in \mathbb{Z}} p_{\tau - u}(x - y)\,d(u, y)\,\mathrm{d}u$. -/
theorem discreteHeat_duhamel_of_zero_martingale {α a b τ C β : ℝ} (hα : 0 < α) (hτ : τ ∈ Icc a b)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) {z d : ℝ → ℤ → ℝ}
    (hz_cad : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ z t.1 y))
    (hg_int : ∀ s ∈ Icc a b, ∀ y : ℤ,
      IntervalIntegrable (fun u ↦ (α / 2) * discreteLaplacian (z u) y + d u y) volume a s)
    (hevol : ∀ s ∈ Icc a b, ∀ y : ℤ, z s y - z a y =
      ∫ u in a..s, ((α / 2) * discreteLaplacian (z u) y + d u y))
    (hz_bd : ∀ u ∈ Icc a b, ∀ y : ℤ, |z u y| ≤ C * Real.exp (β * |(y : ℝ)|))
    (hd_bd : ∀ u ∈ Icc a b, ∀ y : ℤ, |d u y| ≤ C * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    z τ x = (∑' y : ℤ, discreteHeatKernel α (τ - a) (x - y) * z a y) +
      ∫ u in a..τ, ∑' y : ℤ, discreteHeatKernel α (τ - u) (x - y) * d u y := by
  have h := discreteHeat_duhamel (m := fun _ _ ↦ 0) hα hτ hC hβ hz_cad (fun _ ↦ IsCadlag.const)
    hg_int (fun s hs y ↦ by simpa using hevol s hs y) hz_bd hd_bd x
  simpa using h

/-- **Homogeneous Lattice Heat Semigroup Representation & Uniqueness**: any càdlàg solution of the
integral lattice heat equation
$z(\tau, x) - z(a, x) = \int_a^\tau \frac{\alpha}{2}\Delta_{\mathrm{disc}} z(u)(x)\,\mathrm{d}u$ on
$[a, b]$ with exponential spatial growth $|z(u, y)| \le C e^{\beta |y|}$ is uniquely represented by
convolution against `discreteHeatKernel`:
$z(\tau, x) = \sum_{y \in \mathbb{Z}} p_{\tau - a}(x - y)\,z(a, y)$. -/
theorem eq_tsum_discreteHeatKernel_of_heatEq {α a b τ C β : ℝ} (hα : 0 < α) (hτ : τ ∈ Icc a b)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) {z : ℝ → ℤ → ℝ}
    (hz_cad : ∀ y : ℤ, IsCadlag (fun t : Icc a b ↦ z t.1 y))
    (hevol : ∀ s ∈ Icc a b, ∀ y : ℤ, z s y - z a y =
      ∫ u in a..s, (α / 2) * discreteLaplacian (z u) y)
    (hz_bd : ∀ u ∈ Icc a b, ∀ y : ℤ, |z u y| ≤ C * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    z τ x = ∑' y : ℤ, discreteHeatKernel α (τ - a) (x - y) * z a y := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hτ.1.trans hτ.2⟩
  have hg_int : ∀ s ∈ Icc a b, ∀ y : ℤ,
      IntervalIntegrable (fun u ↦ (α / 2) * discreteLaplacian (z u) y + (0 : ℝ)) volume a s :=
    fun s hs y ↦ by
      simpa using (intervalIntegrable_of_isCadlag (f := fun u ↦ discreteLaplacian (z u) y)
        (isCadlag_discreteLaplacian hz_cad y) ha_mem hs).const_mul (α / 2)
  have h := discreteHeat_duhamel_of_zero_martingale (d := fun _ _ ↦ 0) hα hτ hC hβ hz_cad hg_int
    (fun s hs y ↦ by simpa using hevol s hs y) hz_bd
    (fun _ _ _ ↦ by rw [abs_zero]; exact mul_nonneg hC (Real.exp_pos _).le) x
  simpa using h

end ExponentialGrowthDuhamel

/-! ### 5. Concrete Non-Vacuity and Discontinuous Jump Càdlàg Witnesses -/

section Witnesses

private lemma isCadlag_step_half_Icc :
    IsCadlag (fun t : Icc (0 : ℝ) 1 ↦ if (1 / 2 : ℝ) ≤ t.1 then (1 : ℝ) else 0) where
  isRightContinuous t := by
    by_cases ht : (1 / 2 : ℝ) ≤ t.1
    · refine continuousWithinAt_const.congr
        (fun s (hs : t < s) ↦ ite_eq_left (ht.trans (Subtype.mk_lt_mk.mp hs).le)) (ite_eq_left ht)
    · push Not at ht
      have hopen : IsOpen {s : Icc (0 : ℝ) 1 | s.1 < (1 / 2 : ℝ)} :=
        isOpen_lt continuous_subtype_val continuous_const
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
        (ite_eq_right ht.not_ge)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht)] with s hs
      exact ite_eq_right (not_le.mpr hs)
  tendsto_nhdsLT t := by
    by_cases ht : t.1 ≤ (1 / 2 : ℝ)
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      exact (ite_eq_right (not_le.mpr (lt_of_lt_of_le (Subtype.mk_lt_mk.mp hs) ht))).symm
    · push Not at ht
      have hopen : IsOpen {s : Icc (0 : ℝ) 1 | (1 / 2 : ℝ) < s.1} :=
        isOpen_lt continuous_const continuous_subtype_val
      refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht)] with s (hs : (1 / 2 : ℝ) < s.1)
      exact (ite_eq_left hs.le).symm

/-- Concrete stationary non-vacuity witness on $[0, 1] \times \mathbb{Z}$: the constant lattice
field $z \equiv 1$ with $d \equiv 0$ and $m \equiv 0$ satisfies all hypotheses of
`discreteHeat_duhamel` for every $\alpha > 0$ and $\tau \in [0, 1]$, recovering mass conservation
$1 = \sum_{y \in \mathbb{Z}} p_\tau(x - y)$. -/
theorem discreteHeat_duhamel_const_one_witness {α τ : ℝ} (hα : 0 < α) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (x : ℤ) :
    let z : ℝ → ℤ → ℝ := fun _ _ ↦ 1
    let d : ℝ → ℤ → ℝ := fun _ _ ↦ 0
    let m : ℝ → ℤ → ℝ := fun _ _ ↦ 0
    (∀ y : ℤ, IsCadlag (fun t : Icc (0 : ℝ) 1 ↦ z t.1 y)) ∧
      (z τ x = (∑' y : ℤ, discreteHeatKernel α (τ - 0) (x - y) * z 0 y) +
        (∫ u in (0 : ℝ)..τ, ∑' y : ℤ, discreteHeatKernel α (τ - u) (x - y) * d u y) +
        ∑' y : ℤ, (discreteHeatKernel α 0 (x - y) * (m τ y - m 0 y) +
          ∫ u in (0 : ℝ)..τ, (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) *
            (m u y - m 0 y))) := by
  intro z d m
  refine ⟨fun _ ↦ IsCadlag.const, ?_⟩
  exact discreteHeat_duhamel (z := z) (d := d) (m := m) (C := 1) (β := 0) hα hτ zero_le_one le_rfl
    (fun _ ↦ IsCadlag.const) (fun _ ↦ IsCadlag.const)
    (fun _ _ _ ↦ by simp [z, d]) (fun _ _ _ ↦ by simp [z, d, m])
    (fun _ _ _ ↦ by simp [z]) (fun _ _ _ ↦ by simp [d]) x

/-- Concrete discontinuous-jump càdlàg non-vacuity witness on $[0, 1] \times \mathbb{Z}$: let
$m(u, y) = \mathbf{1}_{u \ge 1/2} \mathbf{1}_{y = 0}$, $z = m$, and
$d(u, y) = -(\alpha / 2)\Delta_{\mathrm{disc}}(m(u))(y)$ ($\alpha > 0$). Then $m(\cdot, 0)$ is
càdlàg on $[0, 1]$, genuinely discontinuous at $u = 1/2$, and satisfies `discreteHeat_duhamel` on
$[0, 1] \times \mathbb{Z}$. -/
theorem discreteHeat_duhamel_jump_witness {α τ : ℝ} (hα : 0 < α) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (x : ℤ) :
    let m : ℝ → ℤ → ℝ := fun u y ↦ if y = 0 then (if (1 / 2 : ℝ) ≤ u then 1 else 0) else 0
    let z : ℝ → ℤ → ℝ := m
    let d : ℝ → ℤ → ℝ := fun u y ↦ -((α / 2) * discreteLaplacian (m u) y)
    (∀ y : ℤ, IsCadlag (fun t : Icc (0 : ℝ) 1 ↦ m t.1 y)) ∧
      ¬ Continuous (fun t : Icc (0 : ℝ) 1 ↦ m t.1 0) ∧
      (z τ x = (∑' y : ℤ, discreteHeatKernel α (τ - 0) (x - y) * z 0 y) +
        (∫ u in (0 : ℝ)..τ, ∑' y : ℤ, discreteHeatKernel α (τ - u) (x - y) * d u y) +
        ∑' y : ℤ, (discreteHeatKernel α 0 (x - y) * (m τ y - m 0 y) +
          ∫ u in (0 : ℝ)..τ, (α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) (x - y) *
            (m u y - m 0 y))) := by
  intro m z d
  have hm_cad : ∀ y : ℤ, IsCadlag (fun t : Icc (0 : ℝ) 1 ↦ m t.1 y) := fun y ↦ by
    by_cases hy : y = 0
    · subst hy; simpa [m] using isCadlag_step_half_Icc
    · simp [m, hy]
  have hnot_cont : ¬ Continuous (fun t : Icc (0 : ℝ) 1 ↦ m t.1 0) := by
    intro hcont
    let t₀ : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let seq : ℕ → Icc (0 : ℝ) 1 := fun n ↦
      ⟨1 / 2 - 1 / (2 * ((n : ℝ) + 1)),
        sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two
          (by linarith [Nat.cast_nonneg' (α := ℝ) n])),
        (sub_le_self _ (by positivity)).trans (by norm_num)⟩
    have hseq : Tendsto seq atTop (𝓝 t₀) := tendsto_subtype_rng.mpr (by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)))
          atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
        (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [seq, t₀, div_mul_eq_div_mul_one_div] using
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0))
    have hval (n : ℕ) : m (seq n).1 0 = 0 := by
      dsimp only [m, seq]
      rw [ite_eq_left rfl, ite_eq_right (not_le.mpr (sub_lt_self _ (by positivity)))]
    have hlim := (hcont.tendsto t₀).comp hseq
    rw [Function.comp_def, funext hval, show m t₀.1 0 = 1 by simp [m, t₀]] at hlim
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)
  have hm_abs : ∀ u : ℝ, ∀ y : ℤ, |m u y| ≤ 1 := fun u y ↦ by
    dsimp only [m]; split_ifs <;> norm_num
  have hd_abs : ∀ u : ℝ, ∀ y : ℤ, |d u y| ≤ 2 * α := fun u y ↦ by
    dsimp only [d]; rw [abs_neg, abs_mul, abs_of_pos (half_pos hα)]
    have hlap_le : |discreteLaplacian (m u) y| ≤ 4 := by
      linarith [abs_discreteLaplacian_le (m u) y, hm_abs u (y + 1), hm_abs u (y - 1), hm_abs u y]
    linarith [mul_le_mul_of_nonneg_left hlap_le (half_pos hα).le]
  refine ⟨hm_cad, hnot_cont, discreteHeat_duhamel (z := z) (d := d) (m := m)
    (C := max 1 (2 * α)) (β := 0) hα hτ (le_trans zero_le_one (le_max_left _ _)) le_rfl
    hm_cad hm_cad (fun _ _ _ ↦ by dsimp only [z, d]; simp) (fun _ _ _ ↦ by dsimp only [z, d]; simp)
    (fun u _ y ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]; exact (hm_abs u y).trans (le_max_left _ _))
    (fun u _ y ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]; exact (hd_abs u y).trans (le_max_right _ _)) x⟩

end Witnesses

end ProbabilityTheory.DiscreteHeat
