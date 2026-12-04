module

public import PaperLib.Probability.ConvexOrder.CopulaCoupling

/-!
# Upper Wasserstein Transportation Functional and `L^r` (`1 ≤ r`) Rearrangement Bounds

This module defines the upper transportation functional `upperWassersteinEDist` and its real
counterpart `upperWassersteinDist` (maximizing `‖x - y‖_{L^p(π)}` over all couplings `π` of `μ`
and `ν`), proves its basic symmetry, exponent-monotonicity, and Dirac identities, establishes
unconditional `L^r` (`1 ≤ r`) extremality of the antithetic quantile coupling, and derives
Bochner and interval-integral quantile representations alongside two-point strict separation
witnesses.

## Main declarations

* `ProbabilityTheory.upperWassersteinEDist`, `ProbabilityTheory.upperWassersteinEDist_def`,
  `ProbabilityTheory.le_upperWassersteinEDist`, `ProbabilityTheory.upperWassersteinEDist_le`,
  `ProbabilityTheory.upperWassersteinEDist_comm`,
  `ProbabilityTheory.wassersteinEDist_le_upperWassersteinEDist`,
  `ProbabilityTheory.upperWassersteinEDist_mono_exponent`,
  `ProbabilityTheory.upperWassersteinEDist_dirac_left`,
  `ProbabilityTheory.upperWassersteinEDist_dirac_right`: extended upper `p`-Wasserstein
  transportation functional and basic API.
* `ProbabilityTheory.upperWassersteinDist`, `ProbabilityTheory.upperWassersteinDist_def`,
  `ProbabilityTheory.upperWassersteinDist_nonneg`, `ProbabilityTheory.upperWassersteinDist_comm`:
  real-valued upper `r`-Wasserstein transportation functional.
* `ProbabilityTheory.lintegral_edist_rpow_le_antitheticCoupling`,
  `ProbabilityTheory.eLpNorm_edist_antitheticCoupling`,
  `ProbabilityTheory.upperWassersteinEDist_eq_eLpNorm_quantile_sub_one_sub`,
  `ProbabilityTheory.upperWassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_one_sub`:
  unconditional `L^r` (`1 ≤ r`) antithetic extremality and quantile formulas.
* `ProbabilityTheory.integral_rpow_abs_sub_quantileCoupling_le`,
  `ProbabilityTheory.integral_rpow_abs_sub_le_antitheticCoupling`,
  `ProbabilityTheory.integral_rpow_abs_sub_quantileCoupling`,
  `ProbabilityTheory.integral_rpow_abs_sub_antitheticCoupling`,
  `ProbabilityTheory.wassersteinDist_rpow_eq_intervalIntegral_quantile_sub`,
  `ProbabilityTheory.upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub`: finite
  moment `L^r` (`1 ≤ r`) Bochner extremality and interval-integral quantile identities.
* `ProbabilityTheory.upperWassersteinEDist_twoPointMeasure_zero_one`,
  `ProbabilityTheory.strict_separation_wasserstein_upperWasserstein_twoPointMeasure`: separation
  `W₂(μ₀, μ₀) = 0 < 1 = W̄₂(μ₀, μ₀)` on `twoPointMeasure 0 1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Extended and Real-Valued Upper Transportation Functionals -/

section UpperWassersteinDef

/-- The **extended upper `p`-Wasserstein transportation functional** `upperWassersteinEDist p μ ν`,
defined as the supremum of `eLpNorm (fun z ↦ edist z.1 z.2) p π` over all couplings `π` of `μ` and
`ν` on `ℝ × ℝ`. -/
def upperWassersteinEDist (p : ℝ≥0∞) (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨆ (π : Measure (ℝ × ℝ)) (_ : TauCeti.IsCoupling π μ ν),
    eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) p π

/-- Definitional unfolding of `ProbabilityTheory.upperWassersteinEDist`. -/
theorem upperWassersteinEDist_def (p : ℝ≥0∞) (μ ν : Measure ℝ) :
    upperWassersteinEDist p μ ν =
      ⨆ (π : Measure (ℝ × ℝ)) (_ : TauCeti.IsCoupling π μ ν),
        eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) p π := (rfl)

/-- Every coupling `π` of `μ` and `ν` bounds `upperWassersteinEDist p μ ν` from below. -/
theorem le_upperWassersteinEDist {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (p : ℝ≥0∞) :
    eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) p π ≤ upperWassersteinEDist p μ ν :=
  le_iSup₂ (f := fun π (_ : TauCeti.IsCoupling π μ ν) ↦
    eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) p π) π hπ

/-- Any bound valid for every coupling `π` of `μ` and `ν` bounds `upperWassersteinEDist p μ ν`
from above. -/
theorem upperWassersteinEDist_le {μ ν : Measure ℝ} {p a : ℝ≥0∞}
    (h : ∀ π, TauCeti.IsCoupling π μ ν → eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) p π ≤ a) :
    upperWassersteinEDist p μ ν ≤ a :=
  iSup₂_le h

/-- Symmetry of `ProbabilityTheory.upperWassersteinEDist`. -/
theorem upperWassersteinEDist_comm (p : ℝ≥0∞) (μ ν : Measure ℝ) :
    upperWassersteinEDist p μ ν = upperWassersteinEDist p ν μ := by
  have key (α β : Measure ℝ) : upperWassersteinEDist p α β ≤ upperWassersteinEDist p β α := by
    refine upperWassersteinEDist_le fun π hπ ↦ ?_
    calc eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) p π
        = eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) p (π.map Prod.swap) := by
          rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
            measurable_swap.aemeasurable]
          exact eLpNorm_congr_ae (.of_forall fun z : ℝ × ℝ ↦ edist_comm z.1 z.2)
      _ ≤ upperWassersteinEDist p β α :=
          le_upperWassersteinEDist (TauCeti.isCoupling_map_swap_iff.2 hπ) p
  exact le_antisymm (key μ ν) (key ν μ)

/-- For probability measures on `ℝ`, `TauCeti.wassersteinEDist p μ ν ≤ upperWassersteinEDist p μ ν`.
-/
theorem wassersteinEDist_le_upperWassersteinEDist (p : ℝ≥0∞) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist p μ ν ≤ upperWassersteinEDist p μ ν :=
  (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ ν) p).trans
    (le_upperWassersteinEDist (TauCeti.isCoupling_prod μ ν) p)

/-- Monotonicity of `upperWassersteinEDist` in the exponent `p` when `μ` is a probability
measure. -/
theorem upperWassersteinEDist_mono_exponent {p q : ℝ≥0∞} (hpq : p ≤ q) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] :
    upperWassersteinEDist p μ ν ≤ upperWassersteinEDist q μ ν := by
  refine upperWassersteinEDist_le fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans (le_upperWassersteinEDist hπ q)

/-- Unique-coupling identity from a Dirac source for `upperWassersteinEDist`. -/
@[simp]
theorem upperWassersteinEDist_dirac_left (p : ℝ≥0∞) (x : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    upperWassersteinEDist p (Measure.dirac x) ν = eLpNorm (fun y : ℝ ↦ edist x y) p ν := by
  have hmap : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) p (ν.map (Prod.mk x)) =
      eLpNorm (fun y : ℝ ↦ edist x y) p ν := by
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable]; rfl
  refine le_antisymm (upperWassersteinEDist_le fun π hπ ↦ ?_) ?_
  · rw [hπ.eq_map_prodMk, hmap]
  · exact hmap ▸ le_upperWassersteinEDist (TauCeti.isCoupling_map_prodMk x ν) p

/-- Unique-coupling identity to a Dirac target for `upperWassersteinEDist`. -/
@[simp]
theorem upperWassersteinEDist_dirac_right (p : ℝ≥0∞) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (y : ℝ) :
    upperWassersteinEDist p μ (Measure.dirac y) = eLpNorm (fun x : ℝ ↦ edist x y) p μ := by
  rw [upperWassersteinEDist_comm, upperWassersteinEDist_dirac_left]
  exact eLpNorm_congr_ae (.of_forall fun x ↦ edist_comm y x)

/-- Real-valued **upper `r`-Wasserstein transportation functional** `upperWassersteinDist r μ ν :=
(upperWassersteinEDist (ENNReal.ofReal r) μ ν).toReal`. -/
def upperWassersteinDist (r : ℝ) (μ ν : Measure ℝ) : ℝ :=
  (upperWassersteinEDist (ENNReal.ofReal r) μ ν).toReal

/-- Definitional unfolding of `ProbabilityTheory.upperWassersteinDist`. -/
theorem upperWassersteinDist_def (r : ℝ) (μ ν : Measure ℝ) :
    upperWassersteinDist r μ ν = (upperWassersteinEDist (ENNReal.ofReal r) μ ν).toReal := (rfl)

/-- Nonnegativity of `ProbabilityTheory.upperWassersteinDist`. -/
theorem upperWassersteinDist_nonneg (r : ℝ) (μ ν : Measure ℝ) :
    0 ≤ upperWassersteinDist r μ ν :=
  ENNReal.toReal_nonneg

/-- Symmetry of `ProbabilityTheory.upperWassersteinDist`. -/
theorem upperWassersteinDist_comm (r : ℝ) (μ ν : Measure ℝ) :
    upperWassersteinDist r μ ν = upperWassersteinDist r ν μ := by
  rw [upperWassersteinDist_def, upperWassersteinEDist_comm, ← upperWassersteinDist_def]

end UpperWassersteinDef

/-! ### 2. `L^r` (`1 ≤ r`) Antithetic Extremality and Quantile Formulas -/

section RearrangementBounds

private def clampReal (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma clampReal_mem_Icc {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    clampReal M x ∈ Set.Icc (-M) M :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma monotone_clampReal (M : ℝ) : Monotone (clampReal M) := fun _ _ hxy ↦
  max_le_max_left _ (min_le_min_left _ hxy)

private lemma continuous_clampReal (M : ℝ) : Continuous (clampReal M) := by
  change Continuous fun x ↦ max (-M) (min M x); fun_prop

private lemma clampReal_eq_self {M x : ℝ} (hx : |x| ≤ M) : clampReal M x = x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  rw [clampReal, min_eq_right hhi, max_eq_right hlo]

private lemma clampReal_sub_clampReal_eq {M x y : ℝ} (hM : 0 ≤ M) (hxy : x ≤ y) :
    clampReal M y - clampReal M x = max 0 (min M y - max (-M) x) := by
  simp only [clampReal, min_def, max_def]
  split_ifs <;> linarith

private lemma abs_clampReal_sub_le_of_le {M₁ M₂ x y : ℝ} (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    |clampReal M₁ x - clampReal M₁ y| ≤ |clampReal M₂ x - clampReal M₂ y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (clampReal M₁ x), abs_sub_comm (clampReal M₂ x)]
    exact this (x := y) (y := x) (not_le.mp hxy).le
  rw [abs_sub_comm, abs_sub_comm (clampReal M₂ x),
    abs_of_nonneg (sub_nonneg.mpr (monotone_clampReal M₁ hxy)),
    abs_of_nonneg (sub_nonneg.mpr (monotone_clampReal M₂ hxy)),
    clampReal_sub_clampReal_eq hM₁ hxy, clampReal_sub_clampReal_eq (hM₁.trans hM) hxy]
  exact max_le_max_left 0 (sub_le_sub (min_le_min hM le_rfl) (max_le_max (neg_le_neg hM) le_rfl))

/-- **Unconditional `L^r` (`1 ≤ r`) antithetic rearrangement upper bound**: for every `1 ≤ r` and
every coupling `π` of probability measures `μ` and `ν` on `ℝ` (with no moment hypothesis),
`∫⁻ z, edist z.1 z.2 ^ r ∂π ≤ ∫⁻ z, edist z.1 z.2 ^ r ∂(μ.antitheticCoupling ν)`. -/
theorem lintegral_edist_rpow_le_antitheticCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ z, edist z.1 z.2 ^ r ∂π ≤ ∫⁻ z, edist z.1 z.2 ^ r ∂(μ.antitheticCoupling ν) := by
  have _ := hπ.isProbabilityMeasure; have _ := hπ.isProbabilityMeasure_right
  have hr0 : 0 ≤ r := by linarith
  let g : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n z ↦
    ENNReal.ofReal (|clampReal ((n : ℝ) + 1) z.1 - clampReal ((n : ℝ) + 1) z.2| ^ r)
  have hstep (n : ℕ) : (∫⁻ z, g n z ∂π) ≤ ∫⁻ z, g n z ∂(μ.antitheticCoupling ν) := by
    let M : ℝ := (n : ℝ) + 1
    have hM : 0 ≤ M := by positivity
    have hpos_cont : Continuous fun p : ℝ × ℝ ↦ |clampReal M p.1 - clampReal M p.2| ^ r :=
      (((continuous_clampReal M).comp continuous_fst |>.sub
        ((continuous_clampReal M).comp continuous_snd)).abs).rpow_const fun _ ↦ Or.inr hr0
    have hbd (x y : ℝ) : |clampReal M x - clampReal M y| ^ r ≤ (2 * M) ^ r := by
      have h1 := clampReal_mem_Icc hM x; have h2 := clampReal_mem_Icc hM y
      exact Real.rpow_le_rpow (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩) hr0
    have hle := integral_antitheticCoupling_le_of_bounded hπ
      (show Continuous (Function.uncurry fun x y ↦ -(|clampReal M x - clampReal M y| ^ r)) from
        hpos_cont.neg)
      ((isSupermodular2D_neg_abs_sub_rpow hr).comp_monotone (monotone_clampReal M)
        (monotone_clampReal M))
      ⟨(2 * M) ^ r, fun x y ↦ by
        rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]; exact hbd x y⟩
    have hint (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] :
        Integrable (fun z : ℝ × ℝ ↦ |clampReal M z.1 - clampReal M z.2| ^ r) m :=
      Integrable.of_bound hpos_cont.aestronglyMeasurable ((2 * M) ^ r) (ae_of_all m fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]; exact hbd z.1 z.2)
    have hto (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] :
        ENNReal.ofReal (∫ z, |clampReal M z.1 - clampReal M z.2| ^ r ∂m) = ∫⁻ z, g n z ∂m :=
      ofReal_integral_eq_lintegral_ofReal (hint m)
        (ae_of_all m fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
    rw [← hto π, ← hto (μ.antitheticCoupling ν)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [integral_neg] at hle; linarith
  have hmeas (n : ℕ) : Measurable (g n) :=
    (continuous_abs.measurable.comp (((continuous_clampReal _).measurable.comp measurable_fst).sub
      ((continuous_clampReal _).measurable.comp measurable_snd))).pow_const r |>.ennreal_ofReal
  have hmono (z : ℝ × ℝ) : Monotone (fun n ↦ g n z) := fun _ _ hmn ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
      (abs_clampReal_sub_le_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) hr0)
  have htend (z : ℝ × ℝ) : Tendsto (fun n ↦ g n z) atTop (𝓝 (edist z.1 z.2 ^ r)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max |z.1| |z.2|)
    rw [show edist z.1 z.2 ^ r = ENNReal.ofReal (|z.1 - z.2| ^ r) by
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0]]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hMn : max |z.1| |z.2| ≤ (n : ℝ) + 1 :=
      hN.trans (by exact_mod_cast hn.trans (Nat.le_succ n))
    simp [g, clampReal_eq_self ((le_max_left _ _).trans hMn),
      clampReal_eq_self ((le_max_right _ _).trans hMn)]
  have hlim (m : Measure (ℝ × ℝ)) :
      Tendsto (fun n ↦ ∫⁻ z, g n z ∂m) atTop (𝓝 (∫⁻ z, edist z.1 z.2 ^ r ∂m)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hmeas n).aemeasurable)
      (ae_of_all m fun z _ _ hm ↦ hmono z hm) (ae_of_all m htend)
  exact le_of_tendsto_of_tendsto (hlim π) (hlim (μ.antitheticCoupling ν))
    (Eventually.of_forall hstep)

/-- Transport `L^p` norm of `edist` under `μ.antitheticCoupling ν` equals the `L^p(0, 1)` norm of
`t ↦ μ.quantile t - ν.quantile (1 - t)`. -/
theorem eLpNorm_edist_antitheticCoupling (p : ℝ≥0∞) (μ ν : Measure ℝ) :
    eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) p (μ.antitheticCoupling ν) =
      eLpNorm (fun t ↦ μ.quantile t - ν.quantile (1 - t)) p
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hq : Measurable fun t : ℝ ↦ (μ.quantile t, ν.quantile (1 - t)) := by fun_prop
  rw [Measure.antitheticCoupling_def,
    eLpNorm_map_measure measurable_edist.aestronglyMeasurable hq.aemeasurable]
  exact eLpNorm_congr_eNorm_ae (measurable_edist.comp hq).aestronglyMeasurable (by fun_prop)
    (.of_forall fun t ↦ by
      simp [Function.comp_apply, edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs])

/-- **Quantile formula for `upperWassersteinEDist`**: for `1 ≤ p < ∞` and probability measures
`μ, ν` on `ℝ`, `upperWassersteinEDist p μ ν = eLpNorm (fun t ↦ μ.quantile t - ν.quantile (1 - t)) p
(volume.restrict (Set.Ioo 0 1))`. -/
theorem upperWassersteinEDist_eq_eLpNorm_quantile_sub_one_sub {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    upperWassersteinEDist p μ ν =
      eLpNorm (fun t ↦ μ.quantile t - ν.quantile (1 - t)) p
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  refine le_antisymm (upperWassersteinEDist_le fun π hπ ↦ ?_) ?_
  · have hd : ∀ m : Measure (ℝ × ℝ), AEStronglyMeasurable (fun z : ℝ × ℝ ↦ edist z.1 z.2) m :=
      fun _ ↦ measurable_edist.aestronglyMeasurable
    rw [← eLpNorm_edist_antitheticCoupling,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hd _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hd _)]
    simp only [eNorm_eq_self]
    exact ENNReal.rpow_le_rpow (lintegral_edist_rpow_le_antitheticCoupling hπ hr) (by positivity)
  · rw [← eLpNorm_edist_antitheticCoupling]
    exact le_upperWassersteinEDist (μ.isCoupling_antitheticCoupling ν) p

/-- **Power quantile formula for `upperWassersteinEDist`**: for `1 ≤ p < ∞` and probability
measures `μ, ν` on `ℝ`,
`upperWassersteinEDist p μ ν ^ p.toReal =
  ∫⁻ t in Set.Ioo 0 1, ‖μ.quantile t - ν.quantile (1 - t)‖ₑ ^ p.toReal`. -/
theorem upperWassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_one_sub {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    upperWassersteinEDist p μ ν ^ p.toReal =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖μ.quantile t - ν.quantile (1 - t)‖ₑ ^ p.toReal := by
  have hq : AEStronglyMeasurable (fun t ↦ μ.quantile t - ν.quantile (1 - t))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((Measure.measurable_quantile μ).sub ((Measure.measurable_quantile ν).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  rw [upperWassersteinEDist_eq_eLpNorm_quantile_sub_one_sub hp hp_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp).ne' hp_top hq,
    one_div, ENNReal.rpow_inv_rpow (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top).ne']

private lemma memLp_sub_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} {p : ℝ≥0∞}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id p μ) (hν : MemLp id p ν) :
    MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) p π :=
  (hμ.comp_measurePreserving hπ.measurePreserving_fst).sub
    (hν.comp_measurePreserving hπ.measurePreserving_snd)

private lemma integrable_rpow_abs_sub_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    {r : ℝ} (hr : 1 ≤ r) (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν) :
    Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ r) π := by
  have hr0 : 0 < r := by linarith
  have hp0 : ENNReal.ofReal r ≠ 0 := (zero_lt_one.trans_le (ENNReal.one_le_ofReal.mpr hr)).ne'
  have hsub := memLp_sub_of_isCoupling hπ hμ hν
  have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top
    hsub.aestronglyMeasurable).mp hsub.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hr0.le] at hlt
  have heq : (fun z : ℝ × ℝ ↦ ENNReal.ofReal (|z.1 - z.2| ^ r)) =
      fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ₑ ^ r := funext fun z ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
  refine (lintegral_ofReal_ne_top_iff_integrable ?_
    (ae_of_all π fun z ↦ Real.rpow_nonneg (abs_nonneg _) r)).mp (heq ▸ hlt.ne)
  exact ((continuous_fst.sub continuous_snd).abs.rpow_const
    fun _ ↦ Or.inr hr0.le).aestronglyMeasurable

private lemma lintegral_edist_rpow_eq_ofReal_integral {π : Measure (ℝ × ℝ)} {r : ℝ}
    (hr : 0 ≤ r) (hint : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ r) π) :
    ∫⁻ z, edist z.1 z.2 ^ r ∂π = ENNReal.ofReal (∫ z, |z.1 - z.2| ^ r ∂π) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all π fun z ↦ Real.rpow_nonneg (abs_nonneg _) r)]
  exact lintegral_congr fun z ↦ by
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr]

/-- Bochner `L^r` (`1 ≤ r`) lower bound for the monotone quantile coupling. -/
theorem integral_rpow_abs_sub_quantileCoupling_le {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 1 ≤ r)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν) :
    (∫ z, |z.1 - z.2| ^ r ∂(μ.quantileCoupling ν)) ≤ ∫ z, |z.1 - z.2| ^ r ∂π := by
  have _ := hπ.isProbabilityMeasure_right
  have h1 := integrable_rpow_abs_sub_of_isCoupling hr (μ.isCoupling_quantileCoupling ν) hμ hν
  have h2 := integrable_rpow_abs_sub_of_isCoupling hr hπ hμ hν
  have hle := TauCeti.lintegral_edist_rpow_quantileCoupling_le hπ hr
  rw [lintegral_edist_rpow_eq_ofReal_integral (by linarith) h1,
    lintegral_edist_rpow_eq_ofReal_integral (by linarith) h2] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z ↦
    Real.rpow_nonneg (abs_nonneg _) r)).mp hle

/-- Bochner `L^r` (`1 ≤ r`) upper bound for the antithetic quantile coupling. -/
theorem integral_rpow_abs_sub_le_antitheticCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 1 ≤ r)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν) :
    (∫ z, |z.1 - z.2| ^ r ∂π) ≤ ∫ z, |z.1 - z.2| ^ r ∂(μ.antitheticCoupling ν) := by
  have _ := hπ.isProbabilityMeasure_right
  have h1 := integrable_rpow_abs_sub_of_isCoupling hr hπ hμ hν
  have h2 := integrable_rpow_abs_sub_of_isCoupling hr (μ.isCoupling_antitheticCoupling ν) hμ hν
  have hle := lintegral_edist_rpow_le_antitheticCoupling hπ hr
  rw [lintegral_edist_rpow_eq_ofReal_integral (by linarith) h1,
    lintegral_edist_rpow_eq_ofReal_integral (by linarith) h2] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z ↦
    Real.rpow_nonneg (abs_nonneg _) r)).mp hle

/-- Interval-integral evaluation of `∫ z, |z.1 - z.2| ^ r ∂(μ.quantileCoupling ν)`. -/
theorem integral_rpow_abs_sub_quantileCoupling (μ ν : Measure ℝ) (r : ℝ) :
    (∫ z, |z.1 - z.2| ^ r ∂(μ.quantileCoupling ν)) =
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| ^ r := by
  have hf : Measurable fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ r :=
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const r
  rw [Measure.quantileCoupling_def, integral_map (by fun_prop) hf.aestronglyMeasurable,
    ← unitUniformMeasure_eq_Ioo, integral_unitUniformMeasure]

/-- Interval-integral evaluation of `∫ z, |z.1 - z.2| ^ r ∂(μ.antitheticCoupling ν)`. -/
theorem integral_rpow_abs_sub_antitheticCoupling (μ ν : Measure ℝ) (r : ℝ) :
    (∫ z, |z.1 - z.2| ^ r ∂(μ.antitheticCoupling ν)) =
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| ^ r := by
  have hf : Measurable fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ r :=
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const r
  rw [Measure.antitheticCoupling_def, integral_map (by fun_prop) hf.aestronglyMeasurable,
    ← unitUniformMeasure_eq_Ioo, integral_unitUniformMeasure]

private lemma rpow_toReal_eq_intervalIntegral {μ ν : Measure ℝ}
    {π : Measure (ℝ × ℝ)} {q : ℝ → ℝ} {ed : ℝ≥0∞} {r : ℝ}
    (hr : 1 ≤ r) (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν)
    (hmap : π = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map fun t ↦ (μ.quantile t, q t))
    (hW : ed ^ r = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖μ.quantile t - q t‖ₑ ^ r) (hqm : Measurable q)
    (hint_eq : (∫ z, |z.1 - z.2| ^ r ∂π) = ∫ u in (0 : ℝ)..1, |μ.quantile u - q u| ^ r) :
    ed.toReal ^ r = ∫ u in (0 : ℝ)..1, |μ.quantile u - q u| ^ r := by
  have hr0 : 0 ≤ r := by linarith
  have hint := integrable_rpow_abs_sub_of_isCoupling hr hπ hμ hν
  have hlint : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖μ.quantile t - q t‖ₑ ^ r) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..1, |μ.quantile u - q u| ^ r) := by
    rw [← hint_eq, ← lintegral_edist_rpow_eq_ofReal_integral hr0 hint, hmap,
      lintegral_map (by fun_prop) ((Measure.measurable_quantile μ).prodMk hqm)]
    exact lintegral_congr fun t ↦ by simp [edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs]
  rw [hlint] at hW
  have hto := congrArg ENNReal.toReal hW
  rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
    at hto

/-- **Real-valued `L^r` (`1 ≤ r`) quantile formula for `W_r^r`**: under `L^r` moment assumptions,
`(TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal ^ r =
  ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| ^ r`. -/
theorem wassersteinDist_rpow_eq_intervalIntegral_quantile_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : ℝ} (hr : 1 ≤ r)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal ^ r =
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| ^ r := by
  have hW := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
    (ENNReal.one_le_ofReal.mpr hr) μ ν
  rw [ENNReal.toReal_ofReal (by linarith)] at hW
  exact rpow_toReal_eq_intervalIntegral hr (μ.isCoupling_quantileCoupling ν) hμ hν
    (Measure.quantileCoupling_def μ ν) hW (Measure.measurable_quantile ν)
    (integral_rpow_abs_sub_quantileCoupling μ ν r)

/-- **Real-valued `L^r` (`1 ≤ r`) quantile formula for `upperWassersteinDist r μ ν ^ r`**: under
`L^r` moment assumptions,
`upperWassersteinDist r μ ν ^ r = ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| ^ r`. -/
theorem upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : ℝ} (hr : 1 ≤ r)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν) :
    upperWassersteinDist r μ ν ^ r =
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| ^ r := by
  have hW := upperWassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_one_sub
    (ENNReal.one_le_ofReal.mpr hr) ENNReal.ofReal_ne_top μ ν
  rw [ENNReal.toReal_ofReal (by linarith)] at hW
  exact rpow_toReal_eq_intervalIntegral hr (μ.isCoupling_antitheticCoupling ν) hμ hν
    (Measure.antitheticCoupling_def μ ν) hW ((Measure.measurable_quantile ν).comp (by fun_prop))
    (integral_rpow_abs_sub_antitheticCoupling μ ν r)

end RearrangementBounds

/-! ### 3. Two-Point Separation Witnesses -/

section Witnesses

/-- Exact value `upperWassersteinEDist 2 μ μ = 1` on `μ = twoPointMeasure 0 1`. -/
theorem upperWassersteinEDist_twoPointMeasure_zero_one :
    upperWassersteinEDist 2 (twoPointMeasure 0 1) (twoPointMeasure 0 1) = 1 := by
  let μ := twoPointMeasure 0 1
  have hμ_supp : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff, show {x : ℝ | x ∉ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ from rfl]
    dsimp only [μ]; rw [twoPointMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc.compl]; norm_num
  have hmem2 : MemLp id (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_id_two_of_ae_mem_Icc hμ_supp
  have hmem2' : MemLp id 2 μ := by simpa only [ENNReal.ofReal_ofNat] using hmem2
  have ha := μ.isCoupling_antitheticCoupling μ
  have hf1 : MemLp Prod.fst 2 (μ.antitheticCoupling μ) :=
    hmem2'.comp_measurePreserving ha.measurePreserving_fst
  have hf2 : MemLp Prod.snd 2 (μ.antitheticCoupling μ) :=
    hmem2'.comp_measurePreserving ha.measurePreserving_snd
  have hx2 : ∫ x, x ^ 2 ∂μ = 1 / 2 := by
    have hhalf : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
    dsimp only [μ]; rw [twoPointMeasure_def, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure hhalf)
        ((integrable_dirac (by simp)).smul_measure hhalf),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul]; norm_num
  have hsq_anti : (∫ z, |z.1 - z.2| ^ (2 : ℝ) ∂(μ.antitheticCoupling μ)) = 1 := by
    have hsub : (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ (2 : ℝ)) =
        fun z ↦ (z.1 ^ 2 - 2 * (z.1 * z.2)) + z.2 ^ 2 := funext fun z ↦ by
      rw [Real.rpow_two, sq_abs]; ring
    have hq1 : (∫ z, z.1 ^ 2 ∂(μ.antitheticCoupling μ)) = ∫ x, x ^ 2 ∂μ := by
      conv_rhs => rw [← ha.fst_eq, Measure.fst]
      exact (integral_map measurable_fst.aemeasurable
        (continuous_pow 2).aestronglyMeasurable).symm
    have hq2 : (∫ z, z.2 ^ 2 ∂(μ.antitheticCoupling μ)) = ∫ y, y ^ 2 ∂μ := by
      conv_rhs => rw [← ha.snd_eq, Measure.snd]
      exact (integral_map measurable_snd.aemeasurable
        (continuous_pow 2).aestronglyMeasurable).symm
    rw [hsub, integral_add (f := fun z : ℝ × ℝ ↦ z.1 ^ 2 - 2 * (z.1 * z.2))
        (g := fun z : ℝ × ℝ ↦ z.2 ^ 2)
        (hf1.integrable_sq.sub ((hf1.integrable_mul hf2).const_mul 2)) hf2.integrable_sq,
      integral_sub (f := fun z : ℝ × ℝ ↦ z.1 ^ 2) (g := fun z : ℝ × ℝ ↦ 2 * (z.1 * z.2))
        hf1.integrable_sq ((hf1.integrable_mul hf2).const_mul 2),
      integral_const_mul, hq1, hq2, hx2, integral_mul_antitheticCoupling,
      integral_mul_antitheticCoupling_twoPointMeasure (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hdist := upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub
    (μ := μ) (ν := μ) (r := 2) (by norm_num) hmem2 hmem2
  rw [← integral_rpow_abs_sub_antitheticCoupling, hsq_anti] at hdist
  have hreal : upperWassersteinDist 2 μ μ = 1 :=
    (sq_eq_one_iff.mp (by simpa [Real.rpow_two] using hdist)).resolve_right
      (by linarith [upperWassersteinDist_nonneg 2 μ μ])
  have hfin : upperWassersteinEDist 2 μ μ ≠ ∞ := by
    rw [upperWassersteinEDist_eq_eLpNorm_quantile_sub_one_sub one_le_two ENNReal.ofNat_ne_top,
      ← eLpNorm_edist_antitheticCoupling]
    have hq_mem := memLp_sub_of_isCoupling ha hmem2 hmem2
    exact ((eLpNorm_congr_eNorm_ae measurable_edist.aestronglyMeasurable
      hq_mem.aestronglyMeasurable (.of_forall fun z ↦ by
        simp [edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs])).trans_lt
      (by simpa only [ENNReal.ofReal_ofNat] using hq_mem.eLpNorm_lt_top)).ne
  rw [← ENNReal.ofReal_toReal hfin,
    show (upperWassersteinEDist 2 μ μ).toReal = 1 by
      simpa [upperWassersteinDist_def, ENNReal.ofReal_ofNat] using hreal,
    ENNReal.ofReal_one]

/-- **Strict separation on `twoPointMeasure 0 1`**:
`0 = TauCeti.wassersteinEDist 2 μ μ < upperWassersteinEDist 2 μ μ`. -/
theorem strict_separation_wasserstein_upperWasserstein_twoPointMeasure :
    0 = TauCeti.wassersteinEDist 2 (twoPointMeasure 0 1) (twoPointMeasure 0 1) ∧
      TauCeti.wassersteinEDist 2 (twoPointMeasure 0 1) (twoPointMeasure 0 1) <
        upperWassersteinEDist 2 (twoPointMeasure 0 1) (twoPointMeasure 0 1) := by
  rw [TauCeti.wassersteinEDist_self, upperWassersteinEDist_twoPointMeasure_zero_one]
  exact ⟨rfl, zero_lt_one⟩

end Witnesses

end ProbabilityTheory

end

end
