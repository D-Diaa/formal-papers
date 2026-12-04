module

public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.UnifTight
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Log-Normal Transition Tail Monotonicity, Sticky Excursion Kernels, and Convex Stopping

This module develops three analytic and probabilistic engines for geometric Brownian motion, sticky
drifted Brownian excursion kernels, and convex optional stopping on positive continuous martingales:

1. **GBM log-normal transition density and tail time-monotonicity**:
   `PaperLib.ProbabilityTheory.gbmTransitionDensity` defines the transition density of
   `TauCeti.Probability.geometricBrownianMotion`, bridges Lebesgue expectations on `(0, ∞)` to
   `ProbabilityTheory.IsPreBrownianReal`
   (`PaperLib.ProbabilityTheory.lintegral_geometricBrownianMotion_eq`), and constructs the explicit
   compact interval `PaperLib.ProbabilityTheory.gbmTailCompact μ σ x T ⊆ (0, ∞)` outside which
   `t ↦ gbmTransitionDensity μ σ t x y` is monotone nondecreasing on `[0, T]`
   (`PaperLib.ProbabilityTheory.monotoneOn_gbmTransitionDensity_of_notMem_gbmTailCompact`,
   `PaperLib.ProbabilityTheory.exists_compact_Ioi_monotoneOn_gbmTransitionDensity`).
2. **Drifted sticky excursion kernel and spatial-tail stickiness antitonicity**:
   `PaperLib.ProbabilityTheory.stickyExcursionKernel` and
   `PaperLib.ProbabilityTheory.stickyDriftedDensity` model the transition density of sticky drifted
   Brownian motion at `0`, recover the exact drifted Gaussian density at `ρ = 0` by improper
   integration over `(0, ∞)` (`PaperLib.ProbabilityTheory.setIntegral_Ioi_stickyExcursionKernel`),
   and prove that `ρ ↦ stickyDriftedDensity ν ρ T w` is antitone on `[0, ∞)` whenever
   `Real.sqrt (3 * T_max + ν ^ 2 * T_max ^ 2) ≤ |w|` and `0 < T ≤ T_max`
   (`PaperLib.ProbabilityTheory.antitoneOn_stickyDriftedDensity`).
3. **Optional-stopping convex expectation monotonicity on `(0, ∞)`**: for any continuous
   `(ℱ, Q)`-martingale `Z : ℝ≥0 → Ω → ℝ` taking values in `(0, ∞)`, any `h : ℝ → ℝ` convex on
   `(0, ∞)`, and any ordered `ℱ`-stopping times `τ₂ ≤ τ₁ ≤ T` on a raw filtration `ℱ`, we prove both
   the unconditional `ℝ≥0∞` Lebesgue integral monotonicity for nonnegative `h`
   (`PaperLib.ProbabilityTheory.lintegral_convex_stopped_mono`) and `L¹(Q)` integrability plus
   Bochner expectation monotonicity `∫ ω, h (Z (τ₂ ω) ω) ∂Q ≤ ∫ ω, h (Z (τ₁ ω) ω) ∂Q` whenever
   `h (Z T ·)` is `Q`-integrable
   (`PaperLib.ProbabilityTheory.integrable_and_integral_convex_stopped_mono`).

## Main declarations

* `PaperLib.ProbabilityTheory.gbmTransitionDensity`, `PaperLib.ProbabilityTheory.gbmTailCompact`,
  `PaperLib.ProbabilityTheory.lintegral_geometricBrownianMotion_eq`,
  `PaperLib.ProbabilityTheory.isCompact_gbmTailCompact`,
  `PaperLib.ProbabilityTheory.gbmTailCompact_subset_Ioi`,
  `PaperLib.ProbabilityTheory.monotoneOn_gbmTransitionDensity_of_notMem_gbmTailCompact`,
  `PaperLib.ProbabilityTheory.exists_compact_Ioi_monotoneOn_gbmTransitionDensity`: GBM transition
  density bridge and explicit tail time-monotonicity.
* `PaperLib.ProbabilityTheory.stickyExcursionKernel`,
  `PaperLib.ProbabilityTheory.stickyDriftedDensity`,
  `PaperLib.ProbabilityTheory.setIntegral_Ioi_stickyExcursionKernel`,
  `PaperLib.ProbabilityTheory.antitoneOn_stickyDriftedDensity`: drifted sticky excursion kernel,
  Gaussian boundary recovery, and stickiness antitonicity in the spatial tail.
* `PaperLib.ProbabilityTheory.lintegral_convex_stopped_mono`,
  `PaperLib.ProbabilityTheory.integrable_and_integral_convex_stopped_mono`: optional-stopping convex
  expectation monotonicity on `(0, ∞)` without filtration usual conditions or pathwise domination.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: GBM transition density and tail time-monotonicity -/

section GBMDensity

/-- Transition probability density of a geometric Brownian motion with drift `μ`, volatility `σ`,
time horizon `t`, initial spot `x`, and target state `y`, extended by `0` outside `t, x, y > 0`. -/
noncomputable def gbmTransitionDensity (μ σ t x y : ℝ) : ℝ :=
  if t ≤ 0 ∨ x ≤ 0 ∨ y ≤ 0 then 0
  else (y * σ * Real.sqrt (2 * Real.pi * t))⁻¹ *
    Real.exp (-(Real.log y - Real.log x - (μ - σ ^ 2 / 2) * t) ^ 2 / (2 * σ ^ 2 * t))

theorem gbmTransitionDensity_def (μ σ t x y : ℝ) :
    gbmTransitionDensity μ σ t x y =
      if t ≤ 0 ∨ x ≤ 0 ∨ y ≤ 0 then 0
      else (y * σ * Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(Real.log y - Real.log x - (μ - σ ^ 2 / 2) * t) ^ 2 / (2 * σ ^ 2 * t)) := by
  rfl

@[simp, grind =]
theorem gbmTransitionDensity_of_time_nonpos {t : ℝ} (ht : t ≤ 0) (μ σ x y : ℝ) :
    gbmTransitionDensity μ σ t x y = 0 := by
  rw [gbmTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ht) h]

@[simp, grind =]
theorem gbmTransitionDensity_of_spot_nonpos {x : ℝ} (hx : x ≤ 0) (μ σ t y : ℝ) :
    gbmTransitionDensity μ σ t x y = 0 := by
  rw [gbmTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inl hx)) h]

@[simp, grind =]
theorem gbmTransitionDensity_of_target_nonpos {y : ℝ} (hy : y ≤ 0) (μ σ t x : ℝ) :
    gbmTransitionDensity μ σ t x y = 0 := by
  rw [gbmTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr hy)) h]

theorem gbmTransitionDensity_of_pos (μ : ℝ) {σ t x y : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    gbmTransitionDensity μ σ t x y =
      (y * σ * Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(Real.log y - Real.log x - (μ - σ ^ 2 / 2) * t) ^ 2 / (2 * σ ^ 2 * t)) := by
  rw [gbmTransitionDensity_def, ite_eq_right_iff.mpr]
  rintro (h | h | h) <;> linarith

theorem gbmTransitionDensity_nonneg (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t x y : ℝ) :
    0 ≤ gbmTransitionDensity μ σ t x y := by
  rw [gbmTransitionDensity_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    rcases h with ⟨ht, _, hy⟩
    positivity

theorem gbmTransitionDensity_eq_logNormalPDFReal (μ : ℝ) {σ t x : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hx : 0 < x) (y : ℝ) :
    gbmTransitionDensity μ σ t x y =
      logNormalPDFReal (Real.log x + (μ - σ ^ 2 / 2) * t) (.mk (σ ^ 2 * t) (by positivity)) y := by
  let v : ℝ≥0 := .mk (σ ^ 2 * t) (by positivity)
  rcases le_or_gt y 0 with hy | hy
  · rw [gbmTransitionDensity_of_target_nonpos hy, logNormalPDFReal_of_nonpos hy]
  · rw [gbmTransitionDensity_of_pos μ ht hx hy, logNormalPDFReal_of_pos hy]
    have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) = σ * Real.sqrt (2 * Real.pi * t) := by
      change Real.sqrt (2 * Real.pi * (σ ^ 2 * t)) = σ * Real.sqrt (2 * Real.pi * t)
      rw [show 2 * Real.pi * (σ ^ 2 * t) = σ ^ 2 * (2 * Real.pi * t) by ring,
        Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
    rw [hsqrt, ← mul_assoc]
    congr 2
    change _ = -(Real.log y - (Real.log x + (μ - σ ^ 2 / 2) * t)) ^ 2 / (2 * (σ ^ 2 * t))
    ring

/-- **Transition-density expectation bridge for `TauCeti.Probability.geometricBrownianMotion`**:
for any pre-Brownian motion `W`, `0 < x`, `0 < σ`, `0 < t`, and measurable `f : ℝ → ℝ≥0∞`,
`∫⁻ ω, f (geometricBrownianMotion x μ σ W t ω) ∂P` equals Lebesgue integration against
`gbmTransitionDensity μ σ t x` over `Ioi 0`. -/
theorem lintegral_geometricBrownianMotion_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {x μ σ : ℝ} (hx : 0 < x) (hσ : 0 < σ)
    {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (geometricBrownianMotion x μ σ W t ω) ∂P =
      ∫⁻ y in Ioi 0, f y * ENNReal.ofReal (gbmTransitionDensity μ σ (t : ℝ) x y) ∂volume := by
  let m : ℝ := Real.log x + (μ - σ ^ 2 / 2) * (t : ℝ)
  let v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ) * t
  have hv : v ≠ 0 := by
    intro h0
    have hvpos : (0 : ℝ) < (v : ℝ) := by
      change 0 < σ ^ 2 * (t : ℝ)
      exact mul_pos (sq_pos_of_pos hσ) (NNReal.coe_pos.mpr ht)
    rw [h0, NNReal.coe_zero] at hvpos
    exact lt_irrefl 0 hvpos
  have hLaw := hW.hasLaw_geometricBrownianMotion hx μ σ t
  change HasLaw (geometricBrownianMotion x μ σ W t) (logNormalMeasure m v) P at hLaw
  calc
    ∫⁻ ω, f (geometricBrownianMotion x μ σ W t ω) ∂P
      = ∫⁻ y, f y ∂(P.map (geometricBrownianMotion x μ σ W t)) :=
        (lintegral_map' hf.aemeasurable hLaw.aemeasurable).symm
    _ = ∫⁻ y, f y ∂(logNormalMeasure m v) := by rw [hLaw.map_eq]
    _ = ∫⁻ y, f y ∂(volume.withDensity (logNormalPDF m v)) := by
        rw [logNormalMeasure_eq_withDensity m hv]
    _ = ∫⁻ y, (logNormalPDF m v * f) y ∂volume :=
        lintegral_withDensity_eq_lintegral_mul volume (measurable_logNormalPDF m v) hf
    _ = ∫⁻ y in Ioi (0 : ℝ), (logNormalPDF m v * f) y ∂volume := by
        have hadd := (lintegral_add_compl (μ := volume) (logNormalPDF m v * f)
          (s := Ioi (0 : ℝ)) measurableSet_Ioi).symm
        have hcompl : ∫⁻ y in (Ioi (0 : ℝ))ᶜ, (logNormalPDF m v * f) y ∂volume = 0 := by
          rw [compl_Ioi]
          refine (setLIntegral_congr_fun measurableSet_Iic fun y (hy : y ≤ 0) ↦ ?_).trans
            lintegral_zero
          simp [Pi.mul_apply, logNormalPDF_of_nonpos hy]
        rw [hadd, hcompl, add_zero]
    _ = ∫⁻ y in Ioi 0, f y * ENNReal.ofReal (gbmTransitionDensity μ σ (t : ℝ) x y) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        have hvt : v = .mk (σ ^ 2 * (t : ℝ)) (by positivity) := by ext; rfl
        rw [Pi.mul_apply, mul_comm, logNormalPDF_eq_ofReal, hvt,
          ← gbmTransitionDensity_eq_logNormalPDFReal μ hσ (NNReal.coe_pos.mpr ht) hx y]

/-- Explicit compact log-neighborhood `gbmTailCompact μ σ x T ⊆ (0, ∞)` outside which the GBM
transition density is monotone nondecreasing in `t ∈ [0, T]`. -/
noncomputable def gbmTailCompact (μ σ x T : ℝ) : Set ℝ :=
  Icc (x * Real.exp (-Real.sqrt (σ ^ 2 * T + (μ - σ ^ 2 / 2) ^ 2 * T ^ 2)))
    (x * Real.exp (Real.sqrt (σ ^ 2 * T + (μ - σ ^ 2 / 2) ^ 2 * T ^ 2)))

theorem gbmTailCompact_def (μ σ x T : ℝ) :
    gbmTailCompact μ σ x T =
      Icc (x * Real.exp (-Real.sqrt (σ ^ 2 * T + (μ - σ ^ 2 / 2) ^ 2 * T ^ 2)))
        (x * Real.exp (Real.sqrt (σ ^ 2 * T + (μ - σ ^ 2 / 2) ^ 2 * T ^ 2))) := by
  rfl

theorem isCompact_gbmTailCompact (μ σ x T : ℝ) : IsCompact (gbmTailCompact μ σ x T) := by
  rw [gbmTailCompact_def]
  exact isCompact_Icc

theorem gbmTailCompact_subset_Ioi (μ σ : ℝ) {x : ℝ} (hx : 0 < x) (T : ℝ) :
    gbmTailCompact μ σ x T ⊆ Ioi 0 := by
  rw [gbmTailCompact_def]
  exact fun _ hy ↦ lt_of_lt_of_le (mul_pos hx (Real.exp_pos _)) hy.1

/-- **GBM tail time-monotonicity**: for `0 < σ`, `0 < x`, `0 < T`, and every target
`y ∈ Ioi 0 \ gbmTailCompact μ σ x T`, `t ↦ gbmTransitionDensity μ σ t x y` is monotone nondecreasing
on `Icc 0 T`. -/
theorem monotoneOn_gbmTransitionDensity_of_notMem_gbmTailCompact
    (μ : ℝ) {σ x T : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hT : 0 < T)
    {y : ℝ} (hy : y ∈ Ioi 0 \ gbmTailCompact μ σ x T) :
    MonotoneOn (fun t ↦ gbmTransitionDensity μ σ t x y) (Icc 0 T) := by
  rcases hy with ⟨hy_pos : 0 < y, hy_not⟩
  let α : ℝ := μ - σ ^ 2 / 2
  let L : ℝ := Real.log y - Real.log x
  let R : ℝ := Real.sqrt (σ ^ 2 * T + α ^ 2 * T ^ 2)
  have hrad_pos : 0 < σ ^ 2 * T + α ^ 2 * T ^ 2 := by positivity
  have hR_sq : R ^ 2 = σ ^ 2 * T + α ^ 2 * T ^ 2 := Real.sq_sqrt hrad_pos.le
  have hL_gt : R ^ 2 < L ^ 2 := by
    have hnot_abs : ¬ |L| ≤ R := fun habs ↦ hy_not <| by
      obtain ⟨h1, h2⟩ := abs_le.mp habs
      refine ⟨?_, ?_⟩
      · have hexp := Real.exp_le_exp.mpr h1
        rw [Real.exp_sub, Real.exp_log hy_pos, Real.exp_log hx, le_div_iff₀ hx, mul_comm] at hexp
        exact hexp
      · have hexp := Real.exp_le_exp.mpr h2
        rw [Real.exp_sub, Real.exp_log hy_pos, Real.exp_log hx, div_le_iff₀ hx, mul_comm] at hexp
        exact hexp
    have hlt_abs : |R| < |L| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact lt_of_not_ge hnot_abs
    exact sq_lt_sq.mpr hlt_abs
  let g : ℝ → ℝ := fun t ↦
    -(1 / 2 : ℝ) * Real.log t - (L ^ 2 / (2 * σ ^ 2)) * t⁻¹ +
      (L * α) / σ ^ 2 - (α ^ 2 / (2 * σ ^ 2)) * t
  have hg_deriv : ∀ t > 0,
      HasDerivAt g ((L ^ 2 - σ ^ 2 * t - α ^ 2 * t ^ 2) / (2 * σ ^ 2 * t ^ 2)) t := fun t ht ↦ by
    have hd1 := (Real.hasDerivAt_log ht.ne').const_mul (-(1 / 2 : ℝ))
    have hd2 := (hasDerivAt_inv ht.ne').const_mul (L ^ 2 / (2 * σ ^ 2))
    have hd3 := hasDerivAt_const t ((L * α) / σ ^ 2)
    have hd4 := (hasDerivAt_id' t).const_mul (α ^ 2 / (2 * σ ^ 2))
    refine (((hd1.sub hd2).add hd3).sub hd4).congr_deriv ?_
    have hσ0 : σ ≠ 0 := hσ.ne'
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    ring
  have hg_mono : MonotoneOn g (Ioc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 T)
      (fun t ht ↦ (hg_deriv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        exact (hg_deriv t ht.1).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [(hg_deriv t ht.1).deriv]
    have h1 : σ ^ 2 * t ≤ σ ^ 2 * T := mul_le_mul_of_nonneg_left ht.2.le (sq_nonneg σ)
    have h2 : α ^ 2 * t ^ 2 ≤ α ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [ht.1]) ht.2.le) (sq_nonneg α)
    exact div_nonneg (by linarith [hR_sq, hL_gt]) (by positivity)
  have hformula : ∀ t > 0, gbmTransitionDensity μ σ t x y =
      (y * σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (g t) := fun t ht ↦ by
    rw [gbmTransitionDensity_of_pos μ ht hx hy_pos]
    have hsqrt_t : Real.sqrt (2 * Real.pi * t) = Real.sqrt (2 * Real.pi) * Real.sqrt t :=
      Real.sqrt_mul (by positivity) t
    have hinv_sqrt : (Real.sqrt t)⁻¹ = Real.exp (-(1 / 2 : ℝ) * Real.log t) := by
      have hsq : Real.sqrt t = Real.exp ((1 / 2 : ℝ) * Real.log t) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
        ring_nf
      rw [hsq, ← Real.exp_neg]
      ring_nf
    rw [hsqrt_t, ← mul_assoc, mul_inv, mul_assoc, hinv_sqrt, ← Real.exp_add]
    congr 2
    dsimp only [g, L, α]
    have hσ0 : σ ≠ 0 := hσ.ne'
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    ring
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
  · rw [gbmTransitionDensity_of_time_nonpos le_rfl]
    exact gbmTransitionDensity_nonneg μ hσ t₂ x y
  · have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le hle
    rw [hformula t₁ ht₁_pos, hformula t₂ ht₂_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hg_mono ⟨ht₁_pos, ht₁.2⟩ ⟨ht₂_pos, ht₂.2⟩ hle)) (by positivity)

/-- Existential form of the GBM tail time-monotonicity theorem. -/
theorem exists_compact_Ioi_monotoneOn_gbmTransitionDensity
    (μ : ℝ) {σ x T : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hT : 0 < T) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioi 0 ∧
      ∀ y ∈ Ioi 0 \ K, MonotoneOn (fun t ↦ gbmTransitionDensity μ σ t x y) (Icc 0 T) :=
  ⟨gbmTailCompact μ σ x T, isCompact_gbmTailCompact μ σ x T,
    gbmTailCompact_subset_Ioi μ σ hx T,
    fun _ hy ↦ monotoneOn_gbmTransitionDensity_of_notMem_gbmTailCompact μ hσ hx hT hy⟩

end GBMDensity

/-! ### Section 2: Drifted sticky excursion kernel and spatial-tail antitonicity -/

section StickyExcursionKernel

/-- Excursion transition kernel of drifted Brownian motion killed/reflected at local time `ℓ` with
drift `ν`, remaining excursion time `v`, and spatial displacement `w`. -/
noncomputable def stickyExcursionKernel (ν v w ℓ : ℝ) : ℝ :=
  if v ≤ 0 ∨ ℓ < 0 then 0
  else Real.exp (ν * w - ν ^ 2 * v / 2) *
    ((|w| + ℓ) / Real.sqrt (2 * Real.pi * v ^ 3)) *
    Real.exp (-(|w| + ℓ) ^ 2 / (2 * v))

theorem stickyExcursionKernel_def (ν v w ℓ : ℝ) :
    stickyExcursionKernel ν v w ℓ =
      if v ≤ 0 ∨ ℓ < 0 then 0
      else Real.exp (ν * w - ν ^ 2 * v / 2) *
        ((|w| + ℓ) / Real.sqrt (2 * Real.pi * v ^ 3)) *
        Real.exp (-(|w| + ℓ) ^ 2 / (2 * v)) := by
  rfl

@[simp, grind =]
theorem stickyExcursionKernel_of_time_nonpos {v : ℝ} (hv : v ≤ 0) (ν w ℓ : ℝ) :
    stickyExcursionKernel ν v w ℓ = 0 := by
  rw [stickyExcursionKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hv) h]

@[simp, grind =]
theorem stickyExcursionKernel_of_lt_zero {ℓ : ℝ} (hℓ : ℓ < 0) (ν v w : ℝ) :
    stickyExcursionKernel ν v w ℓ = 0 := by
  rw [stickyExcursionKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hℓ) h]

theorem stickyExcursionKernel_of_pos (ν : ℝ) {v : ℝ} (hv : 0 < v) (w : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    stickyExcursionKernel ν v w ℓ =
      Real.exp (ν * w - ν ^ 2 * v / 2) *
        ((|w| + ℓ) / Real.sqrt (2 * Real.pi * v ^ 3)) *
        Real.exp (-(|w| + ℓ) ^ 2 / (2 * v)) := by
  rw [stickyExcursionKernel_def, ite_eq_right_iff.mpr]
  rintro (h | h) <;> linarith

theorem stickyExcursionKernel_nonneg (ν v w ℓ : ℝ) : 0 ≤ stickyExcursionKernel ν v w ℓ := by
  rw [stickyExcursionKernel_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    rcases h with ⟨hv, hℓ⟩
    have hwℓ : 0 ≤ |w| + ℓ := add_nonneg (abs_nonneg w) hℓ
    positivity

/-- Transition density outside `{0}` of drifted Brownian motion with stickiness `ρ` at `0` at time
horizon `T`, reducing to the drifted Gaussian density at `ρ = 0`. -/
noncomputable def stickyDriftedDensity (ν ρ T w : ℝ) : ℝ :=
  if ρ = 0 then
    if T ≤ 0 then 0
    else (Real.sqrt (2 * Real.pi * T))⁻¹ * Real.exp (-(w - ν * T) ^ 2 / (2 * T))
  else if ρ < 0 ∨ T ≤ 0 then 0
  else ∫ ℓ in Ioo 0 (T / ρ), stickyExcursionKernel ν (T - ρ * ℓ) w ℓ

theorem stickyDriftedDensity_def (ν ρ T w : ℝ) :
    stickyDriftedDensity ν ρ T w =
      if ρ = 0 then
        if T ≤ 0 then 0
        else (Real.sqrt (2 * Real.pi * T))⁻¹ * Real.exp (-(w - ν * T) ^ 2 / (2 * T))
      else if ρ < 0 ∨ T ≤ 0 then 0
      else ∫ ℓ in Ioo 0 (T / ρ), stickyExcursionKernel ν (T - ρ * ℓ) w ℓ := by
  rfl

@[simp, grind =]
theorem stickyDriftedDensity_zero_of_pos (ν : ℝ) {T : ℝ} (hT : 0 < T) (w : ℝ) :
    stickyDriftedDensity ν 0 T w =
      (Real.sqrt (2 * Real.pi * T))⁻¹ * Real.exp (-(w - ν * T) ^ 2 / (2 * T)) := by
  rw [stickyDriftedDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hT)]

private lemma hasDerivAt_stickyExcursionPrimitive (ν : ℝ) {T : ℝ} (hT : 0 < T) (w ℓ : ℝ) :
    HasDerivAt
      (fun u ↦ -Real.exp (ν * w - ν ^ 2 * T / 2) * (Real.sqrt (2 * Real.pi * T))⁻¹ *
        Real.exp (-(|w| + u) ^ 2 / (2 * T)))
      (Real.exp (ν * w - ν ^ 2 * T / 2) *
        ((|w| + ℓ) / Real.sqrt (2 * Real.pi * T ^ 3)) *
        Real.exp (-(|w| + ℓ) ^ 2 / (2 * T))) ℓ := by
  have hinner : HasDerivAt (fun u ↦ -(|w| + u) ^ 2 / (2 * T)) (-(|w| + ℓ) / T) ℓ := by
    have h1 : HasDerivAt (fun u ↦ |w| + u) 1 ℓ := (hasDerivAt_id' ℓ).const_add |w|
    have h2 : HasDerivAt (fun u ↦ (|w| + u) ^ 2) (2 * (|w| + ℓ)) ℓ := by
      have hp := h1.mul h1
      exact (hp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ sq (|w| + u))).congr_deriv
        (by ring)
    refine (h2.neg.div_const (2 * T)).congr_deriv ?_
    have hT0 : T ≠ 0 := hT.ne'
    field_simp
  have hmul := hinner.exp.const_mul
    (-Real.exp (ν * w - ν ^ 2 * T / 2) * (Real.sqrt (2 * Real.pi * T))⁻¹)
  refine hmul.congr_deriv ?_
  have hsqrt : T * Real.sqrt (2 * Real.pi * T) = Real.sqrt (2 * Real.pi * T ^ 3) := by
    calc
      T * Real.sqrt (2 * Real.pi * T) = Real.sqrt (T ^ 2) * Real.sqrt (2 * Real.pi * T) := by
        rw [Real.sqrt_sq hT.le]
      _ = Real.sqrt (2 * Real.pi * T ^ 3) := by
        rw [← Real.sqrt_mul (sq_nonneg T)]
        congr 1; ring
  have hT0 : T ≠ 0 := hT.ne'
  have hs0 : Real.sqrt (2 * Real.pi * T) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs3 : Real.sqrt (2 * Real.pi * T ^ 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [← hsqrt]
  field_simp

private lemma tendsto_stickyExcursionPrimitive_atTop (ν : ℝ) {T : ℝ} (hT : 0 < T) (w : ℝ) :
    Tendsto
      (fun u ↦ -Real.exp (ν * w - ν ^ 2 * T / 2) * (Real.sqrt (2 * Real.pi * T))⁻¹ *
        Real.exp (-(|w| + u) ^ 2 / (2 * T)))
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun u : ℝ ↦ |w| + u) atTop atTop :=
    tendsto_atTop_add_const_left atTop |w| tendsto_id
  have hsq : Tendsto (fun u : ℝ ↦ (|w| + u) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
  have hdiv : Tendsto (fun u : ℝ ↦ (|w| + u) ^ 2 / (2 * T)) atTop atTop :=
    hsq.atTop_div_const (by positivity)
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(|w| + u) ^ 2 / (2 * T))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)).congr
      fun u ↦ by simp [neg_div]
  simpa using hexp.const_mul (-Real.exp (ν * w - ν ^ 2 * T / 2) * (Real.sqrt (2 * Real.pi * T))⁻¹)

private lemma integrableOn_Ioi_stickyExcursionKernel (ν : ℝ) {T : ℝ} (hT : 0 < T) (w : ℝ) :
    IntegrableOn (stickyExcursionKernel ν T w) (Ioi 0) volume := by
  let g' : ℝ → ℝ := fun ℓ ↦ Real.exp (ν * w - ν ^ 2 * T / 2) *
    ((|w| + ℓ) / Real.sqrt (2 * Real.pi * T ^ 3)) * Real.exp (-(|w| + ℓ) ^ 2 / (2 * T))
  have hint : IntegrableOn g' (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg
      (hasDerivAt_stickyExcursionPrimitive ν hT w 0).continuousAt.continuousWithinAt
      (fun ℓ _ ↦ hasDerivAt_stickyExcursionPrimitive ν hT w ℓ)
      (fun ℓ (hℓ : 0 < ℓ) ↦ by
        have hwℓ : 0 ≤ |w| + ℓ := add_nonneg (abs_nonneg w) hℓ.le
        dsimp only [g']; positivity)
      (tendsto_stickyExcursionPrimitive_atTop ν hT w)
  exact hint.congr_fun (fun ℓ (hℓ : 0 < ℓ) ↦ (stickyExcursionKernel_of_pos ν hT w hℓ.le).symm)
    measurableSet_Ioi

/-- **Boundary Gaussian recovery**: integrating `stickyExcursionKernel ν T w` over `Ioi 0` for
`0 < T` recovers the drifted Gaussian density `stickyDriftedDensity ν 0 T w`. -/
theorem setIntegral_Ioi_stickyExcursionKernel (ν : ℝ) {T : ℝ} (hT : 0 < T) (w : ℝ) :
    ∫ ℓ in Ioi 0, stickyExcursionKernel ν T w ℓ = stickyDriftedDensity ν 0 T w := by
  let g' : ℝ → ℝ := fun ℓ ↦ Real.exp (ν * w - ν ^ 2 * T / 2) *
    ((|w| + ℓ) / Real.sqrt (2 * Real.pi * T ^ 3)) * Real.exp (-(|w| + ℓ) ^ 2 / (2 * T))
  have heq : ∫ ℓ in Ioi 0, stickyExcursionKernel ν T w ℓ = ∫ ℓ in Ioi 0, g' ℓ :=
    setIntegral_congr_fun measurableSet_Ioi fun ℓ (hℓ : 0 < ℓ) ↦
      stickyExcursionKernel_of_pos ν hT w hℓ.le
  rw [heq, integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_stickyExcursionPrimitive ν hT w 0).continuousAt.continuousWithinAt
    (fun ℓ _ ↦ hasDerivAt_stickyExcursionPrimitive ν hT w ℓ)
    (fun ℓ (hℓ : 0 < ℓ) ↦ by
      have hwℓ : 0 ≤ |w| + ℓ := add_nonneg (abs_nonneg w) hℓ.le
      positivity)
    (tendsto_stickyExcursionPrimitive_atTop ν hT w),
    stickyDriftedDensity_zero_of_pos ν hT w]
  rw [add_zero, sq_abs, zero_sub, neg_mul, neg_mul, neg_neg, mul_comm (Real.exp _), mul_assoc,
    ← Real.exp_add]
  congr 2
  have hT0 : T ≠ 0 := hT.ne'
  field_simp
  ring

private lemma monotoneOn_stickyExcursionKernel_time (ν : ℝ) {T_max w ℓ : ℝ}
    (hTmax : 0 < T_max) (hw : Real.sqrt (3 * T_max + ν ^ 2 * T_max ^ 2) ≤ |w|) (hℓ : 0 ≤ ℓ) :
    MonotoneOn (fun v ↦ stickyExcursionKernel ν v w ℓ) (Iic T_max) := by
  let A : ℝ := |w| + ℓ
  have hrad_pos : 0 < 3 * T_max + ν ^ 2 * T_max ^ 2 := by positivity
  have hw_sq : 3 * T_max + ν ^ 2 * T_max ^ 2 ≤ A ^ 2 := by
    have hle_abs : |Real.sqrt (3 * T_max + ν ^ 2 * T_max ^ 2)| ≤ |A| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (add_nonneg (abs_nonneg w) hℓ)]
      exact hw.trans (le_add_of_nonneg_right hℓ)
    have hsq := sq_le_sq.mpr hle_abs
    rwa [Real.sq_sqrt hrad_pos.le] at hsq
  let h : ℝ → ℝ := fun v ↦
    -(3 / 2 : ℝ) * Real.log v - (ν ^ 2 / 2) * v - (A ^ 2 / 2) * v⁻¹
  have hh_deriv : ∀ v > 0,
      HasDerivAt h ((A ^ 2 - 3 * v - ν ^ 2 * v ^ 2) / (2 * v ^ 2)) v := fun v hv ↦ by
    have hd1 := (Real.hasDerivAt_log hv.ne').const_mul (-(3 / 2 : ℝ))
    have hd2 := (hasDerivAt_id' v).const_mul (ν ^ 2 / 2)
    have hd3 := (hasDerivAt_inv hv.ne').const_mul (A ^ 2 / 2)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    have hv0 : v ≠ 0 := hv.ne'
    field_simp
    ring
  have hh_mono : MonotoneOn h (Ioc 0 T_max) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 T_max)
      (fun v hv ↦ (hh_deriv v hv.1).continuousAt.continuousWithinAt)
      (fun v hv ↦ by
        rw [interior_Ioc] at hv
        exact (hh_deriv v hv.1).differentiableAt.differentiableWithinAt)
      fun v hv ↦ ?_
    rw [interior_Ioc] at hv
    rw [(hh_deriv v hv.1).deriv]
    have h1 : 3 * v ≤ 3 * T_max := by linarith [hv.2]
    have h2 : ν ^ 2 * v ^ 2 ≤ ν ^ 2 * T_max ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hv.1]) hv.2.le) (sq_nonneg ν)
    exact div_nonneg (by linarith [hw_sq]) (by positivity)
  have hformula : ∀ v > 0, stickyExcursionKernel ν v w ℓ =
      (Real.exp (ν * w) * A / Real.sqrt (2 * Real.pi)) * Real.exp (h v) := fun v hv ↦ by
    rw [stickyExcursionKernel_of_pos ν hv w hℓ]
    have hsqrt_v : Real.sqrt (2 * Real.pi * v ^ 3) =
        Real.sqrt (2 * Real.pi) * Real.exp ((3 / 2 : ℝ) * Real.log v) := by
      rw [Real.sqrt_mul (by positivity)]
      congr 1
      have hv3 : v ^ 3 = (Real.exp ((3 / 2 : ℝ) * Real.log v)) ^ 2 := by
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((3 / 2 : ℝ) * Real.log v) =
          Real.log (v ^ 3) by rw [Real.log_pow]; push_cast; ring, Real.exp_log (pow_pos hv 3)]
      rw [hv3, Real.sqrt_sq (Real.exp_pos _).le]
    have h_inv_exp : (Real.exp ((3 / 2 : ℝ) * Real.log v))⁻¹ =
        Real.exp (-(3 / 2 : ℝ) * Real.log v) := by
      rw [← Real.exp_neg]; ring_nf
    rw [hsqrt_v]
    change Real.exp (ν * w - ν ^ 2 * v / 2) *
        (A / (Real.sqrt (2 * Real.pi) * Real.exp ((3 / 2 : ℝ) * Real.log v))) *
        Real.exp (-A ^ 2 / (2 * v)) = _
    rw [div_mul_eq_div_div, div_eq_mul_inv (A / _), h_inv_exp]
    have hexp_split : Real.exp (ν * w - ν ^ 2 * v / 2) =
        Real.exp (ν * w) * Real.exp (-(ν ^ 2 / 2) * v) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_comb : Real.exp (-(ν ^ 2 / 2) * v) * Real.exp (-(3 / 2 : ℝ) * Real.log v) *
        Real.exp (-A ^ 2 / (2 * v)) = Real.exp (h v) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [h]
      have hv0 : v ≠ 0 := hv.ne'
      field_simp
      ring
    rw [hexp_split, ← h_comb]
    ring
  intro v₁ hv₁ v₂ hv₂ hle
  dsimp only
  rcases le_or_gt v₁ 0 with hv₁_np | hv₁_pos
  · rw [stickyExcursionKernel_of_time_nonpos hv₁_np]
    exact stickyExcursionKernel_nonneg ν v₂ w ℓ
  · have hv₂_pos : 0 < v₂ := hv₁_pos.trans_le hle
    rw [hformula v₁ hv₁_pos, hformula v₂ hv₂_pos]
    have hA_nn : 0 ≤ A := add_nonneg (abs_nonneg w) hℓ
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hh_mono ⟨hv₁_pos, hv₁⟩ ⟨hv₂_pos, hv₂⟩ hle)) (by positivity)

private lemma measurable_stickyExcursionKernel_line (ν ρ T w : ℝ) :
    Measurable (fun ℓ : ℝ ↦ stickyExcursionKernel ν (T - ρ * ℓ) w ℓ) := by
  have hm_set : MeasurableSet {ℓ : ℝ | T - ρ * ℓ ≤ 0 ∨ ℓ < 0} :=
    (measurableSet_Iic.preimage (measurable_const.sub (measurable_const.mul measurable_id))).union
      measurableSet_Iio
  refine Measurable.ite hm_set measurable_const ?_
  fun_prop

/-- **Spatial-tail stickiness antitonicity**: for `0 < T ≤ T_max` and
`Real.sqrt (3 * T_max + ν ^ 2 * T_max ^ 2) ≤ |w|`, `ρ ↦ stickyDriftedDensity ν ρ T w` is antitone
on `Ici 0`. -/
theorem antitoneOn_stickyDriftedDensity (ν : ℝ) {T T_max w : ℝ}
    (hT : 0 < T) (hT_le : T ≤ T_max)
    (hw : Real.sqrt (3 * T_max + ν ^ 2 * T_max ^ 2) ≤ |w|) :
    AntitoneOn (fun ρ ↦ stickyDriftedDensity ν ρ T w) (Ici 0) := by
  have hTmax : 0 < T_max := hT.trans_le hT_le
  have hint : ∀ ρ ≥ 0, IntegrableOn (fun ℓ ↦ stickyExcursionKernel ν (T - ρ * ℓ) w ℓ)
      (Ioi 0) volume := fun ρ hρ ↦ by
    refine (integrableOn_Ioi_stickyExcursionKernel ν hT w).mono'
      (measurable_stickyExcursionKernel_line ν ρ T w).aestronglyMeasurable.restrict ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with ℓ (hℓ : 0 < ℓ)
    rw [Real.norm_of_nonneg (stickyExcursionKernel_nonneg _ _ _ _)]
    exact monotoneOn_stickyExcursionKernel_time ν hTmax hw hℓ.le
      (by nlinarith : T - ρ * ℓ ≤ T_max) hT_le (by nlinarith)
  have hrep : ∀ ρ ≥ 0, stickyDriftedDensity ν ρ T w =
      ∫ ℓ in Ioi 0, stickyExcursionKernel ν (T - ρ * ℓ) w ℓ := fun ρ hρ ↦ by
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · simp only [zero_mul, sub_zero]
      exact (setIntegral_Ioi_stickyExcursionKernel ν hT w).symm
    · rw [stickyDriftedDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hρ_pos.ne',
        ite_eq_right_iff.mpr (by rintro (h | h) <;> linarith)]
      have hTρ : 0 < T / ρ := div_pos hT hρ_pos
      have hsplit : Ioi (0 : ℝ) = Ioo 0 (T / ρ) ∪ Ici (T / ρ) := by
        ext ℓ
        simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
        exact ⟨fun h0 ↦ (lt_or_ge ℓ (T / ρ)).imp (fun hlt ↦ ⟨h0, hlt⟩) id,
          fun h ↦ h.elim And.left hTρ.trans_le⟩
      have hdisj : Disjoint (Ioo 0 (T / ρ)) (Ici (T / ρ)) :=
        disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
      have hzero : ∫ ℓ in Ici (T / ρ), stickyExcursionKernel ν (T - ρ * ℓ) w ℓ = 0 := by
        refine (setIntegral_congr_fun measurableSet_Ici (g := fun _ ↦ (0 : ℝ))
          fun ℓ (hℓ : T / ρ ≤ ℓ) ↦ ?_).trans (by simp)
        have hm := (div_le_iff₀ hρ_pos).mp hℓ
        exact stickyExcursionKernel_of_time_nonpos (by linarith) ν w ℓ
      rw [hsplit, setIntegral_union hdisj measurableSet_Ici
        ((hint ρ hρ).mono_set Ioo_subset_Ioi_self)
        ((hint ρ hρ).mono_set (Ici_subset_Ioi.mpr hTρ)), hzero, add_zero]
  intro ρ₁ (hρ₁ : 0 ≤ ρ₁) ρ₂ (hρ₂ : 0 ≤ ρ₂) hle
  dsimp only
  rw [hrep ρ₁ hρ₁, hrep ρ₂ hρ₂]
  exact setIntegral_mono_on (hint ρ₂ hρ₂) (hint ρ₁ hρ₁) measurableSet_Ioi fun ℓ (hℓ : 0 < ℓ) ↦
    monotoneOn_stickyExcursionKernel_time ν hTmax hw hℓ.le
      (by nlinarith : T - ρ₂ * ℓ ≤ T_max) (by nlinarith : T - ρ₁ * ℓ ≤ T_max) (by nlinarith)

end StickyExcursionKernel

/-! ### Section 3: Optional-stopping convex expectation monotonicity on `(0, ∞)` -/

section ConvexStopping

private lemma eLpNorm_one_le_of_linear_growth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbd : ∀ ω, |Y ω| ≤ C * |X ω| + D) :
    eLpNorm Y 1 μ ≤ ENNReal.ofReal C * eLpNorm X 1 μ + ENNReal.ofReal D * μ univ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hY, eLpNorm_one_eq_lintegral_eNorm hX]
  calc
    ∫⁻ ω, ‖Y ω‖ₑ ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal C * ‖X ω‖ₑ + ENNReal.ofReal D) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs (Y ω), Real.eNorm_eq_ofReal_abs (X ω),
          ← ENNReal.ofReal_mul hC,
          ← ENNReal.ofReal_add (mul_nonneg hC (abs_nonneg _)) hD]
        exact ENNReal.ofReal_le_ofReal (hbd ω)
    _ = ∫⁻ ω, ENNReal.ofReal C * ‖X ω‖ₑ ∂μ + ∫⁻ _, ENNReal.ofReal D ∂μ :=
        lintegral_add_right _ measurable_const
    _ = ENNReal.ofReal C * ∫⁻ ω, ‖X ω‖ₑ ∂μ + ENNReal.ofReal D * μ univ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]

private lemma uniformIntegrable_of_linear_growth {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsFiniteMeasure Q] {X Y : ℕ → Ω → ℝ}
    (hX : UniformIntegrable X 1 Q)
    (hX_meas : ∀ n, AEStronglyMeasurable (X n) Q)
    (hY_meas : ∀ n, AEStronglyMeasurable (Y n) Q)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbd : ∀ n ω, |Y n ω| ≤ C * |X n ω| + D) :
    UniformIntegrable Y 1 Q := by
  obtain ⟨hX_ui, hX_bdd⟩ := hX
  have hUI_Y : UnifIntegrable Y 1 Q := by
    refine unifIntegrable_iff.mpr fun ε hε ↦ ?_
    let c1 : ℝ≥0∞ := ENNReal.ofReal C + 1
    let d1 : ℝ≥0∞ := ENNReal.ofReal D + 1
    have hc1_ne : c1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
    have hd1_ne : d1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
    have hε1 : 0 < (ε / 2) / c1 := ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' hc1_ne
    have hε2 : 0 < (ε / 2) / d1 := ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' hd1_ne
    obtain ⟨δ₁, hδ₁, hb₁⟩ := unifIntegrable_iff.mp hX_ui ((ε / 2) / c1) hε1
    refine ⟨min δ₁ ((ε / 2) / d1), lt_min hδ₁ hε2, fun n s hs ↦ ?_⟩
    have hs1 : Q s ≤ δ₁ := hs.trans (min_le_left _ _)
    have hs2 : Q s ≤ (ε / 2) / d1 := hs.trans (min_le_right _ _)
    have hdom := eLpNorm_one_le_of_linear_growth (Q.restrict s)
      (hX_meas n).restrict (hY_meas n).restrict hC hD (hbd n)
    rw [Measure.restrict_apply_univ] at hdom
    calc
      eLpNorm (Y n) 1 (Q.restrict s)
        ≤ ENNReal.ofReal C * eLpNorm (X n) 1 (Q.restrict s) + ENNReal.ofReal D * Q s := hdom
      _ ≤ c1 * ((ε / 2) / c1) + d1 * ((ε / 2) / d1) := by
          gcongr
          · exact le_add_of_nonneg_right zero_le_one
          · exact hb₁ n s hs1
          · exact le_add_of_nonneg_right zero_le_one
      _ ≤ ε / 2 + ε / 2 := add_le_add ENNReal.mul_div_le ENNReal.mul_div_le
      _ = ε := ENNReal.add_halves ε
  let K : ℝ≥0∞ := ENNReal.ofReal C * (⨆ n, eLpNorm (X n) 1 Q) + ENNReal.ofReal D * Q univ
  have hK_lt : K < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX_bdd,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Q univ)⟩
  refine ⟨hUI_Y, (iSup_le fun n ↦ ?_).trans_lt hK_lt⟩
  refine (eLpNorm_one_le_of_linear_growth Q (hX_meas n) (hY_meas n) hC hD (hbd n)).trans ?_
  dsimp only [K]
  gcongr
  exact le_iSup (fun i ↦ eLpNorm (X i) 1 Q) n

private lemma tendsto_integral_of_eLpNorm_one_sub {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Integrable (f n) Q) (hg : Integrable g Q)
    (hlp : Tendsto (fun n ↦ eLpNorm (f n - g) 1 Q) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, f n ω ∂Q) atTop (𝓝 (∫ ω, g ω ∂Q)) := by
  have hreal : Tendsto (fun n ↦ (eLpNorm (f n - g) 1 Q).toReal) atTop (𝓝 0) :=
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlp).congr fun _ ↦ rfl
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hreal
  rw [← integral_sub (hf n) hg]
  calc
    ‖∫ ω, (f n ω - g ω) ∂Q‖ ≤ ∫ ω, ‖(f n - g) ω‖ ∂Q := norm_integral_le_integral_norm _
    _ = (eLpNorm (f n - g) 1 Q).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm ((hf n).sub hg).aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm ((hf n).sub hg),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

private lemma tendsto_stopped_dyadic_linear_growth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q]
    {Z : ℝ≥0 → Ω → ℝ} (hZ_mart : Martingale Z ℱ Q) (hZ_cont : ∀ ω, Continuous (Z · ω))
    {T : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (hb : ∀ ω, τ ω ≤ T)
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hg_bd : ∀ x, |g x| ≤ C * |x| + D) :
    Integrable (fun ω ↦ g (Z (τ ω) ω)) Q ∧
      Tendsto
        (fun n ↦ ∫ ω, g (stoppedValue Z
          (fun ω' ↦ min (dyadicCeilTime n (τ ω')) (T : WithTop ℝ≥0)) ω) ∂Q)
        atTop (𝓝 (∫ ω, g (Z (τ ω) ω) ∂Q)) := by
  let σn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  have hσn_st : ∀ n, IsStoppingTime ℱ (σn n) := fun n ↦
    (hτ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσn_cnt : ∀ n, (range (σn n)).Countable := fun n ↦
    (countable_range_dyadicCeilTime _ n).range_min ((countable_singleton _).mono range_const_subset)
  have hσn_le : ∀ n ω, σn n ω ≤ T := fun _ _ ↦ min_le_right _ _
  have hint_Z : ∀ n, Integrable (stoppedValue Z (σn n)) Q := fun n ↦
    hZ_mart.integrable_stoppedValue_of_countable_range (hσn_st n) (hσn_cnt n) (hσn_le n)
  have hce : ∀ n, stoppedValue Z (σn n) =ᵐ[Q] Q[Z T | (hσn_st n).measurableSpace] := fun n ↦
    hZ_mart.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσn_st n) (hσn_le n) (hσn_cnt n)
  have hUI_Z : UniformIntegrable (fun n ↦ stoppedValue Z (σn n)) 1 Q :=
    ((hZ_mart.integrable T).uniformIntegrable_condExp
      (fun n ↦ (hσn_st n).measurableSpace_le)).ae_eq (fun n ↦ (hce n).symm)
  have hlim_Z : ∀ ω, Tendsto (fun n ↦ stoppedValue Z (σn n) ω) atTop (𝓝 (Z (τ ω) ω)) := fun ω ↦ by
    have hc := tendsto_stoppedProcess_dyadicCeilTime Z (fun ω' ↦ (τ ω' : WithTop ℝ≥0)) T ω
      (hZ_cont ω).continuousAt.continuousWithinAt
    have hval : stoppedProcess Z (fun ω' ↦ (τ ω' : WithTop ℝ≥0)) T ω = Z (τ ω) ω := by
      rw [stoppedProcess_eq_stoppedValue_apply]
      have hmin : min (T : WithTop ℝ≥0) (τ ω : WithTop ℝ≥0) = (τ ω : WithTop ℝ≥0) :=
        min_eq_right (WithTop.coe_le_coe.mpr (hb ω))
      exact stoppedValue_of_eq (τ := fun ω' ↦ min (T : WithTop ℝ≥0) (τ ω' : WithTop ℝ≥0)) hmin
    rw [hval] at hc
    exact hc.congr fun n ↦ by simp only [stoppedProcess_eq_stoppedValue_apply, min_comm, σn]
  let Y : ℕ → Ω → ℝ := fun n ω ↦ g (stoppedValue Z (σn n) ω)
  have hY_meas : ∀ n, AEStronglyMeasurable (Y n) Q := fun n ↦
    hg_cont.comp_aestronglyMeasurable (hint_Z n).aestronglyMeasurable
  have hUI_Y : UniformIntegrable Y 1 Q :=
    uniformIntegrable_of_linear_growth hUI_Z (fun n ↦ (hint_Z n).aestronglyMeasurable) hY_meas
      hC hD fun n ω ↦ hg_bd (stoppedValue Z (σn n) ω)
  have hlim_Y : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (g (Z (τ ω) ω))) :=
    Eventually.of_forall fun ω ↦ (hg_cont.tendsto _).comp (hlim_Z ω)
  have hint_lim : Integrable (fun ω ↦ g (Z (τ ω) ω)) Q :=
    hUI_Y.integrable_of_ae_tendsto hlim_Y
  have hint_Y : ∀ n, Integrable (Y n) Q := fun n ↦
    (((hint_Z n).norm.const_mul C).add (integrable_const D)).mono' (hY_meas n)
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Y, Pi.add_apply]
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact hg_bd _)
  have hlp := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hY_meas
    (memLp_one_iff_integrable.mpr hint_lim) hUI_Y.1 hlim_Y
  exact ⟨hint_lim, tendsto_integral_of_eLpNorm_one_sub hint_Y hint_lim hlp⟩

private lemma integral_convex_linear_growth_stopped_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Z : ℝ≥0 → Ω → ℝ} (hZ_mart : Martingale Z ℱ Q) (hZ_cont : ∀ ω, Continuous (Z · ω))
    {T : ℝ≥0} {τ₁ τ₂ : Ω → ℝ≥0}
    (hτ₁ : IsStoppingTime ℱ (fun ω ↦ (τ₁ ω : WithTop ℝ≥0)))
    (hτ₂ : IsStoppingTime ℱ (fun ω ↦ (τ₂ ω : WithTop ℝ≥0)))
    (h_ord : ∀ ω, τ₂ ω ≤ τ₁ ω ∧ τ₁ ω ≤ T)
    {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hg_bd : ∀ x, |g x| ≤ C * |x| + D) :
    ∫ ω, g (Z (τ₂ ω) ω) ∂Q ≤ ∫ ω, g (Z (τ₁ ω) ω) ∂Q := by
  let σ₁ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (τ₁ ω)) (T : WithTop ℝ≥0)
  let σ₂ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (τ₂ ω)) (T : WithTop ℝ≥0)
  have hσ₁_st : ∀ n, IsStoppingTime ℱ (σ₁ n) := fun n ↦
    (hτ₁.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσ₂_st : ∀ n, IsStoppingTime ℱ (σ₂ n) := fun n ↦
    (hτ₂.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσ₁_cnt : ∀ n, (range (σ₁ n)).Countable := fun n ↦
    (countable_range_dyadicCeilTime _ n).range_min ((countable_singleton _).mono range_const_subset)
  have hσ₂_cnt : ∀ n, (range (σ₂ n)).Countable := fun n ↦
    (countable_range_dyadicCeilTime _ n).range_min ((countable_singleton _).mono range_const_subset)
  have hstep : ∀ n, ∫ ω, g (stoppedValue Z (σ₂ n) ω) ∂Q ≤
      ∫ ω, g (stoppedValue Z (σ₁ n) ω) ∂Q := fun n ↦ by
    have hmin_eq : (fun ω ↦ min (σ₂ n ω) (σ₁ n ω)) = σ₂ n := by
      ext ω
      exact min_eq_left (min_le_min_right _ (monotone_dyadicCeilTime n
        (WithTop.coe_le_coe.mpr (h_ord ω).1)))
    have hce := hZ_mart.stoppedValue_min_ae_eq_condExp_of_countable_range
      (hσ₁_st n) (hσ₂_st n) (hσ₁_cnt n) (hσ₂_cnt n) (fun _ ↦ min_le_right _ _)
    rw [hmin_eq] at hce
    have hint_Z₁ := hZ_mart.integrable_stoppedValue_of_countable_range
      (hσ₁_st n) (hσ₁_cnt n) (fun _ ↦ min_le_right _ _)
    have hint_Z₂ := hZ_mart.integrable_stoppedValue_of_countable_range
      (hσ₂_st n) (hσ₂_cnt n) (fun _ ↦ min_le_right _ _)
    have hint_g₁ : Integrable (g ∘ stoppedValue Z (σ₁ n)) Q := by
      refine ((hint_Z₁.norm.const_mul C).add (integrable_const D)).mono'
        (hg_cont.comp_aestronglyMeasurable hint_Z₁.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply, Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hg_bd _
    have hint_g₂ : Integrable (g ∘ stoppedValue Z (σ₂ n)) Q := by
      refine ((hint_Z₂.norm.const_mul C).add (integrable_const D)).mono'
        (hg_cont.comp_aestronglyMeasurable hint_Z₂.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply, Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hg_bd _
    have hj := hg_conv.map_condExp_le_univ (hσ₂_st n).measurableSpace_le
      hg_cont.lowerSemicontinuous hint_Z₁ hint_g₁
    have hae : (g ∘ stoppedValue Z (σ₂ n)) ≤ᵐ[Q]
        Q[g ∘ stoppedValue Z (σ₁ n) | (hσ₂_st n).measurableSpace] := by
      filter_upwards [hce, hj] with ω hce_ω hj_ω
      dsimp only [Function.comp_apply] at hj_ω ⊢
      rwa [hce_ω]
    calc
      ∫ ω, g (stoppedValue Z (σ₂ n) ω) ∂Q
        ≤ ∫ ω, Q[g ∘ stoppedValue Z (σ₁ n) | (hσ₂_st n).measurableSpace] ω ∂Q :=
          integral_mono_ae hint_g₂ integrable_condExp hae
      _ = ∫ ω, g (stoppedValue Z (σ₁ n) ω) ∂Q := integral_condExp (hσ₂_st n).measurableSpace_le
  have ht₁ := (tendsto_stopped_dyadic_linear_growth hZ_mart hZ_cont hτ₁
    (fun ω ↦ (h_ord ω).2) hg_cont hC hD hg_bd).2
  have ht₂ := (tendsto_stopped_dyadic_linear_growth hZ_mart hZ_cont hτ₂
    (fun ω ↦ (h_ord ω).1.trans (h_ord ω).2) hg_cont hC hD hg_bd).2
  exact le_of_tendsto_of_tendsto ht₂ ht₁ (Eventually.of_forall hstep)

private lemma supporting_affine_le_of_convexOn_Ioi {h : ℝ → ℝ} (hh : ConvexOn ℝ (Ioi 0) h)
    {q y : ℝ} (hq : 0 < q) (hy : 0 < y) :
    h q + derivWithin h (Ioi q) q * (y - q) ≤ h y := by
  have hq_int : q ∈ interior (Ioi (0 : ℝ)) := by rw [isOpen_Ioi.interior_eq]; exact hq
  rcases lt_trichotomy y q with hyq | rfl | hqy
  · have hsl := (hh.slope_le_leftDeriv_of_mem_interior hy hq_int hyq).trans
      (hh.leftDeriv_le_rightDeriv_of_mem_interior hq_int)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyq)] at hsl
    linarith
  · simp
  · have hsl := hh.rightDeriv_le_slope_of_mem_interior hq_int hy hqy
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hqy)] at hsl
    linarith

private lemma exists_monotone_convex_linear_growth_approx {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Ioi 0) h) (hh_nn : ∀ x > 0, 0 ≤ h x) :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ k, ConvexOn ℝ univ (g k)) ∧
      (∀ k, Continuous (g k)) ∧
      (∀ k x, 0 ≤ g k x) ∧
      (∀ k, ∃ C ≥ 0, ∃ D ≥ 0, ∀ x, |g k x| ≤ C * |x| + D) ∧
      (∀ x, Monotone (fun k ↦ g k x)) ∧
      (∀ x > 0, ∀ k, g k x ≤ h x) ∧
      ∀ x > 0, Tendsto (fun k ↦ g k x) atTop (𝓝 (h x)) := by
  have : Nonempty {q : ℚ // 0 < q} := ⟨⟨1, zero_lt_one⟩⟩
  obtain ⟨q_enum, hq_surj⟩ := exists_surjective_nat {q : ℚ // 0 < q}
  let q : ℕ → ℝ := fun i ↦ ((q_enum i : ℚ) : ℝ)
  have hq_pos : ∀ i, 0 < q i := fun i ↦ Rat.cast_pos.mpr (q_enum i).2
  let m : ℕ → ℝ := fun i ↦ derivWithin h (Ioi (q i)) (q i)
  let a : ℕ → ℝ → ℝ := fun i x ↦ max (h (q i) + m i * (x - q i)) 0
  let g : ℕ → ℝ → ℝ := Nat.rec (a 0) fun k gk x ↦ max (gk x) (a (k + 1) x)
  have ha_conv : ∀ i, ConvexOn ℝ univ (a i) := fun i ↦ by
    have haff : ConvexOn ℝ univ (fun x ↦ h (q i) + m i * (x - q i)) := by
      have hlin : ConvexOn ℝ univ (fun x ↦ m i * x) :=
        (LinearMap.mulLeft ℝ (m i)).convexOn convex_univ
      exact (hlin.add_const (h (q i) - m i * q i)).congr fun x _ ↦ by
        dsimp only [Pi.add_apply]; ring
    exact haff.sup (convexOn_const 0 convex_univ)
  have ha_cont : ∀ i, Continuous (a i) := fun i ↦
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).max
      continuous_const
  have ha_bd : ∀ i, ∃ C ≥ 0, ∃ D ≥ 0, ∀ x, |a i x| ≤ C * |x| + D := fun i ↦ by
    refine ⟨|m i|, abs_nonneg _, |h (q i)| + |m i| * |q i|, by positivity, fun x ↦ ?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    calc
      h (q i) + m i * (x - q i) ≤ |h (q i) + m i * (x - q i)| := le_abs_self _
      _ = |(h (q i) - m i * q i) + m i * x| := by congr 1; ring
      _ ≤ |h (q i) - m i * q i| + |m i * x| := abs_add_le _ _
      _ ≤ (|h (q i)| + |m i * q i|) + |m i| * |x| := by
          gcongr
          · exact abs_sub _ _
          · exact (abs_mul _ _).le
      _ = |m i| * |x| + (|h (q i)| + |m i| * |q i|) := by rw [abs_mul]; ring
  have hg_conv : ∀ k, ConvexOn ℝ univ (g k) := fun k ↦ by
    induction k with
    | zero => exact ha_conv 0
    | succ k ih => exact ih.sup (ha_conv (k + 1))
  have hg_cont : ∀ k, Continuous (g k) := fun k ↦ by
    induction k with
    | zero => exact ha_cont 0
    | succ k ih => exact ih.max (ha_cont (k + 1))
  have hg_nn : ∀ k x, 0 ≤ g k x := fun k x ↦ by
    induction k with
    | zero => exact le_max_right _ _
    | succ k ih => exact ih.trans (le_max_left _ _)
  have hg_bd : ∀ k, ∃ C ≥ 0, ∃ D ≥ 0, ∀ x, |g k x| ≤ C * |x| + D := fun k ↦ by
    induction k with
    | zero => exact ha_bd 0
    | succ k ih =>
      rcases ih with ⟨C₁, hC₁, D₁, hD₁, hb₁⟩
      rcases ha_bd (k + 1) with ⟨C₂, hC₂, D₂, hD₂, hb₂⟩
      refine ⟨C₁ + C₂, by positivity, D₁ + D₂, by positivity, fun x ↦ ?_⟩
      rw [abs_of_nonneg (hg_nn (k + 1) x)]
      change max (g k x) (a (k + 1) x) ≤ (C₁ + C₂) * |x| + (D₁ + D₂)
      refine max_le ?_ ?_
      · have h1 := hb₁ x; rw [abs_of_nonneg (hg_nn k x)] at h1; nlinarith [abs_nonneg x]
      · have h2 := hb₂ x; rw [abs_of_nonneg (le_max_right _ _)] at h2; nlinarith [abs_nonneg x]
  have hg_mono : ∀ x, Monotone (fun k ↦ g k x) := fun x ↦
    monotone_nat_of_le_succ fun k ↦ le_max_left (g k x) (a (k + 1) x)
  have ha_le_g : ∀ i k x, i ≤ k → a i x ≤ g k x := fun i k x hik ↦ by
    induction k with
    | zero => rw [Nat.le_zero.mp hik]; exact le_rfl
    | succ k ih =>
      rcases Nat.of_le_succ hik with hle | rfl
      · exact (ih hle).trans (le_max_left _ _)
      · exact le_max_right _ _
  have hg_le : ∀ x > 0, ∀ k, g k x ≤ h x := fun x hx k ↦ by
    induction k with
    | zero =>
      exact max_le (supporting_affine_le_of_convexOn_Ioi hh_conv (hq_pos 0) hx) (hh_nn x hx)
    | succ k ih =>
      exact max_le ih
        (max_le (supporting_affine_le_of_convexOn_Ioi hh_conv (hq_pos (k + 1)) hx) (hh_nn x hx))
  have hg_tend : ∀ x > 0, Tendsto (fun k ↦ g k x) atTop (𝓝 (h x)) := fun x hx ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hh_cont_x : ContinuousAt h x :=
      (hh_conv.continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds hx)
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hh_cont_x (ε / 2) (half_pos hε)
    let M : ℝ := max |derivWithin h (Ioi (x / 2)) (x / 2)|
      |derivWithin h (Ioi (2 * x)) (2 * x)| + 1
    have hM_pos : 0 < M := by positivity
    let r : ℝ := min (x / 2) (min δ (ε / (2 * M)))
    have hr_pos : 0 < r := lt_min (half_pos hx) (lt_min hδ (div_pos hε (by positivity)))
    obtain ⟨qr, hqr_lt, hqr_gt⟩ := exists_rat_btwn (show x - r < x by linarith)
    have hqr_pos : 0 < qr := by
      have hcast : (0 : ℝ) < (qr : ℝ) := by linarith [min_le_left (x / 2) (min δ (ε / (2 * M)))]
      exact Rat.cast_pos.mp hcast
    obtain ⟨idx, hidx⟩ := hq_surj ⟨qr, hqr_pos⟩
    have hq_idx : q idx = (qr : ℝ) := by simp [q, hidx]
    have hdist_r : |x - q idx| < r := by
      rw [hq_idx, abs_of_pos (sub_pos.mpr hqr_gt)]; linarith
    have hq_mem : q idx ∈ Icc (x / 2) (2 * x) := by
      rw [hq_idx]
      exact ⟨by linarith [min_le_left (x / 2) (min δ (ε / (2 * M)))], by linarith⟩
    have hm_bound : |m idx| ≤ M := by
      have hm_mono := hh_conv.monotoneOn_rightDeriv
      have hint_eq : interior (Ioi (0 : ℝ)) = Ioi 0 := isOpen_Ioi.interior_eq
      have hmem1 : x / 2 ∈ interior (Ioi (0 : ℝ)) := by rw [hint_eq]; exact half_pos hx
      have hmem_q : q idx ∈ interior (Ioi (0 : ℝ)) := by rw [hint_eq]; exact hq_pos idx
      have hmem2 : 2 * x ∈ interior (Ioi (0 : ℝ)) := by rw [hint_eq, mem_Ioi]; linarith
      have h1 : derivWithin h (Ioi (x / 2)) (x / 2) ≤ m idx := hm_mono hmem1 hmem_q hq_mem.1
      have h2 : m idx ≤ derivWithin h (Ioi (2 * x)) (2 * x) := hm_mono hmem_q hmem2 hq_mem.2
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hle1 := neg_abs_le (derivWithin h (Ioi (x / 2)) (x / 2))
        have hle2 := le_max_left |derivWithin h (Ioi (x / 2)) (x / 2)|
          |derivWithin h (Ioi (2 * x)) (2 * x)|
        dsimp only [M]; linarith
      · have hle1 := le_abs_self (derivWithin h (Ioi (2 * x)) (2 * x))
        have hle2 := le_max_right |derivWithin h (Ioi (x / 2)) (x / 2)|
          |derivWithin h (Ioi (2 * x)) (2 * x)|
        dsimp only [M]; linarith
    have hhq_close : |h (q idx) - h x| < ε / 2 := by
      refine hδ_cont ?_
      rw [Real.dist_eq, abs_sub_comm]
      exact hdist_r.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hterm_small : |m idx * (x - q idx)| < ε / 2 := by
      rw [abs_mul]
      calc
        |m idx| * |x - q idx| ≤ M * |x - q idx| :=
          mul_le_mul_of_nonneg_right hm_bound (abs_nonneg _)
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left
          (hdist_r.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hM_pos
        _ = ε / 2 := by field_simp
    refine ⟨idx, fun k hk ↦ ?_⟩
    have ha_le_gk : a idx x ≤ g k x := ha_le_g idx k x hk
    have hgk_le : g k x ≤ h x := hg_le x hx k
    have hlow : h x - ε < a idx x := by
      have h1 := (abs_lt.mp hhq_close).1
      have h2 := (abs_lt.mp hterm_small).1
      have hlin_gt : h x - ε < h (q idx) + m idx * (x - q idx) := by linarith
      exact hlin_gt.trans_le (le_max_left _ _)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hgk_le)]
    linarith
  exact ⟨g, hg_conv, hg_cont, hg_nn, hg_bd, hg_mono, hg_le, hg_tend⟩

/-- **Unconditional `ℝ≥0∞` optional-stopping convex monotonicity**: for any continuous positive
`(ℱ, Q)`-martingale `Z`, nonnegative convex `h` on `Ioi 0`, and ordered `ℱ`-stopping times `τ₂ ≤ τ₁`
bounded by `T`, `∫⁻ ω, ENNReal.ofReal (h (Z (τ₂ ω) ω)) ∂Q` is at most
`∫⁻ ω, ENNReal.ofReal (h (Z (τ₁ ω) ω)) ∂Q`. -/
theorem lintegral_convex_stopped_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Z : ℝ≥0 → Ω → ℝ} (hZ_mart : Martingale Z ℱ Q) (hZ_cont : ∀ ω, Continuous (Z · ω))
    (hZ_pos : ∀ t ω, 0 < Z t ω)
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Ioi 0) h) (hh_nn : ∀ x > 0, 0 ≤ h x)
    {T : ℝ≥0} {τ₁ τ₂ : Ω → ℝ≥0}
    (hτ₁ : IsStoppingTime ℱ (fun ω ↦ (τ₁ ω : WithTop ℝ≥0)))
    (hτ₂ : IsStoppingTime ℱ (fun ω ↦ (τ₂ ω : WithTop ℝ≥0)))
    (h_ord : ∀ ω, τ₂ ω ≤ τ₁ ω ∧ τ₁ ω ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (h (Z (τ₂ ω) ω)) ∂Q ≤
      ∫⁻ ω, ENNReal.ofReal (h (Z (τ₁ ω) ω)) ∂Q := by
  obtain ⟨g, hg_conv, hg_cont, hg_nn, hg_bd, hg_mono, _, hg_tend⟩ :=
    exists_monotone_convex_linear_growth_approx hh_conv hh_nn
  have hsup_eq : ∀ (τ : Ω → ℝ≥0) (ω : Ω),
      (⨆ k, ENNReal.ofReal (g k (Z (τ ω) ω))) = ENNReal.ofReal (h (Z (τ ω) ω)) := fun τ ω ↦ by
    have ht : Tendsto (fun k ↦ ENNReal.ofReal (g k (Z (τ ω) ω)))
        atTop (𝓝 (ENNReal.ofReal (h (Z (τ ω) ω)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hg_tend _ (hZ_pos (τ ω) ω))
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hk ↦
      ENNReal.ofReal_le_ofReal (hg_mono _ hk)) ht
  have haemeas : ∀ (τ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
      (∀ ω, τ ω ≤ T) → ∀ k, AEMeasurable (fun ω ↦ ENNReal.ofReal (g k (Z (τ ω) ω))) Q :=
    fun τ hτ hb k ↦ by
      obtain ⟨C, hC, D, hD, hbd⟩ := hg_bd k
      have hint := (tendsto_stopped_dyadic_linear_growth hZ_mart hZ_cont hτ hb
        (hg_cont k) hC hD hbd).1
      exact hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  simp_rw [← hsup_eq]
  rw [lintegral_iSup' (haemeas τ₂ hτ₂ fun ω ↦ (h_ord ω).1.trans (h_ord ω).2)
      (Eventually.of_forall fun ω _ _ hk ↦ ENNReal.ofReal_le_ofReal (hg_mono _ hk)),
    lintegral_iSup' (haemeas τ₁ hτ₁ fun ω ↦ (h_ord ω).2)
      (Eventually.of_forall fun ω _ _ hk ↦ ENNReal.ofReal_le_ofReal (hg_mono _ hk))]
  refine iSup_mono fun k ↦ ?_
  obtain ⟨C, hC, D, hD, hbd⟩ := hg_bd k
  have hint₁ := (tendsto_stopped_dyadic_linear_growth hZ_mart hZ_cont hτ₁
    (fun ω ↦ (h_ord ω).2) (hg_cont k) hC hD hbd).1
  have hint₂ := (tendsto_stopped_dyadic_linear_growth hZ_mart hZ_cont hτ₂
    (fun ω ↦ (h_ord ω).1.trans (h_ord ω).2) (hg_cont k) hC hD hbd).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint₂ (Eventually.of_forall fun _ ↦ hg_nn k _),
    ← ofReal_integral_eq_lintegral_ofReal hint₁ (Eventually.of_forall fun _ ↦ hg_nn k _)]
  exact ENNReal.ofReal_le_ofReal (integral_convex_linear_growth_stopped_mono hZ_mart hZ_cont
    hτ₁ hτ₂ h_ord (hg_conv k) (hg_cont k) hC hD hbd)

/-- **Bochner optional-stopping convex expectation monotonicity**: for any continuous positive
`(ℱ, Q)`-martingale `Z`, convex `h` on `Ioi 0` with `Integrable (fun ω ↦ h (Z T ω)) Q`, and ordered
`ℱ`-stopping times `τ₂ ≤ τ₁ ≤ T`, both `h (Z (τ₁ ·) ·)` and `h (Z (τ₂ ·) ·)` are `Q`-integrable and
`∫ ω, h (Z (τ₂ ω) ω) ∂Q ≤ ∫ ω, h (Z (τ₁ ω) ω) ∂Q`. -/
theorem integrable_and_integral_convex_stopped_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Z : ℝ≥0 → Ω → ℝ} (hZ_mart : Martingale Z ℱ Q) (hZ_cont : ∀ ω, Continuous (Z · ω))
    (hZ_pos : ∀ t ω, 0 < Z t ω)
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Ioi 0) h)
    {T : ℝ≥0} (h_intT : Integrable (fun ω ↦ h (Z T ω)) Q)
    {τ₁ τ₂ : Ω → ℝ≥0}
    (hτ₁ : IsStoppingTime ℱ (fun ω ↦ (τ₁ ω : WithTop ℝ≥0)))
    (hτ₂ : IsStoppingTime ℱ (fun ω ↦ (τ₂ ω : WithTop ℝ≥0)))
    (h_ord : ∀ ω, τ₂ ω ≤ τ₁ ω ∧ τ₁ ω ≤ T) :
    Integrable (fun ω ↦ h (Z (τ₁ ω) ω)) Q ∧
      Integrable (fun ω ↦ h (Z (τ₂ ω) ω)) Q ∧
      ∫ ω, h (Z (τ₂ ω) ω) ∂Q ≤ ∫ ω, h (Z (τ₁ ω) ω) ∂Q := by
  let s₀ : ℝ := derivWithin h (Ioi 1) 1
  let A₀ : ℝ → ℝ := fun x ↦ h 1 + s₀ * (x - 1)
  let hpos : ℝ → ℝ := fun x ↦ h x - A₀ x
  have hA₀_cont : Continuous A₀ :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  let D₀ : ℝ := |h 1| + |s₀|
  have hD₀ : 0 ≤ D₀ := by positivity
  have hA₀_bd : ∀ x, |A₀ x| ≤ |s₀| * |x| + D₀ := fun x ↦ by
    calc
      |h 1 + s₀ * (x - 1)| = |(h 1 - s₀) + s₀ * x| := by congr 1; ring
      _ ≤ |h 1 - s₀| + |s₀ * x| := abs_add_le _ _
      _ ≤ D₀ + |s₀| * |x| := by
          gcongr
          · exact abs_sub _ _
          · exact (abs_mul _ _).le
      _ = |s₀| * |x| + D₀ := add_comm _ _
  have hA₀_conv : ConvexOn ℝ univ A₀ := by
    have hlin : ConvexOn ℝ univ (fun x ↦ s₀ * x) :=
      (LinearMap.mulLeft ℝ s₀).convexOn convex_univ
    exact (hlin.add_const (h 1 - s₀)).congr fun x _ ↦ by
      dsimp only [A₀, Pi.add_apply]; ring
  have hnegA₀_conv : ConvexOn ℝ univ (fun x ↦ -A₀ x) := by
    have hlin : ConvexOn ℝ univ (fun x ↦ -s₀ * x) :=
      (LinearMap.mulLeft ℝ (-s₀)).convexOn convex_univ
    exact (hlin.add_const (-h 1 + s₀)).congr fun x _ ↦ by
      dsimp only [A₀, Pi.add_apply]; ring
  have hhpos_conv : ConvexOn ℝ (Ioi 0) hpos := by
    have haff : ConcaveOn ℝ (Ioi 0) A₀ := by
      have hlin : ConcaveOn ℝ (Ioi 0) (fun x ↦ s₀ * x) :=
        (LinearMap.mulLeft ℝ s₀).concaveOn (convex_Ioi 0)
      exact (hlin.add_const (h 1 - s₀)).congr fun x _ ↦ by
        dsimp only [A₀, Pi.add_apply]; ring
    exact hh_conv.sub haff
  have hhpos_nn : ∀ x > 0, 0 ≤ hpos x := fun x hx ↦
    sub_nonneg.mpr (supporting_affine_le_of_convexOn_Ioi hh_conv zero_lt_one hx)
  have hint_A₀_T : Integrable (fun ω ↦ A₀ (Z T ω)) Q :=
    (tendsto_stopped_dyadic_linear_growth hZ_mart hZ_cont (isStoppingTime_const ℱ T)
      (fun _ ↦ le_rfl) hA₀_cont (abs_nonneg s₀) hD₀ hA₀_bd).1
  have hint_A₀_1 : Integrable (fun ω ↦ A₀ (Z (τ₁ ω) ω)) Q :=
    (tendsto_stopped_dyadic_linear_growth hZ_mart hZ_cont hτ₁
      (fun ω ↦ (h_ord ω).2) hA₀_cont (abs_nonneg s₀) hD₀ hA₀_bd).1
  have hint_A₀_2 : Integrable (fun ω ↦ A₀ (Z (τ₂ ω) ω)) Q :=
    (tendsto_stopped_dyadic_linear_growth hZ_mart hZ_cont hτ₂
      (fun ω ↦ (h_ord ω).1.trans (h_ord ω).2) hA₀_cont (abs_nonneg s₀) hD₀ hA₀_bd).1
  have hint_hpos_T : Integrable (fun ω ↦ hpos (Z T ω)) Q := h_intT.sub hint_A₀_T
  have hlint_T_lt : ∫⁻ ω, ENNReal.ofReal (hpos (Z T ω)) ∂Q < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_hpos_T
      (Eventually.of_forall fun ω ↦ hhpos_nn _ (hZ_pos T ω))]
    exact ENNReal.ofReal_lt_top
  have hlint_21 := lintegral_convex_stopped_mono hZ_mart hZ_cont hZ_pos hhpos_conv hhpos_nn
    hτ₁ hτ₂ h_ord
  have hlint_1T := lintegral_convex_stopped_mono hZ_mart hZ_cont hZ_pos hhpos_conv hhpos_nn
    (isStoppingTime_const ℱ T) hτ₁ fun ω ↦ ⟨(h_ord ω).2, le_rfl⟩
  have haesm_Z : ∀ (τ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
      (∀ ω, τ ω ≤ T) → AEStronglyMeasurable (fun ω ↦ hpos (Z (τ ω) ω)) Q := fun τ hτ hb ↦ by
    obtain ⟨g, _, hg_cont, _, hg_bd, _, _, hg_tend⟩ :=
      exists_monotone_convex_linear_growth_approx hhpos_conv hhpos_nn
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ ?_)
      (Eventually.of_forall fun ω ↦ hg_tend _ (hZ_pos (τ ω) ω))
    obtain ⟨C, hC, D, hD, hbd⟩ := hg_bd k
    exact (tendsto_stopped_dyadic_linear_growth hZ_mart hZ_cont hτ hb
      (hg_cont k) hC hD hbd).1.aestronglyMeasurable
  have hint_hpos_1 : Integrable (fun ω ↦ hpos (Z (τ₁ ω) ω)) Q := by
    refine ⟨haesm_Z τ₁ hτ₁ fun ω ↦ (h_ord ω).2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ hhpos_nn _ (hZ_pos (τ₁ ω) ω))]
    exact hlint_1T.trans_lt hlint_T_lt
  have hint_hpos_2 : Integrable (fun ω ↦ hpos (Z (τ₂ ω) ω)) Q := by
    refine ⟨haesm_Z τ₂ hτ₂ fun ω ↦ (h_ord ω).1.trans (h_ord ω).2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ hhpos_nn _ (hZ_pos (τ₂ ω) ω))]
    exact (hlint_21.trans hlint_1T).trans_lt hlint_T_lt
  have hint_1 : Integrable (fun ω ↦ h (Z (τ₁ ω) ω)) Q :=
    (hint_hpos_1.add hint_A₀_1).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [hpos, Pi.add_apply]; ring)
  have hint_2 : Integrable (fun ω ↦ h (Z (τ₂ ω) ω)) Q :=
    (hint_hpos_2.add hint_A₀_2).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [hpos, Pi.add_apply]; ring)
  have hint_le_hpos : ∫ ω, hpos (Z (τ₂ ω) ω) ∂Q ≤ ∫ ω, hpos (Z (τ₁ ω) ω) ∂Q := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_hpos_1
      (Eventually.of_forall fun ω ↦ hhpos_nn _ (hZ_pos (τ₁ ω) ω))
    have h2 := ofReal_integral_eq_lintegral_ofReal hint_hpos_2
      (Eventually.of_forall fun ω ↦ hhpos_nn _ (hZ_pos (τ₂ ω) ω))
    have hnn1 : 0 ≤ ∫ ω, hpos (Z (τ₁ ω) ω) ∂Q :=
      integral_nonneg fun ω ↦ hhpos_nn _ (hZ_pos (τ₁ ω) ω)
    have hnn2 : 0 ≤ ∫ ω, hpos (Z (τ₂ ω) ω) ∂Q :=
      integral_nonneg fun ω ↦ hhpos_nn _ (hZ_pos (τ₂ ω) ω)
    rw [← h1, ← h2] at hlint_21
    simpa only [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_21
  have hA₀_eq : ∫ ω, A₀ (Z (τ₂ ω) ω) ∂Q = ∫ ω, A₀ (Z (τ₁ ω) ω) ∂Q := by
    have hle1 := integral_convex_linear_growth_stopped_mono hZ_mart hZ_cont hτ₁ hτ₂ h_ord
      hA₀_conv hA₀_cont (abs_nonneg s₀) hD₀ hA₀_bd
    have hle2 := integral_convex_linear_growth_stopped_mono hZ_mart hZ_cont hτ₁ hτ₂ h_ord
      hnegA₀_conv hA₀_cont.neg (abs_nonneg s₀) hD₀ fun x ↦ by rw [abs_neg]; exact hA₀_bd x
    rw [integral_neg, integral_neg] at hle2
    linarith
  refine ⟨hint_1, hint_2, ?_⟩
  have hdecomp : ∀ (τ : Ω → ℝ≥0) (hint_p : Integrable (fun ω ↦ hpos (Z (τ ω) ω)) Q)
      (hint_a : Integrable (fun ω ↦ A₀ (Z (τ ω) ω)) Q),
      ∫ ω, h (Z (τ ω) ω) ∂Q = ∫ ω, hpos (Z (τ ω) ω) ∂Q + ∫ ω, A₀ (Z (τ ω) ω) ∂Q :=
    fun τ hp ha ↦ by
      rw [← integral_add hp ha]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only [hpos, Pi.add_apply]; ring)
  rw [hdecomp τ₂ hint_hpos_2 hint_A₀_2, hdecomp τ₁ hint_hpos_1 hint_A₀_1]
  linarith

end ConvexStopping

/-! ### Section 4: Non-vacuity witnesses -/

section Witnesses

/-- Active `[Nontrivial]` witness for `gbmTransitionDensity`: outside `gbmTailCompact`, the
log-normal transition density strictly increases from `0` at `t = 0` to `t = 1`. -/
theorem exists_nontrivial_gbmTransitionDensity_strict_tail_mono :
    Nontrivial ℝ ∧ ∃ y ∈ Ioi (0 : ℝ) \ gbmTailCompact 0 1 1 1,
      gbmTransitionDensity 0 1 0 1 y < gbmTransitionDensity 0 1 1 1 y := by
  let y : ℝ := Real.exp 3
  have hy_pos : 0 < y := Real.exp_pos 3
  have hy_not : y ∉ gbmTailCompact 0 1 1 1 := by
    rw [gbmTailCompact_def]
    intro hy
    have hrad : (0 : ℝ) + (0 - 1 ^ 2 / 2) ^ 2 * 1 ^ 2 ≤ 2 := by norm_num
    have hsq : Real.sqrt (1 ^ 2 * 1 + (0 - 1 ^ 2 / 2) ^ 2 * 1 ^ 2) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hexp : 1 * Real.exp (Real.sqrt (1 ^ 2 * 1 + (0 - 1 ^ 2 / 2) ^ 2 * 1 ^ 2)) < y := by
      rw [one_mul]
      exact Real.exp_lt_exp.mpr hsq
    linarith [hy.2]
  refine ⟨inferInstance, y, ⟨hy_pos, hy_not⟩, ?_⟩
  rw [gbmTransitionDensity_of_time_nonpos le_rfl,
    gbmTransitionDensity_of_pos 0 zero_lt_one zero_lt_one hy_pos]
  positivity

/-- Active `[Nontrivial]` witness for `stickyDriftedDensity`: in the spatial tail `w = 2`
(`T = T_max = 1`, `ν = 0`), `stickyDriftedDensity 0 0 1 2` is strictly positive and dominates
`stickyDriftedDensity 0 1 1 2`. -/
theorem exists_nontrivial_stickyDriftedDensity_pos :
    Nontrivial ℝ ∧ 0 < stickyDriftedDensity 0 0 1 2 ∧
      stickyDriftedDensity 0 1 1 2 ≤ stickyDriftedDensity 0 0 1 2 := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [stickyDriftedDensity_zero_of_pos 0 zero_lt_one 2]
    positivity
  · refine antitoneOn_stickyDriftedDensity 0 zero_lt_one le_rfl ?_
      (le_rfl : (0 : ℝ) ∈ Ici 0) (zero_le_one : (1 : ℝ) ∈ Ici 0) zero_le_one
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num

end Witnesses

end PaperLib.ProbabilityTheory
