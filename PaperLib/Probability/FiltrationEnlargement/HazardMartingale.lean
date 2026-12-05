module

public import PaperLib.Probability.FiltrationEnlargement.DefaultTime
public import TauCeti.Probability.BrownianMotion.Girsanov
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Independence.Sup

/-!
# Compensated Hazard Martingales and Independent Jump-Diffusion Joins

This module develops compensated single-jump martingales for deterministic hazard rates, lifting to
progressive enlargements and indexed independent joins, Girsanov-jump decoupling under independent
Brownian tilting, and a canonical jump-diffusion product witness:

1. **Compensated single-jump and jump-weighted processes**: `MeasureTheory.hazardCompensator`,
   `MeasureTheory.compensatedJumpMartingale`, `MeasureTheory.jumpWeightedMartingale`, with
   definitional API, constant-rate reduction, strong adaptedness to `defaultFiltration hτ`,
   pathwise bounds, and $L^2$/$L^1$ integrability.
2. **Pre-default atom dichotomy and compensated martingale theorems**: the generator dichotomy on
   `defaultFiltration hτ` (`MeasureTheory.defaultFiltration_preDefault_dichotomy`), weighted and
   unweighted compensated jump martingale theorems (`martingale_jumpWeightedMartingale`,
   `martingale_compensatedJumpMartingale`), $L^2$-martingale upgrades, and `expMeasure` cases.
3. **Independent joins, progressive enlargement, and Girsanov-jump decoupling**: martingale lifting
   to `progressiveEnlargement ℱ hτ` and `Filtration.joinᵢ 𝒢`, independence and marginal stability
   under Brownian Girsanov tilting, and `MeasureTheory.tilted_independent_join_martingale`.
4. **Canonical nontrivial jump-diffusion product witness**: product measure
   `MeasureTheory.jumpDiffusionMeasure` and unconditional witness
   `MeasureTheory.exists_jumpDiffusion_product_witness` with continuous-path Brownian motion and
   exponential default times of rates `0.00133` and `0.0103`.

## Main declarations

* `MeasureTheory.hazardCompensator`, `hazardCompensator_def`, `hazardCompensator_apply`,
  `hazardCompensator_zero`, `hazardCompensator_of_le`, `hazardCompensator_of_lt`,
  `hazardCompensator_const`, `hazardCompensator_nonneg`, `abs_hazardCompensator_le`,
  `MeasureTheory.compensatedJumpMartingale`, `compensatedJumpMartingale_def`,
  `compensatedJumpMartingale_apply`, `compensatedJumpMartingale_eq_compensatedDefaultProcess`,
  `compensatedJumpMartingale_of_lt`, `compensatedJumpMartingale_of_le`,
  `compensatedJumpMartingale_zero`, `MeasureTheory.jumpWeightedMartingale`,
  `jumpWeightedMartingale_def`, `jumpWeightedMartingale_apply`, `jumpWeightedMartingale_one`,
  `jumpWeightedMartingale_eq_sub_hazardCompensator`, `jumpWeightedMartingale_of_lt`,
  `jumpWeightedMartingale_of_le`, `jumpWeightedMartingale_zero`.
* `MeasureTheory.measurable_min_defaultFiltration`, `stronglyAdapted_hazardCompensator`,
  `stronglyAdapted_compensatedJumpMartingale`, `stronglyAdapted_jumpWeightedMartingale`,
  `integrable_hazardCompensator`, `integrable_compensatedJumpMartingale`,
  `memLp_two_compensatedJumpMartingale`, `memLp_two_jumpWeightedMartingale`,
  `integrable_jumpWeightedMartingale`.
* `MeasureTheory.defaultFiltration_preDefault_dichotomy`,
  `martingale_jumpWeightedMartingale`, `isL2Martingale_jumpWeightedMartingale`,
  `martingale_compensatedJumpMartingale`, `isL2Martingale_compensatedJumpMartingale`,
  `martingale_compensatedJumpMartingale_of_hasLaw_expMeasure`,
  `martingale_jumpWeightedMartingale_of_hasLaw_expMeasure`.
* `MeasureTheory.martingale_progressiveEnlargement_compensatedJumpMartingale`,
  `martingale_progressiveEnlargement_jumpWeightedMartingale`,
  `martingale_joinᵢ_compensatedJumpMartingale`, `martingale_joinᵢ_jumpWeightedMartingale`,
  `tilted_indep_of_indep`, `tilted_iIndep_of_iIndep`, `tilted_eq_on_indep_filtration`,
  `isFilteredPreBrownianReal_join₂_tilted`, `martingale_join₂_tilted_of_indep`,
  `tilted_independent_join_martingale`,
  `martingale_progressiveEnlargement_tilted_compensatedJump`,
  `martingale_progressiveEnlargement_tilted_jumpWeighted`.
* `MeasureTheory.jumpDiffusionMeasure`, `jumpDiffusionMeasure_def`, `jumpDiffusionMeasure_prod`,
  `isProbabilityMeasure_jumpDiffusionMeasure`, `jumpDiffusionBrownian`,
  `jumpDiffusionBrownian_def`, `jumpDiffusionBrownian_apply`, `jumpDiffusionTimeB`,
  `jumpDiffusionTimeB_def`, `jumpDiffusionTimeB_apply`, `jumpDiffusionTimeC`,
  `jumpDiffusionTimeC_def`, `jumpDiffusionTimeC_apply`, `jumpDiffusionFiltration`,
  `jumpDiffusionFiltration_def`, `jumpDiffusionFiltration_apply`,
  `MeasureTheory.exists_jumpDiffusion_product_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasurableSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace MeasureTheory

open PaperLib.Probability

/-! ### 1. Compensated single-jump process and weighted jump integrals -/

section Definitions

variable {Ω : Type*}

/-- Deterministic cumulative hazard compensator `∫ s in 0..(min t (τ ω)), lam s` stopped at `τ`. -/
def hazardCompensator (lam : ℝ → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), lam s

theorem hazardCompensator_def (lam : ℝ → ℝ) (τ : Ω → ℝ≥0) :
    hazardCompensator lam τ = fun t ω ↦ ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), lam s := rfl

@[simp, grind =]
theorem hazardCompensator_apply (lam : ℝ → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    hazardCompensator lam τ t ω = ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), lam s := rfl

theorem hazardCompensator_zero (lam : ℝ → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) :
    hazardCompensator lam τ 0 ω = 0 := by simp [hazardCompensator_apply]

theorem hazardCompensator_of_le {lam : ℝ → ℝ} {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω} (h : τ ω ≤ t) :
    hazardCompensator lam τ t ω = ∫ s in (0 : ℝ)..(τ ω : ℝ), lam s := by
  rw [hazardCompensator_apply, min_eq_right h]

theorem hazardCompensator_of_lt {lam : ℝ → ℝ} {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω} (h : t < τ ω) :
    hazardCompensator lam τ t ω = ∫ s in (0 : ℝ)..(t : ℝ), lam s := by
  rw [hazardCompensator_apply, min_eq_left h.le]

/-- Constant-rate specialization of `hazardCompensator`: `r * (min t (τ ω) : ℝ≥0)`. -/
theorem hazardCompensator_const (r : ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    hazardCompensator (fun _ ↦ r) τ t ω = r * (min t (τ ω) : ℝ≥0) := by
  rw [hazardCompensator_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

theorem hazardCompensator_nonneg {lam : ℝ → ℝ} {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (hnn : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ), 0 ≤ lam s) : 0 ≤ hazardCompensator lam τ t ω :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun s hs ↦
    hnn s ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr (min_le_left t (τ ω)))⟩

theorem abs_hazardCompensator_le {lam : ℝ → ℝ} {τ : Ω → ℝ≥0} {t : ℝ≥0} (ω : Ω)
    (hlam : IntervalIntegrable lam volume 0 (t : ℝ)) :
    |hazardCompensator lam τ t ω| ≤ ∫ s in (0 : ℝ)..(t : ℝ), |lam s| := by
  have hm : (0 : ℝ) ≤ ((min t (τ ω) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hmt : ((min t (τ ω) : ℝ≥0) : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (min_le_left t (τ ω))
  have h1 : |∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), lam s| ≤
      ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), |lam s| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ))
        (b := ((min t (τ ω) : ℝ≥0) : ℝ)) (f := lam) hm
  exact h1.trans (intervalIntegral.integral_mono_interval le_rfl hm hmt
    (.of_forall fun _ ↦ abs_nonneg _) hlam.norm)

/-- Compensated single-jump process `M_t(ω) = 1_{τ(ω) ≤ t} - ∫_0^{t ∧ τ(ω)} lam(s) ds`. -/
def compensatedJumpMartingale (lam : ℝ → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  defaultIndicator τ t ω - hazardCompensator lam τ t ω

theorem compensatedJumpMartingale_def (lam : ℝ → ℝ) (τ : Ω → ℝ≥0) :
    compensatedJumpMartingale lam τ =
      fun t ω ↦ defaultIndicator τ t ω - hazardCompensator lam τ t ω := rfl

@[simp, grind =]
theorem compensatedJumpMartingale_apply (lam : ℝ → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    compensatedJumpMartingale lam τ t ω =
      defaultIndicator τ t ω - hazardCompensator lam τ t ω := rfl

theorem compensatedJumpMartingale_eq_compensatedDefaultProcess
    (lam : ℝ → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    compensatedJumpMartingale lam τ t ω =
      compensatedDefaultProcess τ (fun s _ ↦ ∫ u in (0 : ℝ)..(s : ℝ), lam u) t ω := by
  rw [compensatedJumpMartingale_apply, hazardCompensator_apply, compensatedDefaultProcess_def]

theorem compensatedJumpMartingale_of_lt {lam : ℝ → ℝ} {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (h : t < τ ω) : compensatedJumpMartingale lam τ t ω = -∫ s in (0 : ℝ)..(t : ℝ), lam s := by
  rw [compensatedJumpMartingale_apply, defaultIndicator_of_lt h, hazardCompensator_of_lt h,
    zero_sub]

theorem compensatedJumpMartingale_of_le {lam : ℝ → ℝ} {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (h : τ ω ≤ t) :
    compensatedJumpMartingale lam τ t ω = 1 - ∫ s in (0 : ℝ)..(τ ω : ℝ), lam s := by
  rw [compensatedJumpMartingale_apply, defaultIndicator_of_le h, hazardCompensator_of_le h]

theorem compensatedJumpMartingale_zero (lam : ℝ → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) :
    compensatedJumpMartingale lam τ 0 ω = defaultIndicator τ 0 ω := by
  rw [compensatedJumpMartingale_apply, hazardCompensator_zero, sub_zero]

/-- Weighted compensated jump-integral process `1_{τ ≤ t} k(τ) - ∫_0^{t ∧ τ} lam(s) k(s) ds`. -/
def jumpWeightedMartingale (lam k : ℝ → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  defaultIndicator τ t ω * k (τ ω) - ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), lam s * k s

theorem jumpWeightedMartingale_def (lam k : ℝ → ℝ) (τ : Ω → ℝ≥0) :
    jumpWeightedMartingale lam k τ = fun t ω ↦
      defaultIndicator τ t ω * k (τ ω) -
        ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), lam s * k s := rfl

@[simp, grind =]
theorem jumpWeightedMartingale_apply (lam k : ℝ → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    jumpWeightedMartingale lam k τ t ω =
      defaultIndicator τ t ω * k (τ ω) -
        ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), lam s * k s := rfl

theorem jumpWeightedMartingale_one (lam : ℝ → ℝ) (τ : Ω → ℝ≥0) :
    jumpWeightedMartingale lam (fun _ ↦ 1) τ = compensatedJumpMartingale lam τ := by
  ext t ω; simp [jumpWeightedMartingale_apply, compensatedJumpMartingale_apply]

theorem jumpWeightedMartingale_eq_sub_hazardCompensator
    (lam k : ℝ → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    jumpWeightedMartingale lam k τ t ω =
      defaultIndicator τ t ω * k (τ ω) - hazardCompensator (fun s ↦ lam s * k s) τ t ω := rfl

theorem jumpWeightedMartingale_of_lt {lam k : ℝ → ℝ} {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (h : t < τ ω) :
    jumpWeightedMartingale lam k τ t ω = -∫ s in (0 : ℝ)..(t : ℝ), lam s * k s := by
  rw [jumpWeightedMartingale_apply, defaultIndicator_of_lt h, zero_mul, min_eq_left h.le, zero_sub]

theorem jumpWeightedMartingale_of_le {lam k : ℝ → ℝ} {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (h : τ ω ≤ t) :
    jumpWeightedMartingale lam k τ t ω = k (τ ω) - ∫ s in (0 : ℝ)..(τ ω : ℝ), lam s * k s := by
  rw [jumpWeightedMartingale_apply, defaultIndicator_of_le h, one_mul, min_eq_right h]

theorem jumpWeightedMartingale_zero (lam k : ℝ → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) :
    jumpWeightedMartingale lam k τ 0 ω = defaultIndicator τ 0 ω * k (τ ω) := by
  simp [jumpWeightedMartingale_apply]

end Definitions

section AdaptedAndIntegrable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measurable_intervalIntegral_zero_left (f : ℝ → ℝ) :
    Measurable (fun u : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(u : ℝ), f s) := by
  classical
  let g : ℝ≥0 → ℝ := fun u ↦ ∫ s in (0 : ℝ)..(u : ℝ), f s
  let A : Set ℝ≥0 := {u : ℝ≥0 | IntervalIntegrable f volume 0 (u : ℝ)}
  have hA_ord : A.OrdConnected := ⟨fun u _ v hv w hw ↦
    hv.mono_set (by
      rw [Set.uIcc_of_le w.coe_nonneg, Set.uIcc_of_le v.coe_nonneg]
      exact Set.Icc_subset_Icc le_rfl (NNReal.coe_le_coe.mpr hw.2))⟩
  have hcont_Icc (v : ℝ≥0) (hv : v ∈ A) : ContinuousOn g (Set.Icc (0 : ℝ≥0) v) := by
    have hIcc := intervalIntegral.continuousOn_primitive_interval' hv left_mem_uIcc
    rw [Set.uIcc_of_le v.coe_nonneg] at hIcc
    exact hIcc.comp NNReal.continuous_coe.continuousOn fun x hx ↦
      ⟨x.coe_nonneg, NNReal.coe_le_coe.mpr hx.2⟩
  have hA_cont : ContinuousOn g A := fun u hu ↦ by
    by_cases hgt : ∃ v ∈ A, u < v
    · obtain ⟨v, hvA, huv⟩ := hgt
      have hmem : Set.Icc (0 : ℝ≥0) v ∈ 𝓝 u :=
        mem_of_superset (isOpen_Iio.mem_nhds huv) fun x hx ↦ ⟨zero_le, hx.out.le⟩
      exact ((hcont_Icc v hvA).continuousAt hmem).continuousWithinAt
    · push Not at hgt
      exact ((hcont_Icc u hu) u ⟨zero_le, le_rfl⟩).mono fun w hw ↦ ⟨zero_le, hgt w hw⟩
  have hg_eq : g = A.piecewise g 0 := funext fun u ↦ by
    by_cases hu : u ∈ A
    · simp [Set.piecewise, hu]
    · simp only [Set.piecewise, hu, ↓reduceIte, Pi.zero_apply, g]
      rw [intervalIntegral.integral_of_le u.coe_nonneg, integral_undef]
      exact fun hion ↦ hu ⟨hion, by simp⟩
  change Measurable g
  rw [hg_eq]
  exact hA_cont.measurable_piecewise continuous_zero.continuousOn hA_ord.measurableSet

/-- The stopped random time `ω ↦ min t (τ ω)` is `(defaultFiltration hτ t)`-measurable. -/
theorem measurable_min_defaultFiltration {τ : Ω → ℝ≥0} (hτ : Measurable τ) (t : ℝ≥0) :
    Measurable[defaultFiltration hτ t] (fun ω ↦ min t (τ ω)) := by
  refine measurable_of_Iic fun c ↦ ?_
  by_cases htc : t ≤ c
  · rw [show (fun ω ↦ min t (τ ω)) ⁻¹' Set.Iic c = Set.univ by ext ω; simp [min_le_of_left_le htc]]
    exact @MeasurableSet.univ _ (defaultFiltration hτ t)
  · rw [show (fun ω ↦ min t (τ ω)) ⁻¹' Set.Iic c = {ω | τ ω ≤ c} by
      ext ω; simp [min_le_iff, htc]]
    exact (defaultFiltration hτ).mono (lt_of_not_ge htc).le _
      (measurableSet_defaultFiltration_le hτ c)

/-- `hazardCompensator lam τ` is strongly adapted to `defaultFiltration hτ`. -/
theorem stronglyAdapted_hazardCompensator (lam : ℝ → ℝ) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    StronglyAdapted (defaultFiltration hτ) (hazardCompensator lam τ) := fun t ↦ by
  change StronglyMeasurable[defaultFiltration hτ t]
    ((fun u : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(u : ℝ), lam s) ∘ fun ω ↦ min t (τ ω))
  exact ((measurable_intervalIntegral_zero_left lam).comp
    (measurable_min_defaultFiltration hτ t)).stronglyMeasurable

/-- `compensatedJumpMartingale lam τ` is strongly adapted to `defaultFiltration hτ`. -/
theorem stronglyAdapted_compensatedJumpMartingale (lam : ℝ → ℝ) {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) :
    StronglyAdapted (defaultFiltration hτ) (compensatedJumpMartingale lam τ) := fun t ↦
  (stronglyAdapted_defaultIndicator hτ t).sub (stronglyAdapted_hazardCompensator lam hτ t)

/-- `jumpWeightedMartingale lam k τ` is strongly adapted to `defaultFiltration hτ` when `k` is
Borel measurable. -/
theorem stronglyAdapted_jumpWeightedMartingale (lam : ℝ → ℝ) {k : ℝ → ℝ} (hk : Measurable k)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    StronglyAdapted (defaultFiltration hτ) (jumpWeightedMartingale lam k τ) := fun t ↦ by
  have hprod : (fun ω ↦ defaultIndicator τ t ω * k (τ ω)) =
      fun ω ↦ defaultIndicator τ t ω * k ((min t (τ ω) : ℝ≥0) : ℝ) := funext fun ω ↦ by
    by_cases h : τ ω ≤ t
    · rw [min_eq_right h]
    · rw [defaultIndicator_of_lt (not_le.mp h), zero_mul, zero_mul]
  have hmeas_kmin : StronglyMeasurable[defaultFiltration hτ t]
      (fun ω ↦ k ((min t (τ ω) : ℝ≥0) : ℝ)) :=
    (hk.comp (NNReal.continuous_coe.measurable.comp
      (measurable_min_defaultFiltration hτ t))).stronglyMeasurable
  have heq : jumpWeightedMartingale lam k τ t = fun ω ↦
      defaultIndicator τ t ω * k ((min t (τ ω) : ℝ≥0) : ℝ) -
        hazardCompensator (fun s ↦ lam s * k s) τ t ω := by
    ext ω; rw [jumpWeightedMartingale_eq_sub_hazardCompensator, congrFun hprod ω]
  rw [heq]
  exact ((stronglyAdapted_defaultIndicator hτ t).mul hmeas_kmin).sub
    (stronglyAdapted_hazardCompensator (fun s ↦ lam s * k s) hτ t)

/-- Under a finite measure, `hazardCompensator lam τ t` is integrable when `lam` is interval
integrable on `[0, t]`. -/
theorem integrable_hazardCompensator {P : Measure Ω} [IsFiniteMeasure P]
    {lam : ℝ → ℝ} {τ : Ω → ℝ≥0} (hτ : Measurable τ) {t : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (t : ℝ)) :
    Integrable (hazardCompensator lam τ t) P :=
  Integrable.of_bound
    ((stronglyAdapted_hazardCompensator lam hτ t).mono
      ((defaultFiltration hτ).le t)).aestronglyMeasurable
    (∫ s in (0 : ℝ)..(t : ℝ), |lam s|)
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_hazardCompensator_le ω hlam)

/-- Under a finite measure, `compensatedJumpMartingale lam τ t` belongs to `L²(P)`. -/
theorem memLp_two_compensatedJumpMartingale {P : Measure Ω} [IsFiniteMeasure P]
    {lam : ℝ → ℝ} {τ : Ω → ℝ≥0} (hτ : Measurable τ) {t : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (t : ℝ)) :
    MemLp (compensatedJumpMartingale lam τ t) 2 P :=
  MemLp.of_bound
    ((stronglyAdapted_compensatedJumpMartingale lam hτ t).mono
      ((defaultFiltration hτ).le t)).aestronglyMeasurable
    (1 + ∫ s in (0 : ℝ)..(t : ℝ), |lam s|)
    (.of_forall fun ω ↦ by
      rw [compensatedJumpMartingale_apply, Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_hazardCompensator_le ω hlam))
      rw [abs_of_nonneg (defaultIndicator_nonneg τ t ω)]
      exact defaultIndicator_le_one τ t ω)

/-- Under a finite measure, `compensatedJumpMartingale lam τ t` is integrable. -/
theorem integrable_compensatedJumpMartingale {P : Measure Ω} [IsFiniteMeasure P]
    {lam : ℝ → ℝ} {τ : Ω → ℝ≥0} (hτ : Measurable τ) {t : ℝ≥0}
    (hlam : IntervalIntegrable lam volume 0 (t : ℝ)) :
    Integrable (compensatedJumpMartingale lam τ t) P :=
  (memLp_two_compensatedJumpMartingale hτ hlam).integrable one_le_two

/-- Under a finite measure, `jumpWeightedMartingale lam k τ t` belongs to `L²(P)` when `k` is
measurable and bounded on `[0, t]` and `lam * k` is interval integrable on `[0, t]`. -/
theorem memLp_two_jumpWeightedMartingale {P : Measure Ω} [IsFiniteMeasure P]
    {lam k : ℝ → ℝ} (hk_meas : Measurable k) {τ : Ω → ℝ≥0} (hτ : Measurable τ) {t : ℝ≥0}
    (hk_int : IntervalIntegrable (fun s ↦ lam s * k s) volume 0 (t : ℝ))
    {C : ℝ} (hC : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ), |k s| ≤ C) :
    MemLp (jumpWeightedMartingale lam k τ t) 2 P := by
  have hC0 : 0 ≤ C := (abs_nonneg (k 0)).trans (hC 0 ⟨le_rfl, t.coe_nonneg⟩)
  refine MemLp.of_bound
    ((stronglyAdapted_jumpWeightedMartingale lam hk_meas hτ t).mono
      ((defaultFiltration hτ).le t)).aestronglyMeasurable
    (C + ∫ s in (0 : ℝ)..(t : ℝ), |lam s * k s|) (.of_forall fun ω ↦ ?_)
  rw [jumpWeightedMartingale_eq_sub_hazardCompensator, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_hazardCompensator_le ω hk_int))
  by_cases h : τ ω ≤ t
  · rw [defaultIndicator_of_le h, one_mul]
    exact hC (τ ω) ⟨(τ ω).coe_nonneg, NNReal.coe_le_coe.mpr h⟩
  · rw [defaultIndicator_of_lt (not_le.mp h), zero_mul, abs_zero]; exact hC0

/-- Under a finite measure, `jumpWeightedMartingale lam k τ t` is integrable when `k` is
measurable and bounded on `[0, t]` and `lam * k` is interval integrable on `[0, t]`. -/
theorem integrable_jumpWeightedMartingale {P : Measure Ω} [IsFiniteMeasure P]
    {lam k : ℝ → ℝ} (hk_meas : Measurable k) {τ : Ω → ℝ≥0} (hτ : Measurable τ) {t : ℝ≥0}
    (hk_int : IntervalIntegrable (fun s ↦ lam s * k s) volume 0 (t : ℝ))
    {C : ℝ} (hC : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ), |k s| ≤ C) :
    Integrable (jumpWeightedMartingale lam k τ t) P :=
  (memLp_two_jumpWeightedMartingale hk_meas hτ hk_int hC).integrable one_le_two

end AdaptedAndIntegrable

/-! ### 2. Pre-default dichotomy and compensated martingale property on `defaultFiltration` -/

section HazardMartingaleProperty

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Pre-default atom dichotomy on `defaultFiltration hτ`**: for any `u : ℝ≥0` and any event
`E ∈ defaultFiltration hτ u`, either `E ∩ {ω | u < τ ω} = ∅` or `{ω | u < τ ω} ⊆ E`. -/
theorem defaultFiltration_preDefault_dichotomy {τ : Ω → ℝ≥0} (hτ : Measurable τ) (u : ℝ≥0)
    {E : Set Ω} (hE : MeasurableSet[defaultFiltration hτ u] E) :
    E ∩ {ω | u < τ ω} = ∅ ∨ {ω | u < τ ω} ⊆ E := by
  let A : Set Ω := {ω | u < τ ω}
  let m : MeasurableSpace Ω :=
    { MeasurableSet' := fun S ↦ S ∩ A = ∅ ∨ A ⊆ S
      measurableSet_empty := Or.inl (Set.empty_inter A)
      measurableSet_compl := fun _ hS ↦ hS.elim
        (fun h ↦ Or.inr fun ω hω hωS ↦ (Set.eq_empty_iff_forall_notMem.mp h) ω ⟨hωS, hω⟩)
        (fun h ↦ Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hωS, hωA⟩ ↦ hωS (h hωA)))
      measurableSet_iUnion := fun f hf ↦ by
        by_cases hex : ∃ n, A ⊆ f n
        · obtain ⟨n, hn⟩ := hex; exact Or.inr (hn.trans (Set.subset_iUnion f n))
        · push Not at hex
          exact Or.inl (by rw [Set.iUnion_inter]; exact Set.iUnion_eq_empty.mpr fun n ↦
            (hf n).resolve_right (hex n)) }
  refine (show defaultFiltration hτ u ≤ m from ?_) E hE
  rw [defaultFiltration_apply]
  refine iSup₂_le fun s hsu _ ⟨B, _, hEq⟩ ↦ ?_; subst hEq
  by_cases h0 : (0 : ℝ) ∈ B
  · exact Or.inr fun ω hω ↦ by
      change defaultIndicator τ s ω ∈ B
      rwa [defaultIndicator_of_lt (lt_of_le_of_lt hsu hω)]
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hmem, hω⟩ ↦ by
      change defaultIndicator τ s ω ∈ B at hmem
      rw [defaultIndicator_of_lt (lt_of_le_of_lt hsu hω)] at hmem; exact h0 hmem)

private lemma survival_exp_integral_ftc {lam : ℝ → ℝ} {t a b : ℝ≥0}
    (hlam_int : IntervalIntegrable lam volume 0 (t : ℝ)) (hab : a ≤ b) (hbt : b ≤ t) :
    ∫ s in Set.Ioc (a : ℝ) (b : ℝ), lam s * Real.exp (-∫ v in (0 : ℝ)..s, lam v) =
      Real.exp (-∫ v in (0 : ℝ)..(a : ℝ), lam v) -
        Real.exp (-∫ v in (0 : ℝ)..(b : ℝ), lam v) := by
  let Λ : ℝ → ℝ := fun x ↦ ∫ v in (0 : ℝ)..x, lam v
  have hAC : AbsolutelyContinuousOnInterval Λ (a : ℝ) (b : ℝ) :=
    (hlam_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).mono <| by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hab), Set.uIcc_of_le t.coe_nonneg]
      exact Set.Icc_subset_Icc a.coe_nonneg (NNReal.coe_le_coe.mpr hbt)
  have hderiv : ∀ᵐ s, s ∈ Set.uIoc (a : ℝ) (b : ℝ) → HasDerivAt Λ (lam s) s := by
    filter_upwards [hlam_int.ae_hasDerivAt_integral] with s hs hmem
    have hsub : Set.uIcc (a : ℝ) (b : ℝ) ⊆ Set.uIcc (0 : ℝ) (t : ℝ) := by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hab), Set.uIcc_of_le t.coe_nonneg]
      exact Set.Icc_subset_Icc a.coe_nonneg (NNReal.coe_le_coe.mpr hbt)
    exact hs (hsub (Set.uIoc_subset_uIcc hmem)) 0 left_mem_uIcc
  let φ : ℝ → ℝ := fun y ↦ Real.exp (-y)
  have hftc := hAC.integral_fderiv_apply_eq_sub hderiv (by fun_prop : ContDiff ℝ 1 φ)
  have hcongr : Set.EqOn (fun s ↦ fderiv ℝ φ (Λ s) (lam s))
      (fun s ↦ -(lam s * Real.exp (-Λ s))) (Set.uIcc (a : ℝ) (b : ℝ)) := fun s _ ↦ by
    have hD : HasDerivAt φ (-Real.exp (-Λ s)) (Λ s) := by
      simpa only [mul_neg_one] using (hasDerivAt_neg (Λ s)).exp
    dsimp only; rw [hD.hasFDerivAt.fderiv]
    change lam s * (-Real.exp (-Λ s)) = -(lam s * Real.exp (-Λ s))
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)] at hftc
  linarith

private lemma survival_continuousOn {lam : ℝ → ℝ} {t : ℝ≥0}
    (hlam_int : IntervalIntegrable lam volume 0 (t : ℝ)) :
    ContinuousOn (fun x : ℝ ↦ Real.exp (-∫ v in (0 : ℝ)..x, lam v)) (Set.Icc 0 (t : ℝ)) := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' hlam_int left_mem_uIcc
  rw [Set.uIcc_of_le t.coe_nonneg] at hcont
  exact (Real.continuous_exp.comp continuous_neg).comp_continuousOn hcont

private lemma prob_eq_zero_of_surv {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) {lam : ℝ → ℝ}
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    P {ω | τ ω = 0} = 0 := by
  have h0 : P.real {ω | (0 : ℝ) < τ ω} = 1 := by
    simpa only [NNReal.coe_zero, intervalIntegral.integral_same, neg_zero, Real.exp_zero] using
      hsurv 0
  have hm : MeasurableSet {ω | (0 : ℝ) < τ ω} :=
    measurableSet_lt measurable_const (NNReal.continuous_coe.measurable.comp hτ)
  have hcompl : {ω | τ ω = 0} = {ω | (0 : ℝ) < τ ω}ᶜ := by ext ω; simp [pos_iff_ne_zero]
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp (by
    rw [hcompl, probReal_compl_eq_one_sub hm, h0, sub_self])

private lemma measureReal_ge_eq_surv {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) {lam : ℝ → ℝ} {t : ℝ≥0}
    (hlam_int : IntervalIntegrable lam volume 0 (t : ℝ))
    (hsurv : ∀ u : ℝ≥0, P.real {ω | (u : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(u : ℝ), lam s))
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) (t : ℝ)) :
    P.real {ω | x ≤ (τ ω : ℝ)} = Real.exp (-∫ v in (0 : ℝ)..x, lam v) := by
  let seq : ℕ → ℝ := fun n ↦ x * (n + 1 : ℝ) / (n + 2 : ℝ)
  have hseq_nn (n : ℕ) : 0 ≤ seq n := by positivity [hx.1.le]
  have hseq_lt (n : ℕ) : seq n < x := by
    have h1 : (n + 1 : ℝ) / (n + 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    dsimp only [seq]; rw [mul_div_assoc]
    exact (mul_lt_mul_of_pos_left h1 hx.1).trans_eq (mul_one x)
  have hseq_mono : Monotone seq := fun m n hmn ↦ by
    dsimp only [seq]; rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hx.1.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    nlinarith
  have hseq_lim : Tendsto seq atTop (𝓝 x) := by
    have h12 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; push_cast; ring
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h12
    have hfrac : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) :=
      hsub.congr fun n ↦ by
        have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hpos]; ring
    dsimp only [seq]; simp_rw [mul_div_assoc]
    simpa only [mul_one] using (tendsto_const_nhds (x := x)).mul hfrac
  have hinter : {ω | x ≤ (τ ω : ℝ)} = ⋂ n : ℕ, {ω | seq n < (τ ω : ℝ)} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h n ↦ lt_of_lt_of_le (hseq_lt n) h,
      fun h ↦ le_of_tendsto hseq_lim (.of_forall fun n ↦ (h n).le)⟩
  have hmeas_seq (n : ℕ) : NullMeasurableSet {ω | seq n < (τ ω : ℝ)} P :=
    (measurableSet_lt measurable_const (NNReal.continuous_coe.measurable.comp hτ)).nullMeasurableSet
  have ht1 : Tendsto (fun n : ℕ ↦ P.real {ω | seq n < (τ ω : ℝ)}) atTop
      (𝓝 (P.real {ω | x ≤ (τ ω : ℝ)})) := by
    rw [hinter]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iInter_atTop hmeas_seq
        (fun m n hmn ω hω ↦ lt_of_le_of_lt (hseq_mono hmn) hω) ⟨0, measure_ne_top P _⟩)
  have ht2 : Tendsto (fun n : ℕ ↦ P.real {ω | seq n < (τ ω : ℝ)}) atTop
      (𝓝 (Real.exp (-∫ v in (0 : ℝ)..x, lam v))) := by
    have heq : (fun n : ℕ ↦ P.real {ω | seq n < (τ ω : ℝ)}) =
        fun n : ℕ ↦ Real.exp (-∫ v in (0 : ℝ)..seq n, lam v) :=
      funext fun n ↦ hsurv ⟨seq n, hseq_nn n⟩
    rw [heq]
    exact ((survival_continuousOn hlam_int).continuousWithinAt ⟨hx.1.le, hx.2⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, .of_forall fun n ↦
        ⟨hseq_nn n, (hseq_lt n).le.trans hx.2⟩⟩)
  exact tendsto_nhds_unique ht1 ht2

private lemma map_tau_restrict_Ioc_eq {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) {lam : ℝ → ℝ} {t : ℝ≥0}
    (hlam_int : IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s)
    (hsurv : ∀ u : ℝ≥0, P.real {ω | (u : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(u : ℝ), lam s)) :
    (P.map (fun ω ↦ (τ ω : ℝ))).restrict (Set.Ioc (0 : ℝ) (t : ℝ)) =
      (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).withDensity
        (fun s ↦ ENNReal.ofReal (lam s * Real.exp (-∫ v in (0 : ℝ)..s, lam v))) := by
  let S : ℝ → ℝ := fun x ↦ Real.exp (-∫ v in (0 : ℝ)..x, lam v)
  let μ₁ := (P.map (fun ω ↦ (τ ω : ℝ))).restrict (Set.Ioc (0 : ℝ) (t : ℝ))
  let ν₁ := (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).withDensity
    (fun s ↦ ENNReal.ofReal (lam s * S s))
  have hτ_coe : Measurable (fun ω ↦ (τ ω : ℝ)) := NNReal.continuous_coe.measurable.comp hτ
  have hIoc_eq : ∀ b : ℝ≥0, b ≤ t → μ₁ (Set.Iic (b : ℝ)) = ν₁ (Set.Iic (b : ℝ)) := fun b hbt ↦ by
    have hnn_int : ∀ x ∈ Set.Ioc (0 : ℝ) (b : ℝ), 0 ≤ lam x * S x := fun x hx ↦
      mul_nonneg (hlam_nn x hx.1.le) (Real.exp_pos _).le
    have hlam_b : IntegrableOn lam (Set.Ioc (0 : ℝ) (b : ℝ)) volume :=
      hlam_int.1.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hbt))
    have hS_cont : ContinuousOn S (Set.uIcc (0 : ℝ) (b : ℝ)) := by
      rw [Set.uIcc_of_le b.coe_nonneg]
      exact (survival_continuousOn hlam_int).mono
        (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hbt))
    have hprod_int : IntegrableOn (fun s ↦ lam s * S s) (Set.Ioc (0 : ℝ) (b : ℝ)) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le b.coe_nonneg).mpr hlam_b).mul_continuousOn
        hS_cont |>.1
    have hν : ν₁ (Set.Iic (b : ℝ)) = ENNReal.ofReal (S 0 - S (b : ℝ)) := by
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Set.inter_comm, Set.Ioc_inter_Iic, min_eq_right (NNReal.coe_le_coe.mpr hbt),
        ← ofReal_integral_eq_lintegral_ofReal hprod_int
          (ae_restrict_of_forall_mem measurableSet_Ioc hnn_int)]
      have hftc := survival_exp_integral_ftc hlam_int (zero_le : (0 : ℝ≥0) ≤ b) hbt
      simp only [NNReal.coe_zero] at hftc
      rw [hftc]
    have hμ : μ₁ (Set.Iic (b : ℝ)) = ENNReal.ofReal (S 0 - S (b : ℝ)) := by
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioc_inter_Iic,
        min_eq_right (NNReal.coe_le_coe.mpr hbt), Measure.map_apply hτ_coe measurableSet_Ioc,
        show (fun ω ↦ (τ ω : ℝ)) ⁻¹' Set.Ioc 0 (b : ℝ) =
            {ω | (0 : ℝ) < τ ω} \ {ω | (b : ℝ) < τ ω} by
          ext ω; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_sdiff, Set.mem_ofPred_eq,
            not_lt]]
      have hsub : {ω | (b : ℝ) < τ ω} ⊆ {ω | (0 : ℝ) < τ ω} := fun ω hω ↦
        lt_of_le_of_lt b.coe_nonneg hω
      have hs0 : P.real {ω | (0 : ℝ) < τ ω} = S 0 := by
        simpa only [NNReal.coe_zero] using hsurv 0
      rw [measure_sdiff hsub (measurableSet_lt measurable_const hτ_coe).nullMeasurableSet
          (measure_ne_top P _), ← ofReal_measureReal (μ := P), ← ofReal_measureReal (μ := P),
        ← ENNReal.ofReal_sub _ measureReal_nonneg, hs0, hsurv b]
    rw [hμ, hν]
  refine Measure.ext_of_Iic μ₁ ν₁ fun x ↦ ?_
  rcases le_total x 0 with hx0 | hx0
  · have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ∩ Set.Iic x = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hy _; linarith [hy.1]
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, hsub, measure_empty,
      withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, hsub, Measure.restrict_empty, lintegral_zero_measure]
  · rcases le_total x (t : ℝ) with hxt | htx
    · exact hIoc_eq ⟨x, hx0⟩ (NNReal.coe_le_coe.mp hxt)
    · have hinter : Set.Ioc (0 : ℝ) (t : ℝ) ∩ Set.Iic x =
          Set.Ioc (0 : ℝ) (t : ℝ) ∩ Set.Iic (t : ℝ) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun ⟨hy, _⟩ ↦ ⟨hy, hy.2⟩, fun ⟨hy, _⟩ ↦ ⟨hy, hy.2.trans htx⟩⟩
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, hinter, Set.inter_comm,
        ← Measure.restrict_apply measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, hinter, Set.inter_comm,
        ← Measure.restrict_restrict measurableSet_Iic, ← withDensity_apply _ measurableSet_Iic]
      exact hIoc_eq t le_rfl

private lemma weighted_jump_term1_eq {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) {lam k : ℝ → ℝ} {u t : ℝ≥0}
    (hlam_int : IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s) (hk_meas : Measurable k)
    (hsurv : ∀ v : ℝ≥0, P.real {ω | (v : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(v : ℝ), lam s)) :
    ∫ ω in {ω | u < τ ω}, (defaultIndicator τ t ω * k (τ ω) -
        defaultIndicator τ u ω * k (τ ω)) ∂P =
      ∫ s in Set.Ioc (u : ℝ) (t : ℝ), Real.exp (-∫ v in (0 : ℝ)..s, lam v) * (lam s * k s) := by
  let S : ℝ → ℝ := fun x ↦ Real.exp (-∫ v in (0 : ℝ)..x, lam v)
  let A : Set Ω := {ω | u < τ ω}
  let B : Set Ω := {ω | u < τ ω ∧ τ ω ≤ t}
  have hτ_coe : Measurable (fun ω ↦ (τ ω : ℝ)) := NNReal.continuous_coe.measurable.comp hτ
  have hA_m : MeasurableSet A := hτ measurableSet_Ioi
  have hB_m : MeasurableSet B := (hτ measurableSet_Ioi).inter (hτ measurableSet_Iic)
  have hcongr : Set.EqOn
      (fun ω ↦ defaultIndicator τ t ω * k (τ ω) - defaultIndicator τ u ω * k (τ ω))
      (B.indicator fun ω ↦ k (τ ω)) A := fun ω hωA ↦ by
    dsimp only [A] at hωA
    dsimp only; rw [defaultIndicator_of_lt hωA, zero_mul, sub_zero]
    by_cases hωt : τ ω ≤ t
    · have hωB : ω ∈ B := ⟨hωA, hωt⟩
      rw [defaultIndicator_of_le hωt, one_mul, Set.indicator_of_mem hωB]
    · have hωnB : ω ∉ B := fun h ↦ hωt h.2
      rw [defaultIndicator_of_lt (not_le.mp hωt), zero_mul, Set.indicator_of_notMem hωnB]
  have hBpre : B = (fun ω ↦ (τ ω : ℝ)) ⁻¹' Set.Ioc (u : ℝ) (t : ℝ) := by
    ext ω; simp only [B, Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq, NNReal.coe_lt_coe,
      NNReal.coe_le_coe]
  have hsub_Ioc : Set.Ioc (u : ℝ) (t : ℝ) ⊆ Set.Ioc (0 : ℝ) (t : ℝ) :=
    Set.Ioc_subset_Ioc_left u.coe_nonneg
  have hlamS_ae : AEMeasurable (fun s ↦ lam s * S s) (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) :=
    (hlam_int.1.aestronglyMeasurable.aemeasurable).mul
      (((survival_continuousOn hlam_int).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc |>.aemeasurable)
  have hlamS_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))] (fun s ↦ lam s * S s) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      mul_nonneg (hlam_nn s hs.1.le) (Real.exp_pos _).le
  calc ∫ ω in A, (defaultIndicator τ t ω * k (τ ω) - defaultIndicator τ u ω * k (τ ω)) ∂P
      = ∫ ω in A, B.indicator (fun ω ↦ k (τ ω)) ω ∂P := setIntegral_congr_fun hA_m hcongr
    _ = ∫ ω in B, k (τ ω) ∂P := by
        rw [setIntegral_indicator hB_m, Set.inter_eq_right.mpr fun _ (h : _ ∈ B) ↦ h.1]
    _ = ∫ s in Set.Ioc (u : ℝ) (t : ℝ), k s ∂(P.map (fun ω ↦ (τ ω : ℝ))) := by
        rw [hBpre, setIntegral_map measurableSet_Ioc hk_meas.aestronglyMeasurable
          hτ_coe.aemeasurable]
    _ = ∫ s, (Set.Ioc (u : ℝ) (t : ℝ)).indicator k s
          ∂((P.map (fun ω ↦ (τ ω : ℝ))).restrict (Set.Ioc (0 : ℝ) (t : ℝ))) := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr hsub_Ioc]
    _ = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          (lam s * S s) * (Set.Ioc (u : ℝ) (t : ℝ)).indicator k s := by
        rw [map_tau_restrict_Ioc_eq hτ hlam_int hlam_nn hsurv,
          TauCeti.Probability.integral_withDensity_ofReal hlamS_ae hlamS_nn]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ rfl
    _ = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          (Set.Ioc (u : ℝ) (t : ℝ)).indicator (fun s ↦ S s * (lam s * k s)) s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        by_cases hs : s ∈ Set.Ioc (u : ℝ) (t : ℝ)
        · simp only [Set.indicator_of_mem hs]; ring
        · simp [hs]
    _ = ∫ s in Set.Ioc (u : ℝ) (t : ℝ), S s * (lam s * k s) := by
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm,
          Set.inter_eq_left.mpr hsub_Ioc]

private lemma weighted_jump_term2_eq {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) {lam k : ℝ → ℝ} {u t : ℝ≥0} (hut : u ≤ t)
    (hlam_int : IntervalIntegrable lam volume 0 (t : ℝ))
    (hk_int_u : IntervalIntegrable (fun s ↦ lam s * k s) volume 0 (u : ℝ))
    (hk_int_t : IntervalIntegrable (fun s ↦ lam s * k s) volume 0 (t : ℝ))
    (hsurv : ∀ v : ℝ≥0, P.real {ω | (v : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(v : ℝ), lam s)) :
    ∫ ω in {ω | u < τ ω}, (hazardCompensator (fun s ↦ lam s * k s) τ t ω -
        hazardCompensator (fun s ↦ lam s * k s) τ u ω) ∂P =
      ∫ s in Set.Ioc (u : ℝ) (t : ℝ), Real.exp (-∫ v in (0 : ℝ)..s, lam v) * (lam s * k s) := by
  let g : ℝ → ℝ := fun s ↦ lam s * k s
  let A : Set Ω := {ω | u < τ ω}
  let F : Ω → ℝ → ℝ := fun ω s ↦ if s ≤ (τ ω : ℝ) then g s else 0
  have hτ_coe : Measurable (fun ω ↦ (τ ω : ℝ)) := NNReal.continuous_coe.measurable.comp hτ
  have hA_m : MeasurableSet A := hτ measurableSet_Ioi
  have hF_split : ∀ ω ∈ A, hazardCompensator g τ t ω - hazardCompensator g τ u ω =
      ∫ s in Set.Ioc (u : ℝ) (t : ℝ), F ω s := fun ω hωA ↦ by
    dsimp only [A] at hωA
    have hum : (u : ℝ) ≤ (min t (τ ω) : ℝ≥0) := NNReal.coe_le_coe.mpr (le_min hut hωA.le)
    have hi1 : IntervalIntegrable g volume 0 (min t (τ ω) : ℝ≥0) :=
      hk_int_t.mono_set (by
        rw [Set.uIcc_of_le (NNReal.coe_nonneg _), Set.uIcc_of_le t.coe_nonneg]
        exact Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_left t (τ ω))))
    have hIoc_eq : Set.Ioc (u : ℝ) (min t (τ ω) : ℝ≥0) =
        Set.Ioc (u : ℝ) (t : ℝ) ∩ {s : ℝ | s ≤ (τ ω : ℝ)} := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, NNReal.coe_min,
        le_min_iff]; tauto
    have hms : MeasurableSet {s : ℝ | s ≤ (τ ω : ℝ)} :=
      measurableSet_le measurable_id measurable_const
    rw [hazardCompensator_apply, hazardCompensator_of_lt hωA,
      intervalIntegral.integral_interval_sub_left hi1 hk_int_u,
      intervalIntegral.integral_of_le hum, hIoc_eq, ← setIntegral_indicator hms]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    by_cases hs : s ≤ (τ ω : ℝ) <;> simp [F, hs]
  have hlamk_Ioc : Integrable g (volume.restrict (Set.Ioc (u : ℝ) (t : ℝ))) :=
    hk_int_t.1.mono_set (Set.Ioc_subset_Ioc_left u.coe_nonneg)
  have hF_int : Integrable (Function.uncurry F)
      ((P.restrict A).prod (volume.restrict (Set.Ioc (u : ℝ) (t : ℝ)))) := by
    have hF_set : MeasurableSet {p : Ω × ℝ | p.2 ≤ (τ p.1 : ℝ)} :=
      measurableSet_le measurable_snd (hτ_coe.comp measurable_fst)
    have hF_eq : Function.uncurry F =
        ({p : Ω × ℝ | p.2 ≤ (τ p.1 : ℝ)}).indicator (fun p ↦ g p.2) := by
      ext ⟨ω, s⟩; by_cases h : s ≤ (τ ω : ℝ) <;> simp [F, h]
    have hF_aesm : AEStronglyMeasurable (Function.uncurry F)
        ((P.restrict A).prod (volume.restrict (Set.Ioc (u : ℝ) (t : ℝ)))) := by
      rw [hF_eq]
      exact (hlamk_Ioc.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).indicator hF_set
    refine Integrable.mono'
      (Integrable.mul_prod (integrable_const (1 : ℝ)) hlamk_Ioc.norm) hF_aesm ?_
    refine .of_forall fun ⟨ω, s⟩ ↦ ?_
    dsimp only [F, Function.uncurry_apply_pair]
    split_ifs <;> simp
  rw [setIntegral_congr_fun hA_m hF_split, integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hms : MeasurableSet {ω | s ≤ (τ ω : ℝ)} := measurableSet_le measurable_const hτ_coe
  have hinter_ω : A ∩ {ω | s ≤ (τ ω : ℝ)} = {ω | s ≤ (τ ω : ℝ)} :=
    Set.inter_eq_right.mpr fun ω hω ↦ NNReal.coe_lt_coe.mp (lt_of_lt_of_le hs.1 hω)
  have hcongr_ω : Set.EqOn (fun ω ↦ F ω s)
      (({ω | s ≤ (τ ω : ℝ)}).indicator (fun _ ↦ g s)) A := fun ω _ ↦ by
    by_cases hω : s ≤ (τ ω : ℝ) <;> simp [F, hω]
  rw [setIntegral_congr_fun hA_m hcongr_ω, setIntegral_indicator hms, hinter_ω, setIntegral_const,
    smul_eq_mul, measureReal_ge_eq_surv hτ hlam_int hsurv ⟨lt_of_le_of_lt u.coe_nonneg hs.1, hs.2⟩]

/-- **Weighted jump-integral martingale theorem**: for a measurable default time `τ`, locally
interval-integrable nonnegative hazard rate `lam`, measurable weight `k` with `lam * k`
interval integrable on `[0, t]`, and exponential-integral survival
`P.real {ω | (t : ℝ) < τ ω} = exp (-∫ s in 0..t, lam s)`, `jumpWeightedMartingale lam k τ` is a
`(defaultFiltration hτ, P)`-martingale. -/
theorem martingale_jumpWeightedMartingale {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {lam k : ℝ → ℝ}
    (hlam_int : ∀ t : ℝ≥0, IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s)
    (hk_meas : Measurable k)
    (hk_int : ∀ t : ℝ≥0, IntervalIntegrable (fun s ↦ lam s * k s) volume 0 (t : ℝ))
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    Martingale (jumpWeightedMartingale lam k τ) (defaultFiltration hτ) P := by
  let S : ℝ → ℝ := fun x ↦ Real.exp (-∫ v in (0 : ℝ)..x, lam v)
  have hτ_coe : Measurable (fun ω ↦ (τ ω : ℝ)) := NNReal.continuous_coe.measurable.comp hτ
  have hτ0 : P {ω | τ ω = 0} = 0 := prob_eq_zero_of_surv hτ hsurv
  have hk_tau_int (t : ℝ≥0) : Integrable (fun ω ↦ defaultIndicator τ t ω * k (τ ω)) P := by
    have hlamS_ae :
        AEMeasurable (fun s ↦ lam s * S s) (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) :=
      (hlam_int t).1.aestronglyMeasurable.aemeasurable.mul
        (((survival_continuousOn (hlam_int t)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc |>.aemeasurable)
    have hlamS_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))] (fun s ↦ lam s * S s) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        mul_nonneg (hlam_nn s hs.1.le) (Real.exp_pos _).le
    have hS_cont : ContinuousOn S (Set.uIcc (0 : ℝ) (t : ℝ)) := by
      rw [Set.uIcc_of_le t.coe_nonneg]; exact survival_continuousOn (hlam_int t)
    have hprod_int :
        IntegrableOn (fun s ↦ (lam s * S s) * k s) (Set.Ioc (0 : ℝ) (t : ℝ)) volume := by
      have heq : (fun s ↦ (lam s * S s) * k s) = fun s ↦ (lam s * k s) * S s :=
        funext fun s ↦ by ring
      rw [heq]; exact ((hk_int t).mul_continuousOn hS_cont).1
    have hk_map : IntegrableOn k (Set.Ioc (0 : ℝ) (t : ℝ)) (P.map (fun ω ↦ (τ ω : ℝ))) := by
      change Integrable k ((P.map (fun ω ↦ (τ ω : ℝ))).restrict (Set.Ioc (0 : ℝ) (t : ℝ)))
      rw [map_tau_restrict_Ioc_eq hτ (hlam_int t) hlam_nn hsurv,
        TauCeti.Probability.integrable_withDensity_ofReal_iff hlamS_ae hlamS_nn]
      exact hprod_int
    have hInd_int : Integrable (fun ω ↦ (Set.Ioc (0 : ℝ) (t : ℝ)).indicator k (τ ω)) P :=
      (integrable_map_measure (hk_meas.indicator measurableSet_Ioc).aestronglyMeasurable
        hτ_coe.aemeasurable).mp ((integrable_indicator_iff measurableSet_Ioc).mpr hk_map)
    have hne0 : ∀ᵐ ω ∂P, τ ω ≠ 0 := ae_iff.mpr (by simpa only [not_not] using hτ0)
    refine hInd_int.congr (hne0.mono fun ω hω ↦ ?_)
    have hpos : 0 < (τ ω : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hω)
    dsimp only
    by_cases h : τ ω ≤ t
    · have hx : (τ ω : ℝ) ∈ Set.Ioc (0 : ℝ) (t : ℝ) := ⟨hpos, NNReal.coe_le_coe.mpr h⟩
      rw [Set.indicator_of_mem hx, defaultIndicator_of_le h, one_mul]
    · have hx : (τ ω : ℝ) ∉ Set.Ioc (0 : ℝ) (t : ℝ) := fun hx ↦ h (NNReal.coe_le_coe.mp hx.2)
      rw [Set.indicator_of_notMem hx, defaultIndicator_of_lt (not_le.mp h), zero_mul]
  have hint (t : ℝ≥0) : Integrable (jumpWeightedMartingale lam k τ t) P :=
    (hk_tau_int t).sub (integrable_hazardCompensator hτ (hk_int t))
  rw [(stronglyAdapted_jumpWeightedMartingale lam hk_meas hτ).martingale_iff_setIntegral_eq hint]
  intro u t hut E hE
  rcases defaultFiltration_preDefault_dichotomy hτ u hE with hdisj | hsub
  · refine setIntegral_congr_fun ((defaultFiltration hτ).le u E hE) fun ω hωE ↦ ?_
    have hle : τ ω ≤ u := by
      by_contra! hlt; exact Set.eq_empty_iff_forall_notMem.mp hdisj ω ⟨hωE, hlt⟩
    rw [jumpWeightedMartingale_of_le hle, jumpWeightedMartingale_of_le (hle.trans hut)]
  · let A : Set Ω := {ω | u < τ ω}
    have hA_m : MeasurableSet A := hτ measurableSet_Ioi
    have hEA_m : MeasurableSet (E \ A) := ((defaultFiltration hτ).le u E hE).diff hA_m
    have hE_split : E = (E \ A) ∪ A := by
      ext ω; by_cases hωA : ω ∈ A
      · simp [hωA, hsub hωA]
      · simp [hωA]
    have hEA_eq : ∫ ω in E \ A, jumpWeightedMartingale lam k τ t ω ∂P =
        ∫ ω in E \ A, jumpWeightedMartingale lam k τ u ω ∂P := by
      refine setIntegral_congr_fun hEA_m fun ω ⟨_, hωA⟩ ↦ ?_
      have hle : τ ω ≤ u := not_lt.mp hωA
      rw [jumpWeightedMartingale_of_le (hle.trans hut), jumpWeightedMartingale_of_le hle]
    have hA_diff : ∫ ω in A, (jumpWeightedMartingale lam k τ t ω -
        jumpWeightedMartingale lam k τ u ω) ∂P = 0 := by
      let f₁ : Ω → ℝ := fun ω ↦ defaultIndicator τ t ω * k (τ ω) - defaultIndicator τ u ω * k (τ ω)
      let f₂ : Ω → ℝ := fun ω ↦ hazardCompensator (fun s ↦ lam s * k s) τ t ω -
        hazardCompensator (fun s ↦ lam s * k s) τ u ω
      have hf₁_int : Integrable f₁ P := (hk_tau_int t).sub (hk_tau_int u)
      have hf₂_int : Integrable f₂ P :=
        (integrable_hazardCompensator hτ (hk_int t)).sub
          (integrable_hazardCompensator hτ (hk_int u))
      have hrew : (fun ω ↦ jumpWeightedMartingale lam k τ t ω -
          jumpWeightedMartingale lam k τ u ω) = fun ω ↦ f₁ ω - f₂ ω := funext fun ω ↦ by
        simp only [f₁, f₂, jumpWeightedMartingale_eq_sub_hazardCompensator]; ring
      rw [hrew, integral_sub hf₁_int.integrableOn hf₂_int.integrableOn,
        weighted_jump_term1_eq hτ (hlam_int t) hlam_nn hk_meas hsurv,
        weighted_jump_term2_eq hτ hut (hlam_int t) (hk_int u) (hk_int t) hsurv, sub_self]
    have hA_eq : ∫ ω in A, jumpWeightedMartingale lam k τ t ω ∂P =
        ∫ ω in A, jumpWeightedMartingale lam k τ u ω ∂P := by
      have hsub_A := integral_sub (hint t).integrableOn (hint u).integrableOn (μ := P.restrict A)
      linarith
    calc ∫ ω in E, jumpWeightedMartingale lam k τ u ω ∂P
        = ∫ ω in (E \ A) ∪ A, jumpWeightedMartingale lam k τ u ω ∂P := by rw [← hE_split]
      _ = (∫ ω in E \ A, jumpWeightedMartingale lam k τ u ω ∂P) +
            ∫ ω in A, jumpWeightedMartingale lam k τ u ω ∂P :=
          setIntegral_union disjoint_sdiff_self_left hA_m
            (hint u).integrableOn (hint u).integrableOn
      _ = (∫ ω in E \ A, jumpWeightedMartingale lam k τ t ω ∂P) +
            ∫ ω in A, jumpWeightedMartingale lam k τ t ω ∂P := by rw [hEA_eq, hA_eq]
      _ = ∫ ω in (E \ A) ∪ A, jumpWeightedMartingale lam k τ t ω ∂P :=
          (setIntegral_union disjoint_sdiff_self_left hA_m
            (hint t).integrableOn (hint t).integrableOn).symm
      _ = ∫ ω in E, jumpWeightedMartingale lam k τ t ω ∂P := by rw [← hE_split]

/-- Upgrade of `martingale_jumpWeightedMartingale` to `IsL2Martingale` when `k` is bounded on
every `[0, t]`. -/
theorem isL2Martingale_jumpWeightedMartingale {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {lam k : ℝ → ℝ}
    (hlam_int : ∀ t : ℝ≥0, IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s) (hk_meas : Measurable k)
    (hk_int : ∀ t : ℝ≥0, IntervalIntegrable (fun s ↦ lam s * k s) volume 0 (t : ℝ))
    (hk_bdd : ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ), |k s| ≤ C)
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    IsL2Martingale (defaultFiltration hτ) P (jumpWeightedMartingale lam k τ) :=
  ⟨martingale_jumpWeightedMartingale hτ hlam_int hlam_nn hk_meas hk_int hsurv,
    fun t ↦ let ⟨_, hC⟩ := hk_bdd t
      memLp_two_jumpWeightedMartingale hk_meas hτ (hk_int t) hC⟩

/-- **Compensated single-jump martingale theorem**: under deterministic nonnegative hazard rate
`lam` matching `P.real {ω | (t : ℝ) < τ ω} = exp (-∫ s in 0..t, lam s)`,
`compensatedJumpMartingale lam τ` is a `(defaultFiltration hτ, P)`-martingale. -/
theorem martingale_compensatedJumpMartingale {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {lam : ℝ → ℝ}
    (hlam_int : ∀ t : ℝ≥0, IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s)
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    Martingale (compensatedJumpMartingale lam τ) (defaultFiltration hτ) P := by
  rw [← jumpWeightedMartingale_one lam τ]
  exact martingale_jumpWeightedMartingale hτ hlam_int hlam_nn measurable_const
    (fun t ↦ by simpa only [mul_one] using hlam_int t) hsurv

/-- Upgrade of `martingale_compensatedJumpMartingale` to `IsL2Martingale`. -/
theorem isL2Martingale_compensatedJumpMartingale {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {lam : ℝ → ℝ}
    (hlam_int : ∀ t : ℝ≥0, IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s)
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    IsL2Martingale (defaultFiltration hτ) P (compensatedJumpMartingale lam τ) :=
  ⟨martingale_compensatedJumpMartingale hτ hlam_int hlam_nn hsurv,
    fun t ↦ memLp_two_compensatedJumpMartingale hτ (hlam_int t)⟩

private lemma surv_of_hasLaw_expMeasure {P : Measure Ω} {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    {r : ℝ} (hr : 0 < r) (hlaw : HasLaw (fun ω ↦ (τ ω : ℝ)) (expMeasure r) P) (t : ℝ≥0) :
    P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ _s in (0 : ℝ)..(t : ℝ), r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hτ_coe : Measurable (fun ω ↦ (τ ω : ℝ)) := NNReal.continuous_coe.measurable.comp hτ
  rw [show {ω | (t : ℝ) < τ ω} = (fun ω ↦ (τ ω : ℝ)) ⁻¹' Set.Ioi (t : ℝ) from rfl,
    ← map_measureReal_apply hτ_coe measurableSet_Ioi, hlaw.map_eq,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr (t : ℝ), ite_eq_left t.coe_nonneg,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Exponential-law specialization of `martingale_compensatedJumpMartingale` for `expMeasure r`. -/
theorem martingale_compensatedJumpMartingale_of_hasLaw_expMeasure {P : Measure Ω}
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {r : ℝ} (hr : 0 < r)
    (hlaw : HasLaw (fun ω ↦ (τ ω : ℝ)) (expMeasure r) P) :
    Martingale (compensatedJumpMartingale (fun _ ↦ r) τ) (defaultFiltration hτ) P := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure P := hlaw.isProbabilityMeasure
  exact martingale_compensatedJumpMartingale hτ (fun _ ↦ intervalIntegrable_const)
    (fun _ _ ↦ hr.le) (surv_of_hasLaw_expMeasure hτ hr hlaw)

/-- Exponential-law specialization of `martingale_jumpWeightedMartingale` for `expMeasure r`. -/
theorem martingale_jumpWeightedMartingale_of_hasLaw_expMeasure {P : Measure Ω}
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) {r : ℝ} (hr : 0 < r)
    (hlaw : HasLaw (fun ω ↦ (τ ω : ℝ)) (expMeasure r) P)
    {k : ℝ → ℝ} (hk_meas : Measurable k)
    (hk_int : ∀ t : ℝ≥0, IntervalIntegrable k volume 0 (t : ℝ)) :
    Martingale (jumpWeightedMartingale (fun _ ↦ r) k τ) (defaultFiltration hτ) P := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure P := hlaw.isProbabilityMeasure
  exact martingale_jumpWeightedMartingale hτ (fun _ ↦ intervalIntegrable_const)
    (fun _ _ ↦ hr.le) hk_meas (fun t ↦ (hk_int t).const_mul r)
    (surv_of_hasLaw_expMeasure hτ hr hlaw)

end HazardMartingaleProperty

/-! ### 3. Independent joins, progressive enlargement, and Girsanov-jump decoupling -/

section JoinsAndGirsanov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Lifting `compensatedJumpMartingale` to `progressiveEnlargement ℱ hτ` under independence. -/
theorem martingale_progressiveEnlargement_compensatedJumpMartingale
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, defaultFiltration hτ s) P)
    {lam : ℝ → ℝ} (hlam_int : ∀ t : ℝ≥0, IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s)
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    Martingale (compensatedJumpMartingale lam τ) (progressiveEnlargement ℱ hτ) P :=
  (isImmersed_progressiveEnlargement_right_of_indep hτ hInd).martingale
    (martingale_compensatedJumpMartingale hτ hlam_int hlam_nn hsurv)

/-- Lifting `jumpWeightedMartingale` to `progressiveEnlargement ℱ hτ` under independence. -/
theorem martingale_progressiveEnlargement_jumpWeightedMartingale
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, defaultFiltration hτ s) P)
    {lam k : ℝ → ℝ} (hlam_int : ∀ t : ℝ≥0, IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s) (hk_meas : Measurable k)
    (hk_int : ∀ t : ℝ≥0, IntervalIntegrable (fun s ↦ lam s * k s) volume 0 (t : ℝ))
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    Martingale (jumpWeightedMartingale lam k τ) (progressiveEnlargement ℱ hτ) P :=
  (isImmersed_progressiveEnlargement_right_of_indep hτ hInd).martingale
    (martingale_jumpWeightedMartingale hτ hlam_int hlam_nn hk_meas hk_int hsurv)

/-- Lifting `compensatedJumpMartingale` to an indexed independent join `Filtration.joinᵢ 𝒢`. -/
theorem martingale_joinᵢ_compensatedJumpMartingale {κ : Type*} {𝒢 : κ → Filtration ℝ≥0 mΩ}
    {P : Measure Ω} (hInd : iIndep (fun k ↦ ⨆ s, 𝒢 k s) P) (k₀ : κ)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) (hGk₀ : 𝒢 k₀ = defaultFiltration hτ)
    {lam : ℝ → ℝ} (hlam_int : ∀ t : ℝ≥0, IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s)
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    Martingale (compensatedJumpMartingale lam τ) (Filtration.joinᵢ 𝒢) P := by
  have : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  exact (hGk₀ ▸ martingale_compensatedJumpMartingale hτ hlam_int hlam_nn hsurv).joinᵢ_of_iIndep
    hInd k₀

/-- Lifting `jumpWeightedMartingale` to an indexed independent join `Filtration.joinᵢ 𝒢`. -/
theorem martingale_joinᵢ_jumpWeightedMartingale {κ : Type*} {𝒢 : κ → Filtration ℝ≥0 mΩ}
    {P : Measure Ω} (hInd : iIndep (fun k ↦ ⨆ s, 𝒢 k s) P) (k₀ : κ)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) (hGk₀ : 𝒢 k₀ = defaultFiltration hτ)
    {lam k : ℝ → ℝ} (hlam_int : ∀ t : ℝ≥0, IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s) (hk_meas : Measurable k)
    (hk_int : ∀ t : ℝ≥0, IntervalIntegrable (fun s ↦ lam s * k s) volume 0 (t : ℝ))
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    Martingale (jumpWeightedMartingale lam k τ) (Filtration.joinᵢ 𝒢) P := by
  have : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  exact (hGk₀ ▸ martingale_jumpWeightedMartingale hτ hlam_int hlam_nn hk_meas hk_int
    hsurv).joinᵢ_of_iIndep hInd k₀

private lemma withDensity_iIndep_of_iIndep {κ : Type*} {P : Measure Ω}
    {m : κ → MeasurableSpace Ω} (hm : ∀ k, m k ≤ mΩ) (hInd : iIndep m P) (k₀ : κ)
    {w : Ω → ℝ≥0∞} (hw_m : Measurable[m k₀] w) (hw_int : ∫⁻ ω, w ω ∂P = 1) :
    (∀ k, k ≠ k₀ → ∀ B, MeasurableSet[m k] B → P.withDensity w B = P B) ∧
      iIndep m (P.withDensity w) := by
  classical
  have : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  let m_rest : MeasurableSpace Ω := ⨆ k ∈ ({k₀} : Set κ)ᶜ, m k
  have hm_rest : m_rest ≤ mΩ := iSup₂_le fun k _ ↦ hm k
  have hInd_split : Indep (m k₀) m_rest P :=
    indep_iSup_of_disjoint hm hInd (disjoint_compl_right : Disjoint ({k₀} : Set κ) ({k₀} : Set κ)ᶜ)
      |> fun h ↦ by simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left] using h
  have hQ_rest (E₁ : Set Ω) (hE₁m : MeasurableSet[m_rest] E₁) :
      P.withDensity w E₁ = P E₁ := by
    have hE₁ : MeasurableSet[mΩ] E₁ := hm_rest E₁ hE₁m
    have heq : E₁.indicator w = fun ω ↦ w ω * E₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
      funext fun ω ↦ by by_cases h : ω ∈ E₁ <;> simp [h]
    rw [withDensity_apply _ hE₁, ← lintegral_indicator hE₁, heq,
      lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        (hm k₀) hm_rest hInd_split hw_m (measurable_const.indicator hE₁m),
      hw_int, one_mul, lintegral_indicator hE₁, setLIntegral_one]
  have hQ_ne (k : κ) (hk : k ≠ k₀) (B : Set Ω) (hB : MeasurableSet[m k] B) :
      P.withDensity w B = P B :=
    hQ_rest B (le_iSup₂ (f := fun j (_ : j ∈ ({k₀} : Set κ)ᶜ) ↦ m j) k hk B hB)
  refine ⟨hQ_ne, (iIndep_iff m (P.withDensity w)).mpr fun S A hA ↦ ?_⟩
  by_cases hk₀ : k₀ ∈ S
  · let E₀ : Set Ω := A k₀
    let E₁ : Set Ω := ⋂ k ∈ S.erase k₀, A k
    have hE₀m : MeasurableSet[m k₀] E₀ := hA k₀ hk₀
    have hE₁m_rest : MeasurableSet[m_rest] E₁ :=
      Finset.measurableSet_biInter (S.erase k₀) fun k hk ↦
        le_iSup₂ (f := fun j (_ : j ∈ ({k₀} : Set κ)ᶜ) ↦ m j) k (Finset.ne_of_mem_erase hk) _
          (hA k (Finset.mem_of_mem_erase hk))
    have hE₀ : MeasurableSet[mΩ] E₀ := hm k₀ E₀ hE₀m
    have hE₁ : MeasurableSet[mΩ] E₁ := hm_rest E₁ hE₁m_rest
    have hInter_eq : (⋂ k ∈ S, A k) = E₀ ∩ E₁ := by
      ext ω; simp only [E₀, E₁, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨h k₀ hk₀, fun k hk ↦ h k (Finset.mem_of_mem_erase hk)⟩,
        fun ⟨h0, h1⟩ k hk ↦
          if hkk : k = k₀ then hkk ▸ h0 else h1 k (Finset.mem_erase.mpr ⟨hkk, hk⟩)⟩
    have hprod_ind : (E₀ ∩ E₁).indicator w =
        fun ω ↦ E₀.indicator w ω * E₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := funext fun ω ↦ by
      by_cases h0 : ω ∈ E₀ <;> by_cases h1 : ω ∈ E₁ <;> simp [h0, h1]
    rw [hInter_eq, withDensity_apply _ (hE₀.inter hE₁), ← lintegral_indicator (hE₀.inter hE₁),
      hprod_ind, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        (hm k₀) hm_rest hInd_split (hw_m.indicator hE₀m) (measurable_const.indicator hE₁m_rest),
      lintegral_indicator hE₀, ← withDensity_apply _ hE₀, lintegral_indicator hE₁, setLIntegral_one,
      hInd.meas_biInter (S := S.erase k₀) (fun k hk ↦ hA k (Finset.mem_of_mem_erase hk)),
      Finset.prod_congr rfl fun k hk ↦ (hQ_ne k (Finset.ne_of_mem_erase hk) (A k)
        (hA k (Finset.mem_of_mem_erase hk))).symm,
      ← Finset.mul_prod_erase S (fun k ↦ P.withDensity w (A k)) hk₀]
  · have hE₁m_rest : MeasurableSet[m_rest] (⋂ k ∈ S, A k) :=
      Finset.measurableSet_biInter S fun k hk ↦
        le_iSup₂ (f := fun j (_ : j ∈ ({k₀} : Set κ)ᶜ) ↦ m j) k
          (fun h ↦ hk₀ (by subst h; exact hk)) _ (hA k hk)
    rw [hQ_rest _ hE₁m_rest, hInd.meas_biInter (S := S) hA]
    exact Finset.prod_congr rfl fun k hk ↦
      (hQ_ne k (fun h ↦ hk₀ (by subst h; exact hk)) (A k) (hA k hk)).symm

/-- Tilting by `θ * W T` preserves binary independence of `(⨆ s, ℱ s)` and `(⨆ s, ℋ s)`. -/
theorem tilted_indep_of_indep {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) (θ : ℝ) (T : ℝ≥0) :
    Indep (⨆ s, ℱ s) (⨆ s, ℋ s) (P.tilted (fun ω ↦ θ * W T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [hW.tilted_mul_eval_eq_withDensity θ T,
    show (P.withDensity fun ω ↦ ENNReal.ofReal (exponentialMartingale θ W T ω)) =
      productDecouplingMeasure P (exponentialMartingale θ W T) (fun _ ↦ 1) from by
      simp [productDecouplingMeasure_def]]
  exact indep_productDecouplingMeasure_of_indep (iSup_le ℱ.le) (iSup_le ℋ.le) hInd
    ((hW.adapted.stronglyAdapted_exponentialMartingale θ T).measurable.mono (le_iSup ℱ T) le_rfl)
    measurable_const (.of_forall fun ω ↦ (exponentialMartingale_pos θ W T ω).le)
    (.of_forall fun _ ↦ zero_le_one) (hW.integrable_exponentialMartingale θ T)
    (integrable_const 1) (hW.integral_exponentialMartingale θ T) (by simp)

/-- Tilting by `θ * W T` preserves mutual independence of an indexed family of filtrations. -/
theorem tilted_iIndep_of_iIndep {κ : Type*} {𝒢 : κ → Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hInd : iIndep (fun k ↦ ⨆ s, 𝒢 k s) P) (k₀ : κ)
    (hW : IsFilteredPreBrownianReal (𝒢 k₀) W P) (θ : ℝ) (T : ℝ≥0) :
    iIndep (fun k ↦ ⨆ s, 𝒢 k s) (P.tilted (fun ω ↦ θ * W T ω)) := by
  have : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  have hw_m : Measurable[⨆ s, 𝒢 k₀ s]
      (fun ω ↦ ENNReal.ofReal (exponentialMartingale θ W T ω)) :=
    ((hW.adapted.stronglyAdapted_exponentialMartingale θ T).measurable.mono
      (le_iSup (𝒢 k₀) T) le_rfl).ennreal_ofReal
  have hw_int : ∫⁻ ω, ENNReal.ofReal (exponentialMartingale θ W T ω) ∂P = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hW.integrable_exponentialMartingale θ T)
        (.of_forall fun ω ↦ (exponentialMartingale_pos θ W T ω).le),
      hW.integral_exponentialMartingale θ T, ENNReal.ofReal_one]
  rw [hW.tilted_mul_eval_eq_withDensity θ T]
  exact (withDensity_iIndep_of_iIndep (fun k ↦ iSup_le (𝒢 k).le) hInd k₀ hw_m hw_int).2

/-- Under independence of `(⨆ s, ℱ s)` and `(⨆ s, ℋ s)`, `P.tilted (fun ω ↦ θ * W T ω)` agrees
with `P` on every `ℋ t`. -/
theorem tilted_eq_on_indep_filtration {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) (θ : ℝ) (T : ℝ≥0) :
    ∀ t A, MeasurableSet[ℋ t] A → P.tilted (fun ω ↦ θ * W T ω) A = P A := fun t A hA ↦ by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have heq := productDecouplingMeasure_eq_withDensity_right (iSup_le ℱ.le) (iSup_le ℋ.le) hInd
    ((hW.adapted.stronglyAdapted_exponentialMartingale θ T).measurable.mono (le_iSup ℱ T) le_rfl)
    measurable_const (.of_forall fun ω ↦ (exponentialMartingale_pos θ W T ω).le)
    (.of_forall fun _ ↦ zero_le_one) (hW.integrable_exponentialMartingale θ T)
    (hW.integral_exponentialMartingale θ T) (le_iSup ℋ t _ hA)
  rw [hW.tilted_mul_eval_eq_withDensity θ T,
    show (P.withDensity fun ω ↦ ENNReal.ofReal (exponentialMartingale θ W T ω)) =
      productDecouplingMeasure P (exponentialMartingale θ W T) (fun _ ↦ 1) from by
      simp [productDecouplingMeasure_def], heq]
  simp

/-- Under `Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P`, `t ↦ W t ω - θ * (min t T : ℝ≥0)` is filtered
pre-Brownian relative to `ℱ.join₂ ℋ` under `P.tilted (fun ω ↦ θ * W T ω)`. -/
theorem isFilteredPreBrownianReal_join₂_tilted {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) (θ : ℝ) (T : ℝ≥0) :
    IsFilteredPreBrownianReal (ℱ.join₂ ℋ) (fun t ω ↦ W t ω - θ * (min t T : ℝ≥0))
      (P.tilted (fun ω ↦ θ * W T ω)) := by
  let Q := P.tilted (fun ω ↦ θ * W T ω)
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω - θ * (min t T : ℝ≥0)
  have hW_Q : IsFilteredPreBrownianReal ℱ X Q := hW.sub_mul_min_tilted_mul_eval θ T
  have hInd_Q : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) Q := tilted_indep_of_indep hW hInd θ T
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure Q := isProbabilityMeasure_tilted (hW.integrable_exp_mul_eval θ T)
  refine Adapted.isFilteredPreBrownianReal
    (fun t ↦ (hW_Q.adapted t).mono (ℱ.le_join₂_left ℋ t) le_rfl)
    hW_Q.eval_zero_ae_eq_zero (fun _ _ hst ↦ hW_Q.hasLaw_sub_of_le hst) fun s t hst ↦ ?_
  have hm_inc : MeasurableSpace.comap (X t - X s) inferInstance ≤ ⨆ u, ℱ u :=
    ((hW_Q.adapted t).sub ((hW_Q.adapted s).mono (ℱ.mono hst) le_rfl)).comap_le.trans
      (le_iSup ℱ t)
  have h1 : Indep (ℱ s) (MeasurableSpace.comap (X t - X s) inferInstance) Q :=
    (hW_Q.indep_sub hst).symm
  have h2 : Indep (ℋ s) (ℱ s ⊔ MeasurableSpace.comap (X t - X s) inferInstance) Q :=
    (indep_of_indep_of_le hInd_Q (sup_le (le_iSup ℱ s) hm_inc) (le_iSup ℋ s)).symm
  exact (Indep.sup_left h1 h2 (ℱ.le s) (ℋ.le s) (hm_inc.trans (iSup_le ℱ.le))).symm

/-- Every `(ℋ, P)`-martingale remains an `(ℱ.join₂ ℋ, Q)`-martingale under the Brownian
Girsanov tilt `Q = P.tilted (fun ω ↦ θ * W T ω)`. -/
theorem martingale_join₂_tilted_of_indep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P)
    (θ : ℝ) (T : ℝ≥0) {M : ℝ≥0 → Ω → E} (hM : Martingale M ℋ P) :
    Martingale M (ℱ.join₂ ℋ) (P.tilted (fun ω ↦ θ * W T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure (P.tilted (fun ω ↦ θ * W T ω)) :=
    isProbabilityMeasure_tilted (hW.integrable_exp_mul_eval θ T)
  exact (hM.of_measure_eq_on_filtration
    (tilted_eq_on_indep_filtration hW hInd θ T)).join₂_right_of_indep
    (tilted_indep_of_indep hW hInd θ T)

/-- **Girsanov-Jump Decoupling Theorem**: for `(ℱ, P)`-filtered pre-Brownian `W` with
`(⨆ s, ℱ s)` and `(⨆ s, ℋ s)` `P`-independent, under `Q = P.tilted (fun ω ↦ θ * W T ω)`:
1. `Q ≪ P`, `P ≪ Q`, and `IsProbabilityMeasure Q`;
2. `Q` agrees with `P` on `ℋ t` for every `t : ℝ≥0`;
3. `(⨆ s, ℱ s)` and `(⨆ s, ℋ s)` remain `Q`-independent;
4. `t ↦ W t ω - θ * (min t T : ℝ≥0)` is `(ℱ.join₂ ℋ, Q)`-filtered pre-Brownian, both `ℱ` and `ℋ`
   are immersed in `ℱ.join₂ ℋ` under `Q`, and every `(ℋ, P)`-martingale is an
   `(ℱ.join₂ ℋ, Q)`-martingale. -/
theorem tilted_independent_join_martingale {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) (θ : ℝ) (T : ℝ≥0) :
    let Q := P.tilted (fun ω ↦ θ * W T ω)
    Q ≪ P ∧ P ≪ Q ∧ IsProbabilityMeasure Q ∧
      (∀ t A, MeasurableSet[ℋ t] A → Q A = P A) ∧
      Indep (⨆ s, ℱ s) (⨆ s, ℋ s) Q ∧
      IsFilteredPreBrownianReal (ℱ.join₂ ℋ) (fun t ω ↦ W t ω - θ * (min t T : ℝ≥0)) Q ∧
      IsImmersed ℱ (ℱ.join₂ ℋ) Q ∧ IsImmersed ℋ (ℱ.join₂ ℋ) Q ∧
      (∀ {M : ℝ≥0 → Ω → ℝ}, Martingale M ℋ P → Martingale M (ℱ.join₂ ℋ) Q) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure (P.tilted (fun ω ↦ θ * W T ω)) :=
    isProbabilityMeasure_tilted (hW.integrable_exp_mul_eval θ T)
  have hInd_Q := tilted_indep_of_indep hW hInd θ T
  exact ⟨tilted_absolutelyContinuous P _,
    absolutelyContinuous_tilted (hW.integrable_exp_mul_eval θ T),
    inferInstance, tilted_eq_on_indep_filtration hW hInd θ T, hInd_Q,
    isFilteredPreBrownianReal_join₂_tilted hW hInd θ T,
    isImmersed_join₂_left_of_indep hInd_Q, isImmersed_join₂_right_of_indep hInd_Q,
    fun hM ↦ martingale_join₂_tilted_of_indep hW hInd θ T hM⟩

/-- `compensatedJumpMartingale` remains a martingale on `progressiveEnlargement ℱ hτ` under the
Girsanov-tilted measure `P.tilted (fun ω ↦ θ * W T ω)`. -/
theorem martingale_progressiveEnlargement_tilted_compensatedJump
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, defaultFiltration hτ s) P) (θ : ℝ) (T : ℝ≥0)
    {lam : ℝ → ℝ} (hlam_int : ∀ t : ℝ≥0, IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s)
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    Martingale (compensatedJumpMartingale lam τ) (progressiveEnlargement ℱ hτ)
      (P.tilted (fun ω ↦ θ * W T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [progressiveEnlargement_def]
  exact martingale_join₂_tilted_of_indep hW hInd θ T
    (martingale_compensatedJumpMartingale hτ hlam_int hlam_nn hsurv)

/-- `jumpWeightedMartingale` remains a martingale on `progressiveEnlargement ℱ hτ` under the
Girsanov-tilted measure `P.tilted (fun ω ↦ θ * W T ω)`. -/
theorem martingale_progressiveEnlargement_tilted_jumpWeighted
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, defaultFiltration hτ s) P) (θ : ℝ) (T : ℝ≥0)
    {lam k : ℝ → ℝ} (hlam_int : ∀ t : ℝ≥0, IntervalIntegrable lam volume 0 (t : ℝ))
    (hlam_nn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ lam s) (hk_meas : Measurable k)
    (hk_int : ∀ t : ℝ≥0, IntervalIntegrable (fun s ↦ lam s * k s) volume 0 (t : ℝ))
    (hsurv : ∀ t : ℝ≥0, P.real {ω | (t : ℝ) < τ ω} = Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), lam s)) :
    Martingale (jumpWeightedMartingale lam k τ) (progressiveEnlargement ℱ hτ)
      (P.tilted (fun ω ↦ θ * W T ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [progressiveEnlargement_def]
  exact martingale_join₂_tilted_of_indep hW hInd θ T
    (martingale_jumpWeightedMartingale hτ hlam_int hlam_nn hk_meas hk_int hsurv)

end JoinsAndGirsanov

/-! ### 4. Canonical nontrivial jump-diffusion product witness -/

section JumpDiffusionProduct

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}

/-- Product probability measure `P₀ ⊗ (Exp(rB) ⊗ Exp(rC))` on `Ω₀ × ℝ × ℝ`. -/
def jumpDiffusionMeasure (P₀ : Measure Ω₀) (rB rC : ℝ) : Measure (Ω₀ × ℝ × ℝ) :=
  P₀.prod ((expMeasure rB).prod (expMeasure rC))

theorem jumpDiffusionMeasure_def (P₀ : Measure Ω₀) (rB rC : ℝ) :
    jumpDiffusionMeasure P₀ rB rC = P₀.prod ((expMeasure rB).prod (expMeasure rC)) := rfl

@[simp, grind =]
theorem jumpDiffusionMeasure_prod (P₀ : Measure Ω₀) (rB rC : ℝ) (hrB : 0 < rB)
    (hrC : 0 < rC) (A : Set Ω₀) (B C : Set ℝ) :
    jumpDiffusionMeasure P₀ rB rC (A ×ˢ (B ×ˢ C)) =
      P₀ A * (expMeasure rB B * expMeasure rC C) := by
  have : IsProbabilityMeasure (expMeasure rB) := isProbabilityMeasure_expMeasure hrB
  have : IsProbabilityMeasure (expMeasure rC) := isProbabilityMeasure_expMeasure hrC
  rw [jumpDiffusionMeasure_def, Measure.prod_prod, Measure.prod_prod]

theorem isProbabilityMeasure_jumpDiffusionMeasure (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {rB rC : ℝ} (hrB : 0 < rB) (hrC : 0 < rC) :
    IsProbabilityMeasure (jumpDiffusionMeasure P₀ rB rC) := by
  have : IsProbabilityMeasure (expMeasure rB) := isProbabilityMeasure_expMeasure hrB
  have : IsProbabilityMeasure (expMeasure rC) := isProbabilityMeasure_expMeasure hrC
  rw [jumpDiffusionMeasure_def]; infer_instance

/-- First-coordinate lift of a Brownian process `W₀ : ℝ≥0 → Ω₀ → ℝ` to `Ω₀ × ℝ × ℝ`. -/
def jumpDiffusionBrownian (W₀ : ℝ≥0 → Ω₀ → ℝ) (t : ℝ≥0) (ω : Ω₀ × ℝ × ℝ) : ℝ := W₀ t ω.1

theorem jumpDiffusionBrownian_def (W₀ : ℝ≥0 → Ω₀ → ℝ) :
    jumpDiffusionBrownian W₀ = fun t ω ↦ W₀ t ω.1 := rfl

@[simp, grind =]
theorem jumpDiffusionBrownian_apply (W₀ : ℝ≥0 → Ω₀ → ℝ) (t : ℝ≥0) (ω : Ω₀ × ℝ × ℝ) :
    jumpDiffusionBrownian W₀ t ω = W₀ t ω.1 := rfl

/-- First exponential jump time `τ_B(ω) = max(ω.2.1, 0)` on `Ω₀ × ℝ × ℝ`. -/
def jumpDiffusionTimeB (ω : Ω₀ × ℝ × ℝ) : ℝ≥0 := ω.2.1.toNNReal

theorem jumpDiffusionTimeB_def :
    (jumpDiffusionTimeB : Ω₀ × ℝ × ℝ → ℝ≥0) = fun ω ↦ ω.2.1.toNNReal := rfl

@[simp, grind =]
theorem jumpDiffusionTimeB_apply (ω : Ω₀ × ℝ × ℝ) : jumpDiffusionTimeB ω = ω.2.1.toNNReal := rfl

/-- Second exponential jump time `τ_C(ω) = max(ω.2.2, 0)` on `Ω₀ × ℝ × ℝ`. -/
def jumpDiffusionTimeC (ω : Ω₀ × ℝ × ℝ) : ℝ≥0 := ω.2.2.toNNReal

theorem jumpDiffusionTimeC_def :
    (jumpDiffusionTimeC : Ω₀ × ℝ × ℝ → ℝ≥0) = fun ω ↦ ω.2.2.toNNReal := rfl

@[simp, grind =]
theorem jumpDiffusionTimeC_apply (ω : Ω₀ × ℝ × ℝ) : jumpDiffusionTimeC ω = ω.2.2.toNNReal := rfl

/-- Lift of a base filtration `ℱ₀` on `Ω₀` to `Ω₀ × ℝ × ℝ` via `Prod.fst`. -/
def jumpDiffusionFiltration (ℱ₀ : Filtration ℝ≥0 mΩ₀) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω₀ × ℝ × ℝ)) where
  seq t := (ℱ₀ t).comap Prod.fst
  mono' _ _ hst := MeasurableSpace.comap_mono (ℱ₀.mono hst)
  le' t := (MeasurableSpace.comap_mono (ℱ₀.le t)).trans measurable_fst.comap_le

theorem jumpDiffusionFiltration_def (ℱ₀ : Filtration ℝ≥0 mΩ₀) :
    jumpDiffusionFiltration ℱ₀ =
      ⟨fun t ↦ (ℱ₀ t).comap Prod.fst, fun _ _ hst ↦ MeasurableSpace.comap_mono (ℱ₀.mono hst),
        fun t ↦ (MeasurableSpace.comap_mono (ℱ₀.le t)).trans measurable_fst.comap_le⟩ := rfl

@[simp, grind =]
theorem jumpDiffusionFiltration_apply (ℱ₀ : Filtration ℝ≥0 mΩ₀) (t : ℝ≥0) :
    jumpDiffusionFiltration ℱ₀ t = (ℱ₀ t).comap Prod.fst := rfl

private lemma measurable_jumpDiffusionTimeB :
    Measurable (jumpDiffusionTimeB : Ω₀ × ℝ × ℝ → ℝ≥0) :=
  continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_snd)

private lemma measurable_jumpDiffusionTimeC :
    Measurable (jumpDiffusionTimeC : Ω₀ × ℝ × ℝ → ℝ≥0) :=
  continuous_real_toNNReal.measurable.comp (measurable_snd.comp measurable_snd)

private lemma isFilteredPreBrownianReal_jumpDiffusionBrownian {P₀ : Measure Ω₀}
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {W₀ : ℝ≥0 → Ω₀ → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ₀ W₀ P₀) {rB rC : ℝ} (hrB : 0 < rB) (hrC : 0 < rC) :
    IsFilteredPreBrownianReal (jumpDiffusionFiltration ℱ₀) (jumpDiffusionBrownian W₀)
      (jumpDiffusionMeasure P₀ rB rC) := by
  have : IsProbabilityMeasure P₀ := (hW₀.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure rB) := isProbabilityMeasure_expMeasure hrB
  have : IsProbabilityMeasure (expMeasure rC) := isProbabilityMeasure_expMeasure hrC
  have hfst : MeasurePreserving Prod.fst (jumpDiffusionMeasure P₀ rB rC) P₀ := measurePreserving_fst
  refine Adapted.isFilteredPreBrownianReal
    (fun t ↦ (hW₀.adapted t).comp (comap_measurable Prod.fst))
    (hfst.quasiMeasurePreserving.ae hW₀.eval_zero_ae_eq_zero)
    (fun s t hst ↦ (hW₀.hasLaw_sub_of_le hst).comp hfst.hasLaw) fun s t hst ↦ ?_
  rw [Indep_iff]
  rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
  have hUm : MeasurableSet ((W₀ t - W₀ s) ⁻¹' U) :=
    (hW₀.adapted.measurable.sub hW₀.adapted.measurable) hU
  have hpre1 : (jumpDiffusionBrownian W₀ t - jumpDiffusionBrownian W₀ s) ⁻¹' U =
      Prod.fst ⁻¹' ((W₀ t - W₀ s) ⁻¹' U) := rfl
  have hpre : ((jumpDiffusionBrownian W₀ t - jumpDiffusionBrownian W₀ s) ⁻¹' U) ∩ (Prod.fst ⁻¹' V) =
      Prod.fst ⁻¹' (((W₀ t - W₀ s) ⁻¹' U) ∩ V) := by ext ω; rfl
  rw [hpre, hpre1, hfst.measure_preimage (hUm.inter (ℱ₀.le s V hV)).nullMeasurableSet,
    hfst.measure_preimage hUm.nullMeasurableSet,
    hfst.measure_preimage (ℱ₀.le s V hV).nullMeasurableSet]
  exact (Indep_iff _ _ P₀).1 (hW₀.indep_sub hst) _ _ ⟨U, hU, rfl⟩ hV

private lemma hasLaw_jumpDiffusionTimeB (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {rB rC : ℝ} (hrB : 0 < rB) (hrC : 0 < rC) :
    HasLaw (fun ω : Ω₀ × ℝ × ℝ ↦ (jumpDiffusionTimeB ω : ℝ)) (expMeasure rB)
      (jumpDiffusionMeasure P₀ rB rC) := by
  have : IsProbabilityMeasure (expMeasure rB) := isProbabilityMeasure_expMeasure hrB
  have : IsProbabilityMeasure (expMeasure rC) := isProbabilityMeasure_expMeasure hrC
  have hmp : MeasurePreserving (fun ω : Ω₀ × ℝ × ℝ ↦ ω.2.1) (jumpDiffusionMeasure P₀ rB rC)
      (expMeasure rB) := measurePreserving_fst.comp measurePreserving_snd
  refine hmp.hasLaw.congr ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_pos_expMeasure rB)] with ω hω
  exact Real.coe_toNNReal ω.2.1 hω.le

private lemma hasLaw_jumpDiffusionTimeC (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {rB rC : ℝ} (hrB : 0 < rB) (hrC : 0 < rC) :
    HasLaw (fun ω : Ω₀ × ℝ × ℝ ↦ (jumpDiffusionTimeC ω : ℝ)) (expMeasure rC)
      (jumpDiffusionMeasure P₀ rB rC) := by
  have : IsProbabilityMeasure (expMeasure rB) := isProbabilityMeasure_expMeasure hrB
  have : IsProbabilityMeasure (expMeasure rC) := isProbabilityMeasure_expMeasure hrC
  have hmp : MeasurePreserving (fun ω : Ω₀ × ℝ × ℝ ↦ ω.2.2) (jumpDiffusionMeasure P₀ rB rC)
      (expMeasure rC) := measurePreserving_snd.comp measurePreserving_snd
  refine hmp.hasLaw.congr ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_pos_expMeasure rC)] with ω hω
  exact Real.coe_toNNReal ω.2.2 hω.le

private lemma defaultFiltration_toNNReal_le_comap {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) :
    (⨆ s, defaultFiltration (continuous_real_toNNReal.measurable.comp hf) s) ≤
      MeasurableSpace.comap f inferInstance := by
  refine iSup_le fun s ↦ ?_
  rw [defaultFiltration_apply]
  refine iSup₂_le fun u _ ↦ ?_
  have hu : Measurable[MeasurableSpace.comap f inferInstance]
      (defaultIndicator (fun x ↦ (f x).toNNReal) u) := by
    rw [defaultIndicator_eq_indicator]
    exact (measurable_const (a := (1 : ℝ))).indicator
      ⟨Set.Iic (u : ℝ), measurableSet_Iic, by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
          Real.toNNReal_le_iff_le_coe]⟩
  exact hu.comap_le

private lemma iIndep_jumpDiffusion_components (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {rB rC : ℝ} (hrB : 0 < rB) (hrC : 0 < rC) :
    iIndep (fun i : Fin 3 ↦ match i with
      | 0 => MeasurableSpace.comap (Prod.fst : Ω₀ × ℝ × ℝ → Ω₀) inferInstance
      | 1 => MeasurableSpace.comap (fun ω : Ω₀ × ℝ × ℝ ↦ ω.2.1) inferInstance
      | 2 => MeasurableSpace.comap (fun ω : Ω₀ × ℝ × ℝ ↦ ω.2.2) inferInstance)
      (jumpDiffusionMeasure P₀ rB rC) := by
  have : IsProbabilityMeasure (expMeasure rB) := isProbabilityMeasure_expMeasure hrB
  have : IsProbabilityMeasure (expMeasure rC) := isProbabilityMeasure_expMeasure hrC
  have : IsProbabilityMeasure (jumpDiffusionMeasure P₀ rB rC) :=
    isProbabilityMeasure_jumpDiffusionMeasure P₀ hrB hrC
  rw [iIndep_iff]
  intro S A hA
  let B (i : Fin 3) : Set (Ω₀ × ℝ × ℝ) := if i ∈ S then A i else Set.univ
  have hB0 : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] (B 0) := by
    by_cases h : (0 : Fin 3) ∈ S <;> simp [B, h, hA]
  have hB1 : MeasurableSet[MeasurableSpace.comap (fun ω : Ω₀ × ℝ × ℝ ↦ ω.2.1) inferInstance]
      (B 1) := by
    by_cases h : (1 : Fin 3) ∈ S <;> simp [B, h, hA]
  have hB2 : MeasurableSet[MeasurableSpace.comap (fun ω : Ω₀ × ℝ × ℝ ↦ ω.2.2) inferInstance]
      (B 2) := by
    by_cases h : (2 : Fin 3) ∈ S <;> simp [B, h, hA]
  rcases hB0 with ⟨S₀, _, hS₀eq⟩; rcases hB1 with ⟨S₁, _, hS₁eq⟩; rcases hB2 with ⟨S₂, _, hS₂eq⟩
  have hInter : (⋂ i ∈ S, A i) = S₀ ×ˢ (S₁ ×ˢ S₂) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_prod]
    have h0 : ω.1 ∈ S₀ ↔ ω ∈ B 0 := by rw [← hS₀eq]; rfl
    have h1 : ω.2.1 ∈ S₁ ↔ ω ∈ B 1 := by rw [← hS₁eq]; rfl
    have h2 : ω.2.2 ∈ S₂ ↔ ω ∈ B 2 := by rw [← hS₂eq]; rfl
    rw [h0, h1, h2]
    constructor
    · intro h
      refine ⟨by by_cases hi : (0 : Fin 3) ∈ S <;> simp [B, hi, h],
        by by_cases hi : (1 : Fin 3) ∈ S <;> simp [B, hi, h],
        by by_cases hi : (2 : Fin 3) ∈ S <;> simp [B, hi, h]⟩
    · rintro ⟨hb0, hb1, hb2⟩ i hi; fin_cases i <;> dsimp only at hi
      · rw [show B 0 = A 0 from ite_eq_left hi] at hb0; exact hb0
      · rw [show B 1 = A 1 from ite_eq_left hi] at hb1; exact hb1
      · rw [show B 2 = A 2 from ite_eq_left hi] at hb2; exact hb2
  have hP0 : jumpDiffusionMeasure P₀ rB rC (B 0) = P₀ S₀ := by
    rw [← hS₀eq, show Prod.fst ⁻¹' S₀ = S₀ ×ˢ (Set.univ ×ˢ Set.univ) by ext; simp,
      jumpDiffusionMeasure_prod P₀ rB rC hrB hrC]
    simp only [measure_univ, mul_one]
  have hP1 : jumpDiffusionMeasure P₀ rB rC (B 1) = expMeasure rB S₁ := by
    rw [← hS₁eq, show (fun ω : Ω₀ × ℝ × ℝ ↦ ω.2.1) ⁻¹' S₁ =
        Set.univ ×ˢ (S₁ ×ˢ Set.univ) by ext; simp,
      jumpDiffusionMeasure_prod P₀ rB rC hrB hrC]
    simp only [measure_univ, one_mul, mul_one]
  have hP2 : jumpDiffusionMeasure P₀ rB rC (B 2) = expMeasure rC S₂ := by
    rw [← hS₂eq, show (fun ω : Ω₀ × ℝ × ℝ ↦ ω.2.2) ⁻¹' S₂ =
        Set.univ ×ˢ (Set.univ ×ˢ S₂) by ext; simp,
      jumpDiffusionMeasure_prod P₀ rB rC hrB hrC]
    simp only [measure_univ, one_mul]
  rw [hInter, jumpDiffusionMeasure_prod P₀ rB rC hrB hrC, ← hP0, ← hP1, ← hP2, ← mul_assoc,
    ← Fin.prod_univ_three fun i ↦ jumpDiffusionMeasure P₀ rB rC (B i)]
  refine (Finset.prod_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_).symm.trans
    (Finset.prod_congr rfl fun i hiS ↦ by simp [B, hiS])
  simp [B, hiS, measure_univ]

private lemma expMeasure_pos_Ioc {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 < a) :
    0 < expMeasure r (Set.Ioc 0 a) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hset : Set.Ioc (0 : ℝ) a = Set.Ioi 0 \ Set.Ioi a := by
    ext x; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Ioi, not_lt]
  rw [hset, measure_sdiff (Set.Ioi_subset_Ioi ha.le) measurableSet_Ioi.nullMeasurableSet
      (measure_ne_top _ _), TauCeti.Probability.measure_Ioi_expMeasure hr 0,
    TauCeti.Probability.measure_Ioi_expMeasure hr a, ite_eq_left le_rfl, ite_eq_left ha.le,
    mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, tsub_pos_iff_lt,
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one, Real.exp_lt_one_iff]
  linarith [mul_pos hr ha]

/-- **Canonical nontrivial jump-diffusion product witness**: on the product of canonical Wiener
space and two independent exponential jump times with rates `0.00133` and `0.0103`, Brownian
motion and the compensated jump martingales remain martingales on the 3-factor join under both `P`
and the Girsanov-tilted measure `Q = P.tilted (0.5 * W 1)`, with `0 < P {τB < 1}`,
`0 < P {τC < τB}`, `0 < Q {τB < 1}`, and `0 < Q {τC < τB}`. -/
theorem exists_jumpDiffusion_product_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P Q : @Measure Ω mΩ)
      (ℱW : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (τB τC : Ω → ℝ≥0) (hτB : Measurable τB) (hτC : Measurable τC),
      let ℱfam : Fin 3 → Filtration ℝ≥0 mΩ := fun i ↦
        match i with | 0 => ℱW | 1 => defaultFiltration hτB | 2 => defaultFiltration hτC
      let 𝒢 : Filtration ℝ≥0 mΩ := Filtration.joinᵢ ℱfam
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsBrownianReal W P ∧ IsFilteredPreBrownianReal ℱW W P ∧
      HasLaw (fun ω ↦ (τB ω : ℝ)) (expMeasure (0.00133 : ℝ)) P ∧
      HasLaw (fun ω ↦ (τC ω : ℝ)) (expMeasure (0.0103 : ℝ)) P ∧
      iIndep (fun i : Fin 3 ↦ ⨆ s, ℱfam i s) P ∧
      iIndep (fun i : Fin 3 ↦ ⨆ s, ℱfam i s) Q ∧
      0 < P {ω | τB ω < 1} ∧ 0 < P {ω | τC ω < τB ω} ∧
      0 < Q {ω | τB ω < 1} ∧ 0 < Q {ω | τC ω < τB ω} ∧
      Martingale (compensatedJumpMartingale (fun _ ↦ (0.00133 : ℝ)) τB) 𝒢 P ∧
      Martingale (compensatedJumpMartingale (fun _ ↦ (0.0103 : ℝ)) τC) 𝒢 P ∧
      Martingale (compensatedJumpMartingale (fun _ ↦ (0.00133 : ℝ)) τB) 𝒢 Q ∧
      Martingale (compensatedJumpMartingale (fun _ ↦ (0.0103 : ℝ)) τC) 𝒢 Q ∧
      IsBrownianReal (fun t ω ↦ W t ω - (0.5 : ℝ) * (min t 1 : ℝ≥0)) Q ∧
      IsFilteredPreBrownianReal 𝒢 (fun t ω ↦ W t ω - (0.5 : ℝ) * (min t 1 : ℝ≥0)) Q := by
  let rB : ℝ := 0.00133; let rC : ℝ := 0.0103
  have hrB : 0 < rB := by norm_num [rB]
  have hrC : 0 < rC := by norm_num [rC]
  have : IsProbabilityMeasure (expMeasure rB) := isProbabilityMeasure_expMeasure hrB
  have : IsProbabilityMeasure (expMeasure rC) := isProbabilityMeasure_expMeasure hrC
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let W₀ : ℝ≥0 → Ω₀ → ℝ := gluedWienerProcess
  have hW₀_meas : ∀ t, StronglyMeasurable (W₀ t) := fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) := Filtration.natural W₀ hW₀_meas
  have hW₀ : IsFilteredPreBrownianReal ℱ₀ W₀ P₀ :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hW₀_meas
  let Ω := Ω₀ × ℝ × ℝ
  let P : Measure Ω := jumpDiffusionMeasure P₀ rB rC
  let ℱW := jumpDiffusionFiltration ℱ₀; let W := jumpDiffusionBrownian W₀
  let τB : Ω → ℝ≥0 := jumpDiffusionTimeB; let τC : Ω → ℝ≥0 := jumpDiffusionTimeC
  let Q : Measure Ω := P.tilted (fun ω ↦ (0.5 : ℝ) * W 1 ω)
  let hτB : Measurable τB := measurable_jumpDiffusionTimeB
  let hτC : Measurable τC := measurable_jumpDiffusionTimeC
  let ℱB := defaultFiltration hτB; let ℱC := defaultFiltration hτC
  let ℱfam : Fin 3 → Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) := fun i ↦
    match i with | 0 => ℱW | 1 => ℱB | 2 => ℱC
  let 𝒢 := Filtration.joinᵢ ℱfam
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_jumpDiffusionMeasure P₀ hrB hrC
  have hW_filt : IsFilteredPreBrownianReal ℱW W P :=
    isFilteredPreBrownianReal_jumpDiffusionBrownian hW₀ hrB hrC
  have hW_bm : IsBrownianReal W P :=
    ⟨hW_filt.toIsPreBrownianReal, .of_forall fun ω ↦ continuous_gluedWienerProcess ω.1⟩
  have hlawB := hasLaw_jumpDiffusionTimeB P₀ hrB hrC
  have hlawC := hasLaw_jumpDiffusionTimeC P₀ hrB hrC
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_tilted (hW_filt.integrable_exp_mul_eval (0.5 : ℝ) 1)
  have hPQ : P ≪ Q := absolutelyContinuous_tilted (hW_filt.integrable_exp_mul_eval (0.5 : ℝ) 1)
  have hInd_P : iIndep (fun i : Fin 3 ↦ ⨆ s, ℱfam i s) P := by
    refine iIndep_of_iIndep_of_le (iIndep_jumpDiffusion_components P₀ hrB hrC) fun i ↦ ?_
    fin_cases i
    · exact iSup_le fun s ↦ MeasurableSpace.comap_mono (ℱ₀.le s)
    · exact defaultFiltration_toNNReal_le_comap (measurable_fst.comp measurable_snd)
    · exact defaultFiltration_toNNReal_le_comap (measurable_snd.comp measurable_snd)
  have hInd_Q : iIndep (fun i : Fin 3 ↦ ⨆ s, ℱfam i s) Q :=
    tilted_iIndep_of_iIndep hInd_P 0 hW_filt (0.5 : ℝ) 1
  have hB_pos_P : 0 < P {ω | τB ω < 1} := by
    have hsub : Set.univ ×ˢ (Set.Ioc (0 : ℝ) (1 / 2 : ℝ) ×ˢ Set.univ) ⊆ {ω : Ω | τB ω < 1} := by
      rintro ω ⟨_, hωB, _⟩
      have h12 : ω.2.1.toNNReal ≤ (1 / 2 : ℝ≥0) :=
        Real.toNNReal_le_iff_le_coe.mpr (by simpa using hωB.2)
      exact lt_of_le_of_lt h12 (by norm_num)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [jumpDiffusionMeasure_prod P₀ rB rC hrB hrC, measure_univ, one_mul, measure_univ, mul_one]
    exact expMeasure_pos_Ioc hrB (by norm_num)
  have hCB_pos_P : 0 < P {ω | τC ω < τB ω} := by
    have hsub : Set.univ ×ˢ (Set.Ioi (1 : ℝ) ×ˢ Set.Ioc (0 : ℝ) 1) ⊆ {ω : Ω | τC ω < τB ω} := by
      rintro ω ⟨_, hB, hC⟩
      have hC1 : ω.2.2.toNNReal ≤ (1 : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr hC.2
      have hB1 : (1 : ℝ≥0) < ω.2.1.toNNReal :=
        lt_of_not_ge fun (hle : ω.2.1.toNNReal ≤ (1 : ℝ≥0)) ↦
          not_lt_of_ge (Real.toNNReal_le_iff_le_coe.mp hle) hB
      exact lt_of_le_of_lt hC1 hB1
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [jumpDiffusionMeasure_prod P₀ rB rC hrB hrC, measure_univ, one_mul,
      TauCeti.Probability.measure_Ioi_expMeasure hrB 1, ite_eq_left zero_le_one]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (expMeasure_pos_Ioc hrC one_pos).ne'
  have hB_pos_Q : 0 < Q {ω | τB ω < 1} := pos_iff_ne_zero.mpr fun h0 ↦ hB_pos_P.ne' (hPQ h0)
  have hCB_pos_Q : 0 < Q {ω | τC ω < τB ω} := pos_iff_ne_zero.mpr fun h0 ↦ hCB_pos_P.ne' (hPQ h0)
  have hsurvB := surv_of_hasLaw_expMeasure hτB hrB hlawB
  have hsurvC := surv_of_hasLaw_expMeasure hτC hrC hlawC
  let ℋrest : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) := Filtration.join₂ ℱB ℱC
  have hG_split : 𝒢 = ℱW.join₂ ℋrest := Filtration.ext <| funext fun t ↦ by
    simp only [𝒢, Filtration.joinᵢ_apply, Filtration.join₂_apply, ℋrest]
    refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (le_iSup (fun j ↦ ℱfam j t) 0)
      (sup_le (le_iSup (fun j ↦ ℱfam j t) 1) (le_iSup (fun j ↦ ℱfam j t) 2)))
    fin_cases i
    · exact le_sup_left
    · exact (le_sup_left.trans le_sup_right : ℱB t ≤ ℱW t ⊔ (ℱB t ⊔ ℱC t))
    · exact (le_sup_right.trans le_sup_right : ℱC t ≤ ℱW t ⊔ (ℱB t ⊔ ℱC t))
  have hInd_split : Indep (⨆ s, ℱW s) (⨆ s, ℋrest s) P := by
    have hdisj := indep_iSup_of_disjoint (fun i ↦ iSup_le (ℱfam i).le) hInd_P
      (disjoint_compl_right : Disjoint ({(0 : Fin 3)} : Set (Fin 3)) ({(0 : Fin 3)} : Set (Fin 3))ᶜ)
    have hL : (⨆ s, ℱW s) = ⨆ i ∈ ({(0 : Fin 3)} : Set (Fin 3)), ⨆ s, ℱfam i s := by simp [ℱfam]
    have hR : (⨆ s, ℋrest s) = ⨆ i ∈ ({(0 : Fin 3)} : Set (Fin 3))ᶜ, ⨆ s, ℱfam i s := by
      refine le_antisymm (iSup_le fun s ↦ sup_le
        (le_iSup₂_of_le (1 : Fin 3) (by decide) (le_iSup (ℱfam 1) s))
        (le_iSup₂_of_le (2 : Fin 3) (by decide) (le_iSup (ℱfam 2) s))) ?_
      refine iSup₂_le fun i hi ↦ iSup_le fun s ↦ ?_
      fin_cases i
      · exact absurd rfl hi
      · exact le_iSup_of_le s le_sup_left
      · exact le_iSup_of_le s le_sup_right
    rwa [hL, hR]
  have hDec := tilted_independent_join_martingale hW_filt hInd_split (0.5 : ℝ) 1
  have hMB_P := martingale_joinᵢ_compensatedJumpMartingale hInd_P 1 hτB rfl
    (fun _ ↦ intervalIntegrable_const) (fun _ _ ↦ hrB.le) hsurvB
  have hMC_P := martingale_joinᵢ_compensatedJumpMartingale hInd_P 2 hτC rfl
    (fun _ ↦ intervalIntegrable_const) (fun _ _ ↦ hrC.le) hsurvC
  have hMB_Q : Martingale (compensatedJumpMartingale (fun _ ↦ rB) τB) 𝒢 Q := by
    rw [hG_split]; exact hDec.2.2.2.2.2.2.2.2
      ((isImmersed_join₂_left_of_indep (hInd_P.indep (by decide : (1 : Fin 3) ≠ 2))).martingale
        (martingale_compensatedJumpMartingale_of_hasLaw_expMeasure hτB hrB hlawB))
  have hMC_Q : Martingale (compensatedJumpMartingale (fun _ ↦ rC) τC) 𝒢 Q := by
    rw [hG_split]; exact hDec.2.2.2.2.2.2.2.2
      ((isImmersed_join₂_right_of_indep (hInd_P.indep (by decide : (1 : Fin 3) ≠ 2))).martingale
        (martingale_compensatedJumpMartingale_of_hasLaw_expMeasure hτC hrC hlawC))
  have hWQ_bm := hW_filt.isBrownianReal_sub_mul_min_tilted_mul_eval hW_bm.cont (0.5 : ℝ) 1
  have hWQ_filt : IsFilteredPreBrownianReal 𝒢
      (fun t ω ↦ W t ω - (0.5 : ℝ) * (min t 1 : ℝ≥0)) Q := by
    rw [hG_split]; exact hDec.2.2.2.2.2.1
  refine ⟨Ω, inferInstance, P, Q, ℱW, W, τB, τC, hτB, hτC, hP_prob, hQ_prob,
    tilted_absolutelyContinuous P _, hPQ, hW_bm, hW_filt, hlawB, hlawC, hInd_P, hInd_Q,
    hB_pos_P, hCB_pos_P, hB_pos_Q, hCB_pos_Q, hMB_P, hMC_P, hMB_Q, hMC_Q, hWQ_bm, hWQ_filt⟩

end JumpDiffusionProduct

end MeasureTheory
