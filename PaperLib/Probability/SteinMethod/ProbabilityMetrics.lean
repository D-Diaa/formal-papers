module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.Probability.SteinMethod.MultivariatePoisson
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Total-Variation and Bounded-Wasserstein Probability Metrics

Variational duality and kernel-mixture bounds for total-variation distance
(`MeasureTheory.tvDist`) and probability-scale total variation (`tvDist μ ν / 2`), together with
the bounded-Wasserstein ($W_1^{\le 2}$) metric (`ProbabilityTheory.boundedWassersteinDist`)
induced by the truncated ground distance $d(x, y) \wedge 2$, Kantorovich–Rubinstein duality on
Polish spaces, comparison $W_1^{\le 2} \le d_{\mathrm{TV}}$, $C^1$ test-function duality on
$\mathbb{R}$ via uniform boxcar mollification, and coordinatewise supremum total-variation bounds
for independent random vectors.

## Main declarations

- **Total-variation duality, pushforward, and kernel-mixture bounds (`MeasureTheory`)**:
  `MeasureTheory.tvDist_eq_iSup_abs_integral_sub`,
  `MeasureTheory.tvDist_div_two_eq_half_iSup_abs_integral_sub`,
  `MeasureTheory.abs_integral_sub_le_tvDist_div_two_of_sub_const`,
  `MeasureTheory.tvDist_map_div_two_le`,
  `MeasureTheory.tvDist_bind_integral_le`.
- **Bounded-Wasserstein metric, duality, and comparison (`ProbabilityTheory`)**:
  `ProbabilityTheory.boundedWassersteinDist`,
  `ProbabilityTheory.boundedWassersteinDist_def`,
  `ProbabilityTheory.boundedWassersteinDist_nonneg`,
  `ProbabilityTheory.boundedWassersteinDist_comm`,
  `ProbabilityTheory.boundedWassersteinDist_self`,
  `ProbabilityTheory.boundedWassersteinDist_le_two`,
  `ProbabilityTheory.boundedWassersteinDist_triangle`,
  `ProbabilityTheory.abs_integral_sub_le_boundedWassersteinDist`,
  `ProbabilityTheory.boundedWassersteinDist_eq_iSup`,
  `ProbabilityTheory.boundedWassersteinDist_le_tvDist`,
  `ProbabilityTheory.boundedWassersteinDist_real_eq_iSup_contDiff`,
  `ProbabilityTheory.tvDist_map_sup'_le`,
  `ProbabilityTheory.exists_boundedWassersteinDist_pos`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal Interval

/-! ### Total-Variation Variational Duality and Kernel-Mixture Bounds -/

namespace MeasureTheory

section TVDualityAndKernels

variable {α : Type*} [MeasurableSpace α]

/-- **Indexed variational duality for total variation**: for finite measures `μ, ν`, `tvDist μ ν`
equals the indexed supremum of `|∫ x, h x ∂μ - ∫ x, h x ∂ν|` over measurable `h : α → ℝ` with
`∀ x, |h x| ≤ 1`. -/
theorem tvDist_eq_iSup_abs_integral_sub (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    tvDist μ ν =
      ⨆ (h : α → ℝ) (_ : Measurable h) (_ : ∀ x, |h x| ≤ 1),
        |∫ x, h x ∂μ - ∫ x, h x ∂ν| := by
  let S : Set ℝ :=
    { r : ℝ | ∃ f : α → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| }
  have hS_bdd : BddAbove S :=
    ⟨tvDist μ ν, by rintro _ ⟨g, hg, hgb, rfl⟩; simpa using abs_integral_sub_le_mul_tvDist hg hgb⟩
  have hS_ne : S.Nonempty := ⟨0, ⟨fun _ ↦ 0, measurable_const, fun _ ↦ by simp, by simp⟩⟩
  have hnonneg : (0 : ℝ) ≤ sSup S := by
    rw [← sSup_abs_integral_sub_eq_tvDist]
    exact tvDist_nonneg
  have hb0 (h : α → ℝ) :
      BddAbove (range fun (_ : ∀ x, |h x| ≤ 1) ↦ |∫ x, h x ∂μ - ∫ x, h x ∂ν|) :=
    ⟨|∫ x, h x ∂μ - ∫ x, h x ∂ν|, forall_mem_range.mpr fun _ ↦ le_rfl⟩
  have hb (h : α → ℝ) :
      BddAbove (range fun (hh : Measurable h) ↦
        ⨆ (_ : ∀ x, |h x| ≤ 1), |∫ x, h x ∂μ - ∫ x, h x ∂ν|) :=
    ⟨sSup S, forall_mem_range.mpr fun hh ↦
      Real.iSup_le (fun hbdd ↦ le_csSup hS_bdd ⟨h, hh, hbdd, rfl⟩) hnonneg⟩
  have hball :
      BddAbove (range fun (h : α → ℝ) ↦
        ⨆ (_ : Measurable h) (_ : ∀ x, |h x| ≤ 1), |∫ x, h x ∂μ - ∫ x, h x ∂ν|) :=
    ⟨sSup S, forall_mem_range.mpr fun g ↦
      Real.iSup_le (fun hg ↦ Real.iSup_le (fun hgb ↦
        le_csSup hS_bdd ⟨g, hg, hgb, rfl⟩) hnonneg) hnonneg⟩
  rw [sSup_abs_integral_sub_eq_tvDist]
  refine le_antisymm ?_ ?_
  · refine csSup_le hS_ne ?_
    rintro _ ⟨h, hh, hbdd, rfl⟩
    exact le_ciSup_of_le hball h (le_ciSup_of_le (hb h) hh (le_ciSup (hb0 h) hbdd))
  · refine Real.iSup_le (fun h ↦ Real.iSup_le (fun hh ↦ Real.iSup_le (fun hbdd ↦ ?_)
      hnonneg) hnonneg) hnonneg
    exact le_csSup hS_bdd ⟨h, hh, hbdd, rfl⟩

/-- **Probability-scale variational duality for total variation**: `tvDist μ ν / 2` equals
`(1 / 2) * ⨆ (h : α → ℝ) (_ : Measurable h) (_ : ∀ x, |h x| ≤ 1), |∫ x, h x ∂μ - ∫ x, h x ∂ν|`.
-/
theorem tvDist_div_two_eq_half_iSup_abs_integral_sub (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    tvDist μ ν / 2 =
      (1 / 2) * ⨆ (h : α → ℝ) (_ : Measurable h) (_ : ∀ x, |h x| ≤ 1),
        |∫ x, h x ∂μ - ∫ x, h x ∂ν| := by
  rw [tvDist_eq_iSup_abs_integral_sub]; ring

/-- **Centered variational bound on probability-scale total variation**: for finite measures `μ, ν`
of equal total mass and a measurable function `h : α → ℝ` with `∀ x, |h x - c| ≤ B`,
`|∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ 2 * B * (tvDist μ ν / 2)`. -/
theorem abs_integral_sub_le_tvDist_div_two_of_sub_const {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hmass : μ univ = ν univ) {h : α → ℝ} (hh : Measurable h) {c B : ℝ}
    (hB : ∀ x, |h x - c| ≤ B) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ 2 * B * (tvDist μ ν / 2) := by
  have hint_sub (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable (fun x ↦ h x - c) ρ :=
    Integrable.of_bound (hh.sub measurable_const).aestronglyMeasurable B
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
  have hint_h (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable h ρ := by
    convert (hint_sub ρ).add (integrable_const c) using 1
    ext x; simp
  have hshift : ∫ x, h x ∂μ - ∫ x, h x ∂ν =
      ∫ x, (h x - c) ∂μ - ∫ x, (h x - c) ∂ν := by
    rw [integral_sub (hint_h μ) (integrable_const c),
      integral_sub (hint_h ν) (integrable_const c), integral_const, integral_const,
      measureReal_def, measureReal_def, hmass]
    ring
  rw [hshift]
  have hmul := abs_integral_sub_le_mul_tvDist (μ := μ) (ν := ν) (hh.sub measurable_const) hB
  simp only [Pi.sub_apply] at hmul
  linarith

/-- **Data-processing inequality for probability-scale total variation**: for any measurable map
`f : α → β`, `tvDist (μ.map f) (ν.map f) / 2 ≤ tvDist μ ν / 2`. -/
theorem tvDist_map_div_two_le {β : Type*} [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    (μ ν : Measure α) :
    tvDist (μ.map f) (ν.map f) / 2 ≤ tvDist μ ν / 2 := by
  linarith [tvDist_map_le hf μ ν]

/-- **Kernel-perturbation bound for mixtures**: for a probability measure `μ` and measurable
families of probability measures `K₁, K₂ : α → Measure β`,
`tvDist (μ.bind K₁) (μ.bind K₂) ≤ ∫ a, tvDist (K₁ a) (K₂ a) ∂μ`. -/
theorem tvDist_bind_integral_le {β : Type*} [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (K₁ K₂ : α → Measure β) (hK₁ : Measurable K₁)
    (hK₂ : Measurable K₂) [∀ a, IsProbabilityMeasure (K₁ a)] [∀ a, IsProbabilityMeasure (K₂ a)]
    (hint : Integrable (fun a ↦ tvDist (K₁ a) (K₂ a)) μ) :
    tvDist (μ.bind K₁) (μ.bind K₂) ≤ ∫ a, tvDist (K₁ a) (K₂ a) ∂μ := by
  have hfin (K : α → Measure β) (hK : Measurable K) [∀ a, IsProbabilityMeasure (K a)] :
      IsFiniteMeasure (μ.bind K) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    simp⟩
  have := hfin K₁ hK₁
  have := hfin K₂ hK₂
  have hnonneg : 0 ≤ ∫ a, tvDist (K₁ a) (K₂ a) ∂μ :=
    integral_nonneg fun _ ↦ tvDist_nonneg
  have hmass : (μ.bind K₁) univ = (μ.bind K₂) univ := by
    rw [Measure.bind_apply MeasurableSet.univ hK₁.aemeasurable,
      Measure.bind_apply MeasurableSet.univ hK₂.aemeasurable]
    simp
  have hset (A : Set β) (hA : MeasurableSet A) :
      (μ.bind K₁) A ≤ (μ.bind K₂) A + ENNReal.ofReal ((∫ a, tvDist (K₁ a) (K₂ a) ∂μ) / 2) := by
    have hreal : (μ.bind K₁).real A - (μ.bind K₂).real A ≤
        (∫ a, tvDist (K₁ a) (K₂ a) ∂μ) / 2 := by
      rw [Measure.bind_apply_real hK₁.aemeasurable hA
            (Eventually.of_forall fun a ↦ measure_ne_top (K₁ a) A),
        Measure.bind_apply_real hK₂.aemeasurable hA
            (Eventually.of_forall fun a ↦ measure_ne_top (K₂ a) A)]
      have hi (K : α → Measure β) (hK : Measurable K) [∀ a, IsProbabilityMeasure (K a)] :
          Integrable (fun a ↦ (K a).real A) μ := by
        have hm : Measurable fun a ↦ (K a).real A :=
          ENNReal.measurable_toReal.comp ((Measure.measurable_coe hA).comp hK)
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun a ↦ ?_)
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      rw [← integral_sub (hi K₁ hK₁) (hi K₂ hK₂), ← integral_div]
      refine integral_mono ((hi K₁ hK₁).sub (hi K₂ hK₂)) (hint.div_const 2) fun a ↦ ?_
      have hetv_a : etvDist (K₁ a) (K₂ a) ≤ 2 * ENNReal.ofReal (tvDist (K₁ a) (K₂ a) / 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
          mul_div_cancel₀ _ two_ne_zero, ofReal_tvDist]
      have hmeas_a := (etvDist_le_two_mul_iff (by simp)).mp hetv_a A hA
      have hto_a := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top (K₂ a) A, ENNReal.ofReal_ne_top⟩) hmeas_a
      rw [ENNReal.toReal_add (measure_ne_top (K₂ a) A) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (div_nonneg tvDist_nonneg zero_le_two),
        ← measureReal_def, ← measureReal_def] at hto_a
      linarith
    rw [← ofReal_measureReal (μ := μ.bind K₁), ← ofReal_measureReal (μ := μ.bind K₂),
      ← ENNReal.ofReal_add measureReal_nonneg (div_nonneg hnonneg zero_le_two)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hetv : etvDist (μ.bind K₁) (μ.bind K₂) ≤
      2 * ENNReal.ofReal ((∫ a, tvDist (K₁ a) (K₂ a) ∂μ) / 2) :=
    (etvDist_le_two_mul_iff hmass).mpr hset
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (div_nonneg hnonneg zero_le_two), ← tvDist] at hto
  linarith

end TVDualityAndKernels

end MeasureTheory

/-! ### Bounded-Wasserstein Distance and Independent Vector Supremum Bounds -/

namespace ProbabilityTheory

section BoundedWasserstein

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Bounded-Wasserstein distance** $W_1^{\le 2}(\mu, \nu)$ on a pseudo-metric measurable space:
the optimal transport cost for the truncated ground distance $(x, y) \mapsto \min(d(x, y), 2)$,
dual to `1`-Lipschitz functions bounded in norm by `1`. -/
def boundedWassersteinDist (μ ν : Measure X) : ℝ :=
  (transportCost (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ ν).toReal

/-- Unfolding formula for `ProbabilityTheory.boundedWassersteinDist`. -/
theorem boundedWassersteinDist_def (μ ν : Measure X) :
    boundedWassersteinDist μ ν =
      (transportCost (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ ν).toReal := by
  rfl

/-- Nonnegativity of `boundedWassersteinDist`. -/
theorem boundedWassersteinDist_nonneg (μ ν : Measure X) :
    0 ≤ boundedWassersteinDist μ ν :=
  ENNReal.toReal_nonneg

/-- Symmetry of `boundedWassersteinDist`. -/
theorem boundedWassersteinDist_comm (μ ν : Measure X) :
    boundedWassersteinDist μ ν = boundedWassersteinDist ν μ := by
  rw [boundedWassersteinDist_def, boundedWassersteinDist_def,
    transportCost_comm (fun x y ↦ by simp [dist_comm])]

/-- Vanishing of `boundedWassersteinDist` on identical measures. -/
theorem boundedWassersteinDist_self (μ : Measure X) :
    boundedWassersteinDist μ μ = 0 := by
  rw [boundedWassersteinDist_def]
  have hle : transportCost (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ μ ≤ 0 := by
    calc transportCost (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ μ
        ≤ ∫⁻ z, ENNReal.ofReal (min (dist z.1 z.2) 2) ∂μ.diagonalCoupling :=
          transportCost_le_lintegral (Measure.isCoupling_diagonalCoupling μ) _
      _ = ⨆ (φ : SimpleFunc (X × X) ℝ≥0)
            (_ : ∀ z : X × X, (φ z : ℝ≥0∞) ≤ ENNReal.ofReal (min (dist z.1 z.2) 2)),
            (SimpleFunc.map ENNReal.ofNNReal φ).lintegral μ.diagonalCoupling :=
          lintegral_eq_nnreal _ _
      _ ≤ 0 := by
          refine iSup₂_le fun φ hφ ↦ ?_
          let s : SimpleFunc (X × X) ℝ≥0∞ := SimpleFunc.map ENNReal.ofNNReal φ
          change s.lintegral μ.diagonalCoupling ≤ 0
          rw [← SimpleFunc.lintegral_eq_lintegral]
          refine le_of_eq ((lintegral_eq_zero_iff s.measurable).mpr ?_)
          change ∀ᵐ z ∂μ.diagonalCoupling, s z = 0
          rw [ae_iff,
            show {z : X × X | ¬ s z = 0} = (s ⁻¹' ({0} : Set ℝ≥0∞))ᶜ by ext z; simp,
            Measure.diagonalCoupling_apply μ (s.measurableSet_preimage {0}).compl]
          have hempty : {x : X | (x, x) ∈ (s ⁻¹' ({0} : Set ℝ≥0∞))ᶜ} = ∅ := by
            ext x
            simp only [s, SimpleFunc.coe_map, Function.comp_apply, Set.mem_ofPred_eq,
              Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_not]
            have hle0 := hφ (x, x)
            simp only [dist_self, min_eq_left zero_le_two, ENNReal.ofReal_zero,
              nonpos_iff_eq_zero] at hle0
            exact hle0
          rw [hempty, measure_empty]
  rw [le_antisymm hle zero_le, ENNReal.toReal_zero]

/-- Upper bound `boundedWassersteinDist μ ν ≤ 2` for probability measures. -/
theorem boundedWassersteinDist_le_two (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    boundedWassersteinDist μ ν ≤ 2 := by
  rw [boundedWassersteinDist_def]
  have hle : transportCost (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ ν ≤ 2 := by
    calc transportCost (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ ν
        ≤ ∫⁻ z, ENNReal.ofReal (min (dist z.1 z.2) 2) ∂(μ.prod ν) :=
          transportCost_le_lintegral (isCoupling_prod μ ν) _
      _ ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂(μ.prod ν) := lintegral_mono fun _ ↦ by simp
      _ = 2 := by simp
  exact (ENNReal.toReal_mono ENNReal.ofNat_ne_top hle).trans_eq (by simp)

/-- **Weak bounded-Lipschitz duality**: for probability measures `μ, ν` and any `1`-Lipschitz
function `h : X → ℝ` with `∀ x, ‖h x‖ ≤ 1`,
`|∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ boundedWassersteinDist μ ν`. -/
theorem abs_integral_sub_le_boundedWassersteinDist [OpensMeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : X → ℝ} (hlip : LipschitzWith 1 h) (hbdd : ∀ x, ‖h x‖ ≤ 1) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ boundedWassersteinDist μ ν := by
  have hcost_le :
      transportCost (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ ν ≤ 2 := by
    calc transportCost (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ ν
        ≤ ∫⁻ z, ENNReal.ofReal (min (dist z.1 z.2) 2) ∂(μ.prod ν) :=
          transportCost_le_lintegral (isCoupling_prod μ ν) _
      _ ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂(μ.prod ν) := lintegral_mono fun _ ↦ by simp
      _ = 2 := by simp
  have hcost_top :
      transportCost (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ ν ≠ ⊤ :=
    (hcost_le.trans_lt ENNReal.ofNat_lt_top).ne
  have hpos := ofReal_integral_sub_integral_le_transportCost_truncated_dist
    (μ := μ) (ν := ν) (R := 1) hlip hbdd
  have hneg := ofReal_integral_sub_integral_le_transportCost_truncated_dist
    (μ := μ) (ν := ν) (R := 1) hlip.neg (fun x ↦ by simpa using hbdd x)
  simp only [mul_one, Pi.neg_apply, integral_neg] at hpos hneg
  have habs : ENNReal.ofReal |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤
      transportCost (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) 2)) μ ν := by
    rcases le_total (∫ x, h x ∂μ) (∫ x, h x ∂ν) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      convert hneg using 2; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hpos
  have hto := ENNReal.toReal_mono hcost_top habs
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ← boundedWassersteinDist_def] at hto

/-- **Kantorovich–Rubinstein duality for bounded-Wasserstein distance**: on a Polish Borel space,
for finite measures `μ, ν` of equal total mass, `boundedWassersteinDist μ ν` equals the supremum
of `|∫ x, h x ∂μ - ∫ x, h x ∂ν|` over `1`-Lipschitz functions `h : X → ℝ` with `∀ x, ‖h x‖ ≤ 1`.
-/
theorem boundedWassersteinDist_eq_iSup [PolishSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ univ = ν univ) :
    boundedWassersteinDist μ ν =
      ⨆ (h : X → ℝ) (_ : LipschitzWith 1 h) (_ : ∀ x, ‖h x‖ ≤ 1),
        |∫ x, h x ∂μ - ∫ x, h x ∂ν| := by
  have hkr := transportCost_truncated_dist_eq_iSup_abs (μ := μ) (ν := ν) (R := 1) hmass
  simp only [mul_one] at hkr
  have hcost_bound (h : X → ℝ) (hlip : LipschitzWith 1 h) (hbdd : ∀ x, ‖h x‖ ≤ 1) :
      |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ 2 * μ.real univ := by
    have hmul := abs_integral_sub_le_mul_tvDist (μ := μ) (ν := ν) hlip.continuous.measurable
      (fun x ↦ by simpa [Real.norm_eq_abs] using hbdd x)
    have htv : tvDist μ ν ≤ 2 * μ.real univ := by
      have h1 := tvDist_le_add (μ := μ) (ν := ν)
      rw [measureReal_def, measureReal_def, hmass] at h1
      rw [measureReal_def, hmass]
      linarith
    linarith
  have hfin1 (h : X → ℝ) :
      (⨆ (_ : ∀ x, ‖h x‖ ≤ 1), ENNReal.ofReal |∫ x, h x ∂μ - ∫ x, h x ∂ν|) ≠ ∞ :=
    ((iSup_const_le).trans_lt ENNReal.ofReal_lt_top).ne
  have hfin2 (h : X → ℝ) :
      (⨆ (_ : LipschitzWith 1 h) (_ : ∀ x, ‖h x‖ ≤ 1),
        ENNReal.ofReal |∫ x, h x ∂μ - ∫ x, h x ∂ν|) ≠ ∞ :=
    ((iSup_le fun hlip ↦ iSup_le fun hbdd ↦
      ENNReal.ofReal_le_ofReal (hcost_bound h hlip hbdd)).trans_lt ENNReal.ofReal_lt_top).ne
  rw [boundedWassersteinDist_def, hkr, ENNReal.toReal_iSup hfin2]
  refine iSup_congr fun h ↦ ?_
  rw [ENNReal.toReal_iSup (fun _ ↦ hfin1 h)]
  refine iSup_congr fun hlip ↦ ?_
  rw [ENNReal.toReal_iSup (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine iSup_congr fun _ ↦ ?_
  exact ENNReal.toReal_ofReal (abs_nonneg _)

/-- **Triangle inequality for `boundedWassersteinDist`** on a Polish Borel space. -/
theorem boundedWassersteinDist_triangle [PolishSpace X] [BorelSpace X]
    (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] :
    boundedWassersteinDist μ ρ ≤ boundedWassersteinDist μ ν + boundedWassersteinDist ν ρ := by
  have hnonneg : 0 ≤ boundedWassersteinDist μ ν + boundedWassersteinDist ν ρ :=
    add_nonneg (boundedWassersteinDist_nonneg _ _) (boundedWassersteinDist_nonneg _ _)
  rw [boundedWassersteinDist_eq_iSup μ ρ (by simp)]
  refine Real.iSup_le (fun h ↦ Real.iSup_le (fun hlip ↦ Real.iSup_le (fun hbdd ↦ ?_)
    hnonneg) hnonneg) hnonneg
  calc |∫ x, h x ∂μ - ∫ x, h x ∂ρ|
      ≤ |∫ x, h x ∂μ - ∫ x, h x ∂ν| + |∫ x, h x ∂ν - ∫ x, h x ∂ρ| :=
        abs_sub_le _ _ _
    _ ≤ boundedWassersteinDist μ ν + boundedWassersteinDist ν ρ :=
        add_le_add (abs_integral_sub_le_boundedWassersteinDist hlip hbdd)
          (abs_integral_sub_le_boundedWassersteinDist hlip hbdd)

/-- **Comparison between bounded-Wasserstein and total-variation distances**:
`boundedWassersteinDist μ ν ≤ tvDist μ ν` for probability measures on a Polish Borel space. -/
theorem boundedWassersteinDist_le_tvDist [PolishSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    boundedWassersteinDist μ ν ≤ tvDist μ ν := by
  have hnonneg : (0 : ℝ) ≤ tvDist μ ν := tvDist_nonneg
  rw [boundedWassersteinDist_eq_iSup μ ν (by simp)]
  refine Real.iSup_le (fun h ↦ Real.iSup_le (fun hlip ↦ Real.iSup_le (fun hbdd ↦ ?_)
    hnonneg) hnonneg) hnonneg
  have hmul := abs_integral_sub_le_mul_tvDist (μ := μ) (ν := ν) hlip.continuous.measurable
    (fun x ↦ by simpa [Real.norm_eq_abs] using hbdd x)
  linarith

section RealSmoothDuality

private def boxcarMollify (h : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  (2 * ε)⁻¹ * ∫ t in (x - ε)..(x + ε), h t

private lemma hasDerivAt_boxcarMollify {h : ℝ → ℝ} (hcont : Continuous h) (ε x : ℝ) :
    HasDerivAt (boxcarMollify h ε) ((h (x + ε) - h (x - ε)) / (2 * ε)) x := by
  let F : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, h t
  have hF (u : ℝ) : HasDerivAt F (h u) u :=
    (Continuous.integral_hasStrictDerivAt hcont 0 u).hasDerivAt
  have hF_eq (y : ℝ) : ∫ t in (y - ε)..(y + ε), h t = F (y + ε) - F (y - ε) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (y - ε))
      (hcont.intervalIntegrable (μ := volume) (y - ε) (y + ε))
    linarith
  have hd_plus : HasDerivAt (fun y ↦ F (y + ε)) (h (x + ε)) x := by
    have hcomp := (hF (x + ε)).comp x ((hasDerivAt_id x).add_const ε)
    rw [mul_one] at hcomp
    exact hcomp
  have hd_minus : HasDerivAt (fun y ↦ F (y - ε)) (h (x - ε)) x := by
    have hcomp := (hF (x - ε)).comp x ((hasDerivAt_id x).sub_const ε)
    rw [mul_one] at hcomp
    exact hcomp
  have hd_int : HasDerivAt (fun y ↦ ∫ t in (y - ε)..(y + ε), h t) (h (x + ε) - h (x - ε)) x := by
    have hsub := hd_plus.sub hd_minus
    convert hsub using 1
    ext y; exact hF_eq y
  have hmul : HasDerivAt (fun y ↦ (2 * ε)⁻¹ * ∫ t in (y - ε)..(y + ε), h t)
      ((2 * ε)⁻¹ * (h (x + ε) - h (x - ε))) x := hd_int.const_mul (2 * ε)⁻¹
  have hval : (2 * ε)⁻¹ * (h (x + ε) - h (x - ε)) = (h (x + ε) - h (x - ε)) / (2 * ε) := by ring
  rwa [hval] at hmul

private lemma contDiff_boxcarMollify {h : ℝ → ℝ} (hcont : Continuous h) (ε : ℝ) :
    ContDiff ℝ 1 (boxcarMollify h ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_boxcarMollify hcont ε x).differentiableAt, ?_⟩
  have hderiv_eq : deriv (boxcarMollify h ε) = fun x ↦ (h (x + ε) - h (x - ε)) / (2 * ε) :=
    funext fun x ↦ (hasDerivAt_boxcarMollify hcont ε x).deriv
  rw [hderiv_eq]
  exact ((hcont.comp (continuous_id.add continuous_const)).sub
    (hcont.comp (continuous_id.sub continuous_const))).div_const (2 * ε)

private lemma abs_boxcarMollify_le_one {h : ℝ → ℝ} (hcont : Continuous h)
    (hbdd : ∀ x, |h x| ≤ 1) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |boxcarMollify h ε x| ≤ 1 := by
  have hle : x - ε ≤ x + ε := by linarith
  have h2ε : 0 < 2 * ε := by positivity
  have hint : |∫ t in (x - ε)..(x + ε), h t| ≤ 2 * ε := by
    calc |∫ t in (x - ε)..(x + ε), h t|
        ≤ ∫ t in (x - ε)..(x + ε), |h t| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ _ in (x - ε)..(x + ε), (1 : ℝ) :=
          intervalIntegral.integral_mono_on hle (hcont.abs.intervalIntegrable _ _)
            (intervalIntegrable_const) fun t _ ↦ hbdd t
      _ = 2 * ε := by simp; ring
  rw [boxcarMollify, abs_mul, abs_of_pos (inv_pos.mpr h2ε)]
  calc (2 * ε)⁻¹ * |∫ t in (x - ε)..(x + ε), h t|
      ≤ (2 * ε)⁻¹ * (2 * ε) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2ε.le)
    _ = 1 := inv_mul_cancel₀ h2ε.ne'

private lemma abs_deriv_boxcarMollify_le_one {h : ℝ → ℝ} (hlip : LipschitzWith 1 h)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |deriv (boxcarMollify h ε) x| ≤ 1 := by
  have h2ε : 0 < 2 * ε := by positivity
  rw [(hasDerivAt_boxcarMollify hlip.continuous ε x).deriv, abs_div, abs_of_pos h2ε]
  have hdist : |h (x + ε) - h (x - ε)| ≤ 2 * ε := by
    have hd := hlip.dist_le_mul (x + ε) (x - ε)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hd
    have heq : |(x + ε) - (x - ε)| = 2 * ε := by
      have : (x + ε) - (x - ε) = 2 * ε := by ring
      rw [this, abs_of_pos h2ε]
    linarith
  exact (div_le_one h2ε).mpr hdist

private lemma integral_abs_sub_boxcar {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ t in (x - ε)..(x + ε), |t - x| = ε ^ 2 := by
  have hle1 : x - ε ≤ x := by linarith
  have hle2 : x ≤ x + ε := by linarith
  have hsub_cont : Continuous (fun t : ℝ ↦ t - x) := continuous_id.sub continuous_const
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hsub_cont.abs.intervalIntegrable (μ := volume) (x - ε) x)
    (hsub_cont.abs.intervalIntegrable (μ := volume) x (x + ε))
  have hleft : ∫ t in (x - ε)..x, |t - x| = ε ^ 2 / 2 := by
    have hcongr : ∫ t in (x - ε)..x, |t - x| = ∫ t in (x - ε)..x, (x - t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hle1] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    rw [hcongr]
    have hd : ∀ t ∈ [[x - ε, x]], HasDerivAt (fun s ↦ -(x - s) ^ 2 / 2) (x - t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := (hasDerivAt_id t).const_sub x
      convert ((h1.pow 2).neg.div_const 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    ring
  have hright : ∫ t in x..(x + ε), |t - x| = ε ^ 2 / 2 := by
    have hcongr : ∫ t in x..(x + ε), |t - x| = ∫ t in x..(x + ε), (t - x) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hle2] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rw [hcongr]
    have hd : ∀ t ∈ [[x, x + ε]], HasDerivAt (fun s ↦ (s - x) ^ 2 / 2) (t - x) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s - x) 1 t := (hasDerivAt_id t).sub_const x
      convert ((h1.pow 2).div_const 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hsub_cont.intervalIntegrable _ _)]
    ring
  linarith

private lemma abs_boxcarMollify_sub_le {h : ℝ → ℝ} (hlip : LipschitzWith 1 h)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |boxcarMollify h ε x - h x| ≤ ε / 2 := by
  have hle : x - ε ≤ x + ε := by linarith
  have h2ε : 0 < 2 * ε := by positivity
  have hconst : ∫ _ in (x - ε)..(x + ε), h x = (2 * ε) * h x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hdiff : boxcarMollify h ε x - h x =
      (2 * ε)⁻¹ * ∫ t in (x - ε)..(x + ε), (h t - h x) := by
    rw [boxcarMollify,
      intervalIntegral.integral_sub (hlip.continuous.intervalIntegrable _ _)
        intervalIntegrable_const, hconst, mul_sub, ← mul_assoc, inv_mul_cancel₀ h2ε.ne', one_mul]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr h2ε)]
  have hint : |∫ t in (x - ε)..(x + ε), (h t - h x)| ≤ ε ^ 2 := by
    calc |∫ t in (x - ε)..(x + ε), (h t - h x)|
        ≤ ∫ t in (x - ε)..(x + ε), |h t - h x| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ t in (x - ε)..(x + ε), |t - x| := by
          refine intervalIntegral.integral_mono_on hle
            ((hlip.continuous.sub continuous_const).abs.intervalIntegrable _ _)
            ((continuous_id.sub continuous_const).abs.intervalIntegrable _ _) fun t _ ↦ ?_
          have hd := hlip.dist_le_mul t x
          rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hd
      _ = ε ^ 2 := integral_abs_sub_boxcar hε x
  calc (2 * ε)⁻¹ * |∫ t in (x - ε)..(x + ε), (h t - h x)|
      ≤ (2 * ε)⁻¹ * ε ^ 2 := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2ε.le)
    _ = ε / 2 := by field_simp [hε.ne']

/-- **Smooth ($C^1$) Kantorovich–Rubinstein duality on $\mathbb{R}$**: for Borel probability
measures `μ, ν` on `ℝ`, `boundedWassersteinDist μ ν` equals the supremum of
`|∫ x, h x ∂μ - ∫ x, h x ∂ν|` over `C^1` functions `h : ℝ → ℝ` satisfying `∀ x, |h x| ≤ 1`
and `∀ x, |deriv h x| ≤ 1`. -/
theorem boundedWassersteinDist_real_eq_iSup_contDiff
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    boundedWassersteinDist μ ν =
      ⨆ (h : ℝ → ℝ) (_ : ContDiff ℝ 1 h) (_ : ∀ x, |h x| ≤ 1) (_ : ∀ x, |deriv h x| ≤ 1),
        |∫ x, h x ∂μ - ∫ x, h x ∂ν| := by
  set S : ℝ :=
    ⨆ (h : ℝ → ℝ) (_ : ContDiff ℝ 1 h) (_ : ∀ x, |h x| ≤ 1) (_ : ∀ x, |deriv h x| ≤ 1),
      |∫ x, h x ∂μ - ∫ x, h x ∂ν|
  have hterm_le (h : ℝ → ℝ) (hc1 : ContDiff ℝ 1 h) (hbdd : ∀ x, |h x| ≤ 1)
      (hderiv : ∀ x, |deriv h x| ≤ 1) :
      |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ boundedWassersteinDist μ ν := by
    have hdiff : Differentiable ℝ h := hc1.differentiable one_ne_zero
    have hlip : LipschitzWith 1 h := lipschitzWith_of_nnNorm_deriv_le hdiff fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact hderiv x
    exact abs_integral_sub_le_boundedWassersteinDist hlip
      (fun x ↦ by simpa [Real.norm_eq_abs] using hbdd x)
  have hbw_le_two : boundedWassersteinDist μ ν ≤ 2 := boundedWassersteinDist_le_two μ ν
  have hb3 (h : ℝ → ℝ) (hc1 : ContDiff ℝ 1 h) (hbdd : ∀ x, |h x| ≤ 1) :
      BddAbove (range fun (_ : ∀ x, |deriv h x| ≤ 1) ↦ |∫ x, h x ∂μ - ∫ x, h x ∂ν|) :=
    ⟨2, forall_mem_range.mpr fun hd ↦ (hterm_le h hc1 hbdd hd).trans hbw_le_two⟩
  have hb2 (h : ℝ → ℝ) (hc1 : ContDiff ℝ 1 h) :
      BddAbove (range fun (hbdd : ∀ x, |h x| ≤ 1) ↦
        ⨆ (_ : ∀ x, |deriv h x| ≤ 1), |∫ x, h x ∂μ - ∫ x, h x ∂ν|) :=
    ⟨2, forall_mem_range.mpr fun hbdd ↦
      Real.iSup_le (fun hd ↦ (hterm_le h hc1 hbdd hd).trans hbw_le_two) zero_le_two⟩
  have hb1 (h : ℝ → ℝ) :
      BddAbove (range fun (hc1 : ContDiff ℝ 1 h) ↦
        ⨆ (_ : ∀ x, |h x| ≤ 1) (_ : ∀ x, |deriv h x| ≤ 1), |∫ x, h x ∂μ - ∫ x, h x ∂ν|) :=
    ⟨2, forall_mem_range.mpr fun hc1 ↦
      Real.iSup_le (fun hbdd ↦
        Real.iSup_le (fun hd ↦ (hterm_le h hc1 hbdd hd).trans hbw_le_two) zero_le_two)
        zero_le_two⟩
  have hb0 :
      BddAbove (range fun (h : ℝ → ℝ) ↦
        ⨆ (_ : ContDiff ℝ 1 h) (_ : ∀ x, |h x| ≤ 1) (_ : ∀ x, |deriv h x| ≤ 1),
          |∫ x, h x ∂μ - ∫ x, h x ∂ν|) :=
    ⟨2, forall_mem_range.mpr fun h ↦
      Real.iSup_le (fun hc1 ↦ Real.iSup_le (fun hbdd ↦
        Real.iSup_le (fun hd ↦ (hterm_le h hc1 hbdd hd).trans hbw_le_two) zero_le_two)
        zero_le_two) zero_le_two⟩
  have hS_nonneg : 0 ≤ S := by
    have h0_c1 : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
    have h0_bdd : ∀ x : ℝ, |(0 : ℝ)| ≤ 1 := fun _ ↦ by simp
    have h0_deriv : ∀ x : ℝ, |deriv (fun _ : ℝ ↦ (0 : ℝ)) x| ≤ 1 := fun _ ↦ by simp
    have h0 : |∫ x, (0 : ℝ) ∂μ - ∫ x, (0 : ℝ) ∂ν| ≤ S :=
      le_ciSup_of_le hb0 (fun _ ↦ 0)
        (le_ciSup_of_le (hb1 _) h0_c1
          (le_ciSup_of_le (hb2 _ h0_c1) h0_bdd
            (le_ciSup (hb3 _ h0_c1 h0_bdd) h0_deriv)))
    simpa using h0
  have hS_le : S ≤ boundedWassersteinDist μ ν :=
    Real.iSup_le (fun h ↦ Real.iSup_le (fun hc1 ↦ Real.iSup_le (fun hbdd ↦
      Real.iSup_le (fun hd ↦ hterm_le h hc1 hbdd hd)
        (boundedWassersteinDist_nonneg μ ν))
      (boundedWassersteinDist_nonneg μ ν))
      (boundedWassersteinDist_nonneg μ ν))
      (boundedWassersteinDist_nonneg μ ν)
  refine le_antisymm ?_ hS_le
  rw [boundedWassersteinDist_eq_iSup μ ν (by simp)]
  refine Real.iSup_le (fun h ↦ Real.iSup_le (fun hlip ↦ Real.iSup_le (fun hbdd ↦ ?_)
    hS_nonneg) hS_nonneg) hS_nonneg
  have hbdd_abs : ∀ x, |h x| ≤ 1 := fun x ↦ by simpa [Real.norm_eq_abs] using hbdd x
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  let g : ℝ → ℝ := boxcarMollify h ε
  have hg_c1 : ContDiff ℝ 1 g := contDiff_boxcarMollify hlip.continuous ε
  have hg_bdd : ∀ x, |g x| ≤ 1 := abs_boxcarMollify_le_one hlip.continuous hbdd_abs hε_pos
  have hg_deriv : ∀ x, |deriv g x| ≤ 1 := abs_deriv_boxcarMollify_le_one hlip hε_pos
  have hg_S : |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ S :=
    le_ciSup_of_le hb0 g
      (le_ciSup_of_le (hb1 g) hg_c1
        (le_ciSup_of_le (hb2 g hg_c1) hg_bdd
          (le_ciSup (hb3 g hg_c1 hg_bdd) hg_deriv)))
  have hint_err (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      |∫ x, h x ∂ρ - ∫ x, g x ∂ρ| ≤ ε / 2 := by
    have hi_h : Integrable h ρ :=
      Integrable.of_bound hlip.continuous.aestronglyMeasurable 1 (Eventually.of_forall hbdd)
    have hi_g : Integrable g ρ :=
      Integrable.of_bound hg_c1.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bdd x)
    rw [← integral_sub hi_h hi_g]
    calc |∫ x, (h x - g x) ∂ρ|
        ≤ ∫ x, |h x - g x| ∂ρ := abs_integral_le_integral_abs
      _ ≤ ∫ _, (ε / 2) ∂ρ := by
          refine integral_mono (hi_h.sub hi_g).abs (integrable_const _) fun x ↦ ?_
          rw [abs_sub_comm]
          exact abs_boxcarMollify_sub_le hlip hε_pos x
      _ = ε / 2 := by simp
  have htri : |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ |∫ x, g x ∂μ - ∫ x, g x ∂ν| + ε := by
    have h1 := hint_err μ
    have h2 := hint_err ν
    have hdecomp : ∫ x, h x ∂μ - ∫ x, h x ∂ν =
        ((∫ x, h x ∂μ - ∫ x, g x ∂μ) + (∫ x, g x ∂μ - ∫ x, g x ∂ν)) -
          (∫ x, h x ∂ν - ∫ x, g x ∂ν) := by ring
    rw [hdecomp]
    calc |((∫ x, h x ∂μ - ∫ x, g x ∂μ) + (∫ x, g x ∂μ - ∫ x, g x ∂ν)) -
            (∫ x, h x ∂ν - ∫ x, g x ∂ν)|
        ≤ |(∫ x, h x ∂μ - ∫ x, g x ∂μ) + (∫ x, g x ∂μ - ∫ x, g x ∂ν)| +
            |∫ x, h x ∂ν - ∫ x, g x ∂ν| := abs_sub _ _
      _ ≤ (|∫ x, h x ∂μ - ∫ x, g x ∂μ| + |∫ x, g x ∂μ - ∫ x, g x ∂ν|) +
            |∫ x, h x ∂ν - ∫ x, g x ∂ν| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (ε / 2 + |∫ x, g x ∂μ - ∫ x, g x ∂ν|) + ε / 2 := by linarith
      _ = |∫ x, g x ∂μ - ∫ x, g x ∂ν| + ε := by ring
  linarith

end RealSmoothDuality

end BoundedWasserstein

section IndependentSupremum

/-- **Total-variation bound for the coordinatewise supremum of independent random vectors**:
if `X : Fin m → Ω → β` and `Y : Fin m → Ω' → β` (`m > 0`) are families of mutually independent
measurable random variables taking values in a measurable sup-semilattice `β`, then the
total-variation distance between `sup' X` and `sup' Y` is at most the sum of the coordinatewise
total-variation distances `∑ i, tvDist (P.map (X i)) (Q.map (Y i))`. -/
theorem tvDist_map_sup'_le {Ω Ω' β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace β] [SemilatticeSup β] [MeasurableSup₂ β]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → β} {Y : Fin m → Ω' → β}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y Q) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    tvDist (P.map fun ω ↦ Finset.univ.sup' hne fun i ↦ X i ω)
        (Q.map fun ω' ↦ Finset.univ.sup' hne fun i ↦ Y i ω') ≤
      ∑ i : Fin m, tvDist (P.map (X i)) (Q.map (Y i)) := by
  intro hne
  have hsup_meas : Measurable (fun v : Fin m → β ↦ Finset.univ.sup' hne fun i ↦ v i) := by
    have hfun : (Finset.univ.sup' hne fun i : Fin m ↦ fun v : Fin m → β ↦ v i) =
        fun v : Fin m → β ↦ Finset.univ.sup' hne fun i ↦ v i :=
      funext fun v ↦ Finset.sup'_apply hne (fun i : Fin m ↦ fun w : Fin m → β ↦ w i) v
    rw [← hfun]
    exact Finset.measurable_sup' hne fun i _ ↦ measurable_pi_apply i
  have hP_law : P.map (fun ω ↦ Finset.univ.sup' hne fun i ↦ X i ω) =
      (Measure.pi fun i : Fin m ↦ P.map (X i)).map
        (fun v : Fin m → β ↦ Finset.univ.sup' hne fun i ↦ v i) := by
    rw [← hX_ind.map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable,
      Measure.map_map hsup_meas (measurable_pi_iff.mpr hX)]
    rfl
  have hQ_law : Q.map (fun ω' ↦ Finset.univ.sup' hne fun i ↦ Y i ω') =
      (Measure.pi fun i : Fin m ↦ Q.map (Y i)).map
        (fun v : Fin m → β ↦ Finset.univ.sup' hne fun i ↦ v i) := by
    rw [← hY_ind.map_fun_eq_pi_map fun i ↦ (hY i).aemeasurable,
      Measure.map_map hsup_meas (measurable_pi_iff.mpr hY)]
    rfl
  calc tvDist (P.map fun ω ↦ Finset.univ.sup' hne fun i ↦ X i ω)
          (Q.map fun ω' ↦ Finset.univ.sup' hne fun i ↦ Y i ω')
      ≤ tvDist (Measure.pi fun i : Fin m ↦ P.map (X i))
          (Measure.pi fun i : Fin m ↦ Q.map (Y i)) := by
        rw [hP_law, hQ_law]; exact tvDist_map_le hsup_meas _ _
    _ ≤ ∑ i : Fin m, tvDist (P.map (X i)) (Q.map (Y i)) := tvDist_pi_le _ _

/-- **Non-vacuity witness for `boundedWassersteinDist` on `ℝ`**: the Dirac probability measures at
`0` and `1` have strictly positive bounded-Wasserstein distance (`≥ 1`). -/
theorem exists_boundedWassersteinDist_pos :
    ∃ (μ ν : Measure ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < boundedWassersteinDist μ ν := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance, ?_⟩
  let h : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hlip : LipschitzWith 1 h :=
    ((LipschitzWith.const 0).max (LipschitzWith.id.min (LipschitzWith.const 1))).weaken
      (by norm_num)
  have hbdd : ∀ x : ℝ, ‖h x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [le_max_left (0 : ℝ) (min x 1)]
    · exact max_le zero_le_one (min_le_right x 1)
  have hbound := abs_integral_sub_le_boundedWassersteinDist
    (μ := Measure.dirac (0 : ℝ)) (ν := Measure.dirac (1 : ℝ)) hlip hbdd
  rw [integral_dirac, integral_dirac] at hbound
  have h0 : h 0 = 0 := by simp [h]
  have h1 : h 1 = 1 := by simp [h]
  rw [h0, h1] at hbound
  norm_num at hbound
  linarith

end IndependentSupremum

end ProbabilityTheory
