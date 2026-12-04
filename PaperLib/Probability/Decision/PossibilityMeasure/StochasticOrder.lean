module

public import PaperLib.Probability.Decision.PossibilityMeasure.Choquet

import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Preorder Stochastic Dominance and Haar Bathtub Rearrangements

This module develops preorder stochastic dominance (Bergmann's theorem), its specialization to
possibility contours (`eq:order` / `thm:cd`), and a σ-finite-free Haar translation Bathtub
rearrangement inequality on additive measurable groups:

1. **Preorder stochastic dominance and Bergmann's theorem
   (`PaperLib.ProbabilityTheory.IsUpperSetOf`, `PaperLib.ProbabilityTheory.IsUpperFun`,
   `PaperLib.ProbabilityTheory.PreorderStochasticallyLe`,
   `PaperLib.ProbabilityTheory.lintegral_le_of_preorderStochasticallyLe`,
   `PaperLib.ProbabilityTheory.integral_le_of_preorderStochasticallyLe`)**:
   for an arbitrary relation $r : \Theta \to \Theta \to \mathrm{Prop}$, $Q_1 \preceq_{\mathrm{st}}
   Q_2$ ($Q_1(U) \le Q_2(U)$ for all measurable $r$-upper sets $U$) implies $\int f \, dQ_1 \le
   \int f \, dQ_2$ for all measurable $r$-increasing extended nonnegative functions and (under
   integrability) real functions via the layer-cake identity.
2. **Plausibility preorder and credal dominance
   (`PaperLib.ProbabilityTheory.plausibilityPreorder`,
   `PaperLib.ProbabilityTheory.mem_possibilityCredalSet_iff_preorderStochasticallyLe`,
   `PaperLib.ProbabilityTheory.possibilityChoquet_eq_integral_of_isUpperFun`)**:
   defining $\theta_1 \preceq_\pi \theta_2 \iff \pi(\theta_2) \le \pi(\theta_1)$, we prove that
   for a maximally specific atomless contour $\pi = \pi(P_U, f, u_x)$, $Q \in
   \mathscr{C}(\overline{\Pi})$ iff $Q$ is a probability measure stochastically dominated by
   $Q^\star = P_U \circ u_x^{-1}$, without plateau or continuity hypotheses on $\Theta$, and
   therefore $\overline{\Pi}(\ell) = Q^\star(\ell)$ for $\preceq_\pi$-increasing losses.
3. **Haar Bathtub rearrangement without $\sigma$-finiteness
   (`PaperLib.ProbabilityTheory.measure_withDensity_preimage_add_le`,
   `PaperLib.ProbabilityTheory.lintegral_le_comp_add_of_antitone_density`,
   `PaperLib.ProbabilityTheory.integral_le_comp_add_of_antitone_density`,
   `PaperLib.ProbabilityTheory.integral_le_comp_add_of_even_antitone_abs`)**:
   for a right-invariant measure $\mu$ on an additive measurable group $(E, +)$ and a probability
   measure $\nu = f \cdot \mu$ ($f \ge 0$), shifting an upper set of $f$ never increases its
   $\nu$-mass; dually, $\int h(u) \, d\nu(u) \le \int h(u + a) \, d\nu(u)$ whenever $h$ is
   antitone in $f$ (e.g. symmetric unimodal location models on $\mathbb{R}$), with no
   `SigmaFinite μ` hypothesis.

## Main declarations

- `PaperLib.ProbabilityTheory.IsUpperSetOf`, `PaperLib.ProbabilityTheory.IsUpperFun`,
  `PaperLib.ProbabilityTheory.PreorderStochasticallyLe`: relation-based upper sets, upper
  functions, and stochastic dominance.
- `PaperLib.ProbabilityTheory.lintegral_le_of_preorderStochasticallyLe`,
  `PaperLib.ProbabilityTheory.integral_le_of_preorderStochasticallyLe_of_nonneg`,
  `PaperLib.ProbabilityTheory.integral_le_of_preorderStochasticallyLe`: Bergmann's dominance
  theorem.
- `PaperLib.ProbabilityTheory.plausibilityPreorder`,
  `PaperLib.ProbabilityTheory.mem_possibilityCredalSet_iff_preorderStochasticallyLe`,
  `PaperLib.ProbabilityTheory.possibilityChoquetE_eq_lintegral_of_isUpperFun`,
  `PaperLib.ProbabilityTheory.possibilityChoquet_eq_integral_of_isUpperFun`: credal set
  characterization via plausibility preorder stochastic dominance and Choquet supremum attainment.
- `PaperLib.ProbabilityTheory.measure_withDensity_preimage_add_le`,
  `PaperLib.ProbabilityTheory.lintegral_le_comp_add_of_antitone_density`,
  `PaperLib.ProbabilityTheory.integral_le_comp_add_of_antitone_density`,
  `PaperLib.ProbabilityTheory.integral_le_comp_add_of_even_antitone_abs`: Haar Bathtub
  rearrangement.
- `PaperLib.ProbabilityTheory.exists_not_preorderStochasticallyLe_fin2`: finite non-dominance
  witness.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Preorder stochastic dominance and Bergmann's theorem -/

section PreorderOrder

/-- A subset `U : Set Θ` is an **upper set** with respect to `r : Θ → Θ → Prop` if `r θ₁ θ₂`
and `θ₁ ∈ U` imply `θ₂ ∈ U`. -/
def IsUpperSetOf {Θ : Type*} (r : Θ → Θ → Prop) (U : Set Θ) : Prop :=
  ∀ ⦃θ₁ θ₂ : Θ⦄, r θ₁ θ₂ → θ₁ ∈ U → θ₂ ∈ U

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsUpperSetOf`. -/
lemma isUpperSetOf_def {Θ : Type*} (r : Θ → Θ → Prop) (U : Set Θ) :
    IsUpperSetOf r U = ∀ ⦃θ₁ θ₂ : Θ⦄, r θ₁ θ₂ → θ₁ ∈ U → θ₂ ∈ U := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsUpperSetOf`. -/
@[grind =] lemma isUpperSetOf_iff {Θ : Type*} {r : Θ → Θ → Prop} {U : Set Θ} :
    IsUpperSetOf r U ↔ ∀ ⦃θ₁ θ₂ : Θ⦄, r θ₁ θ₂ → θ₁ ∈ U → θ₂ ∈ U := by rfl

/-- A function `f : Θ → α` is **increasing (upper-monotone)** with respect to `r : Θ → Θ → Prop`
if `r θ₁ θ₂` implies `f θ₁ ≤ f θ₂`. -/
def IsUpperFun {Θ α : Type*} [LE α] (r : Θ → Θ → Prop) (f : Θ → α) : Prop :=
  ∀ ⦃θ₁ θ₂ : Θ⦄, r θ₁ θ₂ → f θ₁ ≤ f θ₂

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsUpperFun`. -/
lemma isUpperFun_def {Θ α : Type*} [LE α] (r : Θ → Θ → Prop) (f : Θ → α) :
    IsUpperFun r f = ∀ ⦃θ₁ θ₂ : Θ⦄, r θ₁ θ₂ → f θ₁ ≤ f θ₂ := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsUpperFun`. -/
@[grind =] lemma isUpperFun_iff {Θ α : Type*} [LE α] {r : Θ → Θ → Prop} {f : Θ → α} :
    IsUpperFun r f ↔ ∀ ⦃θ₁ θ₂ : Θ⦄, r θ₁ θ₂ → f θ₁ ≤ f θ₂ := by rfl

/-- Strict superlevel sets `{θ | c < f θ}` of an `r`-increasing function are `r`-upper sets. -/
lemma isUpperSetOf_lt {Θ α : Type*} [Preorder α] {r : Θ → Θ → Prop} {f : Θ → α}
    (hf : IsUpperFun r f) (c : α) : IsUpperSetOf r {θ : Θ | c < f θ} :=
  fun _ _ h hθ ↦ lt_of_lt_of_le hθ (hf h)

/-- Closed superlevel sets `{θ | c ≤ f θ}` of an `r`-increasing function are `r`-upper sets. -/
lemma isUpperSetOf_le {Θ α : Type*} [Preorder α] {r : Θ → Θ → Prop} {f : Θ → α}
    (hf : IsUpperFun r f) (c : α) : IsUpperSetOf r {θ : Θ | c ≤ f θ} :=
  fun _ _ h hθ ↦ le_trans hθ (hf h)

/-- **Preorder stochastic dominance**: `PreorderStochasticallyLe r Q₁ Q₂` holds if `Q₁ U ≤ Q₂ U`
for every measurable `r`-upper set `U : Set Θ`. -/
def PreorderStochasticallyLe {Θ : Type*} [MeasurableSpace Θ] (r : Θ → Θ → Prop)
    (Q₁ Q₂ : Measure Θ) : Prop :=
  ∀ U : Set Θ, MeasurableSet U → IsUpperSetOf r U → Q₁ U ≤ Q₂ U

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.PreorderStochasticallyLe`. -/
lemma preorderStochasticallyLe_def {Θ : Type*} [MeasurableSpace Θ] (r : Θ → Θ → Prop)
    (Q₁ Q₂ : Measure Θ) :
    PreorderStochasticallyLe r Q₁ Q₂ =
      ∀ U : Set Θ, MeasurableSet U → IsUpperSetOf r U → Q₁ U ≤ Q₂ U := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.PreorderStochasticallyLe`. -/
@[grind =] lemma preorderStochasticallyLe_iff {Θ : Type*} [MeasurableSpace Θ]
    {r : Θ → Θ → Prop} {Q₁ Q₂ : Measure Θ} :
    PreorderStochasticallyLe r Q₁ Q₂ ↔
      ∀ U : Set Θ, MeasurableSet U → IsUpperSetOf r U → Q₁ U ≤ Q₂ U := by rfl

/-- Reflexivity of `PreorderStochasticallyLe`. -/
lemma preorderStochasticallyLe_refl {Θ : Type*} [MeasurableSpace Θ] (r : Θ → Θ → Prop)
    (Q : Measure Θ) : PreorderStochasticallyLe r Q Q := fun _ _ _ ↦ le_rfl

/-- Transitivity of `PreorderStochasticallyLe`. -/
lemma preorderStochasticallyLe_trans {Θ : Type*} [MeasurableSpace Θ] {r : Θ → Θ → Prop}
    {Q₁ Q₂ Q₃ : Measure Θ} (h₁₂ : PreorderStochasticallyLe r Q₁ Q₂)
    (h₂₃ : PreorderStochasticallyLe r Q₂ Q₃) :
    PreorderStochasticallyLe r Q₁ Q₃ :=
  fun U hm hU ↦ (h₁₂ U hm hU).trans (h₂₃ U hm hU)

/-- **Bergmann's theorem (extended nonnegative)**: stochastic dominance `Q₁ ≤_st Q₂` wrt `r`
implies `∫⁻ θ, f θ ∂Q₁ ≤ ∫⁻ θ, f θ ∂Q₂` for every measurable `r`-increasing
`f : Θ → [0, ∞]`. -/
theorem lintegral_le_of_preorderStochasticallyLe {Θ : Type*} [MeasurableSpace Θ]
    {r : Θ → Θ → Prop} {Q₁ Q₂ : Measure Θ} (hst : PreorderStochasticallyLe r Q₁ Q₂)
    {f : Θ → ℝ≥0∞} (hf : Measurable f) (hf_mono : IsUpperFun r f) :
    ∫⁻ θ, f θ ∂Q₁ ≤ ∫⁻ θ, f θ ∂Q₂ := by
  have h1 : (∫⁻ θ, f θ ∂Q₁) = ∫⁻ t in Ioi (0 : ℝ), Q₁ {θ : Θ | ENNReal.ofReal t < f θ} := by
    simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul Q₁ hf.aemeasurable one_pos
  have h2 : (∫⁻ θ, f θ ∂Q₂) = ∫⁻ t in Ioi (0 : ℝ), Q₂ {θ : Θ | ENNReal.ofReal t < f θ} := by
    simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul Q₂ hf.aemeasurable one_pos
  rw [h1, h2]
  exact setLIntegral_mono' measurableSet_Ioi fun t _ ↦
    hst {θ : Θ | ENNReal.ofReal t < f θ} (measurableSet_lt measurable_const hf)
      (isUpperSetOf_lt hf_mono (ENNReal.ofReal t))

/-- When `0 ≤ f` is measurable, `r`-increasing, and integrable under `Q₂`, stochastic dominance
`Q₁ ≤_st Q₂` transfers integrability to `Q₁`. -/
theorem integrable_of_preorderStochasticallyLe {Θ : Type*} [MeasurableSpace Θ]
    {r : Θ → Θ → Prop} {Q₁ Q₂ : Measure Θ} (hst : PreorderStochasticallyLe r Q₁ Q₂)
    {f : Θ → ℝ} (hf : Measurable f) (hf_nonneg : ∀ θ, 0 ≤ f θ) (hf_mono : IsUpperFun r f)
    (hint₂ : Integrable f Q₂) :
    Integrable f Q₁ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hfun : (fun θ ↦ ‖f θ‖ₑ) = fun θ ↦ ENNReal.ofReal (f θ) := by
    ext θ; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg θ)]
  have hmono_enn : IsUpperFun r (fun θ ↦ ENNReal.ofReal (f θ)) :=
    fun _ _ h ↦ ENNReal.ofReal_le_ofReal (hf_mono h)
  have hle := lintegral_le_of_preorderStochasticallyLe hst
    (ENNReal.measurable_ofReal.comp hf) hmono_enn
  change (∫⁻ θ, ENNReal.ofReal (f θ) ∂Q₁) ≤ ∫⁻ θ, ENNReal.ofReal (f θ) ∂Q₂ at hle
  rw [← hfun] at hle
  exact hle.trans_lt hint₂.2

/-- **Bergmann's theorem (nonnegative real)**: under `0 ≤ f` measurable, `r`-increasing, and
integrable wrt `Q₂`, `Q₁ ≤_st Q₂` implies `∫ θ, f θ ∂Q₁ ≤ ∫ θ, f θ ∂Q₂`. -/
theorem integral_le_of_preorderStochasticallyLe_of_nonneg {Θ : Type*} [MeasurableSpace Θ]
    {r : Θ → Θ → Prop} {Q₁ Q₂ : Measure Θ} (hst : PreorderStochasticallyLe r Q₁ Q₂)
    {f : Θ → ℝ} (hf : Measurable f) (hf_nonneg : ∀ θ, 0 ≤ f θ) (hf_mono : IsUpperFun r f)
    (hint₂ : Integrable f Q₂) :
    ∫ θ, f θ ∂Q₁ ≤ ∫ θ, f θ ∂Q₂ := by
  have hint₁ := integrable_of_preorderStochasticallyLe hst hf hf_nonneg hf_mono hint₂
  have hmono_enn : IsUpperFun r (fun θ ↦ ENNReal.ofReal (f θ)) :=
    fun _ _ h ↦ ENNReal.ofReal_le_ofReal (hf_mono h)
  have hle := lintegral_le_of_preorderStochasticallyLe hst
    (ENNReal.measurable_ofReal.comp hf) hmono_enn
  have h1 : ENNReal.ofReal (∫ θ, f θ ∂Q₁) ≤ ENNReal.ofReal (∫ θ, f θ ∂Q₂) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint₁ (ae_of_all _ hf_nonneg),
      ofReal_integral_eq_lintegral_ofReal hint₂ (ae_of_all _ hf_nonneg)]
    exact hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf_nonneg)).mp h1

/-- **Bergmann's theorem (general signed real, probability measures)**: for probability measures
`Q₁, Q₂` with `Q₁ ≤_st Q₂` wrt `r`, any measurable `r`-increasing `f : Θ → ℝ` integrable under
both `Q₁` and `Q₂` satisfies `∫ θ, f θ ∂Q₁ ≤ ∫ θ, f θ ∂Q₂`. -/
theorem integral_le_of_preorderStochasticallyLe {Θ : Type*} [MeasurableSpace Θ]
    {r : Θ → Θ → Prop} {Q₁ Q₂ : Measure Θ} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hst : PreorderStochasticallyLe r Q₁ Q₂) {f : Θ → ℝ} (hf : Measurable f)
    (hf_mono : IsUpperFun r f) (hint₁ : Integrable f Q₁) (hint₂ : Integrable f Q₂) :
    ∫ θ, f θ ∂Q₁ ≤ ∫ θ, f θ ∂Q₂ := by
  have hpos_le : (∫⁻ θ, ENNReal.ofReal (f θ) ∂Q₁) ≤ ∫⁻ θ, ENNReal.ofReal (f θ) ∂Q₂ :=
    lintegral_le_of_preorderStochasticallyLe hst (ENNReal.measurable_ofReal.comp hf)
      fun _ _ h ↦ ENNReal.ofReal_le_ofReal (hf_mono h)
  have hneg_le : (∫⁻ θ, ENNReal.ofReal (-f θ) ∂Q₂) ≤ ∫⁻ θ, ENNReal.ofReal (-f θ) ∂Q₁ := by
    have hlayer₁ : (∫⁻ θ, ENNReal.ofReal (-f θ) ∂Q₁) =
        ∫⁻ t in Ioi (0 : ℝ), Q₁ {θ : Θ | ENNReal.ofReal t < ENNReal.ofReal (-f θ)} := by
      simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul Q₁
        (ENNReal.measurable_ofReal.comp hf.neg).aemeasurable one_pos
    have hlayer₂ : (∫⁻ θ, ENNReal.ofReal (-f θ) ∂Q₂) =
        ∫⁻ t in Ioi (0 : ℝ), Q₂ {θ : Θ | ENNReal.ofReal t < ENNReal.ofReal (-f θ)} := by
      simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul Q₂
        (ENNReal.measurable_ofReal.comp hf.neg).aemeasurable one_pos
    rw [hlayer₁, hlayer₂]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    have hset : {θ : Θ | ENNReal.ofReal t < ENNReal.ofReal (-f θ)} = {θ : Θ | -t ≤ f θ}ᶜ := by
      ext θ
      simp only [mem_ofPred_eq, mem_compl_iff, not_le]
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)]
      constructor <;> intro h <;> linarith
    have hm_up : MeasurableSet {θ : Θ | -t ≤ f θ} := hf measurableSet_Ici
    have hup_le : Q₁ {θ : Θ | -t ≤ f θ} ≤ Q₂ {θ : Θ | -t ≤ f θ} :=
      hst {θ : Θ | -t ≤ f θ} hm_up (isUpperSetOf_le hf_mono (-t))
    rw [hset]
    have hcomp₁ : Q₁ {θ : Θ | -t ≤ f θ}ᶜ = 1 - Q₁ {θ : Θ | -t ≤ f θ} := by
      rw [measure_compl hm_up (measure_ne_top Q₁ _), measure_univ]
    have hcomp₂ : Q₂ {θ : Θ | -t ≤ f θ}ᶜ = 1 - Q₂ {θ : Θ | -t ≤ f θ} := by
      rw [measure_compl hm_up (measure_ne_top Q₂ _), measure_univ]
    rw [hcomp₁, hcomp₂]
    exact tsub_le_tsub_left hup_le 1
  have hfin_pos₂ : (∫⁻ θ, ENNReal.ofReal (f θ) ∂Q₂) < ⊤ := by
    refine (lintegral_mono fun θ ↦ ?_).trans_lt hint₂.2
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (f θ))
  have hfin_neg₁ : (∫⁻ θ, ENNReal.ofReal (-f θ) ∂Q₁) < ⊤ := by
    refine (lintegral_mono fun θ ↦ ?_).trans_lt hint₁.2
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs (f θ))
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint₁,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint₂]
  have h1 := ENNReal.toReal_mono hfin_pos₂.ne hpos_le
  have h2 := ENNReal.toReal_mono hfin_neg₁.ne hneg_le
  linarith

end PreorderOrder

/-! ### 2. Plausibility preorder and credal stochastic dominance -/

section PlausibilityPreorderCredal

/-- **Plausibility preorder (`eq:order` repaired)**: `θ₁ ≼ θ₂` iff `π θ₂ ≤ π θ₁` (points with
smaller plausibility lie higher in the preorder so more extreme outcomes sit at the top). -/
def plausibilityPreorder {Θ : Type*} (π : Θ → ℝ) (θ₁ θ₂ : Θ) : Prop :=
  π θ₂ ≤ π θ₁

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.plausibilityPreorder`. -/
lemma plausibilityPreorder_def {Θ : Type*} (π : Θ → ℝ) (θ₁ θ₂ : Θ) :
    plausibilityPreorder π θ₁ θ₂ = (π θ₂ ≤ π θ₁) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.plausibilityPreorder`. -/
@[simp, grind =] lemma plausibilityPreorder_iff {Θ : Type*} {π : Θ → ℝ} {θ₁ θ₂ : Θ} :
    plausibilityPreorder π θ₁ θ₂ ↔ π θ₂ ≤ π θ₁ := by rfl

/-- Cut-membership equivalence: `π θ₂ ≤ π θ₁` iff every plausibility cut containing `θ₂` also
contains `θ₁`. -/
theorem plausibilityPreorder_iff_forall_cut {Θ : Type*} (π : Θ → ℝ) (θ₁ θ₂ : Θ) :
    plausibilityPreorder π θ₁ θ₂ ↔
      ∀ α : ℝ, θ₂ ∈ plausibilityCut π α → θ₁ ∈ plausibilityCut π α := by
  constructor
  · intro h α hθ₂
    exact mem_plausibilityCut_iff.mpr (lt_of_lt_of_le (mem_plausibilityCut_iff.mp hθ₂) h)
  · intro h
    rw [plausibilityPreorder_iff, ← not_lt]
    intro hlt
    exact (by simp : θ₁ ∉ plausibilityCut π (π θ₁)) (h (π θ₁) (mem_plausibilityCut_iff.mpr hlt))

/-- Reflexivity of `plausibilityPreorder`. -/
lemma plausibilityPreorder_refl {Θ : Type*} (π : Θ → ℝ) (θ : Θ) :
    plausibilityPreorder π θ θ := le_rfl

/-- Transitivity of `plausibilityPreorder`. -/
lemma plausibilityPreorder_trans {Θ : Type*} {π : Θ → ℝ} {θ₁ θ₂ θ₃ : Θ}
    (h₁₂ : plausibilityPreorder π θ₁ θ₂) (h₂₃ : plausibilityPreorder π θ₂ θ₃) :
    plausibilityPreorder π θ₁ θ₃ := h₂₃.trans h₁₂

/-- Every cut complement `(plausibilityCut π α)ᶜ = {θ | π θ ≤ α}` is an upper set of
`plausibilityPreorder π`. -/
lemma compl_plausibilityCut_isUpperSet {Θ : Type*} (π : Θ → ℝ) (α : ℝ) :
    IsUpperSetOf (plausibilityPreorder π) (plausibilityCut π α)ᶜ := by
  intro θ₁ θ₂ h hθ₁
  rw [mem_compl_iff, mem_plausibilityCut_iff, not_lt] at hθ₁ ⊢
  exact h.trans hθ₁

/-- **Credal Stochastic Dominance Characterization (`thm:cd`)**: for a maximally specific
atomless contour `π = specificContour P_U f ux` and reference pushforward `Q⋆ = P_U.map ux.symm`,
a measure `Q` belongs to `possibilityCredalSet π` if and only if `Q` is a probability measure
stochastically dominated by `Q⋆` under `plausibilityPreorder π`. -/
theorem mem_possibilityCredalSet_iff_preorderStochasticallyLe {Θ Aux : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Aux] (P_U : Measure Aux) [IsProbabilityMeasure P_U]
    {f : Aux → ℝ} (hf : Measurable f) (hatom : ∀ z : ℝ, P_U {u : Aux | f u = z} = 0)
    (ux : Θ ≃ᵐ Aux) (Q : Measure Θ) :
    Q ∈ possibilityCredalSet (specificContour P_U f ux) ↔
      IsProbabilityMeasure Q ∧
        PreorderStochasticallyLe (plausibilityPreorder (specificContour P_U f ux)) Q
          (P_U.map ux.symm) := by
  let π := specificContour P_U f ux
  let Qstar := P_U.map ux.symm
  have hπ_meas : Measurable π := measurable_specificContour P_U hf ux
  have hπ_Icc : ∀ θ, π θ ∈ Icc (0 : ℝ) 1 := specificContour_mem_Icc P_U f ux
  rw [mem_possibilityCredalSet_iff_forall_plausibilityCut hπ_meas hπ_Icc]
  refine and_congr_right fun hQ ↦ ⟨fun hcd U hmU hU ↦ ?_, fun hst α hα ↦ ?_⟩
  · rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    · let α : ℝ := possibilityMeasure π U
      have hα0 : 0 ≤ α := possibilityMeasure_nonneg (fun θ ↦ (hπ_Icc θ).1) U
      have hα1 : α ≤ 1 := possibilityMeasure_le_one (fun θ ↦ (hπ_Icc θ).2) U
      have hQ_le_α : Q.real U ≤ α := by
        have hdom := (mem_possibilityCredalSet_iff_forall_plausibilityCut hπ_meas hπ_Icc).mpr
          ⟨hQ, hcd⟩
        exact (mem_possibilityCredalSet_iff.mp hdom).2 U hmU
      have hα_le_Qstar : α ≤ Qstar.real U := by
        by_contra hlt
        have hlt' : Qstar.real U < α := lt_of_not_ge hlt
        let β : ℝ := (Qstar.real U + α) / 2
        have hQ_lt_β : Qstar.real U < β := by dsimp [β]; linarith
        have hβ_lt_α : β < α := by dsimp [β]; linarith
        have hβ_Icc : β ∈ Icc (0 : ℝ) 1 :=
          ⟨le_trans measureReal_nonneg hQ_lt_β.le, hβ_lt_α.le.trans hα1⟩
        obtain ⟨_, ⟨θ₀, hθ₀U, rfl⟩, hβ_lt_π⟩ :=
          (lt_csSup_iff (bddAbove_image_of_le_one (fun x ↦ (hπ_Icc x).2) U)
            (hne.image π)).mp (by rwa [← possibilityMeasure_apply])
        have hsub : (plausibilityCut π β)ᶜ ⊆ U := fun θ hθ ↦
          hU (le_trans (not_lt.mp fun h ↦ hθ (mem_plausibilityCut_iff.mpr h)) hβ_lt_π.le) hθ₀U
        have hQstar_β : Qstar.real (plausibilityCut π β)ᶜ = β :=
          measureReal_plausibilityCut_compl_eq_of_atomless P_U hf hatom ux hβ_Icc
        have hmono := measureReal_mono (μ := Qstar) hsub
        linarith
      have hreal : Q.real U ≤ Qstar.real U := hQ_le_α.trans hα_le_Qstar
      rw [measureReal_def, measureReal_def] at hreal
      exact (ENNReal.toReal_le_toReal (measure_ne_top Q U) (measure_ne_top Qstar U)).mp hreal
  · have hm_cut : MeasurableSet (plausibilityCut π α) := measurableSet_plausibilityCut hπ_meas α
    have hcomp_le : Q (plausibilityCut π α)ᶜ ≤ Qstar (plausibilityCut π α)ᶜ :=
      hst (plausibilityCut π α)ᶜ hm_cut.compl (compl_plausibilityCut_isUpperSet π α)
    have hreal : Q.real (plausibilityCut π α)ᶜ ≤ Qstar.real (plausibilityCut π α)ᶜ := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top Qstar _) hcomp_le
    rw [measureReal_plausibilityCut_compl_eq_of_atomless P_U hf hatom ux hα,
      probReal_compl_eq_one_sub hm_cut] at hreal
    linarith

/-- **Extended Choquet supremum attainment under plausibility preorder (`thm:risk` core)**:
when `f : Θ → [0, ∞]` is measurable and upper-monotone with respect to
`plausibilityPreorder (specificContour P_U g ux)`, the Choquet integral equals the expectation
under `Q⋆ = P_U.map ux.symm`. -/
theorem possibilityChoquetE_eq_lintegral_of_isUpperFun {Θ Aux : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Aux]
    (P_U : Measure Aux) [IsProbabilityMeasure P_U] {g : Aux → ℝ} (hg : Measurable g)
    (hatom : ∀ z : ℝ, P_U {u : Aux | g u = z} = 0) (ux : Θ ≃ᵐ Aux)
    {f : Θ → ℝ≥0∞} (hf : Measurable f)
    (hf_mono : IsUpperFun (plausibilityPreorder (specificContour P_U g ux)) f) :
    possibilityChoquetE (specificContour P_U g ux) f = ∫⁻ θ, f θ ∂(P_U.map ux.symm) := by
  let π := specificContour P_U g ux
  let Qstar := P_U.map ux.symm
  rw [possibilityChoquetE_eq_iSup_lintegral (measurable_specificContour P_U hg ux)
    (specificContour_mem_Icc P_U g ux) (sSup_range_specificContour_eq_one P_U hg hatom ux) hf]
  refine le_antisymm ?_
    (le_iSup₂ (f := fun (Q : Measure Θ) (_ : Q ∈ possibilityCredalSet π) ↦ ∫⁻ θ, f θ ∂Q) Qstar
      (pushforward_mem_possibilityCredalSet_of_atomless P_U hg hatom ux))
  refine iSup₂_le fun Q hQ ↦ ?_
  have hst := ((mem_possibilityCredalSet_iff_preorderStochasticallyLe P_U hg hatom ux Q).mp hQ).2
  exact lintegral_le_of_preorderStochasticallyLe hst hf hf_mono

/-- **Real Choquet supremum attainment under plausibility preorder (`thm:risk` core)**:
when `f : Θ → [0, ∞)` is measurable, upper-monotone with respect to
`plausibilityPreorder (specificContour P_U g ux)`, and integrable under `Q⋆ = P_U.map ux.symm`,
the real Choquet integral equals `∫ θ, f θ ∂(P_U.map ux.symm)`. -/
theorem possibilityChoquet_eq_integral_of_isUpperFun {Θ Aux : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Aux]
    (P_U : Measure Aux) [IsProbabilityMeasure P_U] {g : Aux → ℝ} (hg : Measurable g)
    (hatom : ∀ z : ℝ, P_U {u : Aux | g u = z} = 0) (ux : Θ ≃ᵐ Aux)
    {f : Θ → ℝ} (hf : Measurable f) (hf_nonneg : ∀ θ, 0 ≤ f θ)
    (hf_mono : IsUpperFun (plausibilityPreorder (specificContour P_U g ux)) f)
    (hint : Integrable f (P_U.map ux.symm)) :
    possibilityChoquet (specificContour P_U g ux) f = ∫ θ, f θ ∂(P_U.map ux.symm) := by
  let π := specificContour P_U g ux
  let Qstar := P_U.map ux.symm
  have hf_enn_mono :
      IsUpperFun (plausibilityPreorder π) (fun θ ↦ ENNReal.ofReal (f θ)) :=
    fun _ _ h ↦ ENNReal.ofReal_le_ofReal (hf_mono h)
  have hE : possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) =
      ∫⁻ θ, ENNReal.ofReal (f θ) ∂Qstar :=
    possibilityChoquetE_eq_lintegral_of_isUpperFun P_U hg hatom ux
      (ENNReal.measurable_ofReal.comp hf) hf_enn_mono
  have hfin_int : (∫⁻ θ, ENNReal.ofReal (f θ) ∂Qstar) < ⊤ := by
    have hfun : (fun θ ↦ ‖f θ‖ₑ) = fun θ ↦ ENNReal.ofReal (f θ) := by
      ext θ; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg θ)]
    rw [← hfun]
    exact hint.2
  have hfin : possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) ≠ ⊤ :=
    (hE.symm ▸ hfin_int).ne
  have hofReal :
      ENNReal.ofReal (possibilityChoquet π f) = ENNReal.ofReal (∫ θ, f θ ∂Qstar) := by
    rw [ofReal_possibilityChoquet_eq_E hf_nonneg hfin, hE,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nonneg)]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (possibilityChoquet_nonneg hf_nonneg) (integral_nonneg hf_nonneg)).mp hofReal

/-- Finite witness on `Fin 2`: a normalized contour `π` together with two probability measures
`Q₁ = Measure.dirac 0` and `Q₂ = Measure.dirac 1` failing
`PreorderStochasticallyLe (plausibilityPreorder π) Q₁ Q₂`. -/
theorem exists_not_preorderStochasticallyLe_fin2 :
    ∃ (π : Fin 2 → ℝ) (Q₁ Q₂ : Measure (Fin 2)),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
        ¬ PreorderStochasticallyLe (plausibilityPreorder π) Q₁ Q₂ := by
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1
  refine ⟨π, Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance, ?_⟩
  intro hst
  have hup : IsUpperSetOf (plausibilityPreorder π) ({0} : Set (Fin 2)) := by
    intro a b hab ha
    fin_cases a <;> fin_cases b
    · exact ha
    · exfalso; simp [plausibilityPreorder_iff, π] at hab; norm_num at hab
    · simp at ha
    · exact ha
  have hle := hst {0} (measurableSet_singleton 0) hup
  have h0 : (Measure.dirac (0 : Fin 2)) {0} = 1 := by simp
  have h1 : (Measure.dirac (1 : Fin 2)) {0} = 0 := by simp
  rw [h0, h1] at hle
  norm_num at hle

end PlausibilityPreorderCredal

/-! ### 3. Haar Bathtub rearrangement without `SigmaFinite` -/

section HaarBathtub

/-- **Haar Bathtub Set Inequality**: for a right-invariant measure `μ` on `[AddGroup E]` and a
probability measure `ν = μ.withDensity (fun u ↦ ENNReal.ofReal (f u))` (`f ≥ 0`), any
measurable upper set `U` of `f` (`f x ≤ f y → x ∈ U → y ∈ U`) satisfies `ν ((· + a) ⁻¹' U) ≤ ν U`
for every `a : E`, without any `SigmaFinite μ` assumption. -/
theorem measure_withDensity_preimage_add_le {E : Type*} [MeasurableSpace E] [AddGroup E]
    [MeasurableAdd E] (μ : Measure E) [μ.IsAddRightInvariant] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u)
    [IsProbabilityMeasure (μ.withDensity fun u ↦ ENNReal.ofReal (f u))]
    {U : Set E} (hmU : MeasurableSet U) (hU : ∀ ⦃x y : E⦄, f x ≤ f y → x ∈ U → y ∈ U)
    (a : E) :
    (μ.withDensity fun u ↦ ENNReal.ofReal (f u)) ((fun u ↦ u + a) ⁻¹' U) ≤
      (μ.withDensity fun u ↦ ENNReal.ofReal (f u)) U := by
  let w : E → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (f u)
  let ν : Measure E := μ.withDensity w
  change ν ((fun u ↦ u + a) ⁻¹' U) ≤ ν U
  let T : Set E := (fun u ↦ u + a) ⁻¹' U
  have hmT : MeasurableSet T := hmU.preimage (measurable_add_const a)
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp
  · have hbdd_below : BddBelow (f '' U) := ⟨0, fun _ ⟨u, _, hu⟩ ↦ hu ▸ hf_nonneg u⟩
    let s₀ : ℝ := sInf (f '' U)
    have hs₀_nonneg : 0 ≤ s₀ := Real.sInf_nonneg fun _ ⟨u, _, hu⟩ ↦ hu ▸ hf_nonneg u
    have hgt_sub : {u : E | s₀ < f u} ⊆ U := by
      intro u hu
      obtain ⟨_, ⟨x, hxU, rfl⟩, hx_lt⟩ := (csInf_lt_iff hbdd_below (hUne.image f)).mp hu
      exact hU hx_lt.le hxU
    have hU_sub_ge : ∀ u ∈ U, s₀ ≤ f u := fun u hu ↦ csInf_le hbdd_below (mem_image_of_mem f hu)
    rcases eq_or_lt_of_le hs₀_nonneg with hs₀_zero | hs₀_pos
    · have hsub0 : {u : E | 0 < f u} ⊆ U := by
        simpa [← hs₀_zero] using hgt_sub
      have hcompl_sub : Uᶜ ⊆ {u : E | f u = 0} := by
        intro u hu
        by_contra hne0
        have hpos : 0 < f u := lt_of_le_of_ne (hf_nonneg u) (Ne.symm hne0)
        exact hu (hsub0 hpos)
      have hnull0 : ν {u : E | f u = 0} = 0 := by
        have hm0 : MeasurableSet {u : E | f u = 0} := hf_meas (measurableSet_singleton 0)
        rw [withDensity_apply w hm0]
        have hzero : ∫⁻ u in {u : E | f u = 0}, w u ∂μ = ∫⁻ _ in {u : E | f u = 0}, 0 ∂μ := by
          refine setLIntegral_congr_fun hm0 fun u hu ↦ ?_
          simp [w, mem_ofPred_eq.mp hu]
        simp [hzero]
      have hU_compl : ν Uᶜ = 0 := le_antisymm ((measure_mono hcompl_sub).trans_eq hnull0) zero_le
      have hU_one : ν U = 1 := by
        have hsum : ν U + ν Uᶜ = 1 := by rw [measure_add_measure_compl hmU, measure_univ]
        rwa [hU_compl, add_zero] at hsum
      calc ν T ≤ ν univ := measure_mono (subset_univ T)
        _ = 1 := measure_univ
        _ = ν U := hU_one.symm
    · have hw_s₀_pos : (0 : ℝ≥0∞) < ENNReal.ofReal s₀ := ENNReal.ofReal_pos.mpr hs₀_pos
      have hμU_bound : ENNReal.ofReal s₀ * μ U ≤ ν U := by
        rw [withDensity_apply w hmU, ← setLIntegral_const U (ENNReal.ofReal s₀)]
        exact setLIntegral_mono' hmU fun u hu ↦ ENNReal.ofReal_le_ofReal (hU_sub_ge u hu)
      have hνU_le : ν U ≤ 1 := prob_le_one
      have hμU_ne_top : μ U ≠ ⊤ := by
        intro htop
        have : ENNReal.ofReal s₀ * μ U = ⊤ := by
          rw [htop, ENNReal.mul_top hw_s₀_pos.ne']
        have htop_le : (⊤ : ℝ≥0∞) ≤ 1 := this ▸ hμU_bound.trans hνU_le
        exact not_le_of_gt (by simp : (1 : ℝ≥0∞) < ⊤) htop_le
      have hμT_eq : μ T = μ U := measure_preimage_add_right μ a U
      have hμ_inter_ne_top : μ (U ∩ T) ≠ ⊤ :=
        ne_top_of_le_ne_top hμU_ne_top (measure_mono inter_subset_left)
      have hsplitU : μ (U ∩ T) + μ (U \ T) = μ U := measure_inter_add_sdiff U hmT
      have hsplitT : μ (U ∩ T) + μ (T \ U) = μ U := by
        rw [inter_comm, measure_inter_add_sdiff T hmU, hμT_eq]
      have hdiff_eq : μ (T \ U) = μ (U \ T) := (ENNReal.add_left_inj hμ_inter_ne_top).mp
        (by rw [add_comm, hsplitT, add_comm, hsplitU])
      have hTS_le : ν (T \ U) ≤ ENNReal.ofReal s₀ * μ (T \ U) := by
        rw [withDensity_apply w (hmT.diff hmU), ← setLIntegral_const (T \ U) (ENNReal.ofReal s₀)]
        refine setLIntegral_mono' (hmT.diff hmU) fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
        rw [← not_lt]
        intro hlt
        exact hu.2 (hgt_sub hlt)
      have hST_ge : ENNReal.ofReal s₀ * μ (U \ T) ≤ ν (U \ T) := by
        rw [withDensity_apply w (hmU.diff hmT), ← setLIntegral_const (U \ T) (ENNReal.ofReal s₀)]
        exact setLIntegral_mono' (hmU.diff hmT) fun u hu ↦
          ENNReal.ofReal_le_ofReal (hU_sub_ge u hu.1)
      have hdiff_ν : ν (T \ U) ≤ ν (U \ T) := hTS_le.trans (hdiff_eq ▸ hST_ge)
      calc ν T = ν (T ∩ U) + ν (T \ U) := (measure_inter_add_sdiff T hmU).symm
        _ = ν (U ∩ T) + ν (T \ U) := by rw [inter_comm]
        _ ≤ ν (U ∩ T) + ν (U \ T) := add_le_add le_rfl hdiff_ν
        _ = ν U := measure_inter_add_sdiff U hmT

/-- Extended nonnegative **Haar Bathtub rearrangement (monotone density direction)**: if `g` is
measurable and monotone in the density `f` (`f x ≤ f y → g x ≤ g y`), then `∫⁻ u, g (u + a) ∂ν ≤
∫⁻ u, g u ∂ν` where `ν = μ.withDensity (fun u ↦ ENNReal.ofReal (f u))`. -/
theorem lintegral_comp_add_le_of_monotone_density {E : Type*} [MeasurableSpace E] [AddGroup E]
    [MeasurableAdd E] (μ : Measure E) [μ.IsAddRightInvariant] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u)
    [IsProbabilityMeasure (μ.withDensity fun u ↦ ENNReal.ofReal (f u))]
    {g : E → ℝ≥0∞} (hg_meas : Measurable g) (hg_mono : ∀ ⦃x y : E⦄, f x ≤ f y → g x ≤ g y)
    (a : E) :
    ∫⁻ u, g (u + a) ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) ≤
      ∫⁻ u, g u ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) := by
  let ν : Measure E := μ.withDensity fun u ↦ ENNReal.ofReal (f u)
  have hga : Measurable (fun u ↦ g (u + a)) := hg_meas.comp (measurable_add_const a)
  have h1 :
      (∫⁻ u, g (u + a) ∂ν) = ∫⁻ t in Ioi (0 : ℝ), ν {u : E | ENNReal.ofReal t < g (u + a)} := by
    simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hga.aemeasurable one_pos
  have h2 : (∫⁻ u, g u ∂ν) = ∫⁻ t in Ioi (0 : ℝ), ν {u : E | ENNReal.ofReal t < g u} := by
    simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hg_meas.aemeasurable
      one_pos
  rw [h1, h2]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  have hmU : MeasurableSet {u : E | ENNReal.ofReal t < g u} :=
    measurableSet_lt measurable_const hg_meas
  have hU : ∀ ⦃x y : E⦄, f x ≤ f y → x ∈ {u : E | ENNReal.ofReal t < g u} →
      y ∈ {u : E | ENNReal.ofReal t < g u} := fun _ _ hxy hx ↦ lt_of_lt_of_le hx (hg_mono hxy)
  exact measure_withDensity_preimage_add_le μ hf_meas hf_nonneg hmU hU a

/-- Extended nonnegative **Haar Bathtub rearrangement (antitone loss direction)**: if
`h : E → [0, ∞]` is measurable and antitone in the density `f` (`f x ≤ f y → h y ≤ h x`), then
`∫⁻ u, h u ∂ν ≤ ∫⁻ u, h (u + a) ∂ν` for every shift `a : E`. -/
theorem lintegral_le_comp_add_of_antitone_density {E : Type*} [MeasurableSpace E] [AddGroup E]
    [MeasurableAdd E] (μ : Measure E) [μ.IsAddRightInvariant] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u)
    [IsProbabilityMeasure (μ.withDensity fun u ↦ ENNReal.ofReal (f u))]
    {h : E → ℝ≥0∞} (hh_meas : Measurable h) (hh_anti : ∀ ⦃x y : E⦄, f x ≤ f y → h y ≤ h x)
    (a : E) :
    ∫⁻ u, h u ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) ≤
      ∫⁻ u, h (u + a) ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) := by
  let ν : Measure E := μ.withDensity fun u ↦ ENNReal.ofReal (f u)
  have hha : Measurable (fun u ↦ h (u + a)) := hh_meas.comp (measurable_add_const a)
  have h1 : (∫⁻ u, h u ∂ν) = ∫⁻ t in Ioi (0 : ℝ), ν {u : E | ENNReal.ofReal t < h u} := by
    simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hh_meas.aemeasurable
      one_pos
  have h2 :
      (∫⁻ u, h (u + a) ∂ν) = ∫⁻ t in Ioi (0 : ℝ), ν {u : E | ENNReal.ofReal t < h (u + a)} := by
    simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hha.aemeasurable one_pos
  rw [h1, h2]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  let U : Set E := {u : E | h u ≤ ENNReal.ofReal t}
  have hmU : MeasurableSet U := measurableSet_le hh_meas measurable_const
  have hU : ∀ ⦃x y : E⦄, f x ≤ f y → x ∈ U → y ∈ U := fun _ _ hxy hx ↦ (hh_anti hxy).trans hx
  have hcomp_le := measure_withDensity_preimage_add_le μ hf_meas hf_nonneg hmU hU a
  have hset₁ : {u : E | ENNReal.ofReal t < h u} = Uᶜ := by ext u; simp [U]
  have hset₂ : {u : E | ENNReal.ofReal t < h (u + a)} = ((fun u ↦ u + a) ⁻¹' U)ᶜ := by
    ext u; simp [U]
  have hm_pre : MeasurableSet ((fun u ↦ u + a) ⁻¹' U) := hmU.preimage (measurable_add_const a)
  have hc₁ : ν Uᶜ = 1 - ν U := by
    rw [measure_compl hmU (measure_ne_top ν _), measure_univ]
  have hc₂ : ν ((fun u ↦ u + a) ⁻¹' U)ᶜ = 1 - ν ((fun u ↦ u + a) ⁻¹' U) := by
    rw [measure_compl hm_pre (measure_ne_top ν _), measure_univ]
  rw [hset₁, hset₂, hc₁, hc₂]
  exact tsub_le_tsub_left hcomp_le 1

/-- Under `0 ≤ h` measurable and antitone in `f`, integrability of `u ↦ h (u + a)` under `ν`
implies integrability of `h` under `ν`. -/
theorem integrable_of_antitone_density_comp_add {E : Type*} [MeasurableSpace E] [AddGroup E]
    [MeasurableAdd E] (μ : Measure E) [μ.IsAddRightInvariant] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u)
    [IsProbabilityMeasure (μ.withDensity fun u ↦ ENNReal.ofReal (f u))]
    {h : E → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ u, 0 ≤ h u)
    (hh_anti : ∀ ⦃x y : E⦄, f x ≤ f y → h y ≤ h x) (a : E)
    (hint : Integrable (fun u ↦ h (u + a)) (μ.withDensity fun u ↦ ENNReal.ofReal (f u))) :
    Integrable h (μ.withDensity fun u ↦ ENNReal.ofReal (f u)) := by
  refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
  have hfun : (fun u ↦ ‖h u‖ₑ) = fun u ↦ ENNReal.ofReal (h u) := by
    ext u; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nonneg u)]
  have hfun_a : (fun u ↦ ‖h (u + a)‖ₑ) = fun u ↦ ENNReal.ofReal (h (u + a)) := by
    ext u; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nonneg (u + a))]
  have hle := lintegral_le_comp_add_of_antitone_density μ hf_meas hf_nonneg
    (ENNReal.measurable_ofReal.comp hh_meas)
    (fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal (hh_anti hxy)) a
  change (∫⁻ u, ENNReal.ofReal (h u) ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u))) ≤
      ∫⁻ u, ENNReal.ofReal (h (u + a)) ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) at hle
  rw [← hfun, ← hfun_a] at hle
  exact hle.trans_lt hint.2

/-- **Real Haar Bathtub rearrangement (nonnegative loss)**: if `h : E → [0, ∞)` is measurable,
antitone in the density `f`, and `u ↦ h (u + a)` is integrable wrt `ν`, then `∫ u, h u ∂ν ≤
∫ u, h (u + a) ∂ν`. -/
theorem integral_le_comp_add_of_antitone_density_of_nonneg {E : Type*} [MeasurableSpace E]
    [AddGroup E] [MeasurableAdd E] (μ : Measure E) [μ.IsAddRightInvariant] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u)
    [IsProbabilityMeasure (μ.withDensity fun u ↦ ENNReal.ofReal (f u))]
    {h : E → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ u, 0 ≤ h u)
    (hh_anti : ∀ ⦃x y : E⦄, f x ≤ f y → h y ≤ h x) (a : E)
    (hint : Integrable (fun u ↦ h (u + a)) (μ.withDensity fun u ↦ ENNReal.ofReal (f u))) :
    ∫ u, h u ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) ≤
      ∫ u, h (u + a) ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) := by
  let ν : Measure E := μ.withDensity fun u ↦ ENNReal.ofReal (f u)
  have hint0 := integrable_of_antitone_density_comp_add μ hf_meas hf_nonneg hh_meas hh_nonneg
    hh_anti a hint
  have hle := lintegral_le_comp_add_of_antitone_density μ hf_meas hf_nonneg
    (ENNReal.measurable_ofReal.comp hh_meas)
    (fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal (hh_anti hxy)) a
  have hofReal : ENNReal.ofReal (∫ u, h u ∂ν) ≤ ENNReal.ofReal (∫ u, h (u + a) ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint0 (ae_of_all _ hh_nonneg),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u ↦ hh_nonneg (u + a))]
    exact hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun u ↦ hh_nonneg (u + a))).mp hofReal

/-- **Real Haar Bathtub rearrangement (signed integrable loss)**: if `h : E → ℝ` is measurable,
antitone in `f`, and both `h` and `u ↦ h (u + a)` are `ν`-integrable, then
`∫ u, h u ∂ν ≤ ∫ u, h (u + a) ∂ν`. -/
theorem integral_le_comp_add_of_antitone_density {E : Type*} [MeasurableSpace E] [AddGroup E]
    [MeasurableAdd E] (μ : Measure E) [μ.IsAddRightInvariant] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u)
    [IsProbabilityMeasure (μ.withDensity fun u ↦ ENNReal.ofReal (f u))]
    {h : E → ℝ} (hh_meas : Measurable h) (hh_anti : ∀ ⦃x y : E⦄, f x ≤ f y → h y ≤ h x)
    (a : E) (hint₀ : Integrable h (μ.withDensity fun u ↦ ENNReal.ofReal (f u)))
    (hint₁ : Integrable (fun u ↦ h (u + a)) (μ.withDensity fun u ↦ ENNReal.ofReal (f u))) :
    ∫ u, h u ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) ≤
      ∫ u, h (u + a) ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) := by
  let ν : Measure E := μ.withDensity fun u ↦ ENNReal.ofReal (f u)
  have hpos_le :
      (∫⁻ u, ENNReal.ofReal (h u) ∂ν) ≤ ∫⁻ u, ENNReal.ofReal (h (u + a)) ∂ν :=
    lintegral_le_comp_add_of_antitone_density μ hf_meas hf_nonneg
      (ENNReal.measurable_ofReal.comp hh_meas)
      (fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal (hh_anti hxy)) a
  have hneg_le :
      (∫⁻ u, ENNReal.ofReal (-h (u + a)) ∂ν) ≤ ∫⁻ u, ENNReal.ofReal (-h u) ∂ν :=
    lintegral_comp_add_le_of_monotone_density μ hf_meas hf_nonneg
      (ENNReal.measurable_ofReal.comp hh_meas.neg)
      (fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal (neg_le_neg (hh_anti hxy))) a
  have hfin_pos₁ : (∫⁻ u, ENNReal.ofReal (h (u + a)) ∂ν) < ⊤ := by
    refine (lintegral_mono fun u ↦ ?_).trans_lt hint₁.2
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (h (u + a)))
  have hfin_neg₀ : (∫⁻ u, ENNReal.ofReal (-h u) ∂ν) < ⊤ := by
    refine (lintegral_mono fun u ↦ ?_).trans_lt hint₀.2
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs (h u))
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint₀,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint₁]
  have h1 := ENNReal.toReal_mono hfin_pos₁.ne hpos_le
  have h2 := ENNReal.toReal_mono hfin_neg₀.ne hneg_le
  linarith

/-- Symmetric unimodal specialization on `ℝ`: if the probability density `f : ℝ → [0, ∞)` is
even and strictly antitone on `[0, ∞)` and the nonnegative loss `h : ℝ → [0, ∞)` is even and
monotone on `[0, ∞)`, then shifting by any `a : ℝ` cannot decrease expected loss:
`∫ u, h u ∂ν ≤ ∫ u, h (u + a) ∂ν`. -/
theorem integral_le_comp_add_of_even_antitone_abs (μ : Measure ℝ) [μ.IsAddRightInvariant]
    {f h : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u)
    (hf_even : ∀ u, f (-u) = f u) (hf_strictAnti : StrictAntiOn f (Ici 0))
    [IsProbabilityMeasure (μ.withDensity fun u ↦ ENNReal.ofReal (f u))]
    (hh_meas : Measurable h) (hh_nonneg : ∀ u, 0 ≤ h u)
    (hh_even : ∀ u, h (-u) = h u) (hh_mono : MonotoneOn h (Ici 0)) (a : ℝ)
    (hint : Integrable (fun u ↦ h (u + a)) (μ.withDensity fun u ↦ ENNReal.ofReal (f u))) :
    ∫ u, h u ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) ≤
      ∫ u, h (u + a) ∂(μ.withDensity fun u ↦ ENNReal.ofReal (f u)) := by
  have hf_abs : ∀ u, f |u| = f u := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, hf_even]
  have hh_abs : ∀ u, h |u| = h u := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, hh_even]
  have hh_anti : ∀ ⦃x y : ℝ⦄, f x ≤ f y → h y ≤ h x := fun x y hxy ↦ by
    have hfx : f |x| ≤ f |y| := by simpa [hf_abs] using hxy
    have habs : |y| ≤ |x| := by
      by_contra hlt
      push Not at hlt
      have := hf_strictAnti (abs_nonneg x) (abs_nonneg y) hlt
      linarith
    have hle := hh_mono (abs_nonneg y) (abs_nonneg x) habs
    simpa [hh_abs] using hle
  exact integral_le_comp_add_of_antitone_density_of_nonneg μ hf_meas hf_nonneg hh_meas hh_nonneg
    hh_anti a hint

end HaarBathtub

end PaperLib.ProbabilityTheory
