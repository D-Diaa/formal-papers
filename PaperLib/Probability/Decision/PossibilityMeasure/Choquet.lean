module

public import PaperLib.Probability.Decision.PossibilityMeasure.CredalSet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Choquet Integrals and Upper Expectation Envelopes

This module develops the possibility Choquet integral and its credal upper-expectation theorem:

1. **Possibility level functions and Choquet integrals
   (`PaperLib.ProbabilityTheory.possibilityChoquetLevelE`,
   `PaperLib.ProbabilityTheory.possibilityChoquetE`,
   `PaperLib.ProbabilityTheory.possibilityChoquetLevel`,
   `PaperLib.ProbabilityTheory.possibilityChoquet`)**: extended-nonnegative and real-valued
   Choquet integrals
   $\overline{\Pi}(f) = \int_0^1 \sup\{f(\theta) \mid \pi(\theta) > \alpha\} \, d\alpha$,
   monotonicity, measurability via antitonicity, and extended/real Choquet Markov inequalities.
2. **Choquet integral = credal upper expectation
   (`PaperLib.ProbabilityTheory.lintegral_le_possibilityChoquetE`,
   `PaperLib.ProbabilityTheory.possibilityChoquetE_eq_iSup_lintegral`,
   `PaperLib.ProbabilityTheory.integral_le_possibilityChoquet`,
   `PaperLib.ProbabilityTheory.possibilityChoquet_eq_sSup_integral`)**:
   via Tonelli's theorem and an explicit discrete geometric-tail Destercke–Dubois construction,
   proving $\overline{\Pi}(f) = \sup_{Q \in \mathscr{C}(\overline{\Pi})} Q(f)$ for both extended
   nonnegative measurable functions and finite-Choquet real measurable functions (without requiring
   $\pi$ to attain $1$).

## Main declarations

- `PaperLib.ProbabilityTheory.possibilityChoquetLevelE`,
  `PaperLib.ProbabilityTheory.possibilityChoquetE`: extended-nonnegative Choquet level function
  and integral.
- `PaperLib.ProbabilityTheory.possibilityChoquetLevel`,
  `PaperLib.ProbabilityTheory.possibilityChoquet`: real-valued Choquet level function and integral.
- `PaperLib.ProbabilityTheory.ennreal_mul_possibilityChoquetLevelE_le_possibilityChoquetE`,
  `PaperLib.ProbabilityTheory.mul_possibilityChoquetLevel_le_possibilityChoquet`: Choquet Markov
  inequalities.
- `PaperLib.ProbabilityTheory.lintegral_le_possibilityChoquetE`,
  `PaperLib.ProbabilityTheory.possibilityChoquetE_eq_iSup_lintegral`,
  `PaperLib.ProbabilityTheory.integral_le_possibilityChoquet`,
  `PaperLib.ProbabilityTheory.possibilityChoquet_eq_sSup_integral`: upper-expectation envelope
  theorems.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Choquet level functions, integrals, and Markov inequalities -/

section ChoquetDefs

variable {Θ : Type*}

/-- Extended-nonnegative Choquet level function
$h(\alpha) = \sup_{\theta \in C_\alpha(\pi)} f(\theta)$ for $f : \Theta \to [0, \infty]$. -/
noncomputable def possibilityChoquetLevelE (π : Θ → ℝ) (f : Θ → ℝ≥0∞) (α : ℝ) : ℝ≥0∞ :=
  ⨆ θ ∈ plausibilityCut π α, f θ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.possibilityChoquetLevelE`. -/
lemma possibilityChoquetLevelE_def (π : Θ → ℝ) (f : Θ → ℝ≥0∞) (α : ℝ) :
    possibilityChoquetLevelE π f α = ⨆ θ ∈ plausibilityCut π α, f θ := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.possibilityChoquetLevelE`. -/
@[simp, grind =] lemma possibilityChoquetLevelE_apply (π : Θ → ℝ) (f : Θ → ℝ≥0∞) (α : ℝ) :
    possibilityChoquetLevelE π f α = ⨆ θ ∈ plausibilityCut π α, f θ := by rfl

/-- Antitonicity of `possibilityChoquetLevelE` in the level $\alpha$. -/
lemma possibilityChoquetLevelE_anti (π : Θ → ℝ) (f : Θ → ℝ≥0∞) :
    Antitone (possibilityChoquetLevelE π f) :=
  fun _ _ hα ↦ biSup_mono (plausibilityCut_anti π hα)

/-- Measurability of `possibilityChoquetLevelE π f` (automatic from antitonicity). -/
lemma measurable_possibilityChoquetLevelE (π : Θ → ℝ) (f : Θ → ℝ≥0∞) :
    Measurable (possibilityChoquetLevelE π f) :=
  (possibilityChoquetLevelE_anti π f).measurable

/-- Extended-nonnegative **possibility Choquet integral**
$\overline{\Pi}(f) = \int_0^1 \sup\{f(\theta) \mid \pi(\theta) > \alpha\} \, d\alpha$. -/
noncomputable def possibilityChoquetE (π : Θ → ℝ) (f : Θ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ α in Ioo (0 : ℝ) 1, possibilityChoquetLevelE π f α

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.possibilityChoquetE`. -/
lemma possibilityChoquetE_def (π : Θ → ℝ) (f : Θ → ℝ≥0∞) :
    possibilityChoquetE π f = ∫⁻ α in Ioo (0 : ℝ) 1, possibilityChoquetLevelE π f α := by rfl

/-- Monotonicity of `possibilityChoquetE` in the integrand `f`. -/
lemma possibilityChoquetE_mono (π : Θ → ℝ) {f g : Θ → ℝ≥0∞} (hfg : ∀ θ, f θ ≤ g θ) :
    possibilityChoquetE π f ≤ possibilityChoquetE π g :=
  setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ iSup₂_mono fun θ _ ↦ hfg θ

/-- Real-valued Choquet level function $h(\alpha) = \sup\{f(\theta) \mid \pi(\theta) > \alpha\}$. -/
noncomputable def possibilityChoquetLevel (π : Θ → ℝ) (f : Θ → ℝ) (α : ℝ) : ℝ :=
  sSup (f '' plausibilityCut π α)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.possibilityChoquetLevel`. -/
lemma possibilityChoquetLevel_def (π : Θ → ℝ) (f : Θ → ℝ) (α : ℝ) :
    possibilityChoquetLevel π f α = sSup (f '' plausibilityCut π α) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.possibilityChoquetLevel`. -/
@[simp, grind =] lemma possibilityChoquetLevel_apply (π : Θ → ℝ) (f : Θ → ℝ) (α : ℝ) :
    possibilityChoquetLevel π f α = sSup (f '' plausibilityCut π α) := by rfl

/-- When `∀ θ, 0 ≤ f θ`, `possibilityChoquetLevel π f α` is nonnegative for every `α`. -/
lemma possibilityChoquetLevel_nonneg {π : Θ → ℝ} {f : Θ → ℝ} (hf : ∀ θ, 0 ≤ f θ) (α : ℝ) :
    0 ≤ possibilityChoquetLevel π f α :=
  Real.sSup_nonneg fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ hf θ

/-- Antitonicity of `possibilityChoquetLevel π f` on `(0, 1)` when bounded above on cuts and
nonnegative. -/
lemma possibilityChoquetLevel_antitoneOn {π : Θ → ℝ} {f : Θ → ℝ} (hf : ∀ θ, 0 ≤ f θ)
    (hbdd : ∀ α ∈ Ioo (0 : ℝ) 1, BddAbove (f '' plausibilityCut π α)) :
    AntitoneOn (possibilityChoquetLevel π f) (Ioo (0 : ℝ) 1) := by
  intro α hα β hβ hαβ
  rcases (plausibilityCut π β).eq_empty_or_nonempty with hEmp | hne
  · rw [possibilityChoquetLevel_apply, hEmp, image_empty, Real.sSup_empty]
    exact possibilityChoquetLevel_nonneg hf α
  · exact csSup_le_csSup (hbdd α hα) (hne.image f) (image_mono (plausibilityCut_anti π hαβ))

/-- Global antitonicity of `possibilityChoquetLevel π f` when `∀ θ, 0 ≤ f θ` and
`∀ α, BddAbove (f '' plausibilityCut π α)`. -/
lemma possibilityChoquetLevel_anti {π : Θ → ℝ} {f : Θ → ℝ} (hf : ∀ θ, 0 ≤ f θ)
    (hbdd : ∀ α, BddAbove (f '' plausibilityCut π α)) :
    Antitone (possibilityChoquetLevel π f) := by
  intro α β hαβ
  rcases (plausibilityCut π β).eq_empty_or_nonempty with hEmp | hne
  · rw [possibilityChoquetLevel_apply, hEmp, image_empty, Real.sSup_empty]
    exact possibilityChoquetLevel_nonneg hf α
  · exact csSup_le_csSup (hbdd α) (hne.image f) (image_mono (plausibilityCut_anti π hαβ))

/-- Real-valued **possibility Choquet integral**
$\overline{\Pi}(f) = \int_0^1 \sup\{f(\theta) \mid \pi(\theta) > \alpha\} \, d\alpha$. -/
noncomputable def possibilityChoquet (π : Θ → ℝ) (f : Θ → ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, possibilityChoquetLevel π f α

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.possibilityChoquet`. -/
lemma possibilityChoquet_def (π : Θ → ℝ) (f : Θ → ℝ) :
    possibilityChoquet π f = ∫ α in (0 : ℝ)..1, possibilityChoquetLevel π f α := by rfl

/-- Identification of `ENNReal.ofReal (possibilityChoquetLevel π f α)` with
`possibilityChoquetLevelE π (fun θ ↦ ENNReal.ofReal (f θ)) α` when `0 ≤ f` and bounded above on
the cut `plausibilityCut π α`. -/
lemma ofReal_possibilityChoquetLevel_eq_E {π : Θ → ℝ} {f : Θ → ℝ} (hf : ∀ θ, 0 ≤ f θ) {α : ℝ}
    (hbdd : BddAbove (f '' plausibilityCut π α)) :
    ENNReal.ofReal (possibilityChoquetLevel π f α) =
      possibilityChoquetLevelE π (fun θ ↦ ENNReal.ofReal (f θ)) α := by
  rcases (plausibilityCut π α).eq_empty_or_nonempty with hEmp | hne
  · simp [hEmp]
  · have hbdd_cp : BddAbove (f '' plausibilityCut π α) := hbdd
    obtain ⟨M, hM⟩ := hbdd
    have hM0 : 0 ≤ M := by
      obtain ⟨θ, hθ⟩ := hne
      exact (hf θ).trans (hM (mem_image_of_mem f hθ))
    have hle_M : possibilityChoquetLevelE π (fun θ ↦ ENNReal.ofReal (f θ)) α ≤
        ENNReal.ofReal M := by
      refine iSup₂_le fun θ hθ ↦ ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem f hθ))
    have hne_top : possibilityChoquetLevelE π (fun θ ↦ ENNReal.ofReal (f θ)) α ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_M
    apply le_antisymm
    · rw [possibilityChoquetLevel_apply, ENNReal.ofReal_le_iff_le_toReal hne_top]
      refine csSup_le (hne.image f) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      rw [← ENNReal.toReal_ofReal (hf θ)]
      exact ENNReal.toReal_mono hne_top (le_biSup (fun x ↦ ENNReal.ofReal (f x)) hθ)
    · refine iSup₂_le fun θ hθ ↦ ENNReal.ofReal_le_ofReal ?_
      exact le_csSup hbdd_cp (mem_image_of_mem f hθ)

/-- Finite extended Choquet integral forces cut boundedness `BddAbove (f '' plausibilityCut π α)`
for every `α ∈ (0, 1)`. -/
lemma bddAbove_image_plausibilityCut_of_possibilityChoquetE_ne_top {π : Θ → ℝ} {f : Θ → ℝ}
    (hfin : possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) ≠ ⊤)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    BddAbove (f '' plausibilityCut π α) := by
  by_contra hnot
  have htop : ∀ β ∈ Ioo (0 : ℝ) α,
      possibilityChoquetLevelE π (fun θ ↦ ENNReal.ofReal (f θ)) β = ⊤ := by
    intro β hβ
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact absurd hc (lt_irrefl ⊤)
    · obtain ⟨_, ⟨θ, hθ, rfl⟩, hgt⟩ := not_bddAbove_iff.mp hnot c.toReal
      have hθβ : θ ∈ plausibilityCut π β := plausibilityCut_anti π hβ.2.le hθ
      have hc_lt : c < ENNReal.ofReal (f θ) := by
        rw [← ENNReal.ofReal_toReal hc_top]
        have hfpos : 0 < f θ := ENNReal.toReal_nonneg.trans_lt hgt
        exact (ENNReal.ofReal_lt_ofReal_iff hfpos).mpr hgt
      exact hc_lt.trans_le (le_biSup (fun x ↦ ENNReal.ofReal (f x)) hθβ)
  have hinf : possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) = ⊤ := by
    rw [eq_top_iff]
    have hsub : Ioo (0 : ℝ) α ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hα.2.le
    calc ⊤ = ∫⁻ _ in Ioo (0 : ℝ) α, (⊤ : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.top_mul]
          exact (ENNReal.ofReal_pos.mpr hα.1).ne'
      _ = ∫⁻ β in Ioo (0 : ℝ) α,
            possibilityChoquetLevelE π (fun θ ↦ ENNReal.ofReal (f θ)) β := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ (htop β hβ).symm
      _ ≤ possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) :=
          lintegral_mono_set hsub
  exact hfin hinf

/-- **Extended Choquet Markov inequality**: for any contour $\pi : \Theta \to [0, 1]$ and
nonnegative extended function $f : \Theta \to [0, \infty]$,
$\pi(\theta) \cdot h(\pi(\theta)) \le \overline{\Pi}(f)$ for every $\theta \in \Theta$. -/
theorem ennreal_mul_possibilityChoquetLevelE_le_possibilityChoquetE {π : Θ → ℝ}
    (hπ : ∀ θ, π θ ≤ 1) (f : Θ → ℝ≥0∞) (θ : Θ) :
    ENNReal.ofReal (π θ) * possibilityChoquetLevelE π f (π θ) ≤ possibilityChoquetE π f := by
  by_cases hpos : 0 < π θ
  · have hsub : Ioo (0 : ℝ) (π θ) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (hπ θ)
    calc ENNReal.ofReal (π θ) * possibilityChoquetLevelE π f (π θ)
        = ∫⁻ _ in Ioo (0 : ℝ) (π θ), possibilityChoquetLevelE π f (π θ) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
      _ ≤ ∫⁻ α in Ioo (0 : ℝ) (π θ), possibilityChoquetLevelE π f α :=
          setLIntegral_mono' measurableSet_Ioo fun α hα ↦
            possibilityChoquetLevelE_anti π f hα.2.le
      _ ≤ possibilityChoquetE π f := lintegral_mono_set hsub
  · have h0 : π θ ≤ 0 := not_lt.mp hpos
    rw [ENNReal.ofReal_of_nonpos h0, zero_mul]
    exact zero_le

/-- **Real Choquet Markov inequality**: for any contour $\pi : \Theta \to [0, 1]$, nonnegative
$f : \Theta \to [0, \infty)$, and integrable level function `possibilityChoquetLevel π f` on
`0..1`, $\pi(\theta) \cdot h(\pi(\theta)) \le \overline{\Pi}(f)$ for every $\theta \in \Theta$. -/
theorem mul_possibilityChoquetLevel_le_possibilityChoquet {π : Θ → ℝ}
    (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1) {f : Θ → ℝ} (hf : ∀ θ, 0 ≤ f θ)
    (hint : IntervalIntegrable (possibilityChoquetLevel π f) volume 0 1)
    (hbdd : ∀ α ∈ Ioo (0 : ℝ) 1, BddAbove (f '' plausibilityCut π α)) (θ : Θ) :
    π θ * possibilityChoquetLevel π f (π θ) ≤ possibilityChoquet π f := by
  have h0 : 0 ≤ π θ := (hπ θ).1
  have h1 : π θ ≤ 1 := (hπ θ).2
  by_cases hpos : 0 < π θ
  · have hint0p : IntervalIntegrable (possibilityChoquetLevel π f) volume 0 (π θ) :=
      hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl ⟨h0, h1⟩)))
    have hintp1 : IntervalIntegrable (possibilityChoquetLevel π f) volume (π θ) 1 :=
      hint.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl ⟨h0, h1⟩)) right_mem_uIcc)
    have hsplit : possibilityChoquet π f =
        (∫ α in (0 : ℝ)..π θ, possibilityChoquetLevel π f α) +
          ∫ α in π θ..1, possibilityChoquetLevel π f α :=
      (intervalIntegral.integral_add_adjacent_intervals hint0p hintp1).symm
    have htail_nonneg : 0 ≤ ∫ α in π θ..1, possibilityChoquetLevel π f α :=
      intervalIntegral.integral_nonneg h1 fun α _ ↦ possibilityChoquetLevel_nonneg hf α
    have hhead_le : π θ * possibilityChoquetLevel π f (π θ) ≤
        ∫ α in (0 : ℝ)..π θ, possibilityChoquetLevel π f α := by
      have hconst : π θ * possibilityChoquetLevel π f (π θ) =
          ∫ _ in (0 : ℝ)..π θ, possibilityChoquetLevel π f (π θ) := by
        simp [sub_zero]
      rw [hconst, intervalIntegral.integral_of_le h0, intervalIntegral.integral_of_le h0]
      refine setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioc]))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mp hint0p) measurableSet_Ioc
        fun α hα ↦ ?_
      rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
      · exact le_rfl
      · have hα_mem : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, hα_lt.trans_le h1⟩
        rcases (plausibilityCut π (π θ)).eq_empty_or_nonempty with hEmp | hne
        · rw [possibilityChoquetLevel_apply, hEmp, image_empty, Real.sSup_empty]
          exact possibilityChoquetLevel_nonneg hf α
        · exact csSup_le_csSup (hbdd α hα_mem) (hne.image f)
            (image_mono (plausibilityCut_anti π hα.2))
    rw [hsplit]
    linarith
  · have hle0 : π θ ≤ 0 := not_lt.mp hpos
    have heq0 : π θ = 0 := le_antisymm hle0 h0
    rw [heq0, zero_mul, possibilityChoquet_def]
    exact intervalIntegral.integral_nonneg zero_le_one fun α _ ↦
      possibilityChoquetLevel_nonneg hf α

end ChoquetDefs

/-! ### 2. Choquet integral as credal upper expectation envelope -/

section ChoquetEnvelope

private lemma tsum_half_pow_ennreal : (∑' m : ℕ, ((1 / 2 : ℝ≥0∞) ^ m)) = 2 := by
  rw [ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := calc
    (1 : ℝ≥0∞) - 1 / 2 = (1 / 2 + 1 / 2) - 1 / 2 := by rw [ENNReal.add_halves]
    _ = 1 / 2 := ENNReal.add_sub_cancel_right (by norm_num)
  rw [hsub, one_div, inv_inv]

/-- If `sSup (range π) = 1` for a measurable `[0, 1]`-valued contour on a measurable space `Θ`,
then `possibilityCredalSet π` is nonempty (even when `π` never attains `1`), witnessed by a
discrete geometric-tail probability measure. -/
theorem nonempty_possibilityCredalSet_of_sSup_eq_one {Θ : Type*} [MeasurableSpace Θ]
    {π : Θ → ℝ} (hπ_meas : Measurable π)
    (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1) (hsup : sSup (range π) = 1) :
    (possibilityCredalSet π).Nonempty := by
  have hne_π : (range π).Nonempty := by
    by_contra hEmp
    rw [not_nonempty_iff_eq_empty.mp hEmp, Real.sSup_empty] at hsup
    norm_num at hsup
  have hbdd_π : BddAbove (range π) := ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ (hπ x).2⟩
  have hne : ∀ m : ℕ, ∃ ξ : Θ, 1 - (1 / 2 : ℝ) ^ (m + 1) < π ξ := fun m ↦ by
    have hlt : 1 - (1 / 2 : ℝ) ^ (m + 1) < sSup (range π) := by
      rw [hsup]
      exact sub_lt_self 1 (by positivity)
    obtain ⟨_, ⟨ξ, rfl⟩, hgt⟩ := (lt_csSup_iff hbdd_π hne_π).mp hlt
    exact ⟨ξ, hgt⟩
  choose ξ hξ using hne
  let w : ℕ → ℝ≥0∞ := fun m ↦ ((1 / 2 : ℝ≥0∞) ^ (m + 1))
  let Q : Measure Θ := Measure.sum fun m ↦ w m • Measure.dirac (ξ m)
  have hw_tsum : ∑' m : ℕ, w m = 1 := by
    calc ∑' m : ℕ, w m = ∑' m : ℕ, (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m := by
          refine tsum_congr fun m ↦ ?_; dsimp only [w]; rw [pow_succ']
      _ = (1 / 2 : ℝ≥0∞) * ∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m := ENNReal.tsum_mul_left
      _ = (1 / 2 : ℝ≥0∞) * 2 := by rw [tsum_half_pow_ennreal]
      _ = 1 := by rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.sum_apply _ .univ, hw_tsum]⟩
  refine ⟨Q, (mem_possibilityCredalSet_iff_forall_plausibilityCut hπ_meas hπ).mpr ⟨hQ_prob, ?_⟩⟩
  intro α hα
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simp [measureReal_nonneg]
  · have hpos : 0 < 1 - α := sub_pos.mpr hα1
    have htend : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < 1 - α :=
      (htend.eventually (eventually_lt_nhds hpos)).exists
    let n₀ := Nat.find hex
    have hn₀ : (1 / 2 : ℝ) ^ (n₀ + 1) < 1 - α := Nat.find_spec hex
    have hprev : 1 - α ≤ (1 / 2 : ℝ) ^ n₀ := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | hpos_n
      · rw [h0, pow_zero]; linarith [hα.1]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos_n.ne'
        have hlt_k : k < n₀ := hk ▸ Nat.lt_succ_self k
        rw [hk]
        exact not_lt.mp (Nat.find_min hex hlt_k)
    have hcut_sub : ∀ m ≥ n₀, ξ m ∈ plausibilityCut π α := fun m hm ↦ by
      have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (n₀ + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hm)
      have hgt : 1 - (1 / 2 : ℝ) ^ (m + 1) < π (ξ m) := hξ m
      rw [mem_plausibilityCut_iff]
      linarith
    have hm_cut : MeasurableSet (plausibilityCut π α) := measurableSet_plausibilityCut hπ_meas α
    have hsum_cut : (1 / 2 : ℝ≥0∞) ^ n₀ ≤ Q (plausibilityCut π α) := by
      calc (1 / 2 : ℝ≥0∞) ^ n₀
          = (1 / 2 : ℝ≥0∞) ^ n₀ * 1 := (mul_one _).symm
        _ = (1 / 2 : ℝ≥0∞) ^ n₀ * ∑' k : ℕ, w k := by rw [hw_tsum]
        _ = ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ n₀ * w k := ENNReal.tsum_mul_left.symm
        _ = ∑' k : ℕ, w (k + n₀) := by
            refine tsum_congr fun k ↦ ?_
            simp only [w, ← pow_add]
            congr 1; ring
        _ ≤ ∑' m : ℕ, w m * (plausibilityCut π α).indicator 1 (ξ m) := by
            refine CompleteLattice.summable.tsum_le_tsum_of_inj (fun k ↦ k + n₀)
              (fun _ _ h ↦ Nat.add_right_cancel h) (fun _ _ ↦ zero_le) (fun k ↦ ?_)
              CompleteLattice.summable
            rw [indicator_of_mem (hcut_sub (k + n₀) (Nat.le_add_left n₀ k)), Pi.one_apply, mul_one]
        _ = Q (plausibilityCut π α) := by
            simp [Q, Measure.sum_apply _ hm_cut, Measure.dirac_apply' _ hm_cut]
    have hreal : (1 / 2 : ℝ) ^ n₀ ≤ Q.real (plausibilityCut π α) := by
      have hne_top : Q (plausibilityCut π α) ≠ ⊤ := measure_ne_top Q _
      rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n₀)]
      refine ENNReal.toReal_mono hne_top ?_
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← one_div]
      rwa [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 2), hhalf]
    linarith

/-- **Upper envelope bound (extended nonnegative)**: every probability measure
$Q \in \mathscr{C}(\overline{\Pi})$ satisfies $\int f \, dQ \le \overline{\Pi}(f)$ for any
measurable $f : \Theta \to [0, \infty]$. -/
theorem lintegral_le_possibilityChoquetE {Θ : Type*} [MeasurableSpace Θ] {π : Θ → ℝ}
    (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1) {Q : Measure Θ}
    (hQ : Q ∈ possibilityCredalSet π) {f : Θ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, f θ ∂Q ≤ possibilityChoquetE π f := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_possibilityCredalSet hQ
  have hlayer : (∫⁻ θ, f θ ∂Q) = ∫⁻ t in Ioi (0 : ℝ), Q {θ : Θ | ENNReal.ofReal t < f θ} := by
    simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul Q hf.aemeasurable one_pos
  rw [hlayer]
  have hQ_bound : ∀ t : ℝ, 0 < t →
      Q {θ : Θ | ENNReal.ofReal t < f θ} ≤
        ∫⁻ α in Ioo (0 : ℝ) 1,
          {p : ℝ × ℝ |
            ENNReal.ofReal p.1 < possibilityChoquetLevelE π f p.2}.indicator 1 (t, α) := by
    intro t ht
    let A : Set Θ := {θ : Θ | ENNReal.ofReal t < f θ}
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hf
    have hle_real : Q.real A ≤ possibilityMeasure π A :=
      (mem_possibilityCredalSet_iff.mp hQ).2 A hA_meas
    have hposs0 : 0 ≤ possibilityMeasure π A := possibilityMeasure_nonneg (fun θ ↦ (hπ θ).1) A
    have hposs1 : possibilityMeasure π A ≤ 1 := possibilityMeasure_le_one (fun θ ↦ (hπ θ).2) A
    have hQ_enn : Q A ≤ ENNReal.ofReal (possibilityMeasure π A) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q A)]
      exact ENNReal.ofReal_le_ofReal hle_real
    have hposs_eq : ENNReal.ofReal (possibilityMeasure π A) =
        ∫⁻ α in Ioo (0 : ℝ) 1,
          {p : ℝ × ℝ |
            ENNReal.ofReal p.1 < possibilityChoquetLevelE π f p.2}.indicator 1 (t, α) := by
      have hset : {α : ℝ | α < possibilityMeasure π A} ∩ Ioo (0 : ℝ) 1 =
          Ioo (0 : ℝ) (possibilityMeasure π A) := by
        ext α
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
        exact ⟨fun ⟨hα, h0, _⟩ ↦ ⟨h0, hα⟩, fun ⟨h0, hα⟩ ↦ ⟨hα, h0, hα.trans_le hposs1⟩⟩
      have hind_eq : ∀ α ∈ Ioo (0 : ℝ) 1,
          {p : ℝ × ℝ | ENNReal.ofReal p.1 < possibilityChoquetLevelE π f p.2}.indicator 1 (t, α) =
            {α : ℝ | α < possibilityMeasure π A}.indicator (1 : ℝ → ℝ≥0∞) α := by
        intro α hα
        have hiff : ENNReal.ofReal t < possibilityChoquetLevelE π f α ↔
            α < possibilityMeasure π A := by
          rw [possibilityChoquetLevelE_apply, lt_iSup_iff]
          constructor
          · rintro ⟨θ, hθ⟩
            rw [lt_iSup_iff] at hθ
            obtain ⟨hθ_cut, hflt⟩ := hθ
            exact (lt_possibilityMeasure_iff hπ hα.1.le).mpr
              ⟨θ, hflt, mem_plausibilityCut_iff.mp hθ_cut⟩
          · intro hlt
            obtain ⟨θ, hθA, hθ_cut⟩ := (lt_possibilityMeasure_iff hπ hα.1.le).mp hlt
            refine ⟨θ, ?_⟩
            rw [lt_iSup_iff]
            exact ⟨mem_plausibilityCut_iff.mpr hθ_cut, hθA⟩
        by_cases hmem : α < possibilityMeasure π A
        · rw [indicator_of_mem (hiff.mpr hmem), indicator_of_mem hmem]; rfl
        · rw [indicator_of_notMem (mt hiff.mp hmem), indicator_of_notMem hmem]
      have hm_s : MeasurableSet {α : ℝ | α < possibilityMeasure π A} :=
        measurableSet_lt measurable_id measurable_const
      rw [setLIntegral_congr_fun measurableSet_Ioo hind_eq, setLIntegral_indicator hm_s]
      simp only [Pi.one_apply, setLIntegral_one, hset, Real.volume_Ioo, sub_zero]
    exact hQ_enn.trans_eq hposs_eq
  calc ∫⁻ t in Ioi (0 : ℝ), Q {θ : Θ | ENNReal.ofReal t < f θ}
      ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ α in Ioo (0 : ℝ) 1,
          {p : ℝ × ℝ |
            ENNReal.ofReal p.1 < possibilityChoquetLevelE π f p.2}.indicator 1 (t, α) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hQ_bound t ht
    _ = ∫⁻ α in Ioo (0 : ℝ) 1, ∫⁻ t in Ioi (0 : ℝ),
          {p : ℝ × ℝ |
            ENNReal.ofReal p.1 < possibilityChoquetLevelE π f p.2}.indicator 1 (t, α) := by
        have hm_set : MeasurableSet
            {p : ℝ × ℝ | ENNReal.ofReal p.1 < possibilityChoquetLevelE π f p.2} :=
          measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
            ((measurable_possibilityChoquetLevelE π f).comp measurable_snd)
        exact lintegral_lintegral_swap (measurable_const.indicator hm_set).aemeasurable
    _ = possibilityChoquetE π f := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
        have hsub : (fun t ↦
            {p : ℝ × ℝ | ENNReal.ofReal p.1 < possibilityChoquetLevelE π f p.2}.indicator
              (1 : ℝ × ℝ → ℝ≥0∞) (t, α)) =
            {t : ℝ | ENNReal.ofReal t < possibilityChoquetLevelE π f α}.indicator 1 := by
          ext t
          simp [indicator_apply]
        rw [hsub]
        have hm_t : MeasurableSet {t : ℝ | ENNReal.ofReal t < possibilityChoquetLevelE π f α} :=
          measurableSet_lt ENNReal.measurable_ofReal measurable_const
        rw [setLIntegral_indicator hm_t]
        simp only [Pi.one_apply, setLIntegral_one]
        rcases eq_or_ne (possibilityChoquetLevelE π f α) ⊤ with htop | hne_top
        · have huniv : {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)} = univ :=
            eq_univ_iff_forall.mpr fun _ ↦ ENNReal.ofReal_lt_top
          rw [htop, huniv, univ_inter, Real.volume_Ioi]
        · have hset : {t : ℝ | ENNReal.ofReal t < possibilityChoquetLevelE π f α} ∩ Ioi 0 =
              Ioo 0 (possibilityChoquetLevelE π f α).toReal := by
            ext t
            simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
            exact ⟨fun ⟨ht1, ht0⟩ ↦ ⟨ht0, (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hne_top).mp ht1⟩,
              fun ⟨ht0, ht1⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal ht0.le hne_top).mpr ht1, ht0⟩⟩
          rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hne_top]

/-- **Choquet Integral = Upper Expectation Theorem (extended nonnegative)**: for a measurable
$[0, 1]$-valued contour $\pi$ with `sSup (range π) = 1` and any measurable
$f : \Theta \to [0, \infty]$,
$\overline{\Pi}(f) = \sup_{Q \in \mathscr{C}(\overline{\Pi})} \int f \, dQ$. -/
theorem possibilityChoquetE_eq_iSup_lintegral {Θ : Type*} [MeasurableSpace Θ]
    {π : Θ → ℝ} (hπ_meas : Measurable π)
    (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1) (hsup : sSup (range π) = 1) {f : Θ → ℝ≥0∞}
    (hf : Measurable f) :
    possibilityChoquetE π f = ⨆ (Q : Measure Θ) (_ : Q ∈ possibilityCredalSet π), ∫⁻ θ, f θ ∂Q := by
  refine le_antisymm ?_ (iSup₂_le fun Q hQ ↦ lintegral_le_possibilityChoquetE hπ hQ hf)
  set R : ℝ≥0∞ := ⨆ (Q : Measure Θ) (_ : Q ∈ possibilityCredalSet π), ∫⁻ θ, f θ ∂Q
  have hr_ne_empty : (range π).Nonempty := by
    by_contra hEmp
    rw [not_nonempty_iff_eq_empty.mp hEmp, Real.sSup_empty] at hsup
    norm_num at hsup
  have hbdd_π : BddAbove (range π) := ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ (hπ x).2⟩
  -- It suffices to bound `∫⁻ α in Ioo 0 1, min (M : ℝ≥0∞) (level α)` for every `M : ℕ`.
  have htrunc : ∀ M : ℕ,
      (∫⁻ α in Ioo (0 : ℝ) 1, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)) ≤ R := by
    intro M
    by_cases hM0 : M = 0
    · simp [hM0]
    have hM_pos : (0 : ℝ≥0∞) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    -- Show `min M (level α) * ... ≤ R + error` for arbitrary `K ≥ 2` and `ε ∈ (0, 1)`.
    suffices hstep : ∀ (K : ℕ), 2 ≤ K → ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ENNReal.ofReal (1 - δ) *
          (∫⁻ α in Ioo (0 : ℝ) 1, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)) ≤
          ENNReal.ofReal (1 - δ) * ((M : ℝ≥0∞) / K) + R by
      have hdiv : ∀ δ : ℝ, 0 < δ → δ < 1 →
          ENNReal.ofReal (1 - δ) *
            (∫⁻ α in Ioo (0 : ℝ) 1, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)) ≤ R := by
        intro δ hδ0 hδ1
        have htend : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (1 - δ) * ((M : ℝ≥0∞) / K) + R)
            atTop (𝓝 (ENNReal.ofReal (1 - δ) * 0 + R)) := by
          refine Tendsto.add (ENNReal.Tendsto.const_mul ?_ (.inr ENNReal.ofReal_ne_top))
            tendsto_const_nhds
          have hreal :
              Tendsto (fun K : ℕ ↦ ENNReal.ofReal ((M : ℝ) / K)) atTop (𝓝 (ENNReal.ofReal 0)) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
          rw [ENNReal.ofReal_zero] at hreal
          refine hreal.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
          have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast,
            ENNReal.ofReal_inv_of_pos hK0, ENNReal.ofReal_natCast, ← div_eq_mul_inv]
        rw [mul_zero, zero_add] at htend
        exact ge_of_tendsto htend (eventually_atTop.mpr ⟨2, fun K hK ↦ hstep K hK δ hδ0 hδ1⟩)
      have htend_δ : Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) *
            (∫⁻ α in Ioo (0 : ℝ) 1, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)))
          atTop
          (𝓝 (1 * (∫⁻ α in Ioo (0 : ℝ) 1, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)))) := by
        refine ENNReal.Tendsto.mul_const ?_ (.inl one_ne_zero)
        rw [← ENNReal.ofReal_one]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hz : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h := hbase.comp (tendsto_add_atTop_nat 1)
          simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
            one_add_one_eq_two] using h
        simpa using tendsto_const_nhds.sub hz
      rw [one_mul] at htend_δ
      exact le_of_tendsto htend_δ (eventually_atTop.mpr ⟨0, fun n _ ↦
        hdiv (1 / ((n : ℝ) + 2)) (by positivity) (by
          rw [div_lt_one (by positivity)]; linarith)⟩)
    intro K hK δ hδ0 hδ1
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    -- Pick `θ_j ∈ plausibilityCut π ((j + 1) / K)` attaining within `1 - δ` of `min M level`.
    have hpick_θ : ∀ j : Fin (K - 1), ∃ θ : Θ,
        ((j : ℝ) + 1) / K < π θ ∧
          ENNReal.ofReal (1 - δ) *
            min (M : ℝ≥0∞) (possibilityChoquetLevelE π f (((j : ℝ) + 1) / K)) ≤ f θ := by
      intro j
      let αj : ℝ := ((j : ℝ) + 1) / K
      have hαj_lt : αj < 1 := by
        rw [div_lt_one hK_pos]
        have hj_lt : (j : ℕ) + 1 < K := by omega
        exact_mod_cast hj_lt
      have hcut_ne : (plausibilityCut π αj).Nonempty := by
        obtain ⟨_, ⟨θ, rfl⟩, hgt⟩ := (lt_csSup_iff hbdd_π hr_ne_empty).mp (hsup.symm ▸ hαj_lt)
        exact ⟨θ, mem_plausibilityCut_iff.mpr hgt⟩
      let target := ENNReal.ofReal (1 - δ) * min (M : ℝ≥0∞) (possibilityChoquetLevelE π f αj)
      by_cases hlev0 : possibilityChoquetLevelE π f αj = 0
      · obtain ⟨θ, hθ⟩ := hcut_ne
        refine ⟨θ, mem_plausibilityCut_iff.mp hθ, ?_⟩
        change target ≤ f θ
        dsimp only [target]
        rw [hlev0, min_zero, mul_zero]
        exact zero_le
      · have htarget_lt : target < min (M : ℝ≥0∞) (possibilityChoquetLevelE π f αj) := by
          have hmin_pos : 0 < min (M : ℝ≥0∞) (possibilityChoquetLevelE π f αj) :=
            lt_min hM_pos (pos_iff_ne_zero.mpr hlev0)
          have hmin_ne_top : min (M : ℝ≥0∞) (possibilityChoquetLevelE π f αj) ≠ ⊤ :=
            ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_left _ _)
          have hc1 : ENNReal.ofReal (1 - δ) < 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (sub_lt_self 1 hδ0)
          dsimp only [target]
          rw [mul_comm]
          exact (ENNReal.mul_lt_mul_right hmin_pos.ne' hmin_ne_top hc1).trans_eq (mul_one _)
        have hlt_sup : target < possibilityChoquetLevelE π f αj :=
          htarget_lt.trans_le (min_le_right _ _)
        rw [possibilityChoquetLevelE_apply, lt_iSup_iff] at hlt_sup
        obtain ⟨θ, hθ⟩ := hlt_sup
        rw [lt_iSup_iff] at hθ
        exact ⟨θ, mem_plausibilityCut_iff.mp hθ.1, hθ.2.le⟩
    choose θ hθ_cut hθ_val using hpick_θ
    -- Pick `ξ_m` with `1 - (1 / K) * (1 / 2)^(m + 1) < π (ξ m)`.
    have hpick_ξ : ∀ m : ℕ, ∃ x : Θ, 1 - (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) < π x := by
      intro m
      have hlt : 1 - (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) < sSup (range π) := by
        rw [hsup]; exact sub_lt_self 1 (by positivity)
      obtain ⟨_, ⟨x, rfl⟩, hgt⟩ := (lt_csSup_iff hbdd_π hr_ne_empty).mp hlt
      exact ⟨x, hgt⟩
    choose ξ hξ_cut using hpick_ξ
    let wK : ℝ≥0∞ := 1 / (K : ℝ≥0∞)
    let wTail : ℕ → ℝ≥0∞ := fun m ↦ wK * (1 / 2 : ℝ≥0∞) ^ (m + 1)
    let Qmain : Measure Θ := Measure.sum fun j : Fin (K - 1) ↦ wK • Measure.dirac (θ j)
    let Qtail : Measure Θ := Measure.sum fun m ↦ wTail m • Measure.dirac (ξ m)
    let Q : Measure Θ := Qmain + Qtail
    have hK_enn_ne0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK_enn_ne_top : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
    have hwTail_tsum : ∑' m : ℕ, wTail m = wK := by
      calc ∑' m : ℕ, wTail m
          = ∑' m : ℕ, (wK * (1 / 2 : ℝ≥0∞)) * (1 / 2 : ℝ≥0∞) ^ m := by
            refine tsum_congr fun m ↦ ?_; dsimp only [wTail]; rw [pow_succ']; ring
        _ = (wK * (1 / 2 : ℝ≥0∞)) * ∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m := ENNReal.tsum_mul_left
        _ = wK * ((1 / 2 : ℝ≥0∞) * 2) := by rw [tsum_half_pow_ennreal, mul_assoc]
        _ = wK := by
            rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    have hQ_univ : Q univ = 1 := by
      have hmain : Qmain univ = (K - 1 : ℕ) * wK := by
        simp [Qmain, Fintype.card_fin]
      have htail : Qtail univ = wK := by simp [Qtail, Measure.sum_apply _ .univ, hwTail_tsum]
      calc Q univ = Qmain univ + Qtail univ := by simp [Q]
        _ = ((K - 1 : ℕ) : ℝ≥0∞) * wK + 1 * wK := by rw [hmain, htail, one_mul]
        _ = (((K - 1 : ℕ) + 1 : ℕ) : ℝ≥0∞) * wK := by push_cast; ring
        _ = (K : ℝ≥0∞) * (1 / K) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ K)]
        _ = 1 := by rw [one_div, ENNReal.mul_inv_cancel hK_enn_ne0 hK_enn_ne_top]
    have hQ_prob : IsProbabilityMeasure Q := ⟨hQ_univ⟩
    have hQ_mem : Q ∈ possibilityCredalSet π := by
      refine (mem_possibilityCredalSet_iff_forall_plausibilityCut hπ_meas hπ).mpr ⟨hQ_prob, ?_⟩
      intro α hα
      rcases eq_or_lt_of_le hα.2 with rfl | hα1
      · simp [measureReal_nonneg]
      · have hm_cut : MeasurableSet (plausibilityCut π α) := measurableSet_plausibilityCut hπ_meas α
        have htail_in_all : α < ((K : ℝ) - 1) / K → ∀ m : ℕ, ξ m ∈ plausibilityCut π α := by
          intro hαK m
          have h1 : (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / (K : ℝ) :=
            mul_le_of_le_one_right (by positivity)
              (pow_le_one₀ (by positivity) (by norm_num))
          have h2 : ((K : ℝ) - 1) / K = 1 - 1 / (K : ℝ) := by
            rw [sub_div, div_self hK_pos.ne']
          have h3 : 1 - (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) < π (ξ m) := hξ_cut m
          rw [mem_plausibilityCut_iff]
          linarith
        have hmass : ENNReal.ofReal (1 - α) ≤ Q (plausibilityCut π α) := by
          by_cases hbranch : α < ((K : ℝ) - 1) / K
          · have hαK_pos : 0 ≤ α * K := mul_nonneg hα.1 hK_pos.le
            let j₀ : ℕ := Nat.floor (α * K)
            have hj₀_le : (j₀ : ℝ) ≤ α * K := Nat.floor_le hαK_pos
            have hj₀_lt : α * K < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one (α * K)
            have hj₀_bound : j₀ ≤ K - 1 := by
              have hle_real : (j₀ : ℝ) < (K : ℝ) - 1 := by
                have hlt1 : α * K < (K : ℝ) - 1 := (lt_div_iff₀ hK_pos).mp hbranch
                exact hj₀_le.trans_lt hlt1
              have hlt_nat : j₀ < K := by
                exact_mod_cast (hle_real.trans (sub_lt_self _ zero_lt_one))
              omega
            have hmain_ge : (((K - 1 - j₀ : ℕ) : ℝ≥0∞) * wK) ≤ Qmain (plausibilityCut π α) := by
              have hcard :
                  (Finset.univ.filter fun j : Fin (K - 1) ↦ j₀ ≤ (j : ℕ)).card =
                    K - 1 - j₀ := by
                have hbi :
                    (Finset.univ.filter fun j : Fin (K - 1) ↦ j₀ ≤ (j : ℕ)).map
                      ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico j₀ (K - 1) := by
                  ext n
                  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                    Function.Embedding.coeFn_mk, Finset.mem_Ico]
                  exact ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩,
                    fun ⟨hn1, hn2⟩ ↦ ⟨⟨n, hn2⟩, hn1, rfl⟩⟩
                rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hbi, Nat.card_Ico]
              have hsum_dirac :
                  Qmain (plausibilityCut π α) =
                    ∑ j : Fin (K - 1),
                      wK * (plausibilityCut π α).indicator 1 (θ j) := by
                simp [Qmain, Measure.dirac_apply' _ hm_cut]
              rw [hsum_dirac]
              calc (((K - 1 - j₀ : ℕ) : ℝ≥0∞) * wK)
                  = ∑ _j ∈ (Finset.univ.filter fun j : Fin (K - 1) ↦ j₀ ≤ (j : ℕ)), wK := by
                    rw [Finset.sum_const, nsmul_eq_mul, hcard]
                _ ≤ ∑ j ∈ (Finset.univ.filter fun j : Fin (K - 1) ↦ j₀ ≤ (j : ℕ)),
                      wK * (plausibilityCut π α).indicator 1 (θ j) := by
                    refine Finset.sum_le_sum fun j hj ↦ ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                    have hα_lt_cut : α < ((j : ℝ) + 1) / K := by
                      rw [lt_div_iff₀ hK_pos]
                      have hj_real : (j₀ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
                        exact_mod_cast Nat.succ_le_succ hj
                      exact hj₀_lt.trans_le hj_real
                    have hmem : θ j ∈ plausibilityCut π α :=
                      plausibilityCut_anti π hα_lt_cut.le (mem_plausibilityCut_iff.mpr (hθ_cut j))
                    rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
                _ ≤ ∑ j : Fin (K - 1), wK * (plausibilityCut π α).indicator 1 (θ j) :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
            have htail_ge : wK ≤ Qtail (plausibilityCut π α) := by
              rw [← hwTail_tsum]
              simp only [Qtail, Measure.sum_apply _ hm_cut, smul_apply, smul_eq_mul,
                Measure.dirac_apply' _ hm_cut]
              refine CompleteLattice.summable.tsum_le_tsum (fun m ↦ ?_) CompleteLattice.summable
              rw [indicator_of_mem (htail_in_all hbranch m), Pi.one_apply, mul_one]
            calc ENNReal.ofReal (1 - α)
                ≤ ENNReal.ofReal (1 - (j₀ : ℝ) / K) := by
                  exact ENNReal.ofReal_le_ofReal
                    (sub_le_sub_left ((div_le_iff₀ hK_pos).mpr hj₀_le) 1)
              _ = (((K - j₀ : ℕ) : ℝ≥0∞) * wK) := by
                  have hsub_le : 0 ≤ (K : ℝ) - j₀ := by
                    have : (j₀ : ℝ) ≤ K := by exact_mod_cast (hj₀_bound.trans (Nat.sub_le K 1))
                    linarith
                  rw [show (1 : ℝ) - (j₀ : ℝ) / K = ((K : ℝ) - j₀) / K by
                    rw [sub_div, div_self hK_pos.ne']]
                  rw [div_eq_mul_inv, ENNReal.ofReal_mul hsub_le,
                    ← Nat.cast_sub (hj₀_bound.trans (Nat.sub_le K 1)),
                    ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos hK_pos,
                    ENNReal.ofReal_natCast]
                  dsimp only [wK]
                  rw [one_div]
              _ = (((K - 1 - j₀ : ℕ) : ℝ≥0∞) * wK) + wK := by
                  have hsub1 : K - j₀ = (K - 1 - j₀) + 1 := by omega
                  rw [hsub1]; push_cast; ring
              _ ≤ Qmain (plausibilityCut π α) + Qtail (plausibilityCut π α) :=
                  add_le_add hmain_ge htail_ge
              _ = Q (plausibilityCut π α) := rfl
          · push Not at hbranch
            -- `(K - 1) / K ≤ α < 1`, so `0 < 1 - α ≤ 1 / K`.
            have hpos_sub : 0 < 1 - α := sub_pos.mpr hα1
            have htend_m : Tendsto (fun m : ℕ ↦ (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1))
                atTop (𝓝 0) := by
              have hz : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
                (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
                  (tendsto_add_atTop_nat 1)
              simpa using tendsto_const_nhds.mul hz
            have hex : ∃ m : ℕ, (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) < 1 - α :=
              (htend_m.eventually (eventually_lt_nhds hpos_sub)).exists
            let n₀ := Nat.find hex
            have hprev : 1 - α ≤ (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ n₀ := by
              rcases Nat.eq_zero_or_pos n₀ with h0 | hpos_n
              · rw [h0, pow_zero, mul_one]
                have h2 : ((K : ℝ) - 1) / K = 1 - 1 / (K : ℝ) := by
                  rw [sub_div, div_self hK_pos.ne']
                linarith
              · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos_n.ne'
                have hlt_k : k < n₀ := hk ▸ Nat.lt_succ_self k
                rw [hk]
                exact not_lt.mp (Nat.find_min hex hlt_k)
            have hn₀_spec : (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ (n₀ + 1) < 1 - α :=
              Nat.find_spec hex
            have hcut_sub : ∀ m ≥ n₀, ξ m ∈ plausibilityCut π α := fun m hm ↦ by
              have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (n₀ + 1) :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hm)
              have hmul : (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) ≤
                  (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ (n₀ + 1) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
              have hgt : 1 - (1 / (K : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) < π (ξ m) := hξ_cut m
              rw [mem_plausibilityCut_iff]
              linarith
            have htail_ge : wK * (1 / 2 : ℝ≥0∞) ^ n₀ ≤ Qtail (plausibilityCut π α) := by
              calc wK * (1 / 2 : ℝ≥0∞) ^ n₀
                  = (wK * (1 / 2 : ℝ≥0∞) ^ n₀) * 1 := (mul_one _).symm
                _ = (wK * (1 / 2 : ℝ≥0∞) ^ n₀) * (wK⁻¹ * wK) := by
                    rw [ENNReal.inv_mul_cancel (by simp [wK, hK_enn_ne_top])
                      (by simp [wK, hK_enn_ne0])]
                _ = (1 / 2 : ℝ≥0∞) ^ n₀ * (wK⁻¹ * wK * wK) := by ring
                _ = (1 / 2 : ℝ≥0∞) ^ n₀ * wK := by
                    rw [ENNReal.inv_mul_cancel (by simp [wK, hK_enn_ne_top])
                      (by simp [wK, hK_enn_ne0]), one_mul]
                _ = (1 / 2 : ℝ≥0∞) ^ n₀ * ∑' k : ℕ, wTail k := by rw [hwTail_tsum]
                _ = ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ n₀ * wTail k := ENNReal.tsum_mul_left.symm
                _ = ∑' k : ℕ, wTail (k + n₀) := by
                    refine tsum_congr fun k ↦ ?_; simp only [wTail, pow_add]; ring
                _ ≤ ∑' m : ℕ, wTail m * (plausibilityCut π α).indicator 1 (ξ m) := by
                    refine CompleteLattice.summable.tsum_le_tsum_of_inj (fun k ↦ k + n₀)
                      (fun _ _ h ↦ Nat.add_right_cancel h) (fun _ _ ↦ zero_le) (fun k ↦ ?_)
                      CompleteLattice.summable
                    rw [indicator_of_mem (hcut_sub (k + n₀) (Nat.le_add_left n₀ k)),
                      Pi.one_apply, mul_one]
                _ = Qtail (plausibilityCut π α) := by
                    simp [Qtail, Measure.sum_apply _ hm_cut, Measure.dirac_apply' _ hm_cut]
            calc ENNReal.ofReal (1 - α)
                ≤ ENNReal.ofReal ((1 / (K : ℝ)) * (1 / 2 : ℝ) ^ n₀) :=
                  ENNReal.ofReal_le_ofReal hprev
              _ = wK * (1 / 2 : ℝ≥0∞) ^ n₀ := by
                  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
                    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← one_div]
                  rw [ENNReal.ofReal_mul (by positivity), one_div,
                    ENNReal.ofReal_inv_of_pos hK_pos, ENNReal.ofReal_natCast,
                    ENNReal.ofReal_pow (by positivity), ← one_div, hhalf]
              _ ≤ Qtail (plausibilityCut π α) := htail_ge
              _ ≤ Q (plausibilityCut π α) := le_add_self
        have hreal : 1 - α ≤ Q.real (plausibilityCut π α) := by
          rw [measureReal_def, ← ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]
          exact ENNReal.toReal_mono (measure_ne_top Q _) hmass
        exact hreal
    -- Now compare `∫⁻ α in Ioo 0 1, min M (level α)` with `∫⁻ f ∂Q`!
    let A0 : Set ℝ := Ioo (0 : ℝ) (1 / (K : ℝ))
    let Aj : Fin (K - 1) → Set ℝ := fun j ↦ Ioo (((j : ℝ) + 1) / K) (((j : ℝ) + 2) / K)
    have hcover : Ioo (0 : ℝ) 1 ⊆
        (A0 ∪ ⋃ j : Fin (K - 1), Aj j) ∪ ⋃ j : Fin (K - 1), ({((j : ℝ) + 1) / K} : Set ℝ) := by
      intro α hα
      have hα_pos : 0 < α * K := mul_pos hα.1 hK_pos
      let k : ℕ := Nat.floor (α * K)
      have hk_le : (k : ℝ) ≤ α * K := Nat.floor_le hα_pos.le
      have hk_lt : α * K < (k : ℝ) + 1 := Nat.lt_floor_add_one (α * K)
      have hk_bound : k < K := by
        have : (k : ℝ) < K := hk_le.trans_lt ((mul_lt_iff_lt_one_left hK_pos).mpr hα.2)
        exact_mod_cast this
      rcases eq_or_lt_of_le hk_le with hkeq | hklt
      · rcases Nat.eq_zero_or_pos k with h0 | hpos_k
        · rw [h0, Nat.cast_zero] at hkeq; linarith
        · right
          refine mem_iUnion.mpr ⟨⟨k - 1, by omega⟩, ?_⟩
          have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring
          have hmem_pt : ((((⟨k - 1, (by omega : k - 1 < K - 1)⟩ : Fin (K - 1)) : ℕ) : ℝ) + 1) / K =
              α := by
            dsimp; rw [hk1, hkeq, mul_div_cancel_right₀ _ hK_pos.ne']
          exact hmem_pt.symm
      · left
        rcases Nat.eq_zero_or_pos k with h0 | hpos_k
        · left; refine ⟨hα.1, ?_⟩
          rw [lt_div_iff₀ hK_pos]; simpa [h0] using hk_lt
        · right
          refine mem_iUnion.mpr ⟨⟨k - 1, by omega⟩, ?_⟩
          have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring
          have hk2 : ((k - 1 : ℕ) : ℝ) + 2 = k + 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring
          refine ⟨?_, ?_⟩
          · rw [div_lt_iff₀ hK_pos, hk1]; exact hklt
          · rw [lt_div_iff₀ hK_pos, hk2]; exact hk_lt
    have hnull : volume (⋃ j : Fin (K - 1), ({((j : ℝ) + 1) / K} : Set ℝ)) = 0 :=
      measure_iUnion_null fun _ ↦ Real.volume_singleton
    have hsplit :
        (∫⁻ α in Ioo (0 : ℝ) 1, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)) ≤
          (∫⁻ α in A0, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)) +
            ∑ j : Fin (K - 1),
              ∫⁻ α in Aj j, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α) := by
      calc ∫⁻ α in Ioo (0 : ℝ) 1, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)
          ≤ ∫⁻ α in (A0 ∪ ⋃ j : Fin (K - 1), Aj j) ∪
              ⋃ j : Fin (K - 1), ({((j : ℝ) + 1) / K} : Set ℝ),
                min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α) := lintegral_mono_set hcover
        _ ≤ (∫⁻ α in A0 ∪ ⋃ j : Fin (K - 1), Aj j,
                min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)) +
              ∫⁻ α in ⋃ j : Fin (K - 1), ({((j : ℝ) + 1) / K} : Set ℝ),
                min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α) :=
            lintegral_union_le _ _ _
        _ = ∫⁻ α in A0 ∪ ⋃ j : Fin (K - 1), Aj j,
              min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α) := by
            rw [setLIntegral_measure_zero _ _ hnull, add_zero]
        _ ≤ (∫⁻ α in A0, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)) +
              ∫⁻ α in ⋃ j : Fin (K - 1), Aj j,
                min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α) :=
            lintegral_union_le _ _ _
        _ ≤ (∫⁻ α in A0, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)) +
              ∑ j : Fin (K - 1),
                ∫⁻ α in Aj j, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α) :=
            add_le_add le_rfl ((lintegral_iUnion_le Aj _).trans_eq (tsum_fintype _))
    have hA0_le :
        (∫⁻ α in A0, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)) ≤ (M : ℝ≥0∞) / K := by
      calc ∫⁻ α in A0, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)
          ≤ ∫⁻ _ in A0, (M : ℝ≥0∞) :=
            setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ min_le_left _ _
        _ = (M : ℝ≥0∞) * volume A0 := by rw [setLIntegral_const]
        _ = (M : ℝ≥0∞) * wK := by
            congr 1
            dsimp only [wK]
            rw [Real.volume_Ioo, sub_zero, one_div, ENNReal.ofReal_inv_of_pos hK_pos,
              ENNReal.ofReal_natCast, ← one_div]
        _ = (M : ℝ≥0∞) / K := by dsimp only [wK]; rw [one_div, div_eq_mul_inv]
    have hAj_le : ∀ j : Fin (K - 1),
        (∫⁻ α in Aj j, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)) ≤
          wK * min (M : ℝ≥0∞) (possibilityChoquetLevelE π f (((j : ℝ) + 1) / K)) := by
      intro j
      calc ∫⁻ α in Aj j, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α)
          ≤ ∫⁻ _ in Aj j,
              min (M : ℝ≥0∞) (possibilityChoquetLevelE π f (((j : ℝ) + 1) / K)) :=
            setLIntegral_mono' measurableSet_Ioo fun α hα ↦
              min_le_min_left _ (possibilityChoquetLevelE_anti π f hα.1.le)
        _ = min (M : ℝ≥0∞) (possibilityChoquetLevelE π f (((j : ℝ) + 1) / K)) * volume (Aj j) :=
            setLIntegral_const _ _
        _ = wK * min (M : ℝ≥0∞) (possibilityChoquetLevelE π f (((j : ℝ) + 1) / K)) := by
            rw [mul_comm]; congr 1
            dsimp only [wK]
            rw [Real.volume_Ioo]
            have hdiff : ((j : ℝ) + 2) / K - ((j : ℝ) + 1) / K = 1 / K := by ring
            rw [hdiff, one_div, ENNReal.ofReal_inv_of_pos hK_pos, ENNReal.ofReal_natCast,
              ← one_div]
    have hQ_int :
        ENNReal.ofReal (1 - δ) *
            (∑ j : Fin (K - 1),
              wK * min (M : ℝ≥0∞) (possibilityChoquetLevelE π f (((j : ℝ) + 1) / K))) ≤
          ∫⁻ x, f x ∂Q := by
      calc ENNReal.ofReal (1 - δ) *
              (∑ j : Fin (K - 1),
                wK * min (M : ℝ≥0∞) (possibilityChoquetLevelE π f (((j : ℝ) + 1) / K)))
          = ∑ j : Fin (K - 1),
              wK * (ENNReal.ofReal (1 - δ) *
                min (M : ℝ≥0∞) (possibilityChoquetLevelE π f (((j : ℝ) + 1) / K))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j : Fin (K - 1), wK * f (θ j) :=
            Finset.sum_le_sum fun j _ ↦ by gcongr; exact hθ_val j
        _ = ∫⁻ x, f x ∂Qmain := by
            simp [Qmain, lintegral_smul_measure, lintegral_dirac' _ hf]
        _ ≤ ∫⁻ x, f x ∂Q := by
            change ∫⁻ x, f x ∂Qmain ≤ ∫⁻ x, f x ∂(Qmain + Qtail)
            rw [lintegral_add_measure]
            exact le_self_add
    have hQ_le_R : (∫⁻ x, f x ∂Q) ≤ R := le_iSup₂ (f := fun Q (_ : Q ∈ possibilityCredalSet π) ↦
      ∫⁻ x, f x ∂Q) Q hQ_mem
    calc ENNReal.ofReal (1 - δ) *
          (∫⁻ α in Ioo (0 : ℝ) 1, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α))
        ≤ ENNReal.ofReal (1 - δ) * ((M : ℝ≥0∞) / K +
            ∑ j : Fin (K - 1),
              wK * min (M : ℝ≥0∞) (possibilityChoquetLevelE π f (((j : ℝ) + 1) / K))) := by
          gcongr
          exact hsplit.trans (add_le_add hA0_le (Finset.sum_le_sum fun j _ ↦ hAj_le j))
      _ = ENNReal.ofReal (1 - δ) * ((M : ℝ≥0∞) / K) +
            ENNReal.ofReal (1 - δ) *
              (∑ j : Fin (K - 1),
                wK * min (M : ℝ≥0∞) (possibilityChoquetLevelE π f (((j : ℝ) + 1) / K))) :=
          mul_add _ _ _
      _ ≤ ENNReal.ofReal (1 - δ) * ((M : ℝ≥0∞) / K) + ∫⁻ x, f x ∂Q := add_le_add le_rfl hQ_int
      _ ≤ ENNReal.ofReal (1 - δ) * ((M : ℝ≥0∞) / K) + R := add_le_add le_rfl hQ_le_R
  have hiSup_eq :
      possibilityChoquetE π f =
        ⨆ M : ℕ, ∫⁻ α in Ioo (0 : ℝ) 1, min (M : ℝ≥0∞) (possibilityChoquetLevelE π f α) := by
    rw [possibilityChoquetE_def, ← lintegral_iSup]
    · congr 1; funext α
      refine le_antisymm ?_ (iSup_le fun M ↦ min_le_right _ _)
      rcases eq_or_ne (possibilityChoquetLevelE π f α) ⊤ with htop | hne_top
      · rw [htop]
        refine le_of_forall_lt fun c hc ↦ ?_
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc.ne
        exact hn.trans_le (le_iSup (fun m : ℕ ↦ min (m : ℝ≥0∞) ⊤) n |>.trans' (by simp))
      · obtain ⟨M, hM⟩ := exists_nat_gt (possibilityChoquetLevelE π f α).toReal
        refine le_iSup_of_le M (le_min ?_ le_rfl)
        rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hM.le
    · intro M
      exact measurable_const.min (measurable_possibilityChoquetLevelE π f)
    · exact fun _ _ hMN _ ↦ min_le_min_right _ (Nat.cast_le.mpr hMN)
  rw [hiSup_eq]
  exact iSup_le htrunc

/-- When `∀ θ, 0 ≤ f θ`, the real possibility Choquet integral `possibilityChoquet π f` is
nonnegative. -/
lemma possibilityChoquet_nonneg {Θ : Type*} {π : Θ → ℝ} {f : Θ → ℝ}
    (hf_nonneg : ∀ θ, 0 ≤ f θ) :
    0 ≤ possibilityChoquet π f :=
  intervalIntegral.integral_nonneg zero_le_one fun α _ ↦ possibilityChoquetLevel_nonneg hf_nonneg α

/-- When `∀ θ, 0 ≤ f θ` and the extended Choquet integral is finite, `possibilityChoquetLevel π f`
is interval-integrable on `0..1`. -/
lemma intervalIntegrable_possibilityChoquetLevel {Θ : Type*} {π : Θ → ℝ} {f : Θ → ℝ}
    (hf_nonneg : ∀ θ, 0 ≤ f θ)
    (hfin : possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) ≠ ⊤) :
    IntervalIntegrable (possibilityChoquetLevel π f) volume 0 1 := by
  let g : ℝ → ℝ := fun α ↦ (possibilityChoquetLevelE π (fun θ ↦ ENNReal.ofReal (f θ)) α).toReal
  have hg_meas : Measurable g :=
    ENNReal.measurable_toReal.comp (measurable_possibilityChoquetLevelE π _)
  have heq : EqOn (possibilityChoquetLevel π f) g (Ioo (0 : ℝ) 1) := by
    intro α hα
    have hbdd := bddAbove_image_plausibilityCut_of_possibilityChoquetE_ne_top hfin hα
    change possibilityChoquetLevel π f α =
      (possibilityChoquetLevelE π (fun θ ↦ ENNReal.ofReal (f θ)) α).toReal
    rw [← ofReal_possibilityChoquetLevel_eq_E hf_nonneg hbdd,
      ENNReal.toReal_ofReal (possibilityChoquetLevel_nonneg hf_nonneg α)]
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have hEq_int : (∫⁻ α in Ioo (0 : ℝ) 1, ‖g α‖ₑ) =
        possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) := by
      calc ∫⁻ α in Ioo (0 : ℝ) 1, ‖g α‖ₑ
          = ∫⁻ α in Ioo (0 : ℝ) 1, ENNReal.ofReal (possibilityChoquetLevel π f α) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
            rw [← heq hα, Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg (possibilityChoquetLevel_nonneg hf_nonneg α)]
        _ = possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
            exact ofReal_possibilityChoquetLevel_eq_E hf_nonneg
              (bddAbove_image_plausibilityCut_of_possibilityChoquetE_ne_top hfin hα)
    rw [HasFiniteIntegral, hEq_int]
    exact lt_top_iff_ne_top.mpr hfin
  have hIoo : IntegrableOn (possibilityChoquetLevel π f) (Ioo (0 : ℝ) 1) volume :=
    hg_int.congr_fun (fun α hα ↦ (heq hα).symm) measurableSet_Ioo
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm

/-- For nonnegative `f` with finite extended Choquet integral, `ENNReal.ofReal (possibilityChoquet
π f)` equals `possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ))`. -/
lemma ofReal_possibilityChoquet_eq_E {Θ : Type*} {π : Θ → ℝ} {f : Θ → ℝ}
    (hf_nonneg : ∀ θ, 0 ≤ f θ)
    (hfin : possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) ≠ ⊤) :
    ENNReal.ofReal (possibilityChoquet π f) =
      possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) := by
  have hint := intervalIntegrable_possibilityChoquetLevel hf_nonneg hfin
  have hIoo : IntegrableOn (possibilityChoquetLevel π f) (Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).congr_set_ae Ioo_ae_eq_Ioc
  calc ENNReal.ofReal (possibilityChoquet π f)
      = ENNReal.ofReal (∫ α in Ioc (0 : ℝ) 1, possibilityChoquetLevel π f α) := by
          rw [possibilityChoquet_def, intervalIntegral.integral_of_le zero_le_one]
    _ = ENNReal.ofReal (∫ α in Ioo (0 : ℝ) 1, possibilityChoquetLevel π f α) := by
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    _ = ∫⁻ α in Ioo (0 : ℝ) 1, ENNReal.ofReal (possibilityChoquetLevel π f α) :=
          ofReal_integral_eq_lintegral_ofReal hIoo
            (ae_of_all _ fun α ↦ possibilityChoquetLevel_nonneg hf_nonneg α)
    _ = possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
          exact ofReal_possibilityChoquetLevel_eq_E hf_nonneg
            (bddAbove_image_plausibilityCut_of_possibilityChoquetE_ne_top hfin hα)

/-- If `possibilityChoquetLevel π f` is cut-bounded on `(0, 1)` and interval-integrable on
`0..1`, then the extended Choquet integral `possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ))`
is finite. -/
lemma possibilityChoquetE_ofReal_ne_top_of_intervalIntegrable {Θ : Type*} {π : Θ → ℝ}
    {f : Θ → ℝ} (hf_nonneg : ∀ θ, 0 ≤ f θ)
    (hbdd : ∀ α ∈ Ioo (0 : ℝ) 1, BddAbove (f '' plausibilityCut π α))
    (hint : IntervalIntegrable (possibilityChoquetLevel π f) volume 0 1) :
    possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) ≠ ⊤ := by
  have hIoo : IntegrableOn (possibilityChoquetLevel π f) (Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).congr_set_ae Ioo_ae_eq_Ioc
  rw [possibilityChoquetE_def]
  have h_eq :
      (∫⁻ α in Ioo (0 : ℝ) 1, possibilityChoquetLevelE π (fun θ ↦ ENNReal.ofReal (f θ)) α) =
        ENNReal.ofReal (∫ α in Ioo (0 : ℝ) 1, possibilityChoquetLevel π f α) := by
    rw [ofReal_integral_eq_lintegral_ofReal hIoo
      (ae_of_all _ fun α ↦ possibilityChoquetLevel_nonneg hf_nonneg α)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
    exact (ofReal_possibilityChoquetLevel_eq_E hf_nonneg (hbdd α hα)).symm
  rw [h_eq]
  exact ENNReal.ofReal_ne_top

/-- **Real upper envelope bound**: when `f : Θ → ℝ` is nonnegative, measurable, and has finite
extended Choquet integral, every `Q ∈ possibilityCredalSet π` makes `f` integrable and satisfies
`∫ θ, f θ ∂Q ≤ possibilityChoquet π f`. -/
theorem integral_le_possibilityChoquet {Θ : Type*} [MeasurableSpace Θ] {π : Θ → ℝ}
    (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1) {Q : Measure Θ}
    (hQ : Q ∈ possibilityCredalSet π) {f : Θ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ θ, 0 ≤ f θ)
    (hfin : possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) ≠ ⊤) :
    Integrable f Q ∧ ∫ θ, f θ ∂Q ≤ possibilityChoquet π f := by
  have hQ_int :=
    lintegral_le_possibilityChoquetE hπ hQ (ENNReal.measurable_ofReal.comp hf_meas)
  have hQ_enorm : (∫⁻ θ, ‖f θ‖ₑ ∂Q) < ⊤ := by
    have hfun : (fun θ ↦ ‖f θ‖ₑ) = fun θ ↦ ENNReal.ofReal (f θ) := by
      ext θ; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg θ)]
    rw [hfun]
    exact hQ_int.trans_lt (lt_top_iff_ne_top.mpr hfin)
  have hint_Q : Integrable f Q := ⟨hf_meas.aestronglyMeasurable, hQ_enorm⟩
  refine ⟨hint_Q, ?_⟩
  have hle_enn :
      ENNReal.ofReal (∫ θ, f θ ∂Q) ≤ ENNReal.ofReal (possibilityChoquet π f) := by
    calc ENNReal.ofReal (∫ θ, f θ ∂Q)
        = ∫⁻ θ, ENNReal.ofReal (f θ) ∂Q :=
          ofReal_integral_eq_lintegral_ofReal hint_Q (ae_of_all _ hf_nonneg)
      _ ≤ possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) := hQ_int
      _ = ENNReal.ofReal (possibilityChoquet π f) :=
          (ofReal_possibilityChoquet_eq_E hf_nonneg hfin).symm
  exact (ENNReal.ofReal_le_ofReal_iff (possibilityChoquet_nonneg hf_nonneg)).mp hle_enn

/-- **Choquet Integral = Upper Expectation Theorem (real nonnegative)**: for a measurable
$[0, 1]$-valued contour $\pi$ with `sSup (range π) = 1` and any measurable nonnegative
$f : \Theta \to [0, \infty)$ with finite extended Choquet integral,
$\overline{\Pi}(f) = \sup_{Q \in \mathscr{C}(\overline{\Pi})} \int f \, dQ$. -/
theorem possibilityChoquet_eq_sSup_integral {Θ : Type*} [MeasurableSpace Θ]
    {π : Θ → ℝ} (hπ_meas : Measurable π)
    (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1) (hsup : sSup (range π) = 1) {f : Θ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ θ, 0 ≤ f θ)
    (hfin : possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) ≠ ⊤) :
    possibilityChoquet π f =
      sSup ((fun Q : Measure Θ ↦ ∫ θ, f θ ∂Q) '' possibilityCredalSet π) := by
  let S : Set ℝ := (fun Q : Measure Θ ↦ ∫ θ, f θ ∂Q) '' possibilityCredalSet π
  have hne : (possibilityCredalSet π).Nonempty :=
    nonempty_possibilityCredalSet_of_sSup_eq_one hπ_meas hπ hsup
  have hbdd : BddAbove S := by
    refine ⟨possibilityChoquet π f, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact (integral_le_possibilityChoquet hπ hQ hf_meas hf_nonneg hfin).2
  refine le_antisymm ?_ (csSup_le (hne.image _) ?_)
  · obtain ⟨Q₀, hQ₀⟩ := hne
    have hsSup_nonneg : 0 ≤ sSup S :=
      (integral_nonneg hf_nonneg).trans (le_csSup hbdd (mem_image_of_mem _ hQ₀))
    have hsup_le :
        (⨆ (Q : Measure Θ) (_ : Q ∈ possibilityCredalSet π),
          ∫⁻ θ, ENNReal.ofReal (f θ) ∂Q) ≤ ENNReal.ofReal (sSup S) := by
      refine iSup₂_le fun Q hQ ↦ ?_
      have hint_Q := (integral_le_possibilityChoquet hπ hQ hf_meas hf_nonneg hfin).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Q (ae_of_all _ hf_nonneg)]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd (mem_image_of_mem _ hQ))
    have hE_le : ENNReal.ofReal (possibilityChoquet π f) ≤ ENNReal.ofReal (sSup S) := by
      calc ENNReal.ofReal (possibilityChoquet π f)
          = possibilityChoquetE π (fun θ ↦ ENNReal.ofReal (f θ)) :=
            ofReal_possibilityChoquet_eq_E hf_nonneg hfin
        _ = ⨆ (Q : Measure Θ) (_ : Q ∈ possibilityCredalSet π),
              ∫⁻ θ, ENNReal.ofReal (f θ) ∂Q :=
            possibilityChoquetE_eq_iSup_lintegral hπ_meas hπ hsup
              (ENNReal.measurable_ofReal.comp hf_meas)
        _ ≤ ENNReal.ofReal (sSup S) := hsup_le
    exact (ENNReal.ofReal_le_ofReal_iff hsSup_nonneg).mp hE_le
  · rintro _ ⟨Q, hQ, rfl⟩
    exact (integral_le_possibilityChoquet hπ hQ hf_meas hf_nonneg hfin).2

end ChoquetEnvelope

end PaperLib.ProbabilityTheory
