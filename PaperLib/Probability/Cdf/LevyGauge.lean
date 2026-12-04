module

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Cdf.LevyDistance
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim

/-!
# Extended-Real Quantiles, Lévy Gauge, and Squared-CDF Bounds

This module develops extended-real generalized inverse quantiles `ProbabilityTheory.erQuantile`,
the Lévy gauge `ProbabilityTheory.levyGauge` at horizontal tolerance `δ ≥ 0`, its metric-like
properties and exact bridge to `ProbabilityTheory.levyDist`, the quantile perturbation inequality
`ProbabilityTheory.erQuantile_comp_le_levyGauge`, $L^2$-to-Lévy-gauge integral bounds, and expected
integrated indicator-difference bounds on Borel sets.

## Main declarations

* `ProbabilityTheory.erQuantile`: extended-real lower quantile `inf {x ∈ ℝ | α ≤ F x}` in
  `EReal` for all `α ∈ ℝ`, bridged to `ProbabilityTheory.genInvCdf` and `Measure.quantile`.
* `ProbabilityTheory.erQuantile_le_coe_iff`, `ProbabilityTheory.coe_lt_erQuantile_iff`,
  `ProbabilityTheory.leftLim_apply_erQuantile_le`, `ProbabilityTheory.le_apply_erQuantile`:
  unconditional Galois connection and left-limit bracket for cumulative distribution functions.
* `ProbabilityTheory.levyGauge`: horizontal-tolerance Lévy gauge `L_δ(F, G)` on `ℝ → ℝ`, with
  infimum attainment, symmetry, antitonicity, right-continuity, supremum form, triangle inequality,
  bridge to `ProbabilityTheory.levyDist`, and positive scaling invariance.
* `ProbabilityTheory.erQuantile_comp_le_levyGauge`: two-sided quantile perturbation inequality in
  `EReal` valid for all `α ∈ ℝ` and `δ ≥ 0`.
* `ProbabilityTheory.levyGauge_sq_le_div_lintegral`,
  `ProbabilityTheory.levyGauge_sq_le_div_integral`,
  `ProbabilityTheory.levyGauge_le_add_sqrt_setIntegral`: global and localized $L^2$-to-Lévy-gauge
  bounds.
* `ProbabilityTheory.lintegral_abs_indicator_le_min`,
  `ProbabilityTheory.setIntegral_integral_abs_indicator_le_min`,
  `ProbabilityTheory.integral_integral_abs_indicator_eq`: expected integrated indicator-difference
  lemmas (extended nonnegative, finite-Lebesgue-set Bochner, and global $L^1$ forms).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Extended-real lower quantiles -/

section ERQuantile

/-- Extended-real lower quantile `inf {x ∈ ℝ | α ≤ F x}` in `EReal`, returning `⊤` when the
superlevel set is empty and `⊥` when it is nonempty and unbounded below. -/
def erQuantile (F : ℝ → ℝ) (α : ℝ) : EReal :=
  sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | α ≤ F x})

/-- Definitional unfolding of `ProbabilityTheory.erQuantile`. -/
theorem erQuantile_def (F : ℝ → ℝ) (α : ℝ) :
    erQuantile F α = sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | α ≤ F x}) := by
  rw [erQuantile]

private lemma ereal_sInf_image_coe_eq_bot_of_not_bddBelow {S : Set ℝ}
    (hbdd : ¬ BddBelow S) :
    sInf ((fun x : ℝ ↦ (x : EReal)) '' S) = ⊥ := by
  refine eq_bot_iff.mpr (le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_)
  induction y using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe r =>
    exfalso
    have hnot : ∃ x ∈ S, x < r := by
      by_contra! hall
      exact hbdd ⟨r, hall⟩
    obtain ⟨x, hx, hxr⟩ := hnot
    have hle : sInf ((fun z : ℝ ↦ (z : EReal)) '' S) ≤ (x : EReal) :=
      sInf_le ⟨x, hx, rfl⟩
    exact absurd (hle.trans_lt (EReal.coe_lt_coe_iff.mpr hxr)) hy.not_gt

private lemma ereal_sInf_image_coe_eq_coe {S : Set ℝ}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    sInf ((fun x : ℝ ↦ (x : EReal)) '' S) = ((sInf S : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
    induction z using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hz (not_lt_of_ge le_top)
    | coe r =>
      refine EReal.coe_le_coe (le_csInf hne fun x hx ↦ ?_)
      have hle : (r : EReal) ≤ (x : EReal) := hz.le.trans (sInf_le ⟨x, hx, rfl⟩)
      exact EReal.coe_le_coe_iff.mp hle
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe (csInf_le hbdd hx)

/-- At nonpositive levels `α ≤ 0`, `erQuantile F α = ⊥` for every cumulative distribution
function `F`. -/
@[simp]
theorem erQuantile_of_nonpos {F : ℝ → ℝ} (hF : IsCdf F) {α : ℝ} (hα : α ≤ 0) :
    erQuantile F α = ⊥ := by
  rw [erQuantile_def]
  have huniv : {x : ℝ | α ≤ F x} = univ := eq_univ_of_forall fun x ↦ hα.trans (hF.nonneg x)
  rw [huniv]
  exact ereal_sInf_image_coe_eq_bot_of_not_bddBelow not_bddBelow_univ

/-- Above level `1`, `erQuantile F α = ⊤` for every cumulative distribution function `F`. -/
@[simp]
theorem erQuantile_of_one_lt {F : ℝ → ℝ} (hF : IsCdf F) {α : ℝ} (hα : 1 < α) :
    erQuantile F α = ⊤ := by
  rw [erQuantile_def]
  have hempty : {x : ℝ | α ≤ F x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ not_le_of_gt hα (hx.trans (hF.le_one x))
  rw [hempty, image_empty, sInf_empty]

/-- On interior levels `0 < α < 1`, `erQuantile F α` equals `(genInvCdf F α : EReal)`. -/
theorem erQuantile_eq_coe_genInvCdf {F : ℝ → ℝ} (hF : IsCdf F) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    erQuantile F α = (genInvCdf F α : EReal) := by
  rw [erQuantile_def, genInvCdf_apply]
  exact ereal_sInf_image_coe_eq_coe (hF.nonempty_setOf_le h1) (hF.bddBelow_setOf_le h0)

/-- When `{x : ℝ | α ≤ F x}` is nonempty and `0 < α`, `erQuantile F α = (genInvCdf F α : EReal)`.
-/
theorem erQuantile_eq_coe_genInvCdf_of_nonempty {F : ℝ → ℝ} (hF : IsCdf F) {α : ℝ}
    (h0 : 0 < α) (hne : {x : ℝ | α ≤ F x}.Nonempty) :
    erQuantile F α = (genInvCdf F α : EReal) := by
  rw [erQuantile_def, genInvCdf_apply]
  exact ereal_sInf_image_coe_eq_coe hne (hF.bddBelow_setOf_le h0)

/-- When `{x : ℝ | α ≤ F x} = ∅`, `erQuantile F α = ⊤`. -/
theorem erQuantile_eq_top_of_empty (F : ℝ → ℝ) {α : ℝ} (he : {x : ℝ | α ≤ F x} = ∅) :
    erQuantile F α = ⊤ := by
  rw [erQuantile_def, he, image_empty, sInf_empty]

/-- For a Borel measure `μ` on `ℝ` and interior level `α ∈ (0, 1)`, `erQuantile (cdf μ) α` equals
`(μ.quantile α : EReal)`. -/
theorem erQuantile_cdf (μ : Measure ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    erQuantile (cdf μ) α = (μ.quantile α : EReal) := by
  rw [erQuantile_eq_coe_genInvCdf (isCdf_cdf μ) h0 h1, genInvCdf_cdf]

/-- **Unconditional Galois connection for `erQuantile`**: for every cumulative distribution
function `F`, every `α : ℝ`, and every `x : ℝ`, `erQuantile F α ≤ (x : EReal) ↔ α ≤ F x`. -/
theorem erQuantile_le_coe_iff {F : ℝ → ℝ} (hF : IsCdf F) (α x : ℝ) :
    erQuantile F α ≤ (x : EReal) ↔ α ≤ F x := by
  rcases le_or_gt α 0 with h0 | h0
  · rw [erQuantile_of_nonpos hF h0]
    exact iff_of_true bot_le (h0.trans (hF.nonneg x))
  · rcases lt_or_ge α 1 with h1 | h1
    · rw [erQuantile_eq_coe_genInvCdf hF h0 h1, EReal.coe_le_coe_iff, hF.genInvCdf_le_iff h0 h1]
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · by_cases hne : {y : ℝ | (1 : ℝ) ≤ F y}.Nonempty
        · rw [erQuantile_eq_coe_genInvCdf_of_nonempty hF zero_lt_one hne, EReal.coe_le_coe_iff]
          constructor
          · intro hx
            have hs : 1 ≤ F (genInvCdf F 1) := by
              have key : ∀ r : ℝ, genInvCdf F 1 < r → (1 : ℝ) ≤ F r := by
                intro r hr
                rw [genInvCdf_apply] at hr
                obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hne hr
                exact hy.trans (hF.monotone hyr.le)
              have hrc : ContinuousWithinAt F (Ioi (genInvCdf F 1)) (genInvCdf F 1) :=
                continuousWithinAt_Ioi_iff_Ici.mpr (hF.continuousWithinAt_Ici _)
              obtain ⟨s, _, hsgt, hslim⟩ := exists_seq_strictAnti_tendsto (genInvCdf F 1)
              have hnhds : Tendsto s atTop (𝓝[>] (genInvCdf F 1)) :=
                tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hslim
                  (Eventually.of_forall hsgt)
              have hlim : Tendsto (fun n : ℕ ↦ F (s n)) atTop (𝓝 (F (genInvCdf F 1))) :=
                hrc.tendsto.comp hnhds
              exact ge_of_tendsto' hlim fun n ↦ key (s n) (hsgt n)
            exact hs.trans (hF.monotone hx)
          · intro hx
            exact hF.genInvCdf_le_of_le zero_lt_one hx
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [erQuantile_eq_top_of_empty F hne]
          refine iff_of_false (not_le_of_gt (EReal.coe_lt_top x)) fun hx ↦ ?_
          have hmem : x ∈ ({y : ℝ | (1 : ℝ) ≤ F y} : Set ℝ) := hx
          rw [hne] at hmem
          exact hmem
      · rw [erQuantile_of_one_lt hF h1']
        exact iff_of_false (not_le_of_gt (EReal.coe_lt_top x))
          (not_le_of_gt ((hF.le_one x).trans_lt h1'))

/-- Strict dual of the unconditional Galois connection:
`(x : EReal) < erQuantile F α ↔ F x < α`. -/
theorem coe_lt_erQuantile_iff {F : ℝ → ℝ} (hF : IsCdf F) (α x : ℝ) :
    (x : EReal) < erQuantile F α ↔ F x < α := by
  simpa only [not_le] using (erQuantile_le_coe_iff hF α x).not

/-- `erQuantile F` is monotone nondecreasing in `α : ℝ`. -/
theorem monotone_erQuantile (F : ℝ → ℝ) : Monotone (erQuantile F) := by
  intro α₁ α₂ hα
  rw [erQuantile_def, erQuantile_def]
  exact sInf_le_sInf (image_mono fun _ hx ↦ hα.trans hx)

/-- Right-continuous superlevel bound at any finite quantile `erQuantile F α = (q : EReal)`:
`α ≤ F q`. -/
theorem le_apply_erQuantile {F : ℝ → ℝ} (hF : IsCdf F) {α q : ℝ}
    (hq : erQuantile F α = (q : EReal)) : α ≤ F q :=
  (erQuantile_le_coe_iff hF α q).mp hq.le

/-- Left-limit lower bound at any finite quantile `erQuantile F α = (q : EReal)`:
`leftLim F q ≤ α`. -/
theorem leftLim_apply_erQuantile_le {F : ℝ → ℝ} (hF : IsCdf F) {α q : ℝ}
    (hq : erQuantile F α = (q : EReal)) : Function.leftLim F q ≤ α := by
  refine le_of_tendsto (hF.monotone.tendsto_leftLim q)
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  have hlt : (y : EReal) < erQuantile F α := by rw [hq]; exact EReal.coe_lt_coe_iff.mpr hy
  exact ((coe_lt_erQuantile_iff hF α y).mp hlt).le

end ERQuantile

/-! ### The Lévy gauge and its basic properties -/

section LevyGauge

/-- The Lévy gauge `L_δ(F, G)` at horizontal tolerance `δ` between `F, G : ℝ → ℝ`:
`inf {ε ≥ 0 | ∀ t, F (t - δ) - ε ≤ G t ∧ G t ≤ F (t + δ) + ε}`. -/
def levyGauge (F G : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∀ t : ℝ, F (t - δ) - ε ≤ G t ∧ G t ≤ F (t + δ) + ε}

/-- Definitional unfolding of `ProbabilityTheory.levyGauge`. -/
theorem levyGauge_def (F G : ℝ → ℝ) (δ : ℝ) :
    levyGauge F G δ =
      sInf {ε : ℝ | 0 ≤ ε ∧ ∀ t : ℝ, F (t - δ) - ε ≤ G t ∧ G t ≤ F (t + δ) + ε} := by
  rw [levyGauge]

private def levyGaugeSet (F G : ℝ → ℝ) (δ : ℝ) : Set ℝ :=
  {ε : ℝ | 0 ≤ ε ∧ ∀ t : ℝ, F (t - δ) - ε ≤ G t ∧ G t ≤ F (t + δ) + ε}

private lemma levyGauge_eq_sInf (F G : ℝ → ℝ) (δ : ℝ) :
    levyGauge F G δ = sInf (levyGaugeSet F G δ) := rfl

private lemma bddBelow_levyGaugeSet (F G : ℝ → ℝ) (δ : ℝ) : BddBelow (levyGaugeSet F G δ) :=
  ⟨0, fun _ hε ↦ hε.1⟩

private lemma one_mem_levyGaugeSet {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) (δ : ℝ) :
    (1 : ℝ) ∈ levyGaugeSet F G δ := by
  refine ⟨zero_le_one, fun t ↦ ⟨?_, ?_⟩⟩
  · linarith [hF.le_one (t - δ), hG.nonneg t]
  · linarith [hG.le_one t, hF.nonneg (t + δ)]

private lemma mem_levyGaugeSet_of_le {F G : ℝ → ℝ} {δ ε₁ ε₂ : ℝ}
    (h : ε₁ ∈ levyGaugeSet F G δ) (hle : ε₁ ≤ ε₂) : ε₂ ∈ levyGaugeSet F G δ :=
  ⟨h.1.trans hle, fun t ↦ ⟨by linarith [(h.2 t).1], by linarith [(h.2 t).2]⟩⟩

private lemma mem_levyGaugeSet_symm {F G : ℝ → ℝ} {δ ε : ℝ} (h : ε ∈ levyGaugeSet F G δ) :
    ε ∈ levyGaugeSet G F δ := by
  refine ⟨h.1, fun t ↦ ⟨?_, ?_⟩⟩
  · have h1 := (h.2 (t - δ)).2
    have heq : t - δ + δ = t := by ring
    rw [heq] at h1
    linarith
  · have h2 := (h.2 (t + δ)).1
    have heq : t + δ - δ = t := by ring
    rw [heq] at h2
    linarith

/-- Nonnegativity of `ProbabilityTheory.levyGauge`. -/
theorem levyGauge_nonneg (F G : ℝ → ℝ) (δ : ℝ) : 0 ≤ levyGauge F G δ := by
  rw [levyGauge_eq_sInf]
  exact Real.sInf_nonneg fun _ hε ↦ hε.1

/-- For cumulative distribution functions `F, G`, `levyGauge F G δ ≤ 1`. -/
theorem levyGauge_le_one {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) (δ : ℝ) :
    levyGauge F G δ ≤ 1 :=
  csInf_le (bddBelow_levyGaugeSet F G δ) (one_mem_levyGaugeSet hF hG δ)

/-- Upper bound criterion for `levyGauge`. -/
theorem levyGauge_le_of_forall {F G : ℝ → ℝ} {δ ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t : ℝ, F (t - δ) - ε ≤ G t ∧ G t ≤ F (t + δ) + ε) :
    levyGauge F G δ ≤ ε :=
  csInf_le (bddBelow_levyGaugeSet F G δ) ⟨hε, h⟩

/-- Reflexivity: `levyGauge F F δ = 0` for `F` monotone and `δ ≥ 0`. -/
@[simp]
theorem levyGauge_self {F : ℝ → ℝ} (hF : Monotone F) {δ : ℝ} (hδ : 0 ≤ δ) :
    levyGauge F F δ = 0 := by
  refine le_antisymm ?_ (levyGauge_nonneg F F δ)
  refine levyGauge_le_of_forall le_rfl fun t ↦ ?_
  simp only [sub_zero, add_zero]
  exact ⟨hF (by linarith), hF (by linarith)⟩

/-- Symmetry: `levyGauge F G δ = levyGauge G F δ`. -/
theorem levyGauge_symm (F G : ℝ → ℝ) (δ : ℝ) :
    levyGauge F G δ = levyGauge G F δ := by
  rw [levyGauge_eq_sInf, levyGauge_eq_sInf]
  congr 1
  ext ε
  exact ⟨mem_levyGaugeSet_symm, mem_levyGaugeSet_symm⟩

/-- Attainment of the Lévy gauge infimum: for cumulative distribution functions `F, G`, the
shifted inequalities hold at `ε = levyGauge F G δ`. -/
theorem forall_le_add_levyGauge {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) (δ t : ℝ) :
    F (t - δ) - levyGauge F G δ ≤ G t ∧ G t ≤ F (t + δ) + levyGauge F G δ := by
  have hne : (levyGaugeSet F G δ).Nonempty := ⟨1, one_mem_levyGaugeSet hF hG δ⟩
  have h_le : ∀ η : ℝ, levyGauge F G δ < η →
      F (t - δ) - η ≤ G t ∧ G t ≤ F (t + δ) + η := by
    intro η hη
    obtain ⟨ε, hε, hεη⟩ := (csInf_lt_iff (bddBelow_levyGaugeSet F G δ) hne).mp hη
    exact (mem_levyGaugeSet_of_le hε hεη.le).2 t
  constructor
  · refine le_of_forall_pos_le_add fun r hr ↦ ?_
    have h1 := (h_le (levyGauge F G δ + r) (by linarith)).1
    linarith
  · refine le_of_forall_pos_le_add fun r hr ↦ ?_
    have h2 := (h_le (levyGauge F G δ + r) (by linarith)).2
    linarith

/-- Characterization of `levyGauge F G δ ≤ ε` for `0 ≤ ε`. -/
theorem levyGauge_le_iff {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) (δ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    levyGauge F G δ ≤ ε ↔ ∀ t : ℝ, F (t - δ) - ε ≤ G t ∧ G t ≤ F (t + δ) + ε := by
  refine ⟨fun hle t ↦ ?_, levyGauge_le_of_forall hε⟩
  have h := forall_le_add_levyGauge hF hG δ t
  exact ⟨by linarith, by linarith⟩

/-- Antitonicity in the horizontal tolerance `δ` for cumulative distribution functions. -/
theorem antitone_levyGauge {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) :
    Antitone (levyGauge F G) := by
  intro δ₁ δ₂ hδ
  refine (levyGauge_le_iff hF hG δ₂ (levyGauge_nonneg F G δ₁)).mpr fun t ↦ ?_
  have h := forall_le_add_levyGauge hF hG δ₁ t
  have h1 : F (t - δ₂) ≤ F (t - δ₁) := hF.monotone (by linarith)
  have h2 : F (t + δ₁) ≤ F (t + δ₂) := hF.monotone (by linarith)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Right-continuity of `δ ↦ levyGauge F G δ` for cumulative distribution functions. -/
theorem continuousWithinAt_levyGauge_Ici {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) (δ : ℝ) :
    ContinuousWithinAt (levyGauge F G) (Ici δ) δ := by
  have hanti : Antitone (levyGauge F G) := antitone_levyGauge hF hG
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let L₀ : ℝ := sSup ((levyGauge F G) '' Ioi δ)
  have hne_s : ((levyGauge F G) '' Ioi δ).Nonempty := ⟨levyGauge F G (δ + 1), δ + 1, by simp, rfl⟩
  have hbdd_s : BddAbove ((levyGauge F G) '' Ioi δ) :=
    ⟨levyGauge F G δ, by rintro _ ⟨d, hd, rfl⟩; exact hanti (le_of_lt hd)⟩
  have hL₀_nonneg : 0 ≤ L₀ :=
    (levyGauge_nonneg F G (δ + 1)).trans (le_csSup hbdd_s ⟨δ + 1, by simp, rfl⟩)
  have hL₀_ge : levyGauge F G δ ≤ L₀ := by
    refine (levyGauge_le_iff hF hG δ hL₀_nonneg).mpr fun t ↦ ?_
    have hright_F (s : ℝ) : G s ≤ F (s + δ) + L₀ := by
      have htend : Tendsto (fun h : ℕ ↦ F (s + δ + ((h : ℝ) + 1)⁻¹) + L₀) atTop
          (𝓝 (F (s + δ) + L₀)) := by
        have harg : Tendsto (fun h : ℕ ↦ s + δ + ((h : ℝ) + 1)⁻¹) atTop (𝓝[≥] (s + δ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : Tendsto (fun h : ℕ ↦ ((h : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using (tendsto_const_nhds (x := s + δ)).add h0
          · exact Eventually.of_forall fun h ↦ by
              change s + δ ≤ s + δ + ((h : ℝ) + 1)⁻¹
              linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (h : ℝ) + 1)]
        exact ((hF.continuousWithinAt_Ici (s + δ)).tendsto.comp harg).add tendsto_const_nhds
      refine ge_of_tendsto htend (Eventually.of_forall fun h ↦ ?_)
      have hpos : (0 : ℝ) < ((h : ℝ) + 1)⁻¹ := by positivity
      have hd : δ < δ + ((h : ℝ) + 1)⁻¹ := by linarith
      have hLh := (forall_le_add_levyGauge hF hG (δ + ((h : ℝ) + 1)⁻¹) s).2
      have hleL : levyGauge F G (δ + ((h : ℝ) + 1)⁻¹) ≤ L₀ :=
        le_csSup hbdd_s ⟨δ + ((h : ℝ) + 1)⁻¹, hd, rfl⟩
      rw [show s + δ + ((h : ℝ) + 1)⁻¹ = s + (δ + ((h : ℝ) + 1)⁻¹) by ring]
      linarith
    have hright_G (s : ℝ) : F s ≤ G (s + δ) + L₀ := by
      have htend : Tendsto (fun h : ℕ ↦ G (s + δ + ((h : ℝ) + 1)⁻¹) + L₀) atTop
          (𝓝 (G (s + δ) + L₀)) := by
        have harg : Tendsto (fun h : ℕ ↦ s + δ + ((h : ℝ) + 1)⁻¹) atTop (𝓝[≥] (s + δ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : Tendsto (fun h : ℕ ↦ ((h : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using (tendsto_const_nhds (x := s + δ)).add h0
          · exact Eventually.of_forall fun h ↦ by
              change s + δ ≤ s + δ + ((h : ℝ) + 1)⁻¹
              linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (h : ℝ) + 1)]
        exact ((hG.continuousWithinAt_Ici (s + δ)).tendsto.comp harg).add tendsto_const_nhds
      refine ge_of_tendsto htend (Eventually.of_forall fun h ↦ ?_)
      have hpos : (0 : ℝ) < ((h : ℝ) + 1)⁻¹ := by positivity
      have hd : δ < δ + ((h : ℝ) + 1)⁻¹ := by linarith
      have hLh := (forall_le_add_levyGauge hG hF (δ + ((h : ℝ) + 1)⁻¹) s).2
      rw [levyGauge_symm G F] at hLh
      have hleL : levyGauge F G (δ + ((h : ℝ) + 1)⁻¹) ≤ L₀ :=
        le_csSup hbdd_s ⟨δ + ((h : ℝ) + 1)⁻¹, hd, rfl⟩
      rw [show s + δ + ((h : ℝ) + 1)⁻¹ = s + (δ + ((h : ℝ) + 1)⁻¹) by ring]
      linarith
    have hleft := hright_G (t - δ)
    rw [sub_add_cancel] at hleft
    exact ⟨by linarith, hright_F t⟩
  have hL₀_eq : L₀ = levyGauge F G δ :=
    le_antisymm (csSup_le hne_s (by rintro _ ⟨d, hd, rfl⟩; exact hanti hd.le)) hL₀_ge
  have hlt : levyGauge F G δ - ε < L₀ := by linarith
  obtain ⟨y, ⟨d, hd, rfl⟩, hyd⟩ := exists_lt_of_lt_csSup hne_s hlt
  refine ⟨d - δ, sub_pos.mpr hd, fun d' hd'_mem hd'_dist ↦ ?_⟩
  rw [mem_Ici] at hd'_mem
  rw [Real.dist_eq, abs_sub_comm] at hd'_dist
  have hd'_lt : d' < d := by linarith [(abs_lt.mp hd'_dist).1]
  have h1 : levyGauge F G d' ≤ levyGauge F G δ := hanti hd'_mem
  have h2 : levyGauge F G d ≤ levyGauge F G d' := hanti hd'_lt.le
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Supremum representation of `levyGauge F G δ` for cumulative distribution functions:
`levyGauge F G δ = sSup (Set.range fun t ↦ max (F t - G (t + δ)) (G t - F (t + δ)))`. -/
theorem levyGauge_eq_sSup {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) (δ : ℝ) :
    levyGauge F G δ = sSup (Set.range fun t : ℝ ↦ max (F t - G (t + δ)) (G t - F (t + δ))) := by
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ max (F t - G (t + δ)) (G t - F (t + δ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact max_le (by linarith [hF.le_one t, hG.nonneg (t + δ)])
      (by linarith [hG.le_one t, hF.nonneg (t + δ)])
  refine le_antisymm ?_ ?_
  · refine levyGauge_le_of_forall ?_ fun t ↦ ⟨?_, ?_⟩
    · have h0 : (0 : ℝ) ≤ sSup (Set.range fun u : ℝ ↦ max (F u - G (u + δ)) (G u - F (u + δ))) := by
        have htF : Tendsto (fun u : ℝ ↦ F u - G (u + δ)) atTop (𝓝 0) := by
          simpa using hF.tendsto_atTop.sub
            (hG.tendsto_atTop.comp (tendsto_atTop_add_const_right atTop δ tendsto_id))
        refine le_of_tendsto htF (Eventually.of_forall fun u ↦ ?_)
        exact (le_max_left _ _).trans (le_csSup hbdd ⟨u, rfl⟩)
      exact h0
    · have hle := (le_max_left (F (t - δ) - G (t - δ + δ)) _).trans (le_csSup hbdd ⟨t - δ, rfl⟩)
      rw [sub_add_cancel] at hle
      linarith
    · have hle := (le_max_right (F t - G (t + δ)) _).trans (le_csSup hbdd ⟨t, rfl⟩)
      linarith
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    have h1 := (forall_le_add_levyGauge hF hG δ (t + δ)).1
    rw [add_sub_cancel_right] at h1
    have h2 := (forall_le_add_levyGauge hF hG δ t).2
    exact max_le (by linarith) (by linarith)

/-- At `δ = 0`, `levyGauge F G 0` is the Kolmogorov uniform distance
`sSup (Set.range fun t ↦ |F t - G t|)`. -/
theorem levyGauge_zero {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) :
    levyGauge F G 0 = sSup (Set.range fun t : ℝ ↦ |F t - G t|) := by
  rw [levyGauge_eq_sSup hF hG 0]
  congr 1
  ext t
  simp [add_zero, abs_eq_max_neg]

/-- Triangle inequality for the Lévy gauge:
`levyGauge F H (δ + η) ≤ levyGauge F G δ + levyGauge G H η`. -/
theorem levyGauge_triangle {F G H : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) (hH : IsCdf H)
    (δ η : ℝ) :
    levyGauge F H (δ + η) ≤ levyGauge F G δ + levyGauge G H η := by
  refine levyGauge_le_of_forall (add_nonneg (levyGauge_nonneg F G δ) (levyGauge_nonneg G H η))
    fun t ↦ ⟨?_, ?_⟩
  · have h1 := (forall_le_add_levyGauge hF hG δ (t - η)).1
    have h2 := (forall_le_add_levyGauge hG hH η t).1
    rw [show t - (δ + η) = t - η - δ by ring]
    linarith
  · have h1 := (forall_le_add_levyGauge hG hH η t).2
    have h2 := (forall_le_add_levyGauge hF hG δ (t + η)).2
    rw [show t + (δ + η) = t + η + δ by ring]
    linarith

/-- Lower comparison with the Lévy distance:
`min δ (levyGauge (cdf μ) (cdf ν) δ) ≤ levyDist μ ν`. -/
theorem min_levyGauge_le_levyDist (μ ν : Measure ℝ) (δ : ℝ) :
    min δ (levyGauge (cdf μ) (cdf ν) δ) ≤ levyDist μ ν := by
  by_contra! hlt
  have h1 : levyDist μ ν < δ := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : levyDist μ ν < levyGauge (cdf μ) (cdf ν) δ := lt_of_lt_of_le hlt (min_le_right _ _)
  have hle : levyGauge (cdf μ) (cdf ν) δ ≤ levyDist μ ν := by
    refine levyGauge_le_of_forall (levyDist_nonneg μ ν) fun t ↦ ?_
    have hc := forall_cdf_levyDist μ ν t
    have hmono := (isCdf_cdf μ).monotone
    exact ⟨by linarith [hmono (by linarith : t - δ ≤ t - levyDist μ ν)],
           by linarith [hmono (by linarith : t + levyDist μ ν ≤ t + δ)]⟩
  linarith

/-- Upper comparison with the Lévy distance:
`levyDist μ ν ≤ max δ (levyGauge (cdf μ) (cdf ν) δ)`. -/
theorem levyDist_le_max_levyGauge (μ ν : Measure ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    levyDist μ ν ≤ max δ (levyGauge (cdf μ) (cdf ν) δ) := by
  set M := max δ (levyGauge (cdf μ) (cdf ν) δ)
  refine levyDist_le_of_forall_cdf_nonneg (le_max_of_le_left hδ) fun t ↦ ?_
  have hg := forall_le_add_levyGauge (isCdf_cdf μ) (isCdf_cdf ν) δ t
  have hmono := (isCdf_cdf μ).monotone
  have hdM : δ ≤ M := le_max_left _ _
  have hlgM : levyGauge (cdf μ) (cdf ν) δ ≤ M := le_max_right _ _
  exact ⟨by linarith [hmono (by linarith : t - M ≤ t - δ)],
         by linarith [hmono (by linarith : t + δ ≤ t + M)]⟩

/-- Positive scaling invariance of `levyGauge`: for `c > 0`,
`levyGauge F G δ = levyGauge (fun t ↦ F (c * t)) (fun t ↦ G (c * t)) (δ / c)`. -/
theorem levyGauge_comp_mul (F G : ℝ → ℝ) (δ : ℝ) {c : ℝ} (hc : 0 < c) :
    levyGauge F G δ = levyGauge (fun t ↦ F (c * t)) (fun t ↦ G (c * t)) (δ / c) := by
  rw [levyGauge_eq_sInf, levyGauge_eq_sInf]
  congr 1
  ext ε
  simp only [levyGaugeSet, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h u ↦ ?_, fun h t ↦ ?_⟩
  · have hcu := h (c * u)
    have hm1 : c * (u - δ / c) = c * u - δ := by field_simp [hc.ne']
    have hm2 : c * (u + δ / c) = c * u + δ := by field_simp [hc.ne']
    rwa [hm1, hm2]
  · have htc := h (t / c)
    have hm1 : c * (t / c - δ / c) = t - δ := by field_simp [hc.ne']
    have hm2 : c * (t / c + δ / c) = t + δ := by field_simp [hc.ne']
    have hm0 : c * (t / c) = t := by field_simp [hc.ne']
    rwa [hm1, hm2, hm0] at htc

end LevyGauge

/-! ### Quantile perturbation inequality -/

section QuantilePerturbation

private lemma ereal_le_add_coe_iff {a b : EReal} {r : ℝ} :
    a ≤ b + (r : EReal) ↔ ∀ x : ℝ, b ≤ (x : EReal) → a ≤ ((x + r : ℝ) : EReal) := by
  constructor
  · intro h x hx
    have hxr : b + (r : EReal) ≤ ((x + r : ℝ) : EReal) := by
      rw [EReal.coe_add, add_comm b (r : EReal), add_comm (x : EReal) (r : EReal)]
      exact add_le_add_right hx (r : EReal)
    exact h.trans hxr
  · intro h
    induction b using EReal.rec with
    | bot =>
      rw [EReal.bot_add]
      induction a using EReal.rec with
      | bot => exact le_rfl
      | top => exact absurd (h 0 bot_le) (not_le_of_gt (EReal.coe_lt_top _))
      | coe c =>
        have hlt := EReal.coe_le_coe_iff.mp (h (c - 1 - r) bot_le)
        linarith
    | top =>
      rw [EReal.top_add_coe]
      exact le_top
    | coe s =>
      rw [← EReal.coe_add]
      exact h s le_rfl

/-- Lower quantile perturbation inequality:
`erQuantile F (α - levyGauge F G δ) - (δ : EReal) ≤ erQuantile G α`. -/
theorem erQuantile_sub_le_erQuantile {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    (δ α : ℝ) :
    erQuantile F (α - levyGauge F G δ) - (δ : EReal) ≤ erQuantile G α := by
  have hshift : erQuantile F (α - levyGauge F G δ) ≤ erQuantile G α + (δ : EReal) := by
    rw [ereal_le_add_coe_iff]
    intro x hx
    rw [erQuantile_le_coe_iff hF]
    have hGx : α ≤ G x := (erQuantile_le_coe_iff hG α x).mp hx
    have hFG := (forall_le_add_levyGauge hF hG δ x).2
    linarith
  exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot δ))
    (Or.inl (EReal.coe_ne_top δ))).mpr hshift

/-- Upper quantile perturbation inequality:
`erQuantile G α ≤ erQuantile F (α + levyGauge F G δ) + (δ : EReal)`. -/
theorem erQuantile_le_erQuantile_add {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    (δ α : ℝ) :
    erQuantile G α ≤ erQuantile F (α + levyGauge F G δ) + (δ : EReal) := by
  rw [ereal_le_add_coe_iff]
  intro x hx
  rw [erQuantile_le_coe_iff hG]
  have hFx : α + levyGauge F G δ ≤ F x := (erQuantile_le_coe_iff hF _ x).mp hx
  have hGF := (forall_le_add_levyGauge hF hG δ (x + δ)).1
  rw [add_sub_cancel_right] at hGF
  linarith

/-- Two-sided quantile perturbation inequality for `erQuantile` and `levyGauge`, valid for all
`α : ℝ` and `δ : ℝ`:
`erQuantile F (α - levyGauge F G δ) - δ ≤ erQuantile G α ≤ erQuantile F (α + levyGauge F G δ) + δ`.
-/
theorem erQuantile_comp_le_levyGauge {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    (δ α : ℝ) :
    erQuantile F (α - levyGauge F G δ) - (δ : EReal) ≤ erQuantile G α ∧
      erQuantile G α ≤ erQuantile F (α + levyGauge F G δ) + (δ : EReal) :=
  ⟨erQuantile_sub_le_erQuantile hF hG δ α, erQuantile_le_erQuantile_add hF hG δ α⟩

end QuantilePerturbation

/-! ### $L^2$-to-Lévy-gauge bounds and expected integrated indicator differences -/

section L2AndIndicatorBounds

private lemma aemeasurable_isCdf_sub_sq {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) :
    AEMeasurable (fun x : ℝ ↦ (F x - G x) ^ 2) volume :=
  ((hF.monotone.measurable.sub hG.monotone.measurable).pow_const 2).aemeasurable

/-- Global extended-nonnegative $L^2$ bound for the Lévy gauge: for any cumulative distribution
functions `F, G` and `δ > 0`,
`ENNReal.ofReal (levyGauge F G δ ^ 2) ≤`
`  ENNReal.ofReal δ⁻¹ * ∫⁻ x, ENNReal.ofReal ((F x - G x) ^ 2)`.
-/
theorem levyGauge_sq_le_div_lintegral {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (levyGauge F G δ ^ 2) ≤
      ENNReal.ofReal δ⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal ((F x - G x) ^ 2) := by
  by_contra! hlt
  set I := ∫⁻ x : ℝ, ENNReal.ofReal ((F x - G x) ^ 2)
  have hI_lt : ENNReal.ofReal δ⁻¹ * I < ENNReal.ofReal (levyGauge F G δ ^ 2) := hlt
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hδ)).ne'] at hI_lt
    exact not_top_lt hI_lt
  set R : ℝ := Real.sqrt (δ⁻¹ * I.toReal)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : ENNReal.ofReal (R ^ 2) = ENNReal.ofReal δ⁻¹ * I := by
    rw [Real.sq_sqrt (mul_nonneg (inv_pos.mpr hδ).le ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (inv_pos.mpr hδ).le, ENNReal.ofReal_toReal hI_ne_top]
  have hR_lt : R < levyGauge F G δ := by
    by_contra! hle
    have hsq := pow_le_pow_left₀ (levyGauge_nonneg F G δ) hle 2
    have hof := ENNReal.ofReal_le_ofReal hsq
    rw [hR_sq] at hof
    exact absurd hof hI_lt.not_ge
  rw [levyGauge_eq_sSup hF hG δ] at hR_lt
  obtain ⟨_, ⟨t, rfl⟩, hmax⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hR_lt
  have key (A B : ℝ → ℝ) (hA : IsCdf A) (hB : IsCdf B)
      (hAB : R < A t - B (t + δ))
      (hIeq : ∫⁻ x : ℝ, ENNReal.ofReal ((A x - B x) ^ 2) = I) : False := by
    set gap := A t - B (t + δ)
    have hgap_pos : R < gap := hAB
    have hmono : ∫⁻ x in Set.Icc t (t + δ), ENNReal.ofReal (gap ^ 2) ≤
        ∫⁻ x : ℝ, ENNReal.ofReal ((A x - B x) ^ 2) := by
      refine le_trans ?_ (setLIntegral_le_lintegral (Set.Icc t (t + δ))
        fun x ↦ ENNReal.ofReal ((A x - B x) ^ 2))
      refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
      have hAx : A t ≤ A x := hA.monotone hx.1
      have hBx : B x ≤ B (t + δ) := hB.monotone hx.2
      have hdiff : gap ≤ A x - B x := by dsimp [gap]; linarith
      have hdiff0 : 0 ≤ gap := hR_nonneg.trans hgap_pos.le
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hdiff0 hdiff 2)
    have hconst : ∫⁻ x in Set.Icc t (t + δ), ENNReal.ofReal (gap ^ 2) =
        ENNReal.ofReal (gap ^ 2) * ENNReal.ofReal δ := by
      rw [setLIntegral_const, Real.volume_Icc, show t + δ - t = δ by ring]
    rw [hconst, hIeq] at hmono
    have hreal : ENNReal.ofReal (gap ^ 2 * δ) ≤ I := by
      simpa only [← ENNReal.ofReal_mul (sq_nonneg gap)] using hmono
    have hle_Rsq : ENNReal.ofReal (gap ^ 2) ≤ ENNReal.ofReal δ⁻¹ * I := by
      have h1 : ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (gap ^ 2 * δ) ≤ ENNReal.ofReal δ⁻¹ * I :=
        mul_le_mul_right hreal (ENNReal.ofReal δ⁻¹)
      calc ENNReal.ofReal (gap ^ 2)
          = ENNReal.ofReal (gap ^ 2 * δ * δ⁻¹) := by field_simp [hδ.ne']
        _ = ENNReal.ofReal (gap ^ 2 * δ) * ENNReal.ofReal δ⁻¹ :=
            ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hδ.le)
        _ = ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (gap ^ 2 * δ) := mul_comm _ _
        _ ≤ ENNReal.ofReal δ⁻¹ * I := h1
    rw [← hR_sq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hle_Rsq
    have hsq_lt : R ^ 2 < gap ^ 2 := by nlinarith [hR_nonneg, hgap_pos]
    linarith
  rcases lt_max_iff.mp hmax with hFG | hGF
  · exact key F G hF hG hFG rfl
  · refine key G F hG hF hGF ?_
    congr 1; ext x; ring_nf

/-- Global Bochner $L^2$ bound for the Lévy gauge when `(F - G)^2` is Lebesgue integrable on `ℝ`:
`levyGauge F G δ ^ 2 ≤ (1 / δ) * ∫ x, (F x - G x) ^ 2`. -/
theorem levyGauge_sq_le_div_integral {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    {δ : ℝ} (hδ : 0 < δ) (hInt : Integrable (fun x : ℝ ↦ (F x - G x) ^ 2)) :
    levyGauge F G δ ^ 2 ≤ (1 / δ) * ∫ x : ℝ, (F x - G x) ^ 2 := by
  have h := levyGauge_sq_le_div_lintegral hF hG hδ
  have hint_eq : ∫⁻ x : ℝ, ENNReal.ofReal ((F x - G x) ^ 2) =
      ENNReal.ofReal (∫ x : ℝ, (F x - G x) ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  rw [hint_eq, ← ENNReal.ofReal_mul (inv_pos.mpr hδ).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_pos.mpr hδ).le
      (integral_nonneg fun _ ↦ sq_nonneg _))] at h
  simpa only [one_div] using h

/-- Localized tail-plus-$L^2$ bound for the Lévy gauge: for cumulative distribution functions
`F, G`, `δ > 0`, `K ≥ 0`, and `μ : ℝ`,
`levyGauge F G δ ≤`
`  1 - F (K + μ) + F (-K + μ) +`
`    √((1 / δ) * ∫ x in Icc (-K + μ - δ) (K + μ + 2 * δ), (F x - G x) ^ 2)`.
-/
theorem levyGauge_le_add_sqrt_setIntegral {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    {δ : ℝ} (hδ : 0 < δ) {K : ℝ} (_hK : 0 ≤ K) (μ : ℝ) :
    levyGauge F G δ ≤ 1 - F (K + μ) + F (-K + μ) +
      Real.sqrt ((1 / δ) *
        ∫ x in Set.Icc (-K + μ - δ) (K + μ + 2 * δ), (F x - G x) ^ 2) := by
  set I := Set.Icc (-K + μ - δ) (K + μ + 2 * δ)
  set ε₀ : ℝ := Real.sqrt ((1 / δ) * ∫ x in I, (F x - G x) ^ 2)
  set η : ℝ := 1 - F (K + μ) + F (-K + μ) + ε₀
  have hε₀_nonneg : 0 ≤ ε₀ := Real.sqrt_nonneg _
  have hIntOn : IntegrableOn (fun x : ℝ ↦ (F x - G x) ^ 2) I volume := by
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (aemeasurable_isCdf_sub_sq hF hG).aestronglyMeasurable.restrict 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hdiff : |F x - G x| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [hF.le_one x, hG.nonneg x], by linarith [hG.le_one x, hF.nonneg x]⟩
    have hsq_le : |F x - G x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs, one_pow] at hsq_le
    exact hsq_le
  by_contra! hlt
  rw [levyGauge_eq_sSup hF hG δ] at hlt
  obtain ⟨_, ⟨t, rfl⟩, hmax⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  have key_subinterval {a b d : ℝ} (hsub : Set.Icc a b ⊆ I) (hδab : b - a = δ) (hd : ε₀ < d)
      (hpt : ∀ x ∈ Set.Icc a b, d ≤ |F x - G x|) : False := by
    have hle_set : ∫ x in Set.Icc a b, d ^ 2 ≤ ∫ x in I, (F x - G x) ^ 2 := by
      refine (setIntegral_mono_on (integrableOn_const (by simp)) (hIntOn.mono_set hsub)
        measurableSet_Icc fun x hx ↦ ?_).trans
        (setIntegral_mono_set hIntOn (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset)
      have hdx : d ≤ |F x - G x| := hpt x hx
      have hsq : d ^ 2 ≤ |F x - G x| ^ 2 :=
        pow_le_pow_left₀ (hε₀_nonneg.trans hd.le) hdx 2
      simpa only [sq_abs] using hsq
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, hδab, ENNReal.toReal_ofReal hδ.le,
      smul_eq_mul] at hle_set
    have hd_sq : d ^ 2 ≤ (1 / δ) * ∫ x in I, (F x - G x) ^ 2 := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ, mul_comm]; exact hle_set
    have hε₀_sq : ε₀ ^ 2 = (1 / δ) * ∫ x in I, (F x - G x) ^ 2 :=
      Real.sq_sqrt
        (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _))
    have hlt_sq : ε₀ ^ 2 < d ^ 2 := by nlinarith [hε₀_nonneg, hd]
    linarith
  rcases lt_max_iff.mp hmax with hFG | hGF
  · by_cases ht1 : t < -K + μ
    · have : F t - G (t + δ) ≤ F (-K + μ) := by
        linarith [hF.monotone ht1.le, hG.nonneg (t + δ)]
      have := hF.le_one (K + μ)
      linarith
    · push Not at ht1
      by_cases ht2 : t ≤ K + μ
      · refine key_subinterval (a := t) (b := t + δ) (d := F t - G (t + δ))
          (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by ring) ?_ fun x hx ↦ ?_
        · have := hF.le_one (K + μ); have := hF.nonneg (-K + μ); linarith
        · have h1 : F t - G (t + δ) ≤ F x - G x := by
            linarith [hF.monotone hx.1, hG.monotone hx.2]
          exact h1.trans (le_abs_self _)
      · push Not at ht2
        refine key_subinterval (a := K + μ) (b := K + μ + δ)
          (d := F (K + μ) - G (t + δ))
          (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by ring) ?_ fun x hx ↦ ?_
        · have := hF.le_one t; have := hF.nonneg (-K + μ); linarith
        · have h1 : F (K + μ) - G (t + δ) ≤ F x - G x := by
            linarith [hF.monotone hx.1, hG.monotone (by linarith [hx.2] : x ≤ t + δ)]
          exact h1.trans (le_abs_self _)
  · by_cases ht2 : K + μ < t + δ
    · have : G t - F (t + δ) ≤ 1 - F (K + μ) := by
        linarith [hG.le_one t, hF.monotone ht2.le]
      have := hF.nonneg (-K + μ)
      linarith
    · push Not at ht2
      by_cases ht1 : -K + μ - δ ≤ t
      · refine key_subinterval (a := t) (b := t + δ) (d := G t - F (t + δ))
          (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by ring) ?_ fun x hx ↦ ?_
        · have := hF.le_one (K + μ); have := hF.nonneg (-K + μ); linarith
        · have h1 : G t - F (t + δ) ≤ G x - F x := by
            linarith [hG.monotone hx.1, hF.monotone hx.2]
          rw [abs_sub_comm]
          exact h1.trans (le_abs_self _)
      · push Not at ht1
        refine key_subinterval (a := -K + μ - δ) (b := -K + μ)
          (d := G t - F (-K + μ))
          (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by ring) ?_ fun x hx ↦ ?_
        · have := hF.le_one (K + μ); have := hF.nonneg (t + δ); linarith
        · have h1 : G t - F (-K + μ) ≤ G x - F x := by
            linarith [hG.monotone (by linarith [hx.1] : t ≤ x), hF.monotone hx.2]
          rw [abs_sub_comm]
          exact h1.trans (le_abs_self _)

private lemma abs_indicator_Iic_sub_indicator_Iic_eq (x y t : ℝ) :
    |(Set.Iic t).indicator (1 : ℝ → ℝ) x - (Set.Iic t).indicator (1 : ℝ → ℝ) y| =
      if min x y ≤ t ∧ t < max x y then (1 : ℝ) else 0 := by
  by_cases hxt : x ≤ t <;> by_cases hyt : y ≤ t
  · have hnot : ¬ (min x y ≤ t ∧ t < max x y) := by
      intro h; exact not_lt_of_ge (max_le hxt hyt) h.2
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, hxt, ↓reduceIte, hyt, sub_self,
      abs_zero, hnot]
  · have hlt : t < y := lt_of_not_ge hyt
    have hmem : min x y ≤ t ∧ t < max x y :=
      ⟨(min_le_left _ _).trans hxt, hlt.trans_le (le_max_right _ _)⟩
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, hxt, ↓reduceIte, hyt, sub_zero,
      abs_one, hmem, and_self]
  · have hlt : t < x := lt_of_not_ge hxt
    have hmem : min x y ≤ t ∧ t < max x y :=
      ⟨(min_le_right _ _).trans hyt, hlt.trans_le (le_max_left _ _)⟩
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, hxt, ↓reduceIte, hyt, zero_sub,
      abs_neg, abs_one, hmem, and_self]
  · have hnot : ¬ (min x y ≤ t ∧ t < max x y) := by
      intro h; exact not_lt_of_ge h.1 (lt_min (lt_of_not_ge hxt) (lt_of_not_ge hyt))
    simp only [Set.indicator_apply, Set.mem_Iic, hxt, ↓reduceIte, hyt, sub_self, abs_zero, hnot]

private lemma lintegral_abs_indicator_Iic_sub_eq {A : Set ℝ} (_hA : MeasurableSet A) (x y : ℝ) :
    ∫⁻ t in A, ENNReal.ofReal |(Set.Iic t).indicator (1 : ℝ → ℝ) x -
        (Set.Iic t).indicator (1 : ℝ → ℝ) y| =
      volume (A ∩ Set.Ico (min x y) (max x y)) := by
  have hfn : (fun t : ℝ ↦ ENNReal.ofReal
      |(Set.Iic t).indicator (1 : ℝ → ℝ) x - (Set.Iic t).indicator (1 : ℝ → ℝ) y|) =
      (Set.Ico (min x y) (max x y)).indicator (1 : ℝ → ℝ≥0∞) := by
    ext t
    rw [abs_indicator_Iic_sub_indicator_Iic_eq]
    by_cases ht : t ∈ Set.Ico (min x y) (max x y)
    · have ht' : min x y ≤ t ∧ t < max x y := ht
      simp only [ht', and_self, ↓reduceIte, ENNReal.ofReal_one, ht, Set.indicator_of_mem,
        Pi.one_apply]
    · have ht' : ¬ (min x y ≤ t ∧ t < max x y) := ht
      simp only [ht', ↓reduceIte, ENNReal.ofReal_zero, ht, not_false_eq_true,
        Set.indicator_of_notMem]
  rw [hfn, setLIntegral_indicator measurableSet_Ico]
  change ∫⁻ _t in Set.Ico (min x y) (max x y) ∩ A, (1 : ℝ≥0∞) ∂volume = _
  rw [setLIntegral_one, Set.inter_comm]

private lemma measurableSet_between {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    MeasurableSet {p : Ω × ℝ | min (X p.1) (Y p.1) ≤ p.2 ∧ p.2 < max (X p.1) (Y p.1)} :=
  (measurableSet_le ((hX.comp measurable_fst).min (hY.comp measurable_fst)) measurable_snd).inter
    (measurableSet_lt measurable_snd ((hX.comp measurable_fst).max (hY.comp measurable_fst)))

private lemma measurableSet_between_swap {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    MeasurableSet {p : ℝ × Ω | min (X p.2) (Y p.2) ≤ p.1 ∧ p.1 < max (X p.2) (Y p.2)} :=
  (measurableSet_le ((hX.comp measurable_snd).min (hY.comp measurable_snd)) measurable_fst).inter
    (measurableSet_lt measurable_fst ((hX.comp measurable_snd).max (hY.comp measurable_snd)))

private lemma indicator_between_enn_eq {Ω : Type*} {X Y : Ω → ℝ} (ω : Ω) (t : ℝ) :
    ENNReal.ofReal |(Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) -
        (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω)| =
      {p : Ω × ℝ | min (X p.1) (Y p.1) ≤ p.2 ∧ p.2 < max (X p.1) (Y p.1)}.indicator
        (1 : Ω × ℝ → ℝ≥0∞) (ω, t) := by
  rw [abs_indicator_Iic_sub_indicator_Iic_eq]
  by_cases h : min (X ω) (Y ω) ≤ t ∧ t < max (X ω) (Y ω)
  · simp only [h, and_self, ↓reduceIte, ENNReal.ofReal_one, Set.indicator_of_mem,
      Set.mem_ofPred_eq, Pi.one_apply]
  · simp only [h, ↓reduceIte, ENNReal.ofReal_zero, Set.indicator_of_notMem, Set.mem_ofPred_eq,
      not_false_eq_true]

private lemma indicator_between_real_eq {Ω : Type*} {X Y : Ω → ℝ} (t : ℝ) (ω : Ω) :
    |(Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) - (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω)| =
      {p : ℝ × Ω | min (X p.2) (Y p.2) ≤ p.1 ∧ p.1 < max (X p.2) (Y p.2)}.indicator
        (1 : ℝ × Ω → ℝ) (t, ω) := by
  rw [abs_indicator_Iic_sub_indicator_Iic_eq]
  by_cases h : min (X ω) (Y ω) ≤ t ∧ t < max (X ω) (Y ω)
  · simp only [h, and_self, ↓reduceIte, Set.indicator_of_mem, Set.mem_ofPred_eq, Pi.one_apply]
  · simp only [h, ↓reduceIte, Set.indicator_of_notMem, Set.mem_ofPred_eq, not_false_eq_true]

/-- Expected integrated indicator difference in `ℝ≥0∞`: for any Borel set `A ⊆ ℝ` and measurable
random variables `X, Y : Ω → ℝ` on a `σ`-finite measure space `(Ω, μ)`,
`∫⁻ t in A, ∫⁻ ω, |1_{X ω ≤ t} - 1_{Y ω ≤ t}|ₑ ∂μ`
`  ≤ ∫⁻ ω, min (volume A) |X ω - Y ω|ₑ ∂μ`.
-/
theorem lintegral_abs_indicator_le_min {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] {A : Set ℝ} (hA : MeasurableSet A)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    ∫⁻ t in A, ∫⁻ ω, ENNReal.ofReal
        |(Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) - (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω)| ∂μ ≤
      ∫⁻ ω, min (volume A) (ENNReal.ofReal |X ω - Y ω|) ∂μ := by
  let f : Ω × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal |(Set.Iic p.2).indicator (1 : ℝ → ℝ) (X p.1) -
      (Set.Iic p.2).indicator (1 : ℝ → ℝ) (Y p.1)|
  have hf : Measurable f := by
    let S : Set (Ω × ℝ) := {p | min (X p.1) (Y p.1) ≤ p.2 ∧ p.2 < max (X p.1) (Y p.1)}
    have hset : MeasurableSet S := measurableSet_between hX hY
    have hfeq : f = S.indicator (1 : Ω × ℝ → ℝ≥0∞) := by
      ext ⟨ω, t⟩
      exact indicator_between_enn_eq ω t
    rw [hfeq]
    exact measurable_const.indicator hset
  have hton := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict A)
    (f := fun ω t ↦ f (ω, t)) hf.aemeasurable
  rw [← hton]
  refine lintegral_mono fun ω ↦ ?_
  rw [lintegral_abs_indicator_Iic_sub_eq hA (X ω) (Y ω)]
  refine le_min (measure_mono Set.inter_subset_left) ?_
  calc volume (A ∩ Set.Ico (min (X ω) (Y ω)) (max (X ω) (Y ω)))
      ≤ volume (Set.Ico (min (X ω) (Y ω)) (max (X ω) (Y ω))) :=
        measure_mono Set.inter_subset_right
    _ = ENNReal.ofReal (max (X ω) (Y ω) - min (X ω) (Y ω)) := Real.volume_Ico
    _ = ENNReal.ofReal |X ω - Y ω| := by rw [max_sub_min_eq_abs, abs_sub_comm]

/-- Real Bochner expected integrated indicator difference bound on a Borel set `A ⊆ ℝ` of finite
Lebesgue measure over a finite measure space `(Ω, μ)`:
`∫ t in A, ∫ ω, |1_{X ω ≤ t} - 1_{Y ω ≤ t}| ∂μ ≤ ∫ ω, min (volume.real A) |X ω - Y ω| ∂μ`. -/
theorem setIntegral_integral_abs_indicator_le_min {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {A : Set ℝ} (hA : MeasurableSet A) (hA_fin : volume A ≠ ⊤)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    ∫ t in A, ∫ ω, |(Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) -
        (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω)| ∂μ ≤
      ∫ ω, min (volume.real A) |X ω - Y ω| ∂μ := by
  have _ : Fact (volume A < ⊤) := ⟨lt_top_iff_ne_top.mpr hA_fin⟩
  let g : ℝ → ℝ := fun t ↦ ∫ ω, |(Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) -
    (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω)| ∂μ
  have hg_int (t : ℝ) : Integrable (fun ω ↦ |(Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) -
      (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω)|) μ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · exact (continuous_abs.measurable.comp
        (((measurable_const.indicator measurableSet_Iic).comp hX).sub
          ((measurable_const.indicator measurableSet_Iic).comp hY))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (abs_nonneg _), abs_indicator_Iic_sub_indicator_Iic_eq]
      split_ifs <;> norm_num
  have hg_lint (t : ℝ) : ENNReal.ofReal (g t) = ∫⁻ ω, ENNReal.ofReal
      |(Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) - (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω)| ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hg_int t) (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hg_aesm : AEStronglyMeasurable g (volume.restrict A) := by
    have hprod : Integrable (fun p : ℝ × Ω ↦ |(Set.Iic p.1).indicator (1 : ℝ → ℝ) (X p.2) -
        (Set.Iic p.1).indicator (1 : ℝ → ℝ) (Y p.2)|) ((volume.restrict A).prod μ) := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
      · let S : Set (ℝ × Ω) := {p | min (X p.2) (Y p.2) ≤ p.1 ∧ p.1 < max (X p.2) (Y p.2)}
        have hset : MeasurableSet S := measurableSet_between_swap hX hY
        have hfeq : (fun p : ℝ × Ω ↦ |(Set.Iic p.1).indicator (1 : ℝ → ℝ) (X p.2) -
            (Set.Iic p.1).indicator (1 : ℝ → ℝ) (Y p.2)|) = S.indicator (1 : ℝ × Ω → ℝ) := by
          ext ⟨t, ω⟩
          exact indicator_between_real_eq t ω
        rw [hfeq]
        exact (measurable_const.indicator hset).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (abs_nonneg _), abs_indicator_Iic_sub_indicator_Iic_eq]
        split_ifs <;> norm_num
    exact hprod.integral_prod_left.aestronglyMeasurable
  have hg_IntOn : IntegrableOn g A volume := by
    refine Integrable.of_bound hg_aesm (μ.real univ) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    calc g t ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
          refine integral_mono (hg_int t) (integrable_const 1) fun ω ↦ ?_
          rw [abs_indicator_Iic_sub_indicator_Iic_eq]; split_ifs <;> norm_num
      _ = μ.real univ := by simp
  have hrhs_Int : Integrable (fun ω ↦ min (volume.real A) |X ω - Y ω|) μ := by
    refine Integrable.of_bound
      ((measurable_const.min (continuous_abs.measurable.comp (hX.sub hY))).aestronglyMeasurable)
      (volume.real A) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_min measureReal_nonneg (abs_nonneg _))]
    exact min_le_left _ _
  have hL_eq : ENNReal.ofReal (∫ t in A, g t) =
      ∫⁻ t in A, ∫⁻ ω, ENNReal.ofReal
        |(Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) - (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω)| ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_IntOn
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun t ↦ hg_lint t
  have hR_eq : ENNReal.ofReal (∫ ω, min (volume.real A) |X ω - Y ω| ∂μ) =
      ∫⁻ ω, min (volume A) (ENNReal.ofReal |X ω - Y ω|) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hrhs_Int
      (ae_of_all _ fun _ ↦ le_min measureReal_nonneg (abs_nonneg _))]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_min (volume.real A) |X ω - Y ω|, Measure.real_def,
      ENNReal.ofReal_toReal hA_fin]
  have hle_enn := lintegral_abs_indicator_le_min μ hA hX hY
  rw [← hL_eq, ← hR_eq, ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ le_min measureReal_nonneg (abs_nonneg _))] at hle_enn
  exact hle_enn

/-- Global real Bochner identity for expected integrated indicator differences: when `|X - Y|` is
`μ`-integrable on a `σ`-finite measure space `(Ω, μ)`,
`∫ t : ℝ, ∫ ω, |1_{X ω ≤ t} - 1_{Y ω ≤ t}| ∂μ = ∫ ω, |X ω - Y ω| ∂μ`. -/
theorem integral_integral_abs_indicator_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hInt : Integrable (fun ω ↦ |X ω - Y ω|) μ) :
    ∫ t : ℝ, ∫ ω, |(Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) -
        (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω)| ∂μ =
      ∫ ω, |X ω - Y ω| ∂μ := by
  let f : Ω × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal |(Set.Iic p.2).indicator (1 : ℝ → ℝ) (X p.1) -
      (Set.Iic p.2).indicator (1 : ℝ → ℝ) (Y p.1)|
  have hf_meas : Measurable f := by
    let S : Set (Ω × ℝ) := {p | min (X p.1) (Y p.1) ≤ p.2 ∧ p.2 < max (X p.1) (Y p.1)}
    have hset : MeasurableSet S := measurableSet_between hX hY
    have hfeq : f = S.indicator (1 : Ω × ℝ → ℝ≥0∞) := by
      ext ⟨ω, t⟩
      exact indicator_between_enn_eq ω t
    rw [hfeq]
    exact measurable_const.indicator hset
  have hton_eq : (∫⁻ t : ℝ, ∫⁻ ω : Ω, f (ω, t) ∂μ) = ∫⁻ ω : Ω, ENNReal.ofReal |X ω - Y ω| ∂μ := by
    rw [← lintegral_lintegral_swap (μ := μ) (ν := volume)
      (f := fun ω t ↦ f (ω, t)) hf_meas.aemeasurable]
    refine lintegral_congr fun ω ↦ ?_
    have hl := lintegral_abs_indicator_Iic_sub_eq (A := Set.univ) MeasurableSet.univ (X ω) (Y ω)
    rw [Measure.restrict_univ, Set.univ_inter, Real.volume_Ico, max_sub_min_eq_abs,
      abs_sub_comm] at hl
    exact hl
  let fr : ℝ × Ω → ℝ := fun p ↦
    |(Set.Iic p.1).indicator (1 : ℝ → ℝ) (X p.2) - (Set.Iic p.1).indicator (1 : ℝ → ℝ) (Y p.2)|
  have hfr_meas : Measurable fr := by
    let S : Set (ℝ × Ω) := {p | min (X p.2) (Y p.2) ≤ p.1 ∧ p.1 < max (X p.2) (Y p.2)}
    have hset : MeasurableSet S := measurableSet_between_swap hX hY
    have hfeq : fr = S.indicator (1 : ℝ × Ω → ℝ) := by
      ext ⟨t, ω⟩
      exact indicator_between_real_eq t ω
    rw [hfeq]
    exact measurable_const.indicator hset
  have hfr_int : Integrable fr (volume.prod μ) := by
    refine ⟨hfr_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ abs_nonneg _)]
    have hl_eq : ∫⁻ p : ℝ × Ω, ENNReal.ofReal (fr p) ∂(volume.prod μ) =
        ∫⁻ ω : Ω, ENNReal.ofReal |X ω - Y ω| ∂μ := by
      have hnonneg : (fun p : ℝ × Ω ↦ ENNReal.ofReal (fr p)) = fun p : ℝ × Ω ↦ f (p.2, p.1) := rfl
      rw [hnonneg, lintegral_prod_symm (fun p : ℝ × Ω ↦ f (p.2, p.1))
        (hf_meas.comp measurable_swap).aemeasurable]
      rw [← hton_eq]
      exact lintegral_lintegral_swap (μ := μ) (ν := volume)
        (f := fun ω t ↦ f (ω, t)) hf_meas.aemeasurable
    rw [hl_eq, ← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact hInt.hasFiniteIntegral
  change ∫ t : ℝ, ∫ ω : Ω, fr (t, ω) ∂μ = ∫ ω : Ω, |X ω - Y ω| ∂μ
  rw [← integral_prod fr hfr_int, integral_prod_symm fr hfr_int]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have h1d : (fun t : ℝ ↦ fr (t, ω)) =
      (Set.Ico (min (X ω) (Y ω)) (max (X ω) (Y ω))).indicator 1 := by
    ext t
    dsimp [fr]
    rw [abs_indicator_Iic_sub_indicator_Iic_eq]
    by_cases h : min (X ω) (Y ω) ≤ t ∧ t < max (X ω) (Y ω)
    · simp only [h, and_self, ↓reduceIte, Set.indicator_of_mem, Set.mem_Ico, Pi.one_apply]
    · simp only [h, ↓reduceIte, Set.indicator_of_notMem, Set.mem_Ico, not_false_eq_true]
  change ∫ t : ℝ, fr (t, ω) = |X ω - Y ω|
  rw [h1d, integral_indicator_one measurableSet_Ico, Measure.real_def, Real.volume_Ico,
    max_sub_min_eq_abs, abs_sub_comm, ENNReal.toReal_ofReal (abs_nonneg _)]

end L2AndIndicatorBounds

end ProbabilityTheory

end
