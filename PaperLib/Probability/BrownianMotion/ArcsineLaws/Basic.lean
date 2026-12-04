module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Arcsine.PDF
import TauCeti.Probability.Moments.Determinacy

/-!
# Foundations for Lévy's Arcsine Laws for Brownian Motion

Foundational definitions, measurability, Brownian scaling, rational-coordinate law uniqueness,
Gaussian-ratio arcsine integral, bounded-support moment and resolvent determinacy on `[0, 1]`, and
the arcsine resolvent integral for real Brownian motion (`ProbabilityTheory.IsBrownianReal`).

## Main declarations

* Pathwise functionals and Brownian scaling: `ProbabilityTheory.brownianPosTime`,
  `ProbabilityTheory.brownianPosTime_def`, `ProbabilityTheory.brownianPosTime_nonneg`,
  `ProbabilityTheory.brownianPosTime_le`, `ProbabilityTheory.brownianPosTime_zero`,
  `ProbabilityTheory.brownianPosTime_eq_integral`, `ProbabilityTheory.measurable_brownianPosTime`,
  `ProbabilityTheory.brownianLastZero`, `ProbabilityTheory.brownianLastZero_def`,
  `ProbabilityTheory.brownianLastZero_nonneg`, `ProbabilityTheory.brownianLastZero_le`,
  `ProbabilityTheory.brownianLastZero_zero`, `ProbabilityTheory.brownianLastZero_le_iff`,
  `ProbabilityTheory.measurable_brownianLastZero`, `ProbabilityTheory.brownianArgmax`,
  `ProbabilityTheory.brownianArgmax_def`, `ProbabilityTheory.brownianArgmax_mem_Icc`,
  `ProbabilityTheory.brownianArgmax_attains_max`, `ProbabilityTheory.le_brownianArgmax_iff`,
  `ProbabilityTheory.measurable_brownianArgmax`, `ProbabilityTheory.scaledBrownian`,
  `ProbabilityTheory.scaledBrownian_def`, `ProbabilityTheory.scaledBrownian_apply`,
  `ProbabilityTheory.IsPreBrownianReal.scaledBrownian`,
  `ProbabilityTheory.IsBrownianReal.scaledBrownian`.
* Rational-coordinate uniqueness and distributional scaling:
  `ProbabilityTheory.IsPreBrownianReal.identDistrib_eval_rat`,
  `ProbabilityTheory.brownianPosTime_eq_mul_scaledBrownian`,
  `ProbabilityTheory.brownianLastZero_eq_mul_scaledBrownian`,
  `ProbabilityTheory.brownianArgmax_eq_mul_scaledBrownian`,
  `ProbabilityTheory.IsBrownianReal.identDistrib_brownianPosTime`,
  `ProbabilityTheory.IsBrownianReal.identDistrib_brownianPosTime_mul`,
  `ProbabilityTheory.IsBrownianReal.identDistrib_brownianLastZero`,
  `ProbabilityTheory.IsBrownianReal.identDistrib_brownianLastZero_mul`,
  `ProbabilityTheory.IsBrownianReal.identDistrib_brownianArgmax`,
  `ProbabilityTheory.IsBrownianReal.identDistrib_brownianArgmax_mul`.
* Independent folded-normal ratio arcsine lemma:
  `ProbabilityTheory.measureReal_le_of_indepFun_foldedNormalMeasure`,
  `ProbabilityTheory.measure_eq_zero_of_indepFun_foldedNormalMeasure`.
* Moment/resolvent determinacy on `[0, 1]` and arcsine resolvent:
  `ProbabilityTheory.eq_of_integral_pow_eq_of_ae_mem_Icc`,
  `ProbabilityTheory.eq_of_integral_inv_one_add_mul_eq_of_ae_mem_Icc`,
  `ProbabilityTheory.integral_inv_add_mul_arcsineMeasure`.

## Source correspondence

Standard textbook foundations for Lévy's three arcsine laws for one-dimensional Brownian motion
(Karatzas–Shreve, *Brownian Motion and Stochastic Calculus*, §§2.8, 4.4; Revuz–Yor, Chapter III;
Mörters–Peres, Chapter 5).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Pointwise Topology

namespace ProbabilityTheory

/-! ### 1. Pathwise Arcsine Functionals and Brownian Scaling -/

section Definitions

variable {Ω : Type*}

/-- The Lebesgue measure of the time in `[0, θ]` spent by `W` in `[0, ∞)`:
`Γ_θ(ω) = volume.real {t ∈ [0, θ] | 0 ≤ W_t(ω)}`. -/
def brownianPosTime (W : ℝ≥0 → Ω → ℝ) (θ : ℝ≥0) (ω : Ω) : ℝ :=
  volume.real {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ 0 ≤ W t.toNNReal ω}

/-- Definitional unfolding of `brownianPosTime`. -/
theorem brownianPosTime_def (W : ℝ≥0 → Ω → ℝ) (θ : ℝ≥0) (ω : Ω) :
    brownianPosTime W θ ω = volume.real {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ 0 ≤ W t.toNNReal ω} :=
  rfl

/-- `brownianPosTime` is nonnegative. -/
theorem brownianPosTime_nonneg (W : ℝ≥0 → Ω → ℝ) (θ : ℝ≥0) (ω : Ω) :
    0 ≤ brownianPosTime W θ ω :=
  measureReal_nonneg

/-- `brownianPosTime W θ ω` is bounded above by `θ`. -/
theorem brownianPosTime_le (W : ℝ≥0 → Ω → ℝ) (θ : ℝ≥0) (ω : Ω) :
    brownianPosTime W θ ω ≤ (θ : ℝ) := by
  rw [brownianPosTime_def]
  calc volume.real {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ 0 ≤ W t.toNNReal ω}
      ≤ volume.real (Icc (0 : ℝ) θ) := measureReal_mono (fun _ ht ↦ ht.1) measure_Icc_lt_top.ne
    _ = (θ : ℝ) := by simp [Real.volume_real_Icc]

/-- At horizon `0`, `brownianPosTime` vanishes. -/
@[simp, grind =]
theorem brownianPosTime_zero (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : brownianPosTime W 0 ω = 0 :=
  le_antisymm (by simpa using brownianPosTime_le W 0 ω) (brownianPosTime_nonneg W 0 ω)

/-- Integral representation of `brownianPosTime` as the set integral of the indicator of
`{t | 0 ≤ W t.toNNReal ω}` over `[0, θ]`. -/
theorem brownianPosTime_eq_integral {W : ℝ≥0 → Ω → ℝ} {θ : ℝ≥0} {ω : Ω}
    (hcont : Continuous (W · ω)) :
    brownianPosTime W θ ω =
      ∫ t in Icc (0 : ℝ) θ, if 0 ≤ W t.toNNReal ω then (1 : ℝ) else 0 := by
  have hmeas : MeasurableSet {t : ℝ | 0 ≤ W t.toNNReal ω} :=
    (hcont.comp continuous_real_toNNReal).measurable measurableSet_Ici
  have hind : (fun t : ℝ ↦ if 0 ≤ W t.toNNReal ω then (1 : ℝ) else 0) =
      {t : ℝ | 0 ≤ W t.toNNReal ω}.indicator (fun _ ↦ (1 : ℝ)) := by ext t; simp [Set.indicator]
  rw [hind, integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply hmeas, inter_comm]
  rfl

/-- The last zero of `W` on `[0, θ]`: `g_θ(ω) = sSup {t ∈ [0, θ] | W_t(ω) = 0}`. -/
def brownianLastZero (W : ℝ≥0 → Ω → ℝ) (θ : ℝ≥0) (ω : Ω) : ℝ :=
  sSup {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ W t.toNNReal ω = 0}

/-- Definitional unfolding of `brownianLastZero`. -/
theorem brownianLastZero_def (W : ℝ≥0 → Ω → ℝ) (θ : ℝ≥0) (ω : Ω) :
    brownianLastZero W θ ω = sSup {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ W t.toNNReal ω = 0} :=
  rfl

/-- When `W 0 ω = 0`, the last zero on `[0, θ]` is nonnegative. -/
theorem brownianLastZero_nonneg {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : W 0 ω = 0) (θ : ℝ≥0) :
    0 ≤ brownianLastZero W θ ω :=
  le_csSup ⟨(θ : ℝ), fun _ ht ↦ ht.1.2⟩ ⟨⟨le_rfl, θ.coe_nonneg⟩, by simpa using h0⟩

/-- When `W 0 ω = 0`, the last zero on `[0, θ]` is at most `θ`. -/
theorem brownianLastZero_le {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : W 0 ω = 0) (θ : ℝ≥0) :
    brownianLastZero W θ ω ≤ (θ : ℝ) :=
  csSup_le ⟨0, ⟨⟨le_rfl, θ.coe_nonneg⟩, by simpa using h0⟩⟩ fun _ ht ↦ ht.1.2

/-- When `W 0 ω = 0`, the last zero on `[0, 0]` is `0`. -/
@[simp, grind =]
theorem brownianLastZero_zero {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : W 0 ω = 0) :
    brownianLastZero W 0 ω = 0 :=
  le_antisymm (by simpa using brownianLastZero_le h0 0) (brownianLastZero_nonneg h0 0)

/-- On a path with `W 0 ω = 0`, for `u ∈ [0, θ]`, `brownianLastZero W θ ω ≤ u` if and only if
`W` has no zeros on `(u, θ]`. -/
theorem brownianLastZero_le_iff {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h0 : W 0 ω = 0) {θ : ℝ≥0} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) θ) :
    brownianLastZero W θ ω ≤ u ↔ ∀ s ∈ Ioc u θ, W s.toNNReal ω ≠ 0 := by
  have hne : {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ W t.toNNReal ω = 0}.Nonempty :=
    ⟨0, ⟨le_rfl, θ.coe_nonneg⟩, by simpa using h0⟩
  have hbdd : BddAbove {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ W t.toNNReal ω = 0} :=
    ⟨(θ : ℝ), fun _ ht ↦ ht.1.2⟩
  refine ⟨fun hle s hs hzero ↦ hs.1.not_ge
    ((le_csSup hbdd ⟨⟨hu.1.trans hs.1.le, hs.2⟩, hzero⟩).trans hle), fun hno ↦
    csSup_le hne fun t ht ↦ by by_contra hlt; exact hno t ⟨lt_of_not_ge hlt, ht.1.2⟩ ht.2⟩

/-- The rightmost maximizer of `W` on `[0, θ]`:
`M^*_θ(ω) = sSup {t ∈ [0, θ] | ∀ s ∈ [0, θ], W_s(ω) ≤ W_t(ω)}`. -/
def brownianArgmax (W : ℝ≥0 → Ω → ℝ) (θ : ℝ≥0) (ω : Ω) : ℝ :=
  sSup {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ ∀ s ∈ Icc (0 : ℝ) θ, W s.toNNReal ω ≤ W t.toNNReal ω}

/-- Definitional unfolding of `brownianArgmax`. -/
theorem brownianArgmax_def (W : ℝ≥0 → Ω → ℝ) (θ : ℝ≥0) (ω : Ω) :
    brownianArgmax W θ ω =
      sSup {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ ∀ s ∈ Icc (0 : ℝ) θ, W s.toNNReal ω ≤ W t.toNNReal ω} :=
  rfl

private lemma isCompact_argmaxSet {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (θ : ℝ≥0) :
    IsCompact {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ ∀ s ∈ Icc (0 : ℝ) θ, W s.toNNReal ω ≤ W t.toNNReal ω} ∧
      {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧
        ∀ s ∈ Icc (0 : ℝ) θ, W s.toNNReal ω ≤ W t.toNNReal ω}.Nonempty := by
  have hcont_real : Continuous (fun t : ℝ ↦ W t.toNNReal ω) := hcont.comp continuous_real_toNNReal
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr θ.coe_nonneg) hcont_real.continuousOn
  have hset_eq : {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧
      ∀ s ∈ Icc (0 : ℝ) θ, W s.toNNReal ω ≤ W t.toNNReal ω} =
      Icc (0 : ℝ) θ ∩ (fun t : ℝ ↦ W t.toNNReal ω) ⁻¹' {W t₀.toNNReal ω} := by
    ext t; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨ht, hge⟩ ↦ ⟨ht, le_antisymm (hmax ht) (hge t₀ ht₀)⟩,
      fun ⟨ht, heq⟩ ↦ ⟨ht, fun s hs ↦ heq ▸ hmax hs⟩⟩
  exact ⟨hset_eq ▸ isCompact_Icc.inter_right (isClosed_singleton.preimage hcont_real),
    ⟨t₀, ht₀, fun s hs ↦ hmax hs⟩⟩

/-- On a continuous path, `brownianArgmax W θ ω` belongs to `[0, θ]`. -/
theorem brownianArgmax_mem_Icc {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (θ : ℝ≥0) : brownianArgmax W θ ω ∈ Icc (0 : ℝ) θ := by
  obtain ⟨hK, hne⟩ := isCompact_argmaxSet hcont θ; exact (hK.sSup_mem hne).1

/-- On a continuous path, `W` attains its maximum on `[0, θ]` at `brownianArgmax W θ ω`. -/
theorem brownianArgmax_attains_max {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (θ : ℝ≥0) :
    ∀ s ∈ Icc (0 : ℝ) θ, W s.toNNReal ω ≤ W (brownianArgmax W θ ω).toNNReal ω := by
  obtain ⟨hK, hne⟩ := isCompact_argmaxSet hcont θ; exact (hK.sSup_mem hne).2

/-- On a continuous path, for `u ∈ [0, θ]`, `u ≤ brownianArgmax W θ ω` if and only if the maximum
on `[u, θ]` equals the global maximum on `[0, θ]`. -/
theorem le_brownianArgmax_iff {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) {θ : ℝ≥0} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) θ) :
    u ≤ brownianArgmax W θ ω ↔
      sSup ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc u θ) =
        sSup ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc (0 : ℝ) θ) := by
  have hcont_real : Continuous (fun t : ℝ ↦ W t.toNNReal ω) := hcont.comp continuous_real_toNNReal
  have hK_all : IsCompact ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc (0 : ℝ) θ) :=
    isCompact_Icc.image hcont_real
  have hne_all := (nonempty_Icc.mpr θ.coe_nonneg).image (fun s : ℝ ↦ W s.toNNReal ω)
  have hK_right : IsCompact ((fun s : ℝ ↦ W s.toNNReal ω) '' Icc u θ) :=
    isCompact_Icc.image hcont_real
  have hne_right := (nonempty_Icc.mpr hu.2).image (fun s : ℝ ↦ W s.toNNReal ω)
  have hsub_le := csSup_le_csSup hK_all.bddAbove hne_right (image_mono (Icc_subset_Icc_left hu.1))
  refine ⟨fun hle ↦ le_antisymm hsub_le (csSup_le hne_all fun _ ⟨s, hs, hr⟩ ↦ hr ▸
    (brownianArgmax_attains_max hcont θ s hs).trans (le_csSup hK_right.bddAbove
      ⟨brownianArgmax W θ ω, ⟨hle, (brownianArgmax_mem_Icc hcont θ).2⟩, rfl⟩)), fun heq ↦ ?_⟩
  obtain ⟨t₁, ht₁, ht₁_eq⟩ := hK_right.sSup_mem hne_right
  refine ht₁.1.trans (le_csSup ⟨(θ : ℝ), fun _ ht ↦ ht.1.2⟩ ⟨⟨hu.1.trans ht₁.1, ht₁.2⟩,
    fun s hs ↦ ?_⟩)
  have h1 := le_csSup hK_all.bddAbove ⟨s, hs, rfl⟩; linarith

/-- Diffusively rescaled process `(θ : ℝ)^{-1/2} W (θ * t)` for `θ : ℝ≥0`. -/
def scaledBrownian (θ : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Real.sqrt (θ : ℝ))⁻¹ * W (θ * t) ω

/-- Definitional unfolding of `scaledBrownian`. -/
theorem scaledBrownian_def (θ : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    scaledBrownian θ W t ω = (Real.sqrt (θ : ℝ))⁻¹ * W (θ * t) ω :=
  rfl

/-- Pointwise evaluation of `scaledBrownian`. -/
@[simp, grind =]
theorem scaledBrownian_apply (θ : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    scaledBrownian θ W t ω = (Real.sqrt (θ : ℝ))⁻¹ * W (θ * t) ω :=
  rfl

end Definitions

/-! ### 2. Rational-Coordinate Representations & Measurability -/

section RationalRepresentation

private lemma exists_nnrat_btwn {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ) ∧ (q : ℝ) < b := by
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  exact ⟨⟨q, by exact_mod_cast ha.trans hqa.le⟩, hqa, hqb⟩

private lemma toNNReal_coe_nnrat (q : ℚ≥0) : ((q : ℝ)).toNNReal = (q : ℝ≥0) := by
  apply NNReal.eq; rw [Real.coe_toNNReal _ (NNRat.cast_nonneg q)]; rfl

private lemma measurable_sup_antitone {θ : ℝ≥0} {P : ℝ → (ℚ≥0 → ℝ) → Prop}
    (hanti : ∀ f r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → P r₂ f → P r₁ f)
    (hmeas : ∀ u ∈ Ico (0 : ℝ) θ, MeasurableSet {f : ℚ≥0 → ℝ | P u f}) :
    Measurable (fun f : ℚ≥0 → ℝ ↦ sSup ({(0 : ℝ)} ∪ {r : ℝ | r ∈ Ico (0 : ℝ) θ ∧ P r f})) := by
  set F : (ℚ≥0 → ℝ) → ℝ := fun f ↦ sSup ({(0 : ℝ)} ∪ {r : ℝ | r ∈ Ico (0 : ℝ) θ ∧ P r f})
  have hbdd : ∀ f, BddAbove ({(0 : ℝ)} ∪ {r : ℝ | r ∈ Ico (0 : ℝ) θ ∧ P r f}) := fun f ↦
    ⟨(θ : ℝ), by rintro r (rfl | ⟨hr, _⟩); exacts [θ.coe_nonneg, hr.2.le]⟩
  refine measurable_of_Iic fun u ↦ ?_
  by_cases hu0 : u < 0
  · have hempty : F ⁻¹' Iic u = ∅ := eq_empty_of_forall_notMem fun f hf ↦
      not_le_of_gt (hu0.trans_le (le_csSup (hbdd f) (Or.inl rfl))) hf
    rw [hempty]; exact MeasurableSet.empty
  push Not at hu0
  by_cases huθ : (θ : ℝ) ≤ u
  · have huniv : F ⁻¹' Iic u = univ := eq_univ_of_forall fun f ↦ (csSup_le ⟨0, Or.inl rfl⟩ (by
      rintro r (rfl | ⟨hr, _⟩); exacts [θ.coe_nonneg, hr.2.le])).trans huθ
    rw [huniv]; exact MeasurableSet.univ
  push Not at huθ
  have hchar : F ⁻¹' Iic u = ⋂ k : ℕ,
      if u + ((k : ℝ) + 1)⁻¹ < (θ : ℝ) then
        {f : ℚ≥0 → ℝ | P (u + ((k : ℝ) + 1)⁻¹) f}ᶜ
      else univ := by
    ext f; simp only [mem_preimage, mem_Iic, mem_iInter]
    refine ⟨fun hle k ↦ ?_, fun hall ↦ csSup_le ⟨0, Or.inl rfl⟩ ?_⟩
    · split_ifs with hk
      · intro hP; have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith [le_csSup (hbdd f) (Or.inr ⟨⟨by positivity, hk⟩, hP⟩)]
      · exact mem_univ _
    · rintro r (rfl | ⟨hr, hPr⟩); · exact hu0
      by_contra hgt; push Not at hgt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      have hlt_r : u + ((k : ℝ) + 1)⁻¹ < r := by
        have : ((k : ℝ) + 1)⁻¹ < r - u := by simpa [one_div] using hk
        linarith
      have h1 := hall k; rw [ite_eq_left (hlt_r.trans hr.2)] at h1
      exact h1 (hanti f _ r (by positivity) hlt_r.le hPr)
  rw [hchar]; refine MeasurableSet.iInter fun k ↦ ?_
  split_ifs with hk; · exact (hmeas _ ⟨by positivity, hk⟩).compl
  · exact MeasurableSet.univ

/-- Rational-coordinate representation of `brownianPosTime` on continuous paths via decoupled
monotone truncation and dyadic ceiling evaluation on `[0, θ]`. -/
private def ratPosTime (θ : ℝ≥0) (f : ℚ≥0 → ℝ) : ℝ :=
  limUnder atTop fun m : ℕ ↦ limUnder atTop fun k : ℕ ↦
    ∫ t in Icc (0 : ℝ) θ,
      max (0 : ℝ) (min 1 (1 + ((m : ℝ) + 1) * f ((⌈t * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k)))

private lemma measurable_ratPosTime (θ : ℝ≥0) : Measurable (ratPosTime θ) := by
  refine (StronglyMeasurable.limUnder fun m ↦ StronglyMeasurable.limUnder fun k ↦ ?_).measurable
  have hidx : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ ↦ ⌈p.2 * (2 : ℝ) ^ k⌉₊) :=
    Nat.measurable_ceil.comp (measurable_snd.mul_const _)
  have hpair : Measurable (fun q : (ℚ≥0 → ℝ) × ℕ ↦ q.1 ((q.2 : ℚ≥0) / (2 : ℚ≥0) ^ k)) :=
    measurable_from_prod_countable_left fun j : ℕ ↦
      measurable_pi_apply ((j : ℚ≥0) / (2 : ℚ≥0) ^ k)
  have heval : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ ↦
      p.1 ((⌈p.2 * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k)) :=
    hpair.comp (measurable_fst.prodMk hidx)
  exact (measurable_const.max (measurable_const.min
    (measurable_const.add (heval.const_mul _)))).stronglyMeasurable.integral_prod_right'

private lemma ratPosTime_eq_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) (θ : ℝ≥0) :
    ratPosTime θ (fun q : ℚ≥0 ↦ g q) =
      volume.real {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ 0 ≤ g t.toNNReal} := by
  have hg_real : Continuous (fun t : ℝ ↦ g t.toNNReal) := hg.comp continuous_real_toNNReal
  have hceil : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k : ℕ ↦
      (((⌈t * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0)) atTop (𝓝 t.toNNReal) := by
    intro t ht
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal t ht]
    have hhi : Tendsto (fun k : ℕ ↦ t + ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
    · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hc : ((((⌈t * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0) : ℝ) =
          (⌈t * (2 : ℝ) ^ k⌉₊ : ℝ) / (2 : ℝ) ^ k := by push_cast; rfl
      rw [hc, le_div_iff₀ h2k]; exact Nat.le_ceil _
    · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hc : ((((⌈t * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0) : ℝ) =
          (⌈t * (2 : ℝ) ^ k⌉₊ : ℝ) / (2 : ℝ) ^ k := by push_cast; rfl
      rw [hc, div_le_iff₀ h2k, add_mul, inv_mul_cancel₀ h2k.ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg ht h2k.le)).le
  have hinner : ∀ m : ℕ, (limUnder atTop fun k : ℕ ↦ ∫ t in Icc (0 : ℝ) θ,
      max (0 : ℝ) (min 1 (1 + ((m : ℝ) + 1) *
        g (((⌈t * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0)))) =
      ∫ t in Icc (0 : ℝ) θ, max (0 : ℝ) (min 1 (1 + ((m : ℝ) + 1) * g t.toNNReal)) := fun m ↦ by
    refine (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun k ↦ ?_)
      (integrableOn_const (by simp)) (fun k ↦ Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)) ?_).limUnder_eq
    · have hidx : Measurable (fun t : ℝ ↦ ⌈t * (2 : ℝ) ^ k⌉₊) :=
        Nat.measurable_ceil.comp (measurable_id.mul_const _)
      have hdisc : Measurable (fun j : ℕ ↦ g (((j : ℚ≥0) / (2 : ℚ≥0) ^ k : ℚ≥0) : ℝ≥0)) :=
        measurable_from_top
      exact (measurable_const.max (measurable_const.min (measurable_const.add
        ((hdisc.comp hidx).const_mul _)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_
      have hφ : Continuous (fun y : ℝ ↦ max (0 : ℝ) (min 1 (1 + ((m : ℝ) + 1) * y))) :=
        continuous_const.max (continuous_const.min
          (continuous_const.add (continuous_const.mul continuous_id)))
      exact (hφ.tendsto _).comp ((hg.tendsto _).comp (hceil t ht.1))
  unfold ratPosTime; simp_rw [hinner]
  have houter : Tendsto
      (fun m : ℕ ↦ ∫ t in Icc (0 : ℝ) θ,
        max (0 : ℝ) (min 1 (1 + ((m : ℝ) + 1) * g t.toNNReal))) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) θ, if 0 ≤ g t.toNNReal then (1 : ℝ) else 0)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (continuous_const.max (continuous_const.min
        (continuous_const.add (continuous_const.mul hg_real)))).aestronglyMeasurable)
      (integrableOn_const (by simp))
      (fun m ↦ Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)) ?_
    filter_upwards with t
    by_cases hge : 0 ≤ g t.toNNReal
    · simp only [hge, ↓reduceIte]
      refine tendsto_const_nhds.congr fun m ↦ ?_
      have h1 : (1 : ℝ) ≤ 1 + ((m : ℝ) + 1) * g t.toNNReal := by nlinarith
      rw [min_eq_left h1, max_eq_right zero_le_one]
    · push Not at hge; simp only [not_le.mpr hge, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_gt (-g t.toNNReal)⁻¹
      refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
      have hM' : (-g t.toNNReal)⁻¹ < (m : ℝ) + 1 :=
        lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ_of_le hm)
      rw [inv_lt_iff_one_lt_mul₀ (neg_pos.mpr hge)] at hM'
      have hle0 : 1 + ((m : ℝ) + 1) * g t.toNNReal ≤ 0 := by linarith
      dsimp only; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  rw [houter.limUnder_eq]
  have hmeas : MeasurableSet {t : ℝ | 0 ≤ g t.toNNReal} := hg_real.measurable measurableSet_Ici
  have hind : (fun t : ℝ ↦ if 0 ≤ g t.toNNReal then (1 : ℝ) else 0) =
      {t : ℝ | 0 ≤ g t.toNNReal}.indicator (fun _ ↦ (1 : ℝ)) := by ext t; simp [Set.indicator]
  rw [hind, integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply hmeas, inter_comm]
  rfl

private def ratLastZero (θ : ℝ≥0) (f : ℚ≥0 → ℝ) : ℝ :=
  sSup ({(0 : ℝ)} ∪ {r : ℝ | r ∈ Ico (0 : ℝ) θ ∧
    ∀ n : ℕ, ∃ q : ℚ≥0, r ≤ (q : ℝ) ∧ (q : ℝ) ≤ θ ∧ |f q| < ((n : ℝ) + 1)⁻¹})

private lemma ratLastZero_eq_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) (h0 : g 0 = 0)
    (θ : ℝ≥0) :
    ratLastZero θ (fun q : ℚ≥0 ↦ g q) =
      sSup {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ g t.toNNReal = 0} := by
  have hg_real : Continuous (fun t : ℝ ↦ g t.toNNReal) := hg.comp continuous_real_toNNReal
  set S₁ : Set ℝ := {(0 : ℝ)} ∪ {r : ℝ | r ∈ Ico (0 : ℝ) θ ∧
    ∀ n : ℕ, ∃ q : ℚ≥0, r ≤ (q : ℝ) ∧ (q : ℝ) ≤ θ ∧ |g q| < ((n : ℝ) + 1)⁻¹}
  set S₂ : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ g t.toNNReal = 0}
  have hbdd₁ : BddAbove S₁ := ⟨(θ : ℝ), by rintro r (rfl | ⟨hr, _⟩); exacts [θ.coe_nonneg, hr.2.le]⟩
  have hbdd₂ : BddAbove S₂ := ⟨(θ : ℝ), fun _ ht ↦ ht.1.2⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨hr, happrox⟩)
    · exact le_csSup hbdd₂ ⟨⟨le_rfl, θ.coe_nonneg⟩, by simpa using h0⟩
    · obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr hr.2.le) (continuous_abs.comp hg_real).continuousOn
      have hgt0 : g t₀.toNNReal = 0 := abs_eq_zero.mp (le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ by
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          obtain ⟨q, hqr, hqθ, hqlt⟩ := happrox n
          have hle : |g t₀.toNNReal| ≤ |g ((q : ℝ)).toNNReal| := hmin ⟨hqr, hqθ⟩
          rw [toNNReal_coe_nnrat] at hle
          have hlt : ((n : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hn
          linarith) (abs_nonneg _))
      exact ht₀.1.trans (le_csSup hbdd₂ ⟨⟨hr.1.trans ht₀.1, ht₀.2⟩, hgt0⟩)
  · refine csSup_le ⟨0, ⟨le_rfl, θ.coe_nonneg⟩, by simpa using h0⟩ fun t ⟨ht, hgt⟩ ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact le_csSup hbdd₁ (Or.inl rfl)
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      rcases le_or_gt r 0 with hr0 | hr0
      · exact hr0.trans (le_csSup hbdd₁ (Or.inl rfl))
      · refine le_csSup hbdd₁ (Or.inr ⟨⟨hr0.le, hr.trans_le ht.2⟩, fun n ↦ ?_⟩)
        have hopen : IsOpen ((fun s : ℝ ↦ |g s.toNNReal|) ⁻¹' Iio ((n : ℝ) + 1)⁻¹) :=
          isOpen_Iio.preimage (continuous_abs.comp hg_real)
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t
          (by simp only [mem_preimage, mem_Iio, hgt, abs_zero]; positivity)
        obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn
          (hr0.le.trans (le_max_left r (t - δ))) (max_lt hr (by linarith))
        have hdist : dist (q : ℝ) t < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right r (t - δ)]
        have hlt : |g ((q : ℝ)).toNNReal| < ((n : ℝ) + 1)⁻¹ := hball hdist
        rw [toNNReal_coe_nnrat] at hlt
        exact ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans ht.2, hlt⟩

private lemma measurable_ratLastZero (θ : ℝ≥0) : Measurable (ratLastZero θ) := by
  refine measurable_sup_antitone (fun f r₁ r₂ _ hle h n ↦ ?_) (fun u _ ↦ ?_)
  · obtain ⟨q, hqr, hqθ, hqlt⟩ := h n; exact ⟨q, hle.trans hqr, hqθ, hqlt⟩
  · have hset : {f : ℚ≥0 → ℝ | ∀ n : ℕ, ∃ q : ℚ≥0, u ≤ (q : ℝ) ∧ (q : ℝ) ≤ θ ∧
        |f q| < ((n : ℝ) + 1)⁻¹} =
        ⋂ n : ℕ, ⋃ q : ℚ≥0, if u ≤ (q : ℝ) ∧ (q : ℝ) ≤ θ then
          {f : ℚ≥0 → ℝ | |f q| < ((n : ℝ) + 1)⁻¹} else ∅ := by
      ext f; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      refine forall_congr' fun n ↦ exists_congr fun q ↦ ?_
      by_cases hc : u ≤ (q : ℝ) ∧ (q : ℝ) ≤ θ
      · simp [hc]
      · simp only [hc, ↓reduceIte, mem_empty_iff_false, iff_false, not_and]
        exact fun h1 h2 _ ↦ hc ⟨h1, h2⟩
    rw [hset]; refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦ ?_
    split_ifs
    · exact measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply q))
        measurable_const
    · exact MeasurableSet.empty

private def ratArgmax (θ : ℝ≥0) (f : ℚ≥0 → ℝ) : ℝ :=
  sSup ({(0 : ℝ)} ∪ {r : ℝ | r ∈ Ico (0 : ℝ) θ ∧
    ∀ q₁ : ℚ≥0, (q₁ : ℝ) ≤ θ → ∀ n : ℕ,
      ∃ q₂ : ℚ≥0, r ≤ (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ θ ∧ f q₁ - ((n : ℝ) + 1)⁻¹ < f q₂})

private lemma ratArgmax_eq_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) (θ : ℝ≥0) :
    ratArgmax θ (fun q : ℚ≥0 ↦ g q) =
      sSup {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ ∀ s ∈ Icc (0 : ℝ) θ, g s.toNNReal ≤ g t.toNNReal} := by
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hsing : {t : ℝ | t ∈ Icc (0 : ℝ) (0 : ℝ≥0) ∧
        ∀ s ∈ Icc (0 : ℝ) (0 : ℝ≥0), g s.toNNReal ≤ g t.toNNReal} = {(0 : ℝ)} := by
      ext t; simp only [NNReal.coe_zero, Icc_self, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun s hs ↦ by rw [h, hs]⟩⟩
    rw [hsing, csSup_singleton]; simp [ratArgmax]
  have hθ_pos : (0 : ℝ) < θ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hθ0)
  have hg_real : Continuous (fun t : ℝ ↦ g t.toNNReal) := hg.comp continuous_real_toNNReal
  set S₁ : Set ℝ := {(0 : ℝ)} ∪ {r : ℝ | r ∈ Ico (0 : ℝ) θ ∧
    ∀ q₁ : ℚ≥0, (q₁ : ℝ) ≤ θ → ∀ n : ℕ,
      ∃ q₂ : ℚ≥0, r ≤ (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ θ ∧ g q₁ - ((n : ℝ) + 1)⁻¹ < g q₂}
  set S₂ : Set ℝ :=
    {t : ℝ | t ∈ Icc (0 : ℝ) θ ∧ ∀ s ∈ Icc (0 : ℝ) θ, g s.toNNReal ≤ g t.toNNReal}
  have hbdd₁ : BddAbove S₁ := ⟨(θ : ℝ), by rintro r (rfl | ⟨hr, _⟩); exacts [θ.coe_nonneg, hr.2.le]⟩
  obtain ⟨t₀, ht₀, hmax₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr θ.coe_nonneg) hg_real.continuousOn
  have hbdd₂ : BddAbove S₂ := ⟨(θ : ℝ), fun _ ht ↦ ht.1.2⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨hr, happrox⟩)
    · exact ht₀.1.trans (le_csSup hbdd₂ ⟨ht₀, fun s hs ↦ hmax₀ hs⟩)
    · obtain ⟨t₁, ht₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr hr.2.le) hg_real.continuousOn
      have ht₁_global : ∀ s ∈ Icc (0 : ℝ) θ, g s.toNNReal ≤ g t₁.toNNReal := fun s hs ↦
        le_of_forall_pos_le_add fun ε hε ↦ by
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
            (isOpen_Ioi.preimage hg_real) s (show g s.toNNReal - ε / 2 < g s.toNNReal by linarith)
          have hlo : max (0 : ℝ) (s - δ) < min (θ : ℝ) (s + δ) :=
            lt_min (max_lt hθ_pos (by linarith [hs.2])) (max_lt (by linarith [hs.1]) (by linarith))
          obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_nnrat_btwn (le_max_left 0 (s - δ)) hlo
          have hdist : dist (q₁ : ℝ) s < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [le_max_right (0 : ℝ) (s - δ), min_le_right (θ : ℝ) (s + δ)]
          have hgs_q₁ : g s.toNNReal - ε / 2 < g (q₁ : ℝ).toNNReal := hball hdist
          rw [toNNReal_coe_nnrat] at hgs_q₁
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
          obtain ⟨q₂, hq₂_r, hq₂_θ, hq₂_gt⟩ := happrox q₁ (hq₁_hi.le.trans (min_le_left _ _)) n
          have hq₂_le : g (q₂ : ℝ).toNNReal ≤ g t₁.toNNReal := hmax₁ ⟨hq₂_r, hq₂_θ⟩
          rw [toNNReal_coe_nnrat] at hq₂_le
          have hn' : ((n : ℝ) + 1)⁻¹ < ε / 2 := by simpa [one_div] using hn
          linarith
      exact ht₁.1.trans (le_csSup hbdd₂ ⟨⟨hr.1.trans ht₁.1, ht₁.2⟩, ht₁_global⟩)
  · refine csSup_le ⟨t₀, ht₀, fun s hs ↦ hmax₀ hs⟩ fun t ⟨ht, hmax_t⟩ ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact le_csSup hbdd₁ (Or.inl rfl)
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      rcases le_or_gt r 0 with hr0 | hr0
      · exact hr0.trans (le_csSup hbdd₁ (Or.inl rfl))
      · refine le_csSup hbdd₁ (Or.inr ⟨⟨hr0.le, hr.trans_le ht.2⟩, fun q₁ hq₁ n ↦ ?_⟩)
        have hpos_n : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hg_real) t
          (show g t.toNNReal - ((n : ℝ) + 1)⁻¹ < g t.toNNReal by linarith)
        obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_nnrat_btwn
          (hr0.le.trans (le_max_left r (t - δ))) (max_lt hr (by linarith))
        have hdist : dist (q₂ : ℝ) t < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right r (t - δ)]
        have hgt : g t.toNNReal - ((n : ℝ) + 1)⁻¹ < g (q₂ : ℝ).toNNReal := hball hdist
        rw [toNNReal_coe_nnrat] at hgt
        have hq₁_le : g (q₁ : ℝ).toNNReal ≤ g t.toNNReal :=
          hmax_t (q₁ : ℝ) ⟨NNRat.cast_nonneg q₁, hq₁⟩
        rw [toNNReal_coe_nnrat] at hq₁_le
        exact ⟨q₂, (le_max_left _ _).trans hq₂_lo.le, hq₂_hi.le.trans ht.2, by linarith⟩

private lemma measurable_ratArgmax (θ : ℝ≥0) : Measurable (ratArgmax θ) := by
  refine measurable_sup_antitone (fun f r₁ r₂ _ hle h q₁ hq₁ n ↦ ?_) (fun u _ ↦ ?_)
  · obtain ⟨q₂, hq₂_r, hq₂_θ, hlt⟩ := h q₁ hq₁ n; exact ⟨q₂, hle.trans hq₂_r, hq₂_θ, hlt⟩
  · have hset : {f : ℚ≥0 → ℝ | ∀ q₁ : ℚ≥0, (q₁ : ℝ) ≤ θ → ∀ n : ℕ,
        ∃ q₂ : ℚ≥0, u ≤ (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ θ ∧ f q₁ - ((n : ℝ) + 1)⁻¹ < f q₂} =
        ⋂ q₁ : ℚ≥0, if (q₁ : ℝ) ≤ θ then
          ⋂ n : ℕ, ⋃ q₂ : ℚ≥0, if u ≤ (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ θ then
            {f : ℚ≥0 → ℝ | f q₁ - ((n : ℝ) + 1)⁻¹ < f q₂} else ∅
        else univ := by
      ext f; simp only [mem_ofPred_eq, mem_iInter]
      refine forall_congr' fun q₁ ↦ ?_
      by_cases hq₁ : (q₁ : ℝ) ≤ θ
      · simp only [hq₁, ↓reduceIte, true_imp_iff, mem_iInter, mem_iUnion]
        refine forall_congr' fun n ↦ exists_congr fun q₂ ↦ ?_
        by_cases hc : u ≤ (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ θ
        · simp [hc]
        · simp only [hc, ↓reduceIte, mem_empty_iff_false, iff_false, not_and]
          exact fun h1 h2 _ ↦ hc ⟨h1, h2⟩
      · simp [hq₁]
    rw [hset]; refine MeasurableSet.iInter fun q₁ ↦ ?_
    split_ifs
    · refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q₂ ↦ ?_
      split_ifs
      · exact measurableSet_lt ((measurable_pi_apply q₁).sub measurable_const)
          (measurable_pi_apply q₂)
      · exact MeasurableSet.empty
    · exact MeasurableSet.univ

end RationalRepresentation

/-! ### 3. Measurability, Scaling, and Distributional Invariance -/

section MeasurabilityAndScaling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Rescaling a pre-Brownian motion by `0 < θ` preserves `IsPreBrownianReal`. -/
theorem IsPreBrownianReal.scaledBrownian (hW : IsPreBrownianReal W P) {θ : ℝ≥0} (hθ : 0 < θ) :
    IsPreBrownianReal (ProbabilityTheory.scaledBrownian θ W) P :=
  hW.smul hθ.ne'

/-- Rescaling a Brownian motion by `0 < θ` preserves `IsBrownianReal`. -/
theorem IsBrownianReal.scaledBrownian (hW : IsBrownianReal W P) {θ : ℝ≥0} (hθ : 0 < θ) :
    IsBrownianReal (ProbabilityTheory.scaledBrownian θ W) P :=
  hW.smul hθ.ne'

/-- `brownianPosTime W θ` is Borel measurable whenever every coordinate `W t` is measurable and
every sample path is continuous. -/
@[fun_prop]
theorem measurable_brownianPosTime (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω)) (θ : ℝ≥0) : Measurable (brownianPosTime W θ) := by
  have heq : brownianPosTime W θ = ratPosTime θ ∘ fun ω (q : ℚ≥0) ↦ W q ω :=
    funext fun ω ↦ (ratPosTime_eq_of_continuous (hcont ω) θ).symm
  rw [heq]; exact (measurable_ratPosTime θ).comp (Measurable.of_eval fun q ↦ hmeas q)

/-- `brownianLastZero W θ` is Borel measurable whenever every coordinate `W t` is measurable,
every sample path is continuous, and `W 0 ω = 0` for all `ω`. -/
@[fun_prop]
theorem measurable_brownianLastZero (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) (θ : ℝ≥0) :
    Measurable (brownianLastZero W θ) := by
  have heq : brownianLastZero W θ = ratLastZero θ ∘ fun ω (q : ℚ≥0) ↦ W q ω :=
    funext fun ω ↦ (ratLastZero_eq_of_continuous (hcont ω) (h0 ω) θ).symm
  rw [heq]; exact (measurable_ratLastZero θ).comp (Measurable.of_eval fun q ↦ hmeas q)

/-- `brownianArgmax W θ` is Borel measurable whenever every coordinate `W t` is measurable and
every sample path is continuous. -/
@[fun_prop]
theorem measurable_brownianArgmax (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω)) (θ : ℝ≥0) : Measurable (brownianArgmax W θ) := by
  have heq : brownianArgmax W θ = ratArgmax θ ∘ fun ω (q : ℚ≥0) ↦ W q ω :=
    funext fun ω ↦ (ratArgmax_eq_of_continuous (hcont ω) θ).symm
  rw [heq]; exact (measurable_ratArgmax θ).comp (Measurable.of_eval fun q ↦ hmeas q)

/-- Two pre-Brownian motions have identically distributed families of rational-time evaluations
`ω ↦ (q : ℚ≥0) ↦ W q ω`. -/
theorem IsPreBrownianReal.identDistrib_eval_rat
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P₁) (hW₂ : IsPreBrownianReal W₂ P₂)
    (hmeas₁ : ∀ t, Measurable (W₁ t)) (hmeas₂ : ∀ t, Measurable (W₂ t)) :
    IdentDistrib (fun ω (q : ℚ≥0) ↦ W₁ q ω) (fun ω (q : ℚ≥0) ↦ W₂ q ω) P₁ P₂ := by
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  have := (hW₂.hasLaw_eval 0).isProbabilityMeasure
  have hm₁ : Measurable (fun ω (q : ℚ≥0) ↦ W₁ q ω) := Measurable.of_eval fun q ↦ hmeas₁ q
  have hm₂ : Measurable (fun ω (q : ℚ≥0) ↦ W₂ q ω) := Measurable.of_eval fun q ↦ hmeas₂ q
  refine ⟨hm₁.aemeasurable, hm₂.aemeasurable, ?_⟩
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℚ≥0 ↦ ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro A hA
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
    let ι : ℚ≥0 ↪ ℝ≥0 := ⟨((↑) : ℚ≥0 → ℝ≥0), NNRat.cast_injective⟩
    let s' : Finset ℝ≥0 := s.map ι
    let eqv : s ≃ s' := Equiv.ofBijective
      (fun q : s ↦ (⟨(q.1 : ℝ≥0), Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩ : s'))
      ⟨fun _ _ h ↦ Subtype.ext (NNRat.cast_injective (congrArg Subtype.val h)),
       fun ⟨_, ht⟩ ↦ by obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp ht; exact ⟨⟨q, hq⟩, rfl⟩⟩
    let e : (∀ q : s, ℝ) ≃ᵐ (∀ t : s', ℝ) := MeasurableEquiv.piCongrLeft (fun _ : s' ↦ ℝ) eqv
    have hpre₁ : (fun ω (q : ℚ≥0) ↦ W₁ q ω) ⁻¹' cylinder s S =
        (fun ω ↦ s'.restrict (W₁ · ω)) ⁻¹' (e.symm ⁻¹' S) := by
      ext ω; simp only [mem_preimage, mem_cylinder]
      have hres : s.restrict (fun q : ℚ≥0 ↦ W₁ q ω) = e.symm (s'.restrict (W₁ · ω)) := by
        ext q; change W₁ (q.1 : ℝ≥0) ω = s'.restrict (W₁ · ω) (eqv q); rfl
      rw [hres]
    have hpre₂ : (fun ω (q : ℚ≥0) ↦ W₂ q ω) ⁻¹' cylinder s S =
        (fun ω ↦ s'.restrict (W₂ · ω)) ⁻¹' (e.symm ⁻¹' S) := by
      ext ω; simp only [mem_preimage, mem_cylinder]
      have hres : s.restrict (fun q : ℚ≥0 ↦ W₂ q ω) = e.symm (s'.restrict (W₂ · ω)) := by
        ext q; change W₂ (q.1 : ℝ≥0) ω = s'.restrict (W₂ · ω) (eqv q); rfl
      rw [hres]
    rw [Measure.map_apply hm₁ hS.cylinder, Measure.map_apply hm₂ hS.cylinder, hpre₁, hpre₂]
    have heS : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
    have hm_s₁ : Measurable (fun ω ↦ s'.restrict (W₁ · ω)) := Measurable.of_eval fun t ↦ hmeas₁ t.1
    have hm_s₂ : Measurable (fun ω ↦ s'.restrict (W₂ · ω)) := Measurable.of_eval fun t ↦ hmeas₂ t.1
    rw [← Measure.map_apply hm_s₁ heS, ← Measure.map_apply hm_s₂ heS,
      (hW₁.hasLaw s').map_eq, (hW₂.hasLaw s').map_eq]
  · rw [Measure.map_apply hm₁ MeasurableSet.univ, Measure.map_apply hm₂ MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ, measure_univ]

/-- Pathwise Brownian scaling of `brownianPosTime`: for `0 < θ`,
`brownianPosTime W θ ω = θ * brownianPosTime (scaledBrownian θ W) 1 ω`. -/
theorem brownianPosTime_eq_mul_scaledBrownian (W : ℝ≥0 → Ω → ℝ) {θ : ℝ≥0}
    (hθ : 0 < θ) (ω : Ω) :
    brownianPosTime W θ ω = (θ : ℝ) * brownianPosTime (scaledBrownian θ W) 1 ω := by
  have hθ_pos : (0 : ℝ) < θ := NNReal.coe_pos.mpr hθ
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (θ : ℝ) := Real.sqrt_pos.mpr hθ_pos
  have hset : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ scaledBrownian θ W t.toNNReal ω} =
      (fun t : ℝ ↦ (θ : ℝ) * t) ⁻¹' {s : ℝ | s ∈ Icc (0 : ℝ) θ ∧ 0 ≤ W s.toNNReal ω} := by
    ext t; simp only [mem_ofPred_eq, mem_preimage, mem_Icc, scaledBrownian_apply]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, hW⟩
      have hmul : ((θ : ℝ) * t).toNNReal = θ * t.toNNReal := by
        ext; simp [Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ (mul_nonneg hθ_pos.le ht0)]
      exact ⟨⟨by positivity, by nlinarith⟩,
        hmul ▸ nonneg_of_mul_nonneg_right hW (inv_pos.mpr hsqrt_pos)⟩
    · rintro ⟨⟨h0, h1⟩, hW⟩
      have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right h0 hθ_pos
      have hmul : ((θ : ℝ) * t).toNNReal = θ * t.toNNReal := by
        ext; simp [Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ (mul_nonneg hθ_pos.le ht0)]
      rw [hmul] at hW
      exact ⟨⟨ht0, by nlinarith⟩, mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) hW⟩
  rw [brownianPosTime_def, brownianPosTime_def]; simp only [NNReal.coe_one]; rw [hset]
  have hvol := Measure.addHaar_preimage_smul (μ := (volume : Measure ℝ))
    (r := (θ : ℝ)) hθ_pos.ne' {s : ℝ | s ∈ Icc (0 : ℝ) θ ∧ 0 ≤ W s.toNNReal ω}
  simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hθ_pos)] at hvol
  have hreal : volume.real ((fun t : ℝ ↦ (θ : ℝ) * t) ⁻¹'
      {s : ℝ | s ∈ Icc (0 : ℝ) θ ∧ 0 ≤ W s.toNNReal ω}) =
      (θ : ℝ)⁻¹ * volume.real {s : ℝ | s ∈ Icc (0 : ℝ) θ ∧ 0 ≤ W s.toNNReal ω} := by
    simp only [Measure.real, hvol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hθ_pos.le)]
  rw [hreal, ← mul_assoc, mul_inv_cancel₀ hθ_pos.ne', one_mul]

/-- Pathwise Brownian scaling of `brownianLastZero`: for `0 < θ`,
`brownianLastZero W θ ω = θ * brownianLastZero (scaledBrownian θ W) 1 ω`. -/
theorem brownianLastZero_eq_mul_scaledBrownian (W : ℝ≥0 → Ω → ℝ) {θ : ℝ≥0}
    (hθ : 0 < θ) (ω : Ω) :
    brownianLastZero W θ ω = (θ : ℝ) * brownianLastZero (scaledBrownian θ W) 1 ω := by
  have hθ_pos : (0 : ℝ) < θ := NNReal.coe_pos.mpr hθ
  have hsqrt_ne : (Real.sqrt (θ : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hθ_pos).ne'
  have himg : {s : ℝ | s ∈ Icc (0 : ℝ) θ ∧ W s.toNNReal ω = 0} =
      (θ : ℝ) • {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ scaledBrownian θ W t.toNNReal ω = 0} := by
    ext s; simp only [mem_ofPred_eq, mem_smul_set, smul_eq_mul, mem_Icc, scaledBrownian_apply]
    constructor
    · rintro ⟨⟨hs0, hsθ⟩, hW⟩
      refine ⟨s / (θ : ℝ), ⟨⟨div_nonneg hs0 hθ_pos.le, (div_le_one hθ_pos).mpr hsθ⟩, ?_⟩,
        mul_div_cancel₀ s hθ_pos.ne'⟩
      have hmul : θ * (s / (θ : ℝ)).toNNReal = s.toNNReal := by
        ext; simp [Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ (div_nonneg hs0 hθ_pos.le),
          mul_div_cancel₀ s hθ_pos.ne']
      rw [hmul, hW, mul_zero]
    · rintro ⟨t, ⟨⟨ht0, ht1⟩, hW⟩, rfl⟩
      have hmul : ((θ : ℝ) * t).toNNReal = θ * t.toNNReal := by
        ext; simp [Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ (mul_nonneg hθ_pos.le ht0)]
      exact ⟨⟨mul_nonneg hθ_pos.le ht0, by nlinarith⟩,
        hmul ▸ (mul_eq_zero.mp hW).resolve_left hsqrt_ne⟩
  rw [brownianLastZero_def, brownianLastZero_def]; simp only [NNReal.coe_one]
  rw [himg, Real.sSup_smul_of_nonneg hθ_pos.le, smul_eq_mul]

/-- Pathwise Brownian scaling of `brownianArgmax`: for `0 < θ`,
`brownianArgmax W θ ω = θ * brownianArgmax (scaledBrownian θ W) 1 ω`. -/
theorem brownianArgmax_eq_mul_scaledBrownian (W : ℝ≥0 → Ω → ℝ) {θ : ℝ≥0}
    (hθ : 0 < θ) (ω : Ω) :
    brownianArgmax W θ ω = (θ : ℝ) * brownianArgmax (scaledBrownian θ W) 1 ω := by
  have hθ_pos : (0 : ℝ) < θ := NNReal.coe_pos.mpr hθ
  have hsqrt_pos : (0 : ℝ) < (Real.sqrt (θ : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hθ_pos)
  have himg : {s : ℝ | s ∈ Icc (0 : ℝ) θ ∧ ∀ r ∈ Icc (0 : ℝ) θ, W r.toNNReal ω ≤ W s.toNNReal ω} =
      (θ : ℝ) • {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
        ∀ u ∈ Icc (0 : ℝ) 1,
          scaledBrownian θ W u.toNNReal ω ≤ scaledBrownian θ W t.toNNReal ω} := by
    ext s; simp only [mem_ofPred_eq, mem_smul_set, smul_eq_mul, mem_Icc, scaledBrownian_apply]
    constructor
    · rintro ⟨⟨hs0, hsθ⟩, hmax⟩
      refine ⟨s / (θ : ℝ), ⟨⟨div_nonneg hs0 hθ_pos.le, (div_le_one hθ_pos).mpr hsθ⟩, ?_⟩,
        mul_div_cancel₀ s hθ_pos.ne'⟩
      intro u ⟨hu0, hu1⟩
      have hmul_s : θ * (s / (θ : ℝ)).toNNReal = s.toNNReal := by
        ext; simp [Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ (div_nonneg hs0 hθ_pos.le),
          mul_div_cancel₀ s hθ_pos.ne']
      have hmul_u : ((θ : ℝ) * u).toNNReal = θ * u.toNNReal := by
        ext; simp [Real.coe_toNNReal _ hu0, Real.coe_toNNReal _ (mul_nonneg hθ_pos.le hu0)]
      rw [hmul_s, ← hmul_u]
      exact mul_le_mul_of_nonneg_left
        (hmax ((θ : ℝ) * u) ⟨mul_nonneg hθ_pos.le hu0, by nlinarith⟩) hsqrt_pos.le
    · rintro ⟨t, ⟨⟨ht0, ht1⟩, hmax⟩, rfl⟩
      refine ⟨⟨mul_nonneg hθ_pos.le ht0, by nlinarith⟩, fun r ⟨hr0, hrθ⟩ ↦ ?_⟩
      have hmul_t : ((θ : ℝ) * t).toNNReal = θ * t.toNNReal := by
        ext; simp [Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ (mul_nonneg hθ_pos.le ht0)]
      have hmul_r : θ * (r / (θ : ℝ)).toNNReal = r.toNNReal := by
        ext; simp [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ (div_nonneg hr0 hθ_pos.le),
          mul_div_cancel₀ r hθ_pos.ne']
      have hle := hmax (r / (θ : ℝ)) ⟨div_nonneg hr0 hθ_pos.le, (div_le_one hθ_pos).mpr hrθ⟩
      rw [hmul_r] at hle; rw [hmul_t]
      exact le_of_mul_le_mul_left hle hsqrt_pos
  rw [brownianArgmax_def, brownianArgmax_def]; simp only [NNReal.coe_one]
  rw [himg, Real.sSup_smul_of_nonneg hθ_pos.le, smul_eq_mul]

private lemma identDistrib_of_comp_ae {Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {f₁ g₁ : Ω₁ → ℝ} {f₂ g₂ : Ω₂ → ℝ}
    (hid : IdentDistrib f₁ f₂ P₁ P₂) (h₁ : f₁ =ᵐ[P₁] g₁) (h₂ : f₂ =ᵐ[P₂] g₂) :
    IdentDistrib g₁ g₂ P₁ P₂ :=
  (IdentDistrib.of_ae_eq hid.aemeasurable_fst h₁).symm.trans
    (hid.trans (IdentDistrib.of_ae_eq hid.aemeasurable_snd h₂))

/-- Any two Brownian motions with measurable coordinates have identically distributed positive
occupation times `brownianPosTime · θ`. -/
theorem IsBrownianReal.identDistrib_brownianPosTime
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : IsBrownianReal W₁ P₁) (hW₂ : IsBrownianReal W₂ P₂)
    (hmeas₁ : ∀ t, Measurable (W₁ t)) (hmeas₂ : ∀ t, Measurable (W₂ t)) (θ : ℝ≥0) :
    IdentDistrib (brownianPosTime W₁ θ) (brownianPosTime W₂ θ) P₁ P₂ :=
  identDistrib_of_comp_ae
    ((hW₁.toIsPreBrownianReal.identDistrib_eval_rat hW₂.toIsPreBrownianReal
      hmeas₁ hmeas₂).comp (measurable_ratPosTime θ))
    (hW₁.cont.mono fun _ hω ↦ ratPosTime_eq_of_continuous hω θ)
    (hW₂.cont.mono fun _ hω ↦ ratPosTime_eq_of_continuous hω θ)

/-- Brownian scaling in law for `brownianPosTime`: for `0 < θ`,
`brownianPosTime W θ` has the same distribution as `θ * brownianPosTime W 1`. -/
theorem IsBrownianReal.identDistrib_brownianPosTime_mul
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) {θ : ℝ≥0} (hθ : 0 < θ) :
    IdentDistrib (brownianPosTime W θ) (fun ω ↦ (θ : ℝ) * brownianPosTime W 1 ω) P P := by
  have hid := ((hW.scaledBrownian hθ).identDistrib_brownianPosTime hW
    (fun t ↦ (hmeas (θ * t)).const_mul _) hmeas 1).comp (measurable_const_mul (θ : ℝ))
  have heq : (fun ω ↦ (θ : ℝ) * brownianPosTime (ProbabilityTheory.scaledBrownian θ W) 1 ω) =
      brownianPosTime W θ := funext fun ω ↦ (brownianPosTime_eq_mul_scaledBrownian W hθ ω).symm
  simpa only [Function.comp_def, heq] using hid

/-- Any two Brownian motions with measurable coordinates have identically distributed last zero
times `brownianLastZero · θ`. -/
theorem IsBrownianReal.identDistrib_brownianLastZero
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : IsBrownianReal W₁ P₁) (hW₂ : IsBrownianReal W₂ P₂)
    (hmeas₁ : ∀ t, Measurable (W₁ t)) (hmeas₂ : ∀ t, Measurable (W₂ t)) (θ : ℝ≥0) :
    IdentDistrib (brownianLastZero W₁ θ) (brownianLastZero W₂ θ) P₁ P₂ :=
  identDistrib_of_comp_ae
    ((hW₁.toIsPreBrownianReal.identDistrib_eval_rat hW₂.toIsPreBrownianReal
      hmeas₁ hmeas₂).comp (measurable_ratLastZero θ))
    (by filter_upwards [hW₁.cont, hW₁.eval_zero_ae_eq_zero] with ω hω h0
        exact ratLastZero_eq_of_continuous hω h0 θ)
    (by filter_upwards [hW₂.cont, hW₂.eval_zero_ae_eq_zero] with ω hω h0
        exact ratLastZero_eq_of_continuous hω h0 θ)

/-- Brownian scaling in law for `brownianLastZero`: for `0 < θ`,
`brownianLastZero W θ` has the same distribution as `θ * brownianLastZero W 1`. -/
theorem IsBrownianReal.identDistrib_brownianLastZero_mul
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) {θ : ℝ≥0} (hθ : 0 < θ) :
    IdentDistrib (brownianLastZero W θ) (fun ω ↦ (θ : ℝ) * brownianLastZero W 1 ω) P P := by
  have hid := ((hW.scaledBrownian hθ).identDistrib_brownianLastZero hW
    (fun t ↦ (hmeas (θ * t)).const_mul _) hmeas 1).comp (measurable_const_mul (θ : ℝ))
  have heq : (fun ω ↦ (θ : ℝ) * brownianLastZero (ProbabilityTheory.scaledBrownian θ W) 1 ω) =
      brownianLastZero W θ := funext fun ω ↦ (brownianLastZero_eq_mul_scaledBrownian W hθ ω).symm
  simpa only [Function.comp_def, heq] using hid

/-- Any two Brownian motions with measurable coordinates have identically distributed argmax times
`brownianArgmax · θ`. -/
theorem IsBrownianReal.identDistrib_brownianArgmax
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : IsBrownianReal W₁ P₁) (hW₂ : IsBrownianReal W₂ P₂)
    (hmeas₁ : ∀ t, Measurable (W₁ t)) (hmeas₂ : ∀ t, Measurable (W₂ t)) (θ : ℝ≥0) :
    IdentDistrib (brownianArgmax W₁ θ) (brownianArgmax W₂ θ) P₁ P₂ :=
  identDistrib_of_comp_ae
    ((hW₁.toIsPreBrownianReal.identDistrib_eval_rat hW₂.toIsPreBrownianReal
      hmeas₁ hmeas₂).comp (measurable_ratArgmax θ))
    (hW₁.cont.mono fun _ hω ↦ ratArgmax_eq_of_continuous hω θ)
    (hW₂.cont.mono fun _ hω ↦ ratArgmax_eq_of_continuous hω θ)

/-- Brownian scaling in law for `brownianArgmax`: for `0 < θ`,
`brownianArgmax W θ` has the same distribution as `θ * brownianArgmax W 1`. -/
theorem IsBrownianReal.identDistrib_brownianArgmax_mul
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) {θ : ℝ≥0} (hθ : 0 < θ) :
    IdentDistrib (brownianArgmax W θ) (fun ω ↦ (θ : ℝ) * brownianArgmax W 1 ω) P P := by
  have hid := ((hW.scaledBrownian hθ).identDistrib_brownianArgmax hW
    (fun t ↦ (hmeas (θ * t)).const_mul _) hmeas 1).comp (measurable_const_mul (θ : ℝ))
  have heq : (fun ω ↦ (θ : ℝ) * brownianArgmax (ProbabilityTheory.scaledBrownian θ W) 1 ω) =
      brownianArgmax W θ := funext fun ω ↦ (brownianArgmax_eq_mul_scaledBrownian W hθ ω).symm
  simpa only [Function.comp_def, heq] using hid

end MeasurabilityAndScaling

/-! ### 4. Independent Folded-Normal Ratio Arcsine Lemma -/

section FoldedNormalArcsine

private lemma hasDerivAt_neg_inv_two_mul_exp {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -(2 * c)⁻¹ * Real.exp (-c * y ^ 2))
      (x * Real.exp (-c * x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -c * y ^ 2) (-c * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul (-c))
  convert h1.exp.const_mul (-(2 * c)⁻¹) using 1
  field_simp [hc.ne']

private lemma tendsto_neg_inv_two_mul_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ -(2 * c)⁻¹ * Real.exp (-c * x ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ c * x ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
  simpa using hexp.const_mul (-(2 * c)⁻¹)

private lemma integral_Ioi_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-c * x ^ 2) = (2 * c)⁻¹ := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ ↦ hasDerivAt_neg_inv_two_mul_exp hc x)
    (fun x hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_pos _).le)
    (tendsto_neg_inv_two_mul_exp hc)

private lemma lintegral_Ioc_changeVar_mul {x : ℝ} (hx0 : 0 < x) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y in Ioc (0 : ℝ) x, f y = ∫⁻ w in Ioc (0 : ℝ) 1, ENNReal.ofReal x * f (w * x) := by
  have hmap := Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hx0.ne'
  simp only [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hx0)] at hmap
  have hind_meas : Measurable ((Ioc (0 : ℝ) x).indicator f) := hf.indicator measurableSet_Ioc
  have heq : ∫⁻ y, (Ioc (0 : ℝ) x).indicator f y ∂volume =
      ENNReal.ofReal x * ∫⁻ w, (Ioc (0 : ℝ) x).indicator f (x * w) ∂volume := by
    have h1 := lintegral_map (μ := (volume : Measure ℝ)) hind_meas (measurable_const_mul x)
    rw [show (fun w : ℝ ↦ x * w) = (x • ·) from rfl, hmap, lintegral_smul_measure] at h1
    rw [← h1, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hx0.le, mul_inv_cancel₀ hx0.ne',
      ENNReal.ofReal_one, one_mul]
  have hcomp : Measurable (fun w : ℝ ↦ (Ioc (0 : ℝ) x).indicator f (x * w)) :=
    hind_meas.comp (measurable_const_mul x)
  rw [← lintegral_indicator measurableSet_Ioc, heq, ← lintegral_const_mul _ hcomp,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w ∈ Ioc (0 : ℝ) 1
  · have hxw : x * w ∈ Ioc (0 : ℝ) x := ⟨mul_pos hx0 hw.1, by nlinarith [hw.2]⟩
    rw [indicator_of_mem hw, indicator_of_mem hxw, mul_comm x w]
  · have hxw : x * w ∉ Ioc (0 : ℝ) x :=
      fun h ↦ hw ⟨pos_of_mul_pos_right h.1 hx0.le, by nlinarith [h.2]⟩
    rw [indicator_of_notMem hw, indicator_of_notMem hxw, mul_zero]

private lemma lintegral_Ioi_foldedNormalPDF_mul_scale {t w : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hw0 : 0 < w) :
    (∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (x * foldedNormalPDFReal 0 (Real.sqrt t) x *
        foldedNormalPDFReal 0 (Real.sqrt (1 - t)) (w * x))) =
    ENNReal.ofReal ((2 / Real.pi) * (Real.sqrt (t * (1 - t)) / (1 - t + t * w ^ 2))) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hsX : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsY : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt
  set c : ℝ := 1 / (2 * t) + w ^ 2 / (2 * (1 - t))
  have hc_pos : 0 < c := by positivity
  have hfactor : ∀ x ∈ Ioi (0 : ℝ),
      x * foldedNormalPDFReal 0 (Real.sqrt t) x *
        foldedNormalPDFReal 0 (Real.sqrt (1 - t)) (w * x) =
      (2 / (Real.pi * Real.sqrt (t * (1 - t)))) * (x * Real.exp (-c * x ^ 2)) := fun x hx ↦ by
    rw [foldedNormalPDFReal_of_pos hsX hx, foldedNormalPDFReal_of_pos hsY (mul_pos hw0 hx)]
    simp only [sub_zero, add_zero, Real.sq_sqrt ht0.le, Real.sq_sqrt h1mt.le]
    have hrad : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hsqrt_prod : Real.sqrt t * Real.sqrt (1 - t) = Real.sqrt (t * (1 - t)) :=
      (Real.sqrt_mul ht0.le (1 - t)).symm
    have hexp_eq :
        Real.exp (-x ^ 2 / (2 * t)) * Real.exp (-(w * x) ^ 2 / (2 * (1 - t))) =
          Real.exp (-c * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; simp only [c]; field_simp [ht0.ne', h1mt.ne']; ring
    have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have ht1mt_ne : Real.sqrt (t * (1 - t)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ht0 h1mt)).ne'
    calc x * ((Real.sqrt (2 * Real.pi) * Real.sqrt t)⁻¹ *
          (Real.exp (-x ^ 2 / (2 * t)) + Real.exp (-x ^ 2 / (2 * t)))) *
        ((Real.sqrt (2 * Real.pi) * Real.sqrt (1 - t))⁻¹ *
          (Real.exp (-(w * x) ^ 2 / (2 * (1 - t))) +
            Real.exp (-(w * x) ^ 2 / (2 * (1 - t)))))
        = (4 / ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
            (Real.sqrt t * Real.sqrt (1 - t)))) *
          (x * (Real.exp (-x ^ 2 / (2 * t)) * Real.exp (-(w * x) ^ 2 / (2 * (1 - t))))) := by
          field_simp [h2pi_ne, hsX.ne', hsY.ne']; ring
      _ = (2 / (Real.pi * Real.sqrt (t * (1 - t)))) * (x * Real.exp (-c * x ^ 2)) := by
          rw [hrad, hsqrt_prod, hexp_eq]; field_simp [Real.pi_ne_zero, ht1mt_ne]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congrArg ENNReal.ofReal (hfactor x hx)]
  have hint_x : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-c * x ^ 2)) (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_neg_inv_two_mul_exp hc_pos x)
      (fun x hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_pos _).le)
      (tendsto_neg_inv_two_mul_exp hc_pos)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_x.const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (by positivity) (mul_nonneg (le_of_lt hx) (Real.exp_pos _).le)),
    integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq hc_pos]
  congr 1
  have hdenom : 2 * c = (1 - t + t * w ^ 2) / (t * (1 - t)) := by
    simp only [c]; field_simp [ht0.ne', h1mt.ne']
  have hpos_d : 0 < 1 - t + t * w ^ 2 := by positivity
  have hrad_pos : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr (mul_pos ht0 h1mt)
  rw [hdenom, inv_div]
  field_simp [Real.pi_ne_zero, hrad_pos.ne', hpos_d.ne']
  rw [Real.sq_sqrt (mul_pos ht0 h1mt).le]

/-- For independent half-normal variables `X ~ |N(0, t)|` and `Y ~ |N(0, 1 - t)|` with
`0 < t < 1`, the probability that `Y ≤ X` is `(2 / π) * arcsin (√t)`. -/
theorem measureReal_le_of_indepFun_foldedNormalMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hindep : IndepFun X Y P)
    (hX : HasLaw X (foldedNormalMeasure 0 (Real.sqrt t)) P)
    (hY : HasLaw Y (foldedNormalMeasure 0 (Real.sqrt (1 - t))) P) :
    P.real {ω | Y ω ≤ X ω} = 2 / Real.pi * Real.arcsin (Real.sqrt t) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hsX : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsY : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt
  have := isProbabilityMeasure_foldedNormalMeasure 0 hsX
  have := isProbabilityMeasure_foldedNormalMeasure 0 hsY
  have := hX.isProbabilityMeasure
  have hprod := hindep.hasLaw_prod hX hY
  have hmeas_S : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hP_eq : P {ω | Y ω ≤ X ω} =
      ((foldedNormalMeasure 0 (Real.sqrt t)).prod (foldedNormalMeasure 0 (Real.sqrt (1 - t))))
        {p : ℝ × ℝ | p.2 ≤ p.1} := by
    have hpre : {ω | Y ω ≤ X ω} = (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1} := rfl
    rw [hpre, ← hprod.map_eq, Measure.map_apply_of_aemeasurable hprod.aemeasurable hmeas_S]
  have h_prod_eval :
      ((foldedNormalMeasure 0 (Real.sqrt t)).prod (foldedNormalMeasure 0 (Real.sqrt (1 - t))))
        {p : ℝ × ℝ | p.2 ≤ p.1} =
        ENNReal.ofReal (2 / Real.pi * Real.arcsin (Real.sqrt t)) := by
    rw [Measure.prod_apply hmeas_S, foldedNormalMeasure_eq_withDensity,
      foldedNormalMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_foldedNormalPDF 0 (Real.sqrt t))
        (measurable_measure_prodMk_left hmeas_S)]
    have houter : (∫⁻ x, foldedNormalPDF 0 (Real.sqrt t) x *
          (volume.withDensity (foldedNormalPDF 0 (Real.sqrt (1 - t))))
            (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1})) =
        ∫⁻ x in Ioi (0 : ℝ), ∫⁻ w in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (x * foldedNormalPDFReal 0 (Real.sqrt t) x *
            foldedNormalPDFReal 0 (Real.sqrt (1 - t)) (w * x)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx0 : 0 < x
      · rw [indicator_of_mem hx0]
        change foldedNormalPDF 0 (Real.sqrt t) x *
            (volume.withDensity (foldedNormalPDF 0 (Real.sqrt (1 - t)))) {y : ℝ | y ≤ x} = _
        have hmeas_y : MeasurableSet {y : ℝ | y ≤ x} := measurableSet_Iic
        rw [withDensity_apply _ hmeas_y, ← lintegral_const_mul _ (measurable_foldedNormalPDF _ _)]
        have hIoc : ∫⁻ y in {y : ℝ | y ≤ x},
            foldedNormalPDF 0 (Real.sqrt t) x * foldedNormalPDF 0 (Real.sqrt (1 - t)) y =
            ∫⁻ y in Ioc (0 : ℝ) x,
              foldedNormalPDF 0 (Real.sqrt t) x * foldedNormalPDF 0 (Real.sqrt (1 - t)) y := by
          rw [← lintegral_indicator hmeas_y, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy0 : 0 < y
          · by_cases hyx : y ≤ x
            · rw [indicator_of_mem (s := {y : ℝ | y ≤ x}) hyx,
                indicator_of_mem (s := Ioc (0 : ℝ) x) ⟨hy0, hyx⟩]
            · rw [indicator_of_notMem (s := {y : ℝ | y ≤ x}) hyx,
                indicator_of_notMem (s := Ioc (0 : ℝ) x) (fun h ↦ hyx h.2)]
          · rw [indicator_of_notMem (s := Ioc (0 : ℝ) x) (fun h ↦ hy0 h.1)]
            by_cases hyx : y ≤ x
            · rw [indicator_of_mem (s := {y : ℝ | y ≤ x}) hyx,
                foldedNormalPDF_of_nonpos (not_lt.mp hy0), mul_zero]
            · rw [indicator_of_notMem (s := {y : ℝ | y ≤ x}) hyx]
        rw [hIoc, lintegral_Ioc_changeVar_mul hx0
          (f := fun y ↦ foldedNormalPDF 0 (Real.sqrt t) x * foldedNormalPDF 0 (Real.sqrt (1 - t)) y)
          (measurable_const.mul (measurable_foldedNormalPDF _ _))]
        refine setLIntegral_congr_fun measurableSet_Ioc fun w _ ↦ ?_
        rw [foldedNormalPDF_eq_ofReal, foldedNormalPDF_eq_ofReal, ← mul_assoc,
          ← ENNReal.ofReal_mul hx0.le,
          ← ENNReal.ofReal_mul (mul_nonneg hx0.le (foldedNormalPDFReal_nonneg _ _ _))]
      · rw [indicator_of_notMem (s := Ioi (0 : ℝ)) hx0,
          foldedNormalPDF_of_nonpos (not_lt.mp hx0), zero_mul]
    simp only [Pi.mul_apply]; rw [houter]
    have hmeas_2d : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 * foldedNormalPDFReal 0 (Real.sqrt t) p.1 *
          foldedNormalPDFReal 0 (Real.sqrt (1 - t)) (p.2 * p.1))) :=
      Measurable.ennreal_ofReal
        ((measurable_fst.mul ((measurable_foldedNormalPDFReal _ _).comp measurable_fst)).mul
          ((measurable_foldedNormalPDFReal _ _).comp (measurable_snd.mul measurable_fst)))
    rw [lintegral_lintegral_swap hmeas_2d.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioc fun w hw ↦
        lintegral_Ioi_foldedNormalPDF_mul_scale ht0 ht1 hw.1]
    let G : ℝ → ℝ := fun w ↦ (2 / Real.pi) * Real.arctan (Real.sqrt (t / (1 - t)) * w)
    have hG_deriv : ∀ w ∈ uIcc (0 : ℝ) 1,
        HasDerivAt G ((2 / Real.pi) * (Real.sqrt (t * (1 - t)) / (1 - t + t * w ^ 2))) w := by
      intro w _
      set a : ℝ := Real.sqrt (t / (1 - t))
      have h1 : HasDerivAt (fun u : ℝ ↦ a * u) a w := by
        simpa using (hasDerivAt_id w).const_mul a
      have hG' : HasDerivAt G ((2 / Real.pi) * (1 / (1 + (a * w) ^ 2) * a)) w :=
        ((Real.hasDerivAt_arctan (a * w)).comp w h1).const_mul (2 / Real.pi)
      convert hG' using 1
      have hpos_d : 0 < 1 - t + t * w ^ 2 := by positivity
      have ha_rel : a * (1 - t) = Real.sqrt (t * (1 - t)) := by
        simp only [a]; rw [Real.sqrt_div ht0.le, Real.sqrt_mul ht0.le]
        field_simp [hsY.ne']; rw [Real.sq_sqrt h1mt.le]
      have h_eq : a / (1 + (a * w) ^ 2) = Real.sqrt (t * (1 - t)) / (1 - t + t * w ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (div_pos ht0 h1mt).le, ← ha_rel]
        field_simp [h1mt.ne', hpos_d.ne']
      rw [one_div, mul_comm (1 + (a * w) ^ 2)⁻¹ a, ← div_eq_mul_inv, h_eq]
    have hcont_f : Continuous (fun w : ℝ ↦
        (2 / Real.pi) * (Real.sqrt (t * (1 - t)) / (1 - t + t * w ^ 2))) :=
      continuous_const.mul (continuous_const.div (by fun_prop) fun _ ↦ by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((hcont_f.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ by positivity),
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont_f.intervalIntegrable 0 1)]
    congr 1; simp only [G, mul_zero, Real.arctan_zero, mul_one, sub_zero]
    congr 1; rw [Real.arctan_eq_arcsin]; congr 1
    have h1plus : 1 + (Real.sqrt (t / (1 - t))) ^ 2 = (1 - t)⁻¹ := by
      rw [Real.sq_sqrt (div_pos ht0 h1mt).le]; field_simp [h1mt.ne']; ring
    rw [h1plus, Real.sqrt_inv, div_inv_eq_mul, Real.sqrt_div ht0.le, div_mul_cancel₀ _ hsY.ne']
  rw [Measure.real, hP_eq, h_prod_eval, ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg t))

/-- For independent half-normal variables `X ~ |N(0, t)|` and `Y ~ |N(0, 1 - t)|` with
`0 < t < 1`, the event `{X = Y}` has probability zero. -/
theorem measure_eq_zero_of_indepFun_foldedNormalMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hindep : IndepFun X Y P)
    (hX : HasLaw X (foldedNormalMeasure 0 (Real.sqrt t)) P)
    (hY : HasLaw Y (foldedNormalMeasure 0 (Real.sqrt (1 - t))) P) :
    P {ω | X ω = Y ω} = 0 := by
  have := isProbabilityMeasure_foldedNormalMeasure 0 (Real.sqrt_pos.mpr ht0)
  have := isProbabilityMeasure_foldedNormalMeasure 0 (Real.sqrt_pos.mpr (sub_pos.mpr ht1))
  have := hX.isProbabilityMeasure
  have hprod := hindep.hasLaw_prod hX hY
  have hmeas_D : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {ω | X ω = Y ω} = (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hprod.aemeasurable hmeas_D,
    hprod.map_eq, Measure.prod_apply hmeas_D]
  have hsec : ∀ x : ℝ, foldedNormalMeasure 0 (Real.sqrt (1 - t)) {y : ℝ | x = y} = 0 := fun x ↦ by
    have : {y : ℝ | x = y} = {x} := by ext y; simp [eq_comm]
    rw [this]; exact measure_singleton x
  simp_rw [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y : ℝ | x = y} from fun _ ↦ rfl,
    hsec, lintegral_zero]

end FoldedNormalArcsine

/-! ### 5. Bounded-Support Moment & Resolvent Determinacy, and Arcsine Resolvent -/

section MomentDeterminacyAndArcsineResolvent

/-- Two probability measures on `ℝ` supported almost everywhere on `[0, 1]` that share all
polynomial moments `∫ x^n dμ = ∫ x^n dν` are equal. -/
theorem eq_of_integral_pow_eq_of_ae_mem_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) :
    μ = ν := by
  have hexp : ∀ {ρ : Measure ℝ} [IsProbabilityMeasure ρ],
      (∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) →
      ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ρ := fun hρ ↦
    ⟨1, zero_lt_one, Integrable.mono' (g := fun _ : ℝ ↦ Real.exp 1) (integrable_const _)
      (by fun_prop) (by
        filter_upwards [hρ] with x hx
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, abs_of_nonneg hx.1]
        exact Real.exp_le_exp.mpr hx.2)⟩
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
    (hexp hμ) (hexp hν) hmom

private lemma hasSum_integral_inv_one_add_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (-α) ^ n * ∫ x, x ^ n ∂μ) (∫ x, (1 + α * x)⁻¹ ∂μ) := by
  have hterm_int : ∀ n : ℕ, Integrable (fun x : ℝ ↦ (-α * x) ^ n) μ := fun n ↦
    Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ)) (integrable_const _) (by fun_prop) (by
      filter_upwards [hμ] with x hx
      rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_neg, abs_of_pos hα.1, abs_of_nonneg hx.1]
      exact pow_le_one₀ (mul_nonneg hα.1.le hx.1)
        ((mul_le_mul_of_nonneg_left hx.2 hα.1.le).trans (by linarith [hα.2])))
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ x, ‖(-α * x) ^ n‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one hα.1.le hα.2)
    have hle : ∀ᵐ x ∂μ, ‖(-α * x) ^ n‖ ≤ α ^ n := by
      filter_upwards [hμ] with x hx
      rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_neg, abs_of_pos hα.1, abs_of_nonneg hx.1]
      exact pow_le_pow_left₀ (mul_nonneg hα.1.le hx.1) (by nlinarith [hx.2, hα.1]) n
    calc ∫ x, ‖(-α * x) ^ n‖ ∂μ ≤ ∫ _ : ℝ, α ^ n ∂μ :=
          integral_mono_ae (hterm_int n).norm (integrable_const _) hle
      _ = α ^ n := by simp
  have htsum_eq : (fun x : ℝ ↦ ∑' n : ℕ, (-α * x) ^ n) =ᵐ[μ] fun x : ℝ ↦ (1 + α * x)⁻¹ := by
    filter_upwards [hμ] with x hx
    have habs : ‖-α * x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hα.1, abs_of_nonneg hx.1]
      nlinarith [hx.2, hα.1, hα.2]
    rw [tsum_geometric_of_norm_lt_one habs]; ring_nf
  have hsum := hasSum_integral_of_summable_integral_norm hterm_int hnorm_sum
  rw [integral_congr_ae htsum_eq] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  simp_rw [mul_pow, integral_const_mul]

/-- Two probability measures on `ℝ` supported almost everywhere on `[0, 1]` whose resolvents
`∫ (1 + α * x)⁻¹ dμ` agree for all `α ∈ (0, 1)` are equal. -/
theorem eq_of_integral_inv_one_add_mul_eq_of_ae_mem_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1)
    (hres : ∀ α ∈ Ioo (0 : ℝ) 1, ∫ x, (1 + α * x)⁻¹ ∂μ = ∫ x, (1 + α * x)⁻¹ ∂ν) :
    μ = ν := by
  refine eq_of_integral_pow_eq_of_ae_mem_Icc hμ hν ?_
  let d : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (∫ x, x ^ n ∂μ - ∫ x, x ^ n ∂ν)
  have hmom_le : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) → ∀ n : ℕ, |∫ x, x ^ n ∂ρ| ≤ 1 := fun ρ _ hρ n ↦
    calc |∫ x, x ^ n ∂ρ| ≤ ∫ x, |x ^ n| ∂ρ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ρ :=
        integral_mono_ae
          ((Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ)) (integrable_const _) (by fun_prop) (by
            filter_upwards [hρ] with x hx
            rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
            exact pow_le_one₀ hx.1 hx.2)).abs)
          (integrable_const _)
          (hρ.mono fun x hx ↦ by
            dsimp only; rw [abs_pow, abs_of_nonneg hx.1]; exact pow_le_one₀ hx.1 hx.2)
      _ = 1 := by simp
  have hd_bdd : ∀ n : ℕ, |d n| ≤ 2 := fun n ↦ by
    simp only [d, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    linarith [abs_sub (∫ x, x ^ n ∂μ) (∫ x, x ^ n ∂ν), hmom_le μ hμ n, hmom_le ν hν n]
  have hsum_zero : ∀ α ∈ Ioo (0 : ℝ) 1, ∑' n : ℕ, d n * α ^ n = 0 := fun α hα ↦ by
    have hsub := (hasSum_integral_inv_one_add_mul hμ hα).sub
      (hasSum_integral_inv_one_add_mul hν hα)
    rw [hres α hα, sub_self] at hsub
    refine (hsub.congr_fun fun n ↦ ?_).tsum_eq
    simp only [d, show -α = (-1 : ℝ) * α by ring, mul_pow]; ring
  have hd_zero : ∀ n : ℕ, d n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hbound : ∀ α ∈ Ioo (0 : ℝ) (1 / 2 : ℝ), |d n| ≤ 4 * α := fun α hα ↦ by
        have hα0 : 0 < α := hα.1
        have hα1 : α ∈ Ioo (0 : ℝ) 1 := ⟨hα0, by linarith [hα.2]⟩
        have hsum_α : Summable (fun k : ℕ ↦ d k * α ^ k) :=
          Summable.of_norm_bounded (g := fun k : ℕ ↦ 2 * α ^ k)
            ((summable_geometric_of_lt_one hα0.le hα1.2).mul_left 2) fun k ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hα0]
            exact mul_le_mul_of_nonneg_right (hd_bdd k) (pow_nonneg hα0.le k)
        have hshift := hsum_α.sum_add_tsum_nat_add (n + 1)
        rw [hsum_zero α hα1, Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
          rw [ih i (Finset.mem_range.mp hi), zero_mul]), zero_add] at hshift
        have hdn_eq : d n * α ^ n = -∑' k : ℕ, d (k + (n + 1)) * α ^ (k + (n + 1)) := by linarith
        have hsum_tail := (summable_nat_add_iff (n + 1)).mpr hsum_α
        have htail_le : |∑' k : ℕ, d (k + (n + 1)) * α ^ (k + (n + 1))| ≤ 4 * α ^ (n + 1) := by
          have hle_norm : ∀ k : ℕ,
              ‖d (k + (n + 1)) * α ^ (k + (n + 1))‖ ≤ 2 * α ^ (n + 1) * α ^ k := fun k ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hα0, pow_add]
            calc |d (k + (n + 1))| * (α ^ k * α ^ (n + 1))
                ≤ 2 * (α ^ k * α ^ (n + 1)) :=
                  mul_le_mul_of_nonneg_right (hd_bdd _) (mul_nonneg (pow_nonneg hα0.le k)
                    (pow_nonneg hα0.le (n + 1)))
              _ = 2 * α ^ (n + 1) * α ^ k := by ring
          calc |∑' k : ℕ, d (k + (n + 1)) * α ^ (k + (n + 1))|
              = ‖∑' k : ℕ, d (k + (n + 1)) * α ^ (k + (n + 1))‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∑' k : ℕ, ‖d (k + (n + 1)) * α ^ (k + (n + 1))‖ :=
                norm_tsum_le_tsum_norm hsum_tail.norm
            _ ≤ ∑' k : ℕ, (2 * α ^ (n + 1) * α ^ k) :=
                Summable.tsum_le_tsum hle_norm hsum_tail.norm
                  ((summable_geometric_of_lt_one hα0.le hα1.2).mul_left _)
            _ = 2 * α ^ (n + 1) * (1 - α)⁻¹ := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one hα0.le hα1.2]
            _ ≤ 2 * α ^ (n + 1) * 2 := by
                have hinv : (1 - α)⁻¹ ≤ 2 := by
                  rw [inv_le_comm₀ (by linarith [hα.2]) (by norm_num)]; linarith [hα.2]
                exact mul_le_mul_of_nonneg_left hinv (mul_nonneg zero_le_two (pow_nonneg hα0.le _))
            _ = 4 * α ^ (n + 1) := by ring
        have hmul_le : |d n| * α ^ n ≤ 4 * α * α ^ n := by
          have habs_dn : |d n| * α ^ n = |d n * α ^ n| := by
            rw [abs_mul (d n) (α ^ n), abs_of_pos (pow_pos hα0 n)]
          calc |d n| * α ^ n = |d n * α ^ n| := habs_dn
            _ = |∑' k : ℕ, d (k + (n + 1)) * α ^ (k + (n + 1))| := by rw [hdn_eq, abs_neg]
            _ ≤ 4 * α ^ (n + 1) := htail_le
            _ = 4 * α * α ^ n := by rw [pow_succ]; ring
        exact le_of_mul_le_mul_right hmul_le (pow_pos hα0 n)
      refine abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let α : ℝ := min (1 / 4 : ℝ) (ε / 4)
      have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
      have hα_lt : α < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      linarith [hbound α ⟨hα_pos, hα_lt⟩, min_le_right (1 / 4 : ℝ) (ε / 4)]
  intro n
  have h := hd_zero n
  simp only [d, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or] at h
  exact sub_eq_zero.mp h

/-- **Arcsine resolvent integral**: for `0 < lam` and `0 ≤ α`,
`∫ x, (lam + α * x)⁻¹ ∂arcsineMeasure = (√(lam * (lam + α)))⁻¹`. -/
theorem integral_inv_add_mul_arcsineMeasure {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α) :
    ∫ x, (lam + α * x)⁻¹ ∂arcsineMeasure = (Real.sqrt (lam * (lam + α)))⁻¹ := by
  have hlamα : 0 < lam + α := by linarith
  rw [arcsineMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul measurable_arcsinePDF
      (Eventually.of_forall fun x ↦ by rw [arcsinePDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
  simp only [toReal_arcsinePDF, smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [arcsinePDFReal_of_notMem hx, zero_mul]]
  let c : ℝ := (Real.sqrt (lam * (lam + α)))⁻¹
  let F : ℝ → ℝ := fun x ↦
    (2 / Real.pi) * c * Real.arctan (Real.sqrt (((lam + α) * x) / (lam * (1 - x))))
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F (arcsinePDFReal x * (lam + α * x)⁻¹) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
    have hnum_pos : 0 < (lam + α) * x := mul_pos hlamα hx0
    have hden_pos : 0 < lam * (1 - x) := mul_pos hlam h1mx
    have hq_pos : 0 < ((lam + α) * x) / (lam * (1 - x)) := div_pos hnum_pos hden_pos
    have h_num : HasDerivAt (fun y : ℝ ↦ (lam + α) * y) (lam + α) x := by
      simpa using (hasDerivAt_id x).const_mul (lam + α)
    have h_den : HasDerivAt (fun y : ℝ ↦ lam * (1 - y)) (-lam) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      simpa using h1.const_mul lam
    have h_quot : HasDerivAt (fun y : ℝ ↦ ((lam + α) * y) / (lam * (1 - y)))
        ((lam + α) / (lam * (1 - x) ^ 2)) x := by
      convert h_num.div h_den hden_pos.ne' using 1
      field_simp [hlam.ne', h1mx.ne']; ring
    have h_sqrt := (Real.hasDerivAt_sqrt hq_pos.ne').comp x h_quot
    have h_atan := (Real.hasDerivAt_arctan _).comp x h_sqrt
    have h_F : HasDerivAt F
        ((2 / Real.pi) * c *
          (1 / (1 + (Real.sqrt (((lam + α) * x) / (lam * (1 - x)))) ^ 2) *
            (1 / (2 * Real.sqrt (((lam + α) * x) / (lam * (1 - x)))) *
              ((lam + α) / (lam * (1 - x) ^ 2))))) x :=
      h_atan.const_mul ((2 / Real.pi) * c)
    convert h_F using 1
    rw [arcsinePDFReal_of_mem hx]
    have h1plus : 1 + (Real.sqrt (((lam + α) * x) / (lam * (1 - x)))) ^ 2 =
        (lam + α * x) / (lam * (1 - x)) := by
      rw [Real.sq_sqrt hq_pos.le]; field_simp [hlam.ne', h1mx.ne']; ring
    have hlamαx : 0 < lam + α * x := by nlinarith
    have hrad_split :
        Real.sqrt (((lam + α) * x) / (lam * (1 - x))) =
          Real.sqrt (lam + α) * Real.sqrt x / (Real.sqrt lam * Real.sqrt (1 - x)) := by
      rw [Real.sqrt_div hnum_pos.le, Real.sqrt_mul hlamα.le, Real.sqrt_mul hlam.le]
    have hrad_prod : Real.sqrt (lam * (lam + α)) = Real.sqrt lam * Real.sqrt (lam + α) :=
      Real.sqrt_mul hlam.le _
    have hrad_x : Real.sqrt (x * (1 - x)) = Real.sqrt x * Real.sqrt (1 - x) :=
      Real.sqrt_mul hx0.le _
    rw [h1plus, hrad_split, hrad_x]
    simp only [c, hrad_prod]
    have hne1 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have hne2 : Real.sqrt (lam + α) ≠ 0 := (Real.sqrt_pos.mpr hlamα).ne'
    have hne3 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have hne4 : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1mx).ne'
    field_simp [Real.pi_ne_zero, hlam.ne', h1mx.ne', hlamαx.ne', hne1, hne2, hne3, hne4]
    rw [Real.sq_sqrt hlamα.le, Real.sq_sqrt h1mx.le]
  have hlim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hq0 : Tendsto (fun x : ℝ ↦ ((lam + α) * x) / (lam * (1 - x))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ ((lam + α) * x) / (lam * (1 - x))) 0 :=
        (continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by simp [hlam.ne'])
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsq0 : Tendsto (fun x : ℝ ↦ Real.sqrt (((lam + α) * x) / (lam * (1 - x))))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hq0
    simpa [F, Function.comp_def] using
      ((Real.continuous_arctan.tendsto 0).comp hsq0).const_mul ((2 / Real.pi) * c)
  have hlim1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 c) := by
    have hq_top : Tendsto (fun x : ℝ ↦ ((lam + α) * x) / (lam * (1 - x))) (𝓝[<] 1) atTop := by
      have hnum : Tendsto (fun x : ℝ ↦ (lam + α) * x) (𝓝[<] 1) (𝓝 (lam + α)) := by
        have hc : Continuous (fun x : ℝ ↦ (lam + α) * x) := continuous_const.mul continuous_id
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      have hden : Tendsto (fun x : ℝ ↦ lam * (1 - x)) (𝓝[<] 1) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.mono self_mem_nhdsWithin fun x hx ↦ mul_pos hlam (sub_pos.mpr hx)⟩
        have hc : Continuous (fun x : ℝ ↦ lam * (1 - x)) :=
          continuous_const.mul (continuous_const.sub continuous_id)
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      exact Filter.Tendsto.pos_mul_atTop hlamα hnum (tendsto_inv_nhdsGT_zero.comp hden)
    have hsqrt_top : Tendsto (fun x : ℝ ↦ Real.sqrt (((lam + α) * x) / (lam * (1 - x))))
        (𝓝[<] 1) atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun y hy ↦
        (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le
          (Real.sqrt_le_sqrt hy))⟩).comp hq_top
    have hmul := ((tendsto_nhds_of_tendsto_nhdsWithin
      Real.tendsto_arctan_atTop).comp hsqrt_top).const_mul ((2 / Real.pi) * c)
    have hval : (2 / Real.pi) * c * (Real.pi / 2) = c := by field_simp [Real.pi_ne_zero]
    rwa [hval] at hmul
  have hint_Ioo : IntervalIntegrable (fun x : ℝ ↦ arcsinePDFReal x * (lam + α * x)⁻¹)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hpdf_int : Integrable arcsinePDFReal volume := by
      have hlt : ∫⁻ x, arcsinePDF x ∂volume < ⊤ := by
        have hprob : arcsineMeasure univ = 1 := measure_univ
        rw [arcsineMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ] at hprob
        rw [hprob]; exact ENNReal.one_lt_top
      simpa only [toReal_arcsinePDF] using
        integrable_toReal_of_lintegral_ne_top measurable_arcsinePDF.aemeasurable hlt.ne
    refine Integrable.mono' (g := fun x : ℝ ↦ arcsinePDFReal x * lam⁻¹)
      (hpdf_int.mul_const lam⁻¹).integrableOn
      ((measurable_arcsinePDFReal.mul (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hpos : 0 < lam + α * x := by nlinarith [hx.1]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (arcsinePDFReal_nonneg x) (inv_nonneg.mpr hpos.le))]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hlam (by nlinarith [hx.1]))
      (arcsinePDFReal_nonneg x)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint_Ioo
      hlim0 hlim1,
    sub_zero]

end MomentDeterminacyAndArcsineResolvent

end ProbabilityTheory
