module

public import PaperLib.Probability.ParabolicSPDE.NullExtension
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
public import TauCeti.Probability.Finance.SimpleStrategy.Approximation
public import TauCeti.Probability.Martingale.ContinuousLimit
public import TauCeti.Probability.Process.TimeIntegral

import TauCeti.Probability.Density

/-!
# General Continuous $L^2$-Martingale Integrals with Bracket Densities

This module develops (under standard Lean axioms) continuous $L^2$-martingale stochastic calculus on
arbitrary filtered
probability spaces for the Konno–Shiga / Da Prato–Zabczyk cylindrical martingale representation:

1. **Bracket and covariation densities**: `HasBracketDensity` and `HasCovariationDensity`, along
   with linearity, symmetry, second-moment isometry, and null-augmentation cleaning
   (`cleanBracketMartingale`).
2. **Continuous $L^2$-martingale stochastic integral** (`exists_martingaleIntegral`): constructs
   $\int H\,dM$ via Doléans measure `withDensity` approximation
   (`MeasureTheory.Filtration.exists_simpleHolding_eLpNorm_sub_lt`) and continuous $L^2$-martingale
   completion (`MeasureTheory.exists_continuous_martingale_of_cauchySeq_Lp`), proving exact bracket
   density $H^2 q$ and universal cross-variation density $H c$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Bracket and covariation densities -/

section BracketAndCovariation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A continuous $L^2$ `ℱ`-martingale `M` (starting at `0` and frozen past `T`) has **bracket
density** `q` on `[0, T]` if `q` is nonnegative, strongly predictable, vanishes past `T`, is
integrable against `(timeMeasure T).prod P`, and `M_t^2 - ∫_{(0, t]} q_r dr` is a martingale. -/
def HasBracketDensity (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (M q : ℝ≥0 → Ω → ℝ) : Prop :=
  Martingale M ℱ P ∧ (∀ ω, M 0 ω = 0) ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) ∧
    (∀ t : ℝ≥0, MemLp (M t) 2 P) ∧ (∀ t : ℝ≥0, M t = M (min t T)) ∧
    IsStronglyPredictable ℱ q ∧ (∀ s ω, 0 ≤ q s ω) ∧ (∀ s ω, T < s → q s ω = 0) ∧
    Integrable (Function.uncurry q) ((timeMeasure T).prod P) ∧
    Martingale (fun t ω ↦ M t ω ^ 2 - ∫ r in Set.Ioc 0 t, q r ω ∂nnvolume) ℱ P

/-- Definitional characterization of `ProbabilityTheory.HasBracketDensity`. -/
@[simp, grind =]
theorem hasBracketDensity_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {M q : ℝ≥0 → Ω → ℝ} :
    HasBracketDensity ℱ P T M q ↔
      Martingale M ℱ P ∧ (∀ ω, M 0 ω = 0) ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) ∧
        (∀ t : ℝ≥0, MemLp (M t) 2 P) ∧ (∀ t : ℝ≥0, M t = M (min t T)) ∧
        IsStronglyPredictable ℱ q ∧ (∀ s ω, 0 ≤ q s ω) ∧ (∀ s ω, T < s → q s ω = 0) ∧
        Integrable (Function.uncurry q) ((timeMeasure T).prod P) ∧
        Martingale (fun t ω ↦ M t ω ^ 2 - ∫ r in Set.Ioc 0 t, q r ω ∂nnvolume) ℱ P := Iff.rfl

/-- Two processes `M` and `K` have **covariation density** `c` on `[0, T]` if `c` is strongly
predictable, vanishes past `T`, is integrable against `(timeMeasure T).prod P`, and
`M_t K_t - ∫_{(0, t]} c_r dr` is an `ℱ`-martingale. -/
def HasCovariationDensity (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (M K c : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable ℱ c ∧ (∀ s ω, T < s → c s ω = 0) ∧
    Integrable (Function.uncurry c) ((timeMeasure T).prod P) ∧
    Martingale (fun t ω ↦ M t ω * K t ω - ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume) ℱ P

/-- Definitional characterization of `ProbabilityTheory.HasCovariationDensity`. -/
@[simp, grind =]
theorem hasCovariationDensity_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {M K c : ℝ≥0 → Ω → ℝ} :
    HasCovariationDensity ℱ P T M K c ↔
      IsStronglyPredictable ℱ c ∧ (∀ s ω, T < s → c s ω = 0) ∧
        Integrable (Function.uncurry c) ((timeMeasure T).prod P) ∧
        Martingale (fun t ω ↦ M t ω * K t ω - ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume) ℱ P := Iff.rfl

/-- A bracket density `q` for `M` is in particular a self-covariation density for `(M, M)`. -/
theorem HasBracketDensity.hasCovariationDensity_self {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {M q : ℝ≥0 → Ω → ℝ} (h : HasBracketDensity ℱ P T M q) :
    HasCovariationDensity ℱ P T M M q := by
  refine ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, ?_⟩
  simpa only [sq] using h.2.2.2.2.2.2.2.2.2

/-- Symmetry of `HasCovariationDensity` in the two martingale arguments. -/
theorem HasCovariationDensity.symm {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {M K c : ℝ≥0 → Ω → ℝ} (h : HasCovariationDensity ℱ P T M K c) :
    HasCovariationDensity ℱ P T K M c := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  simpa only [mul_comm] using h.2.2.2

/-- The finite-horizon time measure equals `nnvolume` restricted to `(0, T]`. -/
theorem timeMeasure_eq_nnvolume_restrict (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
  rw [timeMeasure_def, nnvolume_def]

/-- Zero covariation density whenever `M * K` is itself a martingale. -/
theorem hasCovariationDensity_zero_of_martingale_mul {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {M K : ℝ≥0 → Ω → ℝ} (hMK : Martingale (fun t ω ↦ M t ω * K t ω) ℱ P) :
    HasCovariationDensity ℱ P T M K (fun _ _ ↦ 0) := by
  refine ⟨stronglyMeasurable_const, fun _ _ _ ↦ rfl, integrable_zero _ _ _, ?_⟩
  simpa only [integral_zero, sub_zero] using hMK

/-- Truncating an integral over `(0, t]` to `(0, min t T]` when the integrand vanishes past `T`. -/
theorem integral_Ioc_eq_of_eq_zero_gt {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ}
    (h0 : ∀ s ω, T < s → c s ω = 0) (t : ℝ≥0) (ω : Ω) :
    ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume = ∫ r in Set.Ioc 0 (min t T), c r ω ∂nnvolume := by
  rcases le_total t T with htT | hTt
  · rw [min_eq_left htT]
  · rw [min_eq_right hTt, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hr1 : r ∈ Set.Ioc 0 T
    · have hr2 : r ∈ Set.Ioc 0 t := ⟨hr1.1, hr1.2.trans hTt⟩
      simp [Set.indicator_of_mem hr1, Set.indicator_of_mem hr2]
    · rw [Set.indicator_of_notMem hr1]
      by_cases hr2 : r ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hr2]
        have hTr : T < r := by by_contra hle; exact hr1 ⟨hr2.1, not_lt.mp hle⟩
        exact h0 r ω hTr
      · rw [Set.indicator_of_notMem hr2]

/-- Integrability of `ω ↦ ∫ r in (0, t], c r ω ∂nnvolume` from product integrability on `(0, T]`. -/
theorem integrable_Ioc_of_integrable_prod {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {c : ℝ≥0 → Ω → ℝ} (h0 : ∀ s ω, T < s → c s ω = 0)
    (hc : Integrable (Function.uncurry c) ((timeMeasure T).prod P)) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume) P := by
  have heq : (fun ω ↦ ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume) =
      fun ω ↦ ∫ r, (Set.Ioc 0 t).indicator (fun s ↦ c s ω) r ∂timeMeasure T := by
    ext ω
    rw [integral_Ioc_eq_of_eq_zero_gt h0 t ω, timeMeasure_eq_nnvolume_restrict,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ Set.Ioc 0 T
    · by_cases hrt : r ∈ Set.Ioc 0 t
      · have hmin : r ∈ Set.Ioc 0 (min t T) := ⟨hr.1, le_min hrt.2 hr.2⟩
        simp [Set.indicator_of_mem hr, Set.indicator_of_mem hrt, Set.indicator_of_mem hmin]
      · have hmin : r ∉ Set.Ioc 0 (min t T) := fun h ↦ hrt ⟨h.1, h.2.trans (min_le_left _ _)⟩
        simp [Set.indicator_of_mem hr, Set.indicator_of_notMem hrt, Set.indicator_of_notMem hmin]
    · have hmin : r ∉ Set.Ioc 0 (min t T) := fun h ↦ hr ⟨h.1, h.2.trans (min_le_right _ _)⟩
      simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hmin]
  rw [heq]
  have hind : Integrable (fun p : ℝ≥0 × Ω ↦ (Set.Ioc 0 t ×ˢ (Set.univ : Set Ω)).indicator
      (Function.uncurry c) p) ((timeMeasure T).prod P) :=
    hc.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  have hind' : Integrable (fun p : ℝ≥0 × Ω ↦ (Set.Ioc 0 t).indicator (fun s ↦ c s p.2) p.1)
      ((timeMeasure T).prod P) :=
    hind.congr (.of_forall fun ⟨r, ω⟩ ↦ by by_cases hr : r ∈ Set.Ioc 0 t <;> simp [hr])
  exact hind'.integral_prod_right

private lemma integral_Ioc_sub_Ioc {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {c : ℝ≥0 → Ω → ℝ} (h0 : ∀ s ω, T < s → c s ω = 0)
    (hc : Integrable (Function.uncurry c) ((timeMeasure T).prod P)) {u v : ℝ≥0} (huv : u ≤ v) :
    ∀ᵐ ω ∂P, (∫ r in Set.Ioc 0 v, c r ω ∂nnvolume) - (∫ r in Set.Ioc 0 u, c r ω ∂nnvolume) =
      ∫ r in Set.Ioc u v, c r ω ∂nnvolume := by
  have hae : ∀ᵐ ω ∂P, Integrable (fun r ↦ c r ω) (timeMeasure T) := (hc.swap).prod_right_ae
  filter_upwards [hae] with ω hω
  rw [timeMeasure_eq_nnvolume_restrict] at hω
  have hsub (s : ℝ≥0) : IntegrableOn (fun r ↦ c r ω) (Set.Ioc 0 (min s T)) nnvolume :=
    hω.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right s T)) le_rfl)
  have hsub_all (s : ℝ≥0) : IntegrableOn (fun r ↦ c r ω) (Set.Ioc 0 s) nnvolume := by
    rcases le_total s T with hsT | hTs
    · simpa [min_eq_left hsT] using hsub s
    · have hun : Set.Ioc 0 s = Set.Ioc 0 T ∪ Set.Ioc T s :=
        (Set.Ioc_union_Ioc_eq_Ioc bot_le hTs).symm
      rw [hun]
      have h1 : IntegrableOn (fun r ↦ c r ω) (Set.Ioc 0 T) nnvolume := by
        simpa [min_eq_right hTs] using hsub s
      refine h1.union ?_
      exact (integrableOn_zero (μ := nnvolume) (s := Set.Ioc T s)).congr_fun
        (fun r hr ↦ (h0 r ω hr.1).symm) measurableSet_Ioc
  have h_uv : IntegrableOn (fun r ↦ c r ω) (Set.Ioc u v) nnvolume :=
    (hsub_all v).mono_set (Set.Ioc_subset_Ioc_left bot_le)
  have hun : Set.Ioc 0 v = Set.Ioc 0 u ∪ Set.Ioc u v :=
    (Set.Ioc_union_Ioc_eq_Ioc bot_le huv).symm
  have hdisj : Disjoint (Set.Ioc 0 u) (Set.Ioc u v) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  rw [hun, setIntegral_union hdisj measurableSet_Ioc (hsub_all u) h_uv]
  ring

/-- $L^1$ bound on `ω ↦ ∫ r in (0, t], f r ω ∂nnvolume` by the product $L^1$ norm of `f`. -/
theorem eLpNorm_one_integral_Ioc_le {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (h0 : ∀ s ω, T < s → f s ω = 0)
    (hf : Integrable (Function.uncurry f) ((timeMeasure T).prod P)) (t : ℝ≥0) :
    eLpNorm (fun ω ↦ ∫ r in Set.Ioc 0 t, f r ω ∂nnvolume) 1 P ≤
      ENNReal.ofReal (∫ p, |f p.1 p.2| ∂((timeMeasure T).prod P)) := by
  have hint_t : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 t, f r ω ∂nnvolume) P :=
    integrable_Ioc_of_integrable_prod h0 hf t
  rw [eLpNorm_one_eq_lintegral_eNorm hint_t.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint_t]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint_abs : Integrable (fun p : ℝ≥0 × Ω ↦ |f p.1 p.2|) ((timeMeasure T).prod P) := hf.norm
  have hint_rhs : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 T, |f r ω| ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hint_abs.integral_prod_right
  have hle : ∫ ω, ‖∫ r in Set.Ioc 0 t, f r ω ∂nnvolume‖ ∂P ≤
      ∫ ω, (∫ r in Set.Ioc 0 T, |f r ω| ∂nnvolume) ∂P := by
    refine integral_mono_ae hint_t.norm hint_rhs ?_
    filter_upwards [(hint_abs.swap).prod_right_ae] with ω hω
    rw [timeMeasure_eq_nnvolume_restrict] at hω
    rw [integral_Ioc_eq_of_eq_zero_gt h0 t ω]
    calc ‖∫ r in Set.Ioc 0 (min t T), f r ω ∂nnvolume‖
        ≤ ∫ r in Set.Ioc 0 (min t T), ‖f r ω‖ ∂nnvolume := norm_integral_le_integral_norm _
      _ ≤ ∫ r in Set.Ioc 0 T, |f r ω| ∂nnvolume := by
          simp only [Real.norm_eq_abs]
          exact setIntegral_mono_set hω (.of_forall fun _ ↦ abs_nonneg _)
            (.of_forall (Set.Ioc_subset_Ioc_right (min_le_right t T)))
  refine hle.trans_eq ?_
  simpa only [timeMeasure_eq_nnvolume_restrict] using
    (MeasureTheory.integral_prod_symm (fun p : ℝ≥0 × Ω ↦ |f p.1 p.2|) hint_abs).symm

/-- Additivity of `HasCovariationDensity` in the left argument. -/
theorem HasCovariationDensity.add_left {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ≥0} {M₁ M₂ K c₁ c₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : HasCovariationDensity ℱ P T M₁ K c₁) (h₂ : HasCovariationDensity ℱ P T M₂ K c₂) :
    HasCovariationDensity ℱ P T (fun t ω ↦ M₁ t ω + M₂ t ω) K (fun s ω ↦ c₁ s ω + c₂ s ω) := by
  have hc_sp : IsStronglyPredictable ℱ (fun s ω ↦ c₁ s ω + c₂ s ω) := h₁.1.add h₂.1
  have hc_0 : ∀ s ω, T < s → c₁ s ω + c₂ s ω = 0 := fun s ω hs ↦ by
    rw [h₁.2.1 s ω hs, h₂.2.1 s ω hs, add_zero]
  have hc_int : Integrable (Function.uncurry fun s ω ↦ c₁ s ω + c₂ s ω) ((timeMeasure T).prod P) :=
    h₁.2.2.1.add h₂.2.2.1
  refine ⟨hc_sp, hc_0, hc_int, ?_⟩
  have hsum : Martingale (fun t ω ↦ (M₁ t ω * K t ω - ∫ r in Set.Ioc 0 t, c₁ r ω ∂nnvolume) +
      (M₂ t ω * K t ω - ∫ r in Set.Ioc 0 t, c₂ r ω ∂nnvolume)) ℱ P := h₁.2.2.2.add h₂.2.2.2
  have hsa_int : StronglyAdapted ℱ (fun t ω ↦ ∫ r in Set.Ioc 0 t, (c₁ r ω + c₂ r ω) ∂nnvolume) :=
    (hc_sp.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted
  have hsa_prod : StronglyAdapted ℱ (fun t ω ↦ (M₁ t ω + M₂ t ω) * K t ω) := fun t ↦ by
    have h1 := ((h₁.2.2.2.stronglyAdapted t).add
      ((h₁.1.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted t))
    have h2 := ((h₂.2.2.2.stronglyAdapted t).add
      ((h₂.1.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted t))
    have heq : (fun ω ↦ (M₁ t ω + M₂ t ω) * K t ω) =
        fun ω ↦ ((M₁ t ω * K t ω - ∫ r in Set.Ioc 0 t, c₁ r ω ∂nnvolume) +
          ∫ r in Set.Ioc 0 t, c₁ r ω ∂nnvolume) +
          ((M₂ t ω * K t ω - ∫ r in Set.Ioc 0 t, c₂ r ω ∂nnvolume) +
          ∫ r in Set.Ioc 0 t, c₂ r ω ∂nnvolume) := by ext ω; ring
    change StronglyMeasurable[ℱ t] (fun ω ↦ (M₁ t ω + M₂ t ω) * K t ω)
    rw [heq]; exact h1.add h2
  refine hsum.congr (fun t ↦ (hsa_prod t).sub (hsa_int t)) fun t ↦ ?_
  filter_upwards [(h₁.2.2.1.swap).prod_right_ae, (h₂.2.2.1.swap).prod_right_ae] with ω hω₁ hω₂
  rw [timeMeasure_eq_nnvolume_restrict] at hω₁ hω₂
  have hi1 : IntegrableOn (fun r ↦ c₁ r ω) (Set.Ioc 0 (min t T)) nnvolume :=
    hω₁.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl)
  have hi2 : IntegrableOn (fun r ↦ c₂ r ω) (Set.Ioc 0 (min t T)) nnvolume :=
    hω₂.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl)
  rw [integral_Ioc_eq_of_eq_zero_gt h₁.2.1 t ω, integral_Ioc_eq_of_eq_zero_gt h₂.2.1 t ω,
    integral_Ioc_eq_of_eq_zero_gt hc_0 t ω, integral_add hi1 hi2]
  ring

/-- Negation of `HasCovariationDensity` in the left argument. -/
theorem HasCovariationDensity.neg_left {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {M K c : ℝ≥0 → Ω → ℝ} (h : HasCovariationDensity ℱ P T M K c) :
    HasCovariationDensity ℱ P T (fun t ω ↦ -M t ω) K (fun s ω ↦ -c s ω) := by
  refine ⟨h.1.neg, fun s ω hs ↦ by simp [h.2.1 s ω hs], h.2.2.1.neg, ?_⟩
  have hneg := h.2.2.2.neg
  have heq : (fun t ω ↦ -(M t ω * K t ω - ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume)) =
      fun t ω ↦ -M t ω * K t ω - ∫ r in Set.Ioc 0 t, -c r ω ∂nnvolume := by
    ext t ω; rw [integral_neg]; ring
  rwa [← heq]

/-- Subtraction of `HasCovariationDensity` in the left argument. -/
theorem HasCovariationDensity.sub_left {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ≥0} {M₁ M₂ K c₁ c₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : HasCovariationDensity ℱ P T M₁ K c₁) (h₂ : HasCovariationDensity ℱ P T M₂ K c₂) :
    HasCovariationDensity ℱ P T (fun t ω ↦ M₁ t ω - M₂ t ω) K (fun s ω ↦ c₁ s ω - c₂ s ω) := by
  simpa only [sub_eq_add_neg] using h₁.add_left h₂.neg_left

/-- Congruence of `HasCovariationDensity` under a.e.-equal martingales and densities. -/
theorem HasCovariationDensity.congr_ae {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ≥0} {M M' K K' c c' : ℝ≥0 → Ω → ℝ}
    (h : HasCovariationDensity ℱ P T M K c)
    (hM' : StronglyAdapted ℱ M') (hK' : StronglyAdapted ℱ K')
    (hMM' : ∀ t, M t =ᵐ[P] M' t) (hKK' : ∀ t, K t =ᵐ[P] K' t)
    (hc'_sp : IsStronglyPredictable ℱ c') (hc'_0 : ∀ s ω, T < s → c' s ω = 0)
    (hcc' : Function.uncurry c =ᵐ[(timeMeasure T).prod P] Function.uncurry c') :
    HasCovariationDensity ℱ P T M' K' c' := by
  have hc'_int : Integrable (Function.uncurry c') ((timeMeasure T).prod P) := h.2.2.1.congr hcc'
  refine ⟨hc'_sp, hc'_0, hc'_int, ?_⟩
  have hsa : StronglyAdapted ℱ (fun t ω ↦ M' t ω * K' t ω - ∫ r in Set.Ioc 0 t, c' r ω ∂nnvolume) :=
    fun t ↦ ((hM' t).mul (hK' t)).sub
      ((hc'_sp.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted t)
  refine h.2.2.2.congr hsa fun t ↦ ?_
  have hcc'_swap : ∀ᵐ p : Ω × ℝ≥0 ∂(P.prod (timeMeasure T)), c p.2 p.1 = c' p.2 p.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hcc'
  have hcc'_ω : ∀ᵐ ω ∂P, ∀ᵐ r ∂(timeMeasure T), c r ω = c' r ω :=
    Measure.ae_ae_of_ae_prod hcc'_swap
  filter_upwards [hMM' t, hKK' t, hcc'_ω] with ω h1 h2 h3
  rw [timeMeasure_eq_nnvolume_restrict] at h3
  rw [h1, h2, integral_Ioc_eq_of_eq_zero_gt h.2.1 t ω, integral_Ioc_eq_of_eq_zero_gt hc'_0 t ω]
  congr 1
  exact setIntegral_congr_ae measurableSet_Ioc
    ((ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right (min_le_right t T)) h3))

/-- Second-moment isometry from `HasBracketDensity`. -/
theorem HasBracketDensity.integral_sq_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ≥0} {M q : ℝ≥0 → Ω → ℝ} (h : HasBracketDensity ℱ P T M q) (t : ℝ≥0) :
    ∫ ω, M t ω ^ 2 ∂P = ∫ ω, (∫ r in Set.Ioc 0 t, q r ω ∂nnvolume) ∂P := by
  have h0 : ∫ ω, (M t ω ^ 2 - ∫ r in Set.Ioc 0 t, q r ω ∂nnvolume) ∂P = 0 := by
    have hm := h.2.2.2.2.2.2.2.2.2.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hm
    rw [← hm]; simp [h.2.1]
  have h1 : Integrable (fun ω ↦ M t ω ^ 2) P := (h.2.2.2.1 t).integrable_sq
  have h2 : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 t, q r ω ∂nnvolume) P :=
    integrable_Ioc_of_integrable_prod h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 t
  rw [integral_sub h1 h2] at h0
  exact sub_eq_zero.mp h0

/-- Covariation expectation identity from `HasCovariationDensity` when `M 0 =ᵐ[P] 0`. -/
theorem HasCovariationDensity.integral_mul_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℝ≥0} {M K c : ℝ≥0 → Ω → ℝ}
    (h : HasCovariationDensity ℱ P T M K c) (hM₂ : ∀ r, MemLp (M r) 2 P)
    (hK₂ : ∀ r, MemLp (K r) 2 P) (hM0 : M 0 =ᵐ[P] 0) (t : ℝ≥0) :
    ∫ ω, M t ω * K t ω ∂P = ∫ ω, (∫ r in Set.Ioc 0 t, c r ω ∂nnvolume) ∂P := by
  have h0 : ∫ ω, (M t ω * K t ω - ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume) ∂P = 0 := by
    have hm := h.2.2.2.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hm
    rw [← hm]
    refine integral_eq_zero_of_ae (hM0.mono fun ω hω ↦ ?_)
    simp [hω]
  have h1 : Integrable (fun ω ↦ M t ω * K t ω) P := (hM₂ t).integrable_mul (hK₂ t)
  have h2 : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume) P :=
    integrable_Ioc_of_integrable_prod h.2.1 h.2.2.1 t
  rw [integral_sub h1 h2] at h0
  exact sub_eq_zero.mp h0

private lemma stronglyAdapted_integral_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {q : ℝ≥0 → Ω → ℝ} (hq : IsStronglyPredictable ℱ q) :
    StronglyAdapted ℱ (fun t ω ↦ ∫ r in Set.Ioc 0 t, q r ω ∂nnvolume) :=
  (hq.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted

/-- On a null-augmented filtration, upgrade a continuous $L^2$ martingale `X` (starting a.s. at `0`,
a.s. frozen at `T`) with bracket density `q` to an everywhere-continuous, everywhere-zero-at-`0`,
everywhere-frozen-at-`T` modification `Y` with `HasBracketDensity` and `Y t =ᵐ X t`. -/
theorem cleanBracketMartingale {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {P₀ : Measure Ω₀}
    {T : ℝ≥0} {X q : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ}
    (hX_mart : @Martingale (NullMeasurableSpace Ω₀ P₀) ℝ ℝ≥0 _ _ _ _ X
      (ℱ₀.nullAugment P₀) P₀.completion)
    (hX_cont : ∀ᵐ ω ∂P₀.completion, Continuous (fun t ↦ X t ω))
    (hX_zero : X 0 =ᵐ[P₀.completion] 0)
    (hX_mem : ∀ t : ℝ≥0, MemLp (X t) 2 P₀.completion)
    (hX_froz : ∀ t : ℝ≥0, X t =ᵐ[P₀.completion] X (min t T))
    (hq_sp : IsStronglyPredictable
      (ℱ₀.nullAugment P₀ : Filtration ℝ≥0
        (inferInstance : MeasurableSpace (NullMeasurableSpace Ω₀ P₀))) q)
    (hq_nn : ∀ s ω, 0 ≤ q s ω) (hq_0 : ∀ s ω, T < s → q s ω = 0)
    (hq_int : Integrable (Function.uncurry q) ((timeMeasure T).prod P₀.completion))
    (hq_mart : @Martingale (NullMeasurableSpace Ω₀ P₀) ℝ ℝ≥0 _ _ _ _
      (fun t ω ↦ X t ω ^ 2 - ∫ r in Set.Ioc 0 t, q r ω ∂nnvolume)
      (ℱ₀.nullAugment P₀) P₀.completion) :
    ∃ Y : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ,
      HasBracketDensity
        (ℱ₀.nullAugment P₀ : Filtration ℝ≥0
          (inferInstance : MeasurableSpace (NullMeasurableSpace Ω₀ P₀)))
        P₀.completion T Y q ∧
      (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      IsStronglyPredictable
        (ℱ₀.nullAugment P₀ : Filtration ℝ≥0
          (inferInstance : MeasurableSpace (NullMeasurableSpace Ω₀ P₀))) Y ∧
      (∀ t : ℝ≥0, Y t =ᵐ[P₀.completion] X t) := by
  let 𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω₀ P₀)) :=
    ℱ₀.nullAugment P₀
  obtain ⟨U, hU_cont, hU_zero, hU_sa, -, hUX⟩ := cleanContinuousZeroProcess
    (fun t ↦ ⟨X t, hX_mart.stronglyAdapted t, EventuallyEq.rfl⟩) hX_cont hX_zero
  let Y : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun t ω ↦ U (min t T) ω
  have hY_cont (ω : NullMeasurableSpace Ω₀ P₀) : Continuous (fun t ↦ Y t ω) :=
    (hU_cont ω).comp (continuous_id.min continuous_const)
  have hY_zero (ω : NullMeasurableSpace Ω₀ P₀) : Y 0 ω = 0 := by simp [Y, hU_zero]
  have hY_froz (t : ℝ≥0) : Y t = Y (min t T) := by ext ω; simp [Y]
  have hY_sa : StronglyAdapted 𝒢 Y := fun t ↦
    (hU_sa (min t T)).mono (𝒢.mono (min_le_left t T))
  have hYX (t : ℝ≥0) : Y t =ᵐ[P₀.completion] X t :=
    Filter.EventuallyEq.trans (hUX.mono fun ω hω ↦ hω (min t T)) (hX_froz t).symm
  have hY_mart : Martingale Y 𝒢 P₀.completion := hX_mart.congr hY_sa (fun t ↦ (hYX t).symm)
  have hY_mem (t : ℝ≥0) : MemLp (Y t) 2 P₀.completion := (hX_mem t).ae_eq (hYX t).symm
  have hq_sa : StronglyAdapted 𝒢 (fun t ω ↦ ∫ r in Set.Ioc 0 t, q r ω ∂nnvolume) :=
    @stronglyAdapted_integral_Ioc (NullMeasurableSpace Ω₀ P₀) inferInstance 𝒢 q hq_sp
  have hY_q_sa : StronglyAdapted 𝒢
      (fun t ω ↦ Y t ω ^ 2 - ∫ r in Set.Ioc 0 t, q r ω ∂nnvolume) := fun t ↦
    ((hY_sa t).pow 2).sub (hq_sa t)
  have hY_q_mart : Martingale
      (fun t ω ↦ Y t ω ^ 2 - ∫ r in Set.Ioc 0 t, q r ω ∂nnvolume) 𝒢 P₀.completion :=
    hq_mart.congr hY_q_sa fun t ↦ (hYX t).symm.mono fun ω hω ↦ by simp [hω]
  exact ⟨Y, ⟨hY_mart, hY_zero, .of_forall hY_cont, hY_mem, hY_froz, hq_sp, hq_nn, hq_0, hq_int,
    hY_q_mart⟩, hY_cont, hY_sa.isStronglyPredictable_of_continuous hY_cont, hYX⟩

end BracketAndCovariation

/-! ### 2. Continuous $L^2$-martingale stochastic integral -/

section MartingaleStochasticIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma memLp_bdd_mul {P : Measure Ω} {f g : Ω → ℝ} {C : ℝ}
    (hg : MemLp g 2 P) (hf : AEStronglyMeasurable f P) (hbdd : ∀ ω, ‖f ω‖ ≤ C) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  refine (hg.const_smul (max C 0)).mono (hf.mul hg.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [norm_mul, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (le_max_right C 0)]
  exact mul_le_mul_of_nonneg_right ((hbdd ω).trans (le_max_left C 0)) (norm_nonneg _)

private lemma setIntegral_mul_martingale_increment_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} {s t : ℝ≥0}
    (hM : Martingale M ℱ P) (hM₂ : ∀ r, MemLp (M r) 2 P) (hst : s ≤ t)
    (hξ : StronglyMeasurable[ℱ s] ξ) (hξ₂ : MemLp ξ 2 P)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, ξ ω * (M t ω - M s ω) ∂P = 0 := by
  have hint_t : Integrable (fun ω ↦ ξ ω * M t ω) P := hξ₂.integrable_mul (hM₂ t)
  have hint_s : Integrable (fun ω ↦ ξ ω * M s ω) P := hξ₂.integrable_mul (hM₂ s)
  have hpull := condExp_mul_of_stronglyMeasurable_left hξ hint_t (hM.integrable t)
  have hcond : P[fun ω ↦ ξ ω * M t ω | ℱ s] =ᵐ[P] fun ω ↦ ξ ω * M s ω := by
    filter_upwards [hpull, hM.condExp_ae_eq hst] with ω h1 h2
    change P[ξ * M t | ℱ s] ω = ξ ω * M s ω
    rw [h1, Pi.mul_apply, h2]
  have hEq : ∫ ω in A, ξ ω * M t ω ∂P = ∫ ω in A, ξ ω * M s ω ∂P := by
    rw [← setIntegral_condExp (ℱ.le s) hint_t hA]
    exact setIntegral_congr_ae (ℱ.le s A hA) (hcond.mono fun ω hω _ ↦ hω)
  have hsub : (fun ω ↦ ξ ω * (M t ω - M s ω)) = fun ω ↦ ξ ω * M t ω - ξ ω * M s ω := by
    ext ω; ring
  rw [hsub, integral_sub hint_t.integrableOn hint_s.integrableOn, hEq, sub_self]

private lemma setIntegral_bdd_mul_covariation_increment {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {M K c : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} {C : ℝ} {u v : ℝ≥0}
    (hM : Martingale M ℱ P) (hM₂ : ∀ r, MemLp (M r) 2 P)
    (hK : Martingale K ℱ P) (hK₂ : ∀ r, MemLp (K r) 2 P)
    (hcov : HasCovariationDensity ℱ P T M K c) (huv : u ≤ v)
    (hξ : StronglyMeasurable[ℱ u] ξ) (hξ_bdd : ∀ ω, ‖ξ ω‖ ≤ C)
    {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
    ∫ ω in A, ξ ω * ((M v ω - M u ω) * (K v ω - K u ω)) ∂P =
      ∫ ω in A, ξ ω * (∫ r in Set.Ioc u v, c r ω ∂nnvolume) ∂P := by
  have hξM₂ : MemLp (fun ω ↦ ξ ω * M u ω) 2 P :=
    memLp_bdd_mul (hM₂ u) (hξ.mono (ℱ.le u)).aestronglyMeasurable hξ_bdd
  have hξK₂ : MemLp (fun ω ↦ ξ ω * K u ω) 2 P :=
    memLp_bdd_mul (hK₂ u) (hξ.mono (ℱ.le u)).aestronglyMeasurable hξ_bdd
  have hcross1 : ∫ ω in A, (ξ ω * M u ω) * (K v ω - K u ω) ∂P = 0 :=
    setIntegral_mul_martingale_increment_eq_zero hK hK₂ huv (hξ.mul (hM.stronglyAdapted u)) hξM₂ hA
  have hcross2 : ∫ ω in A, (ξ ω * K u ω) * (M v ω - M u ω) ∂P = 0 :=
    setIntegral_mul_martingale_increment_eq_zero hM hM₂ huv (hξ.mul (hK.stronglyAdapted u)) hξK₂ hA
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω * K t ω - ∫ r in Set.Ioc 0 t, c r ω ∂nnvolume
  have hZ : Martingale Z ℱ P := hcov.2.2.2
  have hZ_pull : ∫ ω in A, ξ ω * (Z v ω - Z u ω) ∂P = 0 := by
    have hint_t : Integrable (fun ω ↦ ξ ω * Z v ω) P :=
      (hZ.integrable v).bdd_mul (hξ.mono (ℱ.le u)).aestronglyMeasurable (.of_forall hξ_bdd)
    have hint_s : Integrable (fun ω ↦ ξ ω * Z u ω) P :=
      (hZ.integrable u).bdd_mul (hξ.mono (ℱ.le u)).aestronglyMeasurable (.of_forall hξ_bdd)
    have hpull := condExp_mul_of_stronglyMeasurable_left hξ hint_t (hZ.integrable v)
    have hcond : P[fun ω ↦ ξ ω * Z v ω | ℱ u] =ᵐ[P] fun ω ↦ ξ ω * Z u ω := by
      filter_upwards [hpull, hZ.condExp_ae_eq huv] with ω h1 h2
      change P[ξ * Z v | ℱ u] ω = ξ ω * Z u ω
      rw [h1, Pi.mul_apply, h2]
    have hEq : ∫ ω in A, ξ ω * Z v ω ∂P = ∫ ω in A, ξ ω * Z u ω ∂P := by
      rw [← setIntegral_condExp (ℱ.le u) hint_t hA]
      exact setIntegral_congr_ae (ℱ.le u A hA) (hcond.mono fun ω hω _ ↦ hω)
    have hsub : (fun ω ↦ ξ ω * (Z v ω - Z u ω)) = fun ω ↦ ξ ω * Z v ω - ξ ω * Z u ω := by
      ext ω; ring
    rw [hsub, integral_sub hint_t.integrableOn hint_s.integrableOn, hEq, sub_self]
  have hint_c1 : Integrable (fun ω ↦ (ξ ω * M u ω) * (K v ω - K u ω)) P :=
    hξM₂.integrable_mul ((hK₂ v).sub (hK₂ u))
  have hint_c2 : Integrable (fun ω ↦ (ξ ω * K u ω) * (M v ω - M u ω)) P :=
    hξK₂.integrable_mul ((hM₂ v).sub (hM₂ u))
  have hint_Zinc : Integrable (fun ω ↦ ξ ω * (Z v ω - Z u ω)) P :=
    ((hZ.integrable v).sub (hZ.integrable u)).bdd_mul
      (hξ.mono (ℱ.le u)).aestronglyMeasurable (.of_forall hξ_bdd)
  have hint_Cdiff : Integrable (fun ω ↦ ξ ω * ((∫ r in Set.Ioc 0 v, c r ω ∂nnvolume) -
      (∫ r in Set.Ioc 0 u, c r ω ∂nnvolume))) P :=
    ((integrable_Ioc_of_integrable_prod hcov.2.1 hcov.2.2.1 v).sub
      (integrable_Ioc_of_integrable_prod hcov.2.1 hcov.2.2.1 u)).bdd_mul
      (hξ.mono (ℱ.le u)).aestronglyMeasurable (.of_forall hξ_bdd)
  have hint_add1 : Integrable (fun ω ↦ ξ ω * (Z v ω - Z u ω) +
      ξ ω * ((∫ r in Set.Ioc 0 v, c r ω ∂nnvolume) - (∫ r in Set.Ioc 0 u, c r ω ∂nnvolume))) P :=
    hint_Zinc.add hint_Cdiff
  have hint_add2 : Integrable (fun ω ↦ (ξ ω * M u ω) * (K v ω - K u ω) +
      (ξ ω * K u ω) * (M v ω - M u ω)) P := hint_c1.add hint_c2
  have hident (ω : Ω) : ξ ω * ((M v ω - M u ω) * (K v ω - K u ω)) =
      (ξ ω * (Z v ω - Z u ω) +
        ξ ω * ((∫ r in Set.Ioc 0 v, c r ω ∂nnvolume) - (∫ r in Set.Ioc 0 u, c r ω ∂nnvolume))) -
      ((ξ ω * M u ω) * (K v ω - K u ω) + (ξ ω * K u ω) * (M v ω - M u ω)) := by
    simp only [Z]; ring
  simp_rw [hident]
  rw [integral_sub hint_add1.integrableOn hint_add2.integrableOn,
    integral_add hint_Zinc.integrableOn hint_Cdiff.integrableOn,
    integral_add hint_c1.integrableOn hint_c2.integrableOn,
    hZ_pull, hcross1, hcross2, zero_add, add_zero, sub_zero]
  exact setIntegral_congr_ae (ℱ.le u A hA)
    ((integral_Ioc_sub_Ioc hcov.2.1 hcov.2.2.1 huv).mono fun ω hω _ ↦ by rw [hω])

private lemma simpleGains_hasCovariationDensity {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {M K c : ℝ≥0 → Ω → ℝ}
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} {C : ℝ}
    (hM : Martingale M ℱ P) (hM₂ : ∀ r, MemLp (M r) 2 P)
    (hK : Martingale K ℱ P) (hK₂ : ∀ r, MemLp (K r) 2 P)
    (hcov : HasCovariationDensity ℱ P T M K c)
    (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∀ ω, ‖a j ω‖ ≤ C) :
    HasCovariationDensity ℱ P T (simpleGains τ n a M) K
      (fun r ω ↦ simpleHolding τ n a r ω * c r ω) := by
  have hH_sp : IsStronglyPredictable ℱ (simpleHolding τ n a) :=
    isStronglyPredictable_simpleHolding ha
  have hH_bdd : ∀ r ω, ‖simpleHolding τ n a r ω‖ ≤ (n : ℝ) * max C 0 := fun r ω ↦ by
    rw [simpleHolding_def]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ range n, ‖(Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j ω) r‖
        ≤ ∑ _j ∈ range n, max C 0 := Finset.sum_le_sum fun j hj ↦ by
          by_cases hr : r ∈ Set.Ioc (τ j) (τ (j + 1))
          · rw [Set.indicator_of_mem hr]
            exact (ha_bdd j (mem_range.mp hj) ω).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem hr, norm_zero]; exact le_max_right _ _
      _ = (n : ℝ) * max C 0 := by simp
  have hHc_sp : IsStronglyPredictable ℱ (fun r ω ↦ simpleHolding τ n a r ω * c r ω) :=
    hH_sp.mul hcov.1
  have hHc_zero : ∀ s ω, T < s → simpleHolding τ n a s ω * c s ω = 0 := fun s ω hs ↦ by
    rw [hcov.2.1 s ω hs, mul_zero]
  have hHc_int : Integrable (Function.uncurry fun r ω ↦ simpleHolding τ n a r ω * c r ω)
      ((timeMeasure T).prod P) := by
    have hsm : StronglyMeasurable (Function.uncurry (simpleHolding τ n a)) :=
      hH_sp.mono ℱ.predictable_le_prod
    exact hcov.2.2.1.bdd_mul hsm.aestronglyMeasurable (.of_forall fun p ↦ hH_bdd p.1 p.2)
  refine ⟨hHc_sp, hHc_zero, hHc_int, ?_⟩
  have hG_sa : StronglyAdapted ℱ (simpleGains τ n a M) :=
    stronglyAdapted_simpleGains hτ ha hM.stronglyAdapted
  have hI_sa : StronglyAdapted ℱ (fun t ω ↦
      ∫ r in Set.Ioc 0 t, simpleHolding τ n a r ω * c r ω ∂nnvolume) :=
    (hHc_sp.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted
  have hG₂ (t : ℝ≥0) : MemLp (simpleGains τ n a M t) 2 P := by
    rw [show simpleGains τ n a M t = fun ω ↦
        ∑ j ∈ range n, a j ω * (M (min (τ (j + 1)) t) ω - M (min (τ j) t) ω) from
      funext (simpleGains_def τ n a M t)]
    exact memLp_finsetSum _ fun j hj ↦
      memLp_bdd_mul ((hM₂ _).sub (hM₂ _))
        ((ha j (mem_range.mp hj)).mono (ℱ.le _)).aestronglyMeasurable
        (fun ω ↦ ha_bdd j (mem_range.mp hj) ω)
  have hZ_sa : StronglyAdapted ℱ (fun t ω ↦ simpleGains τ n a M t ω * K t ω -
      ∫ r in Set.Ioc 0 t, simpleHolding τ n a r ω * c r ω ∂nnvolume) :=
    fun t ↦ ((hG_sa t).mul (hK.stronglyAdapted t)).sub (hI_sa t)
  have hZ_int (t : ℝ≥0) : Integrable (fun ω ↦ simpleGains τ n a M t ω * K t ω -
      ∫ r in Set.Ioc 0 t, simpleHolding τ n a r ω * c r ω ∂nnvolume) P :=
    ((hG₂ t).integrable_mul (hK₂ t)).sub (integrable_Ioc_of_integrable_prod hHc_zero hHc_int t)
  refine ⟨hZ_sa, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hZ_int t)
    (fun _ _ _ ↦ (hZ_int s).integrableOn) (fun A hA _ ↦ ?_)
    (hZ_sa s).aestronglyMeasurable).symm
  suffices hinc :
      ∫ ω in A, (simpleGains τ n a M t ω * K t ω - simpleGains τ n a M s ω * K s ω) ∂P =
        ∫ ω in A, ((∫ r in Set.Ioc 0 t, simpleHolding τ n a r ω * c r ω ∂nnvolume) -
          (∫ r in Set.Ioc 0 s, simpleHolding τ n a r ω * c r ω ∂nnvolume)) ∂P by
    have hGK (r : ℝ≥0) : Integrable (fun ω ↦ simpleGains τ n a M r ω * K r ω) P :=
      (hG₂ r).integrable_mul (hK₂ r)
    have hIC (r : ℝ≥0) : Integrable (fun ω ↦
        ∫ u in Set.Ioc 0 r, simpleHolding τ n a u ω * c u ω ∂nnvolume) P :=
      integrable_Ioc_of_integrable_prod hHc_zero hHc_int r
    rw [integral_sub (hGK s).integrableOn (hIC s).integrableOn,
      integral_sub (hGK t).integrableOn (hIC t).integrableOn]
    rw [integral_sub (hGK t).integrableOn (hGK s).integrableOn,
      integral_sub (hIC t).integrableOn (hIC s).integrableOn] at hinc
    linarith
  have hterm1 : ∫ ω in A, simpleGains τ n a M s ω * (K t ω - K s ω) ∂P = 0 :=
    setIntegral_mul_martingale_increment_eq_zero hK hK₂ hst (hG_sa s) (hG₂ s) hA
  have hLHS_split :
      ∫ ω in A, (simpleGains τ n a M t ω * K t ω - simpleGains τ n a M s ω * K s ω) ∂P =
        ∫ ω in A, (simpleGains τ n a M t ω - simpleGains τ n a M s ω) * K t ω ∂P := by
    have h1 : Integrable (fun ω ↦ simpleGains τ n a M s ω * (K t ω - K s ω)) P :=
      (hG₂ s).integrable_mul ((hK₂ t).sub (hK₂ s))
    have h2 : Integrable (fun ω ↦ (simpleGains τ n a M t ω - simpleGains τ n a M s ω) * K t ω) P :=
      ((hG₂ t).sub (hG₂ s)).integrable_mul (hK₂ t)
    have heq : (fun ω ↦ simpleGains τ n a M t ω * K t ω - simpleGains τ n a M s ω * K s ω) =
        fun ω ↦ simpleGains τ n a M s ω * (K t ω - K s ω) +
          (simpleGains τ n a M t ω - simpleGains τ n a M s ω) * K t ω := by ext ω; ring
    rw [heq, integral_add h1.integrableOn h2.integrableOn, hterm1, zero_add]
  rw [hLHS_split]
  have hLHS_sum :
      ∫ ω in A, (simpleGains τ n a M t ω - simpleGains τ n a M s ω) * K t ω ∂P =
        ∑ j ∈ range n, ∫ ω in A, a j ω *
          ((M (min (τ (j + 1)) t) ω - M (min (τ j) t) ω) -
            (M (min (τ (j + 1)) s) ω - M (min (τ j) s) ω)) * K t ω ∂P := by
    have hsum_eq : (fun ω ↦ (simpleGains τ n a M t ω - simpleGains τ n a M s ω) * K t ω) =
        fun ω ↦ ∑ j ∈ range n, a j ω *
          ((M (min (τ (j + 1)) t) ω - M (min (τ j) t) ω) -
            (M (min (τ (j + 1)) s) ω - M (min (τ j) s) ω)) * K t ω := by
      ext ω; simp only [simpleGains_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hsum_eq, integral_finsetSum]
    intro j hj
    exact ((memLp_bdd_mul (((hM₂ _).sub (hM₂ _)).sub ((hM₂ _).sub (hM₂ _)))
      ((ha j (mem_range.mp hj)).mono (ℱ.le _)).aestronglyMeasurable
      (fun ω ↦ ha_bdd j (mem_range.mp hj) ω)).integrable_mul (hK₂ t)).integrableOn
  have hRHS_ae : ∀ᵐ ω ∂P,
      (∫ r in Set.Ioc 0 t, simpleHolding τ n a r ω * c r ω ∂nnvolume) -
        (∫ r in Set.Ioc 0 s, simpleHolding τ n a r ω * c r ω ∂nnvolume) =
      ∑ j ∈ range n, a j ω *
        ∫ r in Set.Ioc (max s (τ j)) (min t (τ (j + 1))), c r ω ∂nnvolume := by
    have hc_ae : ∀ᵐ ω ∂P, Integrable (fun r ↦ c r ω) (timeMeasure T) :=
      (hcov.2.2.1.swap).prod_right_ae
    filter_upwards [integral_Ioc_sub_Ioc hHc_zero hHc_int hst, hc_ae] with ω hsub hω
    rw [timeMeasure_eq_nnvolume_restrict] at hω
    rw [hsub]
    have h_int_Ioc (u v : ℝ≥0) : IntegrableOn (fun r ↦ c r ω) (Set.Ioc u v) nnvolume := by
      rcases le_total v T with hvT | hTv
      · exact hω.mono_measure (Measure.restrict_mono
          ((Set.Ioc_subset_Ioc_left bot_le).trans (Set.Ioc_subset_Ioc_right hvT)) le_rfl)
      · have hsub1 : Set.Ioc u v ⊆ Set.Ioc 0 T ∪ Set.Ioc T v := fun r hr ↦ by
          by_cases hT : r ≤ T
          · exact Or.inl ⟨bot_le.trans_lt hr.1, hT⟩
          · exact Or.inr ⟨lt_of_not_ge hT, hr.2⟩
        refine (IntegrableOn.union hω ((integrableOn_zero (μ := nnvolume)
          (s := Set.Ioc T v)).congr_fun
            (fun r hr ↦ (hcov.2.1 r ω hr.1).symm) measurableSet_Ioc)).mono_set hsub1
    have hsum_fn : (fun r ↦ simpleHolding τ n a r ω * c r ω) =
        fun r ↦ ∑ j ∈ range n,
          (Set.Ioc (τ j) (τ (j + 1))).indicator (fun u ↦ a j ω * c u ω) r := by
      ext r; rw [simpleHolding_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hr : r ∈ Set.Ioc (τ j) (τ (j + 1)) <;> simp [hr]
    rw [hsum_fn, integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc, integral_const_mul]
    · intro j _
      exact ((h_int_Ioc s t).const_mul (a j ω)).indicator measurableSet_Ioc
  have hRHS_int_j (j : ℕ) (hj : j ∈ range n) :
      Integrable (fun ω ↦
        a j ω * ∫ r in Set.Ioc (max s (τ j)) (min t (τ (j + 1))), c r ω ∂nnvolume) P := by
    have hj' := mem_range.mp hj
    have hdiff : Integrable (fun ω ↦ (∫ r in Set.Ioc 0 (min t (τ (j + 1))), c r ω ∂nnvolume) -
        (∫ r in Set.Ioc 0 (max s (τ j)), c r ω ∂nnvolume)) P :=
      (integrable_Ioc_of_integrable_prod hcov.2.1 hcov.2.2.1 _).sub
        (integrable_Ioc_of_integrable_prod hcov.2.1 hcov.2.2.1 _)
    by_cases hle : max s (τ j) ≤ min t (τ (j + 1))
    · have hae := integral_Ioc_sub_Ioc hcov.2.1 hcov.2.2.1 hle
      exact (hdiff.congr hae).bdd_mul ((ha j hj').mono (ℱ.le _)).aestronglyMeasurable
        (.of_forall fun ω ↦ ha_bdd j hj' ω)
    · have hemp : Set.Ioc (max s (τ j)) (min t (τ (j + 1))) = ∅ :=
        Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hle))
      simp [hemp]
  rw [hLHS_sum, setIntegral_congr_ae (ℱ.le s A hA) (hRHS_ae.mono fun ω hω _ ↦ hω),
    integral_finsetSum _ fun j hj ↦ (hRHS_int_j j hj).integrableOn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  have hjj : τ j ≤ τ (j + 1) := hτ hj'.le hj' (Nat.le_succ j)
  by_cases hle : max s (τ j) ≤ min t (τ (j + 1))
  · let α := max s (τ j)
    let β := min t (τ (j + 1))
    have hαβ : α ≤ β := hle
    have hM_inc (ω : Ω) :
        (M (min (τ (j + 1)) t) ω - M (min (τ j) t) ω) -
          (M (min (τ (j + 1)) s) ω - M (min (τ j) s) ω) = M β ω - M α ω := by
      have h1 : τ j ≤ t := (le_max_right s (τ j)).trans (hαβ.trans (min_le_left t (τ (j + 1))))
      have h2 : s ≤ τ (j + 1) :=
        (le_max_left s (τ j)).trans (hαβ.trans (min_le_right t (τ (j + 1))))
      rw [min_comm (τ (j + 1)) t, min_eq_left h1, min_eq_right h2]
      rcases le_total s (τ j) with hsj | hjs
      · rw [min_eq_right hsj, show α = τ j from max_eq_right hsj]; ring
      · rw [min_eq_left hjs, show α = s from max_eq_left hjs]; ring
    simp_rw [hM_inc]
    have hAα : MeasurableSet[ℱ α] A := ℱ.mono (le_max_left s (τ j)) A hA
    have hAβ : MeasurableSet[ℱ β] A := ℱ.mono hαβ A hAα
    have haα : StronglyMeasurable[ℱ α] (a j) := (ha j hj').mono (ℱ.mono (le_max_right s (τ j)))
    have haβ : StronglyMeasurable[ℱ β] (a j) := haα.mono (ℱ.mono hαβ)
    have hstep1 : ∫ ω in A, (a j ω * (M β ω - M α ω)) * (K t ω - K β ω) ∂P = 0 :=
      setIntegral_mul_martingale_increment_eq_zero hK hK₂ (min_le_left t (τ (j + 1)))
        (haβ.mul ((hM.stronglyAdapted β).sub ((hM.stronglyAdapted α).mono (ℱ.mono hαβ))))
        (memLp_bdd_mul ((hM₂ β).sub (hM₂ α)) (haβ.mono (ℱ.le β)).aestronglyMeasurable
          (fun ω ↦ ha_bdd j hj' ω)) hAβ
    have hstep2 : ∫ ω in A, (a j ω * K α ω) * (M β ω - M α ω) ∂P = 0 :=
      setIntegral_mul_martingale_increment_eq_zero hM hM₂ hαβ
        (haα.mul (hK.stronglyAdapted α))
        (memLp_bdd_mul (hK₂ α) (haα.mono (ℱ.le α)).aestronglyMeasurable
          (fun ω ↦ ha_bdd j hj' ω)) hAα
    have hstep3 := setIntegral_bdd_mul_covariation_increment hM hM₂ hK hK₂ hcov hαβ haα
      (ha_bdd j hj') hAα
    have hint1 : Integrable (fun ω ↦ (a j ω * (M β ω - M α ω)) * (K t ω - K β ω)) P :=
      (memLp_bdd_mul ((hM₂ β).sub (hM₂ α)) (haβ.mono (ℱ.le β)).aestronglyMeasurable
        (fun ω ↦ ha_bdd j hj' ω)).integrable_mul ((hK₂ t).sub (hK₂ β))
    have hint2 : Integrable (fun ω ↦ (a j ω * K α ω) * (M β ω - M α ω)) P :=
      (memLp_bdd_mul (hK₂ α) (haα.mono (ℱ.le α)).aestronglyMeasurable
        (fun ω ↦ ha_bdd j hj' ω)).integrable_mul ((hM₂ β).sub (hM₂ α))
    have hint3 : Integrable (fun ω ↦ a j ω * ((M β ω - M α ω) * (K β ω - K α ω))) P :=
      (((hM₂ β).sub (hM₂ α)).integrable_mul ((hK₂ β).sub (hK₂ α))).bdd_mul
        (haα.mono (ℱ.le α)).aestronglyMeasurable (.of_forall fun ω ↦ ha_bdd j hj' ω)
    have hint12 : Integrable (fun ω ↦ (a j ω * (M β ω - M α ω)) * (K t ω - K β ω) +
        (a j ω * K α ω) * (M β ω - M α ω)) P := hint1.add hint2
    have hdecomp (ω : Ω) : a j ω * (M β ω - M α ω) * K t ω =
        ((a j ω * (M β ω - M α ω)) * (K t ω - K β ω) +
          (a j ω * K α ω) * (M β ω - M α ω)) +
          a j ω * ((M β ω - M α ω) * (K β ω - K α ω)) := by ring
    simp_rw [hdecomp]
    rw [integral_add hint12.integrableOn hint3.integrableOn,
      integral_add hint1.integrableOn hint2.integrableOn, hstep1, hstep2, zero_add, zero_add,
      hstep3]
  · have hemp : Set.Ioc (max s (τ j)) (min t (τ (j + 1))) = ∅ :=
      Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hle))
    have hzero : ∀ ω, (M (min (τ (j + 1)) t) ω - M (min (τ j) t) ω) -
        (M (min (τ (j + 1)) s) ω - M (min (τ j) s) ω) = 0 := fun ω ↦ by
      have hgt : min t (τ (j + 1)) < max s (τ j) := lt_of_not_ge hle
      rcases lt_max_iff.mp hgt with hlt | hlt
      · rcases min_lt_iff.mp hlt with hts | hjs
        · exact absurd hst (not_le_of_gt hts)
        · have hjt : τ (j + 1) ≤ t := hjs.le.trans hst
          have hj0s : τ j ≤ s := hjj.trans hjs.le
          have hj0t : τ j ≤ t := hj0s.trans hst
          rw [min_eq_left hjt, min_eq_left hj0t, min_eq_left hjs.le, min_eq_left hj0s]; ring
      · rcases min_lt_iff.mp hlt with ht0 | hjj'
        · have hs0 : s ≤ τ j := hst.trans ht0.le
          have hs1 : s ≤ τ (j + 1) := hs0.trans hjj
          have ht1 : t ≤ τ (j + 1) := ht0.le.trans hjj
          rw [min_eq_right ht1, min_eq_right ht0.le, min_eq_right hs1, min_eq_right hs0]; ring
        · exact absurd hjj (not_le_of_gt hjj')
    simp [hemp, hzero]

private lemma simpleGains_hasBracketMartingale {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {M q : ℝ≥0 → Ω → ℝ}
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} {C : ℝ}
    (hq : HasBracketDensity ℱ P T M q) (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∀ ω, ‖a j ω‖ ≤ C) :
    HasCovariationDensity ℱ P T (simpleGains τ n a M) (simpleGains τ n a M)
      (fun r ω ↦ simpleHolding τ n a r ω ^ 2 * q r ω) := by
  have hG_mart : Martingale (simpleGains τ n a M) ℱ P :=
    hq.1.simpleGains_of_bdd hτ ha fun j hj ↦ ⟨C, .of_forall fun ω ↦ ha_bdd j hj ω⟩
  have hG₂ (r : ℝ≥0) : MemLp (simpleGains τ n a M r) 2 P := by
    rw [show simpleGains τ n a M r = fun ω ↦
        ∑ j ∈ range n, a j ω * (M (min (τ (j + 1)) r) ω - M (min (τ j) r) ω) from
      funext (simpleGains_def τ n a M r)]
    exact memLp_finsetSum _ fun j hj ↦
      memLp_bdd_mul ((hq.2.2.2.1 _).sub (hq.2.2.2.1 _))
        ((ha j (mem_range.mp hj)).mono (ℱ.le _)).aestronglyMeasurable
        (fun ω ↦ ha_bdd j (mem_range.mp hj) ω)
  have hcov1 := simpleGains_hasCovariationDensity hq.1 hq.2.2.2.1 hq.1 hq.2.2.2.1
    hq.hasCovariationDensity_self hτ ha ha_bdd
  have hcov2 := simpleGains_hasCovariationDensity hq.1 hq.2.2.2.1 hG_mart hG₂
    hcov1.symm hτ ha ha_bdd
  simpa only [sq, mul_assoc] using hcov2

private lemma simpleGains_integral_sq_eq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {M q : ℝ≥0 → Ω → ℝ}
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} {C : ℝ}
    (hq : HasBracketDensity ℱ P T M q) (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∀ ω, ‖a j ω‖ ≤ C) (t : ℝ≥0) :
    ∫ ω, simpleGains τ n a M t ω ^ 2 ∂P =
      ∫ ω, (∫ r in Set.Ioc 0 t, simpleHolding τ n a r ω ^ 2 * q r ω ∂nnvolume) ∂P := by
  have hG₂ (r : ℝ≥0) : MemLp (simpleGains τ n a M r) 2 P := by
    rw [show simpleGains τ n a M r = fun ω ↦
        ∑ j ∈ range n, a j ω * (M (min (τ (j + 1)) r) ω - M (min (τ j) r) ω) from
      funext (simpleGains_def τ n a M r)]
    exact memLp_finsetSum _ fun j hj ↦
      memLp_bdd_mul ((hq.2.2.2.1 _).sub (hq.2.2.2.1 _))
        ((ha j (mem_range.mp hj)).mono (ℱ.le _)).aestronglyMeasurable
        (fun ω ↦ ha_bdd j (mem_range.mp hj) ω)
  have hcov := simpleGains_hasBracketMartingale hq hτ ha ha_bdd
  have heq := hcov.integral_mul_eq hG₂ hG₂ (.of_forall fun ω ↦ by simp [simpleGains_def]) t
  simpa only [sq] using heq

private lemma integral_prod_withDensity_eq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {q : ℝ≥0 → Ω → ℝ}
    (hq_sp : IsStronglyPredictable ℱ q) (hq_nn : ∀ s ω, 0 ≤ q s ω)
    {f : ℝ≥0 → Ω → ℝ} (hf_sp : IsStronglyPredictable ℱ f)
    (hfq_int : Integrable (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 * q p.1 p.2) ((timeMeasure T).prod P)) :
    ∫ ω, (∫ r in Set.Ioc 0 T, f r ω * q r ω ∂nnvolume) ∂P =
      ∫ p, f p.1 p.2 ∂((ℱ.predictableMeasure P T).withDensity
        fun p ↦ ENNReal.ofReal (q p.1 p.2)) := by
  let μp : @Measure (ℝ≥0 × Ω) ℱ.predictable := ℱ.predictableMeasure P T
  have hwd := @TauCeti.Probability.integral_withDensity_ofReal (ℝ≥0 × Ω) ℝ ℱ.predictable _ _ μp
    (fun p : ℝ≥0 × Ω ↦ q p.1 p.2) hq_sp.measurable.aemeasurable (.of_forall fun p ↦ hq_nn p.1 p.2)
    (fun p ↦ f p.1 p.2)
  rw [hwd]
  simp_rw [smul_eq_mul, mul_comm (q _ _)]
  change ∫ ω, (∫ r in Set.Ioc 0 T, f r ω * q r ω ∂nnvolume) ∂P =
      ∫ p, (Function.uncurry f * Function.uncurry q) p ∂ℱ.predictableMeasure P T
  rw [ℱ.integral_predictableMeasure P (StronglyMeasurable.mul hf_sp hq_sp) T]
  change ∫ ω, (∫ r in Set.Ioc 0 T, f r ω * q r ω ∂nnvolume) ∂P =
      ∫ p : ℝ≥0 × Ω, f p.1 p.2 * q p.1 p.2 ∂((timeMeasure T).prod P)
  rw [MeasureTheory.integral_prod_symm _ hfq_int]
  simp_rw [timeMeasure_eq_nnvolume_restrict]

private lemma eLpNorm_two_withDensity_sq {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {q : ℝ≥0 → Ω → ℝ}
    (hq_sp : IsStronglyPredictable ℱ q) (hq_nn : ∀ s ω, 0 ≤ q s ω)
    {H : ℝ≥0 → Ω → ℝ} (hH_sp : IsStronglyPredictable ℱ H)
    (hHq_int : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2 * q p.1 p.2) ((timeMeasure T).prod P)) :
    MemLp (Function.uncurry H) 2
        ((ℱ.predictableMeasure P T).withDensity fun p ↦ ENNReal.ofReal (q p.1 p.2)) ∧
      ∫ p, H p.1 p.2 ^ 2 ∂((ℱ.predictableMeasure P T).withDensity
        fun p ↦ ENNReal.ofReal (q p.1 p.2)) =
      ∫ p, H p.1 p.2 ^ 2 * q p.1 p.2 ∂((timeMeasure T).prod P) := by
  let μp : @Measure (ℝ≥0 × Ω) ℱ.predictable := ℱ.predictableMeasure P T
  let μM : @Measure (ℝ≥0 × Ω) ℱ.predictable := μp.withDensity fun p ↦ ENNReal.ofReal (q p.1 p.2)
  have hsq_int : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2) μM := by
    have hiff := @TauCeti.Probability.integrable_withDensity_ofReal_iff (ℝ≥0 × Ω) ℝ ℱ.predictable
      _ _ μp (fun p ↦ H p.1 p.2 ^ 2) (fun p : ℝ≥0 × Ω ↦ q p.1 p.2)
      hq_sp.measurable.aemeasurable (.of_forall fun p ↦ hq_nn p.1 p.2)
    dsimp only [μM]
    rw [hiff]
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 • H p.1 p.2 ^ 2) := hq_sp.smul (hH_sp.pow 2)
    have hmem1 : MemLp (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 • H p.1 p.2 ^ 2) 1 μp := by
      rw [ℱ.memLp_predictableMeasure_iff P hsm T 1, memLp_one_iff_integrable]
      simpa only [smul_eq_mul, mul_comm (q _ _)] using hHq_int
    exact memLp_one_iff_integrable.mp hmem1
  have hmem2 : MemLp (Function.uncurry H) 2 μM :=
    (memLp_two_iff_integrable_sq hH_sp.aestronglyMeasurable).mpr hsq_int
  refine ⟨hmem2, ?_⟩
  have hwd := @TauCeti.Probability.integral_withDensity_ofReal (ℝ≥0 × Ω) ℝ ℱ.predictable _ _ μp
    (fun p : ℝ≥0 × Ω ↦ q p.1 p.2) hq_sp.measurable.aemeasurable (.of_forall fun p ↦ hq_nn p.1 p.2)
    (fun p ↦ H p.1 p.2 ^ 2)
  rw [hwd]
  simp_rw [smul_eq_mul, mul_comm (q _ _)]
  exact ℱ.integral_predictableMeasure P ((hH_sp.pow 2).mul hq_sp) T

/-- For any $L^2$ real function `f`, `(eLpNorm f 2 μ) ^ (2 : ℝ) = ENNReal.ofReal (∫ x, f x ^ 2)`. -/
theorem eLpNorm_two_sq_eq_ofReal_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable,
    ← ENNReal.rpow_mul, ENNReal.toReal_ofNat, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two, sq_abs]

private lemma integral_sq_tendsto_zero_of_eLpNorm_tendsto_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf : ∀ m, MemLp (f m) 2 μ)
    (ht : Tendsto (fun m ↦ eLpNorm (f m) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, f m x ^ 2 ∂μ) atTop (𝓝 0) := by
  have hsq (m : ℕ) : ENNReal.ofReal (∫ x, f m x ^ 2 ∂μ) = eLpNorm (f m) 2 μ ^ (2 : ℝ) :=
    (eLpNorm_two_sq_eq_ofReal_integral_sq (hf m)).symm
  have hto : Tendsto (fun m ↦ ENNReal.ofReal (∫ x, f m x ^ 2 ∂μ)) atTop (𝓝 0) := by
    simp_rw [hsq]
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
      (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp ht
  have htr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hto
  simpa only [Function.comp_def, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] using htr

/-- Cauchy–Schwarz bound for the $L^1$ distance between products `f * h` and `g * h`. -/
theorem eLpNorm_one_mul_sub_le {P : Measure Ω} {f g h : Ω → ℝ} :
    eLpNorm (fun ω ↦ f ω * h ω - g ω * h ω) 1 P ≤ eLpNorm (f - g) 2 P * eLpNorm h 2 P := by
  have heq : (fun ω ↦ f ω * h ω - g ω * h ω) = (f - g) • h := by
    ext ω; simp [sub_mul, smul_eq_mul]
  rw [heq]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (r := 1) one_pos

private lemma abs_mul_le_weighted_sq {a b q q' δ : ℝ} (hδ : 0 < δ)
    (hq : 0 ≤ q) (hq' : 0 ≤ q') (hcs : b ^ 2 ≤ q * q') :
    |a * b| ≤ (1 / (2 * δ)) * (a ^ 2 * q) + (δ / 2) * q' := by
  have h1 : 0 ≤ a ^ 2 * q := mul_nonneg (sq_nonneg a) hq
  have h2 : (2 * δ * |a * b|) ^ 2 ≤ (a ^ 2 * q + δ ^ 2 * q') ^ 2 := by
    have hsq : (2 * δ * |a * b|) ^ 2 = 4 * δ ^ 2 * a ^ 2 * b ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, mul_pow]; ring
    rw [hsq]
    nlinarith [sq_nonneg (a ^ 2 * q - δ ^ 2 * q'), sq_nonneg (δ * a)]
  have h3 : 2 * δ * |a * b| ≤ a ^ 2 * q + δ ^ 2 * q' :=
    le_of_sq_le_sq h2 (by positivity)
  have h4 : 0 < 2 * δ := by linarith
  rw [div_mul_eq_mul_div, one_mul]
  have : |a * b| ≤ (a ^ 2 * q + δ ^ 2 * q') / (2 * δ) := (le_div_iff₀' h4).mpr h3
  have heq : (a ^ 2 * q + δ ^ 2 * q') / (2 * δ) = a ^ 2 * q / (2 * δ) + δ / 2 * q' := by
    field_simp
  linarith

private lemma abs_sq_sub_sq_mul_le {u v q δ : ℝ} (hδ : 0 < δ) (hq : 0 ≤ q) :
    |u ^ 2 - v ^ 2| * q ≤ (1 + 1 / δ) * ((u - v) ^ 2 * q) + δ * (v ^ 2 * q) := by
  have h1 : |u ^ 2 - v ^ 2| ≤ (u - v) ^ 2 + 2 * |u - v| * |v| := by
    have heq : u ^ 2 - v ^ 2 = (u - v) ^ 2 + 2 * (u - v) * v := by ring
    rw [heq]
    calc |(u - v) ^ 2 + 2 * (u - v) * v|
        ≤ |(u - v) ^ 2| + |2 * (u - v) * v| := abs_add_le _ _
      _ = (u - v) ^ 2 + 2 * |u - v| * |v| := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos two_pos]
  have h2 : 2 * |u - v| * |v| ≤ (1 / δ) * (u - v) ^ 2 + δ * v ^ 2 := by
    have hmul : 2 * δ * |u - v| * |v| ≤ (u - v) ^ 2 + δ ^ 2 * v ^ 2 := by
      nlinarith [sq_nonneg (|u - v| - δ * |v|), sq_abs (u - v), sq_abs v]
    have : 2 * |u - v| * |v| ≤ ((u - v) ^ 2 + δ ^ 2 * v ^ 2) / δ := by
      rw [le_div_iff₀ hδ]; linarith
    have heq : ((u - v) ^ 2 + δ ^ 2 * v ^ 2) / δ = (1 / δ) * (u - v) ^ 2 + δ * v ^ 2 := by
      field_simp
    linarith
  have h3 : |u ^ 2 - v ^ 2| ≤ (1 + 1 / δ) * (u - v) ^ 2 + δ * v ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_right h3 hq
  linarith

private lemma tendsto_zero_of_forall_pos_weighted_bound {u : ℕ → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (hu_nn : ∀ m, 0 ≤ u m) (hC : 0 ≤ C) (ha : Tendsto a atTop (𝓝 0))
    (hbound : ∀ δ > 0, ∀ m, u m ≤ (1 + 1 / δ) * a m + δ * C) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  have hδC : δ * C < ε / 2 := by
    have h1 : δ * C ≤ δ * (C + 1) := by nlinarith
    have h2 : δ * (C + 1) = ε / 2 := by dsimp [δ]; field_simp
    have h3 : δ * C < δ * (C + 1) := by nlinarith
    linarith
  let K : ℝ := 1 + 1 / δ
  have hK : 0 < K := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / (2 * K)) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn m)]
  have ham : a m < ε / (2 * K) := by
    have := hN m hm; rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self (a m)).trans_lt this
  have hKa : K * a m < ε / 2 := by
    calc K * a m < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left ham hK
      _ = ε / 2 := by field_simp
  linarith [hbound δ hδ m]

/-- **General continuous $L^2$-martingale stochastic integral with absolutely continuous bracket**:
given `HasBracketDensity ℱ P T M q` on a probability space `(Ω, ℱ, P)` and a strongly predictable
integrand `H` (vanishing past `T`) with `Integrable (H^2 * q) ((timeMeasure T).prod P)`, there
exists a continuous $L^2$ `ℱ`-martingale `I` (frozen past `T`, `I 0 =ᵐ 0`) having bracket density
`H^2 * q`, satisfying the universal cross-variation density law `H * c` against every $L^2$
`ℱ`-martingale `K` with covariation density `c` dominated by `√(q * q')` for an integrable `q'`. -/
theorem exists_martingaleIntegral {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {M q H : ℝ≥0 → Ω → ℝ}
    (hq : HasBracketDensity ℱ P T M q)
    (hH_sp : IsStronglyPredictable ℱ H) (hH_zero : ∀ s ω, T < s → H s ω = 0)
    (hHq_int : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2 * q p.1 p.2)
      ((timeMeasure T).prod P)) :
    ∃ I : ℝ≥0 → Ω → ℝ,
      Martingale I ℱ P ∧ IsStronglyPredictable ℱ I ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) ∧ (I 0 =ᵐ[P] 0) ∧
      (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧ (∀ t : ℝ≥0, I t =ᵐ[P] I (min t T)) ∧
      Martingale (fun t ω ↦ I t ω ^ 2 - ∫ r in Set.Ioc 0 t, H r ω ^ 2 * q r ω ∂nnvolume) ℱ P ∧
      ∀ (K c q' : ℝ≥0 → Ω → ℝ),
        Martingale K ℱ P → (∀ t : ℝ≥0, MemLp (K t) 2 P) →
        HasCovariationDensity ℱ P T M K c →
        (∀ s ω, 0 ≤ q' s ω) →
        Integrable (Function.uncurry q') ((timeMeasure T).prod P) →
        (∀ s ω, c s ω ^ 2 ≤ q s ω * q' s ω) →
        HasCovariationDensity ℱ P T I K (fun s ω ↦ H s ω * c s ω) := by
  let μp := ℱ.predictableMeasure P T
  let μM : @Measure (ℝ≥0 × Ω) ℱ.predictable := μp.withDensity fun p ↦ ENNReal.ofReal (q p.1 p.2)
  have hq_sp := hq.2.2.2.2.2.1
  have hq_nn := hq.2.2.2.2.2.2.1
  have hq_zero := hq.2.2.2.2.2.2.2.1
  have hq_int := hq.2.2.2.2.2.2.2.2.1
  have hμM_univ : μM Set.univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hq_int_p : Integrable (Function.uncurry q) μp :=
      memLp_one_iff_integrable.mp
        ((ℱ.memLp_predictableMeasure_iff P hq_sp T 1).mpr (memLp_one_iff_integrable.mpr hq_int))
    have heq : (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (q p.1 p.2)) =
        fun p ↦ ENNReal.ofReal (Function.uncurry q p) := rfl
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hq_int_p (.of_forall fun p ↦ hq_nn p.1 p.2)]
    exact ENNReal.ofReal_lt_top
  have hμM_fin : ∀ s t A, MeasurableSet[ℱ s] A → μM (Set.Ioc s t ×ˢ A) ≠ ∞ := fun s t A _ ↦
    ((measure_mono (Set.subset_univ _)).trans_lt hμM_univ).ne
  have hμM_zero : μM ({0} ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [withDensity_apply _ (by simpa only [NNReal.bot_eq_zero] using
      measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) MeasurableSet.univ)]
    have h0 : μp ({0} ×ˢ (Set.univ : Set Ω)) = 0 :=
      ℱ.predictableMeasure_singleton_zero_prod P T MeasurableSet.univ
    rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
  have hH_mem : MemLp (Function.uncurry H) 2 μM :=
    (eLpNorm_two_withDensity_sq hq_sp hq_nn hH_sp hHq_int).1
  have happrox (m : ℕ) :=
    ℱ.exists_simpleHolding_eLpNorm_sub_lt μM hμM_fin hμM_zero hH_mem
      (ε := ((m : ℝ≥0∞) + 1)⁻¹) (ENNReal.inv_pos.mpr (by simp))
  choose n τ a C hτ₀ hτ ha ha_bdd herr using happrox
  let Hm (m : ℕ) : ℝ≥0 → Ω → ℝ := simpleHolding (τ m) (n m) (a m)
  let Gm (m : ℕ) : ℝ≥0 → Ω → ℝ := simpleGains (τ m) (n m) (a m) M
  have hHm_sp (m : ℕ) : IsStronglyPredictable ℱ (Hm m) := isStronglyPredictable_simpleHolding (ha m)
  have hHm_bdd (m : ℕ) (r : ℝ≥0) (ω : Ω) : ‖Hm m r ω‖ ≤ (n m : ℝ) * max (C m) 0 := by
    dsimp only [Hm]; rw [simpleHolding_def]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ range (n m), ‖(Set.Ioc (τ m j) (τ m (j + 1))).indicator (fun _ ↦ a m j ω) r‖
        ≤ ∑ _j ∈ range (n m), max (C m) 0 := Finset.sum_le_sum fun j hj ↦ by
          by_cases hr : r ∈ Set.Ioc (τ m j) (τ m (j + 1))
          · rw [Set.indicator_of_mem hr]
            exact (ha_bdd m j (mem_range.mp hj) ω).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem hr, norm_zero]; exact le_max_right _ _
      _ = (n m : ℝ) * max (C m) 0 := by simp
  have hHm_sq_int (m : ℕ) :
      Integrable (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 ^ 2 * q p.1 p.2) ((timeMeasure T).prod P) := by
    have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 ^ 2) :=
      ((hHm_sp m).pow 2).mono ℱ.predictable_le_prod
    exact hq_int.bdd_mul hsm.aestronglyMeasurable (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hHm_bdd m p.1 p.2) 2)
  have hGm_mart (m : ℕ) : Martingale (Gm m) ℱ P :=
    hq.1.simpleGains_of_bdd (hτ m).monotoneOn (ha m) fun j hj ↦
      ⟨C m, .of_forall fun ω ↦ ha_bdd m j hj ω⟩
  have hGm_cont (m : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ Gm m t ω) := by
    filter_upwards [hq.2.2.1] with ω hω
    simp_rw [Gm, simpleGains_def]; fun_prop
  have hGm_mem (m : ℕ) (t : ℝ≥0) : MemLp (Gm m t) 2 P := by
    rw [show Gm m t = fun ω ↦ ∑ j ∈ range (n m),
        a m j ω * (M (min (τ m (j + 1)) t) ω - M (min (τ m j) t) ω) from
      funext (simpleGains_def (τ m) (n m) (a m) M t)]
    exact memLp_finsetSum _ fun j hj ↦
      memLp_bdd_mul ((hq.2.2.2.1 _).sub (hq.2.2.2.1 _))
        ((ha m j (mem_range.mp hj)).mono (ℱ.le _)).aestronglyMeasurable
        (fun ω ↦ ha_bdd m j (mem_range.mp hj) ω)
  have hGm_zero (m : ℕ) (ω : Ω) : Gm m 0 ω = 0 := by simp [Gm, simpleGains_def]
  have hGm_frozen (m : ℕ) (t : ℝ≥0) (ω : Ω) : Gm m t ω = Gm m (min t T) ω := by
    simp only [Gm, simpleGains_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : M (min (τ m (j + 1)) t) ω = M (min (τ m (j + 1)) (min t T)) ω := by
      rw [hq.2.2.2.2.1 (min (τ m (j + 1)) t), hq.2.2.2.2.1 (min (τ m (j + 1)) (min t T))]
      congr 1; simp [min_assoc]
    have h2 : M (min (τ m j) t) ω = M (min (τ m j) (min t T)) ω := by
      rw [hq.2.2.2.2.1 (min (τ m j) t), hq.2.2.2.2.1 (min (τ m j) (min t T))]
      congr 1; simp [min_assoc]
    rw [h1, h2]
  have herr_tendsto : Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 - H p.1 p.2) 2 μM) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (fun _ ↦ bot_le) (fun m ↦ ?_)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using (herr m).le
  have hdiff_H_sq_int (m : ℕ) : Integrable
      (fun p : ℝ≥0 × Ω ↦ (Hm m p.1 p.2 - H p.1 p.2) ^ 2 * q p.1 p.2) ((timeMeasure T).prod P) := by
    have hsm : StronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ (Hm m p.1 p.2 - H p.1 p.2) ^ 2 * q p.1 p.2) :=
      (((hHm_sp m).sub hH_sp |>.pow 2).mul hq_sp).mono ℱ.predictable_le_prod
    refine ((hHm_sq_int m).add hHq_int |>.const_mul 2).mono' hsm.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hnn : 0 ≤ (Hm m p.1 p.2 - H p.1 p.2) ^ 2 * q p.1 p.2 :=
      mul_nonneg (sq_nonneg _) (hq_nn p.1 p.2)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (Hm m p.1 p.2 + H p.1 p.2), hq_nn p.1 p.2]
  have hdiff_H_sp (m : ℕ) : IsStronglyPredictable ℱ (fun s ω ↦ Hm m s ω - H s ω) :=
    (hHm_sp m).sub hH_sp
  have hdiff_H_sq_tendsto : Tendsto (fun m ↦ ∫ p, (Hm m p.1 p.2 - H p.1 p.2) ^ 2 * q p.1 p.2
      ∂((timeMeasure T).prod P)) atTop (𝓝 0) := by
    have heq (m : ℕ) :=
      (eLpNorm_two_withDensity_sq hq_sp hq_nn (hdiff_H_sp m) (hdiff_H_sq_int m)).2
    simp_rw [← heq]
    exact @integral_sq_tendsto_zero_of_eLpNorm_tendsto_zero (ℝ≥0 × Ω) ℱ.predictable μM
      (fun m p ↦ Hm m p.1 p.2 - H p.1 p.2)
      (fun m ↦ (eLpNorm_two_withDensity_sq hq_sp hq_nn (hdiff_H_sp m) (hdiff_H_sq_int m)).1)
      herr_tendsto
  have hdiff_iso (m₁ m₂ : ℕ) (t : ℝ≥0) :
      eLpNorm (Gm m₁ t - Gm m₂ t) 2 P ≤
        eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m₁ p.1 p.2 - Hm m₂ p.1 p.2) 2 μM := by
    obtain ⟨nd, τd, ad, hτd₀, hτd, had, -, hhold⟩ := exists_simpleHolding_sub (P := P)
      (ha m₁) (ha m₂)
      (fun j hj ↦ MemLp.of_bound ((ha m₁ j hj).mono (ℱ.le _)).aestronglyMeasurable (C m₁)
        (.of_forall fun ω ↦ ha_bdd m₁ j hj ω))
      (fun j hj ↦ MemLp.of_bound ((ha m₂ j hj).mono (ℱ.le _)).aestronglyMeasurable (C m₂)
        (.of_forall fun ω ↦ ha_bdd m₂ j hj ω))
    have had_bdd : ∀ j < nd, ∀ ω,
        ‖ad j ω‖ ≤ (n m₁ : ℝ) * max (C m₁) 0 + (n m₂ : ℝ) * max (C m₂) 0 := by
      intro j hj ω
      have hmem : τd (j + 1) ∈ Set.Ioc (τd j) (τd (j + 1)) :=
        ⟨hτd hj.le (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j), le_rfl⟩
      rw [← simpleHolding_of_mem_Ioc (a := ad) hτd.monotoneOn hj hmem ω, hhold]
      exact (norm_sub_le _ _).trans (add_le_add (hHm_bdd m₁ _ ω) (hHm_bdd m₂ _ ω))
    have hG_eq : Gm m₁ t - Gm m₂ t = simpleGains τd nd ad M t := by
      ext ω
      exact (simpleGains_eq_sub_of_simpleHolding_eq_sub hτd.monotoneOn (hτ m₁).monotoneOn
        (hτ m₂).monotoneOn M t ω fun u _ ↦ hhold u ω).symm
    have hsq_G := simpleGains_integral_sq_eq hq hτd.monotoneOn had had_bdd t
    have hdiff_sp : IsStronglyPredictable ℱ (fun s ω ↦ Hm m₁ s ω - Hm m₂ s ω) :=
      (hHm_sp m₁).sub (hHm_sp m₂)
    have hdiff_sq_sp : IsStronglyPredictable ℱ (fun s ω ↦ (Hm m₁ s ω - Hm m₂ s ω) ^ 2) :=
      hdiff_sp.pow 2
    have hdiff_sq_int : Integrable (fun p : ℝ≥0 × Ω ↦
        (Hm m₁ p.1 p.2 - Hm m₂ p.1 p.2) ^ 2 * q p.1 p.2) ((timeMeasure T).prod P) := by
      have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (Hm m₁ p.1 p.2 - Hm m₂ p.1 p.2) ^ 2) :=
        hdiff_sq_sp.mono ℱ.predictable_le_prod
      exact hq_int.bdd_mul hsm.aestronglyMeasurable (.of_forall fun p ↦ by
        have hb := (norm_sub_le (Hm m₁ p.1 p.2) (Hm m₂ p.1 p.2)).trans
          (add_le_add (hHm_bdd m₁ p.1 p.2) (hHm_bdd m₂ p.1 p.2))
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2)
    have hsq_le : ∫ ω, (Gm m₁ t ω - Gm m₂ t ω) ^ 2 ∂P ≤
        ∫ p, (Hm m₁ p.1 p.2 - Hm m₂ p.1 p.2) ^ 2 ∂μM := by
      rw [show (fun ω ↦ (Gm m₁ t ω - Gm m₂ t ω) ^ 2) = fun ω ↦ simpleGains τd nd ad M t ω ^ 2 from
        funext fun ω ↦ by rw [← Pi.sub_apply, hG_eq], hsq_G]
      have hmono :
          ∫ ω, (∫ r in Set.Ioc 0 t, simpleHolding τd nd ad r ω ^ 2 * q r ω ∂nnvolume) ∂P ≤
            ∫ ω, (∫ r in Set.Ioc 0 T, (Hm m₁ r ω - Hm m₂ r ω) ^ 2 * q r ω ∂nnvolume) ∂P := by
        have hint_lhs : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 t,
            simpleHolding τd nd ad r ω ^ 2 * q r ω ∂nnvolume) P :=
          integrable_Ioc_of_integrable_prod (c := fun r ω ↦ simpleHolding τd nd ad r ω ^ 2 * q r ω)
            (fun s ω hs ↦ by rw [hq_zero s ω hs, mul_zero])
            (hdiff_sq_int.congr (.of_forall fun p ↦ by simp only [Hm, hhold]; rfl)) t
        have hint_rhs : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 T,
            (Hm m₁ r ω - Hm m₂ r ω) ^ 2 * q r ω ∂nnvolume) P :=
          integrable_Ioc_of_integrable_prod
            (c := fun r ω ↦ (Hm m₁ r ω - Hm m₂ r ω) ^ 2 * q r ω)
            (fun s ω hs ↦ by rw [hq_zero s ω hs, mul_zero])
            hdiff_sq_int T
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [(hdiff_sq_int.swap).prod_right_ae] with ω hω
        rw [timeMeasure_eq_nnvolume_restrict] at hω
        rw [integral_Ioc_eq_of_eq_zero_gt (c := fun r ω ↦ simpleHolding τd nd ad r ω ^ 2 * q r ω)
          (fun s ω hs ↦ by rw [hq_zero s ω hs, mul_zero]) t ω]
        simp_rw [hhold]
        exact setIntegral_mono_set hω (.of_forall fun r ↦ mul_nonneg (sq_nonneg _) (hq_nn r ω))
          (.of_forall (Set.Ioc_subset_Ioc_right (min_le_right t T)))
      exact hmono.trans_eq (integral_prod_withDensity_eq hq_sp hq_nn hdiff_sq_sp hdiff_sq_int)
    have hdiff_mem : MemLp (fun p : ℝ≥0 × Ω ↦ Hm m₁ p.1 p.2 - Hm m₂ p.1 p.2) 2 μM :=
      (eLpNorm_two_withDensity_sq hq_sp hq_nn hdiff_sp hdiff_sq_int).1
    have h1 := eLpNorm_two_sq_eq_ofReal_integral_sq ((hGm_mem m₁ t).sub (hGm_mem m₂ t))
    have h2 := @eLpNorm_two_sq_eq_ofReal_integral_sq (ℝ≥0 × Ω) ℱ.predictable μM _ hdiff_mem
    have hpow : eLpNorm (Gm m₁ t - Gm m₂ t) 2 P ^ (2 : ℝ) ≤
        eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m₁ p.1 p.2 - Hm m₂ p.1 p.2) 2 μM ^ (2 : ℝ) := by
      rw [h1, h2]; exact ENNReal.ofReal_le_ofReal hsq_le
    calc eLpNorm (Gm m₁ t - Gm m₂ t) 2 P
        = (eLpNorm (Gm m₁ t - Gm m₂ t) 2 P ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
      _ ≤ (eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m₁ p.1 p.2 - Hm m₂ p.1 p.2) 2 μM ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
            ENNReal.rpow_le_rpow hpow (by norm_num)
      _ = eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m₁ p.1 p.2 - Hm m₂ p.1 p.2) 2 μM := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
  have hcau (t : ℝ≥0) : CauchySeq (fun m ↦ (hGm_mem m t).toLp (Gm m t)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp herr_tendsto) (ENNReal.ofReal (ε / 3)) hε'
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hcoe : eLpNorm (⇑((hGm_mem m₁ t).toLp (Gm m₁ t) - (hGm_mem m₂ t).toLp (Gm m₂ t))) 2 P =
        eLpNorm (Gm m₁ t - Gm m₂ t) 2 P :=
      eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
        ((hGm_mem m₁ t).coeFn_toLp.sub (hGm_mem m₂ t).coeFn_toLp))
    rw [hcoe]
    have htri : eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m₁ p.1 p.2 - Hm m₂ p.1 p.2) 2 μM ≤
        eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m₁ p.1 p.2 - H p.1 p.2) 2 μM +
          eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m₂ p.1 p.2 - H p.1 p.2) 2 μM := by
      have heq : (fun p : ℝ≥0 × Ω ↦ Hm m₁ p.1 p.2 - Hm m₂ p.1 p.2) =
          (fun p : ℝ≥0 × Ω ↦ Hm m₁ p.1 p.2 - H p.1 p.2) -
            (fun p : ℝ≥0 × Ω ↦ Hm m₂ p.1 p.2 - H p.1 p.2) := by ext p; simp
      rw [heq]
      exact eLpNorm_sub_le one_le_two
    have hle : eLpNorm (Gm m₁ t - Gm m₂ t) 2 P ≤ ENNReal.ofReal (2 * ε / 3) := by
      refine (hdiff_iso m₁ m₂ t).trans (htri.trans ?_)
      calc eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m₁ p.1 p.2 - H p.1 p.2) 2 μM +
            eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m₂ p.1 p.2 - H p.1 p.2) 2 μM
          ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
            add_le_add (hN m₁ hm₁) (hN m₂ hm₂)
        _ = ENNReal.ofReal (2 * ε / 3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans_lt (by linarith)
  obtain ⟨I, hI_mart, hI_sp, hI_lim, _, _, _, hI_path⟩ :=
    exists_continuous_martingale_of_cauchySeq_Lp (hp := ⟨one_le_two⟩)
      hGm_mart hGm_cont hGm_mem hcau
  have hI_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω) := hI_path.mono fun _ h ↦ h.1
  have hI_mem (t : ℝ≥0) : MemLp (I t) 2 P := (hI_lim t).1
  have hI_eLp (t : ℝ≥0) : Tendsto (fun m ↦ eLpNorm (Gm m t - I t) 2 P) atTop (𝓝 0) := (hI_lim t).2
  have hI_zero : I 0 =ᵐ[P] 0 := by
    have heq (m : ℕ) : eLpNorm (Gm m 0 - I 0) 2 P = eLpNorm (I 0) 2 P := by
      have h0 : Gm m 0 - I 0 = -I 0 := by ext ω; simp [hGm_zero]
      rw [h0, eLpNorm_neg]
    have hconst : Tendsto (fun _ : ℕ ↦ eLpNorm (I 0) 2 P) atTop (𝓝 0) := by
      simpa only [heq] using hI_eLp 0
    have hz : eLpNorm (I 0) 2 P = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    exact (eLpNorm_eq_zero_iff two_ne_zero).mp hz
  have hI_frozen (t : ℝ≥0) : I t =ᵐ[P] I (min t T) := by
    have hle (m : ℕ) : eLpNorm (I t - I (min t T)) 2 P ≤
        eLpNorm (Gm m t - I t) 2 P + eLpNorm (Gm m (min t T) - I (min t T)) 2 P := by
      have hsub : I t - I (min t T) = -(Gm m t - I t) + (Gm m (min t T) - I (min t T)) := by
        ext ω; simp [hGm_frozen m t ω]
      rw [hsub]
      refine (eLpNorm_add_le one_le_two).trans_eq ?_
      rw [eLpNorm_neg]
    have htend : Tendsto (fun m ↦ eLpNorm (Gm m t - I t) 2 P +
        eLpNorm (Gm m (min t T) - I (min t T)) 2 P) atTop (𝓝 0) := by
      simpa only [add_zero] using (hI_eLp t).add (hI_eLp (min t T))
    have hz : eLpNorm (I t - I (min t T)) 2 P = 0 :=
      le_antisymm (ge_of_tendsto htend (.of_forall hle)) bot_le
    have hdiff := (eLpNorm_eq_zero_iff two_ne_zero).mp hz
    exact hdiff.mono fun ω hω ↦ sub_eq_zero.mp hω
  -- Bracket martingale property for I
  have hI_bracket :
      Martingale (fun t ω ↦ I t ω ^ 2 - ∫ r in Set.Ioc 0 t, H r ω ^ 2 * q r ω ∂nnvolume) ℱ P := by
    have hHq_sp : IsStronglyPredictable ℱ (fun r ω ↦ H r ω ^ 2 * q r ω) := (hH_sp.pow 2).mul hq_sp
    have hY_sa : StronglyAdapted ℱ
        (fun t ω ↦ I t ω ^ 2 - ∫ r in Set.Ioc 0 t, H r ω ^ 2 * q r ω ∂nnvolume) := fun t ↦
      ((hI_mart.stronglyAdapted t).pow 2).sub
        ((hHq_sp.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted t)
    have hXm (m : ℕ) : Martingale
        (fun t ω ↦ Gm m t ω ^ 2 - ∫ r in Set.Ioc 0 t, Hm m r ω ^ 2 * q r ω ∂nnvolume) ℱ P := by
      have hcov := simpleGains_hasBracketMartingale hq (hτ m).monotoneOn (ha m) (ha_bdd m)
      simpa only [sq] using hcov.2.2.2
    refine martingale_of_tendsto_eLpNorm_one hXm hY_sa fun t ↦ ?_
    have hterm1 : Tendsto (fun m ↦ eLpNorm (fun ω ↦ Gm m t ω ^ 2 - I t ω ^ 2) 1 P) atTop (𝓝 0) := by
      have hle (m : ℕ) : eLpNorm (fun ω ↦ Gm m t ω ^ 2 - I t ω ^ 2) 1 P ≤
          eLpNorm (Gm m t - I t) 2 P * (eLpNorm (Gm m t - I t) 2 P + 2 * eLpNorm (I t) 2 P) := by
        have hfac : (fun ω ↦ Gm m t ω ^ 2 - I t ω ^ 2) =
            (Gm m t - I t) • ((Gm m t - I t) + (2 : ℝ) • I t) := by
          ext ω; simp [smul_eq_mul]; ring
        rw [hfac]
        refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (r := 1)
          one_pos).trans (mul_le_mul_right ?_ _)
        refine (eLpNorm_add_le one_le_two).trans_eq ?_
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal two_pos.le, ENNReal.ofReal_ofNat]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ bot_le) hle
      have hsum : Tendsto (fun m ↦ eLpNorm (Gm m t - I t) 2 P + 2 * eLpNorm (I t) 2 P)
          atTop (𝓝 (0 + 2 * eLpNorm (I t) 2 P)) := (hI_eLp t).add tendsto_const_nhds
      have hne : (0 : ℝ≥0∞) + 2 * eLpNorm (I t) 2 P ≠ ⊤ := by
        rw [zero_add]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hI_mem t).eLpNorm_ne_top
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul (hI_eLp t) (Or.inr hne) hsum (Or.inr ENNReal.zero_ne_top)
    have hterm2_real : Tendsto (fun m ↦ ∫ p, |(Hm m p.1 p.2 ^ 2 - H p.1 p.2 ^ 2) * q p.1 p.2|
        ∂((timeMeasure T).prod P)) atTop (𝓝 0) := by
      refine tendsto_zero_of_forall_pos_weighted_bound
        (C := ∫ p, H p.1 p.2 ^ 2 * q p.1 p.2 ∂((timeMeasure T).prod P))
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (integral_nonneg fun p : ℝ≥0 × Ω ↦ mul_nonneg (sq_nonneg (H p.1 p.2)) (hq_nn p.1 p.2))
        hdiff_H_sq_tendsto fun δ hδ m ↦ ?_
      have hint_lhs : Integrable (fun p : ℝ≥0 × Ω ↦
          |(Hm m p.1 p.2 ^ 2 - H p.1 p.2 ^ 2) * q p.1 p.2|) ((timeMeasure T).prod P) := by
        have heq : (fun p : ℝ≥0 × Ω ↦ (Hm m p.1 p.2 ^ 2 - H p.1 p.2 ^ 2) * q p.1 p.2) =
            fun p ↦ Hm m p.1 p.2 ^ 2 * q p.1 p.2 - H p.1 p.2 ^ 2 * q p.1 p.2 := by ext p; ring
        exact ((hHm_sq_int m).sub hHq_int).congr (.of_forall fun p ↦ congrFun heq.symm p) |>.norm
      have hint_rhs : Integrable (fun p : ℝ≥0 × Ω ↦
          (1 + 1 / δ) * ((Hm m p.1 p.2 - H p.1 p.2) ^ 2 * q p.1 p.2) +
            δ * (H p.1 p.2 ^ 2 * q p.1 p.2)) ((timeMeasure T).prod P) :=
        ((hdiff_H_sq_int m).const_mul _).add (hHq_int.const_mul _)
      calc ∫ p, |(Hm m p.1 p.2 ^ 2 - H p.1 p.2 ^ 2) * q p.1 p.2| ∂((timeMeasure T).prod P)
          ≤ ∫ p, ((1 + 1 / δ) * ((Hm m p.1 p.2 - H p.1 p.2) ^ 2 * q p.1 p.2) +
              δ * (H p.1 p.2 ^ 2 * q p.1 p.2)) ∂((timeMeasure T).prod P) := by
            refine integral_mono hint_lhs hint_rhs fun p ↦ ?_
            rw [abs_mul, abs_of_nonneg (hq_nn p.1 p.2)]
            exact abs_sq_sub_sq_mul_le hδ (hq_nn p.1 p.2)
        _ = (1 + 1 / δ) * (∫ p, (Hm m p.1 p.2 - H p.1 p.2) ^ 2 * q p.1 p.2
              ∂((timeMeasure T).prod P)) +
            δ * ∫ p, H p.1 p.2 ^ 2 * q p.1 p.2 ∂((timeMeasure T).prod P) := by
            rw [integral_add ((hdiff_H_sq_int m).const_mul _) (hHq_int.const_mul _),
              integral_const_mul, integral_const_mul]
    have hterm2 : Tendsto (fun m ↦ eLpNorm (fun ω ↦
        (∫ r in Set.Ioc 0 t, Hm m r ω ^ 2 * q r ω ∂nnvolume) -
        (∫ r in Set.Ioc 0 t, H r ω ^ 2 * q r ω ∂nnvolume)) 1 P) atTop (𝓝 0) := by
      have hle (m : ℕ) : eLpNorm (fun ω ↦
          (∫ r in Set.Ioc 0 t, Hm m r ω ^ 2 * q r ω ∂nnvolume) -
          (∫ r in Set.Ioc 0 t, H r ω ^ 2 * q r ω ∂nnvolume)) 1 P ≤
          ENNReal.ofReal (∫ p, |(Hm m p.1 p.2 ^ 2 - H p.1 p.2 ^ 2) * q p.1 p.2|
            ∂((timeMeasure T).prod P)) := by
        have hae : (fun ω ↦ (∫ r in Set.Ioc 0 t, Hm m r ω ^ 2 * q r ω ∂nnvolume) -
            (∫ r in Set.Ioc 0 t, H r ω ^ 2 * q r ω ∂nnvolume)) =ᵐ[P]
            fun ω ↦ ∫ r in Set.Ioc 0 t, (Hm m r ω ^ 2 - H r ω ^ 2) * q r ω ∂nnvolume := by
          filter_upwards [((hHm_sq_int m).swap).prod_right_ae,
            (hHq_int.swap).prod_right_ae] with ω h1 h2
          rw [timeMeasure_eq_nnvolume_restrict] at h1 h2
          dsimp only [Function.comp_apply, Prod.swap_prod_mk] at h1 h2
          have hres : nnvolume.restrict (Set.Ioc 0 (min t T)) ≤ nnvolume.restrict (Set.Ioc 0 T) :=
            Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl
          rw [integral_Ioc_eq_of_eq_zero_gt (c := fun r ω ↦ Hm m r ω ^ 2 * q r ω)
              (fun s ω hs ↦ by rw [hq_zero s ω hs, mul_zero]) t ω,
            integral_Ioc_eq_of_eq_zero_gt (c := fun r ω ↦ H r ω ^ 2 * q r ω)
              (fun s ω hs ↦ by rw [hq_zero s ω hs, mul_zero]) t ω,
            integral_Ioc_eq_of_eq_zero_gt (c := fun r ω ↦ (Hm m r ω ^ 2 - H r ω ^ 2) * q r ω)
              (fun s ω hs ↦ by rw [hq_zero s ω hs, mul_zero]) t ω,
            ← integral_sub (h1.mono_measure hres) (h2.mono_measure hres)]
          exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by ring
        rw [eLpNorm_congr_ae hae]
        have hint_diff : Integrable (fun p : ℝ≥0 × Ω ↦
            (Hm m p.1 p.2 ^ 2 - H p.1 p.2 ^ 2) * q p.1 p.2) ((timeMeasure T).prod P) :=
          ((hHm_sq_int m).sub hHq_int).congr (.of_forall fun p ↦ by
            dsimp only [Pi.sub_apply]; ring)
        exact eLpNorm_one_integral_Ioc_le (fun s ω hs ↦ by rw [hq_zero s ω hs, mul_zero])
          hint_diff t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hterm2_real)
        (fun _ ↦ bot_le) hle
    have hsplit (m : ℕ) : eLpNorm
        ((fun ω ↦ Gm m t ω ^ 2 - ∫ r in Set.Ioc 0 t, Hm m r ω ^ 2 * q r ω ∂nnvolume) -
          (fun ω ↦ I t ω ^ 2 - ∫ r in Set.Ioc 0 t, H r ω ^ 2 * q r ω ∂nnvolume)) 1 P ≤
        eLpNorm (fun ω ↦ Gm m t ω ^ 2 - I t ω ^ 2) 1 P +
        eLpNorm (fun ω ↦ (∫ r in Set.Ioc 0 t, Hm m r ω ^ 2 * q r ω ∂nnvolume) -
          (∫ r in Set.Ioc 0 t, H r ω ^ 2 * q r ω ∂nnvolume)) 1 P := by
      have heq :
          (fun ω ↦ Gm m t ω ^ 2 - ∫ r in Set.Ioc 0 t, Hm m r ω ^ 2 * q r ω ∂nnvolume) -
            (fun ω ↦ I t ω ^ 2 - ∫ r in Set.Ioc 0 t, H r ω ^ 2 * q r ω ∂nnvolume) =
          (fun ω ↦ Gm m t ω ^ 2 - I t ω ^ 2) -
            (fun ω ↦ (∫ r in Set.Ioc 0 t, Hm m r ω ^ 2 * q r ω ∂nnvolume) -
              (∫ r in Set.Ioc 0 t, H r ω ^ 2 * q r ω ∂nnvolume)) := by ext ω; simp; ring
      rw [heq]
      exact eLpNorm_sub_le le_rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hterm1.add hterm2) (fun _ ↦ bot_le) hsplit
  refine ⟨I, hI_mart, hI_sp, hI_cont, hI_zero, hI_mem, hI_frozen, hI_bracket, ?_⟩
  -- Universal cross-variation law
  intro K c q' hK hK₂ hcov hq'_nn hq'_int hcs
  have hHc_sp : IsStronglyPredictable ℱ (fun s ω ↦ H s ω * c s ω) := hH_sp.mul hcov.1
  have hHc_zero : ∀ s ω, T < s → H s ω * c s ω = 0 := fun s ω hs ↦ by
    rw [hH_zero s ω hs, zero_mul]
  have hHc_int : Integrable (Function.uncurry fun s ω ↦ H s ω * c s ω)
      ((timeMeasure T).prod P) := by
    have hsm : StronglyMeasurable (Function.uncurry fun s ω ↦ H s ω * c s ω) :=
      hHc_sp.mono ℱ.predictable_le_prod
    refine ((hHq_int.add hq'_int).div_const 2).mono' hsm.aestronglyMeasurable
      (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    have h := abs_mul_le_weighted_sq (a := H s ω) (b := c s ω) one_pos
      (hq_nn s ω) (hq'_nn s ω) (hcs s ω)
    dsimp only [Pi.add_apply, Function.uncurry_apply_pair]
    rw [Real.norm_eq_abs]; linarith
  refine ⟨hHc_sp, hHc_zero, hHc_int, ?_⟩
  have hY_sa : StronglyAdapted ℱ
      (fun t ω ↦ I t ω * K t ω - ∫ r in Set.Ioc 0 t, H r ω * c r ω ∂nnvolume) := fun t ↦
    ((hI_mart.stronglyAdapted t).mul (hK.stronglyAdapted t)).sub
      ((hHc_sp.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted t)
  have hXm (m : ℕ) : Martingale
      (fun t ω ↦ Gm m t ω * K t ω - ∫ r in Set.Ioc 0 t, Hm m r ω * c r ω ∂nnvolume) ℱ P :=
    (simpleGains_hasCovariationDensity hq.1 hq.2.2.2.1 hK hK₂ hcov
      (hτ m).monotoneOn (ha m) (ha_bdd m)).2.2.2
  refine martingale_of_tendsto_eLpNorm_one hXm hY_sa fun t ↦ ?_
  have hterm1 : Tendsto (fun m ↦ eLpNorm (fun ω ↦ Gm m t ω * K t ω - I t ω * K t ω) 1 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        simpa only [zero_mul] using ENNReal.Tendsto.mul_const (hI_eLp t)
          (Or.inr (hK₂ t).eLpNorm_ne_top))
      (fun _ ↦ bot_le) (fun m ↦ eLpNorm_one_mul_sub_le)
  have hHm_c_int (m : ℕ) : Integrable (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 * c p.1 p.2)
      ((timeMeasure T).prod P) :=
    (simpleGains_hasCovariationDensity hq.1 hq.2.2.2.1 hK hK₂ hcov
      (hτ m).monotoneOn (ha m) (ha_bdd m)).2.2.1
  have hterm2_real : Tendsto (fun m ↦ ∫ p, |(Hm m p.1 p.2 - H p.1 p.2) * c p.1 p.2|
      ∂((timeMeasure T).prod P)) atTop (𝓝 0) := by
    refine tendsto_zero_of_forall_pos_weighted_bound
      (C := ∫ p, q' p.1 p.2 ∂((timeMeasure T).prod P))
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_nonneg fun p : ℝ≥0 × Ω ↦ hq'_nn p.1 p.2)
      hdiff_H_sq_tendsto fun δ hδ m ↦ ?_
    have hint_lhs : Integrable (fun p : ℝ≥0 × Ω ↦ |(Hm m p.1 p.2 - H p.1 p.2) * c p.1 p.2|)
        ((timeMeasure T).prod P) :=
      (((hHm_c_int m).sub hHc_int).congr (.of_forall fun ⟨s, ω⟩ ↦ by
        dsimp only [Pi.sub_apply, Function.uncurry_apply_pair]; ring)).norm
    have hint_rhs : Integrable (fun p : ℝ≥0 × Ω ↦
        (1 + 1 / δ) * ((Hm m p.1 p.2 - H p.1 p.2) ^ 2 * q p.1 p.2) + δ * q' p.1 p.2)
        ((timeMeasure T).prod P) :=
      ((hdiff_H_sq_int m).const_mul _).add (hq'_int.const_mul _)
    calc ∫ p, |(Hm m p.1 p.2 - H p.1 p.2) * c p.1 p.2| ∂((timeMeasure T).prod P)
        ≤ ∫ p, ((1 + 1 / δ) * ((Hm m p.1 p.2 - H p.1 p.2) ^ 2 * q p.1 p.2) + δ * q' p.1 p.2)
            ∂((timeMeasure T).prod P) := by
          refine integral_mono hint_lhs hint_rhs fun p ↦ ?_
          have h := abs_mul_le_weighted_sq (a := Hm m p.1 p.2 - H p.1 p.2) (b := c p.1 p.2)
            hδ (hq_nn p.1 p.2) (hq'_nn p.1 p.2) (hcs p.1 p.2)
          have h1 : 1 / (2 * δ) ≤ 1 + 1 / δ := by
            have : 1 / (2 * δ) ≤ 1 / δ := by
              rw [div_le_div_iff₀ (by linarith) hδ]; linarith
            linarith
          have h2 : δ / 2 ≤ δ := by linarith
          nlinarith [mul_nonneg (sq_nonneg (Hm m p.1 p.2 - H p.1 p.2)) (hq_nn p.1 p.2),
            hq'_nn p.1 p.2]
      _ = (1 + 1 / δ) * (∫ p, (Hm m p.1 p.2 - H p.1 p.2) ^ 2 * q p.1 p.2
            ∂((timeMeasure T).prod P)) + δ * ∫ p, q' p.1 p.2 ∂((timeMeasure T).prod P) := by
          have hq'_int' : Integrable (fun p : ℝ≥0 × Ω ↦ q' p.1 p.2) ((timeMeasure T).prod P) :=
            hq'_int
          rw [integral_add ((hdiff_H_sq_int m).const_mul _) (hq'_int'.const_mul _),
            integral_const_mul, integral_const_mul]
  have hterm2 : Tendsto (fun m ↦ eLpNorm (fun ω ↦
      (∫ r in Set.Ioc 0 t, Hm m r ω * c r ω ∂nnvolume) -
      (∫ r in Set.Ioc 0 t, H r ω * c r ω ∂nnvolume)) 1 P) atTop (𝓝 0) := by
    have hle (m : ℕ) : eLpNorm (fun ω ↦
        (∫ r in Set.Ioc 0 t, Hm m r ω * c r ω ∂nnvolume) -
        (∫ r in Set.Ioc 0 t, H r ω * c r ω ∂nnvolume)) 1 P ≤
        ENNReal.ofReal (∫ p, |(Hm m p.1 p.2 - H p.1 p.2) * c p.1 p.2|
          ∂((timeMeasure T).prod P)) := by
      have hae : (fun ω ↦ (∫ r in Set.Ioc 0 t, Hm m r ω * c r ω ∂nnvolume) -
          (∫ r in Set.Ioc 0 t, H r ω * c r ω ∂nnvolume)) =ᵐ[P]
          fun ω ↦ ∫ r in Set.Ioc 0 t, (Hm m r ω - H r ω) * c r ω ∂nnvolume := by
        filter_upwards [((hHm_c_int m).swap).prod_right_ae,
          (hHc_int.swap).prod_right_ae] with ω h1 h2
        rw [timeMeasure_eq_nnvolume_restrict] at h1 h2
        dsimp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair] at h1 h2
        have hres : nnvolume.restrict (Set.Ioc 0 (min t T)) ≤ nnvolume.restrict (Set.Ioc 0 T) :=
          Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl
        rw [integral_Ioc_eq_of_eq_zero_gt (c := fun r ω ↦ Hm m r ω * c r ω)
            (fun s ω hs ↦ by rw [hcov.2.1 s ω hs, mul_zero]) t ω,
          integral_Ioc_eq_of_eq_zero_gt (c := fun r ω ↦ H r ω * c r ω) hHc_zero t ω,
          integral_Ioc_eq_of_eq_zero_gt (c := fun r ω ↦ (Hm m r ω - H r ω) * c r ω)
            (fun s ω hs ↦ by rw [hcov.2.1 s ω hs, mul_zero]) t ω,
          ← integral_sub (h1.mono_measure hres) (h2.mono_measure hres)]
        exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by ring
      rw [eLpNorm_congr_ae hae]
      have hint_diff : Integrable (fun p : ℝ≥0 × Ω ↦ (Hm m p.1 p.2 - H p.1 p.2) * c p.1 p.2)
          ((timeMeasure T).prod P) :=
        ((hHm_c_int m).sub hHc_int).congr (.of_forall fun ⟨s, ω⟩ ↦ by
          dsimp only [Pi.sub_apply, Function.uncurry_apply_pair]; ring)
      exact eLpNorm_one_integral_Ioc_le (fun s ω hs ↦ by rw [hcov.2.1 s ω hs, mul_zero])
        hint_diff t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hterm2_real)
      (fun _ ↦ bot_le) hle
  have hsplit (m : ℕ) : eLpNorm
      ((fun ω ↦ Gm m t ω * K t ω - ∫ r in Set.Ioc 0 t, Hm m r ω * c r ω ∂nnvolume) -
        (fun ω ↦ I t ω * K t ω - ∫ r in Set.Ioc 0 t, H r ω * c r ω ∂nnvolume)) 1 P ≤
      eLpNorm (fun ω ↦ Gm m t ω * K t ω - I t ω * K t ω) 1 P +
      eLpNorm (fun ω ↦ (∫ r in Set.Ioc 0 t, Hm m r ω * c r ω ∂nnvolume) -
        (∫ r in Set.Ioc 0 t, H r ω * c r ω ∂nnvolume)) 1 P := by
    have heq :
        (fun ω ↦ Gm m t ω * K t ω - ∫ r in Set.Ioc 0 t, Hm m r ω * c r ω ∂nnvolume) -
          (fun ω ↦ I t ω * K t ω - ∫ r in Set.Ioc 0 t, H r ω * c r ω ∂nnvolume) =
        (fun ω ↦ Gm m t ω * K t ω - I t ω * K t ω) -
          (fun ω ↦ (∫ r in Set.Ioc 0 t, Hm m r ω * c r ω ∂nnvolume) -
            (∫ r in Set.Ioc 0 t, H r ω * c r ω ∂nnvolume)) := by ext ω; simp; ring
    rw [heq]
    exact eLpNorm_sub_le le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hterm1.add hterm2) (fun _ ↦ bot_le) hsplit

end MartingaleStochasticIntegral

end ProbabilityTheory
