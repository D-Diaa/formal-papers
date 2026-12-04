module

public import PaperLib.Probability.Coupling.OrderedAffinity
public import PaperLib.Probability.MarkovProcess.Accessibility
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.Metrizable.Basic

import PaperLib.Topology.Order.Nachbin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Stone–Weierstrass Determinacy, Compact Strassen Equivalence, and Liggett's Upper Invariant Law

This module develops Stone–Weierstrass determinacy for multiplicative point-separating families
on compact spaces, Nachbin continuous-monotone determinacy and the four-way compact Strassen
equivalence on compact metrizable order-closed posets, monotone Feller semigroups and Liggett's
upper invariant probability measure theorem on compact metrizable posets with top element `⊤`, and
concrete positive and negative witnesses on `Bool`.

## Main declarations

* `ProbabilityTheory.eq_of_forall_integral_eq_of_mul_closed_separatesPoints`: Stone–Weierstrass
  probability determinacy.
* `ProbabilityTheory.eq_of_forall_integral_eq_continuous_monotone`,
  `ProbabilityTheory.isStochasticallyDominated_iff_forall_continuous_monotone_integral_le`,
  `ProbabilityTheory.isStochasticallyDominated_iff_forall_cont_mono_integral_le_prob`,
  `ProbabilityTheory.isStochasticallyDominated_iff_forall_cont_mono_integral_le_finite`,
  `ProbabilityTheory.exists_isMonotoneCoupling_iff_forall_continuous_monotone_integral_le`,
  `ProbabilityTheory.tfae_isStochasticallyDominated_compactPoset`,
  `ProbabilityTheory.IsStochasticallyDominated.antisymm_of_metrizableSpace`: Nachbin determinacy
  and compact Strassen equivalence.
* `ProbabilityTheory.IsMonotoneFellerSemigroup`,
  `ProbabilityTheory.isStochasticallyMonotoneKernel_iff_forall_continuous_monotone`,
  `ProbabilityTheory.isMonotoneFellerSemigroup_iff_continuous_monotone`,
  `ProbabilityTheory.isStochasticallyDominated_dirac_top`,
  `ProbabilityTheory.isStochasticallyDominated_apply_top_of_le`,
  `ProbabilityTheory.existsUnique_upperInvariant_of_isFellerSemigroup`,
  `ProbabilityTheory.tendsto_upperInvariant_of_isFellerSemigroup`,
  `ProbabilityTheory.tendsto_integral_upperInvariant_of_isFellerSemigroup`: monotone Feller
  semigroups and Liggett's upper invariant law.
* `ProbabilityTheory.exists_upperInvariant_bool_witness`,
  `ProbabilityTheory.not_isMonotoneFellerSemigroup_flip_bool`: `Bool` witnesses.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Stone–Weierstrass Multiplicative-Family Probability Determinacy -/

section StoneWeierstrassDeterminacy

private lemma integral_continuousMap_eq_of_compact {E : Type*} [TopologicalSpace E]
    [CompactSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ℱ : Set (E → ℝ)) (hmul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ)
    (hint : ∀ f ∈ ℱ, ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    ∀ g ∈ Algebra.adjoin ℝ {h : C(E, ℝ) | (h : E → ℝ) ∈ ℱ},
      ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
  let S : Set C(E, ℝ) := {h : C(E, ℝ) | (h : E → ℝ) ∈ ℱ}
  have hsubm : ∀ g ∈ Submonoid.closure S, g = 1 ∨ g ∈ S := fun g hg ↦ by
    induction hg using Submonoid.closure_induction with
    | mem x hx => exact Or.inr hx
    | one => exact Or.inl rfl
    | mul x y _ _ hx hy =>
      rcases hx with rfl | hxS
      · simpa only [one_mul] using hy
      · rcases hy with rfl | hyS
        · simpa only [mul_one] using Or.inr hxS
        · exact Or.inr (hmul x hxS y hyS)
  have hint_c : ∀ (h : C(E, ℝ)) (m : Measure E) [IsProbabilityMeasure m],
      Integrable h m := fun h m _ ↦
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro g hg
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hsubm x hx with rfl | hxS
    · simp [integral_const, Measure.real]
    · exact hint x hxS
  | zero => simp
  | add x y _ _ hx hy =>
    change ∫ z, (x z + y z) ∂μ = ∫ z, (x z + y z) ∂ν
    rw [integral_add (hint_c x μ) (hint_c y μ), integral_add (hint_c x ν) (hint_c y ν), hx, hy]
  | smul c x _ hx =>
    change ∫ z, (c * x z) ∂μ = ∫ z, (c * x z) ∂ν
    rw [integral_const_mul, integral_const_mul, hx]

/-- **Stone–Weierstrass probability determinacy**: two Borel probability measures `μ` and `ν` on a
compact space `E` (automatically Hausdorff when continuous functions separate points) whose
integrals agree on a multiplicative, point-separating family `ℱ` of continuous real functions are
equal. -/
theorem eq_of_forall_integral_eq_of_mul_closed_separatesPoints
    {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [MeasurableSpace E] [HasOuterApproxClosed E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ℱ : Set (E → ℝ)) (hcont : ∀ f ∈ ℱ, Continuous f)
    (hmul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ)
    (hsep : ∀ ⦃x y : E⦄, x ≠ y → ∃ f ∈ ℱ, f x ≠ f y)
    (hint : ∀ f ∈ ℱ, ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  let S : Set C(E, ℝ) := {h : C(E, ℝ) | (h : E → ℝ) ∈ ℱ}
  let 𝒜 : Subalgebra ℝ C(E, ℝ) := Algebra.adjoin ℝ S
  have h𝒜_int : ∀ g ∈ 𝒜, ∫ x, g x ∂μ = ∫ x, g x ∂ν :=
    integral_continuousMap_eq_of_compact ℱ hmul hint
  have h𝒜_sep : 𝒜.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨f, hfℱ, hfne⟩ := hsep hxy
    let g : C(E, ℝ) := ⟨f, hcont f hfℱ⟩
    exact ⟨g, ⟨g, Algebra.subset_adjoin (show g ∈ S from hfℱ), rfl⟩, hfne⟩
  have hint_c : ∀ (h : C(E, ℝ)) (m : Measure E) [IsProbabilityMeasure m],
      Integrable h m := fun h m _ ↦
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ eq_of_abs_sub_le_all fun ε hε ↦ ?_
  let h : C(E, ℝ) := f.toContinuousMap
  obtain ⟨⟨g, hg𝒜⟩, hnorm⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      𝒜 h𝒜_sep h (ε / 2) (half_pos hε)
  have hb : ∀ (m : Measure E) [IsProbabilityMeasure m],
      |∫ x, h x ∂m - ∫ x, g x ∂m| ≤ ‖(g : C(E, ℝ)) - h‖ := fun m _ ↦ by
    rw [← integral_sub (hint_c h m) (hint_c g m)]
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono ((hint_c h m).sub (hint_c g m)).abs
        (integrable_const ‖(g : C(E, ℝ)) - h‖) fun x ↦ by
        change |h x - g x| ≤ ‖(g : C(E, ℝ)) - h‖
        rw [abs_sub_comm]; exact ContinuousMap.norm_coe_le_norm (g - h) x).trans_eq ?_
    simp [integral_const, Measure.real]
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
      = |(∫ x, h x ∂μ - ∫ x, g x ∂μ) - (∫ x, h x ∂ν - ∫ x, g x ∂ν)| := by
        change |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| = _; rw [h𝒜_int g hg𝒜]; ring_nf
    _ ≤ |∫ x, h x ∂μ - ∫ x, g x ∂μ| + |∫ x, h x ∂ν - ∫ x, g x ∂ν| := abs_sub _ _
    _ ≤ ‖(g : C(E, ℝ)) - h‖ + ‖(g : C(E, ℝ)) - h‖ := add_le_add (hb μ) (hb ν)
    _ ≤ ε := by linarith

end StoneWeierstrassDeterminacy

/-! ### 2. Nachbin Determinacy and Compact Strassen Equivalence -/

section CompactStrassen

variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [TopologicalSpace.MetrizableSpace E]
  [PartialOrder E] [OrderClosedTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Nachbin's continuous-monotone probability determinacy**: two Borel probability measures on a
compact metrizable order-closed poset whose expectations agree on all continuous monotone real
functions are equal. -/
theorem eq_of_forall_integral_eq_continuous_monotone
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : E → ℝ, Continuous f → Monotone f → ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  let ℱ : Set (E → ℝ) := {f : E → ℝ | Continuous f ∧ Monotone f ∧ ∀ x, 0 ≤ f x}
  refine eq_of_forall_integral_eq_of_mul_closed_separatesPoints ℱ (fun _ hf ↦ hf.1)
    (fun f hf g hg ↦ ⟨hf.1.mul hg.1,
      fun _ _ hxy ↦ mul_le_mul (hf.2.1 hxy) (hg.2.1 hxy) (hg.2.2 _) (hf.2.2 _),
      fun x ↦ mul_nonneg (hf.2.2 x) (hg.2.2 x)⟩)
    (fun x y hxy ↦ ?_) (fun f hf ↦ h f hf.1 hf.2.1)
  have hnot : ¬ x ≤ y ∨ ¬ y ≤ x := by by_contra! hle; exact hxy (le_antisymm hle.1 hle.2)
  rcases hnot with h1 | h2
  · obtain ⟨g, hgx, hgy⟩ := Order.exists_continuousOrderHom_Icc_one_zero_of_not_le h1
    refine ⟨fun z ↦ (g z : ℝ), ⟨continuous_subtype_val.comp g.continuous_toFun,
      fun _ _ hab ↦ g.monotone' hab, fun z ↦ (g z).2.1⟩, by simp [hgx, hgy]⟩
  · obtain ⟨g, hgy, hgx⟩ := Order.exists_continuousOrderHom_Icc_one_zero_of_not_le h2
    refine ⟨fun z ↦ (g z : ℝ), ⟨continuous_subtype_val.comp g.continuous_toFun,
      fun _ _ hab ↦ g.monotone' hab, fun z ↦ (g z).2.1⟩, by simp [hgx, hgy]⟩

private lemma measure_closed_upperSet_le_of_forall_continuous_monotone
    {μ ν : ProbabilityMeasure E}
    (h : ∀ f : E → ℝ, Continuous f → Monotone f →
      ∫ x, f x ∂(μ : Measure E) ≤ ∫ x, f x ∂(ν : Measure E))
    {F₁ : Set E} (hF₁ : IsClosed F₁) (hU₁ : IsUpperSet F₁) :
    (μ : Measure E) F₁ ≤ (ν : Measure E) F₁ := by
  rcases F₁.eq_empty_or_nonempty with rfl | hF₁_ne
  · simp
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  let C : ℕ → Set E := fun k ↦ {y : E | (1 : ℝ) / ((k : ℝ) + 1) ≤ Metric.infDist y F₁}
  have hC_closed : ∀ k, IsClosed (C k) :=
    fun k ↦ isClosed_Ici.preimage (Metric.continuous_infDist_pt (α := E) (s := F₁))
  have hdisj : ∀ k, Disjoint (lowerClosure (C k) : Set E) F₁ := fun k ↦
    disjoint_left.mpr fun z hzL hzF ↦ by
      obtain ⟨y, hyC, hzy⟩ := mem_lowerClosure.mp hzL
      have h0 : Metric.infDist y F₁ = 0 := Metric.infDist_zero_of_mem (hU₁ hzy hzF)
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [show (1 : ℝ) / ((k : ℝ) + 1) ≤ Metric.infDist y F₁ from hyC]
  choose f hf_cont hf_mono hf_icc hf_low hf_upp using fun k : ℕ ↦
    Order.IsNormallyOrderedSpace.exists_continuous_monotone_Icc
      (hC_closed k).isCompact.isClosed_lowerClosure (LowerSet.lower _) hF₁ hU₁ (hdisj k)
  let g : ℕ → E → ℝ := Nat.rec (f 0) (fun k gk x ↦ min (gk x) (f (k + 1) x))
  have hg_prop : ∀ n, Continuous (g n) ∧ Monotone (g n) ∧
      (∀ x, g n x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ F₁, g n x = 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨hf_cont 0, hf_mono 0, hf_icc 0, hf_upp 0⟩
    | succ k ih =>
      refine ⟨ih.1.min (hf_cont (k + 1)), ih.2.1.min (hf_mono (k + 1)), fun x ↦
        ⟨le_min (ih.2.2.1 x).1 (hf_icc (k + 1) x).1, min_le_of_left_le (ih.2.2.1 x).2⟩,
        fun x hx ↦ by simp [g, ih.2.2.2 x hx, hf_upp (k + 1) x hx]⟩
  have hg_le : ∀ {k n : ℕ}, k ≤ n → ∀ x, g n x ≤ f k x := fun {k n} hkn x ↦ by
    induction n with
    | zero => obtain rfl : k = 0 := Nat.le_zero.mp hkn; exact le_rfl
    | succ m ih =>
      rcases Nat.le_succ_iff.mp hkn with hkm | rfl
      · exact (min_le_left _ _).trans (ih hkm)
      · exact min_le_right _ _
  have hg_lim : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (F₁.indicator (1 : E → ℝ) x)) := fun x ↦ by
    by_cases hx : x ∈ F₁
    · simp only [hx, indicator_of_mem, Pi.one_apply]
      exact tendsto_const_nhds.congr fun n ↦ ((hg_prop n).2.2.2 x hx).symm
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt ((hF₁.notMem_iff_infDist_pos hF₁_ne).mp hx)
      have hfk : f k x = 0 := hf_low k x (subset_lowerClosure (show x ∈ C k from hk.le))
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun n hn ↦ ?_)
      exact (le_antisymm ((hg_le hn x).trans_eq hfk) ((hg_prop n).2.2.1 x).1).symm
  have ht_lim : ∀ (m : ProbabilityMeasure E),
      Tendsto (fun n ↦ ∫ x, g n x ∂(m : Measure E)) atTop
        (𝓝 (∫ x, F₁.indicator (1 : E → ℝ) x ∂(m : Measure E))) := fun m ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hg_prop n).1.measurable.aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hg_prop n).2.2.1 x).1]
        exact ((hg_prop n).2.2.1 x).2)
      (ae_of_all _ hg_lim)
  have hle_real : (μ : Measure E).real F₁ ≤ (ν : Measure E).real F₁ := by
    have hlim := le_of_tendsto_of_tendsto' (ht_lim μ) (ht_lim ν) fun n ↦
      h (g n) (hg_prop n).1 (hg_prop n).2.1
    simpa [integral_indicator_one hF₁.measurableSet] using hlim
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hle_real

/-- **Compact Strassen integral equivalence (probability measures)**: on a compact metrizable
order-closed poset `E`, `IsStochasticallyDominated (μ : Measure E) (ν : Measure E)` holds if and
only if `∫ f ∂μ ≤ ∫ f ∂ν` for every continuous monotone function `f : E → ℝ`. -/
theorem isStochasticallyDominated_iff_forall_continuous_monotone_integral_le
    {μ ν : ProbabilityMeasure E} :
    IsStochasticallyDominated (μ : Measure E) (ν : Measure E) ↔
      ∀ f : E → ℝ, Continuous f → Monotone f →
        ∫ x, f x ∂(μ : Measure E) ≤ ∫ x, f x ∂(ν : Measure E) := by
  refine ⟨fun hdom f hf hm ↦ hdom.integral_le_of_monotone hm hf.measurable
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), fun hint ↦ ?_⟩
  refine isStochasticallyDominated_iff.mpr ⟨by simp, fun I hIm hIu ↦ ?_⟩
  rw [hIm.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  refine iSup₂_le fun K hKI ↦ iSup_le fun hKc ↦ ?_
  have hsub : (upperClosure K : Set E) ⊆ I := fun y hy ↦
    let ⟨_, hxK, hxy⟩ := mem_upperClosure.mp hy; hIu hxy (hKI hxK)
  calc (μ : Measure E) K
      ≤ (μ : Measure E) (upperClosure K : Set E) := measure_mono subset_upperClosure
    _ ≤ (ν : Measure E) (upperClosure K : Set E) :=
        measure_closed_upperSet_le_of_forall_continuous_monotone hint
          hKc.isCompact.isClosed_upperClosure (UpperSet.upper _)
    _ ≤ (ν : Measure E) I := measure_mono hsub

/-- **Compact Strassen integral equivalence (`IsProbabilityMeasure` form)**: two Borel probability
measures `μ` and `ν` on a compact metrizable order-closed poset satisfy `IsStochasticallyDominated
μ ν` if and only if `∫ f ∂μ ≤ ∫ f ∂ν` for all continuous monotone `f : E → ℝ`. -/
theorem isStochasticallyDominated_iff_forall_cont_mono_integral_le_prob
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsStochasticallyDominated μ ν ↔
      ∀ f : E → ℝ, Continuous f → Monotone f → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν :=
  isStochasticallyDominated_iff_forall_continuous_monotone_integral_le
    (μ := ⟨μ, inferInstance⟩) (ν := ⟨ν, inferInstance⟩)

/-- **Compact Strassen integral equivalence (`IsFiniteMeasure` form)**: two finite Borel measures
`μ` and `ν` on a compact metrizable order-closed poset satisfy `IsStochasticallyDominated μ ν` if
and only if `μ Set.univ = ν Set.univ` and `∫ f ∂μ ≤ ∫ f ∂ν` for all continuous monotone
`f : E → ℝ`. -/
theorem isStochasticallyDominated_iff_forall_cont_mono_integral_le_finite
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧
        ∀ f : E → ℝ, Continuous f → Monotone f → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  refine ⟨fun h ↦ ⟨h.measure_univ_eq, fun f hf hm ↦ h.integral_le_of_monotone hm hf.measurable
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))⟩, ?_⟩
  rintro ⟨hmass, hint⟩
  set m : ℝ≥0∞ := μ univ
  have hm_top : m ≠ ⊤ := measure_ne_top μ univ
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [Measure.measure_univ_eq_zero.mp hm0, Measure.measure_univ_eq_zero.mp (hmass.symm.trans hm0)]
    exact IsStochasticallyDominated.refl 0
  · let μ₀ : Measure E := m⁻¹ • μ
    let ν₀ : Measure E := m⁻¹ • ν
    have hinv : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hm_top
    have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simpa [μ₀, smul_apply, smul_eq_mul] using hinv⟩
    have hν₀ : IsProbabilityMeasure ν₀ :=
      ⟨by simpa [ν₀, smul_apply, smul_eq_mul, ← hmass] using hinv⟩
    have hdom₀ :=
      (isStochasticallyDominated_iff_forall_cont_mono_integral_le_prob
        (μ := μ₀) (ν := ν₀)).mpr fun f hf hm ↦ by
          simp only [μ₀, ν₀, integral_smul_measure, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hint f hf hm) ENNReal.toReal_nonneg
    simpa only [μ₀, ν₀, smul_smul, ENNReal.mul_inv_cancel hm0 hm_top, one_smul] using
      hdom₀.smul m

/-- **Compact Strassen monotone-coupling equivalence (continuous-monotone test form)**: two
probability measures on a compact metrizable order-closed poset admit a monotone coupling if and
only if `∫ f ∂μ ≤ ∫ f ∂ν` for all continuous monotone functions `f : E → ℝ`. -/
theorem exists_isMonotoneCoupling_iff_forall_continuous_monotone_integral_le
    (μ ν : ProbabilityMeasure E) :
    (∃ π : Measure (E × E), IsMonotoneCoupling π (μ : Measure E) (ν : Measure E)) ↔
      ∀ f : E → ℝ, Continuous f → Monotone f →
        ∫ x, f x ∂(μ : Measure E) ≤ ∫ x, f x ∂(ν : Measure E) := by
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  exact (exists_isMonotoneCoupling_iff_isStochasticallyDominated_of_compactSpace μ ν).trans
    isStochasticallyDominated_iff_forall_continuous_monotone_integral_le

/-- **Four-way Compact Strassen Equivalence** on a compact metrizable order-closed poset: upper-set
stochastic dominance, continuous monotone expectation ordering, existence of a monotone coupling,
and unit ordered affinity are equivalent. -/
theorem tfae_isStochasticallyDominated_compactPoset (μ ν : ProbabilityMeasure E) :
    List.TFAE
      [IsStochasticallyDominated (μ : Measure E) (ν : Measure E),
        ∀ f : E → ℝ, Continuous f → Monotone f →
          ∫ x, f x ∂(μ : Measure E) ≤ ∫ x, f x ∂(ν : Measure E),
        ∃ π : Measure (E × E), IsMonotoneCoupling π (μ : Measure E) (ν : Measure E),
        orderedAffinity μ ν = 1] := by
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  tfae_have 1 ↔ 2 := isStochasticallyDominated_iff_forall_continuous_monotone_integral_le
  tfae_have 3 ↔ 1 := exists_isMonotoneCoupling_iff_isStochasticallyDominated_of_compactSpace μ ν
  tfae_have 4 ↔ 1 := orderedAffinity_eq_one_iff_isStochasticallyDominated μ ν
  tfae_finish

/-- **Kamae–Krengel antisymmetry on compact metrizable order-closed posets**: mutual stochastic
dominance between finite Borel measures implies equality. -/
theorem IsStochasticallyDominated.antisymm_of_metrizableSpace {μ ν : Measure E}
    [IsFiniteMeasure μ] (h₁ : IsStochasticallyDominated μ ν)
    (h₂ : IsStochasticallyDominated ν μ) : μ = ν := by
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  exact h₁.antisymm_of_compactSpace h₂

end CompactStrassen

/-! ### 3. Monotone Feller Semigroups and Liggett's Upper Invariant Law -/

section MonotoneFellerSemigroup

/-- A continuous-time transition family `P : ℝ → Kernel E E` is a **monotone Feller semigroup** if
it is a Feller Markov semigroup (`IsFellerSemigroup P`) and `P t` is stochastically monotone for
every `t ≥ 0`. -/
def IsMonotoneFellerSemigroup {E : Type*} [TopologicalSpace E] [Preorder E] [MeasurableSpace E]
    (P : ℝ → Kernel E E) : Prop :=
  IsFellerSemigroup P ∧ ∀ t ≥ 0, IsStochasticallyMonotoneKernel (P t)

/-- Definitional unfolding of `ProbabilityTheory.IsMonotoneFellerSemigroup`. -/
theorem isMonotoneFellerSemigroup_def {E : Type*} [TopologicalSpace E] [Preorder E]
    [MeasurableSpace E] (P : ℝ → Kernel E E) :
    IsMonotoneFellerSemigroup P =
      (IsFellerSemigroup P ∧ ∀ t ≥ 0, IsStochasticallyMonotoneKernel (P t)) := by rfl

/-- Defining characterization of `ProbabilityTheory.IsMonotoneFellerSemigroup`. -/
theorem isMonotoneFellerSemigroup_iff {E : Type*} [TopologicalSpace E] [Preorder E]
    [MeasurableSpace E] {P : ℝ → Kernel E E} :
    IsMonotoneFellerSemigroup P ↔
      IsFellerSemigroup P ∧ ∀ t ≥ 0, IsStochasticallyMonotoneKernel (P t) := by rfl

section Projections
variable {E : Type*} [TopologicalSpace E] [Preorder E] [MeasurableSpace E] {P : ℝ → Kernel E E}

/-- Feller-semigroup projection of `IsMonotoneFellerSemigroup`. -/
theorem IsMonotoneFellerSemigroup.isFellerSemigroup (hP : IsMonotoneFellerSemigroup P) :
    IsFellerSemigroup P := hP.1

/-- Stochastic-monotonicity projection of `IsMonotoneFellerSemigroup` at `t ≥ 0`. -/
theorem IsMonotoneFellerSemigroup.isStochasticallyMonotoneKernel
    (hP : IsMonotoneFellerSemigroup P) {t : ℝ} (ht : 0 ≤ t) :
    IsStochasticallyMonotoneKernel (P t) := hP.2 t ht

/-- Markov-semigroup projection of `IsMonotoneFellerSemigroup`. -/
theorem IsMonotoneFellerSemigroup.isMarkovSemigroup (hP : IsMonotoneFellerSemigroup P) :
    IsMarkovSemigroup P := hP.isFellerSemigroup.isMarkovSemigroup

/-- Feller-kernel projection of `IsMonotoneFellerSemigroup` at `t ≥ 0`. -/
theorem IsMonotoneFellerSemigroup.isFellerKernel (hP : IsMonotoneFellerSemigroup P)
    {t : ℝ} (ht : 0 ≤ t) : IsFellerKernel (P t) := hP.isFellerSemigroup.isFellerKernel ht

end Projections

section Characterization
variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [TopologicalSpace.MetrizableSpace E]
  [PartialOrder E] [OrderClosedTopology E] [MeasurableSpace E] [BorelSpace E]

/-- On a compact metrizable order-closed poset, a Markov kernel `κ` is stochastically monotone if
and only if `x ↦ ∫ y, f y ∂κ x` is monotone for every continuous monotone function `f : E → ℝ`. -/
theorem isStochasticallyMonotoneKernel_iff_forall_continuous_monotone {κ : Kernel E E}
    [IsMarkovKernel κ] :
    IsStochasticallyMonotoneKernel κ ↔
      ∀ (f : E → ℝ), Continuous f → Monotone f → Monotone (fun x ↦ ∫ y, f y ∂κ x) := by
  refine ⟨fun hκ f hf hm x y hxy ↦ ?_,
    fun h ↦ isStochasticallyMonotoneKernel_iff.mpr fun x y hxy ↦ ?_⟩
  · exact (hκ.isStochasticallyDominated hxy).integral_le_of_monotone hm hf.measurable
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · exact isStochasticallyDominated_iff_forall_cont_mono_integral_le_prob.mpr
      fun f hf hm ↦ h f hf hm hxy

/-- On a compact metrizable order-closed poset, `IsMonotoneFellerSemigroup P` holds if and only if
`P` is a Feller semigroup whose transition operators preserve continuous monotone functions. -/
theorem isMonotoneFellerSemigroup_iff_continuous_monotone {P : ℝ → Kernel E E} :
    IsMonotoneFellerSemigroup P ↔
      IsFellerSemigroup P ∧
        ∀ t ≥ 0, ∀ f : E → ℝ, Continuous f → Monotone f →
          Continuous (fun x ↦ ∫ y, f y ∂P t x) ∧ Monotone (fun x ↦ ∫ y, f y ∂P t x) := by
  refine ⟨fun hP ↦ ⟨hP.isFellerSemigroup, fun t ht f hf hm ↦ ?_⟩, fun ⟨hF, hcm⟩ ↦ ?_⟩
  · have : IsMarkovKernel (P t) := hP.isMarkovSemigroup.isMarkovKernel ht
    let f_bcf : BoundedContinuousFunction E ℝ :=
      (ContinuousMap.equivBoundedOfCompact E ℝ) ⟨f, hf⟩
    exact ⟨(hP.isFellerKernel ht).continuous_integral f_bcf,
      (isStochasticallyMonotoneKernel_iff_forall_continuous_monotone.mp
        (hP.isStochasticallyMonotoneKernel ht)) f hf hm⟩
  · refine isMonotoneFellerSemigroup_iff.mpr ⟨hF, fun t ht ↦ ?_⟩
    have : IsMarkovKernel (P t) := hF.isMarkovSemigroup.isMarkovKernel ht
    exact isStochasticallyMonotoneKernel_iff_forall_continuous_monotone.mpr
      fun f hf hm ↦ (hcm t ht f hf hm).2

end Characterization

/-- Any probability measure `ν` on a preordered measurable space with top element `⊤` is
stochastically dominated by `Measure.dirac ⊤`. -/
theorem isStochasticallyDominated_dirac_top {E : Type*} [Preorder E] [OrderTop E]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    IsStochasticallyDominated ν (Measure.dirac ⊤) := by
  refine isStochasticallyDominated_iff.mpr ⟨by simp, fun U hU_meas hU_upper ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [Measure.dirac_apply_of_mem (hU_upper le_top hx)]; exact prob_le_one

/-- Under a monotone Markov semigroup on a preordered measurable space with top element `⊤`, the
evolution `t ↦ P t ⊤` from `⊤` is stochastically nonincreasing: `P t ⊤ ≼_st P s ⊤` whenever
`0 ≤ s ≤ t`. -/
theorem isStochasticallyDominated_apply_top_of_le {E : Type*} [Preorder E] [OrderTop E]
    [MeasurableSpace E] {P : ℝ → Kernel E E} (hP : IsMarkovSemigroup P)
    (hmono : ∀ t ≥ 0, IsStochasticallyMonotoneKernel (P t))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IsStochasticallyDominated (P t ⊤) (P s ⊤) := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have : IsMarkovKernel (P s) := hP.isMarkovKernel hs
  have : IsMarkovKernel (P (t - s)) := hP.isMarkovKernel hts
  have hpush := (hmono s hs).comp_measure (isStochasticallyDominated_dirac_top (P (t - s) ⊤))
  have hlhs : (P s) ∘ₘ (P (t - s) ⊤) = P t ⊤ := by
    have hcomp := hP.comp_apply hts hs ⊤; rw [sub_add_cancel] at hcomp; exact hcomp.symm
  have hrhs : (P s) ∘ₘ (Measure.dirac ⊤) = P s ⊤ := by
    ext A hA
    rw [Measure.bind_apply hA (P s).aemeasurable, lintegral_dirac' _ ((P s).measurable_coe hA)]
  rwa [hlhs, hrhs] at hpush

section LiggettTheorem

private def topLaw {E : Type*} [TopologicalSpace E] [Preorder E] [OrderTop E]
    [MeasurableSpace E] {P : ℝ → Kernel E E} (hP : IsMonotoneFellerSemigroup P) (t : ℝ) :
    ProbabilityMeasure E :=
  ⟨P (max t 0) ⊤,
    (hP.isMarkovSemigroup.isMarkovKernel (le_max_right t 0)).isProbabilityMeasure ⊤⟩

private lemma topLaw_coe_of_nonneg {E : Type*} [TopologicalSpace E] [Preorder E] [OrderTop E]
    [MeasurableSpace E] {P : ℝ → Kernel E E} (hP : IsMonotoneFellerSemigroup P)
    {t : ℝ} (ht : 0 ≤ t) : (topLaw hP t : Measure E) = P t ⊤ := by
  simp [topLaw, max_eq_left ht]

private lemma isStochasticallyDominated_topLaw_of_le {E : Type*} [TopologicalSpace E]
    [Preorder E] [OrderTop E] [MeasurableSpace E] {P : ℝ → Kernel E E}
    (hP : IsMonotoneFellerSemigroup P) {s t : ℝ} (hst : s ≤ t) :
    IsStochasticallyDominated (topLaw hP t : Measure E) (topLaw hP s : Measure E) :=
  isStochasticallyDominated_apply_top_of_le hP.isMarkovSemigroup
    (fun _ hr ↦ hP.isStochasticallyMonotoneKernel hr)
    (le_max_right s 0) (max_le_max hst le_rfl)

variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [TopologicalSpace.MetrizableSpace E]
  [PartialOrder E] [OrderClosedTopology E] [OrderTop E] [MeasurableSpace E] [BorelSpace E]

omit [OrderClosedTopology E] in
private lemma tendsto_integral_topLaw {P : ℝ → Kernel E E} (hP : IsMonotoneFellerSemigroup P)
    {f : E → ℝ} (hf : Continuous f) (hm : Monotone f) :
    ∃ L : ℝ, Tendsto (fun t : ℝ ↦ ∫ x, f x ∂(topLaw hP t : Measure E)) atTop (𝓝 L) := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ x, f x ∂(topLaw hP t : Measure E)
  have hanti : Antitone Φ := fun s t hst ↦
    (isStochasticallyDominated_topLaw_of_le hP hst).integral_le_of_monotone hm hf.measurable
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  obtain ⟨xmin, -, hxmin⟩ := isCompact_univ.exists_isMinOn ⟨⊤, mem_univ ⊤⟩ hf.continuousOn
  have hbdd : BddBelow (range Φ) := by
    refine ⟨f xmin, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hle : ∫ x, f xmin ∂(topLaw hP t : Measure E) ≤ Φ t :=
      integral_mono (integrable_const _)
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun x ↦ hxmin (mem_univ x)
    simpa [integral_const, Measure.real] using hle
  exact ⟨⨅ t : ℝ, Φ t, tendsto_atTop_ciInf hanti hbdd⟩

private lemma tendsto_topLaw {P : ℝ → Kernel E E} (hP : IsMonotoneFellerSemigroup P) :
    ∃ νbar : ProbabilityMeasure E, Tendsto (topLaw hP) atTop (𝓝 νbar) := by
  obtain ⟨νbar, -, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    isCompact_univ.isSeqCompact (fun n : ℕ ↦ mem_univ (topLaw hP n))
  refine ⟨νbar, Filter.tendsto_of_subseq_tendsto fun t ht ↦ ?_⟩
  obtain ⟨μ, -, ψ, hψ_mono, hψ_lim⟩ :=
    isCompact_univ.isSeqCompact (fun n : ℕ ↦ mem_univ (topLaw hP (t n)))
  refine ⟨ψ, ?_⟩
  have hμ_eq : μ = νbar := ProbabilityMeasure.toMeasure_injective <|
    eq_of_forall_integral_eq_continuous_monotone fun f hf hm ↦ by
      obtain ⟨L, hL⟩ := tendsto_integral_topLaw hP hf hm
      let f_bcf : BoundedContinuousFunction E ℝ :=
        (ContinuousMap.equivBoundedOfCompact E ℝ) ⟨f, hf⟩
      have hLμ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ_lim) f_bcf
      have hLν := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ₀_lim) f_bcf
      have hL1 := (hL.comp ht).comp hψ_mono.tendsto_atTop
      have hL2 := (hL.comp tendsto_natCast_atTop_atTop).comp hφ₀_mono.tendsto_atTop
      exact (tendsto_nhds_unique hLμ hL1).trans (tendsto_nhds_unique hLν hL2).symm
  rwa [← hμ_eq]

omit [CompactSpace E] [OrderClosedTopology E] in
private lemma invariant_of_tendsto_topLaw {P : ℝ → Kernel E E}
    (hP : IsMonotoneFellerSemigroup P) {νbar : ProbabilityMeasure E}
    (htend : Tendsto (topLaw hP) atTop (𝓝 νbar)) :
    ∀ s ≥ 0, (P s).Invariant (νbar : Measure E) := by
  intro s hs
  have : IsMarkovKernel (P s) := hP.isMarkovSemigroup.isMarkovKernel hs
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  have hg_bdd : ∀ w : E, |g w| ≤ ‖g‖ := fun w ↦ by
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm w
  let Pg : BoundedContinuousFunction E ℝ :=
    ⟨⟨fun x ↦ ∫ y, g y ∂(P s x), (hP.isFellerKernel hs).continuous_integral g⟩,
      ⟨2 * ‖g‖, fun x y ↦ by
        have hbd : ∀ z : E, |∫ w, g w ∂(P s z)| ≤ ‖g‖ := fun z ↦
          abs_integral_le_integral_abs.trans <|
            (integral_mono (g.integrable (P s z)).abs (integrable_const ‖g‖) hg_bdd).trans_eq
              (by simp [integral_const, Measure.real])
        rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hbd x, hbd y])⟩⟩
  have hPg_eq : ∫ x, Pg x ∂(νbar : Measure E) = ∫ y, g y ∂((P s) ∘ₘ (νbar : Measure E)) := by
    have hint_comp : Integrable g ((P s) ∘ₘ (νbar : Measure E)) := g.integrable _
    rw [Measure.comp_eq_comp_const_apply] at hint_comp
    have hcomp := (Kernel.integral_comp hint_comp).symm
    simp only [Kernel.const_apply] at hcomp
    rwa [← Measure.comp_eq_comp_const_apply] at hcomp
  have hlim_rhs := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) Pg
  have hlim_lhs := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) g).comp
    (tendsto_id.atTop_add (tendsto_const_nhds (x := s)))
  have heq_ev : ∀ᶠ t : ℝ in atTop,
      ∫ y, g y ∂(topLaw hP (t + s) : Measure E) = ∫ x, Pg x ∂(topLaw hP t : Measure E) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hts : 0 ≤ t + s := add_nonneg ht hs
    have : IsMarkovKernel (P t) := hP.isMarkovSemigroup.isMarkovKernel ht
    have : IsMarkovKernel (P (t + s)) := hP.isMarkovSemigroup.isMarkovKernel hts
    rw [topLaw_coe_of_nonneg hP hts, topLaw_coe_of_nonneg hP ht,
      hP.isMarkovSemigroup.comp_apply ht hs ⊤]
    have hint_b : Integrable g ((P t ⊤).bind (P s)) := by
      rw [← hP.isMarkovSemigroup.comp_apply ht hs ⊤]; exact g.integrable _
    rw [Measure.integral_bind (P s).aemeasurable hint_b]
    rfl
  rw [← hPg_eq]
  exact tendsto_nhds_unique hlim_rhs (hlim_lhs.congr' heq_ev)

private lemma dominates_of_tendsto_topLaw {P : ℝ → Kernel E E}
    (hP : IsMonotoneFellerSemigroup P) {νbar : ProbabilityMeasure E}
    (htend : Tendsto (topLaw hP) atTop (𝓝 νbar))
    {ν : Measure E} [IsProbabilityMeasure ν] (hν : ∀ t ≥ 0, (P t).Invariant ν) :
    IsStochasticallyDominated ν (νbar : Measure E) := by
  refine isStochasticallyDominated_iff_forall_cont_mono_integral_le_prob.mpr fun f hf hm ↦ ?_
  let f_bcf : BoundedContinuousFunction E ℝ :=
    (ContinuousMap.equivBoundedOfCompact E ℝ) ⟨f, hf⟩
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) f_bcf
  have hle_ev : ∀ᶠ t : ℝ in atTop,
      ∫ x, f x ∂ν ≤ ∫ x, f x ∂(topLaw hP t : Measure E) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have : IsMarkovKernel (P t) := hP.isMarkovSemigroup.isMarkovKernel ht
    have hpush := (hP.isStochasticallyMonotoneKernel ht).comp_measure
      (isStochasticallyDominated_dirac_top ν)
    have hrhs : (P t) ∘ₘ (Measure.dirac ⊤) = (topLaw hP t : Measure E) := by
      rw [topLaw_coe_of_nonneg hP ht]; ext A hA
      rw [Measure.bind_apply hA (P t).aemeasurable, lintegral_dirac' _ ((P t).measurable_coe hA)]
    rw [(hν t ht).def, hrhs] at hpush
    exact hpush.integral_le_of_monotone hm hf.measurable
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact ge_of_tendsto hlim hle_ev

/-- **Liggett's Upper Invariant Law Theorem (Existence and Uniqueness)**: every monotone Feller
semigroup `P` on a compact metrizable order-closed poset `E` with top element `⊤` admits a unique
invariant probability measure `νbar` that stochastically dominates every invariant probability
measure of `P`. -/
theorem existsUnique_upperInvariant_of_isFellerSemigroup
    {P : ℝ → Kernel E E} (hP : IsMonotoneFellerSemigroup P) :
    ∃! νbar : Measure E, IsProbabilityMeasure νbar ∧
      (∀ t ≥ 0, (P t).Invariant νbar) ∧
      ∀ ν : Measure E, IsProbabilityMeasure ν → (∀ t ≥ 0, (P t).Invariant ν) →
        IsStochasticallyDominated ν νbar := by
  obtain ⟨νbar, htend⟩ := tendsto_topLaw hP
  refine ⟨(νbar : Measure E), ⟨νbar.prop, invariant_of_tendsto_topLaw hP htend,
    fun ν _ hν ↦ dominates_of_tendsto_topLaw hP htend hν⟩, ?_⟩
  rintro ν' ⟨_, hinv', hmax'⟩
  exact (dominates_of_tendsto_topLaw hP htend hinv').antisymm_of_metrizableSpace
    (hmax' (νbar : Measure E) νbar.prop (invariant_of_tendsto_topLaw hP htend))

/-- **Liggett's Upper Invariant Law Theorem (Weak Convergence)**: if `νbar` is the upper invariant
probability measure of a monotone Feller semigroup `P` on a compact metrizable order-closed poset
with top element `⊤`, then any `ProbabilityMeasure` extension `μs t` agreeing with `P t ⊤` for
`t ≥ 0` converges weakly to `νbar` as `t → ∞`. -/
theorem tendsto_upperInvariant_of_isFellerSemigroup
    {P : ℝ → Kernel E E} (hP : IsMonotoneFellerSemigroup P)
    {νbar : ProbabilityMeasure E}
    (hinv : ∀ t ≥ 0, (P t).Invariant (νbar : Measure E))
    (hmax : ∀ ν : Measure E, IsProbabilityMeasure ν → (∀ t ≥ 0, (P t).Invariant ν) →
      IsStochasticallyDominated ν (νbar : Measure E))
    (μs : ℝ → ProbabilityMeasure E) (hμs : ∀ t ≥ 0, (μs t : Measure E) = P t ⊤) :
    Tendsto μs atTop (𝓝 νbar) := by
  obtain ⟨ν₀, htend⟩ := tendsto_topLaw hP
  have heq : ν₀ = νbar := ProbabilityMeasure.toMeasure_injective <|
    (hmax (ν₀ : Measure E) ν₀.prop
      (invariant_of_tendsto_topLaw hP htend)).antisymm_of_metrizableSpace
      (dominates_of_tendsto_topLaw hP htend hinv)
  have h_ev : ∀ᶠ t : ℝ in atTop, μs t = topLaw hP t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ProbabilityMeasure.toMeasure_injective
      ((hμs t ht).trans (topLaw_coe_of_nonneg hP ht).symm)
  exact (heq ▸ htend).congr' (h_ev.mono fun _ h ↦ h.symm)

/-- **Liggett's Upper Invariant Law Theorem (Continuous-Observable Convergence)**: for every
continuous function `f : E → ℝ`, `∫ f ∂(P t ⊤)` converges to `∫ f ∂νbar` as `t → ∞`. -/
theorem tendsto_integral_upperInvariant_of_isFellerSemigroup
    {P : ℝ → Kernel E E} (hP : IsMonotoneFellerSemigroup P)
    {νbar : Measure E} [IsProbabilityMeasure νbar]
    (hinv : ∀ t ≥ 0, (P t).Invariant νbar)
    (hmax : ∀ ν : Measure E, IsProbabilityMeasure ν → (∀ t ≥ 0, (P t).Invariant ν) →
      IsStochasticallyDominated ν νbar)
    {f : E → ℝ} (hf : Continuous f) :
    Tendsto (fun t : ℝ ↦ ∫ x, f x ∂(P t ⊤)) atTop (𝓝 (∫ x, f x ∂νbar)) := by
  have htend := tendsto_upperInvariant_of_isFellerSemigroup hP (νbar := ⟨νbar, inferInstance⟩)
    hinv hmax (topLaw hP) (fun t ht ↦ topLaw_coe_of_nonneg hP ht)
  let f_bcf : BoundedContinuousFunction E ℝ :=
    (ContinuousMap.equivBoundedOfCompact E ℝ) ⟨f, hf⟩
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) f_bcf
  refine hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  rw [topLaw_coe_of_nonneg hP ht]
  rfl

end LiggettTheorem

end MonotoneFellerSemigroup

/-! ### 4. Concrete Positive and Negative Witnesses on `Bool` -/

section BoolWitnesses

/-- **Positive witness on `Bool`**: `resetSemigroup (Measure.dirac false)` is a nontrivial
monotone Feller semigroup (`P 1 true ≠ P 0 true`) whose unique upper invariant probability measure
is `Measure.dirac false`, with `∫ f ∂(P t true) → f false` as `t → ∞`. -/
theorem exists_upperInvariant_bool_witness :
    ∃ P : ℝ → Kernel Bool Bool, IsMonotoneFellerSemigroup P ∧ P 1 true ≠ P 0 true ∧
      (∀ νbar : Measure Bool, IsProbabilityMeasure νbar → (∀ t ≥ 0, (P t).Invariant νbar) →
        (∀ ν : Measure Bool, IsProbabilityMeasure ν → (∀ t ≥ 0, (P t).Invariant ν) →
          IsStochasticallyDominated ν νbar) → νbar = Measure.dirac false) ∧
      (∀ f : Bool → ℝ,
        Tendsto (fun t : ℝ ↦ ∫ x, f x ∂(P t true)) atTop (𝓝 (f false))) := by
  let δ₀ : Measure Bool := Measure.dirac false
  let P : ℝ → Kernel Bool Bool := resetSemigroup δ₀
  have hP_ms : IsMarkovSemigroup P := isMarkovSemigroup_resetSemigroup δ₀
  have hP : IsMonotoneFellerSemigroup P :=
    ⟨⟨hP_ms, fun _ _ ↦ isFellerKernel_iff.mpr fun _ ↦ continuous_of_discreteTopology⟩,
      fun t _ ↦ isStochasticallyMonotoneKernel_iff.mpr fun x y hxy ↦ by
        simp only [P, resetSemigroup_apply]
        exact ((isStochasticallyDominated_dirac_of_le hxy).smul
          (ENNReal.ofReal (Real.exp (-t)))).add
          ((IsStochasticallyDominated.refl δ₀).smul (ENNReal.ofReal (1 - Real.exp (-t))))⟩
  have hne : P 1 true ≠ P 0 true := fun h ↦ by
    have h0 := congrArg (fun m : Measure Bool ↦ m {false}) h
    have h1 : (P 1 true) {false} = ENNReal.ofReal (1 - Real.exp (-1 : ℝ)) := by
      simp [P, resetSemigroup_apply, δ₀]
    have h0' : (P 0 true) {false} = 0 := by simp [P, hP_ms.zero_eq_id, Kernel.id_apply]
    rw [h1, h0', ENNReal.ofReal_eq_zero] at h0
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  obtain ⟨νbar, ⟨hprob, hinv, hmax⟩, huniq⟩ := existsUnique_upperInvariant_of_isFellerSemigroup hP
  have hdirac : νbar = δ₀ := (huniq δ₀ ⟨inferInstance,
    fun t ht ↦ invariant_resetSemigroup δ₀ ht, fun ν _ hν ↦ ?_⟩).symm
  · refine ⟨P, hP, hne, fun ν' hprob' hinv' hmax' ↦ (huniq ν' ⟨hprob', hinv', hmax'⟩).trans hdirac,
      fun f ↦ ?_⟩
    simpa [hdirac, δ₀] using tendsto_integral_upperInvariant_of_isFellerSemigroup
      hP hinv hmax (continuous_of_discreteTopology (f := f))
  · have : IsMarkovKernel (P 1) := hP_ms.isMarkovKernel zero_le_one
    have hbind : ν {true} = ((P 1) ∘ₘ ν) {true} :=
      congrArg (fun m : Measure Bool ↦ m {true}) (hν 1 zero_le_one).def.symm
    rw [Measure.bind_apply MeasurableSet.of_discrete (P 1).aemeasurable] at hbind
    have hpt : ∀ x : Bool, P 1 x {true} =
        ENNReal.ofReal (Real.exp (-1)) * ({true} : Set Bool).indicator 1 x := fun x ↦ by
      simp [P, resetSemigroup_apply, δ₀, add_apply, smul_apply, smul_eq_mul]
    simp_rw [hpt] at hbind
    rw [lintegral_const_mul _ (measurable_one.indicator MeasurableSet.of_discrete),
      lintegral_indicator_one MeasurableSet.of_discrete] at hbind
    have htrue0 : ν {true} = 0 := by
      by_contra hne0
      have hlt : ν {true} * ENNReal.ofReal (Real.exp (-1)) < ν {true} * 1 :=
        ENNReal.mul_lt_mul_right hne0 (measure_ne_top ν _)
          (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
      rw [mul_one, mul_comm, ← hbind] at hlt
      exact lt_irrefl _ hlt
    have heq_δ₀ : ν = δ₀ := by
      ext s _
      change ν s = Measure.dirac false s
      by_cases hfs : false ∈ s
      · have hcompl : ν {false} + ν {true} = 1 := by
          rw [← measure_union (by simp : Disjoint ({false} : Set Bool) {true})
            MeasurableSet.of_discrete,
            show ({false} ∪ {true} : Set Bool) = univ by ext b; cases b <;> simp, measure_univ]
        have hfalse1 : ν {false} = 1 := by simpa [htrue0] using hcompl
        rw [le_antisymm (prob_le_one (μ := ν) (s := s))
            (hfalse1 ▸ measure_mono (singleton_subset_iff.mpr hfs)),
          Measure.dirac_apply' _ MeasurableSet.of_discrete, indicator_of_mem hfs, Pi.one_apply]
      · have hs_sub : s ⊆ {true} := fun b hb ↦ by
          cases b
          · exact absurd hb hfs
          · rfl
        rw [le_antisymm ((measure_mono hs_sub).trans_eq htrue0) zero_le,
          Measure.dirac_apply' _ MeasurableSet.of_discrete, indicator_of_notMem hfs]
    exact heq_δ₀ ▸ IsStochasticallyDominated.refl δ₀

/-- **Negative witness on `Bool`**: the deterministic flip kernel `Kernel.deterministic Bool.not`
is a Feller Markov kernel that fails `IsStochasticallyMonotoneKernel`, so the constant flip family
fails `IsMonotoneFellerSemigroup`. -/
theorem not_isMonotoneFellerSemigroup_flip_bool :
    IsMarkovKernel (Kernel.deterministic Bool.not Measurable.of_discrete) ∧
      IsFellerKernel (Kernel.deterministic Bool.not Measurable.of_discrete) ∧
      ¬ IsStochasticallyMonotoneKernel (Kernel.deterministic Bool.not Measurable.of_discrete) ∧
      ¬ IsMonotoneFellerSemigroup
        (fun _ : ℝ ↦ Kernel.deterministic Bool.not Measurable.of_discrete) := by
  refine ⟨inferInstance, isFellerKernel_deterministic continuous_of_discreteTopology,
    fun hmono ↦ ?_, fun h ↦ ?_⟩
  · have hdom := (hmono.isStochasticallyDominated (show false ≤ true by decide)).measure_upperSet_le
      MeasurableSet.of_discrete (fun x y hxy (hx : x ∈ ({true} : Set Bool)) ↦ by
        simp only [mem_singleton_iff] at hx ⊢; subst hx; revert hxy; cases y <;> decide)
    simp [Kernel.deterministic_apply] at hdom
  · have h0 := congrArg (fun κ : Kernel Bool Bool ↦ κ false {false}) h.isMarkovSemigroup.zero_eq_id
    simp [Kernel.deterministic_apply, Kernel.id_apply] at h0

end BoolWitnesses

end ProbabilityTheory
