module

public import PaperLib.Probability.StochasticProcess.Optional.Cadlag
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Jump Measures of Càdlàg Processes and Stopped Extended Integrals

This module defines the pathwise jump random measure `PaperLib.ProbabilityTheory.jumpMeasure` of
a real-valued process on `ℝ≥0` via `MeasureTheory.jumpProcess`, together with the stopped
extended jump integral `PaperLib.ProbabilityTheory.jumpIntegralENN` valued in `ℝ≥0∞`.

Using the extended codomain `ℝ≥0∞` avoids totalized real arithmetic defaults (such as `1 / 0 = 0`
or `ENNReal.toReal ⊤ = 0`). For adapted càdlàg processes `M`, we prove that the cumulative
stopped jump integral up to deterministic time `t : ℝ≥0` is `ℱ t`-measurable without requiring
right-continuity or completeness of the filtration. All declarations compile under standard
Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.jumpMeasure`: pathwise jump measure
  `∑_{0 < t, ΔM_t ≠ 0} δ_{(t, ΔM_t)}` on `ℝ≥0 × ℝ`.
* `PaperLib.ProbabilityTheory.jumpIntegralENN`: stopped extended integral
  `∫⁻_{(0, T(ω)] × B} f(x) μ(ω, dt, dx)` in `ℝ≥0∞`.

## Main results

* `PaperLib.ProbabilityTheory.jumpMeasure_apply_singleton_zero_prod`,
  `PaperLib.ProbabilityTheory.jumpMeasure_apply_univ_prod_singleton_zero`,
  `PaperLib.ProbabilityTheory.jumpMeasure_eq_zero_of_continuousOn_Ioi`,
  `PaperLib.ProbabilityTheory.jumpMeasure_eq_zero_of_continuous`,
  `PaperLib.ProbabilityTheory.sfinite_jumpMeasure_of_isCadlag`,
  `PaperLib.ProbabilityTheory.sigmaFinite_jumpMeasure_of_isCadlag`,
  `PaperLib.ProbabilityTheory.jumpMeasure_Icc_abs_ge_lt_top`: structural properties of
  `jumpMeasure`.
* `PaperLib.ProbabilityTheory.lintegral_jumpMeasure`,
  `PaperLib.ProbabilityTheory.jumpIntegralENN_jumpMeasure`: Dirac-sum evaluation of jump
  integrals.
* `PaperLib.ProbabilityTheory.setLIntegral_Ioo_eq_iSup_rat`: rational left-limit supremum
  identity.
* `PaperLib.ProbabilityTheory.jumpIntegralENN_jumpMeasure_measurable`: `ℱ t`-measurability of
  `jumpIntegralENN (jumpMeasure M) (fun _ ↦ t) B f` for adapted càdlàg `M`.

## References

* C. Doléans-Dade, *Quelques applications de la formule de changement de variables pour les
  semimartingales*, Z. Wahrsch. Verw. Gebiete 16 (1970), 181–194, doi:10.1007/bf00534595.
* R. Sh. Liptser and A. N. Shiryayev, *Theory of Martingales*, Kluwer Academic Publishers
  (1989), doi:10.1007/978-94-009-2438-3.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed., Grundlehren
  Math. Wiss. 288, Springer (2003), doi:10.1007/978-3-662-05265-5.
* A. Sokol and N. R. Hansen, *Exponential martingales and changes of measure for counting
  processes*, Stoch. Anal. Appl. 33 (2015), 823–843, doi:10.1080/07362994.2015.1040890.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section JumpMeasureDef

variable {Ω : Type*}

/-- The pathwise **jump measure** `μ_M(ω)` of a real-valued process `M : ℝ≥0 → Ω → ℝ` on
`ℝ≥0 × ℝ`, defined as the sum of Dirac masses `δ_{(t, ΔM_t(ω))}` over all positive jump times
`0 < t` with `jumpProcess M t ω ≠ 0`. -/
@[expose]
def jumpMeasure (M : ℝ≥0 → Ω → ℝ) (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
  Measure.sum fun t : {t : ℝ≥0 // 0 < t ∧ jumpProcess M t ω ≠ 0} ↦
    Measure.dirac (t.1, jumpProcess M t.1 ω)

/-- Definitional unfolding of `jumpMeasure`. -/
theorem jumpMeasure_def (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    jumpMeasure M ω =
      Measure.sum fun t : {t : ℝ≥0 // 0 < t ∧ jumpProcess M t ω ≠ 0} ↦
        Measure.dirac (t.1, jumpProcess M t.1 ω) := rfl

/-- The **stopped extended jump integral**
`∫⁻_{(0, T(ω)] × B} f(x) μ(ω, dt, dx)` in `ℝ≥0∞` for a random measure `μ`, extended stopping
time `T : Ω → WithTop ℝ≥0`, spatial set `B : Set ℝ`, and nonnegative integrand
`f : ℝ → ℝ≥0∞`. -/
@[expose]
def jumpIntegralENN (μ : Ω → Measure (ℝ≥0 × ℝ)) (T : Ω → WithTop ℝ≥0)
    (B : Set ℝ) (f : ℝ → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p in {p : ℝ≥0 × ℝ | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ T ω ∧ p.2 ∈ B}, f p.2 ∂(μ ω)

/-- Definitional unfolding of `jumpIntegralENN`. -/
theorem jumpIntegralENN_def (μ : Ω → Measure (ℝ≥0 × ℝ)) (T : Ω → WithTop ℝ≥0)
    (B : Set ℝ) (f : ℝ → ℝ≥0∞) (ω : Ω) :
    jumpIntegralENN μ T B f ω =
      ∫⁻ p in {p : ℝ≥0 × ℝ | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ T ω ∧ p.2 ∈ B},
        f p.2 ∂(μ ω) := rfl

end JumpMeasureDef

section JumpMeasureAPI

variable {Ω : Type*}

/-- Lebesgue integration against `jumpMeasure M ω` evaluates as a `tsum` over positive jump times
of `M · ω`. -/
theorem lintegral_jumpMeasure (M : ℝ≥0 → Ω → ℝ) (ω : Ω) (g : ℝ≥0 × ℝ → ℝ≥0∞) :
    ∫⁻ p, g p ∂(jumpMeasure M ω) =
      ∑' t : {t : ℝ≥0 // 0 < t ∧ jumpProcess M t ω ≠ 0}, g (t.1, jumpProcess M t.1 ω) := by
  rw [jumpMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun t ↦ ?_
  rw [lintegral_dirac]

/-- Applying `jumpMeasure M ω` to a measurable set `s` counts the positive jump times `t` whose
space-time jump point `(t, ΔM_t(ω))` lies in `s`. -/
theorem jumpMeasure_apply (M : ℝ≥0 → Ω → ℝ) (ω : Ω) {s : Set (ℝ≥0 × ℝ)}
    (hs : MeasurableSet s) :
    jumpMeasure M ω s =
      ∑' t : {t : ℝ≥0 // 0 < t ∧ jumpProcess M t ω ≠ 0},
        @ite _ ((t.1, jumpProcess M t.1 ω) ∈ s) (Classical.propDecidable _) (1 : ℝ≥0∞) 0 := by
  classical
  rw [jumpMeasure_def, Measure.sum_apply _ hs]
  refine tsum_congr fun t ↦ ?_
  rw [Measure.dirac_apply' _ hs, Set.indicator_apply]
  simp

/-- The jump measure assigns zero mass to the time-zero slice `{0} ×ˢ Set.univ`. -/
@[simp]
theorem jumpMeasure_apply_singleton_zero_prod (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    jumpMeasure M ω ({0} ×ˢ Set.univ) = 0 := by
  rw [jumpMeasure_apply M ω ((measurableSet_singleton 0).prod MeasurableSet.univ),
    tsum_eq_sum (s := ∅), Finset.sum_empty]
  intro t _
  rw [ite_eq_right]
  intro hmem
  exact t.2.1.ne' (mem_prod.mp hmem).1

/-- The jump measure assigns zero mass to the zero-jump slice `Set.univ ×ˢ {0}`. -/
@[simp]
theorem jumpMeasure_apply_univ_prod_singleton_zero (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    jumpMeasure M ω (Set.univ ×ˢ {0}) = 0 := by
  rw [jumpMeasure_apply M ω (MeasurableSet.univ.prod (measurableSet_singleton 0)),
    tsum_eq_sum (s := ∅), Finset.sum_empty]
  intro t _
  rw [ite_eq_right]
  intro hmem
  exact t.2.2 (mem_prod.mp hmem).2

/-- For a sample path that is continuous on `(0, ∞)`, the jump measure vanishes identically. -/
theorem jumpMeasure_eq_zero_of_continuousOn_Ioi {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : ContinuousOn (fun t ↦ M t ω) (Set.Ioi 0)) : jumpMeasure M ω = 0 := by
  ext s hs
  rw [jumpMeasure_apply M ω hs, FunLike.coe_zero, Pi.zero_apply,
    tsum_eq_sum (s := ∅), Finset.sum_empty]
  intro t _
  exact False.elim
    (t.2.2 (jumpProcess_eq_zero_of_continuousAt (hc.continuousAt (isOpen_Ioi.mem_nhds t.2.1))))

/-- For a sample path that is continuous on `ℝ≥0`, the jump measure vanishes identically. -/
theorem jumpMeasure_eq_zero_of_continuous {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t ↦ M t ω)) : jumpMeasure M ω = 0 :=
  jumpMeasure_eq_zero_of_continuousOn_Ioi hc.continuousOn

/-- For any càdlàg path `M · ω`, horizon `K : ℝ≥0`, and threshold `ε > 0`, `jumpMeasure M ω` assigns
finite mass to `[0, K] × {x : ℝ | ε ≤ |x|}`. -/
theorem jumpMeasure_Icc_abs_ge_lt_top {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : IsCadlag (fun t ↦ M t ω)) (K : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    jumpMeasure M ω (Set.Icc 0 K ×ˢ {x : ℝ | ε ≤ |x|}) < ⊤ := by
  classical
  have hm : MeasurableSet (Set.Icc 0 K ×ˢ {x : ℝ | ε ≤ |x|}) :=
    measurableSet_Icc.prod (measurableSet_le measurable_const continuous_abs.measurable)
  rw [jumpMeasure_apply M ω hm]
  have hfin : {t : ℝ≥0 | t ∈ Set.Icc 0 K ∧ ε ≤ dist (jumpProcess M t ω) 0}.Finite :=
    finite_jumpProcess_dist_ge_of_isCadlag hc K hε
  have hsub :
      Function.support (fun t : {t : ℝ≥0 // 0 < t ∧ jumpProcess M t ω ≠ 0} ↦
        if (t.1, jumpProcess M t.1 ω) ∈ Set.Icc 0 K ×ˢ {x : ℝ | ε ≤ |x|}
        then (1 : ℝ≥0∞) else 0) ⊆
      Subtype.val ⁻¹' {t : ℝ≥0 | t ∈ Set.Icc 0 K ∧ ε ≤ dist (jumpProcess M t ω) 0} := by
    intro t ht
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
      mem_prod, mem_Icc, mem_ofPred_eq, preimage_ofPred_eq] at ht ⊢
    simpa [Real.dist_eq] using ht
  have hsupp : (Function.support (fun t : {t : ℝ≥0 // 0 < t ∧ jumpProcess M t ω ≠ 0} ↦
      if (t.1, jumpProcess M t.1 ω) ∈ Set.Icc 0 K ×ˢ {x : ℝ | ε ≤ |x|}
      then (1 : ℝ≥0∞) else 0)).Finite :=
    (hfin.preimage Subtype.coe_injective.injOn).subset hsub
  rw [tsum_eq_sum (s := hsupp.toFinset) fun t ht ↦ by
    simp only [hsupp.mem_toFinset, Function.mem_support, not_not] at ht
    convert ht]
  exact ENNReal.sum_lt_top.mpr fun t _ ↦ by
    by_cases hmem : (t.1, jumpProcess M t.1 ω) ∈ Set.Icc 0 K ×ˢ {x : ℝ | ε ≤ |x|}
    · rw [ite_eq_left hmem]; exact ENNReal.one_lt_top
    · rw [ite_eq_right hmem]; exact ENNReal.zero_lt_top

/-- For a càdlàg path `M · ω`, the set of positive jump times `{t : ℝ≥0 | 0 < t ∧ ΔM_t(ω) ≠ 0}`
is countable. -/
theorem countable_pos_jumpProcess_ne_zero {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : IsCadlag (fun t ↦ M t ω)) :
    {t : ℝ≥0 | 0 < t ∧ jumpProcess M t ω ≠ 0}.Countable :=
  (countable_jumpProcess_ne_zero hc).mono fun _ ht ↦ ht.2

/-- For a càdlàg path `M · ω`, `jumpMeasure M ω` is `s`-finite. -/
theorem sfinite_jumpMeasure_of_isCadlag {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : IsCadlag (fun t ↦ M t ω)) : SFinite (jumpMeasure M ω) := by
  have : Countable {t : ℝ≥0 // 0 < t ∧ jumpProcess M t ω ≠ 0} :=
    Set.Countable.to_subtype (countable_pos_jumpProcess_ne_zero hc)
  rw [jumpMeasure_def]
  infer_instance

/-- For a càdlàg path `M · ω`, `jumpMeasure M ω` is `σ`-finite. -/
theorem sigmaFinite_jumpMeasure_of_isCadlag {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : IsCadlag (fun t ↦ M t ω)) : SigmaFinite (jumpMeasure M ω) := by
  refine Measure.FiniteSpanningSetsIn.sigmaFinite (μ := jumpMeasure M ω) (C := Set.univ)
    ⟨fun n : ℕ ↦ Set.Icc (0 : ℝ≥0) n ×ˢ ({(0 : ℝ)} ∪ {x : ℝ | (1 : ℝ) / (n + 1 : ℝ) ≤ |x|}),
      fun _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro n
    rw [Set.prod_union]
    refine (measure_union_le _ _).trans_lt ?_
    have h0 : jumpMeasure M ω (Set.Icc (0 : ℝ≥0) n ×ˢ {(0 : ℝ)}) = 0 :=
      measure_mono_null (Set.prod_mono (Set.subset_univ _) Subset.rfl)
        (jumpMeasure_apply_univ_prod_singleton_zero M ω)
    rw [h0, zero_add]
    exact jumpMeasure_Icc_abs_ge_lt_top hc n (by positivity)
  · ext ⟨t, x⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, zero_le, true_and, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge (t : ℝ)
    by_cases hx : x = 0
    · exact ⟨n₁, by exact_mod_cast hn₁, Or.inl hx⟩
    · obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
      refine ⟨max n₁ n₂, ?_, Or.inr ?_⟩
      · exact_mod_cast hn₁.trans (Nat.cast_le.mpr (le_max_left n₁ n₂))
      · refine le_trans ?_ hn₂.le
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_right n₁ n₂) 1)

private lemma measurableSet_jumpSlice {T : WithTop ℝ≥0} {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet {p : ℝ≥0 × ℝ | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ T ∧ p.2 ∈ B} := by
  have heq : {p : ℝ≥0 × ℝ | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ T ∧ p.2 ∈ B} =
      ({t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) ≤ T} ×ˢ B) := by
    ext p; simp only [mem_ofPred_eq, mem_prod]; tauto
  rw [heq]
  exact ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le WithTop.continuous_coe.measurable measurable_const)).prod hB

/-- Evaluation of `jumpIntegralENN (jumpMeasure M)` as a `tsum` over positive jump times for any
measurable spatial set `B`. -/
theorem jumpIntegralENN_jumpMeasure (M : ℝ≥0 → Ω → ℝ) (T : Ω → WithTop ℝ≥0)
    {B : Set ℝ} (hB : MeasurableSet B) (f : ℝ → ℝ≥0∞) (ω : Ω) :
    jumpIntegralENN (jumpMeasure M) T B f ω =
      ∑' t : {t : ℝ≥0 // 0 < t ∧ jumpProcess M t ω ≠ 0},
        @ite _ ((t.1 : WithTop ℝ≥0) ≤ T ω ∧ jumpProcess M t.1 ω ∈ B)
          (Classical.propDecidable _) (f (jumpProcess M t.1 ω)) 0 := by
  let S : Set (ℝ≥0 × ℝ) := {p : ℝ≥0 × ℝ | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ T ω ∧ p.2 ∈ B}
  have hS : MeasurableSet S := measurableSet_jumpSlice hB
  rw [jumpIntegralENN_def, ← lintegral_indicator hS, lintegral_jumpMeasure]
  refine tsum_congr fun t ↦ ?_
  by_cases hmem : (t.1, jumpProcess M t.1 ω) ∈ S
  · have ht : (t.1 : WithTop ℝ≥0) ≤ T ω ∧ jumpProcess M t.1 ω ∈ B := ⟨hmem.2.1, hmem.2.2⟩
    rw [Set.indicator_of_mem hmem, ite_eq_left ht]
  · have ht : ¬((t.1 : WithTop ℝ≥0) ≤ T ω ∧ jumpProcess M t.1 ω ∈ B) := fun h ↦
      hmem ⟨t.2.1, h.1, h.2⟩
    rw [Set.indicator_of_notMem hmem, ite_eq_right ht]

/-- Monotonicity of `jumpIntegralENN` in the time bound `T`. -/
theorem jumpIntegralENN_mono_time {μ : Ω → Measure (ℝ≥0 × ℝ)} {T₁ T₂ : Ω → WithTop ℝ≥0}
    (hT : ∀ ω, T₁ ω ≤ T₂ ω) (B : Set ℝ) (f : ℝ → ℝ≥0∞) (ω : Ω) :
    jumpIntegralENN μ T₁ B f ω ≤ jumpIntegralENN μ T₂ B f ω :=
  lintegral_mono_set fun _ ⟨hp0, hpT, hpB⟩ ↦ ⟨hp0, hpT.trans (hT ω), hpB⟩

/-- Monotonicity of `jumpIntegralENN` in the spatial set `B`. -/
theorem jumpIntegralENN_mono_set {μ : Ω → Measure (ℝ≥0 × ℝ)} (T : Ω → WithTop ℝ≥0)
    {B₁ B₂ : Set ℝ} (hB : B₁ ⊆ B₂) (f : ℝ → ℝ≥0∞) (ω : Ω) :
    jumpIntegralENN μ T B₁ f ω ≤ jumpIntegralENN μ T B₂ f ω :=
  lintegral_mono_set fun _ ⟨hp0, hpT, hpB⟩ ↦ ⟨hp0, hpT, hB hpB⟩

/-- Monotonicity of `jumpIntegralENN` in the nonnegative integrand `f`. -/
theorem jumpIntegralENN_mono_fun {μ : Ω → Measure (ℝ≥0 × ℝ)} (T : Ω → WithTop ℝ≥0)
    {B : Set ℝ} (hB : MeasurableSet B) {f₁ f₂ : ℝ → ℝ≥0∞} (hf : ∀ x ∈ B, f₁ x ≤ f₂ x)
    (ω : Ω) :
    jumpIntegralENN μ T B f₁ ω ≤ jumpIntegralENN μ T B f₂ ω := by
  let S : Set (ℝ≥0 × ℝ) := {p : ℝ≥0 × ℝ | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ T ω ∧ p.2 ∈ B}
  have hS : MeasurableSet S := measurableSet_jumpSlice hB
  rw [jumpIntegralENN_def, ← lintegral_indicator hS, jumpIntegralENN_def,
    ← lintegral_indicator hS]
  refine lintegral_mono fun p ↦ ?_
  by_cases hp : p ∈ S
  · simp [Set.indicator_of_mem hp, hf p.2 hp.2.2]
  · simp [Set.indicator_of_notMem hp]

/-- Additivity of `jumpIntegralENN` in the integrand `f`. -/
theorem jumpIntegralENN_add_fun {μ : Ω → Measure (ℝ≥0 × ℝ)} (T : Ω → WithTop ℝ≥0)
    (B : Set ℝ) {f₁ f₂ : ℝ → ℝ≥0∞} (hf₁ : Measurable f₁) (ω : Ω) :
    jumpIntegralENN μ T B (fun x ↦ f₁ x + f₂ x) ω =
      jumpIntegralENN μ T B f₁ ω + jumpIntegralENN μ T B f₂ ω := by
  simpa only [jumpIntegralENN_def, Function.comp_apply] using
    lintegral_add_left (hf₁.comp measurable_snd) (fun p ↦ f₂ p.2)

/-- Left-limit representation of the strict pre-`s` integral as a countable supremum over rational
times `q < s`. -/
theorem setLIntegral_Ioo_eq_iSup_rat (μ : Ω → Measure (ℝ≥0 × ℝ)) (B : Set ℝ)
    (f : ℝ → ℝ≥0∞) (s : ℝ≥0) (ω : Ω) :
    (∫⁻ p in {p : ℝ≥0 × ℝ | 0 < p.1 ∧ p.1 < s ∧ p.2 ∈ B}, f p.2 ∂(μ ω)) =
      ⨆ (q : ℚ≥0) (_ : (q : ℝ≥0) < s),
        jumpIntegralENN μ (fun _ ↦ ((q : ℝ≥0) : WithTop ℝ≥0)) B f ω := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | _hs
    · have hempty : {p : ℝ≥0 × ℝ | 0 < p.1 ∧ p.1 < (0 : ℝ≥0) ∧ p.2 ∈ B} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h0 hlt _; exact (h0.trans hlt).false
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
    · let S_rat : ℚ≥0 → Set (ℝ≥0 × ℝ) := fun q ↦
        {p : ℝ≥0 × ℝ | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ ((q : ℝ≥0) : WithTop ℝ≥0) ∧ p.2 ∈ B}
      have : Countable ℚ≥0 := Subtype.countable
      let Q : Type := {q : ℚ≥0 // (q : ℝ≥0) < s}
      have : Countable Q := Subtype.countable
      have hdir : Directed (· ⊆ ·) (fun q : Q ↦ S_rat q.1) := by
        intro q₁ q₂
        have hmax : ((max q₁.1 q₂.1 : ℚ≥0) : ℝ≥0) < s := by
          have hcoe : ((max q₁.1 q₂.1 : ℚ≥0) : ℝ≥0) = max (q₁.1 : ℝ≥0) (q₂.1 : ℝ≥0) := by
            ext; simp
          rw [hcoe]
          exact max_lt q₁.2 q₂.2
        refine ⟨⟨max q₁.1 q₂.1, hmax⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
        · exact ⟨hp.1, hp.2.1.trans (WithTop.coe_le_coe.mpr (by exact_mod_cast le_max_left _ _)),
            hp.2.2⟩
        · exact ⟨hp.1, hp.2.1.trans (WithTop.coe_le_coe.mpr (by exact_mod_cast le_max_right _ _)),
            hp.2.2⟩
      have hunion :
          {p : ℝ≥0 × ℝ | 0 < p.1 ∧ p.1 < s ∧ p.2 ∈ B} = ⋃ q : Q, S_rat q.1 := by
        ext p
        simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, S_rat, Q]
        constructor
        · rintro ⟨hp0, hps, hpB⟩
          obtain ⟨q, hqp, hqs⟩ := exists_rat_btwn (show (p.1 : ℝ) < (s : ℝ) from hps)
          have hqnn : (0 : ℚ) ≤ q := by
            exact_mod_cast (NNReal.coe_nonneg p.1).trans hqp.le
          refine ⟨⟨q, hqnn⟩, hqs, hp0, ?_, hpB⟩
          exact WithTop.coe_le_coe.mpr (by exact_mod_cast hqp.le)
        · rintro ⟨q, hqs, hp0, hpq, hpB⟩
          exact ⟨hp0, (WithTop.coe_le_coe.mp hpq).trans_lt hqs, hpB⟩
      rw [hunion, setLIntegral_iUnion_of_directed _ hdir]
      refine iSup_le fun q ↦ ?_
      exact le_iSup₂ (f := fun q : ℚ≥0 ↦ fun _ : (q : ℝ≥0) < s ↦
        jumpIntegralENN μ (fun _ ↦ ((q : ℝ≥0) : WithTop ℝ≥0)) B f ω) q.1 q.2
  · refine iSup₂_le fun q hq ↦ ?_
    refine lintegral_mono_set fun p ⟨hp0, hple, hpB⟩ ↦ ⟨hp0, ?_, hpB⟩
    exact (WithTop.coe_le_coe.mp hple).trans_lt hq

end JumpMeasureAPI

section JumpMeasureMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma isCadlag_uniform_small_oscillation {γ : ℝ≥0 → ℝ} (hγ : IsCadlag γ)
    {t : ℝ≥0} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ≥0, a < b → b ≤ t → (b : ℝ) - a < δ →
      Disjoint (Set.Ioc a b) {s ∈ Set.Ioc 0 t | ε / 2 ≤ |γ s - Function.leftLim γ s|} →
      |γ b - γ a| < ε := by
  classical
  let J : Set ℝ≥0 := {s ∈ Set.Ioc 0 t | ε / 2 ≤ |γ s - Function.leftLim γ s|}
  by_contra! hnot
  have hex (n : ℕ) : ∃ ab : ℝ≥0 × ℝ≥0,
      ab.1 < ab.2 ∧ ab.2 ≤ t ∧ (ab.2 : ℝ) - ab.1 < 1 / (n + 1 : ℝ) ∧
        Disjoint (Set.Ioc ab.1 ab.2) J ∧ ε ≤ |γ ab.2 - γ ab.1| := by
    obtain ⟨a, b, hab, hbt, hsub, hdisj, hge⟩ := hnot (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨(a, b), hab, hbt, hsub, hdisj, hge⟩
  choose ab hab_lt hab_le hab_diff hab_disj hab_ge using hex
  let a : ℕ → ℝ≥0 := fun n ↦ (ab n).1
  let b : ℕ → ℝ≥0 := fun n ↦ (ab n).2
  have ha_mem (n : ℕ) : a n ∈ Set.Icc (0 : ℝ≥0) t :=
    ⟨bot_le, (hab_lt n).le.trans (hab_le n)⟩
  obtain ⟨c, hc_mem, φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
  have hb_lim : Tendsto (fun n ↦ b (φ n)) atTop (𝓝 c) := by
    refine NNReal.tendsto_coe.mp ?_
    have hdiff0 : Tendsto (fun n ↦ (b (φ n) : ℝ) - a (φ n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
        (fun n ↦ sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hab_lt (φ n)).le))
        (fun n ↦ (hab_diff (φ n)).le)
    have h1 := hdiff0.add (NNReal.tendsto_coe.mpr hφ_lim)
    rw [zero_add] at h1
    simpa only [Function.comp_apply, sub_add_cancel] using h1
  have inf_subseq {S : Set ℕ} (hS : S.Infinite) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ψ k ∈ S := by
    have hex (m : ℕ) : ∃ n ∈ S, m < n := by
      by_contra! hle
      exact hS ((Set.finite_le_nat m).subset hle)
    let ψ : ℕ → ℕ := Nat.rec (@Nat.find _ (Classical.decPred _) (hex 0))
      fun _ prev ↦ @Nat.find _ (Classical.decPred _) (hex prev)
    refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦
      (@Nat.find_spec _ (Classical.decPred _) (hex (ψ k))).2, fun k ↦ ?_⟩
    cases k with
    | zero => exact (@Nat.find_spec _ (Classical.decPred _) (hex 0)).1
    | succ k => exact (@Nat.find_spec _ (Classical.decPred _) (hex (ψ k))).1
  let S₁ := {n : ℕ | b (φ n) = c}
  let S₂ := {n : ℕ | b (φ n) < c}
  let S₃ := {n : ℕ | c < a (φ n)}
  let S₄ := {n : ℕ | a (φ n) = c}
  let S₅ := {n : ℕ | a (φ n) < c ∧ c < b (φ n)}
  have huniv : S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ = Set.univ := by
    ext n
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true, S₁, S₂, S₃, S₄, S₅]
    rcases lt_trichotomy (b (φ n)) c with hbc | hbc | hbc
    · exact Or.inl (Or.inl (Or.inl (Or.inr hbc)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hbc)))
    · rcases lt_trichotomy (a (φ n)) c with hac | hac | hac
      · exact Or.inr ⟨hac, hbc⟩
      · exact Or.inl (Or.inr hac)
      · exact Or.inl (Or.inl (Or.inr hac))
  have hinf : S₁.Infinite ∨ S₂.Infinite ∨ S₃.Infinite ∨ S₄.Infinite ∨ S₅.Infinite := by
    by_contra! hfin
    rcases hfin with ⟨h1, h2, h3, h4, h5⟩
    have hu : (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅).Finite :=
      (((h1.union h2).union h3).union h4).union h5
    rw [huniv] at hu
    exact Set.infinite_univ.not_finite hu
  rcases hinf with hS₁ | hS₂ | hS₃ | hS₄ | hS₅
  · obtain ⟨ψ, hψ, hmem⟩ := inf_subseq hS₁
    have ha_lt (k : ℕ) : a (φ (ψ k)) < c := by
      have hk : b (φ (ψ k)) = c := hmem k
      exact (hab_lt (φ (ψ k))).trans_eq hk
    have ha_left : Tendsto (fun k ↦ a (φ (ψ k))) atTop (𝓝[<] c) :=
      tendsto_nhdsWithin_iff.mpr ⟨hφ_lim.comp hψ.tendsto_atTop, .of_forall ha_lt⟩
    have hγa : Tendsto (fun k ↦ γ (a (φ (ψ k)))) atTop (𝓝 (Function.leftLim γ c)) :=
      (hγ.tendsto_nhdsLT_leftLim c).comp ha_left
    have hdiff_lim :
        Tendsto (fun k ↦ |γ (b (φ (ψ k))) - γ (a (φ (ψ k)))|) atTop
          (𝓝 |γ c - Function.leftLim γ c|) := by
      have hfun : (fun k ↦ |γ (b (φ (ψ k))) - γ (a (φ (ψ k)))|) =
          fun k ↦ |γ c - γ (a (φ (ψ k)))| := funext fun k ↦ by
        have hk : b (φ (ψ k)) = c := hmem k
        rw [hk]
      rw [hfun]
      exact (tendsto_const_nhds.sub hγa).abs
    have hge_c : ε ≤ |γ c - Function.leftLim γ c| :=
      ge_of_tendsto hdiff_lim (.of_forall fun k ↦ hab_ge (φ (ψ k)))
    have hc_pos : 0 < c := (bot_le : (0 : ℝ≥0) ≤ a (φ (ψ 0))).trans_lt (ha_lt 0)
    have hcJ : c ∈ J := ⟨⟨hc_pos, hc_mem.2⟩, by linarith⟩
    have hcIoc : c ∈ Set.Ioc (a (φ (ψ 0))) (b (φ (ψ 0))) := by
      have h0 : b (φ (ψ 0)) = c := hmem 0
      exact ⟨ha_lt 0, le_of_eq h0.symm⟩
    exact (hab_disj (φ (ψ 0))).notMem_of_mem_left hcIoc hcJ
  · obtain ⟨ψ, hψ, hmem⟩ := inf_subseq hS₂
    have hb_lt (k : ℕ) : b (φ (ψ k)) < c := hmem k
    have ha_lt (k : ℕ) : a (φ (ψ k)) < c := (hab_lt (φ (ψ k))).trans (hb_lt k)
    have ha_left : Tendsto (fun k ↦ a (φ (ψ k))) atTop (𝓝[<] c) :=
      tendsto_nhdsWithin_iff.mpr ⟨hφ_lim.comp hψ.tendsto_atTop, .of_forall ha_lt⟩
    have hb_left : Tendsto (fun k ↦ b (φ (ψ k))) atTop (𝓝[<] c) :=
      tendsto_nhdsWithin_iff.mpr ⟨hb_lim.comp hψ.tendsto_atTop, .of_forall hb_lt⟩
    have hdiff0 : Tendsto (fun k ↦ |γ (b (φ (ψ k))) - γ (a (φ (ψ k)))|) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, abs_zero] using
        (((hγ.tendsto_nhdsLT_leftLim c).comp hb_left).sub
          ((hγ.tendsto_nhdsLT_leftLim c).comp ha_left)).abs
    have hge0 : ε ≤ 0 := ge_of_tendsto hdiff0 (.of_forall fun k ↦ hab_ge (φ (ψ k)))
    linarith
  · obtain ⟨ψ, hψ, hmem⟩ := inf_subseq hS₃
    have ha_gt (k : ℕ) : c < a (φ (ψ k)) := hmem k
    have hb_gt (k : ℕ) : c < b (φ (ψ k)) := (ha_gt k).trans (hab_lt (φ (ψ k)))
    have ha_right : Tendsto (fun k ↦ a (φ (ψ k))) atTop (𝓝[>] c) :=
      tendsto_nhdsWithin_iff.mpr ⟨hφ_lim.comp hψ.tendsto_atTop, .of_forall ha_gt⟩
    have hb_right : Tendsto (fun k ↦ b (φ (ψ k))) atTop (𝓝[>] c) :=
      tendsto_nhdsWithin_iff.mpr ⟨hb_lim.comp hψ.tendsto_atTop, .of_forall hb_gt⟩
    have hdiff0 : Tendsto (fun k ↦ |γ (b (φ (ψ k))) - γ (a (φ (ψ k)))|) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, abs_zero] using
        (((hγ.isRightContinuous c).tendsto.comp hb_right).sub
          ((hγ.isRightContinuous c).tendsto.comp ha_right)).abs
    have hge0 : ε ≤ 0 := ge_of_tendsto hdiff0 (.of_forall fun k ↦ hab_ge (φ (ψ k)))
    linarith
  · obtain ⟨ψ, hψ, hmem⟩ := inf_subseq hS₄
    have hb_gt (k : ℕ) : c < b (φ (ψ k)) := by
      have hk : a (φ (ψ k)) = c := hmem k
      rw [← hk]; exact hab_lt (φ (ψ k))
    have hb_right : Tendsto (fun k ↦ b (φ (ψ k))) atTop (𝓝[>] c) :=
      tendsto_nhdsWithin_iff.mpr ⟨hb_lim.comp hψ.tendsto_atTop, .of_forall hb_gt⟩
    have hdiff0 : Tendsto (fun k ↦ |γ (b (φ (ψ k))) - γ (a (φ (ψ k)))|) atTop (𝓝 0) := by
      have hfun : (fun k ↦ |γ (b (φ (ψ k))) - γ (a (φ (ψ k)))|) =
          fun k ↦ |γ (b (φ (ψ k))) - γ c| := funext fun k ↦ by
        have hk : a (φ (ψ k)) = c := hmem k
        rw [hk]
      rw [hfun]
      have h1 := ((hγ.isRightContinuous c).tendsto.comp hb_right).sub
        (tendsto_const_nhds (x := γ c))
      simpa only [Function.comp_apply, sub_self, abs_zero] using h1.abs
    have hge0 : ε ≤ 0 := ge_of_tendsto hdiff0 (.of_forall fun k ↦ hab_ge (φ (ψ k)))
    linarith
  · obtain ⟨ψ, hψ, hmem⟩ := inf_subseq hS₅
    have ha_lt (k : ℕ) : a (φ (ψ k)) < c := (hmem k).1
    have hb_gt (k : ℕ) : c < b (φ (ψ k)) := (hmem k).2
    have ha_left : Tendsto (fun k ↦ a (φ (ψ k))) atTop (𝓝[<] c) :=
      tendsto_nhdsWithin_iff.mpr ⟨hφ_lim.comp hψ.tendsto_atTop, .of_forall ha_lt⟩
    have hb_right : Tendsto (fun k ↦ b (φ (ψ k))) atTop (𝓝[>] c) :=
      tendsto_nhdsWithin_iff.mpr ⟨hb_lim.comp hψ.tendsto_atTop, .of_forall hb_gt⟩
    have hdiff_lim :
        Tendsto (fun k ↦ |γ (b (φ (ψ k))) - γ (a (φ (ψ k)))|) atTop
          (𝓝 |γ c - Function.leftLim γ c|) :=
      (((hγ.isRightContinuous c).tendsto.comp hb_right).sub
        ((hγ.tendsto_nhdsLT_leftLim c).comp ha_left)).abs
    have hge_c : ε ≤ |γ c - Function.leftLim γ c| :=
      ge_of_tendsto hdiff_lim (.of_forall fun k ↦ hab_ge (φ (ψ k)))
    have hc_pos : 0 < c := (bot_le : (0 : ℝ≥0) ≤ a (φ (ψ 0))).trans_lt (ha_lt 0)
    have hcJ : c ∈ J := ⟨⟨hc_pos, hc_mem.2⟩, by linarith⟩
    have hcIoc : c ∈ Set.Ioc (a (φ (ψ 0))) (b (φ (ψ 0))) := ⟨ha_lt 0, (hb_gt 0).le⟩
    exact (hab_disj (φ (ψ 0))).notMem_of_mem_left hcIoc hcJ

private lemma exists_dyadic_cell {t : ℝ≥0} (_ht : 0 < t) (n : ℕ) {s : ℝ≥0}
    (hs0 : 0 < s) (hst : s ≤ t) :
    ∃ k : ℕ, k < 2 ^ n ∧ (k : ℝ≥0) * (t / 2 ^ n) < s ∧ s ≤ (↑(k + 1) : ℝ≥0) * (t / 2 ^ n) := by
  let h : ℝ≥0 := t / 2 ^ n
  have hcov : ∃ k : ℕ, s ≤ (↑(k + 1) : ℝ≥0) * h := by
    refine ⟨2 ^ n - 1, ?_⟩
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    rw [Nat.sub_add_cancel hpow, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
    exact hst
  let k : ℕ := Nat.find hcov
  have hk_le : s ≤ (↑(k + 1) : ℝ≥0) * h := Nat.find_spec hcov
  have hk_lt_pow : k < 2 ^ n := by
    have hle := Nat.find_min' hcov (m := 2 ^ n - 1) (by
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [Nat.sub_add_cancel hpow, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
      exact hst)
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    omega
  have hk_gt : (k : ℝ≥0) * h < s := by
    cases hk : Nat.find hcov with
    | zero =>
      simp only [k, hk, Nat.cast_zero, zero_mul]
      exact hs0
    | succ m =>
      have hlt_find : m < Nat.find hcov := by omega
      have hmin := Nat.find_min hcov hlt_find
      have hlt := lt_of_not_ge hmin
      simpa [k, hk] using hlt
  exact ⟨k, hk_lt_pow, hk_gt, hk_le⟩

private lemma tendsto_dyadicSum_of_isCadlag {γ : ℝ≥0 → ℝ} (hγ : IsCadlag γ)
    {t : ℝ≥0} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_zero : ∀ x, |x| < ε → g x = 0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (2 ^ n),
      g (γ ((↑(k + 1) : ℝ≥0) * (t / 2 ^ n)) - γ ((k : ℝ≥0) * (t / 2 ^ n))))
      atTop (𝓝 (∑' s : {s : ℝ≥0 // 0 < s ∧ s ≤ t ∧ γ s ≠ Function.leftLim γ s},
        g (γ s.1 - Function.leftLim γ s.1))) := by
  classical
  let J : Set ℝ≥0 := {s ∈ Set.Ioc 0 t | ε / 2 ≤ |γ s - Function.leftLim γ s|}
  have hJ_fin : J.Finite := by
    have h := finite_jump_ge_of_isCadlag hγ t (half_pos hε)
    refine h.subset fun s ⟨hs, hge⟩ ↦ ⟨⟨bot_le, hs.2⟩, ?_⟩
    simpa [Real.dist_eq] using hge
  let Jf : Finset ℝ≥0 := hJ_fin.toFinset
  have hsum_tsum :
      (∑' s : {s : ℝ≥0 // 0 < s ∧ s ≤ t ∧ γ s ≠ Function.leftLim γ s},
        g (γ s.1 - Function.leftLim γ s.1)) =
      ∑ s ∈ Jf, g (γ s - Function.leftLim γ s) := by
    let Jsub : Set {s : ℝ≥0 // 0 < s ∧ s ≤ t ∧ γ s ≠ Function.leftLim γ s} :=
      Subtype.val ⁻¹' J
    have hJsub_fin : Jsub.Finite := hJ_fin.preimage Subtype.coe_injective.injOn
    rw [tsum_eq_sum (s := hJsub_fin.toFinset) fun s hs ↦ by
      by_contra hne
      have hge : ε ≤ |γ s.1 - Function.leftLim γ s.1| := by
        by_contra! hlt
        exact hne (hg_zero _ hlt)
      exact hs (hJsub_fin.mem_toFinset.mpr ⟨⟨s.2.1, s.2.2.1⟩, by linarith⟩)]
    refine Finset.sum_bij (fun s _ ↦ s.1) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
    · exact hJ_fin.mem_toFinset.mpr (hJsub_fin.mem_toFinset.mp hs)
    · obtain ⟨hsIoc, hge⟩ := hJ_fin.mem_toFinset.mp hs
      have hne : γ s ≠ Function.leftLim γ s := sub_ne_zero.mp fun h0 ↦ by
        rw [h0, abs_zero] at hge; linarith
      exact ⟨⟨s, hsIoc.1, hsIoc.2, hne⟩, hJsub_fin.mem_toFinset.mpr ⟨hsIoc, hge⟩, rfl⟩
  rw [hsum_tsum]
  obtain ⟨δ₀, hδ₀, hosc⟩ := isCadlag_uniform_small_oscillation hγ hε
  let pairs := (Jf ×ˢ Jf).filter fun p : ℝ≥0 × ℝ≥0 ↦ p.1 ≠ p.2
  have hδ₁ : ∃ δ₁ > 0, ∀ s₁ ∈ Jf, ∀ s₂ ∈ Jf, s₁ ≠ s₂ → δ₁ ≤ |(s₁ : ℝ) - s₂| := by
    by_cases hp : pairs.Nonempty
    · obtain ⟨p₀, hp₀, hp₀_min⟩ := pairs.exists_min_image (fun p ↦ |(p.1 : ℝ) - p.2|) hp
      refine ⟨|(p₀.1 : ℝ) - p₀.2|, abs_pos.mpr ?_, fun s₁ hs₁ s₂ hs₂ hne ↦ ?_⟩
      · have hne0 := (Finset.mem_filter.mp hp₀).2
        exact sub_ne_zero.mpr (NNReal.coe_injective.ne hne0)
      · exact hp₀_min (s₁, s₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₁, hs₂⟩, hne⟩)
    · refine ⟨1, zero_lt_one, fun s₁ hs₁ s₂ hs₂ hne ↦ ?_⟩
      exact False.elim (hp ⟨(s₁, s₂), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hs₁, hs₂⟩, hne⟩⟩)
  obtain ⟨δ₁, hδ₁, hsep⟩ := hδ₁
  have hN : ∃ N : ℕ, (t : ℝ) / 2 ^ N < min δ₀ δ₁ := by
    have hlim : Tendsto (fun n : ℕ ↦ (t : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)))
    exact (hlim.eventually (gt_mem_nhds (lt_min hδ₀ hδ₁))).exists
  obtain ⟨N, hN_lt⟩ := hN
  have hstep_lt {n : ℕ} (hn : N ≤ n) : (t : ℝ) / 2 ^ n < min δ₀ δ₁ := by
    refine lt_of_le_of_lt ?_ hN_lt
    exact div_le_div_of_nonneg_left (NNReal.coe_nonneg t) (by positivity)
      (pow_le_pow_right₀ one_le_two hn)
  let kCell (n : ℕ) (s : ℝ≥0) : ℕ :=
    if hs : 0 < s ∧ s ≤ t then Nat.find (exists_dyadic_cell ht n hs.1 hs.2) else 0
  have hkCell_spec (n : ℕ) {s : ℝ≥0} (hs : s ∈ Jf) :
      kCell n s < 2 ^ n ∧ (kCell n s : ℝ≥0) * (t / 2 ^ n) < s ∧
        s ≤ (↑(kCell n s + 1) : ℝ≥0) * (t / 2 ^ n) := by
    have hsJ := (hJ_fin.mem_toFinset.mp hs).1
    have hcov := exists_dyadic_cell ht n hsJ.1 hsJ.2
    have hlt_pow : Nat.find hcov < 2 ^ n := (Nat.find_spec hcov).1
    have hlt : (Nat.find hcov : ℝ≥0) * (t / 2 ^ n) < s := (Nat.find_spec hcov).2.1
    have hle : s ≤ (↑(Nat.find hcov + 1) : ℝ≥0) * (t / 2 ^ n) := (Nat.find_spec hcov).2.2
    have hcell : kCell n s = Nat.find hcov := by
      dsimp [kCell]
      split_ifs with hneg
      · rfl
      · exact absurd hsJ hneg
    rw [hcell]
    exact ⟨hlt_pow, hlt, hle⟩
  have hterm_lim (s : ℝ≥0) (hs : s ∈ Jf) :
      Tendsto (fun n : ℕ ↦
        g (γ ((↑(kCell n s + 1) : ℝ≥0) * (t / 2 ^ n)) -
          γ ((kCell n s : ℝ≥0) * (t / 2 ^ n))))
        atTop (𝓝 (g (γ s - Function.leftLim γ s))) := by
    have hstep0 : Tendsto (fun n : ℕ ↦ (t : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)))
    have hleft_tend : Tendsto (fun n : ℕ ↦ (kCell n s : ℝ≥0) * (t / 2 ^ n)) atTop (𝓝[<] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_, .of_forall fun n ↦ ?_⟩
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [sub_zero] using tendsto_const_nhds.sub hstep0) tendsto_const_nhds
          (fun n ↦ ?_) (fun n ↦ NNReal.coe_le_coe.mpr (hkCell_spec n hs).2.1.le)
        have h1 := NNReal.coe_le_coe.mpr (hkCell_spec n hs).2.2
        push_cast at h1 ⊢
        linarith
      · exact (hkCell_spec n hs).2.1
    have hright_tend :
        Tendsto (fun n : ℕ ↦ (↑(kCell n s + 1) : ℝ≥0) * (t / 2 ^ n)) atTop (𝓝[≥] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_, .of_forall fun n ↦ ?_⟩
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [add_zero] using tendsto_const_nhds.add hstep0)
          (fun n ↦ NNReal.coe_le_coe.mpr (hkCell_spec n hs).2.2) (fun n ↦ ?_)
        have h1 := NNReal.coe_le_coe.mpr (hkCell_spec n hs).2.1.le
        push_cast at h1 ⊢
        linarith
      · exact (hkCell_spec n hs).2.2
    have hγ_left : Tendsto (fun n : ℕ ↦ γ ((kCell n s : ℝ≥0) * (t / 2 ^ n))) atTop
        (𝓝 (Function.leftLim γ s)) := (hγ.tendsto_nhdsLT_leftLim s).comp hleft_tend
    have hγ_right : Tendsto (fun n : ℕ ↦ γ ((↑(kCell n s + 1) : ℝ≥0) * (t / 2 ^ n))) atTop
        (𝓝 (γ s)) :=
      (continuousWithinAt_Ioi_iff_Ici.mp (hγ.isRightContinuous s)).tendsto.comp hright_tend
    exact (hg_cont.tendsto _).comp (hγ_right.sub hγ_left)
  have hsum_lim :
      Tendsto (fun n : ℕ ↦ ∑ s ∈ Jf,
        g (γ ((↑(kCell n s + 1) : ℝ≥0) * (t / 2 ^ n)) -
          γ ((kCell n s : ℝ≥0) * (t / 2 ^ n))))
        atTop (𝓝 (∑ s ∈ Jf, g (γ s - Function.leftLim γ s))) := by
    suffices ∀ (S : Finset ℝ≥0), (∀ s ∈ S, s ∈ Jf) →
        Tendsto (fun n : ℕ ↦ ∑ s ∈ S,
          g (γ ((↑(kCell n s + 1) : ℝ≥0) * (t / 2 ^ n)) -
            γ ((kCell n s : ℝ≥0) * (t / 2 ^ n))))
          atTop (𝓝 (∑ s ∈ S, g (γ s - Function.leftLim γ s))) from
      this Jf fun _ hs ↦ hs
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | @insert a S ha ih =>
      intro hsub
      simp only [Finset.sum_insert ha]
      exact (hterm_lim a (hsub a (Finset.mem_insert_self a S))).add
        (ih fun s hs ↦ hsub s (Finset.mem_insert_of_mem hs))
  refine hsum_lim.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hsn_lt := hstep_lt hn
  have hsub_sum :
      ∑ s ∈ Jf,
        g (γ ((↑(kCell n s + 1) : ℝ≥0) * (t / 2 ^ n)) -
          γ ((kCell n s : ℝ≥0) * (t / 2 ^ n))) =
      ∑ k ∈ Jf.image (kCell n),
        g (γ ((↑(k + 1) : ℝ≥0) * (t / 2 ^ n)) - γ ((k : ℝ≥0) * (t / 2 ^ n))) := by
    symm
    refine Finset.sum_image fun s₁ hs₁ s₂ hs₂ heq ↦ ?_
    by_contra hne
    have h1 := hkCell_spec n hs₁
    have h2 := hkCell_spec n hs₂
    rw [heq] at h1
    have hdiff : |(s₁ : ℝ) - s₂| < δ₁ := by
      have ha1 := NNReal.coe_lt_coe.mpr h1.2.1
      have hb1 := NNReal.coe_le_coe.mpr h1.2.2
      have ha2 := NNReal.coe_lt_coe.mpr h2.2.1
      have hb2 := NNReal.coe_le_coe.mpr h2.2.2
      push_cast at ha1 hb1 ha2 hb2
      have hle : |(s₁ : ℝ) - s₂| ≤ (t : ℝ) / 2 ^ n := abs_sub_le_iff.mpr
        ⟨by linarith, by linarith⟩
      exact hle.trans_lt (hsn_lt.trans_le (min_le_right _ _))
    exact (hsep s₁ hs₁ s₂ hs₂ hne).not_gt hdiff
  rw [hsub_sum]
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hkCell_spec n hs).1
  · refine hg_zero _ (hosc _ _ ?_ ?_ ?_ ?_)
    · have hh : (0 : ℝ≥0) < t / 2 ^ n := div_pos ht (by positivity)
      calc (k : ℝ≥0) * (t / 2 ^ n) < (k : ℝ≥0) * (t / 2 ^ n) + (t / 2 ^ n) :=
            lt_add_of_pos_right _ hh
        _ = (↑(k + 1) : ℝ≥0) * (t / 2 ^ n) := by push_cast; ring
    · have hk_le : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      calc ((↑(k + 1) : ℝ≥0) * (t / 2 ^ n))
          ≤ ((2 ^ n : ℕ) : ℝ≥0) * (t / 2 ^ n) := by gcongr
          _ = t := by
            rw [Nat.cast_pow, Nat.cast_ofNat]
            exact mul_div_cancel₀ t (pow_ne_zero n two_ne_zero)
    · have hle : (((↑(k + 1) : ℝ≥0) * (t / 2 ^ n) : ℝ≥0) : ℝ) -
          (((k : ℝ≥0) * (t / 2 ^ n) : ℝ≥0) : ℝ) = (t : ℝ) / 2 ^ n := by
        push_cast; ring
      rw [hle]
      exact hsn_lt.trans_le (min_le_left _ _)
    · refine Set.disjoint_left.mpr fun s hsIoc hsJ ↦ hnot ?_
      have hsJf : s ∈ Jf := hJ_fin.mem_toFinset.mpr hsJ
      refine Finset.mem_image.mpr ⟨s, hsJf, ?_⟩
      have hspec := hkCell_spec n hsJf
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle1 : (↑(kCell n s + 1) : ℝ≥0) * (t / 2 ^ n) ≤ (k : ℝ≥0) * (t / 2 ^ n) := by
          gcongr
          exact Nat.succ_le_of_lt hlt
        exact (hsIoc.1.trans_le (hspec.2.2.trans hle1)).false
      · have hle2 : (↑(k + 1) : ℝ≥0) * (t / 2 ^ n) ≤ (kCell n s : ℝ≥0) * (t / 2 ^ n) := by
          gcongr
          exact Nat.succ_le_of_lt hgt
        exact (hspec.2.1.trans_le (hsIoc.2.trans hle2)).false

private lemma measurable_jumpIntegralENN_jumpMeasure_continuous {ℱ : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω)) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_zero : ∀ x, |x| < ε → g x = 0) :
    Measurable[ℱ t] (fun ω ↦
      jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) Set.univ
        (fun x ↦ ENNReal.ofReal (g x)) ω) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · have hzero : (fun ω ↦ jumpIntegralENN (jumpMeasure M) (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0))
        Set.univ (fun x ↦ ENNReal.ofReal (g x)) ω) = fun _ ↦ 0 := by
      ext ω
      rw [jumpIntegralENN_jumpMeasure M _ MeasurableSet.univ, tsum_eq_sum (s := ∅),
        Finset.sum_empty]
      intro s _
      rw [ite_eq_right]
      rintro ⟨hle, _⟩
      exact (s.2.1.trans_le (WithTop.coe_le_coe.mp hle)).false
    rw [hzero]
    exact measurable_const
  · let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (2 ^ n),
      g (M ((↑(k + 1) : ℝ≥0) * (t / 2 ^ n)) ω - M ((k : ℝ≥0) * (t / 2 ^ n)) ω)
    have hS_meas (n : ℕ) : Measurable[ℱ t] (S n) := by
      refine Finset.measurable_sum _ fun k hk ↦ ?_
      have hk_le : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have ht1 : ((↑(k + 1) : ℝ≥0) * (t / 2 ^ n)) ≤ t := by
        calc ((↑(k + 1) : ℝ≥0) * (t / 2 ^ n))
            ≤ ((2 ^ n : ℕ) : ℝ≥0) * (t / 2 ^ n) := by gcongr
            _ = t := by
              rw [Nat.cast_pow, Nat.cast_ofNat]
              exact mul_div_cancel₀ t (pow_ne_zero n two_ne_zero)
      have ht0 : ((k : ℝ≥0) * (t / 2 ^ n)) ≤ t :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) bot_le).trans ht1
      exact hg_cont.measurable.comp
        (((hM_adp _).measurable.mono (ℱ.mono ht1) le_rfl).sub
          ((hM_adp _).measurable.mono (ℱ.mono ht0) le_rfl))
    have hS_lim (ω : Ω) :
        Tendsto (fun n ↦ ENNReal.ofReal (S n ω)) atTop
          (𝓝 (jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) Set.univ
            (fun x ↦ ENNReal.ofReal (g x)) ω)) := by
      have hlim := tendsto_dyadicSum_of_isCadlag (hM_cad ω) ht hε hg_cont hg_zero
      have htsum_eq :
          (∑' s : {s : ℝ≥0 // 0 < s ∧ s ≤ t ∧ M s ω ≠ Function.leftLim (fun u ↦ M u ω) s},
            g (M s.1 ω - Function.leftLim (fun u ↦ M u ω) s.1)) =
          (jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) Set.univ
            (fun x ↦ ENNReal.ofReal (g x)) ω).toReal := by
        let Jf_set : Set ℝ≥0 := {s ∈ Set.Ioc 0 t | ε / 2 ≤ |jumpProcess M s ω|}
        have hJf_fin : Jf_set.Finite := by
          refine (finite_jumpProcess_dist_ge_of_isCadlag (hM_cad ω) t (half_pos hε)).subset
            fun s ⟨hs, hge⟩ ↦ ⟨⟨bot_le, hs.2⟩, ?_⟩
          simpa [Real.dist_eq] using hge
        have h1 :
            (∑' s : {s : ℝ≥0 // 0 < s ∧ s ≤ t ∧ M s ω ≠ Function.leftLim (fun u ↦ M u ω) s},
              g (M s.1 ω - Function.leftLim (fun u ↦ M u ω) s.1)) =
            ∑ s ∈ hJf_fin.toFinset, g (jumpProcess M s ω) := by
          let J1 : Set {s : ℝ≥0 // 0 < s ∧ s ≤ t ∧ M s ω ≠ Function.leftLim (fun u ↦ M u ω) s} :=
            Subtype.val ⁻¹' Jf_set
          have hJ1 : J1.Finite := hJf_fin.preimage Subtype.coe_injective.injOn
          rw [tsum_eq_sum (s := hJ1.toFinset) fun s hs ↦ by
            by_contra hne
            have hge : ε ≤ |M s.1 ω - Function.leftLim (fun u ↦ M u ω) s.1| := by
              by_contra! hlt; exact hne (hg_zero _ hlt)
            exact hs (hJ1.mem_toFinset.mpr ⟨⟨s.2.1, s.2.2.1⟩, by
              simpa [jumpProcess_apply] using (by linarith : ε / 2 ≤ _)⟩)]
          refine Finset.sum_bij (fun s _ ↦ s.1)
            (fun s hs ↦ hJf_fin.mem_toFinset.mpr (hJ1.mem_toFinset.mp hs))
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun s hs ↦ ?_) (fun s _ ↦ by
              simp [jumpProcess_apply])
          obtain ⟨hsIoc, hge⟩ := hJf_fin.mem_toFinset.mp hs
          have hne : M s ω ≠ Function.leftLim (fun u ↦ M u ω) s := sub_ne_zero.mp fun h0 ↦ by
            rw [jumpProcess_apply, leftLimProcess_apply, h0, abs_zero] at hge; linarith
          exact ⟨⟨s, hsIoc.1, hsIoc.2, hne⟩, hJ1.mem_toFinset.mpr ⟨hsIoc, hge⟩, rfl⟩
        have h2 :
            jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) Set.univ
              (fun x ↦ ENNReal.ofReal (g x)) ω =
            ∑ s ∈ hJf_fin.toFinset, ENNReal.ofReal (g (jumpProcess M s ω)) := by
          rw [jumpIntegralENN_jumpMeasure M _ MeasurableSet.univ]
          let J2 : Set {s : ℝ≥0 // 0 < s ∧ jumpProcess M s ω ≠ 0} := Subtype.val ⁻¹' Jf_set
          have hJ2 : J2.Finite := hJf_fin.preimage Subtype.coe_injective.injOn
          rw [tsum_eq_sum (s := hJ2.toFinset) fun s hs ↦ by
            by_contra hne
            by_cases hcond : (s.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
                jumpProcess M s.1 ω ∈ Set.univ
            · rw [ite_eq_left hcond] at hne
              have hpos : 0 < g (jumpProcess M s.1 ω) := by
                by_contra! hle
                exact hne (ENNReal.ofReal_of_nonpos hle)
              have hge : ε ≤ |jumpProcess M s.1 ω| := by
                by_contra! hlt
                rw [hg_zero _ hlt] at hpos
                exact hpos.false
              exact hs (hJ2.mem_toFinset.mpr
                ⟨⟨s.2.1, WithTop.coe_le_coe.mp hcond.1⟩, by linarith⟩)
            · rw [ite_eq_right hcond] at hne
              exact hne rfl]
          refine Finset.sum_bij (fun s _ ↦ s.1)
            (fun s hs ↦ hJf_fin.mem_toFinset.mpr (hJ2.mem_toFinset.mp hs))
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
          · obtain ⟨hsIoc, hge⟩ := hJf_fin.mem_toFinset.mp hs
            have hne : jumpProcess M s ω ≠ 0 := fun h0 ↦ by
              rw [h0, abs_zero] at hge; linarith
            exact ⟨⟨s, hsIoc.1, hne⟩, hJ2.mem_toFinset.mpr ⟨hsIoc, hge⟩, rfl⟩
          · obtain ⟨hsIoc, _⟩ := hJ2.mem_toFinset.mp hs
            have hcond : (s.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
                jumpProcess M s.1 ω ∈ Set.univ :=
              ⟨WithTop.coe_le_coe.mpr hsIoc.2, mem_univ _⟩
            exact ite_eq_left hcond
        rw [h1, h2, ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hg_nn _),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ ↦ hg_nn _)]
      have hfin : jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) Set.univ
          (fun x ↦ ENNReal.ofReal (g x)) ω ≠ ⊤ := by
        rw [jumpIntegralENN_jumpMeasure M _ MeasurableSet.univ]
        let J2 : Set {s : ℝ≥0 // 0 < s ∧ jumpProcess M s ω ≠ 0} :=
          Subtype.val ⁻¹' {s ∈ Set.Ioc 0 t | ε / 2 ≤ |jumpProcess M s ω|}
        have hJ2 : J2.Finite :=
          (finite_jumpProcess_dist_ge_of_isCadlag (hM_cad ω) t (half_pos hε)).preimage
            Subtype.coe_injective.injOn |>.subset fun s ⟨hs, hge⟩ ↦
              ⟨⟨bot_le, hs.2⟩, by simpa [Real.dist_eq] using hge⟩
        rw [tsum_eq_sum (s := hJ2.toFinset) fun s hs ↦ by
          by_contra hne
          by_cases hcond : (s.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
              jumpProcess M s.1 ω ∈ Set.univ
          · rw [ite_eq_left hcond] at hne
            have hpos : 0 < g (jumpProcess M s.1 ω) := by
              by_contra! hle; exact hne (ENNReal.ofReal_of_nonpos hle)
            have hge : ε ≤ |jumpProcess M s.1 ω| := by
              by_contra! hlt; rw [hg_zero _ hlt] at hpos; exact hpos.false
            exact hs (hJ2.mem_toFinset.mpr
              ⟨⟨s.2.1, WithTop.coe_le_coe.mp hcond.1⟩, by linarith⟩)
          · rw [ite_eq_right hcond] at hne
            exact hne rfl]
        exact (ENNReal.sum_lt_top.mpr fun s _ ↦ by
          by_cases hcond : (s.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
              jumpProcess M s.1 ω ∈ Set.univ
          · rw [ite_eq_left hcond]; exact ENNReal.ofReal_lt_top
          · rw [ite_eq_right hcond]; exact ENNReal.zero_lt_top).ne
      have h_ofReal := ENNReal.tendsto_ofReal hlim
      rw [htsum_eq, ENNReal.ofReal_toReal hfin] at h_ofReal
      exact h_ofReal
    exact @measurable_of_tendsto_metrizable _ _ (ℱ t) _ _ _ _ _ _
      (fun n ↦ ENNReal.continuous_ofReal.measurable.comp (hS_meas n)) (tendsto_pi_nhds.mpr hS_lim)

private lemma measurable_jumpMeasure_open_eps {ℱ : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω)) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    {U : Set ℝ} (hU : IsOpen U) :
    Measurable[ℱ t] (fun ω ↦
      jumpMeasure M ω (Set.Ioc 0 t ×ˢ (U ∩ {x : ℝ | ε < |x|}))) := by
  let V : Set ℝ := U ∩ {x : ℝ | ε < |x|}
  have hV_open : IsOpen V := hU.inter (isOpen_lt continuous_const continuous_abs)
  have hVc_ne : Vᶜ.Nonempty := ⟨0, fun hmem ↦ by
    have hlt : ε < |(0 : ℝ)| := hmem.2
    rw [abs_zero] at hlt
    exact hε.not_gt hlt⟩
  let g : ℕ → ℝ → ℝ := fun m x ↦ min 1 ((m + 1 : ℝ) * Metric.infDist x Vᶜ)
  have hg_cont (m : ℕ) : Continuous (g m) :=
    continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Vᶜ))
  have hg_nn (m : ℕ) (x : ℝ) : 0 ≤ g m x :=
    le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
  have hg_zero (m : ℕ) (x : ℝ) (hx : |x| < ε) : g m x = 0 := by
    have hxVc : x ∈ Vᶜ := fun hmem ↦ (hx.trans hmem.2).false
    simp [g, Metric.infDist_zero_of_mem hxVc]
  have hg_mono : Monotone (fun m x ↦ ENNReal.ofReal (g m x)) := fun m n hmn x ↦ by
    refine ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
      Metric.infDist_nonneg
  have hg_sup (x : ℝ) :
      (⨆ m : ℕ, ENNReal.ofReal (g m x)) = V.indicator (1 : ℝ → ℝ≥0∞) x := by
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hd_pos : 0 < Metric.infDist x Vᶜ :=
        (hV_open.isClosed_compl.notMem_iff_infDist_pos hVc_ne).mp (not_not.mpr hx)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / Metric.infDist x Vᶜ)
      refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_one.mpr (min_le_left _ _)) ?_
      refine le_iSup_of_le m ?_
      have h1 : 1 ≤ (m + 1 : ℝ) * Metric.infDist x Vᶜ := by
        have := (div_lt_iff₀ hd_pos).mp hm
        nlinarith
      simp [g, min_eq_left h1]
    · rw [Set.indicator_of_notMem hx]
      have h0 (m : ℕ) : g m x = 0 := by
        simp [g, Metric.infDist_zero_of_mem (mem_compl hx)]
      simp [h0]
  have hmeas_m (m : ℕ) :
      Measurable[ℱ t] (fun ω ↦
        jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) Set.univ
          (fun x ↦ ENNReal.ofReal (g m x)) ω) :=
    measurable_jumpIntegralENN_jumpMeasure_continuous hM_adp hM_cad t hε
      (hg_cont m) (hg_nn m) (hg_zero m)
  have heq : (fun ω ↦ jumpMeasure M ω (Set.Ioc 0 t ×ˢ V)) =
      fun ω ↦ ⨆ m : ℕ, jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) Set.univ
        (fun x ↦ ENNReal.ofReal (g m x)) ω := by
    ext ω
    have hS : MeasurableSet (Set.Ioc 0 t ×ˢ V) :=
      measurableSet_Ioc.prod hV_open.measurableSet
    have hSu : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set ℝ)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have hslice : {p : ℝ≥0 × ℝ | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
        p.2 ∈ (Set.univ : Set ℝ)} = Set.Ioc 0 t ×ˢ Set.univ := by
      ext p
      simp only [mem_ofPred_eq, mem_prod, mem_Ioc, WithTop.coe_le_coe]
      tauto
    have hcongr (m : ℕ) :
        jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) Set.univ
          (fun x ↦ ENNReal.ofReal (g m x)) ω =
        ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, ENNReal.ofReal (g m p.2) ∂(jumpMeasure M ω) := by
      rw [jumpIntegralENN_def, hslice]
    simp_rw [hcongr]
    have hsup_eq :
        (⨆ m : ℕ, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, ENNReal.ofReal (g m p.2) ∂(jumpMeasure M ω)) =
        ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ,
          (⨆ m : ℕ, ENNReal.ofReal (g m p.2)) ∂(jumpMeasure M ω) :=
      (lintegral_iSup'
        (fun m ↦ ((hg_cont m).measurable.ennreal_ofReal.comp measurable_snd).aemeasurable)
        (.of_forall fun p m n hmn ↦ hg_mono hmn p.2)).symm
    rw [hsup_eq]
    have hsup2 : (fun p : ℝ≥0 × ℝ ↦ ⨆ m : ℕ, ENNReal.ofReal (g m p.2)) =
        fun p ↦ V.indicator (1 : ℝ → ℝ≥0∞) p.2 := funext fun p ↦ hg_sup p.2
    rw [hsup2, ← lintegral_indicator hSu]
    have hind : (Set.Ioc 0 t ×ˢ (Set.univ : Set ℝ)).indicator
          (fun p : ℝ≥0 × ℝ ↦ V.indicator (1 : ℝ → ℝ≥0∞) p.2) =
        (Set.Ioc 0 t ×ˢ V).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) := by
      ext p
      by_cases hp1 : p.1 ∈ Set.Ioc 0 t <;> by_cases hp2 : p.2 ∈ V <;>
        simp [hp1, hp2]
    rw [hind, lintegral_indicator_one hS]
  rw [heq]
  exact Measurable.iSup hmeas_m

private lemma measurable_jumpMeasure_borel_eps {ℱ : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω)) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable[ℱ t] (fun ω ↦
      jumpMeasure M ω (Set.Ioc 0 t ×ˢ (B ∩ {x : ℝ | ε < |x|}))) := by
  let μ_eps : Ω → Measure ℝ := fun ω ↦
    ((jumpMeasure M ω).restrict (Set.Ioc 0 t ×ˢ {x : ℝ | ε < |x|})).map Prod.snd
  have hμ_fin (ω : Ω) : μ_eps ω Set.univ < ⊤ := by
    have hle : Set.Ioc 0 t ×ˢ {x : ℝ | ε < |x|} ⊆ Set.Icc 0 t ×ˢ {x : ℝ | ε ≤ |x|} :=
      Set.prod_mono Set.Ioc_subset_Icc_self fun _ hx ↦ le_of_lt (show ε < |_| from hx)
    calc μ_eps ω Set.univ
        = ((jumpMeasure M ω).restrict (Set.Ioc 0 t ×ˢ {x : ℝ | ε < |x|}))
            (Prod.snd ⁻¹' Set.univ) :=
          Measure.map_apply measurable_snd MeasurableSet.univ
      _ = jumpMeasure M ω (Set.Ioc 0 t ×ˢ {x : ℝ | ε < |x|}) := by
          rw [Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      _ ≤ jumpMeasure M ω (Set.Icc 0 t ×ˢ {x : ℝ | ε ≤ |x|}) := measure_mono hle
      _ < ⊤ := jumpMeasure_Icc_abs_ge_lt_top (hM_cad ω) t hε
  have hμ_eval (ω : Ω) {S : Set ℝ} (hS : MeasurableSet S) :
      μ_eps ω S = jumpMeasure M ω (Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | ε < |x|})) := by
    rw [Measure.map_apply measurable_snd hS,
      Measure.restrict_apply (measurable_snd hS)]
    congr 1
    ext p
    simp only [mem_preimage, mem_inter_iff, mem_prod]
    tauto
  have h_open (U : Set ℝ) (hU : IsOpen U) : Measurable[ℱ t] (fun ω ↦ μ_eps ω U) := by
    simpa only [funext fun ω ↦ hμ_eval ω hU.measurableSet] using
      measurable_jumpMeasure_open_eps hM_adp hM_cad t hε hU
  have h_gen : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom {U : Set ℝ | IsOpen U} := rfl
  have h_pi : IsPiSystem {U : Set ℝ | IsOpen U} := fun U hU V hV _ ↦
    show IsOpen (U ∩ V) from hU.inter hV
  have hmeas_S : Measurable[ℱ t] (fun ω ↦ μ_eps ω B) := by
    induction B, hB using MeasurableSpace.induction_on_inter h_gen h_pi with
    | empty => simp [measurable_const]
    | basic U hU => exact h_open U hU
    | compl S hS ih =>
      have hsub : (fun ω ↦ μ_eps ω Sᶜ) = fun ω ↦ μ_eps ω Set.univ - μ_eps ω S := by
        ext ω
        rw [measure_compl hS (ne_top_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          (hμ_fin ω)))]
      rw [hsub]
      exact (h_open Set.univ isOpen_univ).sub ih
    | iUnion f hdisj hf ih =>
      have hsum : (fun ω ↦ μ_eps ω (⋃ n, f n)) = fun ω ↦ ∑' n, μ_eps ω (f n) := by
        ext ω; exact measure_iUnion hdisj hf
      rw [hsum]
      let : MeasurableSpace Ω := ℱ t
      exact Measurable.tsum ih
  simpa only [funext fun ω ↦ hμ_eval ω hB] using hmeas_S

/-- For an `ℱ`-adapted càdlàg process `M : ℝ≥0 → Ω → ℝ`, any deterministic time `t : ℝ≥0`, any
Borel set `B : Set ℝ`, and any Borel measurable `f : ℝ → ℝ≥0∞`, the stopped cumulative jump integral
`ω ↦ jumpIntegralENN (jumpMeasure M) (fun _ ↦ t) B f ω` is `ℱ t`-measurable. -/
theorem jumpIntegralENN_jumpMeasure_measurable {ℱ : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_cad : ∀ ω, IsCadlag (fun s ↦ M s ω)) (t : ℝ≥0)
    {B : Set ℝ} (hB : MeasurableSet B) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable[ℱ t] (fun ω ↦
      jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) B f ω) := by
  have hset (S : Set ℝ) (hS : MeasurableSet S) :
      Measurable[ℱ t] (fun ω ↦ jumpMeasure M ω (Set.Ioc 0 t ×ˢ S)) := by
    have hunion (ω : Ω) :
        jumpMeasure M ω (Set.Ioc 0 t ×ˢ S) =
          ⨆ k : ℕ, jumpMeasure M ω (Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | (1 : ℝ) / (k + 1) < |x|})) := by
      have h0 : jumpMeasure M ω (Set.Ioc 0 t ×ˢ (S ∩ {0})) = 0 :=
        measure_mono_null (Set.prod_mono (Set.subset_univ _) Set.inter_subset_right)
          (jumpMeasure_apply_univ_prod_singleton_zero M ω)
      have hsplit : Set.Ioc 0 t ×ˢ S =
          (Set.Ioc 0 t ×ˢ (S ∩ {0})) ∪
            ⋃ k : ℕ, (Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | (1 : ℝ) / (k + 1) < |x|})) := by
        ext ⟨s, x⟩
        simp only [mem_prod, mem_Ioc, mem_union, mem_inter_iff, mem_singleton_iff, mem_iUnion,
          mem_ofPred_eq]
        constructor
        · rintro ⟨hs, hx⟩
          by_cases hx0 : x = 0
          · exact Or.inl ⟨hs, hx, hx0⟩
          · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hx0)
            exact Or.inr ⟨k, hs, hx, hk⟩
        · rintro (⟨hs, hx, _⟩ | ⟨k, hs, hx, _⟩) <;> exact ⟨hs, hx⟩
      have hmono : Monotone fun k : ℕ ↦
          Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | (1 : ℝ) / (k + 1) < |x|}) := by
        intro m n hmn p ⟨hp1, hp2, hp3⟩
        have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 1)
        exact ⟨hp1, hp2, hdiv.trans_lt hp3⟩
      calc (jumpMeasure M ω) (Set.Ioc 0 t ×ˢ S)
          = (jumpMeasure M ω) ((⋃ k : ℕ, Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | (1 : ℝ) / (k + 1) < |x|})) ∪
              Set.Ioc 0 t ×ˢ (S ∩ {0})) := by rw [hsplit, Set.union_comm]
        _ = (jumpMeasure M ω)
              (⋃ k : ℕ, Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | (1 : ℝ) / (k + 1) < |x|})) := by
              refine le_antisymm ?_ (measure_mono Set.subset_union_left)
              calc (jumpMeasure M ω)
                    ((⋃ k : ℕ, Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | (1 : ℝ) / (k + 1) < |x|})) ∪
                      Set.Ioc 0 t ×ˢ (S ∩ {0}))
                  ≤ (jumpMeasure M ω)
                      (⋃ k : ℕ, Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | (1 : ℝ) / (k + 1) < |x|})) +
                    (jumpMeasure M ω) (Set.Ioc 0 t ×ˢ (S ∩ {0})) := measure_union_le _ _
                _ = (jumpMeasure M ω)
                      (⋃ k : ℕ, Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | (1 : ℝ) / (k + 1) < |x|})) := by
                    rw [h0, add_zero]
        _ = ⨆ k : ℕ, (jumpMeasure M ω) (Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | (1 : ℝ) / (k + 1) < |x|})) :=
              hmono.measure_iUnion
    have hfun : (fun ω ↦ jumpMeasure M ω (Set.Ioc 0 t ×ˢ S)) =
        fun ω ↦ ⨆ k : ℕ,
          jumpMeasure M ω (Set.Ioc 0 t ×ˢ (S ∩ {x : ℝ | (1 : ℝ) / (k + 1) < |x|})) :=
      funext hunion
    rw [hfun]
    exact Measurable.iSup fun k ↦
      measurable_jumpMeasure_borel_eps hM_adp hM_cad t (by positivity) hS
  have heq : (fun ω ↦ jumpIntegralENN (jumpMeasure M) (fun _ ↦ (t : WithTop ℝ≥0)) B f ω) =
      fun ω ↦ ⨆ n : ℕ, ∑ c ∈ (SimpleFunc.eapprox f n).range,
        c * jumpMeasure M ω (Set.Ioc 0 t ×ˢ (B ∩ (SimpleFunc.eapprox f n) ⁻¹' {c})) := by
    ext ω
    have hslice : {p : ℝ≥0 × ℝ | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
        p.2 ∈ B} = Set.Ioc 0 t ×ˢ B := by
      ext p
      simp only [mem_ofPred_eq, mem_prod, mem_Ioc, WithTop.coe_le_coe]
      tauto
    rw [jumpIntegralENN_def, hslice]
    have h_eapprox : (fun p : ℝ≥0 × ℝ ↦ f p.2) =
        fun p ↦ ⨆ n : ℕ, ((SimpleFunc.eapprox f n : ℝ → ℝ≥0∞) p.2) := by
      ext p; exact (SimpleFunc.iSup_eapprox_apply hf p.2).symm
    have hsup_eq :
        (∫⁻ p in Set.Ioc 0 t ×ˢ B, f p.2 ∂(jumpMeasure M ω)) =
        ⨆ n : ℕ, ∫⁻ p in Set.Ioc 0 t ×ˢ B, (SimpleFunc.eapprox f n) p.2 ∂(jumpMeasure M ω) := by
      rw [h_eapprox]
      exact lintegral_iSup' (fun n ↦ ((SimpleFunc.measurable _).comp measurable_snd).aemeasurable)
        (.of_forall fun p m n hmn ↦ SimpleFunc.monotone_eapprox f hmn p.2)
    rw [hsup_eq]
    refine iSup_congr fun n ↦ ?_
    let s : SimpleFunc (ℝ≥0 × ℝ) ℝ≥0∞ :=
      (SimpleFunc.eapprox f n).comp (Prod.snd : ℝ≥0 × ℝ → ℝ) measurable_snd
    change ∫⁻ p in Set.Ioc 0 t ×ˢ B, s p ∂(jumpMeasure M ω) = _
    rw [s.lintegral_eq_lintegral]
    have hsub_sum :
        (∑ c ∈ s.range, c * (jumpMeasure M ω).restrict (Set.Ioc 0 t ×ˢ B) (s ⁻¹' {c})) =
        ∑ c ∈ (SimpleFunc.eapprox f n).range,
          c * jumpMeasure M ω (Set.Ioc 0 t ×ˢ (B ∩ SimpleFunc.eapprox f n ⁻¹' {c})) := by
      have hrange : s.range ⊆ (SimpleFunc.eapprox f n).range := by
        intro c hc
        obtain ⟨p, rfl⟩ := SimpleFunc.mem_range.mp hc
        exact SimpleFunc.mem_range.mpr ⟨p.2, rfl⟩
      rw [← Finset.sum_subset hrange]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Measure.restrict_apply (s.measurableSet_fiber c)]
        congr 2
        ext p
        simp only [s, SimpleFunc.coe_comp, Function.comp_apply, mem_inter_iff, mem_preimage,
          mem_singleton_iff, mem_prod]
        tauto
      · intro c hc hnot
        obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp hc
        exact False.elim (hnot (SimpleFunc.mem_range.mpr ⟨(0, x), rfl⟩))
    exact hsub_sum
  rw [heq]
  refine Measurable.iSup fun n ↦ ?_
  refine Finset.measurable_sum _ fun c _ ↦ ?_
  exact (hset _ (hB.inter ((SimpleFunc.eapprox f n).measurableSet_fiber c))).const_mul c

end JumpMeasureMeasurability

end PaperLib.ProbabilityTheory
