module

public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import PaperLib.Probability.StochasticControl.FundamentalMatrix

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Finite-Horizon Linear Itô SDEs: Predictable Processes, Time Shifts, and Uniqueness

This module develops the foundational predictable-$L^2$ and uniqueness theory for finite-horizon
linear Itô stochastic differential equations with Carathéodory matrix drifts, predictable $L^2$
forcing, and delayed controls under standard Lean axioms:

1. **Predictable $L^2$ vector processes and zero-extended time shifts**:
   `ProbabilityTheory.IsPredictableL2ProcessOn` (with algebraic closure, horizon monotonicity,
   bounded Borel matrix action `mulVec_of_bounded`, and fixed-time adaptedness) and
   `ProbabilityTheory.timeShiftZero` (preserving predictability and exact pathwise / $L^2$ energy).
2. **Finite-horizon linear Itô SDEs and pathwise uniqueness**:
   `ProbabilityTheory.IsLinearItoProcessOn`, the stopped global `IsMultiItoProcess` bridge
   (`isMultiItoProcess_min`), initial-value identification (`zero_ae_eq`), explicit Duhamel
   candidate `ProbabilityTheory.linearItoVariation`, and pathwise / fixed-time uniqueness on
   `[0, T]` (`ae_eqOn_Icc_of_isLinearItoProcessOn`, `ae_eq_of_isLinearItoProcessOn`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Predictable $L^2$ Processes, Borel Cutoffs, and Zero-Extended Time Shifts -/

/-- Any filtered Brownian family indexed by a subsingleton type is pairwise cross-orthogonal. -/
theorem isCrossOrthogonalBrownian_subsingleton {Ω ι : Type*} [Subsingleton ι]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P) :
    IsCrossOrthogonalBrownian ℱ W P hW :=
  isCrossOrthogonalBrownian_iff.mpr fun j₁ j₂ hne ↦ False.elim (hne (Subsingleton.elim j₁ j₂))

private lemma ite_left {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma ite_right {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma comap_Ioc_eq_timeMeasure (S : ℝ≥0) :
    Measure.comap ((↑) : ℝ≥0 → ℝ) (volume.restrict (Set.Ioc 0 (S : ℝ))) = timeMeasure S := by
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]

private lemma timeMeasure_eq_nnvolume_restrict_local (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
  rw [timeMeasure_def]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply, TauCeti.nnvolume_apply]

private lemma brownianIntegrable_memLp_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (S : ℝ≥0) :
    MemLp (Function.uncurry H) 2 ((timeMeasure S).prod P) := by
  rw [← comap_Ioc_eq_timeMeasure S]; exact hH.memLp S

private lemma brownianIntegrable_of_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H)
    (hmem : ∀ S : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure S).prod P)) :
    BrownianIntegrable ℱ P H :=
  ⟨hpred, fun S ↦ by simpa only [comap_Ioc_eq_timeMeasure] using hmem S⟩

private lemma continuousOn_stronglyMeasurable_indicator_Icc {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [Zero E] {a b : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Set.Icc a b)) :
    StronglyMeasurable ((Set.Icc a b).indicator g) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [stronglyMeasurable_iff_measurable]
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hg U hU
  by_cases h0 : (0 : E) ∈ U
  · have hpre : (Set.Icc a b).indicator g ⁻¹' U = (V ∩ Set.Icc a b) ∪ (Set.Icc a b)ᶜ := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · have hxeq := Set.ext_iff.mp hV_eq x
        simp only [Set.mem_inter_iff, Set.mem_preimage, hx, and_true] at hxeq
        simp [hx, hxeq]
      · simp [hx, h0]
    rw [hpre]
    exact (hV_open.measurableSet.inter measurableSet_Icc).union measurableSet_Icc.compl
  · have hpre : (Set.Icc a b).indicator g ⁻¹' U = V ∩ Set.Icc a b := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · have hxeq := Set.ext_iff.mp hV_eq x
        simp only [Set.mem_inter_iff, Set.mem_preimage, hx, and_true] at hxeq
        simpa [hx] using hxeq
      · simp [hx, h0]
    rw [hpre]
    exact hV_open.measurableSet.inter measurableSet_Icc

private lemma isStronglyPredictable_ite_le_of_indicator {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [Zero E] (ℱ : Filtration ℝ≥0 mΩ) {T : ℝ≥0} {g : ℝ → E}
    (hg : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator g)) :
    IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if s ≤ T then g (s : ℝ) else 0) := by
  have hm : @Measurable (ℝ≥0 × Ω) ℝ ℱ.predictable _ (fun p ↦ (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (Filtration.measurable_fst_predictable ℱ)
  have heq : (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then g (p.1 : ℝ) else 0) =
      fun p ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator g (p.1 : ℝ) := by
    ext ⟨s, _⟩
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
    by_cases hsT : s ≤ T
    · have hmem : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs0, NNReal.coe_le_coe.mpr hsT⟩
      rw [ite_left hsT, Set.indicator_of_mem hmem]
    · have hnmem : (s : ℝ) ∉ Set.Icc (0 : ℝ) (T : ℝ) := fun h ↦ hsT (NNReal.coe_le_coe.mp h.2)
      rw [ite_right hsT, Set.indicator_of_notMem hnmem]
  change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then g (p.1 : ℝ) else 0)
  rw [heq]
  exact hg.comp_measurable hm

private lemma ae_timeMeasure_of_ae_Icc {T : ℝ≥0} (S : ℝ≥0) {p : ℝ → Prop}
    (hp : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), p u) :
    ∀ᵐ s ∂timeMeasure S, s ≤ T → p (s : ℝ) := by
  rw [ae_iff] at hp ⊢
  rw [Measure.restrict_apply' measurableSet_Icc] at hp
  have hsub : (((↑) : ℝ≥0 → ℝ) '' ({s : ℝ≥0 | ¬(s ≤ T → p (s : ℝ))} ∩ Set.Ioc 0 S)) ⊆
      {u : ℝ | ¬p u} ∩ Set.Icc 0 (T : ℝ) := by
    rintro _ ⟨s, ⟨hs, _⟩, rfl⟩
    push Not at hs
    exact ⟨hs.2, s.coe_nonneg, NNReal.coe_le_coe.mpr hs.1⟩
  rw [timeMeasure_eq_nnvolume_restrict_local, Measure.restrict_apply' measurableSet_Ioc,
    TauCeti.nnvolume_apply]
  exact le_antisymm ((measure_mono hsub).trans (le_of_eq hp)) zero_le

private lemma ae_prod_of_ae_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (ν : Measure β) [SFinite ν] {p : α → Prop} (hp : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ q : α × β ∂(μ.prod ν), p q.1 := by
  let N := toMeasurable μ {a | ¬p a}
  have hN0 : μ N = 0 := by rw [measure_toMeasurable, ← ae_iff]; exact hp
  rw [ae_iff]
  refine measure_mono_null (s := {q : α × β | ¬p q.1}) (t := N ×ˢ Set.univ)
    (fun q hq ↦ ⟨subset_toMeasurable μ _ hq, Set.mem_univ _⟩) ?_
  rw [Measure.prod_prod, hN0, zero_mul]

private lemma measurable_sub_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (h : ℝ≥0) :
    @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) ℱ.predictable ℱ.predictable (fun p ↦ (p.1 - h, p.2)) := by
  let mP : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) mP ℱ.predictable (fun p ↦ (p.1 - h, p.2))
  rw [Filtration.predictable_eq_generateFrom_elementarySets]
  refine @measurable_generateFrom _ _ mP _ _ fun u hu ↦ ?_
  rcases (ℱ.mem_elementarySets_iff).mp hu with ⟨A, hA, rfl⟩ | ⟨s, r, A, hA, rfl⟩
  · have hbot : (⊥ : ℝ≥0) = 0 := rfl
    rw [hbot] at hA ⊢
    have hpre : (fun p : ℝ≥0 × Ω ↦ (p.1 - h, p.2)) ⁻¹' ({0} ×ˢ A) =
        ({(⊥ : ℝ≥0)} ×ˢ A) ∪ (Set.Ioc 0 h ×ˢ A) := by
      rw [hbot]
      ext ⟨t, ω⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, tsub_eq_zero_iff_le,
        Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨hth, hω⟩
        rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht0
        · exact Or.inl ⟨rfl, hω⟩
        · exact Or.inr ⟨⟨ht0, hth⟩, hω⟩
      · rintro (⟨rfl, hω⟩ | ⟨⟨_, hth⟩, hω⟩)
        · exact ⟨zero_le, hω⟩
        · exact ⟨hth, hω⟩
    rw [hpre]
    exact (ℱ.measurableSet_predictable_of_mem_elementarySets
      (ℱ.singleton_bot_prod_mem_elementarySets hA)).union
      (ℱ.measurableSet_predictable_of_mem_elementarySets
        (ℱ.Ioc_prod_mem_elementarySets 0 h hA))
  · have hpre : (fun p : ℝ≥0 × Ω ↦ (p.1 - h, p.2)) ⁻¹' (Set.Ioc s r ×ˢ A) =
        Set.Ioc (s + h) (r + h) ×ˢ A := by
      ext ⟨t, ω⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc]
      exact and_congr_left fun _ ↦
        ⟨fun ⟨hst, htr⟩ ↦ ⟨lt_tsub_iff_right.mp hst, tsub_le_iff_right.mp htr⟩,
          fun ⟨hst, htr⟩ ↦ ⟨lt_tsub_iff_right.mpr hst, tsub_le_iff_right.mpr htr⟩⟩
    rw [hpre]
    exact ℱ.measurableSet_predictable_of_mem_elementarySets
      (ℱ.Ioc_prod_mem_elementarySets (s + h) (r + h) (ℱ.mono le_self_add _ hA))

private lemma measurable_min_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) ℱ.predictable ℱ.predictable (fun p ↦ (min p.1 T, p.2)) := by
  let mP : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) mP ℱ.predictable (fun p ↦ (min p.1 T, p.2))
  rw [Filtration.predictable_eq_generateFrom_elementarySets]
  refine @measurable_generateFrom _ _ mP _ _ fun u hu ↦ ?_
  rcases (ℱ.mem_elementarySets_iff).mp hu with ⟨A, hA, rfl⟩ | ⟨s, r, A, hA, rfl⟩
  · have hbot : (⊥ : ℝ≥0) = 0 := rfl
    rw [hbot] at hA ⊢
    by_cases hT : T = 0
    · subst hT
      have hpre : (fun p : ℝ≥0 × Ω ↦ (min p.1 0, p.2)) ⁻¹' ({0} ×ˢ A) =
          ({(⊥ : ℝ≥0)} ×ˢ A) ∪ ⋃ k : ℕ, Set.Ioc 0 (k : ℝ≥0) ×ˢ A := by
        rw [hbot]
        ext ⟨t, ω⟩
        simp only [_root_.min_zero, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
          true_and, Set.mem_union, Set.mem_iUnion, Set.mem_Ioc]
        constructor
        · intro hω
          rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht0
          · exact Or.inl ⟨rfl, hω⟩
          · obtain ⟨k, hk⟩ := exists_nat_ge t
            exact Or.inr ⟨k, ⟨ht0, hk⟩, hω⟩
        · rintro (⟨_, hω⟩ | ⟨_, ⟨_, hω⟩⟩) <;> exact hω
      rw [hpre]
      exact (ℱ.measurableSet_predictable_of_mem_elementarySets
        (ℱ.singleton_bot_prod_mem_elementarySets hA)).union
        (MeasurableSet.iUnion fun k ↦ ℱ.measurableSet_predictable_of_mem_elementarySets
          (ℱ.Ioc_prod_mem_elementarySets 0 k hA))
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (min p.1 T, p.2)) ⁻¹' ({0} ×ˢ A) = {(⊥ : ℝ≥0)} ×ˢ A := by
        rw [hbot]
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
        refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_min]⟩
        rcases min_cases t T with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm.trans h
        · exact absurd (h1.symm.trans h) hT
      rw [hpre]
      exact ℱ.measurableSet_predictable_of_mem_elementarySets
        (ℱ.singleton_bot_prod_mem_elementarySets hA)
  · by_cases hsT : T ≤ s
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (min p.1 T, p.2)) ⁻¹' (Set.Ioc s r ×ˢ A) = ∅ := by
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 _
        exact not_lt_of_ge ((min_le_right t T).trans hsT) h1.1
      rw [hpre]; exact MeasurableSet.empty
    · rw [not_le] at hsT
      by_cases hTr : T ≤ r
      · have hpre : (fun p : ℝ≥0 × Ω ↦ (min p.1 T, p.2)) ⁻¹' (Set.Ioc s r ×ˢ A) =
            ⋃ k : ℕ, Set.Ioc s (s + (k : ℝ≥0)) ×ˢ A := by
          ext ⟨t, ω⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, lt_min_iff, hsT, and_true,
            Set.mem_iUnion]
          constructor
          · rintro ⟨⟨hst, _⟩, hω⟩
            obtain ⟨k, hk⟩ := exists_nat_ge (t - s)
            exact ⟨k, ⟨hst, tsub_le_iff_left.mp hk⟩, hω⟩
          · rintro ⟨k, ⟨⟨hst, _⟩, hω⟩⟩
            exact ⟨⟨hst, (min_le_right t T).trans hTr⟩, hω⟩
        rw [hpre]
        exact MeasurableSet.iUnion fun k ↦
          ℱ.measurableSet_predictable_of_mem_elementarySets
            (ℱ.Ioc_prod_mem_elementarySets s (s + k) hA)
      · rw [not_le] at hTr
        have hpre : (fun p : ℝ≥0 × Ω ↦ (min p.1 T, p.2)) ⁻¹' (Set.Ioc s r ×ˢ A) =
            Set.Ioc s r ×ˢ A := by
          ext ⟨t, ω⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, lt_min_iff, hsT, and_true,
            min_le_iff]
          refine and_congr_left fun _ ↦ and_congr_right fun _ ↦ ?_
          exact ⟨fun h ↦ h.resolve_right (not_le_of_gt hTr), Or.inl⟩
        rw [hpre]
        exact ℱ.measurableSet_predictable_of_mem_elementarySets
          (ℱ.Ioc_prod_mem_elementarySets s r hA)

section PredictableL2

variable {Ω m n : Type*} {mΩ : MeasurableSpace Ω}

/-- Finite-horizon predictable $L^2$ vector process on $[0, T]$: each coordinate cut off to
$[0, T]$ is `BrownianIntegrable` on `(ℱ, P)`. -/
def IsPredictableL2ProcessOn (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (U : ℝ≥0 → Ω → (m → ℝ)) : Prop :=
  ∀ k : m, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then U t ω k else 0)

/-- Definitional unfolding of `ProbabilityTheory.IsPredictableL2ProcessOn`. -/
theorem isPredictableL2ProcessOn_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (U : ℝ≥0 → Ω → (m → ℝ)) :
    IsPredictableL2ProcessOn ℱ P T U =
      ∀ k : m, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then U t ω k else 0) := by
  rfl

/-- Definitional `↔` characterization of `ProbabilityTheory.IsPredictableL2ProcessOn`. -/
@[simp, grind =]
theorem isPredictableL2ProcessOn_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {U : ℝ≥0 → Ω → (m → ℝ)} :
    IsPredictableL2ProcessOn ℱ P T U ↔
      ∀ k : m, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then U t ω k else 0) := by
  rfl

/-- The zero process belongs to `IsPredictableL2ProcessOn`. -/
theorem IsPredictableL2ProcessOn.zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) : IsPredictableL2ProcessOn ℱ P T (0 : ℝ≥0 → Ω → (m → ℝ)) := by
  intro k
  simp only [Pi.zero_apply, ite_self]
  exact ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩

/-- Addition closure for `IsPredictableL2ProcessOn`. -/
theorem IsPredictableL2ProcessOn.add {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {U V : ℝ≥0 → Ω → (m → ℝ)}
    (hU : IsPredictableL2ProcessOn ℱ P T U) (hV : IsPredictableL2ProcessOn ℱ P T V) :
    IsPredictableL2ProcessOn ℱ P T (fun t ω ↦ U t ω + V t ω) := by
  intro k
  have heq : (fun t ω ↦ if t ≤ T then (U t ω + V t ω) k else 0) =
      fun t ω ↦ (if t ≤ T then U t ω k else 0) + (if t ≤ T then V t ω k else 0) := by
    ext t ω; by_cases ht : t ≤ T <;> simp [ht]
  rw [heq]
  exact (hU k).add (hV k)

/-- Scalar multiplication closure for `IsPredictableL2ProcessOn`. -/
theorem IsPredictableL2ProcessOn.smul {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {U : ℝ≥0 → Ω → (m → ℝ)} (c : ℝ) (hU : IsPredictableL2ProcessOn ℱ P T U) :
    IsPredictableL2ProcessOn ℱ P T (fun t ω ↦ c • U t ω) := by
  intro k
  have heq : (fun t ω ↦ if t ≤ T then (c • U t ω) k else 0) =
      fun t ω ↦ c * (if t ≤ T then U t ω k else 0) := by
    ext t ω; by_cases ht : t ≤ T <;> simp [ht]
  rw [heq]
  exact (hU k).const_mul c

/-- Negation closure for `IsPredictableL2ProcessOn`. -/
theorem IsPredictableL2ProcessOn.neg {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {U : ℝ≥0 → Ω → (m → ℝ)} (hU : IsPredictableL2ProcessOn ℱ P T U) :
    IsPredictableL2ProcessOn ℱ P T (fun t ω ↦ -U t ω) := by
  simpa only [neg_one_smul] using hU.smul (-1)

/-- Subtraction closure for `IsPredictableL2ProcessOn`. -/
theorem IsPredictableL2ProcessOn.sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {U V : ℝ≥0 → Ω → (m → ℝ)}
    (hU : IsPredictableL2ProcessOn ℱ P T U) (hV : IsPredictableL2ProcessOn ℱ P T V) :
    IsPredictableL2ProcessOn ℱ P T (fun t ω ↦ U t ω - V t ω) := by
  simpa only [sub_eq_add_neg] using hU.add hV.neg

/-- Horizon monotonicity for `IsPredictableL2ProcessOn`. -/
theorem IsPredictableL2ProcessOn.mono {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) {U : ℝ≥0 → Ω → (m → ℝ)}
    (hU : IsPredictableL2ProcessOn ℱ P T₂ U) :
    IsPredictableL2ProcessOn ℱ P T₁ U := by
  intro k
  have hpred0 := (hU k).isStronglyPredictable.measurable.isStronglyPredictable_ite_zero
    (P := fun t ↦ t ≤ T₁) measurableSet_Iic
  have heq : (fun t ω ↦ if t ≤ T₁ then U t ω k else 0) =
      fun t ω ↦ if t ≤ T₁ then (if t ≤ T₂ then U t ω k else 0) else 0 := by
    ext t ω
    by_cases ht1 : t ≤ T₁
    · rw [ite_left ht1, ite_left ht1, ite_left (ht1.trans hT)]
    · rw [ite_right ht1, ite_right ht1]
  have hpred : IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T₁ then U t ω k else 0) := by
    rw [heq]; exact hpred0
  refine ⟨hpred, fun S ↦ ((hU k).memLp S).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨t, ω⟩ ↦ ?_)⟩
  dsimp only [Function.uncurry]
  by_cases ht1 : t ≤ T₁
  · rw [ite_left ht1, ite_left (ht1.trans hT)]
  · rw [ite_right ht1, norm_zero]; exact norm_nonneg _

/-- Any deterministic Borel vector function essentially bounded on `[0, T]` defines a predictable
$L^2$ process on `[0, T]` when `P` is a finite measure. -/
theorem isPredictableL2ProcessOn_of_bounded [Fintype m] (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ≥0) {r : ℝ → (m → ℝ)} {Kr : ℝ}
    (hr_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator r))
    (hr_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖r u‖ ≤ Kr) :
    IsPredictableL2ProcessOn ℱ P T (fun t _ ↦ r (t : ℝ)) := by
  intro k
  have hk_ind : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦ r u k) := by
    have heq : ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦ r u k) =
        fun u ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator r u k := by
      ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hu]
    rw [heq]
    exact (continuous_apply k).comp_stronglyMeasurable hr_meas
  have hpred := isStronglyPredictable_ite_le_of_indicator ℱ hk_ind
  refine brownianIntegrable_of_timeMeasure hpred fun S ↦ MemLp.of_bound
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (max Kr 0) ?_
  filter_upwards [ae_prod_of_ae_fst P (ae_timeMeasure_of_ae_Icc S hr_bdd)] with ⟨s, ω⟩ hs
  dsimp only [Function.uncurry]
  by_cases hsT : s ≤ T
  · rw [ite_left hsT]
    exact (norm_le_pi_norm (r (s : ℝ)) k).trans ((hs hsT).trans (le_max_left _ _))
  · rw [ite_right hsT, norm_zero]; exact le_max_right _ _

/-- Action of a deterministic Borel essentially bounded matrix-valued function on a predictable
$L^2$ process on `[0, T]`. -/
theorem IsPredictableL2ProcessOn.mulVec_of_bounded [Fintype m] [Fintype n] [DecidableEq n]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0} {U : ℝ≥0 → Ω → (n → ℝ)}
    (hU : IsPredictableL2ProcessOn ℱ P T U) {B : ℝ → Matrix m n ℝ} {KB : ℝ}
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B))
    (hB_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB) :
    IsPredictableL2ProcessOn ℱ P T (fun t ω ↦ B (t : ℝ) *ᵥ U t ω) := by
  intro i
  have hterm : ∀ j : n, BrownianIntegrable ℱ P
      (fun t ω ↦ if t ≤ T then B (t : ℝ) i j * U t ω j else 0) := fun j ↦ by
    have hij_ind : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦ B u i j) := by
      have hproj : Continuous (fun M : Matrix m n ℝ ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have heq_B : ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦ B u i j) =
          fun u ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator B u i j := by
        ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hu]
      rw [heq_B]
      exact hproj.comp_stronglyMeasurable hB_meas
    have hpred_B := isStronglyPredictable_ite_le_of_indicator ℱ hij_ind
    have hpred : IsStronglyPredictable ℱ
        (fun t ω ↦ if t ≤ T then B (t : ℝ) i j * U t ω j else 0) := by
      have heq : (fun t ω ↦ if t ≤ T then B (t : ℝ) i j * U t ω j else 0) =
          fun t ω ↦ (if t ≤ T then B (t : ℝ) i j else 0) *
            (if t ≤ T then U t ω j else 0) := by
        ext t ω; by_cases ht : t ≤ T <;> simp [ht]
      rw [heq]; exact hpred_B.mul (hU j).isStronglyPredictable
    refine brownianIntegrable_of_timeMeasure hpred fun S ↦ ?_
    refine ((brownianIntegrable_memLp_timeMeasure (hU j) S).const_mul (max KB 0)).mono
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
    filter_upwards [ae_prod_of_ae_fst P (ae_timeMeasure_of_ae_Icc S hB_bdd)] with ⟨s, ω⟩ hs
    dsimp only [Function.uncurry]
    by_cases hsT : s ≤ T
    · rw [ite_left hsT, ite_left hsT, norm_mul, norm_mul,
        Real.norm_of_nonneg (le_max_right KB 0)]
      exact mul_le_mul_of_nonneg_right
        ((Matrix.norm_apply_le_l2_opNorm (B (s : ℝ)) i j).trans ((hs hsT).trans (le_max_left _ _)))
        (norm_nonneg _)
    · rw [ite_right hsT, norm_zero]; exact norm_nonneg _
  have hsum : ∀ s : Finset n, BrownianIntegrable ℱ P
      (fun t ω ↦ ∑ j ∈ s, if t ≤ T then B (t : ℝ) i j * U t ω j else 0) := by
    classical
    refine Finset.induction ?_ fun j s hjs ih ↦ ?_
    · simp only [Finset.sum_empty]; exact ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩
    · simp_rw [Finset.sum_insert hjs]; exact (hterm j).add ih
  have heq : (fun t ω ↦ if t ≤ T then (B (t : ℝ) *ᵥ U t ω) i else 0) =
      fun t ω ↦ ∑ j : n, if t ≤ T then B (t : ℝ) i j * U t ω j else 0 := by
    ext t ω; by_cases ht : t ≤ T <;> simp [ht, Matrix.mulVec, dotProduct]
  rw [heq]
  exact hsum Finset.univ

/-- Every coordinate of `U t` is strongly `ℱ t`-measurable for `t ≤ T`. -/
theorem IsPredictableL2ProcessOn.stronglyMeasurable_eval
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {U : ℝ≥0 → Ω → (m → ℝ)}
    (hU : IsPredictableL2ProcessOn ℱ P T U) {t : ℝ≥0} (ht : t ≤ T) (k : m) :
    StronglyMeasurable[ℱ t] (fun ω ↦ U t ω k) := by
  have h := (hU k).isStronglyPredictable.stronglyAdapted t
  simpa only [ite_left ht] using h

/-- **Zero-extended forward time shift** by delay `h : ℝ≥0`: equals `U (t - h) ω` for `h ≤ t`
and `0` for `t < h`. -/
def timeShiftZero {α : Type*} [Zero α] (h : ℝ≥0) (U : ℝ≥0 → Ω → α) : ℝ≥0 → Ω → α :=
  fun t ω ↦ if h ≤ t then U (t - h) ω else 0

/-- Definitional unfolding of `ProbabilityTheory.timeShiftZero`. -/
theorem timeShiftZero_def {α : Type*} [Zero α] (h : ℝ≥0) (U : ℝ≥0 → Ω → α) :
    timeShiftZero h U = fun t ω ↦ if h ≤ t then U (t - h) ω else 0 := by
  rfl

/-- Pointwise unfolding of `ProbabilityTheory.timeShiftZero`. -/
theorem timeShiftZero_apply {α : Type*} [Zero α] (h : ℝ≥0) (U : ℝ≥0 → Ω → α) (t : ℝ≥0) (ω : Ω) :
    timeShiftZero h U t ω = if h ≤ t then U (t - h) ω else 0 := by
  rfl

/-- Evaluation of `timeShiftZero h U` at times `t ≥ h`. -/
@[simp]
theorem timeShiftZero_of_le {α : Type*} [Zero α] {h t : ℝ≥0} (ht : h ≤ t)
    (U : ℝ≥0 → Ω → α) (ω : Ω) :
    timeShiftZero h U t ω = U (t - h) ω :=
  ite_left ht _ _

/-- Evaluation of `timeShiftZero h U` at times `t < h`. -/
@[simp]
theorem timeShiftZero_of_lt {α : Type*} [Zero α] {h t : ℝ≥0} (ht : t < h)
    (U : ℝ≥0 → Ω → α) (ω : Ω) :
    timeShiftZero h U t ω = 0 :=
  ite_right (not_le_of_gt ht) _ _

/-- Zero delay acts as the identity on `timeShiftZero`. -/
@[simp]
theorem timeShiftZero_zero {α : Type*} [Zero α] (U : ℝ≥0 → Ω → α) :
    timeShiftZero 0 U = U := by
  ext t ω; simp [timeShiftZero]

private lemma map_add_right_nnvolume (h : ℝ≥0) :
    nnvolume.map (fun u : ℝ≥0 ↦ u + h) = nnvolume.restrict (Set.Ici h) := by
  ext s hs
  rw [Measure.map_apply (continuous_add_const h).measurable hs,
    Measure.restrict_apply hs, TauCeti.nnvolume_apply, TauCeti.nnvolume_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' ((fun u : ℝ≥0 ↦ u + h) ⁻¹' s) =
      (fun x : ℝ ↦ x + (h : ℝ)) ⁻¹' (((↑) : ℝ≥0 → ℝ) '' (s ∩ Set.Ici h)) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ici]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u + h, ⟨hu, le_add_self⟩, NNReal.coe_add u h⟩
    · rintro ⟨t, ⟨ht, hht⟩, hxt⟩
      have hx0 : 0 ≤ x := by
        have : x = (t : ℝ) - (h : ℝ) := eq_sub_of_add_eq hxt.symm
        rw [this]; exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hht)
      refine ⟨Real.toNNReal x, ?_, Real.coe_toNNReal x hx0⟩
      have htu : Real.toNNReal x + h = t := by
        ext; rw [NNReal.coe_add, Real.coe_toNNReal x hx0, hxt]
      rwa [htu]
  have hm_img : MeasurableSet (((↑) : ℝ≥0 → ℝ) '' (s ∩ Set.Ici h)) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image'
      (hs.inter measurableSet_Ici)
  rw [himg, ← Measure.map_apply (measurable_add_const (h : ℝ)) hm_img,
    map_add_right_eq_self]

private lemma map_add_right_nnvolume_Ioc {h T : ℝ≥0} (hhT : h ≤ T) :
    (nnvolume.restrict (Set.Ioc 0 (T - h))).map (fun u : ℝ≥0 ↦ u + h) =
      nnvolume.restrict (Set.Ioc h T) := by
  ext s hs
  rw [Measure.map_apply (continuous_add_const h).measurable hs,
    Measure.restrict_apply ((continuous_add_const h).measurable hs),
    Measure.restrict_apply hs]
  have hpre : (fun u : ℝ≥0 ↦ u + h) ⁻¹' s ∩ Set.Ioc 0 (T - h) =
      (fun u : ℝ≥0 ↦ u + h) ⁻¹' (s ∩ Set.Ioc h T) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_add_of_pos_left h h1, add_le_of_le_tsub_right_of_le hhT h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨pos_of_lt_add_left h1, le_tsub_of_add_le_right h2⟩⟩
  rw [hpre, ← Measure.map_apply (continuous_add_const h).measurable
    (hs.inter measurableSet_Ioc), map_add_right_nnvolume,
    Measure.restrict_apply (hs.inter measurableSet_Ioc)]
  congr 1; ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, h2.le⟩⟩

/-- **Pathwise change of variables for `timeShiftZero`** on `(0, T]` when `h ≤ T` and `ψ t 0 = 0`:
$\int_{(0, T]} \psi(t, U^{\text{shift}}_t(\omega))\,dt =
\int_{(0, T - h]} \psi(u + h, U_u(\omega))\,du$. -/
theorem setIntegral_timeShiftZero {α E : Type*} [Zero α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h T : ℝ≥0} (hhT : h ≤ T)
    {ψ : ℝ≥0 → α → E} (hψ0 : ∀ t, ψ t 0 = 0) (U : ℝ≥0 → Ω → α) (ω : Ω) :
    ∫ t in Set.Ioc 0 T, ψ t (timeShiftZero h U t ω) ∂nnvolume =
      ∫ u in Set.Ioc 0 (T - h), ψ (u + h) (U u ω) ∂nnvolume := by
  have hemb : MeasurableEmbedding (fun u : ℝ≥0 ↦ u + h) :=
    { injective := add_left_injective h
      measurable := (continuous_add_const h).measurable
      measurableSet_image' := fun s hs ↦ by
        have hseq : (fun u : ℝ≥0 ↦ u + h) '' s = (fun t : ℝ≥0 ↦ t - h) ⁻¹' s ∩ Set.Ici h := by
          ext t; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
          exact ⟨fun ⟨u, hu, hut⟩ ↦ ⟨hut ▸ (add_tsub_cancel_right u h).symm ▸ hu,
            hut ▸ le_add_left le_rfl⟩,
            fun ⟨hts, hht⟩ ↦ ⟨t - h, hts, tsub_add_cancel_of_le hht⟩⟩
        rw [hseq]; exact ((continuous_sub_right h).measurable hs).inter measurableSet_Ici }
  have hind : ∫ t in Set.Ioc 0 T, ψ t (timeShiftZero h U t ω) ∂nnvolume =
      ∫ t in Set.Ioc h T, ψ t (timeShiftZero h U t ω) ∂nnvolume := by
    have hsing : nnvolume ({h} : Set ℝ≥0) = 0 := by
      rw [TauCeti.nnvolume_apply, Set.image_singleton, Real.volume_singleton]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hsing] with t hth
    by_cases ht1 : t ∈ Set.Ioc h T
    · have ht0 : t ∈ Set.Ioc 0 T := ⟨lt_of_le_of_lt (zero_le : 0 ≤ h) ht1.1, ht1.2⟩
      rw [Set.indicator_of_mem ht0, Set.indicator_of_mem ht1]
    · rw [Set.indicator_of_notMem ht1]
      by_cases ht0 : t ∈ Set.Ioc 0 T
      · rw [Set.indicator_of_mem ht0,
          timeShiftZero_of_lt (lt_of_le_of_ne (not_lt.mp fun hg ↦ ht1 ⟨hg, ht0.2⟩) hth), hψ0]
      · rw [Set.indicator_of_notMem ht0]
  rw [hind, ← map_add_right_nnvolume_Ioc hhT, hemb.integral_map]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [timeShiftZero_of_le le_add_self, add_tsub_cancel_right]

/-- Exact $L^2$ energy conservation of `timeShiftZero h U` on `[0, T]` when `h ≤ T`. -/
theorem integral_setIntegral_norm_sq_timeShiftZero {α : Type*} [SeminormedAddCommGroup α]
    (P : Measure Ω) {h T : ℝ≥0} (hhT : h ≤ T) (U : ℝ≥0 → Ω → α) :
    ∫ ω, (∫ t in Set.Ioc 0 T, ‖timeShiftZero h U t ω‖ ^ 2 ∂nnvolume) ∂P =
      ∫ ω, (∫ u in Set.Ioc 0 (T - h), ‖U u ω‖ ^ 2 ∂nnvolume) ∂P := by
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  exact setIntegral_timeShiftZero (ψ := fun _ v ↦ ‖v‖ ^ 2) hhT
    (fun _ ↦ by rw [norm_zero, zero_pow two_ne_zero]) U ω

/-- `timeShiftZero h` maps `IsPredictableL2ProcessOn ℱ P (T - h)` into
`IsPredictableL2ProcessOn ℱ P T` whenever `h ≤ T`. -/
theorem IsPredictableL2ProcessOn.timeShiftZero
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {h T : ℝ≥0} (hhT : h ≤ T)
    {U : ℝ≥0 → Ω → (m → ℝ)} (hU : IsPredictableL2ProcessOn ℱ P (T - h) U) :
    IsPredictableL2ProcessOn ℱ P T (ProbabilityTheory.timeShiftZero h U) := by
  intro k
  let Hk : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ T - h then U u ω k else 0
  have hHk : BrownianIntegrable ℱ P Hk := hU k
  have hsub_pred : IsStronglyPredictable ℱ (fun t ω ↦ Hk (t - h) ω) :=
    hHk.isStronglyPredictable.comp_measurable (measurable_sub_predictable ℱ h)
  have hpred0 := hsub_pred.measurable.isStronglyPredictable_ite_zero
    (P := fun t ↦ h ≤ t) measurableSet_Ici
  have heq : (fun t ω ↦ if t ≤ T then ProbabilityTheory.timeShiftZero h U t ω k else 0) =
      fun t ω ↦ if h ≤ t then Hk (t - h) ω else 0 := by
    ext t ω
    by_cases hht : h ≤ t
    · rw [ite_left hht, timeShiftZero_of_le hht]
      by_cases htT : t ≤ T
      · rw [ite_left htT]; dsimp only [Hk]; rw [ite_left (tsub_le_tsub_right htT h)]
      · rw [ite_right htT]; dsimp only [Hk]
        rw [ite_right fun hle ↦
          htT ((tsub_add_cancel_of_le hht) ▸ add_le_of_le_tsub_right_of_le hhT hle)]
    · rw [ite_right hht, timeShiftZero_of_lt (not_le.mp hht), Pi.zero_apply, ite_self]
  have hpred : IsStronglyPredictable ℱ
      (fun t ω ↦ if t ≤ T then ProbabilityTheory.timeShiftZero h U t ω k else 0) := by
    rw [heq]; exact hpred0
  refine brownianIntegrable_of_timeMeasure hpred fun S ↦ ?_
  let Fcut : ℝ≥0 → Ω → ℝ :=
    fun t ω ↦ if t ≤ T then ProbabilityTheory.timeShiftZero h U t ω k else 0
  have hm : AEStronglyMeasurable (Function.uncurry Fcut) ((timeMeasure S).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm (fun a ↦ ‖Function.uncurry Fcut a ^ 2‖ₑ)
    (hm.pow 2).eNorm]
  have hHk_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (Hk p.1 p.2) ^ 2) ((timeMeasure S).prod P) :=
    (brownianIntegrable_memLp_timeMeasure hHk S).integrable_sq
  have hHk_fin : ∫⁻ ω, ∫⁻ u, ‖(Hk u ω) ^ 2‖ₑ ∂(timeMeasure S) ∂P < ∞ := by
    rw [← lintegral_prod_symm _ hHk_sq.aestronglyMeasurable.eNorm]
    exact hHk_sq.2
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hHk_fin
  rw [timeMeasure_eq_nnvolume_restrict_local]
  dsimp only [Function.uncurry, Fcut]
  by_cases hhS : h ≤ S
  · have hcut : ∀ t, (if t ≤ T then ProbabilityTheory.timeShiftZero h U t ω k else 0) =
        ProbabilityTheory.timeShiftZero h Hk t ω := fun t ↦ by
      rw [congr_fun (congr_fun heq t) ω]
      by_cases hht : h ≤ t
      · rw [ite_left hht, timeShiftZero_of_le hht]
      · rw [ite_right hht, timeShiftZero_of_lt (not_le.mp hht)]
    have hsing : nnvolume ({h} : Set ℝ≥0) = 0 := by
      rw [TauCeti.nnvolume_apply, Set.image_singleton, Real.volume_singleton]
    have h0h : ∫⁻ t in Set.Ioc 0 h,
        ‖(if t ≤ T then ProbabilityTheory.timeShiftZero h U t ω k else 0) ^ 2‖ₑ ∂nnvolume = 0 := by
      have hsub_h : Set.Ioc 0 h ⊆ Set.Ioo 0 h ∪ {h} := fun t ⟨ht0, hth⟩ ↦
        (lt_or_eq_of_le hth).imp (fun hlt ↦ ⟨ht0, hlt⟩) id
      have hIoo : ∫⁻ t in Set.Ioo 0 h,
          ‖(if t ≤ T then ProbabilityTheory.timeShiftZero h U t ω k else 0) ^ 2‖ₑ
            ∂nnvolume = 0 := by
        refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans lintegral_zero
        simp [timeShiftZero_of_lt ht.2]
      refine le_antisymm (((lintegral_mono_set hsub_h).trans (lintegral_union_le _ _ _)).trans ?_)
        zero_le
      rw [hIoo, setLIntegral_measure_zero _ _ hsing, zero_add]
    conv_lhs => rw [← Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ h) hhS]
    refine (lintegral_union_le _ _ _).trans ?_
    rw [h0h, zero_add, ← map_add_right_nnvolume_Ioc hhS]
    have hmeas_t : Measurable (fun t ↦
        ‖(if t ≤ T then ProbabilityTheory.timeShiftZero h U t ω k else 0) ^ 2‖ₑ) :=
      (((hpred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const 2).eNorm
    rw [lintegral_map hmeas_t (continuous_add_const h).measurable]
    have heq_u : ∀ u : ℝ≥0,
        ‖(if u + h ≤ T then ProbabilityTheory.timeShiftZero h U (u + h) ω k else 0) ^ 2‖ₑ =
          ‖(Hk u ω) ^ 2‖ₑ := fun u ↦ by
      rw [hcut, timeShiftZero_of_le le_add_self, add_tsub_cancel_right]
    simp_rw [heq_u]
    exact lintegral_mono_set (Set.Ioc_subset_Ioc_right tsub_le_self)
  · rw [not_le] at hhS
    have h0S : ∫⁻ t in Set.Ioc 0 S,
        ‖(if t ≤ T then ProbabilityTheory.timeShiftZero h U t ω k else 0) ^ 2‖ₑ ∂nnvolume = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_).trans lintegral_zero
      simp [timeShiftZero_of_lt (lt_of_le_of_lt ht.2 hhS)]
    rw [h0S]; exact zero_le

end PredictableL2

/-! ### 2. Finite-Horizon Linear Itô SDEs and Stochastic Variation of Constants -/

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral_toNNReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ≥0 → E) :
    ∫ s in Set.Ioc a b, g s ∂nnvolume = ∫ s in (a : ℝ)..(b : ℝ), g (Real.toNNReal s) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap : (nnvolume.restrict (Set.Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (a : ℝ) (b : ℝ)) := by
    ext s hs
    rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hemb.measurable hs),
      Measure.restrict_apply hs]
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' s ∩ Set.Ioc a b =
        ((↑) : ℝ≥0 → ℝ) ⁻¹' (s ∩ Set.Ioc (a : ℝ) (b : ℝ)) := by
      ext u; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]
    rw [hpre, ← Measure.map_apply hemb.measurable (hs.inter measurableSet_Ioc),
      TauCeti.map_coe_nnvolume, Measure.restrict_apply (hs.inter measurableSet_Ioc)]
    congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, _⟩ ↦ ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, a.coe_nonneg.trans h2.le⟩⟩
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab), ← hmap, hemb.integral_map]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [Real.toNNReal_coe]

section LinearItoSDE

variable {Ω n m ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Finite-horizon linear Itô process on `[0, T]`** driven by `(W j)_{j : ι}`:
$X_t = X_0 + \int_0^t (A(s) X_s + f_s)\,ds + \int_0^t \sigma(s)\,dW_s$ `P`-a.e. for every
`t ≤ T`, with $X_0 \in L^2(\mathcal{F}_0, P)$, predictable $L^2$ state and forcing on `[0, T]`,
almost-sure continuous sample paths on `[0, T]`, and pointwise $L^2(P)$ state moments on
`[0, T]`. -/
def IsLinearItoProcessOn [Fintype n] [Fintype ι] (ℱ : Filtration ℝ≥0 mΩ)
    (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (T : ℝ≥0) (X : ℝ≥0 → Ω → (n → ℝ)) (X₀ : Ω → (n → ℝ))
    (A : ℝ → Matrix n n ℝ) (f : ℝ≥0 → Ω → (n → ℝ)) (σ : ℝ → Matrix n ι ℝ) : Prop :=
  (∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P) ∧
    IsPredictableL2ProcessOn ℱ P T X ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 T)) ∧
    (∀ t ≤ T, ∀ i : n, MemLp (fun ω ↦ X t ω i) 2 P) ∧
    IsPredictableL2ProcessOn ℱ P T f ∧
    (∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0)) ∧
    ∀ t ≤ T, ∀ i : n, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦
      X₀ ω i + (∫ s in Set.Ioc 0 t, (A (s : ℝ) *ᵥ X s ω + f s ω) i ∂nnvolume) +
        ∑ j : ι, (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) t ω

/-- Definitional unfolding of `ProbabilityTheory.IsLinearItoProcessOn`. -/
theorem isLinearItoProcessOn_def [Fintype n] [Fintype ι] (ℱ : Filtration ℝ≥0 mΩ)
    (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (T : ℝ≥0) (X : ℝ≥0 → Ω → (n → ℝ)) (X₀ : Ω → (n → ℝ))
    (A : ℝ → Matrix n n ℝ) (f : ℝ≥0 → Ω → (n → ℝ)) (σ : ℝ → Matrix n ι ℝ) :
    IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ =
      ((∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P) ∧
        IsPredictableL2ProcessOn ℱ P T X ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 T)) ∧
        (∀ t ≤ T, ∀ i : n, MemLp (fun ω ↦ X t ω i) 2 P) ∧
        IsPredictableL2ProcessOn ℱ P T f ∧
        (∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0)) ∧
        ∀ t ≤ T, ∀ i : n, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦
          X₀ ω i + (∫ s in Set.Ioc 0 t, (A (s : ℝ) *ᵥ X s ω + f s ω) i ∂nnvolume) +
            ∑ j : ι, (hW j).itoIntegral
              (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) t ω) := by
  rfl

/-- Definitional `↔` characterization of `ProbabilityTheory.IsLinearItoProcessOn`. -/
@[simp, grind =]
theorem isLinearItoProcessOn_iff [Fintype n] [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ} :
    IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ ↔
      (∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P) ∧
        IsPredictableL2ProcessOn ℱ P T X ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 T)) ∧
        (∀ t ≤ T, ∀ i : n, MemLp (fun ω ↦ X t ω i) 2 P) ∧
        IsPredictableL2ProcessOn ℱ P T f ∧
        (∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0)) ∧
        ∀ t ≤ T, ∀ i : n, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦
          X₀ ω i + (∫ s in Set.Ioc 0 t, (A (s : ℝ) *ᵥ X s ω + f s ω) i ∂nnvolume) +
            ∑ j : ι, (hW j).itoIntegral
              (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) t ω := by
  rfl

/-- **Stochastic variation-of-constants (Duhamel) trajectory** on `[0, T]` (stopped at `T`),
factoring $\Phi_A(\min(t, T), 0)$ outside the $t$-independent Itô integral of
$s \mapsto \Phi_A(0, s)\,\sigma(s)$. -/
noncomputable def linearItoVariation [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (T : ℝ≥0) (X₀ : Ω → (n → ℝ)) (A : ℝ → Matrix n n ℝ)
    (f : ℝ≥0 → Ω → (n → ℝ)) (σ : ℝ → Matrix n ι ℝ) : ℝ≥0 → Ω → (n → ℝ) :=
  fun t ω ↦
    let t' : ℝ≥0 := min t T
    Matrix.fundamentalMatrix A (t' : ℝ) 0 *ᵥ X₀ ω +
      (∫ s in Set.Ioc 0 t', Matrix.fundamentalMatrix A (t' : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) +
      Matrix.fundamentalMatrix A (t' : ℝ) 0 *ᵥ fun k ↦
        ∑ j : ι, (hW j).itoIntegral
          (fun s _ ↦ if s ≤ T then (Matrix.fundamentalMatrix A 0 (s : ℝ) * σ (s : ℝ)) k j else 0)
          t' ω

/-- Definitional unfolding of `ProbabilityTheory.linearItoVariation`. -/
theorem linearItoVariation_def [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (T : ℝ≥0) (X₀ : Ω → (n → ℝ)) (A : ℝ → Matrix n n ℝ)
    (f : ℝ≥0 → Ω → (n → ℝ)) (σ : ℝ → Matrix n ι ℝ) :
    linearItoVariation hW T X₀ A f σ = fun t ω ↦
      let t' : ℝ≥0 := min t T
      Matrix.fundamentalMatrix A (t' : ℝ) 0 *ᵥ X₀ ω +
        (∫ s in Set.Ioc 0 t', Matrix.fundamentalMatrix A (t' : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume) +
        Matrix.fundamentalMatrix A (t' : ℝ) 0 *ᵥ fun k ↦
          ∑ j : ι, (hW j).itoIntegral
            (fun s _ ↦ if s ≤ T then (Matrix.fundamentalMatrix A 0 (s : ℝ) * σ (s : ℝ)) k j else 0)
            t' ω := by
  rfl

private lemma aestronglyMeasurable_of_indicator_Icc {E : Type*} [TopologicalSpace E] [Zero E]
    {a b : ℝ} {g : ℝ → E} (hg : StronglyMeasurable ((Set.Icc a b).indicator g)) :
    AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) := by
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact Set.indicator_of_mem hu g

/-- **Global `IsMultiItoProcess` bridge**: stopping each coordinate `X (min t T) ω i` of a
finite-horizon linear Itô process at `T` produces a global `IsMultiItoProcess` on `ℝ≥0`. -/
theorem IsLinearItoProcessOn.isMultiItoProcess_min [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA) (i : n) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ X (min t T) ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ if s ≤ T then (A (s : ℝ) *ᵥ X s ω + f s ω) i else 0)
      (fun j s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) := by
  rcases isLinearItoProcessOn_iff.mp hX with
    ⟨hX₀, hX_pred, hX_cont, hX_lp, hf_pred, hσ_bi, hX_eq⟩
  have hXmin_pred : IsStronglyPredictable ℱ (fun t ω ↦ X (min t T) ω i) := by
    have heq : (fun p : ℝ≥0 × Ω ↦ X (min p.1 T) p.2 i) =
        (fun q : ℝ≥0 × Ω ↦ if q.1 ≤ T then X q.1 q.2 i else 0) ∘
          fun p ↦ (min p.1 T, p.2) := by
      ext ⟨t, ω⟩; dsimp only [Function.comp_def]; rw [ite_left (min_le_right t T)]
    change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ X (min p.1 T) p.2 i)
    rw [heq]
    exact (hX_pred i).isStronglyPredictable.comp_measurable (measurable_min_predictable ℱ T)
  have hXmin_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X (min t T) ω i) :=
    hX_cont.mono fun ω hω ↦ (continuous_apply i).comp
      (hω.comp_continuous (continuous_id.min continuous_const) fun t ↦
        ⟨zero_le, min_le_right t T⟩)
  have hdrift_bi : BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then (A (s : ℝ) *ᵥ X s ω + f s ω) i else 0) :=
    ((hX_pred.mulVec_of_bounded hA_meas hA_bdd).add hf_pred) i
  refine isMultiItoProcess_iff.mpr ⟨(hX₀ i).1, (hX₀ i).2, hXmin_pred, hXmin_cont,
    fun t ↦ hX_lp (min t T) (min_le_right t T) i, hdrift_bi, fun j ↦ hσ_bi i j, fun t ↦ ?_⟩
  let b : ι → ℝ≥0 → Ω → ℝ := fun j s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0
  have hb_stop : ∀ j : ι, (hW j).itoIntegral (b j) t =ᵐ[P]
      (hW j).itoIntegral (b j) (min t T) := fun j ↦ by
    have := ((hW j).hasLaw_eval 0).isProbabilityMeasure
    have hb_eq : (fun s ω ↦ if s ≤ T then b j s ω else 0) = b j := by
      ext s ω; dsimp only [b]; by_cases hs : s ≤ T <;> simp [hs]
    have hind := (hW j).itoIntegral_indicator_Iic_indist (hW_cont j) (hσ_bi i j) T
    rw [hb_eq] at hind
    exact hind.mono fun ω hω ↦ hω t
  have hdr_stop : ∀ ω : Ω,
      ∫ s in Set.Ioc 0 t, (if s ≤ T then (A (s : ℝ) *ᵥ X s ω + f s ω) i else 0) ∂nnvolume =
        ∫ s in Set.Ioc 0 (min t T), (A (s : ℝ) *ᵥ X s ω + f s ω) i ∂nnvolume := fun ω ↦ by
    have heq_ind : (fun s : ℝ≥0 ↦ if s ≤ T then (A (s : ℝ) *ᵥ X s ω + f s ω) i else 0) =
        (Set.Iic T).indicator fun s ↦ (A (s : ℝ) *ᵥ X s ω + f s ω) i := by
      ext s; by_cases hs : s ≤ T <;> simp [hs]
    have hinter : Set.Ioc 0 t ∩ Set.Iic T = Set.Ioc 0 (min t T) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq_ind, setIntegral_indicator measurableSet_Iic, hinter]
  filter_upwards [hX_eq (min t T) (min_le_right t T) i, ae_all_iff.mpr hb_stop] with ω h1 h2
  rw [h1, hdr_stop ω]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (h2 j).symm

/-- At time `0`, a finite-horizon linear Itô process agrees `P`-almost everywhere with `X₀`. -/
theorem IsLinearItoProcessOn.zero_ae_eq [Fintype n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ) :
    X 0 =ᵐ[P] X₀ := by
  rcases isLinearItoProcessOn_iff.mp hX with ⟨_, _, _, _, _, hσ_bi, hX_eq⟩
  have hcoord : ∀ i : n, (fun ω ↦ X 0 ω i) =ᵐ[P] fun ω ↦ X₀ ω i := fun i ↦ by
    have hz : ∀ j : ι,
        (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) 0 =ᵐ[P] 0 :=
      fun j ↦ (hW j).itoIntegral_zero_ae_eq (hW_cont j) (hσ_bi i j)
    filter_upwards [hX_eq 0 zero_le i, ae_all_iff.mpr hz] with ω h1 h2
    have hsum : ∑ j : ι,
        (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) 0 ω = 0 :=
      Finset.sum_eq_zero fun j _ ↦ h2 j
    simpa [hsum] using h1
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  ext i; exact hω i

/-- **Pathwise almost-sure uniqueness on `[0, T]`** for solutions of `IsLinearItoProcessOn`. -/
theorem IsLinearItoProcessOn.ae_eqOn_Icc_of_isLinearItoProcessOn [Fintype n] [DecidableEq n]
    [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    {T : ℝ≥0} {X₁ X₂ : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX₁ : IsLinearItoProcessOn ℱ W P hW T X₁ X₀ A f σ)
    (hX₂ : IsLinearItoProcessOn ℱ W P hW T X₂ X₀ A f σ) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = X₂ t ω := by
  rcases isLinearItoProcessOn_iff.mp hX₁ with ⟨_, hX₁_pred, hX₁_cont, _, hf_pred, _, hX₁_eq⟩
  rcases isLinearItoProcessOn_iff.mp hX₂ with ⟨_, hX₂_pred, hX₂_cont, _, _, _, hX₂_eq⟩
  let a₁ : ℝ≥0 → Ω → (n → ℝ) := fun s ω ↦ A (s : ℝ) *ᵥ X₁ s ω + f s ω
  let a₂ : ℝ≥0 → Ω → (n → ℝ) := fun s ω ↦ A (s : ℝ) *ᵥ X₂ s ω + f s ω
  have ha₁_bi : IsPredictableL2ProcessOn ℱ P T a₁ :=
    (hX₁_pred.mulVec_of_bounded hA_meas hA_bdd).add hf_pred
  have ha₂_bi : IsPredictableL2ProcessOn ℱ P T a₂ :=
    (hX₂_pred.mulVec_of_bounded hA_meas hA_bdd).add hf_pred
  have ha₁_int : ∀ᵐ ω ∂P, ∀ i : n, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ if s ≤ T then a₁ s ω i else 0) (Set.Ioc 0 S) nnvolume :=
    ae_all_iff.mpr fun i ↦ (ha₁_bi i).locallyBrownianIntegrable.ae_integrableOn
  have ha₂_int : ∀ᵐ ω ∂P, ∀ i : n, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ if s ≤ T then a₂ s ω i else 0) (Set.Ioc 0 S) nnvolume :=
    ae_all_iff.mpr fun i ↦ (ha₂_bi i).locallyBrownianIntegrable.ae_integrableOn
  obtain ⟨D0, hD0_cnt, hD0_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
  let D : Set ℝ≥0 := ((↑) : Set.Icc (0 : ℝ≥0) T → ℝ≥0) '' D0
  have hD_sub : D ⊆ Set.Icc (0 : ℝ≥0) T := Subtype.coe_image_subset _ _
  have hD_cnt : D.Countable := hD0_cnt.image _
  have hD_dense : Set.Icc (0 : ℝ≥0) T ⊆ closure D := fun x hx ↦
    mem_closure_iff.mpr fun U hU hxU ↦ by
      obtain ⟨⟨d, hdI⟩, hdU, hd0⟩ := mem_closure_iff.mp (hD0_dense ⟨x, hx⟩)
        (Subtype.val ⁻¹' U) (hU.preimage continuous_subtype_val) hxU
      exact ⟨d, hdU, ⟨d, hdI⟩, hd0, rfl⟩
  have hD_ae : ∀ᵐ ω ∂P, ∀ d ∈ D, ∀ i : n,
      X₁ d ω i - X₂ d ω i =
        (∫ s in Set.Ioc 0 d, a₁ s ω i ∂nnvolume) -
          (∫ s in Set.Ioc 0 d, a₂ s ω i ∂nnvolume) := by
    rw [ae_ball_iff hD_cnt]
    intro d hd
    rw [ae_all_iff]
    intro i
    filter_upwards [hX₁_eq d (hD_sub hd).2 i, hX₂_eq d (hD_sub hd).2 i] with ω h1 h2
    rw [h1, h2]; ring
  have hA_ae_meas : AEStronglyMeasurable A (volume.restrict (Set.Icc 0 (T : ℝ))) :=
    aestronglyMeasurable_of_indicator_Icc hA_meas
  filter_upwards [hX₁_cont, hX₂_cont, ha₁_int, ha₂_int, hD_ae] with ω h1c h2c h1i h2i hDeq
  let rhs : ℝ≥0 → (n → ℝ) := fun t i ↦
    (∫ s in Set.Ioc 0 t, (if s ≤ T then a₁ s ω i else 0) ∂nnvolume) -
      (∫ s in Set.Ioc 0 t, (if s ≤ T then a₂ s ω i else 0) ∂nnvolume)
  have hrhs_cont : Continuous rhs := continuous_pi fun i ↦
    (continuous_integral_Ioc_of_forall_integrable (h1i i)).sub
      (continuous_integral_Ioc_of_forall_integrable (h2i i))
  have hcut_eq : ∀ t ≤ T, ∀ i : n,
      rhs t i = ∫ s in Set.Ioc 0 t, (A (s : ℝ) *ᵥ (X₁ s ω - X₂ s ω)) i ∂nnvolume := by
    intro t ht i
    have hi1 : IntegrableOn (fun s ↦ a₁ s ω i) (Set.Ioc 0 t) nnvolume :=
      (h1i i t).congr_fun (fun s hs ↦ ite_left (hs.2.trans ht) _ _) measurableSet_Ioc
    have hi2 : IntegrableOn (fun s ↦ a₂ s ω i) (Set.Ioc 0 t) nnvolume :=
      (h2i i t).congr_fun (fun s hs ↦ ite_left (hs.2.trans ht) _ _) measurableSet_Ioc
    have hc1 : ∫ s in Set.Ioc 0 t, (if s ≤ T then a₁ s ω i else 0) ∂nnvolume =
        ∫ s in Set.Ioc 0 t, a₁ s ω i ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_left (hs.2.trans ht) _ _
    have hc2 : ∫ s in Set.Ioc 0 t, (if s ≤ T then a₂ s ω i else 0) ∂nnvolume =
        ∫ s in Set.Ioc 0 t, a₂ s ω i ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_left (hs.2.trans ht) _ _
    dsimp only [rhs]
    rw [hc1, hc2, ← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [a₁, a₂, Pi.add_apply]
    rw [add_sub_add_right_eq_sub, Matrix.mulVec_sub]
    rfl
  have heq_D : Set.EqOn (fun t ↦ X₁ t ω - X₂ t ω) rhs D := fun d hd ↦ by
    ext i
    change X₁ d ω i - X₂ d ω i = rhs d i
    rw [hDeq d hd i]
    have hc1 : ∫ s in Set.Ioc 0 d, (if s ≤ T then a₁ s ω i else 0) ∂nnvolume =
        ∫ s in Set.Ioc 0 d, a₁ s ω i ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_left (hs.2.trans (hD_sub hd).2) _ _
    have hc2 : ∫ s in Set.Ioc 0 d, (if s ≤ T then a₂ s ω i else 0) ∂nnvolume =
        ∫ s in Set.Ioc 0 d, a₂ s ω i ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_left (hs.2.trans (hD_sub hd).2) _ _
    dsimp only [rhs]; rw [hc1, hc2]
  have heq_Icc : Set.EqOn (fun t ↦ X₁ t ω - X₂ t ω) rhs (Set.Icc 0 T) :=
    Set.EqOn.of_subset_closure heq_D (h1c.sub h2c) hrhs_cont.continuousOn hD_sub hD_dense
  let z : ℝ → (n → ℝ) := fun r ↦
    X₁ (min (Real.toNNReal r) T) ω - X₂ (min (Real.toNNReal r) T) ω
  have hz_cont : ContinuousOn z (Set.Icc 0 (T : ℝ)) :=
    (h1c.sub h2c).comp ((continuous_real_toNNReal.min continuous_const).continuousOn)
      fun _ _ ↦ ⟨zero_le, min_le_right _ T⟩
  have hz_int_eq : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      z r = z 0 + ∫ u in (0 : ℝ)..r, (A u *ᵥ z u + 0) := by
    intro r hr
    let tr : ℝ≥0 := Real.toNNReal r
    have htr_coe : (tr : ℝ) = r := Real.coe_toNNReal r hr.1
    have htr_le : tr ≤ T := by rw [← NNReal.coe_le_coe, htr_coe]; exact hr.2
    have hzr : z r = X₁ tr ω - X₂ tr ω := by dsimp only [z, tr]; rw [min_eq_left htr_le]
    have hz0 : z 0 = 0 := by
      have h0eq : X₁ 0 ω - X₂ 0 ω = rhs 0 := heq_Icc ⟨le_rfl, zero_le⟩
      dsimp only [rhs] at h0eq
      simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_self] at h0eq
      ext i
      simpa only [z, Real.toNNReal_zero, zero_min, Pi.zero_apply] using congrFun h0eq i
    have hvec_int : IntegrableOn (fun s : ℝ≥0 ↦ A (s : ℝ) *ᵥ (X₁ s ω - X₂ s ω))
        (Set.Ioc 0 tr) nnvolume := by
      rw [IntegrableOn, integrable_pi_iff]
      intro i
      have hi1 : IntegrableOn (fun s ↦ a₁ s ω i) (Set.Ioc 0 tr) nnvolume :=
        (h1i i tr).congr_fun (fun s hs ↦ ite_left (hs.2.trans htr_le) _ _) measurableSet_Ioc
      have hi2 : IntegrableOn (fun s ↦ a₂ s ω i) (Set.Ioc 0 tr) nnvolume :=
        (h2i i tr).congr_fun (fun s hs ↦ ite_left (hs.2.trans htr_le) _ _) measurableSet_Ioc
      refine (hi1.sub hi2).congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      dsimp only [a₁, a₂, Pi.sub_apply, Pi.add_apply]
      rw [add_sub_add_right_eq_sub, Matrix.mulVec_sub, Pi.sub_apply]
    rw [hzr, hz0, zero_add, show X₁ tr ω - X₂ tr ω = rhs tr from heq_Icc ⟨zero_le, htr_le⟩]
    ext i
    rw [hcut_eq tr htr_le i, ← eval_integral (integrable_pi_iff.mp hvec_int) i,
      setIntegral_Ioc_nnvolume_eq_intervalIntegral_toNNReal zero_le, htr_coe]
    have hcongr : ∫ u in (0 : ℝ)..r, A (Real.toNNReal u : ℝ) *ᵥ
          (X₁ (Real.toNNReal u) ω - X₂ (Real.toNNReal u) ω) =
        ∫ u in (0 : ℝ)..r, (A u *ᵥ z u + 0) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hr.1] at hu
      have huT : Real.toNNReal u ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1]; exact hu.2.trans hr.2
      dsimp only [z]; rw [Real.coe_toNNReal u hu.1, min_eq_left huT, add_zero]
    rw [NNReal.coe_zero, hcongr]
  have hz_zero := Matrix.eq_variationOfConstants_of_eq_integral hA_ae_meas hA_bdd
    intervalIntegrable_const hz_cont ⟨le_rfl, T.coe_nonneg⟩ hz_int_eq
  intro t ht
  have hzt := hz_zero (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hz0_eq : z 0 = 0 := by
    have h0eq : X₁ 0 ω - X₂ 0 ω = rhs 0 := heq_Icc ⟨le_rfl, zero_le⟩
    dsimp only [rhs] at h0eq
    simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_self] at h0eq
    ext i
    simpa only [z, Real.toNNReal_zero, zero_min, Pi.zero_apply] using congrFun h0eq i
  simp only [z, Real.toNNReal_coe, min_eq_left ht, hz0_eq, Matrix.mulVec_zero, zero_add,
    intervalIntegral.integral_zero] at hzt
  exact sub_eq_zero.mp hzt

/-- **Fixed-time uniqueness on `[0, T]`** for solutions of `IsLinearItoProcessOn`. -/
theorem IsLinearItoProcessOn.ae_eq_of_isLinearItoProcessOn [Fintype n] [DecidableEq n]
    [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    {T : ℝ≥0} {X₁ X₂ : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX₁ : IsLinearItoProcessOn ℱ W P hW T X₁ X₀ A f σ)
    (hX₂ : IsLinearItoProcessOn ℱ W P hW T X₂ X₀ A f σ) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {t : ℝ≥0} (ht : t ≤ T) :
    X₁ t =ᵐ[P] X₂ t :=
  (hX₁.ae_eqOn_Icc_of_isLinearItoProcessOn hX₂ hA_meas hA_bdd).mono fun _ hω ↦ hω t ht

end LinearItoSDE

end ProbabilityTheory

end
