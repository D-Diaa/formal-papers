module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.Quasidifferential.Defs
public import PaperLib.Optimization.Quasidifferential.PiecewiseApprox
public import PaperLib.Optimization.VariationalAnalysis.BergeContinuity

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace

/-!
# Measurable Selection, $L^2$-Selector Sets, and Weak-* Compactness

Borel measurable selection, $L^2$-selector sets, and weak-$*$ compactness under standard Lean
axioms:

1. **Boundedness, Effros measurability, and Borel selectors**: uniform norm boundedness of
   compact-valued upper-continuous maps on compact intervals
   (`uniform_norm_bound_of_isUpperContinuousOn`), Effros measurability off finite or countable sets
   including finite Borel covers (`isEffrosMeasurable_Icc_extension`,
   `isEffrosMeasurable_Icc_extension_of_cover`), Kuratowski–Ryll-Nardzewski measurable selection
   (`exists_measurable_selection_of_isUpperContinuousOn_diff_finite`), measurable extremal
   (`argmax`/`argmin`) selectors for Effros-measurable and piecewise-continuous data
   (`exists_measurable_argmax_of_isEffrosMeasurable`,
   `exists_measurable_argmin_of_isEffrosMeasurable`,
   `exists_measurable_argmax_of_isUpperContinuousOn_diff_finite`,
   `exists_measurable_argmin_of_isUpperContinuousOn_diff_finite`,
   `exists_measurable_argmax_piecewiseContIcc`, `exists_measurable_argmin_piecewiseContIcc`),
   and Borel-measurable convex nearest-point projections via Castaing representations
   (`exists_measurable_nearest_of_isEffrosMeasurable`).
2. **Integral $L^2$-selector sets and weak-$*$ compactness**: `integralLpSelectors` and
   `integralDualSelectors` in `StrongDual ℝ (PiecewiseContIcc E a b hab)`, convexity, uniform norm
   bounds, $L^2$-closedness (`isClosed_integralLpSelectors`), weak compactness in `Lp`
   (`isCompact_toWeakSpace_integralLpSelectors`), and weak-$*$ compactness in the dual of
   piecewise-continuous functions (`isWeakStarCompact_integralDualSelectors`).
3. **Continuous linear pullback**: `HasQuasidiffAt.comp_continuousLinearMap`.

## Main declarations

- `VariationalAnalysis.uniform_norm_bound_of_isUpperContinuousOn`,
  `VariationalAnalysis.isEffrosMeasurable_Icc_extension`,
  `VariationalAnalysis.isEffrosMeasurable_Icc_extension_of_cover`,
  `VariationalAnalysis.exists_measurable_selection_of_isUpperContinuousOn_diff_finite`,
  `VariationalAnalysis.exists_measurable_argmax_of_isEffrosMeasurable`,
  `VariationalAnalysis.exists_measurable_argmin_of_isEffrosMeasurable`,
  `VariationalAnalysis.exists_measurable_argmax_of_isUpperContinuousOn_diff_finite`,
  `VariationalAnalysis.exists_measurable_argmin_of_isUpperContinuousOn_diff_finite`,
  `VariationalAnalysis.exists_measurable_argmax_piecewiseContIcc`,
  `VariationalAnalysis.exists_measurable_argmin_piecewiseContIcc`,
  `VariationalAnalysis.exists_measurable_nearest_of_isEffrosMeasurable`.
- `VariationalAnalysis.integralLpSelectors`, `VariationalAnalysis.integralDualSelectors`,
  `VariationalAnalysis.memLp_toLp_mem_integralLpSelectors`,
  `VariationalAnalysis.eval_integralDualSelectors_eq`,
  `VariationalAnalysis.convex_integralLpSelectors`,
  `VariationalAnalysis.norm_le_of_mem_integralLpSelectors`,
  `VariationalAnalysis.isClosed_integralLpSelectors`,
  `VariationalAnalysis.isCompact_toWeakSpace_integralLpSelectors`,
  `VariationalAnalysis.convex_integralDualSelectors`,
  `VariationalAnalysis.isWeakStarCompact_integralDualSelectors`,
  `VariationalAnalysis.HasQuasidiffAt.comp_continuousLinearMap`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Part 1: Boundedness, Effros Measurability, and Borel Selectors -/

section BoundednessAndSelection

/-- Every compact-valued correspondence that is upper continuous on `[a, b]` is uniformly bounded
in norm on `[a, b]`. -/
theorem uniform_norm_bound_of_isUpperContinuousOn {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → Set E}
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (F t))
    (hupper : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b) F) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Set.Icc a b, ∀ v ∈ F t, ‖v‖ ≤ R := by
  have hex : ∀ t : Set.Icc a b, ∃ r : ℝ, 0 < r ∧ ∃ U : Set ℝ, IsOpen U ∧ t.1 ∈ U ∧
      ∀ s ∈ U ∩ Set.Icc a b, ∀ v ∈ F s, ‖v‖ < r := fun t ↦ by
    obtain ⟨r₀, hr₀⟩ := (hcomp t.1 t.2).isBounded.exists_norm_le
    set r : ℝ := max r₀ 0 + 1
    have hr_pos : 0 < r := by positivity
    have hsub : F t.1 ⊆ Metric.ball (0 : E) r := fun v hv ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hr₀ v hv).trans_lt (by linarith [le_max_left r₀ 0])
    obtain ⟨W, hW_nhds, hW_sub⟩ := (hupper t.1 t.2).2 _ Metric.isOpen_ball hsub
    obtain ⟨U, hU_sub, hUo, htU⟩ := mem_nhds_iff.1 hW_nhds
    refine ⟨r, hr_pos, U, hUo, htU, fun s hs v hv ↦ ?_⟩
    have hv' := hW_sub s ⟨hU_sub hs.1, hs.2⟩ hv
    rwa [Metric.mem_ball, dist_zero_right] at hv'
  choose r _ U hUo htU hr_bound using hex
  have hcov : Set.Icc a b ⊆ ⋃ t : Set.Icc a b, U t := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, htU ⟨x, hx⟩⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover U hUo hcov
  refine ⟨max (S.sup' (by
    by_cases hS_empty : S = ∅
    · subst hS_empty
      exfalso
      have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
      have ha_cov := hS ha_mem
      simp at ha_cov
    · exact Finset.nonempty_iff_ne_empty.2 hS_empty) r) 0, le_max_right _ _,
    fun s hs v hv ↦ ?_⟩
  have hs_cov := hS hs
  simp only [Set.mem_iUnion, exists_prop] at hs_cov
  obtain ⟨t, htS, hst⟩ := hs_cov
  exact ((hr_bound t s ⟨hst, hs⟩ v hv).le.trans
    (Finset.le_sup' r htS)).trans (le_max_left _ _)

private noncomputable def iccExtension {E : Type*} (a b : ℝ) (F : ℝ → Set E) (d : E) (t : ℝ) :
    Set E :=
  by classical exact if t ∈ Set.Icc a b then F t else {d}

private lemma iccExtension_of_mem {E : Type*} {a b : ℝ} {F : ℝ → Set E} {d : E} {t : ℝ}
    (ht : t ∈ Set.Icc a b) : iccExtension a b F d t = F t :=
  ite_eq_left ht

private lemma iccExtension_of_notMem {E : Type*} {a b : ℝ} {F : ℝ → Set E} {d : E} {t : ℝ}
    (ht : t ∉ Set.Icc a b) : iccExtension a b F d t = {d} :=
  ite_eq_right ht

private lemma isClosed_preimage_compact_of_isUpperContinuousOn {E : Type*}
    [NormedAddCommGroup E] {T : Set ℝ} {F : ℝ → Set E}
    (hcomp : ∀ t ∈ T, IsCompact (F t))
    (hupper : PaperLib.VariationalAnalysis.IsUpperContinuousOn T F)
    {K : Set E} (hK : IsCompact K) :
    IsClosed {t : T | (F t.1 ∩ K).Nonempty} := by
  have hseq : PaperLib.VariationalAnalysis.IsSeqCompactMapOn T F :=
    PaperLib.VariationalAnalysis.isSeqCompactMapOn_iff_isUpperContinuousOn_and_isCompactValuedOn.2
      ⟨hupper, fun t ht ↦ hcomp t ht⟩
  have hgraph := PaperLib.VariationalAnalysis.isGraphClosedOn_iff.1 hseq.isGraphClosedOn
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let A : Set (T × K) := {p | (p.2 : E) ∈ F p.1.1}
  have hA_closed : IsClosed A :=
    hgraph.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have him : Prod.fst '' A = {t : T | (F t.1 ∩ K).Nonempty} := by
    ext t
    simp only [Set.mem_image, Prod.exists, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, A]
    exact ⟨fun ⟨_, k, hkF, rfl⟩ ↦ ⟨k.1, hkF, k.2⟩,
      fun ⟨k, hkF, hk⟩ ↦ ⟨t, ⟨k, hk⟩, hkF, rfl⟩⟩
  rw [← him]
  exact isClosedMap_fst_of_compactSpace A hA_closed

private lemma exists_countable_compact_cover_open {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [SecondCountableTopology E]
    (U : Set E) (hU : IsOpen U) :
    ∃ (ι : Type) (_ : Countable ι) (K : ι → Set E),
      (∀ i, IsCompact (K i)) ∧ U = ⋃ i, K i := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let P := {q : ℕ × ℕ // Metric.closedBall (d q.1) (1 / ((q.2 : ℝ) + 1)) ⊆ U}
  let K : P → Set E := fun q ↦ Metric.closedBall (d q.1.1) (1 / ((q.1.2 : ℝ) + 1))
  refine ⟨P, inferInstance, K, fun q ↦ isCompact_closedBall _ _, ?_⟩
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hxU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
    have hrn : 1 / ((n : ℝ) + 1) < r / 2 := by
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 2 / r < (n : ℝ) + 1 := hn.trans (by linarith)
      rw [div_lt_iff₀ hr] at h1
      rw [div_lt_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.1 (hd.closure_eq ▸ Set.mem_univ x) _ hpos
    have hm_sub : Metric.closedBall (d m) (1 / ((n : ℝ) + 1)) ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball]
      have h1 : dist y (d m) ≤ 1 / ((n : ℝ) + 1) := Metric.mem_closedBall.1 hy
      have h2 : dist (d m) x < 1 / ((n : ℝ) + 1) := by simpa [dist_comm] using hm
      linarith [dist_triangle y (d m) x]
    refine ⟨⟨(m, n), hm_sub⟩, ?_⟩
    dsimp only [K]
    rw [Metric.mem_closedBall]
    exact hm.le
  · rintro ⟨q, hxq⟩
    exact q.2 hxq

private lemma measurableSet_preimage_on_compl_countable {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} {S : Set ℝ} (hS : S.Countable) {F : ℝ → Set E}
    (hT_meas : ∀ K : Set E, IsCompact K →
      MeasurableSet {t : (Set.Icc a b \ S : Set ℝ) | (F t.1 ∩ K).Nonempty})
    (d : E) (U : Set E) (hU : IsOpen U) :
    MeasurableSet (SetValuedMap.preimage (iccExtension a b F d) U) := by
  classical
  set T : Set ℝ := Set.Icc a b \ S
  have hT_m : MeasurableSet T := measurableSet_Icc.diff hS.measurableSet
  obtain ⟨ι, hι, K, hK_comp, hU_eq⟩ := exists_countable_compact_cover_open U hU
  have hpre_T : MeasurableSet (SetValuedMap.preimage F U ∩ T) := by
    have heq : SetValuedMap.preimage F U ∩ T =
        Subtype.val '' (⋃ i : ι, {t : T | (F t.1 ∩ K i).Nonempty}) := by
      ext t
      simp only [Set.mem_inter_iff, SetValuedMap.mem_preimage_iff, Set.mem_image,
        Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨⟨v, hvF, hvU⟩, htT⟩
        rw [hU_eq, Set.mem_iUnion] at hvU
        obtain ⟨i, hvi⟩ := hvU
        exact ⟨t, htT, ⟨i, v, hvF, hvi⟩, rfl⟩
      · rintro ⟨_, htT, ⟨i, v, hvF, hvi⟩, rfl⟩
        refine ⟨⟨v, hvF, ?_⟩, htT⟩
        rw [hU_eq, Set.mem_iUnion]
        exact ⟨i, hvi⟩
    rw [heq]
    exact hT_m.subtype_image (MeasurableSet.iUnion fun i ↦ hT_meas (K i) (hK_comp i))
  have hS_meas : MeasurableSet (SetValuedMap.preimage F U ∩ (Set.Icc a b ∩ S)) :=
    ((hS.mono Set.inter_subset_right).mono Set.inter_subset_right).measurableSet
  have hcompl_meas : MeasurableSet
      (SetValuedMap.preimage (iccExtension a b F d) U ∩ (Set.Icc a b)ᶜ) := by
    by_cases hdU : d ∈ U
    · have heq : SetValuedMap.preimage (iccExtension a b F d) U ∩ (Set.Icc a b)ᶜ =
          (Set.Icc a b)ᶜ := by
        ext t
        simp only [Set.mem_inter_iff, SetValuedMap.mem_preimage_iff, Set.mem_compl_iff]
        refine ⟨fun h ↦ h.2, fun ht ↦ ⟨?_, ht⟩⟩
        rw [iccExtension_of_notMem ht]
        exact ⟨d, rfl, hdU⟩
      rw [heq]
      exact measurableSet_Icc.compl
    · have heq : SetValuedMap.preimage (iccExtension a b F d) U ∩ (Set.Icc a b)ᶜ = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, SetValuedMap.mem_preimage_iff, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hne ht
        rw [iccExtension_of_notMem ht] at hne
        rcases hne with ⟨v, hv_eq, hvU⟩
        exact hdU (hv_eq ▸ hvU)
      rw [heq]
      exact MeasurableSet.empty
  have hsplit : SetValuedMap.preimage (iccExtension a b F d) U =
      (SetValuedMap.preimage F U ∩ T) ∪
        (SetValuedMap.preimage F U ∩ (Set.Icc a b ∩ S)) ∪
        (SetValuedMap.preimage (iccExtension a b F d) U ∩ (Set.Icc a b)ᶜ) := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, SetValuedMap.mem_preimage_iff,
      Set.mem_sdiff, Set.mem_compl_iff, T]
    by_cases ht : t ∈ Set.Icc a b
    · rw [iccExtension_of_mem ht]
      by_cases htS : t ∈ S <;> simp [ht, htS]
    · simp [ht]
  rw [hsplit]
  exact (hpre_T.union hS_meas).union hcompl_meas

/-- Effros measurability of the trivial extension of a compact-valued correspondence covered on
`[a, b] \ S` (`S` countable) by finitely many Borel sets on each of which it is upper continuous.
-/
theorem isEffrosMeasurable_Icc_extension_of_cover {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    {a b : ℝ} {S : Set ℝ} (hS : S.Countable) {B : ι → Set ℝ} {F : ℝ → Set E}
    (hB_meas : ∀ i, MeasurableSet (B i))
    (hB_sub : ∀ i, B i ⊆ Set.Icc a b)
    (hcov : Set.Icc a b \ S ⊆ ⋃ i, B i)
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (F t))
    (hupper : ∀ i, PaperLib.VariationalAnalysis.IsUpperContinuousOn (B i) F) (d : E) :
    IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then F t else {d}) := by
  classical
  change IsEffrosMeasurable (iccExtension a b F d)
  intro U hU
  refine measurableSet_preimage_on_compl_countable hS (fun K hK ↦ ?_) d U hU
  set T : Set ℝ := Set.Icc a b \ S
  have hpiece : ∀ i : ι, MeasurableSet {t : ℝ | t ∈ B i ∧ (F t ∩ K).Nonempty} := fun i ↦ by
    have hcl := isClosed_preimage_compact_of_isUpperContinuousOn
      (fun t ht ↦ hcomp t (hB_sub i ht)) (hupper i) hK
    have him : Subtype.val '' {t : B i | (F t.1 ∩ K).Nonempty} =
        {t : ℝ | t ∈ B i ∧ (F t ∩ K).Nonempty} := by
      ext t
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, htB, hne, rfl⟩ ↦ ⟨htB, hne⟩, fun ⟨htB, hne⟩ ↦ ⟨t, htB, hne, rfl⟩⟩
    rw [← him]
    exact (hB_meas i).subtype_image hcl.measurableSet
  have hpre_ambient : MeasurableSet (T ∩ ⋃ i : ι, {t : ℝ | t ∈ B i ∧ (F t ∩ K).Nonempty}) :=
    (measurableSet_Icc.diff hS.measurableSet).inter (MeasurableSet.iUnion hpiece)
  have hpre_sub : {t : T | (F t.1 ∩ K).Nonempty} =
      Subtype.val ⁻¹' (T ∩ ⋃ i : ι, {t : ℝ | t ∈ B i ∧ (F t ∩ K).Nonempty}) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · intro hne
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov t.2)
      exact ⟨t.2, i, hi, hne⟩
    · rintro ⟨_, _, _, hne⟩
      exact hne
  rw [hpre_sub]
  exact hpre_ambient.preimage continuous_subtype_val.measurable

/-- Effros measurability of the trivial extension of a compact-valued correspondence that is upper
continuous on `[a, b] \ S` for a finite set `S`. -/
theorem isEffrosMeasurable_Icc_extension {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} {S : Set ℝ} (hS : S.Finite) {F : ℝ → Set E}
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (F t))
    (hupper : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b \ S) F) (d : E) :
    IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then F t else {d}) :=
  isEffrosMeasurable_Icc_extension_of_cover hS.countable
    (B := fun _ : Unit ↦ Set.Icc a b \ S)
    (fun _ ↦ measurableSet_Icc.diff hS.measurableSet)
    (fun _ ↦ Set.sdiff_subset)
    (fun _ ht ↦ Set.mem_iUnion.2 ⟨(), ht⟩)
    hcomp (fun _ ↦ hupper) d

/-- Kuratowski–Ryll-Nardzewski measurable selection for nonempty compact-valued correspondences
that are upper continuous on `[a, b] \ S` with `S` finite. -/
theorem exists_measurable_selection_of_isUpperContinuousOn_diff_finite {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} {S : Set ℝ} (hS : S.Finite) {F : ℝ → Set E}
    (hne : ∀ t ∈ Set.Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (F t))
    (hupper : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b \ S) F) :
    ∃ v : ℝ → E, Measurable v ∧ ∀ t ∈ Set.Icc a b, v t ∈ F t := by
  classical
  have hmeas := isEffrosMeasurable_Icc_extension hS hcomp hupper (0 : E)
  have hne' : ∀ t : ℝ, (if t ∈ Set.Icc a b then F t else {(0 : E)}).Nonempty := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · rw [ite_eq_left ht]; exact hne t ht
    · rw [ite_eq_right ht]; exact ⟨0, rfl⟩
  have hcl' : ∀ t : ℝ, IsClosed (if t ∈ Set.Icc a b then F t else {(0 : E)}) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · rw [ite_eq_left ht]; exact (hcomp t ht).isClosed
    · rw [ite_eq_right ht]; exact isClosed_singleton
  obtain ⟨v, hv_meas, hv_mem⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable hne' hcl' hmeas
  refine ⟨v, hv_meas, fun t ht ↦ ?_⟩
  have ht_mem := hv_mem t
  dsimp only at ht_mem
  rwa [ite_eq_left ht] at ht_mem

private noncomputable def argmaxFiber {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : ℝ → Set E) (c : ℝ → E) (t : ℝ) : Set E :=
  {v ∈ F t | ∀ u ∈ F t, ⟪u, c t⟫_ℝ ≤ ⟪v, c t⟫_ℝ}

private lemma argmaxFiber_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℝ → Set E} {c : ℝ → E} {t : ℝ} (hne : (F t).Nonempty) (hcomp : IsCompact (F t)) :
    (argmaxFiber F c t).Nonempty := by
  obtain ⟨v, hv, hv_max⟩ := hcomp.exists_isMaxOn hne
    ((innerSL ℝ (c t)).continuous.congr (fun x ↦ real_inner_comm _ _)).continuousOn
  exact ⟨v, hv, fun u hu ↦ hv_max hu⟩

private lemma isCompact_argmaxFiber {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℝ → Set E} {c : ℝ → E} {t : ℝ} (hcomp : IsCompact (F t)) :
    IsCompact (argmaxFiber F c t) := by
  let M : ℝ := sSup ((fun v ↦ ⟪v, c t⟫_ℝ) '' F t)
  refine hcomp.of_isClosed_subset ?_ (fun _ hv ↦ hv.1)
  have heq : argmaxFiber F c t = F t ∩ {v : E | M ≤ ⟪v, c t⟫_ℝ} := by
    ext v
    simp only [argmaxFiber, Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine and_congr_right fun hvF ↦ ⟨fun h ↦ csSup_le ⟨_, ⟨v, hvF, rfl⟩⟩ ?_, fun h u hu ↦ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩; exact h u hu
    · have hbdd : BddAbove ((fun w ↦ ⟪w, c t⟫_ℝ) '' F t) :=
        (hcomp.image ((innerSL ℝ (c t)).continuous.congr
          (fun x ↦ real_inner_comm _ _))).bddAbove
      exact (le_csSup hbdd ⟨u, hu, rfl⟩).trans h
  rw [heq]
  exact hcomp.isClosed.inter (isClosed_le continuous_const
    ((innerSL ℝ (c t)).continuous.congr (fun x ↦ real_inner_comm _ _)))

/-- Borel measurable `argmax` selector for `v ↦ ⟪v, c t⟫_ℝ` over `F t` when `F` is compact-valued,
its trivial extension off `[a, b]` is Effros measurable, and `c` is Borel measurable. -/
theorem exists_measurable_argmax_of_isEffrosMeasurable {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} {F : ℝ → Set E} {c : ℝ → E}
    (hne : ∀ t ∈ Set.Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (F t))
    (hmeas : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then F t else {(0 : E)}))
    (hc : Measurable c) :
    ∃ v : ℝ → E, Measurable v ∧
      ∀ t ∈ Set.Icc a b, v t ∈ F t ∧ ∀ u ∈ F t, ⟪u, c t⟫_ℝ ≤ ⟪v t, c t⟫_ℝ := by
  classical
  let Φ : ℝ → Set E := iccExtension a b F 0
  have hΦ_ne : ∀ t : ℝ, (Φ t).Nonempty := fun t ↦ by
    dsimp only [Φ]
    by_cases ht : t ∈ Set.Icc a b
    · rw [iccExtension_of_mem ht]; exact hne t ht
    · rw [iccExtension_of_notMem ht]; exact ⟨0, rfl⟩
  have hΦ_comp : ∀ t : ℝ, IsCompact (Φ t) := fun t ↦ by
    dsimp only [Φ]
    by_cases ht : t ∈ Set.Icc a b
    · rw [iccExtension_of_mem ht]; exact hcomp t ht
    · rw [iccExtension_of_notMem ht]; exact isCompact_singleton
  have hΦ_cl : ∀ t : ℝ, IsClosed (Φ t) := fun t ↦ (hΦ_comp t).isClosed
  obtain ⟨σ, hσ_meas, hσ_mem, hσ_dense⟩ := exists_castaing_seq hΦ_ne hΦ_cl hmeas
  let M : ℝ → ℝ := fun t ↦ ⨆ k : ℕ, ⟪σ k t, c t⟫_ℝ
  have hM_meas : Measurable M :=
    Measurable.iSup fun k ↦ continuous_inner.measurable.comp ((hσ_meas k).prodMk hc)
  have hM_bdd : ∀ t : ℝ, BddAbove (Set.range fun k : ℕ ↦ ⟪σ k t, c t⟫_ℝ) := fun t ↦ by
    obtain ⟨R, hR⟩ := (hΦ_comp t).isBounded.exists_norm_le
    refine ⟨max R 0 * ‖c t‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hR _ (hσ_mem k t)).trans (le_max_left _ _)) (norm_nonneg _))
  have hM_ge : ∀ t : ℝ, ∀ v ∈ Φ t, ⟪v, c t⟫_ℝ ≤ M t := fun t v hv ↦ by
    rw [hσ_dense t] at hv
    by_contra! hlt
    set ε : ℝ := (⟪v, c t⟫_ℝ - M t) / (‖c t‖ + 1)
    have hε : 0 < ε := div_pos (sub_pos.2 hlt) (by positivity)
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.1 hv ε hε
    have hle_k : ⟪σ k t, c t⟫_ℝ ≤ M t := le_ciSup (hM_bdd t) k
    have hdiff : |⟪v, c t⟫_ℝ - ⟪σ k t, c t⟫_ℝ| < ε * (‖c t‖ + 1) := by
      rw [← inner_sub_left]
      calc |⟪v - σ k t, c t⟫_ℝ| ≤ ‖v - σ k t‖ * ‖c t‖ := abs_real_inner_le_norm _ _
        _ = dist v (σ k t) * ‖c t‖ := by rw [dist_eq_norm]
        _ ≤ ε * ‖c t‖ := mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
        _ < ε * (‖c t‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε
    have heq : ε * (‖c t‖ + 1) = ⟪v, c t⟫_ℝ - M t := by dsimp [ε]; field_simp
    linarith [(abs_lt.1 (heq ▸ hdiff)).2]
  have hargmax_eq : ∀ t : ℝ, argmaxFiber Φ c t = {v ∈ Φ t | M t ≤ ⟪v, c t⟫_ℝ} := fun t ↦ by
    ext v
    simp only [argmaxFiber, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦
      ⟨fun h ↦ ciSup_le fun k ↦ h _ (hσ_mem k t), fun h u hu ↦ (hM_ge t u hu).trans h⟩
  have hmeas_arg : IsEffrosMeasurable (argmaxFiber Φ c) := fun U hU ↦ by
    obtain ⟨ι, hι, K, hK_comp, hU_eq⟩ := exists_countable_compact_cover_open U hU
    have heq : SetValuedMap.preimage (argmaxFiber Φ c) U =
        ⋃ i : ι, {t : ℝ | (argmaxFiber Φ c t ∩ K i).Nonempty} := by
      ext t
      simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Set.Nonempty,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨v, hv_arg, hvU⟩
        rw [hU_eq, Set.mem_iUnion] at hvU
        obtain ⟨i, hvi⟩ := hvU
        exact ⟨i, v, hv_arg, hvi⟩
      · rintro ⟨i, v, hv_arg, hvi⟩
        exact ⟨v, hv_arg, by rw [hU_eq, Set.mem_iUnion]; exact ⟨i, hvi⟩⟩
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦ ?_
    by_cases hKne : (K i).Nonempty
    · have hset : {t : ℝ | (argmaxFiber Φ c t ∩ K i).Nonempty} =
          ⋂ m : ℕ, ⋃ k : ℕ,
            {t : ℝ | Metric.infDist (σ k t) (K i) < 1 / ((m : ℝ) + 1) ∧
              M t - 1 / ((m : ℝ) + 1) < ⟪σ k t, c t⟫_ℝ} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
        constructor
        · rintro ⟨v, hv_arg, hvK⟩ m
          have hvM : M t ≤ ⟪v, c t⟫_ℝ := by
            have hv' := hv_arg
            rw [hargmax_eq t] at hv'
            exact hv'.2
          set r : ℝ := min (1 / ((m : ℝ) + 1)) ((1 / ((m : ℝ) + 1)) / (‖c t‖ + 1))
          have hr : 0 < r := lt_min (by positivity) (by positivity)
          have hv_cl : v ∈ closure (Set.range fun k : ℕ ↦ σ k t) := hσ_dense t ▸ hv_arg.1
          obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.1 hv_cl r hr
          refine ⟨k, ?_, ?_⟩
          · exact (Metric.infDist_le_dist_of_mem hvK).trans_lt
              ((dist_comm (σ k t) v ▸ hk).trans_le (min_le_left _ _))
          · have hdiff : ⟪v, c t⟫_ℝ - ⟪σ k t, c t⟫_ℝ < 1 / ((m : ℝ) + 1) := by
              rw [← inner_sub_left]
              calc ⟪v - σ k t, c t⟫_ℝ ≤ ‖v - σ k t‖ * ‖c t‖ := real_inner_le_norm _ _
                _ = dist v (σ k t) * ‖c t‖ := by rw [dist_eq_norm]
                _ ≤ r * ‖c t‖ := mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
                _ ≤ ((1 / ((m : ℝ) + 1)) / (‖c t‖ + 1)) * ‖c t‖ :=
                    mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
                _ < ((1 / ((m : ℝ) + 1)) / (‖c t‖ + 1)) * (‖c t‖ + 1) :=
                    mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
                _ = 1 / ((m : ℝ) + 1) := div_mul_cancel₀ _ (by positivity)
            linarith
        · intro hall
          choose k hk_dist hk_val using hall
          obtain ⟨v, hvΦ, φ, hφ_mono, hφ_lim⟩ :=
            (hΦ_comp t).isSeqCompact fun m ↦ hσ_mem (k m) t
          have hlim_zero : Tendsto (fun j : ℕ ↦ 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
          have hvK : v ∈ K i := by
            have hlim_dist : Tendsto (fun j ↦ Metric.infDist (σ (k (φ j)) t) (K i))
                atTop (𝓝 (Metric.infDist v (K i))) :=
              ((Metric.lipschitz_infDist_pt (K i)).continuous.continuousAt.tendsto).comp hφ_lim
            have hdist_le : Metric.infDist v (K i) ≤ 0 :=
              le_of_tendsto_of_tendsto' hlim_dist hlim_zero fun j ↦ (hk_dist (φ j)).le
            have hdist0 : Metric.infDist v (K i) = 0 := le_antisymm hdist_le Metric.infDist_nonneg
            exact ((hK_comp i).isClosed.mem_iff_infDist_zero hKne).2 hdist0
          have hv_max : M t ≤ ⟪v, c t⟫_ℝ := by
            have hlim_in : Tendsto (fun j ↦ ⟪σ (k (φ j)) t, c t⟫_ℝ) atTop (𝓝 ⟪v, c t⟫_ℝ) :=
              ((innerSL ℝ (c t)).continuous.congr
                (fun x ↦ real_inner_comm _ _)).continuousAt.tendsto.comp hφ_lim
            have hlim_M : Tendsto (fun j : ℕ ↦ M t - 1 / ((φ j : ℝ) + 1)) atTop (𝓝 (M t)) := by
              simpa using tendsto_const_nhds.sub hlim_zero
            exact le_of_tendsto_of_tendsto' hlim_M hlim_in fun j ↦ (hk_val (φ j)).le
          exact ⟨v, by rw [hargmax_eq t]; exact ⟨hvΦ, hv_max⟩, hvK⟩
      rw [hset]
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun k ↦ ?_
      have hm1 : Measurable (fun t ↦ Metric.infDist (σ k t) (K i)) :=
        (Metric.lipschitz_infDist_pt (K i)).continuous.measurable.comp (hσ_meas k)
      have hm2 : Measurable (fun t ↦ ⟪σ k t, c t⟫_ℝ) :=
        continuous_inner.measurable.comp ((hσ_meas k).prodMk hc)
      exact (measurableSet_lt hm1 measurable_const).inter
        (measurableSet_lt (hM_meas.sub measurable_const) hm2)
    · have hempty : {t : ℝ | (argmaxFiber Φ c t ∩ K i).Nonempty} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨v, _, hvK⟩
        exact hKne ⟨v, hvK⟩
      rw [hempty]
      exact MeasurableSet.empty
  have hne' : ∀ t : ℝ, (argmaxFiber Φ c t).Nonempty :=
    fun t ↦ argmaxFiber_nonempty (hΦ_ne t) (hΦ_comp t)
  have hcl' : ∀ t : ℝ, IsClosed (argmaxFiber Φ c t) :=
    fun t ↦ (isCompact_argmaxFiber (hΦ_comp t)).isClosed
  obtain ⟨v, hv_meas, hv_mem⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable hne' hcl' hmeas_arg
  refine ⟨v, hv_meas, fun t ht ↦ ?_⟩
  have hmt := hv_mem t
  simpa [argmaxFiber, Φ, iccExtension_of_mem ht] using hmt

/-- Borel measurable `argmin` selector for `v ↦ ⟪v, c t⟫_ℝ` over `F t` when `F` is compact-valued,
its trivial extension off `[a, b]` is Effros measurable, and `c` is Borel measurable. -/
theorem exists_measurable_argmin_of_isEffrosMeasurable {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} {F : ℝ → Set E} {c : ℝ → E}
    (hne : ∀ t ∈ Set.Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (F t))
    (hmeas : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then F t else {(0 : E)}))
    (hc : Measurable c) :
    ∃ w : ℝ → E, Measurable w ∧
      ∀ t ∈ Set.Icc a b, w t ∈ F t ∧ ∀ u ∈ F t, ⟪w t, c t⟫_ℝ ≤ ⟪u, c t⟫_ℝ := by
  obtain ⟨w, hw_meas, hw_prop⟩ := exists_measurable_argmax_of_isEffrosMeasurable
    hne hcomp hmeas hc.neg
  refine ⟨w, hw_meas, fun t ht ↦ ⟨(hw_prop t ht).1, fun u hu ↦ ?_⟩⟩
  have hle := (hw_prop t ht).2 u hu
  simp only [Pi.neg_apply, inner_neg_right, neg_le_neg_iff] at hle
  exact hle

/-- Borel measurable `argmax` selector for `v ↦ ⟪v, c t⟫_ℝ` over `F t` when `F` is compact-valued
and upper continuous off a finite set `S` and `c` is continuous off a finite set `Sc`. -/
theorem exists_measurable_argmax_of_isUpperContinuousOn_diff_finite {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} {S Sc : Set ℝ} (hS : S.Finite) (hSc : Sc.Finite) {F : ℝ → Set E} {c : ℝ → E}
    (hne : ∀ t ∈ Set.Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (F t))
    (hupper : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b \ S) F)
    (hc : ContinuousOn c (Set.Icc a b \ Sc)) :
    ∃ v : ℝ → E, Measurable v ∧
      ∀ t ∈ Set.Icc a b, v t ∈ F t ∧ ∀ u ∈ F t, ⟪u, c t⟫_ℝ ≤ ⟪v t, c t⟫_ℝ := by
  classical
  set S' : Set ℝ := S ∪ Sc
  have hS' : S'.Finite := hS.union hSc
  set T : Set ℝ := Set.Icc a b \ S'
  have hupper_T : PaperLib.VariationalAnalysis.IsUpperContinuousOn T F := fun t ht ↦ by
    have htS : t ∈ Set.Icc a b \ S := ⟨ht.1, fun h ↦ ht.2 (Or.inl h)⟩
    obtain ⟨_, hU⟩ := hupper t htS
    refine ⟨ht, fun V hV hFV ↦ ?_⟩
    obtain ⟨U, hU_nhds, hsub⟩ := hU V hV hFV
    exact ⟨U, hU_nhds, fun s hs ↦ hsub s ⟨hs.1, ⟨hs.2.1, fun h ↦ hs.2.2 (Or.inl h)⟩⟩⟩
  have hseq : PaperLib.VariationalAnalysis.IsSeqCompactMapOn T F :=
    PaperLib.VariationalAnalysis.isSeqCompactMapOn_iff_isUpperContinuousOn_and_isCompactValuedOn.2
      ⟨hupper_T, fun t ht ↦ hcomp t ht.1⟩
  have hgraph := PaperLib.VariationalAnalysis.isGraphClosedOn_iff.1 hseq.isGraphClosedOn
  have hcT : Continuous (fun t : T ↦ c t.1) :=
    continuousOn_iff_continuous_domRestrict.1
      (hc.mono fun t ht ↦ ⟨ht.1, fun h ↦ ht.2 (Or.inr h)⟩)
  have hclosed_super : ∀ (K : Set E), IsCompact K → ∀ r : ℝ,
      IsClosed {t : T | ∃ v ∈ F t.1 ∩ K, r ≤ ⟪v, c t.1⟫_ℝ} := fun K hK r ↦ by
    let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
    let B : Set (T × K) := {p | (p.2 : E) ∈ F p.1.1 ∧ r ≤ ⟪(p.2 : E), c p.1.1⟫_ℝ}
    have hB_closed : IsClosed B :=
      (hgraph.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).inter
        (isClosed_le continuous_const
          (Continuous.inner (𝕜 := ℝ)
            (continuous_subtype_val.comp continuous_snd) (hcT.comp continuous_fst)))
    have him : Prod.fst '' B = {t : T | ∃ v ∈ F t.1 ∩ K, r ≤ ⟪v, c t.1⟫_ℝ} := by
      ext t
      simp only [Set.mem_image, Prod.exists, Set.mem_ofPred_eq, Set.mem_inter_iff, B]
      exact ⟨fun ⟨_, v, ⟨hvF, hr⟩, rfl⟩ ↦ ⟨v.1, ⟨hvF, v.2⟩, hr⟩,
        fun ⟨v, ⟨hvF, hvK⟩, hr⟩ ↦ ⟨t, ⟨v, hvK⟩, ⟨hvF, hr⟩, rfl⟩⟩
    rw [← him]
    exact isClosedMap_fst_of_compactSpace B hB_closed
  have hmeas_T : ∀ K : Set E, IsCompact K →
      MeasurableSet {t : T | (argmaxFiber F c t.1 ∩ K).Nonempty} := fun K hK ↦ by
    let D : Set T := {t : T | (F t.1 ∩ K).Nonempty}
    have hD_meas : MeasurableSet D :=
      (isClosed_preimage_compact_of_isUpperContinuousOn (T := T)
        (fun t ht ↦ hcomp t ht.1) hupper_T hK).measurableSet
    let E_q : ℚ → Set T := fun q ↦
      (⋃ n : ℕ, {t : T | ∃ v ∈ F t.1 ∩ Metric.closedBall (0 : E) (n : ℝ),
          (q : ℝ) ≤ ⟪v, c t.1⟫_ℝ})ᶜ ∪
        {t : T | ∃ v ∈ F t.1 ∩ K, (q : ℝ) ≤ ⟪v, c t.1⟫_ℝ}
    have hEq_meas : ∀ q : ℚ, MeasurableSet (E_q q) := fun q ↦
      (MeasurableSet.iUnion fun n : ℕ ↦
        (hclosed_super _ (isCompact_closedBall (0 : E) (n : ℝ)) (q : ℝ)).measurableSet).compl.union
        (hclosed_super K hK (q : ℝ)).measurableSet
    have heq_set : {t : T | (argmaxFiber F c t.1 ∩ K).Nonempty} = D ∩ ⋂ q : ℚ, E_q q := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union,
        Set.mem_compl_iff, Set.mem_iUnion, E_q, D]
      constructor
      · rintro ⟨v, hv_arg, hvK⟩
        refine ⟨⟨v, hv_arg.1, hvK⟩, fun q ↦ ?_⟩
        by_cases hq : ∃ u ∈ F t.1, (q : ℝ) ≤ ⟪u, c t.1⟫_ℝ
        · right
          obtain ⟨u, huF, hqu⟩ := hq
          exact ⟨v, ⟨hv_arg.1, hvK⟩, hqu.trans (hv_arg.2 u huF)⟩
        · left
          rintro ⟨n, u, ⟨huF, _⟩, hqu⟩
          exact hq ⟨u, huF, hqu⟩
      · rintro ⟨⟨v₀, hv₀F, hv₀K⟩, hq_all⟩
        have hcomp_inter : IsCompact (F t.1 ∩ K) := (hcomp t.1 t.2.1).inter_right hK.isClosed
        obtain ⟨v, hv_inter, hv_max⟩ := hcomp_inter.exists_isMaxOn ⟨v₀, hv₀F, hv₀K⟩
          ((innerSL ℝ (c t.1)).continuous.congr (fun x ↦ real_inner_comm _ _)).continuousOn
        refine ⟨v, ⟨hv_inter.1, fun u huF ↦ ?_⟩, hv_inter.2⟩
        by_contra! hlt
        obtain ⟨q, hqv, hqu⟩ := exists_rat_btwn hlt
        obtain ⟨n, hn⟩ := exists_nat_gt ‖u‖
        have hball : u ∈ Metric.closedBall (0 : E) (n : ℝ) := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hn.le
        rcases hq_all q with hleft | hright
        · exact hleft ⟨n, u, ⟨huF, hball⟩, hqu.le⟩
        · obtain ⟨w, hw_inter, hqw⟩ := hright
          have hle : ⟪w, c t.1⟫_ℝ ≤ ⟪v, c t.1⟫_ℝ := hv_max hw_inter
          linarith
    rw [heq_set]
    exact hD_meas.inter (MeasurableSet.iInter hEq_meas)
  have hmeas_ext : IsEffrosMeasurable (iccExtension a b (argmaxFiber F c) (0 : E)) := by
    intro U hU
    exact measurableSet_preimage_on_compl_countable hS'.countable hmeas_T 0 U hU
  have hne' : ∀ t : ℝ, (iccExtension a b (argmaxFiber F c) (0 : E) t).Nonempty := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · rw [iccExtension_of_mem ht]; exact argmaxFiber_nonempty (hne t ht) (hcomp t ht)
    · rw [iccExtension_of_notMem ht]; exact ⟨0, rfl⟩
  have hcl' : ∀ t : ℝ, IsClosed (iccExtension a b (argmaxFiber F c) (0 : E) t) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · rw [iccExtension_of_mem ht]; exact (isCompact_argmaxFiber (hcomp t ht)).isClosed
    · rw [iccExtension_of_notMem ht]; exact isClosed_singleton
  obtain ⟨v, hv_meas, hv_mem⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable hne' hcl' hmeas_ext
  refine ⟨v, hv_meas, fun t ht ↦ ?_⟩
  have hmt := hv_mem t
  rwa [iccExtension_of_mem ht] at hmt

/-- Borel measurable `argmin` selector for `v ↦ ⟪v, c t⟫_ℝ` over `F t` when `F` is compact-valued
and upper continuous off a finite set `S` and `c` is continuous off a finite set `Sc`. -/
theorem exists_measurable_argmin_of_isUpperContinuousOn_diff_finite {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} {S Sc : Set ℝ} (hS : S.Finite) (hSc : Sc.Finite) {F : ℝ → Set E} {c : ℝ → E}
    (hne : ∀ t ∈ Set.Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (F t))
    (hupper : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b \ S) F)
    (hc : ContinuousOn c (Set.Icc a b \ Sc)) :
    ∃ w : ℝ → E, Measurable w ∧
      ∀ t ∈ Set.Icc a b, w t ∈ F t ∧ ∀ u ∈ F t, ⟪w t, c t⟫_ℝ ≤ ⟪u, c t⟫_ℝ := by
  obtain ⟨w, hw_meas, hw_prop⟩ := exists_measurable_argmax_of_isUpperContinuousOn_diff_finite
    hS hSc hne hcomp hupper hc.neg
  refine ⟨w, hw_meas, fun t ht ↦ ⟨(hw_prop t ht).1, fun u hu ↦ ?_⟩⟩
  have hle := (hw_prop t ht).2 u hu
  simp only [Pi.neg_apply, inner_neg_right, neg_le_neg_iff] at hle
  exact hle

/-- Specialization of measurable `argmax` selection to `g : PiecewiseContIcc E a b hab`. -/
theorem exists_measurable_argmax_piecewiseContIcc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} {hab : a < b} {S : Set ℝ} (hS : S.Finite) {F : ℝ → Set E}
    (hne : ∀ t ∈ Set.Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (F t))
    (hupper : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b \ S) F)
    (g : PiecewiseContIcc E a b hab) :
    ∃ v : ℝ → E, Measurable v ∧
      ∀ t ∈ Set.Icc a b, v t ∈ F t ∧ ∀ u ∈ F t, ⟪u, g.extend t⟫_ℝ ≤ ⟪v t, g.extend t⟫_ℝ := by
  obtain ⟨Sc, hSc, hcont⟩ := g.isRegulatedPiecewiseContOn_extend.2.1
  exact exists_measurable_argmax_of_isUpperContinuousOn_diff_finite hS hSc hne hcomp hupper hcont

/-- Specialization of measurable `argmin` selection to `g : PiecewiseContIcc E a b hab`. -/
theorem exists_measurable_argmin_piecewiseContIcc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} {hab : a < b} {S : Set ℝ} (hS : S.Finite) {F : ℝ → Set E}
    (hne : ∀ t ∈ Set.Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Set.Icc a b, IsCompact (F t))
    (hupper : PaperLib.VariationalAnalysis.IsUpperContinuousOn (Set.Icc a b \ S) F)
    (g : PiecewiseContIcc E a b hab) :
    ∃ w : ℝ → E, Measurable w ∧
      ∀ t ∈ Set.Icc a b, w t ∈ F t ∧ ∀ u ∈ F t, ⟪w t, g.extend t⟫_ℝ ≤ ⟪u, g.extend t⟫_ℝ := by
  obtain ⟨Sc, hSc, hcont⟩ := g.isRegulatedPiecewiseContOn_extend.2.1
  exact exists_measurable_argmin_of_isUpperContinuousOn_diff_finite hS hSc hne hcomp hupper hcont

private lemma parallelogram_proj_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hconv : Convex ℝ K) {u₁ u₂ w : E} (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (d : ℝ) (hd0 : 0 ≤ d) (hd : ∀ u ∈ K, d ≤ ‖u + w‖) :
    ‖u₁ - u₂‖ ^ 2 ≤ 2 * ‖u₁ + w‖ ^ 2 + 2 * ‖u₂ + w‖ ^ 2 - 4 * d ^ 2 := by
  have hmid : (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ ∈ K :=
    hconv hu₁ hu₂ (by norm_num) (by norm_num) (by norm_num)
  have hd_mid : d ^ 2 ≤ ‖((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) + w‖ ^ 2 :=
    pow_le_pow_left₀ hd0 (hd _ hmid) 2
  have hpar := parallelogram_law_with_norm ℝ (u₁ + w) (u₂ + w)
  have hadd : (u₁ + w) + (u₂ + w) = (2 : ℝ) • (((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) + w) := by
    module
  have hsub : (u₁ + w) - (u₂ + w) = u₁ - u₂ := by abel
  rw [hadd, hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hpar
  linarith [show
    (2 * ‖((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) + w‖) ^ 2 =
      4 * ‖((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) + w‖ ^ 2 by ring]

/-- Existence of a Borel measurable nearest-point selector `vbar t ∈ F t` minimizing
`v ↦ ‖v + w t‖²` at every `t ∈ [a, b]` for any Effros-measurable convex closed-valued map `F`
and measurable `w`. -/
theorem exists_measurable_nearest_of_isEffrosMeasurable {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} {F : ℝ → Set E} {w : ℝ → E}
    (hne : ∀ t ∈ Set.Icc a b, (F t).Nonempty)
    (hconv : ∀ t ∈ Set.Icc a b, Convex ℝ (F t))
    (hclosed : ∀ t ∈ Set.Icc a b, IsClosed (F t))
    (hmeas : IsEffrosMeasurable (fun t ↦ if t ∈ Set.Icc a b then F t else {(0 : E)}))
    (hw : Measurable w) :
    ∃ v : ℝ → E, Measurable v ∧
      ∀ t ∈ Set.Icc a b, v t ∈ F t ∧ ∀ u ∈ F t, ‖v t + w t‖ ^ 2 ≤ ‖u + w t‖ ^ 2 := by
  classical
  let Φ : ℝ → Set E := fun t ↦ if t ∈ Set.Icc a b then F t else {(0 : E)}
  have hΦ_ne : ∀ t, (Φ t).Nonempty := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Φ, ite_eq_left ht]; exact hne t ht
    · simp only [Φ, ite_eq_right ht]; exact ⟨0, rfl⟩
  have hΦ_cl : ∀ t, IsClosed (Φ t) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Φ, ite_eq_left ht]; exact hclosed t ht
    · simp only [Φ, ite_eq_right ht]; exact isClosed_singleton
  have hΦ_conv : ∀ t, Convex ℝ (Φ t) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · simp only [Φ, ite_eq_left ht]; exact hconv t ht
    · simp only [Φ, ite_eq_right ht]; exact convex_singleton 0
  obtain ⟨σ, hσ_meas, hσ_mem, hσ_dense⟩ := exists_castaing_seq hΦ_ne hΦ_cl hmeas
  let d : ℝ → ℝ := fun t ↦ ⨅ k : ℕ, ‖σ k t + w t‖
  have hd_meas : Measurable d :=
    Measurable.iInf fun k ↦ ((hσ_meas k).add hw).norm
  have hd_nonneg : ∀ t, 0 ≤ d t := fun t ↦ le_ciInf fun k ↦ norm_nonneg _
  have hd_le : ∀ t, ∀ u ∈ Φ t, d t ≤ ‖u + w t‖ := fun t u hu ↦ by
    rw [hσ_dense t] at hu
    by_contra! hlt
    set ε : ℝ := d t - ‖u + w t‖
    have hε : 0 < ε := sub_pos.2 hlt
    obtain ⟨_, ⟨k, rfl⟩, hk_dist⟩ := Metric.mem_closure_iff.1 hu ε hε
    have hk_norm : ‖σ k t + w t‖ < d t := by
      have htri : ‖σ k t + w t‖ ≤ ‖u + w t‖ + ‖u - σ k t‖ := by
        calc ‖σ k t + w t‖ = ‖(u + w t) - (u - σ k t)‖ := by abel_nf
          _ ≤ ‖u + w t‖ + ‖u - σ k t‖ := norm_sub_le _ _
      rw [dist_eq_norm] at hk_dist
      linarith
    exact (ciInf_le (f := fun j : ℕ ↦ ‖σ j t + w t‖)
      ⟨(0 : ℝ), by rintro _ ⟨j, rfl⟩; exact norm_nonneg _⟩ k).not_gt hk_norm
  have hex_k : ∀ (n : ℕ) (t : ℝ), ∃ k : ℕ, ‖σ k t + w t‖ < d t + 1 / ((n : ℝ) + 1) :=
    fun n t ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      by_contra! hge
      have hle : d t + 1 / ((n : ℝ) + 1) ≤ d t := le_ciInf hge
      linarith
  let idx : ℕ → ℝ → ℕ := fun n t ↦ Nat.find (hex_k n t)
  let seq : ℕ → ℝ → E := fun n t ↦ σ (idx n t) t
  have hseq_meas : ∀ n, Measurable (seq n) := fun n A hA ↦ by
    have heq : seq n ⁻¹' A = ⋃ k : ℕ, {t | idx n t = k} ∩ (σ k ⁻¹' A) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, seq]
      exact ⟨fun h ↦ ⟨idx n t, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ (hσ_meas k hA)
    have hidx_eq : {t | idx n t = k} =
        {t | ‖σ k t + w t‖ < d t + 1 / ((n : ℝ) + 1)} ∩
          ⋂ j < k, {t | ‖σ j t + w t‖ < d t + 1 / ((n : ℝ) + 1)}ᶜ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, idx,
        Nat.find_eq_iff]
    rw [hidx_eq]
    refine (measurableSet_lt ((hσ_meas k).add hw).norm
      (hd_meas.add measurable_const)).inter (MeasurableSet.biInter (Set.to_countable _)
        fun j _ ↦ (measurableSet_lt ((hσ_meas j).add hw).norm
          (hd_meas.add measurable_const)).compl)
  have hex_proj : ∀ t : ℝ, ∃ v ∈ Φ t, ‖v + w t‖ = d t ∧
      ∀ u ∈ Φ t, ‖v + w t‖ ≤ ‖u + w t‖ := fun t ↦ by
    obtain ⟨v, hv, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex (hΦ_ne t)
      (hΦ_cl t).isComplete (hΦ_conv t) (-w t)
    have hv_le : ∀ u ∈ Φ t, ‖v + w t‖ ≤ ‖u + w t‖ := fun u hu ↦ by
      have h1 : ‖(-w t) - v‖ = ‖v + w t‖ := by rw [← norm_neg]; congr 1; abel
      have h2 : ‖(-w t) - u‖ = ‖u + w t‖ := by rw [← norm_neg]; congr 1; abel
      rw [← h1, hv_min, ← h2]
      exact ciInf_le ⟨(0 : ℝ), by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ (⟨u, hu⟩ : Φ t)
    have hdv : ‖v + w t‖ = d t := by
      refine le_antisymm ?_ (hd_le t v hv)
      refine le_ciInf fun k ↦ hv_le _ (hσ_mem k t)
    exact ⟨v, hv, hdv, hv_le⟩
  let vbar : ℝ → E := fun t ↦ (hex_proj t).choose
  have hvbar_spec : ∀ t, vbar t ∈ Φ t ∧ ‖vbar t + w t‖ = d t ∧
      ∀ u ∈ Φ t, ‖vbar t + w t‖ ≤ ‖u + w t‖ := fun t ↦ (hex_proj t).choose_spec
  have hlim : ∀ t : ℝ, Tendsto (fun n ↦ seq n t) atTop (𝓝 (vbar t)) := fun t ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (d t + 1) / (ε ^ 2 / 4) + 1)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hseq_mem : seq n t ∈ Φ t := hσ_mem _ t
    have hseq_lt : ‖seq n t + w t‖ < d t + 1 / ((n : ℝ) + 1) := Nat.find_spec (hex_k n t)
    have hpar := parallelogram_proj_bound (hΦ_conv t) hseq_mem (hvbar_spec t).1 (d t) (hd_nonneg t)
      (hd_le t)
    have h2 : ‖vbar t + w t‖ = d t := (hvbar_spec t).2.1
    have h1_le : ‖seq n t + w t‖ ^ 2 ≤ (d t + 1 / ((n : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hseq_lt.le 2
    have hbound : ‖seq n t - vbar t‖ ^ 2 ≤
        2 * (d t + 1 / ((n : ℝ) + 1)) ^ 2 + 2 * (d t) ^ 2 - 4 * (d t) ^ 2 := by
      rw [h2] at hpar; linarith
    have hsimpl : 2 * (d t + 1 / ((n : ℝ) + 1)) ^ 2 + 2 * (d t) ^ 2 - 4 * (d t) ^ 2 =
        4 * d t * (1 / ((n : ℝ) + 1)) + 2 * (1 / ((n : ℝ) + 1)) ^ 2 := by ring
    have hinv_nonneg : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hinv_le_1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hn1
    have hinv_sq : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by nlinarith
    have hn_gt : (2 * (d t + 1) / (ε ^ 2 / 4)) < (n : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ n := Nat.cast_le.2 ((le_max_left N 1).trans hn)
      linarith
    have hd1 : 0 < d t + 1 := by linarith [hd_nonneg t]
    have hinv_lt : 1 / ((n : ℝ) + 1) < ε ^ 2 / (8 * (d t + 1)) := by
      have h1 : 1 / (ε ^ 2 / (8 * (d t + 1))) = 2 * (d t + 1) / (ε ^ 2 / 4) := by
        field_simp; ring
      rw [one_div_lt (by positivity) (by positivity), h1]
      exact hn_gt
    have hsq_lt : ‖seq n t - vbar t‖ ^ 2 < ε ^ 2 := by
      have hcomb : 4 * d t * (1 / ((n : ℝ) + 1)) + 2 * (1 / ((n : ℝ) + 1)) ^ 2 ≤
          (4 * (d t + 1)) * (1 / ((n : ℝ) + 1)) := by
        nlinarith [hd_nonneg t, hinv_sq]
      have h4 : (4 * (d t + 1)) * (ε ^ 2 / (8 * (d t + 1))) = ε ^ 2 / 2 := by
        have hne : d t + 1 ≠ 0 := by linarith [hd_nonneg t]
        field_simp [hne]; ring
      have hpos_m : 0 < 4 * (d t + 1) := by linarith [hd_nonneg t]
      nlinarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  refine ⟨vbar, measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.2 hlim), fun t ht ↦ ?_⟩
  have hv_mem := (hvbar_spec t).1
  rw [show Φ t = F t from ite_eq_left ht] at hv_mem
  refine ⟨hv_mem, fun u hu ↦ ?_⟩
  have hu_mem : u ∈ Φ t := by rw [show Φ t = F t from ite_eq_left ht]; exact hu
  exact pow_le_pow_left₀ (norm_nonneg _) ((hvbar_spec t).2.2 u hu_mem) 2

end BoundednessAndSelection

/-! ### Part 2: Integral $L^2$-Selector Sets and Weak-* Compactness -/

section IntegralSelectors

/-- $L^2([a, b], E)$-selector set of bounded Borel measurable selectors `v t ∈ F t` on `[a, b]`.
-/
def integralLpSelectors {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (F : ℝ → Set E) (a b : ℝ) : Set (Lp E 2 (volume.restrict (Set.Icc a b))) :=
  {u : Lp E 2 (volume.restrict (Set.Icc a b)) |
    ∃ v : ℝ → E, Measurable v ∧ (∃ M, ∀ t ∈ Set.Icc a b, ‖v t‖ ≤ M) ∧
      (∀ t ∈ Set.Icc a b, v t ∈ F t) ∧ u =ᵐ[volume.restrict (Set.Icc a b)] v}

lemma integralLpSelectors_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (F : ℝ → Set E) (a b : ℝ) :
    integralLpSelectors F a b =
      {u : Lp E 2 (volume.restrict (Set.Icc a b)) |
        ∃ v : ℝ → E, Measurable v ∧ (∃ M, ∀ t ∈ Set.Icc a b, ‖v t‖ ≤ M) ∧
          (∀ t ∈ Set.Icc a b, v t ∈ F t) ∧ u =ᵐ[volume.restrict (Set.Icc a b)] v} := rfl

@[simp, grind =] lemma mem_integralLpSelectors_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {F : ℝ → Set E} {a b : ℝ}
    {u : Lp E 2 (volume.restrict (Set.Icc a b))} :
    u ∈ integralLpSelectors F a b ↔
      ∃ v : ℝ → E, Measurable v ∧ (∃ M, ∀ t ∈ Set.Icc a b, ‖v t‖ ≤ M) ∧
        (∀ t ∈ Set.Icc a b, v t ∈ F t) ∧ u =ᵐ[volume.restrict (Set.Icc a b)] v := Iff.rfl

/-- Dual-space selector set in `StrongDual ℝ (PiecewiseContIcc E a b hab)` corresponding to
`integralLpSelectors F a b` under the dense $L^2$-dual isometric equivalence. -/
noncomputable def integralDualSelectors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (F : ℝ → Set E) (a b : ℝ) (hab : a < b) :
    Set (StrongDual ℝ (PiecewiseContIcc E a b hab)) :=
  (denseLinearIsometryDualEquiv (PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b)
    (hab := hab)) PiecewiseContIcc.toLpIsometry_denseRange).symm '' integralLpSelectors F a b

lemma integralDualSelectors_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (F : ℝ → Set E) (a b : ℝ) (hab : a < b) :
    integralDualSelectors F a b hab =
      (denseLinearIsometryDualEquiv (PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b)
        (hab := hab)) PiecewiseContIcc.toLpIsometry_denseRange).symm ''
        integralLpSelectors F a b := rfl

@[simp, grind =] lemma mem_integralDualSelectors_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {F : ℝ → Set E} {a b : ℝ} {hab : a < b}
    {η : StrongDual ℝ (PiecewiseContIcc E a b hab)} :
    η ∈ integralDualSelectors F a b hab ↔
      ∃ u ∈ integralLpSelectors F a b,
        (denseLinearIsometryDualEquiv (PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b)
          (hab := hab)) PiecewiseContIcc.toLpIsometry_denseRange).symm u = η := Iff.rfl

/-- Every bounded measurable selector `v` of `F` on `[a, b]` induces an element of
`integralLpSelectors F a b`. -/
lemma memLp_toLp_mem_integralLpSelectors {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {F : ℝ → Set E} {a b : ℝ} {v : ℝ → E}
    (hv_meas : Measurable v) (hv_bdd : ∃ M, ∀ t ∈ Set.Icc a b, ‖v t‖ ≤ M)
    (hv_mem : ∀ t ∈ Set.Icc a b, v t ∈ F t) :
    ∃ u ∈ integralLpSelectors F a b, u =ᵐ[volume.restrict (Set.Icc a b)] v := by
  obtain ⟨M, hM⟩ := hv_bdd
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hmem : MemLp v 2 (volume.restrict (Set.Icc a b)) :=
    MemLp.of_bound hv_meas.aestronglyMeasurable M
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hM t ht)
  exact ⟨hmem.toLp v, ⟨v, hv_meas, ⟨M, hM⟩, hv_mem, hmem.coeFn_toLp⟩, hmem.coeFn_toLp⟩

/-- Evaluation of a dual functional `η ∈ integralDualSelectors F a b hab` induced by a bounded
measurable selector `v` on `[a, b]` as an interval integral. -/
lemma eval_integralDualSelectors_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ℝ} {hab : a < b}
    {u : Lp E 2 (volume.restrict (Set.Icc a b))} {v : ℝ → E}
    (hu : u =ᵐ[volume.restrict (Set.Icc a b)] v) (g : PiecewiseContIcc E a b hab) :
    (denseLinearIsometryDualEquiv (PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b)
      (hab := hab)) PiecewiseContIcc.toLpIsometry_denseRange).symm u g =
      ∫ t in a..b, ⟪v t, g.extend t⟫_ℝ := by
  rw [denseLinearIsometryDualEquiv_symm_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, LinearIsometry.coe_toContinuousLinearMap,
    PiecewiseContIcc.toLpIsometry_apply, L2.inner_def]
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      ⟪(u : ℝ → E) t, (PiecewiseContIcc.toLp g : ℝ → E) t⟫_ℝ = ⟪v t, g.extend t⟫_ℝ := by
    filter_upwards [hu, g.toLp_ae_eq] with t htu htg
    rw [htu, htg]
  rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]

/-- Convexity of `integralLpSelectors F a b` when each fiber `F t` is convex on `[a, b]`. -/
lemma convex_integralLpSelectors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {F : ℝ → Set E} {a b : ℝ} (hconv : ∀ t ∈ Set.Icc a b, Convex ℝ (F t)) :
    Convex ℝ (integralLpSelectors F a b) := by
  rintro u₁ ⟨v₁, hv₁_m, ⟨M₁, hM₁⟩, hv₁_F, hu₁⟩ u₂ ⟨v₂, hv₂_m, ⟨M₂, hM₂⟩, hv₂_F, hu₂⟩
    c₁ c₂ hc₁ hc₂ hc
  refine ⟨fun t ↦ c₁ • v₁ t + c₂ • v₂ t,
    (hv₁_m.const_smul c₁).add (hv₂_m.const_smul c₂),
    ⟨|c₁| * M₁ + |c₂| * M₂, fun t ht ↦ ?_⟩,
    fun t ht ↦ hconv t ht (hv₁_F t ht) (hv₂_F t ht) hc₁ hc₂ hc, ?_⟩
  · calc ‖c₁ • v₁ t + c₂ • v₂ t‖
        ≤ ‖c₁ • v₁ t‖ + ‖c₂ • v₂ t‖ := norm_add_le _ _
      _ = |c₁| * ‖v₁ t‖ + |c₂| * ‖v₂ t‖ := by simp [norm_smul]
      _ ≤ |c₁| * M₁ + |c₂| * M₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (hM₁ t ht) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hM₂ t ht) (abs_nonneg _))
  · filter_upwards [hu₁, hu₂, Lp.coeFn_add (c₁ • u₁) (c₂ • u₂),
      Lp.coeFn_smul c₁ u₁, Lp.coeFn_smul c₂ u₂] with t ht₁ ht₂ hadd hs₁ hs₂
    rw [hadd, Pi.add_apply, hs₁, hs₂, Pi.smul_apply, Pi.smul_apply, ht₁, ht₂]

/-- Uniform $L^2$-norm bound for elements of `integralLpSelectors F a b` under a uniform fiber
bound `‖x‖ ≤ R` on `[a, b]`. -/
lemma norm_le_of_mem_integralLpSelectors {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {F : ℝ → Set E} {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (hbdd : ∀ t ∈ Set.Icc a b, ∀ x ∈ F t, ‖x‖ ≤ R)
    {u : Lp E 2 (volume.restrict (Set.Icc a b))} (hu : u ∈ integralLpSelectors F a b) :
    ‖u‖ ≤ √(b - a) * R := by
  rcases hu with ⟨v, _, _, hv_mem, huv⟩
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖(u : ℝ → E) t‖ ≤ R := by
    filter_upwards [huv, ae_restrict_mem measurableSet_Icc] with t htu ht
    rw [htu]
    exact hbdd t ht (v t) (hv_mem t ht)
  have hle := Lp.norm_le_of_ae_bound (p := 2) hR hae
  simp only [ENNReal.toReal_ofNat] at hle
  have hvol : ((measureUnivNNReal (volume.restrict (Set.Icc a b)) : ℝ)) ^ (2 : ℝ)⁻¹ =
      √(b - a) := by
    have h0 : ((measureUnivNNReal (volume.restrict (Set.Icc a b)) : ℝ≥0∞)) =
        ENNReal.ofReal (b - a) := by
      rw [coe_measureUnivNNReal, Measure.restrict_apply_univ, Real.volume_Icc]
    have h1 : (measureUnivNNReal (volume.restrict (Set.Icc a b)) : ℝ) = b - a :=
      (congrArg ENNReal.toReal h0).trans (ENNReal.toReal_ofReal (sub_nonneg.2 hab))
    rw [h1, Real.sqrt_eq_rpow, one_div]
  simpa [hvol] using hle

/-- Norm-closedness of `integralLpSelectors F a b` in $L^2([a, b], E)$ whenever `F t` is closed and
uniformly bounded on `[a, b]` and admits at least one bounded measurable selector. -/
lemma isClosed_integralLpSelectors {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ → Set E} {a b R : ℝ}
    (hne_sel : (integralLpSelectors F a b).Nonempty)
    (hclosed : ∀ t ∈ Set.Icc a b, IsClosed (F t))
    (hbdd : ∀ t ∈ Set.Icc a b, ∀ x ∈ F t, ‖x‖ ≤ R) :
    IsClosed (integralLpSelectors F a b) := by
  classical
  obtain ⟨_, s₀, hs₀_meas, _, hs₀_mem, _⟩ := hne_sel
  refine IsSeqClosed.isClosed fun u u₀ hu_mem htu ↦ ?_
  have htm : TendstoInMeasure (volume.restrict (Set.Icc a b)) (fun n ↦ (u n : ℝ → E))
      atTop (u₀ : ℝ → E) := tendstoInMeasure_of_tendsto_Lp htu
  obtain ⟨ns, _, hns_ae⟩ := htm.exists_seq_tendsto_ae
  choose v hv_meas _ hv_mem huv using fun k ↦ hu_mem (ns k)
  let μ := volume.restrict (Set.Icc a b)
  have hnull_lim : μ {t | ¬ Tendsto (fun k ↦ (u (ns k) : ℝ → E) t) atTop (𝓝 ((u₀ : ℝ → E) t))} =
      0 := ae_iff.1 hns_ae
  have hnull_k : ∀ k : ℕ, μ {t | (u (ns k) : ℝ → E) t ≠ v k t} = 0 := fun k ↦ ae_iff.1 (huv k)
  let N₀ : Set ℝ :=
    {t | ¬ Tendsto (fun k ↦ (u (ns k) : ℝ → E) t) atTop (𝓝 ((u₀ : ℝ → E) t))} ∪
      (⋃ k : ℕ, {t | (u (ns k) : ℝ → E) t ≠ v k t})
  have hN₀ : μ N₀ = 0 :=
    measure_union_null hnull_lim (measure_iUnion_null hnull_k)
  let v₀_raw : ℝ → E := (u₀ : ℝ → E)
  have hv₀_raw_meas : Measurable v₀_raw := (Lp.stronglyMeasurable u₀).measurable
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hN₀
  let v₀ : ℝ → E := fun t ↦ if t ∈ N then s₀ t else v₀_raw t
  have hv₀_meas : Measurable v₀ := Measurable.ite hN_meas hs₀_meas hv₀_raw_meas
  have hv₀_mem : ∀ t ∈ Set.Icc a b, v₀ t ∈ F t := fun t ht ↦ by
    by_cases htN : t ∈ N
    · simp only [v₀, ite_eq_left htN]; exact hs₀_mem t ht
    · have htN₀ : t ∉ N₀ := fun h ↦ htN (hN_sub h)
      have hlim : Tendsto (fun k ↦ v k t) atTop (𝓝 (v₀_raw t)) := by
        have hlim0 : Tendsto (fun k ↦ (u (ns k) : ℝ → E) t) atTop (𝓝 ((u₀ : ℝ → E) t)) := by
          by_contra hnot
          exact htN₀ (Or.inl hnot)
        refine hlim0.congr fun k ↦ ?_
        by_contra hne
        exact htN₀ (Or.inr (Set.mem_iUnion.2 ⟨k, hne⟩))
      simp only [v₀, ite_eq_right htN]
      exact (hclosed t ht).mem_of_tendsto hlim (Eventually.of_forall fun k ↦ hv_mem k t ht)
  have hv₀_bdd : ∃ M, ∀ t ∈ Set.Icc a b, ‖v₀ t‖ ≤ M := ⟨R, fun t ht ↦ hbdd t ht _ (hv₀_mem t ht)⟩
  have hv₀_ae : u₀ =ᵐ[μ] v₀ := by
    have hnotN : ∀ᵐ t ∂μ, t ∉ N := by rw [ae_iff]; simpa using hN_null
    filter_upwards [hnotN] with t htN
    simp only [v₀, ite_eq_right htN, v₀_raw]
  exact ⟨v₀, hv₀_meas, hv₀_bdd, hv₀_mem, hv₀_ae⟩

/-- Weak compactness of `integralLpSelectors F a b` in `Lp E 2`. -/
lemma isCompact_toWeakSpace_integralLpSelectors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ → Set E} {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (hne_sel : (integralLpSelectors F a b).Nonempty)
    (hconv : ∀ t ∈ Set.Icc a b, Convex ℝ (F t))
    (hclosed : ∀ t ∈ Set.Icc a b, IsClosed (F t))
    (hbdd : ∀ t ∈ Set.Icc a b, ∀ x ∈ F t, ‖x‖ ≤ R) :
    IsCompact (toWeakSpace ℝ (Lp E 2 (volume.restrict (Set.Icc a b))) ''
      integralLpSelectors F a b) := by
  let H := Lp E 2 (volume.restrict (Set.Icc a b))
  let S : Set H := integralLpSelectors F a b
  have hS_conv : Convex ℝ S := convex_integralLpSelectors hconv
  have hS_cl : IsClosed S := isClosed_integralLpSelectors hne_sel hclosed hbdd
  have hS_weak_cl : IsClosed (toWeakSpace ℝ H '' S) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro ξ hξ
    set x : H := (toWeakSpace ℝ H).symm ξ
    have hx : x ∉ S := fun hxS ↦ hξ ⟨x, hxS, by simp [x]⟩
    obtain ⟨f, u, hfS, hfx⟩ := geometric_hahn_banach_closed_point hS_conv hS_cl hx
    have hopen : IsOpen {η : WeakSpace ℝ H | u < f ((toWeakSpace ℝ H).symm η)} :=
      isOpen_lt continuous_const (WeakBilin.eval_continuous ((topDualPairing ℝ H).flip) f)
    refine mem_nhds_iff.2 ⟨{η : WeakSpace ℝ H | u < f ((toWeakSpace ℝ H).symm η)}, ?_, hopen, hfx⟩
    intro η hη ⟨y, hyS, hy_eq⟩
    have hf_lt : f y < u := hfS y hyS
    have hy_eq' : (toWeakSpace ℝ H).symm η = y := by rw [← hy_eq]; simp
    have hη' : u < f y := by simpa [hy_eq'] using hη
    linarith
  have hball_dual_comp :
      IsCompact ((WeakDual.toStrongDual (𝕜 := ℝ) (E := H)) ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ H) (√(b - a) * R)) :=
    WeakDual.isCompact_closedBall 0 (√(b - a) * R)
  have hball_weak_comp :
      IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) (√(b - a) * R)) := by
    have him : toWeakSpace ℝ H '' Metric.closedBall (0 : H) (√(b - a) * R) =
        (weakSpaceHomeomorphWeakDual (H := H)).symm ''
          ((WeakDual.toStrongDual (𝕜 := ℝ) (E := H)) ⁻¹'
            Metric.closedBall (0 : StrongDual ℝ H) (√(b - a) * R)) := by
      ext η
      simp only [Set.mem_image, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x), ?_, ?_⟩
        · simpa [LinearIsometryEquiv.norm_map] using hx
        · rw [weakSpaceHomeomorphWeakDual_symm_apply, LinearIsometryEquiv.symm_apply_apply]
      · rintro ⟨ζ, hζ, rfl⟩
        refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ζ), ?_,
          (weakSpaceHomeomorphWeakDual_symm_apply (WeakDual.toStrongDual ζ)).symm⟩
        simpa [LinearIsometryEquiv.norm_map] using hζ
    rw [him]
    exact hball_dual_comp.image (weakSpaceHomeomorphWeakDual (H := H)).symm.continuous
  have hsub : toWeakSpace ℝ H '' S ⊆
      toWeakSpace ℝ H '' Metric.closedBall (0 : H) (√(b - a) * R) := by
    rintro _ ⟨u, huS, rfl⟩
    exact ⟨u, Metric.mem_closedBall.2 (by
      simpa [dist_zero_right] using norm_le_of_mem_integralLpSelectors hab hR hbdd huS), rfl⟩
  exact hball_weak_comp.of_isClosed_subset hS_weak_cl hsub

/-- Convexity of `integralDualSelectors F a b hab` when `F` has convex fibers on `[a, b]`. -/
lemma convex_integralDualSelectors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {F : ℝ → Set E} {a b : ℝ} {hab : a < b}
    (hconv : ∀ t ∈ Set.Icc a b, Convex ℝ (F t)) :
    Convex ℝ (integralDualSelectors F a b hab) :=
  (convex_integralLpSelectors hconv).linear_image
    (denseLinearIsometryDualEquiv (PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b)
      (hab := hab)) PiecewiseContIcc.toLpIsometry_denseRange).symm.toLinearEquiv.toLinearMap

/-- Weak-$*$ compactness of `integralDualSelectors F a b hab` in `StrongDual ℝ` over
`PiecewiseContIcc`. -/
theorem isWeakStarCompact_integralDualSelectors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ → Set E} {a b R : ℝ} {hab : a < b} (hR : 0 ≤ R)
    (hne_sel : (integralLpSelectors F a b).Nonempty)
    (hclosed : ∀ t ∈ Set.Icc a b, IsClosed (F t))
    (hconv : ∀ t ∈ Set.Icc a b, Convex ℝ (F t))
    (hbdd : ∀ t ∈ Set.Icc a b, ∀ x ∈ F t, ‖x‖ ≤ R) :
    IsWeakStarCompact (integralDualSelectors F a b hab) := by
  let ι := PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b) (hab := hab)
  let hι := PiecewiseContIcc.toLpIsometry_denseRange (E := E) (a := a) (b := b) (hab := hab)
  let H := Lp E 2 (volume.restrict (Set.Icc a b))
  let D := PiecewiseContIcc E a b hab
  have hcomp_Lp := isCompact_toWeakSpace_integralLpSelectors hab.le hR hne_sel hconv hclosed hbdd
  let restr : WeakDual ℝ H → WeakDual ℝ D :=
    fun ζ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual ζ).comp ι.toContinuousLinearMap)
  have hrestr_cont : Continuous restr := by
    refine WeakDual.continuous_of_continuous_eval fun g ↦ ?_
    change Continuous fun ζ : WeakDual ℝ H ↦ ζ (ι g)
    exact WeakDual.eval_continuous (ι g)
  have him : StrongDual.toWeakDual '' integralDualSelectors F a b hab =
      (restr ∘ weakSpaceHomeomorphWeakDual (H := H)) ''
        (toWeakSpace ℝ H '' integralLpSelectors F a b) := by
    ext ξ
    simp only [Set.mem_image, mem_integralDualSelectors_iff, Function.comp_apply,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  rw [isWeakStarCompact_iff, him]
  exact hcomp_Lp.image (hrestr_cont.comp (weakSpaceHomeomorphWeakDual (H := H)).continuous)

end IntegralSelectors

/-! ### Part 3: Continuous Linear Pullback of Quasidifferentials -/

section LinearPullback

/-- Precomposing a quasidifferentiable functional `ψ : F → ℝ` with a continuous linear map
`T : E →L[ℝ] F` pulls back the quasidifferential via `η ↦ η.comp T`. -/
theorem HasQuasidiffAt.comp_continuousLinearMap {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : F → ℝ} {T : E →L[ℝ] F} {x : E} {K_m K_p : Set (StrongDual ℝ F)}
    (hψ : HasQuasidiffAt ψ (T x) K_m K_p) :
    HasQuasidiffAt (fun y ↦ ψ (T y)) x
      ((fun η : StrongDual ℝ F ↦ η.comp T) '' K_m)
      ((fun η : StrongDual ℝ F ↦ η.comp T) '' K_p) := by
  let pullLM : StrongDual ℝ F →ₗ[ℝ] StrongDual ℝ E :=
    { toFun := fun η ↦ η.comp T
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let pull : WeakDual ℝ F → WeakDual ℝ E :=
    fun ξ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual ξ).comp T)
  have hpull_cont : Continuous pull := by
    refine WeakDual.continuous_of_continuous_eval fun g ↦ ?_
    change Continuous fun ξ : WeakDual ℝ F ↦ ξ (T g)
    exact WeakDual.eval_continuous (T g)
  have him_weak : ∀ K : Set (StrongDual ℝ F),
      StrongDual.toWeakDual '' ((fun η : StrongDual ℝ F ↦ η.comp T) '' K) =
        pull '' (StrongDual.toWeakDual '' K) :=
    fun K ↦ by
      ext ξ
      simp only [Set.mem_image, exists_exists_and_eq_and]
      rfl
  have him_eval : ∀ (K : Set (StrongDual ℝ F)) (g : E),
      (fun v : StrongDual ℝ E ↦ v g) '' ((fun η : StrongDual ℝ F ↦ η.comp T) '' K) =
        (fun u : StrongDual ℝ F ↦ u (T g)) '' K := fun K g ↦ by
    ext r
    simp only [Set.mem_image, exists_exists_and_eq_and, ContinuousLinearMap.comp_apply]
  refine ⟨hψ.subdiff_nonempty.image _,
    hψ.subdiff_convex.linear_image pullLM,
    by rw [isWeakStarCompact_iff, him_weak]; exact hψ.subdiff_isWeakStarCompact.image hpull_cont,
    hψ.superdiff_nonempty.image _,
    hψ.superdiff_convex.linear_image pullLM,
    by rw [isWeakStarCompact_iff, him_weak]; exact hψ.superdiff_isWeakStarCompact.image hpull_cont,
    fun g ↦ ?_⟩
  rw [him_eval K_m g, him_eval K_p g, hasRightDirDeriv_iff]
  refine (hasRightDirDeriv_iff.1 (hψ.hasRightDirDeriv (T g))).congr fun α ↦ ?_
  rw [map_add, map_smul]

end LinearPullback

end VariationalAnalysis
