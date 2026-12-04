module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.TietzeExtension

/-!
# Regulated Piecewise-Continuous Spaces, Dense $L^2$ Duals, and Piecewise-Linear Approximation

1. **Regulated piecewise-continuous functions**: `IsRegulatedPiecewiseContOn`, algebraic and
   continuous-composition closure, `AEStronglyMeasurable`, `MemLp` in $L^2$, and
   `eqOn_Icc_of_ae_eq`.
2. **Bundled inner product spaces `ContIcc` and `PiecewiseContIcc`**: Continuous and regulated
   piecewise-continuous functions on $[a, b]$ with the $L^2([a, b])$ inner product, isometric
   embeddings into `Lp E 2`, and density.
3. **Dense-subspace dual isometry**: `denseLinearIsometryDualEquiv` and binary/ternary $L^2$
   product dual equivalences (`denseLinearIsometryProdDualEquiv`,
   `denseLinearIsometryProd3DualEquiv`).
4. **Uniform-grid piecewise-linear interpolation and $L^2$ convergence**: `uniformGridNode`,
   `piecewiseLinearInterp`, `gridCrossingSet`, continuous/Lusin/outside-small-open-union
   convergence theorems, a step-function witness, and a Dirichlet counterexample.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Part 1: Regulated Piecewise-Continuous Functions on `[a, b]` -/

section RegulatedPiecewiseCont

/-- A function `f : ℝ → E` is regulated and canonically piecewise continuous on `[a, b]` if it is
bounded on `[a, b]`, continuous on `[a, b]` outside a finite set, admits one-sided limits, is
right-continuous on `[a, b)`, and is left-continuous at `b` when `a < b`. -/
def IsRegulatedPiecewiseContOn {E : Type*} [TopologicalSpace E] [Bornology E]
    (f : ℝ → E) (a b : ℝ) : Prop := Bornology.IsBounded (f '' Set.Icc a b) ∧
    (∃ S : Set ℝ, S.Finite ∧ ContinuousOn f (Set.Icc a b \ S)) ∧
    (∀ t ∈ Set.Ico a b, ∃ l, Tendsto f (𝓝[>] t) (𝓝 l)) ∧
    (∀ t ∈ Set.Ioc a b, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) ∧
    (∀ t ∈ Set.Ico a b, Tendsto f (𝓝[>] t) (𝓝 (f t))) ∧
    (a < b → Tendsto f (𝓝[<] b) (𝓝 (f b)))

lemma isRegulatedPiecewiseContOn_def {E : Type*} [TopologicalSpace E] [Bornology E]
    (f : ℝ → E) (a b : ℝ) :
    IsRegulatedPiecewiseContOn f a b ↔
      Bornology.IsBounded (f '' Set.Icc a b) ∧
        (∃ S : Set ℝ, S.Finite ∧ ContinuousOn f (Set.Icc a b \ S)) ∧
        (∀ t ∈ Set.Ico a b, ∃ l, Tendsto f (𝓝[>] t) (𝓝 l)) ∧
        (∀ t ∈ Set.Ioc a b, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) ∧
        (∀ t ∈ Set.Ico a b, Tendsto f (𝓝[>] t) (𝓝 (f t))) ∧
        (a < b → Tendsto f (𝓝[<] b) (𝓝 (f b))) := Iff.rfl

lemma isRegulatedPiecewiseContOn_iff {E : Type*} [TopologicalSpace E] [Bornology E]
    {f : ℝ → E} {a b : ℝ} :
    IsRegulatedPiecewiseContOn f a b ↔
      Bornology.IsBounded (f '' Set.Icc a b) ∧
        (∃ S : Set ℝ, S.Finite ∧ ContinuousOn f (Set.Icc a b \ S)) ∧
        (∀ t ∈ Set.Ico a b, ∃ l, Tendsto f (𝓝[>] t) (𝓝 l)) ∧
        (∀ t ∈ Set.Ioc a b, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) ∧
        (∀ t ∈ Set.Ico a b, Tendsto f (𝓝[>] t) (𝓝 (f t))) ∧
        (a < b → Tendsto f (𝓝[<] b) (𝓝 (f b))) := Iff.rfl

private lemma nhdsGT_Icc_mem {a b t : ℝ} (ht : t ∈ Set.Ico a b) : Set.Icc a b ∈ 𝓝[>] t :=
  mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
    fun _ hs ↦ ⟨ht.1.trans hs.1.le, hs.2.le⟩

private lemma nhdsLT_Icc_mem {a b t : ℝ} (ht : t ∈ Set.Ioc a b) : Set.Icc a b ∈ 𝓝[<] t :=
  mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds ht.1)))
    fun _ hs ↦ ⟨hs.2.le, hs.1.le.trans ht.2⟩

/-- `IsRegulatedPiecewiseContOn` depends only on the values of `f` on `[a, b]`. -/
lemma IsRegulatedPiecewiseContOn.congr {E : Type*} [TopologicalSpace E] [Bornology E]
    {f g : ℝ → E} {a b : ℝ} (hf : IsRegulatedPiecewiseContOn f a b)
    (hfg : Set.EqOn f g (Set.Icc a b)) : IsRegulatedPiecewiseContOn g a b := by
  rcases hf with ⟨hbdd, ⟨S, hS, hcont⟩, hrl, hll, hrc, hlc⟩
  refine ⟨by simpa only [hfg.image_eq] using hbdd,
    ⟨S, hS, hcont.congr fun _ ht ↦ (hfg ht.1).symm⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨l, hl⟩ := hrl t ht
    exact ⟨l, hl.congr' <| eventuallyEq_of_mem (nhdsGT_Icc_mem ht) fun _ hs ↦ hfg hs⟩
  · intro t ht; obtain ⟨l, hl⟩ := hll t ht
    exact ⟨l, hl.congr' <| eventuallyEq_of_mem (nhdsLT_Icc_mem ht) fun _ hs ↦ hfg hs⟩
  · intro t ht; rw [← hfg ⟨ht.1, ht.2.le⟩]
    exact (hrc t ht).congr' <| eventuallyEq_of_mem (nhdsGT_Icc_mem ht) fun _ hs ↦ hfg hs
  · intro hab; rw [← hfg ⟨hab.le, le_rfl⟩]
    exact (hlc hab).congr' <|
      eventuallyEq_of_mem (nhdsLT_Icc_mem ⟨hab, le_rfl⟩) fun _ hs ↦ hfg hs

/-- Functions continuous on `[a, b]` into a pseudometric space are regulated. -/
lemma isRegulatedPiecewiseContOn_of_continuousOn {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    IsRegulatedPiecewiseContOn f a b :=
  ⟨(isCompact_Icc.image_of_continuousOn hf).isBounded, ⟨∅, finite_empty, by simpa using hf⟩,
    fun t ht ↦ ⟨f t, (hf t ⟨ht.1, ht.2.le⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (nhdsGT_Icc_mem ht))⟩,
    fun t ht ↦ ⟨f t, (hf t ⟨ht.1.le, ht.2⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (nhdsLT_Icc_mem ht))⟩,
    fun t ht ↦ (hf t ⟨ht.1, ht.2.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem (nhdsGT_Icc_mem ht)),
    fun hab ↦ (hf b ⟨hab.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (nhdsLT_Icc_mem ⟨hab, le_rfl⟩))⟩

private lemma exists_norm_bound_of_isBounded {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hbdd : Bornology.IsBounded (f '' Set.Icc a b)) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ C := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  exact ⟨r, fun t ht ↦ by simpa [dist_zero_right] using hr (mem_image_of_mem f ht)⟩

private lemma isBounded_of_norm_bound {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b C : ℝ} (hC : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ C) :
    Bornology.IsBounded (f '' Set.Icc a b) :=
  (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨C, by
    rintro _ ⟨t, ht, rfl⟩; simpa [dist_zero_right] using hC t ht⟩

lemma IsRegulatedPiecewiseContOn.neg {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : IsRegulatedPiecewiseContOn f a b) :
    IsRegulatedPiecewiseContOn (fun t ↦ -f t) a b := by
  rcases hf with ⟨hbdd, ⟨S, hS, hcont⟩, hrl, hll, hrc, hlc⟩
  obtain ⟨C, hC⟩ := exists_norm_bound_of_isBounded hbdd
  refine ⟨isBounded_of_norm_bound (C := C) fun t ht ↦ by simpa using hC t ht,
    ⟨S, hS, hcont.neg⟩, ?_, ?_, fun t ht ↦ (hrc t ht).neg, fun hab ↦ (hlc hab).neg⟩
  · intro t ht; obtain ⟨l, hl⟩ := hrl t ht; exact ⟨-l, hl.neg⟩
  · intro t ht; obtain ⟨l, hl⟩ := hll t ht; exact ⟨-l, hl.neg⟩

lemma IsRegulatedPiecewiseContOn.add {E : Type*} [SeminormedAddCommGroup E]
    {f g : ℝ → E} {a b : ℝ} (hf : IsRegulatedPiecewiseContOn f a b)
    (hg : IsRegulatedPiecewiseContOn g a b) :
    IsRegulatedPiecewiseContOn (fun t ↦ f t + g t) a b := by
  rcases hf with ⟨hbdd₁, ⟨S₁, hS₁, hcont₁⟩, hrl₁, hll₁, hrc₁, hlc₁⟩
  rcases hg with ⟨hbdd₂, ⟨S₂, hS₂, hcont₂⟩, hrl₂, hll₂, hrc₂, hlc₂⟩
  obtain ⟨C₁, hC₁⟩ := exists_norm_bound_of_isBounded hbdd₁
  obtain ⟨C₂, hC₂⟩ := exists_norm_bound_of_isBounded hbdd₂
  refine ⟨isBounded_of_norm_bound (C := C₁ + C₂) fun t ht ↦
      (norm_add_le _ _).trans (add_le_add (hC₁ t ht) (hC₂ t ht)),
    ⟨S₁ ∪ S₂, hS₁.union hS₂, (hcont₁.mono (Set.sdiff_subset_sdiff_right subset_union_left)).add
      (hcont₂.mono (Set.sdiff_subset_sdiff_right subset_union_right))⟩,
    ?_, ?_, fun t ht ↦ (hrc₁ t ht).add (hrc₂ t ht), fun hab ↦ (hlc₁ hab).add (hlc₂ hab)⟩
  · intro t ht; obtain ⟨l₁, hl₁⟩ := hrl₁ t ht; obtain ⟨l₂, hl₂⟩ := hrl₂ t ht
    exact ⟨l₁ + l₂, hl₁.add hl₂⟩
  · intro t ht; obtain ⟨l₁, hl₁⟩ := hll₁ t ht; obtain ⟨l₂, hl₂⟩ := hll₂ t ht
    exact ⟨l₁ + l₂, hl₁.add hl₂⟩

lemma IsRegulatedPiecewiseContOn.sub {E : Type*} [SeminormedAddCommGroup E]
    {f g : ℝ → E} {a b : ℝ} (hf : IsRegulatedPiecewiseContOn f a b)
    (hg : IsRegulatedPiecewiseContOn g a b) :
    IsRegulatedPiecewiseContOn (fun t ↦ f t - g t) a b := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma IsRegulatedPiecewiseContOn.smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (c : ℝ) (hf : IsRegulatedPiecewiseContOn f a b) :
    IsRegulatedPiecewiseContOn (fun t ↦ c • f t) a b := by
  rcases hf with ⟨hbdd, ⟨S, hS, hcont⟩, hrl, hll, hrc, hlc⟩
  obtain ⟨C, hC⟩ := exists_norm_bound_of_isBounded hbdd
  refine ⟨isBounded_of_norm_bound (C := ‖c‖ * C) fun t ht ↦
      (norm_smul c (f t)).trans_le (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg c)),
    ⟨S, hS, hcont.const_smul c⟩, ?_, ?_, fun t ht ↦ (hrc t ht).const_smul c,
    fun hab ↦ (hlc hab).const_smul c⟩
  · intro t ht; obtain ⟨l, hl⟩ := hrl t ht; exact ⟨c • l, hl.const_smul c⟩
  · intro t ht; obtain ⟨l, hl⟩ := hll t ht; exact ⟨c • l, hl.const_smul c⟩

private lemma infinite_subseq {S : Set ℕ} (hS : S.Infinite) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ψ k ∈ S :=
  Nat.exists_strictMono_subsequence fun N ↦ let ⟨n, hnS, hNn⟩ := hS.exists_gt N; ⟨n, hNn, hnS⟩

private lemma exists_subseq_const_lt_or_gt {u : ℕ → ℝ} {t₀ : ℝ} :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∀ k, u (ψ k) = t₀) ∨ (∀ k, t₀ < u (ψ k)) ∨ (∀ k, u (ψ k) < t₀)) := by
  have heq : {n : ℕ | u n = t₀} ∪ ({n : ℕ | t₀ < u n} ∪ {n : ℕ | u n < t₀}) = Set.univ := by
    ext n; rcases lt_trichotomy (u n) t₀ with h | h | h
    · exact iff_of_true (Or.inr (Or.inr h)) trivial
    · exact iff_of_true (Or.inl h) trivial
    · exact iff_of_true (Or.inr (Or.inl h)) trivial
  have huniv : ({n : ℕ | u n = t₀} ∪ ({n : ℕ | t₀ < u n} ∪ {n : ℕ | u n < t₀})).Infinite :=
    heq ▸ Set.infinite_univ
  rcases Set.infinite_union.mp huniv with h₁ | h₂₃
  · obtain ⟨ψ, hψ, hmem⟩ := infinite_subseq h₁; exact ⟨ψ, hψ, Or.inl hmem⟩
  · rcases Set.infinite_union.mp h₂₃ with h₂ | h₃
    · obtain ⟨ψ, hψ, hmem⟩ := infinite_subseq h₂; exact ⟨ψ, hψ, Or.inr (Or.inl hmem)⟩
    · obtain ⟨ψ, hψ, hmem⟩ := infinite_subseq h₃; exact ⟨ψ, hψ, Or.inr (Or.inr hmem)⟩

/-- Closure of the image on `[a, b]` of a regulated piecewise-continuous function is compact. -/
lemma IsRegulatedPiecewiseContOn.isCompact_closure_image {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {a b : ℝ} (hf : IsRegulatedPiecewiseContOn f a b) :
    IsCompact (closure (f '' Set.Icc a b)) := by
  refine IsSeqCompact.isCompact fun u hu ↦ ?_
  have hex : ∀ n : ℕ, ∃ t ∈ Set.Icc a b, dist (f t) (u n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨t, ht, rfl⟩, hdy⟩ := Metric.mem_closure_iff.mp (hu n) _
      (div_pos zero_lt_one (Nat.cast_add_one_pos n))
    exact ⟨t, ht, by simpa [dist_comm] using hdy⟩
  choose t ht_mem ht_dist using hex
  obtain ⟨t₀, _, φ, hφ, hφ_lim⟩ := isCompact_Icc.isSeqCompact ht_mem
  obtain ⟨ψ, hψ, htrich⟩ := exists_subseq_const_lt_or_gt (u := fun n ↦ t (φ n)) (t₀ := t₀)
  have ht_sub : Tendsto (fun k ↦ t (φ (ψ k))) atTop (𝓝 t₀) := hφ_lim.comp hψ.tendsto_atTop
  have hflim : ∃ l : E, Tendsto (fun k ↦ f (t (φ (ψ k)))) atTop (𝓝 l) := by
    rcases htrich with h_eq | h_gt | h_lt
    · exact ⟨f t₀, tendsto_const_nhds.congr fun k ↦ by rw [h_eq k]⟩
    · obtain ⟨l, hl⟩ := hf.2.2.1 t₀
        ⟨ge_of_tendsto ht_sub (Eventually.of_forall fun k ↦ (ht_mem (φ (ψ k))).1),
          (h_gt 0).trans_le (ht_mem (φ (ψ 0))).2⟩
      exact ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_sub
        (Eventually.of_forall h_gt))⟩
    · obtain ⟨l, hl⟩ := hf.2.2.2.1 t₀
        ⟨(ht_mem (φ (ψ 0))).1.trans_lt (h_lt 0),
          le_of_tendsto ht_sub (Eventually.of_forall fun k ↦ (ht_mem (φ (ψ k))).2)⟩
      exact ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_sub
        (Eventually.of_forall h_lt))⟩
  obtain ⟨l, hl⟩ := hflim
  have hdist0 : Tendsto (fun k ↦ dist (u (φ (ψ k))) (f (t (φ (ψ k))))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop)
      (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.of_forall fun k ↦ by rw [dist_comm]; exact (ht_dist (φ (ψ k))).le)
  have hul : Tendsto (fun k ↦ u (φ (ψ k))) atTop (𝓝 l) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hsum := hdist0.add (tendsto_iff_dist_tendsto_zero.mp hl); rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ dist_nonneg) fun k ↦ dist_triangle _ _ _
  exact ⟨l, isClosed_closure.mem_of_tendsto hul (Eventually.of_forall fun k ↦ hu _),
    φ ∘ ψ, hφ.comp hψ, hul⟩

/-- Post-composition with a continuous map preserves `IsRegulatedPiecewiseContOn`. -/
lemma IsRegulatedPiecewiseContOn.comp_continuous {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {f : ℝ → E} {a b : ℝ} {φ : E → F}
    (hf : IsRegulatedPiecewiseContOn f a b) (hφ : Continuous φ) :
    IsRegulatedPiecewiseContOn (φ ∘ f) a b := by
  have hbdd : Bornology.IsBounded ((φ ∘ f) '' Set.Icc a b) :=
    (hf.isCompact_closure_image.image hφ).isBounded.subset
      (by rw [Set.image_comp]; exact image_mono subset_closure)
  rcases hf with ⟨_, ⟨S, hS, hcont⟩, hrl, hll, hrc, hlc⟩
  refine ⟨hbdd, ⟨S, hS, hφ.comp_continuousOn hcont⟩, ?_, ?_,
    fun t ht ↦ hφ.continuousAt.tendsto.comp (hrc t ht),
    fun hab ↦ hφ.continuousAt.tendsto.comp (hlc hab)⟩
  · intro t ht; obtain ⟨l, hl⟩ := hrl t ht; exact ⟨φ l, hφ.continuousAt.tendsto.comp hl⟩
  · intro t ht; obtain ⟨l, hl⟩ := hll t ht; exact ⟨φ l, hφ.continuousAt.tendsto.comp hl⟩

lemma IsRegulatedPiecewiseContOn.aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : IsRegulatedPiecewiseContOn f a b) :
    AEStronglyMeasurable f (volume.restrict (Set.Icc a b)) := by
  rcases hf.2.1 with ⟨S, hS, hcont⟩
  have hnotS : ∀ᵐ t ∂volume, t ∉ S := by rw [ae_iff]; simpa using hS.countable.measure_zero volume
  have hcongr : (Set.Icc a b \ S : Set ℝ) =ᵐ[volume] Set.Icc a b := by
    filter_upwards [hnotS] with t ht; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩
  rw [← Measure.restrict_congr_set hcongr]
  exact hcont.aestronglyMeasurable (measurableSet_Icc.diff hS.countable.measurableSet)

lemma IsRegulatedPiecewiseContOn.memLp_two {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : IsRegulatedPiecewiseContOn f a b) :
    MemLp f 2 (volume.restrict (Set.Icc a b)) := by
  obtain ⟨C, hC⟩ := exists_norm_bound_of_isBounded hf.1
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hC t ht)

/-- Almost-everywhere equal regulated piecewise-continuous functions on `[a, b]` (`a < b`) agree
everywhere on `[a, b]`. -/
theorem eqOn_Icc_of_ae_eq {E : Type*} [TopologicalSpace E] [Bornology E] [T2Space E]
    {f g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : IsRegulatedPiecewiseContOn f a b) (hg : IsRegulatedPiecewiseContOn g a b)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), f t = g t) :
    Set.EqOn f g (Set.Icc a b) := by
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hae; intro t ht; by_contra hne
  obtain ⟨U, V, hUo, hVo, hfU, hgV, hdisj⟩ := t2_separation hne
  rcases lt_or_eq_of_le ht.2 with htb | htb
  · have hU : ∀ᶠ s in 𝓝[>] t, f s ∈ U := hf.2.2.2.2.1 t ⟨ht.1, htb⟩ (hUo.mem_nhds hfU)
    have hV : ∀ᶠ s in 𝓝[>] t, g s ∈ V := hg.2.2.2.2.1 t ⟨ht.1, htb⟩ (hVo.mem_nhds hgV)
    obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((hU.and hV).and (nhdsGT_Icc_mem ⟨ht.1, htb⟩))
    have hnull : volume (Set.Ioo t u) = 0 := by
      refine measure_mono_null (fun s hs ↦ ?_) hae
      exact fun himp ↦ hdisj.le_bot ⟨(hu hs).1.1, (himp (hu hs).2) ▸ (hu hs).1.2⟩
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull; linarith [mem_Ioi.mp htu]
  · rw [htb] at hfU hgV
    have hU : ∀ᶠ s in 𝓝[<] b, f s ∈ U := hf.2.2.2.2.2 hab (hUo.mem_nhds hfU)
    have hV : ∀ᶠ s in 𝓝[<] b, g s ∈ V := hg.2.2.2.2.2 hab (hVo.mem_nhds hgV)
    obtain ⟨l, hlb, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      ((hU.and hV).and (nhdsLT_Icc_mem ⟨hab, le_rfl⟩))
    have hnull : volume (Set.Ioo l b) = 0 := by
      refine measure_mono_null (fun s hs ↦ ?_) hae
      exact fun himp ↦ hdisj.le_bot ⟨(hl hs).1.1, (himp (hl hs).2) ▸ (hl hs).1.2⟩
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull; linarith [mem_Iio.mp hlb]

end RegulatedPiecewiseCont

/-! ### Part 2: `ContIcc` and `PiecewiseContIcc` with the $L^2([a, b])$ Inner Product -/

section ContIccAndPiecewiseContIcc

/-- Continuous functions `[a, b] → E` for `a < b`. -/
structure ContIcc (E : Type*) [TopologicalSpace E] (a b : ℝ) (hab : a < b) where
  /-- Underlying function on `[a, b]`. -/
  toFun : Set.Icc a b → E
  continuous_toFun : Continuous toFun

namespace ContIcc
section Basic
variable {E : Type*} [TopologicalSpace E] {a b : ℝ} {hab : a < b}
instance instFunLike : FunLike (ContIcc E a b hab) (Set.Icc a b) E where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr
@[ext] lemma ext {f g : ContIcc E a b hab} (h : ∀ t, f t = g t) : f = g := DFunLike.ext f g h
@[simp] lemma coe_mk (toFun : Set.Icc a b → E) (hc : Continuous toFun) :
    (mk (hab := hab) toFun hc : Set.Icc a b → E) = toFun := rfl
/-- Extension of `f : ContIcc E a b hab` by `0` outside `[a, b]`. -/
noncomputable def extend [Zero E] (f : ContIcc E a b hab) (t : ℝ) : E :=
  if h : a ≤ t ∧ t ≤ b then f ⟨t, h⟩ else 0
lemma extend_def [Zero E] (f : ContIcc E a b hab) (t : ℝ) :
    f.extend t = if h : a ≤ t ∧ t ≤ b then f ⟨t, h⟩ else 0 := rfl
@[simp] lemma extend_of_mem [Zero E] (f : ContIcc E a b hab) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    f.extend t = f ⟨t, ht⟩ := dite_eq_left (c := a ≤ t ∧ t ≤ b) ⟨ht.1, ht.2⟩
@[simp] lemma extend_of_notMem [Zero E] (f : ContIcc E a b hab) {t : ℝ} (ht : t ∉ Set.Icc a b) :
    f.extend t = 0 := dite_eq_right (c := a ≤ t ∧ t ≤ b) ht
lemma continuousOn_extend [Zero E] (f : ContIcc E a b hab) :
    ContinuousOn f.extend (Set.Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous_toFun.congr fun t ↦ (f.extend_of_mem t.2).symm
end Basic

section Algebra
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {a b : ℝ} {hab : a < b}
instance instZero : Zero (ContIcc E a b hab) := ⟨⟨0, continuous_zero⟩⟩
instance instNeg : Neg (ContIcc E a b hab) := ⟨fun f ↦ ⟨-f, f.continuous_toFun.neg⟩⟩
instance instAdd : Add (ContIcc E a b hab) :=
  ⟨fun f g ↦ ⟨f + g, f.continuous_toFun.add g.continuous_toFun⟩⟩
instance instSub : Sub (ContIcc E a b hab) :=
  ⟨fun f g ↦ ⟨f - g, f.continuous_toFun.sub g.continuous_toFun⟩⟩
instance instAddCommGroup : AddCommGroup (ContIcc E a b hab) where
  add_assoc f g h := by ext t; exact add_assoc (f t) (g t) (h t)
  zero_add f := by ext t; exact zero_add (f t)
  add_zero f := by ext t; exact add_zero (f t)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel f := by ext t; exact neg_add_cancel (f t)
  add_comm f g := by ext t; exact add_comm (f t) (g t)
  sub_eq_add_neg f g := by ext t; exact sub_eq_add_neg (f t) (g t)
omit [IsTopologicalAddGroup E] in
@[simp] lemma zero_apply (t : Set.Icc a b) : (0 : ContIcc E a b hab) t = 0 := rfl
@[simp] lemma neg_apply (f : ContIcc E a b hab) (t : Set.Icc a b) : (-f) t = -f t := rfl
@[simp] lemma add_apply (f g : ContIcc E a b hab) (t : Set.Icc a b) : (f + g) t = f t + g t := rfl
@[simp] lemma sub_apply (f g : ContIcc E a b hab) (t : Set.Icc a b) : (f - g) t = f t - g t := rfl
omit [IsTopologicalAddGroup E] in
@[simp] lemma extend_zero (t : ℝ) : (0 : ContIcc E a b hab).extend t = 0 := by
  by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
@[simp] lemma extend_neg (f : ContIcc E a b hab) (t : ℝ) : (-f).extend t = -f.extend t := by
  by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
@[simp] lemma extend_add (f g : ContIcc E a b hab) (t : ℝ) :
    (f + g).extend t = f.extend t + g.extend t := by by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
@[simp] lemma extend_sub (f g : ContIcc E a b hab) (t : ℝ) :
    (f - g).extend t = f.extend t - g.extend t := by by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
end Algebra

section Module
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousConstSMul ℝ E] {a b : ℝ} {hab : a < b}
instance instSMul : SMul ℝ (ContIcc E a b hab) :=
  ⟨fun c f ↦ ⟨c • f, f.continuous_toFun.const_smul c⟩⟩
omit [IsTopologicalAddGroup E] in
@[simp] lemma smul_apply (c : ℝ) (f : ContIcc E a b hab) (t : Set.Icc a b) : (c • f) t = c • f t :=
  rfl
omit [IsTopologicalAddGroup E] in
@[simp] lemma extend_smul (c : ℝ) (f : ContIcc E a b hab) (t : ℝ) :
    (c • f).extend t = c • f.extend t := by by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
instance instModule : Module ℝ (ContIcc E a b hab) where
  one_smul f := by ext t; exact one_smul ℝ (f t)
  mul_smul c d f := by ext t; exact mul_smul c d (f t)
  smul_zero c := by ext t; exact smul_zero c
  smul_add c f g := by ext t; exact smul_add c (f t) (g t)
  add_smul c d f := by ext t; exact add_smul c d (f t)
  zero_smul f := by ext t; exact zero_smul ℝ (f t)
end Module
end ContIcc

/-- Regulated, canonically piecewise-continuous functions `[a, b] → E` for `a < b`. -/
structure PiecewiseContIcc (E : Type*) [TopologicalSpace E] [Bornology E] [Zero E]
    (a b : ℝ) (hab : a < b) where
  /-- Underlying function on `[a, b]`. -/
  toFun : Set.Icc a b → E
  prop : IsRegulatedPiecewiseContOn (fun t ↦ if h : a ≤ t ∧ t ≤ b then toFun ⟨t, h⟩ else 0) a b

namespace PiecewiseContIcc
section Basic
variable {E : Type*} [TopologicalSpace E] [Bornology E] [Zero E] {a b : ℝ} {hab : a < b}
instance instFunLike : FunLike (PiecewiseContIcc E a b hab) (Set.Icc a b) E where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr
@[ext] lemma ext {f g : PiecewiseContIcc E a b hab} (h : ∀ t, f t = g t) : f = g :=
  DFunLike.ext f g h
@[simp] lemma coe_mk (toFun : Set.Icc a b → E)
    (hp : IsRegulatedPiecewiseContOn
      (fun t ↦ if h : a ≤ t ∧ t ≤ b then toFun ⟨t, h⟩ else 0) a b) :
    (mk (hab := hab) toFun hp : Set.Icc a b → E) = toFun := rfl
/-- Extension of `f : PiecewiseContIcc E a b hab` by `0` outside `[a, b]`. -/
noncomputable def extend (f : PiecewiseContIcc E a b hab) (t : ℝ) : E :=
  if h : a ≤ t ∧ t ≤ b then f ⟨t, h⟩ else 0
lemma extend_def (f : PiecewiseContIcc E a b hab) (t : ℝ) :
    f.extend t = if h : a ≤ t ∧ t ≤ b then f ⟨t, h⟩ else 0 := rfl
@[simp] lemma extend_of_mem (f : PiecewiseContIcc E a b hab) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    f.extend t = f ⟨t, ht⟩ := dite_eq_left (c := a ≤ t ∧ t ≤ b) ⟨ht.1, ht.2⟩
@[simp] lemma extend_of_notMem (f : PiecewiseContIcc E a b hab) {t : ℝ} (ht : t ∉ Set.Icc a b) :
    f.extend t = 0 := dite_eq_right (c := a ≤ t ∧ t ≤ b) ht
lemma isRegulatedPiecewiseContOn_extend (f : PiecewiseContIcc E a b hab) :
    IsRegulatedPiecewiseContOn f.extend a b := f.prop
/-- Constructs a `PiecewiseContIcc` from a regulated piecewise-continuous function on `[a, b]`. -/
def ofIsRegulated {f : ℝ → E} (hf : IsRegulatedPiecewiseContOn f a b) :
    PiecewiseContIcc E a b hab where
  toFun t := f t.1
  prop := hf.congr fun t ht ↦ by have h : a ≤ t ∧ t ≤ b := ⟨ht.1, ht.2⟩; dsimp only; split_ifs; rfl
@[simp] lemma ofIsRegulated_apply {f : ℝ → E} (hf : IsRegulatedPiecewiseContOn f a b)
    (t : Set.Icc a b) : ofIsRegulated (hab := hab) hf t = f t.1 := rfl
end Basic

section Algebra
variable {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ} {hab : a < b}
instance instZero : Zero (PiecewiseContIcc E a b hab) :=
  ⟨⟨0, (isRegulatedPiecewiseContOn_of_continuousOn
    (continuousOn_const (c := (0 : E)))).congr fun t ht ↦ by
      have h : a ≤ t ∧ t ≤ b := ⟨ht.1, ht.2⟩; dsimp only; split_ifs; rfl⟩⟩
instance instNeg : Neg (PiecewiseContIcc E a b hab) :=
  ⟨fun f ↦ ⟨fun t ↦ -f t, f.prop.neg.congr fun t ht ↦ by
    have h : a ≤ t ∧ t ≤ b := ⟨ht.1, ht.2⟩; dsimp only; split_ifs; rfl⟩⟩
instance instAdd : Add (PiecewiseContIcc E a b hab) :=
  ⟨fun f g ↦ ⟨fun t ↦ f t + g t, (f.prop.add g.prop).congr fun t ht ↦ by
    have h : a ≤ t ∧ t ≤ b := ⟨ht.1, ht.2⟩; dsimp only; split_ifs; rfl⟩⟩
instance instSub : Sub (PiecewiseContIcc E a b hab) :=
  ⟨fun f g ↦ ⟨fun t ↦ f t - g t, (f.prop.sub g.prop).congr fun t ht ↦ by
    have h : a ≤ t ∧ t ≤ b := ⟨ht.1, ht.2⟩; dsimp only; split_ifs; rfl⟩⟩
instance instAddCommGroup : AddCommGroup (PiecewiseContIcc E a b hab) where
  add_assoc f g h := by ext t; exact add_assoc (f t) (g t) (h t)
  zero_add f := by ext t; exact zero_add (f t)
  add_zero f := by ext t; exact add_zero (f t)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel f := by ext t; exact neg_add_cancel (f t)
  add_comm f g := by ext t; exact add_comm (f t) (g t)
  sub_eq_add_neg f g := by ext t; exact sub_eq_add_neg (f t) (g t)
@[simp] lemma zero_apply (t : Set.Icc a b) : (0 : PiecewiseContIcc E a b hab) t = 0 := rfl
@[simp] lemma neg_apply (f : PiecewiseContIcc E a b hab) (t : Set.Icc a b) : (-f) t = -f t := rfl
@[simp] lemma add_apply (f g : PiecewiseContIcc E a b hab) (t : Set.Icc a b) :
    (f + g) t = f t + g t := rfl
@[simp] lemma sub_apply (f g : PiecewiseContIcc E a b hab) (t : Set.Icc a b) :
    (f - g) t = f t - g t := rfl
@[simp] lemma extend_zero (t : ℝ) : (0 : PiecewiseContIcc E a b hab).extend t = 0 := by
  by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
@[simp] lemma extend_neg (f : PiecewiseContIcc E a b hab) (t : ℝ) :
    (-f).extend t = -f.extend t := by by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
@[simp] lemma extend_add (f g : PiecewiseContIcc E a b hab) (t : ℝ) :
    (f + g).extend t = f.extend t + g.extend t := by by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
@[simp] lemma extend_sub (f g : PiecewiseContIcc E a b hab) (t : ℝ) :
    (f - g).extend t = f.extend t - g.extend t := by by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
end Algebra

section Module
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {hab : a < b}
instance instSMul : SMul ℝ (PiecewiseContIcc E a b hab) :=
  ⟨fun c f ↦ ⟨fun t ↦ c • f t, (f.prop.smul c).congr fun t ht ↦ by
    have h : a ≤ t ∧ t ≤ b := ⟨ht.1, ht.2⟩; dsimp only; split_ifs; rfl⟩⟩
@[simp] lemma smul_apply (c : ℝ) (f : PiecewiseContIcc E a b hab) (t : Set.Icc a b) :
    (c • f) t = c • f t := rfl
@[simp] lemma extend_smul (c : ℝ) (f : PiecewiseContIcc E a b hab) (t : ℝ) :
    (c • f).extend t = c • f.extend t := by by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
instance instModule : Module ℝ (PiecewiseContIcc E a b hab) where
  one_smul f := by ext t; exact one_smul ℝ (f t)
  mul_smul c d f := by ext t; exact mul_smul c d (f t)
  smul_zero c := by ext t; exact smul_zero c
  smul_add c f g := by ext t; exact smul_add c (f t) (g t)
  add_smul c d f := by ext t; exact add_smul c d (f t)
  zero_smul f := by ext t; exact zero_smul ℝ (f t)
end Module
end PiecewiseContIcc

section InclusionAndLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {hab : a < b}
/-- Canonical inclusion of `ContIcc E a b hab` into `PiecewiseContIcc E a b hab`. -/
def ContIcc.toPiecewise : ContIcc E a b hab →ₗ[ℝ] PiecewiseContIcc E a b hab where
  toFun f := ⟨f.toFun, isRegulatedPiecewiseContOn_of_continuousOn f.continuousOn_extend⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] lemma ContIcc.toPiecewise_apply (f : ContIcc E a b hab) (t : Set.Icc a b) :
    ContIcc.toPiecewise f t = f t := rfl
@[simp] lemma ContIcc.extend_toPiecewise (f : ContIcc E a b hab) (t : ℝ) :
    (ContIcc.toPiecewise f).extend t = f.extend t := rfl
lemma ContIcc.toPiecewise_injective :
    Function.Injective (ContIcc.toPiecewise (E := E) (a := a) (b := b) (hab := hab)) :=
  fun _ _ h ↦ ContIcc.ext fun t ↦ DFunLike.congr_fun h t
end InclusionAndLp

section InnerProductStructure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : ℝ} {hab : a < b}

/-- Canonical $L^2([a, b])$ embedding of `PiecewiseContIcc E a b hab`. -/
noncomputable def PiecewiseContIcc.toLp :
    PiecewiseContIcc E a b hab →ₗ[ℝ] Lp E 2 (volume.restrict (Set.Icc a b)) where
  toFun f := f.isRegulatedPiecewiseContOn_extend.memLp_two.toLp f.extend
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(f + g).isRegulatedPiecewiseContOn_extend.memLp_two.coeFn_toLp,
      f.isRegulatedPiecewiseContOn_extend.memLp_two.coeFn_toLp,
      g.isRegulatedPiecewiseContOn_extend.memLp_two.coeFn_toLp,
      Lp.coeFn_add (f.isRegulatedPiecewiseContOn_extend.memLp_two.toLp f.extend)
        (g.isRegulatedPiecewiseContOn_extend.memLp_two.toLp g.extend)] with t hfg hf hg hadd
    rw [hfg, hadd, Pi.add_apply, hf, hg, PiecewiseContIcc.extend_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(c • f).isRegulatedPiecewiseContOn_extend.memLp_two.coeFn_toLp,
      f.isRegulatedPiecewiseContOn_extend.memLp_two.coeFn_toLp,
      Lp.coeFn_smul c (f.isRegulatedPiecewiseContOn_extend.memLp_two.toLp f.extend)]
      with t hcf hf hs
    rw [hcf, RingHom.id_apply, hs, Pi.smul_apply, hf, PiecewiseContIcc.extend_smul]

lemma PiecewiseContIcc.toLp_ae_eq (f : PiecewiseContIcc E a b hab) :
    PiecewiseContIcc.toLp f =ᵐ[volume.restrict (Set.Icc a b)] f.extend :=
  f.isRegulatedPiecewiseContOn_extend.memLp_two.coeFn_toLp

lemma PiecewiseContIcc.toLp_injective :
    Function.Injective (PiecewiseContIcc.toLp (E := E) (a := a) (b := b) (hab := hab)) := by
  intro f g hfg
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), f.extend t = g.extend t := by
    filter_upwards [f.toLp_ae_eq, g.toLp_ae_eq] with t hft hgt; rw [← hft, hfg, hgt]
  ext t; simpa using (eqOn_Icc_of_ae_eq hab f.isRegulatedPiecewiseContOn_extend
    g.isRegulatedPiecewiseContOn_extend hae) t.2

noncomputable instance PiecewiseContIcc.instInnerProductSpaceCore :
    InnerProductSpace.Core ℝ (PiecewiseContIcc E a b hab) where
  inner f g := ⟪PiecewiseContIcc.toLp f, PiecewiseContIcc.toLp g⟫_ℝ
  conj_inner_symm f g := by simp [real_inner_comm]
  re_inner_nonneg f := by simp
  add_left f g h := by simp only [map_add, inner_add_left]
  smul_left f g c := by simp only [map_smul, inner_smul_left, starRingEnd_apply, star_trivial]
  definite f hf :=
    PiecewiseContIcc.toLp_injective ((inner_self_eq_zero.mp hf).trans (map_zero _).symm)

noncomputable instance PiecewiseContIcc.instNormedAddCommGroup :
    NormedAddCommGroup (PiecewiseContIcc E a b hab) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
noncomputable instance PiecewiseContIcc.instInnerProductSpace :
    InnerProductSpace ℝ (PiecewiseContIcc E a b hab) := InnerProductSpace.ofCore _

@[simp] lemma PiecewiseContIcc.inner_eq_toLp (f g : PiecewiseContIcc E a b hab) :
    ⟪f, g⟫_ℝ = ⟪PiecewiseContIcc.toLp f, PiecewiseContIcc.toLp g⟫_ℝ := rfl

lemma PiecewiseContIcc.inner_eq (f g : PiecewiseContIcc E a b hab) :
    ⟪f, g⟫_ℝ = ∫ t in a..b, ⟪f.extend t, g.extend t⟫_ℝ := by
  rw [PiecewiseContIcc.inner_eq_toLp, L2.inner_def]
  have hcongr : ∫ t, ⟪PiecewiseContIcc.toLp f t, PiecewiseContIcc.toLp g t⟫_ℝ
      ∂(volume.restrict (Set.Icc a b)) = ∫ t in Set.Icc a b, ⟪f.extend t, g.extend t⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [f.toLp_ae_eq, g.toLp_ae_eq] with t hft hgt; rw [hft, hgt]
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]

lemma PiecewiseContIcc.norm_sq_eq (f : PiecewiseContIcc E a b hab) :
    ‖f‖ ^ 2 = ∫ t in a..b, ‖f.extend t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, f.inner_eq]
  exact intervalIntegral.integral_congr fun _ _ ↦ real_inner_self_eq_norm_sq _

/-- Linear isometric embedding of `PiecewiseContIcc E a b hab` into `Lp E 2` on `[a, b]`. -/
noncomputable def PiecewiseContIcc.toLpIsometry :
    PiecewiseContIcc E a b hab →ₗᵢ[ℝ] Lp E 2 (volume.restrict (Set.Icc a b)) where
  toLinearMap := PiecewiseContIcc.toLp
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, PiecewiseContIcc.inner_eq_toLp]
@[simp] lemma PiecewiseContIcc.toLpIsometry_apply (f : PiecewiseContIcc E a b hab) :
    PiecewiseContIcc.toLpIsometry f = PiecewiseContIcc.toLp f := rfl

/-- Canonical $L^2([a, b])$ embedding of `ContIcc E a b hab`. -/
noncomputable def ContIcc.toLp : ContIcc E a b hab →ₗ[ℝ] Lp E 2 (volume.restrict (Set.Icc a b)) :=
  PiecewiseContIcc.toLp.comp ContIcc.toPiecewise
@[simp] lemma ContIcc.toLp_eq (f : ContIcc E a b hab) :
    ContIcc.toLp f = PiecewiseContIcc.toLp (ContIcc.toPiecewise f) := rfl
lemma ContIcc.toLp_ae_eq (f : ContIcc E a b hab) :
    ContIcc.toLp f =ᵐ[volume.restrict (Set.Icc a b)] f.extend := (ContIcc.toPiecewise f).toLp_ae_eq
lemma ContIcc.toLp_injective :
    Function.Injective (ContIcc.toLp (E := E) (a := a) (b := b) (hab := hab)) :=
  PiecewiseContIcc.toLp_injective.comp ContIcc.toPiecewise_injective

noncomputable instance ContIcc.instInnerProductSpaceCore :
    InnerProductSpace.Core ℝ (ContIcc E a b hab) where
  inner f g := ⟪ContIcc.toLp f, ContIcc.toLp g⟫_ℝ
  conj_inner_symm f g := by simp [real_inner_comm]
  re_inner_nonneg f := by simp
  add_left f g h := by simp only [map_add, inner_add_left]
  smul_left f g c := by simp only [map_smul, inner_smul_left, starRingEnd_apply, star_trivial]
  definite f hf := ContIcc.toLp_injective ((inner_self_eq_zero.mp hf).trans (map_zero _).symm)

noncomputable instance ContIcc.instNormedAddCommGroup : NormedAddCommGroup (ContIcc E a b hab) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
noncomputable instance ContIcc.instInnerProductSpace : InnerProductSpace ℝ (ContIcc E a b hab) :=
  InnerProductSpace.ofCore _

@[simp] lemma ContIcc.inner_eq_toLp (f g : ContIcc E a b hab) :
    ⟪f, g⟫_ℝ = ⟪ContIcc.toLp f, ContIcc.toLp g⟫_ℝ := rfl
lemma ContIcc.inner_eq (f g : ContIcc E a b hab) :
    ⟪f, g⟫_ℝ = ∫ t in a..b, ⟪f.extend t, g.extend t⟫_ℝ := by
  simpa using PiecewiseContIcc.inner_eq (ContIcc.toPiecewise f) (ContIcc.toPiecewise g)
lemma ContIcc.norm_sq_eq (f : ContIcc E a b hab) : ‖f‖ ^ 2 = ∫ t in a..b, ‖f.extend t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, f.inner_eq]
  exact intervalIntegral.integral_congr fun _ _ ↦ real_inner_self_eq_norm_sq _

/-- Linear isometric embedding of `ContIcc E a b hab` into `PiecewiseContIcc E a b hab`. -/
noncomputable def ContIcc.toPiecewiseIsometry :
    ContIcc E a b hab →ₗᵢ[ℝ] PiecewiseContIcc E a b hab where
  toLinearMap := ContIcc.toPiecewise; norm_map' _ := rfl
@[simp] lemma ContIcc.toPiecewiseIsometry_apply (f : ContIcc E a b hab) :
    ContIcc.toPiecewiseIsometry f = ContIcc.toPiecewise f := rfl

/-- Linear isometric embedding of `ContIcc E a b hab` into `Lp E 2` on `[a, b]`. -/
noncomputable def ContIcc.toLpIsometry :
    ContIcc E a b hab →ₗᵢ[ℝ] Lp E 2 (volume.restrict (Set.Icc a b)) where
  toLinearMap := ContIcc.toLp
  norm_map' f := (PiecewiseContIcc.toLpIsometry.norm_map (ContIcc.toPiecewise f)).trans rfl
@[simp] lemma ContIcc.toLpIsometry_apply (f : ContIcc E a b hab) :
    ContIcc.toLpIsometry f = ContIcc.toLp f := rfl

theorem ContIcc.toLpIsometry_denseRange :
    DenseRange (ContIcc.toLpIsometry (E := E) (a := a) (b := b) (hab := hab)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  refine (BoundedContinuousFunction.toLp_denseRange E
    (volume.restrict (Set.Icc a b)) ℝ (p := 2) ENNReal.ofNat_ne_top).mono ?_
  rintro _ ⟨g, rfl⟩
  let f : ContIcc E a b hab := ⟨fun t ↦ g t.1, g.continuous.comp continuous_subtype_val⟩
  refine ⟨f, ?_⟩; rw [ContIcc.toLpIsometry_apply]; apply Lp.ext
  filter_upwards [f.toLp_ae_eq, ae_restrict_mem measurableSet_Icc,
    BoundedContinuousFunction.coeFn_toLp (E := E) 2 (volume.restrict (Set.Icc a b)) ℝ g]
    with t hft ht hgt
  rw [hft, f.extend_of_mem ht, hgt]; rfl

theorem PiecewiseContIcc.toLpIsometry_denseRange :
    DenseRange (PiecewiseContIcc.toLpIsometry (E := E) (a := a) (b := b) (hab := hab)) := by
  refine (ContIcc.toLpIsometry_denseRange (E := E) (a := a) (b := b) (hab := hab)).mono ?_
  rintro _ ⟨f, rfl⟩; exact ⟨ContIcc.toPiecewise f, rfl⟩

end InnerProductStructure
end ContIccAndPiecewiseContIcc

/-! ### Part 3: Dense-Subspace Dual Isometry and $L^2$-Product Duals -/

section DenseDualIsometry

lemma denseLinearIsometryDualEquiv_norm_eq {D H : Type*}
    [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : D →ₗᵢ[ℝ] H) (hι : DenseRange ι) (φ : StrongDual ℝ D) :
    ‖(InnerProductSpace.toDual ℝ H).symm (φ.extend ι.toContinuousLinearMap)‖ = ‖φ‖ := by
  have hunif := ι.isometry.isUniformInducing
  rw [(InnerProductSpace.toDual ℝ H).symm.norm_map]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (isClosed_property hι (isClosed_le (by fun_prop) (by fun_prop)) fun x ↦ ?_)
    rw [← LinearIsometry.coe_toContinuousLinearMap ι, ContinuousLinearMap.extend_eq φ hι hunif x,
      LinearIsometry.coe_toContinuousLinearMap, ι.norm_map]; exact φ.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    calc ‖φ x‖ = ‖(φ.extend ι.toContinuousLinearMap) (ι.toContinuousLinearMap x)‖ := by
          rw [ContinuousLinearMap.extend_eq φ hι hunif x]
      _ ≤ ‖φ.extend ι.toContinuousLinearMap‖ * ‖ι x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖φ.extend ι.toContinuousLinearMap‖ * ‖x‖ := by rw [ι.norm_map]

private lemma denseLinearIsometryDualEquiv_add_extend {D H : Type*}
    [SeminormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : D →ₗᵢ[ℝ] H) (hι : DenseRange ι) (φ ψ : StrongDual ℝ D) :
    (φ + ψ).extend ι.toContinuousLinearMap =
      φ.extend ι.toContinuousLinearMap + ψ.extend ι.toContinuousLinearMap := by
  have hunif := ι.isometry.isUniformInducing
  refine ContinuousLinearMap.extend_unique _ hι hunif _ ?_; ext x
  change (φ.extend ι.toContinuousLinearMap) (ι.toContinuousLinearMap x) +
      (ψ.extend ι.toContinuousLinearMap) (ι.toContinuousLinearMap x) = φ x + ψ x
  rw [ContinuousLinearMap.extend_eq _ hι hunif x, ContinuousLinearMap.extend_eq _ hι hunif x]

private lemma denseLinearIsometryDualEquiv_smul_extend {D H : Type*}
    [SeminormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : D →ₗᵢ[ℝ] H) (hι : DenseRange ι) (c : ℝ) (φ : StrongDual ℝ D) :
    (c • φ).extend ι.toContinuousLinearMap = c • φ.extend ι.toContinuousLinearMap := by
  have hunif := ι.isometry.isUniformInducing
  refine ContinuousLinearMap.extend_unique _ hι hunif _ ?_; ext x
  change c • (φ.extend ι.toContinuousLinearMap) (ι.toContinuousLinearMap x) = c • φ x
  rw [ContinuousLinearMap.extend_eq _ hι hunif x]

/-- Extending continuous linear functionals along a dense linear isometry `ι : D →ₗᵢ[ℝ] H` into a
real Hilbert space `H` and applying the Fréchet–Riesz map yields `StrongDual ℝ D ≃ₗᵢ[ℝ] H`. -/
noncomputable def denseLinearIsometryDualEquiv {D H : Type*}
    [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : D →ₗᵢ[ℝ] H) (hι : DenseRange ι) : StrongDual ℝ D ≃ₗᵢ[ℝ] H where
  toFun φ := (InnerProductSpace.toDual ℝ H).symm (φ.extend ι.toContinuousLinearMap)
  invFun h := (InnerProductSpace.toDual ℝ H h).comp ι.toContinuousLinearMap
  map_add' φ ψ := by rw [denseLinearIsometryDualEquiv_add_extend ι hι φ ψ, map_add]
  map_smul' c φ := by
    rw [denseLinearIsometryDualEquiv_smul_extend ι hι c φ, map_smul, RingHom.id_apply]
  left_inv φ := by
    ext x; dsimp only; rw [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    exact ContinuousLinearMap.extend_eq φ hι ι.isometry.isUniformInducing x
  right_inv h := by
    have hext : ((InnerProductSpace.toDual ℝ H h).comp ι.toContinuousLinearMap).extend
        ι.toContinuousLinearMap = InnerProductSpace.toDual ℝ H h :=
      ContinuousLinearMap.extend_unique _ hι ι.isometry.isUniformInducing _ rfl
    dsimp only; rw [hext, LinearIsometryEquiv.symm_apply_apply]
  norm_map' φ := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    exact denseLinearIsometryDualEquiv_norm_eq ι hι φ

@[simp] lemma denseLinearIsometryDualEquiv_symm_apply {D H : Type*}
    [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : D →ₗᵢ[ℝ] H) (hι : DenseRange ι) (h : H) :
    (denseLinearIsometryDualEquiv ι hι).symm h =
      (InnerProductSpace.toDual ℝ H h).comp ι.toContinuousLinearMap := rfl

@[simp] lemma inner_denseLinearIsometryDualEquiv_eq_apply {D H : Type*}
    [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : D →ₗᵢ[ℝ] H) (hι : DenseRange ι) (φ : StrongDual ℝ D) (x : D) :
    ⟪denseLinearIsometryDualEquiv ι hι φ, ι x⟫_ℝ = φ x := by
  have hval := DFunLike.congr_fun ((denseLinearIsometryDualEquiv ι hι).symm_apply_apply φ) x
  rw [denseLinearIsometryDualEquiv_symm_apply] at hval; simpa using hval

lemma norm_denseLinearIsometryDualEquiv {D H : Type*}
    [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : D →ₗᵢ[ℝ] H) (hι : DenseRange ι) (φ : StrongDual ℝ D) :
    ‖denseLinearIsometryDualEquiv ι hι φ‖ = ‖φ‖ := (denseLinearIsometryDualEquiv ι hι).norm_map φ

lemma denseRange_withLpProdMap {𝕜 D₁ D₂ H₁ H₂ : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] [Semiring 𝕜]
    [SeminormedAddCommGroup D₁] [Module 𝕜 D₁] [SeminormedAddCommGroup D₂] [Module 𝕜 D₂]
    [SeminormedAddCommGroup H₁] [Module 𝕜 H₁] [SeminormedAddCommGroup H₂] [Module 𝕜 H₂]
    {ι₁ : D₁ →ₗᵢ[𝕜] H₁} {ι₂ : D₂ →ₗᵢ[𝕜] H₂} (h₁ : DenseRange ι₁) (h₂ : DenseRange ι₂) :
    DenseRange (ι₁.withLpProdMap p ι₂) := by
  have hcomp : DenseRange ((WithLp.homeomorphProd p H₁ H₂).symm ∘ Prod.map ι₁ ι₂) :=
    (WithLp.homeomorphProd p H₁ H₂).symm.surjective.denseRange.comp (h₁.prodMap h₂)
      (WithLp.homeomorphProd p H₁ H₂).symm.continuous
  change DenseRange (((WithLp.homeomorphProd p H₁ H₂).symm ∘ Prod.map ι₁ ι₂) ∘
    WithLp.homeomorphProd p D₁ D₂)
  rw [DenseRange, Function.Surjective.range_comp (WithLp.homeomorphProd p D₁ D₂).surjective]
  exact hcomp

/-- Binary $L^2$-product dual isometric equivalence. -/
noncomputable def denseLinearIsometryProdDualEquiv {D₁ D₂ H₁ H₂ : Type*}
    [SeminormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    [SeminormedAddCommGroup D₂] [NormedSpace ℝ D₂]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ι₁ : D₁ →ₗᵢ[ℝ] H₁) (ι₂ : D₂ →ₗᵢ[ℝ] H₂) (h₁ : DenseRange ι₁) (h₂ : DenseRange ι₂) :
    StrongDual ℝ (WithLp 2 (D₁ × D₂)) ≃ₗᵢ[ℝ] WithLp 2 (H₁ × H₂) :=
  denseLinearIsometryDualEquiv (ι₁.withLpProdMap 2 ι₂) (denseRange_withLpProdMap 2 h₁ h₂)

@[simp] lemma inner_denseLinearIsometryProdDualEquiv_eq_apply {D₁ D₂ H₁ H₂ : Type*}
    [SeminormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    [SeminormedAddCommGroup D₂] [NormedSpace ℝ D₂]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ι₁ : D₁ →ₗᵢ[ℝ] H₁) (ι₂ : D₂ →ₗᵢ[ℝ] H₂) (h₁ : DenseRange ι₁) (h₂ : DenseRange ι₂)
    (φ : StrongDual ℝ (WithLp 2 (D₁ × D₂))) (x : WithLp 2 (D₁ × D₂)) :
    ⟪(denseLinearIsometryProdDualEquiv ι₁ ι₂ h₁ h₂ φ).fst, ι₁ x.fst⟫_ℝ +
      ⟪(denseLinearIsometryProdDualEquiv ι₁ ι₂ h₁ h₂ φ).snd, ι₂ x.snd⟫_ℝ = φ x := by
  simpa [denseLinearIsometryProdDualEquiv, WithLp.prod_inner_apply] using
    inner_denseLinearIsometryDualEquiv_eq_apply
      (ι₁.withLpProdMap 2 ι₂) (denseRange_withLpProdMap 2 h₁ h₂) φ x

/-- Ternary $L^2$-product dual isometric equivalence. -/
noncomputable def denseLinearIsometryProd3DualEquiv {D₁ D₂ D₃ H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    [SeminormedAddCommGroup D₂] [NormedSpace ℝ D₂]
    [SeminormedAddCommGroup D₃] [NormedSpace ℝ D₃]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (ι₁ : D₁ →ₗᵢ[ℝ] H₁) (ι₂ : D₂ →ₗᵢ[ℝ] H₂) (ι₃ : D₃ →ₗᵢ[ℝ] H₃)
    (h₁ : DenseRange ι₁) (h₂ : DenseRange ι₂) (h₃ : DenseRange ι₃) :
    StrongDual ℝ (WithLp 2 (D₁ × WithLp 2 (D₂ × D₃))) ≃ₗᵢ[ℝ]
      WithLp 2 (H₁ × WithLp 2 (H₂ × H₃)) :=
  denseLinearIsometryDualEquiv (ι₁.withLpProdMap 2 (ι₂.withLpProdMap 2 ι₃))
    (denseRange_withLpProdMap 2 h₁ (denseRange_withLpProdMap 2 h₂ h₃))

@[simp] lemma inner_denseLinearIsometryProd3DualEquiv_eq_apply {D₁ D₂ D₃ H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    [SeminormedAddCommGroup D₂] [NormedSpace ℝ D₂]
    [SeminormedAddCommGroup D₃] [NormedSpace ℝ D₃]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (ι₁ : D₁ →ₗᵢ[ℝ] H₁) (ι₂ : D₂ →ₗᵢ[ℝ] H₂) (ι₃ : D₃ →ₗᵢ[ℝ] H₃)
    (h₁ : DenseRange ι₁) (h₂ : DenseRange ι₂) (h₃ : DenseRange ι₃)
    (φ : StrongDual ℝ (WithLp 2 (D₁ × WithLp 2 (D₂ × D₃))))
    (x : WithLp 2 (D₁ × WithLp 2 (D₂ × D₃))) :
    ⟪(denseLinearIsometryProd3DualEquiv ι₁ ι₂ ι₃ h₁ h₂ h₃ φ).fst, ι₁ x.fst⟫_ℝ +
      ⟪(denseLinearIsometryProd3DualEquiv ι₁ ι₂ ι₃ h₁ h₂ h₃ φ).snd.fst, ι₂ x.snd.fst⟫_ℝ +
      ⟪(denseLinearIsometryProd3DualEquiv ι₁ ι₂ ι₃ h₁ h₂ h₃ φ).snd.snd, ι₃ x.snd.snd⟫_ℝ =
      φ x := by
  simpa [denseLinearIsometryProd3DualEquiv, WithLp.prod_inner_apply, add_assoc] using
    inner_denseLinearIsometryDualEquiv_eq_apply
      (ι₁.withLpProdMap 2 (ι₂.withLpProdMap 2 ι₃))
      (denseRange_withLpProdMap 2 h₁ (denseRange_withLpProdMap 2 h₂ h₃)) φ x

end DenseDualIsometry

/-! ### Part 4: Uniform-Grid Piecewise-Linear Interpolation and $L^2$ Convergence -/

section PiecewiseLinearInterp

/-- The `k`-th node of the `N`-point uniform grid on `[a, b]`. -/
noncomputable def uniformGridNode (a b : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  a + (k : ℝ) / ((N : ℝ) - 1) * (b - a)

/-- Index of the left endpoint of the `k`-th subinterval on an `N`-point grid. -/
abbrev gridLeft (N : ℕ) (k : Fin (N - 1)) : Fin N := ⟨k.val, by omega⟩
/-- Index of the right endpoint of the `k`-th subinterval on an `N`-point grid. -/
abbrev gridRight (N : ℕ) (k : Fin (N - 1)) : Fin N := ⟨k.val + 1, by omega⟩

@[simp] lemma uniformGridNode_zero (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    uniformGridNode a b N ⟨0, hN⟩ = a := by simp [uniformGridNode]

lemma uniformGridNode_last (a b : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    uniformGridNode a b N ⟨N - 1, by omega⟩ = b := by
  have hNpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp only [uniformGridNode, hcast, div_self hNpos.ne', one_mul]; ring

lemma uniformGridNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    uniformGridNode a b N k ∈ Set.Icc a b := by
  have hNpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
  have hk_le : (k : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : ((k : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_pred_of_lt k.isLt)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨?_, ?_⟩
  · dsimp [uniformGridNode]; linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg k.val) hNpos.le) hba]
  · dsimp [uniformGridNode]
    linarith [mul_le_mul_of_nonneg_right ((div_le_one hNpos).mpr hk_le) hba]

private lemma grid_step_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N) :
    0 < (b - a) / ((N : ℝ) - 1) :=
  div_pos (sub_pos.mpr hab) (by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith)

private lemma uniformGridNode_eq_add_mul {a b : ℝ} (N : ℕ) (k : Fin N) :
    uniformGridNode a b N k = a + (k : ℝ) * ((b - a) / ((N : ℝ) - 1)) := by
  simp only [uniformGridNode]; ring

lemma uniformGridNode_succ_sub (a b : ℝ) (N : ℕ) (k : Fin (N - 1)) :
    uniformGridNode a b N (gridRight N k) - uniformGridNode a b N (gridLeft N k) =
      (b - a) / ((N : ℝ) - 1) := by
  dsimp [uniformGridNode, gridRight, gridLeft]; rw [Nat.cast_add, Nat.cast_one]; ring

lemma uniformGridNode_strictMono {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N) :
    StrictMono (uniformGridNode a b N) := fun i j hij ↦ by
  have hNpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
  have hlt := div_lt_div_of_pos_right (Nat.cast_lt (α := ℝ).mpr hij) hNpos
  dsimp [uniformGridNode]; linarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr hab)]

lemma uniformGridNode_mem_rat {N : ℕ} (k : Fin N) :
    uniformGridNode 0 1 N k ∈ Set.range ((↑) : ℚ → ℝ) :=
  ⟨(k : ℚ) / ((N : ℚ) - 1), by simp [uniformGridNode]⟩

/-- Continuous piecewise-linear interpolant of `p` on the `N`-point uniform grid of `[a, b]`. -/
noncomputable def piecewiseLinearInterp (a b : ℝ) (N : ℕ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  if _ : 2 ≤ N ∧ a < b then
    let step := (b - a) / ((N : ℝ) - 1)
    let tc := max a (min b t)
    ∑ k : Fin N, max 0 (1 - |tc - uniformGridNode a b N k| / step) * p (uniformGridNode a b N k)
  else p a

lemma piecewiseLinearInterp_continuous (a b : ℝ) (N : ℕ) (p : ℝ → ℝ) :
    Continuous (piecewiseLinearInterp a b N p) := by
  unfold piecewiseLinearInterp; split_ifs <;> fun_prop

private lemma abs_uniformGridNode_sub_ge_step {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    {j k : Fin N} (hjk : j ≠ k) :
    (b - a) / ((N : ℝ) - 1) ≤ |uniformGridNode a b N j - uniformGridNode a b N k| := by
  have hstep := grid_step_pos hab hN
  rw [uniformGridNode_eq_add_mul, uniformGridNode_eq_add_mul,
    show a + (j : ℝ) * ((b - a) / ((N : ℝ) - 1)) -
      (a + (k : ℝ) * ((b - a) / ((N : ℝ) - 1))) =
      ((j : ℝ) - (k : ℝ)) * ((b - a) / ((N : ℝ) - 1)) by ring, abs_mul, abs_of_pos hstep]
  have hge1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
    rcases lt_or_gt_of_ne (fun h ↦ hjk (Fin.ext h)) with hlt | hgt
    · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  nlinarith

lemma piecewiseLinearInterp_node {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    (p : ℝ → ℝ) (k : Fin N) :
    piecewiseLinearInterp a b N p (uniformGridNode a b N k) = p (uniformGridNode a b N k) := by
  rw [piecewiseLinearInterp, dite_eq_left ⟨hN, hab⟩]
  have hk := uniformGridNode_mem_Icc hab.le hN k
  rw [show max a (min b (uniformGridNode a b N k)) = uniformGridNode a b N k from
    by rw [min_eq_right hk.2, max_eq_right hk.1]]
  refine (Finset.sum_eq_single k ?_ fun h ↦ absurd (Finset.mem_univ k) h).trans (by simp)
  intro m _ hm
  have hdiv := (one_le_div (grid_step_pos hab hN)).mpr
    (abs_uniformGridNode_sub_ge_step hab hN hm.symm)
  rw [max_eq_left (by linarith), zero_mul]

lemma piecewiseLinearInterp_eq_on_subinterval {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    (p : ℝ → ℝ) (k : Fin (N - 1))
    {t : ℝ} (ht : t ∈ Set.Icc (uniformGridNode a b N (gridLeft N k))
      (uniformGridNode a b N (gridRight N k))) :
    piecewiseLinearInterp a b N p t =
      (1 - (t - uniformGridNode a b N (gridLeft N k)) / ((b - a) / ((N : ℝ) - 1))) *
          p (uniformGridNode a b N (gridLeft N k)) +
        ((t - uniformGridNode a b N (gridLeft N k)) / ((b - a) / ((N : ℝ) - 1))) *
          p (uniformGridNode a b N (gridRight N k)) := by
  rw [piecewiseLinearInterp, dite_eq_left ⟨hN, hab⟩]
  set step := (b - a) / ((N : ℝ) - 1)
  have hk0 := uniformGridNode_mem_Icc hab.le hN (gridLeft N k)
  have hk1 := uniformGridNode_mem_Icc hab.le hN (gridRight N k)
  have htc : max a (min b t) = t := by
    rw [min_eq_right (ht.2.trans hk1.2), max_eq_right (hk0.1.trans ht.1)]
  have hstep : 0 < step := grid_step_pos hab hN; have hdiff := uniformGridNode_succ_sub a b N k
  have hne : gridLeft N k ≠ gridRight N k := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [gridLeft, gridRight] at hv; omega
  rw [htc, ← Finset.add_sum_erase _ _ (Finset.mem_univ (gridLeft N k)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  have hzero : ∑ j ∈ (Finset.univ.erase (gridLeft N k)).erase (gridRight N k),
      max 0 (1 - |t - uniformGridNode a b N j| / step) * p (uniformGridNode a b N j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ gridRight N k := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ gridLeft N k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hge_step : step ≤ |t - uniformGridNode a b N j| := by
      rcases lt_or_gt_of_ne hj0 with hlt | hgt
      · have hmono := uniformGridNode_strictMono hab hN hlt
        have hs := abs_uniformGridNode_sub_ge_step hab hN hlt.ne
        rw [abs_of_neg (sub_neg.mpr hmono)] at hs
        rw [abs_of_nonneg (by linarith [ht.1, hmono])]; linarith [ht.1, hs]
      · have h1 : k.val + 1 ≤ j.val := Nat.succ_le_of_lt hgt
        have h2 : j.val ≠ k.val + 1 := fun heq ↦ hj1 (Fin.ext heq)
        have hlt2 : gridRight N k < j := Fin.lt_def.mpr (by change k.val + 1 < j.val; omega)
        have hmono := uniformGridNode_strictMono hab hN hlt2
        have hs := abs_uniformGridNode_sub_ge_step hab hN hlt2.ne
        rw [abs_of_neg (sub_neg.mpr hmono)] at hs
        rw [abs_of_neg (by linarith [ht.2, hmono])]; linarith [ht.2, hs]
    rw [max_eq_left (by linarith [(one_le_div hstep).mpr hge_step]), zero_mul]
  have h1 : max 0 (1 - |t - uniformGridNode a b N (gridLeft N k)| / step) =
      1 - (t - uniformGridNode a b N (gridLeft N k)) / step := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact max_eq_right (sub_nonneg.mpr ((div_le_one hstep).mpr (by linarith [ht.2, hdiff])))
  have h2 : max 0 (1 - |t - uniformGridNode a b N (gridRight N k)| / step) =
      (t - uniformGridNode a b N (gridLeft N k)) / step := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    have ht_eq : -(t - uniformGridNode a b N (gridRight N k)) =
        step - (t - uniformGridNode a b N (gridLeft N k)) := by linarith [hdiff]
    have hr : 1 - -(t - uniformGridNode a b N (gridRight N k)) / step =
        (t - uniformGridNode a b N (gridLeft N k)) / step := by
      rw [ht_eq, sub_div, div_self hstep.ne']; ring
    rw [hr]; exact max_eq_right (div_nonneg (sub_nonneg.mpr ht.1) hstep.le)
  rw [hzero, add_zero, h1, h2]

lemma piecewiseLinearInterp_congr_subinterval {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    {p q : ℝ → ℝ} (k : Fin (N - 1))
    (h0 : p (uniformGridNode a b N (gridLeft N k)) = q (uniformGridNode a b N (gridLeft N k)))
    (h1 : p (uniformGridNode a b N (gridRight N k)) = q (uniformGridNode a b N (gridRight N k)))
    {t : ℝ} (ht : t ∈ Set.Icc (uniformGridNode a b N (gridLeft N k))
      (uniformGridNode a b N (gridRight N k))) :
    piecewiseLinearInterp a b N p t = piecewiseLinearInterp a b N q t := by
  rw [piecewiseLinearInterp_eq_on_subinterval hab hN p k ht,
    piecewiseLinearInterp_eq_on_subinterval hab hN q k ht, h0, h1]

lemma exists_subinterval_mem_Icc {a b : ℝ} {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ k : Fin (N - 1), t ∈ Set.Icc (uniformGridNode a b N (gridLeft N k))
      (uniformGridNode a b N (gridRight N k)) := by
  let S : Finset (Fin (N - 1)) :=
    Finset.univ.filter fun k : Fin (N - 1) ↦ uniformGridNode a b N (gridLeft N k) ≤ t
  have h0_mem : (⟨0, by omega⟩ : Fin (N - 1)) ∈ S := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa [uniformGridNode] using ht.1⟩
  let k₀ := S.max' ⟨⟨0, by omega⟩, h0_mem⟩
  refine ⟨k₀, (Finset.mem_filter.mp (S.max'_mem ⟨⟨0, by omega⟩, h0_mem⟩)).2, ?_⟩
  by_contra hgt; push Not at hgt
  by_cases hlast : k₀.val + 1 < N - 1
  · let k₁ : Fin (N - 1) := ⟨k₀.val + 1, hlast⟩
    have hle : k₁.val ≤ k₀.val := S.le_max' k₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
    change k₀.val + 1 ≤ k₀.val at hle; omega
  · have heq : k₀.val + 1 = N - 1 := by omega
    have hlast_eq : uniformGridNode a b N (gridRight N k₀) = b := by
      have : gridRight N k₀ = ⟨N - 1, by omega⟩ := by ext; simp [heq]
      rw [this, uniformGridNode_last a b hN]
    linarith [ht.2, hlast_eq]

private lemma sum_hat_eq_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    ∑ k : Fin N, max 0 (1 - |max a (min b t) - uniformGridNode a b N k| /
        ((b - a) / ((N : ℝ) - 1))) = 1 := by
  set tc := max a (min b t)
  have htc : tc ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  obtain ⟨j, hj⟩ := exists_subinterval_mem_Icc hN htc
  have hconst := piecewiseLinearInterp_eq_on_subinterval hab hN (fun _ ↦ (1 : ℝ)) j hj
  have htc_fix : max a (min b tc) = tc := by rw [min_eq_right htc.2, max_eq_right htc.1]
  rw [piecewiseLinearInterp, dite_eq_left ⟨hN, hab⟩] at hconst; simpa [htc_fix] using hconst

lemma abs_piecewiseLinearInterp_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    {p : ℝ → ℝ} {C : ℝ} (hp : ∀ t ∈ Set.Icc a b, |p t| ≤ C) (t : ℝ) :
    |piecewiseLinearInterp a b N p t| ≤ C := by
  rw [piecewiseLinearInterp, dite_eq_left ⟨hN, hab⟩]
  calc |∑ k : Fin N,
        max 0 (1 - |max a (min b t) - uniformGridNode a b N k| / ((b - a) / ((N : ℝ) - 1))) *
          p (uniformGridNode a b N k)|
      ≤ ∑ k : Fin N,
          max 0 (1 - |max a (min b t) - uniformGridNode a b N k| / ((b - a) / ((N : ℝ) - 1))) *
            |p (uniformGridNode a b N k)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (le_max_left _ _)]
    _ ≤ (∑ k : Fin N,
          max 0 (1 - |max a (min b t) - uniformGridNode a b N k| / ((b - a) / ((N : ℝ) - 1)))) *
          C := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (hp _ (uniformGridNode_mem_Icc hab.le hN k)) (le_max_left _ _)
    _ = C := by rw [sum_hat_eq_one hab hN t, one_mul]

/-- Continuous functions on `[a, b]` converge in $L^2([a, b])$ under uniform-grid
piecewise-linear interpolation. -/
theorem piecewiseLinearInterp_tendsto_L2_of_continuousOn {a b : ℝ} (hab : a < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc a b)) :
    Tendsto (fun N ↦ ∫ t in a..b, (piecewiseLinearInterp a b N p t - p t) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; have hba : 0 < b - a := sub_pos.mpr hab
  let η : ℝ := √(ε / (2 * (b - a))); have hηpos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hηsq : η ^ 2 * (b - a) < ε := by rw [Real.sq_sqrt (by positivity)]; field_simp; linarith
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hp) η hηpos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ + 1)
  refine ⟨max 2 N₀, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 N₀).trans hN
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN2; linarith
  have hstep_lt : (b - a) / ((N : ℝ) - 1) < δ := by
    have h1 : (b - a) / δ + 1 < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right 2 N₀).trans hN))
    rw [div_lt_iff₀ hN1pos]; have : (b - a) / δ < (N : ℝ) - 1 := by linarith
    rwa [div_lt_iff₀ hδpos, mul_comm] at this
  have hpt : ∀ t ∈ Set.Icc a b, (piecewiseLinearInterp a b N p t - p t) ^ 2 ≤ η ^ 2 := fun t ht ↦ by
    obtain ⟨k, hk⟩ := exists_subinterval_mem_Icc hN2 ht
    have hdiff := uniformGridNode_succ_sub a b N k
    have hp0 : |p (uniformGridNode a b N (gridLeft N k)) - p t| < η := by
      have hd : dist (uniformGridNode a b N (gridLeft N k)) t < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hk.1)]; linarith [hk.2, hdiff]
      simpa [Real.dist_eq] using hδ _ (uniformGridNode_mem_Icc hab.le hN2 (gridLeft N k)) t ht hd
    have hp1 : |p (uniformGridNode a b N (gridRight N k)) - p t| < η := by
      have hd : dist (uniformGridNode a b N (gridRight N k)) t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk.2)]; linarith [hk.1, hdiff]
      simpa [Real.dist_eq] using hδ _ (uniformGridNode_mem_Icc hab.le hN2 (gridRight N k)) t ht hd
    let θ := (t - uniformGridNode a b N (gridLeft N k)) / ((b - a) / ((N : ℝ) - 1))
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hk.1) (grid_step_pos hab hN2).le
    have hθ1 : θ ≤ 1 := (div_le_one (grid_step_pos hab hN2)).mpr (by linarith [hk.2, hdiff])
    have hsub : piecewiseLinearInterp a b N p t - p t =
        (1 - θ) * (p (uniformGridNode a b N (gridLeft N k)) - p t) +
          θ * (p (uniformGridNode a b N (gridRight N k)) - p t) := by
      rw [piecewiseLinearInterp_eq_on_subinterval hab hN2 p k hk]; dsimp [θ]; ring
    have habs : |piecewiseLinearInterp a b N p t - p t| ≤ η := by
      rw [hsub]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
      nlinarith [hp0, hp1]
    rw [← sq_abs (piecewiseLinearInterp a b N p t - p t)]; gcongr
  have hint_lhs :
      IntervalIntegrable (fun t ↦ (piecewiseLinearInterp a b N p t - p t) ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact (((piecewiseLinearInterp_continuous a b N p).continuousOn.sub hp).pow 2).integrableOn_Icc
  have hnn : 0 ≤ ∫ t in a..b, (piecewiseLinearInterp a b N p t - p t) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hle := intervalIntegral.integral_mono_on hab.le hint_lhs intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; nlinarith

/-- Union of `N`-point uniform-grid subintervals having at least one endpoint in `E`. -/
noncomputable def gridCrossingSet (a b : ℝ) (N : ℕ) (E : Set ℝ) : Set ℝ :=
  ⋃ (k : Fin (N - 1))
    (_ : uniformGridNode a b N (gridLeft N k) ∈ E ∨ uniformGridNode a b N (gridRight N k) ∈ E),
    Set.Icc (uniformGridNode a b N (gridLeft N k)) (uniformGridNode a b N (gridRight N k))

lemma gridCrossingSet_def (a b : ℝ) (N : ℕ) (E : Set ℝ) :
    gridCrossingSet a b N E =
      ⋃ (k : Fin (N - 1))
        (_ : uniformGridNode a b N (gridLeft N k) ∈ E ∨ uniformGridNode a b N (gridRight N k) ∈ E),
        Set.Icc (uniformGridNode a b N (gridLeft N k))
          (uniformGridNode a b N (gridRight N k)) := rfl

lemma measurableSet_gridCrossingSet (a b : ℝ) (N : ℕ) (E : Set ℝ) :
    MeasurableSet (gridCrossingSet a b N E) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_Icc

lemma gridCrossingSet_subset_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 2 ≤ N) (E : Set ℝ) :
    gridCrossingSet a b N E ⊆ Set.Icc a b := by
  intro t ht; simp only [gridCrossingSet, mem_iUnion, exists_prop] at ht; obtain ⟨k, _, htk⟩ := ht
  exact ⟨(uniformGridNode_mem_Icc hab hN (gridLeft N k)).1.trans htk.1,
    htk.2.trans (uniformGridNode_mem_Icc hab hN (gridRight N k)).2⟩

private lemma two_mul_add_two_mul_sq (u v : ℝ) : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

private lemma integrableOn_sq_diff_bounded {f g : ℝ → ℝ} {a b C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hfC : ∀ t ∈ Set.Icc a b, |f t| ≤ C) (hgC : ∀ t ∈ Set.Icc a b, |g t| ≤ C) :
    IntegrableOn (fun t ↦ (f t - g t) ^ 2) (Set.Icc a b) volume := by
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    ((hf.sub hg).pow 2) ((2 * max C 0) ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hsub : |f t - g t| ≤ 2 * max C 0 :=
    (abs_sub _ _).trans (by linarith [hfC t ht, hgC t ht, le_max_left C 0])
  simpa [Real.norm_eq_abs, abs_sq] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hsub

private lemma integral_sq_diff_le_of_eqOn {f g : ℝ → ℝ} {a b C : ℝ} {B : Set ℝ}
    (hab : a ≤ b) (hB_meas : MeasurableSet B) (hB_sub : B ⊆ Set.Icc a b)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hfC : ∀ t ∈ Set.Icc a b, |f t| ≤ C) (hgC : ∀ t ∈ Set.Icc a b, |g t| ≤ C)
    (heq : ∀ t ∈ Set.Icc a b \ B, f t = g t) :
    ∫ t in a..b, (f t - g t) ^ 2 ≤ 4 * C ^ 2 * (volume B).toReal := by
  have hint_fg := integrableOn_sq_diff_bounded hf hg hfC hgC
  have hint_ind : IntegrableOn (B.indicator fun _ ↦ 4 * C ^ 2) (Set.Icc a b) volume :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).indicator hB_meas
  have hpt : ∀ t ∈ Set.Icc a b, (f t - g t) ^ 2 ≤ B.indicator (fun _ ↦ 4 * C ^ 2) t := fun t ht ↦ by
    by_cases htB : t ∈ B
    · rw [Set.indicator_of_mem htB]
      have hsub : |f t - g t| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hfC t ht, hgC t ht])
      rw [← sq_abs (f t - g t)]
      exact ((sq_le_sq₀ (abs_nonneg _) (by linarith [abs_nonneg (f t - g t)])).mpr hsub).trans_eq
        (by ring)
    · rw [Set.indicator_of_notMem htB, heq t ⟨ht, htB⟩, sub_self, zero_pow two_ne_zero]
  have hle := setIntegral_mono_on hint_fg hint_ind measurableSet_Icc hpt
  have hind_eq : ∫ t in Set.Icc a b, B.indicator (fun _ ↦ 4 * C ^ 2) t =
      4 * C ^ 2 * (volume B).toReal := by
    rw [setIntegral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real_def,
      Set.inter_eq_self_of_subset_right hB_sub, mul_comm]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact hle.trans_eq hind_eq

private lemma intervalIntegral_sq_tri_le {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → ℝ}
    {δ₁ δ₂ bound : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hh : AEStronglyMeasurable h (volume.restrict (Set.Icc a b)))
    (hfC : ∀ t ∈ Set.Icc a b, |f t| ≤ bound) (hgC : ∀ t ∈ Set.Icc a b, |g t| ≤ bound)
    (hhC : ∀ t ∈ Set.Icc a b, |h t| ≤ bound)
    (h₁ : ∫ t in a..b, (f t - g t) ^ 2 ≤ δ₁) (h₂ : ∫ t in a..b, (g t - h t) ^ 2 ≤ δ₂) :
    ∫ t in a..b, (f t - h t) ^ 2 ≤ 2 * δ₁ + 2 * δ₂ := by
  have hint₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_sq_diff_bounded hf hg hfC hgC)
  have hint₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_sq_diff_bounded hg hh hgC hhC)
  have hint₃ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_sq_diff_bounded hf hh hfC hhC)
  have hmono := intervalIntegral.integral_mono_on hab hint₃
    ((hint₁.const_mul 2).add (hint₂.const_mul 2)) fun t _ ↦ by
      simpa [sub_add_sub_cancel] using two_mul_add_two_mul_sq (f t - g t) (g t - h t)
  have hadd : ∫ t in a..b, (2 * (f t - g t) ^ 2 + 2 * (g t - h t) ^ 2) =
      2 * (∫ t in a..b, (f t - g t) ^ 2) + 2 * (∫ t in a..b, (g t - h t) ^ 2) := by
    rw [intervalIntegral.integral_add (hint₁.const_mul 2) (hint₂.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

/-- Sharp quantifier-order version of Lusin grid-crossing $L^2$ convergence. -/
theorem piecewiseLinearInterp_tendsto_L2_of_exists_closed_gridCrossing
    {a b : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp_meas : Measurable p) (hp_bdd : ∃ C, ∀ t ∈ Set.Icc a b, |p t| ≤ C)
    (hp_lusin : ∀ ε₀ > 0, ∀ δ > 0, ∃ T ⊆ Set.Icc a b, IsClosed T ∧ ContinuousOn p T ∧
      volume (Set.Icc a b \ T) < ENNReal.ofReal ε₀ ∧
      ∀ᶠ N in atTop, volume (gridCrossingSet a b N (Set.Icc a b \ T)) < ENNReal.ofReal δ) :
    Tendsto (fun N ↦ ∫ t in a..b, (piecewiseLinearInterp a b N p t - p t) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨C₀, hC₀⟩ := hp_bdd; let C : ℝ := max C₀ 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpC : ∀ t ∈ Set.Icc a b, |p t| ≤ C := fun t ht ↦ (hC₀ t ht).trans (le_max_left _ _)
  let εbar : ℝ := ε / (48 * C ^ 2); have hεbar : 0 < εbar := by positivity
  obtain ⟨T, hT_sub, hT_closed, hpT, hvolT, hcross⟩ := hp_lusin εbar hεbar εbar hεbar
  let fT : C(T, ℝ) := ⟨fun x ↦ p x.1, continuousOn_iff_continuous_domRestrict.mp hpT⟩
  obtain ⟨q, hq_mem, hq_res⟩ := fT.exists_restrict_eq_forall_mem_of_closed (t := Set.Icc (-C) C)
    (fun x ↦ abs_le.mp (hpC x.1 (hT_sub x.2))) ⟨0, by linarith, by linarith⟩ hT_closed
  have hqC : ∀ t ∈ Set.Icc a b, |q t| ≤ C := fun t _ ↦ abs_le.mpr (hq_mem t)
  have hqp : ∀ t ∈ T, q t = p t := fun t ht ↦ ContinuousMap.congr_fun hq_res ⟨t, ht⟩
  have hq_int : ∫ t in a..b, (q t - p t) ^ 2 ≤ ε / 12 := by
    have hle := integral_sq_diff_le_of_eqOn hab.le (measurableSet_Icc.diff hT_closed.measurableSet)
      Set.sdiff_subset q.continuous.aestronglyMeasurable hp_meas.aestronglyMeasurable
      hqC hpC fun t ht ↦ hqp t (by_contra fun hn ↦ ht.2 ⟨ht.1, hn⟩)
    exact (hle.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal hεbar.le hvolT.le) (by positivity))).trans_eq
      (by dsimp [εbar]; field_simp [hCpos.ne']; ring)
  have hq_conv := eventually_atTop.mpr <| (Metric.tendsto_atTop.mp
    (piecewiseLinearInterp_tendsto_L2_of_continuousOn hab q.continuous.continuousOn))
    (ε / 12) (by positivity)
  obtain ⟨N₀, hN₀⟩ := ((eventually_ge_atTop 2).and (hcross.and hq_conv)).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨hN2, hM_lt, hqL_lt⟩ := hN₀ N hN
  let LN := piecewiseLinearInterp a b N p; let LbarN := piecewiseLinearInterp a b N q
  have hLN_C : ∀ t ∈ Set.Icc a b, |LN t| ≤ C := fun t _ ↦ abs_piecewiseLinearInterp_le hab hN2 hpC t
  have hLbarN_C : ∀ t ∈ Set.Icc a b, |LbarN t| ≤ C :=
    fun t _ ↦ abs_piecewiseLinearInterp_le hab hN2 hqC t
  have hLN_eq : ∀ t ∈ Set.Icc a b \ gridCrossingSet a b N (Set.Icc a b \ T), LN t = LbarN t := by
    intro t ht; obtain ⟨k, hk⟩ := exists_subinterval_mem_Icc hN2 ht.1
    refine piecewiseLinearInterp_congr_subinterval hab hN2 k (hqp _ ?_).symm (hqp _ ?_).symm hk <;>
      · by_contra hnot; apply ht.2; simp only [gridCrossingSet, mem_iUnion, exists_prop]
        exact ⟨k, by simp [uniformGridNode_mem_Icc hab.le hN2, hnot], hk⟩
  have hLdiff : ∫ t in a..b, (LN t - LbarN t) ^ 2 ≤ ε / 12 := by
    have hle := integral_sq_diff_le_of_eqOn hab.le
      (measurableSet_gridCrossingSet a b N (Set.Icc a b \ T))
      (gridCrossingSet_subset_Icc hab.le hN2 _)
      (piecewiseLinearInterp_continuous a b N p).aestronglyMeasurable
      (piecewiseLinearInterp_continuous a b N q).aestronglyMeasurable hLN_C hLbarN_C hLN_eq
    exact (hle.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal hεbar.le hM_lt.le) (by positivity))).trans_eq
      (by dsimp [εbar]; field_simp [hCpos.ne']; ring)
  have hLq_le : ∫ t in a..b, (LbarN t - q t) ^ 2 ≤ ε / 12 := by
    have hnn : 0 ≤ ∫ t in a..b, (LbarN t - q t) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hqL_lt; exact hqL_lt.le
  have hLNq := intervalIntegral_sq_tri_le hab.le
    (piecewiseLinearInterp_continuous a b N p).aestronglyMeasurable
    (piecewiseLinearInterp_continuous a b N q).aestronglyMeasurable
    q.continuous.aestronglyMeasurable hLN_C hLbarN_C hqC hLdiff hLq_le
  have hLNp := intervalIntegral_sq_tri_le hab.le
    (piecewiseLinearInterp_continuous a b N p).aestronglyMeasurable
    q.continuous.aestronglyMeasurable hp_meas.aestronglyMeasurable hLN_C hqC hpC hLNq hq_int
  have hnn : 0 ≤ ∫ t in a..b, (LN t - p t) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

/-- Lusin closed-set approximation with vanishing grid-crossing intervals implies $L^2$ convergence.
-/
theorem piecewiseLinearInterp_tendsto_L2_of_lusin_grid
    {a b : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp_meas : Measurable p) (hp_bdd : ∃ C, ∀ t ∈ Set.Icc a b, |p t| ≤ C)
    (hp_lusin : ∀ ε₀ > 0, ∃ T ⊆ Set.Icc a b, IsClosed T ∧ ContinuousOn p T ∧
      volume (Set.Icc a b \ T) < ENNReal.ofReal ε₀ ∧
      ∀ δ > 0, ∀ᶠ N in atTop,
        volume (gridCrossingSet a b N (Set.Icc a b \ T)) < ENNReal.ofReal δ) :
    Tendsto (fun N ↦ ∫ t in a..b, (piecewiseLinearInterp a b N p t - p t) ^ 2) atTop (𝓝 0) :=
  piecewiseLinearInterp_tendsto_L2_of_exists_closed_gridCrossing hab hp_meas hp_bdd
    fun ε₀ hε₀ δ hδ ↦ let ⟨T, h1, h2, h3, h4, h5⟩ := hp_lusin ε₀ hε₀; ⟨T, h1, h2, h3, h4, h5 δ hδ⟩

private lemma gridCrossingSet_openUnion_measure_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    (F : Finset (ℝ × ℝ)) :
    volume (gridCrossingSet a b N ((⋃ iv ∈ F, Set.Ioo iv.1 iv.2) ∩ Set.Icc a b)) ≤
      volume ((⋃ iv ∈ F, Set.Ioo iv.1 iv.2) ∩ Set.Icc a b) +
        (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * ((b - a) / ((N : ℝ) - 1))) := by
  let U : Set ℝ := ⋃ iv ∈ F, Set.Ioo iv.1 iv.2; let h : ℝ := (b - a) / ((N : ℝ) - 1)
  let W : Set ℝ := ⋃ iv ∈ F, Set.Icc (iv.1 - h) (iv.2 + h)
  have hsub_inter : gridCrossingSet a b N (U ∩ Set.Icc a b) ⊆ W ∩ Set.Icc a b := by
    refine subset_inter ?_ (gridCrossingSet_subset_Icc hab.le hN _)
    intro t ht; simp only [gridCrossingSet, mem_iUnion, exists_prop] at ht
    obtain ⟨k, hmem, htk⟩ := ht; have hdiff := uniformGridNode_succ_sub a b N k
    have hend : ∃ x ∈ U, x ∈ Set.Icc (uniformGridNode a b N (gridLeft N k))
        (uniformGridNode a b N (gridRight N k)) := by
      rcases hmem with hk0 | hk1
      · exact ⟨_, hk0.1, le_rfl, by linarith [hdiff, grid_step_pos hab hN]⟩
      · exact ⟨_, hk1.1, by linarith [hdiff, grid_step_pos hab hN], le_rfl⟩
    obtain ⟨x, hxU, hxk⟩ := hend; obtain ⟨iv, hivF, hxiv⟩ := mem_iUnion₂.mp hxU
    exact mem_biUnion hivF ⟨by linarith [htk.1, hxk.2, hdiff, hxiv.1],
      by linarith [htk.2, hxk.1, hdiff, hxiv.2]⟩
  have hdiff_sub : (W ∩ Set.Icc a b) \ (U ∩ Set.Icc a b) ⊆
      ⋃ iv ∈ F, (Set.Icc (iv.1 - h) iv.1 ∪ Set.Icc iv.2 (iv.2 + h)) := by
    intro t ⟨⟨htW, htI⟩, htU⟩; obtain ⟨iv, hivF, ht_iv⟩ := mem_iUnion₂.mp htW
    refine mem_biUnion hivF ?_; by_contra hnot; rw [mem_union, not_or] at hnot
    have hlt1 : iv.1 < t := by by_contra hle; push Not at hle; exact hnot.1 ⟨ht_iv.1, hle⟩
    have hlt2 : t < iv.2 := by by_contra hle; push Not at hle; exact hnot.2 ⟨hle, ht_iv.2⟩
    exact htU ⟨mem_biUnion hivF ⟨hlt1, hlt2⟩, htI⟩
  have hB_meas : volume (⋃ iv ∈ F, (Set.Icc (iv.1 - h) iv.1 ∪ Set.Icc iv.2 (iv.2 + h))) ≤
      (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * h) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun iv _ ↦ (measure_union_le _ _).trans_eq ?_
    rw [Real.volume_Icc, Real.volume_Icc, show iv.1 - (iv.1 - h) = h by ring,
      show iv.2 + h - iv.2 = h by ring,
      ← ENNReal.ofReal_add (grid_step_pos hab hN).le (grid_step_pos hab hN).le, two_mul]
  have hun : W ∩ Set.Icc a b ⊆ (U ∩ Set.Icc a b) ∪ ((W ∩ Set.Icc a b) \ (U ∩ Set.Icc a b)) :=
    fun x hx ↦ by by_cases hxU : x ∈ U ∩ Set.Icc a b <;> [exact Or.inl hxU; exact Or.inr ⟨hx, hxU⟩]
  exact ((measure_mono hsub_inter).trans (measure_mono hun)).trans
    ((measure_union_le _ _).trans (add_le_add_right ((measure_mono hdiff_sub).trans hB_meas) _))

/-- Functions piecewise continuous outside arbitrarily small finite unions of open intervals
converge in $L^2([a, b])$ under uniform-grid piecewise-linear interpolation. -/
theorem piecewiseLinearInterp_tendsto_L2_of_piecewiseCont_outside_small
    {a b : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp_meas : Measurable p) (hp_bdd : ∃ C, ∀ t ∈ Set.Icc a b, |p t| ≤ C)
    (hp_pc : ∀ δ > 0, ∃ (F : Finset (ℝ × ℝ)) (S : Set ℝ), S.Finite ∧
      volume ((⋃ iv ∈ F, Set.Ioo iv.1 iv.2) ∩ Set.Icc a b) ≤ ENNReal.ofReal δ ∧
      ContinuousOn p ((Set.Icc a b \ ⋃ iv ∈ F, Set.Ioo iv.1 iv.2) \ S)) :
    Tendsto (fun N ↦ ∫ t in a..b, (piecewiseLinearInterp a b N p t - p t) ^ 2) atTop (𝓝 0) := by
  classical
  refine piecewiseLinearInterp_tendsto_L2_of_exists_closed_gridCrossing hab hp_meas hp_bdd ?_
  intro ε₀ hε₀ δ hδ; let m : ℝ := min ε₀ δ; have hm_pos : 0 < m := lt_min hε₀ hδ
  obtain ⟨F, S, hS, hvolM, hcont⟩ := hp_pc (m / 3) (by positivity)
  let Sfin : Finset ℝ := hS.toFinset; let η : ℝ := m / (6 * ((Sfin.card : ℝ) + 1))
  have hηpos : 0 < η := by positivity
  let F' : Finset (ℝ × ℝ) := F ∪ Sfin.image fun s ↦ (s - η, s + η)
  let U : Set ℝ := ⋃ iv ∈ F', Set.Ioo iv.1 iv.2; let T : Set ℝ := Set.Icc a b \ U
  have hT_closed : IsClosed T := isClosed_Icc.sdiff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)
  have hT_cont : ContinuousOn p T := hcont.mono fun t ht ↦
    ⟨⟨ht.1, fun htM ↦ ht.2 (let ⟨iv, hiv, htiv⟩ := mem_iUnion₂.mp htM
      mem_biUnion (Finset.mem_union_left _ hiv) htiv)⟩,
    fun htS ↦ ht.2 (mem_biUnion (Finset.mem_union_right F (Finset.mem_image_of_mem _
      (hS.mem_toFinset.mpr htS))) ⟨by linarith, by linarith⟩)⟩
  have hU_eq : U = (⋃ iv ∈ F, Set.Ioo iv.1 iv.2) ∪ ⋃ s ∈ Sfin, Set.Ioo (s - η) (s + η) := by
    ext t; simp only [U, F', Finset.mem_union, Finset.mem_image, mem_iUnion, exists_prop, mem_union]
    exact ⟨fun ⟨iv, h, ht⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨iv, h1, ht⟩)
        (fun ⟨s, hs, hsq⟩ ↦ by rw [← hsq] at ht; exact Or.inr ⟨s, hs, ht⟩),
      fun h ↦ h.elim (fun ⟨iv, h1, ht⟩ ↦ ⟨iv, Or.inl h1, ht⟩)
        (fun ⟨s, hs, ht⟩ ↦ ⟨(s - η, s + η), Or.inr ⟨s, hs, rfl⟩, ht⟩)⟩
  have hvolU : volume (U ∩ Set.Icc a b) ≤ ENNReal.ofReal (2 * m / 3) := by
    have hvol1 : ∀ s : ℝ, volume (Set.Ioo (s - η) (s + η)) = ENNReal.ofReal (2 * η) := fun s ↦ by
      rw [Real.volume_Ioo]; congr 1; ring
    have hSvol : volume (⋃ s ∈ Sfin, Set.Ioo (s - η) (s + η)) ≤ ENNReal.ofReal (m / 3) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      simp_rw [hvol1, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : (Sfin.card : ℝ) / ((Sfin.card : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have heq : (Sfin.card : ℝ) * (2 * η) =
          (m / 3) * ((Sfin.card : ℝ) / ((Sfin.card : ℝ) + 1)) := by dsimp [η]; field_simp; ring
      rw [heq]; nlinarith
    have hadd : volume (U ∩ Set.Icc a b) ≤ volume ((⋃ iv ∈ F, Set.Ioo iv.1 iv.2) ∩ Set.Icc a b) +
        volume ((⋃ s ∈ Sfin, Set.Ioo (s - η) (s + η)) ∩ Set.Icc a b) := by
      rw [hU_eq, Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hadd.trans ?_
    refine (add_le_add hvolM ((measure_mono Set.inter_subset_left).trans hSvol)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hdiff_eq : Set.Icc a b \ T = U ∩ Set.Icc a b := by ext t; simp [T, and_comm]
  have hvolT : volume (Set.Icc a b \ T) < ENNReal.ofReal ε₀ :=
    hdiff_eq ▸ hvolU.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε₀).mpr (by linarith [min_le_left ε₀ δ]))
  have hcross : ∀ᶠ N in atTop,
      volume (gridCrossingSet a b N (Set.Icc a b \ T)) < ENNReal.ofReal δ := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (6 * (F'.card : ℝ) * (b - a) / m + 2)
    rw [eventually_atTop]; refine ⟨max 2 N₀, fun N hN ↦ ?_⟩
    have hN2 : 2 ≤ N := (le_max_left 2 N₀).trans hN
    have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN2; linarith
    have hNgt : 6 * (F'.card : ℝ) * (b - a) < ((N : ℝ) - 1) * m := by
      have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr ((le_max_right 2 N₀).trans hN)
      exact (div_lt_iff₀ hm_pos).mp (by linarith)
    have hcard_mul : (F'.card : ℝ) * (2 * ((b - a) / ((N : ℝ) - 1))) < m / 3 := by
      rw [show (F'.card : ℝ) * (2 * ((b - a) / ((N : ℝ) - 1))) =
        (F'.card : ℝ) * (2 * (b - a)) / ((N : ℝ) - 1) by ring, div_lt_iff₀ hN1pos]; linarith
    have hterm2 : (F'.card : ℝ≥0∞) * ENNReal.ofReal (2 * ((b - a) / ((N : ℝ) - 1))) <
        ENNReal.ofReal (m / 3) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]; exact hcard_mul
    have hfinU : volume (U ∩ Set.Icc a b) ≠ ∞ :=
      ((measure_mono Set.inter_subset_right).trans_lt isCompact_Icc.measure_lt_top).ne
    rw [hdiff_eq]; refine (gridCrossingSet_openUnion_measure_le hab hN2 F').trans_lt
      ((ENNReal.add_lt_add_of_le_of_lt hfinU hvolU hterm2).trans_le ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε₀ δ])
  exact ⟨T, Set.sdiff_subset, hT_closed, hT_cont, hvolT, hcross⟩

/-! #### Positive and Negative Witnesses -/

/-- Step function equal to `0` for `t < 1 / 2` and `1` for `t ≥ 1 / 2`. -/
noncomputable def stepHalf (t : ℝ) : ℝ := if t < 1 / 2 then 0 else 1

private lemma stepHalf_of_lt {t : ℝ} (ht : t < 1 / 2) : stepHalf t = 0 := ite_eq_left ht
private lemma stepHalf_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : stepHalf t = 1 :=
  ite_eq_right (not_lt.mpr ht)
private lemma continuousOn_stepHalf : ContinuousOn stepHalf (Set.Icc 0 1 \ {1 / 2}) := fun t ht ↦ by
  rcases lt_or_gt_of_ne (by simpa using ht.2) with hlt | hgt
  · exact ContinuousAt.continuousWithinAt <| continuousAt_const.congr
      (eventually_of_mem (Iio_mem_nhds hlt) fun _ hs ↦ (stepHalf_of_lt (by simpa using hs)).symm)
  · exact ContinuousAt.continuousWithinAt <| continuousAt_const.congr
      (eventually_of_mem (Ioi_mem_nhds hgt) fun _ hs ↦ (stepHalf_of_ge (by simpa using hs.le)).symm)

lemma isRegulatedPiecewiseContOn_stepHalf : IsRegulatedPiecewiseContOn stepHalf 0 1 := by
  have hbdd : Bornology.IsBounded (stepHalf '' Set.Icc 0 1) :=
    isBounded_of_norm_bound (C := 1) fun t _ ↦ by dsimp [stepHalf]; split_ifs <;> norm_num
  have hrc : ∀ t ∈ Set.Ico (0 : ℝ) 1, Tendsto stepHalf (𝓝[>] t) (𝓝 (stepHalf t)) := fun t _ ↦ by
    by_cases hlt : t < 1 / 2
    · rw [stepHalf_of_lt hlt]
      exact tendsto_const_nhds.congr' (eventuallyEq_of_mem
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
        fun _ hs ↦ (stepHalf_of_lt (by simpa using hs.2)).symm)
    · rw [stepHalf_of_ge (not_lt.mp hlt)]
      exact tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin
        fun _ hs ↦ (stepHalf_of_ge ((not_lt.mp hlt).trans hs.le)).symm)
  have hll : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ l, Tendsto stepHalf (𝓝[<] t) (𝓝 l) := fun t _ ↦ by
    by_cases hle : t ≤ 1 / 2
    · exact ⟨0, tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin
        fun _ hs ↦ (stepHalf_of_lt (lt_of_lt_of_le hs hle)).symm)⟩
    · exact ⟨1, tendsto_const_nhds.congr' (eventuallyEq_of_mem
        (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge hle))) self_mem_nhdsWithin)
        fun _ hs ↦ (stepHalf_of_ge hs.1.le).symm)⟩
  have hlc : (0 : ℝ) < 1 → Tendsto stepHalf (𝓝[<] 1) (𝓝 (stepHalf 1)) := fun _ ↦ by
    rw [stepHalf_of_ge (by norm_num)]
    exact tendsto_const_nhds.congr' (eventuallyEq_of_mem
      (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
        self_mem_nhdsWithin) fun _ hs ↦ (stepHalf_of_ge (by simpa using hs.1.le)).symm)
  exact ⟨hbdd, ⟨{1 / 2}, finite_singleton _, continuousOn_stepHalf⟩,
    fun t ht ↦ ⟨stepHalf t, hrc t ht⟩, hll, hrc, hlc⟩

lemma not_continuousOn_stepHalf : ¬ ContinuousOn stepHalf (Set.Icc 0 1) := by
  intro hcont
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 / 2 : ℝ) := mem_of_superset
    (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      self_mem_nhdsWithin) fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
  have h1 : Tendsto stepHalf (𝓝[<] (1 / 2 : ℝ)) (𝓝 1) := by
    have h1' := (hcont (1 / 2) (by norm_num)).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
    rwa [stepHalf_of_ge le_rfl] at h1'
  have h0 : Tendsto stepHalf (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin
      fun _ hx ↦ (stepHalf_of_lt hx).symm)
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- Bundled `PiecewiseContIcc` element representing the step function `stepHalf` on `[0, 1]`. -/
noncomputable def stepHalfPiecewise : PiecewiseContIcc ℝ 0 1 zero_lt_one :=
  PiecewiseContIcc.ofIsRegulated isRegulatedPiecewiseContOn_stepHalf

theorem stepHalf_piecewiseLinearInterp_tendsto_L2 :
    Tendsto (fun N ↦ ∫ t in (0 : ℝ)..1, (piecewiseLinearInterp 0 1 N stepHalf t - stepHalf t) ^ 2)
      atTop (𝓝 0) := piecewiseLinearInterp_tendsto_L2_of_piecewiseCont_outside_small zero_lt_one
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    ⟨1, fun _ _ ↦ by dsimp [stepHalf]; split_ifs <;> norm_num⟩
    fun _ _ ↦ ⟨∅, {1 / 2}, finite_singleton _, by simp, by simpa using continuousOn_stepHalf⟩

/-- Dirichlet indicator of rational numbers on `ℝ`. -/
noncomputable def dirichletIndicator (t : ℝ) : ℝ :=
  @ite ℝ (t ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) 1 0
private lemma dirichletIndicator_of_mem {t : ℝ} (ht : t ∈ Set.range ((↑) : ℚ → ℝ)) :
    dirichletIndicator t = 1 := by simp [dirichletIndicator, ht]
private lemma dirichletIndicator_of_notMem {t : ℝ} (ht : t ∉ Set.range ((↑) : ℚ → ℝ)) :
    dirichletIndicator t = 0 := by simp [dirichletIndicator, ht]

theorem not_isRegulatedPiecewiseContOn_dirichlet :
    ¬ IsRegulatedPiecewiseContOn dirichletIndicator 0 1 := by
  intro hreg; have hrc := hreg.2.2.2.2.1 0 ⟨le_rfl, zero_lt_one⟩
  rw [dirichletIndicator_of_mem ⟨0, Rat.cast_zero⟩] at hrc
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hrc (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨x, hx_irr, hx_mem⟩ := exists_irrational_btwn (mem_Ioi.mp htu)
  have hx_gt := hu hx_mem
  rw [Set.mem_preimage, dirichletIndicator_of_notMem (fun ⟨q, hq⟩ ↦ hx_irr.ne_rat q hq.symm),
    Set.mem_Ioi] at hx_gt; linarith

theorem dirichlet_piecewiseLinearInterp_L2_sq_eq_one {N : ℕ} (hN : 2 ≤ N) :
    ∫ t in (0 : ℝ)..1,
      (piecewiseLinearInterp 0 1 N dirichletIndicator t - dirichletIndicator t) ^ 2 = 1 := by
  have hinterp1 : ∀ t : ℝ, piecewiseLinearInterp 0 1 N dirichletIndicator t = 1 := fun t ↦ by
    rw [piecewiseLinearInterp, dite_eq_left ⟨hN, zero_lt_one⟩]
    simp_rw [fun k ↦ dirichletIndicator_of_mem (uniformGridNode_mem_rat k), mul_one]
    exact sum_hat_eq_one zero_lt_one hN t
  have hnotq_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∉ Set.range ((↑) : ℚ → ℝ) :=
    ae_restrict_of_ae (ae_iff.mpr (by
      simp only [not_not]; exact (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume))
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (piecewiseLinearInterp 0 1 N dirichletIndicator t - dirichletIndicator t) ^ 2 = 1 := by
    filter_upwards [hnotq_ae] with t hnotq
    rw [hinterp1 t, dirichletIndicator_of_notMem hnotq]; norm_num
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
  norm_num

theorem not_lusin_grid_dirichlet :
    ¬ (∀ ε₀ > 0, ∃ T ⊆ Set.Icc (0 : ℝ) 1, IsClosed T ∧ ContinuousOn dirichletIndicator T ∧
      volume (Set.Icc (0 : ℝ) 1 \ T) < ENNReal.ofReal ε₀ ∧
      ∀ δ > 0, ∀ᶠ N in atTop,
        volume (gridCrossingSet 0 1 N (Set.Icc (0 : ℝ) 1 \ T)) < ENNReal.ofReal δ) := by
  intro h
  have hmeas : Measurable dirichletIndicator := by
    classical
    exact Measurable.ite (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet
      measurable_const measurable_const
  have hbdd : ∃ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, |dirichletIndicator t| ≤ C := ⟨1, fun t _ ↦ by
    by_cases hq : t ∈ Set.range ((↑) : ℚ → ℝ)
    · rw [dirichletIndicator_of_mem hq]; norm_num
    · rw [dirichletIndicator_of_notMem hq]; norm_num⟩
  have htend := piecewiseLinearInterp_tendsto_L2_of_lusin_grid zero_lt_one hmeas hbdd h
  have htend1 : Tendsto (fun N ↦ ∫ t in (0 : ℝ)..1,
      (piecewiseLinearInterp 0 1 N dirichletIndicator t - dirichletIndicator t) ^ 2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 2).mono fun N hN ↦
      (dirichlet_piecewiseLinearInterp_L2_sq_eq_one hN).symm
  exact zero_ne_one (tendsto_nhds_unique htend htend1)

end PiecewiseLinearInterp
end VariationalAnalysis
