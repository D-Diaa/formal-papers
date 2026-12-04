module

public import PaperLib.Analysis.Noncompactness.Basic

import PaperLib.Analysis.CalculusOfVariations.BorsukGenus
import Mathlib.Analysis.Convex.Join
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Kuratowski Measure of Noncompactness and Axiomatic Measures of Noncompactness

This module develops the Kuratowski (set) measure of noncompactness
`Metric.kuratowskiNoncompactness` (`α(Q)`), its exact equivalence inequalities with the Hausdorff
measure of noncompactness `χ(Q)`, its Riesz-type exact evaluation on closed balls of
infinite-dimensional normed spaces via Borsuk–Ulam, the Banaś–Goebel axiomatization
`Metric.IsMeasureOfNoncompactness`, and sharpness and completeness-necessity counterexamples.

## Main declarations

* `Metric.HasFiniteDiamCover`: finite coverings by bounded sets of diameter `< ε`, with `_def`,
  monotonicity, union, closure, boundedness, and total-boundedness characterizations.
* `Metric.kuratowskiNoncompactness`: the Kuratowski measure of noncompactness
  `α(Q) = sInf {ε : ℝ | 0 < ε ∧ HasFiniteDiamCover ε Q}` with full metric and normed-space API
  (`_def`, `_nonneg`, `_le_of_hasFiniteDiamCover`,
  `exists_hasFiniteDiamCover_of_kuratowskiNoncompactness_lt`, `_empty`, `_singleton`, `_le_diam`,
  `_eq_zero_iff`, `_eq_zero_iff_isCompact_closure`, `_mono`, `_closure`, `_union`, `_inter_le`,
  `IsometryEquiv.kuratowskiNoncompactness_image`, `_image_le_of_lipschitz`, `_vadd`, `_add_le`,
  `_smul`, and `_convexHull`).
* Equivalence and Riesz evaluation:
  `Metric.hausdorffNoncompactness_le_kuratowskiNoncompactness`,
  `Metric.kuratowskiNoncompactness_le_two_mul_hausdorffNoncompactness`,
  `Metric.kuratowskiNoncompactness_closedBall_eq_two_mul_of_not_finiteDimensional`.
* `Metric.IsMeasureOfNoncompactness`: Banaś–Goebel axiomatic measure of noncompactness on nonempty
  bounded sets in a real normed space, with `closure_convexHull_eq`,
  `isCompact_closure_of_eq_zero`, `isCompact_iInter_of_tendsto_zero`,
  `Metric.isMeasureOfNoncompactness_hausdorff`, and `Metric.isMeasureOfNoncompactness_kuratowski`.
* Sharpness and completeness counterexamples:
  `Metric.kuratowskiNoncompactness_closedBall_zeroAtInfty_nat_real`,
  `Metric.hausdorffNoncompactness_lt_kuratowski_c0_closedBall`, and
  `Metric.exists_antitone_closed_tendsto_hausdorff_iInter_empty_Ioi`.
-/

@[expose] public section

namespace Metric

open Set Bornology Filter Topology
open scoped NNReal Pointwise ZeroAtInfty

section FiniteDiamCover

variable {X : Type*} [PseudoMetricSpace X]

/-- A set `M` admits a finite cover of diameter `< ε` if there exists a finite family `S` of
bounded subsets covering `M`, each having diameter strictly less than `ε`. -/
def HasFiniteDiamCover (ε : ℝ) (M : Set X) : Prop :=
  ∃ S : Set (Set X), S.Finite ∧ M ⊆ ⋃ A ∈ S, A ∧ ∀ A ∈ S, IsBounded A ∧ diam A < ε

/-- Definitional unfolding of `Metric.HasFiniteDiamCover`. -/
lemma hasFiniteDiamCover_def {ε : ℝ} {M : Set X} :
    HasFiniteDiamCover ε M ↔
      ∃ S : Set (Set X), S.Finite ∧ M ⊆ ⋃ A ∈ S, A ∧ ∀ A ∈ S, IsBounded A ∧ diam A < ε :=
  Iff.rfl

@[simp]
lemma hasFiniteDiamCover_empty (ε : ℝ) : HasFiniteDiamCover ε (∅ : Set X) :=
  ⟨∅, finite_empty, by simp, fun _ h ↦ h.elim⟩

@[simp, grind =]
lemma hasFiniteDiamCover_singleton_iff {ε : ℝ} {x : X} :
    HasFiniteDiamCover ε ({x} : Set X) ↔ 0 < ε := by
  refine ⟨?_, fun hε ↦ ⟨{{x}}, finite_singleton {x}, by simp, fun A hA ↦ ?_⟩⟩
  · rintro ⟨S, -, hcov, hS⟩
    have hx : x ∈ ⋃ A ∈ S, A := hcov (mem_singleton x)
    rw [mem_iUnion₂] at hx; obtain ⟨A, hA, -⟩ := hx
    exact diam_nonneg.trans_lt (hS A hA).2
  · rw [mem_singleton_iff.mp hA]
    exact ⟨isBounded_singleton, by simpa only [diam_singleton] using hε⟩

lemma HasFiniteDiamCover.mono_radius {ε₁ ε₂ : ℝ} {M : Set X} (h : HasFiniteDiamCover ε₁ M)
    (hε : ε₁ ≤ ε₂) : HasFiniteDiamCover ε₂ M :=
  let ⟨S, hS_fin, hcov, hS⟩ := h
  ⟨S, hS_fin, hcov, fun A hA ↦ ⟨(hS A hA).1, (hS A hA).2.trans_le hε⟩⟩

lemma HasFiniteDiamCover.mono_set {ε : ℝ} {M₁ M₂ : Set X} (h : HasFiniteDiamCover ε M₂)
    (hM : M₁ ⊆ M₂) : HasFiniteDiamCover ε M₁ :=
  let ⟨S, hS_fin, hcov, hS⟩ := h; ⟨S, hS_fin, hM.trans hcov, hS⟩

@[simp, grind =]
lemma hasFiniteDiamCover_union_iff {ε : ℝ} {M₁ M₂ : Set X} :
    HasFiniteDiamCover ε (M₁ ∪ M₂) ↔ HasFiniteDiamCover ε M₁ ∧ HasFiniteDiamCover ε M₂ := by
  refine ⟨fun h ↦ ⟨h.mono_set subset_union_left, h.mono_set subset_union_right⟩, ?_⟩
  rintro ⟨⟨S₁, h1_fin, h1_cov, h1⟩, ⟨S₂, h2_fin, h2_cov, h2⟩⟩
  refine ⟨S₁ ∪ S₂, h1_fin.union h2_fin, union_subset
    (h1_cov.trans (biUnion_mono subset_union_left fun _ _ ↦ Subset.rfl))
    (h2_cov.trans (biUnion_mono subset_union_right fun _ _ ↦ Subset.rfl)),
    fun A hA ↦ hA.elim (h1 A) (h2 A)⟩

/-- Every set admitting a finite cover of diameter `< ε` is bounded. -/
theorem HasFiniteDiamCover.isBounded {ε : ℝ} {M : Set X} (h : HasFiniteDiamCover ε M) :
    IsBounded M :=
  let ⟨_, hS_fin, hcov, hS⟩ := h
  ((isBounded_biUnion hS_fin).mpr fun A hA ↦ (hS A hA).1).subset hcov

/-- Any finite cover of `M` of diameter `< ε` yields a finite cover of `closure M` of diameter
`< ε` by taking closures of the pieces. -/
theorem HasFiniteDiamCover.closure {ε : ℝ} {M : Set X} (h : HasFiniteDiamCover ε M) :
    HasFiniteDiamCover ε (_root_.closure M) := by
  obtain ⟨S, hS_fin, hcov, hS⟩ := h
  refine ⟨(_root_.closure : Set X → Set X) '' S, hS_fin.image _, ?_, ?_⟩
  · have hclosed : IsClosed (⋃ A ∈ S, _root_.closure A) :=
      hS_fin.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hsub : M ⊆ ⋃ A ∈ S, _root_.closure A :=
      hcov.trans (biUnion_mono Subset.rfl fun _ _ ↦ subset_closure)
    simpa only [biUnion_image] using hclosed.closure_subset_iff.mpr hsub
  · rintro _ ⟨A, hA, rfl⟩
    exact ⟨(hS A hA).1.closure, (diam_closure A).symm ▸ (hS A hA).2⟩

/-- Any finite cover of diameter `< ε` gives a finite `ε`-net by picking one representative from
each nonempty piece. -/
theorem HasFiniteDiamCover.hasFiniteEpsNet {ε : ℝ} {M : Set X} (h : HasFiniteDiamCover ε M) :
    HasFiniteEpsNet ε M := by
  classical
  obtain ⟨S, hS_fin, hcov, hS⟩ := h
  let _ : Finite {A ∈ S | A.Nonempty} := (hS_fin.sep _).to_subtype
  let rep : {A ∈ S | A.Nonempty} → X := fun A ↦ A.2.2.some
  refine ⟨range rep, finite_range rep, fun x hx ↦ ?_⟩
  have hx' : x ∈ ⋃ A ∈ S, A := hcov hx
  rw [mem_iUnion₂] at hx'; obtain ⟨A, hA, hxA⟩ := hx'
  have hAne : A.Nonempty := ⟨x, hxA⟩
  exact ⟨rep ⟨A, hA, hAne⟩, mem_range_self _,
    (dist_le_diam_of_mem (hS A hA).1 hxA hAne.some_mem).trans_lt (hS A hA).2⟩

/-- Any finite `r`-net yields a finite cover of diameter `< ε` whenever `2 * r < ε`. -/
theorem HasFiniteEpsNet.hasFiniteDiamCover {r ε : ℝ} {M : Set X} (h : HasFiniteEpsNet r M)
    (hε : 2 * r < ε) : HasFiniteDiamCover ε M := by
  obtain ⟨S, hS_fin, hS_net⟩ := h
  rcases le_or_gt r 0 with hr | hr
  · have hM : M = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨s, -, hxs⟩ := hS_net x hx; exact not_lt_of_ge dist_nonneg (hxs.trans_le hr)
    rw [hM]; exact hasFiniteDiamCover_empty ε
  · refine ⟨(fun s ↦ ball s r) '' S, hS_fin.image _, fun x hx ↦ ?_,
      fun _ ⟨_, _, hA⟩ ↦ hA ▸ ⟨isBounded_ball, (diam_ball hr.le).trans_lt hε⟩⟩
    obtain ⟨s, hs, hxs⟩ := hS_net x hx; exact mem_biUnion ⟨s, hs, rfl⟩ hxs

/-- A set is totally bounded if and only if it admits a finite cover of diameter `< ε` for every
`ε > 0`. -/
theorem totallyBounded_iff_hasFiniteDiamCover {M : Set X} :
    TotallyBounded M ↔ ∀ ε > 0, HasFiniteDiamCover ε M :=
  ⟨fun hM ε hε ↦ (totallyBounded_iff_hasFiniteEpsNet.mp hM (ε / 3)
    (by positivity)).hasFiniteDiamCover (by linarith),
   fun hM ↦ totallyBounded_iff_hasFiniteEpsNet.mpr fun ε hε ↦ (hM ε hε).hasFiniteEpsNet⟩

/-- Every bounded set admits a finite cover of diameter `< ε` for some `ε > 0`. -/
theorem _root_.Bornology.IsBounded.exists_hasFiniteDiamCover {M : Set X} (hM : IsBounded M) :
    ∃ ε > 0, HasFiniteDiamCover ε M :=
  let ⟨r, _, hnet⟩ := hM.exists_hasFiniteEpsNet
  ⟨2 * r + 1, by positivity, hnet.hasFiniteDiamCover (by linarith)⟩

/-- For a bounded set `M`, the set of positive thresholds admitting a finite cover of diameter
`< ε` is nonempty. -/
theorem nonempty_setOf_hasFiniteDiamCover {M : Set X} (hM : IsBounded M) :
    {ε : ℝ | 0 < ε ∧ HasFiniteDiamCover ε M}.Nonempty :=
  let ⟨ε, hε, hcov⟩ := hM.exists_hasFiniteDiamCover; ⟨ε, hε, hcov⟩

/-- The set of positive thresholds admitting a finite cover of diameter `< ε` for `M` is bounded
below by `0`. -/
theorem bddBelow_setOf_hasFiniteDiamCover (M : Set X) :
    BddBelow {ε : ℝ | 0 < ε ∧ HasFiniteDiamCover ε M} :=
  ⟨0, fun _ h ↦ h.1.le⟩

private lemma hasFiniteDiamCover_image_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {ε : ℝ} {M : Set X} (h : HasFiniteDiamCover ε M) :
    HasFiniteDiamCover ε (e '' M) := by
  obtain ⟨S, hS_fin, hcov, hS⟩ := h
  refine ⟨(fun A : Set X ↦ e '' A) '' S, hS_fin.image _, ?_,
    fun _ ⟨A, hA, hB⟩ ↦ hB ▸ ⟨e.isometry.lipschitzWith.isBounded_image (hS A hA).1,
      (e.diam_image A).symm ▸ (hS A hA).2⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ ⋃ A ∈ S, A := hcov hx
  rw [mem_iUnion₂] at hx'; obtain ⟨A, hA, hxA⟩ := hx'
  exact mem_biUnion ⟨A, hA, rfl⟩ (mem_image_of_mem e hxA)

/-- An isometric equivalence preserves the existence of finite covers of diameter `< ε`. -/
theorem _root_.IsometryEquiv.hasFiniteDiamCover_image_iff {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {ε : ℝ} {M : Set X} :
    HasFiniteDiamCover ε (e '' M) ↔ HasFiniteDiamCover ε M :=
  ⟨fun h ↦ by simpa only [Set.image_image, IsometryEquiv.symm_apply_apply, Set.image_id'] using
    hasFiniteDiamCover_image_of_isometryEquiv e.symm h,
   hasFiniteDiamCover_image_of_isometryEquiv e⟩

end FiniteDiamCover

section KuratowskiMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- The Kuratowski measure of noncompactness `α(Q)` of a set `Q` in a pseudometric space, defined
as the infimum of all `ε > 0` such that `Q` can be covered by finitely many bounded sets of
diameter `< ε`.
On unbounded sets, the underlying set of thresholds is empty so the totalized real `sInf` returns
`0`; all metric and normed-space theorems explicitly guard against this via
`Bornology.IsBounded`. -/
noncomputable def kuratowskiNoncompactness (Q : Set X) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ HasFiniteDiamCover ε Q}

/-- Definitional unfolding of `Metric.kuratowskiNoncompactness`. -/
lemma kuratowskiNoncompactness_def (Q : Set X) :
    kuratowskiNoncompactness Q = sInf {ε : ℝ | 0 < ε ∧ HasFiniteDiamCover ε Q} := rfl

/-- The Kuratowski measure of noncompactness is always nonnegative. -/
theorem kuratowskiNoncompactness_nonneg (Q : Set X) : 0 ≤ kuratowskiNoncompactness Q :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- If `Q` admits a finite cover of diameter `< ε` with `ε > 0`, then `α(Q) ≤ ε`. -/
theorem kuratowskiNoncompactness_le_of_hasFiniteDiamCover {Q : Set X} {ε : ℝ} (hε : 0 < ε)
    (h : HasFiniteDiamCover ε Q) : kuratowskiNoncompactness Q ≤ ε :=
  csInf_le (bddBelow_setOf_hasFiniteDiamCover Q) ⟨hε, h⟩

/-- If `Q` is bounded and `kuratowskiNoncompactness Q < ε`, then `Q` admits a finite cover of
diameter `< δ` for some `0 < δ < ε`. -/
theorem exists_hasFiniteDiamCover_of_kuratowskiNoncompactness_lt {Q : Set X} (hQ : IsBounded Q)
    {ε : ℝ} (hε : kuratowskiNoncompactness Q < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ HasFiniteDiamCover δ Q := by
  obtain ⟨δ, ⟨hδ_pos, hδ_cov⟩, hδ_lt⟩ := (csInf_lt_iff (bddBelow_setOf_hasFiniteDiamCover Q)
    (nonempty_setOf_hasFiniteDiamCover hQ)).mp hε
  exact ⟨δ, hδ_pos, hδ_lt, hδ_cov⟩

/-- If `Q` is bounded and `kuratowskiNoncompactness Q < ε`, then `Q` admits a finite cover of
diameter `< ε`. -/
theorem hasFiniteDiamCover_of_kuratowskiNoncompactness_lt {Q : Set X} (hQ : IsBounded Q)
    {ε : ℝ} (hε : kuratowskiNoncompactness Q < ε) : HasFiniteDiamCover ε Q :=
  let ⟨_, _, hδ_lt, hδ_cov⟩ := exists_hasFiniteDiamCover_of_kuratowskiNoncompactness_lt hQ hε
  hδ_cov.mono_radius hδ_lt.le

/-- Every totally bounded set has Kuratowski measure of noncompactness `0`. -/
theorem kuratowskiNoncompactness_eq_zero_of_totallyBounded {Q : Set X} (hQ : TotallyBounded Q) :
    kuratowskiNoncompactness Q = 0 :=
  le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (zero_add ε).symm ▸
    kuratowskiNoncompactness_le_of_hasFiniteDiamCover hε
      (totallyBounded_iff_hasFiniteDiamCover.mp hQ ε hε)) (kuratowskiNoncompactness_nonneg Q)

/-- The empty set has Kuratowski measure of noncompactness `0`. -/
@[simp, grind =]
theorem kuratowskiNoncompactness_empty : kuratowskiNoncompactness (∅ : Set X) = 0 :=
  kuratowskiNoncompactness_eq_zero_of_totallyBounded totallyBounded_empty

/-- Every singleton has Kuratowski measure of noncompactness `0`. -/
@[simp, grind =]
theorem kuratowskiNoncompactness_singleton (x : X) : kuratowskiNoncompactness ({x} : Set X) = 0 :=
  kuratowskiNoncompactness_eq_zero_of_totallyBounded (totallyBounded_singleton x)

/-- For any bounded set `Q`, the Kuratowski measure of noncompactness is at most `diam Q`. -/
theorem kuratowskiNoncompactness_le_diam {Q : Set X} (hQ : IsBounded Q) :
    kuratowskiNoncompactness Q ≤ diam Q :=
  le_of_forall_pos_le_add fun δ hδ ↦ kuratowskiNoncompactness_le_of_hasFiniteDiamCover
    (add_pos_of_nonneg_of_pos diam_nonneg hδ) ⟨{Q}, finite_singleton Q, by simp, fun A hA ↦
      (mem_singleton_iff.mp hA).symm ▸ ⟨hQ, lt_add_of_pos_right (diam Q) hδ⟩⟩

/-- A bounded set has Kuratowski measure of noncompactness `0` if and only if it is totally
bounded. -/
theorem kuratowskiNoncompactness_eq_zero_iff {Q : Set X} (hQ : IsBounded Q) :
    kuratowskiNoncompactness Q = 0 ↔ TotallyBounded Q :=
  ⟨fun h ↦ totallyBounded_iff_hasFiniteDiamCover.mpr fun ε hε ↦
    hasFiniteDiamCover_of_kuratowskiNoncompactness_lt hQ (by linarith),
   kuratowskiNoncompactness_eq_zero_of_totallyBounded⟩

/-- In a complete pseudometric space, a bounded set has Kuratowski measure of noncompactness `0` if
and only if its closure is compact. -/
theorem kuratowskiNoncompactness_eq_zero_iff_isCompact_closure [CompleteSpace X] {Q : Set X}
    (hQ : IsBounded Q) : kuratowskiNoncompactness Q = 0 ↔ IsCompact (closure Q) := by
  rw [kuratowskiNoncompactness_eq_zero_iff hQ, isCompact_iff_totallyBounded_isComplete]
  exact ⟨fun h ↦ ⟨h.closure, isClosed_closure.isComplete⟩, fun h ↦ h.1.subset subset_closure⟩

/-- Monotonicity of the Kuratowski measure of noncompactness on bounded sets. -/
theorem kuratowskiNoncompactness_mono {Q₁ Q₂ : Set X} (hsub : Q₁ ⊆ Q₂) (hQ₂ : IsBounded Q₂) :
    kuratowskiNoncompactness Q₁ ≤ kuratowskiNoncompactness Q₂ :=
  csInf_le_csInf (bddBelow_setOf_hasFiniteDiamCover Q₁) (nonempty_setOf_hasFiniteDiamCover hQ₂)
    fun _ ⟨hε, hcov⟩ ↦ ⟨hε, hcov.mono_set hsub⟩

/-- Closure invariance of the Kuratowski measure of noncompactness for bounded sets. -/
theorem kuratowskiNoncompactness_closure {Q : Set X} (hQ : IsBounded Q) :
    kuratowskiNoncompactness (closure Q) = kuratowskiNoncompactness Q :=
  le_antisymm (csInf_le_csInf (bddBelow_setOf_hasFiniteDiamCover (closure Q))
    (nonempty_setOf_hasFiniteDiamCover hQ) fun _ ⟨hε, hcov⟩ ↦ ⟨hε, hcov.closure⟩)
    (kuratowskiNoncompactness_mono subset_closure hQ.closure)

/-- Finite union property: `α(Q₁ ∪ Q₂) = max (α(Q₁)) (α(Q₂))` for bounded sets `Q₁, Q₂`. -/
theorem kuratowskiNoncompactness_union {Q₁ Q₂ : Set X} (hQ₁ : IsBounded Q₁) (hQ₂ : IsBounded Q₂) :
    kuratowskiNoncompactness (Q₁ ∪ Q₂) =
      max (kuratowskiNoncompactness Q₁) (kuratowskiNoncompactness Q₂) := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (max_le
    (kuratowskiNoncompactness_mono subset_union_left (hQ₁.union hQ₂))
    (kuratowskiNoncompactness_mono subset_union_right (hQ₁.union hQ₂)))
  set m := max (kuratowskiNoncompactness Q₁) (kuratowskiNoncompactness Q₂)
  have h₁ := hasFiniteDiamCover_of_kuratowskiNoncompactness_lt hQ₁
    (lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right m hδ))
  have h₂ := hasFiniteDiamCover_of_kuratowskiNoncompactness_lt hQ₂
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right m hδ))
  exact kuratowskiNoncompactness_le_of_hasFiniteDiamCover
    (add_pos_of_nonneg_of_pos ((kuratowskiNoncompactness_nonneg Q₁).trans (le_max_left _ _)) hδ)
    (hasFiniteDiamCover_union_iff.mpr ⟨h₁, h₂⟩)

/-- Intersection upper bound: `α(Q₁ ∩ Q₂) ≤ min (α(Q₁)) (α(Q₂))` for bounded sets `Q₁, Q₂`. -/
theorem kuratowskiNoncompactness_inter_le {Q₁ Q₂ : Set X} (hQ₁ : IsBounded Q₁)
    (hQ₂ : IsBounded Q₂) :
    kuratowskiNoncompactness (Q₁ ∩ Q₂) ≤
      min (kuratowskiNoncompactness Q₁) (kuratowskiNoncompactness Q₂) :=
  le_min (kuratowskiNoncompactness_mono inter_subset_left hQ₁)
    (kuratowskiNoncompactness_mono inter_subset_right hQ₂)

/-- Isometric equivalences preserve the Kuratowski measure of noncompactness. -/
theorem _root_.IsometryEquiv.kuratowskiNoncompactness_image {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (Q : Set X) : kuratowskiNoncompactness (e '' Q) = kuratowskiNoncompactness Q := by
  simp only [kuratowskiNoncompactness_def, e.hasFiniteDiamCover_image_iff]

/-- Lipschitz distortion bound: if `f : X → Y` is `K`-Lipschitz and `Q` is bounded, then
`α(f '' Q) ≤ K * α(Q)`. -/
theorem kuratowskiNoncompactness_image_le_of_lipschitz {Y : Type*} [PseudoMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {Q : Set X} (hQ : IsBounded Q) :
    kuratowskiNoncompactness (f '' Q) ≤ (K : ℝ) * kuratowskiNoncompactness Q := by
  rcases eq_zero_or_pos K with rfl | hK_pos
  · simp only [NNReal.coe_zero, zero_mul]
    exact (kuratowskiNoncompactness_le_diam (hf.isBounded_image hQ)).trans
      (diam_le_of_forall_dist_le le_rfl (forall_mem_image.2 fun x _ ↦
        forall_mem_image.2 fun y _ ↦ by simpa using hf.dist_le_mul x y))
  · have hK_real : (0 : ℝ) < K := NNReal.coe_pos.mpr hK_pos
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨S, hS_fin, hcov, hS⟩ := hasFiniteDiamCover_of_kuratowskiNoncompactness_lt hQ
      (lt_add_of_pos_right _ (div_pos hδ hK_real))
    refine kuratowskiNoncompactness_le_of_hasFiniteDiamCover
      (add_pos_of_nonneg_of_pos (mul_nonneg hK_real.le (kuratowskiNoncompactness_nonneg Q)) hδ)
      ⟨(fun A : Set X ↦ f '' A) '' S, hS_fin.image _, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ ⋃ A ∈ S, A := hcov hx; rw [mem_iUnion₂] at hx'
      obtain ⟨A, hA, hxA⟩ := hx'; exact mem_biUnion ⟨A, hA, rfl⟩ (mem_image_of_mem f hxA)
    · rintro _ ⟨A, hA, rfl⟩
      refine ⟨hf.isBounded_image (hS A hA).1, (hf.diam_image_le A (hS A hA).1).trans_lt ?_⟩
      calc
        (K : ℝ) * diam A < (K : ℝ) * (kuratowskiNoncompactness Q + δ / K) :=
          mul_lt_mul_of_pos_left (hS A hA).2 hK_real
        _ = (K : ℝ) * kuratowskiNoncompactness Q + δ := by field_simp [hK_real.ne']

/-- Every closed ball of nonnegative radius `r` has Kuratowski measure of noncompactness at most
`2 * r`. -/
theorem kuratowskiNoncompactness_closedBall_le (x : X) {r : ℝ} (hr : 0 ≤ r) :
    kuratowskiNoncompactness (closedBall x r) ≤ 2 * r :=
  (kuratowskiNoncompactness_le_diam isBounded_closedBall).trans (diam_closedBall hr)

/-- Every open ball of nonnegative radius `r` has Kuratowski measure of noncompactness at most
`2 * r`. -/
theorem kuratowskiNoncompactness_ball_le (x : X) {r : ℝ} (hr : 0 ≤ r) :
    kuratowskiNoncompactness (ball x r) ≤ 2 * r :=
  (kuratowskiNoncompactness_mono ball_subset_closedBall isBounded_closedBall).trans
    (kuratowskiNoncompactness_closedBall_le x hr)

/-- Every sphere of nonnegative radius `r` has Kuratowski measure of noncompactness at most
`2 * r`. -/
theorem kuratowskiNoncompactness_sphere_le (x : X) {r : ℝ} (hr : 0 ≤ r) :
    kuratowskiNoncompactness (sphere x r) ≤ 2 * r :=
  (kuratowskiNoncompactness_mono sphere_subset_closedBall isBounded_closedBall).trans
    (kuratowskiNoncompactness_closedBall_le x hr)

/-- In a proper pseudometric space, every closed ball has Kuratowski measure of noncompactness
`0`. -/
theorem kuratowskiNoncompactness_closedBall_eq_zero_of_properSpace [ProperSpace X] (x : X)
    (r : ℝ) : kuratowskiNoncompactness (closedBall x r) = 0 :=
  kuratowskiNoncompactness_eq_zero_of_totallyBounded (isCompact_closedBall x r).totallyBounded

end KuratowskiMeasure

section EquivalenceBounds

variable {X : Type*} [PseudoMetricSpace X]

/-- For every bounded set `Q`, the Hausdorff measure of noncompactness is at most the Kuratowski
measure of noncompactness: `χ(Q) ≤ α(Q)`. -/
theorem hausdorffNoncompactness_le_kuratowskiNoncompactness {Q : Set X} (hQ : IsBounded Q) :
    hausdorffNoncompactness Q ≤ kuratowskiNoncompactness Q :=
  csInf_le_csInf (bddBelow_setOf_hasFiniteEpsNet Q) (nonempty_setOf_hasFiniteDiamCover hQ)
    fun _ ⟨hε, hcov⟩ ↦ ⟨hε, hcov.hasFiniteEpsNet⟩

/-- For every bounded set `Q`, the Kuratowski measure of noncompactness is at most twice the
Hausdorff measure of noncompactness: `α(Q) ≤ 2 * χ(Q)`. -/
theorem kuratowskiNoncompactness_le_two_mul_hausdorffNoncompactness {Q : Set X} (hQ : IsBounded Q) :
    kuratowskiNoncompactness Q ≤ 2 * hausdorffNoncompactness Q := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨r, -, _, hnet⟩ := exists_hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ
    (lt_add_of_pos_right _ (by positivity : 0 < δ / 4))
  exact kuratowskiNoncompactness_le_of_hasFiniteDiamCover
    (add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (hausdorffNoncompactness_nonneg Q)) hδ)
    (hnet.hasFiniteDiamCover (by linarith))

end EquivalenceBounds

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Translation invariance of the Kuratowski measure of noncompactness. -/
theorem kuratowskiNoncompactness_vadd (x : E) (Q : Set E) :
    kuratowskiNoncompactness (x +ᵥ Q) = kuratowskiNoncompactness Q := by
  have heq : (IsometryEquiv.constVAdd x : E → E) '' Q = x +ᵥ Q := by
    ext y; simp only [Set.mem_image, IsometryEquiv.constVAdd_apply, Set.mem_vadd_set]
  rw [← heq]
  exact (IsometryEquiv.constVAdd x).kuratowskiNoncompactness_image Q

/-- Subadditivity of the Kuratowski measure of noncompactness under Minkowski sum of bounded
sets. -/
theorem kuratowskiNoncompactness_add_le {Q₁ Q₂ : Set E} (hQ₁ : IsBounded Q₁)
    (hQ₂ : IsBounded Q₂) :
    kuratowskiNoncompactness (Q₁ + Q₂) ≤
      kuratowskiNoncompactness Q₁ + kuratowskiNoncompactness Q₂ := by
  classical
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨S₁, hS₁_fin, hcov₁, hS₁⟩ := hasFiniteDiamCover_of_kuratowskiNoncompactness_lt hQ₁
    (lt_add_of_pos_right _ (half_pos hδ))
  obtain ⟨S₂, hS₂_fin, hcov₂, hS₂⟩ := hasFiniteDiamCover_of_kuratowskiNoncompactness_lt hQ₂
    (lt_add_of_pos_right _ (half_pos hδ))
  have hpos : 0 < kuratowskiNoncompactness Q₁ + kuratowskiNoncompactness Q₂ + δ :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (kuratowskiNoncompactness_nonneg Q₁) (kuratowskiNoncompactness_nonneg Q₂)) hδ
  let S : Finset (Set E) :=
    (hS₁_fin.toFinset ×ˢ hS₂_fin.toFinset).image fun p ↦ p.1 + p.2
  refine kuratowskiNoncompactness_le_of_hasFiniteDiamCover hpos ⟨S, S.finite_toSet, ?_, ?_⟩
  · rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have hx₁' : x₁ ∈ ⋃ A₁ ∈ S₁, A₁ := hcov₁ hx₁
    have hx₂' : x₂ ∈ ⋃ A₂ ∈ S₂, A₂ := hcov₂ hx₂
    rw [mem_iUnion₂] at hx₁' hx₂'
    obtain ⟨A₁, hA₁, hx₁A₁⟩ := hx₁'; obtain ⟨A₂, hA₂, hx₂A₂⟩ := hx₂'
    exact mem_iUnion₂.mpr ⟨A₁ + A₂, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(A₁, A₂),
      Finset.mem_product.mpr ⟨hS₁_fin.mem_toFinset.mpr hA₁, hS₂_fin.mem_toFinset.mpr hA₂⟩, rfl⟩),
      Set.add_mem_add hx₁A₁ hx₂A₂⟩
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_image] at hB; obtain ⟨⟨A₁, A₂⟩, hp, rfl⟩ := hB
    rw [Finset.mem_product, hS₁_fin.mem_toFinset, hS₂_fin.mem_toFinset] at hp
    refine ⟨(hS₁ A₁ hp.1).1.add (hS₂ A₂ hp.2).1, (diam_le_of_forall_dist_le
      (add_nonneg diam_nonneg diam_nonneg) (fun _ hx _ hy ↦ ?_)).trans_lt
      ((add_lt_add (hS₁ A₁ hp.1).2 (hS₂ A₂ hp.2).2).trans_eq (by ring))⟩
    rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩; rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    exact (dist_add_add_le x₁ x₂ y₁ y₂).trans (add_le_add
      (dist_le_diam_of_mem (hS₁ A₁ hp.1).1 hx₁ hy₁)
      (dist_le_diam_of_mem (hS₂ A₂ hp.2).1 hx₂ hy₂))

end SeminormedAddCommGroup

section NormSMul

variable {𝕜 E : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E]
  [Module 𝕜 E] [NormSMulClass 𝕜 E]

private lemma isBounded_smul_set (c : 𝕜) {Q : Set E} (hQ : IsBounded Q) : IsBounded (c • Q) :=
  let hf : LipschitzWith ‖c‖₊ (fun x : E ↦ c • x) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  by simpa only [Set.image_smul] using hf.isBounded_image hQ

/-- Positive homogeneity of the Kuratowski measure of noncompactness under scalar multiplication of
bounded sets. -/
theorem kuratowskiNoncompactness_smul (c : 𝕜) {Q : Set E} (hQ : IsBounded Q) :
    kuratowskiNoncompactness (c • Q) = ‖c‖ * kuratowskiNoncompactness Q := by
  have hlip : ∀ (a : 𝕜) {A : Set E}, IsBounded A →
      kuratowskiNoncompactness (a • A) ≤ ‖a‖ * kuratowskiNoncompactness A := fun a A hA ↦ by
    have hf : LipschitzWith ‖a‖₊ (fun x : E ↦ a • x) := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
    simpa only [Set.image_smul, coe_nnNorm] using
      kuratowskiNoncompactness_image_le_of_lipschitz hf hA
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [norm_zero, zero_mul]
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Set.zero_smul_set hne]; exact kuratowskiNoncompactness_singleton (0 : E)
  · refine le_antisymm (hlip c hQ) ?_
    have hinv := hlip c⁻¹ (isBounded_smul_set c hQ)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    exact (mul_le_mul_of_nonneg_left hinv hc_pos.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul])

end NormSMul

section DarboConvexHull

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_Icc_div_nat_of_mem_Icc {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k : Fin N, t ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, (div_le_one hN_pos).mpr ?_,
      (one_le_div hN_pos).mpr ?_⟩
    · exact_mod_cast Nat.sub_le N 1
    · have h2 : ((N - 1 : ℕ) : ℝ) + 1 = N := by norm_cast; exact Nat.sub_add_cancel hN
      linarith
  · set m := Nat.floor (t * N)
    have hm_nonneg : 0 ≤ t * N := mul_nonneg ht.1 hN_pos.le
    have hm_lt : (m : ℝ) < N :=
      (Nat.floor_le hm_nonneg).trans_lt ((mul_lt_mul_of_pos_right ht1 hN_pos).trans_eq (one_mul _))
    exact ⟨⟨m, by exact_mod_cast hm_lt⟩, (div_le_iff₀ hN_pos).mpr (Nat.floor_le hm_nonneg),
      (le_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (t * N)).le⟩

private lemma kuratowskiNoncompactness_convexJoin_le {K₁ K₂ : Set E} (hK₁ : IsBounded K₁)
    (hK₂ : IsBounded K₂) :
    kuratowskiNoncompactness (convexJoin ℝ K₁ K₂) ≤
      max (kuratowskiNoncompactness K₁) (kuratowskiNoncompactness K₂) := by
  classical
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set m := max (kuratowskiNoncompactness K₁) (kuratowskiNoncompactness K₂)
  obtain ⟨S₁, hS₁_fin, hcov₁, hS₁⟩ := hasFiniteDiamCover_of_kuratowskiNoncompactness_lt hK₁
    (lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right m (half_pos hδ)))
  obtain ⟨S₂, hS₂_fin, hcov₂, hS₂⟩ := hasFiniteDiamCover_of_kuratowskiNoncompactness_lt hK₂
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right m (half_pos hδ)))
  let R : ℝ := diam (K₁ ∪ K₂)
  have hR_pos : 0 < R + 1 := add_pos_of_nonneg_of_pos diam_nonneg zero_lt_one
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos (half_pos hδ) hR_pos)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos N₀)
  have hRN : R / N < δ / 2 := by
    have h2 : R / N ≤ (R + 1) * (1 / (N : ℝ)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    exact h2.trans_lt ((mul_lt_mul_of_pos_left (by simpa [N] using hN₀) hR_pos).trans_eq
      (mul_div_cancel₀ _ hR_pos.ne'))
  let piece : Set E → Set E → Fin N → Set E := fun A₁ A₂ k ↦
    {z : E | ∃ t ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N),
      ∃ x ∈ A₁ ∩ K₁, ∃ y ∈ A₂ ∩ K₂, z = (1 - t) • x + t • y}
  let S : Finset (Set E) :=
    (hS₁_fin.toFinset ×ˢ hS₂_fin.toFinset ×ˢ (Finset.univ : Finset (Fin N))).image
      fun p ↦ piece p.1 p.2.1 p.2.2
  refine kuratowskiNoncompactness_le_of_hasFiniteDiamCover
    (add_pos_of_nonneg_of_pos ((kuratowskiNoncompactness_nonneg K₁).trans (le_max_left _ _)) hδ)
    ⟨S, S.finite_toSet, ?_, ?_⟩
  · intro z hz
    rw [mem_convexJoin] at hz; obtain ⟨x, hxK₁, y, hyK₂, hzseg⟩ := hz
    rw [segment_eq_image] at hzseg; obtain ⟨t, ht, htz⟩ := hzseg
    have hx' : x ∈ ⋃ A₁ ∈ S₁, A₁ := hcov₁ hxK₁
    have hy' : y ∈ ⋃ A₂ ∈ S₂, A₂ := hcov₂ hyK₂
    rw [mem_iUnion₂] at hx' hy'
    obtain ⟨A₁, hA₁, hxA₁⟩ := hx'; obtain ⟨A₂, hA₂, hyA₂⟩ := hy'
    obtain ⟨k, hk⟩ := mem_Icc_div_nat_of_mem_Icc (Nat.succ_pos N₀) ht
    exact mem_iUnion₂.mpr ⟨piece A₁ A₂ k, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(A₁, A₂, k),
      Finset.mem_product.mpr ⟨hS₁_fin.mem_toFinset.mpr hA₁, Finset.mem_product.mpr
        ⟨hS₂_fin.mem_toFinset.mpr hA₂, Finset.mem_univ k⟩⟩, rfl⟩),
      t, hk, x, ⟨hxA₁, hxK₁⟩, y, ⟨hyA₂, hyK₂⟩, htz.symm⟩
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_image] at hB; obtain ⟨⟨A₁, A₂, k⟩, hp, rfl⟩ := hB
    rw [Finset.mem_product, Finset.mem_product, hS₁_fin.mem_toFinset, hS₂_fin.mem_toFinset] at hp
    obtain ⟨hA₁, hA₂, -⟩ := hp
    set C : ℝ := max (diam A₁) (diam A₂) + R / N
    have hC_nonneg : 0 ≤ C :=
      add_nonneg (diam_nonneg.trans (le_max_left _ _)) (div_nonneg diam_nonneg hN_pos.le)
    have hdist : ∀ z₁ ∈ piece A₁ A₂ k, ∀ z₂ ∈ piece A₁ A₂ k, dist z₁ z₂ ≤ C := by
      rintro z₁ ⟨t₁, ht₁, x₁, hx₁, y₁, hy₁, rfl⟩ z₂ ⟨t₂, ht₂, x₂, hx₂, y₂, hy₂, rfl⟩
      have ht₁_01 : 0 ≤ t₁ ∧ t₁ ≤ 1 :=
        ⟨(div_nonneg (Nat.cast_nonneg k) hN_pos.le).trans ht₁.1,
         ht₁.2.trans ((div_le_one hN_pos).mpr (by exact_mod_cast k.2))⟩
      have hdiff : ((1 - t₁) • x₁ + t₁ • y₁) - ((1 - t₂) • x₂ + t₂ • y₂) =
          (1 - t₁) • (x₁ - x₂) + t₁ • (y₁ - y₂) + (t₁ - t₂) • (y₂ - x₂) := by module
      have hsub_t : |t₁ - t₂| ≤ 1 / (N : ℝ) := abs_sub_le_iff.mpr
        ⟨by linarith [ht₁.2, ht₂.1, show ((k : ℝ) + 1) / N - k / N = 1 / (N : ℝ) by ring],
         by linarith [ht₁.1, ht₂.2, show ((k : ℝ) + 1) / N - k / N = 1 / (N : ℝ) by ring]⟩
      have hdx := dist_eq_norm x₁ x₂ ▸ dist_le_diam_of_mem (hS₁ A₁ hA₁).1 hx₁.1 hx₂.1
      have hdy := dist_eq_norm y₁ y₂ ▸ dist_le_diam_of_mem (hS₂ A₂ hA₂).1 hy₁.1 hy₂.1
      have hdyx := dist_eq_norm y₂ x₂ ▸
        dist_le_diam_of_mem (hK₁.union hK₂) (Or.inr hy₂.2) (Or.inl hx₂.2)
      calc
        dist ((1 - t₁) • x₁ + t₁ • y₁) ((1 - t₂) • x₂ + t₂ • y₂)
            = ‖(1 - t₁) • (x₁ - x₂) + t₁ • (y₁ - y₂) + (t₁ - t₂) • (y₂ - x₂)‖ := by
          rw [dist_eq_norm, hdiff]
        _ ≤ (‖(1 - t₁) • (x₁ - x₂)‖ + ‖t₁ • (y₁ - y₂)‖) + ‖(t₁ - t₂) • (y₂ - x₂)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = (1 - t₁) * ‖x₁ - x₂‖ + t₁ * ‖y₁ - y₂‖ + |t₁ - t₂| * ‖y₂ - x₂‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₁_01.2),
            Real.norm_of_nonneg ht₁_01.1, Real.norm_eq_abs]
        _ ≤ (1 - t₁) * max (diam A₁) (diam A₂) + t₁ * max (diam A₁) (diam A₂) +
              (1 / (N : ℝ)) * R :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hdx.trans (le_max_left _ _)) (sub_nonneg.mpr ht₁_01.2))
            (mul_le_mul_of_nonneg_left (hdy.trans (le_max_right _ _)) ht₁_01.1))
            (mul_le_mul hsub_t hdyx (norm_nonneg _) (by positivity))
        _ = C := by simp only [C]; ring
    exact ⟨isBounded_iff.mpr ⟨C, hdist⟩, (diam_le_of_forall_dist_le hC_nonneg hdist).trans_lt
      (by linarith [max_lt (hS₁ A₁ hA₁).2 (hS₂ A₂ hA₂).2])⟩

private lemma kuratowskiNoncompactness_convexHull_biUnion_lt {S : Set (Set E)} (hS_fin : S.Finite)
    {ε : ℝ} (hε : 0 < ε) (hS : ∀ A ∈ S, IsBounded A ∧ diam A < ε) :
    kuratowskiNoncompactness (convexHull ℝ (⋃ A ∈ S, A)) < ε := by
  induction S, hS_fin using Set.Finite.induction_on with
  | empty => simpa only [biUnion_empty, convexHull_empty, kuratowskiNoncompactness_empty] using hε
  | @insert A S _ hS_fin ih =>
    have hA := hS A (mem_insert A S)
    have hS' : ∀ B ∈ S, IsBounded B ∧ diam B < ε := fun B hB ↦ hS B (mem_insert_of_mem A hB)
    have hα_A : kuratowskiNoncompactness (convexHull ℝ A) < ε :=
      (kuratowskiNoncompactness_le_diam (isBounded_convexHull.mpr hA.1)).trans_lt
        ((convexHull_diam A).symm ▸ hA.2)
    rw [biUnion_insert]
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simpa only [empty_union] using ih hS'
    rcases (⋃ B ∈ S, B).eq_empty_or_nonempty with hU_emp | hUne
    · rwa [hU_emp, union_empty]
    · rw [convexHull_union hAne hUne]
      have hK₂ : IsBounded (convexHull ℝ (⋃ B ∈ S, B)) :=
        isBounded_convexHull.mpr ((isBounded_biUnion hS_fin).mpr fun B hB ↦ (hS' B hB).1)
      exact (kuratowskiNoncompactness_convexJoin_le
        (isBounded_convexHull.mpr hA.1) hK₂).trans_lt (max_lt hα_A (ih hS'))

/-- **Darbo's convex-hull theorem for Kuratowski measure of noncompactness**: the convex hull of a
bounded set has the same Kuratowski measure of noncompactness as the set itself. -/
theorem kuratowskiNoncompactness_convexHull {Q : Set E} (hQ : IsBounded Q) :
    kuratowskiNoncompactness (convexHull ℝ Q) = kuratowskiNoncompactness Q := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (kuratowskiNoncompactness_mono (subset_convexHull ℝ Q) (isBounded_convexHull.mpr hQ))
  obtain ⟨S, hS_fin, hcov, hS⟩ :=
    hasFiniteDiamCover_of_kuratowskiNoncompactness_lt hQ (lt_add_of_pos_right _ hδ)
  have hbdd := isBounded_convexHull.mpr ((isBounded_biUnion hS_fin).mpr fun A hA ↦ (hS A hA).1)
  exact ((kuratowskiNoncompactness_mono (convexHull_mono hcov) hbdd).trans_lt
    (kuratowskiNoncompactness_convexHull_biUnion_lt hS_fin
      (add_pos_of_nonneg_of_pos (kuratowskiNoncompactness_nonneg Q) hδ) hS)).le

end DarboConvexHull

section RieszDichotomy

/-- In a finite-dimensional normed space over a locally compact nontrivially normed field, every
closed ball has Kuratowski measure of noncompactness `0`. -/
theorem kuratowskiNoncompactness_closedBall_eq_zero_of_finiteDimensional
    (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (x : E) (r : ℝ) :
    kuratowskiNoncompactness (closedBall x r) = 0 := by
  have := FiniteDimensional.proper 𝕜 E
  exact kuratowskiNoncompactness_closedBall_eq_zero_of_properSpace x r

private lemma exists_submodule_finrank_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) (n : ℕ) :
    ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n := by
  induction n with
  | zero => exact ⟨⊥, inferInstance, _root_.finrank_bot ℝ E⟩
  | succ k ih =>
    obtain ⟨V, hV_fd, hV_dim⟩ := ih
    have hne : ∃ x : E, x ∉ V := by
      by_contra hall; push Not at hall
      have hfd_top : FiniteDimensional ℝ (⊤ : Submodule ℝ E) :=
        (eq_top_iff.mpr fun x _ ↦ hall x : V = ⊤) ▸ hV_fd
      exact hinf (Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℝ E) ≃ₗ[ℝ] E))
    obtain ⟨x, hx⟩ := hne
    have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ V.zero_mem)
    have hinf_bot : V ⊓ (ℝ ∙ x) = ⊥ := by
      rw [eq_bot_iff]; rintro y ⟨hyV, hyx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (SetLike.mem_coe.mp hyx)
      by_cases hc : c = 0
      · simp [hc]
      · exact False.elim (hx (by simpa [smul_smul, inv_mul_cancel₀ hc] using V.smul_mem c⁻¹ hyV))
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ x)
    rw [hinf_bot, _root_.finrank_bot, add_zero, finrank_span_singleton hx0, hV_dim] at hsum
    exact ⟨V ⊔ (ℝ ∙ x), inferInstance, hsum⟩

private lemma two_le_of_hasFiniteDiamCover_sphere_zero_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E) {ε : ℝ}
    (h : HasFiniteDiamCover ε (sphere (0 : E) 1)) : 2 ≤ ε := by
  classical
  by_contra hlt; push Not at hlt
  obtain ⟨S, hS_fin, hcov, hS⟩ := h
  let S' : Set (Set E) := {A ∈ S | A.Nonempty}
  have hS'_fin : S'.Finite := hS_fin.subset fun _ hA ↦ hA.1
  have hcov' : sphere (0 : E) 1 ⊆ ⋃ A ∈ S', A := fun x hx ↦ by
    have hx' : x ∈ ⋃ A ∈ S, A := hcov hx; rw [mem_iUnion₂] at hx'
    obtain ⟨A, hA, hxA⟩ := hx'; exact mem_biUnion ⟨hA, ⟨x, hxA⟩⟩ hxA
  have hnt : Nontrivial E := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hinf inferInstance
  obtain ⟨v₀, hv₀⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1) |>.mpr zero_le_one
  have hn_pos : 0 < hS'_fin.toFinset.card := Finset.card_pos.mpr <| by
    have hv' : v₀ ∈ ⋃ A ∈ S', A := hcov' hv₀; rw [mem_iUnion₂] at hv'
    obtain ⟨A, hA, -⟩ := hv'; exact ⟨A, hS'_fin.mem_toFinset.mpr hA⟩
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, hS'_fin.toFinset.card = m + 1 :=
    ⟨hS'_fin.toFinset.card - 1, (Nat.sub_add_cancel hn_pos).symm⟩
  let eqv : Fin (m + 1) ≃ hS'_fin.toFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hm_eq])).symm
  let F : Fin (m + 1) → Set E := fun j ↦ _root_.closure (eqv j).1
  have hF_closed : ∀ j, IsClosed (F j) := fun _ ↦ isClosed_closure
  have hF_ne : ∀ j, (F j).Nonempty := fun j ↦ (hS'_fin.mem_toFinset.mp (eqv j).2).2.closure
  have hF_bdd : ∀ j, IsBounded (F j) := fun j ↦
    (hS _ (hS'_fin.mem_toFinset.mp (eqv j).2).1).1.closure
  have hF_diam : ∀ j, diam (F j) < 2 := fun j ↦
    ((diam_closure (eqv j).1).symm ▸ (hS _ (hS'_fin.mem_toFinset.mp (eqv j).2).1).2).trans hlt
  have hF_cov : sphere (0 : E) 1 ⊆ ⋃ j : Fin (m + 1), F j := fun x hx ↦ by
    have hx' : x ∈ ⋃ A ∈ S', A := hcov' hx; rw [mem_iUnion₂] at hx'
    obtain ⟨A, hA, hxA⟩ := hx'
    exact mem_iUnion.mpr ⟨eqv.symm ⟨A, hS'_fin.mem_toFinset.mpr hA⟩,
      subset_closure (by simpa [F] using hxA)⟩
  have hanti_in : ∀ (w : E), w ∈ sphere (0 : E) 1 → ∀ j : Fin (m + 1), ¬ (w ∈ F j ∧ -w ∈ F j) := by
    intro w hw j ⟨h1, h2⟩
    have h2_le : (2 : ℝ) ≤ diam (F j) := calc
      (2 : ℝ) = dist w (-w) := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ w, norm_smul, Real.norm_ofNat,
          mem_sphere_zero_iff_norm.mp hw, mul_one]
      _ ≤ diam (F j) := dist_le_diam_of_mem (hF_bdd j) h1 h2
    exact (hF_diam j).not_ge h2_le
  rcases Nat.eq_zero_or_pos m with rfl | _
  · have hmem : ∀ w ∈ sphere (0 : E) 1, w ∈ F 0 := fun w hw ↦ by
      have hw' : w ∈ ⋃ j, F j := hF_cov hw; rw [mem_iUnion] at hw'
      obtain ⟨j, hj⟩ := hw'; rwa [Fin.eq_zero j] at hj
    exact hanti_in v₀ hv₀ 0 ⟨hmem v₀ hv₀,
      hmem (-v₀) (by simpa only [mem_sphere_zero_iff_norm, norm_neg] using hv₀)⟩
  · obtain ⟨V, _, hV_dim⟩ := exists_submodule_finrank_eq hinf (m + 1)
    have hV_nt : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV_dim
    let f : V → (Fin m → ℝ) := fun v i ↦
      infDist (v : E) (F i.castSucc) - infDist ((-v : V) : E) (F i.castSucc)
    have hf_cont : Continuous f := continuous_pi fun _ ↦
      ((continuous_infDist_pt _).comp continuous_subtype_val).sub
        ((continuous_infDist_pt _).comp (continuous_subtype_val.comp continuous_neg))
    have hf_odd : ∀ v ∈ frontier (ball (0 : V) 1), f (-v) = -f v := fun v _ ↦ by
      ext i; simp only [f, Pi.neg_apply, neg_neg, Submodule.coe_neg]; ring
    obtain ⟨v, hv_fr, hv0⟩ :=
      PaperLib.Analysis.CalculusOfVariations.borsuk_no_odd_map_frontier_of_finrank_lt isOpen_ball
        isBounded_ball (fun _ hx ↦ by simpa only [mem_ball_zero_iff, norm_neg] using hx)
        (mem_ball_self zero_lt_one) (by rw [hV_dim]; exact Nat.lt_succ_self m)
        hf_cont.continuousOn hf_odd
    rw [frontier_ball (0 : V) one_ne_zero] at hv_fr
    have hv_sphere : (v : E) ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm] at hv_fr ⊢; exact hv_fr
    have hiff : ∀ (j : Fin (m + 1)) (w : E), infDist w (F j) = 0 ↔ w ∈ F j :=
      fun j w ↦ ((hF_closed j).mem_iff_infDist_zero (hF_ne j)).symm
    have hnot_cast : ∀ i : Fin m, (v : E) ∉ F i.castSucc ∧ -(v : E) ∉ F i.castSucc := fun i ↦ by
      have hi := congrFun hv0 i
      simp only [f, Submodule.coe_neg, Pi.zero_apply, sub_eq_zero] at hi
      by_contra hbad
      rcases not_and_or.mp hbad with hmem | hneg
      · have h1 : (v : E) ∈ F i.castSucc := not_not.mp hmem
        exact hanti_in v hv_sphere i.castSucc
          ⟨h1, (hiff _ _).mp (hi.symm.trans ((hiff _ _).mpr h1))⟩
      · have h2 : -(v : E) ∈ F i.castSucc := not_not.mp hneg
        exact hanti_in v hv_sphere i.castSucc ⟨(hiff _ _).mp (hi.trans ((hiff _ _).mpr h2)), h2⟩
    have hlast : ∀ w ∈ sphere (0 : E) 1, (∀ i : Fin m, w ∉ F i.castSucc) → w ∈ F (Fin.last m) :=
      fun w hw hnot ↦ by
        have hw' : w ∈ ⋃ j, F j := hF_cov hw; rw [mem_iUnion] at hw'
        obtain ⟨j, hj⟩ := hw'
        induction j using Fin.lastCases with
        | last => exact hj
        | cast i => exact (hnot i hj).elim
    exact hanti_in v hv_sphere (Fin.last m) ⟨hlast v hv_sphere fun i ↦ (hnot_cast i).1,
      hlast (-v) (by simpa only [mem_sphere_zero_iff_norm, norm_neg] using hv_sphere)
        fun i ↦ (hnot_cast i).2⟩

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In an infinite-dimensional normed space over an `RCLike` field, every sphere of nonnegative
radius `r` has Kuratowski measure of noncompactness `2 * r`. -/
theorem kuratowskiNoncompactness_sphere_eq_two_mul_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 E) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    kuratowskiNoncompactness (sphere x r) = 2 * r := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hinf_real : ¬ FiniteDimensional ℝ E := fun hfd ↦ by
    obtain ⟨s, hs⟩ := hfd.fg_top
    have hle : (⊤ : Submodule ℝ E) ≤ (Submodule.span 𝕜 (s : Set E)).restrictScalars ℝ :=
      hs ▸ Submodule.span_le.mpr fun _ hy ↦ Submodule.subset_span hy
    have hfd_top : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 E) :=
      Module.Finite.iff_fg.mpr ⟨s, eq_top_iff.mpr fun x _ ↦ hle Submodule.mem_top⟩
    exact hinf (Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule 𝕜 E) ≃ₗ[𝕜] E))
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [sphere_zero]
  · have h1 : kuratowskiNoncompactness (sphere (0 : E) 1) = 2 := le_antisymm
      (by simpa using kuratowskiNoncompactness_sphere_le (0 : E) zero_le_one)
      (le_csInf (nonempty_setOf_hasFiniteDiamCover isBounded_sphere) fun _ ⟨_, hcov⟩ ↦
        two_le_of_hasFiniteDiamCover_sphere_zero_one hinf_real hcov)
    have hsmul : r • sphere (0 : E) 1 = sphere (0 : E) r := Set.ext fun y ↦
      ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg hr, mem_sphere_zero_iff_norm.mp hz, mul_one],
       fun hy ↦ ⟨r⁻¹ • y, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
        Real.norm_of_nonneg hr, mem_sphere_zero_iff_norm.mp hy, inv_mul_cancel₀ hr_pos.ne'],
        smul_inv_smul₀ hr_pos.ne' y⟩⟩
    have hvadd : x +ᵥ sphere (0 : E) r = sphere x r := Set.ext fun y ↦ by
      simp only [Set.mem_vadd_set, mem_sphere_iff_norm, vadd_eq_add]
      exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa using hz,
        fun hy ↦ ⟨y - x, by simpa using hy, add_sub_cancel x y⟩⟩
    rw [← hvadd, kuratowskiNoncompactness_vadd, ← hsmul,
      kuratowskiNoncompactness_smul r isBounded_sphere, h1, Real.norm_of_nonneg hr, mul_comm]

/-- In an infinite-dimensional normed space over an `RCLike` field (in particular `ℝ` or `ℂ`),
every closed ball of nonnegative radius `r` has Kuratowski measure of noncompactness `2 * r`. -/
theorem kuratowskiNoncompactness_closedBall_eq_two_mul_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 E) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    kuratowskiNoncompactness (closedBall x r) = 2 * r :=
  le_antisymm (kuratowskiNoncompactness_closedBall_le x hr)
    ((kuratowskiNoncompactness_sphere_eq_two_mul_of_not_finiteDimensional hinf x hr).symm.trans_le
      (kuratowskiNoncompactness_mono sphere_subset_closedBall isBounded_closedBall))

/-- In an infinite-dimensional normed space over an `RCLike` field, every open ball of nonnegative
radius `r` has Kuratowski measure of noncompactness `2 * r`. -/
theorem kuratowskiNoncompactness_ball_eq_two_mul_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 E) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    kuratowskiNoncompactness (ball x r) = 2 * r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · have : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    rw [← kuratowskiNoncompactness_closure isBounded_ball, closure_ball x hr_pos.ne']
    exact kuratowskiNoncompactness_closedBall_eq_two_mul_of_not_finiteDimensional hinf x hr

end RieszDichotomy

section Axiomatic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Banaś–Goebel axiomatic characterization of a measure of noncompactness `ψ : Set E → ℝ` on the
family of nonempty bounded subsets of a real normed space. -/
structure IsMeasureOfNoncompactness (ψ : Set E → ℝ) : Prop where
  nonneg (Q : Set E) : 0 ≤ ψ Q
  ker_nonempty : ∃ R : Set E, R.Nonempty ∧ IsBounded R ∧ ψ R = 0
  totallyBounded_of_eq_zero {R : Set E} : R.Nonempty → IsBounded R → ψ R = 0 → TotallyBounded R
  mono {R Z : Set E} : R.Nonempty → R ⊆ Z → IsBounded Z → ψ R ≤ ψ Z
  closure_eq {R : Set E} : R.Nonempty → IsBounded R → ψ (closure R) = ψ R
  convexHull_eq {R : Set E} : R.Nonempty → IsBounded R → ψ (convexHull ℝ R) = ψ R
  convex_comb_le {R Z : Set E} {θ : ℝ} :
    R.Nonempty → Z.Nonempty → IsBounded R → IsBounded Z →
    0 ≤ θ → θ ≤ 1 → ψ (θ • R + (1 - θ) • Z) ≤ θ * ψ R + (1 - θ) * ψ Z
  cantor_inter {R : ℕ → Set E} :
    (∀ n, (R n).Nonempty) → (∀ n, IsBounded (R n)) → (∀ n, IsClosed (R n)) →
    Antitone R → Tendsto (fun n ↦ ψ (R n)) atTop (𝓝 0) → (⋂ n, R n).Nonempty

/-- Closed convex-hull invariance for any axiomatic measure of noncompactness. -/
theorem IsMeasureOfNoncompactness.closure_convexHull_eq {ψ : Set E → ℝ}
    (hψ : IsMeasureOfNoncompactness ψ) {R : Set E} (hR_ne : R.Nonempty) (hR_bdd : IsBounded R) :
    ψ (closure (convexHull ℝ R)) = ψ R := by
  rw [hψ.closure_eq hR_ne.convexHull (isBounded_convexHull.mpr hR_bdd),
    hψ.convexHull_eq hR_ne hR_bdd]

/-- For any axiomatic measure of noncompactness, any nonempty bounded set of measure `0` has compact
closure. -/
theorem IsMeasureOfNoncompactness.isCompact_closure_of_eq_zero {ψ : Set E → ℝ}
    (hψ : IsMeasureOfNoncompactness ψ) {R : Set E} (hR_ne : R.Nonempty) (hR_bdd : IsBounded R)
    (hψR : ψ R = 0) : IsCompact (closure R) := by
  have htb : TotallyBounded (closure R) := (hψ.totallyBounded_of_eq_zero hR_ne hR_bdd hψR).closure
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, fun f hf hle ↦ ?_⟩
  choose B hB_mem hB_dist using fun n : ℕ ↦ (Metric.cauchy_iff.mp hf).2 _
    (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let K : ℕ → Set E := fun n ↦ closure (closure R ∩ ⋂ k ≤ n, B k)
  have hK_ne : ∀ n, (K n).Nonempty := fun n ↦ (hf.1.nonempty_of_mem (inter_mem
    (hle (mem_principal_self _)) ((biInter_mem (finite_le_nat n)).mpr fun k _ ↦ hB_mem k))).closure
  have hK_sub : ∀ n, K n ⊆ closure R :=
    fun _ ↦ isClosed_closure.closure_subset_iff.mpr inter_subset_left
  have hK_zero : ∀ n, ψ (K n) = 0 := fun n ↦ le_antisymm (by
    have h := hψ.mono (hK_ne n) (hK_sub n) hR_bdd.closure
    rwa [hψ.closure_eq hR_ne hR_bdd, hψR] at h) (hψ.nonneg _)
  obtain ⟨x, hx⟩ := hψ.cantor_inter hK_ne (fun n ↦ hR_bdd.closure.subset (hK_sub n))
    (fun _ ↦ isClosed_closure) (fun m n hmn ↦ closure_mono (inter_subset_inter_right _
      (biInter_subset_biInter_left (show {k | k ≤ m} ⊆ {k | k ≤ n} from fun _ hk ↦ hk.trans hmn))))
    (by simpa only [hK_zero] using tendsto_const_nhds)
  rw [mem_iInter] at hx
  refine ⟨x, hK_sub 0 (hx 0), Metric.nhds_basis_ball.ge_iff.mpr fun ε hε_pos ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε_pos)
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hx n) (ε / 2) (half_pos hε_pos)
  refine Filter.mem_of_superset (hB_mem n) fun z hz ↦ ?_
  rw [mem_ball]
  exact ((dist_triangle z y x).trans_lt (add_lt_add (hB_dist n z hz y
    ((mem_iInter₂.mp hy.2) n le_rfl)) (by rwa [dist_comm]))).trans (by linarith)

/-- Generalized Cantor intersection compactness: for any axiomatic measure of noncompactness `ψ`,
if a sequence of bounded closed sets `R n` satisfies `ψ (R n) → 0`, then `⋂ n, R n` is compact. -/
theorem IsMeasureOfNoncompactness.isCompact_iInter_of_tendsto_zero {ψ : Set E → ℝ}
    (hψ : IsMeasureOfNoncompactness ψ) {R : ℕ → Set E}
    (hR_bdd : ∀ n, IsBounded (R n)) (hR_closed : ∀ n, IsClosed (R n))
    (htend : Tendsto (fun n ↦ ψ (R n)) atTop (𝓝 0)) : IsCompact (⋂ n, R n) := by
  rcases (⋂ n, R n).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; exact isCompact_empty
  · have hψ_eq : ψ (⋂ n, R n) = 0 := le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend
      fun n ↦ hψ.mono hne (iInter_subset R n) (hR_bdd n)) (hψ.nonneg _)
    simpa only [(isClosed_iInter hR_closed).closure_eq] using
      hψ.isCompact_closure_of_eq_zero hne ((hR_bdd 0).subset (iInter_subset R 0)) hψ_eq

private lemma nonempty_iInter_of_tendsto_hausdorff {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] {R : ℕ → Set X} (hR_ne : ∀ n, (R n).Nonempty)
    (hR_bdd : ∀ n, IsBounded (R n)) (hR_closed : ∀ n, IsClosed (R n)) (hR_anti : Antitone R)
    (htend : Tendsto (fun n ↦ hausdorffNoncompactness (R n)) atTop (𝓝 0)) :
    (⋂ n, R n).Nonempty := by
  let x : ℕ → X := fun n ↦ (hR_ne n).some
  have hx_mem : ∀ n, x n ∈ R n := fun n ↦ (hR_ne n).some_mem
  have htb : TotallyBounded (range x) := by
    rw [totallyBounded_iff_hasFiniteEpsNet]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htend ε hε).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hausdorffNoncompactness_nonneg _)] at hN
    obtain ⟨S, hS_fin, hS_net⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt (hR_bdd N) hN
    refine ⟨S ∪ x '' (Finset.range N : Set ℕ),
      hS_fin.union ((Finset.range N).finite_toSet.image x), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact ⟨x k, Or.inr ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩,
        by simpa only [dist_self] using hε⟩
    · obtain ⟨s, hs, hxs⟩ := hS_net (x k) (hR_anti (Nat.le_of_not_lt hk) (hx_mem k))
      exact ⟨s, Or.inl hs, hxs⟩
  obtain ⟨y, -, φ, hφ, hylim⟩ := (isCompact_iff_totallyBounded_isComplete.mpr
    ⟨htb.closure, isClosed_closure.isComplete⟩).isSeqCompact
      fun n ↦ subset_closure (mem_range_self n)
  refine ⟨y, mem_iInter.mpr fun n ↦ (hR_closed n).mem_of_tendsto hylim ?_⟩
  filter_upwards [Filter.eventually_atTop.mpr ⟨n, fun _ hk ↦ hk⟩] with k hk
  exact hR_anti (hk.trans (hφ.id_le k)) (hx_mem (φ k))

/-- On any complete real normed space, the Hausdorff measure of noncompactness satisfies all
Banaś–Goebel axioms of a measure of noncompactness. -/
theorem isMeasureOfNoncompactness_hausdorff [CompleteSpace E] :
    IsMeasureOfNoncompactness (hausdorffNoncompactness (X := E)) where
  nonneg := hausdorffNoncompactness_nonneg
  ker_nonempty :=
    ⟨{0}, singleton_nonempty 0, isBounded_singleton, hausdorffNoncompactness_singleton 0⟩
  totallyBounded_of_eq_zero _ hbdd h := (hausdorffNoncompactness_eq_zero_iff hbdd).mp h
  mono _ hsub hZ := hausdorffNoncompactness_mono hsub hZ
  closure_eq _ hR := hausdorffNoncompactness_closure hR
  convexHull_eq _ hR := hausdorffNoncompactness_convexHull hR
  convex_comb_le {R Z θ} _ _ hR_bdd hZ_bdd hθ0 hθ1 := (hausdorffNoncompactness_add_le
    (isBounded_smul_set θ hR_bdd) (isBounded_smul_set (1 - θ) hZ_bdd)).trans_eq (by
      rw [hausdorffNoncompactness_smul θ hR_bdd, hausdorffNoncompactness_smul (1 - θ) hZ_bdd,
        Real.norm_of_nonneg hθ0, Real.norm_of_nonneg (sub_nonneg.mpr hθ1)])
  cantor_inter := nonempty_iInter_of_tendsto_hausdorff

/-- On any complete real normed space, the Kuratowski measure of noncompactness satisfies all
Banaś–Goebel axioms of a measure of noncompactness. -/
theorem isMeasureOfNoncompactness_kuratowski [CompleteSpace E] :
    IsMeasureOfNoncompactness (kuratowskiNoncompactness (X := E)) where
  nonneg := kuratowskiNoncompactness_nonneg
  ker_nonempty :=
    ⟨{0}, singleton_nonempty 0, isBounded_singleton, kuratowskiNoncompactness_singleton 0⟩
  totallyBounded_of_eq_zero _ hbdd h := (kuratowskiNoncompactness_eq_zero_iff hbdd).mp h
  mono _ hsub hZ := kuratowskiNoncompactness_mono hsub hZ
  closure_eq _ hR := kuratowskiNoncompactness_closure hR
  convexHull_eq _ hR := kuratowskiNoncompactness_convexHull hR
  convex_comb_le {R Z θ} _ _ hR_bdd hZ_bdd hθ0 hθ1 := (kuratowskiNoncompactness_add_le
    (isBounded_smul_set θ hR_bdd) (isBounded_smul_set (1 - θ) hZ_bdd)).trans_eq (by
      rw [kuratowskiNoncompactness_smul θ hR_bdd, kuratowskiNoncompactness_smul (1 - θ) hZ_bdd,
        Real.norm_of_nonneg hθ0, Real.norm_of_nonneg (sub_nonneg.mpr hθ1)])
  cantor_inter {R} hne hbdd hclosed hanti htend :=
    nonempty_iInter_of_tendsto_hausdorff hne hbdd hclosed hanti
      (squeeze_zero (fun n ↦ hausdorffNoncompactness_nonneg (R n))
        (fun n ↦ hausdorffNoncompactness_le_kuratowskiNoncompactness (hbdd n)) htend)

end Axiomatic

section Witnesses

private lemma not_finiteDimensional_c0_nat_real : ¬ FiniteDimensional ℝ C₀(ℕ, ℝ) := fun hfd ↦
  Set.infinite_univ (by simpa only [Submodule.mem_top, ofPred_true] using
    ZeroAtInftyContinuousMap.finite_setOf_single_one_mem hfd.fg_top)

/-- Infinite-dimensional witness: the closed unit ball in `C₀(ℕ, ℝ)` has Kuratowski measure of
noncompactness `2`. -/
theorem kuratowskiNoncompactness_closedBall_zeroAtInfty_nat_real :
    kuratowskiNoncompactness (closedBall (0 : C₀(ℕ, ℝ)) 1) = 2 := by
  simpa only [mul_one] using kuratowskiNoncompactness_closedBall_eq_two_mul_of_not_finiteDimensional
    not_finiteDimensional_c0_nat_real (0 : C₀(ℕ, ℝ)) zero_le_one

/-- Sharpness witness on `C₀(ℕ, ℝ)`: `χ(closedBall 0 1) = 1 < 2 = α(closedBall 0 1)`, proving
that `χ ≠ α` and the equivalence bound `α ≤ 2χ` is sharp. -/
theorem hausdorffNoncompactness_lt_kuratowski_c0_closedBall :
    hausdorffNoncompactness (closedBall (0 : C₀(ℕ, ℝ)) 1) = 1 ∧
      kuratowskiNoncompactness (closedBall (0 : C₀(ℕ, ℝ)) 1) = 2 ∧
      hausdorffNoncompactness (closedBall (0 : C₀(ℕ, ℝ)) 1) <
        kuratowskiNoncompactness (closedBall (0 : C₀(ℕ, ℝ)) 1) := by
  rw [hausdorffNoncompactness_closedBall_zeroAtInfty_nat_real,
    kuratowskiNoncompactness_closedBall_zeroAtInfty_nat_real]
  exact ⟨rfl, rfl, by norm_num⟩

/-- Completeness-necessity counterexample on the incomplete metric subspace `{x : ℝ // 0 < x}`
(`Ioi (0 : ℝ)`): the nested closed sets `Ioc 0 (1 / (n + 1))` are nonempty, bounded, closed,
antitone, and satisfy `hausdorffNoncompactness (R n) → 0`, yet have empty intersection. -/
theorem exists_antitone_closed_tendsto_hausdorff_iInter_empty_Ioi :
    ∃ R : ℕ → Set {x : ℝ // 0 < x},
      (∀ n, R n = Subtype.val ⁻¹' Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))) ∧
      (∀ n, (R n).Nonempty) ∧ (∀ n, IsBounded (R n)) ∧ (∀ n, IsClosed (R n)) ∧
      Antitone R ∧ Tendsto (fun n ↦ hausdorffNoncompactness (R n)) atTop (𝓝 0) ∧
      ⋂ n, R n = ∅ := by
  let R : ℕ → Set {x : ℝ // 0 < x} := fun n ↦ Subtype.val ⁻¹' Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))
  refine ⟨R, fun _ ↦ rfl, fun n ↦ ⟨⟨1 / ((n : ℝ) + 1), by positivity⟩, by positivity, le_rfl⟩,
    fun n ↦ (isBounded_closedBall (x := (⟨1, zero_lt_one⟩ : {x : ℝ // 0 < x}))
      (r := 1)).subset fun x hx ↦ ?_, fun n ↦ ?_,
    fun m n hmn x hx ↦ ⟨hx.1, hx.2.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩,
    ?_, eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
    have hle : (x : ℝ) ≤ 1 := hx.2.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    constructor <;> linarith [x.2]
  · rw [show R n = Subtype.val ⁻¹' Iic (1 / ((n : ℝ) + 1)) from
      Set.ext fun x ↦ ⟨fun hx ↦ hx.2, fun hx ↦ ⟨x.2, hx⟩⟩]
    exact isClosed_Iic.preimage continuous_subtype_val
  · refine squeeze_zero (fun n ↦ hausdorffNoncompactness_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    let c : {x : ℝ // 0 < x} := ⟨1 / ((n : ℝ) + 1), by positivity⟩
    refine (hausdorffNoncompactness_mono (fun x hx ↦ ?_) isBounded_closedBall).trans
      (hausdorffNoncompactness_closedBall_le c (by positivity))
    rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt x.2; exact not_lt_of_ge ((mem_iInter.mp hx) n).2 hn

end Witnesses

end Metric
