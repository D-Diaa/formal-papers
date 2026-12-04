module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Finite ε-Nets and the Hausdorff Measure of Noncompactness

This module develops finite `ε`-nets and the Hausdorff (ball) measure of noncompactness `χ(Q)` on
pseudometric and normed spaces:

* `Metric.IsEpsNet`, `Metric.IsFiniteEpsNet`, `Metric.HasFiniteEpsNet`: strict `ε`-nets, finite
  `ε`-nets, monotonicity, union/closure behavior, and equivalence with `TotallyBounded`.
* `Metric.hausdorffNoncompactness`: the Hausdorff measure of noncompactness
  `χ(Q) = sInf {ε : ℝ | 0 < ε ∧ HasFiniteEpsNet ε Q}`.

## Main declarations

* `Metric.IsEpsNet`, `Metric.IsFiniteEpsNet`, `Metric.HasFiniteEpsNet`: definitions and complete
  monotonicity/algebraic API, together with `Metric.totallyBounded_iff_hasFiniteEpsNet`,
  `Bornology.IsBounded.exists_hasFiniteEpsNet`, `Metric.nonempty_setOf_hasFiniteEpsNet`, and
  `Metric.bddBelow_setOf_hasFiniteEpsNet`.
* `Metric.hausdorffNoncompactness`: definition and metric properties
  (`Metric.hausdorffNoncompactness_nonneg`, `Metric.hausdorffNoncompactness_le_of_hasFiniteEpsNet`,
  `Metric.exists_hasFiniteEpsNet_of_hausdorffNoncompactness_lt`,
  `Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt`,
  `Metric.hausdorffNoncompactness_eq_zero_iff`,
  `Metric.hausdorffNoncompactness_eq_zero_iff_isCompact_closure`,
  `Metric.hausdorffNoncompactness_mono`, `Metric.hausdorffNoncompactness_closure`,
  `Metric.hausdorffNoncompactness_union`, `Metric.hausdorffNoncompactness_inter_le`,
  `IsometryEquiv.hausdorffNoncompactness_image`,
  `Metric.hausdorffNoncompactness_image_le_of_lipschitz`).
* Normed-space calculus and Darbo's convex-hull theorem:
  `Metric.hausdorffNoncompactness_vadd`, `Metric.hausdorffNoncompactness_add_le`,
  `Metric.hausdorffNoncompactness_smul`, `Metric.hausdorffNoncompactness_convexHull`.
* Riesz ball/sphere dichotomy:
  `Metric.hausdorffNoncompactness_closedBall_le`, `Metric.hausdorffNoncompactness_ball_le`,
  `Metric.hausdorffNoncompactness_sphere_le`,
  `Metric.hausdorffNoncompactness_closedBall_eq_zero_of_properSpace`,
  `Metric.hausdorffNoncompactness_closedBall_eq_zero_of_finiteDimensional`,
  `Metric.hausdorffNoncompactness_sphere_eq_of_not_finiteDimensional`,
  `Metric.hausdorffNoncompactness_sphere_eq_one_of_not_finiteDimensional`,
  `Metric.hausdorffNoncompactness_closedBall_eq_of_not_finiteDimensional`,
  `Metric.hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional`,
  `Metric.hausdorffNoncompactness_ball_eq_of_not_finiteDimensional`.
* Non-degenerate `[Nontrivial]` separation witnesses on `ℝ` and `C₀(ℕ, ℝ)`.
-/

@[expose] public section

namespace Metric

open Set Bornology
open scoped NNReal Pointwise ZeroAtInfty

section EpsNet

variable {X : Type*} [PseudoMetricSpace X]

/-- A set `S` is an `ε`-net for `M` if every point of `M` lies within strict distance `< ε` of
some point of `S`. -/
def IsEpsNet (ε : ℝ) (M S : Set X) : Prop :=
  ∀ x ∈ M, ∃ s ∈ S, dist x s < ε

/-- A set `S` is a finite `ε`-net for `M` if `S` is finite and is an `ε`-net for `M`. -/
def IsFiniteEpsNet (ε : ℝ) (M S : Set X) : Prop :=
  S.Finite ∧ IsEpsNet ε M S

/-- A set `M` admits a finite `ε`-net if there exists a finite set `S` that is an `ε`-net for
`M`. -/
def HasFiniteEpsNet (ε : ℝ) (M : Set X) : Prop :=
  ∃ S : Set X, IsFiniteEpsNet ε M S

lemma isEpsNet_def {ε : ℝ} {M S : Set X} :
    IsEpsNet ε M S ↔ ∀ x ∈ M, ∃ s ∈ S, dist x s < ε :=
  Iff.rfl

lemma isEpsNet_iff_subset_biUnion_ball {ε : ℝ} {M S : Set X} :
    IsEpsNet ε M S ↔ M ⊆ ⋃ s ∈ S, ball s ε := by
  simp only [IsEpsNet, subset_def, mem_iUnion₂, mem_ball, exists_prop]

lemma isFiniteEpsNet_def {ε : ℝ} {M S : Set X} :
    IsFiniteEpsNet ε M S ↔ S.Finite ∧ IsEpsNet ε M S :=
  Iff.rfl

lemma hasFiniteEpsNet_def {ε : ℝ} {M : Set X} :
    HasFiniteEpsNet ε M ↔ ∃ S : Set X, IsFiniteEpsNet ε M S :=
  Iff.rfl

@[simp]
lemma isEpsNet_empty (ε : ℝ) (S : Set X) : IsEpsNet ε (∅ : Set X) S :=
  fun _ hx ↦ hx.elim

@[simp, grind =]
lemma isEpsNet_empty_right_iff {ε : ℝ} {M : Set X} : IsEpsNet ε M (∅ : Set X) ↔ M = ∅ := by
  simp only [IsEpsNet, mem_empty_iff_false, false_and, exists_false, eq_empty_iff_forall_notMem]

@[simp, grind =]
lemma isEpsNet_union_left_iff {ε : ℝ} {M₁ M₂ S : Set X} :
    IsEpsNet ε (M₁ ∪ M₂) S ↔ IsEpsNet ε M₁ S ∧ IsEpsNet ε M₂ S := by
  constructor
  · intro h
    exact ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩
  · rintro ⟨h₁, h₂⟩ x (hx | hx)
    · exact h₁ x hx
    · exact h₂ x hx

@[simp, grind =]
lemma isFiniteEpsNet_empty_left_iff {ε : ℝ} {S : Set X} :
    IsFiniteEpsNet ε (∅ : Set X) S ↔ S.Finite := by
  simp only [IsFiniteEpsNet, isEpsNet_empty, and_true]

@[simp, grind =]
lemma isFiniteEpsNet_empty_right_iff {ε : ℝ} {M : Set X} :
    IsFiniteEpsNet ε M (∅ : Set X) ↔ M = ∅ := by
  simp only [IsFiniteEpsNet, finite_empty, true_and, isEpsNet_empty_right_iff]

@[simp]
lemma hasFiniteEpsNet_empty (ε : ℝ) : HasFiniteEpsNet ε (∅ : Set X) :=
  ⟨∅, finite_empty, isEpsNet_empty ε ∅⟩

@[simp, grind =]
lemma hasFiniteEpsNet_singleton_iff {ε : ℝ} {x : X} :
    HasFiniteEpsNet ε ({x} : Set X) ↔ 0 < ε := by
  constructor
  · rintro ⟨S, -, hS⟩
    obtain ⟨s, -, hxs⟩ := hS x (mem_singleton x)
    exact dist_nonneg.trans_lt hxs
  · intro hε
    refine ⟨{x}, finite_singleton x, fun y hy ↦ ?_⟩
    rw [mem_singleton_iff.mp hy]
    exact ⟨x, mem_singleton x, by simpa only [dist_self] using hε⟩

lemma IsEpsNet.mono_radius {ε₁ ε₂ : ℝ} {M S : Set X} (h : IsEpsNet ε₁ M S) (hε : ε₁ ≤ ε₂) :
    IsEpsNet ε₂ M S := fun x hx ↦ by
  obtain ⟨s, hs, hxs⟩ := h x hx
  exact ⟨s, hs, hxs.trans_le hε⟩

lemma IsEpsNet.mono_set {ε : ℝ} {M₁ M₂ S : Set X} (h : IsEpsNet ε M₂ S) (hM : M₁ ⊆ M₂) :
    IsEpsNet ε M₁ S :=
  fun x hx ↦ h x (hM hx)

lemma IsEpsNet.mono_net {ε : ℝ} {M S₁ S₂ : Set X} (h : IsEpsNet ε M S₁) (hS : S₁ ⊆ S₂) :
    IsEpsNet ε M S₂ := fun x hx ↦ by
  obtain ⟨s, hs, hxs⟩ := h x hx
  exact ⟨s, hS hs, hxs⟩

lemma IsEpsNet.union {ε : ℝ} {M₁ M₂ S₁ S₂ : Set X} (h₁ : IsEpsNet ε M₁ S₁)
    (h₂ : IsEpsNet ε M₂ S₂) : IsEpsNet ε (M₁ ∪ M₂) (S₁ ∪ S₂) :=
  isEpsNet_union_left_iff.mpr ⟨h₁.mono_net subset_union_left, h₂.mono_net subset_union_right⟩

lemma IsFiniteEpsNet.mono_radius {ε₁ ε₂ : ℝ} {M S : Set X} (h : IsFiniteEpsNet ε₁ M S)
    (hε : ε₁ ≤ ε₂) : IsFiniteEpsNet ε₂ M S :=
  ⟨h.1, h.2.mono_radius hε⟩

lemma IsFiniteEpsNet.mono_set {ε : ℝ} {M₁ M₂ S : Set X} (h : IsFiniteEpsNet ε M₂ S)
    (hM : M₁ ⊆ M₂) : IsFiniteEpsNet ε M₁ S :=
  ⟨h.1, h.2.mono_set hM⟩

lemma IsFiniteEpsNet.union {ε : ℝ} {M₁ M₂ S₁ S₂ : Set X} (h₁ : IsFiniteEpsNet ε M₁ S₁)
    (h₂ : IsFiniteEpsNet ε M₂ S₂) : IsFiniteEpsNet ε (M₁ ∪ M₂) (S₁ ∪ S₂) :=
  ⟨h₁.1.union h₂.1, h₁.2.union h₂.2⟩

lemma HasFiniteEpsNet.mono_radius {ε₁ ε₂ : ℝ} {M : Set X} (h : HasFiniteEpsNet ε₁ M)
    (hε : ε₁ ≤ ε₂) : HasFiniteEpsNet ε₂ M := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, hS.mono_radius hε⟩

lemma HasFiniteEpsNet.mono_set {ε : ℝ} {M₁ M₂ : Set X} (h : HasFiniteEpsNet ε M₂)
    (hM : M₁ ⊆ M₂) : HasFiniteEpsNet ε M₁ := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, hS.mono_set hM⟩

@[simp, grind =]
lemma hasFiniteEpsNet_union_iff {ε : ℝ} {M₁ M₂ : Set X} :
    HasFiniteEpsNet ε (M₁ ∪ M₂) ↔ HasFiniteEpsNet ε M₁ ∧ HasFiniteEpsNet ε M₂ := by
  constructor
  · intro h
    exact ⟨h.mono_set subset_union_left, h.mono_set subset_union_right⟩
  · rintro ⟨⟨S₁, h₁⟩, ⟨S₂, h₂⟩⟩
    exact ⟨S₁ ∪ S₂, h₁.union h₂⟩

/-- Every set admitting a finite `ε`-net is bounded. -/
theorem HasFiniteEpsNet.isBounded {ε : ℝ} {M : Set X} (h : HasFiniteEpsNet ε M) : IsBounded M := by
  obtain ⟨S, hS_fin, hS_net⟩ := h
  have hcov : M ⊆ ⋃ s ∈ S, ball s ε := isEpsNet_iff_subset_biUnion_ball.mp hS_net
  exact ((isBounded_biUnion hS_fin).mpr fun s _ ↦ isBounded_ball).subset hcov

/-- A set is totally bounded if and only if it admits a finite `ε`-net for every `ε > 0`. -/
theorem totallyBounded_iff_hasFiniteEpsNet {M : Set X} :
    TotallyBounded M ↔ ∀ ε > 0, HasFiniteEpsNet ε M := by
  rw [Metric.totallyBounded_iff]
  simp only [HasFiniteEpsNet, IsFiniteEpsNet, isEpsNet_iff_subset_biUnion_ball]

/-- Every bounded set admits a finite `ε`-net for some positive radius `ε > 0`. -/
theorem _root_.Bornology.IsBounded.exists_hasFiniteEpsNet {M : Set X} (hM : IsBounded M) :
    ∃ ε > 0, HasFiniteEpsNet ε M := by
  rcases M.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · exact ⟨1, zero_lt_one, hasFiniteEpsNet_empty 1⟩
  · obtain ⟨r, hr⟩ := hM.subset_closedBall x₀
    refine ⟨max r 0 + 1, by positivity, {x₀}, finite_singleton x₀, fun x hx ↦ ?_⟩
    refine ⟨x₀, mem_singleton x₀, ?_⟩
    have hle : dist x x₀ ≤ r := mem_closedBall.mp (hr hx)
    linarith [le_max_left r 0]

/-- For a bounded set `M`, the set of positive radii admitting a finite `ε`-net is nonempty. -/
theorem nonempty_setOf_hasFiniteEpsNet {M : Set X} (hM : IsBounded M) :
    {ε : ℝ | 0 < ε ∧ HasFiniteEpsNet ε M}.Nonempty := by
  obtain ⟨ε, hε, hnet⟩ := hM.exists_hasFiniteEpsNet
  exact ⟨ε, hε, hnet⟩

/-- The set of positive radii admitting a finite `ε`-net for `M` is bounded below by `0`. -/
theorem bddBelow_setOf_hasFiniteEpsNet (M : Set X) :
    BddBelow {ε : ℝ | 0 < ε ∧ HasFiniteEpsNet ε M} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Any finite `ε`-net for `M` is a finite `(ε + δ)`-net for `closure M` whenever `0 < δ`. -/
theorem HasFiniteEpsNet.closure_add {ε δ : ℝ} {M : Set X} (h : HasFiniteEpsNet ε M)
    (hδ : 0 < δ) : HasFiniteEpsNet (ε + δ) (closure M) := by
  obtain ⟨S, hS_fin, hS_net⟩ := h
  refine ⟨S, hS_fin, fun x hx ↦ ?_⟩
  obtain ⟨y, hyM, hxy⟩ := Metric.mem_closure_iff.mp hx δ hδ
  obtain ⟨s, hsS, hys⟩ := hS_net y hyM
  exact ⟨s, hsS, (dist_triangle x y s).trans_lt (by linarith)⟩

private lemma hasFiniteEpsNet_image_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {ε : ℝ} {M : Set X} (h : HasFiniteEpsNet ε M) :
    HasFiniteEpsNet ε (e '' M) := by
  obtain ⟨T, hT_fin, hT_net⟩ := h
  refine ⟨e '' T, hT_fin.image e, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht, hxt⟩ := hT_net x hx
  exact ⟨e t, mem_image_of_mem e ht, by simpa only [e.dist_eq] using hxt⟩

/-- An isometric equivalence preserves the existence of finite `ε`-nets. -/
theorem _root_.IsometryEquiv.hasFiniteEpsNet_image_iff {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {ε : ℝ} {M : Set X} :
    HasFiniteEpsNet ε (e '' M) ↔ HasFiniteEpsNet ε M := by
  refine ⟨fun h ↦ ?_, hasFiniteEpsNet_image_of_isometryEquiv e⟩
  have hback := hasFiniteEpsNet_image_of_isometryEquiv e.symm h
  simpa only [Set.image_image, IsometryEquiv.symm_apply_apply, Set.image_id'] using hback

end EpsNet

section HausdorffMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- The Hausdorff measure of noncompactness `χ(Q)` of a set `Q` in a pseudometric space, defined
as the infimum of all positive radii `ε > 0` for which `Q` admits a finite `ε`-net.
On unbounded sets, the underlying set of radii is empty so the totalized real `sInf` returns `0`;
all metric and normed-space theorems explicitly guard against this via `Bornology.IsBounded`. -/
noncomputable def hausdorffNoncompactness (Q : Set X) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ HasFiniteEpsNet ε Q}

/-- Definitional unfolding of `Metric.hausdorffNoncompactness`. -/
lemma hausdorffNoncompactness_def (Q : Set X) :
    hausdorffNoncompactness Q = sInf {ε : ℝ | 0 < ε ∧ HasFiniteEpsNet ε Q} :=
  rfl

/-- The Hausdorff measure of noncompactness is always nonnegative. -/
theorem hausdorffNoncompactness_nonneg (Q : Set X) : 0 ≤ hausdorffNoncompactness Q :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- If `Q` admits a finite `ε`-net for `ε > 0`, then `hausdorffNoncompactness Q ≤ ε`. -/
theorem hausdorffNoncompactness_le_of_hasFiniteEpsNet {Q : Set X} {ε : ℝ} (hε : 0 < ε)
    (h : HasFiniteEpsNet ε Q) : hausdorffNoncompactness Q ≤ ε :=
  csInf_le (bddBelow_setOf_hasFiniteEpsNet Q) ⟨hε, h⟩

/-- If `Q` is bounded and `hausdorffNoncompactness Q < ε`, then `Q` admits a finite `δ`-net for
some `0 < δ < ε`. -/
theorem exists_hasFiniteEpsNet_of_hausdorffNoncompactness_lt {Q : Set X} (hQ : IsBounded Q)
    {ε : ℝ} (hε : hausdorffNoncompactness Q < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ HasFiniteEpsNet δ Q := by
  obtain ⟨δ, ⟨hδ_pos, hδ_net⟩, hδ_lt⟩ :=
    (csInf_lt_iff (bddBelow_setOf_hasFiniteEpsNet Q) (nonempty_setOf_hasFiniteEpsNet hQ)).mp hε
  exact ⟨δ, hδ_pos, hδ_lt, hδ_net⟩

/-- If `Q` is bounded and `hausdorffNoncompactness Q < ε`, then `Q` admits a finite `ε`-net. -/
theorem hasFiniteEpsNet_of_hausdorffNoncompactness_lt {Q : Set X} (hQ : IsBounded Q)
    {ε : ℝ} (hε : hausdorffNoncompactness Q < ε) : HasFiniteEpsNet ε Q := by
  obtain ⟨δ, -, hδ_lt, hδ_net⟩ := exists_hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ hε
  exact hδ_net.mono_radius hδ_lt.le

/-- Every totally bounded set has Hausdorff measure of noncompactness `0`. -/
theorem hausdorffNoncompactness_eq_zero_of_totallyBounded {Q : Set X} (hQ : TotallyBounded Q) :
    hausdorffNoncompactness Q = 0 := by
  refine le_antisymm ?_ (hausdorffNoncompactness_nonneg Q)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact hausdorffNoncompactness_le_of_hasFiniteEpsNet hε
    (totallyBounded_iff_hasFiniteEpsNet.mp hQ ε hε)

/-- The empty set has Hausdorff measure of noncompactness `0`. -/
@[simp, grind =]
theorem hausdorffNoncompactness_empty : hausdorffNoncompactness (∅ : Set X) = 0 :=
  hausdorffNoncompactness_eq_zero_of_totallyBounded totallyBounded_empty

/-- Every singleton has Hausdorff measure of noncompactness `0`. -/
@[simp, grind =]
theorem hausdorffNoncompactness_singleton (x : X) :
    hausdorffNoncompactness ({x} : Set X) = 0 :=
  hausdorffNoncompactness_eq_zero_of_totallyBounded (totallyBounded_singleton x)

/-- A bounded set has Hausdorff measure of noncompactness `0` if and only if it is totally
bounded. -/
theorem hausdorffNoncompactness_eq_zero_iff {Q : Set X} (hQ : IsBounded Q) :
    hausdorffNoncompactness Q = 0 ↔ TotallyBounded Q := by
  refine ⟨fun h ↦ totallyBounded_iff_hasFiniteEpsNet.mpr fun ε hε ↦ ?_,
    hausdorffNoncompactness_eq_zero_of_totallyBounded⟩
  exact hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ (by linarith)

/-- In a complete pseudometric space, a bounded set has Hausdorff measure of noncompactness `0` if
and only if its closure is compact. -/
theorem hausdorffNoncompactness_eq_zero_iff_isCompact_closure [CompleteSpace X] {Q : Set X}
    (hQ : IsBounded Q) : hausdorffNoncompactness Q = 0 ↔ IsCompact (closure Q) := by
  rw [hausdorffNoncompactness_eq_zero_iff hQ, isCompact_iff_totallyBounded_isComplete]
  exact ⟨fun h ↦ ⟨h.closure, isClosed_closure.isComplete⟩, fun h ↦ h.1.subset subset_closure⟩

/-- Monotonicity of the Hausdorff measure of noncompactness on bounded sets. -/
theorem hausdorffNoncompactness_mono {Q₁ Q₂ : Set X} (hsub : Q₁ ⊆ Q₂) (hQ₂ : IsBounded Q₂) :
    hausdorffNoncompactness Q₁ ≤ hausdorffNoncompactness Q₂ :=
  csInf_le_csInf (bddBelow_setOf_hasFiniteEpsNet Q₁) (nonempty_setOf_hasFiniteEpsNet hQ₂)
    fun _ ⟨hε, hnet⟩ ↦ ⟨hε, hnet.mono_set hsub⟩

/-- Closure invariance of the Hausdorff measure of noncompactness for bounded sets. -/
theorem hausdorffNoncompactness_closure {Q : Set X} (hQ : IsBounded Q) :
    hausdorffNoncompactness (closure Q) = hausdorffNoncompactness Q := by
  refine le_antisymm ?_ (hausdorffNoncompactness_mono subset_closure hQ.closure)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε_lt : hausdorffNoncompactness Q < hausdorffNoncompactness Q + δ / 2 := by linarith
  have hnet := hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ hε_lt
  have hcl := hnet.closure_add (half_pos hδ)
  have hpos : 0 < hausdorffNoncompactness Q + δ :=
    add_pos_of_nonneg_of_pos (hausdorffNoncompactness_nonneg Q) hδ
  have heq : hausdorffNoncompactness Q + δ / 2 + δ / 2 = hausdorffNoncompactness Q + δ := by ring
  rw [heq] at hcl
  exact hausdorffNoncompactness_le_of_hasFiniteEpsNet hpos hcl

/-- Finite union property: `χ(Q₁ ∪ Q₂) = max (χ(Q₁)) (χ(Q₂))` for bounded sets `Q₁, Q₂`. -/
theorem hausdorffNoncompactness_union {Q₁ Q₂ : Set X} (hQ₁ : IsBounded Q₁) (hQ₂ : IsBounded Q₂) :
    hausdorffNoncompactness (Q₁ ∪ Q₂) =
      max (hausdorffNoncompactness Q₁) (hausdorffNoncompactness Q₂) := by
  refine le_antisymm ?_ (max_le
    (hausdorffNoncompactness_mono subset_union_left (hQ₁.union hQ₂))
    (hausdorffNoncompactness_mono subset_union_right (hQ₁.union hQ₂)))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set m := max (hausdorffNoncompactness Q₁) (hausdorffNoncompactness Q₂)
  have h₁ : HasFiniteEpsNet (m + δ) Q₁ :=
    hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ₁
      (lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right m hδ))
  have h₂ : HasFiniteEpsNet (m + δ) Q₂ :=
    hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ₂
      (lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right m hδ))
  have hm_nonneg : 0 ≤ m := (hausdorffNoncompactness_nonneg Q₁).trans (le_max_left _ _)
  exact hausdorffNoncompactness_le_of_hasFiniteEpsNet (add_pos_of_nonneg_of_pos hm_nonneg hδ)
    (hasFiniteEpsNet_union_iff.mpr ⟨h₁, h₂⟩)

/-- Intersection upper bound: `χ(Q₁ ∩ Q₂) ≤ min (χ(Q₁)) (χ(Q₂))` for bounded sets `Q₁, Q₂`. -/
theorem hausdorffNoncompactness_inter_le {Q₁ Q₂ : Set X} (hQ₁ : IsBounded Q₁)
    (hQ₂ : IsBounded Q₂) :
    hausdorffNoncompactness (Q₁ ∩ Q₂) ≤
      min (hausdorffNoncompactness Q₁) (hausdorffNoncompactness Q₂) :=
  le_min (hausdorffNoncompactness_mono inter_subset_left hQ₁)
    (hausdorffNoncompactness_mono inter_subset_right hQ₂)

/-- Isometric equivalences preserve the Hausdorff measure of noncompactness. -/
theorem _root_.IsometryEquiv.hausdorffNoncompactness_image {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (Q : Set X) :
    hausdorffNoncompactness (e '' Q) = hausdorffNoncompactness Q := by
  simp only [hausdorffNoncompactness_def, e.hasFiniteEpsNet_image_iff]

/-- Lipschitz distortion bound: if `f : X → Y` is `K`-Lipschitz and `Q` is bounded, then
`χ(f '' Q) ≤ K * χ(Q)`. -/
theorem hausdorffNoncompactness_image_le_of_lipschitz {Y : Type*} [PseudoMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {Q : Set X} (hQ : IsBounded Q) :
    hausdorffNoncompactness (f '' Q) ≤ (K : ℝ) * hausdorffNoncompactness Q := by
  rcases eq_zero_or_pos K with rfl | hK_pos
  · simp only [NNReal.coe_zero, zero_mul]
    rcases Q.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · simp
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      refine hausdorffNoncompactness_le_of_hasFiniteEpsNet hδ ⟨{f x₀}, finite_singleton (f x₀), ?_⟩
      rintro _ ⟨x, -, rfl⟩
      refine ⟨f x₀, mem_singleton (f x₀), ?_⟩
      have hdist : dist (f x) (f x₀) ≤ 0 := by
        simpa using hf.dist_le_mul x x₀
      exact hdist.trans_lt hδ
  · have hK_real : (0 : ℝ) < K := NNReal.coe_pos.mpr hK_pos
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε := hausdorffNoncompactness Q + δ / K
    have hε_gt : hausdorffNoncompactness Q < ε := by
      have : 0 < δ / (K : ℝ) := div_pos hδ hK_real
      linarith
    obtain ⟨S, hS_fin, hS_net⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ hε_gt
    have hpos : 0 < (K : ℝ) * hausdorffNoncompactness Q + δ :=
      add_pos_of_nonneg_of_pos (mul_nonneg hK_real.le (hausdorffNoncompactness_nonneg Q)) hδ
    refine hausdorffNoncompactness_le_of_hasFiniteEpsNet hpos ⟨f '' S, hS_fin.image f, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := hS_net x hx
    refine ⟨f s, mem_image_of_mem f hs, ?_⟩
    calc
      dist (f x) (f s) ≤ (K : ℝ) * dist x s := hf.dist_le_mul x s
      _ < (K : ℝ) * ε := mul_lt_mul_of_pos_left hxs hK_real
      _ = (K : ℝ) * hausdorffNoncompactness Q + δ := by
        simp only [ε]
        field_simp [hK_real.ne']

/-- Every closed ball of nonnegative radius `r` has Hausdorff measure of noncompactness at most
`r`. -/
theorem hausdorffNoncompactness_closedBall_le (x : X) {r : ℝ} (hr : 0 ≤ r) :
    hausdorffNoncompactness (closedBall x r) ≤ r := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hpos : 0 < r + δ := add_pos_of_nonneg_of_pos hr hδ
  refine hausdorffNoncompactness_le_of_hasFiniteEpsNet hpos ⟨{x}, finite_singleton x, ?_⟩
  intro y hy
  exact ⟨x, mem_singleton x, (mem_closedBall.mp hy).trans_lt (lt_add_of_pos_right r hδ)⟩

/-- Every open ball of nonnegative radius `r` has Hausdorff measure of noncompactness at most
`r`. -/
theorem hausdorffNoncompactness_ball_le (x : X) {r : ℝ} (hr : 0 ≤ r) :
    hausdorffNoncompactness (ball x r) ≤ r :=
  (hausdorffNoncompactness_mono ball_subset_closedBall isBounded_closedBall).trans
    (hausdorffNoncompactness_closedBall_le x hr)

/-- Every sphere of nonnegative radius `r` has Hausdorff measure of noncompactness at most `r`. -/
theorem hausdorffNoncompactness_sphere_le (x : X) {r : ℝ} (hr : 0 ≤ r) :
    hausdorffNoncompactness (sphere x r) ≤ r :=
  (hausdorffNoncompactness_mono sphere_subset_closedBall isBounded_closedBall).trans
    (hausdorffNoncompactness_closedBall_le x hr)

/-- In a proper pseudometric space, every closed ball has Hausdorff measure of noncompactness
`0`. -/
theorem hausdorffNoncompactness_closedBall_eq_zero_of_properSpace [ProperSpace X] (x : X) (r : ℝ) :
    hausdorffNoncompactness (closedBall x r) = 0 :=
  hausdorffNoncompactness_eq_zero_of_totallyBounded (isCompact_closedBall x r).totallyBounded

end HausdorffMeasure

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Translation invariance of the Hausdorff measure of noncompactness. -/
theorem hausdorffNoncompactness_vadd (x : E) (Q : Set E) :
    hausdorffNoncompactness (x +ᵥ Q) = hausdorffNoncompactness Q := by
  have heq : (IsometryEquiv.constVAdd x : E → E) '' Q = x +ᵥ Q := by
    ext y
    simp only [Set.mem_image, IsometryEquiv.constVAdd_apply, Set.mem_vadd_set]
  rw [← heq]
  exact (IsometryEquiv.constVAdd x).hausdorffNoncompactness_image Q

/-- Subadditivity of the Hausdorff measure of noncompactness under Minkowski sum of bounded sets. -/
theorem hausdorffNoncompactness_add_le {Q₁ Q₂ : Set E} (hQ₁ : IsBounded Q₁) (hQ₂ : IsBounded Q₂) :
    hausdorffNoncompactness (Q₁ + Q₂) ≤
      hausdorffNoncompactness Q₁ + hausdorffNoncompactness Q₂ := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h₁ : HasFiniteEpsNet (hausdorffNoncompactness Q₁ + δ / 2) Q₁ :=
    hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ₁ (by linarith)
  have h₂ : HasFiniteEpsNet (hausdorffNoncompactness Q₂ + δ / 2) Q₂ :=
    hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ₂ (by linarith)
  obtain ⟨S₁, hS₁_fin, hS₁_net⟩ := h₁
  obtain ⟨S₂, hS₂_fin, hS₂_net⟩ := h₂
  have hpos : 0 < hausdorffNoncompactness Q₁ + hausdorffNoncompactness Q₂ + δ :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (hausdorffNoncompactness_nonneg Q₁) (hausdorffNoncompactness_nonneg Q₂)) hδ
  refine hausdorffNoncompactness_le_of_hasFiniteEpsNet hpos ⟨S₁ + S₂, hS₁_fin.add hS₂_fin, ?_⟩
  rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  obtain ⟨s₁, hs₁, hd₁⟩ := hS₁_net x₁ hx₁
  obtain ⟨s₂, hs₂, hd₂⟩ := hS₂_net x₂ hx₂
  refine ⟨s₁ + s₂, Set.add_mem_add hs₁ hs₂, ?_⟩
  calc
    dist (x₁ + x₂) (s₁ + s₂) ≤ dist x₁ s₁ + dist x₂ s₂ := dist_add_add_le x₁ x₂ s₁ s₂
    _ < (hausdorffNoncompactness Q₁ + δ / 2) + (hausdorffNoncompactness Q₂ + δ / 2) :=
      add_lt_add hd₁ hd₂
    _ = hausdorffNoncompactness Q₁ + hausdorffNoncompactness Q₂ + δ := by ring

end SeminormedAddCommGroup

section NormSMul

variable {𝕜 E : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E]
  [Module 𝕜 E] [NormSMulClass 𝕜 E]

/-- Positive homogeneity of the Hausdorff measure of noncompactness under scalar multiplication of
bounded sets. -/
theorem hausdorffNoncompactness_smul (c : 𝕜) {Q : Set E} (hQ : IsBounded Q) :
    hausdorffNoncompactness (c • Q) = ‖c‖ * hausdorffNoncompactness Q := by
  have hlip : ∀ (a : 𝕜) {A : Set E}, IsBounded A →
      hausdorffNoncompactness (a • A) ≤ ‖a‖ * hausdorffNoncompactness A := by
    intro a A hA
    have hf : LipschitzWith ‖a‖₊ (fun x : E ↦ a • x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
    simpa only [Set.image_smul, coe_nnNorm] using
      hausdorffNoncompactness_image_le_of_lipschitz hf hA
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [norm_zero, zero_mul]
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Set.zero_smul_set hne]
      exact hausdorffNoncompactness_singleton (0 : E)
  · refine le_antisymm (hlip c hQ) ?_
    have hcQ : IsBounded (c • Q) := by
      have hf : LipschitzWith ‖c‖₊ (fun x : E ↦ c • x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
      simpa only [Set.image_smul] using hf.isBounded_image hQ
    have hinv := hlip c⁻¹ hcQ
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc
      ‖c‖ * hausdorffNoncompactness Q ≤ ‖c‖ * (‖c‖⁻¹ * hausdorffNoncompactness (c • Q)) :=
        mul_le_mul_of_nonneg_left hinv hc_pos.le
      _ = hausdorffNoncompactness (c • Q) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

end NormSMul

section DarboConvexHull

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Darbo's convex-hull theorem**: the convex hull of a bounded set has the same Hausdorff
measure of noncompactness as the set itself. -/
theorem hausdorffNoncompactness_convexHull {Q : Set E} (hQ : IsBounded Q) :
    hausdorffNoncompactness (convexHull ℝ Q) = hausdorffNoncompactness Q := by
  refine le_antisymm ?_
    (hausdorffNoncompactness_mono (subset_convexHull ℝ Q) (isBounded_convexHull.mpr hQ))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε := hausdorffNoncompactness Q + δ / 2
  have hε_gt : hausdorffNoncompactness Q < ε := by dsimp only [ε]; linarith
  obtain ⟨S, hS_fin, hS_net⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ hε_gt
  have hQ_sub : Q ⊆ S + ball (0 : E) ε := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := hS_net x hx
    refine ⟨s, hs, x - s, ?_, add_sub_cancel s x⟩
    simpa only [mem_ball_zero_iff, ← dist_eq_norm] using hxs
  have hconv_sub : convexHull ℝ Q ⊆ convexHull ℝ S + ball (0 : E) ε :=
    (convexHull_mono hQ_sub).trans <|
      (convexHull_add_subset (s := S) (t := ball (0 : E) ε)).trans <| by
        rw [(convex_ball (0 : E) ε).convexHull_eq]
  have hS_tb : TotallyBounded (convexHull ℝ S) := (hS_fin.isCompact_convexHull ℝ).totallyBounded
  obtain ⟨T, hT_fin, hT_net⟩ :=
    totallyBounded_iff_hasFiniteEpsNet.mp hS_tb (δ / 2) (half_pos hδ)
  have hpos : 0 < hausdorffNoncompactness Q + δ :=
    add_pos_of_nonneg_of_pos (hausdorffNoncompactness_nonneg Q) hδ
  refine hausdorffNoncompactness_le_of_hasFiniteEpsNet hpos ⟨T, hT_fin, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := hconv_sub hx
  obtain ⟨t, ht, hyt⟩ := hT_net y hy
  refine ⟨t, ht, ?_⟩
  have hz_norm : ‖z‖ < ε := mem_ball_zero_iff.mp hz
  calc
    dist (y + z) t = ‖(y - t) + z‖ := by rw [dist_eq_norm]; congr 1; abel
    _ ≤ ‖y - t‖ + ‖z‖ := norm_add_le (y - t) z
    _ = dist y t + ‖z‖ := by rw [dist_eq_norm]
    _ < δ / 2 + ε := add_lt_add hyt hz_norm
    _ = hausdorffNoncompactness Q + δ := by dsimp only [ε]; ring

end DarboConvexHull

section RieszDichotomy

/-- In a finite-dimensional normed space over a locally compact nontrivially normed field, every
closed ball has Hausdorff measure of noncompactness `0`. -/
theorem hausdorffNoncompactness_closedBall_eq_zero_of_finiteDimensional
    (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (x : E) (r : ℝ) :
    hausdorffNoncompactness (closedBall x r) = 0 := by
  have := FiniteDimensional.proper 𝕜 E
  exact hausdorffNoncompactness_closedBall_eq_zero_of_properSpace x r

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma vadd_sphere_zero (x : E) (r : ℝ) : x +ᵥ sphere (0 : E) r = sphere x r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [mem_sphere_zero_iff_norm] at hz
    simpa only [mem_sphere_iff_norm, vadd_eq_add, add_sub_cancel_left] using hz
  · intro hy
    refine ⟨y - x, ?_, by simp⟩
    simpa only [mem_sphere_zero_iff_norm, ← mem_sphere_iff_norm] using hy

private lemma smul_sphere_zero_one {r : ℝ} (hr : 0 < r) :
    (r : 𝕜) • sphere (0 : E) 1 = sphere (0 : E) r := by
  have hne : (r : 𝕜) ≠ 0 := by exact_mod_cast hr.ne'
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr, hz, mul_one]
  · intro hy
    simp only [mem_sphere_zero_iff_norm] at hy
    refine ⟨(r : 𝕜)⁻¹ • y, ?_, smul_inv_smul₀ hne y⟩
    simp only [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hr, hy, inv_mul_cancel₀ hr.ne']

private lemma one_le_of_hasFiniteEpsNet_sphere_zero_one (hinf : ¬ FiniteDimensional 𝕜 E)
    {ε : ℝ} (h : HasFiniteEpsNet ε (sphere (0 : E) 1)) : 1 ≤ ε := by
  obtain ⟨S, hS_fin, hS_net⟩ := h
  by_contra hlt
  push Not at hlt
  let F : Subspace 𝕜 E := Submodule.span 𝕜 S
  have hF_fg : F.FG := ⟨hS_fin.toFinset, by simp [F]⟩
  have hF_fd : FiniteDimensional 𝕜 F := .of_fg hF_fg
  have hFc : IsClosed (F : Set E) := Submodule.isClosed_of_finiteDimensional F
  have hF_ne : ∃ x : E, x ∉ F := by
    by_contra hall
    push Not at hall
    have htop : (⊤ : Submodule 𝕜 E) = F := by
      ext x
      simp [hall x]
    rw [← htop] at hF_fg
    exact hinf (.of_fg_top hF_fg)
  obtain ⟨x₀, -, hx₀_norm, hx₀_dist⟩ := riesz_lemma_of_lt_one hFc hF_ne hlt
  have hx₀_mem : x₀ ∈ sphere (0 : E) 1 := by
    simpa only [mem_sphere_zero_iff_norm] using hx₀_norm
  obtain ⟨s, hs, hxs⟩ := hS_net x₀ hx₀_mem
  have hsF : s ∈ F := Submodule.subset_span hs
  have hge : ε ≤ ‖x₀ - s‖ := hx₀_dist s hsF
  rw [dist_eq_norm] at hxs
  linarith

/-- **Riesz unit-sphere theorem**: in an infinite-dimensional normed space over an `RCLike` field
(in particular `ℝ` or `ℂ`), every unit sphere has Hausdorff measure of noncompactness `1`. -/
theorem hausdorffNoncompactness_sphere_eq_one_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 E) (x : E) :
    hausdorffNoncompactness (sphere x 1) = 1 := by
  have h0 : hausdorffNoncompactness (sphere (0 : E) 1) = 1 := by
    refine le_antisymm (hausdorffNoncompactness_sphere_le 0 zero_le_one) ?_
    exact le_csInf (nonempty_setOf_hasFiniteEpsNet isBounded_sphere) fun ε ⟨_, hnet⟩ ↦
      one_le_of_hasFiniteEpsNet_sphere_zero_one hinf hnet
  rw [← vadd_sphere_zero x 1, hausdorffNoncompactness_vadd, h0]

/-- In an infinite-dimensional normed space over an `RCLike` field, every sphere of nonnegative
radius `r` has Hausdorff measure of noncompactness `r`. -/
theorem hausdorffNoncompactness_sphere_eq_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 E) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    hausdorffNoncompactness (sphere x r) = r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [sphere_zero]
  · rw [← vadd_sphere_zero x r, hausdorffNoncompactness_vadd,
      ← smul_sphere_zero_one (𝕜 := 𝕜) hr_pos,
      hausdorffNoncompactness_smul (r : 𝕜) isBounded_sphere,
      hausdorffNoncompactness_sphere_eq_one_of_not_finiteDimensional hinf 0,
      RCLike.norm_ofReal, abs_of_pos hr_pos, mul_one]

/-- **Riesz unit-ball theorem**: in an infinite-dimensional normed space over an `RCLike` field
(in particular `ℝ` or `ℂ`), every closed unit ball has Hausdorff measure of noncompactness `1`. -/
theorem hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 E) (x : E) :
    hausdorffNoncompactness (closedBall x 1) = 1 := by
  refine le_antisymm (hausdorffNoncompactness_closedBall_le x zero_le_one) ?_
  exact (hausdorffNoncompactness_sphere_eq_one_of_not_finiteDimensional hinf x).symm.trans_le
    (hausdorffNoncompactness_mono sphere_subset_closedBall isBounded_closedBall)

/-- In an infinite-dimensional normed space over an `RCLike` field, every closed ball of
nonnegative radius `r` has Hausdorff measure of noncompactness `r`. -/
theorem hausdorffNoncompactness_closedBall_eq_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 E) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    hausdorffNoncompactness (closedBall x r) = r := by
  refine le_antisymm (hausdorffNoncompactness_closedBall_le x hr) ?_
  exact (hausdorffNoncompactness_sphere_eq_of_not_finiteDimensional hinf x hr).symm.trans_le
    (hausdorffNoncompactness_mono sphere_subset_closedBall isBounded_closedBall)

/-- In an infinite-dimensional normed space over an `RCLike` field, every open ball of nonnegative
radius `r` has Hausdorff measure of noncompactness `r`. -/
theorem hausdorffNoncompactness_ball_eq_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 E) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    hausdorffNoncompactness (ball x r) = r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · have : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    rw [← hausdorffNoncompactness_closure isBounded_ball, closure_ball x hr_pos.ne']
    exact hausdorffNoncompactness_closedBall_eq_of_not_finiteDimensional hinf x hr

end RieszDichotomy

section Witnesses

/-- Positive witness for `IsEpsNet` on `ℝ`: `{0}` is a `2`-net for the closed unit ball. -/
theorem isEpsNet_closedBall_real_witness :
    IsEpsNet 2 (closedBall (0 : ℝ) 1) {0} := fun x hx ↦
  ⟨0, mem_singleton 0, (mem_closedBall.mp hx).trans_lt (by norm_num)⟩

/-- Negative witness for `IsEpsNet` on `ℝ`: `{0}` is not a `1`-net for the closed unit ball. -/
theorem not_isEpsNet_closedBall_real_witness :
    ¬ IsEpsNet 1 (closedBall (0 : ℝ) 1) {0} := by
  intro h
  obtain ⟨s, hs, hdist⟩ := h 1 (by simp)
  rw [mem_singleton_iff.mp hs, dist_zero_right, Real.norm_eq_abs, abs_one] at hdist
  exact lt_irrefl 1 hdist

/-- Positive witness for `HasFiniteEpsNet` on `ℝ`. -/
theorem hasFiniteEpsNet_closedBall_real_witness :
    HasFiniteEpsNet 2 (closedBall (0 : ℝ) 1) :=
  ⟨{0}, finite_singleton 0, isEpsNet_closedBall_real_witness⟩

/-- Negative witness for `HasFiniteEpsNet` on `ℝ`: the unbounded set `Set.univ` admits no finite
`1`-net. -/
theorem not_hasFiniteEpsNet_univ_real_witness :
    ¬ HasFiniteEpsNet 1 (Set.univ : Set ℝ) := by
  intro h
  obtain ⟨r, hr⟩ := h.isBounded.subset_closedBall (0 : ℝ)
  have hmem : |r| + 1 ∈ closedBall (0 : ℝ) r := hr (mem_univ _)
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hmem
  linarith [le_abs_self r]

/-- Finite-dimensional witness: the closed unit ball in `ℝ` has Hausdorff measure of
noncompactness `0`. -/
theorem hausdorffNoncompactness_closedBall_real_eq_zero :
    hausdorffNoncompactness (closedBall (0 : ℝ) 1) = 0 :=
  hausdorffNoncompactness_closedBall_eq_zero_of_finiteDimensional ℝ (0 : ℝ) 1

private lemma not_finiteDimensional_c0_nat_real : ¬ FiniteDimensional ℝ C₀(ℕ, ℝ) := by
  intro hfd
  have hfg : (⊤ : Submodule ℝ C₀(ℕ, ℝ)).FG := Module.Finite.fg_top
  have hfin :
      {i : ℕ | ZeroAtInftyContinuousMap.single i (1 : ℝ) ∈ (⊤ : Submodule ℝ C₀(ℕ, ℝ))}.Finite :=
    ZeroAtInftyContinuousMap.finite_setOf_single_one_mem hfg
  have huniv : (Set.univ : Set ℕ).Finite := by
    simpa only [Submodule.mem_top, ofPred_true] using hfin
  exact Set.infinite_univ huniv

/-- Infinite-dimensional witness: the closed unit ball in `C₀(ℕ, ℝ)` has Hausdorff measure of
noncompactness `1`. -/
theorem hausdorffNoncompactness_closedBall_zeroAtInfty_nat_real :
    hausdorffNoncompactness (closedBall (0 : C₀(ℕ, ℝ)) 1) = 1 :=
  hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional
    not_finiteDimensional_c0_nat_real (0 : C₀(ℕ, ℝ))

/-- Infinite-dimensional witness: the unit sphere in `C₀(ℕ, ℝ)` has Hausdorff measure of
noncompactness `1`. -/
theorem hausdorffNoncompactness_sphere_zeroAtInfty_nat_real :
    hausdorffNoncompactness (sphere (0 : C₀(ℕ, ℝ)) 1) = 1 :=
  hausdorffNoncompactness_sphere_eq_one_of_not_finiteDimensional
    not_finiteDimensional_c0_nat_real (0 : C₀(ℕ, ℝ))

/-- Bounded negative witness for `HasFiniteEpsNet`: the closed unit ball in `C₀(ℕ, ℝ)` admits no
finite `(1 / 2)`-net. -/
theorem not_hasFiniteEpsNet_closedBall_zeroAtInfty_nat_real :
    ¬ HasFiniteEpsNet (1 / 2) (closedBall (0 : C₀(ℕ, ℝ)) 1) := by
  intro h
  have hle : hausdorffNoncompactness (closedBall (0 : C₀(ℕ, ℝ)) 1) ≤ 1 / 2 :=
    hausdorffNoncompactness_le_of_hasFiniteEpsNet (by norm_num) h
  rw [hausdorffNoncompactness_closedBall_zeroAtInfty_nat_real] at hle
  norm_num at hle

end Witnesses

end Metric
