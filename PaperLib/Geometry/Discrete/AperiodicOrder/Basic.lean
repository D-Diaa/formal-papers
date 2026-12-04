module

public import Mathlib.Analysis.AperiodicOrder.Delone.Basic

import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# 1D Patterns, Local Finiteness, Finite Local Complexity, Repetitivity, and Pattern Equivariance

This module develops the foundational theory of one-dimensional patterns, local finiteness, finite
local complexity, repetitivity, linear repetitivity, quasi-periodic sets, quasicrystals, the bridge
to Mathlib's `Delone.DeloneSet ℝ`, and pattern-equivariant interactions, corresponding.

## Main declarations

- **1D patterns and translation equivalence**: `PaperLib.AperiodicOrder.intervalPattern`,
  `PaperLib.AperiodicOrder.PatternEquiv`, `PaperLib.AperiodicOrder.patternEquivSetoid`,
  `PaperLib.AperiodicOrder.PatternEquiv.diam_eq`,
  `PaperLib.AperiodicOrder.PatternEquiv.ncard_eq`.
- **Local finiteness and finite local complexity**:
  `PaperLib.AperiodicOrder.IsLocallyFinite1D`,
  `PaperLib.AperiodicOrder.isLocallyFinite1D_iff_isClosed_and_discreteTopology`,
  `PaperLib.AperiodicOrder.HasFiniteLocalComplexity1D`,
  `PaperLib.AperiodicOrder.HasFiniteLocalComplexity1D.exists_nnreal_isSeparated`,
  `PaperLib.AperiodicOrder.HasFiniteLocalComplexity1D.uniformlyDiscrete`.
- **Repetitivity, quasi-periodic sets, quasicrystals, and Delone bridge**:
  `PaperLib.AperiodicOrder.IsRepetitive1D`, `PaperLib.AperiodicOrder.IsLinearlyRepetitive1D`,
  `PaperLib.AperiodicOrder.IsQuasiPeriodic1D`,
  `PaperLib.AperiodicOrder.IsQuasiPeriodic1D.toDeloneSet`,
  `PaperLib.AperiodicOrder.IsRepetitive1D.relativelyDense`,
  `PaperLib.AperiodicOrder.IsRepetitive1D.exists_gt`,
  `PaperLib.AperiodicOrder.IsRepetitive1D.exists_lt`,
  `PaperLib.AperiodicOrder.IsRepetitive1D.exists_translate_Ioo_eq`,
  `PaperLib.AperiodicOrder.patternCount`, `PaperLib.AperiodicOrder.IsQuasicrystal1D`.
- **Pattern-equivariant interactions**: `PaperLib.AperiodicOrder.IsPatternEquivariant`,
  `PaperLib.AperiodicOrder.isPatternEquivariant_const`,
  `PaperLib.AperiodicOrder.isPatternEquivariant_of_add_right`,
  `PaperLib.AperiodicOrder.IsPatternEquivariant.add`,
  `PaperLib.AperiodicOrder.IsPatternEquivariant.neg`,
  `PaperLib.AperiodicOrder.IsPatternEquivariant.smul`,
  `PaperLib.AperiodicOrder.IsPatternEquivariant.sub`,
  `PaperLib.AperiodicOrder.IsPatternEquivariant.reflect`.
- **Separation witnesses**: `PaperLib.AperiodicOrder.hasFiniteLocalComplexity1D_singleton_zero`,
  `PaperLib.AperiodicOrder.not_isRepetitive1D_singleton_zero`,
  `PaperLib.AperiodicOrder.isLocallyFinite1D_shrinkingPairSet`,
  `PaperLib.AperiodicOrder.not_hasFiniteLocalComplexity1D_shrinkingPairSet`,
  `PaperLib.AperiodicOrder.isPatternEquivariant_fract_int`,
  `PaperLib.AperiodicOrder.not_isPatternEquivariant_fst_int`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.AperiodicOrder

/-! ### 1. 1D Interval Patterns and Translation Equivalence -/

section Patterns

/-- The pattern cut out of `ω : Set ℝ` by the bounded open interval `Set.Ioo a b`. -/
@[expose] def intervalPattern (ω : Set ℝ) (a b : ℝ) : Set ℝ :=
  ω ∩ Set.Ioo a b

/-- Definitional unfolding of `PaperLib.AperiodicOrder.intervalPattern`. -/
theorem intervalPattern_def (ω : Set ℝ) (a b : ℝ) :
    intervalPattern ω a b = ω ∩ Set.Ioo a b :=
  rfl

/-- Membership characterization for `PaperLib.AperiodicOrder.intervalPattern`. -/
@[grind =]
theorem mem_intervalPattern_iff {ω : Set ℝ} {a b x : ℝ} :
    x ∈ intervalPattern ω a b ↔ x ∈ ω ∧ a < x ∧ x < b :=
  Iff.rfl

/-- Every interval pattern is a subset of the ambient set `ω`. -/
theorem intervalPattern_subset (ω : Set ℝ) (a b : ℝ) :
    intervalPattern ω a b ⊆ ω :=
  inter_subset_left

/-- Every interval pattern is contained in `Set.Ioo a b`. -/
theorem intervalPattern_subset_Ioo (ω : Set ℝ) (a b : ℝ) :
    intervalPattern ω a b ⊆ Set.Ioo a b :=
  inter_subset_right

/-- Every interval pattern is bounded in `ℝ`. -/
theorem isBounded_intervalPattern (ω : Set ℝ) (a b : ℝ) :
    Bornology.IsBounded (intervalPattern ω a b) :=
  (Metric.isBounded_Ioo a b).subset inter_subset_right

/-- An interval pattern over a degenerate interval `b ≤ a` is empty. -/
@[simp]
theorem intervalPattern_eq_empty_of_le (ω : Set ℝ) {a b : ℝ} (h : b ≤ a) :
    intervalPattern ω a b = ∅ := by
  rw [intervalPattern_def, Set.Ioo_eq_empty (not_lt.mpr h), inter_empty]

/-- Monotonicity of interval patterns with respect to interval inclusion. -/
theorem intervalPattern_mono_interval (ω : Set ℝ) {a a' b b' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') :
    intervalPattern ω a b ⊆ intervalPattern ω a' b' :=
  inter_subset_inter_right ω (Set.Ioo_subset_Ioo ha hb)

/-- Translation equivalence of subsets of `ℝ`: `Q` is a translate of `P`. -/
@[expose] def PatternEquiv (P Q : Set ℝ) : Prop :=
  ∃ t : ℝ, (· + t) '' P = Q

/-- Definitional unfolding of `PaperLib.AperiodicOrder.PatternEquiv`. -/
theorem patternEquiv_def (P Q : Set ℝ) :
    PatternEquiv P Q = ∃ t : ℝ, (· + t) '' P = Q :=
  rfl

/-- Equivalence characterization for `PaperLib.AperiodicOrder.PatternEquiv`. -/
@[grind =]
theorem patternEquiv_iff {P Q : Set ℝ} :
    PatternEquiv P Q ↔ ∃ t : ℝ, (· + t) '' P = Q :=
  Iff.rfl

/-- Reflexivity of `PaperLib.AperiodicOrder.PatternEquiv`. -/
@[refl]
theorem patternEquiv_refl (P : Set ℝ) : PatternEquiv P P :=
  ⟨0, by simp⟩

/-- Symmetry of `PaperLib.AperiodicOrder.PatternEquiv`. -/
@[symm]
theorem patternEquiv_symm {P Q : Set ℝ} (h : PatternEquiv P Q) : PatternEquiv Q P := by
  rcases h with ⟨t, rfl⟩
  refine ⟨-t, ?_⟩
  ext x
  simp

/-- Transitivity of `PaperLib.AperiodicOrder.PatternEquiv`. -/
@[trans]
theorem patternEquiv_trans {P Q R : Set ℝ} (h₁ : PatternEquiv P Q) (h₂ : PatternEquiv Q R) :
    PatternEquiv P R := by
  rcases h₁ with ⟨t₁, rfl⟩
  rcases h₂ with ⟨t₂, rfl⟩
  refine ⟨t₁ + t₂, ?_⟩
  ext x
  simp [add_assoc]

/-- `PaperLib.AperiodicOrder.PatternEquiv` is an equivalence relation on `Set ℝ`. -/
theorem patternEquiv_equivalence : Equivalence PatternEquiv :=
  ⟨patternEquiv_refl, patternEquiv_symm, patternEquiv_trans⟩

/-- The `Setoid (Set ℝ)` associated to `PaperLib.AperiodicOrder.PatternEquiv`. -/
@[expose] def patternEquivSetoid : Setoid (Set ℝ) :=
  ⟨PatternEquiv, patternEquiv_equivalence⟩

/-- Equivalence characterization for `PaperLib.AperiodicOrder.patternEquivSetoid`. -/
@[simp]
theorem patternEquivSetoid_equiv {P Q : Set ℝ} :
    patternEquivSetoid.r P Q ↔ PatternEquiv P Q :=
  Iff.rfl

/-- Any translate `(· + t) '' P` is pattern-equivalent to `P`. -/
theorem PatternEquiv.translate (P : Set ℝ) (t : ℝ) :
    PatternEquiv P ((· + t) '' P) :=
  ⟨t, rfl⟩

/-- `PaperLib.AperiodicOrder.PatternEquiv` preserves `Metric.diam`. -/
theorem PatternEquiv.diam_eq {P Q : Set ℝ} (h : PatternEquiv P Q) :
    Metric.diam P = Metric.diam Q := by
  rcases h with ⟨t, rfl⟩
  have hiso : Isometry (fun x : ℝ ↦ x + t) :=
    Isometry.of_dist_eq fun x y ↦ by simp [Real.dist_eq]
  exact (hiso.diam_image P).symm

/-- `PaperLib.AperiodicOrder.PatternEquiv` preserves `Set.ncard`. -/
theorem PatternEquiv.ncard_eq {P Q : Set ℝ} (h : PatternEquiv P Q) :
    P.ncard = Q.ncard := by
  rcases h with ⟨t, rfl⟩
  exact (Set.ncard_image_of_injective P fun _ _ h ↦ add_right_cancel h).symm

/-- `PaperLib.AperiodicOrder.PatternEquiv` preserves finiteness. -/
theorem PatternEquiv.finite_iff {P Q : Set ℝ} (h : PatternEquiv P Q) :
    P.Finite ↔ Q.Finite := by
  rcases h with ⟨t, rfl⟩
  have hinj : Function.Injective (fun x : ℝ ↦ x + t) := fun _ _ h ↦ add_right_cancel h
  exact (Set.finite_image_iff hinj.injOn).symm

/-- `PaperLib.AperiodicOrder.PatternEquiv` preserves nonemptiness. -/
theorem PatternEquiv.nonempty_iff {P Q : Set ℝ} (h : PatternEquiv P Q) :
    P.Nonempty ↔ Q.Nonempty := by
  rcases h with ⟨t, rfl⟩
  exact image_nonempty.symm

end Patterns

/-! ### 2. Local Finiteness and Finite Local Complexity in 1D -/

section LocalFinitenessAndFLC

/-- A subset `ω ⊆ ℝ` is *locally finite* (`IsLocallyFinite1D`) if every bounded open interval
meets `ω` in a finite set. -/
@[expose] def IsLocallyFinite1D (ω : Set ℝ) : Prop :=
  ∀ a b : ℝ, (ω ∩ Set.Ioo a b).Finite

/-- Definitional unfolding of `PaperLib.AperiodicOrder.IsLocallyFinite1D`. -/
theorem isLocallyFinite1D_def (ω : Set ℝ) :
    IsLocallyFinite1D ω = ∀ a b : ℝ, (ω ∩ Set.Ioo a b).Finite :=
  rfl

/-- Characterization of `PaperLib.AperiodicOrder.IsLocallyFinite1D`. -/
@[grind =]
theorem isLocallyFinite1D_iff {ω : Set ℝ} :
    IsLocallyFinite1D ω ↔ ∀ a b : ℝ, (ω ∩ Set.Ioo a b).Finite :=
  Iff.rfl

/-- In a locally finite subset `ω ⊆ ℝ`, every bounded open interval meets `ω` in a finite set. -/
theorem IsLocallyFinite1D.finite_Ioo {ω : Set ℝ} (h : IsLocallyFinite1D ω) (a b : ℝ) :
    (ω ∩ Set.Ioo a b).Finite :=
  h a b

/-- In a locally finite subset `ω ⊆ ℝ`, every closed bounded interval meets `ω` in a finite set. -/
theorem IsLocallyFinite1D.finite_Icc {ω : Set ℝ} (h : IsLocallyFinite1D ω) (a b : ℝ) :
    (ω ∩ Set.Icc a b).Finite :=
  (h (a - 1) (b + 1)).subset
    (inter_subset_inter_right ω (Set.Icc_subset_Ioo (by linarith) (by linarith)))

/-- In a locally finite subset `ω ⊆ ℝ`, every bounded set meets `ω` in a finite set. -/
theorem IsLocallyFinite1D.finite_of_isBounded {ω : Set ℝ} (h : IsLocallyFinite1D ω) {s : Set ℝ}
    (hs : Bornology.IsBounded s) :
    (ω ∩ s).Finite := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · simp
  · obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hs
    refine (h.finite_Icc (x - r) (x + r)).subset (inter_subset_inter_right ω ?_)
    intro y hy
    have hdist : |y - x| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr hy
    rw [abs_le] at hdist
    exact ⟨by linarith, by linarith⟩

/-- Subset heredity for `PaperLib.AperiodicOrder.IsLocallyFinite1D`. -/
theorem IsLocallyFinite1D.mono {ω₁ ω₂ : Set ℝ} (h : IsLocallyFinite1D ω₂) (hsub : ω₁ ⊆ ω₂) :
    IsLocallyFinite1D ω₁ :=
  fun a b ↦ (h a b).subset (inter_subset_inter_left (Set.Ioo a b) hsub)

/-- Every locally finite subset of `ℝ` is closed. -/
theorem IsLocallyFinite1D.isClosed {ω : Set ℝ} (h : IsLocallyFinite1D ω) : IsClosed ω := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hfin : (ω ∩ Set.Ioo (x - 1) (x + 1)).Finite := h (x - 1) (x + 1)
  refine ⟨Set.Ioo (x - 1) (x + 1) \ (ω ∩ Set.Ioo (x - 1) (x + 1)), ?_, ?_, ?_⟩
  · intro y hy hyω
    exact hy.2 ⟨hyω, hy.1⟩
  · exact isOpen_Ioo.sdiff hfin.isClosed
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rintro ⟨hxω, _⟩
    exact hx hxω

/-- Every locally finite subset of `ℝ` has the discrete subspace topology. -/
theorem IsLocallyFinite1D.discreteTopology {ω : Set ℝ} (h : IsLocallyFinite1D ω) :
    DiscreteTopology ω := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hfin : ((ω ∩ Set.Ioo (x.1 - 1) (x.1 + 1)) \ {x.1}).Finite :=
    (h (x.1 - 1) (x.1 + 1)).sdiff
  let U : Set ℝ := Set.Ioo (x.1 - 1) (x.1 + 1) \ ((ω ∩ Set.Ioo (x.1 - 1) (x.1 + 1)) \ {x.1})
  have hU_open : IsOpen U := isOpen_Ioo.sdiff hfin.isClosed
  have hpre : (Subtype.val ⁻¹' U : Set ω) = {x} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, U, Set.mem_sdiff, mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨hyI, hnot⟩
      by_contra hne
      exact hnot ⟨⟨y.2, hyI⟩, fun heq ↦ hne (Subtype.ext heq)⟩
    · rintro rfl
      exact ⟨⟨by linarith, by linarith⟩, fun hc ↦ hc.2 rfl⟩
  rw [← hpre]
  exact hU_open.preimage continuous_subtype_val

/-- A subset `ω ⊆ ℝ` is locally finite if and only if it is closed and carries the discrete
subspace topology. -/
theorem isLocallyFinite1D_iff_isClosed_and_discreteTopology (ω : Set ℝ) :
    IsLocallyFinite1D ω ↔ IsClosed ω ∧ DiscreteTopology ω := by
  refine ⟨fun h ↦ ⟨h.isClosed, h.discreteTopology⟩, fun ⟨hclosed, hdisc⟩ a b ↦ ?_⟩
  have hcomp : IsCompact (ω ∩ Set.Icc a b) :=
    isCompact_Icc.inter_left hclosed
  have hsub_comp : IsCompact ((Subtype.val : ω → ℝ) ⁻¹' (ω ∩ Set.Icc a b)) :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hcomp
  have himg : (Subtype.val : ω → ℝ) '' ((Subtype.val : ω → ℝ) ⁻¹' (ω ∩ Set.Icc a b)) =
      ω ∩ Set.Icc a b := by
    ext x
    simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists]
    constructor
    · rintro ⟨x', hx', ⟨_, hxI⟩, rfl⟩
      exact ⟨hx', hxI⟩
    · rintro ⟨hx, hxI⟩
      exact ⟨x, hx, ⟨hx, hxI⟩, rfl⟩
  have hfin_pre : ((Subtype.val : ω → ℝ) ⁻¹' (ω ∩ Set.Icc a b)).Finite :=
    hsub_comp.finite_of_discrete
  have hfin_Icc : (ω ∩ Set.Icc a b).Finite := himg ▸ hfin_pre.image _
  exact hfin_Icc.subset (inter_subset_inter_right ω Set.Ioo_subset_Icc_self)

/-- Every locally finite subset of `ℝ` is countable. -/
theorem IsLocallyFinite1D.countable {ω : Set ℝ} (h : IsLocallyFinite1D ω) : ω.Countable := by
  have huniv : ω = ⋃ n : ℕ, ω ∩ Set.Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Ioo]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have hle := abs_lt.mp hn
      exact ⟨n, hx, by linarith, by linarith⟩
    · rintro ⟨_, hx, _⟩
      exact hx
  rw [huniv]
  exact countable_iUnion fun n ↦ (h _ _).countable

/-- Inside any nonempty open interval `(a, b)`, a locally finite set avoids a nonempty open
subinterval `(a', b') ⊆ (a, b)`. -/
lemma IsLocallyFinite1D.exists_Ioo_disjoint {ω : Set ℝ} (hω : IsLocallyFinite1D ω)
    {a b : ℝ} (hab : a < b) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ω ∩ Set.Ioo a' b' = ∅ := by
  have hfin : (ω ∩ Set.Ioo a b).Finite := hω a b
  by_cases hemp : (ω ∩ Set.Ioo a b) = ∅
  · exact ⟨a, b, le_rfl, hab, le_rfl, hemp⟩
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    let b' : ℝ := hfin.toFinset.min' ⟨x₀, hfin.mem_toFinset.mpr hx₀⟩
    have hb'_mem : b' ∈ ω ∩ Set.Ioo a b :=
      hfin.mem_toFinset.mp (Finset.min'_mem _ _)
    have hb'_le : ∀ y ∈ ω ∩ Set.Ioo a b, b' ≤ y := fun y hy ↦
      Finset.min'_le _ _ (hfin.mem_toFinset.mpr hy)
    refine ⟨a, b', le_rfl, hb'_mem.2.1, hb'_mem.2.2.le, ?_⟩
    rw [eq_empty_iff_forall_notMem]
    intro y ⟨hyω, hya, hyb'⟩
    have hle := hb'_le y ⟨hyω, hya, hyb'.trans hb'_mem.2.2⟩
    linarith

/-- Finite local complexity (`HasFiniteLocalComplexity1D`): `ω` is locally finite
and admits only finitely many translation-equivalence classes of 2-point interval patterns. -/
@[expose] def HasFiniteLocalComplexity1D (ω : Set ℝ) : Prop :=
  IsLocallyFinite1D ω ∧
    (Quotient.mk patternEquivSetoid ''
      {P : Set ℝ | ∃ a b : ℝ, P = ω ∩ Set.Ioo a b ∧ P.ncard = 2}).Finite

/-- Definitional unfolding of `PaperLib.AperiodicOrder.HasFiniteLocalComplexity1D`. -/
theorem hasFiniteLocalComplexity1D_def (ω : Set ℝ) :
    HasFiniteLocalComplexity1D ω =
      (IsLocallyFinite1D ω ∧
        (Quotient.mk patternEquivSetoid ''
          {P : Set ℝ | ∃ a b : ℝ, P = ω ∩ Set.Ioo a b ∧ P.ncard = 2}).Finite) :=
  rfl

/-- Characterization of `PaperLib.AperiodicOrder.HasFiniteLocalComplexity1D`. -/
@[grind =]
theorem hasFiniteLocalComplexity1D_iff {ω : Set ℝ} :
    HasFiniteLocalComplexity1D ω ↔
      IsLocallyFinite1D ω ∧
        (Quotient.mk patternEquivSetoid ''
          {P : Set ℝ | ∃ a b : ℝ, P = ω ∩ Set.Ioo a b ∧ P.ncard = 2}).Finite :=
  Iff.rfl

/-- Projection to `PaperLib.AperiodicOrder.IsLocallyFinite1D`. -/
theorem HasFiniteLocalComplexity1D.isLocallyFinite1D {ω : Set ℝ}
    (h : HasFiniteLocalComplexity1D ω) : IsLocallyFinite1D ω :=
  h.1

private lemma IsLocallyFinite1D.exists_pair_pattern_of_lt {ω : Set ℝ} (hω : IsLocallyFinite1D ω)
    {x y : ℝ} (hx : x ∈ ω) (hy : y ∈ ω) (hxy : x < y) :
    ∃ a b y' : ℝ, x < y' ∧ y' ≤ y ∧ ω ∩ Set.Ioo a b = {x, y'} := by
  have hfinR : (ω ∩ Set.Ioo x (y + 1)).Finite := hω x (y + 1)
  have hy_mem : y ∈ hfinR.toFinset := hfinR.mem_toFinset.mpr ⟨hy, hxy, by linarith⟩
  let y' : ℝ := hfinR.toFinset.min' ⟨y, hy_mem⟩
  have hy'_in : y' ∈ ω ∩ Set.Ioo x (y + 1) := hfinR.mem_toFinset.mp (Finset.min'_mem _ _)
  have hy'_le_y : y' ≤ y := Finset.min'_le _ _ hy_mem
  have hno_mid : ∀ z ∈ ω, ¬ (x < z ∧ z < y') := fun z hz ⟨hxz, hzy'⟩ ↦
    absurd (Finset.min'_le _ _ (hfinR.mem_toFinset.mpr ⟨hz, hxz, by linarith⟩))
      (not_le.mpr hzy')
  have hfinL : (ω ∩ Set.Ioo (x - 1) x).Finite := hω (x - 1) x
  let a : ℝ :=
    if hL : hfinL.toFinset.Nonempty then (hfinL.toFinset.max' hL + x) / 2 else x - 1
  have ha_lt : a < x := by
    dsimp [a]
    split_ifs with hL
    · linarith [(hfinL.mem_toFinset.mp (Finset.max'_mem _ hL)).2.2]
    · linarith
  have hno_left : ∀ z ∈ ω, ¬ (a < z ∧ z < x) := by
    intro z hz ⟨haz, hzx⟩
    dsimp [a] at haz
    split_ifs at haz with hL
    · have hmax_mem := hfinL.mem_toFinset.mp (Finset.max'_mem _ hL)
      linarith [Finset.le_max' _ _ (hfinL.mem_toFinset.mpr ⟨hz, by linarith [hmax_mem.2.1], hzx⟩)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      have hz_mem : z ∈ hfinL.toFinset := hfinL.mem_toFinset.mpr ⟨hz, haz, hzx⟩
      rw [hL] at hz_mem
      exact absurd hz_mem (Finset.notMem_empty z)
  have hfinU : (ω ∩ Set.Ioo y' (y' + 1)).Finite := hω y' (y' + 1)
  let b : ℝ :=
    if hU : hfinU.toFinset.Nonempty then (y' + hfinU.toFinset.min' hU) / 2 else y' + 1
  have hy'_lt_b : y' < b := by
    dsimp [b]
    split_ifs with hU
    · linarith [(hfinU.mem_toFinset.mp (Finset.min'_mem _ hU)).2.1]
    · linarith
  have hno_right : ∀ z ∈ ω, ¬ (y' < z ∧ z < b) := by
    intro z hz ⟨hy'z, hzb⟩
    dsimp [b] at hzb
    split_ifs at hzb with hU
    · have hmin_mem := hfinU.mem_toFinset.mp (Finset.min'_mem _ hU)
      linarith [Finset.min'_le _ _ (hfinU.mem_toFinset.mpr ⟨hz, hy'z, by linarith [hmin_mem.2.2]⟩)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      have hz_mem : z ∈ hfinU.toFinset := hfinU.mem_toFinset.mpr ⟨hz, hy'z, hzb⟩
      rw [hU] at hz_mem
      exact absurd hz_mem (Finset.notMem_empty z)
  refine ⟨a, b, y', hy'_in.2.1, hy'_le_y, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_Ioo, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hzω, haz, hzb⟩
    rcases lt_trichotomy z x with hzx | rfl | hxz
    · exact absurd ⟨haz, hzx⟩ (hno_left z hzω)
    · left; rfl
    · rcases lt_trichotomy z y' with hzy' | rfl | hy'z
      · exact absurd ⟨hxz, hzy'⟩ (hno_mid z hzω)
      · right; rfl
      · exact absurd ⟨hy'z, hzb⟩ (hno_right z hzω)
  · rintro (rfl | rfl)
    · exact ⟨hx, ha_lt, hy'_in.2.1.trans hy'_lt_b⟩
    · exact ⟨hy'_in.1, ha_lt.trans hy'_in.2.1, hy'_lt_b⟩

/-- Finite local complexity implies uniform discreteness (`Metric.IsSeparated r ω` for some
`r : ℝ≥0` with `0 < r`). -/
theorem HasFiniteLocalComplexity1D.exists_nnreal_isSeparated {ω : Set ℝ}
    (hω : HasFiniteLocalComplexity1D ω) :
    ∃ r : ℝ≥0, 0 < r ∧ Metric.IsSeparated (r : ℝ≥0∞) ω := by
  let S : Set (Set ℝ) := {P : Set ℝ | ∃ a b : ℝ, P = ω ∩ Set.Ioo a b ∧ P.ncard = 2}
  let Q : Set (Quotient patternEquivSetoid) := Quotient.mk patternEquivSetoid '' S
  have hQ_fin : Q.Finite := hω.2
  by_cases hQ_empty : Q = ∅
  · refine ⟨1, one_pos, ?_⟩
    intro x hx y hy hne
    exfalso
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · obtain ⟨a, b, y', hxy', _, heq⟩ := hω.1.exists_pair_pattern_of_lt hx hy hxy
      have hcard : (ω ∩ Set.Ioo a b).ncard = 2 := by rw [heq, Set.ncard_pair hxy'.ne]
      have hmem : Quotient.mk patternEquivSetoid (ω ∩ Set.Ioo a b) ∈ Q :=
        ⟨ω ∩ Set.Ioo a b, ⟨a, b, rfl, hcard⟩, rfl⟩
      rw [hQ_empty] at hmem
      exact hmem
    · obtain ⟨a, b, x', hyx', _, heq⟩ := hω.1.exists_pair_pattern_of_lt hy hx hyx
      have hcard : (ω ∩ Set.Ioo a b).ncard = 2 := by rw [heq, Set.ncard_pair hyx'.ne]
      have hmem : Quotient.mk patternEquivSetoid (ω ∩ Set.Ioo a b) ∈ Q :=
        ⟨ω ∩ Set.Ioo a b, ⟨a, b, rfl, hcard⟩, rfl⟩
      rw [hQ_empty] at hmem
      exact hmem
  · have hQ_ne : Q.Nonempty := Set.nonempty_iff_ne_empty.mpr hQ_empty
    have hrep : ∀ q ∈ Q, ∃ P ∈ S, Quotient.mk patternEquivSetoid P = q := by
      rintro q ⟨P, hP, rfl⟩
      exact ⟨P, hP, rfl⟩
    let diamClass : Q → ℝ := fun q ↦ Metric.diam (hrep q.1 q.2).choose
    have hdiam_pos : ∀ q : Q, 0 < diamClass q := by
      intro q
      have hP : (hrep q.1 q.2).choose ∈ S := (hrep q.1 q.2).choose_spec.1
      rcases hP with ⟨a, b, _, hcard⟩
      obtain ⟨u, v, huv, huv_eq⟩ := Set.ncard_eq_two.mp hcard
      have hdiam : Metric.diam (hrep q.1 q.2).choose = dist u v := by
        rw [huv_eq, Metric.diam_pair]
      dsimp only [diamClass]
      rw [hdiam]
      exact dist_pos.mpr huv
    let _ : Fintype Q := hQ_fin.fintype
    have : Nonempty Q := hQ_ne.to_subtype
    obtain ⟨q₀, _, hq₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset Q) diamClass
      Finset.univ_nonempty
    let r : ℝ := diamClass q₀ / 2
    have hr_pos : 0 < r := half_pos (hdiam_pos q₀)
    refine ⟨Real.toNNReal r, Real.toNNReal_pos.mpr hr_pos, ?_⟩
    have hr_coe : (Real.toNNReal r : ℝ) = r := Real.coe_toNNReal r hr_pos.le
    intro x hx y hy hne
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne), hr_coe]
    wlog hxy : x < y generalizing x y
    · rw [dist_comm]
      exact this hy hx hne.symm (lt_of_le_of_ne (not_lt.mp hxy) hne.symm)
    obtain ⟨a, b, y', hxy', hy'y, heq⟩ := hω.1.exists_pair_pattern_of_lt hx hy hxy
    have hcard : (ω ∩ Set.Ioo a b).ncard = 2 := by rw [heq, Set.ncard_pair hxy'.ne]
    let q : Q := ⟨Quotient.mk patternEquivSetoid (ω ∩ Set.Ioo a b),
      ⟨ω ∩ Set.Ioo a b, ⟨a, b, rfl, hcard⟩, rfl⟩⟩
    have hpeq : PatternEquiv (ω ∩ Set.Ioo a b) (hrep q.1 q.2).choose :=
      Quotient.exact (hrep q.1 q.2).choose_spec.2.symm
    have hdiam_eq : Metric.diam (ω ∩ Set.Ioo a b) = diamClass q := hpeq.diam_eq
    have hdiam_pair : Metric.diam (ω ∩ Set.Ioo a b) = y' - x := by
      rw [heq, Metric.diam_pair, dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy')]
    have hmin_le : diamClass q₀ ≤ y' - x := by
      rw [← hdiam_pair, hdiam_eq]
      exact hq₀_min q (Finset.mem_univ q)
    rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
    dsimp [r]
    linarith [hdiam_pos q₀]

/-- Finite local complexity implies uniform discreteness. -/
theorem HasFiniteLocalComplexity1D.uniformlyDiscrete {ω : Set ℝ}
    (hω : HasFiniteLocalComplexity1D ω) :
    ∃ r > 0, Metric.IsSeparated r ω := by
  obtain ⟨r, hr, hsep⟩ := hω.exists_nnreal_isSeparated
  exact ⟨r, ENNReal.coe_pos.mpr hr, hsep⟩

end LocalFinitenessAndFLC

/-! ### 3. Repetitivity, Linear Repetitivity, Quasi-Periodic Sets, and Quasicrystals -/

section RepetitivityAndQuasicrystals

/-- A nonempty subset `ω ⊆ ℝ` is *repetitive* (`IsRepetitive1D`) if for
every `R > 0`, there is a window length `M > 0` such that every open interval `(a, b)` of length at
least `M` contains a pattern of `ω` translation-equivalent to every pattern of diameter `≤ R`. -/
@[expose] def IsRepetitive1D (ω : Set ℝ) : Prop :=
  ω.Nonempty ∧
    ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧
      ∀ a b : ℝ, M ≤ b - a →
        ∀ c d : ℝ, Metric.diam (ω ∩ Set.Ioo c d) ≤ R →
          ∃ t a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧
            (· + t) '' (ω ∩ Set.Ioo c d) = ω ∩ Set.Ioo a' b'

/-- Definitional unfolding of `PaperLib.AperiodicOrder.IsRepetitive1D`. -/
theorem isRepetitive1D_def (ω : Set ℝ) :
    IsRepetitive1D ω =
      (ω.Nonempty ∧
        ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧
          ∀ a b : ℝ, M ≤ b - a →
            ∀ c d : ℝ, Metric.diam (ω ∩ Set.Ioo c d) ≤ R →
              ∃ t a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧
                (· + t) '' (ω ∩ Set.Ioo c d) = ω ∩ Set.Ioo a' b') :=
  rfl

/-- Characterization of `PaperLib.AperiodicOrder.IsRepetitive1D`. -/
@[grind =]
theorem isRepetitive1D_iff {ω : Set ℝ} :
    IsRepetitive1D ω ↔
      ω.Nonempty ∧
        ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧
          ∀ a b : ℝ, M ≤ b - a →
            ∀ c d : ℝ, Metric.diam (ω ∩ Set.Ioo c d) ≤ R →
              ∃ t a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧
                (· + t) '' (ω ∩ Set.Ioo c d) = ω ∩ Set.Ioo a' b' :=
  Iff.rfl

/-- Every repetitive set is nonempty. -/
theorem IsRepetitive1D.nonempty {ω : Set ℝ} (hω : IsRepetitive1D ω) : ω.Nonempty :=
  hω.1

/-- Every repetitive set is relatively dense: there exists `Rω > 0` such that
every open interval of length greater than `Rω` meets `ω`. -/
theorem IsRepetitive1D.relativelyDense {ω : Set ℝ} (hω : IsRepetitive1D ω) :
    ∃ Rω > 0, ∀ a b : ℝ, Rω < b - a → (ω ∩ Set.Ioo a b).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hω.1
  obtain ⟨M, hM, hrep⟩ := hω.2 1 zero_lt_one
  refine ⟨M, hM, fun a b hab ↦ ?_⟩
  have hdiam : Metric.diam (ω ∩ Set.Ioo (x₀ - 1 / 4) (x₀ + 1 / 4)) ≤ 1 := by
    have hsub : ω ∩ Set.Ioo (x₀ - 1 / 4) (x₀ + 1 / 4) ⊆ Set.Ioo (x₀ - 1 / 4) (x₀ + 1 / 4) :=
      inter_subset_right
    have hle := Metric.diam_mono hsub (Metric.isBounded_Ioo _ _)
    rw [Real.diam_Ioo (by linarith)] at hle
    linarith
  obtain ⟨t, a', b', ha', hb', heq⟩ :=
    hrep a b hab.le (x₀ - 1 / 4) (x₀ + 1 / 4) hdiam
  have hx₀_mem : x₀ ∈ ω ∩ Set.Ioo (x₀ - 1 / 4) (x₀ + 1 / 4) := ⟨hx₀, by linarith, by linarith⟩
  have ht_mem : x₀ + t ∈ ω ∩ Set.Ioo a' b' := heq ▸ mem_image_of_mem _ hx₀_mem
  exact ⟨x₀ + t, ht_mem.1, ha'.trans_lt ht_mem.2.1, ht_mem.2.2.trans_le hb'⟩

/-- Every repetitive set is unbounded above. -/
theorem IsRepetitive1D.exists_gt {ω : Set ℝ} (hω : IsRepetitive1D ω) (x : ℝ) :
    ∃ y ∈ ω, x < y := by
  obtain ⟨Rω, _hRω, hd⟩ := hω.relativelyDense
  obtain ⟨y, hyω, hy1, _⟩ := hd x (x + Rω + 1) (by linarith)
  exact ⟨y, hyω, hy1⟩

/-- Every repetitive set is unbounded below. -/
theorem IsRepetitive1D.exists_lt {ω : Set ℝ} (hω : IsRepetitive1D ω) (x : ℝ) :
    ∃ y ∈ ω, y < x := by
  obtain ⟨Rω, _hRω, hd⟩ := hω.relativelyDense
  obtain ⟨y, hyω, _, hy2⟩ := hd (x - Rω - 1) x (by linarith)
  exact ⟨y, hyω, hy2⟩

/-- Enlarging an open interval `(c, d)` by `Rω + 1` pins down a true interval translate inside
`(a, b)`: there exists `M > 0` such that whenever `M ≤ b - a`, some translate `(c + t, d + t)` lies
in `(a, b)` and satisfies `(· + t) '' (ω ∩ Set.Ioo c d) = ω ∩ Set.Ioo (c + t) (d + t)`. -/
theorem IsRepetitive1D.exists_translate_Ioo_eq {ω : Set ℝ} (hω : IsRepetitive1D ω)
    {c d : ℝ} (hcd : c < d) :
    ∃ M > 0, ∀ a b : ℝ, M ≤ b - a →
      ∃ t : ℝ, a ≤ c + t ∧ d + t ≤ b ∧
        (· + t) '' (ω ∩ Set.Ioo c d) = ω ∩ Set.Ioo (c + t) (d + t) := by
  obtain ⟨Rω, _hRω, hdense⟩ := hω.relativelyDense
  let c' : ℝ := c - (Rω + 1)
  let d' : ℝ := d + (Rω + 1)
  obtain ⟨pL, hpLω, hpL1, hpL2⟩ := hdense c' c (by dsimp [c']; linarith)
  obtain ⟨pR, hpRω, hpR1, hpR2⟩ := hdense d d' (by dsimp [d']; linarith)
  let R : ℝ := d' - c'
  have hR_pos : 0 < R := by dsimp [R, c', d']; linarith
  obtain ⟨M, hM, hrep⟩ := hω.2 R hR_pos
  refine ⟨M, hM, fun a b hab ↦ ?_⟩
  have hdiam : Metric.diam (ω ∩ Set.Ioo c' d') ≤ R := by
    have hle := Metric.diam_mono (inter_subset_right : ω ∩ Set.Ioo c' d' ⊆ Set.Ioo c' d')
      (Metric.isBounded_Ioo c' d')
    rwa [Real.diam_Ioo (by dsimp [c', d']; linarith)] at hle
  obtain ⟨t, a', b', ha', hb', heq⟩ := hrep a b hab c' d' hdiam
  have hpL_mem : pL + t ∈ ω ∩ Set.Ioo a' b' :=
    heq ▸ mem_image_of_mem _ ⟨hpLω, hpL1, by dsimp [d']; linarith⟩
  have hpR_mem : pR + t ∈ ω ∩ Set.Ioo a' b' :=
    heq ▸ mem_image_of_mem _ ⟨hpRω, by dsimp [c']; linarith, hpR2⟩
  have ha_le : a ≤ c + t := by linarith [hpL_mem.2.1]
  have hb_le : d + t ≤ b := by linarith [hpR_mem.2.2]
  refine ⟨t, ha_le, hb_le, ?_⟩
  ext x
  simp only [mem_image, mem_inter_iff, mem_Ioo]
  constructor
  · rintro ⟨y, ⟨hyω, hy1, hy2⟩, rfl⟩
    have hym : y + t ∈ ω ∩ Set.Ioo a' b' :=
      heq ▸ mem_image_of_mem _ ⟨hyω, by dsimp [c']; linarith, by dsimp [d']; linarith⟩
    exact ⟨hym.1, by linarith, by linarith⟩
  · rintro ⟨hxω, hx1, hx2⟩
    have hxa'b' : x ∈ ω ∩ Set.Ioo a' b' :=
      ⟨hxω, by linarith [hpL_mem.2.1], by linarith [hpR_mem.2.2]⟩
    rw [← heq] at hxa'b'
    rcases hxa'b' with ⟨y, ⟨hyω, _⟩, hyx⟩
    exact ⟨y, ⟨hyω, by linarith, by linarith⟩, hyx⟩

/-- A subset `ω ⊆ ℝ` is *linearly repetitive* (`IsLinearlyRepetitive1D`) if it is
nonempty and admits linear window constants `M(R) = A * R + B` (`A, B > 0`). -/
@[expose] def IsLinearlyRepetitive1D (ω : Set ℝ) : Prop :=
  ω.Nonempty ∧
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ R : ℝ, 0 < R →
        ∀ a b : ℝ, A * R + B ≤ b - a →
          ∀ c d : ℝ, Metric.diam (ω ∩ Set.Ioo c d) ≤ R →
            ∃ t a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧
              (· + t) '' (ω ∩ Set.Ioo c d) = ω ∩ Set.Ioo a' b'

/-- Definitional unfolding of `PaperLib.AperiodicOrder.IsLinearlyRepetitive1D`. -/
theorem isLinearlyRepetitive1D_def (ω : Set ℝ) :
    IsLinearlyRepetitive1D ω =
      (ω.Nonempty ∧
        ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
          ∀ R : ℝ, 0 < R →
            ∀ a b : ℝ, A * R + B ≤ b - a →
              ∀ c d : ℝ, Metric.diam (ω ∩ Set.Ioo c d) ≤ R →
                ∃ t a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧
                  (· + t) '' (ω ∩ Set.Ioo c d) = ω ∩ Set.Ioo a' b') :=
  rfl

/-- Characterization of `PaperLib.AperiodicOrder.IsLinearlyRepetitive1D`. -/
@[grind =]
theorem isLinearlyRepetitive1D_iff {ω : Set ℝ} :
    IsLinearlyRepetitive1D ω ↔
      ω.Nonempty ∧
        ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
          ∀ R : ℝ, 0 < R →
            ∀ a b : ℝ, A * R + B ≤ b - a →
              ∀ c d : ℝ, Metric.diam (ω ∩ Set.Ioo c d) ≤ R →
                ∃ t a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧
                  (· + t) '' (ω ∩ Set.Ioo c d) = ω ∩ Set.Ioo a' b' :=
  Iff.rfl

/-- Every linearly repetitive set is repetitive. -/
theorem IsLinearlyRepetitive1D.isRepetitive1D {ω : Set ℝ} (hω : IsLinearlyRepetitive1D ω) :
    IsRepetitive1D ω := by
  refine ⟨hω.1, fun R hR ↦ ?_⟩
  rcases hω.2 with ⟨A, B, hA, hB, hlin⟩
  exact ⟨A * R + B, by positivity, hlin R hR⟩

/-- A subset `ω ⊆ ℝ` is *quasi-periodic* (`IsQuasiPeriodic1D`) if it has finite
local complexity and is repetitive. -/
@[expose] def IsQuasiPeriodic1D (ω : Set ℝ) : Prop :=
  HasFiniteLocalComplexity1D ω ∧ IsRepetitive1D ω

/-- Definitional unfolding of `PaperLib.AperiodicOrder.IsQuasiPeriodic1D`. -/
theorem isQuasiPeriodic1D_def (ω : Set ℝ) :
    IsQuasiPeriodic1D ω = (HasFiniteLocalComplexity1D ω ∧ IsRepetitive1D ω) :=
  rfl

/-- Characterization of `PaperLib.AperiodicOrder.IsQuasiPeriodic1D`. -/
@[grind =]
theorem isQuasiPeriodic1D_iff {ω : Set ℝ} :
    IsQuasiPeriodic1D ω ↔ HasFiniteLocalComplexity1D ω ∧ IsRepetitive1D ω :=
  Iff.rfl

/-- Projection from `IsQuasiPeriodic1D` to `HasFiniteLocalComplexity1D`. -/
theorem IsQuasiPeriodic1D.hasFiniteLocalComplexity1D {ω : Set ℝ} (h : IsQuasiPeriodic1D ω) :
    HasFiniteLocalComplexity1D ω :=
  h.1

/-- Projection from `IsQuasiPeriodic1D` to `IsRepetitive1D`. -/
theorem IsQuasiPeriodic1D.isRepetitive1D {ω : Set ℝ} (h : IsQuasiPeriodic1D ω) :
    IsRepetitive1D ω :=
  h.2

/-- Projection from `IsQuasiPeriodic1D` to `IsLocallyFinite1D`. -/
theorem IsQuasiPeriodic1D.isLocallyFinite1D {ω : Set ℝ} (h : IsQuasiPeriodic1D ω) :
    IsLocallyFinite1D ω :=
  h.1.1

/-- Every 1D quasi-periodic set determines a canonical `Delone.DeloneSet ℝ`. -/
noncomputable def IsQuasiPeriodic1D.toDeloneSet {ω : Set ℝ} (hω : IsQuasiPeriodic1D ω) :
    Delone.DeloneSet ℝ :=
  let r := (hω.1.exists_nnreal_isSeparated).choose
  let hr := (hω.1.exists_nnreal_isSeparated).choose_spec
  let Rω := (hω.2.relativelyDense).choose
  let hRω := (hω.2.relativelyDense).choose_spec
  let cov : ℝ≥0 := Real.toNNReal (Rω + 1)
  have hcov_pos : 0 < cov := Real.toNNReal_pos.mpr (by linarith [hRω.1])
  have hcov_coe : (cov : ℝ) = Rω + 1 := Real.coe_toNNReal _ (by linarith [hRω.1])
  { carrier := ω
    packingRadius := r
    packingRadius_pos := hr.1
    isSeparated_packingRadius := hr.2
    coveringRadius := cov
    coveringRadius_pos := hcov_pos
    isCover_coveringRadius := by
      intro x _
      obtain ⟨y, hyω, hy1, hy2⟩ :=
        hRω.2 (x - (Rω + 1)) (x + (Rω + 1)) (by linarith [hRω.1])
      refine ⟨y, hyω, ?_⟩
      change edist x y ≤ (cov : ℝ≥0∞)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg cov), hcov_coe, Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩ }

/-- The underlying carrier of `IsQuasiPeriodic1D.toDeloneSet` is `ω`. -/
@[simp]
theorem IsQuasiPeriodic1D.toDeloneSet_carrier {ω : Set ℝ} (hω : IsQuasiPeriodic1D ω) :
    hω.toDeloneSet.carrier = ω := by
  rfl

/-- Membership in `IsQuasiPeriodic1D.toDeloneSet` coincides with membership in `ω`. -/
@[simp]
theorem IsQuasiPeriodic1D.mem_toDeloneSet_iff {ω : Set ℝ} (hω : IsQuasiPeriodic1D ω) {x : ℝ} :
    x ∈ hω.toDeloneSet ↔ x ∈ ω := by
  rfl

/-- The number `N_P(I)` of patterns of `ω` contained in `Set.Ioo a b` equivalent to `P`. -/
@[expose] noncomputable def patternCount (ω P : Set ℝ) (a b : ℝ) : ℕ :=
  {Q : Set ℝ | Q ⊆ Set.Ioo a b ∧ PatternEquiv P Q ∧ ∃ a' b' : ℝ, Q = ω ∩ Set.Ioo a' b'}.ncard

/-- Definitional unfolding of `PaperLib.AperiodicOrder.patternCount`. -/
theorem patternCount_def (ω P : Set ℝ) (a b : ℝ) :
    patternCount ω P a b =
      {Q : Set ℝ |
        Q ⊆ Set.Ioo a b ∧ PatternEquiv P Q ∧ ∃ a' b' : ℝ, Q = ω ∩ Set.Ioo a' b'}.ncard :=
  rfl

/-- A subset `ω ⊆ ℝ` is a *quasicrystal* (`IsQuasicrystal1D`) if it is
quasi-periodic and satisfies uniform pattern distribution: every nonempty pattern `P` of `ω` has a
strictly positive density `ν > 0` obtained as the limit of
`patternCount ω P (a k) (b k) / (b k - a k)` along every nested sequence of bounded open intervals
with unbounded lengths. -/
@[expose] def IsQuasicrystal1D (ω : Set ℝ) : Prop :=
  IsQuasiPeriodic1D ω ∧
    ∀ P : Set ℝ, (∃ c d : ℝ, P = ω ∩ Set.Ioo c d) → P.Nonempty →
      ∃ ν > 0, ∀ a b : ℕ → ℝ,
        (∀ k : ℕ, a k < b k) →
        (∀ k : ℕ, Set.Ioo (a k) (b k) ⊆ Set.Ioo (a (k + 1)) (b (k + 1))) →
        (¬ BddAbove (Set.range fun k : ℕ ↦ b k - a k)) →
        Tendsto (fun k : ℕ ↦ (patternCount ω P (a k) (b k) : ℝ) / (b k - a k))
          atTop (𝓝 ν)

/-- Definitional unfolding of `PaperLib.AperiodicOrder.IsQuasicrystal1D`. -/
theorem isQuasicrystal1D_def (ω : Set ℝ) :
    IsQuasicrystal1D ω =
      (IsQuasiPeriodic1D ω ∧
        ∀ P : Set ℝ, (∃ c d : ℝ, P = ω ∩ Set.Ioo c d) → P.Nonempty →
          ∃ ν > 0, ∀ a b : ℕ → ℝ,
            (∀ k : ℕ, a k < b k) →
            (∀ k : ℕ, Set.Ioo (a k) (b k) ⊆ Set.Ioo (a (k + 1)) (b (k + 1))) →
            (¬ BddAbove (Set.range fun k : ℕ ↦ b k - a k)) →
            Tendsto (fun k : ℕ ↦ (patternCount ω P (a k) (b k) : ℝ) / (b k - a k))
              atTop (𝓝 ν)) :=
  rfl

/-- Characterization of `PaperLib.AperiodicOrder.IsQuasicrystal1D`. -/
@[grind =]
theorem isQuasicrystal1D_iff {ω : Set ℝ} :
    IsQuasicrystal1D ω ↔
      IsQuasiPeriodic1D ω ∧
        ∀ P : Set ℝ, (∃ c d : ℝ, P = ω ∩ Set.Ioo c d) → P.Nonempty →
          ∃ ν > 0, ∀ a b : ℕ → ℝ,
            (∀ k : ℕ, a k < b k) →
            (∀ k : ℕ, Set.Ioo (a k) (b k) ⊆ Set.Ioo (a (k + 1)) (b (k + 1))) →
            (¬ BddAbove (Set.range fun k : ℕ ↦ b k - a k)) →
            Tendsto (fun k : ℕ ↦ (patternCount ω P (a k) (b k) : ℝ) / (b k - a k))
              atTop (𝓝 ν) :=
  Iff.rfl

/-- Every quasicrystal is quasi-periodic. -/
theorem IsQuasicrystal1D.isQuasiPeriodic1D {ω : Set ℝ} (h : IsQuasicrystal1D ω) :
    IsQuasiPeriodic1D ω :=
  h.1

end RepetitivityAndQuasicrystals

/-! ### 4. Pattern-Equivariant Interactions -/

section PatternEquivariant

/-- An interaction `E : ℝ → ℝ → ℝ` is *pattern equivariant* with respect to `ω : Set ℝ`
if there exists `ς₀ > 0` such that
whenever a pattern `P = ω ∩ Set.Ioo a b` of diameter `> 2 * ς₀` has translate `(· + t) '' P` also
a pattern of `ω`, we have `E (x + t) (y + t) = E x y` for all
`x, y ∈ [sInf P + ς₀, sSup P - ς₀]`. -/
@[expose] def IsPatternEquivariant (ω : Set ℝ) (E : ℝ → ℝ → ℝ) : Prop :=
  ∃ ς₀ : ℝ, 0 < ς₀ ∧
    ∀ a b : ℝ, 2 * ς₀ < Metric.diam (ω ∩ Set.Ioo a b) →
      ∀ t a' b' : ℝ, (· + t) '' (ω ∩ Set.Ioo a b) = ω ∩ Set.Ioo a' b' →
        ∀ x ∈ Set.Icc (sInf (ω ∩ Set.Ioo a b) + ς₀) (sSup (ω ∩ Set.Ioo a b) - ς₀),
          ∀ y ∈ Set.Icc (sInf (ω ∩ Set.Ioo a b) + ς₀) (sSup (ω ∩ Set.Ioo a b) - ς₀),
            E (x + t) (y + t) = E x y

/-- Definitional unfolding of `PaperLib.AperiodicOrder.IsPatternEquivariant`. -/
theorem isPatternEquivariant_def (ω : Set ℝ) (E : ℝ → ℝ → ℝ) :
    IsPatternEquivariant ω E =
      (∃ ς₀ : ℝ, 0 < ς₀ ∧
        ∀ a b : ℝ, 2 * ς₀ < Metric.diam (ω ∩ Set.Ioo a b) →
          ∀ t a' b' : ℝ, (· + t) '' (ω ∩ Set.Ioo a b) = ω ∩ Set.Ioo a' b' →
            ∀ x ∈ Set.Icc (sInf (ω ∩ Set.Ioo a b) + ς₀) (sSup (ω ∩ Set.Ioo a b) - ς₀),
              ∀ y ∈ Set.Icc (sInf (ω ∩ Set.Ioo a b) + ς₀) (sSup (ω ∩ Set.Ioo a b) - ς₀),
                E (x + t) (y + t) = E x y) :=
  rfl

/-- Characterization of `PaperLib.AperiodicOrder.IsPatternEquivariant`. -/
@[grind =]
theorem isPatternEquivariant_iff {ω : Set ℝ} {E : ℝ → ℝ → ℝ} :
    IsPatternEquivariant ω E ↔
      ∃ ς₀ : ℝ, 0 < ς₀ ∧
        ∀ a b : ℝ, 2 * ς₀ < Metric.diam (ω ∩ Set.Ioo a b) →
          ∀ t a' b' : ℝ, (· + t) '' (ω ∩ Set.Ioo a b) = ω ∩ Set.Ioo a' b' →
            ∀ x ∈ Set.Icc (sInf (ω ∩ Set.Ioo a b) + ς₀) (sSup (ω ∩ Set.Ioo a b) - ς₀),
              ∀ y ∈ Set.Icc (sInf (ω ∩ Set.Ioo a b) + ς₀) (sSup (ω ∩ Set.Ioo a b) - ς₀),
                E (x + t) (y + t) = E x y :=
  Iff.rfl

/-- Every constant interaction is pattern equivariant with respect to every `ω`. -/
theorem isPatternEquivariant_const (ω : Set ℝ) (c : ℝ) :
    IsPatternEquivariant ω (fun _ _ ↦ c) :=
  ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl⟩

/-- Every translation-invariant interaction `E (x + t) (y + t) = E x y` is pattern equivariant
with respect to every `ω`. -/
theorem isPatternEquivariant_of_add_right (ω : Set ℝ) {E : ℝ → ℝ → ℝ}
    (h : ∀ x y t : ℝ, E (x + t) (y + t) = E x y) :
    IsPatternEquivariant ω E :=
  ⟨1, one_pos, fun _ _ _ t _ _ _ x _ y _ ↦ h x y t⟩

/-- Pattern equivariance is preserved under pointwise addition. -/
theorem IsPatternEquivariant.add {ω : Set ℝ} {E₁ E₂ : ℝ → ℝ → ℝ}
    (h₁ : IsPatternEquivariant ω E₁) (h₂ : IsPatternEquivariant ω E₂) :
    IsPatternEquivariant ω (fun x y ↦ E₁ x y + E₂ x y) := by
  rcases h₁ with ⟨ς₁, hς₁, hE₁⟩
  rcases h₂ with ⟨ς₂, _hς₂, hE₂⟩
  refine ⟨max ς₁ ς₂, lt_max_of_lt_left hς₁, fun a b hdiam t a' b' heq x hx y hy ↦ ?_⟩
  have hx₁ : x ∈ Set.Icc (sInf (ω ∩ Set.Ioo a b) + ς₁) (sSup (ω ∩ Set.Ioo a b) - ς₁) :=
    ⟨by linarith [hx.1, le_max_left ς₁ ς₂], by linarith [hx.2, le_max_left ς₁ ς₂]⟩
  have hy₁ : y ∈ Set.Icc (sInf (ω ∩ Set.Ioo a b) + ς₁) (sSup (ω ∩ Set.Ioo a b) - ς₁) :=
    ⟨by linarith [hy.1, le_max_left ς₁ ς₂], by linarith [hy.2, le_max_left ς₁ ς₂]⟩
  have hx₂ : x ∈ Set.Icc (sInf (ω ∩ Set.Ioo a b) + ς₂) (sSup (ω ∩ Set.Ioo a b) - ς₂) :=
    ⟨by linarith [hx.1, le_max_right ς₁ ς₂], by linarith [hx.2, le_max_right ς₁ ς₂]⟩
  have hy₂ : y ∈ Set.Icc (sInf (ω ∩ Set.Ioo a b) + ς₂) (sSup (ω ∩ Set.Ioo a b) - ς₂) :=
    ⟨by linarith [hy.1, le_max_right ς₁ ς₂], by linarith [hy.2, le_max_right ς₁ ς₂]⟩
  dsimp only
  rw [hE₁ a b (by linarith [le_max_left ς₁ ς₂]) t a' b' heq x hx₁ y hy₁,
    hE₂ a b (by linarith [le_max_right ς₁ ς₂]) t a' b' heq x hx₂ y hy₂]

/-- Pattern equivariance is preserved under negation. -/
theorem IsPatternEquivariant.neg {ω : Set ℝ} {E : ℝ → ℝ → ℝ}
    (h : IsPatternEquivariant ω E) :
    IsPatternEquivariant ω (fun x y ↦ -E x y) := by
  rcases h with ⟨ς₀, hς₀, hE⟩
  exact ⟨ς₀, hς₀, fun a b hd t a' b' heq x hx y hy ↦
    congrArg Neg.neg (hE a b hd t a' b' heq x hx y hy)⟩

/-- Pattern equivariance is preserved under scalar multiplication. -/
theorem IsPatternEquivariant.smul {ω : Set ℝ} {E : ℝ → ℝ → ℝ} (c : ℝ)
    (h : IsPatternEquivariant ω E) :
    IsPatternEquivariant ω (fun x y ↦ c * E x y) := by
  rcases h with ⟨ς₀, hς₀, hE⟩
  exact ⟨ς₀, hς₀, fun a b hd t a' b' heq x hx y hy ↦
    congrArg (c * ·) (hE a b hd t a' b' heq x hx y hy)⟩

/-- Pattern equivariance is preserved under pointwise subtraction. -/
theorem IsPatternEquivariant.sub {ω : Set ℝ} {E₁ E₂ : ℝ → ℝ → ℝ}
    (h₁ : IsPatternEquivariant ω E₁) (h₂ : IsPatternEquivariant ω E₂) :
    IsPatternEquivariant ω (fun x y ↦ E₁ x y - E₂ x y) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Pattern equivariance is preserved under spatial reflection `(x, y) ↦ E (-x) (-y)` with respect
to `Neg.neg '' ω`. -/
theorem IsPatternEquivariant.reflect {ω : Set ℝ} {E : ℝ → ℝ → ℝ}
    (h : IsPatternEquivariant ω E) :
    IsPatternEquivariant (Neg.neg '' ω) (fun x y ↦ E (-x) (-y)) := by
  rcases h with ⟨ς₀, hς₀, hE⟩
  refine ⟨ς₀, hς₀, fun a b hdiam t a' b' heq x hx y hy ↦ ?_⟩
  let Q := (Neg.neg '' ω) ∩ Set.Ioo a b
  let P := ω ∩ Set.Ioo (-b) (-a)
  have hPQ : Neg.neg '' Q = P := by
    ext u
    simp only [Q, P, mem_image, mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨z, ⟨⟨w, hwω, hzw⟩, hza, hzb⟩, rfl⟩
      have hw : w = -z := by linarith
      exact ⟨by rwa [← hw], by linarith, by linarith⟩
    · rintro ⟨huω, hub, hua⟩
      exact ⟨-u, ⟨⟨u, huω, rfl⟩, by linarith, by linarith⟩, neg_neg u⟩
  have hP_diam : Metric.diam P = Metric.diam Q := by
    rw [← hPQ]
    have hiso : Isometry (Neg.neg : ℝ → ℝ) :=
      Isometry.of_dist_eq fun u v ↦ by
        rw [Real.dist_eq, Real.dist_eq, show -u - -v = -(u - v) by ring, abs_neg]
    exact hiso.diam_image Q
  have hsInf_P : sInf P = -sSup Q := by
    rw [← hPQ, Set.image_neg_eq_neg, Real.sInf_neg]
  have hsSup_P : sSup P = -sInf Q := by
    rw [← hPQ, Set.image_neg_eq_neg, Real.sSup_neg]
  have heq' : (· + (-t)) '' P = ω ∩ Set.Ioo (-b') (-a') := by
    ext u
    simp only [mem_image, mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨v, hvP, rfl⟩
      have hneg_v : -v ∈ Q := by
        rw [← hPQ] at hvP
        rcases hvP with ⟨z, hz, hzv⟩
        rwa [← hzv, neg_neg]
      have htrans : -v + t ∈ (Neg.neg '' ω) ∩ Set.Ioo a' b' := heq ▸ mem_image_of_mem _ hneg_v
      rcases htrans.1 with ⟨w, hwω, hwt⟩
      have hw : w = v + (-t) := by linarith
      exact ⟨by rwa [← hw], by linarith [htrans.2.2], by linarith [htrans.2.1]⟩
    · rintro ⟨huω, hub', hua'⟩
      have hneg_u : -u ∈ (Neg.neg '' ω) ∩ Set.Ioo a' b' :=
        ⟨⟨u, huω, rfl⟩, by linarith, by linarith⟩
      rw [← heq] at hneg_u
      rcases hneg_u with ⟨z, hzQ, hzt⟩
      have hzP : -z ∈ P := hPQ ▸ mem_image_of_mem _ hzQ
      exact ⟨-z, hzP, by linarith⟩
  have hxP : -x ∈ Set.Icc (sInf P + ς₀) (sSup P - ς₀) := by
    rw [hsInf_P, hsSup_P]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hyP : -y ∈ Set.Icc (sInf P + ς₀) (sSup P - ς₀) := by
    rw [hsInf_P, hsSup_P]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hdiamP : 2 * ς₀ < Metric.diam P := by simpa [Q, hP_diam] using hdiam
  have hres := hE (-b) (-a) hdiamP (-t) (-b') (-a') heq' (-x) hxP (-y) hyP
  simpa only [neg_add, ← sub_eq_add_neg] using hres

end PatternEquivariant

/-! ### 5. Separation Witnesses -/

section Witnesses

/-- Positive witness for `HasFiniteLocalComplexity1D` on `{0}`. -/
theorem hasFiniteLocalComplexity1D_singleton_zero :
    HasFiniteLocalComplexity1D ({(0 : ℝ)} : Set ℝ) := by
  refine ⟨fun a b ↦ (Set.finite_singleton 0).subset inter_subset_left, ?_⟩
  refine (Set.finite_empty).subset ?_
  rintro _ ⟨P, ⟨a, b, rfl, hcard⟩, rfl⟩
  have hle : ({(0 : ℝ)} ∩ Set.Ioo a b).ncard ≤ ({(0 : ℝ)} : Set ℝ).ncard :=
    Set.ncard_le_ncard inter_subset_left (Set.finite_singleton 0)
  rw [Set.ncard_singleton] at hle
  omega

/-- Negative witness for `IsRepetitive1D`: `{0}` is not repetitive. -/
theorem not_isRepetitive1D_singleton_zero :
    ¬ IsRepetitive1D ({(0 : ℝ)} : Set ℝ) := by
  intro hrep
  obtain ⟨y, hy, hgt⟩ := hrep.exists_gt 0
  rw [mem_singleton_iff] at hy
  linarith

/-- Locally finite set `{2n | n ∈ ℕ} ∪ {2n + 1/(n + 2) | n ∈ ℕ}` with shrinking gaps. -/
@[expose] noncomputable def shrinkingPairSet : Set ℝ :=
  (Set.range fun n : ℕ ↦ (2 * n : ℝ)) ∪
    (Set.range fun n : ℕ ↦ (2 * n : ℝ) + 1 / ((n : ℝ) + 2))

/-- `PaperLib.AperiodicOrder.shrinkingPairSet` is locally finite. -/
theorem isLocallyFinite1D_shrinkingPairSet :
    IsLocallyFinite1D shrinkingPairSet := by
  intro a b
  obtain ⟨N, hN⟩ := exists_nat_gt (max b 0)
  have hsub : shrinkingPairSet ∩ Set.Ioo a b ⊆
      ((fun n : ℕ ↦ (2 * n : ℝ)) '' (Finset.range N : Set ℕ)) ∪
        ((fun n : ℕ ↦ (2 * n : ℝ) + 1 / ((n : ℝ) + 2)) '' (Finset.range N : Set ℕ)) := by
    rintro x ⟨hxS, _, hxb⟩
    have hbN : b < (N : ℝ) := (le_max_left b 0).trans_lt hN
    rcases hxS with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · left
      refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
      have h1 : (n : ℝ) < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact Nat.cast_lt.mp h1
    · right
      refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h1 : (n : ℝ) < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact Nat.cast_lt.mp h1
  exact (((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).subset hsub

/-- Negative witness for `HasFiniteLocalComplexity1D`: `shrinkingPairSet` is locally finite but
fails finite local complexity because it is not uniformly discrete. -/
theorem not_hasFiniteLocalComplexity1D_shrinkingPairSet :
    ¬ HasFiniteLocalComplexity1D shrinkingPairSet := by
  intro hflc
  obtain ⟨r, hr_pos, hsep⟩ := hflc.exists_nnreal_isSeparated
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r : ℝ))
  have hrR : 0 < (r : ℝ) := hr_pos
  let x : ℝ := 2 * (n : ℝ)
  let y : ℝ := 2 * (n : ℝ) + 1 / ((n : ℝ) + 2)
  have hx : x ∈ shrinkingPairSet := Or.inl ⟨n, rfl⟩
  have hy : y ∈ shrinkingPairSet := Or.inr ⟨n, rfl⟩
  have hne : x ≠ y := by
    dsimp [x, y]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hlt : (r : ℝ≥0∞) < edist x y := hsep hx hy hne
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)] at hlt
  have hdist : dist x y = 1 / ((n : ℝ) + 2) := by
    rw [dist_comm, Real.dist_eq]
    dsimp [x, y]
    rw [show 2 * (n : ℝ) + 1 / ((n : ℝ) + 2) - 2 * (n : ℝ) = 1 / ((n : ℝ) + 2) by ring,
      abs_of_pos (by positivity)]
  rw [hdist] at hlt
  have hn2 : 1 / (r : ℝ) < (n : ℝ) + 2 := by linarith
  have hle : 1 / ((n : ℝ) + 2) < (r : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hrR).mp hn2
    linarith
  linarith

/-- Positive non-translation-invariant witness for `IsPatternEquivariant`:
`E(x, y) = Int.fract x` is pattern equivariant with respect to `ℤ`, while not globally
translation-invariant. -/
theorem isPatternEquivariant_fract_int :
    IsPatternEquivariant (Set.range (Int.cast : ℤ → ℝ)) (fun x _ ↦ Int.fract x) ∧
      ¬ (∀ x t : ℝ, Int.fract (x + t) = Int.fract x) := by
  refine ⟨⟨1, one_pos, fun a b hdiam t a' b' heq x _ _ _ ↦ ?_⟩, ?_⟩
  · have hne : (Set.range (Int.cast : ℤ → ℝ) ∩ Set.Ioo a b).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Metric.diam_empty] at hdiam
      linarith
    obtain ⟨_, ⟨n, rfl⟩, hzab⟩ := hne
    have hmem : (n : ℝ) + t ∈ Set.range (Int.cast : ℤ → ℝ) ∩ Set.Ioo a' b' :=
      heq ▸ mem_image_of_mem _ ⟨⟨n, rfl⟩, hzab⟩
    rcases hmem.1 with ⟨m, hm⟩
    have ht_int : t = ((m - n : ℤ) : ℝ) := by push_cast; linarith
    dsimp only
    rw [ht_int, Int.fract_add_intCast]
  · intro hall
    have h := hall 0 (1 / 2)
    rw [zero_add, Int.fract_zero] at h
    have _hf : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
      Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
    linarith

/-- Negative witness for `IsPatternEquivariant`: `(x, y) ↦ x` is not pattern equivariant with
respect to `ℤ`. -/
theorem not_isPatternEquivariant_fst_int :
    ¬ IsPatternEquivariant (Set.range (Int.cast : ℤ → ℝ)) (fun x _ ↦ x) := by
  rintro ⟨ς₀, hς₀, hE⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ς₀ + 2)
  let a : ℝ := -1 / 2
  let b : ℝ := (N : ℝ) + 1 / 2
  let P := Set.range (Int.cast : ℤ → ℝ) ∩ Set.Ioo a b
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h0_mem : (0 : ℝ) ∈ P :=
    ⟨⟨0, Int.cast_zero⟩, by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hN_mem : (N : ℝ) ∈ P :=
    ⟨⟨(N : ℤ), Int.cast_natCast N⟩, by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hbdd : Bornology.IsBounded P := (Metric.isBounded_Ioo a b).subset inter_subset_right
  have hdiam_ge : (N : ℝ) ≤ Metric.diam P := by
    have hd := Metric.dist_le_diam_of_mem hbdd hN_mem h0_mem
    simpa [Real.dist_eq, abs_of_nonneg hN_nn] using hd
  have hdiam_gt : 2 * ς₀ < Metric.diam P := by linarith
  have heq : (· + (1 : ℝ)) '' P = Set.range (Int.cast : ℤ → ℝ) ∩ Set.Ioo (a + 1) (b + 1) := by
    ext z
    simp only [P, mem_image, mem_inter_iff, mem_range, mem_Ioo]
    constructor
    · rintro ⟨w, ⟨⟨k, rfl⟩, hwa, hwb⟩, rfl⟩
      exact ⟨⟨k + 1, by push_cast; ring⟩, by linarith, by linarith⟩
    · rintro ⟨⟨k, rfl⟩, hka, hkb⟩
      exact ⟨((k - 1 : ℤ) : ℝ), ⟨⟨k - 1, rfl⟩, by push_cast; linarith, by push_cast; linarith⟩,
        by push_cast; ring⟩
  have hsInf_le : sInf P ≤ 0 := csInf_le ⟨a, fun _ hz ↦ hz.2.1.le⟩ h0_mem
  have hsSup_ge : (N : ℝ) ≤ sSup P := le_csSup ⟨b, fun _ hz ↦ hz.2.2.le⟩ hN_mem
  have hx_mem : ς₀ ∈ Set.Icc (sInf P + ς₀) (sSup P - ς₀) := ⟨by linarith, by linarith⟩
  have hcontra := hE a b hdiam_gt 1 (a + 1) (b + 1) heq ς₀ hx_mem ς₀ hx_mem
  linarith

end Witnesses

end PaperLib.AperiodicOrder
