/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Discrete.OrientedMatroidZaslavsky.ZaslavskyRegion

import PaperLib.Geometry.HyperplaneArrangement.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zaslavsky's Region-Counting Theorem and Concrete Witnesses

Deletion–restriction for relatively bounded regions, Zaslavsky's characteristic-polynomial region
and bounded-region formulas, and concrete sharpness witnesses in `Fin 2 → ℝ`, proved under
standard Lean axioms:

- **Base cases**: `arrangementRegionCount_empty` and `arrangementRelBoundedRegionCount_empty`.
- **Rank and relatively bounded deletion–restriction**: `arrangementRank_restrictAffine_add_one`,
  `arrangementRank_erase_eq_of_le`, `arrangementRank_eq_erase_add_one_of_not_le`,
  `arrangementRank_restrictAffine_eq_erase_of_not_le`,
  `arrangementRelBoundedRegionCount_eq_zero_of_not_le`,
  `arrangementRelBoundedRegionCount_erase_eq_restrict_of_not_le`, and
  `arrangementRelBoundedRegionCount_eq_add`.
- **Zaslavsky's theorem**: `arrangementRegionCount_eq_eval_neg_one`,
  `arrangementRelBoundedRegionCount_eq_eval_one`,
  `arrangementBoundedRegionCount_eq_eval_one_of_isEssential`, and
  `zaslavsky_arrangementRegionCount_charPoly`.
- **Concrete witnesses**: essential triangle arrangement (`r = 7`, `b = 1`) and non-essential
  parallel lines (`r = 3`, `b = 0`, `b_rel = 1`) in `Fin 2 → ℝ`.
-/

public section

namespace Combinatorics.ZaslavskyWhitneyEdmonds

open HyperplaneArrangement
open Module (finrank)
open Filter
open scoped Topology

/-! ### 1. Base cases (`∅`) and boundedness transport helpers -/

section BaseCases

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The empty arrangement on a real normed space has exactly `1` region. -/
theorem arrangementRegionCount_empty :
    arrangementRegionCount (∅ : Finset (AffineHyperplane ℝ V)) = 1 := by
  have hpre : IsPreconnected (Set.univ : Set ↥(arrangementComplement
      (∅ : Finset (AffineHyperplane ℝ V)))) := by
    have himg : Subtype.val ''
        (Set.univ : Set ↥(arrangementComplement (∅ : Finset (AffineHyperplane ℝ V)))) =
        (Set.univ : Set V) := by ext x; simp [arrangementComplement_empty]
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
      (himg ▸ (convex_univ : Convex ℝ (Set.univ : Set V)).isPreconnected)
  have _ : PreconnectedSpace ↥(arrangementComplement (∅ : Finset (AffineHyperplane ℝ V))) :=
    preconnectedSpace_iff_univ.mpr hpre
  have hsub : Subsingleton (ArrangementRegion (∅ : Finset (AffineHyperplane ℝ V))) := by
    refine ⟨fun R₁ R₂ ↦ ?_⟩
    obtain ⟨x₁, rfl⟩ := ConnectedComponents.surjective_coe R₁
    obtain ⟨x₂, rfl⟩ := ConnectedComponents.surjective_coe R₂
    rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ]
    exact trivial
  rw [arrangementRegionCount_def]
  exact Nat.card_unique

/-- The empty arrangement on a real normed space has exactly `1` relatively bounded region. -/
theorem arrangementRelBoundedRegionCount_empty :
    arrangementRelBoundedRegionCount (∅ : Finset (AffineHyperplane ℝ V)) = 1 := by
  rw [arrangementRelBoundedRegionCount_def]
  have hsub : Subsingleton (V ⧸ arrangementLineality (∅ : Finset (AffineHyperplane ℝ V))) := by
    rw [arrangementLineality_empty]
    exact ⟨fun a b ↦ Quotient.inductionOn₂' a b fun _ _ ↦ (Submodule.Quotient.eq _).mpr trivial⟩
  have hbd : ∀ R : ArrangementRegion (∅ : Finset (AffineHyperplane ℝ V)),
      Bornology.IsBounded
        ((arrangementLineality (∅ : Finset (AffineHyperplane ℝ V))).mkQ ''
          regionSet (∅ : Finset (AffineHyperplane ℝ V)) R) := fun _ ↦ by
    rw [Metric.isBounded_iff]
    refine ⟨0, fun x _ y _ ↦ ?_⟩
    rw [Subsingleton.elim x y, dist_self]
  let e := Equiv.subtypeUnivEquiv hbd
  rw [Nat.card_congr e, ← arrangementRegionCount_def]
  exact arrangementRegionCount_empty

end BaseCases

section BoundedHelpers

private lemma isBounded_iff_norm_le {W : Type*} [SeminormedAddCommGroup W] {s : Set W} :
    Bornology.IsBounded s ↔ ∃ C : ℝ, ∀ x ∈ s, ‖x‖ ≤ C := by
  rw [Metric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    by_cases hne : s.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨C + ‖x₀‖, fun x hx ↦ ?_⟩
      have hd := hC hx hx₀
      rw [dist_eq_norm] at hd
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ C + ‖x₀‖ := by linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, fun _ h ↦ h.elim⟩
  · rintro ⟨C, hC⟩
    refine ⟨C + C, fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ C + C := add_le_add (hC x hx) (hC y hy)

private lemma isBounded_translate_sub {W : Type*} [SeminormedAddCommGroup W] (s : Set W) (c : W) :
    Bornology.IsBounded ((fun x ↦ x - c) '' s) ↔ Bornology.IsBounded s := by
  rw [Metric.isBounded_iff, Metric.isBounded_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x hx y hy ↦ ?_⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun _ ⟨x, hx, hx'⟩ _ ⟨y, hy, hy'⟩ ↦ ?_⟩⟩
  · simpa [dist_sub_right] using hC ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  · subst hx' hy'; simpa [dist_sub_right] using hC hx hy

private lemma isBounded_image_of_linearMap_injective {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [FiniteDimensional ℝ W₂]
    (f : W₁ →ₗ[ℝ] W₂) (hinj : Function.Injective f) (s : Set W₁) :
    Bornology.IsBounded (f '' s) ↔ Bornology.IsBounded s := by
  refine ⟨fun h ↦ ?_, fun h ↦ f.toContinuousLinearMap.lipschitzWith.isBounded_image h⟩
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have himg := g.toContinuousLinearMap.lipschitzWith.isBounded_image h
  have hcomp : g.toContinuousLinearMap '' (f '' s) = s := by
    rw [Set.image_image]
    ext x; simp only [Set.mem_image]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, by simpa using LinearMap.congr_fun hg x⟩⟩
    have hgf : g (f y) = y := LinearMap.congr_fun hg y
    change g (f y) = x at hyx
    rw [hgf] at hyx
    exact hyx ▸ hy
  rwa [hcomp] at himg

private lemma quot_tendsto_subseq_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℝ V) (u : ℕ → V ⧸ L) (hu : ∀ n, ‖u n‖ = 1) :
    ∃ u₀ : V ⧸ L, ‖u₀‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 u₀) := by
  have _ : IsClosed (L : Set V) := L.isClosed_of_finiteDimensional
  have hsp : ∀ n, u n ∈ Metric.sphere (0 : V ⧸ L) 1 := fun n ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hu n
  obtain ⟨u₀, hu₀, φ, hφ, ht⟩ := (isCompact_sphere (0 : V ⧸ L) 1).tendsto_subseq hsp
  exact ⟨u₀, by simpa [Metric.mem_sphere, dist_zero_right] using hu₀, φ, hφ, ht⟩

private lemma quot_liftQ_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℝ V) (f : V →ₗ[ℝ] ℝ) (hf : L ≤ LinearMap.ker f) :
    Continuous (L.liftQ f hf) := by
  have _ : IsClosed (L : Set V) := L.isClosed_of_finiteDimensional
  exact (L.liftQ f hf).continuous_of_finiteDimensional

private lemma quot_norm_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℝ V} {q : V ⧸ L} (hq : q ≠ 0) : 0 < ‖q‖ := by
  have _ : IsClosed (L : Set V) := L.isClosed_of_finiteDimensional
  exact norm_pos_iff.mpr hq

end BoundedHelpers

/-! ### 2. Rank and relatively bounded deletion–restriction -/

section RelBoundedDeletionRestriction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma ker_toDualPair_eq_direction (H : AffineHyperplane ℝ V) :
    LinearMap.ker H.toDualPair.1 = H.direction := by
  rw [← AffineHyperplane.direction_mkOfDual H.toDualPair_fst_ne_zero H.toDualPair.2,
    H.mkOfDual_toDualPair]

omit [FiniteDimensional ℝ V] in
private lemma lineality_restrictAffine_map {A : Finset (AffineHyperplane ℝ V)}
    {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    (arrangementLineality (restrictAffine A H₀)).map H₀.direction.subtype =
      arrangementLineality A := by
  classical
  rw [lineality_erase_inter_direction hH₀]
  ext v
  simp only [Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_inf,
    mem_arrangementLineality_iff]
  constructor
  · rintro ⟨⟨w, hw⟩, hwL, rfl⟩
    refine ⟨hw, fun H hH ↦ ?_⟩
    obtain ⟨hne, hHA⟩ := Finset.mem_erase.mp hH
    by_cases hinter : ((H₀ : Set V) ∩ (H : Set V)).Nonempty
    · have hmem := hwL (restrictHyperplane hne hinter)
        (mem_restrictAffine_iff.mpr ⟨H, hHA, hne, hinter, rfl⟩)
      rwa [direction_restrictHyperplane, Submodule.mem_comap, Submodule.coe_subtype] at hmem
    · have hdisj : Disjoint (H₀ : Set V) (H : Set V) :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter)
      have hpar :=
        (AffineHyperplane.parallel_def _ _).mp (AffineHyperplane.parallel_of_disjoint hdisj)
      exact hpar ▸ hw
  · rintro ⟨hv0, hv'⟩
    refine ⟨⟨v, hv0⟩, fun K hK ↦ ?_, rfl⟩
    obtain ⟨H, hHA, hne, hinter, rfl⟩ := mem_restrictAffine_iff.mp hK
    rw [direction_restrictHyperplane, Submodule.mem_comap, Submodule.coe_subtype]
    exact hv' H (Finset.mem_erase.mpr ⟨hne, hHA⟩)

/-- Restricting `A` to `H₀ ∈ A` drops `arrangementRank` by exactly `1`. -/
theorem arrangementRank_restrictAffine_add_one {A : Finset (AffineHyperplane ℝ V)}
    {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    arrangementRank (restrictAffine A H₀) + 1 = arrangementRank A := by
  have hfin_L : finrank ℝ (arrangementLineality (restrictAffine A H₀)) =
      finrank ℝ (arrangementLineality A) := by
    rw [← lineality_restrictAffine_map hH₀]
    exact (Submodule.equivMapOfInjective H₀.direction.subtype Subtype.val_injective _).finrank_eq
  have h1 := Submodule.finrank_quotient_add_finrank (arrangementLineality (restrictAffine A H₀))
  have h2 := Submodule.finrank_quotient_add_finrank (arrangementLineality A)
  have h3 := H₀.finrank_direction_add_one
  rw [arrangementRank_def, arrangementRank_def]
  omega

omit [FiniteDimensional ℝ V] in
/-- When `arrangementLineality (A.erase H₀) ≤ H₀.direction`, deleting `H₀` preserves rank. -/
theorem arrangementRank_erase_eq_of_le {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (hle : arrangementLineality (A.erase H₀) ≤ H₀.direction) :
    arrangementRank A = arrangementRank (A.erase H₀) := by
  have hlin : arrangementLineality A = arrangementLineality (A.erase H₀) := by
    rw [lineality_erase_inter_direction hH₀, inf_of_le_right hle]
  rw [arrangementRank_def, arrangementRank_def, hlin]

/-- When `¬ arrangementLineality (A.erase H₀) ≤ H₀.direction`, `H₀` increases rank by `1`. -/
theorem arrangementRank_eq_erase_add_one_of_not_le {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (hnle : ¬ arrangementLineality (A.erase H₀) ≤ H₀.direction) :
    arrangementRank A = arrangementRank (A.erase H₀) + 1 := by
  have hsup : H₀.direction ⊔ arrangementLineality (A.erase H₀) = ⊤ :=
    H₀.isCoatom_direction.2 _ (left_lt_sup.mpr hnle)
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq H₀.direction
    (arrangementLineality (A.erase H₀))
  rw [hsup, finrank_top, ← lineality_erase_inter_direction hH₀] at hsi
  have h1 := H₀.finrank_direction_add_one
  have h2 := Submodule.finrank_quotient_add_finrank (arrangementLineality A)
  have h3 := Submodule.finrank_quotient_add_finrank (arrangementLineality (A.erase H₀))
  rw [arrangementRank_def, arrangementRank_def]
  omega

/-- When `¬ arrangementLineality (A.erase H₀) ≤ H₀.direction`, restricting to `H₀` preserves the
rank of `A.erase H₀`. -/
theorem arrangementRank_restrictAffine_eq_erase_of_not_le {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (hnle : ¬ arrangementLineality (A.erase H₀) ≤ H₀.direction) :
    arrangementRank (restrictAffine A H₀) = arrangementRank (A.erase H₀) := by
  have h1 := arrangementRank_restrictAffine_add_one hH₀
  have h2 := arrangementRank_eq_erase_add_one_of_not_le hH₀ hnle
  omega

private noncomputable def restrictQuotMap {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    (↥H₀.direction ⧸ arrangementLineality (restrictAffine A H₀)) →ₗ[ℝ]
      (V ⧸ arrangementLineality (A.erase H₀)) :=
  (arrangementLineality (restrictAffine A H₀)).liftQ
    ((arrangementLineality (A.erase H₀)).mkQ.comp H₀.direction.subtype)
    (fun ⟨v, hv⟩ hvL ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hv_map : v ∈ (arrangementLineality (restrictAffine A H₀)).map H₀.direction.subtype :=
        Submodule.mem_map_of_mem hvL
      rw [lineality_restrictAffine_map hH₀, lineality_erase_inter_direction hH₀] at hv_map
      exact hv_map.2)

omit [FiniteDimensional ℝ V] in
private lemma restrictQuotMap_injective {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    Function.Injective (restrictQuotMap hH₀) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with | H v =>
  have hv_mem : v.1 ∈ arrangementLineality (A.erase H₀) := by simpa [restrictQuotMap] using hq
  have hv_map : v.1 ∈ (arrangementLineality (restrictAffine A H₀)).map H₀.direction.subtype := by
    rw [lineality_restrictAffine_map hH₀, lineality_erase_inter_direction hH₀]
    exact ⟨v.2, hv_mem⟩
  obtain ⟨⟨w, hw⟩, hwL, hw_eq⟩ := Submodule.mem_map.mp hv_map
  have hvw : v = ⟨w, hw⟩ := Subtype.ext hw_eq.symm
  rw [hvw]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hwL

omit [FiniteDimensional ℝ V] in
private lemma restrictQuotMap_vsub {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (p p₀ : ↥H₀) :
    restrictQuotMap hH₀ ((arrangementLineality (restrictAffine A H₀)).mkQ (p -ᵥ p₀)) =
      (arrangementLineality (A.erase H₀)).mkQ ((p : V) - (p₀ : V)) := by
  change (arrangementLineality (A.erase H₀)).mkQ (H₀.subtype.linear (p -ᵥ p₀)) = _
  rw [H₀.subtype.linear_apply_vsub p p₀, H₀.subtype_apply, H₀.subtype_apply, vsub_eq_sub]

private lemma relBounded_restrict_iff {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (R₀ : ArrangementRegion (restrictAffine A H₀)) (p₀ : ↥H₀) :
    Bornology.IsBounded
      ((fun p : ↥H₀ ↦ (arrangementLineality (restrictAffine A H₀)).mkQ (p -ᵥ p₀)) ''
        regionSet (restrictAffine A H₀) R₀) ↔
      Bornology.IsBounded ((arrangementLineality (A.erase H₀)).mkQ ''
        (regionSet (A.erase H₀) (restrictRegionEquivCut hH₀ R₀).1 ∩ (H₀ : Set V))) := by
  have _ : IsClosed (arrangementLineality (restrictAffine A H₀) : Set ↥H₀.direction) :=
    (arrangementLineality (restrictAffine A H₀)).isClosed_of_finiteDimensional
  have _ : IsClosed (arrangementLineality (A.erase H₀) : Set V) :=
    (arrangementLineality (A.erase H₀)).isClosed_of_finiteDimensional
  have himg_eq : restrictQuotMap hH₀ ''
      ((fun p : ↥H₀ ↦ (arrangementLineality (restrictAffine A H₀)).mkQ (p -ᵥ p₀)) ''
        regionSet (restrictAffine A H₀) R₀) =
      (fun x ↦ x - (arrangementLineality (A.erase H₀)).mkQ p₀.1) ''
        ((arrangementLineality (A.erase H₀)).mkQ ''
          (Subtype.val '' regionSet (restrictAffine A H₀) R₀)) := by
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨(arrangementLineality (A.erase H₀)).mkQ p.1, ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
      rw [restrictQuotMap_vsub hH₀ p p₀, map_sub]
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(arrangementLineality (restrictAffine A H₀)).mkQ (p -ᵥ p₀), ⟨p, hp, rfl⟩, ?_⟩
      rw [restrictQuotMap_vsub hH₀ p p₀, map_sub]
  rw [← isBounded_image_of_linearMap_injective (restrictQuotMap hH₀)
    (restrictQuotMap_injective hH₀), himg_eq, isBounded_translate_sub,
    regionSet_restrictRegionEquivCut]

omit [FiniteDimensional ℝ V] in
private lemma exists_lineality_eval_one_of_not_le {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V}
    (hnle : ¬ arrangementLineality (A.erase H₀) ≤ H₀.direction) :
    ∃ w ∈ arrangementLineality (A.erase H₀), H₀.toDualPair.1 w = 1 := by
  obtain ⟨w₁, hw₁, hw₁_dir⟩ : ∃ w₁ ∈ arrangementLineality (A.erase H₀), w₁ ∉ H₀.direction := by
    by_contra h0; push Not at h0; exact hnle fun x hx ↦ h0 x hx
  have hw₁_ne : H₀.toDualPair.1 w₁ ≠ 0 := by
    rw [ne_eq, ← LinearMap.mem_ker, ker_toDualPair_eq_direction]; exact hw₁_dir
  refine ⟨(H₀.toDualPair.1 w₁)⁻¹ • w₁, (arrangementLineality (A.erase H₀)).smul_mem _ hw₁, ?_⟩
  simp [hw₁_ne]

/-- When `¬ arrangementLineality (A.erase H₀) ≤ H₀.direction`, `A` has `0` relatively bounded
regions. -/
theorem arrangementRelBoundedRegionCount_eq_zero_of_not_le {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (hnle : ¬ arrangementLineality (A.erase H₀) ≤ H₀.direction) :
    arrangementRelBoundedRegionCount A = 0 := by
  obtain ⟨w, hwL', hw1⟩ := exists_lineality_eval_one_of_not_le hnle
  have _ : IsClosed (arrangementLineality A : Set V) :=
    (arrangementLineality A).isClosed_of_finiteDimensional
  have hw_not_L : w ∉ arrangementLineality A := fun hwL ↦ by
    have hw_dir : w ∈ H₀.direction := (mem_arrangementLineality_iff.mp hwL) H₀ hH₀
    rw [← ker_toDualPair_eq_direction, LinearMap.mem_ker, hw1] at hw_dir
    exact one_ne_zero hw_dir
  have hmk_ne : (arrangementLineality A).mkQ w ≠ 0 := by
    rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]; exact hw_not_L
  rw [arrangementRelBoundedRegionCount_def]
  have hempty : IsEmpty {R : ArrangementRegion A //
      Bornology.IsBounded ((arrangementLineality A).mkQ '' regionSet A R)} := by
    refine ⟨fun ⟨R, hbd⟩ ↦ ?_⟩
    obtain ⟨x, hxR⟩ := nonempty_regionSet R
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbd
    let sgn : ℝ := if H₀.toDualPair.2 < H₀.toDualPair.1 x then 1 else -1
    have hx_ne : H₀.toDualPair.1 x ≠ H₀.toDualPair.2 := fun heq ↦
      mem_arrangementComplement_iff.mp (regionSet_subset_complement R hxR) H₀ hH₀
        (by rw [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff]; exact heq)
    let t : ℝ := (|C| + 1) / ‖(arrangementLineality A).mkQ w‖
    have ht0 : 0 ≤ t := by positivity
    have hmem : x + (t * sgn) • w ∈ regionSet A R := by
      rw [mem_regionSet_iff_sign]; intro H
      by_cases heq : H.1 = H₀
      · have hsub : H = ⟨H₀, hH₀⟩ := Subtype.ext heq; subst hsub
        have hval : H₀.toDualPair.1 (x + (t * sgn) • w) - H₀.toDualPair.2 =
            (H₀.toDualPair.1 x - H₀.toDualPair.2) + t * sgn := by
          rw [map_add, map_smul, smul_eq_mul, hw1, mul_one]; ring
        have hs0 := (mem_regionSet_iff_sign A R x).mp hxR ⟨H₀, hH₀⟩
        rw [← hs0, hval]
        by_cases hgt : H₀.toDualPair.2 < H₀.toDualPair.1 x
        · have hsgn : sgn = 1 := by simp [sgn, hgt]
          rw [hsgn, mul_one, sign_pos (by linarith), sign_pos (by linarith)]
        · have hlt : H₀.toDualPair.1 x < H₀.toDualPair.2 := lt_of_le_of_ne (not_lt.mp hgt) hx_ne
          have hsgn : sgn = -1 := by simp [sgn, hgt]
          rw [hsgn, mul_neg_one, sign_neg (by linarith), sign_neg (by linarith)]
      · have hwH : H.1.toDualPair.1 w = 0 := by
          rw [← LinearMap.mem_ker, ker_toDualPair_eq_direction]
          exact (mem_arrangementLineality_iff.mp hwL') H.1 (Finset.mem_erase.mpr ⟨heq, H.2⟩)
        rw [map_add, map_smul, hwH, smul_zero, add_zero]
        exact (mem_regionSet_iff_sign A R x).mp hxR H
    have hdist := hC ⟨x + (t * sgn) • w, hmem, rfl⟩ ⟨x, hxR, rfl⟩
    rw [dist_eq_norm, ← map_sub, add_sub_cancel_left, map_smul, norm_smul, norm_mul,
      Real.norm_of_nonneg ht0,
      show ‖sgn‖ = (1 : ℝ) by dsimp only [sgn]; split_ifs <;> norm_num,
      mul_one, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hmk_ne)] at hdist
    linarith [le_abs_self C]
  exact Nat.card_of_isEmpty

/-- When `¬ arrangementLineality (A.erase H₀) ≤ H₀.direction`, every region of `A.erase H₀` meets
`H₀`, giving `arrangementRelBoundedRegionCount (A.erase H₀) =
arrangementRelBoundedRegionCount (restrictAffine A H₀)`. -/
theorem arrangementRelBoundedRegionCount_erase_eq_restrict_of_not_le
    {A : Finset (AffineHyperplane ℝ V)} [DecidableEq (AffineHyperplane ℝ V)]
    {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (hnle : ¬ arrangementLineality (A.erase H₀) ≤ H₀.direction) :
    arrangementRelBoundedRegionCount (A.erase H₀) =
      arrangementRelBoundedRegionCount (restrictAffine A H₀) := by
  obtain ⟨w, hwL', hw1⟩ := exists_lineality_eval_one_of_not_le hnle
  have hcut_all : ∀ R' : ArrangementRegion (A.erase H₀),
      ((regionSet (A.erase H₀) R') ∩ (H₀ : Set V)).Nonempty := fun R' ↦ by
    obtain ⟨x, hxR'⟩ := nonempty_regionSet R'
    let t : ℝ := H₀.toDualPair.2 - H₀.toDualPair.1 x
    refine ⟨x + t • w, regionSet_vadd_lineality hxR' ((arrangementLineality _).smul_mem t hwL'), ?_⟩
    rw [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff, map_add, map_smul,
      smul_eq_mul, hw1, mul_one]; ring
  let eCut : ArrangementRegion (A.erase H₀) ≃ CutRegion (A := A) H₀ :=
    { toFun := fun R' ↦ ⟨R', hcut_all R'⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eReg : ArrangementRegion (restrictAffine A H₀) ≃ ArrangementRegion (A.erase H₀) :=
    (restrictRegionEquivCut hH₀).trans eCut.symm
  obtain ⟨p₀⟩ := (inferInstance : Nonempty ↥H₀)
  rw [arrangementRelBoundedRegionCount_def, arrangementRelBoundedRegionCount_affine_def _ p₀]
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv eReg fun R₀ ↦ ?_)
  change Bornology.IsBounded ((fun p : ↥H₀ ↦ (arrangementLineality (restrictAffine A H₀)).mkQ
    (p -ᵥ p₀)) '' regionSet (restrictAffine A H₀) R₀) ↔
    Bornology.IsBounded ((arrangementLineality (A.erase H₀)).mkQ ''
      regionSet (A.erase H₀) (restrictRegionEquivCut hH₀ R₀).1)
  rw [relBounded_restrict_iff hH₀ R₀ p₀]
  let R' := (restrictRegionEquivCut hH₀ R₀).1
  refine ⟨fun h ↦ ?_, fun h ↦ h.subset (Set.image_mono Set.inter_subset_left)⟩
  obtain ⟨C, hC⟩ := isBounded_iff_norm_le.mp h
  rw [isBounded_iff_norm_le]
  refine ⟨C, fun y ⟨x, hxR', hy⟩ ↦ ?_⟩
  let t : ℝ := H₀.toDualPair.2 - H₀.toDualPair.1 x
  have hx' : x + t • w ∈ regionSet (A.erase H₀) R' ∩ (H₀ : Set V) := by
    refine ⟨regionSet_vadd_lineality hxR' ((arrangementLineality _).smul_mem t hwL'), ?_⟩
    rw [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff, map_add, map_smul,
      smul_eq_mul, hw1, mul_one]; ring
  have hmk_eq : (arrangementLineality (A.erase H₀)).mkQ (x + t • w) = y := by
    rw [← hy, map_add, map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hwL', smul_zero, add_zero]
  exact hmk_eq ▸ hC _ ⟨x + t • w, hx', rfl⟩

private lemma cut_halfSpace_bounded_implies_slice_bounded {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (R' : CutRegion (A := A) H₀) (b : Bool)
    (hbd : Bornology.IsBounded ((arrangementLineality A).mkQ ''
      (regionSet (A.erase H₀) R'.1 ∩
        {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = if b then 1 else -1}))) :
    Bornology.IsBounded ((arrangementLineality A).mkQ ''
      (regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V))) := by
  let R_b := (arrangementRegionEquivSplit hH₀).symm (Sum.inr (R', b))
  have hsplit_b : arrangementRegionEquivSplit hH₀ R_b = Sum.inr (R', b) :=
    (arrangementRegionEquivSplit hH₀).apply_symm_apply _
  obtain ⟨x₀, hx₀⟩ := nonempty_regionSet R_b
  rw [regionSet_eq_of_split_inr hH₀ hsplit_b] at hx₀
  obtain ⟨C, hC⟩ := isBounded_iff_norm_le.mp hbd
  rw [isBounded_iff_norm_le]
  refine ⟨2 * |C| + ‖(arrangementLineality A).mkQ x₀‖, fun w ⟨y, ⟨hyR', hyH₀⟩, hyw⟩ ↦ ?_⟩
  let z : V := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x₀
  have hzR' : z ∈ regionSet (A.erase H₀) R'.1 :=
    (convex_regionSet (A.erase H₀) R'.1) hyR' hx₀.1 (by norm_num) (by norm_num) (by ring)
  have hy_eq : H₀.toDualPair.1 y = H₀.toDualPair.2 := by
    rwa [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff] at hyH₀
  have hz_sign : SignType.sign (H₀.toDualPair.1 z - H₀.toDualPair.2) = if b then 1 else -1 := by
    have hval : H₀.toDualPair.1 z - H₀.toDualPair.2 =
        (1 / 2 : ℝ) * (H₀.toDualPair.1 x₀ - H₀.toDualPair.2) := by
      dsimp only [z]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy_eq]; ring
    have hx₀_sign : SignType.sign (H₀.toDualPair.1 x₀ - H₀.toDualPair.2) =
        if b then 1 else -1 := hx₀.2
    rw [hval, ← hx₀_sign]
    rcases lt_trichotomy (H₀.toDualPair.1 x₀ - H₀.toDualPair.2) 0 with hlt | heq | hgt
    · rw [sign_neg (by linarith), sign_neg hlt]
    · rw [heq, mul_zero]
    · rw [sign_pos (by linarith), sign_pos hgt]
  have hz_bd : ‖(arrangementLineality A).mkQ z‖ ≤ C := hC _ ⟨z, ⟨hzR', hz_sign⟩, rfl⟩
  have hy_comb : (arrangementLineality A).mkQ y =
      (2 : ℝ) • (arrangementLineality A).mkQ z - (arrangementLineality A).mkQ x₀ := by
    rw [← map_smul, ← map_sub]; congr 1; dsimp only [z]; rw [smul_add, smul_smul,
      smul_smul]; norm_num
  rw [← hyw, hy_comb]
  calc ‖(2 : ℝ) • (arrangementLineality A).mkQ z - (arrangementLineality A).mkQ x₀‖
      ≤ ‖(2 : ℝ) • (arrangementLineality A).mkQ z‖ + ‖(arrangementLineality A).mkQ x₀‖ :=
        norm_sub_le _ _
    _ = 2 * ‖(arrangementLineality A).mkQ z‖ + ‖(arrangementLineality A).mkQ x₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ 2 * |C| + ‖(arrangementLineality A).mkQ x₀‖ := by linarith [le_abs_self C]

private lemma inv_norm_mul_tendsto_zero {W : Type*} [SeminormedAddCommGroup W]
    {a : ℕ → W} (ha : ∀ n : ℕ, ((n : ℝ) + 1) ≤ ‖a n‖) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ‖a n‖⁻¹ * c) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|c| / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_norm]
  have han : (n : ℝ) + 1 ≤ ‖a n‖ := ha n
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_le : ‖a n‖⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := inv_anti₀ hn_pos han
  have hN' : |c| / ε < (n : ℝ) + 1 :=
    lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
  have hc_lt : |c| < ε * ((n : ℝ) + 1) := by
    have := (div_lt_iff₀ hε).mp hN'
    linarith
  calc ‖a n‖⁻¹ * |c| ≤ ((n : ℝ) + 1)⁻¹ * |c| := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg c)
    _ < ((n : ℝ) + 1)⁻¹ * (ε * ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left hc_lt (inv_pos.mpr hn_pos)
    _ = ε := by field_simp [hn_pos.ne']

private lemma exists_recession_dir_of_unbounded_halfSpace {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (hle : arrangementLineality (A.erase H₀) ≤ H₀.direction)
    (R' : CutRegion (A := A) H₀) (b : Bool)
    (hbd0 : Bornology.IsBounded ((arrangementLineality A).mkQ ''
      (regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V))))
    (hunb : ¬ Bornology.IsBounded ((arrangementLineality A).mkQ ''
      (regionSet (A.erase H₀) R'.1 ∩
        {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = if b then 1 else -1}))) :
    ∃ v : V, ‖(arrangementLineality A).mkQ v‖ = 1 ∧
      (if b then 0 < H₀.toDualPair.1 v else H₀.toDualPair.1 v < 0) ∧
      ∀ H : ↥(A.erase H₀),
        (regionSign (A.erase H₀) R'.1 H = 1 → 0 ≤ H.1.toDualPair.1 v) ∧
        (regionSign (A.erase H₀) R'.1 H = -1 → H.1.toDualPair.1 v ≤ 0) := by
  let L := arrangementLineality A
  have hL_eq : L = arrangementLineality (A.erase H₀) := by
    dsimp only [L]; rw [lineality_erase_inter_direction hH₀, inf_of_le_right hle]
  obtain ⟨x₀, hx₀R', hx₀H₀⟩ := R'.2
  have hx₀_eq : H₀.toDualPair.1 x₀ = H₀.toDualPair.2 := by
    rwa [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff] at hx₀H₀
  let S : Set V := regionSet (A.erase H₀) R'.1 ∩
    {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = if b then 1 else -1}
  let w₀ : V ⧸ L := L.mkQ x₀
  have hex_seq : ∀ n : ℕ, ∃ x ∈ S, ((n : ℝ) + 1) ≤ ‖L.mkQ x - w₀‖ := fun n ↦ by
    by_contra h; push Not at h; apply hunb; rw [isBounded_iff_norm_le]
    refine ⟨‖w₀‖ + ((n : ℝ) + 1), fun y ⟨x, hxS, hxy⟩ ↦ ?_⟩
    rw [← hxy]
    calc ‖L.mkQ x‖ = ‖(L.mkQ x - w₀) + w₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖L.mkQ x - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ ‖w₀‖ + ((n : ℝ) + 1) := by linarith [h x hxS]
  choose x hxS hnorm using hex_seq
  let u : ℕ → V ⧸ L := fun n ↦ ‖L.mkQ (x n) - w₀‖⁻¹ • (L.mkQ (x n) - w₀)
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ by
    have hpos : 0 < ‖L.mkQ (x n) - w₀‖ := by
      linarith [hnorm n, show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  obtain ⟨u₀, hu₀_norm, φ, hφ, htend⟩ := quot_tendsto_subseq_sphere L u hu_norm
  obtain ⟨v₀, hv₀⟩ := Submodule.mkQ_surjective L u₀
  have hker_H₀ : L ≤ LinearMap.ker H₀.toDualPair.1 := by
    rw [ker_toDualPair_eq_direction, hL_eq]; exact hle
  let g₀ : (V ⧸ L) →ₗ[ℝ] ℝ := L.liftQ H₀.toDualPair.1 hker_H₀
  have hg₀_tend : Tendsto (fun n : ℕ ↦ g₀ (u (φ n))) atTop (𝓝 (H₀.toDualPair.1 v₀)) := by
    have hcomp : (fun n : ℕ ↦ g₀ (u (φ n))) = g₀ ∘ u ∘ φ := rfl
    rw [hcomp]
    simpa [g₀, ← hv₀] using
      ((quot_liftQ_continuous L H₀.toDualPair.1 hker_H₀).tendsto u₀).comp htend
  have hsign_H : ∀ H : ↥(A.erase H₀),
      (regionSign (A.erase H₀) R'.1 H = 1 → 0 ≤ H.1.toDualPair.1 v₀) ∧
      (regionSign (A.erase H₀) R'.1 H = -1 → H.1.toDualPair.1 v₀ ≤ 0) := fun H ↦ by
    have hker_H : L ≤ LinearMap.ker H.1.toDualPair.1 := by
      rw [ker_toDualPair_eq_direction, hL_eq]
      intro v hvL; exact (mem_arrangementLineality_iff.mp hvL) H.1 H.2
    let g : (V ⧸ L) →ₗ[ℝ] ℝ := L.liftQ H.1.toDualPair.1 hker_H
    have hg_tend : Tendsto (fun n : ℕ ↦ g (u (φ n))) atTop (𝓝 (H.1.toDualPair.1 v₀)) := by
      have hcomp : (fun n : ℕ ↦ g (u (φ n))) = g ∘ u ∘ φ := rfl
      rw [hcomp]
      simpa [g, ← hv₀] using
        ((quot_liftQ_continuous L H.1.toDualPair.1 hker_H).tendsto u₀).comp htend
    have hnorm_φ : ∀ n : ℕ, ((n : ℝ) + 1) ≤ ‖L.mkQ (x (φ n)) - w₀‖ := fun n ↦ by
      have := hnorm (φ n)
      have hle_n : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
      linarith
    constructor
    · intro hs1
      have h_lb : ∀ n : ℕ, ‖L.mkQ (x (φ n)) - w₀‖⁻¹ * (H.1.toDualPair.2 - g w₀) ≤
          g (u (φ n)) := fun n ↦ by
        have hxn_gt : H.1.toDualPair.2 < g (L.mkQ (x (φ n))) := by
          have hs := ((mem_regionSet_iff_sign _ _ (x (φ n))).mp (hxS (φ n)).1 H).trans hs1
          simpa [g, sign_eq_one_iff, sub_pos] using hs
        have hdiff : H.1.toDualPair.2 - g w₀ ≤ g (L.mkQ (x (φ n))) - g w₀ := by linarith
        simpa [u, g, map_smul, map_sub, smul_eq_mul] using
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (norm_nonneg _))
      exact le_of_tendsto_of_tendsto'
        (inv_norm_mul_tendsto_zero hnorm_φ (H.1.toDualPair.2 - g w₀)) hg_tend h_lb
    · intro hsn
      have h_ub : ∀ n : ℕ, g (u (φ n)) ≤
          ‖L.mkQ (x (φ n)) - w₀‖⁻¹ * (H.1.toDualPair.2 - g w₀) := fun n ↦ by
        have hxn_lt : g (L.mkQ (x (φ n))) < H.1.toDualPair.2 := by
          have hs := ((mem_regionSet_iff_sign _ _ (x (φ n))).mp (hxS (φ n)).1 H).trans hsn
          simpa [g, sign_eq_neg_one_iff, sub_lt_zero] using hs
        have hdiff : g (L.mkQ (x (φ n))) - g w₀ ≤ H.1.toDualPair.2 - g w₀ := by linarith
        simpa [u, g, map_smul, map_sub, smul_eq_mul] using
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (norm_nonneg _))
      exact le_of_tendsto_of_tendsto'
        hg_tend (inv_norm_mul_tendsto_zero hnorm_φ (H.1.toDualPair.2 - g w₀)) h_ub
  have hH₀_nonstrict : if b then 0 ≤ H₀.toDualPair.1 v₀ else H₀.toDualPair.1 v₀ ≤ 0 := by
    cases b
    · refine le_of_tendsto hg₀_tend (Eventually.of_forall fun n ↦ ?_)
      have hsign_n : SignType.sign (H₀.toDualPair.1 (x (φ n)) - H₀.toDualPair.2) = -1 :=
        (hxS (φ n)).2
      rw [sign_eq_neg_one_iff, sub_lt_zero] at hsign_n
      have hdiff : g₀ (L.mkQ (x (φ n))) - g₀ w₀ < 0 := by
        simpa [g₀, w₀, hx₀_eq] using sub_lt_zero.mpr hsign_n
      simpa [u, g₀, map_smul, map_sub, smul_eq_mul] using
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hdiff.le
    · refine ge_of_tendsto hg₀_tend (Eventually.of_forall fun n ↦ ?_)
      have hsign_n : SignType.sign (H₀.toDualPair.1 (x (φ n)) - H₀.toDualPair.2) = 1 :=
        (hxS (φ n)).2
      rw [sign_eq_one_iff, sub_pos] at hsign_n
      have hdiff : 0 < g₀ (L.mkQ (x (φ n))) - g₀ w₀ := by
        simpa [g₀, w₀, hx₀_eq] using sub_pos.mpr hsign_n
      simpa [u, g₀, map_smul, map_sub, smul_eq_mul] using
        mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hdiff.le
  have hH₀_ne : H₀.toDualPair.1 v₀ ≠ 0 := fun hzero ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_norm_le.mp hbd0
    let t : ℝ := |C| + ‖w₀‖ + 1
    have ht0 : 0 ≤ t := by positivity
    have hmem_ray : x₀ + t • v₀ ∈ regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V) := by
      refine ⟨?_, ?_⟩
      · rw [mem_regionSet_iff_sign]; intro H
        have hx₀s := (mem_regionSet_iff_sign _ _ x₀).mp hx₀R' H
        have h0 := regionSign_ne_zero (A.erase H₀) R'.1 H
        rcases SignType.trichotomy (regionSign (A.erase H₀) R'.1 H) with hs | hs | hs
        · have hvH := (hsign_H H).2 hs
          rw [hs] at hx₀s ⊢; rw [sign_eq_neg_one_iff, sub_lt_zero] at hx₀s
          rw [map_add, map_smul, smul_eq_mul, sign_neg]; nlinarith
        · exact (h0 hs).elim
        · have hvH := (hsign_H H).1 hs
          rw [hs] at hx₀s ⊢; rw [sign_eq_one_iff, sub_pos] at hx₀s
          rw [map_add, map_smul, smul_eq_mul, sign_pos]; nlinarith
      · rw [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff, map_add, map_smul,
          smul_eq_mul, hx₀_eq, hzero, mul_zero, add_zero]
    have hbd_val := hC _ ⟨x₀ + t • v₀, hmem_ray, rfl⟩
    have hnorm_val : ‖L.mkQ (x₀ + t • v₀)‖ ≥ t - ‖w₀‖ := by
      rw [map_add, map_smul, hv₀]
      have h2 := norm_sub_le (w₀ + t • u₀) w₀
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, hu₀_norm, mul_one] at h2
      linarith
    linarith [le_abs_self C]
  refine ⟨v₀, hv₀ ▸ hu₀_norm, ?_, hsign_H⟩
  cases b
  · exact lt_of_le_of_ne hH₀_nonstrict hH₀_ne
  · exact lt_of_le_of_ne hH₀_nonstrict hH₀_ne.symm

private lemma not_both_halfSpaces_unbounded {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (hle : arrangementLineality (A.erase H₀) ≤ H₀.direction)
    (R' : CutRegion (A := A) H₀)
    (hbd0 : Bornology.IsBounded ((arrangementLineality A).mkQ ''
      (regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V))))
    (hunbT : ¬ Bornology.IsBounded ((arrangementLineality A).mkQ ''
      (regionSet (A.erase H₀) R'.1 ∩
        {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = 1})))
    (hunbF : ¬ Bornology.IsBounded ((arrangementLineality A).mkQ ''
      (regionSet (A.erase H₀) R'.1 ∩
        {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = -1}))) : False := by
  let L := arrangementLineality A
  have hL_eq : L = arrangementLineality (A.erase H₀) := by
    dsimp only [L]; rw [lineality_erase_inter_direction hH₀, inf_of_le_right hle]
  obtain ⟨vp, hvp_norm, hvp_pos, hvp_H⟩ :=
    exists_recession_dir_of_unbounded_halfSpace hH₀ hle R' true hbd0 (by simpa using hunbT)
  obtain ⟨vm, _, hvm_neg, hvm_H⟩ :=
    exists_recession_dir_of_unbounded_halfSpace hH₀ hle R' false hbd0 (by simpa using hunbF)
  change 0 < H₀.toDualPair.1 vp at hvp_pos
  change H₀.toDualPair.1 vm < 0 at hvm_neg
  let a : ℝ := -H₀.toDualPair.1 vm
  let c : ℝ := H₀.toDualPair.1 vp
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := hvp_pos
  let v : V := a • vp + c • vm
  have hv_H₀ : H₀.toDualPair.1 v = 0 := by
    dsimp only [v, a, c]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨x₀, hx₀R', hx₀H₀⟩ := R'.2
  have hx₀_eq : H₀.toDualPair.1 x₀ = H₀.toDualPair.2 := by
    rwa [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff] at hx₀H₀
  have hmem_ray : ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V) :=
    fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · rw [mem_regionSet_iff_sign]; intro H
      have hx₀s := (mem_regionSet_iff_sign _ _ x₀).mp hx₀R' H
      have h0 := regionSign_ne_zero (A.erase H₀) R'.1 H
      rcases SignType.trichotomy (regionSign (A.erase H₀) R'.1 H) with hs | hs | hs
      · have h1 := (hvp_H H).2 hs; have h2 := (hvm_H H).2 hs
        have hvs : H.1.toDualPair.1 v ≤ 0 := by
          dsimp only [v]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; nlinarith
        rw [hs] at hx₀s ⊢; rw [sign_eq_neg_one_iff, sub_lt_zero] at hx₀s
        rw [map_add, map_smul, smul_eq_mul, sign_neg]; nlinarith
      · exact (h0 hs).elim
      · have h1 := (hvp_H H).1 hs; have h2 := (hvm_H H).1 hs
        have hvs : 0 ≤ H.1.toDualPair.1 v := by
          dsimp only [v]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; nlinarith
        rw [hs] at hx₀s ⊢; rw [sign_eq_one_iff, sub_pos] at hx₀s
        rw [map_add, map_smul, smul_eq_mul, sign_pos]; nlinarith
    · rw [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff, map_add, map_smul,
        smul_eq_mul, hx₀_eq, hv_H₀, mul_zero, add_zero]
  have hv_in_L : L.mkQ v = 0 := by
    by_contra hne
    obtain ⟨C, hC⟩ := isBounded_iff_norm_le.mp hbd0
    let t : ℝ := (|C| + ‖L.mkQ x₀‖ + 1) / ‖L.mkQ v‖
    have ht0 : 0 ≤ t := by positivity
    have hbd_val := hC _ ⟨x₀ + t • v, hmem_ray t ht0, rfl⟩
    have hnorm_val : ‖L.mkQ (x₀ + t • v)‖ ≥ t * ‖L.mkQ v‖ - ‖L.mkQ x₀‖ := by
      have h1 := norm_sub_le (L.mkQ x₀ + t • L.mkQ v) (L.mkQ x₀)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, ← map_smul, ← map_add] at h1
      linarith
    rw [div_mul_cancel₀ _ (quot_norm_pos hne).ne'] at hnorm_val
    linarith [le_abs_self C]
  have hvp_in_L' : vp ∈ arrangementLineality (A.erase H₀) := by
    rw [mem_arrangementLineality_iff]; intro H hHA
    rw [← ker_toDualPair_eq_direction, LinearMap.mem_ker]
    have hvL : v ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hv_in_L
    have hv_dir : v ∈ H.direction := by
      rw [hL_eq] at hvL; exact (mem_arrangementLineality_iff.mp hvL) H hHA
    rw [← ker_toDualPair_eq_direction, LinearMap.mem_ker] at hv_dir
    have hv_eq : a * H.toDualPair.1 vp + c * H.toDualPair.1 vm = 0 := by
      simpa [v, map_add, map_smul, smul_eq_mul] using hv_dir
    let H' : ↥(A.erase H₀) := ⟨H, hHA⟩
    have h0 := regionSign_ne_zero (A.erase H₀) R'.1 H'
    rcases SignType.trichotomy (regionSign (A.erase H₀) R'.1 H') with hs | hs | hs
    · have := (hvp_H H').2 hs; have := (hvm_H H').2 hs; nlinarith
    · exact (h0 hs).elim
    · have := (hvp_H H').1 hs; have := (hvm_H H').1 hs; nlinarith
  have hvp_zero : L.mkQ vp = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (hL_eq ▸ hvp_in_L')
  rw [hvp_zero, norm_zero] at hvp_norm
  exact zero_ne_one hvp_norm

omit [FiniteDimensional ℝ V] in
private lemma not_both_halfSpaces_bounded_of_unbounded {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V}
    (R' : CutRegion (A := A) H₀)
    (hbd0 : Bornology.IsBounded ((arrangementLineality A).mkQ ''
      (regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V))))
    (hbdT : Bornology.IsBounded ((arrangementLineality A).mkQ ''
      (regionSet (A.erase H₀) R'.1 ∩
        {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = 1})))
    (hbdF : Bornology.IsBounded ((arrangementLineality A).mkQ ''
      (regionSet (A.erase H₀) R'.1 ∩
        {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = -1}))) :
    Bornology.IsBounded ((arrangementLineality A).mkQ '' regionSet (A.erase H₀) R'.1) := by
  have hunion : regionSet (A.erase H₀) R'.1 =
      (regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V)) ∪
      ((regionSet (A.erase H₀) R'.1 ∩
        {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = 1}) ∪
      (regionSet (A.erase H₀) R'.1 ∩
        {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = -1})) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
    · intro hxR'
      rcases SignType.trichotomy (SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2)) with
        hs | hs | hs
      · exact Or.inr (Or.inr ⟨hxR', hs⟩)
      · left; refine ⟨hxR', ?_⟩
        rw [← H₀.affineHyperplaneSet_toDualPair, mem_affineHyperplaneSet_iff, ← sub_eq_zero]
        exact sign_eq_zero_iff.mp hs
      · exact Or.inr (Or.inl ⟨hxR', hs⟩)
    · rintro (⟨hxR', _⟩ | ⟨hxR', _⟩ | ⟨hxR', _⟩) <;> exact hxR'
  rw [hunion, Set.image_union, Set.image_union]
  exact hbd0.union (hbdT.union hbdF)

private def subtypeSumEquiv {α β : Type*} (P : α ⊕ β → Prop) :
    {s : α ⊕ β // P s} ≃ {a : α // P (Sum.inl a)} ⊕ {b : β // P (Sum.inr b)} where
  toFun s := match s with
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩
    | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
  invFun s := match s with
    | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩
    | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
  left_inv := fun ⟨s, hs⟩ ↦ by cases s <;> rfl
  right_inv := fun s ↦ by rcases s with ⟨a, ha⟩ | ⟨b, hb⟩ <;> rfl

private def subtypeProdBoolEquiv {α : Type*} (P : α × Bool → Prop) :
    {p : α × Bool // P p} ≃ {a : α // P (a, true)} ⊕ {a : α // P (a, false)} where
  toFun p := match p with
    | ⟨(a, true), ha⟩ => Sum.inl ⟨a, ha⟩
    | ⟨(a, false), ha⟩ => Sum.inr ⟨a, ha⟩
  invFun s := match s with
    | Sum.inl ⟨a, ha⟩ => ⟨(a, true), ha⟩
    | Sum.inr ⟨a, ha⟩ => ⟨(a, false), ha⟩
  left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by cases b <;> rfl
  right_inv := fun s ↦ by rcases s with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rfl

omit [FiniteDimensional ℝ V] in
private lemma isBounded_mkQ_congr {L₁ L₂ : Submodule ℝ V} (h : L₁ = L₂) (S : Set V) :
    Bornology.IsBounded (L₁.mkQ '' S) ↔ Bornology.IsBounded (L₂.mkQ '' S) := by
  subst h; rfl

private lemma card_subtype_eq_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x : α // P x} = ∑ x : α, if P x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- **Relatively Bounded Deletion–Restriction**: when `arrangementLineality (A.erase H₀) ≤
H₀.direction` for `H₀ ∈ A`, `arrangementRelBoundedRegionCount A =
arrangementRelBoundedRegionCount (A.erase H₀) +
arrangementRelBoundedRegionCount (restrictAffine A H₀)`. -/
theorem arrangementRelBoundedRegionCount_eq_add {A : Finset (AffineHyperplane ℝ V)}
    [DecidableEq (AffineHyperplane ℝ V)] {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A)
    (hle : arrangementLineality (A.erase H₀) ≤ H₀.direction) :
    arrangementRelBoundedRegionCount A =
      arrangementRelBoundedRegionCount (A.erase H₀) +
        arrangementRelBoundedRegionCount (restrictAffine A H₀) := by
  classical
  have hL_eq : arrangementLineality A = arrangementLineality (A.erase H₀) := by
    rw [lineality_erase_inter_direction hH₀, inf_of_le_right hle]
  let RelBd : Set V → Prop := fun S ↦ Bornology.IsBounded ((arrangementLineality A).mkQ '' S)
  let eSplit := arrangementRegionEquivSplit hH₀
  let eRest := restrictRegionEquivCut hH₀
  let hpart : ArrangementRegion (A.erase H₀) ≃
      UncutRegion (A := A) H₀ ⊕ CutRegion (A := A) H₀ :=
    { toFun := fun R' ↦ if h : Disjoint (regionSet (A.erase H₀) R') (H₀ : Set V)
        then Sum.inl ⟨R', h⟩ else Sum.inr ⟨R', Set.not_disjoint_iff_nonempty_inter.mp h⟩
      invFun := fun s ↦ match s with | Sum.inl x => x.1 | Sum.inr x => x.1
      left_inv := fun R' ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨R', h⟩ | ⟨R', h⟩
        · dsimp; split_ifs; rfl
        · dsimp; split_ifs with h'
          · exact (Set.not_disjoint_iff_nonempty_inter.mpr h h').elim
          · rfl }
  have hset_inl : ∀ R' : UncutRegion (A := A) H₀,
      regionSet A (eSplit.symm (Sum.inl R')) = regionSet (A.erase H₀) R'.1 := fun R' ↦
    regionSet_eq_of_split_inl hH₀ (eSplit.apply_symm_apply _)
  have hset_inr : ∀ (R' : CutRegion (A := A) H₀) (b : Bool),
      regionSet A (eSplit.symm (Sum.inr (R', b))) = regionSet (A.erase H₀) R'.1 ∩
        {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = if b then 1 else -1} :=
    fun R' b ↦ regionSet_eq_of_split_inr hH₀ (eSplit.apply_symm_apply _)
  have hpart_symm_inl : ∀ U : UncutRegion (A := A) H₀, hpart.symm (Sum.inl U) = U.1 :=
    fun _ ↦ rfl
  have hpart_symm_inr : ∀ C : CutRegion (A := A) H₀, hpart.symm (Sum.inr C) = C.1 :=
    fun _ ↦ rfl
  have : Finite (UncutRegion (A := A) H₀) := Subtype.finite
  have : Finite (CutRegion (A := A) H₀) := Subtype.finite
  have : Fintype (UncutRegion (A := A) H₀) := Fintype.ofFinite _
  have : Fintype (CutRegion (A := A) H₀) := Fintype.ofFinite _
  let P_A : UncutRegion (A := A) H₀ ⊕ (CutRegion (A := A) H₀ × Bool) → Prop :=
    fun s ↦ RelBd (regionSet A (eSplit.symm s))
  let eA1 : {R : ArrangementRegion A // RelBd (regionSet A R)} ≃ {s // P_A s} :=
    Equiv.subtypeEquiv eSplit fun R ↦ by simp only [P_A, eSplit.symm_apply_apply]
  let eA : {R : ArrangementRegion A // RelBd (regionSet A R)} ≃
      {R' : UncutRegion (A := A) H₀ // RelBd (regionSet (A.erase H₀) R'.1)} ⊕
      ({R' : CutRegion (A := A) H₀ // RelBd (regionSet A (eSplit.symm (Sum.inr (R', true))))} ⊕
       {R' : CutRegion (A := A) H₀ // RelBd (regionSet A (eSplit.symm (Sum.inr (R', false))))}) :=
    eA1.trans ((subtypeSumEquiv P_A).trans
      (Equiv.sumCongr (Equiv.subtypeEquivRight fun R' ↦ by simp only [P_A, hset_inl R'])
        (subtypeProdBoolEquiv (fun p ↦ P_A (Sum.inr p)))))
  let P_A' : UncutRegion (A := A) H₀ ⊕ CutRegion (A := A) H₀ → Prop :=
    fun s ↦ RelBd (regionSet (A.erase H₀) (hpart.symm s))
  let eA'1 : {R' : ArrangementRegion (A.erase H₀) // RelBd (regionSet (A.erase H₀) R')} ≃
      {s // P_A' s} :=
    Equiv.subtypeEquiv hpart fun R' ↦ by simp only [P_A', hpart.symm_apply_apply]
  let eA' : {R' : ArrangementRegion (A.erase H₀) // RelBd (regionSet (A.erase H₀) R')} ≃
      {U : UncutRegion (A := A) H₀ // RelBd (regionSet (A.erase H₀) U.1)} ⊕
      {C : CutRegion (A := A) H₀ // RelBd (regionSet (A.erase H₀) C.1)} :=
    eA'1.trans ((subtypeSumEquiv P_A').trans
      (Equiv.sumCongr (Equiv.subtypeEquivRight fun U ↦ by simp only [P_A', hpart_symm_inl U])
        (Equiv.subtypeEquivRight fun C ↦ by simp only [P_A', hpart_symm_inr C])))
  obtain ⟨p₀⟩ := (inferInstance : Nonempty ↥H₀)
  let eA₀ : {R₀ : ArrangementRegion (restrictAffine A H₀) // Bornology.IsBounded
      ((fun p : ↥H₀ ↦ (arrangementLineality (restrictAffine A H₀)).mkQ (p -ᵥ p₀)) ''
        regionSet (restrictAffine A H₀) R₀)} ≃
      {R' : CutRegion (A := A) H₀ // RelBd (regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V))} :=
    Equiv.subtypeEquiv eRest fun R₀ ↦ by
      rw [relBounded_restrict_iff hH₀ R₀ p₀]
      exact (isBounded_mkQ_congr hL_eq _).symm
  have hcA : arrangementRelBoundedRegionCount A =
      Nat.card {R' : UncutRegion (A := A) H₀ // RelBd (regionSet (A.erase H₀) R'.1)} +
      (Nat.card {R' : CutRegion (A := A) H₀ //
        RelBd (regionSet A (eSplit.symm (Sum.inr (R', true))))} +
       Nat.card {R' : CutRegion (A := A) H₀ //
        RelBd (regionSet A (eSplit.symm (Sum.inr (R', false))))}) := by
    rw [arrangementRelBoundedRegionCount_def]
    exact (Nat.card_congr eA).trans (by rw [Nat.card_sum, Nat.card_sum])
  have hcA' : arrangementRelBoundedRegionCount (A.erase H₀) =
      Nat.card {R' : UncutRegion (A := A) H₀ // RelBd (regionSet (A.erase H₀) R'.1)} +
      Nat.card {R' : CutRegion (A := A) H₀ // RelBd (regionSet (A.erase H₀) R'.1)} := by
    rw [arrangementRelBoundedRegionCount_def]
    have hpred : (fun R' ↦ Bornology.IsBounded ((arrangementLineality (A.erase H₀)).mkQ ''
        regionSet (A.erase H₀) R')) = (fun R' ↦ RelBd (regionSet (A.erase H₀) R')) := by
      ext R'
      exact (isBounded_mkQ_congr hL_eq _).symm
    rw [hpred]
    exact (Nat.card_congr eA').trans Nat.card_sum
  have hcA₀ : arrangementRelBoundedRegionCount (restrictAffine A H₀) =
      Nat.card {R' : CutRegion (A := A) H₀ //
        RelBd (regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V))} := by
    rw [arrangementRelBoundedRegionCount_affine_def _ p₀]
    exact Nat.card_congr eA₀
  rw [hcA, hcA', hcA₀]
  simp_rw [card_subtype_eq_sum]
  rw [add_assoc (∑ x : UncutRegion (A := A) H₀, _), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have hsum_cut : ∀ R' : CutRegion (A := A) H₀,
      ((if RelBd (regionSet A (eSplit.symm (Sum.inr (R', true)))) then 1 else 0) +
       (if RelBd (regionSet A (eSplit.symm (Sum.inr (R', false)))) then 1 else 0)) =
      ((if RelBd (regionSet (A.erase H₀) R'.1) then 1 else 0) +
       (if RelBd (regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V)) then 1 else 0)) := fun R' ↦ by
    have hT_eq : RelBd (regionSet A (eSplit.symm (Sum.inr (R', true)))) =
        RelBd (regionSet (A.erase H₀) R'.1 ∩
          {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = 1}) := by
      simp only [RelBd, hset_inr R' true]; rfl
    have hF_eq : RelBd (regionSet A (eSplit.symm (Sum.inr (R', false)))) =
        RelBd (regionSet (A.erase H₀) R'.1 ∩
          {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = -1}) := by
      simp only [RelBd, hset_inr R' false]; rfl
    rw [hT_eq, hF_eq]
    by_cases hR' : RelBd (regionSet (A.erase H₀) R'.1)
    · have h0 : RelBd (regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V)) :=
        hR'.subset (Set.image_mono Set.inter_subset_left)
      have hT : RelBd (regionSet (A.erase H₀) R'.1 ∩
          {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = 1}) :=
        hR'.subset (Set.image_mono Set.inter_subset_left)
      have hF : RelBd (regionSet (A.erase H₀) R'.1 ∩
          {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = -1}) :=
        hR'.subset (Set.image_mono Set.inter_subset_left)
      simp [hR', h0, hT, hF]
    · by_cases h0 : RelBd (regionSet (A.erase H₀) R'.1 ∩ (H₀ : Set V))
      · by_cases hT : RelBd (regionSet (A.erase H₀) R'.1 ∩
            {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = 1}) <;>
          by_cases hF : RelBd (regionSet (A.erase H₀) R'.1 ∩
            {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = -1})
        · exact (hR' (not_both_halfSpaces_bounded_of_unbounded R' h0 hT hF)).elim
        · simp [hR', h0, hT, hF]
        · simp [hR', h0, hT, hF]
        · exact (not_both_halfSpaces_unbounded hH₀ hle R' h0 hT hF).elim
      · have hnT : ¬ RelBd (regionSet (A.erase H₀) R'.1 ∩
            {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = 1}) := fun hT ↦
          h0 (cut_halfSpace_bounded_implies_slice_bounded hH₀ R' true (by simpa using hT))
        have hnF : ¬ RelBd (regionSet (A.erase H₀) R'.1 ∩
            {x : V | SignType.sign (H₀.toDualPair.1 x - H₀.toDualPair.2) = -1}) := fun hF ↦
          h0 (cut_halfSpace_bounded_implies_slice_bounded hH₀ R' false (by simpa using hF))
        simp [hR', h0, hnT, hnF]
  rw [Finset.sum_congr rfl fun R' _ ↦ hsum_cut R']

end RelBoundedDeletionRestriction

/-! ### 3. Zaslavsky's theorem -/

section ZaslavskyMain

private lemma card_restrictAffine_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Finset (AffineHyperplane ℝ V)} {H₀ : AffineHyperplane ℝ V} (hH₀ : H₀ ∈ A) :
    (restrictAffine A H₀).card < A.card := by
  classical
  let F : Finset (AffineHyperplane ℝ V) :=
    (A.erase H₀).filter fun H : AffineHyperplane ℝ V ↦ ((H₀ : Set V) ∩ (H : Set V)).Nonempty
  let S : Finset (AffineHyperplane ℝ ↥H₀) := F.attach.image fun y ↦
    restrictHyperplane
      (Finset.ne_of_mem_erase (Finset.mem_filter.mp (show y.1 ∈ (A.erase H₀).filter _ from y.2)).1)
      (Finset.mem_filter.mp (show y.1 ∈ (A.erase H₀).filter _ from y.2)).2
  have hsub : restrictAffine A H₀ ⊆ S := fun K' hK' ↦ by
    obtain ⟨H, hHA, hne, hinter, rfl⟩ := mem_restrictAffine_iff.mp hK'
    have hmem : H ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hHA⟩, hinter⟩
    exact Finset.mem_image.mpr ⟨⟨H, hmem⟩, Finset.mem_attach _ _, rfl⟩
  have hcardS : S.card ≤ (A.erase H₀).card :=
    (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans (Finset.card_filter_le _ _)
  exact (Finset.card_le_card hsub).trans_lt (hcardS.trans_lt (Finset.card_erase_lt_of_mem hH₀))

private lemma eval_neg_one_pow_succ_sub {d₀ d : ℕ} (hd : d₀ + 1 = d) (p q : Polynomial ℤ) :
    (-1 : ℤ) ^ d * (p - q).eval (-1) =
      (-1 : ℤ) ^ d * p.eval (-1) + (-1 : ℤ) ^ d₀ * q.eval (-1) := by
  rw [Polynomial.eval_sub, show d = d₀ + 1 by omega, pow_succ]; ring

private lemma eval_one_pow_succ_sub {d₀ d : ℕ} (hd : d₀ + 1 = d) (p q : Polynomial ℤ) :
    (-1 : ℤ) ^ d * (p - q).eval 1 =
      (-1 : ℤ) ^ d * p.eval 1 + (-1 : ℤ) ^ d₀ * q.eval 1 := by
  rw [Polynomial.eval_sub, show d = d₀ + 1 by omega, pow_succ]; ring

private lemma arrangementRegionCount_eq_eval_neg_one_aux :
    ∀ (n : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (A : Finset (AffineHyperplane ℝ V)), A.card ≤ n →
      (arrangementRegionCount A : ℤ) = (-1 : ℤ) ^ finrank ℝ V * (charPolySet A).eval (-1) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ A hle
    have hempty : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst hempty
    rw [arrangementRegionCount_empty, charPolySet_empty, Polynomial.eval_X_pow, ← mul_pow]
    simp
  | succ n ih =>
    intro V _ _ _ A hle
    classical
    by_cases hempty : A = ∅
    · subst hempty
      rw [arrangementRegionCount_empty, charPolySet_empty, Polynomial.eval_X_pow, ← mul_pow]
      simp
    · obtain ⟨H₀, hH₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hcard_erase : (A.erase H₀).card ≤ n := by
        rw [Finset.card_erase_of_mem hH₀]
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨H₀, hH₀⟩
        omega
      obtain ⟨p₀⟩ := (inferInstance : Nonempty ↥H₀)
      let e : ↥H₀ ≃ᵃ[ℝ] ↥H₀.direction := (AffineEquiv.vaddConst ℝ p₀).symm
      have he_cont : Continuous e := by
        change Continuous fun x : ↥H₀ ↦ (⟨x.1 - p₀.1, _⟩ : ↥H₀.direction)
        exact (continuous_subtype_val.sub continuous_const).subtype_mk _
      have he_symm_cont : Continuous e.symm := by
        change Continuous fun v : ↥H₀.direction ↦ (⟨v.1 + p₀.1, _⟩ : ↥H₀)
        exact (continuous_subtype_val.add continuous_const).subtype_mk _
      have hcard_rest : (restrictAlong A H₀ e).card ≤ n := by
        rw [restrictAlong_def, card_mapAffine]
        exact Nat.le_of_lt_succ ((card_restrictAffine_lt hH₀).trans_le hle)
      have ih_erase := ih (A.erase H₀) hcard_erase
      have ih_rest := ih (restrictAlong A H₀ e) hcard_rest
      rw [restrictAlong_def, arrangementRegionCount_mapAffine e he_cont he_symm_cont,
        charPolySet_mapAffine] at ih_rest
      rw [arrangementRegionCount_eq_add hH₀, Nat.cast_add, ih_erase, ih_rest,
        charPolySet_eq_sub hH₀]
      exact (eval_neg_one_pow_succ_sub H₀.finrank_direction_add_one
        (charPolySet (A.erase H₀)) (charPolySet (restrictAffine A H₀))).symm

/-- **Zaslavsky's Region-Counting Formula**: for any finite real affine hyperplane arrangement `A`
in a finite-dimensional real normed space `V`,
`(arrangementRegionCount A : ℤ) = (-1) ^ finrank ℝ V * (charPolySet A).eval (-1)`. -/
theorem arrangementRegionCount_eq_eval_neg_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : Finset (AffineHyperplane ℝ V)) :
    (arrangementRegionCount A : ℤ) = (-1 : ℤ) ^ finrank ℝ V * (charPolySet A).eval (-1) :=
  arrangementRegionCount_eq_eval_neg_one_aux A.card A le_rfl

private lemma arrangementRelBoundedRegionCount_eq_eval_one_aux :
    ∀ (n : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (A : Finset (AffineHyperplane ℝ V)), A.card ≤ n →
      (arrangementRelBoundedRegionCount A : ℤ) =
        (-1 : ℤ) ^ arrangementRank A * (charPolySet A).eval 1 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ A hle
    have hempty : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst hempty
    rw [arrangementRelBoundedRegionCount_empty, arrangementRank_empty, charPolySet_empty,
      Polynomial.eval_X_pow]
    simp
  | succ n ih =>
    intro V _ _ _ A hle
    classical
    by_cases hempty : A = ∅
    · subst hempty
      rw [arrangementRelBoundedRegionCount_empty, arrangementRank_empty, charPolySet_empty,
        Polynomial.eval_X_pow]
      simp
    · obtain ⟨H₀, hH₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hcard_erase : (A.erase H₀).card ≤ n := by
        rw [Finset.card_erase_of_mem hH₀]
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨H₀, hH₀⟩
        omega
      obtain ⟨p₀⟩ := (inferInstance : Nonempty ↥H₀)
      let e : ↥H₀ ≃ᵃ[ℝ] ↥H₀.direction := (AffineEquiv.vaddConst ℝ p₀).symm
      have he_cont : Continuous e := by
        change Continuous fun x : ↥H₀ ↦ (⟨x.1 - p₀.1, _⟩ : ↥H₀.direction)
        exact (continuous_subtype_val.sub continuous_const).subtype_mk _
      have he_symm_cont : Continuous e.symm := by
        change Continuous fun v : ↥H₀.direction ↦ (⟨v.1 + p₀.1, _⟩ : ↥H₀)
        exact (continuous_subtype_val.add continuous_const).subtype_mk _
      have hcard_rest : (restrictAlong A H₀ e).card ≤ n := by
        rw [restrictAlong_def, card_mapAffine]
        exact Nat.le_of_lt_succ ((card_restrictAffine_lt hH₀).trans_le hle)
      have ih_erase := ih (A.erase H₀) hcard_erase
      have ih_rest := ih (restrictAlong A H₀ e) hcard_rest
      rw [restrictAlong_def, arrangementRelBoundedRegionCount_mapAffine e he_cont he_symm_cont,
        arrangementRank_mapAffine, charPolySet_mapAffine] at ih_rest
      by_cases hline : arrangementLineality (A.erase H₀) ≤ H₀.direction
      · rw [arrangementRelBoundedRegionCount_eq_add hH₀ hline, Nat.cast_add, ih_erase, ih_rest,
          ← arrangementRank_erase_eq_of_le hH₀ hline, charPolySet_eq_sub hH₀]
        exact (eval_one_pow_succ_sub (arrangementRank_restrictAffine_add_one hH₀)
          (charPolySet (A.erase H₀)) (charPolySet (restrictAffine A H₀))).symm
      · have hrel0 := arrangementRelBoundedRegionCount_eq_zero_of_not_le hH₀ hline
        have heq_cnt := arrangementRelBoundedRegionCount_erase_eq_restrict_of_not_le hH₀ hline
        have heq_rank := arrangementRank_restrictAffine_eq_erase_of_not_le hH₀ hline
        have hpoly_eq : (charPolySet (A.erase H₀)).eval 1 =
            (charPolySet (restrictAffine A H₀)).eval 1 := by
          have h1 : (-1 : ℤ) ^ arrangementRank (A.erase H₀) *
              (charPolySet (A.erase H₀)).eval 1 =
              (-1 : ℤ) ^ arrangementRank (A.erase H₀) *
              (charPolySet (restrictAffine A H₀)).eval 1 := by
            rw [← ih_erase, ← heq_rank, ← ih_rest, heq_cnt]
          have hpow_ne : ((-1 : ℤ) ^ arrangementRank (A.erase H₀)) ≠ 0 := by positivity
          exact mul_left_cancel₀ hpow_ne h1
        rw [hrel0, charPolySet_eq_sub hH₀, Polynomial.eval_sub, hpoly_eq, sub_self, mul_zero,
          Nat.cast_zero]

/-- **Zaslavsky's Relatively Bounded Region Formula**:
`(arrangementRelBoundedRegionCount A : ℤ) = (-1) ^ arrangementRank A * (charPolySet A).eval 1`. -/
theorem arrangementRelBoundedRegionCount_eq_eval_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : Finset (AffineHyperplane ℝ V)) :
    (arrangementRelBoundedRegionCount A : ℤ) =
      (-1 : ℤ) ^ arrangementRank A * (charPolySet A).eval 1 :=
  arrangementRelBoundedRegionCount_eq_eval_one_aux A.card A le_rfl

/-- For an essential finite real affine arrangement `A`,
`(arrangementBoundedRegionCount A : ℤ) = (-1) ^ finrank ℝ V * (charPolySet A).eval 1`. -/
theorem arrangementBoundedRegionCount_eq_eval_one_of_isEssential {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : Finset (AffineHyperplane ℝ V)} (hess : IsEssentialArrangement A) :
    (arrangementBoundedRegionCount A : ℤ) =
      (-1 : ℤ) ^ finrank ℝ V * (charPolySet A).eval 1 := by
  rw [arrangementBoundedRegionCount_eq_relBounded hess,
    arrangementRelBoundedRegionCount_eq_eval_one,
    arrangementRank_eq_finrank hess]

/-- **Zaslavsky's Theorem** for finite real affine hyperplane arrangements `A` in a
finite-dimensional real normed space `V`:
1. `(arrangementRegionCount A : ℤ) = (-1) ^ finrank ℝ V * (charPolySet A).eval (-1)`,
2. `(arrangementRelBoundedRegionCount A : ℤ) = (-1) ^ arrangementRank A * (charPolySet A).eval 1`,
3. for essential `A`,
   `(arrangementBoundedRegionCount A : ℤ) = (-1) ^ finrank ℝ V * (charPolySet A).eval 1`, and
4. for non-essential `A`, `arrangementBoundedRegionCount A = 0`. -/
theorem zaslavsky_arrangementRegionCount_charPoly {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : Finset (AffineHyperplane ℝ V)) :
    (arrangementRegionCount A : ℤ) =
        (-1 : ℤ) ^ finrank ℝ V * (charPolySet A).eval (-1) ∧
      (arrangementRelBoundedRegionCount A : ℤ) =
        (-1 : ℤ) ^ arrangementRank A * (charPolySet A).eval 1 ∧
      (IsEssentialArrangement A →
        (arrangementBoundedRegionCount A : ℤ) =
          (-1 : ℤ) ^ finrank ℝ V * (charPolySet A).eval 1) ∧
      (¬ IsEssentialArrangement A → arrangementBoundedRegionCount A = 0) :=
  ⟨arrangementRegionCount_eq_eval_neg_one A,
    arrangementRelBoundedRegionCount_eq_eval_one A,
    fun hess ↦ arrangementBoundedRegionCount_eq_eval_one_of_isEssential hess,
    fun hnot ↦ arrangementBoundedRegionCount_eq_zero_of_not_isEssential hnot⟩

end ZaslavskyMain

/-! ### 4. Concrete positive and negative sharpness witnesses in `Fin 2 → ℝ` -/

section Witnesses

private lemma proj_real_fin2_ne_zero (i : Fin 2) :
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i : Module.Dual ℝ (Fin 2 → ℝ)) ≠ 0 :=
  fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single i (1 : ℝ))
  simp [Pi.single_eq_same] at this

private lemma sum_real_fin2_ne_zero :
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 :
      Module.Dual ℝ (Fin 2 → ℝ))) ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single (0 : Fin 2) (1 : ℝ))
  simp [Pi.single_eq_same] at this

/-- Coordinate line `{x : Fin 2 → ℝ | x 0 = 0}` in `ℝ²`. -/
noncomputable def realLineXZero : AffineHyperplane ℝ (Fin 2 → ℝ) :=
  .mkOfDual (proj_real_fin2_ne_zero 0) 0

@[simp]
theorem mem_realLineXZero_iff (x : Fin 2 → ℝ) : x ∈ realLineXZero ↔ x 0 = 0 := by
  simp [realLineXZero]

/-- Shifted coordinate line `{x : Fin 2 → ℝ | x 0 = 1}` in `ℝ²`. -/
noncomputable def realLineXOne : AffineHyperplane ℝ (Fin 2 → ℝ) :=
  .mkOfDual (proj_real_fin2_ne_zero 0) 1

@[simp]
theorem mem_realLineXOne_iff (x : Fin 2 → ℝ) : x ∈ realLineXOne ↔ x 0 = 1 := by
  simp [realLineXOne]

/-- Coordinate line `{x : Fin 2 → ℝ | x 1 = 0}` in `ℝ²`. -/
noncomputable def realLineYZero : AffineHyperplane ℝ (Fin 2 → ℝ) :=
  .mkOfDual (proj_real_fin2_ne_zero 1) 0

@[simp]
theorem mem_realLineYZero_iff (x : Fin 2 → ℝ) : x ∈ realLineYZero ↔ x 1 = 0 := by
  simp [realLineYZero]

/-- Diagonal line `{x : Fin 2 → ℝ | x 0 + x 1 = 1}` in `ℝ²`. -/
noncomputable def realLineSumOne : AffineHyperplane ℝ (Fin 2 → ℝ) :=
  .mkOfDual sum_real_fin2_ne_zero 1

@[simp]
theorem mem_realLineSumOne_iff (x : Fin 2 → ℝ) : x ∈ realLineSumOne ↔ x 0 + x 1 = 1 := by
  simp [realLineSumOne]

/-- Essential triangle arrangement `{x = 0, y = 0, x + y = 1}` in `ℝ²`. -/
noncomputable def triangleArrangement : Finset (AffineHyperplane ℝ (Fin 2 → ℝ)) := by
  classical exact {realLineXZero, realLineYZero, realLineSumOne}

@[simp]
theorem mem_triangleArrangement_iff (H : AffineHyperplane ℝ (Fin 2 → ℝ)) :
    H ∈ triangleArrangement ↔ H = realLineXZero ∨ H = realLineYZero ∨ H = realLineSumOne := by
  classical simp [triangleArrangement]

/-- Non-essential parallel lines `{x = 0, x = 1}` in `ℝ²`. -/
noncomputable def parallelLinesArrangement : Finset (AffineHyperplane ℝ (Fin 2 → ℝ)) := by
  classical exact {realLineXZero, realLineXOne}

@[simp]
theorem mem_parallelLinesArrangement_iff (H : AffineHyperplane ℝ (Fin 2 → ℝ)) :
    H ∈ parallelLinesArrangement ↔ H = realLineXZero ∨ H = realLineXOne := by
  classical simp [parallelLinesArrangement]

private lemma realLineXZero_ne_realLineXOne : realLineXZero ≠ realLineXOne := fun h ↦ by
  have h0 : (0 : Fin 2 → ℝ) ∈ realLineXZero := by simp
  rw [h] at h0; simp at h0

private lemma realLineXZero_ne_realLineYZero : realLineXZero ≠ realLineYZero := fun h ↦ by
  have h1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ∈ realLineXZero := by simp
  rw [h] at h1; simp at h1

private lemma realLineXZero_ne_realLineSumOne : realLineXZero ≠ realLineSumOne := fun h ↦ by
  have h0 : (0 : Fin 2 → ℝ) ∈ realLineXZero := by simp
  rw [h] at h0; simp at h0

private lemma realLineYZero_ne_realLineSumOne : realLineYZero ≠ realLineSumOne := fun h ↦ by
  have h0 : (0 : Fin 2 → ℝ) ∈ realLineYZero := by simp
  rw [h] at h0; simp at h0

private lemma finrank_direction_realLine (H : AffineHyperplane ℝ (Fin 2 → ℝ)) :
    finrank ℝ H.direction = 1 := by
  have h1 := H.finrank_direction_add_one; rw [Module.finrank_fin_fun] at h1; omega

/-- Positive witness: `triangleArrangement` is essential in `Fin 2 → ℝ`. -/
theorem isEssentialArrangement_triangleArrangement :
    IsEssentialArrangement triangleArrangement := by
  classical
  rw [isEssentialArrangement_iff, eq_bot_iff]
  intro v hv
  have hvx : v ∈ realLineXZero.direction :=
    (mem_arrangementLineality_iff.mp hv) realLineXZero (by simp)
  have hvy : v ∈ realLineYZero.direction :=
    (mem_arrangementLineality_iff.mp hv) realLineYZero (by simp)
  simp only [realLineXZero, realLineYZero, AffineHyperplane.direction_mkOfDual,
    LinearMap.mem_ker, LinearMap.proj_apply] at hvx hvy
  ext i; fin_cases i <;> simp [hvx, hvy]

/-- Characteristic polynomial of `triangleArrangement` is `X^2 - 3X + 3`. -/
theorem charPolySet_triangleArrangement :
    charPolySet triangleArrangement = Polynomial.X ^ 2 - 3 * Polynomial.X + 3 := by
  classical
  have hmemS : realLineSumOne ∈ triangleArrangement := by simp
  have heraseS : triangleArrangement.erase realLineSumOne = {realLineXZero, realLineYZero} := by
    ext H
    simp only [Finset.mem_erase, triangleArrangement, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hne rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨realLineXZero_ne_realLineSumOne, Or.inl rfl⟩
      · exact ⟨realLineYZero_ne_realLineSumOne, Or.inr (Or.inl rfl)⟩
  have hmemX : realLineXZero ∈ ({realLineXZero, realLineYZero} :
      Finset (AffineHyperplane ℝ (Fin 2 → ℝ))) := by simp
  have heraseX : ({realLineXZero, realLineYZero} :
      Finset (AffineHyperplane ℝ (Fin 2 → ℝ))).erase realLineXZero = {realLineYZero} := by
    ext H; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_left hn, fun h ↦ ⟨h ▸ realLineXZero_ne_realLineYZero.symm,
      Or.inr h⟩⟩
  have hXY_inter : ((realLineXZero : Set (Fin 2 → ℝ)) ∩
      (realLineYZero : Set (Fin 2 → ℝ))).Nonempty := ⟨0, by simp, by simp⟩
  have hrestXY : restrictAffine ({realLineXZero, realLineYZero} :
      Finset (AffineHyperplane ℝ (Fin 2 → ℝ))) realLineXZero =
      {restrictHyperplane realLineXZero_ne_realLineYZero.symm hXY_inter} := by
    ext K'; simp only [mem_restrictAffine_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨H, hH, hne, _, hEq⟩ ↦ hH.elim (fun h ↦ (hne h).elim) fun h ↦ by
        subst h; exact hEq.symm,
      fun h ↦ ⟨realLineYZero, Or.inr rfl, realLineXZero_ne_realLineYZero.symm, hXY_inter, h.symm⟩⟩
  have hpolyXY : charPolySet ({realLineXZero, realLineYZero} :
      Finset (AffineHyperplane ℝ (Fin 2 → ℝ))) = (Polynomial.X - 1) ^ 2 := by
    rw [charPolySet_eq_sub hmemX, heraseX, hrestXY, charPolySet_singleton, charPolySet_singleton,
      Module.finrank_fin_fun, finrank_direction_realLine]; ring
  have hSX_inter : ((realLineSumOne : Set (Fin 2 → ℝ)) ∩
      (realLineXZero : Set (Fin 2 → ℝ))).Nonempty := ⟨![0, 1], by simp, by simp⟩
  have hSY_inter : ((realLineSumOne : Set (Fin 2 → ℝ)) ∩
      (realLineYZero : Set (Fin 2 → ℝ))).Nonempty := ⟨![1, 0], by simp, by simp⟩
  let Kx := restrictHyperplane realLineXZero_ne_realLineSumOne hSX_inter
  let Ky := restrictHyperplane realLineYZero_ne_realLineSumOne hSY_inter
  have hKx_ne_Ky : Kx ≠ Ky := fun h ↦ by
    have hp : (⟨![0, 1], by simp⟩ : ↥realLineSumOne) ∈ Kx := by simp [Kx]
    rw [h] at hp; simp [Ky] at hp
  have hrestS : restrictAffine triangleArrangement realLineSumOne = {Kx, Ky} := by
    ext K'; simp only [mem_restrictAffine_iff, triangleArrangement, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨H, rfl | rfl | rfl, hne, _, hEq⟩
      · exact Or.inl hEq.symm
      · exact Or.inr hEq.symm
      · exact (hne rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨realLineXZero, Or.inl rfl, realLineXZero_ne_realLineSumOne, hSX_inter, rfl⟩
      · exact ⟨realLineYZero, Or.inr (Or.inl rfl), realLineYZero_ne_realLineSumOne, hSY_inter, rfl⟩
  have hKxKy_disj : Disjoint (Kx : Set ↥realLineSumOne) (Ky : Set ↥realLineSumOne) := by
    rw [Set.disjoint_left]; intro p hpX hpY
    have h0 : p.1 0 = 0 := by simpa [Kx] using hpX
    have h1 : p.1 1 = 0 := by simpa [Ky] using hpY
    have hsum : p.1 0 + p.1 1 = 1 := (mem_realLineSumOne_iff _).mp p.2
    linarith
  have hrest_Kx : restrictAffine ({Kx, Ky} : Finset (AffineHyperplane ℝ ↥realLineSumOne)) Kx =
      ∅ := by
    ext M; simp only [mem_restrictAffine_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_exists]
    rintro H ⟨rfl | rfl, hne, hinter, _⟩
    · exact hne rfl
    · obtain ⟨p, hpX, hpY⟩ := hinter; exact Set.disjoint_left.mp hKxKy_disj hpX hpY
  have herase_Kx : ({Kx, Ky} : Finset (AffineHyperplane ℝ ↥realLineSumOne)).erase Kx = {Ky} := by
    ext H; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_left hn, fun h ↦ ⟨h ▸ hKx_ne_Ky.symm, Or.inr h⟩⟩
  have hdim_Kx : finrank ℝ Kx.direction = 0 := by
    have h1 := Kx.finrank_direction_add_one; rw [finrank_direction_realLine] at h1; omega
  have hpolyS : charPolySet (restrictAffine triangleArrangement realLineSumOne) =
      Polynomial.X - 2 := by
    rw [hrestS, charPolySet_eq_sub (Finset.mem_insert_self Kx {Ky}), herase_Kx, hrest_Kx,
      charPolySet_singleton, charPolySet_empty, finrank_direction_realLine, hdim_Kx, pow_zero,
      pow_one]; ring
  rw [charPolySet_eq_sub hmemS, heraseS, hpolyXY, hpolyS]; ring

/-- `triangleArrangement` has `7` regions and `1` bounded region. -/
theorem arrangementRegionCount_triangleArrangement :
    arrangementRegionCount triangleArrangement = 7 ∧
      arrangementBoundedRegionCount triangleArrangement = 1 := by
  have hz := zaslavsky_arrangementRegionCount_charPoly triangleArrangement
  have h1 : (arrangementRegionCount triangleArrangement : ℤ) = 7 := by
    rw [hz.1, charPolySet_triangleArrangement, Module.finrank_fin_fun]; norm_num
  have h2 : (arrangementBoundedRegionCount triangleArrangement : ℤ) = 1 := by
    rw [hz.2.2.1 isEssentialArrangement_triangleArrangement, charPolySet_triangleArrangement,
      Module.finrank_fin_fun]; norm_num
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Negative/sharpness witness: `parallelLinesArrangement` is not essential and has rank `1`. -/
theorem not_isEssentialArrangement_parallelLinesArrangement :
    ¬ IsEssentialArrangement parallelLinesArrangement ∧
      arrangementRank parallelLinesArrangement = 1 := by
  classical
  have hline : arrangementLineality parallelLinesArrangement = realLineXZero.direction := by
    ext v; simp only [mem_arrangementLineality_iff, parallelLinesArrangement, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h ↦ h realLineXZero (Or.inl rfl), fun hv H hH ↦ ?_⟩
    rcases hH with rfl | rfl
    · exact hv
    · simpa [realLineXZero, realLineXOne] using hv
  refine ⟨?_, ?_⟩
  · rw [isEssentialArrangement_iff, hline]; intro hbot
    have hmem : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ∈ realLineXZero.direction := by
      simp [realLineXZero]
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrFun hmem 1; simp at this
  · rw [arrangementRank_def, hline]
    have h1 := Submodule.finrank_quotient_add_finrank realLineXZero.direction
    rw [finrank_direction_realLine, Module.finrank_fin_fun] at h1; omega

/-- Characteristic polynomial of `parallelLinesArrangement` is `X^2 - 2X`. -/
theorem charPolySet_parallelLinesArrangement :
    charPolySet parallelLinesArrangement = Polynomial.X ^ 2 - 2 * Polynomial.X := by
  classical
  have hmem : realLineXZero ∈ parallelLinesArrangement := by simp
  have herase : parallelLinesArrangement.erase realLineXZero = {realLineXOne} := by
    ext H; simp only [Finset.mem_erase, parallelLinesArrangement, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_left hn, fun h ↦ ⟨h ▸ realLineXZero_ne_realLineXOne.symm,
      Or.inr h⟩⟩
  have hrest : restrictAffine parallelLinesArrangement realLineXZero = ∅ := by
    ext K'; simp only [mem_restrictAffine_iff, parallelLinesArrangement, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_exists]
    rintro H ⟨rfl | rfl, hne, ⟨x, hx0, hx1⟩, _⟩
    · exact hne rfl
    · simp only [SetLike.mem_coe, realLineXZero, realLineXOne, AffineHyperplane.mem_mkOfDual_iff,
        LinearMap.proj_apply] at hx0 hx1; linarith
  rw [charPolySet_eq_sub hmem, herase, hrest, charPolySet_singleton, charPolySet_empty,
    Module.finrank_fin_fun, finrank_direction_realLine]; ring

/-- `parallelLinesArrangement` has `3` regions, `0` bounded regions, and `1` relatively bounded
region. -/
theorem arrangementRegionCount_parallelLinesArrangement :
    arrangementRegionCount parallelLinesArrangement = 3 ∧
      arrangementBoundedRegionCount parallelLinesArrangement = 0 ∧
      arrangementRelBoundedRegionCount parallelLinesArrangement = 1 := by
  have hz := zaslavsky_arrangementRegionCount_charPoly parallelLinesArrangement
  have hrank := not_isEssentialArrangement_parallelLinesArrangement
  have hr : (arrangementRegionCount parallelLinesArrangement : ℤ) = 3 := by
    rw [hz.1, charPolySet_parallelLinesArrangement, Module.finrank_fin_fun]; norm_num
  have hb : arrangementBoundedRegionCount parallelLinesArrangement = 0 := hz.2.2.2 hrank.1
  have hbrel : (arrangementRelBoundedRegionCount parallelLinesArrangement : ℤ) = 1 := by
    rw [hz.2.1, hrank.2, charPolySet_parallelLinesArrangement]; norm_num
  exact ⟨by exact_mod_cast hr, hb, by exact_mod_cast hbrel⟩

end Witnesses

end Combinatorics.ZaslavskyWhitneyEdmonds
