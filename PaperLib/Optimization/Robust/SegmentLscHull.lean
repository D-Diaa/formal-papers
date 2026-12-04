/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AbstractConvexity.Basic
public import PaperLib.Analysis.Convex.ApproxHermiteHadamard

import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Segment Lower Semicontinuity, Effective Domains, and Worst-Case Suprema

Unifies segment lower semicontinuity, difference-set convexity, and closed-segment lower bounds
(`Convex.IsSegmentLowerSemicontinuousOn`, `Convex.sub_self_convex`, and
`Convex.IsSegmentLowerSemicontinuousOn.bddBelow_segment`) with extended-real effective domains,
conical operations, properness, and epigraphs (`Convex.effectiveDomain`, `Convex.epigraph`,
`Convex.IsProper`, `TauCeti.convex_setOf_ne_top`, and `TauCeti.convex_epigraph_coe_mul_iff`)
under standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.Robust.IsEffectiveSegmentLsc`: extended-real functions never attaining `⊥`
  with convex real epigraph whose finite restriction is segment lower semicontinuous on
  `Convex.effectiveDomain`.

## Main results

* **Effective-domain calculus for conical sums and worst-case suprema**:
  `PaperLib.Optimization.Robust.effectiveDomain_add_smul`,
  `PaperLib.Optimization.Robust.effectiveDomain_finset_sum_ne_zero`,
  `PaperLib.Optimization.Robust.effectiveDomain_add_smul_robustCone_simp`,
  `PaperLib.Optimization.Robust.effectiveDomain_finset_sum_nonneg_filter`,
  `PaperLib.Optimization.Robust.isProper_finset_sum_pos_iff`,
  `PaperLib.Optimization.Robust.effectiveDomain_sup_of_ne_bot`,
  `PaperLib.Optimization.Robust.effectiveDomain_finset_sup'_of_ne_bot`,
  `PaperLib.Optimization.Robust.mem_effectiveDomain_iSup_iff_of_ne_bot`,
  `PaperLib.Optimization.Robust.effectiveDomain_iSup_subset_iInter`,
  `PaperLib.Optimization.Robust.bddAbove_toReal_range_of_mem_effectiveDomain_iSup`,
  `PaperLib.Optimization.Robust.toReal_iSup_eq_iSup_toReal_of_mem_effectiveDomain`,
  `PaperLib.Optimization.Robust.epigraph_iSup`.
* **Difference-set and effective-domain convexity**:
  `PaperLib.Optimization.Robust.convex_epigraph_add`,
  `PaperLib.Optimization.Robust.convex_effectiveDomain_of_convex_epigraph`,
  `PaperLib.Optimization.Robust.convex_sub_self_effectiveDomain`,
  `PaperLib.Optimization.Robust.convex_effectiveDomain_robustCone`,
  `PaperLib.Optimization.Robust.convex_sub_self_effectiveDomain_robustCone`,
  `PaperLib.Optimization.Robust.convex_effectiveDomain_iSup_of_convex_epigraph`,
  `PaperLib.Optimization.Robust.convex_sub_self_effectiveDomain_iSup`,
  `PaperLib.Optimization.Robust.convex_sub_self_iInter`.
* **Segment lower semicontinuity algebraic and lattice closure**:
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_const`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_empty`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_mono`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_add`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_const_mul_nonneg`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_const_smul_nonneg`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_finset_sum_nonneg`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_sup`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_inf`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_finset_sup'`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_iSup_of_bddAbove`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_iSup_closed`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_sSup_closed`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_robustConicalHull`,
  `PaperLib.Optimization.Robust.isSegmentLowerSemicontinuousOn_bddBelow_iSup_segment`,
  `PaperLib.Optimization.Robust.lowerSemicontinuousOn_isSegmentLowerSemicontinuousOn`.
* **Unified effective-domain segment lower semicontinuity**:
  `PaperLib.Optimization.Robust.isEffectiveSegmentLsc_iff`,
  `PaperLib.Optimization.Robust.IsEffectiveSegmentLsc.ne_bot`,
  `PaperLib.Optimization.Robust.IsEffectiveSegmentLsc.convex_epigraph`,
  `PaperLib.Optimization.Robust.IsEffectiveSegmentLsc.isSegmentLowerSemicontinuousOn`,
  `PaperLib.Optimization.Robust.IsEffectiveSegmentLsc.convex_effectiveDomain`,
  `PaperLib.Optimization.Robust.IsEffectiveSegmentLsc.bddBelow_segment`,
  `PaperLib.Optimization.Robust.isEffectiveSegmentLsc_const`,
  `PaperLib.Optimization.Robust.isEffectiveSegmentLsc_coe`,
  `PaperLib.Optimization.Robust.isEffectiveSegmentLsc_convex_sub_self`,
  `PaperLib.Optimization.Robust.isEffectiveSegmentLsc_add`,
  `PaperLib.Optimization.Robust.isEffectiveSegmentLsc_const_smul_pos`,
  `PaperLib.Optimization.Robust.IsEffectiveSegmentLsc.const_smul_nonneg`,
  `PaperLib.Optimization.Robust.isEffectiveSegmentLsc_robustCone`,
  `PaperLib.Optimization.Robust.isEffectiveSegmentLsc_iSup`.

## References

* R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series 28, Sections 4, 5, and
  7, ISBN 0-691-08069-0.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Section 3.2, ISBN 978-0-521-83378-3.

## Tags

convex analysis, segment lower semicontinuity, effective domain, epigraph, worst-case supremum,
conical hull
-/

public section

noncomputable section

open Set
open scoped Pointwise Topology

namespace PaperLib

namespace Optimization.Robust

section PrivateHelpers

private lemma segment_mem_convex {X : Type*} [AddCommMonoid X] [SMul ℝ X] {D : Set X}
    (hD : Convex ℝ D) {x y : X} (hx : x ∈ D) (hy : y ∈ D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    t • x + (1 - t) • y ∈ D :=
  hD hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)

private lemma lowerSemicontinuousOn_congr_fun {α β : Type*} [TopologicalSpace α] [Preorder β]
    {f g : α → β} {s : Set α} (hf : LowerSemicontinuousOn f s)
    (hfg : ∀ x ∈ s, f x = g x) :
    LowerSemicontinuousOn g s := by
  intro x hx
  have h' : LowerSemicontinuousWithinAt f s x := hf x hx
  exact h'.congr_of_eventuallyEq hx (eventually_nhdsWithin_of_forall hfg)

private lemma effectiveDomain_eq_setOf_ne_top {X : Type*} {f : X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) :
    Convex.effectiveDomain f = {x | f x ≠ ⊤} := by
  ext x
  simp [Convex.mem_effectiveDomain_iff, hf_bot x]

end PrivateHelpers

/-! ### 1. Effective-Domain Calculus for Conical Sums and Worst-Case Suprema -/

section EffectiveDomainCalculus

/-- The effective domain of a nonzero linear combination `(a : EReal) * f x + (b : EReal) * g x`
equals `Convex.effectiveDomain f ∩ Convex.effectiveDomain g`. -/
theorem effectiveDomain_add_smul {X : Type*} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (f g : X → EReal) :
    Convex.effectiveDomain (fun x ↦ (a : EReal) * f x + (b : EReal) * g x) =
      Convex.effectiveDomain f ∩ Convex.effectiveDomain g := by
  change Convex.effectiveDomain ((fun x ↦ (a : EReal) * f x) + (fun x ↦ (b : EReal) * g x)) = _
  rw [Convex.effectiveDomain_add, Convex.effectiveDomain_smul ha, Convex.effectiveDomain_smul hb]

/-- The effective domain of a finite sum of extended-real functions scaled by nonzero real
coefficients equals the intersection of the effective domains over the index finset. -/
theorem effectiveDomain_finset_sum_ne_zero {X ι : Type*} (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ i ∈ s, c i ≠ 0) (f : ι → X → EReal) :
    Convex.effectiveDomain (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x) =
      ⋂ i ∈ s, Convex.effectiveDomain (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [Convex.mem_effectiveDomain_iff]
  | insert a s ha ih =>
    have hc_a : c a ≠ 0 := hc a (Finset.mem_insert_self a s)
    have hc_s : ∀ i ∈ s, c i ≠ 0 := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, (c i : EReal) * f i x) =
        (fun x ↦ (c a : EReal) * f a x) + (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x) := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun, Convex.effectiveDomain_add, Convex.effectiveDomain_smul hc_a, ih hc_s]
    ext x
    simp [Finset.mem_insert]

/-- For strictly positive coefficients on a finset `s`, the effective domain of the conical
combination `∑ i ∈ s, (c i : EReal) * f i x` simplifies to `⋂ i ∈ s, Convex.effectiveDomain (f i)`.
-/
@[simp]
theorem effectiveDomain_add_smul_robustCone_simp {X ι : Type*} (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 < c i) (f : ι → X → EReal) :
    Convex.effectiveDomain (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x) =
      ⋂ i ∈ s, Convex.effectiveDomain (f i) :=
  effectiveDomain_finset_sum_ne_zero s (fun i hi ↦ (hc i hi).ne') f

/-- For nonnegative weights on a finset `s`, zero-weight terms vanish in `EReal`, so the
effective domain of the conical combination equals the intersection of effective domains over
`s.filter (fun i ↦ 0 < c i)`. -/
theorem effectiveDomain_finset_sum_nonneg_filter {X ι : Type*} (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (f : ι → X → EReal) [DecidablePred fun i ↦ 0 < c i] :
    Convex.effectiveDomain (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x) =
      ⋂ i ∈ s.filter (fun i ↦ 0 < c i), Convex.effectiveDomain (f i) := by
  have hsum : (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x) =
      fun x ↦ ∑ i ∈ s.filter (fun i ↦ 0 < c i), (c i : EReal) * f i x := by
    ext x
    refine (Finset.sum_subset (Finset.filter_subset _ s) ?_).symm
    intro i hi hni
    simp only [Finset.mem_filter, hi, true_and, not_lt] at hni
    have hci : c i = 0 := le_antisymm hni (hc i hi)
    simp [hci]
  rw [hsum]
  exact effectiveDomain_add_smul_robustCone_simp (s.filter fun i ↦ 0 < c i)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) f

/-- A strictly positive conical combination of extended-real functions is proper if and only if
the intersection of their effective domains over `s` is nonempty. -/
theorem isProper_finset_sum_pos_iff {X ι : Type*} (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 < c i) (f : ι → X → EReal) :
    Convex.IsProper (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x) ↔
      (⋂ i ∈ s, Convex.effectiveDomain (f i)).Nonempty := by
  rw [Convex.isProper_def, effectiveDomain_add_smul_robustCone_simp s hc f]

/-- When neither `f` nor `g` attains `⊥`, the effective domain of `fun x ↦ f x ⊔ g x` equals
`Convex.effectiveDomain f ∩ Convex.effectiveDomain g`. -/
theorem effectiveDomain_sup_of_ne_bot {X : Type*} {f g : X → EReal}
    (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) :
    Convex.effectiveDomain (fun x ↦ f x ⊔ g x) =
      Convex.effectiveDomain f ∩ Convex.effectiveDomain g := by
  ext x
  simp only [Convex.mem_effectiveDomain_iff, mem_inter_iff, ne_eq]
  constructor
  · rintro ⟨_, htop⟩
    have hlt : f x ⊔ g x < ⊤ := lt_top_iff_ne_top.mpr htop
    rw [sup_lt_iff] at hlt
    exact ⟨⟨hf x, hlt.1.ne⟩, ⟨hg x, hlt.2.ne⟩⟩
  · rintro ⟨⟨_, hft⟩, ⟨_, hgt⟩⟩
    refine ⟨ne_bot_of_le_ne_bot (hf x) le_sup_left, ?_⟩
    exact (sup_lt_iff.mpr ⟨lt_top_iff_ne_top.mpr hft, lt_top_iff_ne_top.mpr hgt⟩).ne

/-- When `s` is a nonempty finset and no `f i` attains `⊥`, the effective domain of the finite
pointwise supremum `s.sup' hs (fun i ↦ f i x)` equals `⋂ i ∈ s, Convex.effectiveDomain (f i)`. -/
theorem effectiveDomain_finset_sup'_of_ne_bot {X ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → X → EReal) (hf : ∀ i ∈ s, ∀ x, f i x ≠ ⊥) :
    Convex.effectiveDomain (fun x ↦ s.sup' hs (fun i ↦ f i x)) =
      ⋂ i ∈ s, Convex.effectiveDomain (f i) := by
  ext x
  simp only [Convex.mem_effectiveDomain_iff, mem_iInter, ne_eq]
  constructor
  · rintro ⟨_, htop⟩ i hi
    refine ⟨hf i hi x, ?_⟩
    exact ((Finset.le_sup' (fun j ↦ f j x) hi).trans_lt (lt_top_iff_ne_top.mpr htop)).ne
  · intro h
    have ⟨i₀, hi₀⟩ := hs
    refine ⟨ne_bot_of_le_ne_bot (hf i₀ hi₀ x) (Finset.le_sup' (fun j ↦ f j x) hi₀), ?_⟩
    obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ f j x)
    rw [hsup]
    exact (h m hm).2

/-- For a nonempty family `f : ι → X → EReal` never taking `⊥`, a point `x` lies in the
effective domain of `fun y ↦ ⨆ i, f i y` if and only if `{f i x | i : ι}` admits a finite real
upper bound. -/
theorem mem_effectiveDomain_iSup_iff_of_ne_bot {X : Type*} {ι : Sort*} [Nonempty ι]
    {f : ι → X → EReal} (hf : ∀ i x, f i x ≠ ⊥) (x : X) :
    x ∈ Convex.effectiveDomain (fun y ↦ ⨆ i, f i y) ↔
      ∃ M : ℝ, ∀ i, f i x ≤ (M : EReal) := by
  rw [Convex.mem_effectiveDomain_iff]
  constructor
  · rintro ⟨hbot, htop⟩
    refine ⟨(⨆ i, f i x).toReal, fun i ↦ ?_⟩
    have heq : ((⨆ i, f i x).toReal : EReal) = ⨆ i, f i x := EReal.coe_toReal htop hbot
    rw [heq]
    exact le_iSup (fun j ↦ f j x) i
  · rintro ⟨M, hM⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hbot : (⨆ i, f i x) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (hf i₀ x) (le_iSup (fun j ↦ f j x) i₀)
    have htop : (⨆ i, f i x) ≠ ⊤ :=
      ((iSup_le hM).trans_lt (EReal.coe_lt_top M)).ne
    exact ⟨hbot, htop⟩

/-- When no `f i` attains `⊥`, the effective domain of `fun x ↦ ⨆ i, f i x` is contained in the
intersection `⋂ i, Convex.effectiveDomain (f i)`. -/
theorem effectiveDomain_iSup_subset_iInter {X : Type*} {ι : Sort*} {f : ι → X → EReal}
    (hf : ∀ i x, f i x ≠ ⊥) :
    Convex.effectiveDomain (fun x ↦ ⨆ i, f i x) ⊆ ⋂ i, Convex.effectiveDomain (f i) := by
  intro x hx
  rw [Convex.mem_effectiveDomain_iff] at hx
  rw [mem_iInter]
  intro i
  rw [Convex.mem_effectiveDomain_iff]
  exact ⟨hf i x, ((le_iSup (fun j ↦ f j x) i).trans_lt (lt_top_iff_ne_top.mpr hx.2)).ne⟩

/-- At any point `z` in the effective domain of `fun x ↦ ⨆ i, f i x` where no `f i` attains `⊥`,
the real values `fun i ↦ (f i z).toReal` are bounded above. -/
theorem bddAbove_toReal_range_of_mem_effectiveDomain_iSup {X : Type*} {ι : Sort*} [Nonempty ι]
    {f : ι → X → EReal} (hf : ∀ i x, f i x ≠ ⊥) {z : X}
    (hz : z ∈ Convex.effectiveDomain (fun x ↦ ⨆ i, f i x)) :
    BddAbove (Set.range fun i ↦ (f i z).toReal) := by
  obtain ⟨M, hM⟩ := (mem_effectiveDomain_iSup_iff_of_ne_bot hf z).mp hz
  refine ⟨M, ?_⟩
  rintro _ ⟨i, rfl⟩
  simpa only [EReal.toReal_coe] using
    EReal.toReal_le_toReal (hM i) (hf i z) (EReal.coe_ne_top M)

/-- At any point `z` in the effective domain of `fun x ↦ ⨆ i, f i x` where no `f i` attains `⊥`,
`(⨆ i, f i z).toReal` coincides with the real supremum `⨆ i, (f i z).toReal`. -/
theorem toReal_iSup_eq_iSup_toReal_of_mem_effectiveDomain {X : Type*} {ι : Sort*} [Nonempty ι]
    {f : ι → X → EReal} (hf : ∀ i x, f i x ≠ ⊥) {z : X}
    (hz : z ∈ Convex.effectiveDomain (fun x ↦ ⨆ i, f i x)) :
    (⨆ i, f i z).toReal = ⨆ i, (f i z).toReal := by
  have hbdd := bddAbove_toReal_range_of_mem_effectiveDomain_iSup hf hz
  have hsub := effectiveDomain_iSup_subset_iInter hf
  refine le_antisymm ?_ ?_
  · set u : ℝ := ⨆ i, (f i z).toReal
    have hle_u : ∀ i, f i z ≤ (u : EReal) := by
      intro i
      have hzi := mem_iInter.mp (hsub hz) i
      rw [Convex.mem_effectiveDomain_iff] at hzi
      rw [← EReal.coe_toReal hzi.2 hzi.1, EReal.coe_le_coe_iff]
      exact le_ciSup hbdd i
    rw [Convex.mem_effectiveDomain_iff] at hz
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal (iSup_le hle_u) hz.1 (EReal.coe_ne_top u)
  · rw [Convex.mem_effectiveDomain_iff] at hz
    exact ciSup_le fun i ↦ EReal.toReal_le_toReal (le_iSup (fun j ↦ f j z) i) (hf i z) hz.2

/-- The epigraph of an extended-real pointwise supremum is the intersection of the epigraphs of
its constituents. -/
theorem epigraph_iSup {X : Type*} {ι : Sort*} (f : ι → X → EReal) :
    Convex.epigraph (fun x ↦ ⨆ i, f i x) = ⋂ i, Convex.epigraph (f i) := by
  ext p
  simp [Convex.mem_epigraph_iff, iSup_le_iff]

end EffectiveDomainCalculus

/-! ### 2. Difference-Set and Effective-Domain Convexity -/

section DomainAndDifferenceConvexity

/-- The sum `f + g` of two extended-real functions never taking `⊥` with convex real epigraphs
has a convex real epigraph. -/
theorem convex_epigraph_add {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    {f g : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hf_epi : Convex ℝ (Convex.epigraph f)) (hg_epi : Convex ℝ (Convex.epigraph g)) :
    Convex ℝ (Convex.epigraph (f + g)) := by
  intro p hp q hq a b ha hb hab
  rw [Convex.mem_epigraph_iff, Pi.add_apply] at hp hq ⊢
  -- Step 1: Extract finite real values of `f` and `g` at `p.1` and `q.1`.
  have hp_fin := (EReal.add_ne_top_iff_ne_top₂ (hf_bot p.1) (hg_bot p.1)).mp
    (hp.trans_lt (EReal.coe_lt_top p.2)).ne
  have hq_fin := (EReal.add_ne_top_iff_ne_top₂ (hf_bot q.1) (hg_bot q.1)).mp
    (hq.trans_lt (EReal.coe_lt_top q.2)).ne
  set u₁ := (f p.1).toReal
  set v₁ := (g p.1).toReal
  set u₂ := (f q.1).toReal
  set v₂ := (g q.1).toReal
  have hu₁ : f p.1 = (u₁ : EReal) := (EReal.coe_toReal hp_fin.1 (hf_bot p.1)).symm
  have hv₁ : g p.1 = (v₁ : EReal) := (EReal.coe_toReal hp_fin.2 (hg_bot p.1)).symm
  have hu₂ : f q.1 = (u₂ : EReal) := (EReal.coe_toReal hq_fin.1 (hf_bot q.1)).symm
  have hv₂ : g q.1 = (v₂ : EReal) := (EReal.coe_toReal hq_fin.2 (hg_bot q.1)).symm
  -- Step 2: Apply epigraph convexity separately to `f` and `g` and combine.
  have hfu := hf_epi (Convex.mem_epigraph_iff (p := (p.1, u₁)).mpr hu₁.le)
    (Convex.mem_epigraph_iff (p := (q.1, u₂)).mpr hu₂.le) ha hb hab
  have hgv := hg_epi (Convex.mem_epigraph_iff (p := (p.1, v₁)).mpr hv₁.le)
    (Convex.mem_epigraph_iff (p := (q.1, v₂)).mpr hv₂.le) ha hb hab
  rw [Convex.mem_epigraph_iff] at hfu hgv
  have hp_le : u₁ + v₁ ≤ p.2 := by
    rwa [hu₁, hv₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
  have hq_le : u₂ + v₂ ≤ q.2 := by
    rwa [hu₂, hv₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
  calc
    f (a • p.1 + b • q.1) + g (a • p.1 + b • q.1)
        ≤ (a * u₁ + b * u₂ : ℝ) + (a * v₁ + b * v₂ : ℝ) := add_le_add hfu hgv
    _ = ((a * (u₁ + v₁) + b * (u₂ + v₂) : ℝ) : EReal) := by
          rw [← EReal.coe_add, mul_add, mul_add, add_add_add_comm]
    _ ≤ ((a * p.2 + b * q.2 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr
            (add_le_add (mul_le_mul_of_nonneg_left hp_le ha) (mul_le_mul_of_nonneg_left hq_le hb))

/-- If `f : X → EReal` never takes the value `⊥` and has a convex epigraph, then its effective
domain is convex. -/
theorem convex_effectiveDomain_of_convex_epigraph {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    {f : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hf_epi : Convex ℝ (Convex.epigraph f)) :
    Convex ℝ (Convex.effectiveDomain f) := by
  rw [effectiveDomain_eq_setOf_ne_top hf_bot]
  exact TauCeti.convex_setOf_ne_top hf_epi

/-- If `f : X → EReal` never takes `⊥` and has a convex epigraph, then the difference set
`Convex.effectiveDomain f - Convex.effectiveDomain f` is convex. -/
theorem convex_sub_self_effectiveDomain {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hf_epi : Convex ℝ (Convex.epigraph f)) :
    Convex ℝ (Convex.effectiveDomain f - Convex.effectiveDomain f) :=
  Convex.sub_self_convex (convex_effectiveDomain_of_convex_epigraph hf_bot hf_epi)

/-- A finite nonnegative conical combination of extended-real functions with convex effective
domains has a convex effective domain. -/
theorem convex_effectiveDomain_robustCone {X ι : Type*} [AddCommMonoid X] [SMul ℝ X]
    (s : Finset ι) {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) {f : ι → X → EReal}
    (hf : ∀ i ∈ s, Convex ℝ (Convex.effectiveDomain (f i))) :
    Convex ℝ (Convex.effectiveDomain (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x)) := by
  classical
  rw [effectiveDomain_finset_sum_nonneg_filter s hc f]
  exact convex_iInter₂ fun i hi ↦ hf i (Finset.mem_filter.mp hi).1

/-- The difference set of the effective domain of a finite nonnegative conical combination of
extended-real functions with convex effective domains is convex. -/
theorem convex_sub_self_effectiveDomain_robustCone {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    (s : Finset ι) {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) {f : ι → X → EReal}
    (hf : ∀ i ∈ s, Convex ℝ (Convex.effectiveDomain (f i))) :
    Convex ℝ (Convex.effectiveDomain (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x) -
      Convex.effectiveDomain (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x)) :=
  Convex.sub_self_convex (convex_effectiveDomain_robustCone s hc hf)

/-- If a family `f : ι → X → EReal` never takes `⊥` and every `f i` has a convex epigraph,
then `Convex.effectiveDomain (fun x ↦ ⨆ i, f i x)` is convex. -/
theorem convex_effectiveDomain_iSup_of_convex_epigraph {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    {ι : Sort*} {f : ι → X → EReal} (hf_bot : ∀ i x, f i x ≠ ⊥)
    (hf_epi : ∀ i, Convex ℝ (Convex.epigraph (f i))) :
    Convex ℝ (Convex.effectiveDomain (fun x ↦ ⨆ i, f i x)) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have hempty : Convex.effectiveDomain (fun x ↦ ⨆ i : ι, f i x) = ∅ := by
      ext x
      simp [Convex.mem_effectiveDomain_iff]
    rw [hempty]
    exact convex_empty
  | inr hne =>
    obtain ⟨i₀⟩ := hne
    refine convex_effectiveDomain_of_convex_epigraph (fun x ↦ ?_) ?_
    · exact ne_bot_of_le_ne_bot (hf_bot i₀ x) (le_iSup (fun j ↦ f j x) i₀)
    · rw [epigraph_iSup]
      exact convex_iInter hf_epi

/-- If a family `f : ι → X → EReal` never takes `⊥` and every `f i` has a convex epigraph,
then the difference set of the effective domain of `fun x ↦ ⨆ i, f i x` is convex. -/
theorem convex_sub_self_effectiveDomain_iSup {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ι : Sort*} {f : ι → X → EReal} (hf_bot : ∀ i x, f i x ≠ ⊥)
    (hf_epi : ∀ i, Convex ℝ (Convex.epigraph (f i))) :
    Convex ℝ (Convex.effectiveDomain (fun x ↦ ⨆ i, f i x) -
      Convex.effectiveDomain (fun x ↦ ⨆ i, f i x)) :=
  Convex.sub_self_convex (convex_effectiveDomain_iSup_of_convex_epigraph hf_bot hf_epi)

/-- The difference set `(⋂ i, D i) - (⋂ i, D i)` of an indexed intersection of convex sets is
convex. -/
theorem convex_sub_self_iInter {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ι : Sort*} {D : ι → Set X} (hD : ∀ i, Convex ℝ (D i)) :
    Convex ℝ ((⋂ i, D i) - (⋂ i, D i)) :=
  Convex.sub_self_convex (convex_iInter hD)

end DomainAndDifferenceConvexity

/-! ### 3. Segment Lower Semicontinuity Algebraic and Lattice Closure -/

section SegmentLscClosure

/-- Every constant real-valued function is segment lower semicontinuous on any set `D`. -/
theorem isSegmentLowerSemicontinuousOn_const {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (D : Set X) (c : ℝ) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun _ ↦ c) :=
  (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mpr fun _ _ _ _ ↦ lowerSemicontinuousOn_const

/-- Every real-valued function is vacuously segment lower semicontinuous on the empty set. -/
theorem isSegmentLowerSemicontinuousOn_empty {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (f : X → ℝ) :
    Convex.IsSegmentLowerSemicontinuousOn (∅ : Set X) f :=
  (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mpr fun _ hx ↦ False.elim hx

/-- Segment lower semicontinuity is downward monotone with respect to subset inclusion. -/
theorem isSegmentLowerSemicontinuousOn_mono {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {D₁ D₂ : Set X} {f : X → ℝ} (hsub : D₁ ⊆ D₂)
    (hf : Convex.IsSegmentLowerSemicontinuousOn D₂ f) :
    Convex.IsSegmentLowerSemicontinuousOn D₁ f :=
  (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mpr fun _ hx _ hy ↦
    (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp hf (hsub hx) (hsub hy)

/-- The pointwise sum of two segment lower semicontinuous functions on `D` is segment lower
semicontinuous on `D`. -/
theorem isSegmentLowerSemicontinuousOn_add {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {D : Set X} {f g : X → ℝ} (hf : Convex.IsSegmentLowerSemicontinuousOn D f)
    (hg : Convex.IsSegmentLowerSemicontinuousOn D g) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ f x + g x) :=
  (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mpr fun _ hx _ hy ↦
    ((Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp hf hx hy).add
      ((Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp hg hx hy)

/-- Scaling a segment lower semicontinuous function on `D` by a nonnegative constant `c`
preserves segment lower semicontinuity on `D`. -/
theorem isSegmentLowerSemicontinuousOn_const_mul_nonneg {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {D : Set X} {c : ℝ} (hc : 0 ≤ c) {f : X → ℝ}
    (hf : Convex.IsSegmentLowerSemicontinuousOn D f) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ c * f x) := by
  rw [Convex.isSegmentLowerSemicontinuousOn_iff] at hf ⊢
  intro x hx y hy
  have hcont : Continuous (fun r : ℝ ↦ c * r) := continuous_const.mul continuous_id'
  have hmono : Monotone (fun r : ℝ ↦ c * r) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
  exact hcont.comp_lowerSemicontinuousOn (hf hx hy) hmono

/-- Scalar multiplication by a nonnegative real constant preserves segment lower semicontinuity
on `D`. -/
theorem isSegmentLowerSemicontinuousOn_const_smul_nonneg {X : Type*} [AddCommMonoid X]
    [Module ℝ X] {D : Set X} {c : ℝ} (hc : 0 ≤ c) {f : X → ℝ}
    (hf : Convex.IsSegmentLowerSemicontinuousOn D f) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ c • f x) := by
  simpa only [smul_eq_mul] using isSegmentLowerSemicontinuousOn_const_mul_nonneg hc hf

/-- Any finite nonnegative conical combination of segment lower semicontinuous functions on `D`
is segment lower semicontinuous on `D`. -/
theorem isSegmentLowerSemicontinuousOn_finset_sum_nonneg {X ι : Type*} [AddCommMonoid X]
    [Module ℝ X] {D : Set X} (s : Finset ι) {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Convex.IsSegmentLowerSemicontinuousOn D (f i)) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ ∑ i ∈ s, c i * f i x) :=
  (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mpr fun _ hx _ hy ↦
    lowerSemicontinuousOn_sum fun i hi ↦
      (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp
        (isSegmentLowerSemicontinuousOn_const_mul_nonneg (hc i hi) (hf i hi)) hx hy

/-- The pointwise binary supremum of two segment lower semicontinuous functions on `D` is
segment lower semicontinuous on `D`. -/
theorem isSegmentLowerSemicontinuousOn_sup {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {D : Set X} {f g : X → ℝ} (hf : Convex.IsSegmentLowerSemicontinuousOn D f)
    (hg : Convex.IsSegmentLowerSemicontinuousOn D g) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ f x ⊔ g x) :=
  (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mpr fun _ hx _ hy ↦
    ((Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp hf hx hy).sup
      ((Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp hg hx hy)

/-- The pointwise binary infimum of two segment lower semicontinuous functions on `D` is
segment lower semicontinuous on `D`. -/
theorem isSegmentLowerSemicontinuousOn_inf {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {D : Set X} {f g : X → ℝ} (hf : Convex.IsSegmentLowerSemicontinuousOn D f)
    (hg : Convex.IsSegmentLowerSemicontinuousOn D g) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ f x ⊓ g x) :=
  (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mpr fun _ hx _ hy ↦
    ((Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp hf hx hy).inf
      ((Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp hg hx hy)

/-- A finite nonempty pointwise supremum of segment lower semicontinuous functions on `D` is
segment lower semicontinuous on `D`. -/
theorem isSegmentLowerSemicontinuousOn_finset_sup' {X ι : Type*} [AddCommMonoid X] [Module ℝ X]
    {D : Set X} (s : Finset ι) (hs : s.Nonempty) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Convex.IsSegmentLowerSemicontinuousOn D (f i)) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have hfun : (fun x ↦ (insert a s).sup' hs (fun i ↦ f i x)) =
          fun x ↦ f a x ⊔ s.sup' hs' (fun i ↦ f i x) := by
        ext x
        exact Finset.sup'_insert (f := fun i ↦ f i x) (H := hs')
      rw [hfun]
      exact isSegmentLowerSemicontinuousOn_sup (hf a (Finset.mem_insert_self a s))
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The pointwise supremum of a globally pointwise bounded-above family of segment lower
semicontinuous functions on `D` is segment lower semicontinuous on `D`. -/
theorem isSegmentLowerSemicontinuousOn_iSup_of_bddAbove {X : Type*} [AddCommMonoid X]
    [Module ℝ X] {ι : Sort*} {D : Set X} {f : ι → X → ℝ}
    (hbdd : ∀ x, BddAbove (Set.range fun i ↦ f i x))
    (hf : ∀ i, Convex.IsSegmentLowerSemicontinuousOn D (f i)) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ ⨆ i, f i x) :=
  (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mpr fun _ hx _ hy ↦
    lowerSemicontinuousOn_ciSup (fun _ _ ↦ hbdd _)
      fun i ↦ (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp (hf i) hx hy

/-- On a convex set `D`, the pointwise supremum of any family of segment lower semicontinuous
functions that is pointwise bounded above on `D` is segment lower semicontinuous on `D`. -/
theorem isSegmentLowerSemicontinuousOn_iSup_closed {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {ι : Sort*} {D : Set X} (hD : Convex ℝ D) {f : ι → X → ℝ}
    (hbdd : ∀ x ∈ D, BddAbove (Set.range fun i ↦ f i x))
    (hf : ∀ i, Convex.IsSegmentLowerSemicontinuousOn D (f i)) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ ⨆ i, f i x) :=
  (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mpr fun _ hx _ hy ↦
    lowerSemicontinuousOn_ciSup (fun _ ht ↦ hbdd _ (segment_mem_convex hD hx hy ht))
      fun i ↦ (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp (hf i) hx hy

/-- On a convex set `D`, the pointwise set supremum over any family `ℱ : Set (X → ℝ)` of
segment lower semicontinuous functions bounded above at every point of `D` is segment lower
semicontinuous on `D`. -/
theorem isSegmentLowerSemicontinuousOn_sSup_closed {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {D : Set X} (hD : Convex ℝ D) {ℱ : Set (X → ℝ)}
    (hbdd : ∀ x ∈ D, BddAbove ((fun f : X → ℝ ↦ f x) '' ℱ))
    (hf : ∀ f ∈ ℱ, Convex.IsSegmentLowerSemicontinuousOn D f) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ sSup ((fun f : X → ℝ ↦ f x) '' ℱ)) := by
  have hfun : (fun x ↦ sSup ((fun f : X → ℝ ↦ f x) '' ℱ)) =
      fun x ↦ ⨆ f : ℱ, (f : X → ℝ) x := by
    ext x
    rw [Set.image_eq_range]
    rfl
  rw [hfun]
  refine isSegmentLowerSemicontinuousOn_iSup_closed hD (fun x hx ↦ ?_) (fun f ↦ hf f.1 f.2)
  simpa only [Set.image_eq_range] using hbdd x hx

/-- On a convex set `D`, a worst-case supremum over nonnegative finite conical combinations of
segment lower semicontinuous functions, bounded above pointwise on `D`, is segment lower
semicontinuous on `D`. -/
theorem isSegmentLowerSemicontinuousOn_robustConicalHull {X ι : Type*} {κ : Sort*}
    [AddCommMonoid X] [Module ℝ X] {D : Set X} (hD : Convex ℝ D)
    {s : κ → Finset ι} {c : κ → ι → ℝ} (hc : ∀ k, ∀ i ∈ s k, 0 ≤ c k i)
    {f : ι → X → ℝ} (hf : ∀ i, Convex.IsSegmentLowerSemicontinuousOn D (f i))
    (hbdd : ∀ x ∈ D, BddAbove (Set.range fun k ↦ ∑ i ∈ s k, c k i * f i x)) :
    Convex.IsSegmentLowerSemicontinuousOn D (fun x ↦ ⨆ k, ∑ i ∈ s k, c k i * f i x) :=
  isSegmentLowerSemicontinuousOn_iSup_closed hD hbdd fun k ↦
    isSegmentLowerSemicontinuousOn_finset_sum_nonneg (s k) (hc k) fun i _ ↦ hf i

/-- On a convex set `D`, the closed-segment lower bound
`Convex.IsSegmentLowerSemicontinuousOn.bddBelow_segment` transfers to every pointwise bounded-above
supremum of segment lower semicontinuous functions. -/
theorem isSegmentLowerSemicontinuousOn_bddBelow_iSup_segment {X : Type*} [AddCommMonoid X]
    [Module ℝ X] {ι : Sort*} {D : Set X} (hD : Convex ℝ D) {f : ι → X → ℝ}
    (hbdd : ∀ x ∈ D, BddAbove (Set.range fun i ↦ f i x))
    (hf : ∀ i, Convex.IsSegmentLowerSemicontinuousOn D (f i))
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    BddBelow ((fun t : ℝ ↦ ⨆ i, f i (t • x + (1 - t) • y)) '' Icc 0 1) :=
  (isSegmentLowerSemicontinuousOn_iSup_closed hD hbdd hf).bddBelow_segment hx hy

/-- Every topologically lower semicontinuous real-valued function on a convex subset `D` of a
real topological vector space (with continuous addition and scalar multiplication) is segment lower
semicontinuous on `D`. -/
theorem lowerSemicontinuousOn_isSegmentLowerSemicontinuousOn {X : Type*} [AddCommMonoid X]
    [Module ℝ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {D : Set X} (hD : Convex ℝ D) {f : X → ℝ} (hf : LowerSemicontinuousOn f D) :
    Convex.IsSegmentLowerSemicontinuousOn D f := by
  rw [Convex.isSegmentLowerSemicontinuousOn_iff]
  intro x hx y hy
  set γ : ℝ → X := fun t ↦ t • x + (1 - t) • y
  have hγ : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    ((continuous_id'.smul continuous_const).add
      ((continuous_const.sub continuous_id').smul continuous_const)).continuousOn
  exact hf.comp hγ fun _ ht ↦ segment_mem_convex hD hx hy ht

end SegmentLscClosure

/-! ### 4. Unified Effective-Domain Segment Lower Semicontinuity -/

section EffectiveSegmentLsc

/-- An extended-real function `f : X → EReal` is effectively segment lower semicontinuous if it
never takes `⊥`, has a convex epigraph, and its finite restriction is segment lower
semicontinuous on `Convex.effectiveDomain f`. -/
def IsEffectiveSegmentLsc {X : Type*} [AddCommMonoid X] [Module ℝ X] (f : X → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧
    Convex ℝ (Convex.epigraph f) ∧
    Convex.IsSegmentLowerSemicontinuousOn (Convex.effectiveDomain f) (fun x ↦ (f x).toReal)

/-- Characterization of `PaperLib.Optimization.Robust.IsEffectiveSegmentLsc`. -/
theorem isEffectiveSegmentLsc_iff {X : Type*} [AddCommMonoid X] [Module ℝ X] (f : X → EReal) :
    IsEffectiveSegmentLsc f ↔
      (∀ x, f x ≠ ⊥) ∧
        Convex ℝ (Convex.epigraph f) ∧
        Convex.IsSegmentLowerSemicontinuousOn (Convex.effectiveDomain f)
          (fun x ↦ (f x).toReal) := Iff.rfl

/-- An `IsEffectiveSegmentLsc` function never takes the value `⊥`. -/
theorem IsEffectiveSegmentLsc.ne_bot {X : Type*} [AddCommMonoid X] [Module ℝ X] {f : X → EReal}
    (hf : IsEffectiveSegmentLsc f) (x : X) : f x ≠ ⊥ :=
  hf.1 x

/-- An `IsEffectiveSegmentLsc` function has a convex real epigraph. -/
theorem IsEffectiveSegmentLsc.convex_epigraph {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → EReal} (hf : IsEffectiveSegmentLsc f) : Convex ℝ (Convex.epigraph f) :=
  hf.2.1

/-- The real restriction `fun x ↦ (f x).toReal` of an `IsEffectiveSegmentLsc` function is segment
lower semicontinuous on `Convex.effectiveDomain f`. -/
theorem IsEffectiveSegmentLsc.isSegmentLowerSemicontinuousOn {X : Type*} [AddCommMonoid X]
    [Module ℝ X] {f : X → EReal} (hf : IsEffectiveSegmentLsc f) :
    Convex.IsSegmentLowerSemicontinuousOn (Convex.effectiveDomain f) (fun x ↦ (f x).toReal) :=
  hf.2.2

/-- An `IsEffectiveSegmentLsc` function has a convex effective domain. -/
theorem IsEffectiveSegmentLsc.convex_effectiveDomain {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → EReal} (hf : IsEffectiveSegmentLsc f) : Convex ℝ (Convex.effectiveDomain f) :=
  convex_effectiveDomain_of_convex_epigraph hf.ne_bot hf.convex_epigraph

/-- The real restriction of an `IsEffectiveSegmentLsc` function is bounded below on every closed
segment inside `Convex.effectiveDomain f`. -/
theorem IsEffectiveSegmentLsc.bddBelow_segment {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → EReal} (hf : IsEffectiveSegmentLsc f) {x y : X}
    (hx : x ∈ Convex.effectiveDomain f) (hy : y ∈ Convex.effectiveDomain f) :
    BddBelow ((fun t : ℝ ↦ (f (t • x + (1 - t) • y)).toReal) '' Icc 0 1) :=
  hf.isSegmentLowerSemicontinuousOn.bddBelow_segment hx hy

/-- Every constant finite extended-real function satisfies `IsEffectiveSegmentLsc`. -/
theorem isEffectiveSegmentLsc_const {X : Type*} [AddCommMonoid X] [Module ℝ X] (c : ℝ) :
    IsEffectiveSegmentLsc (fun _ : X ↦ (c : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot c, ?_, ?_⟩
  · have hepi : Convex.epigraph (fun _ : X ↦ (c : EReal)) = Set.univ ×ˢ Ici c := by
      ext p
      simp [Convex.mem_epigraph_iff]
    rw [hepi]
    exact convex_univ.prod (convex_Ici c)
  · simpa using isSegmentLowerSemicontinuousOn_const (Set.univ : Set X) c

/-- A globally convex and segment lower semicontinuous real-valued function coerced to `EReal`
satisfies `IsEffectiveSegmentLsc`. -/
theorem isEffectiveSegmentLsc_coe {X : Type*} [AddCommMonoid X] [Module ℝ X] {f : X → ℝ}
    (hconv : ConvexOn ℝ Set.univ f)
    (hlsc : Convex.IsSegmentLowerSemicontinuousOn Set.univ f) :
    IsEffectiveSegmentLsc (fun x ↦ (f x : EReal)) := by
  refine ⟨fun x ↦ EReal.coe_ne_bot (f x), ?_, ?_⟩
  · exact (Convex.convex_epigraph_coe_iff f).mpr hconv
  · simpa [Convex.effectiveDomain_coe] using hlsc

/-- If `f` satisfies `IsEffectiveSegmentLsc`, then the difference set
`Convex.effectiveDomain f - Convex.effectiveDomain f` is convex. -/
theorem isEffectiveSegmentLsc_convex_sub_self {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → EReal} (hf : IsEffectiveSegmentLsc f) :
    Convex ℝ (Convex.effectiveDomain f - Convex.effectiveDomain f) :=
  convex_sub_self_effectiveDomain hf.ne_bot hf.convex_epigraph

/-- `IsEffectiveSegmentLsc` is closed under pointwise addition. -/
theorem isEffectiveSegmentLsc_add {X : Type*} [AddCommMonoid X] [Module ℝ X] {f g : X → EReal}
    (hf : IsEffectiveSegmentLsc f) (hg : IsEffectiveSegmentLsc g) :
    IsEffectiveSegmentLsc (f + g) := by
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x, hg.ne_bot x⟩,
    convex_epigraph_add hf.ne_bot hg.ne_bot hf.convex_epigraph hg.convex_epigraph, ?_⟩
  have hdom_fg : Convex ℝ (Convex.effectiveDomain (f + g)) := by
    rw [Convex.effectiveDomain_add]
    exact hf.convex_effectiveDomain.inter hg.convex_effectiveDomain
  rw [Convex.isSegmentLowerSemicontinuousOn_iff]
  intro x hx y hy
  have hx' : x ∈ Convex.effectiveDomain f ∧ x ∈ Convex.effectiveDomain g := by
    simpa [Convex.effectiveDomain_add] using hx
  have hy' : y ∈ Convex.effectiveDomain f ∧ y ∈ Convex.effectiveDomain g := by
    simpa [Convex.effectiveDomain_add] using hy
  have hsum : LowerSemicontinuousOn
      (fun t : ℝ ↦ (f (t • x + (1 - t) • y)).toReal + (g (t • x + (1 - t) • y)).toReal)
      (Icc 0 1) :=
    ((Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp
      hf.isSegmentLowerSemicontinuousOn hx'.1 hy'.1).add
      ((Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp
        hg.isSegmentLowerSemicontinuousOn hx'.2 hy'.2)
  refine lowerSemicontinuousOn_congr_fun hsum fun t ht ↦ ?_
  have hzt : t • x + (1 - t) • y ∈ Convex.effectiveDomain (f + g) :=
    segment_mem_convex hdom_fg hx hy ht
  rw [Convex.effectiveDomain_add] at hzt
  have hfz : f (t • x + (1 - t) • y) ≠ ⊤ ∧ f (t • x + (1 - t) • y) ≠ ⊥ := by
    simpa [Convex.mem_effectiveDomain_iff, and_comm] using hzt.1
  have hgz : g (t • x + (1 - t) • y) ≠ ⊤ ∧ g (t • x + (1 - t) • y) ≠ ⊥ := by
    simpa [Convex.mem_effectiveDomain_iff, and_comm] using hzt.2
  exact (EReal.toReal_add hfz.1 hfz.2 hgz.1 hgz.2).symm

/-- `IsEffectiveSegmentLsc` is closed under scaling by any strictly positive real number. -/
theorem isEffectiveSegmentLsc_const_smul_pos {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {c : ℝ} (hc : 0 < c) {f : X → EReal} (hf : IsEffectiveSegmentLsc f) :
    IsEffectiveSegmentLsc (fun x ↦ (c : EReal) * f x) := by
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · dsimp only
    cases hfx : f x with
    | bot => exact absurd hfx (hf.ne_bot x)
    | coe r =>
      rw [← EReal.coe_mul]
      exact EReal.coe_ne_bot _
    | top =>
      rw [EReal.coe_mul_top_of_pos hc]
      exact top_ne_bot
  · exact (TauCeti.convex_epigraph_coe_mul_iff hc f).mpr hf.convex_epigraph
  · rw [Convex.effectiveDomain_smul hc.ne']
    have hfun : (fun x ↦ ((c : EReal) * f x).toReal) = fun x ↦ c * (f x).toReal := by
      ext x
      rw [EReal.toReal_mul, EReal.toReal_coe]
    rw [hfun]
    exact isSegmentLowerSemicontinuousOn_const_mul_nonneg hc.le hf.isSegmentLowerSemicontinuousOn

/-- `IsEffectiveSegmentLsc` is closed under scaling by any nonnegative real number. -/
theorem IsEffectiveSegmentLsc.const_smul_nonneg {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {c : ℝ} (hc : 0 ≤ c) {f : X → EReal} (hf : IsEffectiveSegmentLsc f) :
    IsEffectiveSegmentLsc (fun x ↦ (c : EReal) * f x) := by
  rcases hc.eq_or_lt with rfl | hpos
  · simpa only [EReal.coe_zero, zero_mul] using isEffectiveSegmentLsc_const (X := X) 0
  · exact isEffectiveSegmentLsc_const_smul_pos hpos hf

/-- Every finite nonnegative conical combination of `IsEffectiveSegmentLsc` functions satisfies
`IsEffectiveSegmentLsc`. -/
theorem isEffectiveSegmentLsc_robustCone {X ι : Type*} [AddCommMonoid X] [Module ℝ X]
    (s : Finset ι) {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) {f : ι → X → EReal}
    (hf : ∀ i ∈ s, IsEffectiveSegmentLsc (f i)) :
    IsEffectiveSegmentLsc (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isEffectiveSegmentLsc_const (X := X) 0
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, (c i : EReal) * f i x) =
        (fun x ↦ (c a : EReal) * f a x) + (fun x ↦ ∑ i ∈ s, (c i : EReal) * f i x) := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact isEffectiveSegmentLsc_add
      ((hf a (Finset.mem_insert_self a s)).const_smul_nonneg (hc a (Finset.mem_insert_self a s)))
      (ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Every nonempty pointwise supremum of `IsEffectiveSegmentLsc` functions satisfies
`IsEffectiveSegmentLsc` without any external boundedness hypothesis, as finiteness is enforced
automatically on the convex effective domain. -/
theorem isEffectiveSegmentLsc_iSup {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {ι : Sort*} [Nonempty ι] {f : ι → X → EReal} (hf : ∀ i, IsEffectiveSegmentLsc (f i)) :
    IsEffectiveSegmentLsc (fun x ↦ ⨆ i, f i x) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hg_bot : ∀ x, (⨆ i, f i x) ≠ ⊥ := fun x ↦
    ne_bot_of_le_ne_bot ((hf i₀).ne_bot x) (le_iSup (fun j ↦ f j x) i₀)
  have hg_epi : Convex ℝ (Convex.epigraph (fun x ↦ ⨆ i, f i x)) := by
    rw [epigraph_iSup]
    exact convex_iInter fun i ↦ (hf i).convex_epigraph
  have hdom_g : Convex ℝ (Convex.effectiveDomain (fun x ↦ ⨆ i, f i x)) :=
    convex_effectiveDomain_of_convex_epigraph hg_bot hg_epi
  refine ⟨hg_bot, hg_epi, ?_⟩
  rw [Convex.isSegmentLowerSemicontinuousOn_iff]
  intro x hx y hy
  have hsub := effectiveDomain_iSup_subset_iInter (fun i z ↦ (hf i).ne_bot z)
  have hlsc_sup : LowerSemicontinuousOn
      (fun t : ℝ ↦ ⨆ i, (f i (t • x + (1 - t) • y)).toReal) (Icc 0 1) :=
    lowerSemicontinuousOn_ciSup
      (fun _ ht ↦ bddAbove_toReal_range_of_mem_effectiveDomain_iSup (fun i z ↦ (hf i).ne_bot z)
        (segment_mem_convex hdom_g hx hy ht))
      fun i ↦ (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp
        (hf i).isSegmentLowerSemicontinuousOn
        (mem_iInter.mp (hsub hx) i) (mem_iInter.mp (hsub hy) i)
  refine lowerSemicontinuousOn_congr_fun hlsc_sup fun t ht ↦ ?_
  exact (toReal_iSup_eq_iSup_toReal_of_mem_effectiveDomain (fun i z ↦ (hf i).ne_bot z)
    (segment_mem_convex hdom_g hx hy ht)).symm

end EffectiveSegmentLsc

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma not_lsc_unitStep_at_zero {g : ℝ → ℝ} (hg0 : g 0 = 1)
    (hgpos : ∀ t : ℝ, 0 < t → t ≤ 1 → g t = 0) :
    ¬ LowerSemicontinuousOn g (Icc (0 : ℝ) 1) := by
  intro hlsc
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, (1 / 2 : ℝ) < g t :=
    hlsc 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) (one_half_lt_one.trans_eq hg0.symm)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set t₀ : ℝ := min (1 / 2) (ε / 2)
  have ht₀_pos : 0 < t₀ := lt_min one_half_pos (half_pos hε)
  have ht₀_le : t₀ ≤ 1 := (min_le_left _ _).trans one_half_lt_one.le
  have ht₀_dist : dist t₀ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have hlt := hball ht₀_dist ⟨ht₀_pos.le, ht₀_le⟩
  rw [hgpos t₀ ht₀_pos ht₀_le] at hlt
  exact absurd hlt (not_lt_of_ge one_half_pos.le)

private def intervalSqFun (a b c : ℝ) : ℝ → EReal :=
  fun x ↦ if x ∈ Icc a b then ((c * x ^ 2 : ℝ) : EReal) else ⊤

private lemma intervalSqFun_effectiveDomain {a b : ℝ} (c : ℝ) :
    Convex.effectiveDomain (intervalSqFun a b c) = Icc a b := by
  rw [effectiveDomain_eq_setOf_ne_top fun x ↦ by
    unfold intervalSqFun; exact TauCeti.ite_ne_bot (Ω := Icc a b) (u := fun t ↦ c * t ^ 2) x]
  unfold intervalSqFun
  exact TauCeti.setOf_ite_ne_top (Ω := Icc a b)

private lemma intervalSqFun_isEffectiveSegmentLsc {a b c : ℝ} (hc : 0 ≤ c) :
    IsEffectiveSegmentLsc (intervalSqFun a b c) := by
  have hconv : ConvexOn ℝ (Icc a b) (fun x : ℝ ↦ c * x ^ 2) :=
    ((Even.convexOn_pow (by decide : Even 2)).smul hc).subset (subset_univ _) (convex_Icc a b)
  refine ⟨fun x ↦ by
    unfold intervalSqFun
    exact TauCeti.ite_ne_bot (Ω := Icc a b) (u := fun t ↦ c * t ^ 2) x, ?_, ?_⟩
  · rw [Convex.epigraph_def]
    unfold intervalSqFun
    exact (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Icc a b)).mp hconv
  · rw [intervalSqFun_effectiveDomain]
    have hcont : ContinuousOn (fun x : ℝ ↦ (intervalSqFun a b c x).toReal) (Icc a b) := by
      refine ContinuousOn.congr (f := fun x : ℝ ↦ c * x ^ 2)
        (continuous_const.mul (continuous_id.pow 2)).continuousOn fun x hx ↦ ?_
      simp only [intervalSqFun, hx, ite_true, EReal.toReal_coe]
    exact lowerSemicontinuousOn_isSegmentLowerSemicontinuousOn (convex_Icc a b)
      hcont.lowerSemicontinuousOn

private lemma intervalSqFun_iSup_effectiveDomain {a b : ℝ} {w : ℕ → ℝ}
    (hw : ∀ n, w n ≤ 1) (M : ℝ) (hM : ∀ x ∈ Icc a b, x ^ 2 ≤ M) :
    Convex.effectiveDomain (fun x ↦ ⨆ n : ℕ, intervalSqFun a b (w n) x) = Icc a b := by
  ext x
  have hbot : ∀ n y, intervalSqFun a b (w n) y ≠ ⊥ := fun n y ↦ by
    unfold intervalSqFun
    exact TauCeti.ite_ne_bot (Ω := Icc a b) (u := fun t ↦ w n * t ^ 2) y
  rw [mem_effectiveDomain_iSup_iff_of_ne_bot hbot]
  constructor
  · rintro ⟨K, hK⟩
    by_contra hnot
    have h0 := hK 0
    simp only [intervalSqFun, hnot, ite_false] at h0
    exact absurd h0 (not_le_of_gt (EReal.coe_lt_top K))
  · intro hx
    refine ⟨M, fun n ↦ ?_⟩
    simp only [intervalSqFun, hx, ite_true, EReal.coe_le_coe_iff]
    exact (mul_le_mul (hw n) (hM x hx) (sq_nonneg x) zero_le_one).trans_eq (one_mul M)

private theorem robustSupremumCone_segmentLsc_witness :
    ∃ (c : Fin 2 → ℝ) (f : Fin 2 → ℕ → ℝ → EReal),
      (∀ i, 0 < c i) ∧
      (∀ i n, IsEffectiveSegmentLsc (f i n)) ∧
      IsEffectiveSegmentLsc (fun x ↦ ∑ i : Fin 2, (c i : EReal) * ⨆ n : ℕ, f i n x) ∧
      Convex.IsProper (fun x ↦ ∑ i : Fin 2, (c i : EReal) * ⨆ n : ℕ, f i n x) ∧
      Bornology.IsBounded
        (Convex.effectiveDomain (fun x ↦ ∑ i : Fin 2, (c i : EReal) * ⨆ n : ℕ, f i n x)) ∧
      Convex.effectiveDomain (fun x ↦ ∑ i : Fin 2, (c i : EReal) * ⨆ n : ℕ, f i n x) =
        Icc (0 : ℝ) 1 ∧
      Convex ℝ (Convex.effectiveDomain
          (fun x ↦ ∑ i : Fin 2, (c i : EReal) * ⨆ n : ℕ, f i n x) -
        Convex.effectiveDomain (fun x ↦ ∑ i : Fin 2, (c i : EReal) * ⨆ n : ℕ, f i n x)) := by
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  let w₀ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  let w₁ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let f : Fin 2 → ℕ → ℝ → EReal := fun i n x ↦
    if i = 0 then intervalSqFun (-1) 1 (w₀ n) x else intervalSqFun 0 2 (w₁ n) x
  have hc : ∀ i : Fin 2, 0 < c i := by
    intro i
    fin_cases i <;> simp [c]
  have hw₀_le : ∀ n : ℕ, w₀ n ≤ 1 := fun n ↦ sub_le_self _ (by positivity)
  have hw₀_nn : ∀ n : ℕ, 0 ≤ w₀ n := fun n ↦
    sub_nonneg.mpr (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity))
  have hw₁_le : ∀ n : ℕ, w₁ n ≤ 1 := fun n ↦ sub_le_self _ (by positivity)
  have hw₁_nn : ∀ n : ℕ, 0 ≤ w₁ n := fun n ↦
    sub_nonneg.mpr (div_le_one_of_le₀ (le_add_of_nonneg_of_le (Nat.cast_nonneg n) one_le_two)
      (by positivity))
  have hf : ∀ i (n : ℕ), IsEffectiveSegmentLsc (f i n) := by
    intro i n
    fin_cases i
    · simpa [f] using intervalSqFun_isEffectiveSegmentLsc (a := -1) (b := 1) (hw₀_nn n)
    · simpa [f] using intervalSqFun_isEffectiveSegmentLsc (a := 0) (b := 2) (hw₁_nn n)
  have hcone : IsEffectiveSegmentLsc
      (fun x ↦ ∑ i : Fin 2, (c i : EReal) * ⨆ n : ℕ, f i n x) :=
    isEffectiveSegmentLsc_robustCone Finset.univ (fun i _ ↦ (hc i).le)
      fun i _ ↦ isEffectiveSegmentLsc_iSup (hf i)
  have hdom0 : Convex.effectiveDomain (fun x ↦ ⨆ n : ℕ, f 0 n x) = Icc (-1 : ℝ) 1 := by
    simpa [f] using intervalSqFun_iSup_effectiveDomain hw₀_le 1
      fun x hx ↦ (sq_le_sq.mpr (by rw [abs_one]; exact abs_le.mpr hx)).trans_eq (one_pow 2)
  have hdom1 : Convex.effectiveDomain (fun x ↦ ⨆ n : ℕ, f 1 n x) = Icc (0 : ℝ) 2 := by
    simpa [f] using intervalSqFun_iSup_effectiveDomain hw₁_le 4
      fun x hx ↦ (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (by norm_num)
  have hdom_eq :
      Convex.effectiveDomain (fun x ↦ ∑ i : Fin 2, (c i : EReal) * ⨆ n : ℕ, f i n x) =
        Icc (0 : ℝ) 1 := by
    rw [effectiveDomain_add_smul_robustCone_simp Finset.univ (fun i _ ↦ hc i)]
    ext x
    simp only [mem_iInter, Finset.mem_univ, forall_true_left]
    refine ⟨fun h ↦ ?_, fun hx i ↦ ?_⟩
    · have h0 := h 0
      have h1 := h 1
      rw [hdom0] at h0
      rw [hdom1] at h1
      exact ⟨h1.1, h0.2⟩
    · fin_cases i
      · simpa [hdom0] using ⟨neg_one_lt_zero.le.trans hx.1, hx.2⟩
      · simpa [hdom1] using ⟨hx.1, hx.2.trans one_le_two⟩
  have hprop : Convex.IsProper
      (fun x ↦ ∑ i : Fin 2, (c i : EReal) * ⨆ n : ℕ, f i n x) := by
    rw [Convex.isProper_def, hdom_eq]
    exact ⟨(1 / 2 : ℝ), one_half_pos.le, one_half_lt_one.le⟩
  have hbdd : Bornology.IsBounded
      (Convex.effectiveDomain (fun x ↦ ∑ i : Fin 2, (c i : EReal) * ⨆ n : ℕ, f i n x)) := by
    rw [hdom_eq]
    exact isCompact_Icc.isBounded
  exact ⟨c, f, hc, hf, hcone, hprop, hbdd, hdom_eq, isEffectiveSegmentLsc_convex_sub_self hcone⟩

private theorem not_isSegmentLowerSemicontinuousOn_upperStep_witness :
    ¬ Convex.IsSegmentLowerSemicontinuousOn (Icc (0 : ℝ) 1)
      (fun x ↦ if x ≤ 0 then (1 : ℝ) else 0) := by
  intro hseg
  have hlsc := (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp hseg
    (x := 1) ⟨zero_le_one, le_rfl⟩ (y := 0) ⟨le_rfl, zero_le_one⟩
  have hfun : (fun t : ℝ ↦ if t • (1 : ℝ) + (1 - t) • 0 ≤ 0 then (1 : ℝ) else 0) =
      fun t : ℝ ↦ if t ≤ 0 then (1 : ℝ) else 0 := by
    ext t
    simp
  rw [hfun] at hlsc
  exact not_lsc_unitStep_at_zero (by simp)
    (fun t ht _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht)) hlsc

private theorem not_isSegmentLowerSemicontinuousOn_neg_smul_witness :
    Convex.IsSegmentLowerSemicontinuousOn (Set.univ : Set ℝ)
      (fun x ↦ if x ≤ 0 then (0 : ℝ) else 1) ∧
    ¬ Convex.IsSegmentLowerSemicontinuousOn (Set.univ : Set ℝ)
      (fun x ↦ (-1 : ℝ) • (if x ≤ 0 then (0 : ℝ) else 1)) := by
  have hind : (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) =
      Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ≤ 0
    · simp [hx]
    · simp [hx, lt_of_not_ge hx]
  have hlsc : Convex.IsSegmentLowerSemicontinuousOn (Set.univ : Set ℝ)
      (fun x ↦ if x ≤ 0 then (0 : ℝ) else 1) := by
    rw [hind]
    exact lowerSemicontinuousOn_isSegmentLowerSemicontinuousOn convex_univ
      (isOpen_Ioi.lowerSemicontinuousOn_indicator zero_le_one)
  refine ⟨hlsc, fun hneg ↦ ?_⟩
  have hseg := (Convex.isSegmentLowerSemicontinuousOn_iff _ _).mp hneg
    (x := 1) (mem_univ 1) (y := 0) (mem_univ 0)
  have hsub : LowerSemicontinuousOn
      (fun t : ℝ ↦ if t ≤ 0 then (1 : ℝ) else 0) (Icc 0 1) := by
    have hadd := hseg.add (lowerSemicontinuousOn_const (z := (1 : ℝ)))
    refine lowerSemicontinuousOn_congr_fun hadd fun t _ ↦ ?_
    by_cases ht : t ≤ 0 <;> simp [ht]
  exact not_lsc_unitStep_at_zero (by simp)
    (fun t ht _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht)) hsub

private theorem not_effectiveDomain_zero_weight_witness :
    Convex.effectiveDomain
      (fun x : ℝ ↦ ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        ((if i = 0 then (1 : ℝ) else 0 : ℝ) : EReal) *
          (if i = 0 then (x : EReal) else ⊤)) ≠
      ⋂ i ∈ (Finset.univ : Finset (Fin 2)),
        Convex.effectiveDomain (fun x : ℝ ↦ if i = 0 then (x : EReal) else ⊤) := by
  have hleft : Convex.effectiveDomain
      (fun x : ℝ ↦ ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        ((if i = 0 then (1 : ℝ) else 0 : ℝ) : EReal) *
          (if i = 0 then (x : EReal) else ⊤)) = Set.univ := by
    ext x
    simp [Fin.sum_univ_two, Convex.mem_effectiveDomain_iff]
  have hright : (⋂ i ∈ (Finset.univ : Finset (Fin 2)),
      Convex.effectiveDomain (fun x : ℝ ↦ if i = 0 then (x : EReal) else ⊤)) = ∅ := by
    ext x
    simp only [mem_iInter, Finset.mem_univ, forall_true_left, Convex.mem_effectiveDomain_iff,
      mem_empty_iff_false, iff_false, not_forall, not_and]
    refine ⟨1, fun _ ↦ ?_⟩
    simp
  rw [hleft, hright]
  exact Set.univ_nonempty.ne_empty

end Witnesses

end Optimization.Robust

end PaperLib

end -- noncomputable section

end -- public section
