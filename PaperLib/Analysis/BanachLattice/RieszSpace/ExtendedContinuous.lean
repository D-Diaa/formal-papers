/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Sets.Closeds

/-!
# Extended Continuous Functions `C^∞(K)` on Extremally Disconnected Spaces

This module develops extended-real-valued continuous functions `C^∞(K)` on a topological space `K`
and the Dedekind-complete Riesz algebra structure when `K` is extremally disconnected, proved
under standard Lean axioms:

1. **Complete lattice `C(K, EReal)`**: Under `[ExtremallyDisconnected K]`, any
   `S : Set C(K, EReal)` has a continuous supremum via
   `C_t = closure (⋃ f ∈ S, {ω | (t : EReal) < f ω})` and infimum via `-(sSup (Neg.neg '' S))`,
   reusing `ContinuousMap.instLattice` without diamonds, with `(⨆ f ∈ S, f ω) ≤ (sSup S) ω`
   everywhere and equality on a residual set.
2. **Dense continuous extension (`PaperLib.ContinuousMap.extendFromDense`)**: Every continuous
   `EReal`-valued map on a dense subset `U ⊆ K` extends uniquely to `C(K, EReal)`.
3. **Extended continuous functions `PaperLib.ExtendedContinuous K` (`C^∞(K)`)**: Continuous maps
   `K → EReal` finite on a dense open locus, carrying `CommRing`, `Module ℝ`, `Lattice`,
   `IsOrderedRing`, `IsOrderedModule ℝ`, and `ConditionallyCompleteLattice`, together with
   `ofDenseRealFun`, `ofContinuousMap`, clopen `indicator` (and global `mul_indicator_apply`),
   `compReal`, `compPiReal`, and `isLUB_compPiReal_of_monotone`.
4. **Non-vacuity and separation witnesses**: Nontriviality of `ExtendedContinuous (Fin 2)` and an
   unbounded element of `ExtendedContinuous (StoneCech ℕ)` attaining `⊤`.

## Main definitions

- `PaperLib.ContinuousMap.erealCutSet`, `PaperLib.ContinuousMap.erealSupFun`,
  `PaperLib.ContinuousMap.erealSup`, `PaperLib.ContinuousMap.instCompleteLatticeEReal`,
  `PaperLib.ContinuousMap.extendFromDense`
- `PaperLib.ExtendedContinuous`, `PaperLib.ExtendedContinuous.instFunLike`,
  `PaperLib.ExtendedContinuous.instContinuousMapClass`, `PaperLib.ExtendedContinuous.finiteLocus`,
  `PaperLib.ExtendedContinuous.instPartialOrder`, `PaperLib.ExtendedContinuous.instLattice`,
  `PaperLib.ExtendedContinuous.instZero`, `PaperLib.ExtendedContinuous.instOne`,
  `PaperLib.ExtendedContinuous.instNeg`, `PaperLib.ExtendedContinuous.indicator`,
  `PaperLib.ExtendedContinuous.ofDenseRealFun`, `PaperLib.ExtendedContinuous.liftBinaryReal`,
  `PaperLib.ExtendedContinuous.instCommRing`, `PaperLib.ExtendedContinuous.compReal`,
  `PaperLib.ExtendedContinuous.instModuleReal`,
  `PaperLib.ExtendedContinuous.instIsOrderedRing`,
  `PaperLib.ExtendedContinuous.instIsOrderedModuleReal`,
  `PaperLib.ExtendedContinuous.instConditionallyCompleteLattice`,
  `PaperLib.ExtendedContinuous.ofContinuousMap`,
  `PaperLib.ExtendedContinuous.ofContinuousMapLinear`, `PaperLib.ExtendedContinuous.compPiReal`,
  `PaperLib.ExtendedContinuous.instExtremallyDisconnectedStoneCech`,
  `PaperLib.ExtendedContinuous.stoneCechNatUnbounded`

## Main results

- `PaperLib.ContinuousMap.ereal_isLUB_of_eventually_residual`,
  `PaperLib.ContinuousMap.eventually_residual_ereal_sSup_apply`,
  `PaperLib.ContinuousMap.eventually_residual_ereal_sInf_apply`,
  `PaperLib.ContinuousMap.extendFromDense_apply_mem`,
  `PaperLib.ContinuousMap.extendFromDense_unique`, `PaperLib.ContinuousMap.extendFromDense_mono`
- `PaperLib.ExtendedContinuous.isOpen_finiteLocus`, `PaperLib.ExtendedContinuous.dense_finiteLocus`,
  `PaperLib.ExtendedContinuous.ext_on_dense`, `PaperLib.ExtendedContinuous.ext_on_residual`,
  `PaperLib.ExtendedContinuous.le_of_dense`, `PaperLib.ExtendedContinuous.le_of_residual`,
  `PaperLib.ExtendedContinuous.ofDenseRealFun_apply_of_mem`,
  `PaperLib.ExtendedContinuous.subset_finiteLocus_ofDenseRealFun`,
  `PaperLib.ExtendedContinuous.coe_sSup_of_bddAbove`,
  `PaperLib.ExtendedContinuous.coe_sInf_of_bddBelow`,
  `PaperLib.ExtendedContinuous.eventually_residual_csSup_apply`,
  `PaperLib.ExtendedContinuous.eventually_residual_csInf_apply`,
  `PaperLib.ExtendedContinuous.mul_indicator_apply`,
  `PaperLib.ExtendedContinuous.isLUB_compPiReal_of_monotone`,
  `PaperLib.ExtendedContinuous.not_bounded_stoneCechNatUnbounded`,
  `PaperLib.ExtendedContinuous.exists_unbounded_stoneCech`,
  `PaperLib.ExtendedContinuous.exists_stoneCechNatUnbounded_eq_top`
- `PaperLib.extendedContinuous_fin_two_nontrivial`, `PaperLib.exists_extendedContinuous_eq_top`

## Implementation notes

- `PaperLib.ContinuousMap.instCompleteLatticeEReal` and
  `PaperLib.ExtendedContinuous.instExtremallyDisconnectedStoneCech` are declared as `scoped`
  instances inside their respective namespaces to avoid global orphan instances on `C(K, EReal)`
  and `StoneCech α`.
- Algebraic operations (`+`, `*`, `•`), `compReal`, and `compPiReal` extend continuous real-valued
  operations from dense intersections of finite loci via `PaperLib.ContinuousMap.extendFromDense`
  and `PaperLib.ExtendedContinuous.ofDenseRealFun`; algebraic and order axioms propagate from
  dense overlaps.
- `PaperLib.ExtendedContinuous.instConditionallyCompleteLattice` reuses
  `PaperLib.ExtendedContinuous.instLattice` and `PaperLib.ContinuousMap.instCompleteLatticeEReal`
  to avoid typeclass diamonds.

## References

- M. Henriksen and D. G. Johnson, *On the structure of a class of archimedean lattice-ordered
  algebras*, Fund. Math. 50 (1961), 73–94, doi:10.4064/fm-50-1-73-94.
- S. J. Bernau, *Unique Representation of Archimedean Lattice Groups and Normal Archimedean
  Lattice Rings*, Proc. London Math. Soc. s3-15 (1965), 599–631, doi:10.1112/plms/s3-15.1.599.
- B. Z. Vulikh, *Introduction to the Theory of Partially Ordered Spaces*, Wolters-Noordhoff, 1967.
- D. H. Fremlin, *Topological Riesz Spaces and Measure Theory*, Cambridge University Press, 1974,
  doi:10.1017/cbo9780511897207.
- A. C. Zaanen, *Riesz Spaces II*, Elsevier, 1983, doi:10.1016/s0924-6509(08)x7015-1.
- A. C. Zaanen, *The universal completion of an Archimedean Riesz space*, Indag. Math. (Proc.)
  (1983), doi:10.1016/s1385-7258(83)80020-1.
- W.-C. Kuo, C. C. A. Labuschagne, and B. A. Watson, *Conditional expectations on Riesz spaces*,
  J. Math. Anal. Appl. (2004), doi:10.1016/j.jmaa.2004.08.050.

## Tags

Riesz space, vector lattice, extended continuous functions, extremally disconnected, Stone-Čech
-/

public section

namespace PaperLib

open Filter Set TopologicalSpace Topology

noncomputable section

/-! ### Complete lattice structure on `C(K, EReal)` -/

namespace ContinuousMap

section CutSets
variable {K : Type*} [TopologicalSpace K]

private def erealOpenCut (S : Set C(K, EReal)) (t : ℝ) : Set K :=
  ⋃ f ∈ S, {ω : K | (t : EReal) < f ω}

private lemma isOpen_erealOpenCut (S : Set C(K, EReal)) (t : ℝ) : IsOpen (erealOpenCut S t) :=
  isOpen_biUnion fun f _ ↦ isOpen_Ioi.preimage f.continuous

/-- Clopen cut set `closure (⋃ f ∈ S, {ω | (t : EReal) < f ω})` used for `sSup S`. -/
@[expose] def erealCutSet (S : Set C(K, EReal)) (t : ℝ) : Set K :=
  closure (⋃ f ∈ S, {ω : K | (t : EReal) < f ω})

/-- Every cut set `erealCutSet S t` is closed. -/
theorem isClosed_erealCutSet (S : Set C(K, EReal)) (t : ℝ) : IsClosed (erealCutSet S t) :=
  isClosed_closure

/-- Cut sets `erealCutSet S t` are antitone in `t : ℝ`. -/
theorem erealCutSet_antitone (S : Set C(K, EReal)) : Antitone (erealCutSet S) := fun _ _ ht ↦
  closure_mono (iUnion₂_mono fun _ _ _ hω ↦ lt_of_le_of_lt (EReal.coe_le_coe ht) hω)

/-- Pointwise candidate function for `sSup S` in `C(K, EReal)`. -/
@[expose] def erealSupFun (S : Set C(K, EReal)) (ω : K) : EReal :=
  ⨆ (t : ℝ) (_ : ω ∈ erealCutSet S t), (t : EReal)

/-- Lower cut characterization of `erealSupFun`. -/
theorem coe_lt_erealSupFun_iff {S : Set C(K, EReal)} {ω : K} {r : ℝ} :
    (r : EReal) < erealSupFun S ω ↔ ∃ t : ℝ, r < t ∧ ω ∈ erealCutSet S t := by
  simp only [erealSupFun, lt_iSup_iff, EReal.coe_lt_coe_iff]
  exact ⟨fun ⟨t, ht, hrt⟩ ↦ ⟨t, hrt, ht⟩, fun ⟨t, hrt, ht⟩ ↦ ⟨t, ht, hrt⟩⟩

/-- Upper cut characterization of `erealSupFun`. -/
theorem erealSupFun_lt_coe_iff {S : Set C(K, EReal)} {ω : K} {r : ℝ} :
    erealSupFun S ω < (r : EReal) ↔ ∃ t : ℝ, t < r ∧ ω ∉ erealCutSet S t := by
  constructor
  · intro h; obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt h
    exact ⟨(q : ℝ), EReal.coe_lt_coe_iff.mp hq2, fun hmem ↦
      not_lt_of_ge (le_iSup₂ (f := fun (t : ℝ) _ ↦ (t : EReal)) (q : ℝ) hmem) hq1⟩
  · rintro ⟨t, htr, ht⟩; refine lt_of_le_of_lt (iSup₂_le fun s hs ↦ ?_) (EReal.coe_lt_coe htr)
    by_contra hnot
    exact ht (erealCutSet_antitone S (le_of_not_gt fun hst ↦ hnot (EReal.coe_le_coe hst.le)) hs)

private lemma isOpen_erealSupFun_Iio (S : Set C(K, EReal)) (r : ℝ) :
    IsOpen (erealSupFun S ⁻¹' Iio (r : EReal)) := by
  have hSub : erealSupFun S ⁻¹' Iio (r : EReal) =
      ⋃ (t : ℝ) (_ : t < r), (erealCutSet S t)ᶜ := by
    ext ω; simp [erealSupFun_lt_coe_iff]
  rw [hSub]
  exact isOpen_iUnion fun t ↦ isOpen_iUnion fun _ ↦ (isClosed_erealCutSet S t).isOpen_compl

private lemma isNowhereDense_closure_diff_open {U : Set K} (hU : IsOpen U) :
    IsNowhereDense (closure U \ U) := by
  rw [(isClosed_closure.sdiff hU).isNowhereDense_iff, eq_empty_iff_forall_notMem]; intro ω hω
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp (interior_subset hω).1 _ isOpen_interior hω
  exact (interior_subset hy1).2 hy2

/-- On a Baire space, an upper bound dominated on a residual set by the pointwise supremum is
the least upper bound in `C(K, EReal)`. -/
theorem ereal_isLUB_of_eventually_residual [BaireSpace K] {S : Set C(K, EReal)}
    {g : C(K, EReal)} (hub : ∀ f ∈ S, f ≤ g)
    (hres : ∀ᶠ ω in residual K, g ω ≤ ⨆ f ∈ S, f ω) : IsLUB S g := by
  refine ⟨fun _ hf ↦ hub _ hf, fun h hh ↦ ?_⟩
  have hle : ∀ᶠ ω in residual K, g ω ≤ h ω := by
    filter_upwards [hres] with ω hω; exact le_trans hω (iSup₂_le fun _ hf ↦ hh hf ω)
  intro ω; exact closure_minimal Subset.rfl (isClosed_le g.continuous h.continuous)
    (dense_of_mem_residual hle ω)
end CutSets

section CompleteLatticeEReal
variable {K : Type*} [TopologicalSpace K] [ExtremallyDisconnected K]

/-- Every cut set `erealCutSet S t` is open in an extremally disconnected space. -/
theorem isOpen_erealCutSet (S : Set C(K, EReal)) (t : ℝ) : IsOpen (erealCutSet S t) :=
  ExtremallyDisconnected.open_closure _ (isOpen_erealOpenCut S t)

/-- Every cut set `erealCutSet S t` is clopen in an extremally disconnected space. -/
theorem isClopen_erealCutSet (S : Set C(K, EReal)) (t : ℝ) : IsClopen (erealCutSet S t) :=
  ⟨isClosed_erealCutSet S t, isOpen_erealCutSet S t⟩

private lemma isOpen_erealSupFun_Ioi (S : Set C(K, EReal)) (r : ℝ) :
    IsOpen (erealSupFun S ⁻¹' Ioi (r : EReal)) := by
  have hSub : erealSupFun S ⁻¹' Ioi (r : EReal) = ⋃ (t : ℝ) (_ : r < t), erealCutSet S t := by
    ext ω; simp [coe_lt_erealSupFun_iff]
  rw [hSub]; exact isOpen_iUnion fun t ↦ isOpen_iUnion fun _ ↦ isOpen_erealCutSet S t

/-- Continuity of `erealSupFun S` when `K` is extremally disconnected. -/
theorem continuous_erealSupFun (S : Set C(K, EReal)) : Continuous (erealSupFun S) := by
  rw [OrderTopology.continuous_iff]; intro a; induction a using EReal.rec with
  | bot =>
    refine ⟨?_, by simp⟩
    have hEq : erealSupFun S ⁻¹' Ioi (⊥ : EReal) =
        ⋃ r : ℝ, erealSupFun S ⁻¹' Ioi (r : EReal) := by
      ext ω; simp only [mem_preimage, mem_Ioi, mem_iUnion]
      exact ⟨fun h ↦ let ⟨q, _, hq2⟩ := EReal.exists_rat_btwn_of_lt h; ⟨q, hq2⟩,
        fun ⟨r, hr⟩ ↦ lt_trans (EReal.bot_lt_coe r) hr⟩
    rw [hEq]; exact isOpen_iUnion (isOpen_erealSupFun_Ioi S)
  | coe r => exact ⟨isOpen_erealSupFun_Ioi S r, isOpen_erealSupFun_Iio S r⟩
  | top =>
    refine ⟨by simp, ?_⟩
    have hEq : erealSupFun S ⁻¹' Iio (⊤ : EReal) =
        ⋃ r : ℝ, erealSupFun S ⁻¹' Iio (r : EReal) := by
      ext ω; simp only [mem_preimage, mem_Iio, mem_iUnion]
      exact ⟨fun h ↦ let ⟨q, hq1, _⟩ := EReal.exists_rat_btwn_of_lt h; ⟨q, hq1⟩,
        fun ⟨r, hr⟩ ↦ lt_trans hr (EReal.coe_lt_top r)⟩
    rw [hEq]; exact isOpen_iUnion (isOpen_erealSupFun_Iio S)

/-- The supremum of `S : Set C(K, EReal)` as a continuous map. -/
@[expose] def erealSup (S : Set C(K, EReal)) : C(K, EReal) :=
  ⟨erealSupFun S, continuous_erealSupFun S⟩

/-- Upper bound property of `erealSup S`. -/
theorem le_erealSup {S : Set C(K, EReal)} {f : C(K, EReal)} (hf : f ∈ S) : f ≤ erealSup S := by
  intro ω; rw [← EReal.ge_of_forall_gt_iff_ge]; intro z hz
  exact le_iSup₂ (f := fun (t : ℝ) _ ↦ (t : EReal)) z (subset_closure (mem_biUnion hf hz))

/-- Least upper bound property of `erealSup S`. -/
theorem erealSup_le {S : Set C(K, EReal)} {g : C(K, EReal)} (hg : ∀ f ∈ S, f ≤ g) :
    erealSup S ≤ g := by
  intro ω; refine iSup₂_le fun t ht ↦ ?_
  have hsub : (⋃ f ∈ S, {ω' : K | (t : EReal) < f ω'}) ⊆ g ⁻¹' Ici (t : EReal) := fun ω' hω' ↦
    let ⟨f, hf, hlt⟩ := mem_iUnion₂.mp hω'; le_trans hlt.le (hg f hf ω')
  exact closure_minimal hsub (isClosed_Ici.preimage g.continuous) ht

/-- `erealSup S` is the least upper bound of `S` in `C(K, EReal)`. -/
theorem isLUB_erealSup (S : Set C(K, EReal)) : IsLUB S (erealSup S) :=
  ⟨fun _ hf ↦ le_erealSup hf, fun _ hg ↦ erealSup_le hg⟩

/-- Scoped complete lattice instance on `C(K, EReal)` for an extremally disconnected space `K`. -/
scoped instance instCompleteLatticeEReal : CompleteLattice C(K, EReal) where
  toLattice := (inferInstance : Lattice C(K, EReal))
  sSup := erealSup; sInf S := -(erealSup (Neg.neg '' S)); isLUB_sSup := isLUB_erealSup
  isGLB_sInf S :=
    ⟨fun _ hf ω ↦ EReal.neg_le.mp (le_erealSup (mem_image_of_mem Neg.neg hf) ω),
     fun g hg ω ↦ EReal.le_neg.mp <| erealSup_le (g := -g) (by
       rintro _ ⟨f, hf, rfl⟩ ω'; exact EReal.neg_le_neg_iff.mpr (hg hf ω')) ω⟩
  top := _root_.ContinuousMap.const K (⊤ : EReal); bot := _root_.ContinuousMap.const K (⊥ : EReal)
  le_top _ _ := le_top; bot_le _ _ := bot_le

/-- Pointwise evaluation of `⊤ : C(K, EReal)`. -/
@[simp] theorem ereal_top_apply (ω : K) : (⊤ : C(K, EReal)) ω = ⊤ := rfl

/-- Pointwise evaluation of `⊥ : C(K, EReal)`. -/
@[simp] theorem ereal_bot_apply (ω : K) : (⊥ : C(K, EReal)) ω = ⊥ := rfl

/-- Uniqueness of `sSup` from `IsLUB` on `C(K, EReal)`. -/
theorem ereal_sSup_eq_of_isLUB {S : Set C(K, EReal)} {g : C(K, EReal)} (hg : IsLUB S g) :
    sSup S = g := hg.sSup_eq

/-- Pointwise supremum is bounded above everywhere by `(sSup S) ω`. -/
theorem ereal_iSup_apply_le_sSup (S : Set C(K, EReal)) (ω : K) :
    (⨆ f ∈ S, f ω) ≤ (sSup S) ω :=
  iSup₂_le fun _ hf ↦ le_sSup hf ω

/-- `(sInf S) ω` is bounded above everywhere by the pointwise infimum. -/
theorem ereal_sInf_le_iInf_apply (S : Set C(K, EReal)) (ω : K) :
    (sInf S) ω ≤ ⨅ f ∈ S, f ω :=
  le_iInf₂ fun _ hf ↦ sInf_le hf ω

/-- On a residual subset of `K`, `(sSup S) ω` equals the pointwise supremum. -/
theorem eventually_residual_ereal_sSup_apply (S : Set C(K, EReal)) :
    ∀ᶠ ω in residual K, (sSup S) ω = ⨆ f ∈ S, f ω := by
  have hmeagre :
      IsMeagre (⋃ q : ℚ, closure (erealOpenCut S (q : ℝ)) \ erealOpenCut S (q : ℝ)) :=
    isMeagre_iUnion fun q ↦ (isNowhereDense_closure_diff_open (isOpen_erealOpenCut S q)).isMeagre
  filter_upwards [hmeagre] with ω hω
  apply le_antisymm _ (ereal_iSup_apply_le_sSup S ω); by_contra hnot
  obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt (lt_of_not_ge hnot)
  obtain ⟨t, hqt, hct⟩ := coe_lt_erealSupFun_iff.mp hq2
  have hnotmem : ω ∉ erealOpenCut S (q : ℝ) := fun hmem ↦ by
    rcases mem_iUnion₂.mp hmem with ⟨f, hf, hfgt⟩
    exact not_lt_of_ge (le_iSup₂ (f := fun g _ ↦ g ω) f hf) (lt_trans hq1 hfgt)
  exact hω (mem_iUnion.mpr ⟨q, erealCutSet_antitone S hqt.le hct, hnotmem⟩)

/-- On a residual subset of `K`, `(sInf S) ω` equals the pointwise infimum. -/
theorem eventually_residual_ereal_sInf_apply (S : Set C(K, EReal)) :
    ∀ᶠ ω in residual K, (sInf S) ω = ⨅ f ∈ S, f ω := by
  filter_upwards [eventually_residual_ereal_sSup_apply (Neg.neg '' S)] with ω hω
  have hsInf : (sInf S) ω = -(sSup (Neg.neg '' S)) ω := rfl
  rw [hsInf, hω]
  refine le_antisymm (le_iInf₂ fun f hf ↦ EReal.neg_le.mp
    (le_iSup₂ (f := fun g _ ↦ g ω) (-f) (mem_image_of_mem Neg.neg hf))) (EReal.le_neg.mp ?_)
  refine iSup₂_le ?_; rintro _ ⟨f, hf, rfl⟩
  change -(f ω) ≤ -(⨅ g ∈ S, g ω); exact EReal.neg_le_neg_iff.mpr (iInf₂_le f hf)
end CompleteLatticeEReal

/-! ### Continuous extension from dense subsets -/

section DenseExtension
variable {K : Type*} [TopologicalSpace K] [ExtremallyDisconnected K]

/-- Every continuous `EReal`-valued map on a dense subset `U ⊆ K` of an extremally disconnected
space has a unique limit along `comap ((↑) : U → K) (𝓝 ω)` at every point `ω : K`. -/
theorem exists_tendsto_of_dense {U : Set K} (hU : Dense U) (g : U → EReal) (hg : Continuous g)
    (ω : K) : ∃ y : EReal, Tendsto g (comap ((↑) : U → K) (𝓝 ω)) (𝓝 y) := by
  let l : Filter U := comap ((↑) : U → K) (𝓝 ω)
  have hl : l.NeBot := hU.comap_val_nhds_neBot ω
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_mapClusterPt (f := l) (u := g) (by simp)
  refine ⟨y, tendsto_nhds_of_unique_mapClusterPt fun x hx ↦ ?_⟩; by_contra hxy
  obtain ⟨W₁, W₂, hW₁, hW₂, hxW₁, hyW₂, hdisjW⟩ := t2_separation hxy
  obtain ⟨V₁, hV₁, hpre₁⟩ := isOpen_induced_iff.mp (hW₁.preimage hg)
  obtain ⟨V₂, hV₂, hpre₂⟩ := isOpen_induced_iff.mp (hW₂.preimage hg)
  have hdisjV : Disjoint V₁ V₂ := by
    rw [disjoint_iff_inter_eq_empty]
    have hsub : U ⊆ (V₁ ∩ V₂)ᶜ := fun z hz hmem ↦ hdisjW.ne_of_mem
      (by change (⟨z, hz⟩ : U) ∈ g ⁻¹' W₁; rw [← hpre₁]; exact hmem.1)
      (by change (⟨z, hz⟩ : U) ∈ g ⁻¹' W₂; rw [← hpre₂]; exact hmem.2) rfl
    have hcl := closure_minimal hsub (hV₁.inter hV₂).isClosed_compl
    rw [hU.closure_eq, univ_subset_iff] at hcl; simpa using congrArg compl hcl
  have hdisjCl := ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hdisjV hV₁ hV₂
  have mem_cl : ∀ {z : EReal} {W : Set EReal} {V : Set K}, MapClusterPt z l g → W ∈ 𝓝 z →
      ((↑) ⁻¹' V : Set U) = g ⁻¹' W → ω ∈ closure V := by
    intro z W V hz hW hpre; rw [mem_closure_iff_nhds]; intro O hO; by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hsub : (↑) ⁻¹' O ⊆ (g ⁻¹' W)ᶜ := fun u hu hgu ↦
      Set.eq_empty_iff_forall_notMem.mp hempty (u : K)
        ⟨hu, by rw [← mem_preimage, hpre]; exact hgu⟩
    have hbot : W ∩ Wᶜ ∈ 𝓝 z ⊓ Filter.map g l :=
      inter_mem_inf hW (mem_map.mpr (mem_of_superset (preimage_mem_comap hO) hsub))
    rw [inter_compl_self] at hbot; exact hz.ne (empty_mem_iff_bot.mp hbot)
  exact hdisjCl.ne_of_mem (mem_cl hx (hW₁.mem_nhds hxW₁) hpre₁)
    (mem_cl hy (hW₂.mem_nhds hyW₂) hpre₂) rfl

/-- Equivalent `𝓝[U] ω` limit form for a continuous `EReal`-valued map on a dense subset `U`. -/
theorem exists_tendsto_nhdsWithin_of_dense {U : Set K} (hU : Dense U) (g : U → EReal)
    (hg : Continuous g) (ω : K) :
    ∃ y : EReal, Tendsto (Function.extend Subtype.val g (fun _ ↦ 0)) (𝓝[U] ω) (𝓝 y) := by
  obtain ⟨y, hy⟩ := exists_tendsto_of_dense hU g hg ω; refine ⟨y, ?_⟩
  have hnw : 𝓝[U] ω = Filter.map ((↑) : U → K) (comap ((↑) : U → K) (𝓝 ω)) := by
    rw [Filter.map_comap, Subtype.range_coe]; rfl
  rw [hnw, tendsto_map'_iff]; exact hy.congr fun u ↦ (Subtype.val_injective.extend_apply g _ u).symm

/-- Canonical continuous extension of a continuous `EReal`-valued map on a dense subset of `K`. -/
@[expose] noncomputable def extendFromDense {U : Set K} (hU : Dense U) (g : U → EReal)
    (hg : Continuous g) : C(K, EReal) :=
  ⟨hU.extend g, hU.continuous_extend (exists_tendsto_of_dense hU g hg)⟩

/-- `extendFromDense hU g hg` agrees with `g` at every point of `U`. -/
@[simp] theorem extendFromDense_apply_mem {U : Set K} (hU : Dense U) (g : U → EReal)
    (hg : Continuous g) {ω : K} (hω : ω ∈ U) : extendFromDense hU g hg ω = g ⟨ω, hω⟩ :=
  hU.extend_eq hg ⟨ω, hω⟩

/-- Uniqueness of continuous extension from a dense subset `U`. -/
theorem extendFromDense_unique {U : Set K} (hU : Dense U) {g : U → EReal} (hg : Continuous g)
    {f : C(K, EReal)} (hf : ∀ (ω : K) (hω : ω ∈ U), f ω = g ⟨ω, hω⟩) :
    f = extendFromDense hU g hg :=
  DFunLike.ext' (hU.extend_unique (fun u ↦ hf u.1 u.2) f.continuous).symm

/-- Monotonicity of `extendFromDense` with respect to pointwise order on `U`. -/
theorem extendFromDense_mono {U : Set K} (hU : Dense U) {g₁ g₂ : U → EReal}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hle : ∀ u : U, g₁ u ≤ g₂ u) :
    extendFromDense hU g₁ hg₁ ≤ extendFromDense hU g₂ hg₂ := by
  have hsub : U ⊆ {ω : K | extendFromDense hU g₁ hg₁ ω ≤ extendFromDense hU g₂ hg₂ ω} :=
    fun ω hω ↦ by
      simpa [extendFromDense_apply_mem hU g₁ hg₁ hω, extendFromDense_apply_mem hU g₂ hg₂ hω] using
        hle ⟨ω, hω⟩
  exact fun ω ↦ closure_minimal hsub
    (isClosed_le (extendFromDense hU g₁ hg₁).continuous (extendFromDense hU g₂ hg₂).continuous)
    (hU ω)
end DenseExtension

end ContinuousMap

/-! ### Extended continuous functions `C^∞(K)` -/

/-- The space `C^∞(K)` of continuous `EReal`-valued functions on `K` finite on a dense set. -/
@[ext]
structure ExtendedContinuous (K : Type*) [TopologicalSpace K] where
  /-- The underlying continuous map into `EReal`. -/
  toContinuousMap : C(K, EReal)
  /-- Density of the finite-valued locus. -/
  dense_finite' : Dense {ω : K | toContinuousMap ω ≠ ⊤ ∧ toContinuousMap ω ≠ ⊥}

namespace ExtendedContinuous

section General
variable {K : Type*} [TopologicalSpace K]

/-- `FunLike` instance viewing `f : ExtendedContinuous K` as a function `K → EReal`. -/
instance instFunLike : FunLike (ExtendedContinuous K) K EReal where
  coe f := f.toContinuousMap
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

/-- `ContinuousMapClass` instance for `ExtendedContinuous K`. -/
instance instContinuousMapClass : ContinuousMapClass (ExtendedContinuous K) K EReal where
  map_continuous f := f.toContinuousMap.continuous

/-- Coercion of `f.toContinuousMap` agrees with coercion of `f`. -/
@[simp] theorem coe_toContinuousMap (f : ExtendedContinuous K) :
    (f.toContinuousMap : K → EReal) = f := rfl

/-- Coercion to `K → EReal` is injective on `ExtendedContinuous K`. -/
theorem coe_injective : Function.Injective (DFunLike.coe : ExtendedContinuous K → K → EReal) :=
  DFunLike.coe_injective

/-- The locus where an extended continuous function takes finite real values. -/
@[expose] def finiteLocus (f : ExtendedContinuous K) : Set K := {ω : K | f ω ≠ ⊤ ∧ f ω ≠ ⊥}

/-- Membership characterization of `ExtendedContinuous.finiteLocus`. -/
@[simp] theorem mem_finiteLocus {f : ExtendedContinuous K} {ω : K} :
    ω ∈ f.finiteLocus ↔ f ω ≠ ⊤ ∧ f ω ≠ ⊥ := Iff.rfl

/-- `f.finiteLocus` is open, being the complement of the closed preimage of `{⊤, ⊥}`. -/
theorem isOpen_finiteLocus (f : ExtendedContinuous K) : IsOpen f.finiteLocus := by
  have hcl : IsClosed ({(⊤ : EReal)} ∪ {(⊥ : EReal)}) :=
    (T1Space.t1 (⊤ : EReal)).union (T1Space.t1 (⊥ : EReal))
  have hEq : f.finiteLocus = (f ⁻¹' ({(⊤ : EReal)} ∪ {(⊥ : EReal)}))ᶜ := by
    ext ω; simp only [finiteLocus, mem_compl_iff, mem_preimage, mem_union, mem_singleton_iff,
      not_or, mem_ofPred_eq]
  rw [hEq, isOpen_compl_iff]; exact hcl.preimage (map_continuous f)

/-- `f.finiteLocus` is dense in `K`. -/
theorem dense_finiteLocus (f : ExtendedContinuous K) : Dense f.finiteLocus := f.dense_finite'

/-- The complement of `f.finiteLocus` is nowhere dense in `K`. -/
theorem isNowhereDense_compl_finiteLocus (f : ExtendedContinuous K) :
    IsNowhereDense (f.finiteLocus)ᶜ :=
  (isClosed_compl_and_isNowhereDense_compl.mpr ⟨f.isOpen_finiteLocus, f.dense_finiteLocus⟩).2

/-- `f.finiteLocus` belongs to the residual (comeagre) filter of `K`. -/
theorem finiteLocus_mem_residual (f : ExtendedContinuous K) : f.finiteLocus ∈ residual K :=
  residual_of_dense_open f.isOpen_finiteLocus f.dense_finiteLocus

/-- Two extended continuous functions agreeing on a dense subset are equal. -/
theorem ext_on_dense {f g : ExtendedContinuous K} {U : Set K} (hU : Dense U)
    (h : ∀ ω ∈ U, f ω = g ω) : f = g :=
  coe_injective ((map_continuous f).ext_on hU (map_continuous g) h)

/-- On a Baire space, two extended continuous functions agreeing on a residual set are equal. -/
theorem ext_on_residual [BaireSpace K] {f g : ExtendedContinuous K}
    (h : ∀ᶠ ω in residual K, f ω = g ω) : f = g :=
  ext_on_dense (dense_of_mem_residual h) fun _ hω ↦ hω

/-- Pointwise partial order on `ExtendedContinuous K`. -/
instance instPartialOrder : PartialOrder (ExtendedContinuous K) :=
  PartialOrder.lift (fun f : ExtendedContinuous K ↦ (f : K → EReal)) coe_injective

/-- Pointwise characterization of `≤` on `ExtendedContinuous K`. -/
theorem le_def {f g : ExtendedContinuous K} : f ≤ g ↔ ∀ ω, f ω ≤ g ω := Iff.rfl

/-- Characterization of `<` on `ExtendedContinuous K`. -/
theorem lt_def {f g : ExtendedContinuous K} : f < g ↔ f ≤ g ∧ ¬ g ≤ f := lt_iff_le_not_ge

/-- An inequality on a dense set extends to all of `K`. -/
theorem le_of_dense {f g : ExtendedContinuous K} {U : Set K} (hU : Dense U)
    (h : ∀ ω ∈ U, f ω ≤ g ω) : f ≤ g := fun ω ↦
  closure_minimal (fun x hx ↦ h x hx) (isClosed_le (map_continuous f) (map_continuous g)) (hU ω)

/-- On a Baire space, an inequality holding on a residual set holds everywhere. -/
theorem le_of_residual [BaireSpace K] {f g : ExtendedContinuous K}
    (h : ∀ᶠ ω in residual K, f ω ≤ g ω) : f ≤ g :=
  le_of_dense (dense_of_mem_residual h) fun _ hω ↦ hω

/-- Density of `f.finiteLocus ∩ g.finiteLocus`. -/
theorem dense_inter_finiteLocus (f g : ExtendedContinuous K) :
    Dense (f.finiteLocus ∩ g.finiteLocus) :=
  f.dense_finiteLocus.inter_of_isOpen_right g.dense_finiteLocus g.isOpen_finiteLocus

/-- Density of `f.finiteLocus ∩ g.finiteLocus ∩ h.finiteLocus`. -/
theorem dense_inter₃_finiteLocus (f g h : ExtendedContinuous K) :
    Dense (f.finiteLocus ∩ g.finiteLocus ∩ h.finiteLocus) :=
  (dense_inter_finiteLocus f g).inter_of_isOpen_right h.dense_finiteLocus h.isOpen_finiteLocus

/-- Density of `⋂ i : Fin n, (X i).finiteLocus`. -/
theorem dense_iInter_finiteLocus {n : ℕ} (X : Fin n → ExtendedContinuous K) :
    Dense (⋂ i : Fin n, (X i).finiteLocus) := by
  rw [← sInter_range]
  exact (finite_range _).dense_sInter (forall_mem_range.mpr fun i ↦ (X i).isOpen_finiteLocus)
    (forall_mem_range.mpr fun i ↦ (X i).dense_finiteLocus)

/-- Continuity of `EReal.toReal ∘ f` on `f.finiteLocus`. -/
theorem continuous_toReal_on_finiteLocus (f : ExtendedContinuous K) :
    Continuous (fun u : f.finiteLocus ↦ (f u.1).toReal) :=
  EReal.continuousOn_toReal.comp_continuous ((map_continuous f).comp continuous_subtype_val)
    fun u ↦ by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨u.2.2, u.2.1⟩

/-- Pointwise lattice structure on `ExtendedContinuous K`. -/
instance instLattice : Lattice (ExtendedContinuous K) where
  sup f g := ⟨f.toContinuousMap ⊔ g.toContinuousMap, (dense_inter_finiteLocus f g).mono
    fun _ hω ↦ by simp [hω.1.1, hω.1.2, hω.2.1, hω.2.2]⟩
  inf f g := ⟨f.toContinuousMap ⊓ g.toContinuousMap, (dense_inter_finiteLocus f g).mono
    fun _ hω ↦ by simp [hω.1.1, hω.1.2, hω.2.1, hω.2.2]⟩
  le_sup_left _ _ _ := le_sup_left; le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 ω := sup_le (h1 ω) (h2 ω)
  inf_le_left _ _ _ := inf_le_left; inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 ω := le_inf (h1 ω) (h2 ω)

/-- Pointwise evaluation of binary supremum on `ExtendedContinuous K`. -/
@[simp] theorem sup_apply (f g : ExtendedContinuous K) (ω : K) : (f ⊔ g) ω = f ω ⊔ g ω := rfl

/-- Pointwise evaluation of binary infimum on `ExtendedContinuous K`. -/
@[simp] theorem inf_apply (f g : ExtendedContinuous K) (ω : K) : (f ⊓ g) ω = f ω ⊓ g ω := rfl

/-- Pointwise zero element of `ExtendedContinuous K`. -/
instance instZero : Zero (ExtendedContinuous K) where
  zero :=
    ⟨_root_.ContinuousMap.const K 0,
      dense_univ.mono fun _ _ ↦ ⟨EReal.zero_ne_top, EReal.zero_ne_bot⟩⟩

/-- Pointwise evaluation of `0 : ExtendedContinuous K`. -/
@[simp] theorem zero_apply (ω : K) : (0 : ExtendedContinuous K) ω = 0 := rfl

/-- The finite locus of `0 : ExtendedContinuous K` is `Set.univ`. -/
@[simp] theorem finiteLocus_zero : (0 : ExtendedContinuous K).finiteLocus = univ := by ext ω; simp

/-- Pointwise unit element of `ExtendedContinuous K`. -/
instance instOne : One (ExtendedContinuous K) where
  one :=
    ⟨_root_.ContinuousMap.const K 1,
      dense_univ.mono fun _ _ ↦ ⟨by simp [← EReal.coe_one], by simp [← EReal.coe_one]⟩⟩

/-- Pointwise evaluation of `1 : ExtendedContinuous K`. -/
@[simp] theorem one_apply (ω : K) : (1 : ExtendedContinuous K) ω = 1 := rfl

/-- The finite locus of `1 : ExtendedContinuous K` is `Set.univ`. -/
@[simp] theorem finiteLocus_one : (1 : ExtendedContinuous K).finiteLocus = univ := by
  ext ω; simp [← EReal.coe_one]

/-- Pointwise negation on `ExtendedContinuous K`. -/
instance instNeg : Neg (ExtendedContinuous K) where
  neg f :=
    ⟨-f.toContinuousMap, f.dense_finiteLocus.mono fun _ hω ↦
      ⟨by simpa using hω.2, by simpa using hω.1⟩⟩

/-- Pointwise evaluation of `-f` in `ExtendedContinuous K`. -/
@[simp] theorem neg_apply (f : ExtendedContinuous K) (ω : K) : (-f) ω = -f ω := rfl

/-- Negation preserves the finite locus. -/
@[simp] theorem finiteLocus_neg (f : ExtendedContinuous K) :
    (-f).finiteLocus = f.finiteLocus := by
  ext ω; simp [and_comm]

/-- Indicator function `1_U` of a clopen set `U : TopologicalSpace.Clopens K` in `C^∞(K)`. -/
@[expose] def indicator (U : Clopens K) : ExtendedContinuous K where
  toContinuousMap :=
    { toFun := fun ω ↦ @ite _ (ω ∈ U) (Classical.propDecidable _) (1 : EReal) 0
      continuous_toFun := by
        classical
        have hcomp :
            (fun ω : K ↦ @ite _ (ω ∈ U) (Classical.propDecidable _) (1 : EReal) 0) =
              (fun b : Bool ↦ if b then (1 : EReal) else 0) ∘ (U : Set K).boolIndicator := by
          ext ω; by_cases hω : ω ∈ (U : Set K)
          · have hmem : ω ∈ U := hω; simp [hmem, (Set.mem_iff_boolIndicator (U : Set K) ω).mp hω]
          · have hmem : ω ∉ U := hω
            simp [hmem, (Set.notMem_iff_boolIndicator (U : Set K) ω).mp hω]
        rw [hcomp]; exact continuous_of_discreteTopology.comp
          ((continuous_boolIndicator_iff_isClopen _).mpr U.isClopen) }
  dense_finite' := dense_univ.mono fun ω _ ↦ by
    classical
    by_cases hω : ω ∈ U <;> simp [hω, ← EReal.coe_one]

/-- Pointwise evaluation of `ExtendedContinuous.indicator`. -/
@[simp] theorem indicator_apply (U : Clopens K) (ω : K) :
    indicator U ω = @ite _ (ω ∈ U) (Classical.propDecidable _) 1 0 := rfl

/-- The finite locus of a clopen indicator is `Set.univ`. -/
@[simp] theorem finiteLocus_indicator (U : Clopens K) : (indicator U).finiteLocus = univ := by
  classical
  ext ω; by_cases hω : ω ∈ U <;> simp [hω, ← EReal.coe_one]

/-- `indicator` is monotone in the clopen set `U`. -/
theorem indicator_mono : Monotone (indicator (K := K)) := by
  classical
  intro U V hUV ω
  by_cases hω : ω ∈ U
  · simp [hω, hUV hω]
  · by_cases hω' : ω ∈ V <;> simp [hω, hω']

/-- `indicator` preserves binary suprema of clopen sets. -/
@[simp] theorem indicator_sup (U V : Clopens K) :
    indicator (U ⊔ V) = indicator U ⊔ indicator V := by
  classical
  ext ω
  by_cases hωU : ω ∈ U <;> by_cases hωV : ω ∈ V <;>
    simp [hωU, hωV, show ω ∈ U ⊔ V ↔ ω ∈ U ∨ ω ∈ V from Iff.rfl]

/-- `indicator` preserves binary infima of clopen sets. -/
@[simp] theorem indicator_inf (U V : Clopens K) :
    indicator (U ⊓ V) = indicator U ⊓ indicator V := by
  classical
  ext ω
  by_cases hωU : ω ∈ U <;> by_cases hωV : ω ∈ V <;>
    simp [hωU, hωV, show ω ∈ U ⊓ V ↔ ω ∈ U ∧ ω ∈ V from Iff.rfl]

/-- Indicator of the empty clopen set is `0`. -/
@[simp] theorem indicator_bot : indicator (⊥ : Clopens K) = 0 := by
  classical
  ext ω; have hnot : ω ∉ (⊥ : Clopens K) := notMem_empty ω; simp [hnot]

/-- Indicator of the whole-space clopen set is `1`. -/
@[simp] theorem indicator_top : indicator (⊤ : Clopens K) = 1 := by
  classical
  ext ω; have hmem : ω ∈ (⊤ : Clopens K) := mem_univ ω; simp [hmem]

/-- Continuity helper for binary real liftings on `f.finiteLocus ∩ g.finiteLocus`. -/
theorem continuous_liftBinaryRealFun (f g : ExtendedContinuous K) {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous fun p : ℝ × ℝ ↦ φ p.1 p.2) :
    Continuous (fun u : ↑(f.finiteLocus ∩ g.finiteLocus) ↦
      ((φ (f u.1).toReal (g u.1).toReal : ℝ) : EReal)) :=
  continuous_coe_real_ereal.comp (hφ.comp
    (((continuous_toReal_on_finiteLocus f).comp (continuous_inclusion inter_subset_left)).prodMk
     ((continuous_toReal_on_finiteLocus g).comp (continuous_inclusion inter_subset_right))))

/-- Continuity helper for `compReal`. -/
theorem continuous_compRealFun (f : C(ℝ, ℝ)) (X : ExtendedContinuous K) :
    Continuous (fun u : X.finiteLocus ↦ ((f (X u.1).toReal : ℝ) : EReal)) :=
  continuous_coe_real_ereal.comp (f.continuous.comp (continuous_toReal_on_finiteLocus X))

/-- Continuity helper for `compPiReal`. -/
theorem continuous_compPiRealFun {n : ℕ} (f : C(Fin n → ℝ, ℝ))
    (X : Fin n → ExtendedContinuous K) :
    Continuous (fun u : ↑(⋂ i : Fin n, (X i).finiteLocus) ↦
      ((f (fun i ↦ (X i u.1).toReal) : ℝ) : EReal)) :=
  continuous_coe_real_ereal.comp (f.continuous.comp (continuous_pi fun i ↦
    (continuous_toReal_on_finiteLocus (X i)).comp
      (continuous_inclusion (iInter_subset (fun j ↦ (X j).finiteLocus) i))))

end General

/-! ### Algebraic, order, and Dedekind-complete lattice structure on `C^∞(K)` -/

section ExtremallyDisconnectedAlgebra
open scoped PaperLib.ContinuousMap
variable {K : Type*} [TopologicalSpace K] [ExtremallyDisconnected K]

private lemma ereal_coe_max (a b : ℝ) : ((a ⊔ b : ℝ) : EReal) = (a : EReal) ⊔ (b : EReal) :=
  EReal.coe_strictMono.monotone.map_max

private lemma ereal_coe_min (a b : ℝ) : ((a ⊓ b : ℝ) : EReal) = (a : EReal) ⊓ (b : EReal) :=
  EReal.coe_strictMono.monotone.map_min

/-- Constructs an `ExtendedContinuous K` from a continuous `ℝ`-valued function on a dense set. -/
@[expose] def ofDenseRealFun {D : Set K} (hd : Dense D) (g : D → ℝ) (hg : Continuous g) :
    ExtendedContinuous K :=
  let gFun : D → EReal := fun u ↦ (g u : EReal)
  have hcont : Continuous gFun := continuous_coe_real_ereal.comp hg
  { toContinuousMap := ContinuousMap.extendFromDense hd gFun hcont
    dense_finite' := hd.mono fun ω hω ↦ by
      change ContinuousMap.extendFromDense hd gFun hcont ω ≠ ⊤ ∧
        ContinuousMap.extendFromDense hd gFun hcont ω ≠ ⊥
      rw [ContinuousMap.extendFromDense_apply_mem hd gFun hcont hω]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩ }

/-- Pointwise evaluation of `ofDenseRealFun` on its dense defining domain. -/
@[simp] theorem ofDenseRealFun_apply_of_mem {D : Set K} (hd : Dense D) (g : D → ℝ)
    (hg : Continuous g) {ω : K} (hω : ω ∈ D) :
    ofDenseRealFun hd g hg ω = (g ⟨ω, hω⟩ : EReal) :=
  ContinuousMap.extendFromDense_apply_mem hd _ (continuous_coe_real_ereal.comp hg) hω

/-- Every point of the dense domain `D` lies in `(ofDenseRealFun hd g hg).finiteLocus`. -/
theorem subset_finiteLocus_ofDenseRealFun {D : Set K} (hd : Dense D) (g : D → ℝ)
    (hg : Continuous g) : D ⊆ (ofDenseRealFun hd g hg).finiteLocus := fun ω hω ↦ by
  rw [mem_finiteLocus, ofDenseRealFun_apply_of_mem hd g hg hω]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Binary lifting via `ContinuousMap.extendFromDense` on `f.finiteLocus ∩ g.finiteLocus`. -/
@[expose] def liftBinaryReal (f g : ExtendedContinuous K) (φ : ℝ → ℝ → ℝ)
    (hφ : Continuous fun p : ℝ × ℝ ↦ φ p.1 p.2) : ExtendedContinuous K :=
  ofDenseRealFun (dense_inter_finiteLocus f g)
    (fun u ↦ φ (f u.1).toReal (g u.1).toReal)
    (hφ.comp
      (((continuous_toReal_on_finiteLocus f).comp (continuous_inclusion inter_subset_left)).prodMk
       ((continuous_toReal_on_finiteLocus g).comp (continuous_inclusion inter_subset_right))))

private lemma liftBinaryReal_apply {f g : ExtendedContinuous K} {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous fun p : ℝ × ℝ ↦ φ p.1 p.2) {ω : K}
    (hf : ω ∈ f.finiteLocus) (hg : ω ∈ g.finiteLocus) :
    liftBinaryReal f g φ hφ ω = ((φ (f ω).toReal (g ω).toReal : ℝ) : EReal) :=
  ofDenseRealFun_apply_of_mem (dense_inter_finiteLocus f g) _ _ ⟨hf, hg⟩

private lemma liftBinaryReal_mem {f g : ExtendedContinuous K} {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous fun p : ℝ × ℝ ↦ φ p.1 p.2) {ω : K}
    (hf : ω ∈ f.finiteLocus) (hg : ω ∈ g.finiteLocus) :
    ω ∈ (liftBinaryReal f g φ hφ).finiteLocus := by
  rw [mem_finiteLocus, liftBinaryReal_apply hφ hf hg]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Commutative ring structure on `ExtendedContinuous K` when `K` is extremally disconnected. -/
instance instCommRing : CommRing (ExtendedContinuous K) :=
  let addFn (f g : ExtendedContinuous K) : ExtendedContinuous K :=
    liftBinaryReal f g (· + ·) continuous_add
  let mulFn (f g : ExtendedContinuous K) : ExtendedContinuous K :=
    liftBinaryReal f g (· * ·) continuous_mul
  { zero := instZero.zero
    one := instOne.one
    neg := instNeg.neg
    add := addFn
    mul := mulFn
    sub := fun f g ↦ addFn f (-g)
    nsmul := @nsmulRec _ ⟨instZero.zero⟩ ⟨addFn⟩
    zsmul := @zsmulRec _ ⟨instZero.zero⟩ ⟨addFn⟩ ⟨instNeg.neg⟩
      (@nsmulRec _ ⟨instZero.zero⟩ ⟨addFn⟩)
    npow := @npowRec _ ⟨instOne.one⟩ ⟨mulFn⟩
    sub_eq_add_neg := fun _ _ ↦ rfl
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    npow_zero := fun _ ↦ rfl
    npow_succ := fun _ _ ↦ rfl
    add_assoc := fun f g h ↦
      ext_on_dense (dense_inter₃_finiteLocus f g h) fun ω ⟨⟨hf, hg⟩, hh⟩ ↦ by
        change liftBinaryReal (liftBinaryReal f g (· + ·) continuous_add) h
            (· + ·) continuous_add ω =
          liftBinaryReal f (liftBinaryReal g h (· + ·) continuous_add) (· + ·) continuous_add ω
        rw [liftBinaryReal_apply continuous_add (liftBinaryReal_mem continuous_add hf hg) hh,
          liftBinaryReal_apply continuous_add hf hg,
          liftBinaryReal_apply continuous_add hf (liftBinaryReal_mem continuous_add hg hh),
          liftBinaryReal_apply continuous_add hg hh]
        simp only [EReal.toReal_coe]; exact congrArg Real.toEReal (by ring)
    zero_add := fun f ↦ ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
      have h0 : ω ∈ (0 : ExtendedContinuous K).finiteLocus := by simp
      change liftBinaryReal 0 f (· + ·) continuous_add ω = f ω
      rw [liftBinaryReal_apply continuous_add h0 hf, zero_apply]
      change ((0 + (f ω).toReal : ℝ) : EReal) = f ω
      rw [zero_add, EReal.coe_toReal hf.1 hf.2]
    add_zero := fun f ↦ ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
      have h0 : ω ∈ (0 : ExtendedContinuous K).finiteLocus := by simp
      change liftBinaryReal f 0 (· + ·) continuous_add ω = f ω
      rw [liftBinaryReal_apply continuous_add hf h0, zero_apply]
      change (((f ω).toReal + 0 : ℝ) : EReal) = f ω
      rw [add_zero, EReal.coe_toReal hf.1 hf.2]
    neg_add_cancel := fun f ↦ ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
      have hnf : ω ∈ (-f).finiteLocus := by simpa using hf
      change liftBinaryReal (-f) f (· + ·) continuous_add ω = (0 : ExtendedContinuous K) ω
      rw [liftBinaryReal_apply continuous_add hnf hf, neg_apply, zero_apply]
      simp [EReal.toReal_neg_eq]
    add_comm := fun f g ↦ ext_on_dense (dense_inter_finiteLocus f g) fun ω ⟨hf, hg⟩ ↦ by
      change liftBinaryReal f g (· + ·) continuous_add ω =
        liftBinaryReal g f (· + ·) continuous_add ω
      rw [liftBinaryReal_apply continuous_add hf hg,
        liftBinaryReal_apply continuous_add hg hf, add_comm]
    left_distrib := fun f g h ↦
      ext_on_dense (dense_inter₃_finiteLocus f g h) fun ω ⟨⟨hf, hg⟩, hh⟩ ↦ by
        change liftBinaryReal f (liftBinaryReal g h (· + ·) continuous_add)
            (· * ·) continuous_mul ω =
          liftBinaryReal (liftBinaryReal f g (· * ·) continuous_mul)
            (liftBinaryReal f h (· * ·) continuous_mul) (· + ·) continuous_add ω
        rw [liftBinaryReal_apply continuous_mul hf (liftBinaryReal_mem continuous_add hg hh),
          liftBinaryReal_apply continuous_add hg hh,
          liftBinaryReal_apply continuous_add (liftBinaryReal_mem continuous_mul hf hg)
            (liftBinaryReal_mem continuous_mul hf hh),
          liftBinaryReal_apply continuous_mul hf hg, liftBinaryReal_apply continuous_mul hf hh]
        simp only [EReal.toReal_coe]; exact congrArg Real.toEReal (by ring)
    right_distrib := fun f g h ↦
      ext_on_dense (dense_inter₃_finiteLocus f g h) fun ω ⟨⟨hf, hg⟩, hh⟩ ↦ by
        change liftBinaryReal (liftBinaryReal f g (· + ·) continuous_add) h
            (· * ·) continuous_mul ω =
          liftBinaryReal (liftBinaryReal f h (· * ·) continuous_mul)
            (liftBinaryReal g h (· * ·) continuous_mul) (· + ·) continuous_add ω
        rw [liftBinaryReal_apply continuous_mul (liftBinaryReal_mem continuous_add hf hg) hh,
          liftBinaryReal_apply continuous_add hf hg,
          liftBinaryReal_apply continuous_add (liftBinaryReal_mem continuous_mul hf hh)
            (liftBinaryReal_mem continuous_mul hg hh),
          liftBinaryReal_apply continuous_mul hf hh, liftBinaryReal_apply continuous_mul hg hh]
        simp only [EReal.toReal_coe]; exact congrArg Real.toEReal (by ring)
    zero_mul := fun f ↦ ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
      have h0 : ω ∈ (0 : ExtendedContinuous K).finiteLocus := by simp
      change liftBinaryReal 0 f (· * ·) continuous_mul ω = (0 : ExtendedContinuous K) ω
      rw [liftBinaryReal_apply continuous_mul h0 hf, zero_apply]
      change ((0 * (f ω).toReal : ℝ) : EReal) = 0; simp
    mul_zero := fun f ↦ ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
      have h0 : ω ∈ (0 : ExtendedContinuous K).finiteLocus := by simp
      change liftBinaryReal f 0 (· * ·) continuous_mul ω = (0 : ExtendedContinuous K) ω
      rw [liftBinaryReal_apply continuous_mul hf h0, zero_apply]
      change (((f ω).toReal * 0 : ℝ) : EReal) = 0; simp
    mul_assoc := fun f g h ↦
      ext_on_dense (dense_inter₃_finiteLocus f g h) fun ω ⟨⟨hf, hg⟩, hh⟩ ↦ by
        change liftBinaryReal (liftBinaryReal f g (· * ·) continuous_mul) h
            (· * ·) continuous_mul ω =
          liftBinaryReal f (liftBinaryReal g h (· * ·) continuous_mul) (· * ·) continuous_mul ω
        rw [liftBinaryReal_apply continuous_mul (liftBinaryReal_mem continuous_mul hf hg) hh,
          liftBinaryReal_apply continuous_mul hf hg,
          liftBinaryReal_apply continuous_mul hf (liftBinaryReal_mem continuous_mul hg hh),
          liftBinaryReal_apply continuous_mul hg hh]
        simp only [EReal.toReal_coe]; exact congrArg Real.toEReal (by ring)
    one_mul := fun f ↦ ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
      have ho : ω ∈ (1 : ExtendedContinuous K).finiteLocus := by simp
      change liftBinaryReal 1 f (· * ·) continuous_mul ω = f ω
      rw [liftBinaryReal_apply continuous_mul ho hf, one_apply]
      change ((1 * (f ω).toReal : ℝ) : EReal) = f ω
      rw [one_mul, EReal.coe_toReal hf.1 hf.2]
    mul_one := fun f ↦ ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
      have ho : ω ∈ (1 : ExtendedContinuous K).finiteLocus := by simp
      change liftBinaryReal f 1 (· * ·) continuous_mul ω = f ω
      rw [liftBinaryReal_apply continuous_mul hf ho, one_apply]
      change (((f ω).toReal * 1 : ℝ) : EReal) = f ω
      rw [mul_one, EReal.coe_toReal hf.1 hf.2]
    mul_comm := fun f g ↦ ext_on_dense (dense_inter_finiteLocus f g) fun ω ⟨hf, hg⟩ ↦ by
      change liftBinaryReal f g (· * ·) continuous_mul ω =
        liftBinaryReal g f (· * ·) continuous_mul ω
      rw [liftBinaryReal_apply continuous_mul hf hg,
        liftBinaryReal_apply continuous_mul hg hf, mul_comm] }

/-- Pointwise addition on the joint finite locus. -/
@[simp] theorem add_apply_of_mem {f g : ExtendedContinuous K} {ω : K}
    (hf : ω ∈ f.finiteLocus) (hg : ω ∈ g.finiteLocus) : (f + g) ω = f ω + g ω := by
  have h := liftBinaryReal_apply continuous_add hf hg; change (f + g) ω = _ at h
  rw [h, EReal.coe_add, EReal.coe_toReal hf.1 hf.2, EReal.coe_toReal hg.1 hg.2]

/-- Pointwise multiplication on the joint finite locus. -/
@[simp] theorem mul_apply_of_mem {f g : ExtendedContinuous K} {ω : K}
    (hf : ω ∈ f.finiteLocus) (hg : ω ∈ g.finiteLocus) : (f * g) ω = f ω * g ω := by
  have h := liftBinaryReal_apply continuous_mul hf hg; change (f * g) ω = _ at h
  rw [h, EReal.coe_mul, EReal.coe_toReal hf.1 hf.2, EReal.coe_toReal hg.1 hg.2]

/-- Pointwise subtraction on the joint finite locus. -/
@[simp] theorem sub_apply_of_mem {f g : ExtendedContinuous K} {ω : K}
    (hf : ω ∈ f.finiteLocus) (hg : ω ∈ g.finiteLocus) : (f - g) ω = f ω - g ω := by
  have hng : ω ∈ (-g).finiteLocus := by simpa using hg
  rw [sub_eq_add_neg, add_apply_of_mem hf hng, neg_apply, sub_eq_add_neg]

private lemma add_mem_finiteLocus {f g : ExtendedContinuous K} {ω : K}
    (hf : ω ∈ f.finiteLocus) (hg : ω ∈ g.finiteLocus) : ω ∈ (f + g).finiteLocus :=
  liftBinaryReal_mem continuous_add hf hg

/-- Continuous single-variable real functional calculus on `C^∞(K)`. -/
@[expose] def compReal (f : C(ℝ, ℝ)) (X : ExtendedContinuous K) : ExtendedContinuous K :=
  ofDenseRealFun X.dense_finiteLocus (fun u ↦ f (X u.1).toReal)
    (f.continuous.comp (continuous_toReal_on_finiteLocus X))

/-- Evaluation of `compReal f X` on `X.finiteLocus`. -/
@[simp] theorem compReal_apply_of_mem {f : C(ℝ, ℝ)} {X : ExtendedContinuous K} {ω : K}
    (hω : ω ∈ X.finiteLocus) : compReal f X ω = ((f (X ω).toReal : ℝ) : EReal) :=
  ofDenseRealFun_apply_of_mem X.dense_finiteLocus _ _ hω

/-- Any point in `X.finiteLocus` lies in `(compReal f X).finiteLocus`. -/
theorem finiteLocus_subset_compReal (f : C(ℝ, ℝ)) (X : ExtendedContinuous K) :
    X.finiteLocus ⊆ (compReal f X).finiteLocus :=
  subset_finiteLocus_ofDenseRealFun X.dense_finiteLocus _ _

private lemma smulVal_apply (c : ℝ) {f : ExtendedContinuous K} {ω : K} (hf : ω ∈ f.finiteLocus) :
    compReal ⟨(c * ·), continuous_const.mul continuous_id⟩ f ω = (c : EReal) * f ω := by
  have h : compReal ⟨(c * ·), continuous_const.mul continuous_id⟩ f ω =
      ((c * (f ω).toReal : ℝ) : EReal) := compReal_apply_of_mem hf
  rw [h, EReal.coe_mul, EReal.coe_toReal hf.1 hf.2]

private lemma smulVal_mem (c : ℝ) {f : ExtendedContinuous K} {ω : K} (hf : ω ∈ f.finiteLocus) :
    ω ∈ (compReal ⟨(c * ·), continuous_const.mul continuous_id⟩ f).finiteLocus :=
  finiteLocus_subset_compReal _ f hf

/-- `ℝ`-module structure on `ExtendedContinuous K`. -/
instance instModuleReal : Module ℝ (ExtendedContinuous K) where
  smul c f := compReal ⟨(c * ·), continuous_const.mul continuous_id⟩ f
  one_smul f := ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
    change compReal ⟨(1 * ·), continuous_const.mul continuous_id⟩ f ω = f ω
    rw [smulVal_apply 1 hf]; simp
  mul_smul r s f := ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
    change compReal ⟨((r * s) * ·), continuous_const.mul continuous_id⟩ f ω =
      compReal ⟨(r * ·), continuous_const.mul continuous_id⟩
        (compReal ⟨(s * ·), continuous_const.mul continuous_id⟩ f) ω
    rw [smulVal_apply (r * s) hf, smulVal_apply r (smulVal_mem s hf), smulVal_apply s hf,
      EReal.coe_mul, mul_assoc]
  smul_zero r := ext_on_dense dense_univ fun ω _ ↦ by
    change compReal ⟨(r * ·), continuous_const.mul continuous_id⟩ 0 ω = (0 : ExtendedContinuous K) ω
    rw [smulVal_apply r (by simp), zero_apply, mul_zero]
  smul_add r f g := ext_on_dense (dense_inter_finiteLocus f g) fun ω ⟨hf, hg⟩ ↦ by
    change compReal ⟨(r * ·), continuous_const.mul continuous_id⟩ (f + g) ω =
      (compReal ⟨(r * ·), continuous_const.mul continuous_id⟩ f +
        compReal ⟨(r * ·), continuous_const.mul continuous_id⟩ g) ω
    rw [smulVal_apply r (add_mem_finiteLocus hf hg), add_apply_of_mem hf hg,
      add_apply_of_mem (smulVal_mem r hf) (smulVal_mem r hg),
      smulVal_apply r hf, smulVal_apply r hg]
    lift f ω to ℝ using ⟨hf.1, hf.2⟩ with a; lift g ω to ℝ using ⟨hg.1, hg.2⟩ with b
    norm_cast; exact mul_add r a b
  add_smul r s f := ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
    change compReal ⟨((r + s) * ·), continuous_const.mul continuous_id⟩ f ω =
      (compReal ⟨(r * ·), continuous_const.mul continuous_id⟩ f +
        compReal ⟨(s * ·), continuous_const.mul continuous_id⟩ f) ω
    rw [smulVal_apply (r + s) hf, add_apply_of_mem (smulVal_mem r hf) (smulVal_mem s hf),
      smulVal_apply r hf, smulVal_apply s hf]
    lift f ω to ℝ using ⟨hf.1, hf.2⟩ with a; norm_cast; exact add_mul r s a
  zero_smul f := ext_on_dense f.dense_finiteLocus fun ω hf ↦ by
    change compReal ⟨(0 * ·), continuous_const.mul continuous_id⟩ f ω = (0 : ExtendedContinuous K) ω
    rw [smulVal_apply 0 hf, EReal.coe_zero, zero_mul, zero_apply]

/-- Pointwise scalar multiplication on `f.finiteLocus`. -/
@[simp] theorem smul_apply_of_mem (c : ℝ) {f : ExtendedContinuous K} {ω : K}
    (hf : ω ∈ f.finiteLocus) : (c • f) ω = (c : EReal) * f ω := smulVal_apply c hf

/-- Ordered ring structure on `ExtendedContinuous K` (providing `IsOrderedAddMonoid`). -/
@[expose] instance instIsOrderedRing : IsOrderedRing (ExtendedContinuous K) where
  add_le_add_left f g hfg c := le_of_dense (dense_inter₃_finiteLocus c f g)
    fun ω ⟨⟨hc, hf⟩, hg⟩ ↦ by
      rw [add_apply_of_mem hf hc, add_apply_of_mem hg hc]; exact add_le_add (hfg ω) le_rfl
  zero_le_one := fun _ ↦ (zero_le_one : (0 : EReal) ≤ 1)
  mul_le_mul_of_nonneg_left f hf g₁ g₂ hg := le_of_dense (dense_inter₃_finiteLocus f g₁ g₂)
    fun ω ⟨⟨hfω, hg₁⟩, hg₂⟩ ↦ by
      rw [mul_apply_of_mem hfω hg₁, mul_apply_of_mem hfω hg₂]
      exact mul_le_mul_of_nonneg_left (hg ω) (hf ω)
  mul_le_mul_of_nonneg_right f hf g₁ g₂ hg := le_of_dense (dense_inter₃_finiteLocus f g₁ g₂)
    fun ω ⟨⟨hfω, hg₁⟩, hg₂⟩ ↦ by
      rw [mul_apply_of_mem hg₁ hfω, mul_apply_of_mem hg₂ hfω]
      exact mul_le_mul_of_nonneg_right (hg ω) (hf ω)

/-- Ordered `ℝ`-module structure on `ExtendedContinuous K` (providing `PosSMulMono ℝ`). -/
@[expose] instance instIsOrderedModuleReal : IsOrderedModule ℝ (ExtendedContinuous K) where
  smul_le_smul_of_nonneg_left c hc f g hfg := le_of_dense (dense_inter_finiteLocus f g)
    fun ω ⟨hf, hg⟩ ↦ by
      rw [smul_apply_of_mem c hf, smul_apply_of_mem c hg]
      exact mul_le_mul_of_nonneg_left (hfg ω) (EReal.coe_nonneg.mpr hc)
  smul_le_smul_of_nonneg_right f hf c₁ c₂ hc := le_of_dense f.dense_finiteLocus fun ω hfω ↦ by
    rw [smul_apply_of_mem c₁ hfω, smul_apply_of_mem c₂ hfω]
    exact mul_le_mul_of_nonneg_right (EReal.coe_le_coe hc) (hf ω)

/-- Density of the finite locus of `sSup (toContinuousMap '' S)`. -/
theorem dense_finite_sSup_of_bddAbove {S : Set (ExtendedContinuous K)}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    Dense {ω : K | sSup (toContinuousMap '' S) ω ≠ ⊤ ∧ sSup (toContinuousMap '' S) ω ≠ ⊥} := by
  obtain ⟨f₀, hf₀⟩ := hne; obtain ⟨g, hg⟩ := hbdd
  have hle₁ : f₀.toContinuousMap ≤ sSup (toContinuousMap '' S) :=
    le_sSup (mem_image_of_mem toContinuousMap hf₀)
  have hle₂ : sSup (toContinuousMap '' S) ≤ g.toContinuousMap :=
    sSup_le (by rintro _ ⟨f, hf, rfl⟩; exact hg hf)
  refine (dense_inter_finiteLocus f₀ g).mono fun ω hω ↦ ?_
  exact ⟨(lt_of_le_of_lt (hle₂ ω) (lt_top_iff_ne_top.mpr hω.2.1)).ne,
    (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hω.1.2) (hle₁ ω)).ne'⟩

/-- Density of the finite locus of `sInf (toContinuousMap '' S)`. -/
theorem dense_finite_sInf_of_bddBelow {S : Set (ExtendedContinuous K)}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    Dense {ω : K | sInf (toContinuousMap '' S) ω ≠ ⊤ ∧ sInf (toContinuousMap '' S) ω ≠ ⊥} := by
  obtain ⟨f₀, hf₀⟩ := hne; obtain ⟨g, hg⟩ := hbdd
  have hle₁ : g.toContinuousMap ≤ sInf (toContinuousMap '' S) :=
    le_sInf (by rintro _ ⟨f, hf, rfl⟩; exact hg hf)
  have hle₂ : sInf (toContinuousMap '' S) ≤ f₀.toContinuousMap :=
    sInf_le (mem_image_of_mem toContinuousMap hf₀)
  refine (dense_inter_finiteLocus g f₀).mono fun ω hω ↦ ?_
  exact ⟨(lt_of_le_of_lt (hle₂ ω) (lt_top_iff_ne_top.mpr hω.2.1)).ne,
    (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hω.1.2) (hle₁ ω)).ne'⟩

/-- Dedekind-complete lattice on `ExtendedContinuous K` via `CompleteLattice C(K, EReal)`. -/
instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (ExtendedContinuous K) where
  toLattice := instLattice
  sSup S := @dite _ (S.Nonempty ∧ BddAbove S) (Classical.propDecidable _)
    (fun h ↦ ⟨sSup (toContinuousMap '' S), dense_finite_sSup_of_bddAbove h.1 h.2⟩) (fun _ ↦ 0)
  sInf S := @dite _ (S.Nonempty ∧ BddBelow S) (Classical.propDecidable _)
    (fun h ↦ ⟨sInf (toContinuousMap '' S), dense_finite_sInf_of_bddBelow h.1 h.2⟩) (fun _ ↦ 0)
  isLUB_csSup S hne hbdd := by
    change IsLUB S (@dite _ (S.Nonempty ∧ BddAbove S) (Classical.propDecidable _) _ _)
    rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]
    exact ⟨fun _ hf ω ↦ le_sSup (mem_image_of_mem toContinuousMap hf) ω,
      fun g hg ω ↦ sSup_le (a := g.toContinuousMap) (by rintro _ ⟨f, hf, rfl⟩; exact hg hf) ω⟩
  isGLB_csInf S hne hbdd := by
    change IsGLB S (@dite _ (S.Nonempty ∧ BddBelow S) (Classical.propDecidable _) _ _)
    rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]
    exact ⟨fun _ hf ω ↦ sInf_le (mem_image_of_mem toContinuousMap hf) ω,
      fun g hg ω ↦ le_sInf (a := g.toContinuousMap) (by rintro _ ⟨f, hf, rfl⟩; exact hg hf) ω⟩

/-- Underlying continuous map of `sSup S` for a nonempty bounded-above set `S`. -/
@[simp] theorem coe_sSup_of_bddAbove {S : Set (ExtendedContinuous K)}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    (sSup S).toContinuousMap = sSup (toContinuousMap '' S) := by
  change toContinuousMap (@dite (ExtendedContinuous K)
    (S.Nonempty ∧ BddAbove S) (Classical.propDecidable _) _ _) = _
  rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]

/-- Underlying continuous map of `sInf S` for a nonempty bounded-below set `S`. -/
@[simp] theorem coe_sInf_of_bddBelow {S : Set (ExtendedContinuous K)}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    (sInf S).toContinuousMap = sInf (toContinuousMap '' S) := by
  change toContinuousMap (@dite (ExtendedContinuous K)
    (S.Nonempty ∧ BddBelow S) (Classical.propDecidable _) _ _) = _
  rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]

/-- Residual pointwise characterization of `sSup S` in `ExtendedContinuous K`. -/
theorem eventually_residual_csSup_apply {S : Set (ExtendedContinuous K)}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∀ᶠ ω in residual K, (sSup S) ω = ⨆ f ∈ S, f ω := by
  filter_upwards [ContinuousMap.eventually_residual_ereal_sSup_apply (toContinuousMap '' S)]
    with ω hω
  have h1 : (sSup S) ω = (sSup (toContinuousMap '' S)) ω := by
    rw [← coe_toContinuousMap (sSup S), coe_sSup_of_bddAbove hne hbdd]
  rw [h1, hω]
  refine le_antisymm (iSup₂_le ?_) (iSup₂_le fun f hf ↦
    le_iSup₂ (f := fun u _ ↦ u ω) f.toContinuousMap (mem_image_of_mem toContinuousMap hf))
  rintro _ ⟨f, hf, rfl⟩; exact le_iSup₂ (f := fun g _ ↦ g ω) f hf

/-- Residual pointwise characterization of `sInf S` in `ExtendedContinuous K`. -/
theorem eventually_residual_csInf_apply {S : Set (ExtendedContinuous K)}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    ∀ᶠ ω in residual K, (sInf S) ω = ⨅ f ∈ S, f ω := by
  filter_upwards [ContinuousMap.eventually_residual_ereal_sInf_apply (toContinuousMap '' S)]
    with ω hω
  have h1 : (sInf S) ω = (sInf (toContinuousMap '' S)) ω := by
    rw [← coe_toContinuousMap (sInf S), coe_sInf_of_bddBelow hne hbdd]
  rw [h1, hω]
  refine le_antisymm (le_iInf₂ fun f hf ↦
    iInf₂_le (f := fun u _ ↦ u ω) f.toContinuousMap (mem_image_of_mem toContinuousMap hf))
    (le_iInf₂ ?_)
  rintro _ ⟨f, hf, rfl⟩; exact iInf₂_le (f := fun g _ ↦ g ω) f hf

/-! ### Embedding `C(K, ℝ) →+* C^∞(K)` and clopen indicators -/

/-- Canonical ring embedding `C(K, ℝ) →+* ExtendedContinuous K`. -/
@[expose] def ofContinuousMap : C(K, ℝ) →+* ExtendedContinuous K :=
  let toFunFn (f : C(K, ℝ)) : ExtendedContinuous K :=
    { toContinuousMap := ⟨fun ω ↦ (f ω : EReal), continuous_coe_real_ereal.comp f.continuous⟩
      dense_finite' := dense_univ.mono fun _ _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩ }
  { toFun := toFunFn
    map_one' := by ext ω; rfl
    map_mul' := fun f g ↦ ext_on_dense dense_univ fun ω _ ↦ by
      have hf : ω ∈ (toFunFn f).finiteLocus := ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      have hg : ω ∈ (toFunFn g).finiteLocus := ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      change ((f ω * g ω : ℝ) : EReal) = (toFunFn f * toFunFn g) ω
      rw [mul_apply_of_mem hf hg]; rfl
    map_zero' := by ext ω; rfl
    map_add' := fun f g ↦ ext_on_dense dense_univ fun ω _ ↦ by
      have hf : ω ∈ (toFunFn f).finiteLocus := ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      have hg : ω ∈ (toFunFn g).finiteLocus := ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      change ((f ω + g ω : ℝ) : EReal) = (toFunFn f + toFunFn g) ω
      rw [add_apply_of_mem hf hg]; rfl }

/-- Pointwise evaluation of `ofContinuousMap`. -/
@[simp] theorem ofContinuousMap_apply (f : C(K, ℝ)) (ω : K) :
    ofContinuousMap f ω = (f ω : EReal) := rfl

/-- The finite locus of `ofContinuousMap f` is `Set.univ`. -/
@[simp] theorem finiteLocus_ofContinuousMap (f : C(K, ℝ)) :
    (ofContinuousMap f).finiteLocus = univ := by ext ω; simp

/-- `ofContinuousMap` sends `1` to `1`. -/
theorem ofContinuousMap_one : ofContinuousMap (1 : C(K, ℝ)) = 1 := map_one ofContinuousMap

/-- `ofContinuousMap` preserves scalar multiplication by `ℝ`. -/
@[simp] theorem ofContinuousMap_smul (c : ℝ) (f : C(K, ℝ)) :
    ofContinuousMap (c • f) = c • ofContinuousMap f := by
  refine ext_on_dense dense_univ fun ω _ ↦ ?_; rw [smul_apply_of_mem c (by simp)]; rfl

/-- `ofContinuousMap` preserves binary suprema. -/
@[simp] theorem ofContinuousMap_sup (f g : C(K, ℝ)) :
    ofContinuousMap (f ⊔ g) = ofContinuousMap f ⊔ ofContinuousMap g := by
  ext ω; exact ereal_coe_max (f ω) (g ω)

/-- `ofContinuousMap` preserves binary infima. -/
@[simp] theorem ofContinuousMap_inf (f g : C(K, ℝ)) :
    ofContinuousMap (f ⊓ g) = ofContinuousMap f ⊓ ofContinuousMap g := by
  ext ω; exact ereal_coe_min (f ω) (g ω)

/-- `ofContinuousMap` is an order embedding. -/
@[simp] theorem ofContinuousMap_le_iff {f g : C(K, ℝ)} :
    ofContinuousMap f ≤ ofContinuousMap g ↔ f ≤ g := by
  simp only [le_def, ofContinuousMap_apply, EReal.coe_le_coe_iff, _root_.ContinuousMap.le_def]

/-- `ofContinuousMap` is injective. -/
theorem ofContinuousMap_injective : Function.Injective (ofContinuousMap (K := K)) := by
  intro f g h; ext ω; exact EReal.coe_eq_coe_iff.mp (DFunLike.congr_fun h ω)

/-- `ofContinuousMap` bundled as an `ℝ`-linear map `C(K, ℝ) →ₗ[ℝ] ExtendedContinuous K`. -/
@[expose] noncomputable def ofContinuousMapLinear : C(K, ℝ) →ₗ[ℝ] ExtendedContinuous K where
  toFun := ofContinuousMap; map_add' := ofContinuousMap.map_add; map_smul' := ofContinuousMap_smul

/-- Product of clopen indicators equals the indicator of their intersection. -/
@[simp] theorem indicator_mul (U V : Clopens K) :
    indicator U * indicator V = indicator (U ⊓ V) := by
  classical
  refine ext_on_dense dense_univ fun ω _ ↦ ?_; rw [mul_apply_of_mem (by simp) (by simp)]
  by_cases hωU : ω ∈ U <;> by_cases hωV : ω ∈ V <;> simp [hωU, hωV]

/-- Clopen indicator plus its complement indicator equals `1`. -/
@[simp] theorem indicator_add_indicator_compl (U : Clopens K) : indicator U + indicator Uᶜ = 1 := by
  classical
  refine ext_on_dense dense_univ fun ω _ ↦ ?_; rw [add_apply_of_mem (by simp) (by simp)]
  by_cases hωU : ω ∈ U <;> simp [hωU, show ω ∈ Uᶜ ↔ ω ∉ U from Iff.rfl]

/-- Complement indicator formula `indicator Uᶜ = 1 - indicator U`. -/
theorem indicator_compl (U : Clopens K) : indicator Uᶜ = 1 - indicator U :=
  eq_sub_of_add_eq' (indicator_add_indicator_compl U)

/-- Difference of nested clopen indicators `indicator (U \ V) = indicator U - indicator V`. -/
theorem indicator_sdiff {U V : Clopens K} (h : V ≤ U) :
    indicator (U \ V) = indicator U - indicator V := by
  classical
  refine ext_on_dense dense_univ fun ω _ ↦ ?_; rw [sub_apply_of_mem (by simp) (by simp)]
  have hmem : ω ∈ U \ V ↔ ω ∈ U ∧ ω ∉ V := Iff.rfl
  by_cases hωV : ω ∈ V
  · simp [hmem, hωV, h hωV, ← EReal.coe_one]
  · by_cases hωU : ω ∈ U <;> simp [hmem, hωU, hωV]

/-- Global product `(f * indicator U) ω = if ω ∈ U then f ω else 0` for all `ω : K`. -/
@[simp] theorem mul_indicator_apply (f : ExtendedContinuous K) (U : Clopens K) (ω : K) :
    (f * indicator U) ω = @ite _ (ω ∈ U) (Classical.propDecidable _) (f ω) 0 := by
  classical
  let g : K → EReal := fun x ↦ @ite _ (x ∈ U) (Classical.propDecidable _) (f x) 0
  have hg_cont : Continuous g := by
    rw [continuous_def]; intro W hW
    have hpre : g ⁻¹' W = ((U : Set K) ∩ f ⁻¹' W) ∪
        ((Uᶜ : Clopens K) ∩ (fun _ : K ↦ (0 : EReal)) ⁻¹' W) := by
      ext x; by_cases hx : x ∈ U <;> simp [g, hx]
    rw [hpre]; exact (U.isOpen.inter (hW.preimage (map_continuous f))).union
      ((Uᶜ).isOpen.inter (hW.preimage continuous_const))
  have heq : (f * indicator U).toContinuousMap = ⟨g, hg_cont⟩ := by
    refine DFunLike.ext' <| (map_continuous (f * indicator U)).ext_on f.dense_finiteLocus hg_cont
      fun x hx ↦ ?_
    change (f * indicator U) x = g x; rw [mul_apply_of_mem hx (by simp), indicator_apply]
    by_cases hxU : x ∈ U <;> simp [g, hxU]
  exact DFunLike.congr_fun heq ω

/-- Left-multiplication form of `mul_indicator_apply`. -/
@[simp] theorem indicator_mul_apply (U : Clopens K) (f : ExtendedContinuous K) (ω : K) :
    (indicator U * f) ω = @ite _ (ω ∈ U) (Classical.propDecidable _) (f ω) 0 := by
  rw [mul_comm, mul_indicator_apply]

/-! ### Continuous real and multivariable functional calculi -/

/-- `compReal` sends constant functions to scalar multiples of `1`. -/
@[simp] theorem compReal_const (c : ℝ) (X : ExtendedContinuous K) :
    compReal (_root_.ContinuousMap.const ℝ c) X = c • (1 : ExtendedContinuous K) := by
  refine ext_on_dense X.dense_finiteLocus fun ω hω ↦ ?_
  rw [compReal_apply_of_mem hω, smul_apply_of_mem c (by simp)]; simp

/-- `compReal` sends `0` to `0`. -/
@[simp] theorem compReal_zero (X : ExtendedContinuous K) : compReal 0 X = 0 :=
  ext_on_dense X.dense_finiteLocus fun ω hω ↦ by simp [hω]

/-- `compReal` sends `1` to `1`. -/
@[simp] theorem compReal_one (X : ExtendedContinuous K) : compReal 1 X = 1 :=
  ext_on_dense X.dense_finiteLocus fun ω hω ↦ by simp [hω]

/-- `compReal` of the identity function equals `X`. -/
@[simp] theorem compReal_id (X : ExtendedContinuous K) :
    compReal (_root_.ContinuousMap.id ℝ) X = X := by
  refine ext_on_dense X.dense_finiteLocus fun ω hω ↦ ?_
  rw [compReal_apply_of_mem hω]; simp [EReal.coe_toReal hω.1 hω.2]

/-- `compReal` preserves binary suprema. -/
@[simp] theorem compReal_sup (f g : C(ℝ, ℝ)) (X : ExtendedContinuous K) :
    compReal (f ⊔ g) X = compReal f X ⊔ compReal g X :=
  ext_on_dense X.dense_finiteLocus fun ω hω ↦ by simp [hω, ereal_coe_max]

/-- `compReal` preserves binary infima. -/
@[simp] theorem compReal_inf (f g : C(ℝ, ℝ)) (X : ExtendedContinuous K) :
    compReal (f ⊓ g) X = compReal f X ⊓ compReal g X :=
  ext_on_dense X.dense_finiteLocus fun ω hω ↦ by simp [hω, ereal_coe_min]

/-- `compReal` preserves absolute value. -/
@[simp] theorem compReal_abs (f : C(ℝ, ℝ)) (X : ExtendedContinuous K) :
    compReal |f| X = |compReal f X| := by
  refine ext_on_dense X.dense_finiteLocus fun ω hω ↦ ?_
  change compReal |f| X ω = (compReal f X ⊔ -compReal f X) ω
  rw [compReal_apply_of_mem hω, sup_apply, neg_apply, compReal_apply_of_mem hω,
    _root_.ContinuousMap.abs_apply]
  rcases le_total 0 (f (X ω).toReal) with h | h <;>
    simp [abs_of_nonneg, abs_of_nonpos, h, ← EReal.coe_neg]

/-- `compReal` preserves addition. -/
@[simp] theorem compReal_add (f g : C(ℝ, ℝ)) (X : ExtendedContinuous K) :
    compReal (f + g) X = compReal f X + compReal g X :=
  ext_on_dense X.dense_finiteLocus fun ω hω ↦ by
    simp [hω, finiteLocus_subset_compReal f X hω, finiteLocus_subset_compReal g X hω,
      ← EReal.coe_add]

/-- `compReal` preserves scalar multiplication. -/
@[simp] theorem compReal_smul (c : ℝ) (f : C(ℝ, ℝ)) (X : ExtendedContinuous K) :
    compReal (c • f) X = c • compReal f X :=
  ext_on_dense X.dense_finiteLocus fun ω hω ↦ by
    simp [hω, finiteLocus_subset_compReal f X hω, ← EReal.coe_mul]

/-- `compReal` preserves negation. -/
@[simp] theorem compReal_neg (f : C(ℝ, ℝ)) (X : ExtendedContinuous K) :
    compReal (-f) X = -compReal f X :=
  ext_on_dense X.dense_finiteLocus fun ω hω ↦ by simp [hω, EReal.coe_neg]

/-- `compReal` preserves subtraction. -/
@[simp] theorem compReal_sub (f g : C(ℝ, ℝ)) (X : ExtendedContinuous K) :
    compReal (f - g) X = compReal f X - compReal g X := by
  rw [sub_eq_add_neg, compReal_add, compReal_neg, sub_eq_add_neg]

/-- `compReal` preserves multiplication. -/
@[simp] theorem compReal_mul (f g : C(ℝ, ℝ)) (X : ExtendedContinuous K) :
    compReal (f * g) X = compReal f X * compReal g X :=
  ext_on_dense X.dense_finiteLocus fun ω hω ↦ by
    simp [hω, finiteLocus_subset_compReal f X hω, finiteLocus_subset_compReal g X hω,
      ← EReal.coe_mul]

/-- Monotonicity of `compReal` in the continuous function `f : C(ℝ, ℝ)`. -/
theorem compReal_mono {f g : C(ℝ, ℝ)} (h : f ≤ g) (X : ExtendedContinuous K) :
    compReal f X ≤ compReal g X :=
  le_of_dense X.dense_finiteLocus fun ω hω ↦ by
    rw [compReal_apply_of_mem hω, compReal_apply_of_mem hω]; exact EReal.coe_le_coe (h _)

/-- Multivariable continuous functional calculus on `C^∞(K)`. -/
@[expose] def compPiReal {n : ℕ} (f : C(Fin n → ℝ, ℝ)) (X : Fin n → ExtendedContinuous K) :
    ExtendedContinuous K :=
  ofDenseRealFun (dense_iInter_finiteLocus X)
    (fun u ↦ f (fun i ↦ (X i u.1).toReal))
    (f.continuous.comp (continuous_pi fun i ↦
      (continuous_toReal_on_finiteLocus (X i)).comp
        (continuous_inclusion (iInter_subset (fun j ↦ (X j).finiteLocus) i))))

/-- Evaluation of `compPiReal f X` on `⋂ i, (X i).finiteLocus`. -/
@[simp] theorem compPiReal_apply_of_mem {n : ℕ} {f : C(Fin n → ℝ, ℝ)}
    {X : Fin n → ExtendedContinuous K} {ω : K} (hω : ∀ i : Fin n, ω ∈ (X i).finiteLocus) :
    compPiReal f X ω = ((f (fun i ↦ (X i ω).toReal) : ℝ) : EReal) :=
  ofDenseRealFun_apply_of_mem (dense_iInter_finiteLocus X) _ _ (mem_iInter.mpr hω)

/-- The intersection of the finite loci of `X i` is contained in `(compPiReal f X).finiteLocus`. -/
theorem iInter_finiteLocus_subset_compPiReal {n : ℕ} (f : C(Fin n → ℝ, ℝ))
    (X : Fin n → ExtendedContinuous K) :
    (⋂ i : Fin n, (X i).finiteLocus) ⊆ (compPiReal f X).finiteLocus :=
  subset_finiteLocus_ofDenseRealFun (dense_iInter_finiteLocus X) _ _

/-- `compPiReal` sends constant functions to scalar multiples of `1`. -/
@[simp] theorem compPiReal_const {n : ℕ} (c : ℝ) (X : Fin n → ExtendedContinuous K) :
    compPiReal (_root_.ContinuousMap.const (Fin n → ℝ) c) X = c • (1 : ExtendedContinuous K) := by
  refine ext_on_dense (dense_iInter_finiteLocus X) fun ω hω ↦ ?_
  rw [compPiReal_apply_of_mem (mem_iInter.mp hω), smul_apply_of_mem c (by simp)]; simp

/-- `compPiReal` sends `0` to `0`. -/
@[simp] theorem compPiReal_zero {n : ℕ} (X : Fin n → ExtendedContinuous K) :
    compPiReal (0 : C(Fin n → ℝ, ℝ)) X = 0 :=
  ext_on_dense (dense_iInter_finiteLocus X) fun ω hω ↦ by simp [mem_iInter.mp hω]

/-- `compPiReal` sends `1` to `1`. -/
@[simp] theorem compPiReal_one {n : ℕ} (X : Fin n → ExtendedContinuous K) :
    compPiReal (1 : C(Fin n → ℝ, ℝ)) X = 1 :=
  ext_on_dense (dense_iInter_finiteLocus X) fun ω hω ↦ by simp [mem_iInter.mp hω]

/-- `compPiReal` of the `i`-th coordinate projection equals `X i`. -/
@[simp] theorem compPiReal_proj {n : ℕ} (i : Fin n) (X : Fin n → ExtendedContinuous K) :
    compPiReal (_root_.ContinuousMap.eval i) X = X i := by
  refine ext_on_dense (dense_iInter_finiteLocus X) fun ω hω ↦ ?_
  have hωi := mem_iInter.mp hω i
  rw [compPiReal_apply_of_mem (mem_iInter.mp hω)]; simp [EReal.coe_toReal hωi.1 hωi.2]

/-- `compPiReal` preserves addition. -/
@[simp] theorem compPiReal_add {n : ℕ} (f g : C(Fin n → ℝ, ℝ))
    (X : Fin n → ExtendedContinuous K) : compPiReal (f + g) X = compPiReal f X + compPiReal g X :=
  ext_on_dense (dense_iInter_finiteLocus X) fun ω hω ↦ by
    simp [mem_iInter.mp hω, iInter_finiteLocus_subset_compPiReal f X hω,
      iInter_finiteLocus_subset_compPiReal g X hω, ← EReal.coe_add]

/-- `compPiReal` preserves scalar multiplication. -/
@[simp] theorem compPiReal_smul {n : ℕ} (c : ℝ) (f : C(Fin n → ℝ, ℝ))
    (X : Fin n → ExtendedContinuous K) : compPiReal (c • f) X = c • compPiReal f X :=
  ext_on_dense (dense_iInter_finiteLocus X) fun ω hω ↦ by
    simp [mem_iInter.mp hω, iInter_finiteLocus_subset_compPiReal f X hω, ← EReal.coe_mul]

/-- `compPiReal` preserves binary suprema. -/
@[simp] theorem compPiReal_sup {n : ℕ} (f g : C(Fin n → ℝ, ℝ))
    (X : Fin n → ExtendedContinuous K) : compPiReal (f ⊔ g) X = compPiReal f X ⊔ compPiReal g X :=
  ext_on_dense (dense_iInter_finiteLocus X) fun ω hω ↦ by
    simp [mem_iInter.mp hω, ereal_coe_max]

/-- `compPiReal` preserves binary infima. -/
@[simp] theorem compPiReal_inf {n : ℕ} (f g : C(Fin n → ℝ, ℝ))
    (X : Fin n → ExtendedContinuous K) : compPiReal (f ⊓ g) X = compPiReal f X ⊓ compPiReal g X :=
  ext_on_dense (dense_iInter_finiteLocus X) fun ω hω ↦ by
    simp [mem_iInter.mp hω, ereal_coe_min]

/-- `compPiReal` preserves negation. -/
@[simp] theorem compPiReal_neg {n : ℕ} (f : C(Fin n → ℝ, ℝ)) (X : Fin n → ExtendedContinuous K) :
    compPiReal (-f) X = -compPiReal f X :=
  ext_on_dense (dense_iInter_finiteLocus X) fun ω hω ↦ by simp [mem_iInter.mp hω, EReal.coe_neg]

/-- `compPiReal` preserves subtraction. -/
@[simp] theorem compPiReal_sub {n : ℕ} (f g : C(Fin n → ℝ, ℝ))
    (X : Fin n → ExtendedContinuous K) :
    compPiReal (f - g) X = compPiReal f X - compPiReal g X := by
  rw [sub_eq_add_neg, compPiReal_add, compPiReal_neg, sub_eq_add_neg]

/-- `compPiReal` preserves multiplication. -/
@[simp] theorem compPiReal_mul {n : ℕ} (f g : C(Fin n → ℝ, ℝ))
    (X : Fin n → ExtendedContinuous K) : compPiReal (f * g) X = compPiReal f X * compPiReal g X :=
  ext_on_dense (dense_iInter_finiteLocus X) fun ω hω ↦ by
    simp [mem_iInter.mp hω, iInter_finiteLocus_subset_compPiReal f X hω,
      iInter_finiteLocus_subset_compPiReal g X hω, ← EReal.coe_mul]

/-- Monotonicity of `compPiReal` in `f : C(Fin n → ℝ, ℝ)`. -/
theorem compPiReal_mono {n : ℕ} {f g : C(Fin n → ℝ, ℝ)} (h : f ≤ g)
    (X : Fin n → ExtendedContinuous K) : compPiReal f X ≤ compPiReal g X :=
  le_of_dense (dense_iInter_finiteLocus X) fun ω hω ↦ by
    rw [compPiReal_apply_of_mem (mem_iInter.mp hω), compPiReal_apply_of_mem (mem_iInter.mp hω)]
    exact EReal.coe_le_coe (h _)

/-- Monotone upward pointwise convergence `g m ↑ f` on `Fin n → ℝ` induces
`IsLUB (Set.range (fun m ↦ compPiReal (g m) X)) (compPiReal f X)` in `ExtendedContinuous K`. -/
theorem isLUB_compPiReal_of_monotone {n : ℕ} {g : ℕ → C(Fin n → ℝ, ℝ)} {f : C(Fin n → ℝ, ℝ)}
    (X : Fin n → ExtendedContinuous K) (hmono : Monotone g)
    (htend : ∀ x : Fin n → ℝ, Tendsto (fun m ↦ g m x) atTop (𝓝 (f x))) :
    IsLUB (Set.range fun m ↦ compPiReal (g m) X) (compPiReal f X) := by
  have hle : ∀ m : ℕ, g m ≤ f := fun m x ↦
    ge_of_tendsto (htend x) (eventually_atTop.mpr ⟨m, fun _ hk ↦ hmono hk x⟩)
  refine ⟨by rintro _ ⟨m, rfl⟩; exact compPiReal_mono (hle m) X, fun h hh ↦ ?_⟩
  have hU : Dense ((⋂ i : Fin n, (X i).finiteLocus) ∩ h.finiteLocus) :=
    (dense_iInter_finiteLocus X).inter_of_isOpen_right h.dense_finiteLocus h.isOpen_finiteLocus
  refine le_of_dense hU fun ω ⟨hωX, hωh⟩ ↦ ?_
  have hX := mem_iInter.mp hωX
  let x : Fin n → ℝ := fun i ↦ (X i ω).toReal
  have hbound : ∀ m : ℕ, g m x ≤ (h ω).toReal := fun m ↦ by
    have hm : compPiReal (g m) X ω ≤ h ω := hh (mem_range_self m) ω
    rw [compPiReal_apply_of_mem hX, ← EReal.coe_toReal hωh.1 hωh.2] at hm
    exact EReal.coe_le_coe_iff.mp hm
  rw [compPiReal_apply_of_mem hX, ← EReal.coe_toReal hωh.1 hωh.2]
  exact EReal.coe_le_coe (le_of_tendsto (htend x) (Eventually.of_forall hbound))

end ExtremallyDisconnectedAlgebra

/-! ### Non-degenerate unbounded witness on `StoneCech ℕ` -/

section StoneCechWitness

/-- The Stone–Čech compactification of any discrete space is extremally disconnected. -/
@[expose] scoped instance instExtremallyDisconnectedStoneCech {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] : ExtremallyDisconnected (StoneCech α) :=
  CompactT2.Projective.extremallyDisconnected StoneCech.projective

/-- An unbounded extended continuous function on `StoneCech ℕ` extending `n ↦ (n : EReal)`. -/
@[expose] def stoneCechNatUnbounded : ExtendedContinuous (StoneCech ℕ) :=
  let φ₀ : ℕ → EReal := fun n ↦ (n : EReal)
  have hφ₀ : Continuous φ₀ := continuous_of_discreteTopology
  { toContinuousMap := ⟨stoneCechExtend hφ₀, continuous_stoneCechExtend hφ₀⟩
    dense_finite' := denseRange_stoneCechUnit.mono <| by
      rintro _ ⟨n, rfl⟩
      simp only [_root_.ContinuousMap.coe_mk, mem_ofPred_eq, stoneCechExtend_stoneCechUnit]
      exact ⟨EReal.coe_ne_top (n : ℝ), EReal.coe_ne_bot (n : ℝ)⟩ }

/-- Value of `stoneCechNatUnbounded` on embedded natural numbers. -/
@[simp] theorem stoneCechNatUnbounded_stoneCechUnit (n : ℕ) :
    stoneCechNatUnbounded (stoneCechUnit n) = (n : EReal) :=
  stoneCechExtend_stoneCechUnit (continuous_of_discreteTopology (f := fun k : ℕ ↦ (k : EReal))) n

/-- `stoneCechNatUnbounded` is not dominated by any real scalar multiple of `1`. -/
theorem not_bounded_stoneCechNatUnbounded :
    ¬ ∃ C : ℝ, |stoneCechNatUnbounded| ≤ C • (1 : ExtendedContinuous (StoneCech ℕ)) := by
  rintro ⟨C, hC⟩; obtain ⟨n, hn⟩ := exists_nat_gt C
  have hω₁ : stoneCechUnit n ∈ (1 : ExtendedContinuous (StoneCech ℕ)).finiteLocus := by simp
  have hle : |stoneCechNatUnbounded| (stoneCechUnit n) ≤
      (C • (1 : ExtendedContinuous (StoneCech ℕ))) (stoneCechUnit n) := hC (stoneCechUnit n)
  have habs : |stoneCechNatUnbounded| (stoneCechUnit n) = (n : EReal) := by
    change (stoneCechNatUnbounded ⊔ -stoneCechNatUnbounded) (stoneCechUnit n) = (n : EReal)
    rw [sup_apply, neg_apply, stoneCechNatUnbounded_stoneCechUnit]
    refine sup_eq_left.mpr ?_
    rw [← EReal.coe_natCast, ← EReal.coe_neg]
    exact EReal.coe_le_coe (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [habs, smul_apply_of_mem C hω₁, one_apply, mul_one] at hle
  exact not_lt_of_ge (EReal.coe_le_coe_iff.mp (by simpa using hle)) hn

/-- Witness of a genuinely unbounded function in `ExtendedContinuous (StoneCech ℕ)`. -/
theorem exists_unbounded_stoneCech :
    ∃ f : ExtendedContinuous (StoneCech ℕ), ¬ ∃ C : ℝ, |f| ≤ C • 1 :=
  ⟨stoneCechNatUnbounded, not_bounded_stoneCechNatUnbounded⟩

/-- `stoneCechNatUnbounded` attains `⊤` at some point of `StoneCech ℕ`. -/
theorem exists_stoneCechNatUnbounded_eq_top :
    ∃ ω : StoneCech ℕ, stoneCechNatUnbounded ω = ⊤ := by
  by_contra hnot
  push Not at hnot
  have hnonneg : 0 ≤ stoneCechNatUnbounded := by
    refine le_of_dense denseRange_stoneCechUnit ?_
    rintro _ ⟨n, rfl⟩
    rw [zero_apply, stoneCechNatUnbounded_stoneCechUnit, ← EReal.coe_natCast, ← EReal.coe_zero]
    exact EReal.coe_le_coe (Nat.cast_nonneg n)
  obtain ⟨ω₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := StoneCech ℕ))
    (map_continuous stoneCechNatUnbounded).continuousOn
  have hbot : stoneCechNatUnbounded ω₀ ≠ ⊥ := by
    have h0 : (0 : EReal) ≤ stoneCechNatUnbounded ω₀ := hnonneg ω₀
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0)
  let C : ℝ := (stoneCechNatUnbounded ω₀).toReal
  have hC : stoneCechNatUnbounded ω₀ = (C : EReal) :=
    (EReal.coe_toReal (hnot ω₀) hbot).symm
  have hle : |stoneCechNatUnbounded| ≤ C • (1 : ExtendedContinuous (StoneCech ℕ)) := by
    rw [le_def]
    intro ω
    have hω₁ : ω ∈ (1 : ExtendedContinuous (StoneCech ℕ)).finiteLocus := by simp
    rw [abs_of_nonneg hnonneg, smul_apply_of_mem C hω₁, one_apply, mul_one, ← hC]
    exact hmax (mem_univ ω)
  exact not_bounded_stoneCechNatUnbounded ⟨C, hle⟩

end StoneCechWitness

end ExtendedContinuous

/-! ### Top-level non-vacuity and separation witnesses -/

/-- `ExtendedContinuous (Fin 2)` is nontrivial. -/
theorem extendedContinuous_fin_two_nontrivial : Nontrivial (ExtendedContinuous (Fin 2)) := by
  refine ⟨⟨ExtendedContinuous.indicator ⊥, ExtendedContinuous.indicator ⊤, fun h ↦ ?_⟩⟩
  have h0 := DFunLike.congr_fun h 0
  simp at h0

/-- There exists an extremally disconnected topological space `K` and an element of
`ExtendedContinuous K` that attains `⊤` (so `ExtendedContinuous K` strictly contains `C(K, ℝ)`). -/
theorem exists_extendedContinuous_eq_top :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : ExtremallyDisconnected K)
      (f : ExtendedContinuous K) (ω : K), f ω = ⊤ := by
  obtain ⟨ω, hω⟩ := ExtendedContinuous.exists_stoneCechNatUnbounded_eq_top
  exact ⟨StoneCech ℕ, inferInstance, ExtendedContinuous.instExtremallyDisconnectedStoneCech,
    ExtendedContinuous.stoneCechNatUnbounded, ω, hω⟩

end

end PaperLib
