/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Percolation.Invariant.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.Amenable.Basic

import PaperLib.Probability.Percolation.Invariant.FiniteOrbitCarving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.Amenable.Int
import TauCeti.GroupTheory.Amenable.WeakStar

/-!
# The Benjamini–Lyons–Peres–Schramm Amenability Criterion

This module proves the Benjamini–Lyons–Peres–Schramm (1999) characterization of amenability for
closed subgroups of automorphism groups of connected locally finite graphs, together with its
specialization to finitely generated Cayley graphs and concrete positive and negative witnesses.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Reverse direction via Haar-averaged cluster means**:
   For a connected locally finite simple graph `X` and a closed subgroup `G ≤ X.Aut` equipped with
   a left Haar measure `μ` under `SimpleGraph.AutTopology`, each `G`-invariant site percolation `P`
   with no infinite clusters and positive open probability at a basepoint `o` defines a mean
   `SimpleGraph.haarClusterMean` on `TauCeti.UCB G` by averaging over
   `SimpleGraph.clusterPullback X G o ω = {g : G | g.1 o ∈ X.siteCluster ω o}`. Left-invariance of
   `μ`, `G`-invariance of `P`, the walk connectivity union bound, and weak-$*$ compactness
   (`TauCeti.Amenable.of_tendsto`) yield `TauCeti.Amenable G`.
2. **Forward direction via orbit-distance shell stitching**:
   Partitioning `V` into `G`-invariant orbit-distance shells `SimpleGraph.orbitDistShell`, deleting
   a random residue barrier, applying `SimpleGraph.exists_invariantSitePercolation_on_finiteOrbits`
   from `PaperLib.Probability.Percolation.Invariant.FiniteOrbitCarving` on each slab, stitching
   independent slab carvings via `Measure.infinitePi`, and averaging uniformly over residues yields
   a global `G`-invariant finite-cluster site percolation of arbitrarily high open density.
3. **Full BLPS theorem, Cayley specialization, and concrete witnesses**:
   Combining both directions proves `SimpleGraph.blps_amenable_iff_exists_invariantSitePercolation`
   and `SimpleGraph.amenable_iff_exists_cayleyInvariantSitePercolation`, witnessed positively on
   `Multiplicative ℤ` and negatively on `FreeGroup Bool`.

## Main definitions

* `SimpleGraph.clusterPullback`: pullback `{g : G | g.1 o ∈ X.siteCluster ω o}` of the open site
  cluster of a basepoint `o` into a subgroup `G ≤ X.Aut`.
* `SimpleGraph.clusterAvg`, `SimpleGraph.haarClusterMean`: normalized Haar average over
  `SimpleGraph.clusterPullback` and the resulting mean on `TauCeti.UCB G`.
* `SimpleGraph.orbitDist`, `SimpleGraph.orbitDistShell`: graph distance from a vertex to the
  `G`-orbit of a basepoint `o` and the corresponding `G`-invariant distance shells.
* `SimpleGraph.freeGroupBoolCayleyGen`: the standard two-element generating set of
  `FreeGroup Bool`.

## Main results

* `SimpleGraph.amenable_of_forall_exists_invariantSitePercolation`: reverse direction of the BLPS
  criterion via Haar-averaged cluster means and weak-$*$ compactness.
* `SimpleGraph.orbitDist_apply_left`, `SimpleGraph.orbitDist_le_add_one_of_adj`,
  `SimpleGraph.exists_invariantSitePercolation_of_amenable`: orbit-distance shell properties and
  forward direction of the BLPS criterion via shell stitching.
* `SimpleGraph.blps_amenable_iff_exists_invariantSitePercolation`: full
  Benjamini–Lyons–Peres–Schramm amenability criterion for closed subgroups `G ≤ X.Aut`.
* `SimpleGraph.mulCayley_connected_of_closure_eq_top`,
  `SimpleGraph.mulCayley_locallyFinite_of_finite`,
  `SimpleGraph.amenable_iff_exists_cayleyInvariantSitePercolation`,
  `SimpleGraph.amenable_iff_exists_cayleyInvariantSitePercolation_one`: Cayley graph specialization.
* `SimpleGraph.intCayley_exists_invariantSitePercolation`,
  `SimpleGraph.freeGroupBoolCayley_not_forall_exists_invariantSitePercolation`: positive witness on
  `Multiplicative ℤ` and negative witness on `FreeGroup Bool`.

## References

* I. Benjamini, R. Lyons, Y. Peres, and O. Schramm, *Group-invariant percolation on graphs*,
  Geom. Funct. Anal. **9** (1999), 29–66, `doi:10.1007/s000390050080`.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  `doi:10.1017/9781316672815`.
* G. Grimmett, *Probability on Graphs*, Cambridge University Press, 2010,
  `doi:10.1017/cbo9780511762550`.

## Tags

percolation, site percolation, amenability, Haar measure, Cayley graph, graph automorphism
-/

public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped BoundedContinuousFunction ENNReal Pointwise SimpleGraph.AutTopology

/-! ### 1. Reverse direction: Haar-averaged cluster means -/

section ReverseDirection

variable {V : Type*} (X : SimpleGraph V)

/-- The cluster pullback `{g ∈ G | g o ∈ X.siteCluster ω o}` of the site cluster of `o` under a
subgroup `G ≤ X.Aut`. -/
@[expose]
def clusterPullback (G : Subgroup X.Aut) (o : V) (ω : V → Bool) : Set G :=
  {g : G | g.1 o ∈ X.siteCluster ω o}

/-- Definitional expansion of `SimpleGraph.clusterPullback`. -/
theorem clusterPullback_def (G : Subgroup X.Aut) (o : V) (ω : V → Bool) :
    X.clusterPullback G o ω = {g : G | g.1 o ∈ X.siteCluster ω o} := rfl

/-- Membership characterization of `SimpleGraph.clusterPullback`. -/
@[simp, grind =]
theorem mem_clusterPullback (G : Subgroup X.Aut) (o : V) (ω : V → Bool) (g : G) :
    g ∈ X.clusterPullback G o ω ↔ g.1 o ∈ X.siteCluster ω o := Iff.rfl

/-- Haar average of `f ∈ UCB G` over `X.clusterPullback G o ω` when `o` is open and has a finite
site cluster, and `0` otherwise. -/
@[expose]
noncomputable def clusterAvg {G : Subgroup X.Aut} [MeasurableSpace G] (μ : Measure G) (o : V)
    (f : TauCeti.UCB G) (ω : V → Bool) : ℝ := by
  classical
  exact if ω o = true ∧ (X.siteCluster ω o).Finite then
    (∫ g in X.clusterPullback G o ω, (f : G →ᵇ ℝ) g ∂μ) / (μ (X.clusterPullback G o ω)).toReal
  else 0

/-- Definitional expansion of `SimpleGraph.clusterAvg` on the finite open-origin event. -/
theorem clusterAvg_of_mem {G : Subgroup X.Aut} [MeasurableSpace G] (μ : Measure G) (o : V)
    (f : TauCeti.UCB G) {ω : V → Bool} (hopen : ω o = true)
    (hfin : (X.siteCluster ω o).Finite) :
    X.clusterAvg μ o f ω =
      (∫ g in X.clusterPullback G o ω, (f : G →ᵇ ℝ) g ∂μ) /
        (μ (X.clusterPullback G o ω)).toReal := by
  classical simp [clusterAvg, hopen, hfin]

/-- `SimpleGraph.clusterAvg` vanishes outside the finite open-origin event. -/
theorem clusterAvg_of_notMem {G : Subgroup X.Aut} [MeasurableSpace G] (μ : Measure G) (o : V)
    (f : TauCeti.UCB G) {ω : V → Bool} (hnot : ¬(ω o = true ∧ (X.siteCluster ω o).Finite)) :
    X.clusterAvg μ o f ω = 0 := by
  classical simp [clusterAvg, hnot]

private lemma measurableSet_openSite (v : V) : MeasurableSet {ω : V → Bool | ω v = true} :=
  (measurableSet_singleton true).preimage (measurable_pi_apply v)

private lemma measurableSet_openFiniteOrigin [Countable V] (o : V) :
    MeasurableSet {ω : V → Bool | ω o = true ∧ (X.siteCluster ω o).Finite} :=
  (measurableSet_openSite o).inter <| by
    have heq : {ω : V → Bool | (X.siteCluster ω o).Finite} = (X.siteInfClusterEvent o)ᶜ := by
      ext ω; simp
    exact heq ▸ (X.measurableSet_siteInfClusterEvent o).compl

private lemma clusterPullback_eq_biUnion (G : Subgroup X.Aut) (o : V) (ω : V → Bool) :
    X.clusterPullback G o ω = ⋃ u ∈ X.siteCluster ω o, {g : G | g.1 o = u} := by
  ext g; simp [clusterPullback]

private lemma clusterPullback_eq_biUnion_toFinset (G : Subgroup X.Aut) (o : V) {ω : V → Bool}
    (hfin : (X.siteCluster ω o).Finite) :
    X.clusterPullback G o ω = ⋃ u ∈ hfin.toFinset, {g : G | g.1 o = u} := by
  ext g; simp [clusterPullback]

private lemma isOpen_orbitFiber (G : Subgroup X.Aut) (o u : V) : IsOpen {g : G | g.1 o = u} := by
  let _ : TopologicalSpace V := ⊥; have _ : DiscreteTopology V := ⟨rfl⟩
  exact (isOpen_discrete ({u} : Set V)).preimage
    ((X.continuous_aut_apply o).comp continuous_subtype_val)

private lemma isOpen_clusterPullback (G : Subgroup X.Aut) (o : V) (ω : V → Bool) :
    IsOpen (X.clusterPullback G o ω) :=
  X.clusterPullback_eq_biUnion G o ω ▸ isOpen_biUnion fun u _ ↦ X.isOpen_orbitFiber G o u

private lemma isCompact_orbitFiber (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) (o u : V) : IsCompact {g : G | g.1 o = u} := by
  by_cases hne : ∃ g₀ : G, g₀.1 o = u
  · obtain ⟨g₀, hg₀⟩ := hne
    rw [show {g : G | g.1 o = u} =
        g₀ • (((X.pointStabilizer o).subgroupOf G : Subgroup G) : Set G) by
      ext g; simp only [mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe,
        Subgroup.mem_subgroupOf, mem_pointStabilizer_iff, smul_eq_mul]
      change g.1 o = u ↔ (g₀⁻¹ * g).1 o = o
      rw [Subgroup.coe_mul, Subgroup.coe_inv, RelIso.mul_apply, ← hg₀]
      exact ⟨fun h ↦ by rw [h, RelIso.inv_apply_self],
        fun h ↦ by simpa [RelIso.apply_inv_self] using congrArg (fun x ↦ g₀.1 x) h⟩]
    exact (X.isCompact_pointStabilizer_subgroupOf hconn hlf hG o).smul g₀
  · exact (show {g : G | g.1 o = u} = ∅ by ext g; exact ⟨fun hg ↦ hne ⟨g, hg⟩, False.elim⟩) ▸
      isCompact_empty

private lemma isCompact_clusterPullback (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) (o : V) {ω : V → Bool}
    (hfin : (X.siteCluster ω o).Finite) : IsCompact (X.clusterPullback G o ω) :=
  X.clusterPullback_eq_biUnion G o ω ▸
    hfin.isCompact_biUnion fun u _ ↦ X.isCompact_orbitFiber hconn hlf hG o u

private lemma measure_clusterPullback_toReal_pos (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) [MeasurableSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (o : V) {ω : V → Bool}
    (hopen : ω o = true) (hfin : (X.siteCluster ω o).Finite) :
    0 < (μ (X.clusterPullback G o ω)).toReal :=
  ENNReal.toReal_pos
    ((X.isOpen_clusterPullback G o ω).measure_pos μ ⟨1, by simp [clusterPullback, hopen]⟩).ne'
    (X.isCompact_clusterPullback hconn hlf hG o hfin).measure_lt_top.ne

private lemma abs_clusterAvg_le_norm (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) [MeasurableSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (o : V) (f : TauCeti.UCB G) (ω : V → Bool) :
    |X.clusterAvg μ o f ω| ≤ ‖f‖ := by
  by_cases h : ω o = true ∧ (X.siteCluster ω o).Finite
  · rw [X.clusterAvg_of_mem μ o f h.1 h.2]
    have hpos := X.measure_clusterPullback_toReal_pos hconn hlf hG μ o h.1 h.2
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← Real.norm_eq_abs]
    simpa [Measure.real_def, mul_comm] using
      norm_setIntegral_le_of_norm_le_const (μ := μ) (s := X.clusterPullback G o ω) (C := ‖f‖)
        (X.isCompact_clusterPullback hconn hlf hG o h.2).measure_lt_top
        fun g _ ↦ (f : G →ᵇ ℝ).norm_coe_le_norm g
  · rw [X.clusterAvg_of_notMem μ o f h, abs_zero]; exact norm_nonneg f

private lemma measurable_clusterAvg (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (o : V) (f : TauCeti.UCB G) :
    Measurable (X.clusterAvg μ o f) := by
  classical
  have _ : Countable V := X.countable_of_connected_of_locallyFinite hconn hlf
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨seq, hseq⟩ := exists_surjective_nat V
  let Fset : Set (V → Bool) := {ω | ω o = true ∧ (X.siteCluster ω o).Finite}
  have hdisj : Pairwise (Function.onFun Disjoint fun u : V ↦ {g : G | g.1 o = u}) :=
    fun _ _ huv ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ huv (h1.symm.trans h2)
  have hsum : ∀ (c : V → ℝ) (F : (V → Bool) → ℝ),
      (∀ ω, ω o = true → (hf : (X.siteCluster ω o).Finite) → F ω = ∑ u ∈ hf.toFinset, c u) →
      (∀ ω, ω ∉ Fset → F ω = 0) → Measurable F := fun c F hF hF0 ↦ by
    let Fn : ℕ → (V → Bool) → ℝ := fun n ω ↦
      if ω ∈ Fset then ∑ u ∈ (Finset.range n).image seq,
        (X.siteConnEvent o u).indicator (fun _ ↦ c u) ω else 0
    refine measurable_of_tendsto_metrizable (f := Fn)
      (fun n ↦ Measurable.ite (X.measurableSet_openFiniteOrigin o) (Finset.measurable_sum _
        fun u _ ↦ measurable_const.indicator (X.measurableSet_siteConnEvent o u)) measurable_const)
      (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ Fset
    · choose idx hidx using hseq
      refine tendsto_atTop_of_eventually_const (i₀ := hω.2.toFinset.sup idx + 1) fun n hn ↦ ?_
      have hsub : hω.2.toFinset ⊆ (Finset.range n).image seq := fun u hu ↦ Finset.mem_image.mpr
        ⟨idx u, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup hu)) hn),
          hidx u⟩
      simp only [Fn, hω, ↓reduceIte]; rw [hF ω hω.1 hω.2, ← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun u hu ↦ indicator_of_mem (hω.2.mem_toFinset.mp hu) _
      · exact fun u _ hunot ↦ indicator_of_notMem (fun hm ↦ hunot (hω.2.mem_toFinset.mpr hm)) _
    · exact tendsto_atTop_of_eventually_const (i₀ := 0) fun _ _ ↦ by simp [Fn, hω, hF0 ω hω]
  let num : (V → Bool) → ℝ := fun ω ↦
    if ω ∈ Fset then ∫ g in X.clusterPullback G o ω, (f : G →ᵇ ℝ) g ∂μ else 0
  let den : (V → Bool) → ℝ := fun ω ↦
    if ω ∈ Fset then (μ (X.clusterPullback G o ω)).toReal else 0
  have hnum : Measurable num := hsum _ num (fun ω hopen hfin ↦ by
    simp only [num, Fset, mem_ofPred_eq, hopen, hfin, and_self, ↓reduceIte]
    rw [X.clusterPullback_eq_biUnion_toFinset G o hfin, integral_biUnion_finset hfin.toFinset
      (fun u _ ↦ (X.isOpen_orbitFiber G o u).measurableSet) (fun _ _ _ _ huv ↦ hdisj huv)
      fun u _ ↦ (f : G →ᵇ ℝ).continuous.continuousOn.integrableOn_compact
        (X.isCompact_orbitFiber hconn hlf hG o u)]) (fun ω hnot ↦ by simp [num, hnot])
  have hden : Measurable den := hsum _ den (fun ω hopen hfin ↦ by
    simp only [den, Fset, mem_ofPred_eq, hopen, hfin, and_self, ↓reduceIte]
    rw [X.clusterPullback_eq_biUnion_toFinset G o hfin,
      measure_biUnion_finset (fun _ _ _ _ huv ↦ hdisj huv)
        (fun u _ ↦ (X.isOpen_orbitFiber G o u).measurableSet),
      ENNReal.toReal_sum fun u _ ↦ (X.isCompact_orbitFiber hconn hlf hG o u).measure_lt_top.ne])
    (fun ω hnot ↦ by simp [den, hnot])
  rw [show X.clusterAvg μ o f = fun ω ↦ num ω / den ω by
    ext ω; by_cases hω : ω ∈ Fset
    · rw [X.clusterAvg_of_mem μ o f hω.1 hω.2]; simp [num, den, hω]
    · rw [X.clusterAvg_of_notMem μ o f hω]; simp [num, den, hω]]
  exact hnum.div hden

private lemma integrable_clusterAvg (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (o : V) (P : Measure (V → Bool))
    [IsProbabilityMeasure P] (f : TauCeti.UCB G) : Integrable (X.clusterAvg μ o f) P :=
  Integrable.of_bound (X.measurable_clusterAvg hconn hlf hG μ o f).aestronglyMeasurable ‖f‖
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact X.abs_clusterAvg_le_norm hconn hlf hG μ o f ω)

private lemma clusterAvg_add (hconn : X.Connected) (hlf : ∀ v : V, (X.neighborSet v).Finite)
    {G : Subgroup X.Aut} (hG : IsClosed (G : Set X.Aut)) [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (o : V) (f₁ f₂ : TauCeti.UCB G) (ω : V → Bool) :
    X.clusterAvg μ o (f₁ + f₂) ω = X.clusterAvg μ o f₁ ω + X.clusterAvg μ o f₂ ω := by
  by_cases h : ω o = true ∧ (X.siteCluster ω o).Finite
  · rw [X.clusterAvg_of_mem μ o (f₁ + f₂) h.1 h.2, X.clusterAvg_of_mem μ o f₁ h.1 h.2,
      X.clusterAvg_of_mem μ o f₂ h.1 h.2, ← add_div]
    have hc := X.isCompact_clusterPullback hconn hlf hG o h.2
    exact congrArg (· / _) (integral_add
      ((f₁ : G →ᵇ ℝ).continuous.continuousOn.integrableOn_compact hc)
      ((f₂ : G →ᵇ ℝ).continuous.continuousOn.integrableOn_compact hc))
  · simp [X.clusterAvg_of_notMem μ o _ h]

private lemma clusterAvg_smul {G : Subgroup X.Aut} [MeasurableSpace G] (μ : Measure G) (o : V)
    (c : ℝ) (f : TauCeti.UCB G) (ω : V → Bool) :
    X.clusterAvg μ o (c • f) ω = c * X.clusterAvg μ o f ω := by
  by_cases h : ω o = true ∧ (X.siteCluster ω o).Finite
  · rw [X.clusterAvg_of_mem μ o (c • f) h.1 h.2, X.clusterAvg_of_mem μ o f h.1 h.2]
    change (∫ g in X.clusterPullback G o ω, c * (f : G →ᵇ ℝ) g ∂μ) / _ = _
    rw [integral_const_mul, mul_div_assoc]
  · simp [X.clusterAvg_of_notMem μ o _ h]

private lemma clusterAvg_leftTranslation_eq {G : Subgroup X.Aut} [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (o : V) (g : G) (f : TauCeti.UCB G) {ω : V → Bool}
    (hopen : ω o = true) (hmem : g.1 o ∈ X.siteCluster ω o) (hfin : (X.siteCluster ω o).Finite) :
    X.clusterAvg μ o (TauCeti.UCB.leftTranslation g f) ω =
      X.clusterAvg μ o f (siteAct g⁻¹.1 ω) := by
  have hopen' : siteAct g⁻¹.1 ω o = true := by
    simpa [siteAct_apply] using X.true_of_mem_siteCluster hmem
  have hceq : X.siteCluster ω (g.1 o) = X.siteCluster ω o := by
    have hv_open : ω (g.1 o) = true := X.true_of_mem_siteCluster hmem
    ext w; simp only [mem_siteCluster, hv_open, hopen, true_and]
    exact ⟨fun hw ↦ hmem.2.trans hw, fun hw ↦ hmem.2.symm.trans hw⟩
  have hclust : X.siteCluster (siteAct g⁻¹.1 ω) o = g⁻¹.1 '' X.siteCluster ω o := by
    have h1 := siteCluster_siteAct (X := X) g⁻¹.1 ω (g.1 o)
    rwa [Subgroup.coe_inv, RelIso.inv_apply_self, hceq] at h1
  have hpull : X.clusterPullback G o (siteAct g⁻¹.1 ω) =
      (fun x : G ↦ g * x) ⁻¹' X.clusterPullback G o ω := by
    ext x; simp only [mem_clusterPullback, hclust, mem_image, mem_preimage]
    refine ⟨fun ⟨w, hw, hgw⟩ ↦ ?_, fun hgw ↦ ⟨(g * x).1 o, hgw, by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, RelIso.mul_apply, RelIso.inv_apply_self]⟩⟩
    rwa [show (g * x).1 o = w by
      rw [Subgroup.coe_mul, RelIso.mul_apply, ← hgw, Subgroup.coe_inv, RelIso.apply_inv_self]]
  rw [X.clusterAvg_of_mem μ o _ hopen hfin,
    X.clusterAvg_of_mem μ o _ hopen' (hclust ▸ hfin.image _), hpull, measure_preimage_mul]
  congr 1
  have hm : MeasurableSet (X.clusterPullback G o ω) :=
    (X.isOpen_clusterPullback G o ω).measurableSet
  rw [← integral_indicator hm, ← integral_indicator (hm.preimage (measurable_const_mul g)),
    ← integral_mul_left_eq_self (μ := μ)
      (fun x ↦ ((fun y : G ↦ g * y) ⁻¹' X.clusterPullback G o ω).indicator
        (fun y ↦ (f : G →ᵇ ℝ) y) x) g⁻¹]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ X.clusterPullback G o ω
  · have hx' : g⁻¹ * x ∈ (fun y : G ↦ g * y) ⁻¹' X.clusterPullback G o ω := by simpa using hx
    simp [indicator_of_mem hx, indicator_of_mem hx']
  · have hx' : g⁻¹ * x ∉ (fun y : G ↦ g * y) ⁻¹' X.clusterPullback G o ω := by simpa using hx
    simp [indicator_of_notMem hx, indicator_of_notMem hx']

/-- The **Haar-averaged cluster mean** `m_P : TauCeti.Mean G` associated to a probability measure
`P` with no infinite clusters and `0 < P.real {ω | ω o = true}`. -/
@[expose]
noncomputable def haarClusterMean (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (o : V) (P : Measure (V → Bool))
    [IsProbabilityMeasure P] (hno : X.HasNoInfiniteClusters P)
    (hpos : 0 < P.real {ω | ω o = true}) : TauCeti.Mean G :=
  TauCeti.Mean.mk₀
    { toFun := fun f ↦ (P.real {ω | ω o = true})⁻¹ * ∫ ω, X.clusterAvg μ o f ω ∂P
      map_add' := fun f₁ f₂ ↦ by
        simp_rw [X.clusterAvg_add hconn hlf hG μ o f₁ f₂]
        rw [integral_add (X.integrable_clusterAvg hconn hlf hG μ o P f₁)
          (X.integrable_clusterAvg hconn hlf hG μ o P f₂), mul_add]
      map_smul' := fun c f ↦ by
        simp_rw [X.clusterAvg_smul μ o c f, RingHom.id_apply, smul_eq_mul, integral_const_mul]
        ring }
    (fun f hf ↦ mul_nonneg (inv_nonneg.mpr hpos.le) <| integral_nonneg fun ω ↦ by
      change 0 ≤ X.clusterAvg μ o f ω
      by_cases h : ω o = true ∧ (X.siteCluster ω o).Finite
      · rw [X.clusterAvg_of_mem μ o f h.1 h.2]
        exact div_nonneg (integral_nonneg fun g ↦ TauCeti.UCB.le_def.1 hf g) ENNReal.toReal_nonneg
      · rw [X.clusterAvg_of_notMem μ o f h])
    (by
      change (P.real {ω | ω o = true})⁻¹ * ∫ ω, X.clusterAvg μ o 1 ω ∂P = 1
      have _ : Countable V := X.countable_of_connected_of_locallyFinite hconn hlf
      let Fset : Set (V → Bool) := {ω | ω o = true ∧ (X.siteCluster ω o).Finite}
      have h1 : X.clusterAvg μ o 1 = Fset.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : ω ∈ Fset
        · rw [X.clusterAvg_of_mem μ o 1 h.1 h.2, indicator_of_mem h]
          have hpos_m := X.measure_clusterPullback_toReal_pos hconn hlf hG μ o h.1 h.2
          change (∫ _ in X.clusterPullback G o ω, (1 : ℝ) ∂μ) / _ = 1
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, div_self hpos_m.ne']
        · rw [X.clusterAvg_of_notMem μ o 1 h, indicator_of_notMem h]
      rw [h1, integral_indicator (X.measurableSet_openFiniteOrigin o), setIntegral_const,
        smul_eq_mul, mul_one]
      have hinf0 : P (X.siteInfClusterEvent o) = 0 :=
        (X.hasNoInfiniteClusters_iff_forall_siteInfClusterEvent_eq_zero P).mp hno o
      have hPeq : P.real {ω : V → Bool | ω o = true ∧ (X.siteCluster ω o).Finite} =
          P.real {ω | ω o = true} := by
        rw [Measure.real_def, Measure.real_def]; congr 1
        refine le_antisymm (measure_mono fun _ h ↦ h.1) ?_
        have hsub : {ω : V → Bool | ω o = true} ⊆ Fset ∪ X.siteInfClusterEvent o := fun ω hω ↦
          (em (X.siteCluster ω o).Finite).imp (fun hf ↦ ⟨hω, hf⟩) id
        simpa [Fset, hinf0] using (measure_mono (μ := P) hsub).trans (measure_union_le Fset _)
      rw [hPeq, inv_mul_cancel₀ hpos.ne'])

/-- Evaluation formula for `SimpleGraph.haarClusterMean`. -/
@[simp, grind =]
theorem haarClusterMean_apply (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (o : V) (P : Measure (V → Bool))
    [IsProbabilityMeasure P] (hno : X.HasNoInfiniteClusters P)
    (hpos : 0 < P.real {ω | ω o = true}) (f : TauCeti.UCB G) :
    X.haarClusterMean hconn hlf hG μ o P hno hpos f =
      (P.real {ω | ω o = true})⁻¹ * ∫ ω, X.clusterAvg μ o f ω ∂P :=
  TauCeti.Mean.mk₀_apply _ _ _ f

/-- **Reverse direction of the BLPS amenability criterion**: if a connected locally finite graph
`X` admits `G`-invariant site percolations with no infinite clusters and open-site probability
arbitrarily close to `1`, then the closed subgroup `G ≤ X.Aut` is amenable. -/
theorem amenable_of_forall_exists_invariantSitePercolation (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut))
    (h : ∀ α < (1 : ℝ), ∃ P : Measure (V → Bool),
      X.IsInvariantSitePercolation G P ∧ X.HasNoInfiniteClusters P ∧
        ∀ v : V, α < P.real {ω | ω v = true}) :
    TauCeti.Amenable G := by
  -- Step 1: Equip `G` with a left Haar measure and build Haar-averaged cluster means `ms n`.
  have _ : Countable V := X.countable_of_connected_of_locallyFinite hconn hlf
  have _ : LocallyCompactSpace G := X.locallyCompactSpace_of_isClosed_subgroup hconn hlf hG
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar; obtain ⟨o⟩ := hconn.nonempty
  let α : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hα_lt : ∀ n : ℕ, α n < 1 := fun n ↦ by
    dsimp only [α]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hα_ge : ∀ n : ℕ, (1 / 2 : ℝ) ≤ α n := fun n ↦ by
    dsimp only [α]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)]
  choose P hPinv hPno hPdens using fun n : ℕ ↦ h (α n) (hα_lt n)
  have hPpos : ∀ n : ℕ, 0 < (P n).real {ω | ω o = true} := fun n ↦
    lt_trans (by linarith [hα_ge n]) (hPdens n o)
  let ms : ℕ → TauCeti.Mean G := fun n ↦
    let _ := (hPinv n).isProbabilityMeasure
    X.haarClusterMean hconn hlf hG μ o (P n) (hPno n) (hPpos n)
  -- Step 2: Bound `|ms n (L_g f) - ms n f|` using `G`-invariance and the walk union bound.
  refine TauCeti.Amenable.of_tendsto (l := atTop) (ms := ms) fun g f ↦ ?_
  obtain ⟨p⟩ := hconn o (g.1 o)
  have hbound : ∀ n : ℕ, |ms n (TauCeti.UCB.leftTranslation g f) - ms n f| ≤
      4 * ‖f‖ * ((p.length : ℝ) + 1) * (1 / ((n : ℝ) + 2)) := fun n ↦ by
    have _ : IsProbabilityMeasure (P n) := (hPinv n).isProbabilityMeasure
    have hint_eq : ∫ ω, X.clusterAvg μ o f ω ∂P n =
        ∫ ω, X.clusterAvg μ o f (siteAct g⁻¹.1 ω) ∂P n := by
      conv_lhs => rw [← (hPinv n).map_siteAct g⁻¹.2]
      exact integral_map (measurable_siteAct g⁻¹.1).aemeasurable
        (X.measurable_clusterAvg hconn hlf hG μ o f).aestronglyMeasurable
    have hint1 := X.integrable_clusterAvg hconn hlf hG μ o (P n) (TauCeti.UCB.leftTranslation g f)
    have hint2 : Integrable (fun ω ↦ X.clusterAvg μ o f (siteAct g⁻¹.1 ω)) (P n) :=
      Integrable.of_bound ((X.measurable_clusterAvg hconn hlf hG μ o f).comp
        (measurable_siteAct g⁻¹.1)).aestronglyMeasurable ‖f‖ (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact X.abs_clusterAvg_le_norm hconn hlf hG μ o f _)
    let E : Set (V → Bool) :=
      {ω | ω o = true ∧ g.1 o ∈ X.siteCluster ω o ∧ (X.siteCluster ω o).Finite}
    have hEmeas : MeasurableSet E :=
      (show E = {ω | ω o = true ∧ (X.siteCluster ω o).Finite} ∩ X.siteConnEvent o (g.1 o) by
        ext ω; exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩) ▸
      (X.measurableSet_openFiniteOrigin o).inter (X.measurableSet_siteConnEvent o _)
    have hInt_le : |∫ ω, (X.clusterAvg μ o (TauCeti.UCB.leftTranslation g f) ω -
          X.clusterAvg μ o f (siteAct g⁻¹.1 ω)) ∂P n| ≤ (P n).real Eᶜ * (2 * ‖f‖) := by
      have h1 := norm_integral_le_integral_norm (μ := P n)
        (fun ω ↦ X.clusterAvg μ o (TauCeti.UCB.leftTranslation g f) ω -
          X.clusterAvg μ o f (siteAct g⁻¹.1 ω))
      have h2 := integral_mono (hint1.sub hint2).norm ((integrable_indicator_iff hEmeas.compl).mpr
        (integrableOn_const (C := 2 * ‖f‖) (measure_ne_top _ _))) fun ω ↦ by
        change |X.clusterAvg μ o (TauCeti.UCB.leftTranslation g f) ω -
            X.clusterAvg μ o f (siteAct g⁻¹.1 ω)| ≤ Eᶜ.indicator (fun _ ↦ 2 * ‖f‖) ω
        by_cases hω : ω ∈ E
        · rw [indicator_of_notMem (notMem_compl_iff.mpr hω),
            X.clusterAvg_leftTranslation_eq μ o g f hω.1 hω.2.1 hω.2.2, sub_self, abs_zero]
        · rw [indicator_of_mem hω]
          have ha := X.abs_clusterAvg_le_norm hconn hlf hG μ o (TauCeti.UCB.leftTranslation g f) ω
          have hb := X.abs_clusterAvg_le_norm hconn hlf hG μ o f (siteAct g⁻¹.1 ω)
          rw [LinearIsometryEquiv.norm_map] at ha; exact (abs_sub _ _).trans (by linarith)
      rw [integral_indicator hEmeas.compl, setIntegral_const, smul_eq_mul] at h2
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hEc_le : (P n).real Eᶜ ≤ ((p.length : ℝ) + 1) * (1 - α n) := by
      have hsub : Eᶜ ⊆ {ω : V → Bool | ω o = false} ∪
          {ω : V → Bool | ω o = true ∧ g.1 o ∉ X.siteCluster ω o} ∪
          X.siteInfClusterEvent o := fun ω hω ↦ by
        cases ho : ω o
        · exact Or.inl (Or.inl ho)
        · by_cases hm : g.1 o ∈ X.siteCluster ω o
          · exact (em (X.siteCluster ω o).Finite).elim (fun hf ↦ (hω ⟨ho, hm, hf⟩).elim) Or.inr
          · exact Or.inl (Or.inr ⟨ho, hm⟩)
      have hcl : (P n).real {ω : V → Bool | ω o = false} ≤ 1 - α n := by
        rw [show {ω : V → Bool | ω o = false} = {ω : V → Bool | ω o = true}ᶜ by
          ext ω; cases ω o <;> simp, probReal_compl_eq_one_sub (measurableSet_openSite o)]
        linarith [hPdens n o]
      have hwalk := measureReal_open_and_notMem_siteCluster_le_length_mul_of_le (P n) p
        (hα_lt n).le fun w ↦ (hPdens n w).le
      have hinf0 : (P n).real (X.siteInfClusterEvent o) = 0 := by
        simp [Measure.real_def,
          (X.hasNoInfiniteClusters_iff_forall_siteInfClusterEvent_eq_zero (P n)).mp (hPno n) o]
      linarith [measureReal_mono (μ := P n) hsub,
        measureReal_union_le (μ := P n)
          ({ω | ω o = false} ∪ {ω | ω o = true ∧ g.1 o ∉ X.siteCluster ω o})
          (X.siteInfClusterEvent o),
        measureReal_union_le (μ := P n)
          {ω | ω o = false} {ω | ω o = true ∧ g.1 o ∉ X.siteCluster ω o}]
    have hinv_le : ((P n).real {ω | ω o = true})⁻¹ ≤ 2 := by
      simpa using inv_anti₀ (by norm_num) ((hα_ge n).trans (hPdens n o).le)
    calc |ms n (TauCeti.UCB.leftTranslation g f) - ms n f|
        = ((P n).real {ω | ω o = true})⁻¹ *
            |∫ ω, (X.clusterAvg μ o (TauCeti.UCB.leftTranslation g f) ω -
              X.clusterAvg μ o f (siteAct g⁻¹.1 ω)) ∂P n| := by
          simp only [ms, haarClusterMean_apply]
          rw [hint_eq, ← mul_sub, ← integral_sub hint1 hint2, abs_mul,
            abs_of_pos (inv_pos.mpr (hPpos n))]
      _ ≤ 2 * (((p.length : ℝ) + 1) * (1 - α n) * (2 * ‖f‖)) :=
          mul_le_mul hinv_le (hInt_le.trans (mul_le_mul_of_nonneg_right hEc_le (by positivity)))
            (abs_nonneg _) (by norm_num)
      _ = 4 * ‖f‖ * ((p.length : ℝ) + 1) * (1 / ((n : ℝ) + 2)) := by dsimp only [α]; ring
  -- Step 3: Conclude asymptotic left-invariance as `n → ∞`.
  have hlim : Tendsto (fun n : ℕ ↦ 4 * ‖f‖ * ((p.length : ℝ) + 1) * (1 / ((n : ℝ) + 2)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := h0.const_mul (4 * ‖f‖ * ((p.length : ℝ) + 1)); rwa [mul_zero] at h1
  exact squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n) hlim

end ReverseDirection

/-! ### 2. Orbit-distance shells and forward direction -/

section ForwardDirection

variable {V : Type*} (X : SimpleGraph V)

/-- Distance from a vertex `v` to the `G`-orbit of a basepoint `o`, defined as
`sInf {X.dist (g o) v | g ∈ G}`. -/
@[expose]
noncomputable def orbitDist (G : Subgroup X.Aut) (o v : V) : ℕ :=
  sInf (Set.range fun g : G ↦ X.dist (g.1 o) v)

/-- Definitional expansion of `SimpleGraph.orbitDist`. -/
theorem orbitDist_def (G : Subgroup X.Aut) (o v : V) :
    X.orbitDist G o v = sInf (Set.range fun g : G ↦ X.dist (g.1 o) v) := rfl

/-- The `n`-th orbit-distance shell `{v ∈ V | X.orbitDist G o v = n}`. -/
@[expose]
def orbitDistShell (G : Subgroup X.Aut) (o : V) (n : ℕ) : Set V :=
  {v : V | X.orbitDist G o v = n}

/-- Definitional expansion of `SimpleGraph.orbitDistShell`. -/
theorem orbitDistShell_def (G : Subgroup X.Aut) (o : V) (n : ℕ) :
    X.orbitDistShell G o n = {v : V | X.orbitDist G o v = n} := rfl

/-- Membership characterization of `SimpleGraph.orbitDistShell`. -/
@[simp, grind =]
theorem mem_orbitDistShell (G : Subgroup X.Aut) (o : V) (n : ℕ) (v : V) :
    v ∈ X.orbitDistShell G o n ↔ X.orbitDist G o v = n := Iff.rfl

/-- `SimpleGraph.orbitDist` is invariant under the action of `G`. -/
theorem orbitDist_apply_left (G : Subgroup X.Aut) (o : V) (h : G) (v : V) :
    X.orbitDist G o (h.1 v) = X.orbitDist G o v := by
  have hrange : (Set.range fun g : G ↦ X.dist (g.1 o) (h.1 v)) =
      Set.range fun g : G ↦ X.dist (g.1 o) v := by
    ext n; simp only [mem_range]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨h⁻¹ * g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨h * g, ?_⟩⟩
    · have heq := (h⁻¹.1).dist_eq (g.1 o) (h.1 v)
      simpa [Subgroup.coe_mul, Subgroup.coe_inv, RelIso.inv_apply_self, hg] using heq
    · rw [← hg]; simp [Subgroup.coe_mul]
  rw [orbitDist_def, orbitDist_def, hrange]

/-- Adjacent vertices in a connected graph have orbit distances differing by at most `1`. -/
theorem orbitDist_le_add_one_of_adj (hconn : X.Connected) (G : Subgroup X.Aut) (o : V)
    {u v : V} (hadj : X.Adj u v) : X.orbitDist G o v ≤ X.orbitDist G o u + 1 := by
  obtain ⟨g, hg⟩ := Nat.sInf_mem (Set.range_nonempty fun g : G ↦ X.dist (g.1 o) u)
  change X.dist (g.1 o) u = X.orbitDist G o u at hg
  have htri : X.dist (g.1 o) v ≤ X.dist (g.1 o) u + X.dist u v := hconn.dist_triangle
  have hadj_dist : X.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
  exact (Nat.sInf_le (s := Set.range fun g : G ↦ X.dist (g.1 o) v) ⟨g, rfl⟩).trans
    (htri.trans (by omega))

private lemma nat_div_add_sub_eq {a r M : ℕ} (hr : r < M) (ha2 : (a + 1) % M ≠ r) :
    (a + M - r) / M = (a + 1 + M - r) / M := by
  have hM : 0 < M := by omega
  set x := a + M - r
  rw [show a + 1 + M - r = x + 1 by omega]
  have hmod : (x + 1) % M ≠ 0 := fun h ↦ ha2 <| by
    have hEq : x + 1 + r = a + 1 + M := by omega
    have h1 : (a + 1) % M = (x + 1 + r) % M := by rw [hEq, Nat.add_mod_right]
    rw [h1, Nat.add_mod, h, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have hlt : x % M + 1 < M := by
    have hxlt : x % M < M := Nat.mod_lt x hM
    have h1 := Nat.div_add_mod x M
    by_contra hge
    have hmul : x + 1 = M * (x / M + 1) := by rw [mul_add, mul_one]; omega
    exact hmod (by rw [hmul, Nat.mul_mod_right])
  have h1 := Nat.div_add_mod x M
  rw [show x + 1 = x % M + 1 + M * (x / M) by omega, Nat.add_mul_div_left _ _ hM,
    Nat.div_eq_of_lt hlt, zero_add]

/-- **Forward direction of the BLPS amenability criterion**: if a closed subgroup `G ≤ X.Aut` of
a connected locally finite graph `X` is amenable, then for every `α < 1` there exists a
`G`-invariant site percolation on `X` with no infinite clusters and open-site probability strictly
greater than `α` at every vertex. -/
theorem exists_invariantSitePercolation_of_amenable (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) [TauCeti.Amenable G] {α : ℝ} (hα : α < 1) :
    ∃ P : Measure (V → Bool),
      X.IsInvariantSitePercolation G P ∧ X.HasNoInfiniteClusters P ∧
        ∀ v : V, α < P.real {ω | ω v = true} := by
  classical
  -- Step 1: Choose shell period `M > 1 / δ` and define `G`-invariant orbit-distance slabs.
  have _ : Countable V := X.countable_of_connected_of_locallyFinite hconn hlf
  obtain ⟨o⟩ := hconn.nonempty
  let δ : ℝ := (1 - max α 0) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [max_lt hα zero_lt_one]
  have hδ_le : δ ≤ 1 / 2 := by dsimp only [δ]; linarith [le_max_right α 0]
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / δ)
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := (one_div_pos.mpr hδ).trans hM_gt
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_pos_r
  have h1M_lt : 1 / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM_pos_r, mul_comm, ← div_lt_iff₀ hδ]; exact hM_gt
  let slabIdx : Fin M → V → ℕ := fun r v ↦ (X.orbitDist G o v + M - r.val) / M
  let slab : Fin M → ℕ → Set V := fun r k ↦
    {v : V | X.orbitDist G o v % M ≠ r.val ∧ slabIdx r v = k}
  have hslab_inv : ∀ (r : Fin M) (k : ℕ) (g : G) (v : V), v ∈ slab r k → g.1 v ∈ slab r k :=
    fun r k g v hv ↦ by simpa [slab, slabIdx, X.orbitDist_apply_left G o g v] using hv
  have hslab_adj : ∀ (r : Fin M) {u v : V}, X.Adj u v →
      X.orbitDist G o u % M ≠ r.val → X.orbitDist G o v % M ≠ r.val →
      slabIdx r u = slabIdx r v := fun r {u v} hadj hu hv ↦ by
    have h1 := X.orbitDist_le_add_one_of_adj hconn G o hadj
    have h2 := X.orbitDist_le_add_one_of_adj hconn G o hadj.symm
    dsimp only [slabIdx]
    by_cases hlt : X.orbitDist G o u < X.orbitDist G o v
    · have heq : X.orbitDist G o v = X.orbitDist G o u + 1 := by omega
      rw [heq]; exact nat_div_add_sub_eq r.isLt (heq ▸ hv)
    · by_cases hgt : X.orbitDist G o v < X.orbitDist G o u
      · have heq : X.orbitDist G o u = X.orbitDist G o v + 1 := by omega
        rw [heq]; exact (nat_div_add_sub_eq r.isLt (heq ▸ hu)).symm
      · rw [show X.orbitDist G o u = X.orbitDist G o v by omega]
  -- Step 2: Carve each finite-orbit slab via `exists_invariantSitePercolation_on_finiteOrbits`.
  have hexQ : ∀ (r : Fin M) (k : ℕ), ∃ Q : Measure (V → Bool),
      X.IsInvariantSitePercolation G Q ∧ X.HasNoInfiniteClusters Q ∧
        ∀ v ∈ slab r k, 1 - δ < Q.real {ω | ω v = true} := fun r k ↦ by
    have hfin : (slab r k ∩ {w : V | X.edist o w ≤ (k * M + r.val : ℕ)}).Finite :=
      (X.finite_closedBall_edist hlf o _).subset inter_subset_right
    refine X.exists_invariantSitePercolation_on_finiteOrbits hconn hlf hG (hslab_inv r k)
      (R := hfin.toFinset) (fun v hv ↦ ?_) hδ
    obtain ⟨g, hg⟩ := Nat.sInf_mem (Set.range_nonempty fun g : G ↦ X.dist (g.1 o) v)
    refine ⟨g⁻¹.1 v, hfin.mem_toFinset.mpr ⟨hslab_inv r k g⁻¹ v hv, ?_⟩, g, g.1.apply_inv_self v⟩
    change X.edist o (g⁻¹.1 v) ≤ (k * M + r.val : ℕ)
    have hed : X.edist o (g⁻¹.1 v) = X.edist (g.1 o) v := by
      simpa [Subgroup.coe_inv, RelIso.apply_inv_self] using (g.1.edist_eq o (g⁻¹.1 v)).symm
    have hlt := Nat.lt_div_mul_add (a := X.orbitDist G o v + M - r.val) hM_pos
    rw [show (X.orbitDist G o v + M - r.val) / M = k from hv.2] at hlt
    have hr := r.isLt
    change X.dist (g.1 o) v = X.orbitDist G o v at hg
    rw [hed, ← (hconn (g.1 o) v).coe_dist_eq_edist, hg]; exact Nat.cast_le.mpr (by omega)
  choose Q hQinv hQno hQdens using hexQ
  -- Step 3: Stitch independent slab percolations off the residue-`r` barrier via `infinitePi`.
  let stitch : Fin M → (ℕ → (V → Bool)) → (V → Bool) := fun r ξ v ↦
    if X.orbitDist G o v % M = r.val then false else ξ (slabIdx r v) v
  have hstitch_meas : ∀ r : Fin M, Measurable (stitch r) := fun r ↦ Measurable.of_eval fun v ↦ by
    by_cases hmod : X.orbitDist G o v % M = r.val
    · rw [show (fun ξ : ℕ → (V → Bool) ↦ stitch r ξ v) = fun _ ↦ false by
        ext ξ; simp [stitch, hmod]]; exact measurable_const
    · rw [show (fun ξ : ℕ → (V → Bool) ↦ stitch r ξ v) =
        (fun ω : V → Bool ↦ ω v) ∘ (fun ξ : ℕ → (V → Bool) ↦ ξ (slabIdx r v)) by
        ext ξ; simp [stitch, hmod]]
      exact (measurable_pi_apply v).comp (measurable_pi_apply (slabIdx r v))
  let Pr : Fin M → Measure (V → Bool) := fun r ↦
    (Measure.infinitePi (fun k : ℕ ↦ Q r k)).map (stitch r)
  have hPr_prob : ∀ r : Fin M, IsProbabilityMeasure (Pr r) := fun r ↦ by
    have _ : ∀ k, IsProbabilityMeasure (Q r k) := fun k ↦ (hQinv r k).isProbabilityMeasure
    exact inferInstance
  have hPr_inv : ∀ r : Fin M, X.IsInvariantSitePercolation G (Pr r) := fun r ↦
      ⟨hPr_prob r, fun g ↦ by
    have _ : ∀ k, IsProbabilityMeasure (Q r k) := fun k ↦ (hQinv r k).isProbabilityMeasure
    have hcomm : siteAct g.1 ∘ stitch r = stitch r ∘ (fun ξ k ↦ siteAct g.1 (ξ k)) := by
      ext ξ v; have hdist : X.orbitDist G o (g.1⁻¹ v) = X.orbitDist G o v := by
        simpa [Subgroup.coe_inv] using X.orbitDist_apply_left G o g⁻¹ v
      simp only [Function.comp_apply, siteAct_apply, stitch, slabIdx, hdist]
    have hm : Measurable (fun (ξ : ℕ → (V → Bool)) k ↦ siteAct g.1 (ξ k)) :=
      Measurable.of_eval fun k ↦ (measurable_siteAct g.1).comp (measurable_pi_apply k)
    calc Measure.map (siteAct g.1) (Pr r)
        = (Measure.infinitePi (fun k ↦ (Q r k).map (siteAct g.1))).map (stitch r) := by
          rw [Measure.map_map (measurable_siteAct g.1) (hstitch_meas r), hcomm,
            ← Measure.map_map (hstitch_meas r) hm,
            Measure.infinitePi_map_pi (fun k ↦ Q r k) (fun _ ↦ measurable_siteAct g.1)]
      _ = Pr r := congrArg (Measure.map (stitch r))
          (congrArg Measure.infinitePi (funext fun k ↦ (hQinv r k).map_siteAct g.2))⟩
  have hPr_no : ∀ r : Fin M, X.HasNoInfiniteClusters (Pr r) := fun r ↦ by
    have _ : ∀ k, IsProbabilityMeasure (Q r k) := fun k ↦ (hQinv r k).isProbabilityMeasure
    rw [X.hasNoInfiniteClusters_iff_forall_siteInfClusterEvent_eq_zero]
    intro v; rw [Measure.map_apply (hstitch_meas r) (X.measurableSet_siteInfClusterEvent v)]
    by_cases hmod : X.orbitDist G o v % M = r.val
    · rw [show stitch r ⁻¹' X.siteInfClusterEvent v = ∅ by
        ext ξ; simp only [mem_preimage, mem_siteInfClusterEvent, mem_empty_iff_false, iff_false,
          Set.not_infinite]
        have hf : stitch r ξ v = false := by simp [stitch, hmod]
        simp [X.siteCluster_of_false hf], measure_empty]
    · have hsub : stitch r ⁻¹' X.siteInfClusterEvent v ⊆
          (fun ξ : ℕ → (V → Bool) ↦ ξ (slabIdx r v)) ⁻¹' X.siteInfClusterEvent v := fun ξ hξ ↦
        hξ.mono fun u hu ↦ by
          obtain ⟨walk, hwalk⟩ := (X.mem_siteCluster_iff_exists_walk (stitch r ξ) v u).mp hu
          refine (X.mem_siteCluster_iff_exists_walk (ξ (slabIdx r v)) v u).mpr ⟨walk, ?_⟩
          have hstay : ∀ {a b : V} (q : X.Walk a b), X.orbitDist G o a % M ≠ r.val →
              slabIdx r a = slabIdx r v → (∀ y ∈ q.support, stitch r ξ y = true) →
              ∀ y ∈ q.support, ξ (slabIdx r v) y = true := by
            intro a b q; induction q with
            | nil =>
              intro ha hidx hq y hy; obtain rfl := List.mem_singleton.mp hy
              have h1 : stitch r ξ y = true := hq y (by simp)
              simp only [stitch, ha, ↓reduceIte] at h1; rwa [hidx] at h1
            | @cons _ b d hadj q ih =>
              intro ha hidx hq y hy
              have hbm : X.orbitDist G o b % M ≠ r.val := fun h ↦ by
                have hb := hq b (by simp [Walk.support_cons]); simp [stitch, h] at hb
              rcases List.mem_cons.mp (Walk.support_cons hadj q ▸ hy) with rfl | hyq
              · have h1 : stitch r ξ y = true := hq y (by simp [Walk.support_cons])
                simp only [stitch, ha, ↓reduceIte] at h1; rwa [hidx] at h1
              · exact ih hbm ((hslab_adj r hadj ha hbm).symm.trans hidx)
                  (fun z hz ↦ hq z (by simp [Walk.support_cons, hz])) y hyq
          exact hstay walk hmod rfl hwalk
      refine measure_mono_null hsub ?_
      rw [← Measure.map_apply (measurable_pi_apply (slabIdx r v))
        (X.measurableSet_siteInfClusterEvent v), Measure.infinitePi_map_eval]
      exact (X.hasNoInfiniteClusters_iff_forall_siteInfClusterEvent_eq_zero _).mp
        (hQno r (slabIdx r v)) v
  have hPr_dens : ∀ (r : Fin M) (v : V), X.orbitDist G o v % M ≠ r.val →
      1 - δ < (Pr r).real {ω | ω v = true} := fun r v hmod ↦ by
    have _ : ∀ k, IsProbabilityMeasure (Q r k) := fun k ↦ (hQinv r k).isProbabilityMeasure
    rw [Measure.real_def, Measure.map_apply (hstitch_meas r) (measurableSet_openSite v),
      show stitch r ⁻¹' {ω : V → Bool | ω v = true} =
        (fun ξ : ℕ → (V → Bool) ↦ ξ (slabIdx r v)) ⁻¹' {ω : V → Bool | ω v = true} by
        ext ξ; simp [stitch, hmod],
      ← Measure.map_apply (measurable_pi_apply (slabIdx r v)) (measurableSet_openSite v),
      Measure.infinitePi_map_eval, ← Measure.real_def]
    exact hQdens r (slabIdx r v) v ⟨hmod, rfl⟩
  -- Step 4: Average uniformly over the barrier residue `r : Fin M` and verify open density `> α`.
  let P : Measure (V → Bool) := ((M : ℝ≥0∞)⁻¹) • Measure.sum Pr
  have hPprob : IsProbabilityMeasure P := ⟨by
    rw [show P Set.univ = (M : ℝ≥0∞)⁻¹ * (Measure.sum Pr) Set.univ from rfl,
      Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have h1 : ∀ r : Fin M, Pr r Set.univ = 1 := fun r ↦ (hPr_prob r).measure_univ
    simp [h1, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM_pos.ne') (ENNReal.natCast_ne_top M)]⟩
  have hPinv : X.IsInvariantSitePercolation G P := ⟨hPprob, fun g ↦ by
    dsimp only [P]
    rw [Measure.map_smul _ (measurable_siteAct g.1).aemeasurable,
      Measure.map_sum (measurable_siteAct g.1).aemeasurable]
    exact congrArg (((M : ℝ≥0∞)⁻¹) • ·)
      (congrArg Measure.sum (funext fun r ↦ (hPr_inv r).map_siteAct g.2))⟩
  have hPno : X.HasNoInfiniteClusters P := by
    rw [hasNoInfiniteClusters_iff,
      show P X.siteGlobalInfEvent = (M : ℝ≥0∞)⁻¹ * (Measure.sum Pr) X.siteGlobalInfEvent from rfl,
      Measure.sum_apply _ X.measurableSet_siteGlobalInfEvent, tsum_fintype]
    have h0 : ∀ r : Fin M, Pr r X.siteGlobalInfEvent = 0 := fun r ↦ hPr_no r; simp [h0]
  refine ⟨P, hPinv, hPno, fun v ↦ ?_⟩
  let r₀ : Fin M := ⟨X.orbitDist G o v % M, Nat.mod_lt _ hM_pos⟩
  have hPreal : P.real {ω | ω v = true} =
      (M : ℝ)⁻¹ * ∑ r : Fin M, (Pr r).real {ω | ω v = true} := by
    rw [Measure.real_def,
      show P {ω | ω v = true} = (M : ℝ≥0∞)⁻¹ * (Measure.sum Pr) {ω | ω v = true} from rfl,
      Measure.sum_apply _ (measurableSet_openSite v), tsum_fintype, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun r _ ↦ let _ := hPr_prob r; measure_ne_top _ _]
    rfl
  have hsum_ge : ((M : ℝ) - 1) * (1 - δ) ≤ ∑ r : Fin M, (Pr r).real {ω | ω v = true} := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    have hterm : ∑ r ∈ Finset.univ.erase r₀, (1 - δ) ≤
        ∑ r ∈ Finset.univ.erase r₀, (Pr r).real {ω | ω v = true} := Finset.sum_le_sum fun r hr ↦
      (hPr_dens r v fun heq ↦ (Finset.ne_of_mem_erase hr) (Fin.ext heq.symm)).le
    have hconst : ∑ _ ∈ Finset.univ.erase r₀, (1 - δ) = ((M : ℝ) - 1) * (1 - δ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ r₀),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub hM_pos, Nat.cast_one]
    linarith [measureReal_nonneg (μ := Pr r₀) (s := {ω : V → Bool | ω v = true})]
  rw [hPreal]
  have hge1 : (1 - 1 / (M : ℝ)) * (1 - δ) ≤
      (M : ℝ)⁻¹ * ∑ r : Fin M, (Pr r).real {ω | ω v = true} :=
    calc (1 - 1 / (M : ℝ)) * (1 - δ) = (M : ℝ)⁻¹ * (((M : ℝ) - 1) * (1 - δ)) := by field_simp
      _ ≤ (M : ℝ)⁻¹ * ∑ r : Fin M, (Pr r).real {ω | ω v = true} :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hstrict : max α 0 < (1 - 1 / (M : ℝ)) * (1 - δ) := by
    have h1 : (1 - δ) * (1 - δ) < (1 - 1 / (M : ℝ)) * (1 - δ) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have h2 : (1 - δ) * (1 - δ) - max α 0 = δ ^ 2 := by dsimp only [δ]; ring
    nlinarith [sq_nonneg δ]
  exact (le_max_left α 0).trans_lt (hstrict.trans_le hge1)

end ForwardDirection

/-! ### 3. Full BLPS theorem, Cayley specialization, and concrete witnesses -/

section MainTheoremAndCayley

variable {V : Type*} (X : SimpleGraph V)

/-- **Benjamini–Lyons–Peres–Schramm amenability criterion**: for a connected, locally finite simple
graph `X` and a closed subgroup `G ≤ X.Aut` (carrying the subspace topology from
`SimpleGraph.AutTopology`), `G` is amenable if and only if for every `α < 1` there exists a
`G`-invariant site percolation on `X` with no infinite clusters and open-site probability strictly
greater than `α` at every vertex. -/
theorem blps_amenable_iff_exists_invariantSitePercolation (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) :
    TauCeti.Amenable G ↔
      ∀ α < (1 : ℝ), ∃ P : Measure (V → Bool),
        X.IsInvariantSitePercolation G P ∧ X.HasNoInfiniteClusters P ∧
          ∀ v : V, α < P.real {ω | ω v = true} :=
  ⟨fun _ _ hα ↦ X.exists_invariantSitePercolation_of_amenable hconn hlf hG hα,
    X.amenable_of_forall_exists_invariantSitePercolation hconn hlf hG⟩

/-- The Cayley graph `SimpleGraph.mulCayley S` is connected whenever `S` generates `Γ`. -/
theorem mulCayley_connected_of_closure_eq_top {Γ : Type*} [Group Γ] {S : Set Γ}
    (hSgen : Subgroup.closure S = ⊤) : (mulCayley S).Connected := by
  have hreach_one : ∀ x : Γ, (mulCayley S).Reachable 1 x := fun x ↦ by
    have hx : x ∈ Subgroup.closure S := hSgen ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction (p := fun y _ ↦ (mulCayley S).Reachable 1 y)
      (fun g hg ↦ ?_) (Reachable.refl 1) (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hx
    · by_cases h1 : g = 1
      · exact h1 ▸ Reachable.refl (G := mulCayley S) 1
      · exact ((mulCayley_adj (s := S) 1 g).mpr ⟨Ne.symm h1, Or.inl (by simpa using hg)⟩).reachable
    · exact ha.trans (by
        simpa [mulCayleyLeftAut_apply, mul_one] using (mulCayleyLeftAut S a).reachable_iff.mpr hb)
    · exact (show (mulCayley S).Reachable a⁻¹ 1 by
        simpa [mulCayleyLeftAut_apply, mul_one] using
          (mulCayleyLeftAut S a⁻¹).reachable_iff.mpr ha).symm
  exact ⟨fun u v ↦ (hreach_one u).symm.trans (hreach_one v)⟩

/-- The Cayley graph `SimpleGraph.mulCayley S` is locally finite whenever `S` is finite. -/
theorem mulCayley_locallyFinite_of_finite {Γ : Type*} [Group Γ] {S : Set Γ}
    (hSfin : S.Finite) : ∀ v : Γ, ((mulCayley S).neighborSet v).Finite := fun v ↦ by
  have hsub : (mulCayley S).neighborSet v ⊆ ((v * ·) '' S) ∪ ((v * ·) '' S⁻¹) := by
    intro u hu; rw [mem_neighborSet, mulCayley_adj] at hu
    rcases hu.2 with h1 | h2
    · exact Or.inl ⟨v⁻¹ * u, h1, mul_inv_cancel_left v u⟩
    · exact Or.inr ⟨v⁻¹ * u, by simpa [Set.mem_inv, mul_inv_rev] using h2, mul_inv_cancel_left v u⟩
  exact ((hSfin.image _).union (hSfin.inv.image _)).subset hsub

/-- **BLPS amenability criterion for finitely generated Cayley graphs**: a discrete finitely
generated group `Γ` with finite generating set `S` is amenable if and only if for every `α < 1`
there exists a Cayley-invariant site percolation on `SimpleGraph.mulCayley S` with no infinite
clusters and open-site probability strictly greater than `α` at every vertex. -/
theorem amenable_iff_exists_cayleyInvariantSitePercolation {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] {S : Set Γ} (hSfin : S.Finite)
    (hSgen : Subgroup.closure S = ⊤) :
    TauCeti.Amenable Γ ↔
      ∀ α < (1 : ℝ), ∃ P : Measure (Γ → Bool),
        IsCayleyInvariantSitePercolation S P ∧ (mulCayley S).HasNoInfiniteClusters P ∧
          ∀ x : Γ, α < P.real {ω | ω x = true} := by
  rw [(mulCayleyLeftAutRangeEquiv S).amenable_iff]
  exact (mulCayley S).blps_amenable_iff_exists_invariantSitePercolation
    (mulCayley_connected_of_closure_eq_top hSgen)
    (mulCayley_locallyFinite_of_finite hSfin) (isClosed_range_mulCayleyLeftAut S)

/-- **BLPS amenability criterion for finitely generated Cayley graphs** (identity marginal form):
since Cayley invariance makes all vertex open marginals equal to the marginal at `1`, testing
`α < P.real {ω | ω 1 = true}` suffices. -/
theorem amenable_iff_exists_cayleyInvariantSitePercolation_one {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] {S : Set Γ} (hSfin : S.Finite)
    (hSgen : Subgroup.closure S = ⊤) :
    TauCeti.Amenable Γ ↔
      ∀ α < (1 : ℝ), ∃ P : Measure (Γ → Bool),
        IsCayleyInvariantSitePercolation S P ∧ (mulCayley S).HasNoInfiniteClusters P ∧
          α < P.real {ω | ω 1 = true} := by
  rw [amenable_iff_exists_cayleyInvariantSitePercolation hSfin hSgen]
  refine forall₂_congr fun _ _ ↦ exists_congr fun P ↦ and_congr_right fun hP ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ h 1, fun h1 x ↦ ?_⟩
  rw [Measure.real_def, hP.measure_open_eq_one x, ← Measure.real_def]; exact h1

/-- **Concrete positive BLPS witness**: on the connected locally finite Cayley graph of
`Multiplicative ℤ` generated by `{±1}`, for every `α < 1` there exists a Cayley-invariant site
percolation with no infinite clusters and open-site probability strictly greater than `α`. -/
theorem intCayley_exists_invariantSitePercolation :
    ∀ α < (1 : ℝ), ∃ P : Measure (Multiplicative ℤ → Bool),
      IsCayleyInvariantSitePercolation intCayleyGen P ∧
        (mulCayley intCayleyGen).HasNoInfiniteClusters P ∧
        ∀ x : Multiplicative ℤ, α < P.real {ω | ω x = true} := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  have ham : TauCeti.Amenable (mulCayleyLeftAut intCayleyGen).range :=
    (mulCayleyLeftAutRangeEquiv intCayleyGen).amenable_iff.mp TauCeti.Amenable.multiplicative_int
  exact ((mulCayley intCayleyGen).blps_amenable_iff_exists_invariantSitePercolation
    intCayleyGraph_connected intCayleyGraph_locallyFinite
    (isClosed_range_mulCayleyLeftAut intCayleyGen)).mp ham

/-- The standard two-element generating set of `FreeGroup Bool`. -/
@[expose]
def freeGroupBoolCayleyGen : Set (FreeGroup Bool) :=
  {FreeGroup.of true, FreeGroup.of false}

/-- Definitional expansion of `SimpleGraph.freeGroupBoolCayleyGen`. -/
theorem freeGroupBoolCayleyGen_def :
    freeGroupBoolCayleyGen = {FreeGroup.of true, FreeGroup.of false} := rfl

/-- Membership characterization of `SimpleGraph.freeGroupBoolCayleyGen`. -/
@[simp, grind =]
theorem mem_freeGroupBoolCayleyGen_iff (x : FreeGroup Bool) :
    x ∈ freeGroupBoolCayleyGen ↔ x = FreeGroup.of true ∨ x = FreeGroup.of false := Iff.rfl

/-- `SimpleGraph.freeGroupBoolCayleyGen` is finite. -/
theorem freeGroupBoolCayleyGen_finite : freeGroupBoolCayleyGen.Finite :=
  (Set.finite_singleton _).union (Set.finite_singleton _)

/-- `SimpleGraph.freeGroupBoolCayleyGen` generates `FreeGroup Bool`. -/
theorem closure_freeGroupBoolCayleyGen_eq_top :
    Subgroup.closure freeGroupBoolCayleyGen = ⊤ := by
  rw [eq_top_iff]; intro x _
  refine FreeGroup.induction_on x (Subgroup.one_mem _)
    (fun b ↦ by cases b <;> exact Subgroup.subset_closure (by simp))
    (fun b _ ↦ Subgroup.inv_mem _ (by cases b <;> exact Subgroup.subset_closure (by simp)))
    (fun _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)

/-- **Concrete negative BLPS witness**: because `FreeGroup Bool` is non-amenable, its connected
locally finite Cayley graph does not admit Cayley-invariant site percolations with no infinite
clusters and open-site probability arbitrarily close to `1`. -/
theorem freeGroupBoolCayley_not_forall_exists_invariantSitePercolation :
    ¬ ∀ α < (1 : ℝ), ∃ P : Measure (FreeGroup Bool → Bool),
      IsCayleyInvariantSitePercolation freeGroupBoolCayleyGen P ∧
        (mulCayley freeGroupBoolCayleyGen).HasNoInfiniteClusters P ∧
        ∀ x : FreeGroup Bool, α < P.real {ω | ω x = true} := by
  let _ : TopologicalSpace (FreeGroup Bool) := ⊥
  have _ : DiscreteTopology (FreeGroup Bool) := ⟨rfl⟩
  rw [← amenable_iff_exists_cayleyInvariantSitePercolation
    freeGroupBoolCayleyGen_finite closure_freeGroupBoolCayleyGen_eq_top]
  exact TauCeti.not_amenable_freeGroup

end MainTheoremAndCayley

end SimpleGraph
