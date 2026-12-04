/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.Topology.CWComplex.Classical.CWType

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.PartitionOfUnity
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Nerve Homotopy Domination of Open Sets in Normed Spaces

Every open subset `U` of a real normed space `X : Type u` is homotopy dominated by the geometric
realization `K.Realization` of an abstract simplicial complex `K : AbstractSimplicialComplex ι`
with `ι : Type u`. Consequently, every open subset of a real normed space is homotopy dominated
by a Hausdorff space of CW type (`TauCeti.CWType`) in the same universe.

The construction equips the metric space `U` with a partition of unity subordinate to open balls
`Metric.ball x (r x)` whose ambient `3 * r x`-balls remain inside `U`, maps `U` into the
realization of the support nerve via barycentric coordinates, and maps the nerve realization back
to `U` by barycentric convex combinations inside `X`.

All declarations are proved using only standard Lean axioms.

## Main results

* `PaperLib.NormedSpace.exists_simplicialComplex_homotopyDomination_of_isOpen`: any open subset of
  a real normed space is homotopy dominated by the geometric realization of an abstract simplicial
  complex in the same universe.
* `PaperLib.NormedSpace.exists_cwType_homotopyDomination_of_isOpen`: any open subset of a real
  normed space is homotopy dominated by a Hausdorff space of CW type in the same universe.

## References

* R. S. Palais, *Homotopy theory of infinite dimensional manifolds*, Topology 5 (1966), 1–16.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.G.
-/

public section

noncomputable section

open Set Topology

universe u

namespace PaperLib.NormedSpace

section Helpers

private def nerveRadius {X : Type*} [NormedAddCommGroup X] (U : Set X)
    [Decidable Uᶜ.Nonempty] (x : U) : ℝ :=
  if Uᶜ.Nonempty then min 1 (Metric.infDist x.1 Uᶜ / 4) else 1

private theorem nerveRadius_pos {X : Type*} [NormedAddCommGroup X] {U : Set X}
    [Decidable Uᶜ.Nonempty] (hU : IsOpen U) (x : U) : 0 < nerveRadius U x := by
  unfold nerveRadius
  split_ifs with hc
  · have hpos : 0 < Metric.infDist x.1 Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos hc).mp (Set.notMem_compl_iff.mpr x.2)
    exact lt_min zero_lt_one (by positivity)
  · exact zero_lt_one

private theorem ball_three_mul_nerveRadius_subset {X : Type*} [NormedAddCommGroup X]
    {U : Set X} [Decidable Uᶜ.Nonempty] (x : U) :
    Metric.ball x.1 (3 * nerveRadius U x) ⊆ U := by
  unfold nerveRadius
  split_ifs with hc
  · have hle : 3 * min 1 (Metric.infDist x.1 Uᶜ / 4) ≤ Metric.infDist x.1 Uᶜ := by
      linarith [min_le_right 1 (Metric.infDist x.1 Uᶜ / 4),
        Metric.infDist_nonneg (x := x.1) (s := Uᶜ)]
    exact (Metric.ball_subset_ball hle).trans Metric.ball_infDist_compl_subset
  · intro y _
    by_contra hy
    exact hc ⟨y, hy⟩

private abbrev ActiveIndex {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) : Type u :=
  { x : U // (Function.support (f x)).Nonempty }

private def coverNerve {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) :
    AbstractSimplicialComplex (ActiveIndex f) where
  faces := { σ : Finset (ActiveIndex f) |
    σ.Nonempty ∧ (⋂ v ∈ σ, Function.support (f v.1)).Nonempty }
  isRelLowerSet_faces := fun {_} ⟨hσ, y, hy⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦
      ⟨hτ, y, Set.mem_iInter₂.mpr fun v hv ↦ Set.mem_iInter₂.mp hy v (hτσ hv)⟩⟩
  singleton_mem v :=
    ⟨Finset.singleton_nonempty v, by
      simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left] using v.2⟩

private theorem mem_coverNerve_iff {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) {σ : Finset (ActiveIndex f)} :
    σ ∈ coverNerve f ↔ σ.Nonempty ∧ (⋂ v ∈ σ, Function.support (f v.1)).Nonempty :=
  Iff.rfl

private def nerveMapFinsupp {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) (y : U) : ActiveIndex f →₀ ℝ :=
  Finsupp.onFinset
    ((f.finsupport y).preimage Subtype.val Subtype.val_injective.injOn)
    (fun v ↦ f v.1 y)
    (fun _ hv ↦ Finset.mem_preimage.mpr ((f.mem_finsupport y).mpr hv))

@[simp]
private theorem nerveMapFinsupp_apply {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) (y : U) (v : ActiveIndex f) :
    nerveMapFinsupp f y v = f v.1 y :=
  Finsupp.onFinset_apply

private theorem mem_support_nerveMapFinsupp_iff {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) (y : U) (v : ActiveIndex f) :
    v ∈ (nerveMapFinsupp f y).support ↔ y ∈ Function.support (f v.1) := by
  rw [Finsupp.mem_support_iff, nerveMapFinsupp_apply, Function.mem_support]

private theorem nerveMapFinsupp_sum_eq_one {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) (y : U) :
    (nerveMapFinsupp f y).sum (fun _ r ↦ r) = 1 := by
  classical
  let s : Finset (ActiveIndex f) :=
    (f.finsupport y).preimage Subtype.val Subtype.val_injective.injOn
  have himg : s.image Subtype.val = f.finsupport y := by
    ext u
    simp only [s, Finset.mem_image, Finset.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ?_⟩
    exact ⟨⟨y, by simpa [PartitionOfUnity.mem_finsupport] using hu⟩, hu⟩
  have hsum : ∑ v ∈ s, f v.1 y = ∑ u ∈ f.finsupport y, f u y := by
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  rw [Finsupp.sum]
  calc
    ∑ v ∈ (nerveMapFinsupp f y).support, nerveMapFinsupp f y v
        = ∑ v ∈ s, nerveMapFinsupp f y v := by
          apply Finset.sum_subset
          · intro v hv
            exact Finset.mem_preimage.mpr
              ((f.mem_finsupport y).mpr ((mem_support_nerveMapFinsupp_iff f y v).mp hv))
          · intro v _ hv
            exact Finsupp.notMem_support_iff.mp hv
    _ = ∑ v ∈ s, f v.1 y := Finset.sum_congr rfl fun v _ ↦ nerveMapFinsupp_apply f y v
    _ = ∑ u ∈ f.finsupport y, f u y := hsum
    _ = 1 := f.sum_finsupport (Set.mem_univ y)

private theorem support_nerveMapFinsupp_mem {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) (y : U) :
    (nerveMapFinsupp f y).support ∈ coverNerve f := by
  rw [mem_coverNerve_iff]
  refine ⟨?_, ⟨y, Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := f.exists_pos (Set.mem_univ y)
    refine ⟨⟨u, ⟨y, hu.ne'⟩⟩, ?_⟩
    exact (mem_support_nerveMapFinsupp_iff f y ⟨u, ⟨y, hu.ne'⟩⟩).mpr hu.ne'
  · exact (mem_support_nerveMapFinsupp_iff f y v).mp hv

private theorem nerveMapFinsupp_mem_space {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) (y : U) :
    nerveMapFinsupp f y ∈
      (AbstractSimplicialComplex.standardGeometricComplex (coverNerve f)).space := by
  let _ := Classical.decEq (ActiveIndex f)
  rw [AbstractSimplicialComplex.mem_realization_iff]
  refine ⟨(nerveMapFinsupp f y).support, support_nerveMapFinsupp_mem f y, ?_⟩
  rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
  refine ⟨fun v ↦ ?_, nerveMapFinsupp_sum_eq_one f y, Finset.Subset.rfl⟩
  rw [nerveMapFinsupp_apply]
  exact f.nonneg v.1 y

private def nerveMap {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) (y : U) : (coverNerve f).Realization :=
  ⟨nerveMapFinsupp f y, nerveMapFinsupp_mem_space f y⟩

private theorem continuous_nerveMap {X : Type u} [NormedAddCommGroup X] {U : Set X}
    (f : PartitionOfUnity U U Set.univ) : Continuous (nerveMap f) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨I₀, hI₀⟩ := f.exists_finset_nhds y₀
  obtain ⟨N, hN_sub, hN_open, hy₀N⟩ := eventually_nhds_iff.mp hI₀
  let J₀ : Finset (ActiveIndex f) :=
    I₀.preimage Subtype.val Subtype.val_injective.injOn
  let P : PreAbstractSimplicialComplex (ActiveIndex f) :=
    { faces := { σ ∈ (coverNerve f).faces | σ ⊆ J₀ }
      isRelLowerSet_faces := fun {σ} ⟨hσK, hσJ⟩ ↦
        ⟨((coverNerve f).isRelLowerSet_faces hσK).1, fun τ hτσ hτ ↦
          ⟨((coverNerve f).isRelLowerSet_faces hσK).2 hτσ hτ, hτσ.trans hσJ⟩⟩ }
  have hP_le : P ≤ (coverNerve f).toPreAbstractSimplicialComplex := fun _ h ↦ h.1
  have hP_fin : P.faces.Finite := J₀.powerset.finite_toSet.subset fun σ hσ ↦
    Finset.mem_powerset.mpr hσ.2
  let S : Set (coverNerve f).Realization := { w | w.1.support ∈ P }
  have hS_compact : IsCompact S :=
    (coverNerve f).isCompact_setOf_support_mem hP_le hP_fin
  have hEmb : Topology.IsClosedEmbedding (fun w : S ↦ (w.1.1 : ActiveIndex f → ℝ)) :=
    (coverNerve f).isClosedEmbedding_realization_coe_restrict hS_compact
  have hmemS : ∀ y : N, nerveMap f y.1 ∈ S := fun y ↦ by
    refine ⟨support_nerveMapFinsupp_mem f y.1, fun v hv ↦ Finset.mem_preimage.mpr ?_⟩
    exact (hN_sub y.1 y.2).2 ((mem_support_nerveMapFinsupp_iff f y.1 v).mp hv)
  let φN : N → S := fun y ↦ ⟨nerveMap f y.1, hmemS y⟩
  have hφN_cont : Continuous φN := by
    refine hEmb.isEmbedding.continuous_iff.mpr ?_
    refine continuous_pi fun v ↦ ?_
    change Continuous fun y : N ↦ f v.1 y.1
    exact (f v.1).continuous.comp continuous_subtype_val
  have hOn : ContinuousOn (nerveMap f) N := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp hφN_cont
  exact hOn.continuousAt (hN_open.mem_nhds hy₀N)

private def realizationToAmbient {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (f : PartitionOfUnity U U Set.univ) (w : (coverNerve f).Realization) : X :=
  w.1.sum (fun v t ↦ t • v.1.1)

private theorem exists_common_ball_mem {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} [Decidable Uᶜ.Nonempty] (hU : IsOpen U) (f : PartitionOfUnity U U Set.univ)
    (hf : f.IsSubordinate (fun x : U ↦ Metric.ball x (nerveRadius U x)))
    (w : (coverNerve f).Realization) {y : U}
    (hy : ∀ v ∈ w.1.support, y ∈ Function.support (f v.1)) :
    ∃ v₀ : ActiveIndex f,
      y.1 ∈ Metric.ball v₀.1.1 (2 * nerveRadius U v₀.1) ∧
        realizationToAmbient f w ∈ Metric.ball v₀.1.1 (2 * nerveRadius U v₀.1) ∧
        Metric.ball v₀.1.1 (2 * nerveRadius U v₀.1) ⊆ U := by
  have hne : w.1.support.Nonempty :=
    ((coverNerve f).isRelLowerSet_faces (AbstractSimplicialComplex.support_mem _ w)).1
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
    w.1.support.exists_max_image (fun v ↦ nerveRadius U v.1) hne
  have hy_ball : ∀ v ∈ w.1.support, dist y.1 v.1.1 < nerveRadius U v.1 := by
    intro v hv
    have hy_mem : y ∈ tsupport (f v.1) := subset_closure (hy v hv)
    exact hf v.1 hy_mem
  refine ⟨v₀, ?_, ?_, ?_⟩
  · have hr₀ : 0 < nerveRadius U v₀.1 := nerveRadius_pos hU v₀.1
    rw [Metric.mem_ball]
    linarith [hy_ball v₀ hv₀_mem]
  · rw [realizationToAmbient, Finsupp.sum]
    refine (convex_ball v₀.1.1 (2 * nerveRadius U v₀.1)).sum_mem
      (fun v _ ↦ AbstractSimplicialComplex.Realization.nonneg _ w v)
      (AbstractSimplicialComplex.Realization.sum_eq_one _ w)
      (fun v hv ↦ ?_)
    rw [Metric.mem_ball]
    have hd1 : dist v.1.1 y.1 < nerveRadius U v.1 := by
      rw [dist_comm]
      exact hy_ball v hv
    have hd2 : dist y.1 v₀.1.1 < nerveRadius U v₀.1 := hy_ball v₀ hv₀_mem
    have hmax : nerveRadius U v.1 ≤ nerveRadius U v₀.1 := hv₀_max v hv
    calc
      dist v.1.1 v₀.1.1 ≤ dist v.1.1 y.1 + dist y.1 v₀.1.1 := dist_triangle _ _ _
      _ < nerveRadius U v.1 + nerveRadius U v₀.1 := add_lt_add hd1 hd2
      _ ≤ 2 * nerveRadius U v₀.1 := by linarith
  · have hr₀ : 0 < nerveRadius U v₀.1 := nerveRadius_pos hU v₀.1
    exact (Metric.ball_subset_ball (by linarith)).trans
      (ball_three_mul_nerveRadius_subset v₀.1)

private theorem realizationToAmbient_mem {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} [Decidable Uᶜ.Nonempty] (hU : IsOpen U) (f : PartitionOfUnity U U Set.univ)
    (hf : f.IsSubordinate (fun x : U ↦ Metric.ball x (nerveRadius U x)))
    (w : (coverNerve f).Realization) : realizationToAmbient f w ∈ U := by
  have hface := AbstractSimplicialComplex.support_mem (coverNerve f) w
  rw [mem_coverNerve_iff] at hface
  obtain ⟨y, hy⟩ := hface.2
  obtain ⟨v₀, _, hw_ball, hsub⟩ :=
    exists_common_ball_mem hU f hf w fun v hv ↦ Set.mem_iInter₂.mp hy v hv
  exact hsub hw_ball

private theorem continuous_realizationToAmbient {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set X} (f : PartitionOfUnity U U Set.univ) :
    Continuous (realizationToAmbient f) := by
  classical
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro τ
  have hsum :
      (realizationToAmbient f ∘ AbstractSimplicialComplex.faceInclusion (coverNerve f) τ) =
        fun x : AbstractSimplicialComplex.StandardSimplex τ.1 ↦
          ∑ v ∈ τ.1, x.1 v • v.1.1 := by
    funext x
    rw [Function.comp_apply, realizationToAmbient,
      AbstractSimplicialComplex.faceInclusion_val, Finsupp.sum]
    exact Finset.sum_subset (AbstractSimplicialComplex.StandardSimplex.support_subset x)
      fun v _ hv ↦ by rw [Finsupp.notMem_support_iff.mp hv, zero_smul]
  rw [hsum]
  have hcoe : Continuous fun x : AbstractSimplicialComplex.StandardSimplex τ.1 ↦
      (x.1 : ActiveIndex f → ℝ) :=
    ((AbstractSimplicialComplex.continuous_realization_coe (coverNerve f)).comp
      (AbstractSimplicialComplex.continuous_faceInclusion (coverNerve f) τ)).congr
        fun x ↦ congrArg (fun y : ActiveIndex f →₀ ℝ ↦ (y : ActiveIndex f → ℝ))
          (AbstractSimplicialComplex.faceInclusion_val (coverNerve f) τ x)
  have hcont_sum : ∀ s : Finset (ActiveIndex f),
      Continuous fun x : AbstractSimplicialComplex.StandardSimplex τ.1 ↦
        ∑ v ∈ s, x.1 v • v.1.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert v s hvs ih =>
      have hv : Continuous fun x : AbstractSimplicialComplex.StandardSimplex τ.1 ↦
          x.1 v • v.1.1 :=
        ((continuous_apply v).comp hcoe).smul continuous_const
      simp_rw [Finset.sum_insert hvs]
      exact hv.add ih
  exact hcont_sum τ.1

private def nerveRetract {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} [Decidable Uᶜ.Nonempty] (hU : IsOpen U) (f : PartitionOfUnity U U Set.univ)
    (hf : f.IsSubordinate (fun x : U ↦ Metric.ball x (nerveRadius U x))) :
    C((coverNerve f).Realization, U) :=
  ⟨fun w ↦ ⟨realizationToAmbient f w, realizationToAmbient_mem hU f hf w⟩,
    (continuous_realizationToAmbient f).subtype_mk _⟩

private theorem homotopic_nerveRetract_comp_nerveMap {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set X} [Decidable Uᶜ.Nonempty] (hU : IsOpen U)
    (f : PartitionOfUnity U U Set.univ)
    (hf : f.IsSubordinate (fun x : U ↦ Metric.ball x (nerveRadius U x))) :
    let φ : C(U, (coverNerve f).Realization) := ⟨nerveMap f, continuous_nerveMap f⟩
    let ψ : C((coverNerve f).Realization, U) := nerveRetract hU f hf
    (ψ.comp φ).Homotopic (ContinuousMap.id U) := by
  intro φ ψ
  have hmem : ∀ (t : unitInterval) (y : U),
      (1 - (t : ℝ)) • (ψ (φ y)).1 + (t : ℝ) • y.1 ∈ U := by
    intro t y
    have hy : ∀ v ∈ (φ y).1.support, y ∈ Function.support (f v.1) := fun v hv ↦
      (mem_support_nerveMapFinsupp_iff f y v).mp hv
    obtain ⟨v₀, hy_ball, hψ_ball, hsub⟩ := exists_common_ball_mem hU f hf (φ y) hy
    refine hsub ((convex_ball v₀.1.1 (2 * nerveRadius U v₀.1)) hψ_ball hy_ball ?_ ?_ ?_)
    · exact sub_nonneg.mpr t.2.2
    · exact t.2.1
    · ring
  have hcont : Continuous fun p : unitInterval × U ↦
      (⟨(1 - (p.1 : ℝ)) • (ψ (φ p.2)).1 + (p.1 : ℝ) • p.2.1, hmem p.1 p.2⟩ : U) := by
    refine Continuous.subtype_mk ?_ _
    have ht : Continuous fun p : unitInterval × U ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hψφ : Continuous fun p : unitInterval × U ↦ (ψ (φ p.2)).1 :=
      continuous_subtype_val.comp ((ψ.comp φ).continuous.comp continuous_snd)
    have hy : Continuous fun p : unitInterval × U ↦ p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub ht).smul hψφ).add (ht.smul hy)
  refine ⟨⟨⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) • (ψ (φ p.2)).1 + (p.1 : ℝ) • p.2.1, hmem p.1 p.2⟩,
      hcont⟩, fun y ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩⟩
  · simp
  · simp

end Helpers

/-- Every open subset of a real normed space is homotopy dominated by the geometric realization
of an abstract simplicial complex whose vertex type lives in the same universe. -/
theorem exists_simplicialComplex_homotopyDomination_of_isOpen
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι)
      (φ : C(U, K.Realization)) (ψ : C(K.Realization, U)),
      (ψ.comp φ).Homotopic (ContinuousMap.id U) := by
  by_cases hne : U.Nonempty
  · classical
    have : Nonempty U := hne.to_subtype
    let B : U → Set U := fun x ↦ Metric.ball x (nerveRadius U x)
    have hBo : ∀ x : U, IsOpen (B x) := fun _ ↦ Metric.isOpen_ball
    have hcov : (Set.univ : Set U) ⊆ ⋃ x : U, B x := fun y _ ↦
      Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (nerveRadius_pos hU y)⟩
    obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ B hBo hcov
    refine ⟨ActiveIndex f, coverNerve f, ⟨nerveMap f, continuous_nerveMap f⟩,
      nerveRetract hU f hf, homotopic_nerveRetract_comp_nerveMap hU f hf⟩
  · have : IsEmpty U := ⟨fun x ↦ hne ⟨x.1, x.2⟩⟩
    let K : AbstractSimplicialComplex PEmpty.{u + 1} := ⊥
    have : IsEmpty K.Realization := ⟨fun w ↦ by
      obtain ⟨v, _⟩ := K.isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem K w)
      exact v.elim⟩
    let φ : C(U, K.Realization) := ⟨isEmptyElim, continuous_iff_isClosed.mpr fun _ _ ↦ by
      convert isClosed_empty
      ext x
      exact isEmptyElim x⟩
    let ψ : C(K.Realization, U) := ⟨isEmptyElim, continuous_iff_isClosed.mpr fun _ _ ↦ by
      convert isClosed_empty
      ext w
      exact isEmptyElim w⟩
    refine ⟨PEmpty.{u + 1}, K, φ, ψ, ⟨⟨⟨fun p ↦ isEmptyElim p.2,
      continuous_iff_isClosed.mpr fun _ _ ↦ by
        convert isClosed_empty
        ext p
        exact isEmptyElim p.2⟩, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩⟩⟩

/-- Every open subset of a real normed space is homotopy dominated by a Hausdorff space of
CW type in the same universe. -/
theorem exists_cwType_homotopyDomination_of_isOpen
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : TauCeti.CWType Y) (φ : C(U, Y)) (ψ : C(Y, U)),
      (ψ.comp φ).Homotopic (ContinuousMap.id U) := by
  obtain ⟨ι, K, φ, ψ, h⟩ := exists_simplicialComplex_homotopyDomination_of_isOpen hU
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let _ := K.realizationCWComplex
  exact ⟨K.Realization, inferInstance, inferInstance,
    TauCeti.CWType.of_cwComplex_univ K.Realization, φ, ψ, h⟩

/-- Non-degenerate witness: the nonempty open unit ball in `ℝ` is homotopy dominated by the
geometric realization of an abstract simplicial complex. -/
private theorem exists_simplicialComplex_homotopyDomination_unitBall_real :
    Nonempty (Metric.ball (0 : ℝ) 1) ∧
      ∃ (ι : Type) (K : AbstractSimplicialComplex ι)
        (φ : C(Metric.ball (0 : ℝ) 1, K.Realization))
        (ψ : C(K.Realization, Metric.ball (0 : ℝ) 1)),
        (ψ.comp φ).Homotopic (ContinuousMap.id (Metric.ball (0 : ℝ) 1)) :=
  ⟨⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩,
    exists_simplicialComplex_homotopyDomination_of_isOpen Metric.isOpen_ball⟩

/-- Non-degenerate witness: the nonempty punctured plane `ℝ² \ {0}` (`({0}ᶜ : Set (Fin 2 → ℝ))`)
is homotopy dominated by a Hausdorff space of CW type. -/
private theorem exists_cwType_homotopyDomination_puncturedPlane :
    Nonempty ({(0 : Fin 2 → ℝ)}ᶜ : Set (Fin 2 → ℝ)) ∧
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (_ : TauCeti.CWType Y)
        (φ : C(({(0 : Fin 2 → ℝ)}ᶜ : Set (Fin 2 → ℝ)), Y))
        (ψ : C(Y, ({(0 : Fin 2 → ℝ)}ᶜ : Set (Fin 2 → ℝ)))),
        (ψ.comp φ).Homotopic (ContinuousMap.id ({(0 : Fin 2 → ℝ)}ᶜ : Set (Fin 2 → ℝ))) := by
  have hne : Nonempty ({(0 : Fin 2 → ℝ)}ᶜ : Set (Fin 2 → ℝ)) := by
    refine ⟨⟨![1, 0], ?_⟩⟩
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  exact ⟨hne, exists_cwType_homotopyDomination_of_isOpen isOpen_compl_singleton⟩

end PaperLib.NormedSpace
