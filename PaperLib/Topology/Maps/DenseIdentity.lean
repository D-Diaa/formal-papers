/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Topology.ContinuousOn.Dense

/-!
# Local and Relative Identity Principles on Dense Subsets

Two maps into a Hausdorff space that agree eventually along a relative neighbourhood filter
`𝓝[s] x` and are continuous within `s` at points near `x` along `𝓝[t] x` for `t ⊆ closure s`
agree eventually along `𝓝[t] x`. When `closure s ∈ 𝓝 x` (in particular when `s` is dense),
relative germ equality upgrades to full neighbourhood equality `f =ᶠ[𝓝 x] g`, yielding set-level
identity on open subsets contained in `closure s`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Filter.EventuallyEq.nhdsWithin_of_subset_closure`: upgrades `f =ᶠ[𝓝[s] x] g` to
  `f =ᶠ[𝓝[t] x] g` when `t ⊆ closure s` and `f`, `g` are eventually continuous within `s` along
  `𝓝[t] x`.
* `PaperLib.Filter.EventuallyEq.nhdsWithin_closure`: specializes the relative germ upgrade to
  `t = closure s`.
* `PaperLib.Filter.EventuallyEq.nhdsWithin_iff_of_subset_closure`: characterizes `f =ᶠ[𝓝[s] x] g`
  via `f =ᶠ[𝓝[t] x] g` when `s ⊆ t ⊆ closure s`.
* `PaperLib.Filter.EventuallyEq.eventuallyEq_nhds_iff_of_closure_mem_nhds`: equivalence between
  `f =ᶠ[𝓝[s] x] g` and `f =ᶠ[𝓝 x] g` when `closure s ∈ 𝓝 x`, building on
  `Filter.EventuallyEq.eventuallyEq_nhds_of_closure_mem_nhds` from
  `TauCeti.Topology.ContinuousOn.Dense`.
* `PaperLib.Filter.EventuallyEq.eventuallyEq_nhds_of_closure_mem_nhds_of_continuousAt`:
  specialization to maps eventually continuous on `𝓝 x`.
* `PaperLib.Filter.EventuallyEq.eventuallyEq_nhds_of_dense`: specialization to globally dense
  subsets `s`.
* `PaperLib.Set.EqOn.of_isOpen_of_subset_closure`: globalizes equality from `U ∩ s` to an open
  set `U ⊆ closure s` for maps continuous on `U`.
* `PaperLib.Topology.exists_eventuallyEq_nhdsWithin_not_nhds_real`: negative sharpness
  counterexample on `ℝ` when `closure s ∉ 𝓝 (0 : ℝ)`.

## References

* [N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*][bourbaki1966] (1966),
  Hermann, Paris; Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont.,
  Ch. I, §8, MR205210.
* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, Ch. 1 (§1.4–§1.5) & Ch. 2 (§2.1),
  ISBN 3-88538-006-4, MR1039321.

## Tags

dense subset, identity principle, trace filter, Hausdorff space, relative continuity
-/

public section

open Filter Set Topology

namespace PaperLib

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Two maps into a Hausdorff space that agree eventually along `𝓝[s] x` and are continuous within
`s` eventually along `𝓝[t] x` for a subset `t ⊆ closure s` agree eventually along `𝓝[t] x`. -/
theorem Filter.EventuallyEq.nhdsWithin_of_subset_closure {s t : Set X} {x : X} {f g : X → Y}
    (hfg : f =ᶠ[𝓝[s] x] g) (hts : t ⊆ closure s)
    (hf : ∀ᶠ z in 𝓝[t] x, ContinuousWithinAt f s z)
    (hg : ∀ᶠ z in 𝓝[t] x, ContinuousWithinAt g s z) :
    f =ᶠ[𝓝[t] x] g := by
  have hfg' : ∀ᶠ z in 𝓝[t] x, ∀ᶠ w in 𝓝 z, w ∈ s → f w = g w :=
    ((eventually_nhdsWithin_iff.mp hfg).eventually_nhds).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hf, hg, hfg'] with z hzt hfz hgz hz
  have : (𝓝[s] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hts hzt)
  exact tendsto_nhds_unique_of_eventuallyEq hfz hgz (eventually_nhdsWithin_iff.mpr hz)

/-- Two maps into a Hausdorff space that agree eventually along `𝓝[s] x` and are continuous within
`s` eventually along `𝓝[closure s] x` agree eventually along `𝓝[closure s] x`. -/
theorem Filter.EventuallyEq.nhdsWithin_closure {s : Set X} {x : X} {f g : X → Y}
    (hfg : f =ᶠ[𝓝[s] x] g)
    (hf : ∀ᶠ z in 𝓝[closure s] x, ContinuousWithinAt f s z)
    (hg : ∀ᶠ z in 𝓝[closure s] x, ContinuousWithinAt g s z) :
    f =ᶠ[𝓝[closure s] x] g :=
  Filter.EventuallyEq.nhdsWithin_of_subset_closure hfg Subset.rfl hf hg

/-- For `s ⊆ t ⊆ closure s` and maps into a Hausdorff space that are continuous within `s`
eventually along `𝓝[t] x`, eventual equality along `𝓝[s] x` is equivalent to eventual equality
along `𝓝[t] x`. -/
theorem Filter.EventuallyEq.nhdsWithin_iff_of_subset_closure {s t : Set X} {x : X} {f g : X → Y}
    (hst : s ⊆ t) (hts : t ⊆ closure s)
    (hf : ∀ᶠ z in 𝓝[t] x, ContinuousWithinAt f s z)
    (hg : ∀ᶠ z in 𝓝[t] x, ContinuousWithinAt g s z) :
    f =ᶠ[𝓝[s] x] g ↔ f =ᶠ[𝓝[t] x] g :=
  ⟨fun hfg ↦ Filter.EventuallyEq.nhdsWithin_of_subset_closure hfg hts hf hg,
    fun hfg ↦ hfg.filter_mono (nhdsWithin_mono x hst)⟩

/-- When `closure s ∈ 𝓝 x` and two maps into a Hausdorff space are continuous within `s`
eventually near `x`, eventual equality along `𝓝[s] x` is equivalent to eventual equality on a full
neighbourhood `𝓝 x`. -/
theorem Filter.EventuallyEq.eventuallyEq_nhds_iff_of_closure_mem_nhds {s : Set X} {x : X}
    {f g : X → Y} (hs : closure s ∈ 𝓝 x)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousWithinAt f s z)
    (hg : ∀ᶠ z in 𝓝 x, ContinuousWithinAt g s z) :
    f =ᶠ[𝓝[s] x] g ↔ f =ᶠ[𝓝 x] g :=
  ⟨fun hfg ↦ hfg.eventuallyEq_nhds_of_closure_mem_nhds hs hf hg,
    fun hfg ↦ hfg.filter_mono nhdsWithin_le_nhds⟩

/-- Two maps into a Hausdorff space that agree eventually along `𝓝[s] x` for a set `s` with
`closure s ∈ 𝓝 x` and are continuous at every point near `x` agree on a full neighbourhood `𝓝 x`. -/
theorem Filter.EventuallyEq.eventuallyEq_nhds_of_closure_mem_nhds_of_continuousAt {s : Set X}
    {x : X} {f g : X → Y} (hfg : f =ᶠ[𝓝[s] x] g) (hs : closure s ∈ 𝓝 x)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z) (hg : ∀ᶠ z in 𝓝 x, ContinuousAt g z) :
    f =ᶠ[𝓝 x] g :=
  hfg.eventuallyEq_nhds_of_closure_mem_nhds hs
    (hf.mono fun _ hz ↦ hz.continuousWithinAt)
    (hg.mono fun _ hz ↦ hz.continuousWithinAt)

/-- Two maps into a Hausdorff space that agree eventually along `𝓝[s] x` for a dense set `s` and
are continuous within `s` eventually near `x` agree on a full neighbourhood `𝓝 x`. -/
theorem Filter.EventuallyEq.eventuallyEq_nhds_of_dense {s : Set X} {x : X} {f g : X → Y}
    (hfg : f =ᶠ[𝓝[s] x] g) (hs : Dense s)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousWithinAt f s z)
    (hg : ∀ᶠ z in 𝓝 x, ContinuousWithinAt g s z) :
    f =ᶠ[𝓝 x] g :=
  hfg.eventuallyEq_nhds_of_closure_mem_nhds (mem_of_superset univ_mem fun z _ ↦ hs z) hf hg

/-- Two maps into a Hausdorff space that are continuous on an open set `U ⊆ closure s` and agree on
`U ∩ s` agree on all of `U`. -/
theorem Set.EqOn.of_isOpen_of_subset_closure {U s : Set X} {f g : X → Y}
    (hU : IsOpen U) (hUS : U ⊆ closure s) (hfg : EqOn f g (U ∩ s))
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    EqOn f g U := by
  intro z hz
  have hcl : closure (U ∩ s) ∈ 𝓝 z :=
    mem_of_superset (hU.mem_nhds hz) ((subset_inter Subset.rfl hUS).trans hU.inter_closure)
  have hfg' : f =ᶠ[𝓝[U ∩ s] z] g := hfg.eventuallyEq_of_mem self_mem_nhdsWithin
  have hf' : ∀ᶠ w in 𝓝 z, ContinuousAt f w :=
    eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hf.continuousAt (hU.mem_nhds hw)
  have hg' : ∀ᶠ w in 𝓝 z, ContinuousAt g w :=
    eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hg.continuousAt (hU.mem_nhds hw)
  exact
    (Filter.EventuallyEq.eventuallyEq_nhds_of_closure_mem_nhds_of_continuousAt
      hfg' hcl hf' hg').eq_of_nhds

end General

namespace Topology

-- Non-vacuity check on `ℝ`: two globally distinct continuous maps agreeing on the locally dense
-- punctured interval `(-1, 1) \ {0}` satisfy all hypotheses of the germ identity upgrade at
-- `0 ∉ (-1, 1) \ {0}` and agree on `𝓝 (0 : ℝ)`.
example :
    ∃ (s : Set ℝ) (f g : ℝ → ℝ), (0 : ℝ) ∉ s ∧ closure s ∈ 𝓝 (0 : ℝ) ∧ f ≠ g ∧
      (∀ᶠ z in 𝓝 (0 : ℝ), ContinuousAt f z) ∧ (∀ᶠ z in 𝓝 (0 : ℝ), ContinuousAt g z) ∧
      f =ᶠ[𝓝[s] (0 : ℝ)] g ∧ f =ᶠ[𝓝 (0 : ℝ)] g := by
  let s : Set ℝ := Ioo (-1 : ℝ) 1 \ {0}
  let f : ℝ → ℝ := id
  let g : ℝ → ℝ := fun x ↦ min (max x (-1)) 1
  have h0s : (0 : ℝ) ∉ s := fun h ↦ h.2 rfl
  have hcl : closure s ∈ 𝓝 (0 : ℝ) := by
    refine mem_of_superset
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)) fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0
      have hsub : Ioo (0 : ℝ) 1 ⊆ s := fun w hw ↦
        ⟨⟨(by norm_num : (-1 : ℝ) < 0).trans hw.1, hw.2⟩, ne_of_gt hw.1⟩
      have h0mem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (zero_ne_one' ℝ)]
        exact left_mem_Icc.mpr zero_le_one
      exact closure_mono hsub h0mem
    · exact subset_closure ⟨hz, hz0⟩
  have hne : f ≠ g := by
    intro h
    have h2 := congr_fun h 2
    norm_num [f, g] at h2
  have hf : ∀ᶠ z in 𝓝 (0 : ℝ), ContinuousAt f z :=
    Eventually.of_forall fun _ ↦ continuous_id.continuousAt
  have hg : ∀ᶠ z in 𝓝 (0 : ℝ), ContinuousAt g z := Eventually.of_forall fun _ ↦
    ((continuous_id.max continuous_const).min continuous_const).continuousAt
  have hfgs : f =ᶠ[𝓝[s] (0 : ℝ)] g :=
    eventually_nhdsWithin_of_forall fun x hx ↦ by
      change x = min (max x (-1)) 1
      rw [max_eq_left hx.1.1.le, min_eq_left hx.1.2.le]
  exact ⟨s, f, g, h0s, hcl, hne, hf, hg, hfgs,
    Filter.EventuallyEq.eventuallyEq_nhds_of_closure_mem_nhds_of_continuousAt hfgs hcl hf hg⟩

/-- Negative sharpness counterexample on `ℝ`: two globally continuous maps can agree along
`𝓝[s] (0 : ℝ)` at a point `0 ∈ s` yet fail to agree on `𝓝 (0 : ℝ)` when `closure s` is not a
neighbourhood of `0`. -/
theorem exists_eventuallyEq_nhdsWithin_not_nhds_real :
    ∃ (s : Set ℝ) (f g : ℝ → ℝ), (0 : ℝ) ∈ s ∧ Continuous f ∧ Continuous g ∧
      f =ᶠ[𝓝[s] (0 : ℝ)] g ∧ ¬ (f =ᶠ[𝓝 (0 : ℝ)] g) := by
  refine ⟨Ici (0 : ℝ), id, fun x ↦ max x 0, self_mem_Ici, continuous_id,
    continuous_id.max continuous_const,
    eventually_nhdsWithin_of_forall fun x (hx : (0 : ℝ) ≤ x) ↦ (max_eq_left hx).symm, ?_⟩
  intro h
  obtain ⟨a, b, ⟨ha0, h0b⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨y, hay, hy0⟩ := exists_between ha0
  have heq : y = max y 0 := hab ⟨hay, hy0.trans h0b⟩
  rw [max_eq_right hy0.le] at heq
  exact hy0.ne heq

end Topology

end PaperLib

end
