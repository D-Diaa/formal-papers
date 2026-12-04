/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.ContinuousOn

/-!
# Punctured Neighbourhood Convergence under Relative or Local Injectivity

This module characterizes punctured neighbourhood convergence for maps continuous within a subset
or continuous at a point. It establishes convergence along punctured trace filters `𝓝[s \ {x}] x`
under eventual non-equality `f y ≠ f x` or relative injectivity on `insert x s` / `s`, proves the
exact equivalence between `Tendsto f (𝓝[≠] x) (𝓝[≠] (f x))` and eventual non-equality along
`𝓝[≠] x` for maps continuous at `x`, deduces local-injectivity criteria on neighbourhoods
`s ∈ 𝓝 x`, and derives pullbacks of deleted-neighbourhood properties together with preservation of
non-isolated points.

## Main results

* `PaperLib.ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton`: sends `𝓝[s \ {x}] x` into
  `𝓝[t \ {f x}] (f x)` when `f` is continuous within `s` at `x`, maps `s` into `t`, and satisfies
  `f y ≠ f x` eventually along `𝓝[s \ {x}] x`.
* `PaperLib.ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton_of_injOn_insert`: specializes
  `PaperLib.ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton` to maps injective on
  `insert x s`.
* `PaperLib.ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton_of_injOn`: specializes
  `PaperLib.ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton` to maps injective on `s` at
  `x ∈ s`.
* `PaperLib.ContinuousWithinAt.tendsto_nhdsNE_of_eventually_ne`: sends `𝓝[s \ {x}] x` into
  `𝓝[≠] (f x)` under eventual non-equality `f y ≠ f x`.
* `PaperLib.ContinuousWithinAt.tendsto_nhdsNE_of_injOn_insert`: sends `𝓝[s \ {x}] x` into
  `𝓝[≠] (f x)` when `f` is injective on `insert x s`.
* `PaperLib.ContinuousAt.tendsto_nhdsNE_iff`: for `f` continuous at `x`,
  `Tendsto f (𝓝[≠] x) (𝓝[≠] (f x))` holds if and only if `f y ≠ f x` eventually along `𝓝[≠] x`.
* `PaperLib.ContinuousAt.tendsto_nhdsNE_of_injOn_nhds`: sends `𝓝[≠] x` into `𝓝[≠] (f x)` when
  `f` is continuous at `x` and injective on a neighbourhood `s ∈ 𝓝 x`.
* `PaperLib.ContinuousAt.eventually_nhdsNE_comp`: pulls back predicates holding eventually along
  `𝓝[≠] (f x)` to `𝓝[≠] x` under continuity at `x` and eventual `f y ≠ f x`.
* `PaperLib.ContinuousAt.eventually_nhdsNE_comp_of_injOn_nhds`: pulls back predicates holding
  eventually along `𝓝[≠] (f x)` to `𝓝[≠] x` under continuity at `x` and local injectivity on
  `s ∈ 𝓝 x`.
* `PaperLib.ContinuousAt.nhdsNE_neBot_of_eventually_ne`: preserves non-isolation
  `(𝓝[≠] (f x)).NeBot` from `(𝓝[≠] x).NeBot` under continuity at `x` and eventual `f y ≠ f x`.
* `PaperLib.ContinuousAt.nhdsNE_neBot_of_injOn_nhds`: preserves non-isolation
  `(𝓝[≠] (f x)).NeBot` from `(𝓝[≠] x).NeBot` under continuity at `x` and local injectivity on
  `s ∈ 𝓝 x`.

## References

* [N. Bourbaki, *Elements of mathematics. General topology. Part 1*][bourbaki1966] (1966),
  Hermann, Paris; Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont.,
  Ch. I, Sections 2 and 7, MR205210.
* [R. Engelking, *General topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, Ch. 1, Sections 1.3--1.4, ISBN 3-88538-006-4,
  MR1039321.

## Tags

punctured neighbourhood, trace filter, local injectivity, continuous at, non-isolated point
-/

public section

open Filter Set Topology

namespace PaperLib

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `f` is continuous within `s` at `x`, maps `s` into `t`, and satisfies `f y ≠ f x`
eventually along `𝓝[s \ {x}] x`, then `f` sends `𝓝[s \ {x}] x` into `𝓝[t \ {f x}] (f x)`. -/
theorem ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton
    {f : X → Y} {s : Set X} {t : Set Y} {x : X}
    (hf : ContinuousWithinAt f s x) (hst : MapsTo f s t)
    (hne : ∀ᶠ y in 𝓝[s \ {x}] x, f y ≠ f x) :
    Tendsto f (𝓝[s \ {x}] x) (𝓝[t \ {f x}] (f x)) :=
  tendsto_nhdsWithin_iff.2 ⟨(hf.mono sdiff_subset).tendsto,
    hne.mp <| eventually_nhdsWithin_of_forall fun _ hy hfy ↦ ⟨hst hy.1, hfy⟩⟩

/-- If `f` is continuous within `s` at `x`, maps `s` into `t`, and is injective on `insert x s`,
then `f` sends `𝓝[s \ {x}] x` into `𝓝[t \ {f x}] (f x)`. -/
theorem ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton_of_injOn_insert
    {f : X → Y} {s : Set X} {t : Set Y} {x : X}
    (hf : ContinuousWithinAt f s x) (hst : MapsTo f s t)
    (hinj : InjOn f (insert x s)) :
    Tendsto f (𝓝[s \ {x}] x) (𝓝[t \ {f x}] (f x)) :=
  ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton hf hst <|
    eventually_nhdsWithin_of_forall fun _ hy hfy ↦
      hy.2 <| hinj (mem_insert_of_mem x hy.1) (mem_insert x s) hfy

/-- If `f` is continuous within `s` at `x ∈ s`, maps `s` into `t`, and is injective on `s`, then
`f` sends `𝓝[s \ {x}] x` into `𝓝[t \ {f x}] (f x)`. -/
theorem ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton_of_injOn
    {f : X → Y} {s : Set X} {t : Set Y} {x : X}
    (hf : ContinuousWithinAt f s x) (hst : MapsTo f s t)
    (hinj : InjOn f s) (hx : x ∈ s) :
    Tendsto f (𝓝[s \ {x}] x) (𝓝[t \ {f x}] (f x)) :=
  ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton hf hst <|
    eventually_nhdsWithin_of_forall fun _ hy hfy ↦ hy.2 <| hinj hy.1 hx hfy

/-- If `f` is continuous within `s` at `x` and `f y ≠ f x` holds eventually along `𝓝[s \ {x}] x`,
then `f` sends `𝓝[s \ {x}] x` into the punctured neighbourhood filter `𝓝[≠] (f x)`. -/
theorem ContinuousWithinAt.tendsto_nhdsNE_of_eventually_ne
    {f : X → Y} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) (hne : ∀ᶠ y in 𝓝[s \ {x}] x, f y ≠ f x) :
    Tendsto f (𝓝[s \ {x}] x) (𝓝[≠] (f x)) := by
  simpa only [← compl_eq_univ_sdiff] using
    ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton hf (mapsTo_univ f s) hne

/-- If `f` is continuous within `s` at `x` and injective on `insert x s`, then `f` sends
`𝓝[s \ {x}] x` into the punctured neighbourhood filter `𝓝[≠] (f x)`. -/
theorem ContinuousWithinAt.tendsto_nhdsNE_of_injOn_insert
    {f : X → Y} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) (hinj : InjOn f (insert x s)) :
    Tendsto f (𝓝[s \ {x}] x) (𝓝[≠] (f x)) := by
  simpa only [← compl_eq_univ_sdiff] using
    ContinuousWithinAt.tendsto_nhdsWithin_sdiff_singleton_of_injOn_insert
      hf (mapsTo_univ f s) hinj

/-- For a map `f` continuous at `x`, `f` sends `𝓝[≠] x` into `𝓝[≠] (f x)` if and only if
`f y ≠ f x` holds eventually along `𝓝[≠] x`. -/
theorem ContinuousAt.tendsto_nhdsNE_iff {f : X → Y} {x : X} (hf : ContinuousAt f x) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] (f x)) ↔ ∀ᶠ y in 𝓝[≠] x, f y ≠ f x :=
  ⟨fun h ↦ eventually_mem_of_tendsto_nhdsWithin h,
    fun h ↦ tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f
      (tendsto_nhdsWithin_of_tendsto_nhds hf.tendsto) h⟩

/-- If `f` is continuous at `x` and injective on a neighbourhood `s ∈ 𝓝 x`, then `f` sends the
punctured neighbourhood filter `𝓝[≠] x` into `𝓝[≠] (f x)`. -/
theorem ContinuousAt.tendsto_nhdsNE_of_injOn_nhds {f : X → Y} {s : Set X} {x : X}
    (hf : ContinuousAt f x) (hs : s ∈ 𝓝 x) (hinj : InjOn f s) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] (f x)) :=
  (ContinuousAt.tendsto_nhdsNE_iff hf).2 <|
    (eventually_nhdsWithin_of_eventually_nhds hs).mp <|
      eventually_nhdsWithin_of_forall fun _ hy hys hfy ↦
        hy <| hinj hys (mem_of_mem_nhds hs) hfy

/-- If `f` is continuous at `x` and `f y ≠ f x` eventually along `𝓝[≠] x`, any predicate holding
eventually along `𝓝[≠] (f x)` pulls back to hold for `f y` eventually along `𝓝[≠] x`. -/
theorem ContinuousAt.eventually_nhdsNE_comp {f : X → Y} {x : X} {p : Y → Prop}
    (hf : ContinuousAt f x) (hne : ∀ᶠ y in 𝓝[≠] x, f y ≠ f x)
    (hp : ∀ᶠ z in 𝓝[≠] (f x), p z) :
    ∀ᶠ y in 𝓝[≠] x, p (f y) :=
  ((ContinuousAt.tendsto_nhdsNE_iff hf).2 hne).eventually hp

/-- If `f` is continuous at `x` and injective on a neighbourhood `s ∈ 𝓝 x`, any predicate holding
eventually along `𝓝[≠] (f x)` pulls back to hold for `f y` eventually along `𝓝[≠] x`. -/
theorem ContinuousAt.eventually_nhdsNE_comp_of_injOn_nhds {f : X → Y} {s : Set X} {x : X}
    {p : Y → Prop} (hf : ContinuousAt f x) (hs : s ∈ 𝓝 x) (hinj : InjOn f s)
    (hp : ∀ᶠ z in 𝓝[≠] (f x), p z) :
    ∀ᶠ y in 𝓝[≠] x, p (f y) :=
  (ContinuousAt.tendsto_nhdsNE_of_injOn_nhds hf hs hinj).eventually hp

/-- If `x` is non-isolated in `X`, `f` is continuous at `x`, and `f y ≠ f x` holds eventually
along `𝓝[≠] x`, then `f x` is non-isolated in `Y`. -/
theorem ContinuousAt.nhdsNE_neBot_of_eventually_ne {f : X → Y} {x : X}
    [(𝓝[≠] x).NeBot] (hf : ContinuousAt f x) (hne : ∀ᶠ y in 𝓝[≠] x, f y ≠ f x) :
    (𝓝[≠] (f x)).NeBot :=
  neBot_of_le ((ContinuousAt.tendsto_nhdsNE_iff hf).2 hne)

/-- If `x` is non-isolated in `X`, `f` is continuous at `x`, and `f` is injective on a
neighbourhood `s ∈ 𝓝 x`, then `f x` is non-isolated in `Y`. -/
theorem ContinuousAt.nhdsNE_neBot_of_injOn_nhds {f : X → Y} {s : Set X} {x : X}
    [(𝓝[≠] x).NeBot] (hf : ContinuousAt f x) (hs : s ∈ 𝓝 x) (hinj : InjOn f s) :
    (𝓝[≠] (f x)).NeBot :=
  neBot_of_le (ContinuousAt.tendsto_nhdsNE_of_injOn_nhds hf hs hinj)

end General

end PaperLib

end
