/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Topology.FilledHull

import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Core Definitions for Holomorphic and Carleman Approximation on Riemann Surfaces

This module provides the foundational definitions and basic structural API for holomorphic
and Carleman approximation on Riemann surfaces:

* critical and non-critical points (`IsCriticalPointAt`, `IsNonCriticalAt`, `IsNonCriticalOn`,
  `IsNonCritical`), open-neighborhood holomorphy and non-criticality (`IsHolomorphicOnNhd`,
  `IsNonCriticalOnNhd`), and the algebra `MemClassA` of functions continuous on a set and
  holomorphic on its interior;
* topological holes (`holes`), holomorphic hulls (`holomorphicHull`), and holomorphically convex
  compact sets (`IsHolomorphicallyConvex`);
* uniform approximation sets (`IsUniformApproxSet`), the bounded-holes-under-compact-union
  property (`HasBEHProperty`), Carleman approximation sets (`IsCarlemanApproxSet`), and
  condition `(G)` (`HasConditionG`);
* monotonicity, restriction, characterization, and planar (`ℂ`) bridge lemmas connecting
  non-criticality with nonvanishing complex derivatives and `holes` with `TauCeti.filledHull`.

## Main declarations

* `RiemannSurface.IsCriticalPointAt`, `RiemannSurface.IsNonCriticalAt`,
  `RiemannSurface.IsNonCriticalOn`, `RiemannSurface.IsNonCritical`,
  `RiemannSurface.IsHolomorphicOnNhd`, `RiemannSurface.IsNonCriticalOnNhd`,
  `RiemannSurface.MemClassA`
* `RiemannSurface.holes`, `RiemannSurface.holomorphicHull`,
  `RiemannSurface.IsHolomorphicallyConvex`
* `RiemannSurface.IsUniformApproxSet`, `RiemannSurface.HasBEHProperty`,
  `RiemannSurface.IsCarlemanApproxSet`, `RiemannSurface.HasConditionG`
* `RiemannSurface.isNonCriticalOnNhd_iff_exists_open_nhds`,
  `RiemannSurface.mem_holomorphicHull_iff_le_sSup`,
  `RiemannSurface.IsCarlemanApproxSet.isUniformApproxSet`
* `RiemannSurface.isNonCriticalAt_complex_iff`,
  `RiemannSurface.union_holes_eq_filledHull`,
  `RiemannSurface.holes_eq_empty_iff_filledHull_eq_self`
-/

public section

open Filter Set Topology
open scoped Manifold

namespace RiemannSurface

/-! ### Topological holes, BEH property, and condition (G) -/

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- The **holes** of a subset `E` of a topological space `X`: the points of `Eᶜ` whose connected
component in `Eᶜ` has compact closure. -/
def holes (E : Set X) : Set X :=
  {x ∈ Eᶜ | IsCompact (closure (connectedComponentIn Eᶜ x))}

/-- Definitional unfolding of `RiemannSurface.holes`. -/
theorem holes_def (E : Set X) :
    holes E = {x ∈ Eᶜ | IsCompact (closure (connectedComponentIn Eᶜ x))} := by
  rw [holes]

/-- Membership characterization of `RiemannSurface.holes`. -/
@[simp, grind =]
theorem mem_holes_iff {E : Set X} {x : X} :
    x ∈ holes E ↔ x ∉ E ∧ IsCompact (closure (connectedComponentIn Eᶜ x)) :=
  Iff.rfl

/-- `holes E` is contained in `Eᶜ`. -/
theorem holes_subset_compl (E : Set X) : holes E ⊆ Eᶜ :=
  fun _ hx ↦ hx.1

/-- `E` and `holes E` are disjoint. -/
theorem holes_disjoint_self (E : Set X) : Disjoint E (holes E) :=
  disjoint_compl_right.mono_right (holes_subset_compl E)

/-- Membership in `holes E` propagates along connected components of `Eᶜ`. -/
theorem mem_holes_of_mem_connectedComponentIn {E : Set X} {x y : X} (hx : x ∈ holes E)
    (hy : y ∈ connectedComponentIn Eᶜ x) : y ∈ holes E :=
  ⟨connectedComponentIn_subset Eᶜ x hy,
    (connectedComponentIn_eq hy).symm ▸ hx.2⟩

/-- The whole space has no holes. -/
@[simp]
theorem holes_univ : holes (Set.univ : Set X) = ∅ :=
  subset_empty_iff.mp <| (holes_subset_compl Set.univ).trans_eq compl_univ

/-- In a noncompact preconnected space, the empty set has no holes. -/
theorem holes_empty_of_not_compactSpace [PreconnectedSpace X] (hX : ¬ CompactSpace X) :
    holes (∅ : Set X) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ hX ?_
  have hcc : connectedComponentIn (∅ : Set X)ᶜ x = Set.univ := by
    rw [compl_empty, connectedComponentIn_univ]
    exact PreconnectedSpace.connectedComponent_eq_univ x
  have hcomp : IsCompact (Set.univ : Set X) := by
    simpa only [hcc, closure_univ] using hx.2
  exact isCompact_univ_iff.mp hcomp

/-- A closed set `E` has the **BEH property** if for every compact set `K`, the union of the holes
of `E ∪ K` has compact closure. -/
def HasBEHProperty (E : Set X) : Prop :=
  IsClosed E ∧ ∀ K : Set X, IsCompact K → IsCompact (closure (holes (E ∪ K)))

/-- Definitional unfolding of `RiemannSurface.HasBEHProperty`. -/
theorem hasBEHProperty_def (E : Set X) :
    HasBEHProperty E ↔
      IsClosed E ∧ ∀ K : Set X, IsCompact K → IsCompact (closure (holes (E ∪ K))) :=
  Iff.rfl

/-- Characterization of `RiemannSurface.HasBEHProperty`. -/
@[simp, grind =]
theorem hasBEHProperty_iff {E : Set X} :
    HasBEHProperty E ↔
      IsClosed E ∧ ∀ K : Set X, IsCompact K → IsCompact (closure (holes (E ∪ K))) :=
  Iff.rfl

/-- A closed set `E` satisfies **condition `(G)`** if every compact set `K` is contained in a
compact set `Q` such that no connected component of `interior E` meets both `K` and `Qᶜ`. -/
def HasConditionG (E : Set X) : Prop :=
  IsClosed E ∧
    ∀ K : Set X, IsCompact K →
      ∃ Q : Set X, IsCompact Q ∧ K ⊆ Q ∧
        ∀ p ∈ interior E,
          ¬ ((connectedComponentIn (interior E) p ∩ K).Nonempty ∧
            (connectedComponentIn (interior E) p ∩ Qᶜ).Nonempty)

/-- Definitional unfolding of `RiemannSurface.HasConditionG`. -/
theorem hasConditionG_def (E : Set X) :
    HasConditionG E ↔
      IsClosed E ∧
        ∀ K : Set X, IsCompact K →
          ∃ Q : Set X, IsCompact Q ∧ K ⊆ Q ∧
            ∀ p ∈ interior E,
              ¬ ((connectedComponentIn (interior E) p ∩ K).Nonempty ∧
                (connectedComponentIn (interior E) p ∩ Qᶜ).Nonempty) :=
  Iff.rfl

/-- Characterization of `RiemannSurface.HasConditionG`. -/
@[simp, grind =]
theorem hasConditionG_iff {E : Set X} :
    HasConditionG E ↔
      IsClosed E ∧
        ∀ K : Set X, IsCompact K →
          ∃ Q : Set X, IsCompact Q ∧ K ⊆ Q ∧
            ∀ p ∈ interior E,
              ¬ ((connectedComponentIn (interior E) p ∩ K).Nonempty ∧
                (connectedComponentIn (interior E) p ∩ Qᶜ).Nonempty) :=
  Iff.rfl

end Topological

/-! ### Criticality, holomorphy classes, hulls, and approximation sets -/

section Charted

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A point `p : X` is a **critical point** of `f : X → ℂ` if its manifold derivative
`mfderiv 𝓘(ℂ) 𝓘(ℂ) f p` vanishes. -/
def IsCriticalPointAt (f : X → ℂ) (p : X) : Prop :=
  mfderiv 𝓘(ℂ) 𝓘(ℂ) f p = 0

/-- Definitional unfolding of `RiemannSurface.IsCriticalPointAt`. -/
theorem isCriticalPointAt_def (f : X → ℂ) (p : X) :
    IsCriticalPointAt f p ↔ mfderiv 𝓘(ℂ) 𝓘(ℂ) f p = 0 :=
  Iff.rfl

/-- Characterization of `RiemannSurface.IsCriticalPointAt`. -/
@[simp, grind =]
theorem isCriticalPointAt_iff {f : X → ℂ} {p : X} :
    IsCriticalPointAt f p ↔ mfderiv 𝓘(ℂ) 𝓘(ℂ) f p = 0 :=
  Iff.rfl

/-- A function `f : X → ℂ` is **non-critical at `p`** if it is complex differentiable at `p`
and its manifold derivative `mfderiv 𝓘(ℂ) 𝓘(ℂ) f p` is nonzero. -/
def IsNonCriticalAt (f : X → ℂ) (p : X) : Prop :=
  MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p ∧ mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0

/-- Definitional unfolding of `RiemannSurface.IsNonCriticalAt`. -/
theorem isNonCriticalAt_def (f : X → ℂ) (p : X) :
    IsNonCriticalAt f p ↔ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p ∧ mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0 :=
  Iff.rfl

/-- Characterization of `RiemannSurface.IsNonCriticalAt`. -/
@[grind =]
theorem isNonCriticalAt_iff {f : X → ℂ} {p : X} :
    IsNonCriticalAt f p ↔ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p ∧ mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0 :=
  Iff.rfl

/-- A non-critical function at `p` is complex differentiable at `p`. -/
theorem IsNonCriticalAt.mdifferentiableAt {f : X → ℂ} {p : X} (hf : IsNonCriticalAt f p) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p :=
  hf.1

/-- A non-critical function at `p` has nonzero manifold derivative at `p`. -/
theorem IsNonCriticalAt.mfderiv_ne_zero {f : X → ℂ} {p : X} (hf : IsNonCriticalAt f p) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0 :=
  hf.2

/-- A function `f : X → ℂ` is **non-critical on `U`** if it is non-critical at every point of
`U`. -/
def IsNonCriticalOn (f : X → ℂ) (U : Set X) : Prop :=
  ∀ p ∈ U, IsNonCriticalAt f p

/-- Definitional unfolding of `RiemannSurface.IsNonCriticalOn`. -/
theorem isNonCriticalOn_def (f : X → ℂ) (U : Set X) :
    IsNonCriticalOn f U ↔ ∀ p ∈ U, IsNonCriticalAt f p :=
  Iff.rfl

/-- Characterization of `RiemannSurface.IsNonCriticalOn`. -/
@[simp, grind =]
theorem isNonCriticalOn_iff {f : X → ℂ} {U : Set X} :
    IsNonCriticalOn f U ↔ ∀ p ∈ U, IsNonCriticalAt f p :=
  Iff.rfl

/-- A function non-critical on `U` is complex differentiable on `U`. -/
theorem IsNonCriticalOn.mdifferentiableOn {f : X → ℂ} {U : Set X} (hf : IsNonCriticalOn f U) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U :=
  fun p hp ↦ (hf p hp).1.mdifferentiableWithinAt

/-- Non-criticality on a set is antimonotone under set inclusion. -/
theorem IsNonCriticalOn.mono {f : X → ℂ} {U V : Set X} (hf : IsNonCriticalOn f U)
    (hVU : V ⊆ U) : IsNonCriticalOn f V :=
  fun p hp ↦ hf p (hVU hp)

/-- A function `f : X → ℂ` is **globally non-critical** if it is non-critical at every point of
`X`. -/
def IsNonCritical (f : X → ℂ) : Prop :=
  ∀ p : X, IsNonCriticalAt f p

/-- Definitional unfolding of `RiemannSurface.IsNonCritical`. -/
theorem isNonCritical_def (f : X → ℂ) :
    IsNonCritical f ↔ ∀ p : X, IsNonCriticalAt f p :=
  Iff.rfl

/-- Characterization of `RiemannSurface.IsNonCritical`. -/
@[simp, grind =]
theorem isNonCritical_iff {f : X → ℂ} :
    IsNonCritical f ↔ ∀ p : X, IsNonCriticalAt f p :=
  Iff.rfl

/-- A globally non-critical function is holomorphic everywhere. -/
theorem IsNonCritical.mdifferentiable {f : X → ℂ} (hf : IsNonCritical f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  fun p ↦ (hf p).1

/-- A globally non-critical function is non-critical on every subset. -/
theorem IsNonCritical.isNonCriticalOn {f : X → ℂ} (hf : IsNonCritical f) (U : Set X) :
    IsNonCriticalOn f U :=
  fun p _ ↦ hf p

/-- A function `f : X → ℂ` is **holomorphic on a neighborhood of `S`** if there exists an open
set `U ⊇ S` on which `f` is complex differentiable. -/
def IsHolomorphicOnNhd (f : X → ℂ) (S : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U

/-- Definitional unfolding of `RiemannSurface.IsHolomorphicOnNhd`. -/
theorem isHolomorphicOnNhd_def (f : X → ℂ) (S : Set X) :
    IsHolomorphicOnNhd f S ↔
      ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U :=
  Iff.rfl

/-- Characterization of `RiemannSurface.IsHolomorphicOnNhd`. -/
@[simp, grind =]
theorem isHolomorphicOnNhd_iff {f : X → ℂ} {S : Set X} :
    IsHolomorphicOnNhd f S ↔
      ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U :=
  Iff.rfl

/-- Every function is holomorphic on a neighborhood of the empty set. -/
theorem isHolomorphicOnNhd_empty (f : X → ℂ) : IsHolomorphicOnNhd f ∅ :=
  ⟨∅, isOpen_empty, empty_subset _, mdifferentiableOn_empty⟩

/-- A function `f : X → ℂ` is **non-critical on a neighborhood of `S`** if there exists an open
set `U ⊇ S` on which `f` is non-critical. -/
def IsNonCriticalOnNhd (f : X → ℂ) (S : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ IsNonCriticalOn f U

/-- Definitional unfolding of `RiemannSurface.IsNonCriticalOnNhd`. -/
theorem isNonCriticalOnNhd_def (f : X → ℂ) (S : Set X) :
    IsNonCriticalOnNhd f S ↔ ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ IsNonCriticalOn f U :=
  Iff.rfl

/-- Characterization of `RiemannSurface.IsNonCriticalOnNhd`. -/
@[grind =]
theorem isNonCriticalOnNhd_iff {f : X → ℂ} {S : Set X} :
    IsNonCriticalOnNhd f S ↔ ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ IsNonCriticalOn f U :=
  Iff.rfl

/-- A function non-critical on a neighborhood of `S` is holomorphic on a neighborhood of `S`. -/
theorem IsNonCriticalOnNhd.isHolomorphicOnNhd {f : X → ℂ} {S : Set X}
    (hf : IsNonCriticalOnNhd f S) : IsHolomorphicOnNhd f S :=
  let ⟨U, hUo, hSU, hnc⟩ := hf
  ⟨U, hUo, hSU, hnc.mdifferentiableOn⟩

/-- Non-criticality on a neighborhood is antimonotone under set inclusion. -/
theorem IsNonCriticalOnNhd.mono {f : X → ℂ} {S T : Set X} (hf : IsNonCriticalOnNhd f S)
    (hTS : T ⊆ S) : IsNonCriticalOnNhd f T :=
  let ⟨U, hUo, hSU, hnc⟩ := hf
  ⟨U, hUo, hTS.trans hSU, hnc⟩

/-- Every function is non-critical on a neighborhood of the empty set. -/
theorem isNonCriticalOnNhd_empty (f : X → ℂ) : IsNonCriticalOnNhd f ∅ :=
  ⟨∅, isOpen_empty, empty_subset _, fun _ hp ↦ False.elim hp⟩

/-- If `f` is holomorphic near `p` on a complex curve and `mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0`, then
`f` is non-critical on a neighborhood of `p`. -/
theorem isNonCriticalAt_eventually [IsManifold 𝓘(ℂ) 1 X] {f : X → ℂ} {p : X}
    (hf : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) (hp : mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0) :
    ∀ᶠ y in 𝓝 p, IsNonCriticalAt f y := by
  let c := chartAt ℂ p
  let g : ℂ → ℂ := f ∘ c.symm
  have hpc : p ∈ c.source := mem_chart_source ℂ p
  have hg : AnalyticAt ℂ g (c p) := TauCeti.analyticAt_comp_chartAt_symm hf
  have hp_ext : p ∈ (extChartAt 𝓘(ℂ) p).source := by simpa only [extChartAt_source] using hpc
  have hg_diff : DifferentiableAt ℂ g (extChartAt 𝓘(ℂ) p p) := by
    simpa using hg.differentiableAt
  have hfd_ne : fderiv ℂ g (extChartAt 𝓘(ℂ) p p) ≠ 0 :=
    mt (TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero
      hp_ext hg_diff).mpr hp
  have hd_ne : deriv g (c p) ≠ 0 := by
    intro hd
    apply hfd_ne
    ext
    simpa [c] using hd
  have hcont_d : ContinuousAt (deriv g) (c p) := hg.deriv.continuousAt
  have hev_d : ∀ᶠ z in 𝓝 p, deriv g (c z) ≠ 0 :=
    (c.continuousAt hpc).eventually (hcont_d.eventually_ne hd_ne)
  have hev_g : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ g (c z) :=
    (c.continuousAt hpc).eventually (hg.eventually_analyticAt.mono fun _ hw ↦ hw.differentiableAt)
  have hev_src : ∀ᶠ z in 𝓝 p, z ∈ (extChartAt 𝓘(ℂ) p).source :=
    (isOpen_extChartAt_source p).mem_nhds hp_ext
  filter_upwards [hf, hev_d, hev_g, hev_src] with y hyf hyd hyg hys
  refine ⟨hyf, ?_⟩
  have hyg' : DifferentiableAt ℂ (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p y) := by
    simpa using hyg
  refine mt
    (TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hys hyg').mp
    fun hfd ↦ hyd ?_
  have h1 := DFunLike.congr_fun hfd 1
  simpa [fderiv_apply_one_eq_deriv] using h1

/-- On a complex curve, a function is non-critical on an open neighborhood of `K` if and only if
it is holomorphic on an open neighborhood of `K` and has nonzero derivative at every point of
`K`. -/
theorem isNonCriticalOnNhd_iff_exists_open_nhds [IsManifold 𝓘(ℂ) 1 X] {f : X → ℂ} {K : Set X} :
    IsNonCriticalOnNhd f K ↔
      ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U ∧
        ∀ p ∈ K, mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0 := by
  constructor
  · rintro ⟨U, hUo, hKU, hnc⟩
    exact ⟨U, hUo, hKU, hnc.mdifferentiableOn, fun p hp ↦ (hnc p (hKU hp)).2⟩
  · rintro ⟨U, hUo, hKU, hfU, hne⟩
    refine ⟨{y ∈ U | IsNonCriticalAt f y}, ?_, fun p hp ↦ ?_, fun _ hy ↦ hy.2⟩
    · refine isOpen_iff_mem_nhds.2 fun y ⟨hyU, hy_nc⟩ ↦ ?_
      have hfd : ∀ᶠ z in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z :=
        (hUo.eventually_mem hyU).mono fun z hz ↦ hfU.mdifferentiableAt (hUo.mem_nhds hz)
      exact (hUo.eventually_mem hyU).and (isNonCriticalAt_eventually hfd hy_nc.2)
    · exact ⟨hKU hp, hfU.mdifferentiableAt (hUo.mem_nhds (hKU hp)), hne p hp⟩

/-- The **class `A(E)`** of functions `f : X → ℂ` that are continuous on `E` and holomorphic on
`interior E`. -/
def MemClassA (f : X → ℂ) (E : Set X) : Prop :=
  ContinuousOn f E ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior E)

/-- Definitional unfolding of `RiemannSurface.MemClassA`. -/
theorem memClassA_def (f : X → ℂ) (E : Set X) :
    MemClassA f E ↔ ContinuousOn f E ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior E) :=
  Iff.rfl

/-- Characterization of `RiemannSurface.MemClassA`. -/
@[simp, grind =]
theorem memClassA_iff {f : X → ℂ} {E : Set X} :
    MemClassA f E ↔ ContinuousOn f E ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior E) :=
  Iff.rfl

/-- On a set with empty interior, membership in `A(E)` reduces to continuity on `E`. -/
theorem memClassA_of_interior_eq_empty {f : X → ℂ} {E : Set X} (hE : interior E = ∅) :
    MemClassA f E ↔ ContinuousOn f E := by
  simp [hE]

/-- A function holomorphic on a neighborhood of `E` belongs to `A(E)`. -/
theorem IsHolomorphicOnNhd.memClassA {f : X → ℂ} {E : Set X} (hf : IsHolomorphicOnNhd f E) :
    MemClassA f E :=
  let ⟨_, _, hEU, hfU⟩ := hf
  ⟨hfU.continuousOn.mono hEU, hfU.mono (interior_subset.trans hEU)⟩

/-- The **holomorphic hull** of a set `K : Set X` with respect to global holomorphic functions
`X → ℂ`. -/
def holomorphicHull (K : Set X) : Set X :=
  {p : X | ∀ f : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → ∀ c : ℝ, (∀ q ∈ K, ‖f q‖ ≤ c) → ‖f p‖ ≤ c}

/-- Definitional unfolding of `RiemannSurface.holomorphicHull`. -/
theorem holomorphicHull_def (K : Set X) :
    holomorphicHull K = {p : X | ∀ f : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f →
      ∀ c : ℝ, (∀ q ∈ K, ‖f q‖ ≤ c) → ‖f p‖ ≤ c} := by
  rw [holomorphicHull]

/-- Membership characterization of `RiemannSurface.holomorphicHull`. -/
@[simp, grind =]
theorem mem_holomorphicHull_iff {K : Set X} {p : X} :
    p ∈ holomorphicHull K ↔
      ∀ f : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → ∀ c : ℝ, (∀ q ∈ K, ‖f q‖ ≤ c) → ‖f p‖ ≤ c :=
  Iff.rfl

/-- Every set is contained in its holomorphic hull. -/
theorem subset_holomorphicHull (K : Set X) : K ⊆ holomorphicHull K :=
  fun p hp _ _ _ hc ↦ hc p hp

/-- The holomorphic hull is monotone under set inclusion. -/
@[gcongr]
theorem holomorphicHull_mono {K₁ K₂ : Set X} (h : K₁ ⊆ K₂) :
    holomorphicHull K₁ ⊆ holomorphicHull K₂ :=
  fun _ hp f hf c hc ↦ hp f hf c fun q hq ↦ hc q (h hq)

/-- Taking the holomorphic hull is idempotent. -/
theorem holomorphicHull_idem (K : Set X) :
    holomorphicHull (holomorphicHull K) = holomorphicHull K :=
  Subset.antisymm
    (fun _ hp f hf c hc ↦ hp f hf c fun _ hq ↦ hq f hf c hc)
    (subset_holomorphicHull (holomorphicHull K))

/-- Every holomorphic hull is closed. -/
theorem isClosed_holomorphicHull (K : Set X) : IsClosed (holomorphicHull K) := by
  have heq : holomorphicHull K =
      ⋂ (f : X → ℂ) (_ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (c : ℝ) (_ : ∀ q ∈ K, ‖f q‖ ≤ c),
        {p : X | ‖f p‖ ≤ c} := by
    ext p
    simp
  rw [heq]
  refine isClosed_iInter fun f ↦ isClosed_iInter fun hf ↦ isClosed_iInter fun c ↦
    isClosed_iInter fun _ ↦ isClosed_Iic.preimage hf.continuous.norm

/-- The holomorphic hull of the empty set is empty. -/
@[simp]
theorem holomorphicHull_empty : holomorphicHull (∅ : Set X) = ∅ :=
  eq_empty_of_forall_notMem fun _ hp ↦
    (hp (fun _ ↦ (1 : ℂ)) mdifferentiable_const 0 (by simp)).not_gt (by simp)

/-- On a nonempty compact set `K`, membership in `holomorphicHull K` is equivalent to being
bounded by the supremum of `‖f‖` on `K` for every entire function `f : X → ℂ`. -/
theorem mem_holomorphicHull_iff_le_sSup {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {p : X} :
    p ∈ holomorphicHull K ↔
      ∀ f : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → ‖f p‖ ≤ sSup ((fun q ↦ ‖f q‖) '' K) := by
  refine ⟨fun hp f hf ↦ ?_, fun hp f hf c hc ↦ ?_⟩
  · have hbdd : BddAbove ((fun q ↦ ‖f q‖) '' K) :=
      (hK.image hf.continuous.norm).bddAbove
    exact hp f hf (sSup ((fun q ↦ ‖f q‖) '' K)) fun q hq ↦ le_csSup hbdd (mem_image_of_mem _ hq)
  · refine (hp f hf).trans (csSup_le (hne.image _) ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact hc q hq

/-- A subset `K : Set X` is **holomorphically convex** if it is compact and equals its
holomorphic hull. -/
def IsHolomorphicallyConvex (K : Set X) : Prop :=
  IsCompact K ∧ holomorphicHull K = K

/-- Definitional unfolding of `RiemannSurface.IsHolomorphicallyConvex`. -/
theorem isHolomorphicallyConvex_def (K : Set X) :
    IsHolomorphicallyConvex K ↔ IsCompact K ∧ holomorphicHull K = K :=
  Iff.rfl

/-- Characterization of `RiemannSurface.IsHolomorphicallyConvex`. -/
@[simp, grind =]
theorem isHolomorphicallyConvex_iff {K : Set X} :
    IsHolomorphicallyConvex K ↔ IsCompact K ∧ holomorphicHull K = K :=
  Iff.rfl

/-- The empty set is holomorphically convex. -/
theorem isHolomorphicallyConvex_empty : IsHolomorphicallyConvex (∅ : Set X) :=
  ⟨isCompact_empty, holomorphicHull_empty⟩

/-- A closed set `E : Set X` is a **uniform approximation set** if every function in `A(E)` can
be uniformly approximated on `E` by global holomorphic functions `X → ℂ`. -/
def IsUniformApproxSet (E : Set X) : Prop :=
  IsClosed E ∧
    ∀ f : X → ℂ, MemClassA f E → ∀ ε : ℝ, 0 < ε →
      ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ p ∈ E, ‖F p - f p‖ < ε

/-- Definitional unfolding of `RiemannSurface.IsUniformApproxSet`. -/
theorem isUniformApproxSet_def (E : Set X) :
    IsUniformApproxSet E ↔
      IsClosed E ∧
        ∀ f : X → ℂ, MemClassA f E → ∀ ε : ℝ, 0 < ε →
          ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ p ∈ E, ‖F p - f p‖ < ε :=
  Iff.rfl

/-- Characterization of `RiemannSurface.IsUniformApproxSet`. -/
@[grind =]
theorem isUniformApproxSet_iff {E : Set X} :
    IsUniformApproxSet E ↔
      IsClosed E ∧
        ∀ f : X → ℂ, MemClassA f E → ∀ ε : ℝ, 0 < ε →
          ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ p ∈ E, ‖F p - f p‖ < ε :=
  Iff.rfl

/-- A closed set `E : Set X` is a **Carleman approximation set** if every function in `A(E)` can
be approximated on `E` by global holomorphic functions `X → ℂ` within any positive continuous
error function `ε : X → ℝ` on `E`. -/
def IsCarlemanApproxSet (E : Set X) : Prop :=
  IsClosed E ∧
    ∀ f : X → ℂ, MemClassA f E → ∀ ε : X → ℝ, ContinuousOn ε E → (∀ p ∈ E, 0 < ε p) →
      ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ p ∈ E, ‖F p - f p‖ < ε p

/-- Definitional unfolding of `RiemannSurface.IsCarlemanApproxSet`. -/
theorem isCarlemanApproxSet_def (E : Set X) :
    IsCarlemanApproxSet E ↔
      IsClosed E ∧
        ∀ f : X → ℂ, MemClassA f E → ∀ ε : X → ℝ, ContinuousOn ε E → (∀ p ∈ E, 0 < ε p) →
          ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ p ∈ E, ‖F p - f p‖ < ε p :=
  Iff.rfl

/-- Characterization of `RiemannSurface.IsCarlemanApproxSet`. -/
@[grind =]
theorem isCarlemanApproxSet_iff {E : Set X} :
    IsCarlemanApproxSet E ↔
      IsClosed E ∧
        ∀ f : X → ℂ, MemClassA f E → ∀ ε : X → ℝ, ContinuousOn ε E → (∀ p ∈ E, 0 < ε p) →
          ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ p ∈ E, ‖F p - f p‖ < ε p :=
  Iff.rfl

/-- Every Carleman approximation set is a uniform approximation set. -/
theorem IsCarlemanApproxSet.isUniformApproxSet {E : Set X} (hE : IsCarlemanApproxSet E) :
    IsUniformApproxSet E :=
  ⟨hE.1, fun f hf ε hε ↦ hE.2 f hf (fun _ ↦ ε) continuousOn_const fun _ _ ↦ hε⟩

end Charted

/-! ### Planar bridges on `ℂ` and proper metric spaces -/

section PlanarBridges

/-- On `ℂ`, a function is non-critical at `z` if and only if it is complex differentiable at `z`
with nonzero complex derivative. -/
@[simp]
theorem isNonCriticalAt_complex_iff {f : ℂ → ℂ} {z : ℂ} :
    IsNonCriticalAt f z ↔ DifferentiableAt ℂ f z ∧ deriv f z ≠ 0 := by
  rw [isNonCriticalAt_def, mdifferentiableAt_iff_differentiableAt, mfderiv_eq_fderiv]
  refine and_congr_right fun _ ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℂ) (f z))
      (DFunLike.congr_fun h ((NormedSpace.fromTangentSpace (𝕜 := ℂ) z).symm 1))
    simpa [fderiv_apply_one_eq_deriv] using h1
  · have hfd : fderiv ℂ f z = 0 := by
      ext
      simpa [fderiv_apply_one_eq_deriv] using h
    simp [hfd]

/-- On `ℂ`, a function is non-critical on `U` if and only if it is complex differentiable with
nonzero complex derivative at every point of `U`. -/
theorem isNonCriticalOn_complex_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsNonCriticalOn f U ↔ ∀ z ∈ U, DifferentiableAt ℂ f z ∧ deriv f z ≠ 0 := by
  simp only [isNonCriticalOn_iff, isNonCriticalAt_complex_iff]

/-- On an open subset `U ⊆ ℂ`, a function is non-critical on `U` if and only if it is complex
differentiable on `U` with nowhere vanishing complex derivative on `U`. -/
theorem isNonCriticalOn_complex_iff_of_isOpen {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) :
    IsNonCriticalOn f U ↔ DifferentiableOn ℂ f U ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  rw [isNonCriticalOn_complex_iff]
  refine ⟨fun h ↦ ⟨fun z hz ↦ (h z hz).1.differentiableWithinAt, fun z hz ↦ (h z hz).2⟩, ?_⟩
  rintro ⟨hd, hne⟩ z hz
  exact ⟨hd.differentiableAt (hU.mem_nhds hz), hne z hz⟩

/-- On `ℂ`, a function is globally non-critical if and only if it is entire with nowhere
vanishing complex derivative. -/
theorem isNonCritical_complex_iff {f : ℂ → ℂ} :
    IsNonCritical f ↔ Differentiable ℂ f ∧ ∀ z : ℂ, deriv f z ≠ 0 := by
  simp only [isNonCritical_iff, isNonCriticalAt_complex_iff]
  exact ⟨fun h ↦ ⟨fun z ↦ (h z).1, fun z ↦ (h z).2⟩, fun ⟨hd, hne⟩ z ↦ ⟨hd z, hne z⟩⟩

/-- The identity map on `ℂ` is globally non-critical. -/
theorem isNonCritical_id_complex : IsNonCritical (id : ℂ → ℂ) :=
  isNonCritical_complex_iff.2 ⟨differentiable_id, fun _ ↦ by simp⟩

/-- The squaring map `z ↦ z ^ 2` on `ℂ` has a critical point at `0`. -/
theorem not_isNonCriticalAt_sq_zero : ¬ IsNonCriticalAt (fun z : ℂ ↦ z ^ 2) 0 := by
  simp

/-- In any proper pseudometric space, `S ∪ holes S` equals `TauCeti.filledHull S`. -/
theorem union_holes_eq_filledHull {E : Type*} [PseudoMetricSpace E] [ProperSpace E] (S : Set E) :
    S ∪ holes S = TauCeti.filledHull S := by
  ext x
  by_cases hx : x ∈ S
  · simp [hx, TauCeti.subset_filledHull hx]
  · simp only [Set.mem_union, hx, false_or, mem_holes_iff, not_false_eq_true, true_and,
      TauCeti.mem_filledHull_iff]
    exact ⟨fun h ↦ h.isBounded.subset subset_closure, fun h ↦ h.isCompact_closure⟩

/-- In any proper pseudometric space, a set has no holes if and only if it equals its filled
hull. -/
theorem holes_eq_empty_iff_filledHull_eq_self {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    (S : Set E) : holes S = ∅ ↔ TauCeti.filledHull S = S := by
  rw [← union_holes_eq_filledHull S]
  constructor
  · intro h
    rw [h, union_empty]
  · intro h
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hxS : x ∈ S := h ▸ Or.inr hx
    exact (holes_disjoint_self S).notMem_of_mem_left hxS hx

end PlanarBridges

end RiemannSurface

end
