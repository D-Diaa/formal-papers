/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Defs
public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Basic
import PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Witnesses

/-!
# Localized Carleman Approximation with Prescribed Poles on Open Riemann Surfaces

This module introduces the unified prescribed-pole Carleman approximation framework on open
(connected, noncompact, Hausdorff, second-countable) Riemann surfaces, consolidating both
Bishop's local Mergelyan neighborhood holomorphization (`P = Eᶜ`) and Boivin's holomorphic
Carleman approximation characterization (`P = ∅`) under a single published pillar:

1. **Relative holes, relative BEH property, local holomorphic approximability, and
   prescribed-pole Carleman sets** (`holesAvoiding`, `HasBEHPropertyAvoiding`,
   `IsLocallyHolomorphicApproxOn`, `IsPoleCarlemanApproxSet`) together with their definitional
   equations, characterization equivalences, and specializations at `P = ∅` and `P = Eᶜ`.
2. **Local Mergelyan bridges under standard Lean axioms**:
   * `IsLocallyHolomorphicApproxOn.memClassA`: every locally holomorphically approximable function
     on `E` belongs to `A(E)` via uniform limits of holomorphic functions on coordinate discs.
   * `holes_preimage_inter_closedBall_eq_empty`: intersecting a hole-free closed subset `E ⊆ X`
     with a closed coordinate ball produces a hole-free compact planar set.
   * `isLocallyHolomorphicApproxOn_of_holes_eq_empty`: every `f ∈ A(E)` on a closed hole-free set
     `E` is locally holomorphically approximable on `E` (via planar Mergelyan approximation in
     coordinate charts).
   * `isLocallyHolomorphicApproxOn_union_of_holes_eq_empty`: every function continuous on `L ∪ H`,
     holomorphic on `interior L` (`holes L = ∅`), and holomorphic on an open neighborhood `U₀ ⊇ H`
     is locally holomorphically approximable on `L ∪ H`.
3. **Unconditional base cases and hypothesis-sharpness witnesses under standard Lean axioms**:
   * Base cases on `E = ∅` (arbitrary `P`) and on `E = closedBall (0 : ℂ) 1`, `P = ∅`.
   * Sharpness counterexamples on `E = sphere (0 : ℂ) 1`, `P = ∅` (hole obstruction), on compact
     `OnePoint ℂ` at `E = ∅`, `P = ∅` (necessity of `¬ CompactSpace X`), and on `E = Set.univ`,
     `P = ∅` (necessity of `E ≠ Set.univ`).
4. **Canonical unified pillar** (`PaperLib.RiemannSurface.pole_carleman_approx_iff`): the
   Scheinberg–Gauthier–Boivin localized Carleman approximation theorem with prescribed poles on
   open Riemann surfaces.

## Main declarations

Under `namespace PaperLib.RiemannSurface`:

* `holesAvoiding`, `HasBEHPropertyAvoiding`, `IsLocallyHolomorphicApproxOn`,
  `IsPoleCarlemanApproxSet`
* `IsLocallyHolomorphicApproxOn.memClassA`,
  `holes_preimage_inter_closedBall_eq_empty`,
  `isLocallyHolomorphicApproxOn_of_holes_eq_empty`,
  `isLocallyHolomorphicApproxOn_union_of_holes_eq_empty`
* `isPoleCarlemanApproxSet_empty`, `isPoleCarlemanApproxSet_closedBall_zero_one_empty`,
  `not_isPoleCarlemanApproxSet_sphere_zero_one_empty`,
  `not_pole_carleman_approx_iff_onePoint_complex`,
  `not_pole_carleman_approx_iff_univ_complex`
* `pole_carleman_approx_iff`

## References

* E. Bishop, *Subalgebras of functions on a Riemann surface*, Pacific J. Math. **8** (1958),
  no. 1, 29–50, Theorems 5–6, `doi:10.2140/pjm.1958.8.29`.
* S. Scheinberg, *Uniform approximation by functions analytic on a Riemann surface*,
  Ann. of Math. (2) **108** (1978), no. 2, 257–298, `doi:10.2307/1971167`.
* S. Scheinberg, *Uniform approximation by meromorphic functions having prescribed poles*,
  Math. Ann. **243** (1979), no. 1, 83–93, `doi:10.1007/BF01420209`.
* A. Boivin, *Carleman approximation on Riemann surfaces*, Math. Ann. **275** (1986),
  no. 1, 57–70, Theorems 1–2, `doi:10.1007/BF01458583`.

(`\label{sec:rsa-pole-carleman}`):

* `\label{def:rsa-pole-carleman-objects}`: `holesAvoiding`, `HasBEHPropertyAvoiding`,
  `IsLocallyHolomorphicApproxOn`, `IsPoleCarlemanApproxSet`.
* `\label{prop:rsa-pole-carleman-local-mergelyan}`: `IsLocallyHolomorphicApproxOn.memClassA`,
  `holes_preimage_inter_closedBall_eq_empty`, `isLocallyHolomorphicApproxOn_of_holes_eq_empty`,
  `isLocallyHolomorphicApproxOn_union_of_holes_eq_empty`.
* `\label{prop:rsa-pole-carleman-witnesses}`: `isPoleCarlemanApproxSet_empty`,
  `isPoleCarlemanApproxSet_closedBall_zero_one_empty`,
  `not_isPoleCarlemanApproxSet_sphere_zero_one_empty`,
  `not_pole_carleman_approx_iff_onePoint_complex`,
  `not_pole_carleman_approx_iff_univ_complex`.
* `\label{thm:rsa-pole-carleman-iff}`: `pole_carleman_approx_iff`.
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold

universe u

namespace PaperLib.RiemannSurface

/-! ### Section 1: Relative Holes, Relative BEH Property, and Prescribed-Pole Carleman Sets -/

section Definitions

variable {X : Type*} [TopologicalSpace X]

/-- The **holes of `E` avoiding `P`**: points in `RiemannSurface.holes E` whose connected
component in `Eᶜ` is disjoint from `P`. -/
def holesAvoiding (E P : Set X) : Set X :=
  {x ∈ _root_.RiemannSurface.holes E | Disjoint (connectedComponentIn Eᶜ x) P}

/-- Definitional unfolding of `PaperLib.RiemannSurface.holesAvoiding`. -/
theorem holesAvoiding_def (E P : Set X) :
    holesAvoiding E P =
      {x ∈ _root_.RiemannSurface.holes E | Disjoint (connectedComponentIn Eᶜ x) P} := by
  rw [holesAvoiding]

/-- Membership characterization of `PaperLib.RiemannSurface.holesAvoiding`. -/
@[simp, grind =]
theorem mem_holesAvoiding_iff {E P : Set X} {x : X} :
    x ∈ holesAvoiding E P ↔
      x ∈ _root_.RiemannSurface.holes E ∧ Disjoint (connectedComponentIn Eᶜ x) P :=
  Iff.rfl

/-- `holesAvoiding E P` is a subset of `RiemannSurface.holes E`. -/
theorem holesAvoiding_subset_holes (E P : Set X) :
    holesAvoiding E P ⊆ _root_.RiemannSurface.holes E :=
  fun _ hx ↦ hx.1

/-- With no allowed poles (`P = ∅`), `holesAvoiding E ∅` coincides with `RiemannSurface.holes E`. -/
@[simp]
theorem holesAvoiding_empty_right (E : Set X) :
    holesAvoiding E ∅ = _root_.RiemannSurface.holes E := by
  ext x
  simp

/-- When poles are allowed anywhere off `E` (`P = Eᶜ`), there are no holes avoiding `P`. -/
@[simp]
theorem holesAvoiding_compl_right (E : Set X) :
    holesAvoiding E Eᶜ = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hxE : x ∈ Eᶜ := (_root_.RiemannSurface.mem_holes_iff.mp hx.1).1
  exact Set.disjoint_left.mp hx.2 (mem_connectedComponentIn hxE) hxE

/-- On a noncompact preconnected space, the empty set has no holes avoiding any `P`. -/
theorem holesAvoiding_empty_left [PreconnectedSpace X] (hX : ¬ CompactSpace X) (P : Set X) :
    holesAvoiding (∅ : Set X) P = ∅ :=
  subset_empty_iff.mp <| (holesAvoiding_subset_holes ∅ P).trans_eq
    (_root_.RiemannSurface.holes_empty_of_not_compactSpace hX)

/-- A closed set `E` has the **BEH property relative to `P`** if for every compact `K`, the union
of holes of `E ∪ K` disjoint from `P` has compact closure. -/
def HasBEHPropertyAvoiding (E P : Set X) : Prop :=
  IsClosed E ∧ ∀ K : Set X, IsCompact K → IsCompact (closure (holesAvoiding (E ∪ K) P))

/-- Definitional unfolding of `PaperLib.RiemannSurface.HasBEHPropertyAvoiding`. -/
theorem hasBEHPropertyAvoiding_def (E P : Set X) :
    HasBEHPropertyAvoiding E P ↔
      IsClosed E ∧ ∀ K : Set X, IsCompact K → IsCompact (closure (holesAvoiding (E ∪ K) P)) :=
  Iff.rfl

/-- Characterization of `PaperLib.RiemannSurface.HasBEHPropertyAvoiding`. -/
@[grind =]
theorem hasBEHPropertyAvoiding_iff {E P : Set X} :
    HasBEHPropertyAvoiding E P ↔
      IsClosed E ∧ ∀ K : Set X, IsCompact K → IsCompact (closure (holesAvoiding (E ∪ K) P)) :=
  Iff.rfl

/-- With no allowed poles (`P = ∅`), `HasBEHPropertyAvoiding E ∅` coincides with
`RiemannSurface.HasBEHProperty E`. -/
@[simp]
theorem hasBEHPropertyAvoiding_empty_right (E : Set X) :
    HasBEHPropertyAvoiding E ∅ ↔ _root_.RiemannSurface.HasBEHProperty E := by
  simp [hasBEHPropertyAvoiding_iff, _root_.RiemannSurface.hasBEHProperty_iff]

/-- When poles are allowed anywhere off `E` (`P = Eᶜ`), every closed set satisfies
`HasBEHPropertyAvoiding E Eᶜ`. -/
theorem hasBEHPropertyAvoiding_compl_right {E : Set X} (hE : IsClosed E) :
    HasBEHPropertyAvoiding E Eᶜ := by
  refine ⟨hE, fun K _ ↦ ?_⟩
  have hempty : holesAvoiding (E ∪ K) Eᶜ = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hxEK : x ∈ (E ∪ K)ᶜ := (_root_.RiemannSurface.mem_holes_iff.mp hx.1).1
    have hxEc : x ∈ Eᶜ := fun hxE ↦ hxEK (Or.inl hxE)
    exact Set.disjoint_left.mp hx.2 (mem_connectedComponentIn hxEK) hxEc
  simp [hempty]

/-- Every compact subset of a preconnected, locally connected, weakly locally compact Hausdorff
space satisfies `HasBEHPropertyAvoiding K P` for any `P`. -/
theorem hasBEHPropertyAvoiding_of_isCompact [T2Space X] [WeaklyLocallyCompactSpace X]
    [LocallyConnectedSpace X] [PreconnectedSpace X] {K : Set X} (hK : IsCompact K) (P : Set X) :
    HasBEHPropertyAvoiding K P := by
  have hbeh := _root_.RiemannSurface.hasBEHProperty_iff.mp
    (_root_.RiemannSurface.hasBEHProperty_of_isCompact hK)
  refine ⟨hK.isClosed, fun C hC ↦ ?_⟩
  exact (hbeh.2 C hC).of_isClosed_subset isClosed_closure
    (closure_mono (holesAvoiding_subset_holes (K ∪ C) P))

end Definitions

section ChartedDefinitions

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A function `f : X → ℂ` is **locally holomorphically approximable on `E`** if `f` is continuous
on `E` and every point `p ∈ E` admits a neighborhood `N ∈ 𝓝 p` on which `f|_{E ∩ N}` can be
uniformly approximated by functions holomorphic on open neighborhoods of `E ∩ N`. -/
def IsLocallyHolomorphicApproxOn (f : X → ℂ) (E : Set X) : Prop :=
  ContinuousOn f E ∧
    ∀ p ∈ E, ∃ N ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε →
      ∃ (U : Set X) (g : X → ℂ), IsOpen U ∧ E ∩ N ⊆ U ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U ∧ ∀ q ∈ E ∩ N, ‖g q - f q‖ < ε

/-- Definitional unfolding of `PaperLib.RiemannSurface.IsLocallyHolomorphicApproxOn`. -/
theorem isLocallyHolomorphicApproxOn_def (f : X → ℂ) (E : Set X) :
    IsLocallyHolomorphicApproxOn f E ↔
      ContinuousOn f E ∧
        ∀ p ∈ E, ∃ N ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε →
          ∃ (U : Set X) (g : X → ℂ), IsOpen U ∧ E ∩ N ⊆ U ∧
            MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U ∧ ∀ q ∈ E ∩ N, ‖g q - f q‖ < ε :=
  Iff.rfl

/-- Characterization of `PaperLib.RiemannSurface.IsLocallyHolomorphicApproxOn`. -/
@[grind =]
theorem isLocallyHolomorphicApproxOn_iff {f : X → ℂ} {E : Set X} :
    IsLocallyHolomorphicApproxOn f E ↔
      ContinuousOn f E ∧
        ∀ p ∈ E, ∃ N ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε →
          ∃ (U : Set X) (g : X → ℂ), IsOpen U ∧ E ∩ N ⊆ U ∧
            MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U ∧ ∀ q ∈ E ∩ N, ‖g q - f q‖ < ε :=
  Iff.rfl

/-- Every locally holomorphically approximable function on `E` is continuous on `E`. -/
theorem IsLocallyHolomorphicApproxOn.continuousOn {f : X → ℂ} {E : Set X}
    (hf : IsLocallyHolomorphicApproxOn f E) : ContinuousOn f E :=
  hf.1

/-- Every function holomorphic on an open neighborhood of `E` is locally holomorphically
approximable on `E`. -/
theorem isLocallyHolomorphicApproxOn_of_mdifferentiableOn {f : X → ℂ} {E U : Set X}
    (hU : IsOpen U) (hEU : E ⊆ U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
    IsLocallyHolomorphicApproxOn f E :=
  ⟨hf.continuousOn.mono hEU, fun _ hp ↦
    ⟨U, hU.mem_nhds (hEU hp), fun _ hε ↦ ⟨U, f, hU, inter_subset_right, hf, fun _ _ ↦ by
      simpa using hε⟩⟩⟩

/-- A closed subset `E` is a **prescribed-pole Carleman approximation set relative to `P`** if
every locally holomorphically approximable function `f` on `E` and every positive continuous error
function `ε` on `E` admit an open neighborhood `Ω ⊇ E` with `Ωᶜ ⊆ P` and a holomorphic function
`h` on `Ω` satisfying `‖h p - f p‖ < ε p` for all `p ∈ E`. -/
def IsPoleCarlemanApproxSet (E P : Set X) : Prop :=
  IsClosed E ∧
    ∀ f : X → ℂ, IsLocallyHolomorphicApproxOn f E →
      ∀ ε : X → ℝ, ContinuousOn ε E → (∀ p ∈ E, 0 < ε p) →
        ∃ (Ω : Set X) (h : X → ℂ), IsOpen Ω ∧ E ⊆ Ω ∧ Ωᶜ ⊆ P ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h Ω ∧ ∀ p ∈ E, ‖h p - f p‖ < ε p

/-- Definitional unfolding of `PaperLib.RiemannSurface.IsPoleCarlemanApproxSet`. -/
theorem isPoleCarlemanApproxSet_def (E P : Set X) :
    IsPoleCarlemanApproxSet E P ↔
      IsClosed E ∧
        ∀ f : X → ℂ, IsLocallyHolomorphicApproxOn f E →
          ∀ ε : X → ℝ, ContinuousOn ε E → (∀ p ∈ E, 0 < ε p) →
            ∃ (Ω : Set X) (h : X → ℂ), IsOpen Ω ∧ E ⊆ Ω ∧ Ωᶜ ⊆ P ∧
              MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h Ω ∧ ∀ p ∈ E, ‖h p - f p‖ < ε p :=
  Iff.rfl

/-- Characterization of `PaperLib.RiemannSurface.IsPoleCarlemanApproxSet`. -/
@[grind =]
theorem isPoleCarlemanApproxSet_iff {E P : Set X} :
    IsPoleCarlemanApproxSet E P ↔
      IsClosed E ∧
        ∀ f : X → ℂ, IsLocallyHolomorphicApproxOn f E →
          ∀ ε : X → ℝ, ContinuousOn ε E → (∀ p ∈ E, 0 < ε p) →
            ∃ (Ω : Set X) (h : X → ℂ), IsOpen Ω ∧ E ⊆ Ω ∧ Ωᶜ ⊆ P ∧
              MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h Ω ∧ ∀ p ∈ E, ‖h p - f p‖ < ε p :=
  Iff.rfl

/-- Every `IsPoleCarlemanApproxSet E P` is closed. -/
theorem IsPoleCarlemanApproxSet.isClosed {E P : Set X} (h : IsPoleCarlemanApproxSet E P) :
    IsClosed E :=
  h.1

end ChartedDefinitions

/-! ### Section 2: Local Mergelyan Bridges under Standard Lean Axioms -/

section LocalMergelyanBridges

/-- Every locally holomorphically approximable function `f` on `E` belongs to `A(E)`: holomorphy on
`interior E` follows from locally uniform convergence of holomorphic functions in coordinate discs.
-/
theorem IsLocallyHolomorphicApproxOn.memClassA
    {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {f : X → ℂ} {E : Set X} (hf : IsLocallyHolomorphicApproxOn f E) :
    _root_.RiemannSurface.MemClassA f E := by
  refine _root_.RiemannSurface.memClassA_iff.mpr ⟨hf.1, fun p hp ↦ ?_⟩
  obtain ⟨N, hN, happrox⟩ := hf.2 p (interior_subset hp)
  let e := chartAt ℂ p
  have hp_src : p ∈ e.source := mem_chart_source ℂ p
  have hS_nhds : interior E ∩ N ∩ e.source ∈ 𝓝 p :=
    inter_mem (inter_mem (isOpen_interior.mem_nhds hp) hN) (e.open_source.mem_nhds hp_src)
  have hpre_nhds : e.symm ⁻¹' (interior E ∩ N ∩ e.source) ∩ e.target ∈ 𝓝 (e p) := by
    have hcont : ContinuousAt e.symm (e p) :=
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hp_src)))
    have hmem : e.symm (e p) ∈ interior E ∩ N ∩ e.source := by
      rw [e.left_inv hp_src]
      exact ⟨⟨hp, mem_of_mem_nhds hN⟩, hp_src⟩
    exact inter_mem (hcont.preimage_mem_nhds (by rwa [e.left_inv hp_src]))
      (e.open_target.mem_nhds (e.map_source hp_src))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  have hex : ∀ n : ℕ, ∃ (U : Set X) (g : X → ℂ), IsOpen U ∧ E ∩ N ⊆ U ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U ∧ ∀ q ∈ E ∩ N, ‖g q - f q‖ < ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ happrox ((n : ℝ) + 1)⁻¹ (by positivity)
  choose U g hUo hEN_U hg_diff hg_close using hex
  let G : ℕ → ℂ → ℂ := fun n z ↦ g n (e.symm z)
  let F : ℂ → ℂ := fun z ↦ f (e.symm z)
  have hG_diff : ∀ n : ℕ, DifferentiableOn ℂ (G n) (ball (e p) r) := by
    intro n
    refine mdifferentiableOn_iff_differentiableOn.mp ?_
    have hball_tgt : ball (e p) r ⊆ e.target := fun z hz ↦ (hr_sub hz).2
    have hsymm_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm (ball (e p) r) :=
      (mdifferentiable_chart (I := 𝓘(ℂ)) p).2.mono hball_tgt
    have hmaps : MapsTo e.symm (ball (e p) r) (U n) := fun z hz ↦
      hEN_U n ⟨interior_subset (hr_sub hz).1.1.1, (hr_sub hz).1.1.2⟩
    exact (hg_diff n).comp hsymm_md hmaps
  have hUnif : TendstoUniformlyOn G F atTop (ball (e p) r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn z hz ↦ ?_⟩
    have hq : e.symm z ∈ E ∩ N := ⟨interior_subset (hr_sub hz).1.1.1, (hr_sub hz).1.1.2⟩
    have hlt : ‖g n (e.symm z) - f (e.symm z)‖ < ((n : ℝ) + 1)⁻¹ := hg_close n (e.symm z) hq
    have hmono : ((n : ℝ) + 1)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ := by
      gcongr
    have hinv : ((N₀ : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hN₀
    rw [dist_eq_norm, norm_sub_rev]
    exact hlt.trans_le hmono |>.trans hinv
  have hF_diff : DifferentiableOn ℂ F (ball (e p) r) :=
    hUnif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hG_diff) isOpen_ball
  have hF_at : DifferentiableAt ℂ F (e p) :=
    hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  have hF_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (e p) :=
    mdifferentiableAt_iff_differentiableAt.mpr hF_at
  have he_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e p :=
    (mdifferentiable_chart (I := 𝓘(ℂ)) p).1.mdifferentiableAt
      (e.open_source.mem_nhds hp_src)
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F ∘ e) p := hF_md.comp p he_md
  have heq : F ∘ e =ᶠ[𝓝 p] f := by
    filter_upwards [e.open_source.mem_nhds hp_src] with q hq
    simp [F, e.left_inv hq]
  exact (hcomp.congr_of_eventuallyEq heq.symm).mdifferentiableWithinAt

/-- Intersecting a hole-free closed subset `E` of a Hausdorff complex-charted space `X` with a
closed coordinate ball `closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target` yields a compact
planar set with no holes. -/
theorem holes_preimage_inter_closedBall_eq_empty
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {E : Set X} (hE : IsClosed E) (hE_holes : _root_.RiemannSurface.holes E = ∅)
    (p : X) {r : ℝ} (hr : closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target) :
    _root_.RiemannSurface.holes
      ((chartAt ℂ p).symm ⁻¹' E ∩ closedBall (chartAt ℂ p p) r) = ∅ := by
  let e := chartAt ℂ p
  let K : Set ℂ := e.symm ⁻¹' E ∩ closedBall (e p) r
  have hK_closed : IsClosed K := by
    have hcont : ContinuousOn e.symm (closedBall (e p) r) := e.continuousOn_symm.mono hr
    simpa [K, inter_comm] using
      hcont.preimage_isClosed_of_isClosed isClosed_closedBall hE
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  obtain ⟨hzK, hV_comp⟩ := _root_.RiemannSurface.mem_holes_iff.mp hz
  let V : Set ℂ := connectedComponentIn Kᶜ z
  have hVz : z ∈ V := mem_connectedComponentIn hzK
  have hV_sub_Kc : V ⊆ Kᶜ := connectedComponentIn_subset Kᶜ z
  have hV_open : IsOpen V := hK_closed.isOpen_compl.connectedComponentIn
  have hV_pre : IsPreconnected V := isPreconnected_connectedComponentIn
  have hV_sub_cb : V ⊆ closedBall (e p) r := by
    intro w hwV
    by_contra hw_out
    have hcb_holes : _root_.RiemannSurface.holes (closedBall (e p) r) = ∅ :=
      _root_.RiemannSurface.holes_eq_empty_of_isCompact_convex
        (isCompact_closedBall (e p) r) (convex_closedBall (e p) r)
    have hcc_sub : connectedComponentIn (closedBall (e p) r)ᶜ w ⊆ V := by
      have hw_cc : connectedComponentIn Kᶜ w = V := (connectedComponentIn_eq hwV).symm
      rw [← hw_cc]
      exact connectedComponentIn_mono w (compl_subset_compl.mpr inter_subset_right)
    have hmem_cb : w ∈ _root_.RiemannSurface.holes (closedBall (e p) r) :=
      _root_.RiemannSurface.mem_holes_iff.mpr ⟨hw_out,
        hV_comp.of_isClosed_subset isClosed_closure (closure_mono hcc_sub)⟩
    rw [hcb_holes] at hmem_cb
    exact hmem_cb
  have hclV_sub_cb : closure V ⊆ closedBall (e p) r :=
    isClosed_closedBall.closure_subset_iff.mpr hV_sub_cb
  have hclV_sub_tgt : closure V ⊆ e.target := hclV_sub_cb.trans hr
  let W : Set X := e.symm '' V
  have hW_eq_pre : W = e.source ∩ e ⁻¹' V := by
    ext q
    constructor
    · rintro ⟨w, hwV, rfl⟩
      have hwt : w ∈ e.target := hclV_sub_tgt (subset_closure hwV)
      exact ⟨e.map_target hwt, by simpa [e.right_inv hwt] using hwV⟩
    · rintro ⟨hq_src, hqV⟩
      exact ⟨e q, hqV, e.left_inv hq_src⟩
  have hW_open : IsOpen W := by
    rw [hW_eq_pre]
    exact e.continuousOn.isOpen_inter_preimage e.open_source hV_open
  have hW_sub_Ec : W ⊆ Eᶜ := by
    rintro _ ⟨w, hwV, rfl⟩ hmem
    exact hV_sub_Kc hwV ⟨hmem, hV_sub_cb hwV⟩
  have hWz : e.symm z ∈ W := ⟨z, hVz, rfl⟩
  have hW_pre : IsPreconnected W :=
    hV_pre.image e.symm (e.continuousOn_symm.mono (subset_closure.trans hclV_sub_tgt))
  have hclW_sub_img : closure W ⊆ e.symm '' closure V := by
    have hcomp_img : IsCompact (e.symm '' closure V) :=
      hV_comp.image_of_continuousOn (e.continuousOn_symm.mono hclV_sub_tgt)
    exact hcomp_img.isClosed.closure_subset_iff.mpr (image_mono subset_closure)
  have hclW_inter_Ec : closure W ∩ Eᶜ ⊆ W := by
    rintro q ⟨hq_cl, hq_Ec⟩
    obtain ⟨w, hw_clV, rfl⟩ := hclW_sub_img hq_cl
    have hw_Kc : w ∈ Kᶜ := fun hwK ↦ hq_Ec hwK.1
    have hV_cl : IsClosed {x : ↑Kᶜ | x.1 ∈ V} := by
      have hzKc : z ∈ Kᶜ := hzK
      have hcc_eq : {x : ↑Kᶜ | x.1 ∈ V} = connectedComponent (⟨z, hzKc⟩ : ↑Kᶜ) := by
        ext x
        simp [V, connectedComponentIn, hzKc, Subtype.val_injective.mem_set_image]
      rw [hcc_eq]
      exact isClosed_connectedComponent
    have hw_V : w ∈ V := by
      have hsub_cl : (⟨w, hw_Kc⟩ : ↑Kᶜ) ∈ closure {x : ↑Kᶜ | x.1 ∈ V} := by
        rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
        have himg : Subtype.val '' {x : ↑Kᶜ | x.1 ∈ V} = V := by
          ext u
          exact ⟨fun ⟨⟨_, _⟩, hv, rfl⟩ ↦ hv, fun hu ↦ ⟨⟨u, hV_sub_Kc hu⟩, hu, rfl⟩⟩
        simpa [himg] using hw_clV
      rw [hV_cl.closure_eq] at hsub_cl
      exact hsub_cl
    exact ⟨w, hw_V, rfl⟩
  have hW_eq_cc : W = connectedComponentIn Eᶜ (e.symm z) := by
    refine Subset.antisymm (hW_pre.subset_connectedComponentIn hWz hW_sub_Ec) ?_
    have hcc_sub : connectedComponentIn Eᶜ (e.symm z) ⊆ W ∪ (closure W)ᶜ := fun q hq ↦ by
      by_cases hcl : q ∈ closure W
      · exact Or.inl (hclW_inter_Ec ⟨hcl, connectedComponentIn_subset Eᶜ _ hq⟩)
      · exact Or.inr hcl
    have hne : (connectedComponentIn Eᶜ (e.symm z) ∩ W).Nonempty :=
      ⟨e.symm z, mem_connectedComponentIn (hW_sub_Ec hWz), hWz⟩
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hW_open isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcc_sub hne
  have hclW_comp : IsCompact (closure W) :=
    (hV_comp.image_of_continuousOn (e.continuousOn_symm.mono hclV_sub_tgt)).of_isClosed_subset
      isClosed_closure hclW_sub_img
  have hmem_holes : e.symm z ∈ _root_.RiemannSurface.holes E :=
    _root_.RiemannSurface.mem_holes_iff.mpr ⟨hW_sub_Ec hWz, by simpa [← hW_eq_cc] using hclW_comp⟩
  rw [hE_holes] at hmem_holes
  exact hmem_holes

/-- Local coordinate-ball Mergelyan approximation on a hole-free closed subset `E`: given any
`p ∈ E` and `r > 0` with `closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target`, every `f ∈ A(E)`
can be uniformly approximated on `E ∩ (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r` by
functions holomorphic on `(chartAt ℂ p).source`. -/
private lemma exists_holomorphic_approx_on_chart_closedBall
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {E : Set X} (hE : IsClosed E) (hE_holes : _root_.RiemannSurface.holes E = ∅)
    {f : X → ℂ} (hfc : ContinuousOn f E) (hfi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior E))
    (p : X) {r : ℝ} (hr : closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set X) (g : X → ℂ), IsOpen U ∧
      E ∩ (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r ⊆ U ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U ∧
      ∀ q ∈ E ∩ (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r, ‖g q - f q‖ < ε := by
  let e := chartAt ℂ p
  let K : Set ℂ := e.symm ⁻¹' E ∩ closedBall (e p) r
  have hK_closed : IsClosed K := by
    simpa [K, inter_comm] using
      (e.continuousOn_symm.mono hr).preimage_isClosed_of_isClosed isClosed_closedBall hE
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (e p) r).of_isClosed_subset hK_closed inter_subset_right
  have hK_holes : _root_.RiemannSurface.holes K = ∅ :=
    holes_preimage_inter_closedBall_eq_empty hE hE_holes p hr
  have hfK : _root_.RiemannSurface.MemClassA (f ∘ e.symm) K := by
    refine _root_.RiemannSurface.memClassA_iff.mpr ⟨?_, ?_⟩
    · exact hfc.comp (e.continuousOn_symm.mono (inter_subset_right.trans hr))
        (fun w hw ↦ hw.1)
    · have hmaps : MapsTo e.symm (interior K) (interior E) := by
        intro w hw
        have hopen_img : IsOpen (e.symm '' interior K) := by
          have heq : e.symm '' interior K = e.source ∩ e ⁻¹' interior K := by
            ext q
            constructor
            · rintro ⟨u, hu, rfl⟩
              have hut : u ∈ e.target := hr (interior_subset hu).2
              exact ⟨e.map_target hut, by simpa [e.right_inv hut] using hu⟩
            · rintro ⟨hq_src, hqK⟩
              exact ⟨e q, hqK, e.left_inv hq_src⟩
          rw [heq]
          exact e.continuousOn.isOpen_inter_preimage e.open_source isOpen_interior
        have hsub_E : e.symm '' interior K ⊆ E := by
          rintro _ ⟨u, hu, rfl⟩
          exact (interior_subset hu).1
        exact hopen_img.subset_interior_iff.mpr hsub_E ⟨w, hw, rfl⟩
      have hsymm_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm (interior K) :=
        (mdifferentiable_chart (I := 𝓘(ℂ)) p).2.mono
          (interior_subset.trans (inter_subset_right.trans hr))
      exact hfi.comp hsymm_md hmaps
  obtain ⟨F, hF_md, hF_close⟩ :=
    _root_.RiemannSurface.planar_mergelyan_approx hK_comp hK_holes hfK hε
  refine ⟨e.source, F ∘ e, e.open_source, ?_, ?_, ?_⟩
  · rintro q ⟨_, w, hw_cb, rfl⟩
    exact e.map_target (hr hw_cb)
  · exact (hF_md.mdifferentiableOn (s := Set.univ)).comp (mdifferentiable_chart (I := 𝓘(ℂ)) p).1
      (mapsTo_univ _ _)
  · rintro q ⟨hqE, w, hw_cb, rfl⟩
    have hwt : w ∈ e.target := hr hw_cb
    have hwK : w ∈ K := ⟨hqE, hw_cb⟩
    simpa [e, Function.comp_apply, e.right_inv hwt] using hF_close w hwK

/-- **Local Mergelyan on hole-free closed sets**: on a Hausdorff complex 1-manifold `X`, every
`f ∈ A(E)` on a closed subset `E` with `RiemannSurface.holes E = ∅` is locally holomorphically
approximable on `E`. -/
theorem isLocallyHolomorphicApproxOn_of_holes_eq_empty
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {E : Set X} (hE : IsClosed E) (hE_holes : _root_.RiemannSurface.holes E = ∅)
    {f : X → ℂ} (hf : _root_.RiemannSurface.MemClassA f E) :
    IsLocallyHolomorphicApproxOn f E := by
  obtain ⟨hfc, hfi⟩ := _root_.RiemannSurface.memClassA_iff.mp hf
  refine ⟨hfc, fun p _ ↦ ?_⟩
  let e := chartAt ℂ p
  have hp_tgt : e p ∈ e.target := e.map_source (mem_chart_source ℂ p)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hp_tgt)
  have hcb_sub : closedBall (e p) (r / 2) ⊆ e.target :=
    (closedBall_subset_ball (by linarith)).trans hr_sub
  refine ⟨e.symm '' closedBall (e p) (r / 2), ?_, fun ε hε ↦
    exists_holomorphic_approx_on_chart_closedBall hE hE_holes hfc hfi p hcb_sub hε⟩
  have hmem_nhds : e.source ∩ e ⁻¹' closedBall (e p) (r / 2) ∈ 𝓝 p := by
    have hcont : ContinuousAt e p :=
      e.continuousOn.continuousAt (e.open_source.mem_nhds (mem_chart_source ℂ p))
    exact inter_mem (e.open_source.mem_nhds (mem_chart_source ℂ p))
      (hcont.preimage_mem_nhds (closedBall_mem_nhds (e p) (half_pos hr_pos)))
  have heq : e.symm '' closedBall (e p) (r / 2) = e.source ∩ e ⁻¹' closedBall (e p) (r / 2) := by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e.map_target (hcb_sub hw), by simpa [e.right_inv (hcb_sub hw)] using hw⟩
    · rintro ⟨hq_src, hq_cb⟩
      exact ⟨e q, hq_cb, e.left_inv hq_src⟩
  rw [heq]
  exact hmem_nhds

/-- **Local Mergelyan on Bishop pairs `L ∪ H`**: on a Hausdorff complex 1-manifold `X`, if `L` is
closed with `RiemannSurface.holes L = ∅`, `H` is closed, `U₀` is an open neighborhood of `H`, and
`f` is continuous on `L ∪ H`, holomorphic on `interior L`, and holomorphic on `U₀`, then `f` is
locally holomorphically approximable on `L ∪ H`. -/
theorem isLocallyHolomorphicApproxOn_union_of_holes_eq_empty
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {L H U₀ : Set X} (hL : IsClosed L) (hL_holes : _root_.RiemannSurface.holes L = ∅)
    (hH : IsClosed H) (hU₀ : IsOpen U₀) (hHU₀ : H ⊆ U₀)
    {f : X → ℂ} (hfc : ContinuousOn f (L ∪ H))
    (hfi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior L))
    (hfU₀ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U₀) :
    IsLocallyHolomorphicApproxOn f (L ∪ H) := by
  refine ⟨hfc, fun p hp ↦ ?_⟩
  by_cases hpU : p ∈ U₀
  · refine ⟨U₀, hU₀.mem_nhds hpU, fun ε hε ↦ ⟨U₀, f, hU₀, inter_subset_right, hfU₀, fun _ _ ↦ ?_⟩⟩
    simpa using hε
  · have hpH : p ∉ H := fun h ↦ hpU (hHU₀ h)
    let e := chartAt ℂ p
    have hp_src : p ∈ e.source := mem_chart_source ℂ p
    have hpre_nhds : e.symm ⁻¹' Hᶜ ∩ e.target ∈ 𝓝 (e p) := by
      have hcont : ContinuousAt e.symm (e p) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hp_src))
      exact inter_mem (hcont.preimage_mem_nhds (by
        rw [e.left_inv hp_src]
        exact hH.isOpen_compl.mem_nhds hpH))
        (e.open_target.mem_nhds (e.map_source hp_src))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
    have hcb_sub_ball : closedBall (e p) (r / 2) ⊆ ball (e p) r :=
      closedBall_subset_ball (by linarith)
    have hcb_tgt : closedBall (e p) (r / 2) ⊆ e.target := fun w hw ↦ (hr_sub (hcb_sub_ball hw)).2
    have hcb_disjH : e.symm '' closedBall (e p) (r / 2) ⊆ Hᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hr_sub (hcb_sub_ball hw)).1
    have hinter_eq :
        (L ∪ H) ∩ e.symm '' closedBall (e p) (r / 2) =
          L ∩ e.symm '' closedBall (e p) (r / 2) := by
      ext q
      constructor
      · rintro ⟨hqL | hqH, hqN⟩
        · exact ⟨hqL, hqN⟩
        · exact absurd hqH (hcb_disjH hqN)
      · rintro ⟨hqL, hqN⟩
        exact ⟨Or.inl hqL, hqN⟩
    have hN_nhds : e.symm '' closedBall (e p) (r / 2) ∈ 𝓝 p := by
      have hcont : ContinuousAt e p := e.continuousOn.continuousAt (e.open_source.mem_nhds hp_src)
      have heq : e.symm '' closedBall (e p) (r / 2) =
          e.source ∩ e ⁻¹' closedBall (e p) (r / 2) := by
        ext q
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨e.map_target (hcb_tgt hw), by simpa [e.right_inv (hcb_tgt hw)] using hw⟩
        · rintro ⟨hq_src, hq_cb⟩
          exact ⟨e q, hq_cb, e.left_inv hq_src⟩
      rw [heq]
      exact inter_mem (e.open_source.mem_nhds hp_src)
        (hcont.preimage_mem_nhds (closedBall_mem_nhds (e p) (half_pos hr_pos)))
    refine ⟨e.symm '' closedBall (e p) (r / 2), hN_nhds, fun ε hε ↦ ?_⟩
    rw [hinter_eq]
    exact exists_holomorphic_approx_on_chart_closedBall hL hL_holes
      (hfc.mono subset_union_left) hfi p hcb_tgt hε

end LocalMergelyanBridges

/-! ### Section 3: Unconditional Base Cases and Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- **Unconditional base case (`E = ∅`)**: on any complex-charted space `X`, the empty set is a
prescribed-pole Carleman approximation set relative to any `P : Set X`. -/
theorem isPoleCarlemanApproxSet_empty
    {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] (P : Set X) :
    IsPoleCarlemanApproxSet (∅ : Set X) P := by
  refine ⟨isClosed_empty, fun _ _ _ _ _ ↦ ⟨Set.univ, fun _ ↦ 0, isOpen_univ, empty_subset _, ?_,
    (mdifferentiable_const (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (c := (0 : ℂ))).mdifferentiableOn,
    fun _ hp ↦ hp.elim⟩⟩
  simp

/-- **Unconditional planar base case (`E = closedBall 0 1`, `P = ∅`)**: on `ℂ`, the closed unit
disc is a prescribed-pole Carleman approximation set with no poles (`P = ∅`) under standard Lean
axioms via planar Mergelyan approximation. -/
theorem isPoleCarlemanApproxSet_closedBall_zero_one_empty :
    IsPoleCarlemanApproxSet (closedBall (0 : ℂ) 1) ∅ := by
  have hcomp : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hne : (closedBall (0 : ℂ) 1).Nonempty := ⟨0, by simp⟩
  have hholes : _root_.RiemannSurface.holes (closedBall (0 : ℂ) 1) = ∅ :=
    _root_.RiemannSurface.holes_eq_empty_of_isCompact_convex hcomp (convex_closedBall 0 1)
  refine ⟨isClosed_closedBall, fun f hf ε hεc hεpos ↦ ?_⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn hne hεc
  obtain ⟨F, hF_md, hF_close⟩ :=
    _root_.RiemannSurface.planar_mergelyan_approx hcomp hholes hf.memClassA (hεpos z₀ hz₀)
  refine ⟨Set.univ, F, isOpen_univ, subset_univ _, by simp, hF_md.mdifferentiableOn,
    fun z hz ↦ (hF_close z hz).trans_le (hmin hz)⟩

/-- **Sharpness of `holesAvoiding E P = ∅`**: on `ℂ`, the unit circle `sphere 0 1` with `P = ∅`
has nonempty `holesAvoiding (sphere 0 1) ∅` and fails `IsPoleCarlemanApproxSet (sphere 0 1) ∅`
under standard Lean axioms. -/
theorem not_isPoleCarlemanApproxSet_sphere_zero_one_empty :
    (holesAvoiding (sphere (0 : ℂ) 1) ∅).Nonempty ∧
      ¬ IsPoleCarlemanApproxSet (sphere (0 : ℂ) 1) ∅ := by
  refine ⟨by simpa using _root_.RiemannSurface.holes_sphere_zero_one_nonempty, fun hcar ↦ ?_⟩
  have hf_loc : IsLocallyHolomorphicApproxOn (fun z : ℂ ↦ z⁻¹) (sphere (0 : ℂ) 1) := by
    refine isLocallyHolomorphicApproxOn_of_mdifferentiableOn (U := ({0}ᶜ : Set ℂ))
      isClosed_singleton.isOpen_compl
      (fun z hz ↦ by simp only [mem_compl_iff, mem_singleton_iff]; rintro rfl; simp at hz) ?_
    refine mdifferentiableOn_iff_differentiableOn.mpr fun z hz ↦
      (differentiableAt_inv hz).differentiableWithinAt
  obtain ⟨Ω, h, _, _, hΩc, hmd, hclose⟩ :=
    hcar.2 (fun z : ℂ ↦ z⁻¹) hf_loc (fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_lt_one)
  have hΩ_univ : Ω = Set.univ := by
    rw [← compl_empty_iff]
    exact subset_empty_iff.mp hΩc
  rw [hΩ_univ, mdifferentiableOn_univ] at hmd
  exact _root_.RiemannSurface.not_exists_mdifferentiable_norm_sub_inv_lt_one_sphere
    ⟨h, hmd, hclose⟩

/-- **Sharpness of `hOpen : ¬ CompactSpace X`**: on the compact Riemann sphere `OnePoint ℂ`, the
biconditional of `pole_carleman_approx_iff` fails at `E = ∅`, `P = ∅`, since
`IsPoleCarlemanApproxSet ∅ ∅` holds while `holesAvoiding ∅ ∅ = Set.univ ≠ ∅`. -/
theorem not_pole_carleman_approx_iff_onePoint_complex :
    IsPoleCarlemanApproxSet (∅ : Set (OnePoint ℂ)) ∅ ∧
      holesAvoiding (∅ : Set (OnePoint ℂ)) ∅ ≠ ∅ := by
  refine ⟨isPoleCarlemanApproxSet_empty ∅, fun h ↦ ?_⟩
  have hmem : (OnePoint.infty : OnePoint ℂ) ∈ holesAvoiding (∅ : Set (OnePoint ℂ)) ∅ := by
    refine ⟨_root_.RiemannSurface.mem_holes_iff.mpr ⟨by simp, ?_⟩, disjoint_empty _⟩
    exact isClosed_closure.isCompact
  rw [h] at hmem
  exact hmem

/-- **Sharpness of `hProper : E ≠ Set.univ`**: on `ℂ`, the biconditional of
`pole_carleman_approx_iff` fails at `E = Set.univ`, `P = ∅`, since
`IsPoleCarlemanApproxSet Set.univ ∅` holds while `RiemannSurface.HasConditionG Set.univ` fails. -/
theorem not_pole_carleman_approx_iff_univ_complex :
    IsPoleCarlemanApproxSet (Set.univ : Set ℂ) ∅ ∧
      ¬ _root_.RiemannSurface.HasConditionG (Set.univ : Set ℂ) := by
  refine ⟨⟨isClosed_univ, fun f hf _ _ hεpos ↦ ?_⟩, fun hG ↦ ?_⟩
  · have hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Set.univ := by
      simpa [interior_univ] using (_root_.RiemannSurface.memClassA_iff.mp hf.memClassA).2
    exact ⟨Set.univ, f, isOpen_univ, subset_rfl, by simp, hmd, fun z hz ↦ by
      simpa using hεpos z hz⟩
  · obtain ⟨Q, hQ_comp, _, hQ_prop⟩ :=
      (_root_.RiemannSurface.hasConditionG_iff.mp hG).2 {0} isCompact_singleton
    obtain ⟨R, hR⟩ := hQ_comp.isBounded.subset_closedBall (0 : ℂ)
    let w : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
    have hw_notQ : w ∉ Q := fun hwQ ↦ by
      have hdist : dist w 0 ≤ R := hR hwQ
      have hpos : 0 ≤ max R 0 + 1 := by positivity
      have hnorm : dist w 0 = max R 0 + 1 := by
        rw [dist_eq_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      rw [hnorm] at hdist
      have : R ≤ max R 0 := le_max_left R 0
      linarith
    have hcc : connectedComponentIn (interior (Set.univ : Set ℂ)) 0 = Set.univ := by
      rw [interior_univ, connectedComponentIn_univ]
      exact PreconnectedSpace.connectedComponent_eq_univ 0
    exact hQ_prop 0 (by simp)
      ⟨⟨0, by rw [hcc]; exact ⟨trivial, rfl⟩⟩, ⟨w, by rw [hcc]; exact ⟨trivial, hw_notQ⟩⟩⟩

end BaseCasesAndSharpness

/-! ### Section 4: Canonical Unified Prescribed-Pole Carleman Megatheorem -/

section Megatheorem

/-- **Scheinberg–Gauthier–Boivin Localized Carleman Approximation Theorem with Prescribed Poles**
(E. Bishop, *Subalgebras of functions on a Riemann surface*, *Pacific J. Math.* **8** (1958),
no. 1, 29–50, Theorems 5–6, `doi:10.2140/pjm.1958.8.29`; S. Scheinberg, *Uniform approximation by
functions analytic on a Riemann surface*, *Ann. of Math.* (2) **108** (1978), no. 2, 257–298,
`doi:10.2307/1971167`; S. Scheinberg, *Uniform approximation by meromorphic functions having
prescribed poles*, *Math. Ann.* **243** (1979), no. 1, 83–93, `doi:10.1007/BF01420209`; A. Boivin,
*Carleman approximation on Riemann surfaces*, *Math. Ann.* **275** (1986), no. 1, 57–70,
Theorems 1–2, `doi:10.1007/BF01458583`): on an open (connected, noncompact, Hausdorff,
second-countable) Riemann surface `X`, given a proper closed subset `E ≠ Set.univ` and a prescribed
pole set `P ⊆ Eᶜ`, every locally holomorphically approximable function on `E` admits Carleman
approximation by functions holomorphic on open neighborhoods `Ω ⊇ E` with `Ωᶜ ⊆ P` if and only if
`E` has no holes avoiding `P`, satisfies the BEH property relative to `P`, and satisfies
Gauthier's condition `(G)`. -/
megatheorem pole_carleman_approx_iff
    {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (hOpen : ¬ CompactSpace X)
    {E P : Set X} (hE : IsClosed E) (hProper : E ≠ Set.univ) (hP : P ⊆ Eᶜ) :
    IsPoleCarlemanApproxSet E P ↔
      holesAvoiding E P = ∅ ∧ HasBEHPropertyAvoiding E P ∧ _root_.RiemannSurface.HasConditionG E

end Megatheorem

end PaperLib.RiemannSurface
