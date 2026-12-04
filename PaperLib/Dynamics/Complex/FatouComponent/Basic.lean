/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.FatouJulia

/-!
# Fatou Components, Periodic Classification, and Wandering Domains

This module defines the Fatou components of a complex self-map $f : \mathbb{C} \to \mathbb{C}$ as
connected components of its Fatou set $\mathcal{F}(f)$, classifies them into pre-periodic Fatou
components, periodic Fatou components, and wandering domains, establishes general invariance and
separation criteria for entire functions, and provides non-vacuity and sharpness witnesses on the
squaring map $z \mapsto z^2$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Dynamics.IsPlanarFatouComponent`: predicate asserting that $U \subseteq \mathbb{C}$ is the
  connected component in $\mathcal{F}(f)$ of some point $z \in \mathcal{F}(f)$.
- `Dynamics.IsPreperiodicPlanarFatouComponent`: predicate asserting that a planar Fatou component
  $U$ admits $m < n$ and a planar Fatou component $V$ with $f^{[n]}(U) \subseteq V$ and
  $f^{[m]}(U) \subseteq V$.
- `Dynamics.IsPeriodicPlanarFatouComponent`: predicate asserting that a planar Fatou component $U$
  satisfies $f^{[p]}(U) \subseteq U$ for some $p \ge 1$.
- `Dynamics.IsWanderingDomain`: predicate asserting that a planar Fatou component $U$ is not
  pre-periodic.

## Main results

- `Dynamics.isPlanarFatouComponent_def`, `Dynamics.isPlanarFatouComponent_iff`,
  `Dynamics.IsPlanarFatouComponent.nonempty`, `Dynamics.IsPlanarFatouComponent.subset_fatouSet`,
  `Dynamics.IsPlanarFatouComponent.isOpen`, `Dynamics.IsPlanarFatouComponent.isConnected`,
  `Dynamics.IsPlanarFatouComponent.eq_of_not_disjoint`,
  `Dynamics.IsPlanarFatouComponent.eq_connectedComponentIn_of_mem`,
  `Dynamics.isPlanarFatouComponent_connectedComponentIn`: topological structure and partition
  properties of planar Fatou components.
- `Dynamics.isPreperiodicPlanarFatouComponent_def`,
  `Dynamics.isPreperiodicPlanarFatouComponent_iff`,
  `Dynamics.isPeriodicPlanarFatouComponent_def`, `Dynamics.isPeriodicPlanarFatouComponent_iff`,
  `Dynamics.IsPeriodicPlanarFatouComponent.isPreperiodicPlanarFatouComponent`,
  `Dynamics.isWanderingDomain_def`, `Dynamics.isWanderingDomain_iff`,
  `Dynamics.IsWanderingDomain.isPlanarFatouComponent`,
  `Dynamics.IsWanderingDomain.not_isPreperiodicPlanarFatouComponent`,
  `Dynamics.IsWanderingDomain.not_isPeriodicPlanarFatouComponent`: equational characterizations
  and logical implications among periodic, pre-periodic, and wandering components.
- `Dynamics.IsPlanarFatouComponent.mapsTo_connectedComponentIn_iterate`,
  `Dynamics.isPeriodicPlanarFatouComponent_of_mapsTo_subset`,
  `Dynamics.disjoint_planarFatouComponent_of_cobounded_and_bdd`,
  `Dynamics.isConnected_subset_Ioo_re_of_disjoint_vertical`,
  `Dynamics.isWanderingDomain_of_orbit_in_disjoint_strips`: dynamical invariance of Fatou
  components under iterates of nonconstant entire maps, periodicity from self-mapping subsets,
  separation of escaping and bounded orbits, vertical-strip trapping, and wandering-domain
  certification via pairwise disjoint vertical strips.
- `Dynamics.isPlanarFatouComponent_ball_sq`, `Dynamics.isPeriodicPlanarFatouComponent_ball_sq`,
  `Dynamics.not_isWanderingDomain_ball_sq`: non-vacuity and sharpness witnesses for the open unit
  disk under $z \mapsto z^2$.

## References

- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160,
  Princeton University Press, 2006, §§4–5, Theorem 5.1, Theorem 5.2, ISBN 978-0-691-12488-9.
- A. F. Beardon, *Iteration of Rational Functions: Complex Analytic Dynamical Systems*, Graduate
  Texts in Mathematics 132, Springer-Verlag, New York, 1991, Chapters 5 & 9,
  ISBN 978-0-387-97589-4.
- L. Carleson and T. W. Gamelin, *Complex Dynamics*, Universitext: Tracts in Mathematics,
  Springer-Verlag, New York, 1993, Chapters III–IV, ISBN 978-0-387-97942-7.

## Tags

Fatou component, wandering domain, periodic component, pre-periodic component, complex dynamics
-/

public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### Fatou Components and Dynamical Classification -/

section Definitions

/-- A subset $U \subseteq \mathbb{C}$ is a *planar Fatou component* of $f : \mathbb{C} \to
\mathbb{C}$ if $U$ is the connected component in $\mathcal{F}(f)$ of some point $z \in
\mathcal{F}(f)$. -/
@[expose] def IsPlanarFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z

/-- Definitional unfolding of `Dynamics.IsPlanarFatouComponent`. -/
theorem isPlanarFatouComponent_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsPlanarFatouComponent f U = (∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z) := rfl

/-- Unfolding characterization of `Dynamics.IsPlanarFatouComponent`. -/
@[simp, grind =]
theorem isPlanarFatouComponent_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsPlanarFatouComponent f U ↔ ∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z :=
  Iff.rfl

/-- Every planar Fatou component is nonempty. -/
theorem IsPlanarFatouComponent.nonempty {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPlanarFatouComponent f U) : U.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨z, mem_connectedComponentIn hz⟩

/-- Every planar Fatou component is contained in the Fatou set $\mathcal{F}(f)$. -/
theorem IsPlanarFatouComponent.subset_fatouSet {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPlanarFatouComponent f U) : U ⊆ fatouSet f := by
  obtain ⟨z, _, rfl⟩ := hU
  exact connectedComponentIn_subset (fatouSet f) z

/-- Every planar Fatou component is open in $\mathbb{C}$. -/
theorem IsPlanarFatouComponent.isOpen {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPlanarFatouComponent f U) : IsOpen U := by
  obtain ⟨z, _, rfl⟩ := hU
  exact (isOpen_fatouSet f).connectedComponentIn

/-- Every planar Fatou component is connected. -/
theorem IsPlanarFatouComponent.isConnected {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPlanarFatouComponent f U) : IsConnected U := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact isConnected_connectedComponentIn_iff.mpr hz

/-- Two planar Fatou components of $f$ that are not disjoint must be identical. -/
theorem IsPlanarFatouComponent.eq_of_not_disjoint {f : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsPlanarFatouComponent f U) (hV : IsPlanarFatouComponent f V) (hnd : ¬ Disjoint U V) :
    U = V := by
  obtain ⟨z, _, rfl⟩ := hU
  obtain ⟨w, _, rfl⟩ := hV
  obtain ⟨x, hxU, hxV⟩ := Set.not_disjoint_iff.mp hnd
  exact (connectedComponentIn_eq hxU).trans (connectedComponentIn_eq hxV).symm

/-- Any point $z \in U$ of a planar Fatou component $U$ of $f$ determines $U$ as its connected
component in $\mathcal{F}(f)$. -/
theorem IsPlanarFatouComponent.eq_connectedComponentIn_of_mem {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPlanarFatouComponent f U) {z : ℂ} (hz : z ∈ U) :
    U = connectedComponentIn (fatouSet f) z := by
  obtain ⟨w, _, rfl⟩ := hU
  exact connectedComponentIn_eq hz

/-- The connected component in $\mathcal{F}(f)$ of any point $z \in \mathcal{F}(f)$ is a planar
Fatou component of $f$. -/
theorem isPlanarFatouComponent_connectedComponentIn {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ fatouSet f) :
    IsPlanarFatouComponent f (connectedComponentIn (fatouSet f) z) :=
  ⟨z, hz, rfl⟩

/-- A planar Fatou component $U$ of $f : \mathbb{C} \to \mathbb{C}$ is *pre-periodic* if there
exist integers $m < n$ and a planar Fatou component $V$ of $f$ such that $f^{[n]}(U) \subseteq V$
and $f^{[m]}(U) \subseteq V$. -/
@[expose] def IsPreperiodicPlanarFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsPlanarFatouComponent f U ∧ ∃ n m : ℕ, m < n ∧ ∃ V : Set ℂ,
    IsPlanarFatouComponent f V ∧ MapsTo (f^[n]) U V ∧ MapsTo (f^[m]) U V

/-- Definitional unfolding of `Dynamics.IsPreperiodicPlanarFatouComponent`. -/
theorem isPreperiodicPlanarFatouComponent_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsPreperiodicPlanarFatouComponent f U =
      (IsPlanarFatouComponent f U ∧ ∃ n m : ℕ, m < n ∧ ∃ V : Set ℂ,
        IsPlanarFatouComponent f V ∧ MapsTo (f^[n]) U V ∧ MapsTo (f^[m]) U V) := rfl

/-- Unfolding characterization of `Dynamics.IsPreperiodicPlanarFatouComponent`. -/
@[simp, grind =]
theorem isPreperiodicPlanarFatouComponent_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsPreperiodicPlanarFatouComponent f U ↔
      IsPlanarFatouComponent f U ∧ ∃ n m : ℕ, m < n ∧ ∃ V : Set ℂ,
        IsPlanarFatouComponent f V ∧ MapsTo (f^[n]) U V ∧ MapsTo (f^[m]) U V := Iff.rfl

/-- A planar Fatou component $U$ of $f : \mathbb{C} \to \mathbb{C}$ is *periodic* if there exists
an integer $p \ge 1$ such that $f^{[p]}(U) \subseteq U$. -/
@[expose] def IsPeriodicPlanarFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsPlanarFatouComponent f U ∧ ∃ p : ℕ, 0 < p ∧ MapsTo (f^[p]) U U

/-- Definitional unfolding of `Dynamics.IsPeriodicPlanarFatouComponent`. -/
theorem isPeriodicPlanarFatouComponent_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsPeriodicPlanarFatouComponent f U =
      (IsPlanarFatouComponent f U ∧ ∃ p : ℕ, 0 < p ∧ MapsTo (f^[p]) U U) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsPeriodicPlanarFatouComponent`. -/
@[simp, grind =]
theorem isPeriodicPlanarFatouComponent_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsPeriodicPlanarFatouComponent f U ↔
      IsPlanarFatouComponent f U ∧ ∃ p : ℕ, 0 < p ∧ MapsTo (f^[p]) U U :=
  Iff.rfl

/-- Every periodic planar Fatou component is pre-periodic (taking $n = p$, $m = 0$, and
$V = U$). -/
theorem IsPeriodicPlanarFatouComponent.isPreperiodicPlanarFatouComponent {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPeriodicPlanarFatouComponent f U) : IsPreperiodicPlanarFatouComponent f U :=
  ⟨hU.1, let ⟨p, hp, hmaps⟩ := hU.2; ⟨p, 0, hp, U, hU.1, hmaps, mapsTo_id U⟩⟩

/-- A planar Fatou component $U$ of $f : \mathbb{C} \to \mathbb{C}$ is a *wandering domain* if it
is not pre-periodic. -/
@[expose] def IsWanderingDomain (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsPlanarFatouComponent f U ∧ ¬ IsPreperiodicPlanarFatouComponent f U

/-- Definitional unfolding of `Dynamics.IsWanderingDomain`. -/
theorem isWanderingDomain_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsWanderingDomain f U =
      (IsPlanarFatouComponent f U ∧ ¬ IsPreperiodicPlanarFatouComponent f U) := rfl

/-- Unfolding characterization of `Dynamics.IsWanderingDomain`. -/
@[simp, grind =]
theorem isWanderingDomain_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsWanderingDomain f U ↔
      IsPlanarFatouComponent f U ∧ ¬ IsPreperiodicPlanarFatouComponent f U := Iff.rfl

/-- Every wandering domain is a planar Fatou component. -/
theorem IsWanderingDomain.isPlanarFatouComponent {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsWanderingDomain f U) : IsPlanarFatouComponent f U := hU.1

/-- No wandering domain is a pre-periodic planar Fatou component. -/
theorem IsWanderingDomain.not_isPreperiodicPlanarFatouComponent {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsWanderingDomain f U) : ¬ IsPreperiodicPlanarFatouComponent f U := hU.2

/-- No wandering domain is a periodic planar Fatou component. -/
theorem IsWanderingDomain.not_isPeriodicPlanarFatouComponent {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsWanderingDomain f U) : ¬ IsPeriodicPlanarFatouComponent f U :=
  fun hper ↦ hU.2 hper.isPreperiodicPlanarFatouComponent

end Definitions

/-! ### Dynamical Invariance, Orbit Separation, and Wandering Domain Criteria -/

section DynamicalCriteria

/-- **Forward mapping of planar Fatou components under iterates**: if $f : \mathbb{C} \to
\mathbb{C}$ is entire and nonconstant, $U$ is a planar Fatou component of $f$, $n \in \mathbb{N}$,
and $z_0 \in U$, then $f^{[n]}$ maps $U$ into the connected component of $f^{[n]}(z_0)$ in
$\mathcal{F}(f)$, which is itself a planar Fatou component of $f$. -/
theorem IsPlanarFatouComponent.mapsTo_connectedComponentIn_iterate {f : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : IsPlanarFatouComponent f U) (n : ℕ) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    MapsTo (f^[n]) U (connectedComponentIn (fatouSet f) (f^[n] z₀)) ∧
      IsPlanarFatouComponent f (connectedComponentIn (fatouSet f) (f^[n] z₀)) := by
  have hz₀F : z₀ ∈ fatouSet f := hU.subset_fatouSet hz₀
  have hmapsF : MapsTo (f^[n]) (fatouSet f) (fatouSet f) :=
    (mapsTo_fatouSet_of_nonconstant hf hnc).iterate n
  have hfnz₀F : f^[n] z₀ ∈ fatouSet f := hmapsF hz₀F
  refine ⟨?_, isPlanarFatouComponent_connectedComponentIn hfnz₀F⟩
  have hcomp := (hf.iterate n).continuous.continuousOn.mapsTo_connectedComponentIn hz₀F
  rw [← hU.eq_connectedComponentIn_of_mem hz₀] at hcomp
  refine hcomp.mono_right (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (mem_image_of_mem _ hz₀F)) ?_)
  exact (connectedComponentIn_subset _ _).trans (mapsTo_iff_image_subset.mp hmapsF)

/-- **Periodicity from a self-mapped nonempty subset**: if $f : \mathbb{C} \to \mathbb{C}$ is
entire and nonconstant, $U$ is a planar Fatou component of $f$, and $f^{[p]}$ maps a nonempty
subset $D \subseteq U$ into $U$ for some $p \ge 1$, then $U$ is a periodic planar Fatou component
of $f$. -/
theorem isPeriodicPlanarFatouComponent_of_mapsTo_subset {f : ℂ → ℂ} {U D : Set ℂ}
    (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : IsPlanarFatouComponent f U) (hDU : D ⊆ U) (hDne : D.Nonempty)
    {p : ℕ} (hp : 0 < p) (hmaps : MapsTo (f^[p]) D U) :
    IsPeriodicPlanarFatouComponent f U := by
  obtain ⟨z₀, hz₀D⟩ := hDne
  obtain ⟨hmapsU, -⟩ := hU.mapsTo_connectedComponentIn_iterate hf hnc p (hDU hz₀D)
  rw [← hU.eq_connectedComponentIn_of_mem (hmaps hz₀D)] at hmapsU
  exact ⟨hU, p, hp, hmapsU⟩

private lemma not_tendstoLocallyUniformlyOn_of_unbounded_near {g : ℕ → ℂ → ℂ} {V : Set ℂ}
    {x : ℂ} {r₀ : ℝ} (hVo : IsOpen V) (hxV : x ∈ V)
    (hunb : ∀ k : ℕ, ∃ y ∈ ball x (r₀ / ((k : ℝ) + 1)), (k : ℝ) < ‖g k y‖)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {h : ℂ → ℂ} (hh_cont : ContinuousOn h V)
    (hh_conv : TendstoLocallyUniformlyOn (fun j ↦ g (ψ j)) h atTop V) : False := by
  choose y_seq hy_mem hy_gt using hunb
  obtain ⟨δ, hδ, hδV⟩ :=
    isCompact_singleton.exists_cthickening_subset_open hVo (singleton_subset_iff.mpr hxV)
  have hsub : closedBall x δ ⊆ V :=
    (closedBall_subset_cthickening (mem_singleton x) δ).trans hδV
  have hK : IsCompact (closedBall x δ) := isCompact_closedBall x δ
  obtain ⟨Ch, hCh⟩ := (hK.image_of_continuousOn
    (continuous_norm.comp_continuousOn (hh_cont.mono hsub))).bddAbove
  have hunif : TendstoUniformlyOn (fun j ↦ g (ψ j)) h atTop (closedBall x δ) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hVo).mp hh_conv (closedBall x δ) hsub hK
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one)
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (max (r₀ / δ) (max Ch 0 + 1))
  let j : ℕ := max J₀ J₁
  have hj_gt : max (r₀ / δ) (max Ch 0 + 1) < (ψ j : ℝ) :=
    hJ₁.trans_le (Nat.cast_le.mpr ((le_max_right J₀ J₁).trans (hψ.id_le j)))
  have hrad : r₀ / ((ψ j : ℝ) + 1) ≤ δ := by
    have hrδ : r₀ / δ < (ψ j : ℝ) + 1 :=
      (le_max_left _ _).trans_lt (hj_gt.trans (lt_add_one _))
    rw [div_lt_iff₀ hδ] at hrδ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hy_cb : y_seq (ψ j) ∈ closedBall x δ :=
    ball_subset_closedBall ((ball_subset_ball hrad) (hy_mem (ψ j)))
  have hdist : dist (h (y_seq (ψ j))) (g (ψ j) (y_seq (ψ j))) < 1 :=
    hJ₀ j (le_max_left J₀ J₁) (y_seq (ψ j)) hy_cb
  have hsub_norm : ‖g (ψ j) (y_seq (ψ j))‖ - ‖h (y_seq (ψ j))‖ ≤
      dist (h (y_seq (ψ j))) (g (ψ j) (y_seq (ψ j))) := by
    rw [dist_comm, dist_eq_norm]
    exact norm_sub_norm_le _ _
  have hCh_y : ‖h (y_seq (ψ j))‖ ≤ Ch := hCh (mem_image_of_mem _ hy_cb)
  have hCh_gt : max Ch 0 + 1 < (ψ j : ℝ) := (le_max_right _ _).trans_lt hj_gt
  have hCh_le : Ch ≤ max Ch 0 := le_max_left Ch 0
  linarith [hy_gt (ψ j)]

/-- **Separation of escaping and bounded orbits in a planar Fatou component**: if
$f : \mathbb{C} \to \mathbb{C}$, $U \subseteq \mathbb{C}$ is a planar Fatou component of $f$,
$z_0 \in U$ has $\lim_{n \to \infty} \lVert f^{[n]}(z_0) \rVert = \infty$, and $w \in \mathbb{C}$
has an orbit bounded for all $n \ge 1$, then $w \notin U$. -/
theorem disjoint_planarFatouComponent_of_cobounded_and_bdd {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPlanarFatouComponent f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hesc : Tendsto (fun n : ℕ ↦ ‖f^[n] z₀‖) atTop atTop) {w : ℂ}
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖f^[n] w‖ ≤ C) :
    w ∉ U := by
  intro hwU
  -- Step 1: Isolate the bounded-orbit locus `B` separating `w ∈ B` from `z₀ ∉ B`.
  let B : Set ℂ := {z : ℂ | ∃ C : ℝ, ∀ n : ℕ, ‖f^[n] z‖ ≤ C}
  have hwB : w ∈ B := by
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨max ‖w‖ C, fun n ↦ ?_⟩
    cases n with
    | zero => simp
    | succ m => exact (hC (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).trans (le_max_right ‖w‖ C)
  have hz₀nB : z₀ ∉ B := by
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hesc (C + 1)).exists
    linarith [hC n]
  -- Step 2: Every `x ∈ U ⊆ fatouSet f` has an open neighborhood where `U` stays in `B` or `Bᶜ`.
  have hlocal : ∀ x ∈ U, (∃ W : Set ℂ, IsOpen W ∧ x ∈ W ∧ U ∩ W ⊆ B) ∨
      (∃ W : Set ℂ, IsOpen W ∧ x ∈ W ∧ U ∩ W ⊆ Bᶜ) := by
    intro x hxU
    obtain ⟨V, hVo, _, hxV, hVext⟩ := mem_fatouSet_iff.mp (hU.subset_fatouSet hxU)
    by_cases hloc : ∃ r : ℝ, 0 < r ∧ ball x r ⊆ V ∧
        ∃ M : ℝ, ∀ (n : ℕ) (y : ℂ), y ∈ ball x r → ‖f^[n] y‖ ≤ M
    · obtain ⟨r, hr, -, M, hM⟩ := hloc
      exact Or.inl ⟨ball x r, isOpen_ball, mem_ball_self hr,
        fun y hy ↦ ⟨M, fun n ↦ hM n y hy.2⟩⟩
    · right
      obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hVo x hxV
      have hex : ∀ k : ℕ, ∃ (n : ℕ) (y : ℂ),
          y ∈ ball x (r₀ / ((k : ℝ) + 1)) ∧ (k : ℝ) < ‖f^[n] y‖ := by
        intro k
        have hpos : 0 < r₀ / ((k : ℝ) + 1) := by positivity
        have hsub : ball x (r₀ / ((k : ℝ) + 1)) ⊆ V :=
          (ball_subset_ball (div_le_self hr₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k]))).trans
            hball₀
        push Not at hloc
        exact hloc (r₀ / ((k : ℝ) + 1)) hpos hsub (k : ℝ)
      choose n_seq y_seq hy_mem hy_gt using hex
      obtain ⟨ψ, hψ, ⟨h, hh_diff, hh_conv⟩ | hescV⟩ :=
        hVext (fun k ↦ f^[n_seq k]) (fun k ↦ ⟨n_seq k, rfl⟩)
      · exact False.elim (not_tendstoLocallyUniformlyOn_of_unbounded_near hVo hxV
          (fun k ↦ ⟨y_seq k, hy_mem k, hy_gt k⟩) hψ hh_diff.continuousOn hh_conv)
      · refine ⟨V, hVo, hxV, fun y hy ⟨C, hC⟩ ↦ ?_⟩
        obtain ⟨j, hj⟩ :=
          (hescV {y} (singleton_subset_iff.mpr hy.2) isCompact_singleton (C + 1)).exists
        have hle : C + 1 ≤ ‖f^[n_seq (ψ j)] y‖ := hj y (mem_singleton y)
        linarith [hC (n_seq (ψ j))]
  -- Step 3: Cover the connected set `U` by open unions of `B`- and `Bᶜ`-neighborhoods.
  let O₁ : Set ℂ := ⋃₀ {W : Set ℂ | IsOpen W ∧ U ∩ W ⊆ B}
  let O₂ : Set ℂ := ⋃₀ {W : Set ℂ | IsOpen W ∧ U ∩ W ⊆ Bᶜ}
  have hO₁ : IsOpen O₁ := isOpen_sUnion fun _ hW ↦ hW.1
  have hO₂ : IsOpen O₂ := isOpen_sUnion fun _ hW ↦ hW.1
  have hU_sub : U ⊆ O₁ ∪ O₂ := fun x hxU ↦ by
    rcases hlocal x hxU with ⟨W, hWo, hxW, hWB⟩ | ⟨W, hWo, hxW, hWBc⟩
    · exact Or.inl (mem_sUnion_of_mem hxW ⟨hWo, hWB⟩)
    · exact Or.inr (mem_sUnion_of_mem hxW ⟨hWo, hWBc⟩)
  have hwO₁ : w ∈ O₁ := by
    rcases hlocal w hwU with ⟨W, hWo, hwW, hWB⟩ | ⟨_, _, hwW, hWBc⟩
    · exact mem_sUnion_of_mem hwW ⟨hWo, hWB⟩
    · exact False.elim (hWBc ⟨hwU, hwW⟩ hwB)
  have hz₀O₂ : z₀ ∈ O₂ := by
    rcases hlocal z₀ hz₀ with ⟨_, _, hz₀W, hWB⟩ | ⟨W, hWo, hz₀W, hWBc⟩
    · exact False.elim (hz₀nB (hWB ⟨hz₀, hz₀W⟩))
    · exact mem_sUnion_of_mem hz₀W ⟨hWo, hWBc⟩
  obtain ⟨y, hyU, hyO₁, hyO₂⟩ :=
    hU.isConnected.isPreconnected O₁ O₂ hO₁ hO₂ hU_sub ⟨w, hwU, hwO₁⟩ ⟨z₀, hz₀, hz₀O₂⟩
  obtain ⟨W₁, ⟨_, hW₁B⟩, hyW₁⟩ := mem_sUnion.mp hyO₁
  obtain ⟨W₂, ⟨_, hW₂Bc⟩, hyW₂⟩ := mem_sUnion.mp hyO₂
  exact hW₂Bc ⟨hyU, hyW₂⟩ (hW₁B ⟨hyU, hyW₁⟩)

/-- **Vertical-strip trapping for connected sets**: if $U \subseteq \mathbb{C}$ is connected,
contains a point $z_0$ with $a < \mathrm{Re}(z_0) < b$, and is disjoint from the two
vertical lines $\{\mathrm{Re}(z) = a\}$ and $\{\mathrm{Re}(z) = b\}$, then
$U \subseteq \{z \in \mathbb{C} \mid a < \mathrm{Re}(z) < b\}$. -/
theorem isConnected_subset_Ioo_re_of_disjoint_vertical {U : Set ℂ} (hU : IsConnected U)
    {a b : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ U) (ha : a < z₀.re) (hb : z₀.re < b)
    (hdisj_a : Disjoint U {z : ℂ | z.re = a}) (hdisj_b : Disjoint U {z : ℂ | z.re = b}) :
    U ⊆ {z : ℂ | a < z.re ∧ z.re < b} := by
  let O₁ : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b}
  let O₂ : Set ℂ := {z : ℂ | z.re < a ∨ b < z.re}
  have hO₁ : IsOpen O₁ :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hO₂ : IsOpen O₂ :=
    (isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)
  have hU_sub : U ⊆ O₁ ∪ O₂ := by
    intro z hzU
    have hza : z.re ≠ a := Set.disjoint_left.mp hdisj_a hzU
    have hzb : z.re ≠ b := Set.disjoint_left.mp hdisj_b hzU
    by_cases hlt_a : z.re < a
    · exact Or.inr (Or.inl hlt_a)
    · have hgt_a : a < z.re := lt_of_le_of_ne (not_lt.mp hlt_a) hza.symm
      by_cases hlt_b : z.re < b
      · exact Or.inl ⟨hgt_a, hlt_b⟩
      · exact Or.inr (Or.inr (lt_of_le_of_ne (not_lt.mp hlt_b) hzb.symm))
  intro z hzU
  by_contra hzO₁
  have hzO₂ : z ∈ O₂ := (hU_sub hzU).resolve_left hzO₁
  obtain ⟨y, _, hyO₁, hyO₂⟩ :=
    hU.isPreconnected O₁ O₂ hO₁ hO₂ hU_sub ⟨z₀, hz₀, ha, hb⟩ ⟨z, hzU, hzO₂⟩
  rcases hyO₂ with hlt | hgt <;> linarith [hyO₁.1, hyO₁.2]

/-- **Wandering-domain criterion via pairwise disjoint vertical strips**: if $U$ is a planar Fatou
component of $f : \mathbb{C} \to \mathbb{C}$, $(S_k)_{k \in \mathbb{N}}$ is a pairwise disjoint
family of vertical strips $S_k = \{z \in \mathbb{C} \mid a_k < \mathrm{Re}(z) < b_k\}$,
$\mathrm{idx} : \mathbb{N} \to \mathbb{N}$ is injective, and for every $n \in \mathbb{N}$ there
exists a planar Fatou component $V_n$ of $f$ with $f^{[n]}(U) \subseteq V_n \subseteq
S_{\mathrm{idx}(n)}$, then $U$ is a wandering domain of $f$. -/
theorem isWanderingDomain_of_orbit_in_disjoint_strips {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPlanarFatouComponent f U) {a b : ℕ → ℝ}
    (hdisj : Pairwise (Disjoint on fun k : ℕ ↦ {z : ℂ | a k < z.re ∧ z.re < b k}))
    {idx : ℕ → ℕ} (hidx : Function.Injective idx)
    (horbit : ∀ n : ℕ, ∃ V : Set ℂ, IsPlanarFatouComponent f V ∧ MapsTo (f^[n]) U V ∧
      V ⊆ {z : ℂ | a (idx n) < z.re ∧ z.re < b (idx n)}) :
    IsWanderingDomain f U := by
  refine ⟨hU, ?_⟩
  rintro ⟨_, n, m, hmn, W, hW, hmaps_n, hmaps_m⟩
  obtain ⟨z₀, hz₀⟩ := hU.nonempty
  obtain ⟨Vn, hVn, hmaps_Vn, hVn_sub⟩ := horbit n
  obtain ⟨Vm, hVm, hmaps_Vm, hVm_sub⟩ := horbit m
  have hVnW : Vn = W := hVn.eq_of_not_disjoint hW
    (Set.not_disjoint_iff.mpr ⟨f^[n] z₀, hmaps_Vn hz₀, hmaps_n hz₀⟩)
  have hVmW : Vm = W := hVm.eq_of_not_disjoint hW
    (Set.not_disjoint_iff.mpr ⟨f^[m] z₀, hmaps_Vm hz₀, hmaps_m hz₀⟩)
  have hpt_n : f^[n] z₀ ∈ {z : ℂ | a (idx n) < z.re ∧ z.re < b (idx n)} :=
    hVn_sub (hmaps_Vn hz₀)
  have hpt_m : f^[n] z₀ ∈ {z : ℂ | a (idx m) < z.re ∧ z.re < b (idx m)} := by
    apply hVm_sub
    rw [hVmW, ← hVnW]
    exact hmaps_Vn hz₀
  exact Set.disjoint_left.mp (hdisj (hidx.ne hmn.ne')) hpt_n hpt_m

end DynamicalCriteria

/-! ### Non-Vacuity and Sharpness Witnesses on the Squaring Map -/

section SquaringWitnesses

/-- The open unit disk $B(0, 1) \subseteq \mathbb{C}$ is a planar Fatou component of the squaring
map $z \mapsto z^2$. -/
theorem isPlanarFatouComponent_ball_sq :
    IsPlanarFatouComponent (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) 1) := by
  have hfatou : fatouSet (fun z : ℂ ↦ z ^ 2) = ball (0 : ℂ) 1 ∪ {z : ℂ | 1 < ‖z‖} :=
    fatouSet_pow (le_refl 2)
  have h0 : (0 : ℂ) ∈ fatouSet (fun z : ℂ ↦ z ^ 2) := by
    rw [hfatou]
    exact Or.inl (mem_ball_self zero_lt_one)
  refine ⟨0, h0, Subset.antisymm ?_ ?_⟩
  · refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
      (mem_ball_self zero_lt_one) ?_
    rw [hfatou]
    exact subset_union_left
  · let C : Set ℂ := connectedComponentIn (fatouSet (fun z : ℂ ↦ z ^ 2)) 0
    have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr h0
    have hC_sub : C ⊆ ball (0 : ℂ) 1 ∪ {z : ℂ | 1 < ‖z‖} := by
      rw [← hfatou]
      exact connectedComponentIn_subset _ _
    have hO₁ : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
    have hO₂ : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    intro z hzC
    by_contra hz_not_ball
    have hzO₂ : z ∈ {z : ℂ | 1 < ‖z‖} := (hC_sub hzC).resolve_left hz_not_ball
    obtain ⟨y, _, hy_ball, hy_gt⟩ := hC_conn.isPreconnected (ball (0 : ℂ) 1) {z : ℂ | 1 < ‖z‖}
      hO₁ hO₂ hC_sub ⟨0, mem_connectedComponentIn h0, mem_ball_self zero_lt_one⟩ ⟨z, hzC, hzO₂⟩
    rw [mem_ball, dist_zero_right] at hy_ball
    linarith [show (1 : ℝ) < ‖y‖ from hy_gt]

/-- The open unit disk $B(0, 1) \subseteq \mathbb{C}$ is a periodic planar Fatou component (of
period $1$) of $z \mapsto z^2$. -/
theorem isPeriodicPlanarFatouComponent_ball_sq :
    IsPeriodicPlanarFatouComponent (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) 1) := by
  refine ⟨isPlanarFatouComponent_ball_sq, 1, zero_lt_one, fun z hz ↦ ?_⟩
  rw [Function.iterate_one]
  rw [mem_ball, dist_zero_right] at hz ⊢
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero

/-- The open unit disk $B(0, 1) \subseteq \mathbb{C}$ is not a wandering domain of
$z \mapsto z^2$. -/
theorem not_isWanderingDomain_ball_sq :
    ¬ IsWanderingDomain (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) 1) :=
  fun hw ↦ hw.not_isPeriodicPlanarFatouComponent isPeriodicPlanarFatouComponent_ball_sq

end SquaringWitnesses

end Dynamics
