/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Open-Domain Lorentzian Causality, Domains of Dependence, and Maximal Developments

This module develops the open-domain Lorentzian causality and maximal globally hyperbolic
development (MGHD) framework on open subsets $\mathbf{M} \subseteq E$ of a real normed space $E$
equipped with a pointwise bilinear metric $g : E \to E \to E \to \mathbb{R}$ and a timelike
time-orientation vectorfield $T : E \to E$:

1. **Causal character and time orientation**: spacelike, timelike, null, causal, future-directed,
   and past-directed vectors at $p \in E$.
2. **Open-interval curves and endpoint inextendibility**: nonempty open order-connected parameter
   domains $I \subseteq \mathbb{R}$, endpoint filters `leftEndpointFilter` and
   `rightEndpointFilter`, extendibility and inextendibility in $\mathbf{M} \subseteq E$, and
   piecewise-$C^1$ causal and time-oriented timelike curves.
3. **Domain of dependence and Cauchy hypersurfaces**: the domain of dependence
   $\mathscr{D}(\Omega) \subseteq \mathbf{M}$, monotonicity, inclusion $\Omega \cap \mathbf{M}
   \subseteq \mathscr{D}(\Omega)$, open Cauchy hypersurfaces `IsOpenCauchyHypersurface`, and the
   identity $\mathscr{D}(S) = \mathbf{M}$ whenever every inextendible causal curve intersects $S$.
4. **Globally hyperbolic PDE developments, uniqueness vs. maximality, and Zorn existence**:
   canonicalized open-domain developments `OpenDevelopment`, extension partial order, unique
   developments (`IsUniqueGHD`), maximal developments (`IsMaximalGHD`), dominance implies unique
   MGHD, and the complete Zorn's-lemma theorem `exists_isMaximalGHD_extending` proving that every
   globally hyperbolic development of initial data on $S$ extends to at least one MGHD.

## Main declarations

* `LorentzianGeometry.IsSpacelikeVec`, `LorentzianGeometry.IsTimelikeVec`,
  `LorentzianGeometry.IsNullVec`, `LorentzianGeometry.IsCausalVec`,
  `LorentzianGeometry.IsFutureDirectedVec`, `LorentzianGeometry.IsPastDirectedVec`
* `LorentzianGeometry.IsOpenParamInterval`, `LorentzianGeometry.leftEndpointFilter`,
  `LorentzianGeometry.rightEndpointFilter`, `LorentzianGeometry.IsExtendibleCurveIn`,
  `LorentzianGeometry.IsInextendibleCurveIn`
* `LorentzianGeometry.IsPiecewiseC1CurveOn`, `LorentzianGeometry.IsCausalCurveIn`,
  `LorentzianGeometry.IsTimeOrientedTimelikeCurveIn`
* `LorentzianGeometry.domainOfDependence`, `LorentzianGeometry.IsOpenCauchyHypersurface`,
  `LorentzianGeometry.IsOpenGloballyHyperbolic`,
  `LorentzianGeometry.domainOfDependence_eq_self_of_causal_inter`
* `LorentzianGeometry.OpenDevelopment`, `LorentzianGeometry.IsUniqueGHD`,
  `LorentzianGeometry.IsMaximalGHD`, `LorentzianGeometry.isMaximalGHD_and_unique_of_dominates`,
  `LorentzianGeometry.exists_isMaximalGHD_extending`
-/

public section

noncomputable section

namespace LorentzianGeometry

open Filter Interval Set Topology

universe u v

/-! ### 1. Pointwise Causal Classification and Time Orientation -/

section CausalVectors

/-- A vector $v \in E$ is **spacelike** at $p$ with respect to $g$ if $g_p(v, v) > 0$. -/
def IsSpacelikeVec {E : Type u} (g : E → E → E → ℝ) (p v : E) : Prop :=
  0 < g p v v

@[simp, grind =]
theorem isSpacelikeVec_iff {E : Type u} (g : E → E → E → ℝ) (p v : E) :
    IsSpacelikeVec g p v ↔ 0 < g p v v := by
  rfl

/-- A vector $v \in E$ is **timelike** at $p$ with respect to $g$ if $g_p(v, v) < 0$. -/
def IsTimelikeVec {E : Type u} (g : E → E → E → ℝ) (p v : E) : Prop :=
  g p v v < 0

@[simp, grind =]
theorem isTimelikeVec_iff {E : Type u} (g : E → E → E → ℝ) (p v : E) :
    IsTimelikeVec g p v ↔ g p v v < 0 := by
  rfl

/-- A vector $v \in E$ is **null** at $p$ with respect to $g$ if $g_p(v, v) = 0$. -/
def IsNullVec {E : Type u} (g : E → E → E → ℝ) (p v : E) : Prop :=
  g p v v = 0

@[simp, grind =]
theorem isNullVec_iff {E : Type u} (g : E → E → E → ℝ) (p v : E) :
    IsNullVec g p v ↔ g p v v = 0 := by
  rfl

/-- A nonzero vector $v \in E$ is **causal** at $p$ with respect to $g$ if $g_p(v, v) \le 0$. -/
def IsCausalVec {E : Type u} [Zero E] (g : E → E → E → ℝ) (p v : E) : Prop :=
  v ≠ 0 ∧ g p v v ≤ 0

@[simp, grind =]
theorem isCausalVec_iff {E : Type u} [Zero E] (g : E → E → E → ℝ) (p v : E) :
    IsCausalVec g p v ↔ v ≠ 0 ∧ g p v v ≤ 0 := by
  rfl

/-- Relative to a timelike reference vectorfield $T$, a causal vector $v$ at $p$ is
**future-directed** if $g_p(T(p), v) < 0$. -/
def IsFutureDirectedVec {E : Type u} [Zero E] (g : E → E → E → ℝ) (T : E → E) (p v : E) : Prop :=
  IsCausalVec g p v ∧ g p (T p) v < 0

@[simp, grind =]
theorem isFutureDirectedVec_iff {E : Type u} [Zero E] (g : E → E → E → ℝ) (T : E → E) (p v : E) :
    IsFutureDirectedVec g T p v ↔ IsCausalVec g p v ∧ g p (T p) v < 0 := by
  rfl

/-- Relative to a timelike reference vectorfield $T$, a causal vector $v$ at $p$ is
**past-directed** if $g_p(T(p), v) > 0$. -/
def IsPastDirectedVec {E : Type u} [Zero E] (g : E → E → E → ℝ) (T : E → E) (p v : E) : Prop :=
  IsCausalVec g p v ∧ 0 < g p (T p) v

@[simp, grind =]
theorem isPastDirectedVec_iff {E : Type u} [Zero E] (g : E → E → E → ℝ) (T : E → E) (p v : E) :
    IsPastDirectedVec g T p v ↔ IsCausalVec g p v ∧ 0 < g p (T p) v := by
  rfl

end CausalVectors

/-! ### 2. Open Parameter Intervals, Piecewise-$C^1$ Curves, and Inextendibility -/

section CurvesAndExtendibility

/-- A subset $I \subseteq \mathbb{R}$ is an **open parameter interval** if it is open, order-
connected, and nonempty, corresponding to $(a, b)$ with $-\infty \le a < b \le +\infty$. -/
def IsOpenParamInterval (I : Set ℝ) : Prop :=
  IsOpen I ∧ OrdConnected I ∧ I.Nonempty

@[simp, grind =]
theorem isOpenParamInterval_iff (I : Set ℝ) :
    IsOpenParamInterval I ↔ IsOpen I ∧ OrdConnected I ∧ I.Nonempty := by
  rfl

/-- Filter approaching the lower endpoint of a parameter interval $I \subseteq \mathbb{R}$:
$\mathcal{N}_I(\inf I)$ if $I$ is bounded below, and $\mathrm{atBot}$ otherwise. -/
def leftEndpointFilter (I : Set ℝ) : Filter ℝ :=
  by classical exact if BddBelow I then 𝓝[I] (sInf I) else atBot

/-- Unfolding lemma for `LorentzianGeometry.leftEndpointFilter`. -/
theorem leftEndpointFilter_def (I : Set ℝ) :
    leftEndpointFilter I = (by classical exact if BddBelow I then 𝓝[I] (sInf I) else atBot) := by
  rfl

/-- Filter approaching the upper endpoint of a parameter interval $I \subseteq \mathbb{R}$:
$\mathcal{N}_I(\sup I)$ if $I$ is bounded above, and $\mathrm{atTop}$ otherwise. -/
def rightEndpointFilter (I : Set ℝ) : Filter ℝ :=
  by classical exact if BddAbove I then 𝓝[I] (sSup I) else atTop

/-- Unfolding lemma for `LorentzianGeometry.rightEndpointFilter`. -/
theorem rightEndpointFilter_def (I : Set ℝ) :
    rightEndpointFilter I = (by classical exact if BddAbove I then 𝓝[I] (sSup I) else atTop) := by
  rfl

/-- A curve $\gamma : \mathbb{R} \to E$ on $I$ is **extendible in $M$** if its limit along either
the lower or upper endpoint filter of $I$ exists in $M$. -/
def IsExtendibleCurveIn {E : Type u} [TopologicalSpace E] (M : Set E) (I : Set ℝ)
    (γ : ℝ → E) : Prop :=
  (∃ p ∈ M, Tendsto γ (leftEndpointFilter I) (𝓝 p)) ∨
    (∃ q ∈ M, Tendsto γ (rightEndpointFilter I) (𝓝 q))

@[simp, grind =]
theorem isExtendibleCurveIn_iff {E : Type u} [TopologicalSpace E] (M : Set E) (I : Set ℝ)
    (γ : ℝ → E) :
    IsExtendibleCurveIn M I γ ↔
      (∃ p ∈ M, Tendsto γ (leftEndpointFilter I) (𝓝 p)) ∨
        (∃ q ∈ M, Tendsto γ (rightEndpointFilter I) (𝓝 q)) := by
  rfl

/-- A curve $\gamma : \mathbb{R} \to E$ on $I$ is **inextendible in $M$** if $I$ is an open
parameter interval, $\gamma(I) \subseteq M$, and $\gamma$ is not extendible in $M$. -/
def IsInextendibleCurveIn {E : Type u} [TopologicalSpace E] (M : Set E) (I : Set ℝ)
    (γ : ℝ → E) : Prop :=
  IsOpenParamInterval I ∧ MapsTo γ I M ∧ ¬ IsExtendibleCurveIn M I γ

@[simp, grind =]
theorem isInextendibleCurveIn_iff {E : Type u} [TopologicalSpace E] (M : Set E) (I : Set ℝ)
    (γ : ℝ → E) :
    IsInextendibleCurveIn M I γ ↔
      IsOpenParamInterval I ∧ MapsTo γ I M ∧ ¬ IsExtendibleCurveIn M I γ := by
  rfl

section NormedCurves

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve $\gamma : \mathbb{R} \to E$ is **piecewise $C^1$** on $I$ with respect to a predicate
$P : E \to E \to \mathrm{Prop}$ on point-tangent pairs if $\gamma$ is continuous on $I$ and there
is a finite breakpoint set $B$ outside which $\gamma$ is continuously differentiable with tangent
satisfying $P$, while at breakpoints in $I \cap B$ both one-sided derivative limits exist and
satisfy $P$. -/
def IsPiecewiseC1CurveOn (P : E → E → Prop) (I : Set ℝ) (γ : ℝ → E) : Prop :=
  ContinuousOn γ I ∧
    ∃ (B : Finset ℝ) (dLeft dRight : ℝ → E),
      ContinuousOn dRight (I \ B) ∧
      (∀ t ∈ I \ B, HasDerivWithinAt γ (dRight t) I t ∧ P (γ t) (dRight t)) ∧
      (∀ t ∈ I, t ∈ B →
        Tendsto dLeft (𝓝[I ∩ Iio t] t) (𝓝 (dLeft t)) ∧
        Tendsto dRight (𝓝[I ∩ Ioi t] t) (𝓝 (dRight t)) ∧
        P (γ t) (dLeft t) ∧ P (γ t) (dRight t))

/-- Unfolding lemma for `LorentzianGeometry.IsPiecewiseC1CurveOn`. -/
theorem isPiecewiseC1CurveOn_def (P : E → E → Prop) (I : Set ℝ) (γ : ℝ → E) :
    IsPiecewiseC1CurveOn P I γ ↔
      ContinuousOn γ I ∧
        ∃ (B : Finset ℝ) (dLeft dRight : ℝ → E),
          ContinuousOn dRight (I \ B) ∧
          (∀ t ∈ I \ B, HasDerivWithinAt γ (dRight t) I t ∧ P (γ t) (dRight t)) ∧
          (∀ t ∈ I, t ∈ B →
            Tendsto dLeft (𝓝[I ∩ Iio t] t) (𝓝 (dLeft t)) ∧
            Tendsto dRight (𝓝[I ∩ Ioi t] t) (𝓝 (dRight t)) ∧
            P (γ t) (dLeft t) ∧ P (γ t) (dRight t)) := by
  rfl

/-- Restriction of a `IsPiecewiseC1CurveOn` curve to an open subset $J \subseteq I$, replacing
$P$ by a pointwise-implied predicate $Q$ on $\gamma(J)$. -/
theorem IsPiecewiseC1CurveOn.mono_open {P Q : E → E → Prop} {I J : Set ℝ} {γ : ℝ → E}
    (hI : IsOpen I) (hJ : IsOpen J) (hJI : J ⊆ I)
    (hPQ : ∀ t ∈ J, ∀ v, P (γ t) v → Q (γ t) v)
    (hγ : IsPiecewiseC1CurveOn P I γ) :
    IsPiecewiseC1CurveOn Q J γ := by
  rw [isPiecewiseC1CurveOn_def] at hγ ⊢
  rcases hγ with ⟨hcont, B, dL, dR, hdR_cont, hreg, hbrk⟩
  refine ⟨hcont.mono hJI, B, dL, dR, hdR_cont.mono (sdiff_subset_sdiff_left hJI), ?_, ?_⟩
  · intro t ht
    have htI : t ∈ I \ B := ⟨hJI ht.1, ht.2⟩
    rcases hreg t htI with ⟨hd, hp⟩
    have hdAt : HasDerivAt γ (dR t) t := hd.hasDerivAt (hI.mem_nhds htI.1)
    exact ⟨hdAt.hasDerivWithinAt, hPQ t ht.1 (dR t) hp⟩
  · intro t htJ htB
    rcases hbrk t (hJI htJ) htB with ⟨hl, hr, hpl, hpr⟩
    have hnhdsL : 𝓝[J ∩ Iio t] t = 𝓝[I ∩ Iio t] t := by
      apply nhdsWithin_eq_nhdsWithin' (hJ.mem_nhds htJ)
      ext s
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨hsJ, hlt⟩, _⟩ ↦ ⟨⟨hJI hsJ, hlt⟩, hsJ⟩,
        fun ⟨⟨_, hlt⟩, hsJ⟩ ↦ ⟨⟨hsJ, hlt⟩, hsJ⟩⟩
    have hnhdsR : 𝓝[J ∩ Ioi t] t = 𝓝[I ∩ Ioi t] t := by
      apply nhdsWithin_eq_nhdsWithin' (hJ.mem_nhds htJ)
      ext s
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨hsJ, hgt⟩, _⟩ ↦ ⟨⟨hJI hsJ, hgt⟩, hsJ⟩,
        fun ⟨⟨_, hgt⟩, hsJ⟩ ↦ ⟨⟨hsJ, hgt⟩, hsJ⟩⟩
    rw [hnhdsL, hnhdsR]
    exact ⟨hl, hr, hPQ t htJ (dL t) hpl, hPQ t htJ (dR t) hpr⟩

/-- Piecewise-$C^1$ time-oriented (either everywhere future-causal or everywhere past-causal)
inextendible curve on $I$ inside $M$. -/
def IsCausalCurveIn (g : E → E → E → ℝ) (T : E → E) (M : Set E)
    (I : Set ℝ) (γ : ℝ → E) : Prop :=
  IsInextendibleCurveIn M I γ ∧
    (IsPiecewiseC1CurveOn (IsFutureDirectedVec g T) I γ ∨
      IsPiecewiseC1CurveOn (IsPastDirectedVec g T) I γ)

@[simp, grind =]
theorem isCausalCurveIn_iff (g : E → E → E → ℝ) (T : E → E) (M : Set E)
    (I : Set ℝ) (γ : ℝ → E) :
    IsCausalCurveIn g T M I γ ↔
      IsInextendibleCurveIn M I γ ∧
        (IsPiecewiseC1CurveOn (IsFutureDirectedVec g T) I γ ∨
          IsPiecewiseC1CurveOn (IsPastDirectedVec g T) I γ) := by
  rfl

/-- Piecewise-$C^1$ time-oriented (either everywhere future-timelike or everywhere past-timelike)
inextendible curve on $I$ inside $M$. -/
def IsTimeOrientedTimelikeCurveIn (g : E → E → E → ℝ) (T : E → E) (M : Set E)
    (I : Set ℝ) (γ : ℝ → E) : Prop :=
  IsInextendibleCurveIn M I γ ∧
    (IsPiecewiseC1CurveOn (fun p v ↦ IsTimelikeVec g p v ∧ g p (T p) v < 0) I γ ∨
      IsPiecewiseC1CurveOn (fun p v ↦ IsTimelikeVec g p v ∧ 0 < g p (T p) v) I γ)

@[simp, grind =]
theorem isTimeOrientedTimelikeCurveIn_iff (g : E → E → E → ℝ) (T : E → E) (M : Set E)
    (I : Set ℝ) (γ : ℝ → E) :
    IsTimeOrientedTimelikeCurveIn g T M I γ ↔
      IsInextendibleCurveIn M I γ ∧
        (IsPiecewiseC1CurveOn (fun p v ↦ IsTimelikeVec g p v ∧ g p (T p) v < 0) I γ ∨
          IsPiecewiseC1CurveOn (fun p v ↦ IsTimelikeVec g p v ∧ 0 < g p (T p) v) I γ) := by
  rfl

/-- Every time-oriented inextendible timelike curve is a time-oriented inextendible causal curve
whenever $g_p(0, 0) = 0$ on $M$. -/
theorem IsTimeOrientedTimelikeCurveIn.isCausalCurveIn {g : E → E → E → ℝ} {T : E → E}
    {M : Set E} {I : Set ℝ} {γ : ℝ → E}
    (hg0 : ∀ p ∈ M, g p 0 0 = 0)
    (hγ : IsTimeOrientedTimelikeCurveIn g T M I γ) :
    IsCausalCurveIn g T M I γ := by
  rcases hγ with ⟨hInext, horient⟩
  refine ⟨hInext, ?_⟩
  rcases horient with hfut | hpast
  · left
    refine hfut.mono_open hInext.1.1 hInext.1.1 Subset.rfl ?_
    intro t ht v ⟨htl, hdir⟩
    have hv0 : v ≠ 0 := by
      intro hv
      rw [IsTimelikeVec, hv, hg0 (γ t) (hInext.2.1 ht)] at htl
      exact lt_irrefl 0 htl
    exact ⟨⟨hv0, htl.le⟩, hdir⟩
  · right
    refine hpast.mono_open hInext.1.1 hInext.1.1 Subset.rfl ?_
    intro t ht v ⟨htl, hdir⟩
    have hv0 : v ≠ 0 := by
      intro hv
      rw [IsTimelikeVec, hv, hg0 (γ t) (hInext.2.1 ht)] at htl
      exact lt_irrefl 0 htl
    exact ⟨⟨hv0, htl.le⟩, hdir⟩

end NormedCurves

end CurvesAndExtendibility

/-! ### 3. Domain of Dependence and Open Cauchy Hypersurfaces -/

section DomainOfDependence

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **domain of dependence** $\mathscr{D}(\Omega)$ of $\Omega$ inside $M$ with respect to
$(g, T)$: the set of $q \in M$ such that every time-oriented inextendible piecewise-$C^1$ causal
curve in $M$ passing through $q$ intersects $\Omega$. -/
def domainOfDependence (g : E → E → E → ℝ) (T : E → E) (M Ω : Set E) : Set E :=
  {q ∈ M | ∀ I : Set ℝ, ∀ γ : ℝ → E,
    IsCausalCurveIn g T M I γ → (∃ t ∈ I, γ t = q) → ∃ s ∈ I, γ s ∈ Ω}

/-- Unfolding lemma for `LorentzianGeometry.domainOfDependence`. -/
theorem domainOfDependence_def (g : E → E → E → ℝ) (T : E → E) (M Ω : Set E) :
    domainOfDependence g T M Ω =
      {q ∈ M | ∀ I : Set ℝ, ∀ γ : ℝ → E,
        IsCausalCurveIn g T M I γ → (∃ t ∈ I, γ t = q) → ∃ s ∈ I, γ s ∈ Ω} := by
  rfl

@[simp, grind =]
theorem mem_domainOfDependence_iff (g : E → E → E → ℝ) (T : E → E) (M Ω : Set E) (q : E) :
    q ∈ domainOfDependence g T M Ω ↔
      q ∈ M ∧ ∀ I : Set ℝ, ∀ γ : ℝ → E,
        IsCausalCurveIn g T M I γ → (∃ t ∈ I, γ t = q) → ∃ s ∈ I, γ s ∈ Ω := by
  rfl

/-- Inclusion $\mathscr{D}(\Omega) \subseteq M$. -/
theorem domainOfDependence_subset (g : E → E → E → ℝ) (T : E → E) (M Ω : Set E) :
    domainOfDependence g T M Ω ⊆ M := fun _ hq ↦ hq.1

/-- Inclusion $\Omega \cap M \subseteq \mathscr{D}(\Omega)$. -/
theorem inter_subset_domainOfDependence (g : E → E → E → ℝ) (T : E → E) (M Ω : Set E) :
    Ω ∩ M ⊆ domainOfDependence g T M Ω := by
  rintro q ⟨hqΩ, hqM⟩
  exact ⟨hqM, fun I γ _ ⟨t, ht, hγt⟩ ↦ ⟨t, ht, hγt.symm ▸ hqΩ⟩⟩

/-- Monotonicity of `domainOfDependence` in $\Omega$. -/
theorem domainOfDependence_mono (g : E → E → E → ℝ) (T : E → E) (M : Set E) {Ω₁ Ω₂ : Set E}
    (hΩ : Ω₁ ⊆ Ω₂) :
    domainOfDependence g T M Ω₁ ⊆ domainOfDependence g T M Ω₂ := by
  rintro q ⟨hqM, hq⟩
  refine ⟨hqM, fun I γ hγ hp ↦ ?_⟩
  rcases hq I γ hγ hp with ⟨s, hs, hsΩ⟩
  exact ⟨s, hs, hΩ hsΩ⟩

/-- A subset $S \subseteq M$ is a **Cauchy hypersurface** for $(M, g, T)$ if every
time-oriented inextendible timelike piecewise-$C^1$ curve in $M$ meets $S$ at a unique
parameter value. -/
def IsOpenCauchyHypersurface (g : E → E → E → ℝ) (T : E → E) (M S : Set E) : Prop :=
  S ⊆ M ∧ ∀ I : Set ℝ, ∀ γ : ℝ → E,
    IsTimeOrientedTimelikeCurveIn g T M I γ → ∃! t : ℝ, t ∈ I ∧ γ t ∈ S

@[simp, grind =]
theorem isOpenCauchyHypersurface_iff (g : E → E → E → ℝ) (T : E → E) (M S : Set E) :
    IsOpenCauchyHypersurface g T M S ↔
      S ⊆ M ∧ ∀ I : Set ℝ, ∀ γ : ℝ → E,
        IsTimeOrientedTimelikeCurveIn g T M I γ → ∃! t : ℝ, t ∈ I ∧ γ t ∈ S := by
  rfl

/-- An open set $M \subseteq E$ is **globally hyperbolic** with respect to $(g, T)$ if it is open
and admits a Cauchy hypersurface $S \subseteq M$. -/
def IsOpenGloballyHyperbolic (g : E → E → E → ℝ) (T : E → E) (M : Set E) : Prop :=
  IsOpen M ∧ ∃ S : Set E, IsOpenCauchyHypersurface g T M S

@[simp, grind =]
theorem isOpenGloballyHyperbolic_iff (g : E → E → E → ℝ) (T : E → E) (M : Set E) :
    IsOpenGloballyHyperbolic g T M ↔
      IsOpen M ∧ ∃ S : Set E, IsOpenCauchyHypersurface g T M S := by
  rfl

/-- Whenever every time-oriented inextendible causal curve in $M$ intersects $S \subseteq M$, the
domain of dependence $\mathscr{D}(S)$ equals the entire manifold $M$. -/
theorem domainOfDependence_eq_self_of_causal_inter {g : E → E → E → ℝ} {T : E → E}
    {M S : Set E}
    (hinter : ∀ I : Set ℝ, ∀ γ : ℝ → E, IsCausalCurveIn g T M I γ → ∃ s ∈ I, γ s ∈ S) :
    domainOfDependence g T M S = M := by
  apply Subset.antisymm (domainOfDependence_subset g T M S)
  intro q hqM
  exact ⟨hqM, fun I γ hγ _ ↦ hinter I γ hγ⟩

end DomainOfDependence

/-! ### 4. Maximal Globally Hyperbolic Developments via Zorn's Lemma -/

section MaximalDevelopments

/-- Canonicalized open-domain PDE candidate $(M, \Phi)$, storing an open set $M \subseteq E$ and a
field $\Phi : E \to F$ normalized to vanish outside $M$ so extension induces an antisymmetric
partial order. -/
@[ext]
structure OpenDevelopment (E : Type u) (F : Type v) [TopologicalSpace E] [Zero F] where
  /-- Underlying spacetime region $M \subseteq E$. -/
  domain : Set E
  /-- Openness of the spacetime region $M$. -/
  isOpen_domain : IsOpen domain
  /-- Field values $\Phi : E \to F$ on $M$, canonically zero off $M$. -/
  field : E → F
  /-- Zero-normalization off `domain`. -/
  field_eq_zero_off : ∀ p, p ∉ domain → field p = 0

/-- Construct an `OpenDevelopment` from an open set $M$ and any map $\Phi : E \to F$ by restricting
$\Phi$ via `Set.indicator M Φ`. -/
def mkOpenDevelopment {E : Type u} {F : Type v} [TopologicalSpace E] [Zero F]
    {M : Set E} (hM : IsOpen M) (Φ : E → F) : OpenDevelopment E F where
  domain := M
  isOpen_domain := hM
  field := by classical exact M.indicator Φ
  field_eq_zero_off _ hp := by classical exact indicator_of_notMem hp Φ

@[simp, grind =]
theorem mkOpenDevelopment_domain {E : Type u} {F : Type v} [TopologicalSpace E] [Zero F]
    {M : Set E} (hM : IsOpen M) (Φ : E → F) :
    (mkOpenDevelopment hM Φ).domain = M := by
  rfl

@[simp, grind =]
theorem mkOpenDevelopment_field_of_mem {E : Type u} {F : Type v} [TopologicalSpace E] [Zero F]
    {M : Set E} (hM : IsOpen M) (Φ : E → F) {p : E} (hp : p ∈ M) :
    (mkOpenDevelopment hM Φ).field p = Φ p := by
  classical
  exact indicator_of_mem hp Φ

/-- Partial order on `OpenDevelopment E F` given by domain inclusion and agreement on the smaller
domain: $D_1 \le D_2 \iff D_1.\mathrm{domain} \subseteq D_2.\mathrm{domain}$ and
$\mathrm{EqOn}\;D_1.\mathrm{field}\;D_2.\mathrm{field}\;D_1.\mathrm{domain}$. -/
instance instPartialOrderOpenDevelopment {E : Type u} {F : Type v}
    [TopologicalSpace E] [Zero F] : PartialOrder (OpenDevelopment E F) where
  le D₁ D₂ := D₁.domain ⊆ D₂.domain ∧ EqOn D₁.field D₂.field D₁.domain
  le_refl _ := ⟨Subset.rfl, eqOn_refl _ _⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, fun _ hp ↦ (h₁₂.2 hp).trans (h₂₃.2 (h₁₂.1 hp))⟩
  le_antisymm D₁ D₂ h₁₂ h₂₁ := by
    have hdom : D₁.domain = D₂.domain := Subset.antisymm h₁₂.1 h₂₁.1
    ext p
    · rw [hdom]
    · by_cases hp : p ∈ D₁.domain
      · exact h₁₂.2 hp
      · have hp₂ : p ∉ D₂.domain := hdom ▸ hp
        rw [D₁.field_eq_zero_off p hp, D₂.field_eq_zero_off p hp₂]

@[simp, grind =]
theorem le_openDevelopment_iff {E : Type u} {F : Type v} [TopologicalSpace E] [Zero F]
    (D₁ D₂ : OpenDevelopment E F) :
    D₁ ≤ D₂ ↔ D₁.domain ⊆ D₂.domain ∧ EqOn D₁.field D₂.field D₁.domain := by
  rfl

section NormedDevelopments

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [Zero F]

/-- Predicate asserting that `D` is a **globally hyperbolic development** (GHD) of Cauchy data on
$S$ for a PDE predicate `IsSol`, solution-dependent metric `gOf`, and time-orientation `TOf`. -/
def IsGloballyHyperbolicDevelopment
    (IsSol : Set E → (E → F) → Prop)
    (gOf : (E → F) → E → E → E → ℝ)
    (TOf : (E → F) → E → E)
    (S : Set E) (D : OpenDevelopment E F) : Prop :=
  IsSol D.domain D.field ∧ IsOpenCauchyHypersurface (gOf D.field) (TOf D.field) D.domain S

@[simp, grind =]
theorem isGloballyHyperbolicDevelopment_iff
    (IsSol : Set E → (E → F) → Prop)
    (gOf : (E → F) → E → E → E → ℝ)
    (TOf : (E → F) → E → E)
    (S : Set E) (D : OpenDevelopment E F) :
    IsGloballyHyperbolicDevelopment IsSol gOf TOf S D ↔
      IsSol D.domain D.field ∧
        IsOpenCauchyHypersurface (gOf D.field) (TOf D.field) D.domain S := by
  rfl

/-- A GHD $D$ is a **unique globally hyperbolic development** (UGHD) if every GHD $\widetilde{D}$
agrees with $D$ on the overlap $D.\mathrm{domain} \cap \widetilde{D}.\mathrm{domain}$. -/
def IsUniqueGHD
    (IsSol : Set E → (E → F) → Prop)
    (gOf : (E → F) → E → E → E → ℝ)
    (TOf : (E → F) → E → E)
    (S : Set E) (D : OpenDevelopment E F) : Prop :=
  IsGloballyHyperbolicDevelopment IsSol gOf TOf S D ∧
    ∀ D' : OpenDevelopment E F, IsGloballyHyperbolicDevelopment IsSol gOf TOf S D' →
      EqOn D.field D'.field (D.domain ∩ D'.domain)

@[simp, grind =]
theorem isUniqueGHD_iff
    (IsSol : Set E → (E → F) → Prop)
    (gOf : (E → F) → E → E → E → ℝ)
    (TOf : (E → F) → E → E)
    (S : Set E) (D : OpenDevelopment E F) :
    IsUniqueGHD IsSol gOf TOf S D ↔
      IsGloballyHyperbolicDevelopment IsSol gOf TOf S D ∧
        ∀ D' : OpenDevelopment E F, IsGloballyHyperbolicDevelopment IsSol gOf TOf S D' →
          EqOn D.field D'.field (D.domain ∩ D'.domain) := by
  rfl

/-- A GHD $D$ is a **maximal globally hyperbolic development** (MGHD) if it admits no proper GHD
extension: whenever $D \le \widetilde{D}$ for a GHD $\widetilde{D}$, one has $\widetilde{D} = D$. -/
def IsMaximalGHD
    (IsSol : Set E → (E → F) → Prop)
    (gOf : (E → F) → E → E → E → ℝ)
    (TOf : (E → F) → E → E)
    (S : Set E) (D : OpenDevelopment E F) : Prop :=
  Maximal (IsGloballyHyperbolicDevelopment IsSol gOf TOf S) D

/-- Unfolding lemma for `LorentzianGeometry.IsMaximalGHD`. -/
theorem isMaximalGHD_iff
    (IsSol : Set E → (E → F) → Prop)
    (gOf : (E → F) → E → E → E → ℝ)
    (TOf : (E → F) → E → E)
    (S : Set E) (D : OpenDevelopment E F) :
    IsMaximalGHD IsSol gOf TOf S D ↔
      IsGloballyHyperbolicDevelopment IsSol gOf TOf S D ∧
        ∀ D' : OpenDevelopment E F,
          IsGloballyHyperbolicDevelopment IsSol gOf TOf S D' → D ≤ D' → D' ≤ D := by
  rfl

/-- If a GHD $D_{\max}$ is an extension of **every** GHD of the data ($D' \le D_{\max}$ for all
GHDs $D'$), then $D_{\max}$ is a unique GHD, is an MGHD, and is the **unique** MGHD of the data. -/
theorem isMaximalGHD_and_unique_of_dominates
    {IsSol : Set E → (E → F) → Prop}
    {gOf : (E → F) → E → E → E → ℝ}
    {TOf : (E → F) → E → E}
    {S : Set E} {Dmax : OpenDevelopment E F}
    (hGHD : IsGloballyHyperbolicDevelopment IsSol gOf TOf S Dmax)
    (hdom : ∀ D' : OpenDevelopment E F,
      IsGloballyHyperbolicDevelopment IsSol gOf TOf S D' → D' ≤ Dmax) :
    IsUniqueGHD IsSol gOf TOf S Dmax ∧
      IsMaximalGHD IsSol gOf TOf S Dmax ∧
      ∀ M' : OpenDevelopment E F, IsMaximalGHD IsSol gOf TOf S M' → M' = Dmax := by
  refine ⟨⟨hGHD, fun D' hD' _ hp ↦ ((hdom D' hD').2 hp.2).symm⟩,
    ⟨hGHD, fun D' hD' _ ↦ hdom D' hD'⟩, ?_⟩
  intro M' hM'
  have hle : M' ≤ Dmax := hdom M' hM'.1
  exact le_antisymm hle (hM'.2 hGHD hle)

private lemma maximalOpenSubinterval_inextendible {X : Type u} [TopologicalSpace X] [T2Space X]
    {I U : Set ℝ} {M_up M₀ : Set X} {γ : ℝ → X} {t₀ : ℝ}
    (hInext : IsInextendibleCurveIn M_up I γ)
    (hcont : ContinuousOn γ I)
    (hM₀_open : IsOpen M₀)
    (hM₀_sub : M₀ ⊆ M_up)
    (ht₀I : t₀ ∈ I) (ht₀M : γ t₀ ∈ M₀)
    (hU : U = I ∩ γ ⁻¹' M₀) :
    let J := {s : ℝ | uIcc t₀ s ⊆ U}
    t₀ ∈ J ∧ J ⊆ U ∧ IsInextendibleCurveIn M₀ J γ := by
  classical
  intro J
  rcases hInext with ⟨⟨hI_open, hI_ord, _⟩, _, hnot_ext⟩
  have hU_open : IsOpen U := by
    rw [hU, isOpen_iff_mem_nhds]
    rintro s ⟨hsI, hsM⟩
    exact inter_mem (hI_open.mem_nhds hsI)
      ((hcont.continuousAt (hI_open.mem_nhds hsI)).preimage_mem_nhds (hM₀_open.mem_nhds hsM))
  have ht₀U : t₀ ∈ U := by rw [hU]; exact ⟨ht₀I, ht₀M⟩
  have ht₀J : t₀ ∈ J := by simp [J, singleton_subset_iff, ht₀U]
  have hJU : J ⊆ U := fun _ hs ↦ hs right_mem_uIcc
  have hJI : J ⊆ I := fun _ hs ↦ by have h := hJU hs; rw [hU] at h; exact h.1
  have hJ_ord : OrdConnected J := by
    refine ⟨fun x hx y hy z hz ↦ ?_⟩
    intro w hw
    have hsub : uIcc t₀ z ⊆ uIcc t₀ x ∪ uIcc t₀ y := by
      rcases le_total t₀ z with htz | hzt
      · rw [uIcc_of_le htz]
        intro r hr
        exact Or.inr (uIcc_of_le (htz.trans hz.2) ▸ ⟨hr.1, hr.2.trans hz.2⟩)
      · rw [uIcc_of_ge hzt]
        intro r hr
        exact Or.inl (uIcc_of_ge (hz.1.trans hzt) ▸ ⟨hz.1.trans hr.1, hr.2⟩)
    rcases hsub hw with hwx | hwy
    · exact hx hwx
    · exact hy hwy
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open s (hJU hs)
    refine Filter.mem_of_superset (Ioo_mem_nhds (sub_lt_self s hε) (lt_add_of_pos_right s hε)) ?_
    intro y hy w hw
    rcases uIcc_subset_uIcc_union_uIcc hw with hws | hsy
    · exact hs hws
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rcases le_total s y with hle | hge
      · rw [uIcc_of_le hle] at hsy
        exact ⟨by linarith [hsy.1, hy.1], by linarith [hsy.2, hy.2]⟩
      · rw [uIcc_of_ge hge] at hsy
        exact ⟨by linarith [hsy.1, hy.1], by linarith [hsy.2, hy.2]⟩
  have hmapsJ : MapsTo γ J M₀ := fun _ hs ↦ by
    have h := hJU hs; rw [hU] at h; exact h.2
  refine ⟨ht₀J, hJU, ⟨⟨hJ_open, hJ_ord, ⟨t₀, ht₀J⟩⟩, hmapsJ, ?_⟩⟩
  rintro (⟨p, hpM₀, hp_lim⟩ | ⟨q, hqM₀, hq_lim⟩)
  · rw [leftEndpointFilter_def] at hp_lim
    split_ifs at hp_lim with hbddJ
    · set a := sInf J
      have ha_le_t₀ : a ≤ t₀ := csInf_le hbddJ ht₀J
      have ha_not_J : a ∉ J := by
        intro haJ
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hJ_open a haJ
        have hmem : a - ε / 2 ∈ J := hsub (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩)
        linarith [csInf_le hbddJ hmem]
      have ha_clos : a ∈ closure J := csInf_mem_closure ⟨t₀, ht₀J⟩ hbddJ
      have : NeBot (𝓝[J] a) := mem_closure_iff_nhdsWithin_neBot.mp ha_clos
      by_cases haI : a ∈ I
      · have hcont_a : Tendsto γ (𝓝[J] a) (𝓝 (γ a)) :=
          (hcont.continuousAt (hI_open.mem_nhds haI)).tendsto.mono_left nhdsWithin_le_nhds
        have hγa_eq : γ a = p := tendsto_nhds_unique hcont_a hp_lim
        have haU : a ∈ U := by rw [hU]; exact ⟨haI, by simpa [hγa_eq] using hpM₀⟩
        obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU_open a haU
        obtain ⟨u, huJ, hu_lt⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀J⟩ (lt_add_of_pos_right a hε)
        have ha_le_u : a ≤ u := csInf_le hbddJ huJ
        have ha_in_J : a ∈ J := by
          intro w hw
          rw [uIcc_of_ge ha_le_t₀] at hw
          rcases le_or_gt u w with huw | hwu
          · have hu_le_t₀ : u ≤ t₀ := huw.trans hw.2
            have hw_u : w ∈ uIcc t₀ u := by
              rw [uIcc_of_ge hu_le_t₀]
              exact ⟨huw, hw.2⟩
            exact huJ hw_u
          · apply hballU
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hw.1], by linarith [hwu, hu_lt]⟩
        exact ha_not_J ha_in_J
      · have hbddI : BddBelow I := ⟨a, fun s hsI ↦ by
          by_contra hslt
          push Not at hslt
          exact haI (hI_ord.out hsI ht₀I ⟨hslt.le, ha_le_t₀⟩)⟩
        have hsInf_eq : sInf I = a := by
          apply le_antisymm
          · exact le_csInf ⟨t₀, ht₀J⟩ fun s hsJ ↦ csInf_le hbddI (hJI hsJ)
          · exact le_csInf ⟨t₀, ht₀I⟩ fun s hsI ↦ by
              by_contra hslt
              push Not at hslt
              exact haI (hI_ord.out hsI ht₀I ⟨hslt.le, ha_le_t₀⟩)
        have hlt_t₀ : a < t₀ := lt_of_le_of_ne ha_le_t₀ (fun h ↦ haI (h ▸ ht₀I))
        have hnhds_eq : 𝓝[I] (sInf I) = 𝓝[J] a := by
          rw [hsInf_eq]
          apply nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds hlt_t₀)
          ext s
          simp only [mem_inter_iff, mem_Iio]
          refine ⟨fun ⟨hsI, hslt⟩ ↦ ⟨?_, hslt⟩, fun ⟨hsJ, hslt⟩ ↦ ⟨hJI hsJ, hslt⟩⟩
          have ha_lt_s : a < s := lt_of_le_of_ne
            (by rw [← hsInf_eq]; exact csInf_le hbddI hsI) (fun h ↦ haI (h ▸ hsI))
          obtain ⟨u, huJ, hu_lt⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀J⟩ ha_lt_s
          exact hJ_ord.out huJ ht₀J ⟨hu_lt.le, hslt.le⟩
        apply hnot_ext (Or.inl ⟨p, hM₀_sub hpM₀, ?_⟩)
        rw [leftEndpointFilter_def, ite_eq_left hbddI, hnhds_eq]
        exact hp_lim
    · have hnot_bddI : ¬ BddBelow I := fun h ↦ hbddJ (h.mono hJI)
      apply hnot_ext (Or.inl ⟨p, hM₀_sub hpM₀, ?_⟩)
      rw [leftEndpointFilter_def, ite_eq_right hnot_bddI]
      exact hp_lim
  · rw [rightEndpointFilter_def] at hq_lim
    split_ifs at hq_lim with hbddJ
    · set b := sSup J
      have ht₀_le_b : t₀ ≤ b := le_csSup hbddJ ht₀J
      have hb_not_J : b ∉ J := by
        intro hbJ
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hJ_open b hbJ
        have hmem : b + ε / 2 ∈ J := hsub (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩)
        linarith [le_csSup hbddJ hmem]
      have hb_clos : b ∈ closure J := csSup_mem_closure ⟨t₀, ht₀J⟩ hbddJ
      have : NeBot (𝓝[J] b) := mem_closure_iff_nhdsWithin_neBot.mp hb_clos
      by_cases hbI : b ∈ I
      · have hcont_b : Tendsto γ (𝓝[J] b) (𝓝 (γ b)) :=
          (hcont.continuousAt (hI_open.mem_nhds hbI)).tendsto.mono_left nhdsWithin_le_nhds
        have hγb_eq : γ b = q := tendsto_nhds_unique hcont_b hq_lim
        have hbU : b ∈ U := by rw [hU]; exact ⟨hbI, by simpa [hγb_eq] using hqM₀⟩
        obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU_open b hbU
        obtain ⟨u, huJ, hlt_u⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀J⟩ (sub_lt_self b hε)
        have hb_in_J : b ∈ J := by
          intro w hw
          rw [uIcc_of_le ht₀_le_b] at hw
          rcases le_or_gt w u with hwu | huw
          · have hw_u : w ∈ uIcc t₀ u := by
              rw [uIcc_of_le (hw.1.trans hwu)]
              exact ⟨hw.1, hwu⟩
            exact huJ hw_u
          · apply hballU
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hlt_u, huw], by linarith [hw.2]⟩
        exact hb_not_J hb_in_J
      · have hbddI : BddAbove I := ⟨b, fun s hsI ↦ by
          by_contra hsgt
          push Not at hsgt
          exact hbI (hI_ord.out ht₀I hsI ⟨ht₀_le_b, hsgt.le⟩)⟩
        have hsSup_eq : sSup I = b := by
          apply le_antisymm
          · exact csSup_le ⟨t₀, ht₀I⟩ fun s hsI ↦ by
              by_contra hsgt
              push Not at hsgt
              exact hbI (hI_ord.out ht₀I hsI ⟨ht₀_le_b, hsgt.le⟩)
          · exact csSup_le ⟨t₀, ht₀J⟩ fun s hsJ ↦ le_csSup hbddI (hJI hsJ)
        have hgt_t₀ : t₀ < b := lt_of_le_of_ne ht₀_le_b (fun h ↦ hbI (h.symm ▸ ht₀I))
        have hnhds_eq : 𝓝[I] (sSup I) = 𝓝[J] b := by
          rw [hsSup_eq]
          apply nhdsWithin_eq_nhdsWithin' (Ioi_mem_nhds hgt_t₀)
          ext s
          simp only [mem_inter_iff, mem_Ioi]
          refine ⟨fun ⟨hsI, hsgt⟩ ↦ ⟨?_, hsgt⟩, fun ⟨hsJ, hsgt⟩ ↦ ⟨hJI hsJ, hsgt⟩⟩
          have hs_lt_b : s < b := lt_of_le_of_ne
            (by rw [← hsSup_eq]; exact le_csSup hbddI hsI) (fun h ↦ hbI (h.symm ▸ hsI))
          obtain ⟨u, huJ, hs_lt_u⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀J⟩ hs_lt_b
          exact hJ_ord.out ht₀J huJ ⟨hsgt.le, hs_lt_u.le⟩
        apply hnot_ext (Or.inr ⟨q, hM₀_sub hqM₀, ?_⟩)
        rw [rightEndpointFilter_def, ite_eq_left hbddI, hnhds_eq]
        exact hq_lim
    · have hnot_bddI : ¬ BddAbove I := fun h ↦ hbddJ (h.mono hJI)
      apply hnot_ext (Or.inr ⟨q, hM₀_sub hqM₀, ?_⟩)
      rw [rightEndpointFilter_def, ite_eq_right hnot_bddI]
      exact hq_lim

private lemma finset_chain_exists_max {α : Type*} [Preorder α] {C : Set α}
    (hC : IsChain (· ≤ ·) C) {B : Finset α} (hBC : ↑B ⊆ C) {d₀ : α} (hd₀ : d₀ ∈ C) :
    ∃ m ∈ C, d₀ ≤ m ∧ ∀ x ∈ B, x ≤ m := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨d₀, hd₀, le_rfl, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | @insert a s _ ih =>
    have haC : a ∈ C := hBC (Finset.mem_insert_self a s)
    have hsC : ↑s ⊆ C := Subset.trans (Finset.subset_insert a s) hBC
    obtain ⟨m, hmC, hd₀m, hsm⟩ := ih hsC
    rcases hC.total hmC haC with hma | ham
    · refine ⟨a, haC, hd₀m.trans hma, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact le_rfl
      · exact (hsm x hxs).trans hma
    · refine ⟨m, hmC, hd₀m, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact ham
      · exact hsm x hxs

/-- **Zorn's-lemma existence of maximal globally hyperbolic developments**:
if `IsSol` is closed under nonempty chains of open extensions and `(gOf, TOf)` depend only on the
field's values at each point of $M$, then every GHD $D_0$ of Cauchy data on $S$ extends to
at least one maximal globally hyperbolic development $D_{\max} \ge D_0$. -/
theorem exists_isMaximalGHD_extending
    {IsSol : Set E → (E → F) → Prop}
    {gOf : (E → F) → E → E → E → ℝ}
    {TOf : (E → F) → E → E}
    {S : Set E}
    (hSol_chain : ∀ C : Set (OpenDevelopment E F), IsChain (· ≤ ·) C → C.Nonempty →
      (∀ D ∈ C, IsSol D.domain D.field) →
      ∀ Φ_up : E → F, (∀ D ∈ C, EqOn D.field Φ_up D.domain) →
        IsSol (⋃ D ∈ C, D.domain) Φ_up)
    (hg_loc : ∀ M : Set E, ∀ Φ₁ Φ₂ : E → F, EqOn Φ₁ Φ₂ M →
      ∀ p ∈ M, gOf Φ₁ p = gOf Φ₂ p)
    (hT_loc : ∀ M : Set E, ∀ Φ₁ Φ₂ : E → F, EqOn Φ₁ Φ₂ M →
      ∀ p ∈ M, TOf Φ₁ p = TOf Φ₂ p)
    (D₀ : OpenDevelopment E F)
    (hD₀ : IsGloballyHyperbolicDevelopment IsSol gOf TOf S D₀) :
    ∃ Dmax : OpenDevelopment E F,
      D₀ ≤ Dmax ∧ IsMaximalGHD IsSol gOf TOf S Dmax := by
  classical
  let G := {D : OpenDevelopment E F | IsGloballyHyperbolicDevelopment IsSol gOf TOf S D}
  refine zorn_le_nonempty₀ G ?_ D₀ hD₀
  intro C hCG hChain y₀ hy₀
  let M_up : Set E := ⋃ D ∈ C, D.domain
  have hM_up_open : IsOpen M_up := isOpen_biUnion fun D _ ↦ D.isOpen_domain
  let Φ_raw : E → F := fun p ↦
    if hp : ∃ D ∈ C, p ∈ D.domain then (Classical.choose hp).field p else 0
  let D_up : OpenDevelopment E F :=
    { domain := M_up
      isOpen_domain := hM_up_open
      field := Φ_raw
      field_eq_zero_off := fun p hp ↦ by
        have hne : ¬ ∃ D ∈ C, p ∈ D.domain := by
          rintro ⟨D, hDC, hpD⟩; exact hp (mem_biUnion hDC hpD)
        simp [Φ_raw, hne] }
  have hEqOn : ∀ D ∈ C, EqOn D.field D_up.field D.domain := by
    intro D hDC p hpD
    have hex : ∃ D' ∈ C, p ∈ D'.domain := ⟨D, hDC, hpD⟩
    change D.field p = Φ_raw p
    simp only [Φ_raw, dite_eq_left hex]
    set D' := Classical.choose hex
    rcases Classical.choose_spec hex with ⟨hD'C, hpD'⟩
    rcases hChain.total hDC hD'C with hle | hge
    · exact hle.2 hpD
    · exact (hge.2 hpD').symm
  have hSol_up : IsSol D_up.domain D_up.field :=
    hSol_chain C hChain ⟨y₀, hy₀⟩ (fun D hDC ↦ (hCG hDC).1) D_up.field hEqOn
  have hS_up : S ⊆ D_up.domain :=
    (hCG hy₀).2.1.trans (subset_biUnion_of_mem hy₀)
  have hCauchy_up : IsOpenCauchyHypersurface (gOf D_up.field) (TOf D_up.field) D_up.domain S := by
    refine ⟨hS_up, fun I γ hγ ↦ ?_⟩
    rcases hγ with ⟨hInext, horient⟩
    rcases hInext.1.2.2 with ⟨t₀, ht₀I⟩
    have hγt₀ : γ t₀ ∈ M_up := hInext.2.1 ht₀I
    rcases mem_iUnion₂.mp hγt₀ with ⟨D₁, hD₁C, ht₀D₁⟩
    have hcontI : ContinuousOn γ I := by
      rcases horient with hfut | hpast
      · exact hfut.1
      · exact hpast.1
    have hsub₁ := maximalOpenSubinterval_inextendible hInext hcontI D₁.isOpen_domain
      (subset_biUnion_of_mem hD₁C) ht₀I ht₀D₁ rfl
    set J₁ := {s : ℝ | uIcc t₀ s ⊆ I ∩ γ ⁻¹' D₁.domain}
    have hJ₁_sub_I : J₁ ⊆ I := fun _ hs ↦ (hsub₁.2.1 hs).1
    have htimeJ₁ : IsTimeOrientedTimelikeCurveIn (gOf D₁.field) (TOf D₁.field) D₁.domain J₁ γ := by
      refine ⟨hsub₁.2.2, ?_⟩
      rcases horient with hfut | hpast
      · left
        refine hfut.mono_open hInext.1.1 hsub₁.2.2.1.1 hJ₁_sub_I ?_
        intro t htJ v hv
        have htD₁ : γ t ∈ D₁.domain := (hsub₁.2.1 htJ).2
        have hg_eq := hg_loc D₁.domain D₁.field D_up.field (hEqOn D₁ hD₁C) (γ t) htD₁
        have hT_eq := hT_loc D₁.domain D₁.field D_up.field (hEqOn D₁ hD₁C) (γ t) htD₁
        simpa [IsTimelikeVec, hg_eq, hT_eq] using hv
      · right
        refine hpast.mono_open hInext.1.1 hsub₁.2.2.1.1 hJ₁_sub_I ?_
        intro t htJ v hv
        have htD₁ : γ t ∈ D₁.domain := (hsub₁.2.1 htJ).2
        have hg_eq := hg_loc D₁.domain D₁.field D_up.field (hEqOn D₁ hD₁C) (γ t) htD₁
        have hT_eq := hT_loc D₁.domain D₁.field D_up.field (hEqOn D₁ hD₁C) (γ t) htD₁
        simpa [IsTimelikeVec, hg_eq, hT_eq] using hv
    obtain ⟨t_hit, ⟨ht_hitJ, hγ_hit⟩, _⟩ := (hCG hD₁C).2.2 J₁ γ htimeJ₁
    refine ⟨t_hit, ⟨hJ₁_sub_I ht_hitJ, hγ_hit⟩, ?_⟩
    intro s ⟨hsI, hγs⟩
    by_contra hne
    set A := min s t_hit
    set B := max s t_hit
    have hAB_lt : A < B := min_lt_max.mpr hne
    have hAI : A ∈ I := by
      dsimp only [A]
      rcases min_choice s t_hit with h | h <;> rw [h]
      · exact hsI
      · exact hJ₁_sub_I ht_hitJ
    have hBI : B ∈ I := by
      dsimp only [B]
      rcases max_choice s t_hit with h | h <;> rw [h]
      · exact hsI
      · exact hJ₁_sub_I ht_hitJ
    have hIcc_sub_I : Icc A B ⊆ I := fun _ hw ↦ hInext.1.2.1.out hAI hBI hw
    have hK_comp : IsCompact (γ '' Icc A B) :=
      isCompact_Icc.image_of_continuousOn (hcontI.mono hIcc_sub_I)
    have hcover : γ '' Icc A B ⊆ ⋃ D : {D // D ∈ C}, D.1.domain := by
      rintro _ ⟨w, hw, rfl⟩
      rcases mem_iUnion₂.mp (hInext.2.1 (hIcc_sub_I hw)) with ⟨D, hDC, hpD⟩
      exact mem_iUnion.mpr ⟨⟨D, hDC⟩, hpD⟩
    obtain ⟨F_cov, hF_cov⟩ := hK_comp.elim_finite_subcover (fun D : {D // D ∈ C} ↦ D.1.domain)
      (fun D ↦ D.1.isOpen_domain) hcover
    let F_set : Finset (OpenDevelopment E F) := F_cov.image Subtype.val
    have hF_sub_C : ↑F_set ⊆ C := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨x, _, rfl⟩
      exact x.2
    obtain ⟨D₂, hD₂C, _, hF_le⟩ := finset_chain_exists_max hChain hF_sub_C hy₀
    have hIcc_in_D₂ : Icc A B ⊆ I ∩ γ ⁻¹' D₂.domain := by
      intro w hw
      refine ⟨hIcc_sub_I hw, ?_⟩
      have hmem := hF_cov ⟨w, hw, rfl⟩
      rcases mem_iUnion₂.mp hmem with ⟨x, hxF, hγx⟩
      exact (hF_le x.1 (Finset.mem_image_of_mem Subtype.val hxF)).1 hγx
    have hAD₂ : γ A ∈ D₂.domain := (hIcc_in_D₂ ⟨le_rfl, hAB_lt.le⟩).2
    have hsub₂ := maximalOpenSubinterval_inextendible hInext hcontI D₂.isOpen_domain
      (subset_biUnion_of_mem hD₂C) hAI hAD₂ rfl
    set J₂ := {w : ℝ | uIcc A w ⊆ I ∩ γ ⁻¹' D₂.domain}
    have hAJ₂ : A ∈ J₂ := hsub₂.1
    have hBJ₂ : B ∈ J₂ := by
      change uIcc A B ⊆ I ∩ γ ⁻¹' D₂.domain
      rwa [uIcc_of_le hAB_lt.le]
    have hJ₂_sub_I : J₂ ⊆ I := fun _ hw ↦ (hsub₂.2.1 hw).1
    have htimeJ₂ : IsTimeOrientedTimelikeCurveIn (gOf D₂.field) (TOf D₂.field) D₂.domain J₂ γ := by
      refine ⟨hsub₂.2.2, ?_⟩
      rcases horient with hfut | hpast
      · left
        refine hfut.mono_open hInext.1.1 hsub₂.2.2.1.1 hJ₂_sub_I ?_
        intro t htJ v hv
        have htD₂ : γ t ∈ D₂.domain := (hsub₂.2.1 htJ).2
        have hg_eq := hg_loc D₂.domain D₂.field D_up.field (hEqOn D₂ hD₂C) (γ t) htD₂
        have hT_eq := hT_loc D₂.domain D₂.field D_up.field (hEqOn D₂ hD₂C) (γ t) htD₂
        simpa [IsTimelikeVec, hg_eq, hT_eq] using hv
      · right
        refine hpast.mono_open hInext.1.1 hsub₂.2.2.1.1 hJ₂_sub_I ?_
        intro t htJ v hv
        have htD₂ : γ t ∈ D₂.domain := (hsub₂.2.1 htJ).2
        have hg_eq := hg_loc D₂.domain D₂.field D_up.field (hEqOn D₂ hD₂C) (γ t) htD₂
        have hT_eq := hT_loc D₂.domain D₂.field D_up.field (hEqOn D₂ hD₂C) (γ t) htD₂
        simpa [IsTimelikeVec, hg_eq, hT_eq] using hv
    have hγA_S : γ A ∈ S := by
      dsimp only [A]
      rcases min_choice s t_hit with h | h <;> rw [h]
      · exact hγs
      · exact hγ_hit
    have hγB_S : γ B ∈ S := by
      dsimp only [B]
      rcases max_choice s t_hit with h | h <;> rw [h]
      · exact hγs
      · exact hγ_hit
    obtain ⟨u_uniq, _, huniq⟩ := (hCG hD₂C).2.2 J₂ γ htimeJ₂
    have hAu := huniq A ⟨hAJ₂, hγA_S⟩
    have hBu := huniq B ⟨hBJ₂, hγB_S⟩
    exact hAB_lt.ne (hAu.trans hBu.symm)
  refine ⟨D_up, ⟨hSol_up, hCauchy_up⟩, fun D hDC ↦ ⟨subset_biUnion_of_mem hDC, hEqOn D hDC⟩⟩

end NormedDevelopments

end MaximalDevelopments

end LorentzianGeometry
