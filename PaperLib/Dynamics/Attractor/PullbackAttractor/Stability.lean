module

public import PaperLib.Dynamics.Attractor.PullbackAttractor.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Dynamics.Semigroup.EventualSemiflow
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Local versus Global Pullback Attraction, Lyapunov Stability, and Connected Pullback Attractors

This module establishes the fundamental permanence, stability, instability, and existence theorems
for non-autonomous processes and pullback attractors:
1. Global forwards attraction with bounded fibers implies local forwards attraction
   (`PaperLib.Dynamics.IsForwardsAttractingOn.isLocallyForwardsAttractingOn`), and global pullback
   attraction implies local pullback attraction whenever either the domain $D$ is bounded
   (`PaperLib.Dynamics.IsPullbackAttractingOn.isLocallyPullbackAttractingOn_of_isBounded`) or some
   past union $\bigcup_{s \le T} A(s)$ is bounded, by
   `PaperLib.Dynamics.IsPullbackAttractingOn.isLocallyPullbackAttractingOn_of_isBounded_iUnion_Iic`.
2. On the unbounded domain $D = \mathbb{R}$, the explicit order-preserving piecewise-exponential
   drift process `PaperLib.Dynamics.driftPiecewiseProcess` possesses a complete orbit
   $\gamma(t) = -t$ that is globally pullback attracting yet fails to be locally pullback
   attracting (`PaperLib.Dynamics.isPullbackAttractingOn_driftPiecewiseProcess`,
   `PaperLib.Dynamics.not_isLocallyPullbackAttractingOn_driftPiecewiseProcess`).
3. Every locally pullback attracting complete orbit of a continuous process on an arbitrary
   pseudometric space is pullback Lyapunov stable (in `PaperLib.Dynamics`,
   `IsProcessOn.isPullbackLyapunovStableOn_singleton_of_isLocallyPullbackAttractingOn`).
4. Every asymptotically unstable family is neither pullback Lyapunov stable nor locally pullback
   attracting (`PaperLib.Dynamics.IsAsymptoticallyUnstableOn.not_isPullbackLyapunovStableOn`,
   `PaperLib.Dynamics.IsAsymptoticallyUnstableOn.not_isLocallyPullbackAttractingOn`), together
   with a backward-orbit convergence criterion for asymptotic instability
   (`PaperLib.Dynamics.isAsymptoticallyUnstableOn_of_exists_backward_orbit`).
5. The Langa–Suárez connected pullback attractor theorem for processes admitting a compact
   pullback-absorbing family $\{K(t)\}_{t \in \mathbb{R}}$
   (`PaperLib.Dynamics.pullbackOmegaLimit`, `PaperLib.Dynamics.pullbackConnectedAttractor`,
   `PaperLib.Dynamics.pullbackConnectedAttractor_spec`), together with its specialization to
   nonempty convex subsets of finite-dimensional real normed spaces via Carathéodory compactness
   of convex hulls (`PaperLib.Dynamics.pullbackConnectedAttractor_spec_of_convex`).

## Main declarations

- `PaperLib.Dynamics.IsForwardsAttractingOn.isLocallyForwardsAttractingOn`,
  `PaperLib.Dynamics.IsPullbackAttractingOn.isLocallyPullbackAttractingOn_of_isBounded`,
  `PaperLib.Dynamics.IsPullbackAttractingOn.isLocallyPullbackAttractingOn_of_isBounded_iUnion_Iic`:
  sufficient conditions passing from global attraction to local attraction.
- `PaperLib.Dynamics.driftPiecewiseProcess`,
  `PaperLib.Dynamics.isOrderPreservingProcessOn_driftPiecewiseProcess`,
  `PaperLib.Dynamics.isCompleteOrbitOn_driftPiecewiseProcess`,
  `PaperLib.Dynamics.isPullbackAttractingOn_driftPiecewiseProcess`,
  `PaperLib.Dynamics.not_isLocallyPullbackAttractingOn_driftPiecewiseProcess`: explicit
  unbounded-domain counterexample separating global and local pullback attraction.
- `IsProcessOn.isPullbackLyapunovStableOn_singleton_of_isLocallyPullbackAttractingOn` (in
  `PaperLib.Dynamics`): pullback Lyapunov stability of locally pullback attracting complete orbits.
- `PaperLib.Dynamics.IsAsymptoticallyUnstableOn.not_isPullbackLyapunovStableOn`,
  `PaperLib.Dynamics.IsAsymptoticallyUnstableOn.not_isLocallyPullbackAttractingOn`,
  `PaperLib.Dynamics.isAsymptoticallyUnstableOn_of_exists_backward_orbit`: asymptotic instability
  obstructions and backward-orbit criterion.
- `PaperLib.Dynamics.pullbackOmegaLimit`, `PaperLib.Dynamics.pullbackConnectedAttractor`,
  `PaperLib.Dynamics.pullbackConnectedAttractor_spec`,
  `PaperLib.Dynamics.pullbackConnectedAttractor_spec_of_convex`: Langa–Suárez connected pullback
  attractor existence, strict invariance, and compact pullback attraction.

- `\label{prop:pa-stab-forwards-to-local}`
  `PaperLib.Dynamics.IsForwardsAttractingOn.isLocallyForwardsAttractingOn`.
- `\label{prop:pa-stab-bounded-pullback}`
  `PaperLib.Dynamics.IsPullbackAttractingOn.isLocallyPullbackAttractingOn_of_isBounded`.
- `\label{prop:pa-stab-unbounded-counterexample}`
  `PaperLib.Dynamics.driftPiecewiseProcess`,
  `PaperLib.Dynamics.isOrderPreservingProcessOn_driftPiecewiseProcess`,
  `PaperLib.Dynamics.isCompleteOrbitOn_driftPiecewiseProcess`,
  `PaperLib.Dynamics.isPullbackAttractingOn_driftPiecewiseProcess`,
  `PaperLib.Dynamics.not_isLocallyPullbackAttractingOn_driftPiecewiseProcess`.
- `\label{prop:pa-stab-past-bounded}`
  `PaperLib.Dynamics.IsPullbackAttractingOn.isLocallyPullbackAttractingOn_of_isBounded_iUnion_Iic`.
- `\label{thm:pa-stab-lyapunov}`
  (in `PaperLib.Dynamics`):
  `IsProcessOn.isPullbackLyapunovStableOn_singleton_of_isLocallyPullbackAttractingOn`.
- `\label{prop:pa-stab-instability}`
  `PaperLib.Dynamics.IsAsymptoticallyUnstableOn.not_isPullbackLyapunovStableOn`,
  `PaperLib.Dynamics.IsAsymptoticallyUnstableOn.not_isLocallyPullbackAttractingOn`,
  `PaperLib.Dynamics.isAsymptoticallyUnstableOn_of_exists_backward_orbit`.
- `\label{thm:pa-stab-connected-attractor}` and
  `\label{cor:pa-stab-connected-attractor-convex}`
  `PaperLib.Dynamics.pullbackOmegaLimit`,
  `PaperLib.Dynamics.mem_pullbackOmegaLimit_iff_seq`,
  `PaperLib.Dynamics.pullbackConnectedAttractor`,
  `PaperLib.Dynamics.isCompact_pullbackConnectedAttractor`,
  `PaperLib.Dynamics.nonempty_pullbackConnectedAttractor`,
  `PaperLib.Dynamics.isConnected_pullbackConnectedAttractor`,
  `PaperLib.Dynamics.isProcessInvariantOn_pullbackConnectedAttractor`,
  `PaperLib.Dynamics.isCompactPullbackAttractingOn_pullbackConnectedAttractor`,
  `PaperLib.Dynamics.pullbackConnectedAttractor_spec`,
  `PaperLib.Dynamics.exists_isCompact_isConnected_superset_of_convex`,
  `PaperLib.Dynamics.pullbackConnectedAttractor_spec_of_convex`.
-/

public section

open Set Filter Bornology
open scoped ENNReal

namespace PaperLib.Dynamics

/-! ### Passage from global attraction to local attraction -/

section GlobalToLocal

variable {X : Type*} [PseudoMetricSpace X]

/-- If a family $A$ is forwards attracting on $D$ and each fiber $A(s)$ is bounded, then $A$ is
locally forwards attracting on $D$. -/
theorem IsForwardsAttractingOn.isLocallyForwardsAttractingOn {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} (h : IsForwardsAttractingOn S D A) (hbdd : ∀ s, Bornology.IsBounded (A s)) :
    IsLocallyForwardsAttractingOn S D A := by
  rw [isForwardsAttractingOn_iff] at h
  rw [isLocallyForwardsAttractingOn_iff]
  exact ⟨h.1, fun s ↦ ⟨1, zero_lt_one,
    h.2 (Metric.thickening 1 (A s) ∩ D) inter_subset_right
      ((hbdd s).thickening.subset inter_subset_left) s⟩⟩

/-- If the domain $D$ is bounded, every pullback attracting family $A$ on $D$ is locally pullback
attracting on $D$. -/
theorem IsPullbackAttractingOn.isLocallyPullbackAttractingOn_of_isBounded {S : ℝ → ℝ → X → X}
    {D : Set X} {A : ℝ → Set X} (hD : Bornology.IsBounded D)
    (h : IsPullbackAttractingOn S D A) : IsLocallyPullbackAttractingOn S D A := by
  rw [isPullbackAttractingOn_iff] at h
  rw [isLocallyPullbackAttractingOn_iff]
  refine ⟨h.1, 1, zero_lt_one, fun t ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.2 D Subset.rfl hD t) (fun _ ↦ zero_le) fun s ↦ ?_
  exact Metric.hausdorffESemidist_mono_left (image_mono inter_subset_right)

/-- If a family $A$ is pullback attracting on $D$ and there exists $T \in \mathbb{R}$ such that the
past union $\bigcup_{s \le T} A(s)$ is bounded, then $A$ is locally pullback attracting on $D$. -/
theorem IsPullbackAttractingOn.isLocallyPullbackAttractingOn_of_isBounded_iUnion_Iic
    {S : ℝ → ℝ → X → X} {D : Set X} {A : ℝ → Set X} (h : IsPullbackAttractingOn S D A)
    (hbdd : ∃ T : ℝ, Bornology.IsBounded (⋃ s ≤ T, A s)) :
    IsLocallyPullbackAttractingOn S D A := by
  rcases hbdd with ⟨T, hT⟩
  rw [isPullbackAttractingOn_iff] at h
  rw [isLocallyPullbackAttractingOn_iff]
  let B : Set X := Metric.thickening 1 (⋃ s ≤ T, A s) ∩ D
  have hB_bdd : Bornology.IsBounded B := hT.thickening.subset inter_subset_left
  refine ⟨h.1, 1, zero_lt_one, fun t ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.2 B inter_subset_right hB_bdd t) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_le_atBot T] with s hs
  have hA_sub : A s ⊆ ⋃ r ≤ T, A r := fun y hy ↦ mem_iUnion₂.mpr ⟨s, hs, hy⟩
  have h_sub : Metric.thickening 1 (A s) ∩ D ⊆ B :=
    inter_subset_inter_left D (Metric.thickening_subset_of_subset 1 hA_sub)
  exact Metric.hausdorffESemidist_mono_left (image_mono h_sub)

end GlobalToLocal

/-! ### Explicit unbounded-domain counterexample on `ℝ` -/

section UnboundedCounterexample

/-- Explicit piecewise-exponential drift process on $\mathbb{R}$ defined by
$S(t, s)x = -t + e^{-(t - s)}(x + s)$ for $x + s \le 0$ and $-t + (x + s)$ for $x + s > 0$. -/
@[expose]
noncomputable def driftPiecewiseProcess (t s x : ℝ) : ℝ :=
  -t + if x + s ≤ 0 then Real.exp (-(t - s)) * (x + s) else x + s

/-- Function-level definitional equality for `PaperLib.Dynamics.driftPiecewiseProcess`. -/
lemma driftPiecewiseProcess_def :
    driftPiecewiseProcess = fun t s x ↦
      -t + if x + s ≤ 0 then Real.exp (-(t - s)) * (x + s) else x + s :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.driftPiecewiseProcess`. -/
@[simp, grind =]
lemma driftPiecewiseProcess_apply (t s x : ℝ) :
    driftPiecewiseProcess t s x =
      -t + if x + s ≤ 0 then Real.exp (-(t - s)) * (x + s) else x + s :=
  rfl

/-- Branch-free representation of `PaperLib.Dynamics.driftPiecewiseProcess` via `min` and `max`. -/
lemma driftPiecewiseProcess_eq_min_max (t s x : ℝ) :
    driftPiecewiseProcess t s x =
      -t + (Real.exp (-(t - s)) * min (x + s) 0 + max (x + s) 0) := by
  rw [driftPiecewiseProcess_apply]
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h, add_zero]
  · push Not at h
    rw [min_eq_right h.le, max_eq_left h.le, mul_zero, zero_add]

/-- `PaperLib.Dynamics.driftPiecewiseProcess` is an order-preserving continuous process on
$\mathbb{R}$. -/
theorem isOrderPreservingProcessOn_driftPiecewiseProcess :
    IsOrderPreservingProcessOn driftPiecewiseProcess Set.univ := by
  rw [isOrderPreservingProcessOn_iff, isProcessOn_iff]
  refine ⟨⟨?_, fun _ _ _ ↦ mapsTo_univ _ _, ?_, ?_⟩, ?_⟩
  · intro t x _
    rw [driftPiecewiseProcess_eq_min_max, sub_self, neg_zero, Real.exp_zero, one_mul,
      min_add_max, add_zero]
    ring
  · intro t τ s _ _ x _
    simp only [driftPiecewiseProcess_apply]
    by_cases h : x + s ≤ 0
    · have hτ : -τ + (if x + s ≤ 0 then Real.exp (-(τ - s)) * (x + s) else x + s) + τ =
          Real.exp (-(τ - s)) * (x + s) := by
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
        ring
      have h_le : Real.exp (-(τ - s)) * (x + s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h
      rw [hτ, ite_eq_left_iff.mpr fun h' ↦ absurd h_le h',
        ite_eq_left_iff.mpr fun h' ↦ absurd h h', ← mul_assoc, ← Real.exp_add]
      congr 3
      ring
    · have hτ : -τ + (if x + s ≤ 0 then Real.exp (-(τ - s)) * (x + s) else x + s) + τ =
          x + s := by
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
        ring
      rw [hτ, ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
  · have h_eq : (fun p : ℝ × ℝ × ℝ ↦ driftPiecewiseProcess p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦
          -p.1 + (Real.exp (-(p.1 - p.2.1)) * min (p.2.2 + p.2.1) 0 +
            max (p.2.2 + p.2.1) 0) := by
      ext p
      exact driftPiecewiseProcess_eq_min_max p.1 p.2.1 p.2.2
    rw [h_eq]
    exact (Continuous.add (by fun_prop)
      (Continuous.add (Continuous.mul (Real.continuous_exp.comp (by fun_prop))
        (Continuous.min (by fun_prop) continuous_const))
        (Continuous.max (by fun_prop) continuous_const))).continuousOn
  · intro t s _ x y _ _ hxy
    rw [driftPiecewiseProcess_eq_min_max, driftPiecewiseProcess_eq_min_max]
    have hxs : x + s ≤ y + s := add_le_add hxy le_rfl
    exact add_le_add le_rfl
      (add_le_add
        (mul_le_mul_of_nonneg_left (min_le_min_right 0 hxs) (Real.exp_pos _).le)
        (max_le_max_right 0 hxs))

/-- The drifting curve $t \mapsto -t$ is a complete orbit of
`PaperLib.Dynamics.driftPiecewiseProcess` on $\mathbb{R}$. -/
theorem isCompleteOrbitOn_driftPiecewiseProcess :
    IsCompleteOrbitOn driftPiecewiseProcess Set.univ (fun t ↦ -t) := by
  rw [isCompleteOrbitOn_iff]
  refine ⟨fun _ ↦ trivial, fun t s _ ↦ ?_⟩
  simp

/-- The singleton family $t \mapsto \{-t\}$ is globally pullback attracting on $\mathbb{R}$ under
`PaperLib.Dynamics.driftPiecewiseProcess`. -/
theorem isPullbackAttractingOn_driftPiecewiseProcess :
    IsPullbackAttractingOn driftPiecewiseProcess Set.univ (fun t ↦ {-t}) := by
  rw [isPullbackAttractingOn_singleton_iff]
  intro B _ hB t ε hε
  rcases hB.subset_closedBall 0 with ⟨R, hR⟩
  let M : ℝ := max R 0
  have h1 : Tendsto (fun u : ℝ ↦ M * Real.exp (-u)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h_lim :
      Tendsto (fun s : ℝ ↦ Real.exp (-t) * ((M + -s) * Real.exp (-(-s)))) atBot (nhds 0) := by
    have h_sum : Tendsto (fun u : ℝ ↦ M * Real.exp (-u) + u * Real.exp (-u)) atTop (nhds 0) := by
      simpa using h1.add h2
    have h_eq : (fun u : ℝ ↦ (M + u) * Real.exp (-u)) =
        fun u ↦ M * Real.exp (-u) + u * Real.exp (-u) := by
      ext u; ring
    rw [← mul_zero (Real.exp (-t))]
    exact tendsto_const_nhds.mul ((h_eq ▸ h_sum).comp tendsto_neg_atBot_atTop)
  filter_upwards [eventually_le_atBot (-M), (tendsto_order.mp h_lim).2 ε hε] with s hsM hs_lt x hx
  have hxM : |x| ≤ M := (by simpa [Real.dist_eq] using hR hx : |x| ≤ R).trans (le_max_left R 0)
  have hM0 : 0 ≤ M := le_max_right R 0
  have hxs_le : x + s ≤ 0 := by linarith [(le_abs_self x).trans hxM]
  have hs_nonpos : s ≤ 0 := by linarith
  have habs_xs : |x + s| ≤ M + -s := by
    calc
      |x + s| ≤ |x| + |s| := abs_add_le x s
      _ ≤ M + -s := add_le_add hxM (by rw [abs_of_nonpos hs_nonpos])
  calc
    dist (driftPiecewiseProcess t s x) (-t)
      = Real.exp (-(t - s)) * |x + s| := by
          have hsub : -t + (Real.exp (-(t - s)) * (x + s)) - -t =
              Real.exp (-(t - s)) * (x + s) := by ring
          rw [driftPiecewiseProcess_apply, ite_eq_left_iff.mpr fun h' ↦ absurd hxs_le h',
            Real.dist_eq, hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ = Real.exp (-t) * (|x + s| * Real.exp (-(-s))) := by
          have hexp : Real.exp (-(t - s)) = Real.exp (-t) * Real.exp (-(-s)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp]
          ring
    _ ≤ Real.exp (-t) * ((M + -s) * Real.exp (-(-s))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right habs_xs (Real.exp_pos _).le) (Real.exp_pos _).le
    _ < ε := hs_lt

/-- Despite being globally pullback attracting on $\mathbb{R}$, the complete orbit
$t \mapsto \{-t\}$ is not locally pullback attracting on $\mathbb{R}$ under
`PaperLib.Dynamics.driftPiecewiseProcess`. -/
theorem not_isLocallyPullbackAttractingOn_driftPiecewiseProcess :
    ¬ IsLocallyPullbackAttractingOn driftPiecewiseProcess Set.univ (fun t ↦ {-t}) := by
  rw [isLocallyPullbackAttractingOn_singleton_iff]
  rintro ⟨δ, hδ, h⟩
  rcases (h 0 (δ / 2) (half_pos hδ)).exists with ⟨s, hs⟩
  let x : ℝ := -s + δ / 2
  have hx_dist : dist x (-s) < δ := by
    have hsub : x - -s = δ / 2 := by ring
    rw [Real.dist_eq, hsub, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have h_lt := hs x trivial hx_dist
  have hxs_pos : ¬ x + s ≤ 0 := by
    have hsum : x + s = δ / 2 := by ring
    rw [hsum]
    exact not_le.mpr (half_pos hδ)
  have h_val : dist (driftPiecewiseProcess 0 s x) (-0) = δ / 2 := by
    have hsum : x + s = δ / 2 := by ring
    have hsub : -(0 : ℝ) + (δ / 2) - -(0 : ℝ) = δ / 2 := by ring
    rw [driftPiecewiseProcess_apply, ite_eq_right_iff.mpr fun h' ↦ absurd h' hxs_pos,
      hsum, Real.dist_eq, hsub]
    exact abs_of_pos (half_pos hδ)
  linarith

end UnboundedCounterexample

/-! ### Pullback Lyapunov stability and asymptotic instability -/

section StabilityAndInstability

variable {X : Type*} [PseudoMetricSpace X]

/-- Every locally pullback attracting complete orbit of a continuous process $S$ on $D$ is pullback
Lyapunov stable on $D$. -/
theorem IsProcessOn.isPullbackLyapunovStableOn_singleton_of_isLocallyPullbackAttractingOn
    {S : ℝ → ℝ → X → X} {D : Set X} {γ : ℝ → X} (hS : IsProcessOn S D)
    (hγ : IsCompleteOrbitOn S D γ)
    (hattr : IsLocallyPullbackAttractingOn S D (fun t ↦ {γ t})) :
    IsPullbackLyapunovStableOn S D (fun t ↦ {γ t}) := by
  rw [isLocallyPullbackAttractingOn_singleton_iff] at hattr
  rw [isPullbackLyapunovStableOn_singleton_iff]
  rcases hattr with ⟨δ₁, hδ₁, hattr⟩
  intro t ε hε
  rcases eventually_atBot.mp (hattr t ε hε) with ⟨T₁, hT₁⟩
  let T : ℝ := min T₁ t
  have hTt : T ≤ t := min_le_right T₁ t
  have hTT₁ : T ≤ T₁ := min_le_left T₁ t
  let E : Set (ℝ × X) := {q | q.1 ≤ t ∧ q.2 ∈ D}
  have hf_cont : ContinuousOn (fun q : ℝ × X ↦ S t q.1 q.2) E := hS.continuousOn_snd_Iic t
  have hγ_cont : Continuous γ := hS.continuous_of_isCompleteOrbitOn hγ
  have h_loc : ∀ s₀ : Icc T t, ∃ η > 0, ∃ μ > 0, μ ≤ η ∧
      (∀ q ∈ E, dist q (s₀.1, γ s₀.1) < η → dist (S t q.1 q.2) (γ t) < ε) ∧
      ∀ s : ℝ, dist s s₀.1 < μ → dist (γ s) (γ s₀.1) < η / 2 := by
    intro s₀
    have hs₀E : (s₀.1, γ s₀.1) ∈ E := ⟨s₀.2.2, hγ.mem s₀.1⟩
    have hf_val : S t s₀.1 (γ s₀.1) = γ t := hγ.map_eq s₀.2.2
    rcases Metric.continuousWithinAt_iff.mp (hf_cont (s₀.1, γ s₀.1) hs₀E) ε hε with
      ⟨η, hη, hη_ball⟩
    rcases Metric.continuousAt_iff.mp hγ_cont.continuousAt (η / 2) (half_pos hη) with
      ⟨ν, hν, hν_ball⟩
    exact ⟨η, hη, min η ν, lt_min hη hν, min_le_left η ν,
      fun q hq hqd ↦ hf_val ▸ hη_ball hq hqd,
      fun s hsd ↦ hν_ball (lt_of_lt_of_le hsd (min_le_right η ν))⟩
  choose η hη_pos μ hμ_pos hμ_le_η hη_spec hγ_spec using h_loc
  have h_cov : Icc T t ⊆ ⋃ s₀ : Icc T t, Metric.ball s₀.1 (μ s₀) := fun s hs ↦
    mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hμ_pos ⟨s, hs⟩)⟩
  rcases isCompact_Icc.elim_finite_subcover (fun s₀ : Icc T t ↦ Metric.ball s₀.1 (μ s₀))
      (fun _ ↦ Metric.isOpen_ball) h_cov with ⟨F, hF_cov⟩
  have htIcc : t ∈ Icc T t := ⟨hTt, le_rfl⟩
  have hF_ne : F.Nonempty := by
    rcases mem_iUnion₂.mp (hF_cov htIcc) with ⟨s₀, hs₀F, -⟩
    exact ⟨s₀, hs₀F⟩
  let δ₂ : ℝ := F.inf' hF_ne (fun s₀ ↦ η s₀ / 2)
  have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff hF_ne).mpr fun s₀ _ ↦ half_pos (hη_pos s₀)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂_pos, fun s hst x hxD hxd ↦ ?_⟩
  by_cases hsT : s ≤ T
  · exact (hT₁ s (hsT.trans hTT₁) x hxD (lt_of_lt_of_le hxd (min_le_left δ₁ δ₂))).le
  · have hsIcc : s ∈ Icc T t := ⟨(not_le.mp hsT).le, hst⟩
    rcases mem_iUnion₂.mp (hF_cov hsIcc) with ⟨s₀, hs₀F, hs_ball⟩
    rw [Metric.mem_ball] at hs_ball
    have hxd_η : dist x (γ s₀.1) < η s₀ := by
      have h1 : dist x (γ s) < η s₀ / 2 :=
        lt_of_lt_of_le (lt_of_lt_of_le hxd (min_le_right δ₁ δ₂))
          (Finset.inf'_le (f := fun r : Icc T t ↦ η r / 2) hs₀F)
      have h2 : dist (γ s) (γ s₀.1) < η s₀ / 2 := hγ_spec s₀ s hs_ball
      linarith [dist_triangle x (γ s) (γ s₀.1)]
    have hq_dist : dist (s, x) (s₀.1, γ s₀.1) < η s₀ :=
      max_lt (lt_of_lt_of_le hs_ball (hμ_le_η s₀)) hxd_η
    exact (hη_spec s₀ (s, x) ⟨hst, hxD⟩ hq_dist).le

/-- No asymptotically unstable family on $D$ can be pullback Lyapunov stable on $D$. -/
theorem IsAsymptoticallyUnstableOn.not_isPullbackLyapunovStableOn {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} (h : IsAsymptoticallyUnstableOn S D A) :
    ¬ IsPullbackLyapunovStableOn S D A := by
  rw [isAsymptoticallyUnstableOn_iff] at h
  rw [isPullbackLyapunovStableOn_iff]
  rintro ⟨_, hstab⟩
  rcases h with ⟨t₀, ε₀, hε₀, hunst⟩
  rcases hstab t₀ (ε₀ / 2) (half_pos hε₀) with ⟨δ, hδ, hδ_spec⟩
  rcases hunst δ hδ t₀ with ⟨s, hs, x₀, hx₀D, hx₀_in, hx₀_out⟩
  have hst₀ : s ≤ t₀ := hs.trans (min_le_right t₀ t₀)
  have hx₀_mem : S t₀ s x₀ ∈ S t₀ s '' (Metric.thickening δ (A s) ∩ D) :=
    ⟨x₀, ⟨Metric.mem_thickening_iff_infEDist_lt.mpr hx₀_in, hx₀D⟩, rfl⟩
  have hle : ENNReal.ofReal ε₀ ≤ ENNReal.ofReal (ε₀ / 2) :=
    hx₀_out.trans ((Metric.infEDist_le_hausdorffESemidist hx₀_mem).trans (hδ_spec s hst₀))
  exact not_lt_of_ge hle ((ENNReal.ofReal_lt_ofReal_iff hε₀).mpr (half_lt_self hε₀))

/-- No asymptotically unstable family on $D$ can be locally pullback attracting on $D$. -/
theorem IsAsymptoticallyUnstableOn.not_isLocallyPullbackAttractingOn {S : ℝ → ℝ → X → X}
    {D : Set X} {A : ℝ → Set X} (h : IsAsymptoticallyUnstableOn S D A) :
    ¬ IsLocallyPullbackAttractingOn S D A := by
  rw [isAsymptoticallyUnstableOn_iff] at h
  rw [isLocallyPullbackAttractingOn_iff]
  rintro ⟨_, δ, hδ, hattr⟩
  rcases h with ⟨t₀, ε₀, hε₀, hunst⟩
  have hev := (ENNReal.tendsto_nhds_zero.mp (hattr t₀)) (ENNReal.ofReal (ε₀ / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hε₀))
  rcases eventually_atBot.mp hev with ⟨T, hT⟩
  rcases hunst δ hδ T with ⟨s, hs, x₀, hx₀D, hx₀_in, hx₀_out⟩
  have hsT : s ≤ T := hs.trans (min_le_left T t₀)
  have hx₀_mem : S t₀ s x₀ ∈ S t₀ s '' (Metric.thickening δ (A s) ∩ D) :=
    ⟨x₀, ⟨Metric.mem_thickening_iff_infEDist_lt.mpr hx₀_in, hx₀D⟩, rfl⟩
  have hle : ENNReal.ofReal ε₀ ≤ ENNReal.ofReal (ε₀ / 2) :=
    hx₀_out.trans ((Metric.infEDist_le_hausdorffESemidist hx₀_mem).trans (hT s hsT))
  exact not_lt_of_ge hle ((ENNReal.ofReal_lt_ofReal_iff hε₀).mpr (half_lt_self hε₀))

/-- Backward-orbit criterion for asymptotic instability: if some state $x_1$ at positive extended
distance from $A(t_0)$ admits preimages $u(s) \in D$ with $S(t_0, s)u(s) = x_1$ eventually as
$s \to -\infty$ and $\lim_{s \to -\infty} \mathrm{dist}^{\mathrm{ext}}(u(s), A(s)) = 0$, then $A$
is asymptotically unstable on $D$. -/
theorem isAsymptoticallyUnstableOn_of_exists_backward_orbit {S : ℝ → ℝ → X → X} {D : Set X}
    {A : ℝ → Set X} {t₀ : ℝ} {x₁ : X} {u : ℝ → X} (hx₁ : 0 < Metric.infEDist x₁ (A t₀))
    (hu : ∀ᶠ s in Filter.atBot, u s ∈ D ∧ S t₀ s (u s) = x₁)
    (htend : Filter.Tendsto (fun s ↦ Metric.infEDist (u s) (A s)) Filter.atBot (nhds 0)) :
    IsAsymptoticallyUnstableOn S D A := by
  rw [isAsymptoticallyUnstableOn_iff]
  have hε₀_ex : ∃ ε₀ > 0, ENNReal.ofReal ε₀ ≤ Metric.infEDist x₁ (A t₀) := by
    by_cases htop : Metric.infEDist x₁ (A t₀) = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · refine ⟨(Metric.infEDist x₁ (A t₀)).toReal, ENNReal.toReal_pos hx₁.ne' htop, ?_⟩
      rw [ENNReal.ofReal_toReal htop]
  rcases hε₀_ex with ⟨ε₀, hε₀, hε₀_le⟩
  refine ⟨t₀, ε₀, hε₀, fun δ hδ T ↦ ?_⟩
  have h_near : ∀ᶠ s in Filter.atBot, Metric.infEDist (u s) (A s) < ENNReal.ofReal δ :=
    htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  rcases ((eventually_le_atBot (min T t₀)).and (hu.and h_near)).exists with
    ⟨s, hs_le, ⟨husD, hus_eq⟩, hus_near⟩
  exact ⟨s, hs_le, u s, husD, hus_near, hus_eq.symm ▸ hε₀_le⟩

end StabilityAndInstability

/-! ### Langa–Suárez connected pullback attractor theorem -/

section PullbackOmegaLimitDefs

variable {X : Type*} [TopologicalSpace X]

/-- The pullback $\omega$-limit set $\Omega_S(B, t) = \bigcap_{\tau \le t} \overline{\bigcup_{s \le
\tau} S(t, s)B}$ of a subset $B \subseteq X$ at target time $t \in \mathbb{R}$. -/
@[expose]
def pullbackOmegaLimit (S : ℝ → ℝ → X → X) (B : Set X) (t : ℝ) : Set X :=
  ⋂ τ ≤ t, closure (⋃ s ≤ τ, S t s '' B)

/-- Definitional equality for `PaperLib.Dynamics.pullbackOmegaLimit`. -/
lemma pullbackOmegaLimit_def (S : ℝ → ℝ → X → X) (B : Set X) (t : ℝ) :
    pullbackOmegaLimit S B t = ⋂ τ ≤ t, closure (⋃ s ≤ τ, S t s '' B) :=
  rfl

/-- `PaperLib.Dynamics.pullbackOmegaLimit` is closed for every $B \subseteq X$ and
$t \in \mathbb{R}$. -/
lemma isClosed_pullbackOmegaLimit (S : ℝ → ℝ → X → X) (B : Set X) (t : ℝ) :
    IsClosed (pullbackOmegaLimit S B t) := by
  rw [pullbackOmegaLimit_def]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- Monotonicity of `PaperLib.Dynamics.pullbackOmegaLimit` with respect to subset inclusion. -/
lemma pullbackOmegaLimit_mono (S : ℝ → ℝ → X → X) {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) (t : ℝ) :
    pullbackOmegaLimit S B₁ t ⊆ pullbackOmegaLimit S B₂ t := by
  rw [pullbackOmegaLimit_def, pullbackOmegaLimit_def]
  exact iInter₂_mono fun τ _ ↦ closure_mono (iUnion₂_mono fun s _ ↦ image_mono h)

/-- The connected pullback attractor candidate
$A_{S, D}(t) = \overline{\bigcup \{\Omega_S(C, t) \mid C \subseteq D,\; C \text{ compact and
connected}\}}$ of $S$ on $D$ at time $t \in \mathbb{R}$. -/
@[expose]
def pullbackConnectedAttractor (S : ℝ → ℝ → X → X) (D : Set X) (t : ℝ) : Set X :=
  closure (⋃ (C : Set X) (_ : C ⊆ D ∧ IsCompact C ∧ IsConnected C), pullbackOmegaLimit S C t)

/-- Definitional equality for `PaperLib.Dynamics.pullbackConnectedAttractor`. -/
lemma pullbackConnectedAttractor_def (S : ℝ → ℝ → X → X) (D : Set X) (t : ℝ) :
    pullbackConnectedAttractor S D t =
      closure (⋃ (C : Set X) (_ : C ⊆ D ∧ IsCompact C ∧ IsConnected C),
        pullbackOmegaLimit S C t) :=
  rfl

/-- `PaperLib.Dynamics.pullbackConnectedAttractor` is closed for every $t \in \mathbb{R}$. -/
lemma isClosed_pullbackConnectedAttractor (S : ℝ → ℝ → X → X) (D : Set X) (t : ℝ) :
    IsClosed (pullbackConnectedAttractor S D t) := by
  rw [pullbackConnectedAttractor_def]
  exact isClosed_closure

end PullbackOmegaLimitDefs

private lemma tendsto_sub_natCast_atBot (t : ℝ) :
    Tendsto (fun n : ℕ ↦ t - (n : ℝ)) atTop atBot := by
  have h_eq : (fun n : ℕ ↦ t - (n : ℝ)) = fun n : ℕ ↦ -(n : ℝ) + t := by ext n; ring
  exact h_eq ▸ tendsto_atBot_add_const_right atTop t
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

section ConnectedPullbackAttractor

variable {X : Type*} [MetricSpace X]

/-- Sequential characterization of `PaperLib.Dynamics.pullbackOmegaLimit` in a metric space:
$y \in \Omega_S(B, t)$ if and only if there exist sequences $s_n \le t$ with $s_n \to -\infty$ and
$x_n \in B$ such that $S(t, s_n)x_n \to y$. -/
theorem mem_pullbackOmegaLimit_iff_seq {S : ℝ → ℝ → X → X} {B : Set X} {t : ℝ} {y : X} :
    y ∈ pullbackOmegaLimit S B t ↔
      ∃ s : ℕ → ℝ, (∀ n, s n ≤ t) ∧ Tendsto s atTop atBot ∧
        ∃ x : ℕ → X, (∀ n, x n ∈ B) ∧ Tendsto (fun n ↦ S t (s n) (x n)) atTop (nhds y) := by
  rw [pullbackOmegaLimit_def, mem_iInter₂]
  constructor
  · intro hy
    have h_step : ∀ n : ℕ, ∃ sn ≤ t - (n : ℝ), ∃ xn ∈ B,
        dist (S t sn xn) y < 1 / ((n : ℝ) + 1) := by
      intro n
      have h_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      rcases Metric.mem_closure_iff.mp (hy (t - (n : ℝ)) (sub_le_self t (Nat.cast_nonneg n)))
          (1 / ((n : ℝ) + 1)) h_pos with ⟨z, hz, hzy⟩
      rcases mem_iUnion₂.mp hz with ⟨sn, hsn, xn, hxn, rfl⟩
      rw [dist_comm] at hzy
      exact ⟨sn, hsn, xn, hxn, hzy⟩
    choose s hs x hx hdist using h_step
    have hs_le : ∀ n, s n ≤ t := fun n ↦ (hs n).trans (sub_le_self t (Nat.cast_nonneg n))
    have hs_bot : Tendsto s atTop atBot := tendsto_atBot_mono hs (tendsto_sub_natCast_atBot t)
    have hy_lim : Tendsto (fun n ↦ S t (s n) (x n)) atTop (nhds y) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
        refine ⟨N, fun n hn ↦ (hdist n).trans ?_⟩
        have hn' : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hn) le_rfl
        exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hn') hN
    exact ⟨s, hs_le, hs_bot, x, hx, hy_lim⟩
  · rintro ⟨s, _, hs_bot, x, hx, hy_lim⟩ τ _
    refine mem_closure_of_tendsto hy_lim ?_
    filter_upwards [hs_bot.eventually (eventually_le_atBot τ)] with n hsn
    exact mem_iUnion₂.mpr ⟨s n, hsn, x n, hx n, rfl⟩

private lemma pullbackOmegaLimit_subset_of_absorbs {S : ℝ → ℝ → X → X} {B : Set X} {K : ℝ → Set X}
    {t : ℝ} (hKt : IsCompact (K t)) {T : ℝ} (hTt : T ≤ t) (hT : ∀ s ≤ T, S t s '' B ⊆ K t) :
    pullbackOmegaLimit S B t ⊆ K t := by
  rw [pullbackOmegaLimit_def]
  exact (iInter₂_subset T hTt).trans (closure_minimal (iUnion₂_subset hT) hKt.isClosed)

private lemma isCompact_pullbackOmegaLimit_of_absorbs {S : ℝ → ℝ → X → X} {B : Set X}
    {K : ℝ → Set X} {t : ℝ} (hKt : IsCompact (K t)) {T : ℝ} (hTt : T ≤ t)
    (hT : ∀ s ≤ T, S t s '' B ⊆ K t) : IsCompact (pullbackOmegaLimit S B t) :=
  hKt.of_isClosed_subset (isClosed_pullbackOmegaLimit S B t)
    (pullbackOmegaLimit_subset_of_absorbs hKt hTt hT)

private lemma nonempty_pullbackOmegaLimit_of_absorbs {S : ℝ → ℝ → X → X} {B : Set X}
    {K : ℝ → Set X} {t : ℝ} (hB_ne : B.Nonempty) (hKt : IsCompact (K t)) {T : ℝ} (hTt : T ≤ t)
    (hT : ∀ s ≤ T, S t s '' B ⊆ K t) : (pullbackOmegaLimit S B t).Nonempty := by
  rcases hB_ne with ⟨x₀, hx₀⟩
  let s : ℕ → ℝ := fun n ↦ min T (t - (n : ℝ))
  have hsT : ∀ n, s n ≤ T := fun _ ↦ min_le_left _ _
  have h_mem : ∀ n, S t (s n) x₀ ∈ K t := fun n ↦ hT (s n) (hsT n) ⟨x₀, hx₀, rfl⟩
  rcases hKt.tendsto_subseq h_mem with ⟨y, _, φ, hφ, hy_lim⟩
  have hs_bot : Tendsto s atTop atBot :=
    tendsto_atBot_mono (fun n : ℕ ↦ min_le_right T (t - (n : ℝ))) (tendsto_sub_natCast_atBot t)
  exact ⟨y, mem_pullbackOmegaLimit_iff_seq.mpr ⟨s ∘ φ, fun n ↦ (hsT (φ n)).trans hTt,
    hs_bot.comp hφ.tendsto_atTop, fun _ ↦ x₀, fun _ ↦ hx₀, hy_lim⟩⟩

private lemma tendsto_pullbackOmegaLimit_of_absorbs {S : ℝ → ℝ → X → X} {B : Set X}
    {K : ℝ → Set X} {t : ℝ} (hKt : IsCompact (K t)) {T : ℝ} (hTt : T ≤ t)
    (hT : ∀ s ≤ T, S t s '' B ⊆ K t) :
    Tendsto (fun s ↦ Metric.hausdorffESemidist (S t s '' B) (pullbackOmegaLimit S B t))
      atBot (nhds 0) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨_, _⟩
  · simp
  by_contra h_not
  rw [ENNReal.tendsto_nhds_zero] at h_not
  push Not at h_not
  rcases h_not with ⟨r, hr_pos, hr_freq⟩
  have hε_ex : ∃ ε > 0, ENNReal.ofReal ε < r := by
    by_cases htop : r = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr_pos.ne' htop
      exact ⟨r.toReal / 2, half_pos hr0,
        (ENNReal.ofReal_lt_iff_lt_toReal (half_pos hr0).le htop).mpr (half_lt_self hr0)⟩
  rcases hε_ex with ⟨ε, hε, hεr⟩
  have h_step : ∀ n : ℕ, ∃ sn ≤ min T (t - (n : ℝ)), ∃ xn ∈ B,
      ENNReal.ofReal ε < Metric.infEDist (S t sn xn) (pullbackOmegaLimit S B t) := by
    intro n
    rcases (hr_freq.and_eventually (eventually_le_atBot (min T (t - (n : ℝ))))).exists with
      ⟨sn, hsn_gt, hsn_le⟩
    rcases Metric.lt_hausdorffESemidist_iff.mp (hεr.trans hsn_gt) with
      ⟨_, ⟨xn, hxn, rfl⟩, hxn_dist⟩
    exact ⟨sn, hsn_le, xn, hxn, hxn_dist⟩
  choose s hs x hx hdist using h_step
  have hsT : ∀ n, s n ≤ T := fun n ↦ (hs n).trans (min_le_left _ _)
  have h_mem : ∀ n, S t (s n) (x n) ∈ K t := fun n ↦ hT (s n) (hsT n) ⟨x n, hx n, rfl⟩
  rcases hKt.tendsto_subseq h_mem with ⟨y, _, φ, hφ, hy_lim⟩
  have hs0 : Tendsto s atTop atBot :=
    tendsto_atBot_mono (fun n : ℕ ↦ (hs n).trans (min_le_right T (t - (n : ℝ))))
      (tendsto_sub_natCast_atBot t)
  have hs_bot : Tendsto (s ∘ φ) atTop atBot := hs0.comp hφ.tendsto_atTop
  have hy_om : y ∈ pullbackOmegaLimit S B t :=
    mem_pullbackOmegaLimit_iff_seq.mpr
      ⟨s ∘ φ, fun n ↦ (hsT (φ n)).trans hTt, hs_bot, x ∘ φ, fun n ↦ hx (φ n), hy_lim⟩
  rcases (Metric.tendsto_atTop.mp hy_lim ε hε) with ⟨N, hN⟩
  have hle : Metric.infEDist (S t (s (φ N)) (x (φ N))) (pullbackOmegaLimit S B t) ≤
      ENNReal.ofReal ε := by
    calc
      Metric.infEDist (S t (s (φ N)) (x (φ N))) (pullbackOmegaLimit S B t)
        ≤ edist (S t (s (φ N)) (x (φ N))) y := Metric.infEDist_le_edist_of_mem hy_om
      _ = ENNReal.ofReal (dist (S t (s (φ N)) (x (φ N))) y) := edist_dist _ _
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (hN N le_rfl).le
  exact not_lt_of_ge hle (hdist (φ N))

private lemma image_pullbackOmegaLimit_eq {S : ℝ → ℝ → X → X} {D B : Set X} {K : ℝ → Set X}
    (hS : IsProcessOn S D) (hBD : B ⊆ D) (hK_cpt : ∀ t, IsCompact (K t))
    (hK_sub : ∀ t, K t ⊆ D) {r t : ℝ} (hrt : r ≤ t)
    (habs_r : ∃ T ≤ r, ∀ s ≤ T, S r s '' B ⊆ K r) :
    S t r '' pullbackOmegaLimit S B r = pullbackOmegaLimit S B t := by
  rcases habs_r with ⟨Tr, hTr_le, hTr⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hzD : z ∈ D := hK_sub r (pullbackOmegaLimit_subset_of_absorbs (hK_cpt r) hTr_le hTr hz)
    rcases mem_pullbackOmegaLimit_iff_seq.mp hz with ⟨s, hs_le, hs_bot, x, hx, hz_lim⟩
    have h_memD : ∀ᶠ n in atTop, S r (s n) (x n) ∈ D :=
      Eventually.of_forall fun n ↦ hS.map_mem (hs_le n) (hBD (hx n))
    have h_cont := (hS.continuousOn_map hrt z hzD).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz_lim, h_memD⟩)
    have h_cocycle : (fun n ↦ S t (s n) (x n)) = fun n ↦ S t r (S r (s n) (x n)) := by
      ext n
      exact (hS.map_comp (hs_le n) hrt (hBD (hx n))).symm
    exact mem_pullbackOmegaLimit_iff_seq.mpr
      ⟨s, fun n ↦ (hs_le n).trans hrt, hs_bot, x, hx, h_cocycle ▸ h_cont⟩
  · intro y hy
    rcases mem_pullbackOmegaLimit_iff_seq.mp hy with ⟨s, _, hs_bot, x, hx, hy_lim⟩
    rcases eventually_atTop.mp (hs_bot.eventually (eventually_le_atBot Tr)) with ⟨N, hN⟩
    let w : ℕ → X := fun n ↦ S r (s (n + N)) (x (n + N))
    have hwK : ∀ n, w n ∈ K r :=
      fun n ↦ hTr (s (n + N)) (hN (n + N) (Nat.le_add_left N n)) ⟨x (n + N), hx (n + N), rfl⟩
    rcases (hK_cpt r).tendsto_subseq hwK with ⟨z, hzK, φ, hφ, hz_lim⟩
    have hs'_le : ∀ n, s (φ n + N) ≤ r :=
      fun n ↦ (hN (φ n + N) (Nat.le_add_left N (φ n))).trans hTr_le
    have hs'_bot : Tendsto (fun n ↦ s (φ n + N)) atTop atBot :=
      hs_bot.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
    have hz_om : z ∈ pullbackOmegaLimit S B r :=
      mem_pullbackOmegaLimit_iff_seq.mpr
        ⟨fun n ↦ s (φ n + N), hs'_le, hs'_bot, fun n ↦ x (φ n + N), fun n ↦ hx (φ n + N), hz_lim⟩
    have h_St_z : Tendsto (fun n ↦ S t r (w (φ n))) atTop (nhds (S t r z)) :=
      (hS.continuousOn_map hrt z (hK_sub r hzK)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall fun n ↦ hK_sub r (hwK (φ n))⟩)
    have h_St_y : Tendsto (fun n ↦ S t r (w (φ n))) atTop (nhds y) := by
      have h_eq : (fun n ↦ S t r (w (φ n))) = fun n ↦ S t (s (φ n + N)) (x (φ n + N)) := by
        ext n
        exact hS.map_comp (hs'_le n) hrt (hBD (hx (φ n + N)))
      rw [h_eq]
      exact hy_lim.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
    exact ⟨z, hz_om, tendsto_nhds_unique h_St_z h_St_y⟩

private lemma isConnected_pullbackOmegaLimit_of_absorbs {S : ℝ → ℝ → X → X} {D C : Set X}
    {K : ℝ → Set X} (hS : IsProcessOn S D) (hCD : C ⊆ D) (hC_conn : IsConnected C)
    {t : ℝ} (hKt : IsCompact (K t)) {T : ℝ} (hTt : T ≤ t) (hT : ∀ s ≤ T, S t s '' C ⊆ K t) :
    IsConnected (pullbackOmegaLimit S C t) := by
  refine Dynamics.Semigroup.isConnected_of_isCompact_of_forall_exists_isConnected
    (nonempty_pullbackOmegaLimit_of_absorbs hC_conn.nonempty hKt hTt hT)
    (isCompact_pullbackOmegaLimit_of_absorbs hKt hTt hT) fun ε hε ↦ ?_
  have hev := (ENNReal.tendsto_nhds_zero.mp (tendsto_pullbackOmegaLimit_of_absorbs hKt hTt hT))
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  rcases eventually_atBot.mp hev with ⟨τ₁, hτ₁⟩
  let τ : ℝ := min τ₁ t
  have hτt : τ ≤ t := min_le_right τ₁ t
  let W : Set X := ⋃ s ≤ τ, S t s '' C
  have hW_eq : W = (fun q : ℝ × X ↦ S t q.1 q.2) '' (Iic τ ×ˢ C) := by
    ext y
    simp only [W, mem_iUnion, mem_image, Prod.exists, mem_prod, mem_Iic]
    aesop
  have hW_conn : IsConnected W := by
    rw [hW_eq]
    exact (isConnected_Iic.prod hC_conn).image _
      ((hS.continuousOn_snd_Iic t).mono fun q hq ↦ ⟨hq.1.trans hτt, hCD hq.2⟩)
  have h_sub_cl : pullbackOmegaLimit S C t ⊆ closure W := by
    rw [pullbackOmegaLimit_def]
    exact iInter₂_subset τ hτt
  refine ⟨W, hW_conn, h_sub_cl, fun y hy ↦ ?_⟩
  rcases mem_iUnion₂.mp hy with ⟨s, hsτ, hy_img⟩
  have hlt : Metric.hausdorffESemidist (S t s '' C) (pullbackOmegaLimit S C t) <
      ENNReal.ofReal ε :=
    (hτ₁ s (hsτ.trans (min_le_left τ₁ t))).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  exact Metric.exists_dist_lt_of_hausdorffESemidist_lt hlt hy_img

/-- Under compact pullback absorption into $K(t)$, `pullbackConnectedAttractor S D t` is contained
in $K(t)$. -/
theorem pullbackConnectedAttractor_subset {S : ℝ → ℝ → X → X} {D : Set X} {K : ℝ → Set X}
    {t : ℝ} (hKt : IsCompact (K t))
    (habs : ∀ B, B ⊆ D → IsCompact B → ∃ T ≤ t, ∀ s ≤ T, S t s '' B ⊆ K t) :
    pullbackConnectedAttractor S D t ⊆ K t := by
  rw [pullbackConnectedAttractor_def]
  refine closure_minimal (iUnion₂_subset fun C hC ↦ ?_) hKt.isClosed
  rcases habs C hC.1 hC.2.1 with ⟨T, hTt, hT⟩
  exact pullbackOmegaLimit_subset_of_absorbs hKt hTt hT

/-- Under compact pullback absorption into $K(t)$, `pullbackConnectedAttractor S D t` is compact. -/
theorem isCompact_pullbackConnectedAttractor {S : ℝ → ℝ → X → X} {D : Set X} {K : ℝ → Set X}
    {t : ℝ} (hKt : IsCompact (K t))
    (habs : ∀ B, B ⊆ D → IsCompact B → ∃ T ≤ t, ∀ s ≤ T, S t s '' B ⊆ K t) :
    IsCompact (pullbackConnectedAttractor S D t) :=
  hKt.of_isClosed_subset (isClosed_pullbackConnectedAttractor S D t)
    (pullbackConnectedAttractor_subset hKt habs)

/-- If $D$ is nonempty and compact subsets of $D$ are pullback-absorbed by a compact set $K(t)$,
then `pullbackConnectedAttractor S D t` is nonempty. -/
theorem nonempty_pullbackConnectedAttractor {S : ℝ → ℝ → X → X} {D : Set X} {K : ℝ → Set X}
    {t : ℝ} (hD : D.Nonempty) (hKt : IsCompact (K t))
    (habs : ∀ B, B ⊆ D → IsCompact B → ∃ T ≤ t, ∀ s ≤ T, S t s '' B ⊆ K t) :
    (pullbackConnectedAttractor S D t).Nonempty := by
  rcases hD with ⟨x₀, hx₀⟩
  rcases habs {x₀} (singleton_subset_iff.mpr hx₀) isCompact_singleton with ⟨T, hTt, hT⟩
  rcases nonempty_pullbackOmegaLimit_of_absorbs (singleton_nonempty x₀) hKt hTt hT with ⟨y, hy⟩
  rw [pullbackConnectedAttractor_def]
  exact ⟨y, subset_closure (mem_iUnion₂.mpr
    ⟨{x₀}, ⟨singleton_subset_iff.mpr hx₀, isCompact_singleton, isConnected_singleton⟩, hy⟩)⟩

/-- If $D$ is nonempty, $S$ is a process on $D$, compact subsets of $D$ are pullback-absorbed into
compact $K(t)$, and every nonempty compact subset of $D$ lies inside a compact connected subset of
$D$, then `pullbackConnectedAttractor S D t` is connected. -/
theorem isConnected_pullbackConnectedAttractor {S : ℝ → ℝ → X → X} {D : Set X} {K : ℝ → Set X}
    (hS : IsProcessOn S D) (hD : D.Nonempty) {t : ℝ} (hKt : IsCompact (K t))
    (habs : ∀ B, B ⊆ D → IsCompact B → ∃ T ≤ t, ∀ s ≤ T, S t s '' B ⊆ K t)
    (hconn : ∀ B, B ⊆ D → B.Nonempty → IsCompact B →
      ∃ C, B ⊆ C ∧ C ⊆ D ∧ IsCompact C ∧ IsConnected C) :
    IsConnected (pullbackConnectedAttractor S D t) := by
  rw [pullbackConnectedAttractor_def]
  let U : Set X :=
    ⋃ (C : Set X) (_ : C ⊆ D ∧ IsCompact C ∧ IsConnected C), pullbackOmegaLimit S C t
  refine IsConnected.closure ⟨?_, fun u v hu hv huv ⟨y₁, hy₁, hy₁u⟩ ⟨y₂, hy₂, hy₂v⟩ ↦ ?_⟩
  · rcases hD with ⟨x₀, hx₀⟩
    rcases habs {x₀} (singleton_subset_iff.mpr hx₀) isCompact_singleton with ⟨T, hTt, hT⟩
    rcases nonempty_pullbackOmegaLimit_of_absorbs (singleton_nonempty x₀) hKt hTt hT with ⟨y, hy⟩
    exact ⟨y, mem_iUnion₂.mpr
      ⟨{x₀}, ⟨singleton_subset_iff.mpr hx₀, isCompact_singleton, isConnected_singleton⟩, hy⟩⟩
  · rcases mem_iUnion₂.mp hy₁ with ⟨C₁, hC₁, hy₁C₁⟩
    rcases mem_iUnion₂.mp hy₂ with ⟨C₂, hC₂, hy₂C₂⟩
    rcases hconn (C₁ ∪ C₂) (union_subset hC₁.1 hC₂.1) (hC₁.2.2.nonempty.mono subset_union_left)
        (hC₁.2.1.union hC₂.2.1) with ⟨C₃, h12_sub, hC₃D, hC₃_cpt, hC₃_conn⟩
    rcases habs C₃ hC₃D hC₃_cpt with ⟨T, hTt, hT⟩
    have hΩ₃_conn : IsConnected (pullbackOmegaLimit S C₃ t) :=
      isConnected_pullbackOmegaLimit_of_absorbs hS hC₃D hC₃_conn hKt hTt hT
    have hΩ₃_sub : pullbackOmegaLimit S C₃ t ⊆ U := fun z hz ↦
      mem_iUnion₂.mpr ⟨C₃, ⟨hC₃D, hC₃_cpt, hC₃_conn⟩, hz⟩
    have hy₁_3 : y₁ ∈ pullbackOmegaLimit S C₃ t :=
      pullbackOmegaLimit_mono S (subset_union_left.trans h12_sub) t hy₁C₁
    have hy₂_3 : y₂ ∈ pullbackOmegaLimit S C₃ t :=
      pullbackOmegaLimit_mono S (subset_union_right.trans h12_sub) t hy₂C₂
    rcases hΩ₃_conn.isPreconnected u v hu hv (hΩ₃_sub.trans huv) ⟨y₁, hy₁_3, hy₁u⟩
        ⟨y₂, hy₂_3, hy₂v⟩ with ⟨w, hw₃, hwuv⟩
    exact ⟨w, hΩ₃_sub hw₃, hwuv⟩

/-- Under a continuous process $S$ on $D$ and compact pullback absorption into compact subsets
$K(t) \subseteq D$, `pullbackConnectedAttractor S D` is process-invariant on $D$. -/
theorem isProcessInvariantOn_pullbackConnectedAttractor {S : ℝ → ℝ → X → X} {D : Set X}
    {K : ℝ → Set X} (hS : IsProcessOn S D) (hK_cpt : ∀ t, IsCompact (K t))
    (hK_sub : ∀ t, K t ⊆ D)
    (habs : ∀ t₀ : ℝ, ∀ B, B ⊆ D → IsCompact B → ∃ T ≤ t₀, ∀ s ≤ T, S t₀ s '' B ⊆ K t₀) :
    IsProcessInvariantOn S D (pullbackConnectedAttractor S D) := by
  rw [isProcessInvariantOn_iff]
  have hA_subD : ∀ t, pullbackConnectedAttractor S D t ⊆ D := fun t ↦
    (pullbackConnectedAttractor_subset (hK_cpt t) (habs t)).trans (hK_sub t)
  refine ⟨hA_subD, fun t r hrt ↦ ?_⟩
  let U : ℝ → Set X := fun τ ↦
    ⋃ (C : Set X) (_ : C ⊆ D ∧ IsCompact C ∧ IsConnected C), pullbackOmegaLimit S C τ
  have hA_eq : ∀ τ, pullbackConnectedAttractor S D τ = closure (U τ) :=
    pullbackConnectedAttractor_def S D
  have hU_eq : S t r '' U r = U t := by
    simp only [U, image_iUnion]
    refine iUnion₂_congr fun C hC ↦ ?_
    exact image_pullbackOmegaLimit_eq hS hC.1 hK_cpt hK_sub hrt (habs r C hC.1 hC.2.1)
  have hUr_subD : U r ⊆ D :=
    subset_closure.trans ((hA_eq r).symm.subset.trans (hA_subD r))
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hzD : z ∈ D := hA_subD r hz
    rw [hA_eq r] at hz
    rw [hA_eq t, ← hU_eq]
    exact ((hS.continuousOn_map hrt z hzD).mono hUr_subD).mem_closure_image hz
  · have h_img_cpt : IsCompact (S t r '' pullbackConnectedAttractor S D r) :=
      (isCompact_pullbackConnectedAttractor (hK_cpt r) (habs r)).image_of_continuousOn
        ((hS.continuousOn_map hrt).mono (hA_subD r))
    have hUt_sub : U t ⊆ S t r '' pullbackConnectedAttractor S D r := by
      rw [← hU_eq, hA_eq r]
      exact image_mono subset_closure
    rw [hA_eq t]
    exact closure_minimal hUt_sub h_img_cpt.isClosed

/-- Under compact pullback absorption into compact subsets $K(t) \subseteq D$ and compact connected
enclosure in $D$, `pullbackConnectedAttractor S D` is compactly pullback attracting on $D$. -/
theorem isCompactPullbackAttractingOn_pullbackConnectedAttractor {S : ℝ → ℝ → X → X} {D : Set X}
    {K : ℝ → Set X} (hD : D.Nonempty) (hK_cpt : ∀ t, IsCompact (K t))
    (habs : ∀ t₀ : ℝ, ∀ B, B ⊆ D → IsCompact B → ∃ T ≤ t₀, ∀ s ≤ T, S t₀ s '' B ⊆ K t₀)
    (hconn : ∀ B, B ⊆ D → B.Nonempty → IsCompact B →
      ∃ C, B ⊆ C ∧ C ⊆ D ∧ IsCompact C ∧ IsConnected C) :
    IsCompactPullbackAttractingOn S D (pullbackConnectedAttractor S D) := by
  rw [isCompactPullbackAttractingOn_iff]
  refine ⟨fun t ↦ nonempty_pullbackConnectedAttractor hD (hK_cpt t) (habs t),
    fun B hBD hB_cpt t ↦ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp
  rcases hconn B hBD hB_ne hB_cpt with ⟨C, hBC, hCD, hC_cpt, hC_conn⟩
  rcases habs t C hCD hC_cpt with ⟨T, hTt, hT⟩
  have hΩ_sub : pullbackOmegaLimit S C t ⊆ pullbackConnectedAttractor S D t := by
    rw [pullbackConnectedAttractor_def]
    exact fun z hz ↦ subset_closure (mem_iUnion₂.mpr ⟨C, ⟨hCD, hC_cpt, hC_conn⟩, hz⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pullbackOmegaLimit_of_absorbs (hK_cpt t) hTt hT) (fun _ ↦ zero_le) fun s ↦ ?_
  exact (Metric.hausdorffESemidist_mono_left (image_mono hBC)).trans
    (Metric.hausdorffESemidist_anti_right hΩ_sub)

/-- **Langa–Suárez connected pullback attractor theorem**: if $S$ is a continuous process on a
nonempty subset $D \subseteq X$ of a metric space, $\{K(t)\}_{t \in \mathbb{R}}$ is a family of
nonempty compact subsets $K(t) \subseteq D$ pullback-absorbing all compact subsets of $D$, and every
nonempty compact subset of $D$ is contained in a compact connected subset of $D$, then
`A := pullbackConnectedAttractor S D` has nonempty compact connected fibers $A(t) \subseteq K(t)$,
is process-invariant on $D$, and is compactly pullback attracting on $D$. -/
theorem pullbackConnectedAttractor_spec {S : ℝ → ℝ → X → X} {D : Set X} {K : ℝ → Set X}
    (hS : IsProcessOn S D) (hK : ∀ t, (K t).Nonempty ∧ IsCompact (K t) ∧ K t ⊆ D)
    (habs : ∀ t₀ : ℝ, ∀ B, B ⊆ D → IsCompact B → ∃ T ≤ t₀, ∀ s ≤ T, S t₀ s '' B ⊆ K t₀)
    (hD_nonempty : D.Nonempty)
    (hconn : ∀ B, B ⊆ D → B.Nonempty → IsCompact B →
      ∃ C, B ⊆ C ∧ C ⊆ D ∧ IsCompact C ∧ IsConnected C) :
    (∀ t, (pullbackConnectedAttractor S D t).Nonempty ∧
        IsCompact (pullbackConnectedAttractor S D t) ∧
        IsConnected (pullbackConnectedAttractor S D t) ∧
        pullbackConnectedAttractor S D t ⊆ K t) ∧
      IsProcessInvariantOn S D (pullbackConnectedAttractor S D) ∧
      IsCompactPullbackAttractingOn S D (pullbackConnectedAttractor S D) :=
  ⟨fun t ↦ ⟨nonempty_pullbackConnectedAttractor hD_nonempty (hK t).2.1 (habs t),
      isCompact_pullbackConnectedAttractor (hK t).2.1 (habs t),
      isConnected_pullbackConnectedAttractor hS hD_nonempty (hK t).2.1 (habs t) hconn,
      pullbackConnectedAttractor_subset (hK t).2.1 (habs t)⟩,
    isProcessInvariantOn_pullbackConnectedAttractor hS (fun t ↦ (hK t).2.1)
      (fun t ↦ (hK t).2.2) habs,
    isCompactPullbackAttractingOn_pullbackConnectedAttractor hD_nonempty
      (fun t ↦ (hK t).2.1) habs hconn⟩

end ConnectedPullbackAttractor

/-! ### Finite-dimensional convex specialization via Carathéodory convex hulls -/

section ConvexConnectedPullbackAttractor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every nonempty compact subset $B$ of a convex set $D$ in a finite-dimensional real normed space
is contained in a compact connected subset $C \subseteq D$, namely `convexHull ℝ B`. -/
theorem exists_isCompact_isConnected_superset_of_convex {D B : Set E} (hD : Convex ℝ D)
    (hBD : B ⊆ D) (hB_ne : B.Nonempty) (hB_cpt : IsCompact B) :
    ∃ C, B ⊆ C ∧ C ⊆ D ∧ IsCompact C ∧ IsConnected C :=
  ⟨convexHull ℝ B, subset_convexHull ℝ B, convexHull_min hBD hD, hB_cpt.convexHull,
    (convex_convexHull ℝ B).isConnected hB_ne.convexHull⟩

/-- **Langa–Suárez connected pullback attractor theorem on convex domains**: on a nonempty convex
subset $D$ of a finite-dimensional real normed space $E$, any continuous process $S$ on $D$
admitting a nonempty compact pullback-absorbing family $K(t) \subseteq D$ has nonempty, compact,
connected pullback attractor `pullbackConnectedAttractor S D` inside $K(t)$, invariant and
compactly pullback attracting on $D$. -/
theorem pullbackConnectedAttractor_spec_of_convex {S : ℝ → ℝ → E → E} {D : Set E} {K : ℝ → Set E}
    (hS : IsProcessOn S D) (hD_conv : Convex ℝ D) (hD_nonempty : D.Nonempty)
    (hK : ∀ t, (K t).Nonempty ∧ IsCompact (K t) ∧ K t ⊆ D)
    (habs : ∀ t₀ : ℝ, ∀ B, B ⊆ D → IsCompact B → ∃ T ≤ t₀, ∀ s ≤ T, S t₀ s '' B ⊆ K t₀) :
    (∀ t, (pullbackConnectedAttractor S D t).Nonempty ∧
        IsCompact (pullbackConnectedAttractor S D t) ∧
        IsConnected (pullbackConnectedAttractor S D t) ∧
        pullbackConnectedAttractor S D t ⊆ K t) ∧
      IsProcessInvariantOn S D (pullbackConnectedAttractor S D) ∧
      IsCompactPullbackAttractingOn S D (pullbackConnectedAttractor S D) :=
  pullbackConnectedAttractor_spec hS hK habs hD_nonempty
    (fun _ hBD hB_ne hB_cpt ↦
      exists_isCompact_isConnected_superset_of_convex hD_conv hBD hB_ne hB_cpt)

end ConvexConnectedPullbackAttractor

end PaperLib.Dynamics
