module

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Regularity

/-!
# Finite-Horizon A Priori Bounds, Two-Sided Global ODE Continuation, and Dissipative Potential Flows

Local-to-global continuation on `[0, ∞)` and on the whole real line `ℝ` for autonomous locally
Lipschitz ordinary differential equations $\dot{x} = v(x)$ on proper real normed spaces, together
with global whole-line continuation, smoothness, and open-interval extension for second-order
dissipative potential systems $\ddot{q}(t) = -k \dot{q}(t) - \nabla U(q(t))$ on finite-dimensional
real Hilbert spaces:

1. **Forward global continuation under horizon-dependent norm bounds**: on a proper real normed
   space `E`, if `v : E → E` is locally Lipschitz and on every finite horizon `[0, T]` local
   forward trajectories on `[0, τ]` (`0 ≤ τ ≤ T`) starting at `x₀` admit a uniform norm bound
   `R` (allowed to grow arbitrarily with `T`), then a unique global forward solution exists on
   `[0, ∞)` (`PaperLib.GlobalContinuation.existsUnique_globalForwardODESol_of_horizon_bound`),
   with affine-growth Grönwall specialization
   `PaperLib.GlobalContinuation.existsUnique_globalForwardODESol_of_affine_growth`.
2. **Two-sided whole-line solutions, symmetries, smoothness bootstrap, and open-interval
   extension**: we define whole-line global solutions `PaperLib.GlobalContinuation.IsGlobalODESol`
   and open-set solutions `PaperLib.GlobalContinuation.IsODESolOn`, prove continuity, time-shift,
   and time-reversal symmetries, establish the `C^∞` smoothness bootstrap
   (`PaperLib.GlobalContinuation.contDiff_of_isGlobalODESol`), prove uniqueness on arbitrary open
   preconnected subsets `I ⊆ ℝ`
   (`PaperLib.GlobalContinuation.eqOn_of_locallyLipschitz_isOpen_isPreconnected`), glue forward
   and backward global rays (`PaperLib.GlobalContinuation.glueTwoSided`,
   `PaperLib.GlobalContinuation.isGlobalODESol_glueTwoSided`), and deduce whole-line global
   existence, uniqueness, and unique extension under two-sided bounds
   (`PaperLib.GlobalContinuation.existsUnique_globalODESol_of_twoSided_horizon_bound`,
   `PaperLib.GlobalContinuation.existsUnique_globalODESol_extension_of_open_preconnected`).
3. **Second-order dissipative potential systems with lower-bounded potentials**: for `k ≥ 0` and a
   smooth (`C^∞`) potential `U : H → ℝ` bounded from below on a real Hilbert space `H`, we prove
   smoothness and local Lipschitz regularity of the phase-space field
   `PaperLib.GlobalContinuation.dampedPotentialField`, establish forward mechanical-energy
   dissipation bounds on `[0, τ]` and backward weighted-energy bounds via
   $\Phi(s) = e^{-2ks}(\|w_-(s)\|^2 + 2 U_0(q_-(s)))$ satisfying
   $\Phi'(s) = -4k e^{-2ks} U_0(q_-(s)) \le 0$, and deduce on finite-dimensional `H` global
   whole-line existence, uniqueness, `C^∞` smoothness, and unique extension from any nonempty open
   preconnected subset `I ⊆ ℝ`
   (`PaperLib.GlobalContinuation.existsUnique_global_dampedPotential_ivp`,
   `PaperLib.GlobalContinuation.existsUnique_global_dampedPotential_extension`).
4. **Non-coercive positive witness and blow-up sharpness counterexamples**: non-coercive periodic
   pendulum potential `U(q) = cos q` with unbounded sublevel sets, Riccati first-order blow-up
   $\dot{x} = x^2$, and unbounded-below quartic potential blow-up $U(q) = -\frac{1}{2} q^4$.

## Main declarations

* `PaperLib.GlobalContinuation.existsUnique_globalForwardODESol_of_horizon_bound`,
  `PaperLib.GlobalContinuation.existsUnique_globalForwardODESol_of_affine_growth`
* `PaperLib.GlobalContinuation.IsGlobalODESol`, `PaperLib.GlobalContinuation.IsODESolOn`,
  `PaperLib.GlobalContinuation.contDiff_succ_of_forall_hasDerivAt`,
  `PaperLib.GlobalContinuation.contDiff_of_forall_hasDerivAt`,
  `PaperLib.GlobalContinuation.contDiff_of_isGlobalODESol`
* `PaperLib.GlobalContinuation.eqOn_of_locallyLipschitz_isOpen_isPreconnected`,
  `PaperLib.GlobalContinuation.eq_of_isGlobalODESol_of_locallyLipschitz`
* `PaperLib.GlobalContinuation.glueTwoSided`,
  `PaperLib.GlobalContinuation.isGlobalODESol_glueTwoSided`,
  `PaperLib.GlobalContinuation.existsUnique_globalODESol_of_twoSided_horizon_bound`,
  `PaperLib.GlobalContinuation.existsUnique_globalODESol_extension_of_open_preconnected`
* `PaperLib.GlobalContinuation.dampedPotentialField`,
  `PaperLib.GlobalContinuation.contDiff_gradient_of_contDiff`,
  `PaperLib.GlobalContinuation.contDiff_dampedPotentialField`,
  `PaperLib.GlobalContinuation.locallyLipschitz_dampedPotentialField`
* `PaperLib.GlobalContinuation.dampedPotential_forward_energy_deriv_and_bound`,
  `PaperLib.GlobalContinuation.dampedPotential_backward_weighted_energy_deriv_and_bound`,
  `PaperLib.GlobalContinuation.contDiff_of_dampedPotential_sol`,
  `PaperLib.GlobalContinuation.existsUnique_global_dampedPotential_ivp`,
  `PaperLib.GlobalContinuation.existsUnique_global_dampedPotential_extension`
* `PaperLib.GlobalContinuation.not_isCompact_sublevel_cos`,
  `PaperLib.GlobalContinuation.existsUnique_global_dampedPotential_cos`,
  `PaperLib.GlobalContinuation.not_exists_isGlobalODESol_riccati_sq`,
  `PaperLib.GlobalContinuation.isLocalSol_dampedPotential_neg_quartic_Iio`,
  `PaperLib.GlobalContinuation.not_exists_global_dampedPotential_neg_quartic`
-/

public section

open Filter Function InnerProductSpace Metric ODE Set
open scoped ContDiff NNReal RealInnerProductSpace Topology

namespace PaperLib.GlobalContinuation

private lemma locallyLipschitz_neg_of_locallyLipschitz {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] {v : E → F} (hv : LocallyLipschitz v) : LocallyLipschitz (-v) := by
  intro z
  obtain ⟨K, s, hs, hlip⟩ := hv z
  refine ⟨K, s, hs, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simpa only [Pi.neg_apply, dist_neg_neg] using hlip.dist_le_mul x hx y hy

/-! ## 1. Forward Global Continuation under Horizon-Dependent Norm Bounds -/

section ForwardHorizon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Forward global continuation under horizon-dependent norm bounds**: on a proper real normed
space `E`, if `v : E → E` is locally Lipschitz and for every horizon `T ≥ 0` there exists `R : ℝ`
bounding `‖x t‖ ≤ R` on `[0, τ]` along every local forward solution `x` on `[0, τ]` (`0 ≤ τ ≤ T`)
starting at `x₀`, then there exists a global forward solution on `[0, ∞)` starting at `x₀`, unique
on `[0, ∞)`. -/
theorem existsUnique_globalForwardODESol_of_horizon_bound {v : E → E}
    (hv : LocallyLipschitz v) (x₀ : E)
    (hbound : ∀ T ≥ 0, ∃ R : ℝ, ∀ τ ∈ Icc 0 T, ∀ x : ℝ → E,
      IsLocalForwardODESol v univ x₀ τ x → ∀ t ∈ Icc 0 τ, ‖x t‖ ≤ R) :
    ∃ x : ℝ → E, IsGlobalForwardODESol v univ x₀ x ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol v univ x₀ y → EqOn y x (Ici 0) := by
  rcases exists_globalForwardODESol_or_compact_exit isOpen_univ hv.locallyLipschitzOn
      (mem_univ x₀) with hglob | ⟨T_max, hT_pos, x, _, hx, _, hexit⟩
  · exact hglob
  · obtain ⟨R, hR⟩ := hbound T_max hT_pos.le
    obtain ⟨t₀, ht₀, hout⟩ := hexit (closedBall 0 R) (isCompact_closedBall 0 R) (subset_univ _)
    have hx_loc : IsLocalForwardODESol v univ x₀ t₀ x := hx.restrict_Icc ht₀.1 ht₀.2
    have hle : ‖x t₀‖ ≤ R := hR t₀ ⟨ht₀.1, ht₀.2.le⟩ x hx_loc t₀ ⟨ht₀.1, le_rfl⟩
    exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩ (mem_closedBall_zero_iff.mpr hle))

/-- **Forward global continuation under affine norm growth**: on a proper real normed space `E`, if
`v : E → E` is locally Lipschitz and satisfies `‖v z‖ ≤ A * ‖z‖ + B` with `A, B ≥ 0`, then every
initial state `x₀ : E` admits a unique global forward solution on `[0, ∞)`. -/
theorem existsUnique_globalForwardODESol_of_affine_growth {v : E → E} {A B : ℝ}
    (hv : LocallyLipschitz v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgrow : ∀ z : E, ‖v z‖ ≤ A * ‖z‖ + B) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalForwardODESol v univ x₀ x ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol v univ x₀ y → EqOn y x (Ici 0) := by
  refine existsUnique_globalForwardODESol_of_horizon_bound hv x₀ fun T _ ↦ ?_
  refine ⟨gronwallBound ‖x₀‖ A B T, fun τ hτ x hx t ht ↦ ?_⟩
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hx.continuousOn
    (fun s hs ↦ hx.hasDerivWithinAt_Ici hs) (by rw [hx.apply_zero])
    (fun s _ ↦ hgrow (x s)) t ht
  rw [sub_zero] at hgron
  exact hgron.trans (gronwallBound_mono (norm_nonneg x₀) hB hA (ht.2.trans hτ.2))

end ForwardHorizon

/-! ## 2. Whole-Line Solutions, Symmetries, Smoothness Bootstrap, and Open-Interval Extension -/

section TwoSidedDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **whole-line global ODE solution** of $\dot{x} = v(x)$ anchored at
`(t₀, x₀)` if `x t₀ = x₀` and `HasDerivAt x (v (x t)) t` for every `t : ℝ`. -/
def IsGlobalODESol (v : E → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (v (x t)) t

/-- Defining equality for `PaperLib.GlobalContinuation.IsGlobalODESol`. -/
theorem isGlobalODESol_def (v : E → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsGlobalODESol v t₀ x₀ x = (x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (v (x t)) t) := by
  rw [IsGlobalODESol]

@[grind =]
theorem isGlobalODESol_iff {v : E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsGlobalODESol v t₀ x₀ x ↔ x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (v (x t)) t := Iff.rfl

/-- A curve `x : ℝ → E` is an **ODE solution on `I ⊆ ℝ`** of $\dot{x} = v(x)$ if `x` has two-sided
derivative `v (x t)` at every `t ∈ I`. -/
def IsODESolOn (v : E → E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ I, HasDerivAt x (v (x t)) t

/-- Defining equality for `PaperLib.GlobalContinuation.IsODESolOn`. -/
theorem isODESolOn_def (v : E → E) (I : Set ℝ) (x : ℝ → E) :
    IsODESolOn v I x = ∀ t ∈ I, HasDerivAt x (v (x t)) t := by
  rw [IsODESolOn]

@[grind =]
theorem isODESolOn_iff {v : E → E} {I : Set ℝ} {x : ℝ → E} :
    IsODESolOn v I x ↔ ∀ t ∈ I, HasDerivAt x (v (x t)) t := Iff.rfl

@[simp]
theorem isODESolOn_univ {v : E → E} {x : ℝ → E} :
    IsODESolOn v univ x ↔ ∀ t : ℝ, HasDerivAt x (v (x t)) t := by
  simp [IsODESolOn]

namespace IsGlobalODESol

variable {v : E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}

/-- Initial-value evaluation `x t₀ = x₀` for a whole-line global ODE solution. -/
theorem apply_init (hx : IsGlobalODESol v t₀ x₀ x) : x t₀ = x₀ := hx.1

/-- Pointwise two-sided derivative `HasDerivAt x (v (x t)) t` for a whole-line global solution. -/
theorem hasDerivAt (hx : IsGlobalODESol v t₀ x₀ x) (t : ℝ) : HasDerivAt x (v (x t)) t := hx.2 t

/-- Pointwise `deriv` equation `deriv x t = v (x t)` for a whole-line global solution. -/
theorem deriv_eq (hx : IsGlobalODESol v t₀ x₀ x) (t : ℝ) : deriv x t = v (x t) :=
  (hx.hasDerivAt t).deriv

/-- Every whole-line global ODE solution is continuous on `ℝ`. -/
theorem continuous (hx : IsGlobalODESol v t₀ x₀ x) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ (hx.hasDerivAt t).continuousAt

/-- Restriction of a whole-line global ODE solution to any subset `I ⊆ ℝ`. -/
theorem isODESolOn (hx : IsGlobalODESol v t₀ x₀ x) (I : Set ℝ) : IsODESolOn v I x :=
  fun t _ ↦ hx.hasDerivAt t

/-- Time-translation symmetry: `t ↦ x (t + s)` is a whole-line global solution anchored at
`(t₀ - s, x₀)`. -/
theorem shift (hx : IsGlobalODESol v t₀ x₀ x) (s : ℝ) :
    IsGlobalODESol v (t₀ - s) x₀ (fun t ↦ x (t + s)) :=
  ⟨by simp only [sub_add_cancel, hx.apply_init], fun t ↦ by
    simpa only [one_smul, Function.comp_def] using
      (hx.hasDerivAt (t + s)).scomp t ((hasDerivAt_id' t).add_const s)⟩

/-- Time-translation symmetry anchored at `0`: `t ↦ x (t + s)` starts at `x s`. -/
theorem shift_zero (hx : IsGlobalODESol v t₀ x₀ x) (s : ℝ) :
    IsGlobalODESol v 0 (x s) (fun t ↦ x (t + s)) :=
  ⟨by simp only [zero_add], (hx.shift s).2⟩

/-- Forward-ray restriction of `t ↦ x (t + s)` on `[0, ∞)`. -/
theorem to_isGlobalForwardODESol_shift (hx : IsGlobalODESol v t₀ x₀ x) (s : ℝ) :
    IsGlobalForwardODESol v univ (x s) (fun t ↦ x (t + s)) :=
  ⟨by simp only [zero_add], fun _ _ ↦ trivial,
    fun t _ ↦ ((hx.shift s).hasDerivAt t).hasDerivWithinAt⟩

/-- A whole-line global ODE solution anchored at `0` restricts to a global forward solution on
`[0, ∞)`. -/
theorem to_isGlobalForwardODESol (hx : IsGlobalODESol v 0 x₀ x) :
    IsGlobalForwardODESol v univ x₀ x :=
  ⟨hx.apply_init, fun _ _ ↦ trivial, fun t _ ↦ (hx.hasDerivAt t).hasDerivWithinAt⟩

/-- Time-reversal symmetry: `t ↦ x (s - t)` solves $\dot{z} = -v(z)$ on `ℝ` anchored at
`(s - t₀, x₀)`. -/
theorem sub_time (hx : IsGlobalODESol v t₀ x₀ x) (s : ℝ) :
    IsGlobalODESol (-v) (s - t₀) x₀ (fun t ↦ x (s - t)) :=
  ⟨by simp only [sub_sub_cancel, hx.apply_init], fun t ↦ by
    simpa only [neg_one_smul, Pi.neg_apply, Function.comp_def] using
      (hx.hasDerivAt (s - t)).scomp t ((hasDerivAt_id' t).const_sub s)⟩

/-- Time-reversal symmetry anchored at `0`: `t ↦ x (s - t)` solves $\dot{z} = -v(z)$ starting at
`x s`. -/
theorem sub_time_zero (hx : IsGlobalODESol v t₀ x₀ x) (s : ℝ) :
    IsGlobalODESol (-v) 0 (x s) (fun t ↦ x (s - t)) :=
  ⟨by simp only [sub_zero], (hx.sub_time s).2⟩

/-- Backward-ray restriction: `t ↦ x (s - t)` is a global forward solution of `-v` on `[0, ∞)`
starting at `x s`. -/
theorem to_isGlobalForwardODESol_sub (hx : IsGlobalODESol v t₀ x₀ x) (s : ℝ) :
    IsGlobalForwardODESol (-v) univ (x s) (fun t ↦ x (s - t)) :=
  ⟨by simp only [sub_zero], fun _ _ ↦ trivial,
    fun t _ ↦ ((hx.sub_time s).hasDerivAt t).hasDerivWithinAt⟩

end IsGlobalODESol

/-- **Higher-order regularity bootstrap**: if `v : E → E` is `C^n` (`n : ℕ∞`) and `x : ℝ → E`
satisfies `HasDerivAt x (v (x t)) t` for all `t : ℝ`, then `x` is `C^(n + 1)` on `ℝ`. -/
theorem contDiff_succ_of_forall_hasDerivAt {n : ℕ∞} {v : E → E} {x : ℝ → E}
    (hv : ContDiff ℝ n v) (hx : ∀ t : ℝ, HasDerivAt x (v (x t)) t) :
    ContDiff ℝ (n + 1 : ℕ∞) x := by
  rw [← contDiffOn_univ]
  exact TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp uniqueDiffOn_univ hv.contDiffOn
    (mapsTo_univ x univ) fun t _ ↦ (hx t).hasDerivWithinAt

/-- **`C^∞` smoothness bootstrap**: if `v : E → E` is smooth (`C^∞`) and `x : ℝ → E` satisfies
`HasDerivAt x (v (x t)) t` for all `t : ℝ`, then `x` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_of_forall_hasDerivAt {v : E → E} {x : ℝ → E}
    (hv : ContDiff ℝ ∞ v) (hx : ∀ t : ℝ, HasDerivAt x (v (x t)) t) :
    ContDiff ℝ ∞ x := by
  simpa using contDiff_succ_of_forall_hasDerivAt (n := (⊤ : ℕ∞)) hv hx

/-- **`C^∞` smoothness of whole-line global ODE solutions**: if `v : E → E` is `C^∞`, every
whole-line global ODE solution of $\dot{x} = v(x)$ is `C^∞` on `ℝ`. -/
theorem contDiff_of_isGlobalODESol {v : E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hv : ContDiff ℝ ∞ v) (hx : IsGlobalODESol v t₀ x₀ x) :
    ContDiff ℝ ∞ x :=
  contDiff_of_forall_hasDerivAt hv hx.hasDerivAt

end TwoSidedDefs

section OpenPreconnectedUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Uniqueness on open preconnected sets**: on any real normed space `E`, if `v : E → E` is
locally Lipschitz, `I ⊆ ℝ` is open and preconnected, `t₀ ∈ I`, `x t₀ = y t₀`, and both `x` and `y`
satisfy `HasDerivAt z (v (z t)) t` for all `t ∈ I`, then `Set.EqOn x y I`. -/
theorem eqOn_of_locallyLipschitz_isOpen_isPreconnected {v : E → E} {I : Set ℝ} {t₀ : ℝ}
    {x y : ℝ → E} (hv : LocallyLipschitz v) (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I) (hinit : x t₀ = y t₀)
    (hx : ∀ t ∈ I, HasDerivAt x (v (x t)) t)
    (hy : ∀ t ∈ I, HasDerivAt y (v (y t)) t) :
    EqOn x y I := by
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI_conn
  have hc_x : Continuous (fun t : I ↦ x t) :=
    (show ContinuousOn x I from fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt).domRestrict
  have hc_y : Continuous (fun t : I ↦ y t) :=
    (show ContinuousOn y I from fun t ht ↦ (hy t ht).continuousAt.continuousWithinAt).domRestrict
  have hopen : IsOpen {s : I | x s = y s} := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨r, hr, hrI⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hI_open.mem_nhds s.2)
    have hsub : Icc (s.1 - r) (s.1 + r) ⊆ I := by
      rwa [Real.closedBall_eq_Icc] at hrI
    have hfwd_sol : ∀ {z : ℝ → E}, z s.1 = x s.1 → (∀ t ∈ I, HasDerivAt z (v (z t)) t) →
        IsLocalForwardODESol v univ (x s.1) r (fun τ ↦ z (s.1 + τ)) := fun {z} hz0 hz ↦ by
      refine ⟨hr.le, by simpa using hz0, fun _ _ ↦ trivial, fun τ hτ ↦ ?_⟩
      have hmem : s.1 + τ ∈ I := hsub ⟨by linarith [hτ.1, hr.le], by linarith [hτ.2]⟩
      have hd : HasDerivAt (fun u ↦ z (s.1 + u)) (v (z (s.1 + τ))) τ := by
        simpa only [one_smul, Function.comp_def] using
          (hz (s.1 + τ) hmem).scomp τ ((hasDerivAt_id' τ).const_add s.1)
      exact hd.hasDerivWithinAt
    have hbwd_sol : ∀ {z : ℝ → E}, z s.1 = x s.1 → (∀ t ∈ I, HasDerivAt z (v (z t)) t) →
        IsLocalForwardODESol (-v) univ (x s.1) r (fun τ ↦ z (s.1 - τ)) := fun {z} hz0 hz ↦ by
      refine ⟨hr.le, by simpa using hz0, fun _ _ ↦ trivial, fun τ hτ ↦ ?_⟩
      have hmem : s.1 - τ ∈ I := hsub ⟨by linarith [hτ.2], by linarith [hτ.1, hr.le]⟩
      have hd : HasDerivAt (fun u ↦ z (s.1 - u)) ((-v) (z (s.1 - τ))) τ := by
        simpa only [neg_one_smul, Pi.neg_apply, Function.comp_def] using
          (hz (s.1 - τ) hmem).scomp τ ((hasDerivAt_id' τ).const_sub s.1)
      exact hd.hasDerivWithinAt
    have heq_pos := eqOn_Icc_of_locallyLipschitzOn hv.locallyLipschitzOn
      (hfwd_sol rfl hx) (hfwd_sol (Eq.symm hs) hy)
    have heq_neg := eqOn_Icc_of_locallyLipschitzOn
      (locallyLipschitz_neg_of_locallyLipschitz hv).locallyLipschitzOn
      (hbwd_sol rfl hx) (hbwd_sol (Eq.symm hs) hy)
    rw [nhds_subtype_eq_comap]
    refine Filter.mem_comap.mpr ⟨Ioo (s.1 - r) (s.1 + r),
      Ioo_mem_nhds (by linarith) (by linarith), fun u hu ↦ ?_⟩
    rcases le_total s.1 u with hle | hle
    · simpa using heq_pos (x := u - s.1) ⟨sub_nonneg.mpr hle, by linarith [hu.2]⟩
    · simpa using heq_neg (x := s.1 - u) ⟨sub_nonneg.mpr hle, by linarith [hu.1]⟩
  have hall := IsClopen.eq_univ (s := {s : I | x s = y s})
    ⟨isClosed_eq hc_x hc_y, hopen⟩ ⟨⟨t₀, ht₀⟩, hinit⟩
  exact fun t ht ↦ Set.eq_univ_iff_forall.mp hall ⟨t, ht⟩

/-- **Whole-line uniqueness**: for locally Lipschitz `v : E → E`, any two whole-line global ODE
solutions anchored at `(t₀, x₀)` are equal on `ℝ`. -/
theorem eq_of_isGlobalODESol_of_locallyLipschitz {v : E → E} {t₀ : ℝ} {x₀ : E} {x y : ℝ → E}
    (hv : LocallyLipschitz v) (hx : IsGlobalODESol v t₀ x₀ x) (hy : IsGlobalODESol v t₀ x₀ y) :
    x = y :=
  funext fun t ↦ eqOn_of_locallyLipschitz_isOpen_isPreconnected hv isOpen_univ isPreconnected_univ
    (mem_univ t₀) (hx.apply_init.trans hy.apply_init.symm)
    (fun s _ ↦ hx.hasDerivAt s) (fun s _ ↦ hy.hasDerivAt s) (mem_univ t)

end OpenPreconnectedUniqueness

section TwoSidedGluingAndContinuation

/-- Concatenation of a forward ray `xPos` (shifted to `[t₀, ∞)`) and a time-reversed ray `xNeg`
(reflected to `(-∞, t₀]`) across the anchor time `t₀`. -/
noncomputable def glueTwoSided {E : Type*} (t₀ : ℝ) (xPos xNeg : ℝ → E) (t : ℝ) : E :=
  if t₀ ≤ t then xPos (t - t₀) else xNeg (t₀ - t)

/-- Defining equality for `PaperLib.GlobalContinuation.glueTwoSided`. -/
theorem glueTwoSided_def {E : Type*} (t₀ : ℝ) (xPos xNeg : ℝ → E) (t : ℝ) :
    glueTwoSided t₀ xPos xNeg t = if t₀ ≤ t then xPos (t - t₀) else xNeg (t₀ - t) := by
  rw [glueTwoSided]

@[simp, grind =]
theorem glueTwoSided_of_ge {E : Type*} {t₀ t : ℝ} (xPos xNeg : ℝ → E) (ht : t₀ ≤ t) :
    glueTwoSided t₀ xPos xNeg t = xPos (t - t₀) := ite_eq_left ht

@[simp, grind =]
theorem glueTwoSided_of_lt {E : Type*} {t₀ t : ℝ} (xPos xNeg : ℝ → E) (ht : t < t₀) :
    glueTwoSided t₀ xPos xNeg t = xNeg (t₀ - t) := ite_eq_right (not_le.mpr ht)

/-- On `(-∞, t₀]`, `PaperLib.GlobalContinuation.glueTwoSided t₀ xPos xNeg` agrees with
`t ↦ xNeg (t₀ - t)` whenever `xNeg 0 = xPos 0`. -/
theorem glueTwoSided_eq_left {E : Type*} {t₀ t : ℝ} {xPos xNeg : ℝ → E}
    (hmatch : xNeg 0 = xPos 0) (ht : t ≤ t₀) :
    glueTwoSided t₀ xPos xNeg t = xNeg (t₀ - t) :=
  ht.lt_or_eq.elim (glueTwoSided_of_lt xPos xNeg) fun h ↦ by
    rw [h, glueTwoSided_of_ge xPos xNeg le_rfl, sub_self, hmatch]

section NormedGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Two-sided ray gluing**: concatenating a global forward solution `xPos` of `v` starting at
`x₀` with a global forward solution `xNeg` of `-v` starting at `x₀` across `t₀` produces a
whole-line global ODE solution anchored at `(t₀, x₀)`. -/
theorem isGlobalODESol_glueTwoSided {v : E → E} {t₀ : ℝ} {x₀ : E} {xPos xNeg : ℝ → E}
    (hxPos : IsGlobalForwardODESol v univ x₀ xPos)
    (hxNeg : IsGlobalForwardODESol (-v) univ x₀ xNeg) :
    IsGlobalODESol v t₀ x₀ (glueTwoSided t₀ xPos xNeg) := by
  let g := glueTwoSided t₀ xPos xNeg
  have hg_right : EqOn g (fun u ↦ xPos (u - t₀)) (Ici t₀) :=
    fun _ hs ↦ glueTwoSided_of_ge xPos xNeg hs
  have hg_left : EqOn g (fun u ↦ xNeg (t₀ - u)) (Iic t₀) :=
    fun _ hs ↦ glueTwoSided_eq_left (hxNeg.apply_zero.trans hxPos.apply_zero.symm) hs
  have hd_right : ∀ t ∈ Ici t₀, HasDerivWithinAt g (v (g t)) (Ici t₀) t := fun t ht ↦ by
    have hmaps : MapsTo (fun u : ℝ ↦ u - t₀) (Ici t₀) (Ici 0) := fun _ hu ↦ sub_nonneg.mpr hu
    have hd : HasDerivWithinAt (fun u ↦ xPos (u - t₀)) (v (xPos (t - t₀))) (Ici t₀) t := by
      simpa only [one_smul, Function.comp_def] using
        (hxPos.hasDerivWithinAt (hmaps ht)).scomp t
          ((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt hmaps
    rw [hg_right ht]; exact hd.congr hg_right (hg_right ht)
  have hd_left : ∀ t ∈ Iic t₀, HasDerivWithinAt g (v (g t)) (Iic t₀) t := fun t ht ↦ by
    have hmaps : MapsTo (fun u : ℝ ↦ t₀ - u) (Iic t₀) (Ici 0) := fun _ hu ↦ sub_nonneg.mpr hu
    have hd : HasDerivWithinAt (fun u ↦ xNeg (t₀ - u)) (v (xNeg (t₀ - t))) (Iic t₀) t := by
      simpa only [neg_one_smul, Pi.neg_apply, neg_neg, Function.comp_def] using
        (hxNeg.hasDerivWithinAt (hmaps ht)).scomp t
          ((hasDerivAt_id' t).const_sub t₀).hasDerivWithinAt hmaps
    rw [hg_left ht]; exact hd.congr hg_left (hg_left ht)
  refine ⟨by rw [glueTwoSided_of_ge xPos xNeg le_rfl, sub_self, hxPos.apply_zero], fun t ↦ ?_⟩
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact (hd_left t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
    exact (hd_left t le_rfl).union (hd_right t le_rfl)
  · exact (hd_right t hgt.le).hasDerivAt (Ici_mem_nhds hgt)

end NormedGluing

section ProperTwoSided

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Two-sided whole-line global continuation under horizon-dependent norm bounds**: on a proper
real normed space `E`, if `v : E → E` is locally Lipschitz and both forward local solutions of `v`
and forward local solutions of `-v` starting at `x₀` satisfy horizon-dependent norm bounds for
every `T ≥ 0`, then for every `t₀ : ℝ` there exists a unique whole-line global ODE solution
anchored at `(t₀, x₀)`. -/
theorem existsUnique_globalODESol_of_twoSided_horizon_bound {v : E → E}
    (hv : LocallyLipschitz v) (t₀ : ℝ) (x₀ : E)
    (hfwd : ∀ T ≥ 0, ∃ R : ℝ, ∀ τ ∈ Icc 0 T, ∀ z : ℝ → E,
      IsLocalForwardODESol v univ x₀ τ z → ∀ t ∈ Icc 0 τ, ‖z t‖ ≤ R)
    (hbwd : ∀ T ≥ 0, ∃ R : ℝ, ∀ τ ∈ Icc 0 T, ∀ z : ℝ → E,
      IsLocalForwardODESol (-v) univ x₀ τ z → ∀ t ∈ Icc 0 τ, ‖z t‖ ≤ R) :
    ∃! x : ℝ → E, IsGlobalODESol v t₀ x₀ x := by
  obtain ⟨xPos, hxPos, _⟩ := existsUnique_globalForwardODESol_of_horizon_bound hv x₀ hfwd
  obtain ⟨xNeg, hxNeg, _⟩ := existsUnique_globalForwardODESol_of_horizon_bound
    (locallyLipschitz_neg_of_locallyLipschitz hv) x₀ hbwd
  refine ⟨glueTwoSided t₀ xPos xNeg, isGlobalODESol_glueTwoSided hxPos hxNeg, fun y hy ↦ ?_⟩
  exact eq_of_isGlobalODESol_of_locallyLipschitz hv hy (isGlobalODESol_glueTwoSided hxPos hxNeg)

/-- **Unique whole-line global extension from a nonempty open preconnected set**: on a proper real
normed space `E`, if `v : E → E` is locally Lipschitz and satisfies two-sided horizon-dependent
norm bounds from every initial state `x₀ : E`, then every local ODE solution `y` on a nonempty open
preconnected subset `I ⊆ ℝ` extends uniquely to a whole-line solution `x` on `ℝ`. -/
theorem existsUnique_globalODESol_extension_of_open_preconnected {v : E → E} {I : Set ℝ}
    {y : ℝ → E} (hv : LocallyLipschitz v) (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) (hy : ∀ t ∈ I, HasDerivAt y (v (y t)) t)
    (hfwd : ∀ x₀ : E, ∀ T ≥ 0, ∃ R : ℝ, ∀ τ ∈ Icc 0 T, ∀ z : ℝ → E,
      IsLocalForwardODESol v univ x₀ τ z → ∀ t ∈ Icc 0 τ, ‖z t‖ ≤ R)
    (hbwd : ∀ x₀ : E, ∀ T ≥ 0, ∃ R : ℝ, ∀ τ ∈ Icc 0 T, ∀ z : ℝ → E,
      IsLocalForwardODESol (-v) univ x₀ τ z → ∀ t ∈ Icc 0 τ, ‖z t‖ ≤ R) :
    ∃! x : ℝ → E, (∀ t : ℝ, HasDerivAt x (v (x t)) t) ∧ EqOn x y I := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  obtain ⟨x, hx, huniq⟩ := existsUnique_globalODESol_of_twoSided_horizon_bound hv t₀ (y t₀)
    (hfwd (y t₀)) (hbwd (y t₀))
  have heq : EqOn x y I := eqOn_of_locallyLipschitz_isOpen_isPreconnected hv hI_open hI_conn ht₀
    hx.apply_init (fun t _ ↦ hx.hasDerivAt t) hy
  exact ⟨x, ⟨hx.hasDerivAt, heq⟩, fun z ⟨hz_sol, hz_eq⟩ ↦ huniq z ⟨hz_eq ht₀, hz_sol⟩⟩

end ProperTwoSided

end TwoSidedGluingAndContinuation

/-! ## 3. Second-Order Dissipative Potential Systems with Lower-Bounded Potentials -/

private lemma norm_sub_init_le_of_local_deriv_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q w : ℝ → E} {q₀ : E} {τ C : ℝ} (hq0 : q 0 = q₀)
    (hq_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt q (w t) (Icc 0 τ) t)
    (hw_bound : ∀ t ∈ Icc 0 τ, ‖w t‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖q t - q₀‖ ≤ C * t := by
  have hq_cont : ContinuousOn (fun s ↦ q s - q₀) (Icc 0 t) :=
    fun s hs ↦ ((hq_deriv s ⟨hs.1, hs.2.trans ht.2⟩).sub_const q₀).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2)
  have hq_right : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun u ↦ q u - q₀) (w s) (Ici s) s :=
    fun s hs ↦ (((hq_deriv s ⟨hs.1, hs.2.le.trans ht.2⟩).sub_const q₀).mono
      (Icc_subset_Icc hs.1 ht.2)).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
        fun _ hu ↦ ⟨hu.1, hu.2.le⟩)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := 0) (ε := C)
    hq_cont hq_right (by simp [hq0])
    (fun s hs ↦ by simpa using hw_bound s ⟨hs.1, hs.2.le.trans ht.2⟩) t ⟨ht.1, le_rfl⟩
  simpa [gronwallBound_K0] using hgron

section DampedPotentialHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Phase-space vector field `(q, w) ↦ (w, -k • w - gradient U q)` on `H × H` associated with the
second-order dissipative potential equation $\ddot{q} = -k \dot{q} - \nabla U(q)$. -/
noncomputable def dampedPotentialField (k : ℝ) (U : H → ℝ) (p : H × H) : H × H :=
  (p.2, -k • p.2 - gradient U p.1)

/-- Defining equality for `PaperLib.GlobalContinuation.dampedPotentialField`. -/
theorem dampedPotentialField_def (k : ℝ) (U : H → ℝ) (p : H × H) :
    dampedPotentialField k U p = (p.2, -k • p.2 - gradient U p.1) := by
  rw [dampedPotentialField]

@[simp, grind =]
theorem dampedPotentialField_apply (k : ℝ) (U : H → ℝ) (q w : H) :
    dampedPotentialField k U (q, w) = (w, -k • w - gradient U q) := by
  rw [dampedPotentialField]

@[simp]
theorem dampedPotentialField_fst (k : ℝ) (U : H → ℝ) (p : H × H) :
    (dampedPotentialField k U p).1 = p.2 := by
  rw [dampedPotentialField]

@[simp]
theorem dampedPotentialField_snd (k : ℝ) (U : H → ℝ) (p : H × H) :
    (dampedPotentialField k U p).2 = -k • p.2 - gradient U p.1 := by
  rw [dampedPotentialField]

/-- On a real Hilbert space, if `U : H → ℝ` is smooth (`C^∞`), then `gradient U : H → H` is smooth
(`C^∞`). -/
theorem contDiff_gradient_of_contDiff {U : H → ℝ} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (gradient U) :=
  (toDual ℝ H).symm.contDiff.comp (hU.fderiv_right le_rfl)

/-- If `U : H → ℝ` is smooth (`C^∞`), the phase-space vector field
`PaperLib.GlobalContinuation.dampedPotentialField k U` is smooth (`C^∞`) on `H × H`. -/
theorem contDiff_dampedPotentialField (k : ℝ) {U : H → ℝ} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (dampedPotentialField k U) :=
  contDiff_snd.prodMk
    ((contDiff_const.smul contDiff_snd).sub ((contDiff_gradient_of_contDiff hU).comp contDiff_fst))

/-- If `U : H → ℝ` is smooth (`C^∞`), `PaperLib.GlobalContinuation.dampedPotentialField k U` is
locally Lipschitz on `H × H`. -/
theorem locallyLipschitz_dampedPotentialField (k : ℝ) {U : H → ℝ} (hU : ContDiff ℝ ∞ U) :
    LocallyLipschitz (dampedPotentialField k U) :=
  ((contDiff_dampedPotentialField k hU).of_le (by simp)).locallyLipschitz

/-- Any global solution `q : ℝ → H` of $\ddot{q}(t) = -k \dot{q}(t) - \nabla U(q(t))$ with smooth
(`C^∞`) potential `U` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_of_dampedPotential_sol {k : ℝ} {U : H → ℝ} {q : ℝ → H}
    (hU : ContDiff ℝ ∞ U)
    (hq : ∀ t : ℝ, HasDerivAt q (deriv q t) t ∧
      HasDerivAt (deriv q) (-k • deriv q t - gradient U (q t)) t) :
    ContDiff ℝ ∞ q := by
  have hp : ∀ t : ℝ, HasDerivAt (fun s ↦ (q s, deriv q s))
      (dampedPotentialField k U (q t, deriv q t)) t :=
    fun t ↦ (hq t).1.prodMk (hq t).2
  exact contDiff_fst.comp (contDiff_of_forall_hasDerivAt (contDiff_dampedPotentialField k hU) hp)

private lemma hasDerivWithinAt_potential_comp {U : H → ℝ} (hU : ContDiff ℝ ∞ U) (m : ℝ)
    {q : ℝ → H} {v : H} {s : Set ℝ} {t : ℝ} (hq : HasDerivWithinAt q v s t) :
    HasDerivWithinAt (fun u ↦ U (q u) - m) ⟪gradient U (q t), v⟫ s t := by
  have hdiff : DifferentiableAt ℝ U (q t) :=
    (hU.differentiable (by simp)).differentiableAt
  have hcomp : HasDerivWithinAt (fun u ↦ U (q u) - m) (fderiv ℝ U (q t) v) s t :=
    (hdiff.hasFDerivAt.comp_hasDerivWithinAt t hq).sub_const m
  rwa [← inner_gradient_left] at hcomp

/-- **Forward energy dissipation and horizon norm bounds**: for `k ≥ 0` and smooth lower-bounded
`U : H → ℝ` (`U₀(q) = U(q) - inf U ≥ 0`), along any local forward solution `p = (q, w)` of
`PaperLib.GlobalContinuation.dampedPotentialField k U` on `[0, τ]` (`0 ≤ τ ≤ T`) starting at
`(q₀, v₀)`:
1. $\mathcal{E}(t) = \frac{1}{2}\|w(t)\|^2 + U_0(q(t))$ has derivative $-k\|w(t)\|^2 \le 0$ within
   `[0, τ]`;
2. $\mathcal{E}(t) \le \mathcal{E}(0)$ on `[0, τ]`; and
3. $\|w(t)\| \le V_+$ and $\|q(t)\| \le \|q_0\| + V_+ T$ on `[0, τ]`, where
   $V_+ = \sqrt{\|v_0\|^2 + 2 U_0(q_0)}$. -/
theorem dampedPotential_forward_energy_deriv_and_bound {k : ℝ} {U : H → ℝ}
    (hk : 0 ≤ k) (hU : ContDiff ℝ ∞ U) (hU_bdd : BddBelow (range U))
    {T τ : ℝ} (hτ : τ ∈ Icc 0 T) (q₀ v₀ : H) {p : ℝ → H × H}
    (hp : IsLocalForwardODESol (dampedPotentialField k U) univ (q₀, v₀) τ p) :
    let m := sInf (range U)
    let U₀ := fun z ↦ U z - m
    let VPos := Real.sqrt (‖v₀‖ ^ 2 + 2 * U₀ q₀)
    (∀ t ∈ Icc 0 τ, HasDerivWithinAt
      (fun s ↦ (1 / 2 : ℝ) * ‖(p s).2‖ ^ 2 + U₀ (p s).1) (-k * ‖(p t).2‖ ^ 2) (Icc 0 τ) t) ∧
    (∀ t ∈ Icc 0 τ,
      (1 / 2 : ℝ) * ‖(p t).2‖ ^ 2 + U₀ (p t).1 ≤ (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + U₀ q₀) ∧
    (∀ t ∈ Icc 0 τ, ‖(p t).2‖ ≤ VPos ∧ ‖(p t).1‖ ≤ ‖q₀‖ + VPos * T) := by
  intro m U₀ VPos
  have hU₀_nonneg : ∀ z : H, 0 ≤ U₀ z := fun z ↦ sub_nonneg.mpr (csInf_le hU_bdd (mem_range_self z))
  have hq0 : (p 0).1 = q₀ := congrArg Prod.fst hp.apply_zero
  have hw0 : (p 0).2 = v₀ := congrArg Prod.snd hp.apply_zero
  have hq_d : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun s ↦ (p s).1) (p t).2 (Icc 0 τ) t :=
    fun t ht ↦ (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t
      (hp.hasDerivWithinAt ht)
  have hw_d : ∀ t ∈ Icc 0 τ,
      HasDerivWithinAt (fun s ↦ (p s).2) (-k • (p t).2 - gradient U (p t).1) (Icc 0 τ) t :=
    fun t ht ↦ (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t
      (hp.hasDerivWithinAt ht)
  let E_fn : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖(p s).2‖ ^ 2 + U₀ (p s).1
  have hE_d : ∀ t ∈ Icc 0 τ, HasDerivWithinAt E_fn (-k * ‖(p t).2‖ ^ 2) (Icc 0 τ) t := by
    intro t ht
    have hkin : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖(p s).2‖ ^ 2)
        ⟪(p t).2, -k • (p t).2 - gradient U (p t).1⟫ (Icc 0 τ) t := by
      have h1 : HasDerivWithinAt (fun s ↦ ⟪(p s).2, (p s).2⟫)
          (⟪(p t).2, -k • (p t).2 - gradient U (p t).1⟫ +
            ⟪-k • (p t).2 - gradient U (p t).1, (p t).2⟫) (Icc 0 τ) t :=
        HasDerivWithinAt.inner ℝ (hw_d t ht) (hw_d t ht)
      have h2 := (h1.congr (fun s _ ↦ (real_inner_self_eq_norm_sq (p s).2).symm)
        (real_inner_self_eq_norm_sq (p t).2).symm).const_mul (1 / 2 : ℝ)
      refine h2.congr_deriv ?_
      rw [real_inner_comm (-k • (p t).2 - gradient U (p t).1) (p t).2]; ring
    have hpot := hasDerivWithinAt_potential_comp hU m (hq_d t ht)
    refine (hkin.add hpot).congr_deriv ?_
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (gradient U (p t).1) (p t).2]
    ring
  have hE_le : ∀ t ∈ Icc 0 τ, E_fn t ≤ (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + U₀ q₀ := by
    intro t ht
    have hright : ∀ s ∈ Ico 0 τ, HasDerivWithinAt E_fn (-k * ‖(p s).2‖ ^ 2) (Ici s) s :=
      fun s hs ↦ ((hE_d s (Ico_subset_Icc_self hs)).mono
        (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
          fun _ hu ↦ ⟨hu.1, hu.2.le⟩)
    have hcomp := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (fun s hs ↦ (hE_d s hs).continuousWithinAt) hright
      (fun s _ ↦ by nlinarith [sq_nonneg ‖(p s).2‖]) ht
    simpa [E_fn, hq0, hw0] using hcomp
  have hV_nonneg : 0 ≤ VPos := Real.sqrt_nonneg _
  have hw_bound : ∀ t ∈ Icc 0 τ, ‖(p t).2‖ ≤ VPos := fun t ht ↦ by
    have hEt : (1 / 2 : ℝ) * ‖(p t).2‖ ^ 2 + U₀ (p t).1 ≤ (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + U₀ q₀ :=
      hE_le t ht
    have hsq : ‖(p t).2‖ ^ 2 ≤ ‖v₀‖ ^ 2 + 2 * U₀ q₀ := by
      linarith [hEt, hU₀_nonneg (p t).1]
    simpa only [Real.sqrt_sq (norm_nonneg (p t).2)] using Real.sqrt_le_sqrt hsq
  refine ⟨hE_d, hE_le, fun t ht ↦ ⟨hw_bound t ht, ?_⟩⟩
  have hsub := norm_sub_init_le_of_local_deriv_bound hq0 hq_d hw_bound ht
  have htT : VPos * t ≤ VPos * T := mul_le_mul_of_nonneg_left (ht.2.trans hτ.2) hV_nonneg
  calc ‖(p t).1‖ ≤ ‖(p t).1 - q₀‖ + ‖q₀‖ := norm_le_norm_sub_add (p t).1 q₀
    _ ≤ ‖q₀‖ + VPos * T := by linarith

/-- **Backward weighted-energy dissipation and horizon norm bounds**: for `k ≥ 0` and smooth
lower-bounded `U : H → ℝ` (`U₀(q) = U(q) - inf U ≥ 0`), along any local forward solution
`p = (q_-, w_-)` of `-PaperLib.GlobalContinuation.dampedPotentialField k U` on `[0, τ]`
(`0 ≤ τ ≤ T`) starting at `(q₀, v₀)`:
1. $\Phi(s) = e^{-2ks}(\|w_-(s)\|^2 + 2 U_0(q_-(s)))$ has derivative
   $-4k e^{-2ks} U_0(q_-(s)) \le 0$ within `[0, τ]`;
2. $\Phi(s) \le \Phi(0) = \|v_0\|^2 + 2 U_0(q_0)$ on `[0, τ]`; and
3. $\|w_-(s)\| \le V_-(T)$ and $\|q_-(s)\| \le \|q_0\| + V_-(T) T$ on `[0, τ]`, where
   $V_-(T) = e^{kT}\sqrt{\|v_0\|^2 + 2 U_0(q_0)}$. -/
theorem dampedPotential_backward_weighted_energy_deriv_and_bound {k : ℝ} {U : H → ℝ}
    (hk : 0 ≤ k) (hU : ContDiff ℝ ∞ U) (hU_bdd : BddBelow (range U))
    {T τ : ℝ} (hτ : τ ∈ Icc 0 T) (q₀ v₀ : H) {p : ℝ → H × H}
    (hp : IsLocalForwardODESol (-dampedPotentialField k U) univ (q₀, v₀) τ p) :
    let m := sInf (range U)
    let U₀ := fun z ↦ U z - m
    let VNeg := Real.exp (k * T) * Real.sqrt (‖v₀‖ ^ 2 + 2 * U₀ q₀)
    (∀ s ∈ Icc 0 τ, HasDerivWithinAt
      (fun u ↦ Real.exp (-2 * k * u) * (‖(p u).2‖ ^ 2 + 2 * U₀ (p u).1))
      (-4 * k * Real.exp (-2 * k * s) * U₀ (p s).1) (Icc 0 τ) s) ∧
    (∀ s ∈ Icc 0 τ,
      Real.exp (-2 * k * s) * (‖(p s).2‖ ^ 2 + 2 * U₀ (p s).1) ≤ ‖v₀‖ ^ 2 + 2 * U₀ q₀) ∧
    (∀ s ∈ Icc 0 τ, ‖(p s).2‖ ≤ VNeg ∧ ‖(p s).1‖ ≤ ‖q₀‖ + VNeg * T) := by
  intro m U₀ VNeg
  have hU₀_nonneg : ∀ z : H, 0 ≤ U₀ z := fun z ↦ sub_nonneg.mpr (csInf_le hU_bdd (mem_range_self z))
  have hq0 : (p 0).1 = q₀ := congrArg Prod.fst hp.apply_zero
  have hw0 : (p 0).2 = v₀ := congrArg Prod.snd hp.apply_zero
  have hq_d : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun u ↦ (p u).1) (-(p s).2) (Icc 0 τ) s :=
    fun s hs ↦ (hp.hasDerivWithinAt hs).fst
  have hw_d : ∀ s ∈ Icc 0 τ,
      HasDerivWithinAt (fun u ↦ (p u).2) (k • (p s).2 + gradient U (p s).1) (Icc 0 τ) s :=
    fun s hs ↦ by
      have h1 : HasDerivWithinAt (fun u ↦ (p u).2)
          (((-dampedPotentialField k U) (p s)).2) (Icc 0 τ) s :=
        (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt s (hp.hasDerivWithinAt hs)
      refine h1.congr_deriv ?_
      change -(-k • (p s).2 - gradient U (p s).1) = k • (p s).2 + gradient U (p s).1
      rw [neg_sub, neg_smul, sub_neg_eq_add, add_comm]
  let G : ℝ → ℝ := fun u ↦ ‖(p u).2‖ ^ 2 + 2 * U₀ (p u).1
  let Φ : ℝ → ℝ := fun u ↦ Real.exp (-2 * k * u) * G u
  have hG_d : ∀ s ∈ Icc 0 τ, HasDerivWithinAt G (2 * k * ‖(p s).2‖ ^ 2) (Icc 0 τ) s := by
    intro s hs
    have hkin : HasDerivWithinAt (fun u ↦ ‖(p u).2‖ ^ 2)
        (2 * ⟪(p s).2, k • (p s).2 + gradient U (p s).1⟫) (Icc 0 τ) s := by
      have h1 : HasDerivWithinAt (fun u ↦ ⟪(p u).2, (p u).2⟫)
          (⟪(p s).2, k • (p s).2 + gradient U (p s).1⟫ +
            ⟪k • (p s).2 + gradient U (p s).1, (p s).2⟫) (Icc 0 τ) s :=
        HasDerivWithinAt.inner ℝ (hw_d s hs) (hw_d s hs)
      refine (h1.congr (fun u _ ↦ (real_inner_self_eq_norm_sq (p u).2).symm)
        (real_inner_self_eq_norm_sq (p s).2).symm).congr_deriv ?_
      rw [real_inner_comm (k • (p s).2 + gradient U (p s).1) (p s).2, two_mul]
    have hpot := (hasDerivWithinAt_potential_comp hU m (hq_d s hs)).const_mul 2
    refine (hkin.add hpot).congr_deriv ?_
    rw [inner_add_right, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq,
      real_inner_comm (gradient U (p s).1) (p s).2]
    ring
  have hΦ_d : ∀ s ∈ Icc 0 τ,
      HasDerivWithinAt Φ (-4 * k * Real.exp (-2 * k * s) * U₀ (p s).1) (Icc 0 τ) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-2 * k * u))
        ((-2 * k) * Real.exp (-2 * k * s)) (Icc 0 τ) s := by
      simpa only [mul_one, mul_comm (Real.exp _)] using
        (((hasDerivAt_id' s).const_mul (-2 * k)).exp).hasDerivWithinAt
    refine (hexp.mul (hG_d s hs)).congr_deriv ?_
    dsimp only [G]; ring
  have hΦ_le : ∀ s ∈ Icc 0 τ, Φ s ≤ ‖v₀‖ ^ 2 + 2 * U₀ q₀ := by
    intro s hs
    have hright : ∀ u ∈ Ico 0 τ,
        HasDerivWithinAt Φ (-4 * k * Real.exp (-2 * k * u) * U₀ (p u).1) (Ici u) u :=
      fun u hu ↦ ((hΦ_d u (Ico_subset_Icc_self hu)).mono
        (Icc_subset_Icc_left hu.1)).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Ici u) (Iio_mem_nhds hu.2))
          fun _ hv ↦ ⟨hv.1, hv.2.le⟩)
    have hcomp := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (fun u hu ↦ (hΦ_d u hu).continuousWithinAt) hright
      (fun u _ ↦ by
        have hpos : 0 ≤ 4 * k * Real.exp (-2 * k * u) * U₀ (p u).1 :=
          mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hU₀_nonneg (p u).1)
        linarith) hs
    simpa [Φ, G, hq0, hw0] using hcomp
  have hV_nonneg : 0 ≤ VNeg := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hw_bound : ∀ s ∈ Icc 0 τ, ‖(p s).2‖ ≤ VNeg := fun s hs ↦ by
    have h1 : Real.exp (-2 * k * s) * ‖(p s).2‖ ^ 2 ≤ ‖v₀‖ ^ 2 + 2 * U₀ q₀ := by
      have hnn : 0 ≤ Real.exp (-2 * k * s) * (2 * U₀ (p s).1) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg zero_le_two (hU₀_nonneg (p s).1))
      linarith [hΦ_le s hs, show Φ s = Real.exp (-2 * k * s) * ‖(p s).2‖ ^ 2 +
        Real.exp (-2 * k * s) * (2 * U₀ (p s).1) by dsimp [Φ, G]; ring]
    have h2 : ‖(p s).2‖ ^ 2 ≤ Real.exp (2 * k * s) * (‖v₀‖ ^ 2 + 2 * U₀ q₀) := by
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * k * s)).le
      have hcancel : Real.exp (2 * k * s) * Real.exp (-2 * k * s) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rwa [← mul_assoc, hcancel, one_mul] at hm
    have hsT : s ≤ T := hs.2.trans hτ.2
    have hexp_le : Real.exp (2 * k * s) ≤ (Real.exp (k * T)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
    have h3 : ‖(p s).2‖ ^ 2 ≤ VNeg ^ 2 := by
      have hbase_nn : 0 ≤ ‖v₀‖ ^ 2 + 2 * U₀ q₀ :=
        add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hU₀_nonneg q₀))
      calc ‖(p s).2‖ ^ 2 ≤ Real.exp (2 * k * s) * (‖v₀‖ ^ 2 + 2 * U₀ q₀) := h2
        _ ≤ (Real.exp (k * T)) ^ 2 * (‖v₀‖ ^ 2 + 2 * U₀ q₀) :=
            mul_le_mul_of_nonneg_right hexp_le hbase_nn
        _ = VNeg ^ 2 := by dsimp [VNeg]; rw [mul_pow, Real.sq_sqrt hbase_nn]
    simpa only [Real.sqrt_sq (norm_nonneg (p s).2), Real.sqrt_sq hV_nonneg] using
      Real.sqrt_le_sqrt h3
  refine ⟨hΦ_d, hΦ_le, fun s hs ↦ ⟨hw_bound s hs, ?_⟩⟩
  have hsub := norm_sub_init_le_of_local_deriv_bound (w := fun u ↦ -(p u).2) hq0 hq_d
    (fun u hu ↦ by simpa only [norm_neg] using hw_bound u hu) hs
  have hsT : VNeg * s ≤ VNeg * T := mul_le_mul_of_nonneg_left (hs.2.trans hτ.2) hV_nonneg
  calc ‖(p s).1‖ ≤ ‖(p s).1 - q₀‖ + ‖q₀‖ := norm_le_norm_sub_add (p s).1 q₀
    _ ≤ ‖q₀‖ + VNeg * T := by linarith

end DampedPotentialHilbert

section DampedPotentialFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma dampedPotential_fwd_horizon_bound {k : ℝ} {U : H → ℝ}
    (hk : 0 ≤ k) (hU : ContDiff ℝ ∞ U) (hU_bdd : BddBelow (range U))
    (p₀ : H × H) (T : ℝ) (_ : 0 ≤ T) :
    ∃ R : ℝ, ∀ τ ∈ Icc 0 T, ∀ p : ℝ → H × H,
      IsLocalForwardODESol (dampedPotentialField k U) univ p₀ τ p →
      ∀ t ∈ Icc 0 τ, ‖p t‖ ≤ R := by
  let VPos := Real.sqrt (‖p₀.2‖ ^ 2 + 2 * (U p₀.1 - sInf (range U)))
  refine ⟨max (‖p₀.1‖ + VPos * T) VPos, fun τ hτ p hp t ht ↦ ?_⟩
  obtain ⟨_, _, hbounds⟩ :=
    dampedPotential_forward_energy_deriv_and_bound hk hU hU_bdd hτ p₀.1 p₀.2 hp
  obtain ⟨hw, hq⟩ := hbounds t ht
  rw [Prod.norm_def]
  exact max_le_max hq hw

private lemma dampedPotential_bwd_horizon_bound {k : ℝ} {U : H → ℝ}
    (hk : 0 ≤ k) (hU : ContDiff ℝ ∞ U) (hU_bdd : BddBelow (range U))
    (p₀ : H × H) (T : ℝ) (_ : 0 ≤ T) :
    ∃ R : ℝ, ∀ τ ∈ Icc 0 T, ∀ p : ℝ → H × H,
      IsLocalForwardODESol (-dampedPotentialField k U) univ p₀ τ p →
      ∀ s ∈ Icc 0 τ, ‖p s‖ ≤ R := by
  let VNeg := Real.exp (k * T) * Real.sqrt (‖p₀.2‖ ^ 2 + 2 * (U p₀.1 - sInf (range U)))
  refine ⟨max (‖p₀.1‖ + VNeg * T) VNeg, fun τ hτ p hp s hs ↦ ?_⟩
  obtain ⟨_, _, hbounds⟩ :=
    dampedPotential_backward_weighted_energy_deriv_and_bound hk hU hU_bdd hτ p₀.1 p₀.2 hp
  obtain ⟨hw, hq⟩ := hbounds s hs
  rw [Prod.norm_def]
  exact max_le_max hq hw

/-- **Global whole-line existence, uniqueness, and `C^∞` smoothness for second-order dissipative
potential systems**: on a finite-dimensional real Hilbert space `H`, for `0 ≤ k` and any smooth
(`C^∞`) potential `U : H → ℝ` bounded from below, every initial condition `(t₀, q₀, v₀)` admits a
unique global solution `q : ℝ → H` of $\ddot{q}(t) = -k \dot{q}(t) - \nabla U(q(t))$ on `ℝ`, and
`q` is `C^∞`. -/
theorem existsUnique_global_dampedPotential_ivp {k : ℝ} {U : H → ℝ}
    (hk : 0 ≤ k) (hU : ContDiff ℝ ∞ U) (hU_bdd : BddBelow (range U))
    (t₀ : ℝ) (q₀ v₀ : H) :
    ∃ q : ℝ → H,
      q t₀ = q₀ ∧ deriv q t₀ = v₀ ∧
      (∀ t : ℝ, HasDerivAt q (deriv q t) t ∧
        HasDerivAt (deriv q) (-k • deriv q t - gradient U (q t)) t) ∧
      ContDiff ℝ ∞ q ∧
      ∀ q₂ : ℝ → H, q₂ t₀ = q₀ → deriv q₂ t₀ = v₀ →
        (∀ t : ℝ, HasDerivAt q₂ (deriv q₂ t) t ∧
          HasDerivAt (deriv q₂) (-k • deriv q₂ t - gradient U (q₂ t)) t) →
        q₂ = q := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_globalODESol_of_twoSided_horizon_bound
    (locallyLipschitz_dampedPotentialField k hU) t₀ (q₀, v₀)
    (dampedPotential_fwd_horizon_bound hk hU hU_bdd (q₀, v₀))
    (dampedPotential_bwd_horizon_bound hk hU hU_bdd (q₀, v₀))
  let q : ℝ → H := fun t ↦ (p t).1
  let w : ℝ → H := fun t ↦ (p t).2
  have hq_w : ∀ t : ℝ, HasDerivAt q (w t) t :=
    fun t ↦ (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivAt t (hp.hasDerivAt t)
  have hw_eq : deriv q = w := funext fun t ↦ (hq_w t).deriv
  have hq_sol : ∀ t : ℝ, HasDerivAt q (deriv q t) t ∧
      HasDerivAt (deriv q) (-k • deriv q t - gradient U (q t)) t := by
    intro t; rw [hw_eq]
    exact ⟨hq_w t, (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivAt t (hp.hasDerivAt t)⟩
  refine ⟨q, congrArg Prod.fst hp.apply_init,
    by rw [hw_eq]; exact congrArg Prod.snd hp.apply_init,
    hq_sol, contDiff_of_dampedPotential_sol hU hq_sol, fun q₂ hq₂0 hv₂0 hq₂ ↦ ?_⟩
  have hp₂ : IsGlobalODESol (dampedPotentialField k U) t₀ (q₀, v₀) (fun t ↦ (q₂ t, deriv q₂ t)) :=
    ⟨Prod.ext hq₂0 hv₂0, fun t ↦ (hq₂ t).1.prodMk (hq₂ t).2⟩
  have heq_p := huniq _ hp₂
  exact funext fun t ↦ congrArg Prod.fst (congrFun heq_p t)

/-- **Unique global whole-line extension for second-order dissipative potential systems**: on a
finite-dimensional real Hilbert space `H`, for `0 ≤ k` and any smooth (`C^∞`) potential `U : H → ℝ`
bounded from below, every local solution `q` of $\ddot{q}(t) = -k \dot{q}(t) - \nabla U(q(t))$ on a
nonempty open preconnected subset `I ⊆ ℝ` extends uniquely to a `C^∞` global solution `qExt` on `ℝ`
satisfying `Set.EqOn qExt q I` and `Set.EqOn (deriv qExt) (deriv q) I`. -/
theorem existsUnique_global_dampedPotential_extension {k : ℝ} {U : H → ℝ} {I : Set ℝ}
    {q : ℝ → H} (hk : 0 ≤ k) (hU : ContDiff ℝ ∞ U) (hU_bdd : BddBelow (range U))
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : ∀ t ∈ I, HasDerivAt q (deriv q t) t ∧
      HasDerivAt (deriv q) (-k • deriv q t - gradient U (q t)) t) :
    ∃ qExt : ℝ → H,
      (∀ t : ℝ, HasDerivAt qExt (deriv qExt t) t ∧
        HasDerivAt (deriv qExt) (-k • deriv qExt t - gradient U (qExt t)) t) ∧
      ContDiff ℝ ∞ qExt ∧
      EqOn qExt q I ∧
      EqOn (deriv qExt) (deriv q) I ∧
      ∀ q₂ : ℝ → H,
        (∀ t : ℝ, HasDerivAt q₂ (deriv q₂ t) t ∧
          HasDerivAt (deriv q₂) (-k • deriv q₂ t - gradient U (q₂ t)) t) →
        EqOn q₂ q I →
        q₂ = qExt := by
  let y : ℝ → H × H := fun t ↦ (q t, deriv q t)
  have hy : ∀ t ∈ I, HasDerivAt y (dampedPotentialField k U (y t)) t :=
    fun t ht ↦ (hq t ht).1.prodMk (hq t ht).2
  obtain ⟨p, ⟨hp_sol, hp_eq⟩, huniq⟩ := existsUnique_globalODESol_extension_of_open_preconnected
    (locallyLipschitz_dampedPotentialField k hU) hI_ne hI_open hI_conn hy
    (dampedPotential_fwd_horizon_bound hk hU hU_bdd)
    (dampedPotential_bwd_horizon_bound hk hU hU_bdd)
  let qExt : ℝ → H := fun t ↦ (p t).1
  let wExt : ℝ → H := fun t ↦ (p t).2
  have hqExt_w : ∀ t : ℝ, HasDerivAt qExt (wExt t) t :=
    fun t ↦ (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivAt t (hp_sol t)
  have hwExt_eq : deriv qExt = wExt := funext fun t ↦ (hqExt_w t).deriv
  have hqExt_sol : ∀ t : ℝ, HasDerivAt qExt (deriv qExt t) t ∧
      HasDerivAt (deriv qExt) (-k • deriv qExt t - gradient U (qExt t)) t := by
    intro t; rw [hwExt_eq]
    exact ⟨hqExt_w t, (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivAt t (hp_sol t)⟩
  have hqExt_eq : EqOn qExt q I := fun t ht ↦ congrArg Prod.fst (hp_eq ht)
  have hdqExt_eq : EqOn (deriv qExt) (deriv q) I := fun t ht ↦ by
    rw [hwExt_eq]; exact congrArg Prod.snd (hp_eq ht)
  refine ⟨qExt, hqExt_sol, contDiff_of_dampedPotential_sol hU hqExt_sol, hqExt_eq, hdqExt_eq,
    fun q₂ hq₂ hq₂_eq ↦ ?_⟩
  have hdq₂_eq : EqOn (deriv q₂) (deriv q) I := fun t ht ↦
    (hq₂_eq.eventuallyEq_of_mem (hI_open.mem_nhds ht)).deriv_eq
  have heq_p := huniq (fun t ↦ (q₂ t, deriv q₂ t))
    ⟨fun t ↦ (hq₂ t).1.prodMk (hq₂ t).2, fun t ht ↦ Prod.ext (hq₂_eq ht) (hdq₂_eq ht)⟩
  exact funext fun t ↦ congrArg Prod.fst (congrFun heq_p t)

end DampedPotentialFiniteDim

/-! ## 4. Non-Coercive Positive Witness and Blow-Up Sharpness Counterexamples -/

section Witnesses

/-- Every nonempty sublevel set `{q : ℝ | Real.cos q ≤ c}` (`c ≥ -1`) of the bounded smooth
potential `U(q) = cos q` is noncompact (unbounded), demonstrating that `cos` is non-coercive. -/
theorem not_isCompact_sublevel_cos {c : ℝ} (hc : -1 ≤ c) :
    ¬ IsCompact {q : ℝ | Real.cos q ≤ c} := by
  intro hcomp
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (|R| / Real.pi)
  let q : ℝ := (2 * (n : ℝ) + 1) * Real.pi
  have hcos : Real.cos q = -1 := by
    dsimp only [q]
    rw [add_mul, one_mul, mul_assoc, Real.cos_add_pi, Real.cos_two_mul, Real.cos_nat_mul_pi]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> norm_num [pow_add, pow_mul]
  have hmem : q ∈ {z : ℝ | Real.cos z ≤ c} := by simp [hcos, hc]
  have hle : |q| ≤ R := by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (hR hmem)
  have hgt : R < |q| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hn' : |R| < (n : ℝ) * Real.pi := (div_lt_iff₀ hpi).mp hn
    calc R ≤ |R| := le_abs_self R
      _ < (n : ℝ) * Real.pi := hn'
      _ < q := by dsimp [q]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ = |q| := (abs_of_pos hq_pos).symm
  linarith

/-- **Non-coercive bounded smooth potential witness (damped nonlinear pendulum)**: for `0 ≤ k` and
any initial data `(t₀, q₀, v₀) ∈ ℝ³`, the pendulum equation $\ddot{q}(t) = -k \dot{q}(t) +
\sin(q(t))$ (`U = cos`) admits a unique global solution `q : ℝ → ℝ`, and `q` is `C^∞`. -/
theorem existsUnique_global_dampedPotential_cos {k : ℝ} (hk : 0 ≤ k) (t₀ q₀ v₀ : ℝ) :
    ∃ q : ℝ → ℝ,
      q t₀ = q₀ ∧ deriv q t₀ = v₀ ∧
      (∀ t : ℝ, HasDerivAt q (deriv q t) t ∧
        HasDerivAt (deriv q) (-k * deriv q t + Real.sin (q t)) t) ∧
      ContDiff ℝ ∞ q ∧
      ∀ q₂ : ℝ → ℝ, q₂ t₀ = q₀ → deriv q₂ t₀ = v₀ →
        (∀ t : ℝ, HasDerivAt q₂ (deriv q₂ t) t ∧
          HasDerivAt (deriv q₂) (-k * deriv q₂ t + Real.sin (q₂ t)) t) →
        q₂ = q := by
  have hcos_grad : ∀ z : ℝ, gradient Real.cos z = -Real.sin z := fun z ↦ by
    rw [gradient_eq_deriv', Real.deriv_cos]
  obtain ⟨q, hq0, hv0, hsol, hcd, huniq⟩ := existsUnique_global_dampedPotential_ivp hk
    Real.contDiff_cos ⟨-1, by rintro _ ⟨z, rfl⟩; exact Real.neg_one_le_cos z⟩ t₀ q₀ v₀
  have hrw : ∀ (r : ℝ → ℝ) (t : ℝ),
      -k • deriv r t - gradient Real.cos (r t) = -k * deriv r t + Real.sin (r t) := fun r t ↦ by
    rw [hcos_grad, smul_eq_mul, sub_neg_eq_add]
  exact ⟨q, hq0, hv0, fun t ↦ ⟨(hsol t).1, hrw q t ▸ (hsol t).2⟩, hcd,
    fun q₂ hq₂0 hv₂0 hq₂ ↦ huniq q₂ hq₂0 hv₂0
      fun t ↦ ⟨(hq₂ t).1, (hrw q₂ t).symm ▸ (hq₂ t).2⟩⟩

/-- **First-order blow-up sharpness witness**: the smooth locally Lipschitz Riccati ODE
$\dot{x} = x^2$ on `ℝ` admits no whole-line global ODE solution anchored at `(0, 1)`. -/
theorem not_exists_isGlobalODESol_riccati_sq :
    ¬ ∃ x : ℝ → ℝ, IsGlobalODESol (fun z : ℝ ↦ z ^ 2) 0 1 x := by
  rintro ⟨x, hx⟩
  exact not_exists_globalForwardODESol_riccati_sq ⟨x, hx.to_isGlobalForwardODESol⟩

/-- Explicit local solution `t ↦ (1 - t)⁻¹` on `(-∞, 1)` for the smooth unbounded-below quartic
potential `U(q) = -(1 / 2) * q ^ 4` with `k = 0`. -/
theorem isLocalSol_dampedPotential_neg_quartic_Iio :
    let U : ℝ → ℝ := fun z ↦ -(1 / 2 : ℝ) * z ^ 4
    let q : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
    q 0 = 1 ∧ deriv q 0 = 1 ∧
      ∀ t ∈ Iio (1 : ℝ), HasDerivAt q (deriv q t) t ∧
        HasDerivAt (deriv q) (-(0 : ℝ) • deriv q t - gradient U (q t)) t := by
  intro U q
  have hgrad : ∀ z : ℝ, gradient U z = -2 * z ^ 3 := fun z ↦ by
    rw [gradient_eq_deriv']
    exact ((((hasDerivAt_pow 4 z).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring))).deriv
  have hq_d : ∀ t : ℝ, t < 1 → HasDerivAt q ((1 - t) ^ 2)⁻¹ t := fun t ht ↦ by
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    exact (((hasDerivAt_id' t).const_sub 1).inv hne).congr_deriv (by field_simp [hne])
  have hderiv_eq : ∀ t : ℝ, t < 1 → deriv q t = ((1 - t) ^ 2)⁻¹ :=
    fun t ht ↦ (hq_d t ht).deriv
  refine ⟨by norm_num [q], by rw [hderiv_eq 0 zero_lt_one]; norm_num, fun t (ht : t < 1) ↦ ?_⟩
  refine ⟨by rw [hderiv_eq t ht]; exact hq_d t ht, ?_⟩
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  have hd2_aux : HasDerivAt (fun s : ℝ ↦ ((1 - s) ^ 2)⁻¹)
      (-(0 : ℝ) • deriv q t - gradient U (q t)) t := by
    have hpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t :=
      (((hasDerivAt_id' t).const_sub 1).pow 2).congr_deriv (by ring)
    refine (hpow.inv (pow_ne_zero 2 hne)).congr_deriv ?_
    rw [hgrad, neg_zero, zero_smul, zero_sub]
    dsimp only [q]
    field_simp [hne]
  have hev : deriv q =ᶠ[𝓝 t] (fun s : ℝ ↦ ((1 - s) ^ 2)⁻¹) := by
    filter_upwards [Iio_mem_nhds ht] with s hs using hderiv_eq s hs
  exact hd2_aux.congr_of_eventuallyEq hev

/-- **Unbounded-below potential blow-up sharpness witness**: for the smooth (`C^∞`) unbounded-below
quartic potential `U(q) = -(1 / 2) * q ^ 4` on `ℝ` and `k = 0 ≥ 0`, no global solution exists on
`ℝ` with `q 0 = 1` and `deriv q 0 = 1` (so the local solution `t ↦ (1 - t)⁻¹` on `(-∞, 1)` admits
no global extension to `ℝ`). -/
theorem not_exists_global_dampedPotential_neg_quartic :
    let U : ℝ → ℝ := fun z ↦ -(1 / 2 : ℝ) * z ^ 4
    ContDiff ℝ ∞ U ∧ ¬ BddBelow (range U) ∧
      ¬ ∃ q : ℝ → ℝ, q 0 = 1 ∧ deriv q 0 = 1 ∧
        ∀ t : ℝ, HasDerivAt q (deriv q t) t ∧
          HasDerivAt (deriv q) (-(0 : ℝ) • deriv q t - gradient U (q t)) t := by
  intro U
  have hU_cd : ContDiff ℝ ∞ U := contDiff_const.mul (contDiff_id.pow 4)
  have hU_unb : ¬ BddBelow (range U) := by
    rintro ⟨B, hB⟩
    let z : ℝ := max (1 : ℝ) (2 * |B| + 2)
    have hz1 : 1 ≤ z := le_max_left _ _
    have hzB : 2 * |B| + 2 ≤ z := le_max_right _ _
    have hz4 : z ≤ z ^ 4 := le_self_pow₀ hz1 (by omega)
    have hle : B ≤ -(1 / 2 : ℝ) * z ^ 4 := hB (mem_range_self z)
    linarith [neg_abs_le B]
  refine ⟨hU_cd, hU_unb, ?_⟩
  rintro ⟨q, hq0, hv0, hq⟩
  obtain ⟨hq_star0, hv_star0, hq_star⟩ := isLocalSol_dampedPotential_neg_quartic_Iio
  let q_star : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
  have heq_p := eqOn_of_locallyLipschitz_isOpen_isPreconnected
    (locallyLipschitz_dampedPotentialField 0 hU_cd) isOpen_Iio isPreconnected_Iio
    (show (0 : ℝ) ∈ Iio 1 by norm_num)
    (Prod.ext (hq0.trans hq_star0.symm) (hv0.trans hv_star0.symm))
    (fun t _ ↦ (hq t).1.prodMk (hq t).2)
    (fun t ht ↦ (hq_star t ht).1.prodMk (hq_star t ht).2)
  have heq_q : EqOn q q_star (Iio 1) := fun t ht ↦ congrArg Prod.fst (heq_p ht)
  have hlim_q : Tendsto q (𝓝[<] 1) (𝓝 (q 1)) :=
    (hq 1).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsub_pos : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by
        have hc : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at hc; exact hc.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1); exact sub_pos.mpr ht⟩
  have hblow : Tendsto q (𝓝[<] 1) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsub_pos).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t ht; exact (heq_q ht).symm
  exact not_tendsto_atTop_of_tendsto_nhds hlim_q hblow

end Witnesses

end PaperLib.GlobalContinuation
