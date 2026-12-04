/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Dynamics.Flow.Kuramoto.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Global Homogeneous Kuramoto Flow, Invariance, and Synchronization Obstructions

This module develops (with standard Lean axioms) the dynamical flow theory for homogeneous
Kuramoto oscillator networks on finite simple graphs, building on the algebraic and spectral
foundations in `PaperLib.Dynamics.Flow.Kuramoto.Defs`:

1. **Global Kuramoto flow, synchronization, and critical connectivity**: global flows
   `PaperLib.SimpleGraph.weightedKuramotoFlow` and `PaperLib.SimpleGraph.kuramotoFlow` constructed
   via `ODE.nonautFlowGlobal`, the full-measure synchronization predicate
   `PaperLib.SimpleGraph.IsKuramotoSynchronizing`, and the critical connectivity threshold
   `PaperLib.SimpleGraph.criticalConnectivity`.
2. **ODE well-posedness, symmetries, conservation, and gradient-flow dissipation**: global
   Lipschitz bound (`PaperLib.SimpleGraph.weightedKuramotoField_lipschitz`), initial value, global
   differentiability and uniqueness, autonomous flow group law
   (`PaperLib.SimpleGraph.weightedKuramotoFlow_add`), joint continuity on `(V → ℝ) × ℝ`
   (`PaperLib.SimpleGraph.continuous_weightedKuramotoFlow`), fixed-point characterization of
   equilibria, invariance under uniform phase shifts and $2\pi\mathbb{Z}^V$ windings, conservation
   of total phase under symmetric weights (`PaperLib.SimpleGraph.sum_weightedKuramotoFlow_eq`),
   Fréchet differentiability of the potential
   (`PaperLib.SimpleGraph.hasFDerivAt_weightedKuramotoPotential`), energy dissipation along
   trajectories (`PaperLib.SimpleGraph.weightedKuramotoPotential_flow_antitone`), and
   graph-isomorphism equivariance (`PaperLib.SimpleGraph.Iso.kuramotoFlow_comp`,
   `PaperLib.SimpleGraph.Iso.isKuramotoSynchronizing_iff`).
3. **Local exponential stability and non-synchronization**: using the autonomous exponential
   stability theorem `ODE.expConv_of_hasFDerivAt_negDef_of_solution` on `EuclideanSpace ℝ V`
   restricted to the mean-zero hyperplane $\mathbf{1}^\perp$, every linearly stable equilibrium
   $\theta^*$ attracts an $L^2$ neighborhood exponentially up to its mean phase shift
   (`PaperLib.SimpleGraph.exists_ball_exp_tendsto_of_isLinearlyStableKuramoto`). Consequently, any
   non-consensus linearly stable equilibrium rules out full-measure synchronization
   (`PaperLib.SimpleGraph.not_isKuramotoSynchronizing_of_isLinearlyStableKuramoto`) and forces
   $\mu(G) \le \mu_c$
   (`PaperLib.SimpleGraph.strongDensity_le_criticalConnectivity_of_not_isKuramotoSynchronizing`).
4. **Complete-graph rigidity and the $C_5$ splay-state witness**: complete graphs
   `(⊤ : SimpleGraph V)` admit no non-consensus linearly stable unweighted Kuramoto equilibrium
   (`PaperLib.SimpleGraph.not_exists_isLinearlyStableKuramoto_top`), whereas the $5$-cycle
   `cycleGraph 5` admits the linearly stable non-consensus splay equilibrium
   $\theta^*_j = 2\pi j / 5$ (`PaperLib.SimpleGraph.isLinearlyStableKuramoto_cycleGraph_five`),
   proving `¬ PaperLib.SimpleGraph.IsKuramotoSynchronizing (cycleGraph 5)` and
   `1 / 2 ≤ PaperLib.SimpleGraph.criticalConnectivity`.

## Main definitions

- `PaperLib.SimpleGraph.weightedKuramotoFlow`, `PaperLib.SimpleGraph.kuramotoFlow`: global-in-time
  weighted and unweighted homogeneous Kuramoto trajectories.
- `PaperLib.SimpleGraph.IsKuramotoSynchronizing`: full-measure global synchronization predicate.
- `PaperLib.SimpleGraph.criticalConnectivity`: critical strong-density connectivity threshold
  $\mu_c$.

## Main results

- `PaperLib.SimpleGraph.weightedKuramotoField_lipschitz`,
  `PaperLib.SimpleGraph.weightedKuramotoFlow_zero`,
  `PaperLib.SimpleGraph.hasDerivAt_weightedKuramotoFlow`,
  `PaperLib.SimpleGraph.eq_weightedKuramotoFlow_of_hasDerivAt`,
  `PaperLib.SimpleGraph.weightedKuramotoFlow_add`,
  `PaperLib.SimpleGraph.continuous_weightedKuramotoFlow`,
  `PaperLib.SimpleGraph.sum_weightedKuramotoFlow_eq`,
  `PaperLib.SimpleGraph.hasFDerivAt_weightedKuramotoPotential`,
  `PaperLib.SimpleGraph.hasDerivAt_weightedKuramotoPotential_flow`,
  `PaperLib.SimpleGraph.weightedKuramotoPotential_flow_antitone`,
  `PaperLib.SimpleGraph.Iso.kuramotoFlow_comp`,
  `PaperLib.SimpleGraph.Iso.isKuramotoSynchronizing_iff`.
- `PaperLib.SimpleGraph.exists_ball_exp_tendsto_of_isLinearlyStableKuramoto`,
  `PaperLib.SimpleGraph.not_isKuramotoSynchronizing_of_isLinearlyStableKuramoto`,
  `PaperLib.SimpleGraph.criticalConnectivity_nonneg`,
  `PaperLib.SimpleGraph.criticalConnectivity_le_one`,
  `PaperLib.SimpleGraph.strongDensity_le_criticalConnectivity_of_not_isKuramotoSynchronizing`.
- `PaperLib.SimpleGraph.not_exists_isLinearlyStableKuramoto_top`,
  `PaperLib.SimpleGraph.isLinearlyStableKuramoto_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_isKuramotoSynchronizing_cycleGraph_five`,
  `PaperLib.SimpleGraph.one_half_le_criticalConnectivity`.

## References

- Y. Kuramoto, *Chemical Oscillations, Waves, and Turbulence*, Springer, 1984.
  doi:10.1007/978-3-642-69689-3
- S. H. Strogatz, *Nonlinear Dynamics and Chaos*, CRC Press, 2018.
  doi:10.1201/9780429492563
- R. Taylor, *There is no non-zero stable fixed point for dense networks in the homogeneous
  Kuramoto model*, Journal of Physics A: Mathematical and Theoretical, 2012.
  doi:10.1088/1751-8113/45/5/055102
- S. Ling, R. Xu, and A. S. Bandeira, *On the Landscape of Synchronization Networks: A Perspective
  from Nonconvex Optimization*, SIAM Journal on Optimization, 2019.
  doi:10.1137/18m1217644
- M. Kassabov, S. H. Strogatz, and A. Townsend, *Sufficiently dense Kuramoto networks are globally
  synchronizing*, Chaos: An Interdisciplinary Journal of Nonlinear Science, 2021.
  doi:10.1063/5.0057659
-/

public section

open Filter Finset MeasureTheory Set
open scoped Matrix InnerProductSpace NNReal

namespace PaperLib.SimpleGraph

/-! ### 1. Global Flow, Synchronization, and Critical Connectivity -/

section FlowAndSyncDefs

variable {V : Type*} [Fintype V]

/-- Global-in-time trajectory $\Phi_{G,w}(\theta_0, t)$ of the weighted homogeneous Kuramoto
system $\dot{\theta} = F_{G,w}(\theta)$ starting from $\theta(0) = \theta_0$. -/
noncomputable def weightedKuramotoFlow (G : SimpleGraph V) (w : V → V → ℝ)
    (θ₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  ODE.nonautFlowGlobal (fun _ ↦ weightedKuramotoField G w) 0 θ₀ t

/-- Definitional unfolding of `PaperLib.SimpleGraph.weightedKuramotoFlow`. -/
lemma weightedKuramotoFlow_def (G : SimpleGraph V) (w : V → V → ℝ)
    (θ₀ : V → ℝ) (t : ℝ) :
    weightedKuramotoFlow G w θ₀ t =
      ODE.nonautFlowGlobal (fun _ ↦ weightedKuramotoField G w) 0 θ₀ t := by
  rw [weightedKuramotoFlow]

/-- Global-in-time trajectory $\Phi_G(\theta_0, t)$ of the unweighted homogeneous Kuramoto
system $\dot{\theta} = F_G(\theta)$ starting from $\theta(0) = \theta_0$. -/
noncomputable def kuramotoFlow (G : SimpleGraph V) (θ₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  weightedKuramotoFlow G 1 θ₀ t

/-- Definitional unfolding of `PaperLib.SimpleGraph.kuramotoFlow`. -/
lemma kuramotoFlow_def (G : SimpleGraph V) (θ₀ : V → ℝ) (t : ℝ) :
    kuramotoFlow G θ₀ t = weightedKuramotoFlow G 1 θ₀ t := by
  rw [kuramotoFlow]

@[simp, grind =]
theorem weightedKuramotoFlow_one (G : SimpleGraph V) (θ₀ : V → ℝ) (t : ℝ) :
    weightedKuramotoFlow G 1 θ₀ t = kuramotoFlow G θ₀ t := by
  rw [kuramotoFlow_def]

/-- A finite simple graph $G$ is globally synchronizing for the homogeneous Kuramoto model if for
Lebesgue-almost every initial configuration $\theta_0 \in \mathbb{R}^V$, all pairwise phase
differences synchronize modulo $2\pi\mathbb{Z}$ as $t \to +\infty$, i.e.,
$\cos(\Phi_G(\theta_0, t)_u - \Phi_G(\theta_0, t)_v) \to 1$. -/
def IsKuramotoSynchronizing (G : SimpleGraph V) : Prop :=
  ∀ᵐ θ₀ : V → ℝ ∂MeasureTheory.volume, ∀ u v : V,
    Filter.Tendsto
      (fun t : ℝ ↦ Real.cos (kuramotoFlow G θ₀ t u - kuramotoFlow G θ₀ t v))
      Filter.atTop (nhds 1)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsKuramotoSynchronizing`. -/
lemma isKuramotoSynchronizing_def (G : SimpleGraph V) :
    IsKuramotoSynchronizing G =
      (∀ᵐ θ₀ : V → ℝ ∂MeasureTheory.volume, ∀ u v : V,
        Filter.Tendsto
          (fun t : ℝ ↦ Real.cos (kuramotoFlow G θ₀ t u - kuramotoFlow G θ₀ t v))
          Filter.atTop (nhds 1)) := by
  rw [IsKuramotoSynchronizing]

@[grind =]
theorem isKuramotoSynchronizing_iff (G : SimpleGraph V) :
    IsKuramotoSynchronizing G ↔
      ∀ᵐ θ₀ : V → ℝ ∂MeasureTheory.volume, ∀ u v : V,
        Filter.Tendsto
          (fun t : ℝ ↦ Real.cos (kuramotoFlow G θ₀ t u - kuramotoFlow G θ₀ t v))
          Filter.atTop (nhds 1) := by
  rw [isKuramotoSynchronizing_def]

end FlowAndSyncDefs

/-- The critical connectivity threshold $\mu_c$ for global Kuramoto synchronization: the infimum
of all thresholds $\mu \in [0, 1]$ such that every finite simple graph $G$ on $n \ge 2$ vertices
with strong density $\mu(G) > \mu$ is globally synchronizing. -/
noncomputable def criticalConnectivity : ℝ :=
  sInf { μ : ℝ | 0 ≤ μ ∧ μ ≤ 1 ∧ ∀ (n : ℕ), 2 ≤ n →
    ∀ (G : SimpleGraph (Fin n)), μ < strongDensity G → IsKuramotoSynchronizing G }

/-- Definitional unfolding of `PaperLib.SimpleGraph.criticalConnectivity`. -/
lemma criticalConnectivity_def :
    criticalConnectivity =
      sInf { μ : ℝ | 0 ≤ μ ∧ μ ≤ 1 ∧ ∀ (n : ℕ), 2 ≤ n →
        ∀ (G : SimpleGraph (Fin n)), μ < strongDensity G → IsKuramotoSynchronizing G } := by
  rw [criticalConnectivity]

/-! ### 2. ODE Well-Posedness, Invariance, Conservation, and Gradient Dissipation -/

section WellPosednessAndDissipation

variable {V : Type*} [Fintype V]

/-- Global Lipschitz bound for `PaperLib.SimpleGraph.weightedKuramotoField` with respect to the
sup norm on $V \to \mathbb{R}$. -/
theorem weightedKuramotoField_lipschitz (G : SimpleGraph V) (w : V → V → ℝ)
    (θ₁ θ₂ : V → ℝ) :
    ‖weightedKuramotoField G w θ₁ - weightedKuramotoField G w θ₂‖ ≤
      (2 * ∑ v : V, ∑ u : V, |w v u|) * ‖θ₁ - θ₂‖ := by
  classical
  have hK : 0 ≤ 2 * ∑ v : V, ∑ u : V, |w v u| := by
    refine mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_)
    exact abs_nonneg _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))]
  intro v
  rw [Pi.sub_apply, Real.norm_eq_abs, weightedKuramotoField_apply,
    weightedKuramotoField_apply, ← Finset.sum_sub_distrib]
  calc
    |∑ u : V, ((if G.Adj v u then w v u * Real.sin (θ₁ u - θ₁ v) else 0) -
        (if G.Adj v u then w v u * Real.sin (θ₂ u - θ₂ v) else 0))|
        ≤ ∑ u : V, |(if G.Adj v u then w v u * Real.sin (θ₁ u - θ₁ v) else 0) -
            (if G.Adj v u then w v u * Real.sin (θ₂ u - θ₂ v) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : V, |w v u| * (2 * ‖θ₁ - θ₂‖) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          split_ifs with hadj
          · rw [← mul_sub, abs_mul]
            have hsin : |Real.sin (θ₁ u - θ₁ v) - Real.sin (θ₂ u - θ₂ v)| ≤
                2 * ‖θ₁ - θ₂‖ := by
              refine (Real.abs_sin_sub_sin_le _ _).trans ?_
              rw [show (θ₁ u - θ₁ v) - (θ₂ u - θ₂ v) =
                  (θ₁ u - θ₂ u) - (θ₁ v - θ₂ v) by ring]
              refine (abs_sub _ _).trans ?_
              have hu : |θ₁ u - θ₂ u| ≤ ‖θ₁ - θ₂‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) u
              have hv : |θ₁ v - θ₂ v| ≤ ‖θ₁ - θ₂‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) v
              linarith
            exact mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
          · simp only [sub_self, abs_zero]
            exact mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))
    _ = (2 * ∑ u : V, |w v u|) * ‖θ₁ - θ₂‖ := by
          rw [← Finset.sum_mul]; ring
    _ ≤ (2 * ∑ v' : V, ∑ u : V, |w v' u|) * ‖θ₁ - θ₂‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact Finset.single_le_sum
            (fun v' _ ↦ Finset.sum_nonneg fun u _ ↦ abs_nonneg (w v' u)) (Finset.mem_univ v)

/-- Continuity of `PaperLib.SimpleGraph.weightedKuramotoField` on $V \to \mathbb{R}$. -/
private lemma continuous_weightedKuramotoField (G : SimpleGraph V) (w : V → V → ℝ) :
    Continuous (weightedKuramotoField G w) := by
  let K : ℝ≥0 := ⟨2 * ∑ v : V, ∑ u : V, |w v u|,
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)⟩
  have hKcoe : (K : ℝ) = 2 * ∑ v : V, ∑ u : V, |w v u| := rfl
  have hLip : LipschitzWith K (weightedKuramotoField G w) :=
    LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, hKcoe]
      exact weightedKuramotoField_lipschitz G w θ₁ θ₂
  exact hLip.continuous

/-- Initial condition at $t = 0$ for `PaperLib.SimpleGraph.weightedKuramotoFlow`. -/
@[simp, grind =]
theorem weightedKuramotoFlow_zero (G : SimpleGraph V) (w : V → V → ℝ) (θ₀ : V → ℝ) :
    weightedKuramotoFlow G w θ₀ 0 = θ₀ := by
  rw [weightedKuramotoFlow_def]
  exact ODE.nonautFlowGlobal_init _ 0 θ₀

/-- Initial condition at $t = 0$ for `PaperLib.SimpleGraph.kuramotoFlow`. -/
@[simp, grind =]
theorem kuramotoFlow_zero (G : SimpleGraph V) (θ₀ : V → ℝ) :
    kuramotoFlow G θ₀ 0 = θ₀ :=
  weightedKuramotoFlow_zero G 1 θ₀

/-- Every trajectory of `PaperLib.SimpleGraph.weightedKuramotoFlow` satisfies the weighted Kuramoto
ODE for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_weightedKuramotoFlow (G : SimpleGraph V) (w : V → V → ℝ)
    (θ₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (weightedKuramotoFlow G w θ₀)
      (weightedKuramotoField G w (weightedKuramotoFlow G w θ₀ t)) t := by
  have hcont : Continuous (Function.uncurry fun _ : ℝ ↦ weightedKuramotoField G w) :=
    (continuous_weightedKuramotoField G w).comp continuous_snd
  have hlip : ∀ (_ : ℝ) (x y : V → ℝ),
      ‖weightedKuramotoField G w x - weightedKuramotoField G w y‖ ≤
        (2 * ∑ v : V, ∑ u : V, |w v u|) * ‖x - y‖ :=
    fun _ ↦ weightedKuramotoField_lipschitz G w
  have hfun : weightedKuramotoFlow G w θ₀ =
      ODE.nonautFlowGlobal (fun _ ↦ weightedKuramotoField G w) 0 θ₀ :=
    funext fun s ↦ weightedKuramotoFlow_def G w θ₀ s
  rw [hfun]
  exact ODE.hasDerivAt_nonautFlowGlobal hcont hlip 0 θ₀ t

/-- Every trajectory of `PaperLib.SimpleGraph.kuramotoFlow` satisfies the unweighted Kuramoto ODE
for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_kuramotoFlow (G : SimpleGraph V) (θ₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (kuramotoFlow G θ₀) (kuramotoField G (kuramotoFlow G θ₀ t)) t := by
  have hfun : kuramotoFlow G θ₀ = weightedKuramotoFlow G 1 θ₀ :=
    funext fun s ↦ kuramotoFlow_def G θ₀ s
  rw [hfun]
  simpa only [weightedKuramotoField_one] using hasDerivAt_weightedKuramotoFlow G 1 θ₀ t

/-- Global uniqueness on $\mathbb{R}$ for solutions of the weighted Kuramoto ODE. -/
theorem eq_weightedKuramotoFlow_of_hasDerivAt (G : SimpleGraph V) (w : V → V → ℝ)
    {θ₀ : V → ℝ} {γ : ℝ → V → ℝ} (hγ0 : γ 0 = θ₀)
    (hγd : ∀ t : ℝ, HasDerivAt γ (weightedKuramotoField G w (γ t)) t) (t : ℝ) :
    γ t = weightedKuramotoFlow G w θ₀ t := by
  have hcont : Continuous (Function.uncurry fun _ : ℝ ↦ weightedKuramotoField G w) :=
    (continuous_weightedKuramotoField G w).comp continuous_snd
  have hlip : ∀ (_ : ℝ) (x y : V → ℝ),
      ‖weightedKuramotoField G w x - weightedKuramotoField G w y‖ ≤
        (2 * ∑ v : V, ∑ u : V, |w v u|) * ‖x - y‖ :=
    fun _ ↦ weightedKuramotoField_lipschitz G w
  rw [weightedKuramotoFlow_def]
  exact ODE.eq_nonautFlowGlobal_of_hasDerivAt hcont hlip hγ0 hγd t

/-- Global uniqueness on $\mathbb{R}$ for solutions of the unweighted Kuramoto ODE. -/
theorem eq_kuramotoFlow_of_hasDerivAt (G : SimpleGraph V) {θ₀ : V → ℝ} {γ : ℝ → V → ℝ}
    (hγ0 : γ 0 = θ₀) (hγd : ∀ t : ℝ, HasDerivAt γ (kuramotoField G (γ t)) t) (t : ℝ) :
    γ t = kuramotoFlow G θ₀ t :=
  eq_weightedKuramotoFlow_of_hasDerivAt G 1 hγ0
    (fun s ↦ by simpa only [weightedKuramotoField_one] using hγd s) t

/-- Autonomous flow group law for `PaperLib.SimpleGraph.weightedKuramotoFlow`:
$\Phi_{G,w}(\Phi_{G,w}(\theta_0, s), t) = \Phi_{G,w}(\theta_0, s + t)$. -/
theorem weightedKuramotoFlow_add (G : SimpleGraph V) (w : V → V → ℝ)
    (θ₀ : V → ℝ) (s t : ℝ) :
    weightedKuramotoFlow G w (weightedKuramotoFlow G w θ₀ s) t =
      weightedKuramotoFlow G w θ₀ (s + t) := by
  let γ : ℝ → V → ℝ := fun u ↦ weightedKuramotoFlow G w θ₀ (s + u)
  have hγ0 : γ 0 = weightedKuramotoFlow G w θ₀ s := by simp [γ]
  have hγd : ∀ u : ℝ, HasDerivAt γ (weightedKuramotoField G w (γ u)) u := fun u ↦ by
    have hshift : HasDerivAt (fun r : ℝ ↦ s + r) 1 u := by
      simpa using (hasDerivAt_id u).const_add s
    have hcomp := (hasDerivAt_weightedKuramotoFlow G w θ₀ (s + u)).scomp u hshift
    simpa [γ, Function.comp_def] using hcomp
  exact (eq_weightedKuramotoFlow_of_hasDerivAt G w hγ0 hγd t).symm

/-- Autonomous flow group law for `PaperLib.SimpleGraph.kuramotoFlow`:
$\Phi_G(\Phi_G(\theta_0, s), t) = \Phi_G(\theta_0, s + t)$. -/
theorem kuramotoFlow_add (G : SimpleGraph V) (θ₀ : V → ℝ) (s t : ℝ) :
    kuramotoFlow G (kuramotoFlow G θ₀ s) t = kuramotoFlow G θ₀ (s + t) :=
  weightedKuramotoFlow_add G 1 θ₀ s t

/-- Joint continuity of `PaperLib.SimpleGraph.weightedKuramotoFlow` on
$(V \to \mathbb{R}) \times \mathbb{R}$. -/
theorem continuous_weightedKuramotoFlow (G : SimpleGraph V) (w : V → V → ℝ) :
    Continuous (Function.uncurry (weightedKuramotoFlow G w)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨θ₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : ℝ := 2 * ∑ v : V, ∑ u : V, |w v u|
  have hK : 0 ≤ K :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let a : ℝ := min 0 t₀ - 1
  let b : ℝ := max 0 t₀ + 1
  have h0_mem : (0 : ℝ) ∈ Icc a b :=
    ⟨by linarith [min_le_left 0 t₀], by linarith [le_max_left 0 t₀]⟩
  have hcont_F : ContinuousOn (Function.uncurry fun _ : ℝ ↦ weightedKuramotoField G w)
      (Icc a b ×ˢ univ) :=
    ((continuous_weightedKuramotoField G w).comp continuous_snd).continuousOn
  have hlip_F : ∀ τ ∈ Icc a b, ∀ x y : V → ℝ,
      ‖weightedKuramotoField G w x - weightedKuramotoField G w y‖ ≤ K * ‖x - y‖ :=
    fun _ _ ↦ weightedKuramotoField_lipschitz G w
  have ht₀_cont : ContinuousAt (weightedKuramotoFlow G w θ₀) t₀ :=
    (hasDerivAt_weightedKuramotoFlow G w θ₀ t₀).continuousAt
  obtain ⟨δt, hδt, hδt_ball⟩ := Metric.continuousAt_iff.mp ht₀_cont (ε / 2) (half_pos hε)
  let M : ℝ := Real.exp (K * (|t₀| + 1))
  have hM_pos : 0 < M := Real.exp_pos _
  let δθ : ℝ := (ε / 2) / M
  have hδθ : 0 < δθ := div_pos (half_pos hε) hM_pos
  refine ⟨min (min δt 1) δθ, lt_min (lt_min hδt one_pos) hδθ, ?_⟩
  rintro ⟨θ₁, t₁⟩ hdist
  have hθ_dist : _root_.Dist.dist θ₁ θ₀ < δθ :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have ht_dist : _root_.Dist.dist t₁ t₀ < min δt 1 :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have ht_lt1 : |t₁ - t₀| < 1 := by
    simpa [Real.dist_eq] using ht_dist.trans_le (min_le_right _ _)
  have ht_ltδt : _root_.Dist.dist t₁ t₀ < δt := ht_dist.trans_le (min_le_left _ _)
  have ht₁_mem : t₁ ∈ Icc a b := by
    obtain ⟨h1, h2⟩ := abs_lt.mp ht_lt1
    exact ⟨by linarith [min_le_right 0 t₀], by linarith [le_max_right 0 t₀]⟩
  have hgron :
      _root_.Dist.dist (weightedKuramotoFlow G w θ₁ t₁) (weightedKuramotoFlow G w θ₀ t₁) ≤
        _root_.Dist.dist θ₁ θ₀ * Real.exp (K * |t₁ - 0|) := by
    rw [weightedKuramotoFlow_def, weightedKuramotoFlow_def,
      ODE.nonautFlowGlobal_eq_nonautFlow h0_mem ht₁_mem hcont_F hlip_F θ₁,
      ODE.nonautFlowGlobal_eq_nonautFlow h0_mem ht₁_mem hcont_F hlip_F θ₀]
    exact ODE.dist_nonautFlow_self_le h0_mem ht₁_mem hcont_F hlip_F θ₁ θ₀
  have hexp_le : Real.exp (K * |t₁ - 0|) ≤ M := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK)
    calc
      |t₁ - 0| = |(t₁ - t₀) + t₀| := by ring_nf
      _ ≤ |t₁ - t₀| + |t₀| := abs_add_le _ _
      _ ≤ 1 + |t₀| := by linarith
      _ = |t₀| + 1 := add_comm _ _
  have hterm1 :
      _root_.Dist.dist (weightedKuramotoFlow G w θ₁ t₁) (weightedKuramotoFlow G w θ₀ t₁) <
        ε / 2 :=
    calc
      _root_.Dist.dist (weightedKuramotoFlow G w θ₁ t₁) (weightedKuramotoFlow G w θ₀ t₁)
          ≤ _root_.Dist.dist θ₁ θ₀ * Real.exp (K * |t₁ - 0|) := hgron
      _ ≤ _root_.Dist.dist θ₁ θ₀ * M := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < δθ * M := mul_lt_mul_of_pos_right hθ_dist hM_pos
      _ = ε / 2 := div_mul_cancel₀ _ hM_pos.ne'
  have hterm2 :
      _root_.Dist.dist (weightedKuramotoFlow G w θ₀ t₁) (weightedKuramotoFlow G w θ₀ t₀) <
        ε / 2 :=
    hδt_ball ht_ltδt
  exact (dist_triangle _ (weightedKuramotoFlow G w θ₀ t₁) _).trans_lt (add_lt_add hterm1 hterm2)
    |>.trans_eq (add_halves ε)

/-- Joint continuity of `PaperLib.SimpleGraph.kuramotoFlow` on $(V \to \mathbb{R}) \times
\mathbb{R}$. -/
theorem continuous_kuramotoFlow (G : SimpleGraph V) :
    Continuous (Function.uncurry (kuramotoFlow G)) := by
  simpa only [Function.uncurry_def, kuramotoFlow_def] using continuous_weightedKuramotoFlow G 1

/-- Every equilibrium of $(G, w)$ is stationary under
`PaperLib.SimpleGraph.weightedKuramotoFlow`. -/
theorem weightedKuramotoFlow_of_isWeightedKuramotoEquilibrium (G : SimpleGraph V)
    {w : V → V → ℝ} {θ₀ : V → ℝ} (hθ : IsWeightedKuramotoEquilibrium G w θ₀) (t : ℝ) :
    weightedKuramotoFlow G w θ₀ t = θ₀ := by
  have hzero : weightedKuramotoField G w θ₀ = 0 :=
    funext ((isWeightedKuramotoEquilibrium_iff G w θ₀).mp hθ)
  exact (eq_weightedKuramotoFlow_of_hasDerivAt G w (γ := fun _ ↦ θ₀) rfl
    (fun s ↦ by rw [hzero]; exact hasDerivAt_const s θ₀) t).symm

/-- Every equilibrium of $G$ is stationary under `PaperLib.SimpleGraph.kuramotoFlow`. -/
theorem kuramotoFlow_of_isKuramotoEquilibrium (G : SimpleGraph V) {θ₀ : V → ℝ}
    (hθ : IsKuramotoEquilibrium G θ₀) (t : ℝ) :
    kuramotoFlow G θ₀ t = θ₀ :=
  weightedKuramotoFlow_of_isWeightedKuramotoEquilibrium G
    ((isWeightedKuramotoEquilibrium_one G θ₀).mpr hθ) t

/-- Equivariance of `PaperLib.SimpleGraph.weightedKuramotoFlow` under uniform phase translations
$\theta_0 \mapsto \theta_0 + c\mathbf{1}$. -/
theorem weightedKuramotoFlow_add_const (G : SimpleGraph V) (w : V → V → ℝ)
    (θ₀ : V → ℝ) (c t : ℝ) :
    weightedKuramotoFlow G w (fun v ↦ θ₀ v + c) t =
      fun v ↦ weightedKuramotoFlow G w θ₀ t v + c := by
  let γ : ℝ → V → ℝ := fun s v ↦ weightedKuramotoFlow G w θ₀ s v + c
  have hγ0 : γ 0 = fun v ↦ θ₀ v + c := by simp [γ]
  have hγd : ∀ s : ℝ, HasDerivAt γ (weightedKuramotoField G w (γ s)) s := fun s ↦ by
    have hconst : HasDerivAt (fun _ : ℝ ↦ (fun _ : V ↦ c)) 0 s := hasDerivAt_const s _
    have hsum := (hasDerivAt_weightedKuramotoFlow G w θ₀ s).add hconst
    rw [add_zero] at hsum
    convert hsum using 1
    exact weightedKuramotoField_add_const G w (weightedKuramotoFlow G w θ₀ s) c
  exact (eq_weightedKuramotoFlow_of_hasDerivAt G w hγ0 hγd t).symm

/-- Equivariance of `PaperLib.SimpleGraph.kuramotoFlow` under uniform phase translations
$\theta_0 \mapsto \theta_0 + c\mathbf{1}$. -/
theorem kuramotoFlow_add_const (G : SimpleGraph V) (θ₀ : V → ℝ) (c t : ℝ) :
    kuramotoFlow G (fun v ↦ θ₀ v + c) t = fun v ↦ kuramotoFlow G θ₀ t v + c :=
  weightedKuramotoFlow_add_const G 1 θ₀ c t

/-- Equivariance of `PaperLib.SimpleGraph.weightedKuramotoFlow` under $2\pi\mathbb{Z}^V$ shifts. -/
theorem weightedKuramotoFlow_add_int_mul_two_pi (G : SimpleGraph V) (w : V → V → ℝ)
    (θ₀ : V → ℝ) (k : V → ℤ) (t : ℝ) :
    weightedKuramotoFlow G w (fun v ↦ θ₀ v + 2 * Real.pi * k v) t =
      fun v ↦ weightedKuramotoFlow G w θ₀ t v + 2 * Real.pi * k v := by
  let γ : ℝ → V → ℝ := fun s v ↦ weightedKuramotoFlow G w θ₀ s v + 2 * Real.pi * k v
  have hγ0 : γ 0 = fun v ↦ θ₀ v + 2 * Real.pi * k v := by simp [γ]
  have hγd : ∀ s : ℝ, HasDerivAt γ (weightedKuramotoField G w (γ s)) s := fun s ↦ by
    have hconst : HasDerivAt (fun _ : ℝ ↦ (fun v : V ↦ 2 * Real.pi * k v)) 0 s :=
      hasDerivAt_const s _
    have hsum := (hasDerivAt_weightedKuramotoFlow G w θ₀ s).add hconst
    rw [add_zero] at hsum
    convert hsum using 1
    exact weightedKuramotoField_add_int_mul_two_pi G w (weightedKuramotoFlow G w θ₀ s) k
  exact (eq_weightedKuramotoFlow_of_hasDerivAt G w hγ0 hγd t).symm

/-- Equivariance of `PaperLib.SimpleGraph.kuramotoFlow` under $2\pi\mathbb{Z}^V$ shifts. -/
theorem kuramotoFlow_add_int_mul_two_pi (G : SimpleGraph V) (θ₀ : V → ℝ) (k : V → ℤ)
    (t : ℝ) :
    kuramotoFlow G (fun v ↦ θ₀ v + 2 * Real.pi * k v) t =
      fun v ↦ kuramotoFlow G θ₀ t v + 2 * Real.pi * k v :=
  weightedKuramotoFlow_add_int_mul_two_pi G 1 θ₀ k t

/-- Conservation of total phase along `PaperLib.SimpleGraph.weightedKuramotoFlow` under symmetric
weights. -/
theorem sum_weightedKuramotoFlow_eq (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v : V, w u v = w v u) (θ₀ : V → ℝ) (t : ℝ) :
    ∑ v : V, weightedKuramotoFlow G w θ₀ t v = ∑ v : V, θ₀ v := by
  let S : ℝ → ℝ := fun s ↦ ∑ v : V, weightedKuramotoFlow G w θ₀ s v
  have hSd : ∀ s : ℝ, HasDerivAt S 0 s := fun s ↦ by
    have hcoord : ∀ v ∈ (Finset.univ : Finset V),
        HasDerivAt (fun r ↦ weightedKuramotoFlow G w θ₀ r v)
          (weightedKuramotoField G w (weightedKuramotoFlow G w θ₀ s) v) s := fun v _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_weightedKuramotoFlow G w θ₀ s)) v
    have hsum := HasDerivAt.sum hcoord
    rw [sum_weightedKuramotoField_eq_zero G hw] at hsum
    convert hsum using 1
    ext r
    simp [S]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hSd s).differentiableAt)
    (fun s ↦ (hSd s).deriv) t 0
  simpa [S] using hconst

/-- Conservation of total phase along `PaperLib.SimpleGraph.kuramotoFlow`. -/
theorem sum_kuramotoFlow_eq (G : SimpleGraph V) (θ₀ : V → ℝ) (t : ℝ) :
    ∑ v : V, kuramotoFlow G θ₀ t v = ∑ v : V, θ₀ v :=
  sum_weightedKuramotoFlow_eq G (fun _ _ ↦ rfl) θ₀ t

/-- Fréchet derivative of `PaperLib.SimpleGraph.weightedKuramotoPotential` under symmetric weights:
$D U_{G,w}(\theta)(h) = -\sum_{v \in V} F_{G,w}(\theta)_v h_v$. -/
theorem hasFDerivAt_weightedKuramotoPotential (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v : V, w u v = w v u) (θ : V → ℝ) :
    HasFDerivAt (weightedKuramotoPotential G w)
      (∑ v : V, (-weightedKuramotoField G w θ v) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)) θ := by
  classical
  let proj : V → (V → ℝ) →L[ℝ] ℝ :=
    fun v ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
  let L : (V → ℝ) →L[ℝ] ℝ := (1 / 2 : ℝ) • ∑ v : V, ∑ u : V,
    if G.Adj v u then (w v u * Real.sin (θ u - θ v)) • (proj u - proj v) else 0
  have hraw : HasFDerivAt (weightedKuramotoPotential G w) L θ := by
    have hfun : weightedKuramotoPotential G w = fun φ ↦ (1 / 2 : ℝ) *
        ∑ v : V, ∑ u : V, if G.Adj v u then w v u * (1 - Real.cos (φ u - φ v)) else 0 := by
      ext φ; exact weightedKuramotoPotential_def G w φ
    rw [hfun]
    refine HasFDerivAt.const_mul ?_ (1 / 2 : ℝ)
    have hsum : HasFDerivAt
        (∑ v : V, ∑ u : V, fun φ : V → ℝ ↦
          if G.Adj v u then w v u * (1 - Real.cos (φ u - φ v)) else 0)
        (∑ v : V, ∑ u : V,
          if G.Adj v u then (w v u * Real.sin (θ u - θ v)) • (proj u - proj v) else 0) θ := by
      refine HasFDerivAt.sum fun v _ ↦ HasFDerivAt.sum fun u _ ↦ ?_
      by_cases hadj : G.Adj v u
      · simp only [hadj, ↓reduceIte]
        have hdiff : HasFDerivAt (fun φ : V → ℝ ↦ φ u - φ v) (proj u - proj v) θ :=
          (proj u).hasFDerivAt.sub (proj v).hasFDerivAt
        have hcos : HasFDerivAt (fun φ : V → ℝ ↦ 1 - Real.cos (φ u - φ v))
            ((Real.sin (θ u - θ v)) • (proj u - proj v)) θ := by
          have hcos0 : HasFDerivAt (fun φ : V → ℝ ↦ Real.cos (φ u - φ v))
              ((-Real.sin (θ u - θ v)) • (proj u - proj v)) θ :=
            (Real.hasDerivAt_cos (θ u - θ v)).comp_hasFDerivAt (h₂ := Real.cos) θ hdiff
          convert hcos0.const_sub (1 : ℝ) using 1
          ext h
          simp
        convert hcos.const_mul (w v u) using 1
        ext h
        simp [smul_smul, mul_assoc]
      · simp only [hadj, ↓reduceIte]
        exact hasFDerivAt_const (0 : ℝ) θ
    convert hsum using 1
    ext φ
    simp [Finset.sum_apply]
  have hLeq : L = ∑ v : V, (-weightedKuramotoField G w θ v) • proj v := by
    ext h
    simp only [L, smul_apply, sum_apply, smul_eq_mul]
    have hinner : (∑ v : V, ∑ u : V,
        (if G.Adj v u then (w v u * Real.sin (θ u - θ v)) • (proj u - proj v) else 0) h) =
        (∑ v : V, ∑ u : V,
          if G.Adj v u then w v u * Real.sin (θ u - θ v) * (h u - h v) else 0) := by
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> simp [proj, smul_eq_mul]
    have hsplit : (∑ v : V, ∑ u : V,
        if G.Adj v u then w v u * Real.sin (θ u - θ v) * (h u - h v) else 0) =
        (∑ v : V, ∑ u : V, if G.Adj v u then w v u * Real.sin (θ u - θ v) * h u else 0) -
        (∑ v : V, ∑ u : V, if G.Adj v u then w v u * Real.sin (θ u - θ v) * h v else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> ring
    have hterm1 : (∑ v : V, ∑ u : V,
        if G.Adj v u then w v u * Real.sin (θ u - θ v) * h u else 0) =
        -(∑ u : V, weightedKuramotoField G w θ u * h u) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [weightedKuramotoField_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v
      · have hsin : Real.sin (θ u - θ v) = -Real.sin (θ v - θ u) := by
          rw [← Real.sin_neg]; congr 1; ring
        simp only [hadj, hadj.symm, ↓reduceIte, hw v u, hsin]
        ring
      · have hnadj : ¬ G.Adj v u := fun hba ↦ hadj hba.symm
        simp only [hadj, hnadj, ↓reduceIte, zero_mul, neg_zero]
    have hterm2 : (∑ v : V, ∑ u : V,
        if G.Adj v u then w v u * Real.sin (θ u - θ v) * h v else 0) =
        ∑ v : V, weightedKuramotoField G w θ v * h v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [weightedKuramotoField_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> ring
    rw [hinner, hsplit, hterm1, hterm2]
    have hrhs : ∑ v : V, (-weightedKuramotoField G w θ v) * (proj v h) =
        -(∑ v : V, weightedKuramotoField G w θ v * h v) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by simp [proj]
    rw [hrhs]
    ring
  rwa [hLeq] at hraw

/-- Fréchet derivative of `PaperLib.SimpleGraph.kuramotoPotential`:
$D U_G(\theta)(h) = -\sum_{v \in V} F_G(\theta)_v h_v$. -/
theorem hasFDerivAt_kuramotoPotential (G : SimpleGraph V) (θ : V → ℝ) :
    HasFDerivAt (kuramotoPotential G)
      (∑ v : V, (-kuramotoField G θ v) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)) θ := by
  have hpot : weightedKuramotoPotential G 1 = kuramotoPotential G :=
    funext fun φ ↦ weightedKuramotoPotential_one G φ
  have hfld : weightedKuramotoField G 1 θ = kuramotoField G θ :=
    weightedKuramotoField_one G θ
  simpa only [hpot, hfld] using
    hasFDerivAt_weightedKuramotoPotential G (w := 1) (fun _ _ ↦ rfl) θ

/-- Gradient-flow energy dissipation rate along `PaperLib.SimpleGraph.weightedKuramotoFlow` under
symmetric weights: $\frac{d}{dt} U_{G,w}(\Phi_{G,w}(\theta_0, t)) = -\sum_{v \in V}
F_{G,w}(\Phi_{G,w}(\theta_0, t))_v^2$. -/
theorem hasDerivAt_weightedKuramotoPotential_flow (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v : V, w u v = w v u) (θ₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ weightedKuramotoPotential G w (weightedKuramotoFlow G w θ₀ s))
      (-∑ v : V, weightedKuramotoField G w (weightedKuramotoFlow G w θ₀ t) v ^ 2) t := by
  have hcomp := (hasFDerivAt_weightedKuramotoPotential G hw
    (weightedKuramotoFlow G w θ₀ t)).comp_hasDerivAt t (hasDerivAt_weightedKuramotoFlow G w θ₀ t)
  have heq :
      (∑ v : V, (-weightedKuramotoField G w (weightedKuramotoFlow G w θ₀ t) v) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v))
        (weightedKuramotoField G w (weightedKuramotoFlow G w θ₀ t)) =
      -∑ v : V, weightedKuramotoField G w (weightedKuramotoFlow G w θ₀ t) v ^ 2 := by
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  exact heq ▸ hcomp

/-- Gradient-flow energy dissipation rate along `PaperLib.SimpleGraph.kuramotoFlow`. -/
theorem hasDerivAt_kuramotoPotential_flow (G : SimpleGraph V) (θ₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ kuramotoPotential G (kuramotoFlow G θ₀ s))
      (-∑ v : V, kuramotoField G (kuramotoFlow G θ₀ t) v ^ 2) t := by
  have h1 := hasDerivAt_weightedKuramotoPotential_flow G (w := 1) (fun _ _ ↦ rfl) θ₀ t
  simp only [weightedKuramotoPotential_one, weightedKuramotoFlow_one,
    weightedKuramotoField_one] at h1
  exact h1

/-- Under symmetric weights, `PaperLib.SimpleGraph.weightedKuramotoPotential` is nonincreasing
along every trajectory of `PaperLib.SimpleGraph.weightedKuramotoFlow`. -/
theorem weightedKuramotoPotential_flow_antitone (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ u v : V, w u v = w v u) (θ₀ : V → ℝ) :
    Antitone (fun t ↦ weightedKuramotoPotential G w (weightedKuramotoFlow G w θ₀ t)) := by
  refine antitone_of_deriv_nonpos ?_ ?_
  · exact fun t ↦ (hasDerivAt_weightedKuramotoPotential_flow G hw θ₀ t).differentiableAt
  · intro t
    rw [(hasDerivAt_weightedKuramotoPotential_flow G hw θ₀ t).deriv]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `PaperLib.SimpleGraph.kuramotoPotential` is nonincreasing along every trajectory of
`PaperLib.SimpleGraph.kuramotoFlow`. -/
theorem kuramotoPotential_flow_antitone (G : SimpleGraph V) (θ₀ : V → ℝ) :
    Antitone (fun t ↦ kuramotoPotential G (kuramotoFlow G θ₀ t)) := by
  simpa only [weightedKuramotoPotential_one, weightedKuramotoFlow_one] using
    weightedKuramotoPotential_flow_antitone G (w := 1) (fun _ _ ↦ rfl) θ₀

/-- Graph-isomorphism equivariance of `PaperLib.SimpleGraph.weightedKuramotoFlow` when weights
pull back along the isomorphism. -/
theorem Iso.weightedKuramotoFlow_comp {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (w : W → W → ℝ) (θ₀ : W → ℝ) (t : ℝ) :
    weightedKuramotoFlow G (fun u v ↦ w (e u) (e v)) (θ₀ ∘ e) t =
      (weightedKuramotoFlow H w θ₀ t) ∘ e := by
  let γ : ℝ → V → ℝ := fun s v ↦ weightedKuramotoFlow H w θ₀ s (e v)
  have hγ0 : γ 0 = θ₀ ∘ e := by ext v; simp [γ]
  have hγd : ∀ s : ℝ,
      HasDerivAt γ (weightedKuramotoField G (fun u v ↦ w (e u) (e v)) (γ s)) s := by
    intro s
    rw [hasDerivAt_pi]
    intro v
    have hcoord := (hasDerivAt_pi.mp (hasDerivAt_weightedKuramotoFlow H w θ₀ s)) (e v)
    convert hcoord using 1
    classical
    rw [weightedKuramotoField_apply, weightedKuramotoField_apply,
      ← Equiv.sum_comp e.toEquiv (fun u' ↦
        if H.Adj (e v) u' then w (e v) u' *
          Real.sin (weightedKuramotoFlow H w θ₀ s u' - weightedKuramotoFlow H w θ₀ s (e v))
        else 0)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [γ, e.map_adj_iff]
  exact (eq_weightedKuramotoFlow_of_hasDerivAt G (fun u v ↦ w (e u) (e v)) hγ0 hγd t).symm

/-- Graph-isomorphism equivariance of `PaperLib.SimpleGraph.kuramotoFlow`. -/
theorem Iso.kuramotoFlow_comp {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (θ₀ : W → ℝ) (t : ℝ) :
    kuramotoFlow G (θ₀ ∘ e) t = (kuramotoFlow H θ₀ t) ∘ e := by
  have h := Iso.weightedKuramotoFlow_comp e (1 : W → W → ℝ) θ₀ t
  have h1V : (fun u v : V ↦ (1 : W → W → ℝ) (e u) (e v)) = 1 := by
    ext _ _
    simp
  rw [h1V] at h
  rw [← kuramotoFlow_def, ← kuramotoFlow_def] at h
  exact h

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsKuramotoSynchronizing`. -/
theorem Iso.isKuramotoSynchronizing_iff {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsKuramotoSynchronizing G ↔ IsKuramotoSynchronizing H := by
  let Φ : (W → ℝ) ≃ᵐ (V → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : V ↦ ℝ) e.symm.toEquiv
  have hΦ_apply : ∀ θ₀ : W → ℝ, Φ θ₀ = θ₀ ∘ e := fun θ₀ ↦ by
    ext v
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : V ↦ ℝ) e.symm.toEquiv θ₀ (e v)
    simpa [Φ] using h
  have hmp : MeasurePreserving Φ (volume : Measure (W → ℝ)) (volume : Measure (V → ℝ)) :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : V ↦ ℝ) e.symm.toEquiv
  have hmap : Measure.map Φ (volume : Measure (W → ℝ)) = (volume : Measure (V → ℝ)) := hmp.map_eq
  rw [isKuramotoSynchronizing_def G, isKuramotoSynchronizing_def H]
  have hae : (∀ᵐ ψ : V → ℝ ∂(volume : Measure (V → ℝ)), ∀ u v : V,
        Tendsto (fun t : ℝ ↦ Real.cos (kuramotoFlow G ψ t u - kuramotoFlow G ψ t v))
          atTop (nhds 1)) ↔
      (∀ᵐ θ₀ : W → ℝ ∂(volume : Measure (W → ℝ)), ∀ u v : V,
        Tendsto (fun t : ℝ ↦ Real.cos (kuramotoFlow G (Φ θ₀) t u - kuramotoFlow G (Φ θ₀) t v))
          atTop (nhds 1)) := by
    rw [← hmap, Φ.measurableEmbedding.ae_map_iff]
  rw [hae]
  refine ae_iff.trans ?_
  have hset :
      { θ₀ : W → ℝ | ¬ ∀ u v : V,
          Tendsto (fun t : ℝ ↦ Real.cos (kuramotoFlow G (Φ θ₀) t u - kuramotoFlow G (Φ θ₀) t v))
            atTop (nhds 1) } =
      { θ₀ : W → ℝ | ¬ ∀ u' v' : W,
          Tendsto (fun t : ℝ ↦ Real.cos (kuramotoFlow H θ₀ t u' - kuramotoFlow H θ₀ t v'))
            atTop (nhds 1) } := by
    ext θ₀
    simp only [Set.mem_ofPred_eq, not_iff_not, hΦ_apply, Iso.kuramotoFlow_comp e θ₀]
    exact ⟨fun h u' v' ↦ by simpa using h (e.symm u') (e.symm v'), fun h u v ↦ h (e u) (e v)⟩
  rw [hset, ← ae_iff]

end WellPosednessAndDissipation

/-! ### 3. Local Exponential Stability, Non-Synchronization, and Critical Connectivity -/

section StabilityAndObstructions

variable {V : Type*} [Fintype V]

/-- Local exponential convergence in the mean-zero hyperplane around any linearly stable
unweighted Kuramoto equilibrium. -/
theorem exists_ball_exp_tendsto_of_isLinearlyStableKuramoto (G : SimpleGraph V)
    {θstar : V → ℝ} (hθ : IsLinearlyStableKuramoto G θstar) :
    ∃ r > 0, ∀ θ₀ : V → ℝ, (∑ v : V, (θ₀ v - θstar v) ^ 2) < r ^ 2 →
      let δbar := (∑ v : V, (θ₀ v - θstar v)) / (Fintype.card V : ℝ)
      ∀ t ≥ 0,
        ∑ v : V, (kuramotoFlow G θ₀ t v - (θstar v + δbar)) ^ 2 ≤
          Real.exp (-kuramotoAlgebraicConnectivity G θstar * t) *
            ∑ v : V, (θ₀ v - (θstar v + δbar)) ^ 2 := by
  classical
  rcases (isLinearlyStableKuramoto_iff G θstar).mp hθ with ⟨hnt, heq, hconn_pos⟩
  let a : ℝ := kuramotoAlgebraicConnectivity G θstar
  let E : EuclideanSpace ℝ V ≃L[ℝ] (V → ℝ) := EuclideanSpace.equiv V ℝ
  let vField : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun x ↦ WithLp.toLp 2 (kuramotoField G (WithLp.ofLp x))
  let xbar : EuclideanSpace ℝ V := WithLp.toLp 2 θstar
  let V₀ : Submodule ℝ (EuclideanSpace ℝ V) :=
    { carrier := { h : EuclideanSpace ℝ V | ∑ v : V, h.ofLp v = 0 }
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢
        rw [Finset.sum_add_distrib, hx, hy, add_zero]
      smul_mem' := fun c {x} hx ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
        rw [← Finset.mul_sum, hx, mul_zero] }
  let A : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
    -(_root_.Matrix.toEuclideanLin (kuramotoHessian G θstar)).toContinuousLinearMap
  have hxbar : vField xbar = 0 := by
    ext v
    simpa [vField, xbar] using (isKuramotoEquilibrium_iff G θstar).mp heq v
  have hrow : ∀ (h : V → ℝ) (v : V), (kuramotoHessian G θstar *ᵥ h) v =
      ∑ u : V, if G.Adj v u then Real.cos (θstar v - θstar u) * (h v - h u) else 0 := by
    intro h v
    simp only [_root_.Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), kuramotoHessian_diag, Finset.sum_mul]
    have hoff : ∑ u ∈ Finset.univ.erase v, kuramotoHessian G θstar v u * h u =
        ∑ u : V, if G.Adj v u then -(Real.cos (θstar v - θstar u) * h u) else 0 := by
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      simp only [G.loopless.irrefl v, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : v ≠ u := (Finset.ne_of_mem_erase hu).symm
      by_cases hadj : G.Adj v u
      · simp [kuramotoHessian_offDiag_of_adj θstar hadj, hadj]
      · simp [kuramotoHessian_offDiag_of_not_adj θstar hne hadj, hadj]
    rw [hoff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> ring
  let proj : V → (V → ℝ) →L[ℝ] ℝ :=
    fun v ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
  let L_pi : (V → ℝ) →L[ℝ] (V → ℝ) :=
    ContinuousLinearMap.pi fun v ↦
      ∑ u : V, if G.Adj v u then Real.cos (θstar u - θstar v) • (proj u - proj v) else 0
  have hF_pi : HasFDerivAt (kuramotoField G) L_pi θstar := by
    rw [hasFDerivAt_pi']
    intro v
    have hcomp_apply : (proj v).comp L_pi =
        ∑ u : V, if G.Adj v u then Real.cos (θstar u - θstar v) • (proj u - proj v) else 0 := by
      ext h; simp [L_pi, proj]
    rw [hcomp_apply]
    have hfun : (fun θ : V → ℝ ↦ kuramotoField G θ v) =
        fun θ ↦ ∑ u : V, if G.Adj v u then Real.sin (θ u - θ v) else 0 := by
      ext θ; exact kuramotoField_apply G θ v
    rw [hfun]
    have hsum : HasFDerivAt
        (∑ u : V, fun θ : V → ℝ ↦ if G.Adj v u then Real.sin (θ u - θ v) else 0)
        (∑ u : V, if G.Adj v u then Real.cos (θstar u - θstar v) • (proj u - proj v) else 0)
        θstar := by
      refine HasFDerivAt.sum fun u _ ↦ ?_
      by_cases hadj : G.Adj v u
      · simp only [hadj, ↓reduceIte]
        have hdiff : HasFDerivAt (fun θ : V → ℝ ↦ θ u - θ v) (proj u - proj v) θstar :=
          (proj u).hasFDerivAt.sub (proj v).hasFDerivAt
        exact (Real.hasDerivAt_sin (θstar u - θstar v)).comp_hasFDerivAt θstar hdiff
      · simp only [hadj, ↓reduceIte]
        exact hasFDerivAt_const (0 : ℝ) θstar
    convert hsum using 1
    ext θ
    simp [Finset.sum_apply]
  have hL_eq : A = (E.symm.toContinuousLinearMap.comp L_pi).comp E.toContinuousLinearMap := by
    ext h v
    simp only [A, neg_apply, LinearMap.coe_toContinuousLinearMap', PiLp.neg_apply,
      _root_.Matrix.toLpLin_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, E]
    change -(kuramotoHessian G θstar *ᵥ WithLp.ofLp h) v =
      (L_pi (WithLp.ofLp h)) v
    simp only [L_pi, ContinuousLinearMap.pi_apply, sum_apply]
    rw [hrow (WithLp.ofLp h) v, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hadj : G.Adj v u
    · have hcos : Real.cos (θstar v - θstar u) = Real.cos (θstar u - θstar v) := by
        rw [← Real.cos_neg]; congr 1; ring
      simp only [hadj, ↓reduceIte, smul_apply, sub_apply, proj, ContinuousLinearMap.proj_apply,
        smul_eq_mul, hcos]
      ring
    · simp [hadj]
  have hvA : HasFDerivAt vField A xbar := by
    rw [hL_eq]
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ V ↦ kuramotoField G (E x))
        (L_pi.comp E.toContinuousLinearMap) xbar :=
      hF_pi.comp xbar E.hasFDerivAt
    exact E.symm.hasFDerivAt.comp xbar h1
  have hneg : ∀ h ∈ V₀, ⟪A h, h⟫_ℝ ≤ -a * ‖h‖ ^ 2 := by
    intro h hh
    have hsum0 : ∑ v : V, h.ofLp v = 0 := hh
    have hray := PaperLib.Matrix.zeroSumRayleighInf_mul_sum_sq_le (kuramotoHessian G θstar) hsum0
    rw [← kuramotoAlgebraicConnectivity_def] at hray
    change a * ∑ v : V, (h.ofLp v) ^ 2 ≤ h.ofLp ⬝ᵥ (kuramotoHessian G θstar *ᵥ h.ofLp) at hray
    have hnorm : ‖h‖ ^ 2 = ∑ v : V, (h.ofLp v) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hinner : ⟪A h, h⟫_ℝ = -(h.ofLp ⬝ᵥ (kuramotoHessian G θstar *ᵥ h.ofLp)) := by
      rw [PiLp.inner_apply]
      simp only [A, neg_apply, LinearMap.coe_toContinuousLinearMap', PiLp.neg_apply,
        _root_.Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        mul_neg, Finset.sum_neg_distrib]
    rw [hinner, hnorm]
    linarith
  obtain ⟨r, hr_pos, hr_exp⟩ :=
    ODE.expConv_of_hasFDerivAt_negDef_of_solution hconn_pos hxbar hvA hneg
  refine ⟨r, hr_pos, fun θ₀ hθ₀_ball ↦ ?_⟩
  dsimp only
  set δbar : ℝ := (∑ v : V, (θ₀ v - θstar v)) / (Fintype.card V : ℝ)
  let ψ₀ : V → ℝ := fun v ↦ θ₀ v - δbar
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hψ₀_sum : ∑ v : V, (ψ₀ v - θstar v) = 0 := by
    simp only [ψ₀, sub_right_comm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_pos.ne', sub_self]
  have hpyth : ∑ v : V, (θ₀ v - θstar v) ^ 2 =
      (∑ v : V, (ψ₀ v - θstar v) ^ 2) + (Fintype.card V : ℝ) * δbar ^ 2 := by
    have hsq : ∀ v : V, (θ₀ v - θstar v) ^ 2 =
        (ψ₀ v - θstar v) ^ 2 + 2 * δbar * (ψ₀ v - θstar v) + δbar ^ 2 := fun v ↦ by
      dsimp [ψ₀]; ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hψ₀_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hψ₀_sq_lt : ∑ v : V, (ψ₀ v - θstar v) ^ 2 < r ^ 2 := by
    have hnn : 0 ≤ (Fintype.card V : ℝ) * δbar ^ 2 := by positivity
    linarith
  let γ : ℝ → EuclideanSpace ℝ V := fun t ↦ WithLp.toLp 2 (kuramotoFlow G ψ₀ t)
  have hγ0_mem : γ 0 - xbar ∈ V₀ := by
    change ∑ v : V, (γ 0 - xbar).ofLp v = 0
    simpa [γ, xbar] using hψ₀_sum
  have hγ0_norm : ‖γ 0 - xbar‖ < r := by
    refine lt_of_pow_lt_pow_left₀ 2 hr_pos.le ?_
    rw [EuclideanSpace.norm_sq_eq]
    simpa [γ, xbar, Real.norm_eq_abs, sq_abs] using hψ₀_sq_lt
  have hγ_mem : ∀ t ∈ Ici (0 : ℝ), γ t - xbar ∈ V₀ := fun t _ ↦ by
    change ∑ v : V, (γ t - xbar).ofLp v = 0
    simp only [γ, xbar, PiLp.sub_apply, Finset.sum_sub_distrib, sum_kuramotoFlow_eq G ψ₀ t]
    simpa [ψ₀] using hψ₀_sum
  have hγ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (vField (γ t)) (Ici 0) t :=
    fun t _ ↦
      (E.symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_kuramotoFlow G ψ₀ t)).hasDerivWithinAt
  intro t ht
  have hbound := hr_exp γ hγ0_mem hγ0_norm hγ_mem hγ_deriv t ht
  have hsq_bound : ‖γ t - xbar‖ ^ 2 ≤ (‖γ 0 - xbar‖ * Real.exp (-(a / 2) * t)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hexp_sq : (Real.exp (-(a / 2) * t)) ^ 2 = Real.exp (-a * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [mul_pow, hexp_sq] at hsq_bound
  have hnorm_t : ‖γ t - xbar‖ ^ 2 =
      ∑ v : V, (kuramotoFlow G θ₀ t v - (θstar v + δbar)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hshift : kuramotoFlow G θ₀ t v = kuramotoFlow G ψ₀ t v + δbar := by
      have h1 : θ₀ = fun u ↦ ψ₀ u + δbar := by ext u; simp [ψ₀]
      conv_lhs => rw [h1, kuramotoFlow_add_const G ψ₀ δbar t]
    simp only [γ, xbar, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hshift]
    ring_nf
  have hnorm_0 : ‖γ 0 - xbar‖ ^ 2 = ∑ v : V, (θ₀ v - (θstar v + δbar)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [γ, xbar, PiLp.sub_apply, kuramotoFlow_zero, Real.norm_eq_abs,
      sq_abs, ψ₀]
    ring_nf
  rw [hnorm_t, hnorm_0] at hsq_bound
  simpa only [a, mul_comm (Real.exp (-kuramotoAlgebraicConnectivity G θstar * t))] using hsq_bound

/-- Any graph admitting a non-consensus linearly stable unweighted Kuramoto equilibrium fails
to be globally synchronizing. -/
theorem not_isKuramotoSynchronizing_of_isLinearlyStableKuramoto (G : SimpleGraph V)
    {θstar : V → ℝ} (hθ : IsLinearlyStableKuramoto G θstar) (hnc : ¬ IsKuramotoConsensus θstar) :
    ¬ IsKuramotoSynchronizing G := by
  rcases (isLinearlyStableKuramoto_iff G θstar).mp hθ with ⟨hnt, _, ha_pos⟩
  have hneV : Nonempty V := inferInstance
  have hcos_ex : ∃ u₀ v₀ : V, Real.cos (θstar u₀ - θstar v₀) ≠ 1 := by
    by_contra h
    push Not at h
    exact hnc (isKuramotoConsensus_iff_cos_eq_one.mpr h)
  obtain ⟨u₀, v₀, hne⟩ := hcos_ex
  let c₀ : ℝ := Real.cos (θstar u₀ - θstar v₀)
  have hc₀_lt : c₀ < 1 := lt_of_le_of_ne (Real.cos_le_one _) hne
  obtain ⟨r, hr_pos, hr_exp⟩ := exists_ball_exp_tendsto_of_isLinearlyStableKuramoto G hθ
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  let η : ℝ := (1 - c₀) / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let m : ℝ := min r η
  have hm_pos : 0 < m := lt_min hr_pos hη_pos
  let ρ : ℝ := m / (2 * (Fintype.card V : ℝ))
  have hρ_pos : 0 < ρ := div_pos hm_pos (by positivity)
  let B : Set (V → ℝ) := Set.pi Set.univ fun v ↦ Set.Ioo (θstar v - ρ) (θstar v + ρ)
  have hB_pos : 0 < (volume : Measure (V → ℝ)) B := by
    dsimp [B]
    rw [Real.volume_pi_Ioo, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro v _
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hB_fail : ∀ θ₀ ∈ B, ¬ ∀ u v : V,
      Tendsto (fun t : ℝ ↦ Real.cos (kuramotoFlow G θ₀ t u - kuramotoFlow G θ₀ t v))
        atTop (nhds 1) := by
    intro θ₀ hθ₀ hT
    have hcoord : ∀ v : V, |θ₀ v - θstar v| < ρ := fun v ↦ by
      have hv := hθ₀ v (Set.mem_univ v)
      rw [abs_lt]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hsum_sq_lt_m : ∑ v : V, (θ₀ v - θstar v) ^ 2 < m ^ 2 := by
      have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Fintype.card_pos
      calc
        ∑ v : V, (θ₀ v - θstar v) ^ 2 < ∑ _v : V, ρ ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ ?_
          exact sq_lt_sq' (by linarith [abs_lt.mp (hcoord v)]) (abs_lt.mp (hcoord v)).2
        _ = (Fintype.card V : ℝ) * ρ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = m ^ 2 / (4 * (Fintype.card V : ℝ)) := by
          dsimp [ρ]; field_simp; ring
        _ < m ^ 2 := by
          refine div_lt_self (sq_pos_of_pos hm_pos) ?_
          linarith
    have hsum_sq_lt_r : ∑ v : V, (θ₀ v - θstar v) ^ 2 < r ^ 2 :=
      hsum_sq_lt_m.trans_le (pow_le_pow_left₀ hm_pos.le (min_le_left _ _) 2)
    have hsum_sq_lt_η : ∑ v : V, (θ₀ v - θstar v) ^ 2 < η ^ 2 :=
      hsum_sq_lt_m.trans_le (pow_le_pow_left₀ hm_pos.le (min_le_right _ _) 2)
    set δbar : ℝ := (∑ v : V, (θ₀ v - θstar v)) / (Fintype.card V : ℝ)
    have hδ_sum_le : ∑ v : V, (θ₀ v - (θstar v + δbar)) ^ 2 ≤
        ∑ v : V, (θ₀ v - θstar v) ^ 2 := by
      have hzero : ∑ v : V, (θ₀ v - (θstar v + δbar)) = 0 := by
        simp only [sub_add_eq_sub_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, δbar, mul_div_cancel₀ _ hcard_pos.ne', sub_self]
      have hpyth : ∑ v : V, (θ₀ v - θstar v) ^ 2 =
          (∑ v : V, (θ₀ v - (θstar v + δbar)) ^ 2) + (Fintype.card V : ℝ) * δbar ^ 2 := by
        have hsq : ∀ v : V, (θ₀ v - θstar v) ^ 2 =
            (θ₀ v - (θstar v + δbar)) ^ 2 + 2 * δbar * (θ₀ v - (θstar v + δbar)) + δbar ^ 2 :=
          fun v ↦ by ring
        simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [mul_nonneg hcard_pos.le (sq_nonneg δbar)]
    have hbound := hr_exp θ₀ hsum_sq_lt_r
    have hcos_le : ∀ t ≥ 0,
        Real.cos (kuramotoFlow G θ₀ t u₀ - kuramotoFlow G θ₀ t v₀) ≤ (1 + c₀) / 2 := by
      intro t ht
      have hexp_le1 : Real.exp (-kuramotoAlgebraicConnectivity G θstar * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha_pos.le) ht
      have hsq_t : ∑ v : V, (kuramotoFlow G θ₀ t v - (θstar v + δbar)) ^ 2 < η ^ 2 := by
        calc
          ∑ v : V, (kuramotoFlow G θ₀ t v - (θstar v + δbar)) ^ 2
              ≤ Real.exp (-kuramotoAlgebraicConnectivity G θstar * t) *
                  ∑ v : V, (θ₀ v - (θstar v + δbar)) ^ 2 := hbound t ht
          _ ≤ 1 * ∑ v : V, (θ₀ v - (θstar v + δbar)) ^ 2 :=
              mul_le_mul_of_nonneg_right hexp_le1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = ∑ v : V, (θ₀ v - (θstar v + δbar)) ^ 2 := one_mul _
          _ ≤ ∑ v : V, (θ₀ v - θstar v) ^ 2 := hδ_sum_le
          _ < η ^ 2 := hsum_sq_lt_η
      have hcoord_t : ∀ v : V, |kuramotoFlow G θ₀ t v - (θstar v + δbar)| < η := fun v ↦ by
        have hsing : (kuramotoFlow G θ₀ t v - (θstar v + δbar)) ^ 2 < η ^ 2 :=
          (Finset.single_le_sum (fun w _ ↦ sq_nonneg (kuramotoFlow G θ₀ t w - (θstar w + δbar)))
            (Finset.mem_univ v)).trans_lt hsq_t
        have h1 := sq_lt_sq.mp hsing
        rwa [abs_of_pos hη_pos] at h1
      have hdiff_abs : |(kuramotoFlow G θ₀ t u₀ - kuramotoFlow G θ₀ t v₀) -
          (θstar u₀ - θstar v₀)| < 2 * η := by
        rw [show (kuramotoFlow G θ₀ t u₀ - kuramotoFlow G θ₀ t v₀) - (θstar u₀ - θstar v₀) =
            (kuramotoFlow G θ₀ t u₀ - (θstar u₀ + δbar)) -
              (kuramotoFlow G θ₀ t v₀ - (θstar v₀ + δbar)) by ring]
        exact (abs_sub _ _).trans_lt ((add_lt_add (hcoord_t u₀) (hcoord_t v₀)).trans_eq (by ring))
      have hcos_diff := (Real.abs_cos_sub_cos_le
        (kuramotoFlow G θ₀ t u₀ - kuramotoFlow G θ₀ t v₀) (θstar u₀ - θstar v₀)).trans
        hdiff_abs.le
      have h1 : Real.cos (kuramotoFlow G θ₀ t u₀ - kuramotoFlow G θ₀ t v₀) ≤ c₀ + 2 * η := by
        linarith [(abs_le.mp hcos_diff).2]
      dsimp [η] at h1
      linarith
    have hmem : ∀ᶠ t : ℝ in atTop,
        (1 + c₀) / 2 < Real.cos (kuramotoFlow G θ₀ t u₀ - kuramotoFlow G θ₀ t v₀) :=
      (hT u₀ v₀).eventually (lt_mem_nhds (by linarith))
    obtain ⟨t, ht0, ht_gt⟩ := (eventually_ge_atTop (0 : ℝ) |>.and hmem).exists
    linarith [hcos_le t ht0]
  intro hSync
  rw [isKuramotoSynchronizing_iff, ae_iff] at hSync
  have hB0 : (volume : Measure (V → ℝ)) B = 0 :=
    measure_mono_null (fun θ₀ hθ₀ ↦ hB_fail θ₀ hθ₀) hSync
  exact hB_pos.ne' hB0

private lemma criticalConnectivity_set_nonempty :
    ({ μ : ℝ | 0 ≤ μ ∧ μ ≤ 1 ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (G : SimpleGraph (Fin n)),
        μ < strongDensity G → IsKuramotoSynchronizing G }).Nonempty := by
  refine ⟨1, zero_le_one, le_rfl, fun n _ G hlt ↦ ?_⟩
  exact False.elim (lt_irrefl (1 : ℝ) (hlt.trans_le (strongDensity_le_one G)))

private lemma criticalConnectivity_set_bddBelow :
    BddBelow { μ : ℝ | 0 ≤ μ ∧ μ ≤ 1 ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (G : SimpleGraph (Fin n)), μ < strongDensity G → IsKuramotoSynchronizing G } :=
  ⟨0, fun _ hμ ↦ hμ.1⟩

/-- Nonnegativity of `PaperLib.SimpleGraph.criticalConnectivity`. -/
theorem criticalConnectivity_nonneg : 0 ≤ criticalConnectivity := by
  rw [criticalConnectivity_def]
  exact le_csInf criticalConnectivity_set_nonempty fun _ hμ ↦ hμ.1

/-- Unit upper bound on `PaperLib.SimpleGraph.criticalConnectivity`. -/
theorem criticalConnectivity_le_one : criticalConnectivity ≤ 1 := by
  rw [criticalConnectivity_def]
  exact csInf_le criticalConnectivity_set_bddBelow
    ⟨zero_le_one, le_rfl, fun _ _ G hlt ↦
      False.elim (lt_irrefl (1 : ℝ) (hlt.trans_le (strongDensity_le_one G)))⟩

/-- Any non-synchronizing graph $G$ on at least $2$ vertices provides a lower bound
$\mu(G) \le \mu_c$ on `PaperLib.SimpleGraph.criticalConnectivity`. -/
theorem strongDensity_le_criticalConnectivity_of_not_isKuramotoSynchronizing
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) (hns : ¬ IsKuramotoSynchronizing G) :
    strongDensity G ≤ criticalConnectivity := by
  rw [criticalConnectivity_def]
  refine le_csInf criticalConnectivity_set_nonempty fun μ hμ ↦ ?_
  by_contra hlt
  rw [not_le] at hlt
  set n : ℕ := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let H : SimpleGraph (Fin n) := G.comap e.symm
  let iso : H ≃g G := _root_.SimpleGraph.Iso.comap e.symm G
  have hH_dens : strongDensity H = strongDensity G := Iso.strongDensity_eq iso
  have hH_sync : IsKuramotoSynchronizing H := hμ.2.2 n hcard H (hH_dens.symm ▸ hlt)
  exact hns ((Iso.isKuramotoSynchronizing_iff iso).mp hH_sync)

end StabilityAndObstructions

/-! ### 4. Complete-Graph Rigidity and the $C_5$ Splay Witness -/

section BenchmarkWitnesses

/-- Every linearly stable unweighted Kuramoto equilibrium of the complete graph $\top$ on a finite
vertex set is in torus consensus. -/
theorem isKuramotoConsensus_of_isLinearlyStableKuramoto_top {V : Type*} [Fintype V]
    {θ : V → ℝ} (hθ : IsLinearlyStableKuramoto (⊤ : SimpleGraph V) θ) :
    IsKuramotoConsensus θ := by
  classical
  by_contra hnc
  rcases (isLinearlyStableKuramoto_iff (⊤ : SimpleGraph V) θ).mp hθ with ⟨hnt, heq, ha_pos⟩
  let a : ℝ := kuramotoAlgebraicConnectivity (⊤ : SimpleGraph V) θ
  let C : ℝ := ∑ u : V, Real.cos (θ u)
  let S : ℝ := ∑ u : V, Real.sin (θ u)
  have heq_sin : ∀ v : V, S * Real.cos (θ v) - C * Real.sin (θ v) = 0 := by
    intro v
    have hv := (isKuramotoEquilibrium_iff (⊤ : SimpleGraph V) θ).mp heq v
    rw [kuramotoField_apply] at hv
    have hfull : ∑ u : V, Real.sin (θ u - θ v) = 0 := by
      have hrew : (∑ u : V, Real.sin (θ u - θ v)) =
          ∑ u : V, if (⊤ : SimpleGraph V).Adj v u then Real.sin (θ u - θ v) else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases huv : v = u
        · subst huv; simp
        · simp [_root_.SimpleGraph.top_adj, huv]
      rw [hrew, hv]
    have htrig : ∑ u : V, Real.sin (θ u - θ v) =
        S * Real.cos (θ v) - C * Real.sin (θ v) := by
      simp_rw [Real.sin_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, C, S]
    linarith
  by_cases hCS : C = 0 ∧ S = 0
  · let u : V → ℝ := fun v ↦ Real.cos (θ v)
    let w : V → ℝ := fun v ↦ Real.sin (θ v)
    have hu0 : ∑ v : V, u v = 0 := hCS.1
    have hw0 : ∑ v : V, w v = 0 := hCS.2
    have hray_u := PaperLib.Matrix.zeroSumRayleighInf_mul_sum_sq_le
      (kuramotoHessian (⊤ : SimpleGraph V) θ) hu0
    have hray_w := PaperLib.Matrix.zeroSumRayleighInf_mul_sum_sq_le
      (kuramotoHessian (⊤ : SimpleGraph V) θ) hw0
    rw [← kuramotoAlgebraicConnectivity_def] at hray_u hray_w
    change a * ∑ v : V, u v ^ 2 ≤ u ⬝ᵥ (kuramotoHessian (⊤ : SimpleGraph V) θ *ᵥ u) at hray_u
    change a * ∑ v : V, w v ^ 2 ≤ w ⬝ᵥ (kuramotoHessian (⊤ : SimpleGraph V) θ *ᵥ w) at hray_w
    have hlhs : a * ∑ v : V, (u v ^ 2 + w v ^ 2) = a * (Fintype.card V : ℝ) := by
      have h1 : ∀ v : V, u v ^ 2 + w v ^ 2 = 1 := fun v ↦ Real.cos_sq_add_sin_sq (θ v)
      simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hlhs_pos : 0 < a * (Fintype.card V : ℝ) := by
      have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
      exact mul_pos ha_pos hcard_pos
    have hrhs : u ⬝ᵥ (kuramotoHessian (⊤ : SimpleGraph V) θ *ᵥ u) +
        w ⬝ᵥ (kuramotoHessian (⊤ : SimpleGraph V) θ *ᵥ w) =
        (C ^ 2 + S ^ 2) - ∑ x : V, ∑ y : V, Real.cos (θ x - θ y) ^ 2 := by
      rw [dotProduct_kuramotoHessian_mulVec (⊤ : SimpleGraph V) θ u,
        dotProduct_kuramotoHessian_mulVec (⊤ : SimpleGraph V) θ w, ← mul_add,
        ← Finset.sum_add_distrib]
      have hcombine : (1 / 2 : ℝ) * ∑ x : V,
          ((∑ y : V, if (⊤ : SimpleGraph V).Adj x y then
              Real.cos (θ x - θ y) * (u x - u y) ^ 2 else 0) +
            ∑ y : V, if (⊤ : SimpleGraph V).Adj x y then
              Real.cos (θ x - θ y) * (w x - w y) ^ 2 else 0) =
          ∑ x : V, ∑ y : V, Real.cos (θ x - θ y) * (1 - Real.cos (θ x - θ y)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hxy : (u x - u y) ^ 2 + (w x - w y) ^ 2 = 2 * (1 - Real.cos (θ x - θ y)) := by
          have hx1 := Real.cos_sq_add_sin_sq (θ x)
          have hy1 := Real.cos_sq_add_sin_sq (θ y)
          have hcos := Real.cos_sub (θ x) (θ y)
          dsimp [u, w]
          linarith
        by_cases hne : x = y
        · subst hne; simp
        · simp only [_root_.SimpleGraph.top_adj, hne, ne_eq, not_false_eq_true, ↓reduceIte]
          calc
            (1 / 2 : ℝ) * (Real.cos (θ x - θ y) * (u x - u y) ^ 2 +
                Real.cos (θ x - θ y) * (w x - w y) ^ 2)
                = Real.cos (θ x - θ y) * (((u x - u y) ^ 2 + (w x - w y) ^ 2) / 2) := by ring
            _ = Real.cos (θ x - θ y) * ((2 * (1 - Real.cos (θ x - θ y))) / 2) := by rw [hxy]
            _ = Real.cos (θ x - θ y) * (1 - Real.cos (θ x - θ y)) := by ring
      have hsum_cos : ∑ x : V, ∑ y : V, Real.cos (θ x - θ y) = C ^ 2 + S ^ 2 := by
        have h1 : ∀ x y : V, Real.cos (θ x - θ y) = u x * u y + w x * w y := fun x y ↦
          Real.cos_sub (θ x) (θ y)
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp [C, S, u, w]
        ring
      rw [hcombine]
      have hsplit : ∑ x : V, ∑ y : V, Real.cos (θ x - θ y) * (1 - Real.cos (θ x - θ y)) =
          (∑ x : V, ∑ y : V, Real.cos (θ x - θ y)) -
            ∑ x : V, ∑ y : V, Real.cos (θ x - θ y) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hsplit, hsum_cos]
    have hrhs_nonpos : u ⬝ᵥ (kuramotoHessian (⊤ : SimpleGraph V) θ *ᵥ u) +
        w ⬝ᵥ (kuramotoHessian (⊤ : SimpleGraph V) θ *ᵥ w) ≤ 0 := by
      rw [hrhs, hCS.1, hCS.2]
      have hsq_nonneg : 0 ≤ ∑ x : V, ∑ y : V, Real.cos (θ x - θ y) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hsum_lhs : a * ∑ v : V, u v ^ 2 + a * ∑ v : V, w v ^ 2 =
        a * ∑ v : V, (u v ^ 2 + w v ^ 2) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
    linarith
  · let R2 : ℝ := C ^ 2 + S ^ 2
    have hR2_pos : 0 < R2 := by
      rcases not_and_or.mp hCS with hC | hS
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hC) (sq_nonneg S)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg C) (sq_pos_of_ne_zero hS)
    let lam : V → ℝ := fun v ↦ C * Real.cos (θ v) + S * Real.sin (θ v)
    have hlam_sq : ∀ v : V, lam v ^ 2 = R2 := fun v ↦ by
      have h0 := heq_sin v
      have h1 := Real.cos_sq_add_sin_sq (θ v)
      have hid : (C * Real.cos (θ v) + S * Real.sin (θ v)) ^ 2 +
          (S * Real.cos (θ v) - C * Real.sin (θ v)) ^ 2 =
          (C ^ 2 + S ^ 2) * (Real.cos (θ v) ^ 2 + Real.sin (θ v) ^ 2) := by ring
      rw [h0, h1] at hid
      dsimp [lam, R2]
      linarith
    have hR2_cos : ∀ v : V, R2 * Real.cos (θ v) = C * lam v := fun v ↦ by
      have h0 := heq_sin v
      dsimp [lam, R2]
      linear_combination S * h0
    have hR2_sin : ∀ v : V, R2 * Real.sin (θ v) = S * lam v := fun v ↦ by
      have h0 := heq_sin v
      dsimp [lam, R2]
      linear_combination -C * h0
    have hcos_prod : ∀ x y : V, R2 * Real.cos (θ x - θ y) = lam x * lam y := fun x y ↦ by
      have h1 : R2 ^ 2 * Real.cos (θ x - θ y) = R2 * (lam x * lam y) := by
        calc
          R2 ^ 2 * Real.cos (θ x - θ y)
              = (R2 * Real.cos (θ x)) * (R2 * Real.cos (θ y)) +
                  (R2 * Real.sin (θ x)) * (R2 * Real.sin (θ y)) := by
                rw [Real.cos_sub]; ring
          _ = (C * lam x) * (C * lam y) + (S * lam x) * (S * lam y) := by
                rw [hR2_cos x, hR2_cos y, hR2_sin x, hR2_sin y]
          _ = R2 * (lam x * lam y) := by dsimp [R2]; ring
      exact mul_left_cancel₀ hR2_pos.ne' (by linarith)
    have hpair : ∃ a₀ b₀ : V, lam a₀ * lam b₀ = -R2 := by
      have hcos_ex : ∃ a₀ b₀ : V, Real.cos (θ a₀ - θ b₀) ≠ 1 := by
        by_contra h; push Not at h; exact hnc (isKuramotoConsensus_iff_cos_eq_one.mpr h)
      obtain ⟨a₀, b₀, hne⟩ := hcos_ex
      have hsq : (lam a₀ * lam b₀) ^ 2 = R2 ^ 2 := by
        rw [mul_pow, hlam_sq a₀, hlam_sq b₀]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq_pos | heq_neg
      · exfalso
        have hmul : R2 * Real.cos (θ a₀ - θ b₀) = R2 * 1 := by
          rw [hcos_prod a₀ b₀, heq_pos, mul_one]
        exact hne (mul_left_cancel₀ hR2_pos.ne' hmul)
      · exact ⟨a₀, b₀, heq_neg⟩
    obtain ⟨a₀, b₀, hlam_pair⟩ := hpair
    have ha₀_ne0 : lam a₀ ≠ 0 := fun h0 ↦ by
      have := hlam_sq a₀; rw [h0, zero_pow two_ne_zero] at this; linarith
    have hlam_add : lam a₀ + lam b₀ = 0 := by
      have hmul : lam a₀ * (lam a₀ + lam b₀) = 0 := by
        calc
          lam a₀ * (lam a₀ + lam b₀) = lam a₀ ^ 2 + lam a₀ * lam b₀ := by ring
          _ = R2 + (-R2) := by rw [hlam_sq a₀, hlam_pair]
          _ = 0 := add_neg_cancel R2
      exact (mul_eq_zero.mp hmul).resolve_left ha₀_ne0
    have hab_ne : a₀ ≠ b₀ := fun heq_ab ↦ by
      rw [heq_ab] at hlam_add
      exact ha₀_ne0 (by linarith [heq_ab ▸ hlam_add])
    let x : V → ℝ := fun v ↦ (if v = a₀ then (1 : ℝ) else 0) - (if v = b₀ then 1 else 0)
    have hx_sum : ∑ v : V, x v = 0 := by
      simp [x, Finset.sum_sub_distrib]
    have hx_sq_pos : 0 < ∑ v : V, x v ^ 2 := by
      refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨a₀, Finset.mem_univ a₀, ?_⟩
      simp [x, hab_ne]
    have hray_x := PaperLib.Matrix.zeroSumRayleighInf_mul_sum_sq_le
      (kuramotoHessian (⊤ : SimpleGraph V) θ) hx_sum
    rw [← kuramotoAlgebraicConnectivity_def] at hray_x
    change a * ∑ v : V, x v ^ 2 ≤ x ⬝ᵥ (kuramotoHessian (⊤ : SimpleGraph V) θ *ᵥ x) at hray_x
    have hquad_pos : 0 < x ⬝ᵥ (kuramotoHessian (⊤ : SimpleGraph V) θ *ᵥ x) :=
      (mul_pos ha_pos hx_sq_pos).trans_le hray_x
    have hquad_eval : R2 * (x ⬝ᵥ (kuramotoHessian (⊤ : SimpleGraph V) θ *ᵥ x)) =
        (∑ v : V, lam v) * (∑ u : V, lam u * x u ^ 2) - (∑ u : V, lam u * x u) ^ 2 := by
      rw [dotProduct_kuramotoHessian_mulVec (⊤ : SimpleGraph V) θ x, ← mul_assoc,
        mul_comm R2 (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
      have hrew : ∑ u : V, R2 * ∑ v : V, (if (⊤ : SimpleGraph V).Adj u v then
            Real.cos (θ u - θ v) * (x u - x v) ^ 2 else 0) =
          ∑ u : V, ∑ v : V, (lam u * lam v) * (x u - x v) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : u = v
        · subst huv; simp
        · simp only [_root_.SimpleGraph.top_adj, huv, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [← mul_assoc, hcos_prod u v]
      rw [hrew]
      have hexpand : ∑ u : V, ∑ v : V, (lam u * lam v) * (x u - x v) ^ 2 =
          (∑ u : V, ∑ v : V, lam u * x u ^ 2 * lam v) -
            2 * (∑ u : V, ∑ v : V, (lam u * x u) * (lam v * x v)) +
            (∑ u : V, ∑ v : V, lam u * (lam v * x v ^ 2)) := by
        have h1 : ∀ u v : V, (lam u * lam v) * (x u - x v) ^ 2 =
            (lam u * x u ^ 2 * lam v - 2 * ((lam u * x u) * (lam v * x v))) +
              lam u * (lam v * x v ^ 2) := fun u v ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexpand]
      have hs1 : ∑ u : V, ∑ v : V, lam u * x u ^ 2 * lam v =
          (∑ v : V, lam v) * (∑ u : V, lam u * x u ^ 2) := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, mul_comm]
      have hs2 : ∑ u : V, ∑ v : V, (lam u * x u) * (lam v * x v) =
          (∑ u : V, lam u * x u) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      have hs3 : ∑ u : V, ∑ v : V, lam u * (lam v * x v ^ 2) =
          (∑ v : V, lam v) * (∑ u : V, lam u * x u ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hs1, hs2, hs3]
      ring
    have hx_sq_lam : ∑ u : V, lam u * x u ^ 2 = 0 := by
      have hterm : ∀ u : V, lam u * x u ^ 2 =
          (if u = a₀ then lam a₀ else 0) + (if u = b₀ then lam b₀ else 0) := fun u ↦ by
        by_cases ha : u = a₀
        · subst ha; simp [x, hab_ne]
        · by_cases hb : u = b₀
          · subst hb; simp [x, hab_ne.symm]
          · simp [x, ha, hb]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte, hlam_add]
    have hx_lam : ∑ u : V, lam u * x u = 2 * lam a₀ := by
      have hterm : ∀ u : V, lam u * x u =
          (if u = a₀ then lam a₀ else 0) - (if u = b₀ then lam b₀ else 0) := fun u ↦ by
        by_cases ha : u = a₀
        · subst ha; simp [x, hab_ne]
        · by_cases hb : u = b₀
          · subst hb; simp [x, hab_ne.symm]
          · simp [x, ha, hb]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
      linarith
    rw [hx_sq_lam, hx_lam, mul_zero, zero_sub] at hquad_eval
    have hprod_pos : 0 < R2 * (x ⬝ᵥ (kuramotoHessian (⊤ : SimpleGraph V) θ *ᵥ x)) :=
      mul_pos hR2_pos hquad_pos
    have hprod_neg : -(2 * lam a₀) ^ 2 < 0 := by
      rw [mul_pow, hlam_sq a₀]
      linarith
    linarith

/-- The complete graph `(⊤ : SimpleGraph V)` admits no non-consensus linearly stable unweighted
Kuramoto equilibrium. -/
theorem not_exists_isLinearlyStableKuramoto_top {V : Type*} [Fintype V] :
    ¬ ∃ θ : V → ℝ, IsLinearlyStableKuramoto (⊤ : SimpleGraph V) θ ∧ ¬ IsKuramotoConsensus θ :=
  fun ⟨_, hθ, hnc⟩ ↦ hnc (isKuramotoConsensus_of_isLinearlyStableKuramoto_top hθ)

private noncomputable def c5Splay (j : Fin 5) : ℝ := 2 * Real.pi * (j.val : ℝ) / 5

private lemma c5Splay_succ_sub (j : Fin 5) :
    (c5Splay (j + 1) - c5Splay j = 2 * Real.pi / 5) ∨
      (c5Splay (j + 1) - c5Splay j = 2 * Real.pi / 5 - 2 * Real.pi) := by
  fin_cases j
  · left; simp [c5Splay]
  · left; simp [c5Splay]; ring
  · left; simp [c5Splay]; ring
  · left; simp [c5Splay]; ring
  · right; simp [c5Splay]; ring

private lemma c5Splay_sin_succ_sub (j : Fin 5) :
    Real.sin (c5Splay (j + 1) - c5Splay j) = Real.sin (2 * Real.pi / 5) := by
  rcases c5Splay_succ_sub j with h | h
  · rw [h]
  · rw [h]
    simp

private lemma c5Splay_cos_succ_sub (j : Fin 5) :
    Real.cos (c5Splay (j + 1) - c5Splay j) = Real.cos (2 * Real.pi / 5) := by
  rcases c5Splay_succ_sub j with h | h
  · rw [h]
  · rw [h]
    simp

private lemma c5Splay_sin_pred_sub (j : Fin 5) :
    Real.sin (c5Splay (j - 1) - c5Splay j) = -Real.sin (2 * Real.pi / 5) := by
  have h := c5Splay_sin_succ_sub (j - 1)
  rw [sub_add_cancel] at h
  rw [show c5Splay (j - 1) - c5Splay j = -(c5Splay j - c5Splay (j - 1)) by ring,
    Real.sin_neg, h]

private lemma c5Splay_cos_pred_sub (j : Fin 5) :
    Real.cos (c5Splay (j - 1) - c5Splay j) = Real.cos (2 * Real.pi / 5) := by
  have h := c5Splay_cos_succ_sub (j - 1)
  rw [sub_add_cancel] at h
  rw [show c5Splay (j - 1) - c5Splay j = -(c5Splay j - c5Splay (j - 1)) by ring,
    Real.cos_neg, h]

private lemma c5_adj_iff (u v : Fin 5) :
    (SimpleGraph.cycleGraph 5).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
  rw [_root_.SimpleGraph.cycleGraph_adj (n := 3)]
  fin_cases u <;> fin_cases v <;> decide

/-- The splay configuration $\theta^*_j = 2\pi j / 5$ on `SimpleGraph.cycleGraph 5` is a linearly
stable unweighted Kuramoto equilibrium. -/
theorem isLinearlyStableKuramoto_cycleGraph_five :
    IsLinearlyStableKuramoto (SimpleGraph.cycleGraph 5)
      (fun j : Fin 5 ↦ 2 * Real.pi * (j.val : ℝ) / 5) := by
  classical
  refine (isLinearlyStableKuramoto_iff _ _).mpr ⟨inferInstance, ?_, ?_⟩
  · rw [isKuramotoEquilibrium_iff]
    intro j
    rw [kuramotoField_apply]
    have hpred_ne : j - 1 ≠ j + 1 := by fin_cases j <;> decide
    have hsum : ∑ u : Fin 5, (if (SimpleGraph.cycleGraph 5).Adj j u then
          Real.sin (c5Splay u - c5Splay j) else 0) =
        Real.sin (c5Splay (j - 1) - c5Splay j) + Real.sin (c5Splay (j + 1) - c5Splay j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j - 1)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hpred_ne.symm, Finset.mem_univ (j + 1)⟩)]
      have hrest : ∑ u ∈ (Finset.univ.erase (j - 1)).erase (j + 1),
          (if (SimpleGraph.cycleGraph 5).Adj j u then Real.sin (c5Splay u - c5Splay j) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hu1 : u ≠ j + 1 := (Finset.mem_erase.mp hu).1
        have hu2 : u ≠ j - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have hnadj : ¬ (SimpleGraph.cycleGraph 5).Adj j u := by
          rw [c5_adj_iff]; push Not; exact ⟨hu2, hu1⟩
        simp [hnadj]
      have hadj1 : (SimpleGraph.cycleGraph 5).Adj j (j - 1) :=
        (c5_adj_iff j (j - 1)).mpr (Or.inl rfl)
      have hadj2 : (SimpleGraph.cycleGraph 5).Adj j (j + 1) :=
        (c5_adj_iff j (j + 1)).mpr (Or.inr rfl)
      simp only [hrest, add_zero, hadj1, hadj2, ↓reduceIte]
    change ∑ u : Fin 5, (if (SimpleGraph.cycleGraph 5).Adj j u then
        Real.sin (c5Splay u - c5Splay j) else 0) = 0
    rw [hsum, c5Splay_sin_pred_sub j, c5Splay_sin_succ_sub j, neg_add_cancel]
  · rw [kuramotoAlgebraicConnectivity_def, PaperLib.Matrix.zeroSumRayleighInf_pos_iff
      (isSymm_kuramotoHessian (SimpleGraph.cycleGraph 5) _)
      (kuramotoHessian_mulVec_one (SimpleGraph.cycleGraph 5) _)]
    intro u hu_ne hu_sum
    have hcos_pos : 0 < Real.cos (2 * Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hconn : (SimpleGraph.cycleGraph 5).Connected :=
      ⟨_root_.SimpleGraph.preconnected_cycleGraph (n := 5)⟩
    have halg_pos : 0 < (SimpleGraph.cycleGraph 5).algebraicConnectivity :=
      (_root_.SimpleGraph.algebraicConnectivity_pos_iff_connected (SimpleGraph.cycleGraph 5)).mpr
        hconn
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu_ne
    have hsq_pos : 0 < ∑ v : Fin 5, u v ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
    have hlap_pos : 0 < (1 / 2 : ℝ) * ∑ x : Fin 5, ∑ y : Fin 5,
        if (SimpleGraph.cycleGraph 5).Adj x y then (u x - u y) ^ 2 else 0 :=
      (mul_pos halg_pos hsq_pos).trans_le
        ((SimpleGraph.cycleGraph 5).algebraicConnectivity_mul_sum_sq_le hu_sum)
    rw [dotProduct_kuramotoHessian_mulVec]
    have hrew : (1 / 2 : ℝ) * ∑ x : Fin 5, ∑ y : Fin 5,
          (if (SimpleGraph.cycleGraph 5).Adj x y then
            Real.cos (c5Splay x - c5Splay y) * (u x - u y) ^ 2 else 0) =
        Real.cos (2 * Real.pi / 5) * ((1 / 2 : ℝ) * ∑ x : Fin 5, ∑ y : Fin 5,
          if (SimpleGraph.cycleGraph 5).Adj x y then (u x - u y) ^ 2 else 0) := by
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hadj : (SimpleGraph.cycleGraph 5).Adj x y
      · have hcos_eq : Real.cos (c5Splay x - c5Splay y) = Real.cos (2 * Real.pi / 5) := by
          rcases (c5_adj_iff x y).mp hadj with rfl | rfl
          · rw [← Real.cos_neg, show -(c5Splay x - c5Splay (x - 1)) = c5Splay (x - 1) - c5Splay x
              by ring, c5Splay_cos_pred_sub]
          · rw [← Real.cos_neg, show -(c5Splay x - c5Splay (x + 1)) = c5Splay (x + 1) - c5Splay x
              by ring, c5Splay_cos_succ_sub]
        simp only [hadj, ↓reduceIte, hcos_eq]
      · simp [hadj]
    change 0 < (1 / 2 : ℝ) * ∑ x : Fin 5, ∑ y : Fin 5,
      if (SimpleGraph.cycleGraph 5).Adj x y then
        Real.cos (c5Splay x - c5Splay y) * (u x - u y) ^ 2 else 0
    rw [hrew]
    exact mul_pos hcos_pos hlap_pos

/-- The splay configuration $\theta^*_j = 2\pi j / 5$ on `Fin 5` is not in torus consensus. -/
theorem not_isKuramotoConsensus_cycleGraph_five_splay :
    ¬ IsKuramotoConsensus (fun j : Fin 5 ↦ 2 * Real.pi * (j.val : ℝ) / 5) := by
  intro h
  obtain ⟨k, hk⟩ := (isKuramotoConsensus_iff _).mp h 1 0
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiff : (2 * Real.pi * ((1 : Fin 5).val : ℝ) / 5) -
      (2 * Real.pi * ((0 : Fin 5).val : ℝ) / 5) = 2 * Real.pi / 5 := by
    simp
  rw [hdiff] at hk
  have hk_eq : (k : ℝ) = 1 / 5 := by
    have hmul : (2 * Real.pi) * (k : ℝ) = (2 * Real.pi) * (1 / 5) := by linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) hmul
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    linarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith

/-- The $5$-cycle `SimpleGraph.cycleGraph 5` is not globally synchronizing. -/
theorem not_isKuramotoSynchronizing_cycleGraph_five :
    ¬ IsKuramotoSynchronizing (SimpleGraph.cycleGraph 5) :=
  not_isKuramotoSynchronizing_of_isLinearlyStableKuramoto (SimpleGraph.cycleGraph 5)
    isLinearlyStableKuramoto_cycleGraph_five not_isKuramotoConsensus_cycleGraph_five_splay

/-- The strong density of `SimpleGraph.cycleGraph 5` equals $1 / 2$. -/
theorem strongDensity_cycleGraph_five : strongDensity (SimpleGraph.cycleGraph 5) = 1 / 2 := by
  have hreg : (SimpleGraph.cycleGraph 5).IsRegularOfDegree 2 :=
    fun v ↦ _root_.SimpleGraph.cycleGraph_degree_three_le (n := 2) (v := v)
  rw [IsRegularOfDegree.strongDensity_eq hreg (by simp only [Fintype.card_fin]; decide)]
  norm_num

/-- Lower bound $\frac{1}{2} \le \mu_c$ on `PaperLib.SimpleGraph.criticalConnectivity`, witnessed
by the $5$-cycle splay state. -/
theorem one_half_le_criticalConnectivity :
    (1 / 2 : ℝ) ≤ criticalConnectivity := by
  rw [← strongDensity_cycleGraph_five]
  exact strongDensity_le_criticalConnectivity_of_not_isKuramotoSynchronizing
    (by simp only [Fintype.card_fin]; decide) not_isKuramotoSynchronizing_cycleGraph_five

end BenchmarkWitnesses

end PaperLib.SimpleGraph
