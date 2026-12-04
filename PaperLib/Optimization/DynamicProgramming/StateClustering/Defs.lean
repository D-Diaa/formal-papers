module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Piecewise-Autonomous Dynamic Programming and State Clustering

Foundational definitions, trajectory semigroup and uniqueness theorems, exact backward Bellman
optimality, and online $\ell_\infty$ state-space clustering for finite-horizon continuous-time
controlled dynamical systems with discrete epoch decisions:

1. **$\ell_\infty$ state space and epoch time grids**: `PaperLib.StateClusteringDP.StateVec`
   as the Banach space `PiLp ⊤ (fun _ : Fin r ↦ ℝ)` equipped with the supremum norm, and
   `PaperLib.StateClusteringDP.EpochGrid` for monotone decision-epoch partitions
   $\tau_0 \le \tau_1 \le \dots \le \tau_S$.
2. **Piecewise-autonomous controlled ODE trajectories**:
   `PaperLib.StateClusteringDP.IsEpochTrajectory`, canonical flow state sequence
   `PaperLib.StateClusteringDP.epochFlowState`, canonical continuous-time flow trajectory
   `PaperLib.StateClusteringDP.epochFlowTrajectory`, existence
   (`isEpochTrajectory_epochFlowTrajectory`), uniqueness on $[\tau_0, \tau_S]$ via
   `TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn`
   (`eq_epochFlowTrajectory_of_isEpochTrajectory`), and the Markov semigroup transition identity
   (`epochFlowTrajectory_semigroup`).
3. **Exact pricing dynamic program and Bellman optimality**:
   `PaperLib.StateClusteringDP.PricingProgram`, trajectory and plan objectives
   (`trajectoryObjective`, `pricingPlanObjective`), backward Bellman value iteration
   (`bellmanValue`), optimal feedback policy (`bellmanPolicy`) and rollout (`bellmanRollout`), and
   exact dynamic programming optimality (`bellmanRollout_isOptimal`, `bellmanValue_zero_eq_min`,
   `bellmanValue_zero_eq_sInf`).
4. **Online $\ell_\infty$ state clustering and reachable state sets**:
   `PaperLib.StateClusteringDP.StateCluster` with centroid `StateCluster.centroid`, online
   bounding-box assignment `assignStateCluster`, sequential clustering `clusterStateList`, exact
   reachable state sets `exactReachableStates` ($\mathcal{N}_s^*$), and clustered reachable state
   lists `clusteredReachableStates` ($\mathcal{N}_s$).

## Main declarations

- `PaperLib.StateClusteringDP.StateVec`, `PaperLib.StateClusteringDP.EpochGrid`,
  `PaperLib.StateClusteringDP.IsEpochTrajectory`,
  `PaperLib.StateClusteringDP.epochFlowState`,
  `PaperLib.StateClusteringDP.epochFlowTrajectory`,
  `PaperLib.StateClusteringDP.isEpochTrajectory_epochFlowTrajectory`,
  `PaperLib.StateClusteringDP.eq_epochFlowTrajectory_of_isEpochTrajectory`,
  `PaperLib.StateClusteringDP.epochFlowTrajectory_semigroup`.
- `PaperLib.StateClusteringDP.PricingProgram`,
  `PaperLib.StateClusteringDP.trajectoryObjective`,
  `PaperLib.StateClusteringDP.pricingPlanObjective`,
  `PaperLib.StateClusteringDP.bellmanStepValue`,
  `PaperLib.StateClusteringDP.bellmanValue`,
  `PaperLib.StateClusteringDP.bellmanPolicy`,
  `PaperLib.StateClusteringDP.bellmanRollout`,
  `PaperLib.StateClusteringDP.bellmanRollout_isOptimal`,
  `PaperLib.StateClusteringDP.bellmanValue_zero_eq_min`,
  `PaperLib.StateClusteringDP.bellmanValue_zero_eq_sInf`.
- `PaperLib.StateClusteringDP.StateCluster`,
  `PaperLib.StateClusteringDP.StateCluster.centroid`,
  `PaperLib.StateClusteringDP.clusterMargin`,
  `PaperLib.StateClusteringDP.singletonStateCluster`,
  `PaperLib.StateClusteringDP.updateStateCluster`,
  `PaperLib.StateClusteringDP.assignStateCluster`,
  `PaperLib.StateClusteringDP.clusterStateList`,
  `PaperLib.StateClusteringDP.exactReachableStates`,
  `PaperLib.StateClusteringDP.clusteredReachableStates`.

## References

- M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of Hamilton–Jacobi–
  Bellman Equations*, Birkhäuser, 1997, `doi:10.1007/978-0-8176-4755-1`.
- I. Capuzzo-Dolcetta, "On a discrete approximation of the Hamilton–Jacobi equation of dynamic
  programming", *Appl. Math. Optim.* **10** (1983), 367–377, `doi:10.1007/BF01448394`.
- R. Bellman and S. Dreyfus, "Functional approximations and dynamic programming", *Math. Comp.*
  **13** (1959), 247–251, `doi:10.1090/S0025-5718-1959-0107376-8`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace PaperLib.StateClusteringDP

/-! ### 1. $\ell_\infty$ State Space and Epoch Time Grids -/

/-- The $r$-dimensional real state space equipped with the $\ell_\infty$ supremum norm
$\|x\|_\infty = \sup_i |x_i|$. -/
abbrev StateVec (r : ℕ) := PiLp ⊤ (fun _ : Fin r ↦ ℝ)

/-- Definitional supremum formula for the $\ell_\infty$ norm on `StateVec r`. -/
theorem stateVec_norm_def {r : ℕ} (x : StateVec r) : ‖x‖ = ⨆ i, |x i| := by
  simp [PiLp.norm_eq_ciSup]

/-- For $0 \le c$, $\|x\|_\infty \le c$ if and only if $|x_i| \le c$ for every coordinate $i$. -/
theorem stateVec_norm_le_iff {r : ℕ} {x : StateVec r} {c : ℝ} (hc : 0 ≤ c) :
    ‖x‖ ≤ c ↔ ∀ i, |x i| ≤ c := by
  rw [← WithLp.toLp_ofLp ⊤ x, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hc]
  simp only [Real.norm_eq_abs]

/-- Each coordinate magnitude $|x_i|$ is bounded above by the $\ell_\infty$ norm $\|x\|_\infty$. -/
theorem stateVec_coord_abs_le_norm {r : ℕ} (x : StateVec r) (i : Fin r) : |x i| ≤ ‖x‖ :=
  (stateVec_norm_le_iff (norm_nonneg x)).mp le_rfl i

/-- Coordinatewise extensionality for `StateVec r`. -/
theorem stateVec_ext {r : ℕ} {x y : StateVec r} (h : ∀ i, x i = y i) : x = y := by
  ext i
  exact h i

/-- A nondecreasing grid of $S + 1$ decision epoch times
$\tau_0 \le \tau_1 \le \dots \le \tau_S$. -/
structure EpochGrid (S : ℕ) where
  /-- Epoch timestamps $\tau_0, \dots, \tau_S$. -/
  tau : Fin (S + 1) → ℝ
  /-- Monotonicity $\tau_i \le \tau_j$ for $i \le j$. -/
  mono : Monotone tau

/-- Extensionality for `EpochGrid S`. -/
@[ext]
theorem EpochGrid.ext {S : ℕ} {g₁ g₂ : EpochGrid S} (h : ∀ i, g₁.tau i = g₂.tau i) :
    g₁ = g₂ := by
  cases g₁; cases g₂; congr 1; exact funext h

/-- Initial time $\tau_0$ of an epoch grid. -/
@[expose] def EpochGrid.start {S : ℕ} (g : EpochGrid S) : ℝ := g.tau 0

/-- Terminal horizon time $\tau_S$ of an epoch grid. -/
@[expose] def EpochGrid.horizon {S : ℕ} (g : EpochGrid S) : ℝ := g.tau ⟨S, Nat.lt_succ_self S⟩

/-- Definitional unfolding of `EpochGrid.start`. -/
theorem EpochGrid.start_def {S : ℕ} (g : EpochGrid S) : g.start = g.tau 0 := rfl

/-- Definitional unfolding of `EpochGrid.horizon`. -/
theorem EpochGrid.horizon_def {S : ℕ} (g : EpochGrid S) :
    g.horizon = g.tau ⟨S, Nat.lt_succ_self S⟩ := rfl

/-- Every epoch step duration $\tau_{s+1} - \tau_s$ is nonnegative. -/
theorem EpochGrid.step_nonneg {S : ℕ} (g : EpochGrid S) (s : Fin S) :
    0 ≤ g.tau s.succ - g.tau s.castSucc :=
  sub_nonneg.mpr (g.mono (Fin.castSucc_le_succ s))

/-- Monotonicity of grid timestamps along `Fin (S + 1)` order. -/
theorem EpochGrid.tau_le_tau {S : ℕ} (g : EpochGrid S) {i j : Fin (S + 1)} (hij : i ≤ j) :
    g.tau i ≤ g.tau j :=
  g.mono hij

/-! ### 2. Piecewise-Autonomous Controlled ODE Trajectories -/

/-- A curve $M : \mathbb{R} \to \mathbb{R}^r$ is a piecewise-autonomous controlled ODE trajectory
for vector fields $f_s$, epoch grid $\tau$, discrete controls $x_s$, and initial state $M_0$ if
$M(\tau_0) = M_0$ and on each epoch $[\tau_s, \tau_{s+1}]$, $M$ is continuous on the closed
interval and satisfies $M'(t) = f_s(x_s, M(t))$ on the open interior $(\tau_s, \tau_{s+1})$. -/
def IsEpochTrajectory {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    (tau : Fin (S + 1) → ℝ) (x : Fin S → Fin d → ℝ)
    (M₀ : StateVec r) (M : ℝ → StateVec r) : Prop :=
  M (tau 0) = M₀ ∧
  ∀ s : Fin S,
    ContinuousOn M (Set.Icc (tau s.castSucc) (tau s.succ)) ∧
    ∀ t ∈ Set.Ioo (tau s.castSucc) (tau s.succ), HasDerivAt M (f s (x s) (M t)) t

/-- Characterization of `IsEpochTrajectory`. -/
theorem isEpochTrajectory_iff {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    (tau : Fin (S + 1) → ℝ) (x : Fin S → Fin d → ℝ)
    (M₀ : StateVec r) (M : ℝ → StateVec r) :
    IsEpochTrajectory f tau x M₀ M ↔
      M (tau 0) = M₀ ∧
      ∀ s : Fin S,
        ContinuousOn M (Set.Icc (tau s.castSucc) (tau s.succ)) ∧
        ∀ t ∈ Set.Ioo (tau s.castSucc) (tau s.succ), HasDerivAt M (f s (x s) (M t)) t :=
  Iff.rfl

/-- Recursive state propagation helper across epochs $0, \dots, S$. -/
@[expose] noncomputable def epochFlowStateAux {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    (tau : Fin (S + 1) → ℝ) (M₀ : StateVec r) : ℕ → StateVec r
  | 0 => M₀
  | k + 1 =>
    if hk : k < S then
      let s : Fin S := ⟨k, hk⟩
      TauCeti.flowOfLipschitz (f s (x s)) (hf s) (tau s.succ - tau s.castSucc)
        (epochFlowStateAux f hf tau M₀ k)
    else
      epochFlowStateAux f hf tau M₀ k

/-- Canonical discrete-time state sequence at grid points $\tau_0, \dots, \tau_S$ obtained by
propagating `TauCeti.flowOfLipschitz` across each epoch $[\tau_s, \tau_{s+1}]$. -/
@[expose] noncomputable def epochFlowState {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    (tau : Fin (S + 1) → ℝ) (M₀ : StateVec r) (s : Fin (S + 1)) : StateVec r :=
  epochFlowStateAux f hf tau M₀ s.val

/-- At the initial epoch $0$, `epochFlowState` equals $M_0$. -/
@[simp, grind =]
theorem epochFlowState_zero {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    (tau : Fin (S + 1) → ℝ) (M₀ : StateVec r) :
    epochFlowState f hf tau M₀ 0 = M₀ :=
  rfl

/-- One-step Markov transition of `epochFlowState` across epoch $s : \mathrm{Fin}\,S$. -/
@[simp, grind =]
theorem epochFlowState_succ {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    (tau : Fin (S + 1) → ℝ) (M₀ : StateVec r) (s : Fin S) :
    epochFlowState f hf tau M₀ s.succ =
      TauCeti.flowOfLipschitz (f s (x s)) (hf s) (tau s.succ - tau s.castSucc)
        (epochFlowState f hf tau M₀ s.castSucc) := by
  change epochFlowStateAux f hf tau M₀ (s.val + 1) = _
  rw [epochFlowStateAux]
  split_ifs with h
  · rfl
  · exact (h s.isLt).elim

private lemma epochFlowState_eq_of_le_of_tau_eq {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) (M₀ : StateVec r)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S)
    (heq : tau ⟨i, Nat.lt_succ_of_le (hij.trans hj)⟩ = tau ⟨j, Nat.lt_succ_of_le hj⟩) :
    epochFlowStateAux f hf tau M₀ i = epochFlowStateAux f hf tau M₀ j := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.le_zero.mp hij; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | him
    · rfl
    · have him_le : i ≤ m := Nat.lt_succ_iff.mp him
      have hm_le : m ≤ S := Nat.le_of_succ_le hj
      have hm_lt : m < S := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hj
      have hle₁ : tau ⟨i, Nat.lt_succ_of_le (him_le.trans hm_le)⟩ ≤
          tau ⟨m, Nat.lt_succ_of_le hm_le⟩ := htau (Fin.mk_le_mk.mpr him_le)
      have hle₂ : tau ⟨m, Nat.lt_succ_of_le hm_le⟩ ≤ tau ⟨m + 1, Nat.lt_succ_of_le hj⟩ :=
        htau (Fin.mk_le_mk.mpr (Nat.le_succ m))
      have heq₁ : tau ⟨i, Nat.lt_succ_of_le (him_le.trans hm_le)⟩ =
          tau ⟨m, Nat.lt_succ_of_le hm_le⟩ := le_antisymm hle₁ (hle₂.trans heq.symm.le)
      have heq₂ : tau ⟨m + 1, Nat.lt_succ_of_le hj⟩ - tau ⟨m, Nat.lt_succ_of_le hm_le⟩ = 0 :=
        sub_eq_zero.mpr (le_antisymm (heq ▸ hle₁) hle₂)
      rw [ih him_le hm_le heq₁, epochFlowStateAux]
      split_ifs
      · simp [heq₂]

/-- Recursive continuous-time trajectory gluing helper across epochs. -/
noncomputable def epochFlowTrajectoryAux {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    (tau : Fin (S + 1) → ℝ) (M₀ : StateVec r) (t : ℝ) :
    ∀ k : ℕ, k ≤ S → StateVec r
  | 0, _ => epochFlowState f hf tau M₀ ⟨S, Nat.lt_succ_self S⟩
  | k + 1, hk => by
    classical
    let s : Fin S := ⟨S - (k + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos k) hk⟩
    exact if t ≤ tau s.succ then
      TauCeti.flowOfLipschitz (f s (x s)) (hf s) (t - tau s.castSucc)
        (epochFlowState f hf tau M₀ s.castSucc)
    else
      epochFlowTrajectoryAux f hf tau M₀ t k (Nat.le_of_succ_le hk)

/-- Canonical continuous-time piecewise-autonomous flow trajectory $t \mapsto M(t)$ obtained by
gluing the local Lipschitz flows across the epochs of `tau`. -/
noncomputable def epochFlowTrajectory {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    (tau : Fin (S + 1) → ℝ) (M₀ : StateVec r) (t : ℝ) : StateVec r :=
  epochFlowTrajectoryAux f hf tau M₀ t S le_rfl

private lemma epochFlowTrajectoryAux_eq_flow_of_mem_Icc {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) (M₀ : StateVec r)
    {t : ℝ} {s : Fin S} (ht : t ∈ Set.Icc (tau s.castSucc) (tau s.succ))
    (k : ℕ) (hk : k ≤ S) (hks : S - k ≤ s.val) :
    epochFlowTrajectoryAux f hf tau M₀ t k hk =
      TauCeti.flowOfLipschitz (f s (x s)) (hf s) (t - tau s.castSucc)
        (epochFlowState f hf tau M₀ s.castSucc) := by
  classical
  induction k with
  | zero =>
    exfalso
    have hs_lt := s.isLt
    exact (Nat.not_lt_of_ge hks) (by omega)
  | succ m ih =>
    let s₀ : Fin S := ⟨S - (m + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos m) hk⟩
    have hs₀_le : s₀ ≤ s := Fin.mk_le_mk.mpr hks
    change (if t ≤ tau s₀.succ then
      TauCeti.flowOfLipschitz (f s₀ (x s₀)) (hf s₀) (t - tau s₀.castSucc)
        (epochFlowState f hf tau M₀ s₀.castSucc)
      else epochFlowTrajectoryAux f hf tau M₀ t m (Nat.le_of_succ_le hk)) = _
    split_ifs with hle
    · rcases eq_or_lt_of_le hs₀_le with rfl | hs₀_lt
      · rfl
      · have hs₀_succ_le : s₀.succ ≤ s.castSucc := Fin.mk_le_mk.mpr hs₀_lt
        have htau_le : tau s₀.succ ≤ tau s.castSucc := htau hs₀_succ_le
        have ht_eq₁ : t = tau s₀.succ := le_antisymm hle (ht.1.trans' htau_le)
        have ht_eq₂ : t = tau s.castSucc := le_antisymm (hle.trans htau_le) ht.1
        have hstate : epochFlowState f hf tau M₀ s₀.succ =
            epochFlowState f hf tau M₀ s.castSucc :=
          epochFlowState_eq_of_le_of_tau_eq f hf htau M₀ hs₀_lt
            (Nat.le_of_lt_succ s.castSucc.isLt) (by rw [← ht_eq₁, ← ht_eq₂])
        nth_rw 1 [ht_eq₁]
        rw [← epochFlowState_succ, hstate, ← ht_eq₂, sub_self, Flow.map_zero_apply]
    · have hs₀_lt : s₀ < s := lt_of_le_of_ne hs₀_le fun heq ↦ hle (heq ▸ ht.2)
      have hms : S - m ≤ s.val := by
        have h1 : S - (m + 1) < s.val := hs₀_lt
        omega
      exact ih (Nat.le_of_succ_le hk) hms

/-- On every epoch interval $[\tau_s, \tau_{s+1}]$, `epochFlowTrajectory` coincides with the
autonomous Lipschitz flow starting from `epochFlowState ... s.castSucc`. -/
theorem epochFlowTrajectory_eq_flow_of_mem_Icc {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) (M₀ : StateVec r)
    (s : Fin S) {t : ℝ} (ht : t ∈ Set.Icc (tau s.castSucc) (tau s.succ)) :
    epochFlowTrajectory f hf tau M₀ t =
      TauCeti.flowOfLipschitz (f s (x s)) (hf s) (t - tau s.castSucc)
        (epochFlowState f hf tau M₀ s.castSucc) :=
  epochFlowTrajectoryAux_eq_flow_of_mem_Icc f hf htau M₀ ht S le_rfl (by omega)

/-- At every grid timestamp $\tau_j$ ($j : \mathrm{Fin}\,(S + 1)$), `epochFlowTrajectory` equals
`epochFlowState ... j`. -/
theorem epochFlowTrajectory_at_grid {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) (M₀ : StateVec r) (j : Fin (S + 1)) :
    epochFlowTrajectory f hf tau M₀ (tau j) = epochFlowState f hf tau M₀ j := by
  by_cases hj : j.val < S
  · let s : Fin S := ⟨j.val, hj⟩
    have hmem : tau j ∈ Set.Icc (tau s.castSucc) (tau s.succ) :=
      ⟨le_rfl, htau (Fin.castSucc_le_succ s)⟩
    rw [epochFlowTrajectory_eq_flow_of_mem_Icc f hf htau M₀ s hmem]
    change TauCeti.flowOfLipschitz (f s (x s)) (hf s) (tau j - tau j)
      (epochFlowState f hf tau M₀ j) = _
    rw [sub_self, Flow.map_zero_apply]
  · have hj_eq : j = ⟨S, Nat.lt_succ_self S⟩ := by
      ext
      change j.val = S
      omega
    rw [hj_eq]
    by_cases hS : S = 0
    · subst hS; rfl
    · have hS_pos : 0 < S := Nat.pos_of_ne_zero hS
      let s : Fin S := ⟨S - 1, Nat.sub_lt hS_pos Nat.one_pos⟩
      have hs_succ : s.succ = ⟨S, Nat.lt_succ_self S⟩ :=
        Fin.ext (by change (S - 1) + 1 = S; omega)
      have hmem : tau s.succ ∈ Set.Icc (tau s.castSucc) (tau s.succ) :=
        ⟨htau (Fin.castSucc_le_succ s), le_rfl⟩
      rw [← hs_succ, epochFlowTrajectory_eq_flow_of_mem_Icc f hf htau M₀ s hmem,
        ← epochFlowState_succ]

/-- At the initial time $\tau_0$, `epochFlowTrajectory` equals $M_0$. -/
@[simp, grind =]
theorem epochFlowTrajectory_zero {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) (M₀ : StateVec r) :
    epochFlowTrajectory f hf tau M₀ (tau 0) = M₀ := by
  rw [epochFlowTrajectory_at_grid f hf htau M₀ 0, epochFlowState_zero]

/-- **Existence of piecewise-autonomous trajectories**: `epochFlowTrajectory` satisfies
`IsEpochTrajectory`. -/
theorem isEpochTrajectory_epochFlowTrajectory {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) (M₀ : StateVec r) :
    IsEpochTrajectory f tau x M₀ (epochFlowTrajectory f hf tau M₀) := by
  refine ⟨epochFlowTrajectory_zero f hf htau M₀, fun s ↦ ⟨?_, ?_⟩⟩
  · have hflow_cont : Continuous (fun t : ℝ ↦
        TauCeti.flowOfLipschitz (f s (x s)) (hf s) (t - tau s.castSucc)
          (epochFlowState f hf tau M₀ s.castSucc)) :=
      (TauCeti.flowOfLipschitz (f s (x s)) (hf s)).continuous
        (continuous_id.sub continuous_const) continuous_const
    exact hflow_cont.continuousOn.congr fun t ht ↦
      epochFlowTrajectory_eq_flow_of_mem_Icc f hf htau M₀ s ht
  · intro t ht
    have hderiv_flow : HasDerivAt (fun r : ℝ ↦
        TauCeti.flowOfLipschitz (f s (x s)) (hf s) (r - tau s.castSucc)
          (epochFlowState f hf tau M₀ s.castSucc))
        (f s (x s) (TauCeti.flowOfLipschitz (f s (x s)) (hf s) (t - tau s.castSucc)
          (epochFlowState f hf tau M₀ s.castSucc))) t := by
      have h1 := TauCeti.hasDerivAt_flowOfLipschitz (hf s)
        (epochFlowState f hf tau M₀ s.castSucc) (t - tau s.castSucc)
      have h2 : HasDerivAt (fun r : ℝ ↦ r - tau s.castSucc) 1 t :=
        (hasDerivAt_id t).sub_const (tau s.castSucc)
      simpa [Function.comp_def] using h1.scomp t h2
    have heq_nhds : epochFlowTrajectory f hf tau M₀ =ᶠ[𝓝 t] fun r : ℝ ↦
        TauCeti.flowOfLipschitz (f s (x s)) (hf s) (r - tau s.castSucc)
          (epochFlowState f hf tau M₀ s.castSucc) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦
        epochFlowTrajectory_eq_flow_of_mem_Icc f hf htau M₀ s ⟨hr.1.le, hr.2.le⟩
    rw [epochFlowTrajectory_eq_flow_of_mem_Icc f hf htau M₀ s ⟨ht.1.le, ht.2.le⟩]
    exact hderiv_flow.congr_of_eventuallyEq heq_nhds

private lemma continuousOn_Icc_of_forall_epoch {E : Type*} [TopologicalSpace E]
    {S : ℕ} {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) {M : ℝ → E}
    (hcont : ∀ s : Fin S, ContinuousOn M (Set.Icc (tau s.castSucc) (tau s.succ))) :
    ContinuousOn M (Set.Icc (tau 0) (tau ⟨S, Nat.lt_succ_self S⟩)) := by
  have hrec : ∀ k : ℕ, ∀ hk : k ≤ S,
      ContinuousOn M (Set.Icc (tau 0) (tau ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hsub : Set.Icc (tau 0) (tau ⟨0, Nat.lt_succ_of_le (Nat.zero_le S)⟩) = {tau 0} :=
        Set.Icc_self (tau 0)
      rw [hsub]
      exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ M (tau 0)) {tau 0}).congr
        fun y hy ↦ by obtain rfl := Set.mem_singleton_iff.mp hy; rfl
    | succ m ih =>
      intro hk
      let s : Fin S := ⟨m, hk⟩
      have hab : tau 0 ≤ tau s.castSucc := htau (Fin.zero_le s.castSucc)
      have hbc : tau s.castSucc ≤ tau s.succ := htau (Fin.castSucc_le_succ s)
      change ContinuousOn M (Set.Icc (tau 0) (tau s.succ))
      rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
      exact ContinuousOn.union_of_isClosed (ih (Nat.le_of_succ_le hk)) (hcont s)
        (isClosed_Icc : IsClosed (Set.Icc (tau 0) (tau s.castSucc)))
        (isClosed_Icc : IsClosed (Set.Icc (tau s.castSucc) (tau s.succ)))
  exact hrec S le_rfl

/-- Any piecewise-autonomous trajectory is globally continuous on the closed horizon interval
$[\tau_0, \tau_S]$. -/
theorem continuousOn_epochFlowTrajectory {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) (M₀ : StateVec r) :
    ContinuousOn (epochFlowTrajectory f hf tau M₀)
      (Set.Icc (tau 0) (tau ⟨S, Nat.lt_succ_self S⟩)) :=
  continuousOn_Icc_of_forall_epoch htau fun s ↦
    (isEpochTrajectory_epochFlowTrajectory f hf htau M₀).2 s |>.1

private lemma eq_flowOfLipschitz_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {a b : ℝ} (hab : a ≤ b) {M : ℝ → E}
    (hcont : ContinuousOn M (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt M (v (M t)) t) :
    ∀ t ∈ Set.Icc a b, M t = TauCeti.flowOfLipschitz v hv (t - a) (M a) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro t ht
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    rw [sub_self, Flow.map_zero_apply]
  · have hflow_joint : Continuous (fun p : ℝ × E ↦ TauCeti.flowOfLipschitz v hv p.1 p.2) :=
      (TauCeti.flowOfLipschitz v hv).continuous continuous_fst continuous_snd
    have hIoo : ∀ t ∈ Set.Ioo a b, M t = TauCeti.flowOfLipschitz v hv (t - a) (M a) := by
      intro t ht
      have hc_eq : ∀ c ∈ Set.Ioo a t, M t = TauCeti.flowOfLipschitz v hv (t - c) (M c) := by
        intro c hc
        let γ : ℝ → E := fun τ ↦ M (c + τ)
        have hγ : IsIntegralCurveOn γ (fun _ y ↦ v y) (Set.uIcc 0 (t - c)) := by
          rw [Set.uIcc_of_le (sub_nonneg.mpr hc.2.le)]
          intro τ hτ
          have hmem : c + τ ∈ Set.Ioo a b :=
            ⟨by linarith [hc.1, hτ.1], by linarith [ht.2, hτ.2]⟩
          have hd1 := hderiv (c + τ) hmem
          have hd2 : HasDerivAt (fun s : ℝ ↦ c + s) 1 τ := (hasDerivAt_id τ).const_add c
          simpa [γ, Function.comp_def] using (hd1.scomp τ hd2).hasDerivWithinAt
        have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hv hγ le_rfl
        simpa [γ] using heq
      let c : ℕ → ℝ := fun n ↦ a + (t - a) / ((n : ℝ) + 2)
      have hc_mem : ∀ n : ℕ, c n ∈ Set.Ioo a t := fun n ↦ by
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < (t - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht.1) (by linarith)
        have hlt : (t - a) / ((n : ℝ) + 2) < t - a := div_lt_self (sub_pos.mpr ht.1) hn2
        exact ⟨by linarith, by linarith⟩
      have hseq : ∀ n : ℕ, TauCeti.flowOfLipschitz v hv (t - c n) (M (c n)) = M t :=
        fun n ↦ (hc_eq (c n) (hc_mem n)).symm
      have hc_tendsto : Tendsto c atTop (𝓝 a) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (t - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [c] using tendsto_const_nhds.add hdiv
      have hc_within : Tendsto c atTop (𝓝[Set.Icc a b] a) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc_tendsto
          (.of_forall fun n ↦ ⟨(hc_mem n).1.le, (hc_mem n).2.le.trans ht.2.le⟩)
      have hM_tendsto : Tendsto (fun n : ℕ ↦ M (c n)) atTop (𝓝 (M a)) :=
        (hcont a (left_mem_Icc.mpr hab_lt.le)).tendsto.comp hc_within
      have hsub_tendsto : Tendsto (fun n : ℕ ↦ t - c n) atTop (𝓝 (t - a)) :=
        tendsto_const_nhds.sub hc_tendsto
      have hflow_tendsto : Tendsto
          (fun n : ℕ ↦ TauCeti.flowOfLipschitz v hv (t - c n) (M (c n))) atTop
          (𝓝 (TauCeti.flowOfLipschitz v hv (t - a) (M a))) :=
        hflow_joint.continuousAt.tendsto.comp (hsub_tendsto.prodMk_nhds hM_tendsto)
      exact tendsto_const_nhds_iff.mp (hflow_tendsto.congr hseq)
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · rw [sub_self, Flow.map_zero_apply]
    · rcases eq_or_lt_of_le ht.2 with htb_eq | htb
      · rw [htb_eq]
        let d : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 2)
        have hd_mem : ∀ n : ℕ, d n ∈ Set.Ioo a b := fun n ↦ by
          have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hpos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab_lt) (by linarith)
          have hlt : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab_lt) hn2
          exact ⟨by linarith, by linarith⟩
        have hd_tendsto : Tendsto d atTop (𝓝 b) := by
          have hdiv : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [d] using tendsto_const_nhds.sub hdiv
        have hd_within : Tendsto d atTop (𝓝[Set.Icc a b] b) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d hd_tendsto
            (.of_forall fun n ↦ ⟨(hd_mem n).1.le, (hd_mem n).2.le⟩)
        have hM_tendsto : Tendsto (fun n : ℕ ↦ M (d n)) atTop (𝓝 (M b)) :=
          (hcont b (right_mem_Icc.mpr hab_lt.le)).tendsto.comp hd_within
        have hsub_tendsto : Tendsto (fun n : ℕ ↦ d n - a) atTop (𝓝 (b - a)) :=
          hd_tendsto.sub tendsto_const_nhds
        have hflow_tendsto : Tendsto
            (fun n : ℕ ↦ TauCeti.flowOfLipschitz v hv (d n - a) (M a)) atTop
            (𝓝 (TauCeti.flowOfLipschitz v hv (b - a) (M a))) :=
          hflow_joint.continuousAt.tendsto.comp (hsub_tendsto.prodMk_nhds tendsto_const_nhds)
        have hseq : ∀ n : ℕ, M (d n) = TauCeti.flowOfLipschitz v hv (d n - a) (M a) :=
          fun n ↦ hIoo (d n) (hd_mem n)
        exact tendsto_nhds_unique (hM_tendsto.congr hseq) hflow_tendsto
      · exact hIoo t ⟨hat, htb⟩

private lemma exists_epoch_mem_Icc {S : ℕ} {tau : Fin (S + 1) → ℝ} :
    ∀ m : ℕ, ∀ hm : m + 1 ≤ S,
      ∀ t ∈ Set.Icc (tau 0) (tau ⟨m + 1, Nat.lt_succ_of_le hm⟩),
        ∃ s : Fin S, t ∈ Set.Icc (tau s.castSucc) (tau s.succ) := by
  intro m
  induction m with
  | zero => intro hm t ht; exact ⟨⟨0, hm⟩, ht⟩
  | succ p ih =>
    intro hm t ht
    let last : Fin S := ⟨p + 1, hm⟩
    rcases le_total t (tau last.castSucc) with hle | hge
    · exact ih (Nat.le_of_succ_le hm) t ⟨ht.1, hle⟩
    · exact ⟨last, ⟨hge, ht.2⟩⟩

/-- **Uniqueness of piecewise-autonomous trajectories**: every `IsEpochTrajectory` agrees with
`epochFlowTrajectory` on the entire horizon interval $[\tau_0, \tau_S]$. -/
theorem eq_epochFlowTrajectory_of_isEpochTrajectory {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau)
    {M₀ : StateVec r} {M : ℝ → StateVec r}
    (hM : IsEpochTrajectory f tau x M₀ M) :
    ∀ t ∈ Set.Icc (tau 0) (tau ⟨S, Nat.lt_succ_self S⟩),
      M t = epochFlowTrajectory f hf tau M₀ t := by
  have hgrid : ∀ k : ℕ, ∀ hk : k ≤ S,
      M (tau ⟨k, Nat.lt_succ_of_le hk⟩) =
        epochFlowState f hf tau M₀ ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact hM.1
    | succ m ih =>
      intro hk
      let s : Fin S := ⟨m, hk⟩
      have hstep := eq_flowOfLipschitz_on_Icc (hf s) (htau (Fin.castSucc_le_succ s))
        (hM.2 s).1 (hM.2 s).2 (tau s.succ) ⟨htau (Fin.castSucc_le_succ s), le_rfl⟩
      change M (tau s.succ) = epochFlowState f hf tau M₀ s.succ
      rw [hstep, epochFlowState_succ]
      congr 1
      exact ih (Nat.le_of_succ_le hk)
  intro t ht
  cases S with
  | zero =>
    obtain rfl : t = tau 0 := le_antisymm ht.2 ht.1
    rw [hM.1, epochFlowTrajectory_zero f hf htau M₀]
  | succ m =>
    obtain ⟨s, hs⟩ := exists_epoch_mem_Icc m le_rfl t ht
    rw [epochFlowTrajectory_eq_flow_of_mem_Icc f hf htau M₀ s hs]
    have hloc := eq_flowOfLipschitz_on_Icc (hf s) (htau (Fin.castSucc_le_succ s))
      (hM.2 s).1 (hM.2 s).2 t hs
    rw [hloc]
    congr 1
    exact hgrid s.val (Nat.le_of_lt s.isLt)

/-- **Markov semigroup transition across an epoch**: propagating `epochFlowTrajectory` from
$\tau_s$ to $\tau_{s+1}$ applies `TauCeti.flowOfLipschitz` for elapsed time
$\tau_{s+1} - \tau_s$. -/
theorem epochFlowTrajectory_semigroup {r d S : ℕ}
    (f : Fin S → (Fin d → ℝ) → StateVec r → StateVec r)
    {x : Fin S → Fin d → ℝ} {L : Fin S → ℝ≥0}
    (hf : ∀ s, LipschitzWith (L s) (f s (x s)))
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) (M₀ : StateVec r) (s : Fin S) :
    epochFlowTrajectory f hf tau M₀ (tau s.succ) =
      TauCeti.flowOfLipschitz (f s (x s)) (hf s) (tau s.succ - tau s.castSucc)
        (epochFlowTrajectory f hf tau M₀ (tau s.castSucc)) := by
  rw [epochFlowTrajectory_at_grid f hf htau M₀ s.succ,
    epochFlowTrajectory_at_grid f hf htau M₀ s.castSucc, epochFlowState_succ]

/-! ### 3. Exact Pricing Dynamic Program and Bellman Optimality -/

/-- A continuous-time finite-horizon pricing dynamic program with $S$ decision epochs, finite
control action sets $\mathcal{A}_s \subset \mathbb{R}^d$, state dynamics $f_s$, running cost,
terminal cost, action cost, and Lagrangian dual weight/shift terms. -/
structure PricingProgram (r d S : ℕ) where
  /-- Nondecreasing epoch partition $\tau_0 \le \tau_1 \le \dots \le \tau_S$. -/
  grid : EpochGrid S
  /-- Finite nonempty action set at each epoch $s$. -/
  actionSet : Fin S → Finset (Fin d → ℝ)
  /-- Autonomous state vector field on epoch $s$ under action $a$. -/
  field : Fin S → (Fin d → ℝ) → StateVec r → StateVec r
  /-- Continuous running cost rate $c(t, M(t))$. -/
  runningCost : ℝ → StateVec r → ℝ
  /-- Terminal cost $\Phi(M(\tau_S))$. -/
  terminalCost : StateVec r → ℝ
  /-- Stage action cost at epoch $s$. -/
  actionCost : Fin S → (Fin d → ℝ) → ℝ
  /-- Dualized constraint weight at epoch $s$. -/
  dualWeight : Fin S → (Fin d → ℝ) → ℝ
  /-- Constant dual shift term. -/
  dualShift : ℝ

/-- Objective functional evaluated along an explicit discrete action sequence $x$ and continuous
trajectory $M : \mathbb{R} \to \mathbb{R}^r$. -/
@[expose] noncomputable def trajectoryObjective {r d S : ℕ} (P : PricingProgram r d S)
    (x : Fin S → Fin d → ℝ) (M : ℝ → StateVec r) : ℝ :=
  (∫ t in P.grid.tau 0..P.grid.tau ⟨S, Nat.lt_succ_self S⟩, P.runningCost t (M t)) +
    P.terminalCost (M (P.grid.tau ⟨S, Nat.lt_succ_self S⟩)) +
    (∑ s : Fin S, (P.actionCost s (x s) + P.dualWeight s (x s))) +
    P.dualShift

/-- Evaluation of `trajectoryObjective`. -/
theorem trajectoryObjective_apply {r d S : ℕ} (P : PricingProgram r d S)
    (x : Fin S → Fin d → ℝ) (M : ℝ → StateVec r) :
    trajectoryObjective P x M =
      (∫ t in P.grid.tau 0..P.grid.tau ⟨S, Nat.lt_succ_self S⟩, P.runningCost t (M t)) +
        P.terminalCost (M (P.grid.tau ⟨S, Nat.lt_succ_self S⟩)) +
        (∑ s : Fin S, (P.actionCost s (x s) + P.dualWeight s (x s))) +
        P.dualShift :=
  rfl

/-- Exact pricing plan objective from initial state $M_0$ under an admissible discrete action
sequence $x : \forall s : \mathrm{Fin}\,S,\, \{a // a \in P.\mathrm{actionSet}\,s\}$. -/
@[expose] noncomputable def pricingPlanObjective {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (M₀ : StateVec r) (x : ∀ s : Fin S, {a // a ∈ P.actionSet s}) : ℝ :=
  trajectoryObjective P (fun s ↦ (x s).1)
    (epochFlowTrajectory P.field (fun s ↦ hf s (x s).1 (x s).2) P.grid.tau M₀)

/-- Definitional unfolding of `pricingPlanObjective`. -/
theorem pricingPlanObjective_def {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (M₀ : StateVec r) (x : ∀ s : Fin S, {a // a ∈ P.actionSet s}) :
    pricingPlanObjective P hf M₀ x =
      (∫ t in P.grid.tau 0..P.grid.tau ⟨S, Nat.lt_succ_self S⟩,
        P.runningCost t (epochFlowTrajectory P.field
          (fun s ↦ hf s (x s).1 (x s).2) P.grid.tau M₀ t)) +
        P.terminalCost (epochFlowState P.field
          (fun s ↦ hf s (x s).1 (x s).2) P.grid.tau M₀ ⟨S, Nat.lt_succ_self S⟩) +
        (∑ s : Fin S, (P.actionCost s (x s).1 + P.dualWeight s (x s).1)) +
        P.dualShift := by
  simp only [pricingPlanObjective, trajectoryObjective,
    epochFlowTrajectory_at_grid P.field _ P.grid.mono M₀ ⟨S, Nat.lt_succ_self S⟩]

/-- Single-epoch Bellman backup objective at epoch $s$ from state $M_{\mathrm{curr}}$ with
continuation value function $V_{\mathrm{next}}$ and action $a \in P.\mathrm{actionSet}\,s$. -/
@[expose] noncomputable def bellmanStepValue {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (s : Fin S) (V_next : StateVec r → ℝ) (M_curr : StateVec r)
    (a : {a // a ∈ P.actionSet s}) : ℝ :=
  P.actionCost s a.1 + P.dualWeight s a.1 +
    (∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ,
      P.runningCost t (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
        (t - P.grid.tau s.castSucc) M_curr)) +
    V_next (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
      (P.grid.tau s.succ - P.grid.tau s.castSucc) M_curr)

/-- Evaluation of `bellmanStepValue`. -/
theorem bellmanStepValue_apply {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (s : Fin S) (V_next : StateVec r → ℝ) (M_curr : StateVec r)
    (a : {a // a ∈ P.actionSet s}) :
    bellmanStepValue P hf s V_next M_curr a =
      P.actionCost s a.1 + P.dualWeight s a.1 +
        (∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ,
          P.runningCost t (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
            (t - P.grid.tau s.castSucc) M_curr)) +
        V_next (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
          (P.grid.tau s.succ - P.grid.tau s.castSucc) M_curr) :=
  rfl

/-- Backward induction helper for `bellmanValue` indexed by remaining epoch count $k = S - s$. -/
@[expose] noncomputable def bellmanValueAux {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) :
    ∀ k : ℕ, k ≤ S → StateVec r → ℝ
  | 0, _, M_curr => P.terminalCost M_curr + P.dualShift
  | k + 1, hk, M_curr =>
    let s : Fin S := ⟨S - (k + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos k) hk⟩
    (P.actionSet s).attach.inf' (Finset.attach_nonempty_iff.mpr (hne s))
      (bellmanStepValue P hf s (bellmanValueAux P hf hne k (Nat.le_of_succ_le hk)) M_curr)

/-- Exact backward-induction Bellman value function $V_s(M)$ for $s : \mathrm{Fin}\,(S + 1)$. -/
@[expose] noncomputable def bellmanValue {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (s : Fin (S + 1)) (M_curr : StateVec r) : ℝ :=
  bellmanValueAux P hf hne (S - s.val) (Nat.sub_le S s.val) M_curr

/-- Terminal condition of `bellmanValue` at epoch $S$. -/
@[simp, grind =]
theorem bellmanValue_last {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (M_curr : StateVec r) :
    bellmanValue P hf hne ⟨S, Nat.lt_succ_self S⟩ M_curr =
      P.terminalCost M_curr + P.dualShift := by
  simp [bellmanValue, bellmanValueAux]

/-- Backward Bellman dynamic programming equation relating `bellmanValue` at $s$ and $s + 1$. -/
theorem bellmanValue_castSucc {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (s : Fin S) (M_curr : StateVec r) :
    bellmanValue P hf hne s.castSucc M_curr =
      (P.actionSet s).attach.inf' (Finset.attach_nonempty_iff.mpr (hne s))
        (bellmanStepValue P hf s (bellmanValue P hf hne s.succ) M_curr) := by
  have hk_le : (S - s.succ.val) + 1 ≤ S := by change (S - (s.val + 1)) + 1 ≤ S; omega
  have hs_eq : (⟨S - ((S - s.succ.val) + 1),
      Nat.sub_lt_of_pos_le (Nat.succ_pos _) hk_le⟩ : Fin S) = s := by
    ext; change S - ((S - (s.val + 1)) + 1) = s.val; omega
  have haux_eq : bellmanValueAux P hf hne (S - s.castSucc.val) (Nat.sub_le S s.castSucc.val) =
      bellmanValueAux P hf hne ((S - s.succ.val) + 1) hk_le := by
    congr 1; change S - s.val = (S - (s.val + 1)) + 1; omega
  rw [bellmanValue, haux_eq]
  change (P.actionSet _).attach.inf' (Finset.attach_nonempty_iff.mpr (hne _))
      (bellmanStepValue P hf _ (bellmanValueAux P hf hne (S - s.succ.val) _) M_curr) = _
  rw [hs_eq]
  rfl

/-- Existence of an action attaining `bellmanValue` at epoch $s$ and state $M_{\mathrm{curr}}$. -/
lemma exists_bellmanPolicy_spec {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (s : Fin S) (M_curr : StateVec r) :
    ∃ a : {a // a ∈ P.actionSet s},
      bellmanStepValue P hf s (bellmanValue P hf hne s.succ) M_curr a =
        bellmanValue P hf hne s.castSucc M_curr := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr (hne s))
    (bellmanStepValue P hf s (bellmanValue P hf hne s.succ) M_curr)
  exact ⟨a, (bellmanValue_castSucc P hf hne s M_curr ▸ ha).symm⟩

/-- Optimal Markov feedback policy selecting an action minimizing `bellmanStepValue` at each
epoch $s$ and state $M$. -/
noncomputable def bellmanPolicy {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (s : Fin S) (M_curr : StateVec r) : {a // a ∈ P.actionSet s} :=
  Classical.choose (exists_bellmanPolicy_spec P hf hne s M_curr)

/-- Evaluating `bellmanStepValue` at `bellmanPolicy` attains `bellmanValue` at $s$. -/
@[grind =]
theorem bellmanStepValue_bellmanPolicy {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (s : Fin S) (M_curr : StateVec r) :
    bellmanStepValue P hf s (bellmanValue P hf hne s.succ) M_curr
        (bellmanPolicy P hf hne s M_curr) =
      bellmanValue P hf hne s.castSucc M_curr :=
  Classical.choose_spec (exists_bellmanPolicy_spec P hf hne s M_curr)

/-- Every admissible action has `bellmanStepValue` at least `bellmanValue`. -/
theorem bellmanValue_le_bellmanStepValue {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (s : Fin S) (M_curr : StateVec r) (a : {a // a ∈ P.actionSet s}) :
    bellmanValue P hf hne s.castSucc M_curr ≤
      bellmanStepValue P hf s (bellmanValue P hf hne s.succ) M_curr a := by
  rw [bellmanValue_castSucc]
  exact Finset.inf'_le _ (Finset.mem_attach _ a)

/-- Forward state rollout helper under `bellmanPolicy`. -/
noncomputable def bellmanRolloutStateAux {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (M₀ : StateVec r) : ℕ → StateVec r
  | 0 => M₀
  | k + 1 =>
    if hk : k < S then
      let s : Fin S := ⟨k, hk⟩
      let M_curr := bellmanRolloutStateAux P hf hne M₀ k
      let a := bellmanPolicy P hf hne s M_curr
      TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
        (P.grid.tau s.succ - P.grid.tau s.castSucc) M_curr
    else
      bellmanRolloutStateAux P hf hne M₀ k

/-- Forward rollout of `bellmanPolicy` from initial state $M_0$, producing an optimal discrete
action sequence across all $S$ epochs. -/
noncomputable def bellmanRollout {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (M₀ : StateVec r) (s : Fin S) : {a // a ∈ P.actionSet s} :=
  bellmanPolicy P hf hne s (bellmanRolloutStateAux P hf hne M₀ s.val)

private noncomputable def tailObjective {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (M_curr : StateVec r) (x : ∀ s : Fin S, {a // a ∈ P.actionSet s}) :
    ∀ k : ℕ, k ≤ S → ℝ
  | 0, _ => P.terminalCost M_curr + P.dualShift
  | k + 1, hk =>
    let s : Fin S := ⟨S - (k + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos k) hk⟩
    bellmanStepValue P hf s
      (fun M_next ↦ tailObjective P hf M_next x k (Nat.le_of_succ_le hk)) M_curr (x s)

private lemma bellmanValueAux_le_tailObjective {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (x : ∀ s : Fin S, {a // a ∈ P.actionSet s}) :
    ∀ k : ℕ, ∀ hk : k ≤ S, ∀ M_curr : StateVec r,
      bellmanValueAux P hf hne k hk M_curr ≤ tailObjective P hf M_curr x k hk := by
  intro k
  induction k with
  | zero => intro _ _; exact le_rfl
  | succ m ih =>
    intro hk M_curr
    let s : Fin S := ⟨S - (m + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos m) hk⟩
    have hm : m ≤ S := Nat.le_of_succ_le hk
    have hstep : bellmanValueAux P hf hne (m + 1) hk M_curr ≤
        bellmanStepValue P hf s (bellmanValueAux P hf hne m hm) M_curr (x s) :=
      Finset.inf'_le _ (Finset.mem_attach _ (x s))
    refine hstep.trans ?_
    simp only [bellmanStepValue_apply, tailObjective]
    exact add_le_add_right (ih hm _) _

private lemma tailObjective_bellmanRollout {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (M₀ : StateVec r) :
    ∀ k : ℕ, ∀ hk : k ≤ S,
      tailObjective P hf (bellmanRolloutStateAux P hf hne M₀ (S - k))
        (bellmanRollout P hf hne M₀) k hk =
      bellmanValueAux P hf hne k hk (bellmanRolloutStateAux P hf hne M₀ (S - k)) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hk
    let s : Fin S := ⟨S - (m + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos m) hk⟩
    have hm : m ≤ S := Nat.le_of_succ_le hk
    have hsub_eq : S - m = (S - (m + 1)) + 1 := by omega
    have hstate_next : bellmanRolloutStateAux P hf hne M₀ (S - m) =
        TauCeti.flowOfLipschitz (P.field s (bellmanRollout P hf hne M₀ s).1)
          (hf s (bellmanRollout P hf hne M₀ s).1 (bellmanRollout P hf hne M₀ s).2)
          (P.grid.tau s.succ - P.grid.tau s.castSucc)
          (bellmanRolloutStateAux P hf hne M₀ (S - (m + 1))) := by
      rw [hsub_eq, bellmanRolloutStateAux]
      split_ifs with hlt
      · rfl
      · exact (hlt s.isLt).elim
    have hbell_eq : ∀ z, bellmanValueAux P hf hne m hm z = bellmanValue P hf hne s.succ z := by
      intro z; simp only [bellmanValue]; congr 1
      change m = S - ((S - (m + 1)) + 1); omega
    have hbell_eq_curr : bellmanValueAux P hf hne (m + 1) hk =
        bellmanValue P hf hne s.castSucc := by
      funext z; simp only [bellmanValue]; congr 1
      change m + 1 = S - (S - (m + 1)); omega
    have hstep_eq :
        tailObjective P hf (bellmanRolloutStateAux P hf hne M₀ (S - (m + 1)))
          (bellmanRollout P hf hne M₀) (m + 1) hk =
        bellmanStepValue P hf s (bellmanValue P hf hne s.succ)
          (bellmanRolloutStateAux P hf hne M₀ (S - (m + 1))) (bellmanRollout P hf hne M₀ s) := by
      change bellmanStepValue P hf s
        (fun M_next ↦ tailObjective P hf M_next (bellmanRollout P hf hne M₀) m hm)
        (bellmanRolloutStateAux P hf hne M₀ (S - (m + 1))) (bellmanRollout P hf hne M₀ s) = _
      simp only [bellmanStepValue_apply]
      rw [← hstate_next, ih hm, hbell_eq]
    rw [hstep_eq, bellmanRollout, bellmanStepValue_bellmanPolicy, ← hbell_eq_curr]

private lemma tailObjective_eq_pricingPlanObjective {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hrc : Continuous (Function.uncurry P.runningCost))
    (M₀ : StateVec r) (x : ∀ s : Fin S, {a // a ∈ P.actionSet s}) :
    tailObjective P hf M₀ x S le_rfl = pricingPlanObjective P hf M₀ x := by
  let x' : Fin S → Fin d → ℝ := fun s ↦ (x s).1
  let hfx : ∀ s : Fin S, LipschitzWith (L s) (P.field s (x' s)) :=
    fun s ↦ hf s (x s).1 (x s).2
  let M : ℝ → StateVec r := epochFlowTrajectory P.field hfx P.grid.tau M₀
  have hM_cont : ContinuousOn M (Set.Icc (P.grid.tau 0) (P.grid.tau ⟨S, Nat.lt_succ_self S⟩)) :=
    continuousOn_epochFlowTrajectory P.field hfx P.grid.mono M₀
  have hint_sub : ∀ {a b : ℝ}, P.grid.tau 0 ≤ a → a ≤ b →
      b ≤ P.grid.tau ⟨S, Nat.lt_succ_self S⟩ →
      IntervalIntegrable (fun t ↦ P.runningCost t (M t)) volume a b := fun ha hab hb ↦
    (hrc.comp_continuousOn
      (continuousOn_id.prodMk (hM_cont.mono (Set.Icc_subset_Icc ha hb)))).intervalIntegrable_of_Icc
      hab
  have hrec : ∀ k : ℕ, ∀ hk : k ≤ S,
      tailObjective P hf (M (P.grid.tau ⟨S - k, Nat.lt_succ_of_le (Nat.sub_le S k)⟩)) x k hk =
        (∫ t in P.grid.tau ⟨S - k, Nat.lt_succ_of_le (Nat.sub_le S k)⟩..
            P.grid.tau ⟨S, Nat.lt_succ_self S⟩, P.runningCost t (M t)) +
          P.terminalCost (M (P.grid.tau ⟨S, Nat.lt_succ_self S⟩)) +
          (∑ j ∈ Finset.Ico (S - k) S,
            if hj : j < S then P.actionCost ⟨j, hj⟩ (x ⟨j, hj⟩).1 +
              P.dualWeight ⟨j, hj⟩ (x ⟨j, hj⟩).1 else 0) +
          P.dualShift := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, tailObjective, intervalIntegral.integral_same, Finset.Ico_self,
        Finset.sum_empty, zero_add, add_zero]
    | succ m ih =>
      intro hk
      let s : Fin S := ⟨S - (m + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos m) hk⟩
      have hm : m ≤ S := Nat.le_of_succ_le hk
      have hsub_eq : S - m = (S - (m + 1)) + 1 := by omega
      have hs_cast : (⟨S - (m + 1), Nat.lt_succ_of_le (Nat.sub_le S (m + 1))⟩ : Fin (S + 1)) =
          s.castSucc := rfl
      have hs_succ : (⟨S - m, Nat.lt_succ_of_le (Nat.sub_le S m)⟩ : Fin (S + 1)) = s.succ := by
        ext; exact hsub_eq
      have hM_succ := epochFlowTrajectory_semigroup P.field hfx P.grid.mono M₀ s
      have hint_congr : (∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ,
          P.runningCost t (TauCeti.flowOfLipschitz (P.field s (x' s)) (hfx s)
            (t - P.grid.tau s.castSucc) (M (P.grid.tau s.castSucc)))) =
          ∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ, P.runningCost t (M t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (P.grid.tau_le_tau (Fin.castSucc_le_succ s))] at ht
        have hMt := epochFlowTrajectory_eq_flow_of_mem_Icc P.field hfx P.grid.mono M₀ s ht
        rw [← epochFlowTrajectory_at_grid P.field hfx P.grid.mono M₀ s.castSucc] at hMt
        dsimp only [M]
        rw [← hMt]
      have hs_le_S : s.succ ≤ ⟨S, Nat.lt_succ_self S⟩ :=
        Fin.mk_le_mk.mpr (Nat.le_of_lt_succ s.succ.isLt)
      have hIcc_step : (∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ,
          P.runningCost t (M t)) +
          (∫ t in P.grid.tau s.succ..P.grid.tau ⟨S, Nat.lt_succ_self S⟩,
          P.runningCost t (M t)) =
          ∫ t in P.grid.tau s.castSucc..P.grid.tau ⟨S, Nat.lt_succ_self S⟩,
          P.runningCost t (M t) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint_sub (P.grid.tau_le_tau (Fin.zero_le s.castSucc))
            (P.grid.tau_le_tau (Fin.castSucc_le_succ s)) (P.grid.tau_le_tau hs_le_S))
          (hint_sub (P.grid.tau_le_tau (Fin.zero_le s.succ))
            (P.grid.tau_le_tau hs_le_S) le_rfl)
      have hsum_split : (∑ j ∈ Finset.Ico (S - (m + 1)) S,
          if hj : j < S then P.actionCost ⟨j, hj⟩ (x ⟨j, hj⟩).1 +
            P.dualWeight ⟨j, hj⟩ (x ⟨j, hj⟩).1 else 0) =
          (P.actionCost s (x s).1 + P.dualWeight s (x s).1) +
          (∑ j ∈ Finset.Ico (S - m) S,
            if hj : j < S then P.actionCost ⟨j, hj⟩ (x ⟨j, hj⟩).1 +
              P.dualWeight ⟨j, hj⟩ (x ⟨j, hj⟩).1 else 0) := by
        have hlt_S : S - (m + 1) < S := Nat.sub_lt_of_pos_le (Nat.succ_pos m) hk
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt_S, ← hsub_eq]
        split_ifs
        · rfl
      change bellmanStepValue P hf s
        (fun M_next ↦ tailObjective P hf M_next x m hm) (M (P.grid.tau s.castSucc)) (x s) = _
      rw [bellmanStepValue_apply]
      change P.actionCost s (x s).1 + P.dualWeight s (x s).1 +
        (∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ,
          P.runningCost t (TauCeti.flowOfLipschitz (P.field s (x' s)) (hfx s)
            (t - P.grid.tau s.castSucc) (M (P.grid.tau s.castSucc)))) +
        tailObjective P hf (TauCeti.flowOfLipschitz (P.field s (x' s)) (hfx s)
          (P.grid.tau s.succ - P.grid.tau s.castSucc) (M (P.grid.tau s.castSucc))) x m hm = _
      rw [← hM_succ, hint_congr, ← hs_succ, ih hm, hs_succ, hs_cast, hsum_split]
      linarith [hIcc_step]
  have hS := hrec S le_rfl
  simp only [Nat.sub_self] at hS
  have hM0 : M (P.grid.tau ⟨0, Nat.lt_succ_of_le (Nat.zero_le S)⟩) = M₀ :=
    epochFlowTrajectory_zero P.field hfx P.grid.mono M₀
  have hsum_fin : (∑ j ∈ Finset.Ico 0 S,
      if hj : j < S then P.actionCost ⟨j, hj⟩ (x ⟨j, hj⟩).1 +
        P.dualWeight ⟨j, hj⟩ (x ⟨j, hj⟩).1 else 0) =
      ∑ s : Fin S, (P.actionCost s (x s).1 + P.dualWeight s (x s).1) := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with h
    · rfl
    · exact (h s.isLt).elim
  rw [hM0, hsum_fin] at hS
  rw [hS, pricingPlanObjective, trajectoryObjective_apply]
  rfl

/-- `bellmanRollout` achieves the exact Bellman value at epoch $0$. -/
theorem bellmanRollout_spec {r d S : ℕ} (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost)) (M₀ : StateVec r) :
    pricingPlanObjective P hf M₀ (bellmanRollout P hf hne M₀) =
      bellmanValue P hf hne 0 M₀ := by
  rw [← tailObjective_eq_pricingPlanObjective P hf hrc M₀]
  have hroll := tailObjective_bellmanRollout P hf hne M₀ S le_rfl
  simp only [Nat.sub_self, bellmanRolloutStateAux] at hroll
  exact hroll

/-- Every admissible discrete action sequence has objective at least `bellmanValue 0 M₀`. -/
theorem bellmanValue_zero_le {r d S : ℕ} (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost)) (M₀ : StateVec r)
    (x : ∀ s : Fin S, {a // a ∈ P.actionSet s}) :
    bellmanValue P hf hne 0 M₀ ≤ pricingPlanObjective P hf M₀ x := by
  rw [← tailObjective_eq_pricingPlanObjective P hf hrc M₀ x]
  exact bellmanValueAux_le_tailObjective P hf hne x S le_rfl M₀

/-- **Optimality of the Bellman rollout policy**: `bellmanRollout` is a global minimizer of
`pricingPlanObjective` over all discrete action sequences. -/
theorem bellmanRollout_isOptimal {r d S : ℕ} (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost)) (M₀ : StateVec r) :
    IsMinOn (pricingPlanObjective P hf M₀) Set.univ (bellmanRollout P hf hne M₀) := by
  intro x _
  rw [bellmanRollout_spec P hf hne hrc M₀]
  exact bellmanValue_zero_le P hf hne hrc M₀ x

/-- **Exact dynamic programming value identity**: `bellmanValue 0 M₀` equals the minimum of
`pricingPlanObjective` over all discrete action sequences. -/
theorem bellmanValue_zero_eq_min {r d S : ℕ} (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost)) (M₀ : StateVec r) :
    bellmanValue P hf hne 0 M₀ =
      Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr ⟨fun s ↦ ⟨(hne s).choose, (hne s).choose_spec⟩⟩)
        (pricingPlanObjective P hf M₀) := by
  have huniv : (Finset.univ : Finset (∀ s : Fin S, {a // a ∈ P.actionSet s})).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨fun s ↦ ⟨(hne s).choose, (hne s).choose_spec⟩⟩
  refine le_antisymm
    (Finset.le_inf' huniv _ fun x _ ↦ bellmanValue_zero_le P hf hne hrc M₀ x) ?_
  rw [← bellmanRollout_spec P hf hne hrc M₀]
  exact Finset.inf'_le _ (Finset.mem_univ _)

/-- Equivalent `sInf (Set.range ...)` formulation of `bellmanValue_zero_eq_min`. -/
theorem bellmanValue_zero_eq_sInf {r d S : ℕ} (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost)) (M₀ : StateVec r) :
    bellmanValue P hf hne 0 M₀ = sInf (Set.range (pricingPlanObjective P hf M₀)) := by
  have hne_pi : Nonempty (∀ s : Fin S, {a // a ∈ P.actionSet s}) :=
    ⟨fun s ↦ ⟨(hne s).choose, (hne s).choose_spec⟩⟩
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨x, rfl⟩; exact bellmanValue_zero_le P hf hne hrc M₀ x
  · rw [← bellmanRollout_spec P hf hne hrc M₀]
    exact csInf_le (Set.Finite.bddBelow (Set.finite_range _)) (Set.mem_range_self _)

/-! ### 4. Online $\ell_\infty$ State Clustering and Reachable State Sets -/

/-- A nonempty $\ell_\infty$-bounded state cluster storing sample count, coordinate sums,
coordinatewise minimum and maximum bounding box, and accumulated cost. -/
structure StateCluster (r : ℕ) where
  /-- Number of states assigned to this cluster. -/
  count : ℕ
  /-- Positivity of sample count. -/
  count_pos : 0 < count
  /-- Coordinatewise sum of assigned states. -/
  sumState : StateVec r
  /-- Coordinatewise minimum bounding-box corner. -/
  minState : StateVec r
  /-- Coordinatewise maximum bounding-box corner. -/
  maxState : StateVec r
  /-- Accumulated cost of points assigned to this cluster. -/
  totalCost : ℝ

/-- Extensionality for `StateCluster r`. -/
@[ext]
theorem StateCluster.ext {r : ℕ} {c₁ c₂ : StateCluster r}
    (hc : c₁.count = c₂.count) (hs : c₁.sumState = c₂.sumState)
    (hmin : c₁.minState = c₂.minState) (hmax : c₁.maxState = c₂.maxState)
    (ht : c₁.totalCost = c₂.totalCost) : c₁ = c₂ := by
  cases c₁; cases c₂; congr

/-- Empirical centroid `(c.count : ℝ)⁻¹ • c.sumState` of a `StateCluster r`. -/
@[expose] noncomputable def StateCluster.centroid {r : ℕ} (c : StateCluster r) : StateVec r :=
  (c.count : ℝ)⁻¹ • c.sumState

/-- Coordinate evaluation of `StateCluster.centroid`. -/
@[simp, grind =]
theorem StateCluster.centroid_apply {r : ℕ} (c : StateCluster r) (i : Fin r) :
    c.centroid i = (c.count : ℝ)⁻¹ * c.sumState i := rfl

/-- Worst-case $\ell_\infty$ distance from state $x$ to the bounding box corners
$[c.\mathrm{minState}, c.\mathrm{maxState}]$ of cluster $c$. -/
@[expose] noncomputable def clusterMargin {r : ℕ} (x : StateVec r) (c : StateCluster r) : ℝ :=
  max ‖x - c.minState‖ ‖x - c.maxState‖

/-- Evaluation of `clusterMargin`. -/
@[grind =]
theorem clusterMargin_apply {r : ℕ} (x : StateVec r) (c : StateCluster r) :
    clusterMargin x c = max ‖x - c.minState‖ ‖x - c.maxState‖ := rfl

/-- Singleton cluster initialized at state $x$ and cost $c_0$. -/
@[expose] def singletonStateCluster {r : ℕ} (x : StateVec r) (cost : ℝ) : StateCluster r where
  count := 1
  count_pos := Nat.one_pos
  sumState := x
  minState := x
  maxState := x
  totalCost := cost

/-- The centroid of a singleton cluster equals its initial state $x$. -/
@[simp, grind =]
theorem singletonStateCluster_centroid {r : ℕ} (x : StateVec r) (cost : ℝ) :
    (singletonStateCluster x cost).centroid = x := by
  simp [StateCluster.centroid, singletonStateCluster]

/-- Minimum bounding-box coordinate of `singletonStateCluster`. -/
@[simp, grind =] theorem singletonStateCluster_minState {r : ℕ} (x : StateVec r) (cost : ℝ) :
    (singletonStateCluster x cost).minState = x := rfl

/-- Maximum bounding-box coordinate of `singletonStateCluster`. -/
@[simp, grind =] theorem singletonStateCluster_maxState {r : ℕ} (x : StateVec r) (cost : ℝ) :
    (singletonStateCluster x cost).maxState = x := rfl

/-- Sample count of `singletonStateCluster`. -/
@[simp, grind =] theorem singletonStateCluster_count {r : ℕ} (x : StateVec r) (cost : ℝ) :
    (singletonStateCluster x cost).count = 1 := rfl

/-- Sum state of `singletonStateCluster`. -/
@[simp, grind =] theorem singletonStateCluster_sumState {r : ℕ} (x : StateVec r) (cost : ℝ) :
    (singletonStateCluster x cost).sumState = x := rfl

/-- Updating an existing cluster $c$ by absorbing state $x$ and cost $c_0$. -/
@[expose] noncomputable def updateStateCluster {r : ℕ} (c : StateCluster r)
    (x : StateVec r) (cost : ℝ) : StateCluster r where
  count := c.count + 1
  count_pos := Nat.succ_pos c.count
  sumState := c.sumState + x
  minState := WithLp.toLp ⊤ (fun i ↦ min (c.minState i) (x i))
  maxState := WithLp.toLp ⊤ (fun i ↦ max (c.maxState i) (x i))
  totalCost := c.totalCost + cost

/-- Coordinate evaluation of `updateStateCluster` minimum bounding box. -/
@[simp, grind =] theorem updateStateCluster_minState_apply {r : ℕ} (c : StateCluster r)
    (x : StateVec r) (cost : ℝ) (i : Fin r) :
    (updateStateCluster c x cost).minState i = min (c.minState i) (x i) := rfl

/-- Coordinate evaluation of `updateStateCluster` maximum bounding box. -/
@[simp, grind =] theorem updateStateCluster_maxState_apply {r : ℕ} (c : StateCluster r)
    (x : StateVec r) (cost : ℝ) (i : Fin r) :
    (updateStateCluster c x cost).maxState i = max (c.maxState i) (x i) := rfl

/-- Coordinate evaluation of `updateStateCluster` sum state. -/
@[simp, grind =] theorem updateStateCluster_sumState_apply {r : ℕ} (c : StateCluster r)
    (x : StateVec r) (cost : ℝ) (i : Fin r) :
    (updateStateCluster c x cost).sumState i = c.sumState i + x i := rfl

/-- Sample count of `updateStateCluster`. -/
@[simp, grind =] theorem updateStateCluster_count {r : ℕ} (c : StateCluster r) (x : StateVec r)
    (cost : ℝ) : (updateStateCluster c x cost).count = c.count + 1 := rfl

/-- Minimum `clusterMargin` over a nonempty list of clusters `c :: cs`. -/
noncomputable def minClusterMargin {r : ℕ} (x : StateVec r) :
    StateCluster r → List (StateCluster r) → ℝ
  | c, [] => clusterMargin x c
  | c, c' :: cs => min (clusterMargin x c) (minClusterMargin x c' cs)

private lemma exists_mem_eq_minClusterMargin {r : ℕ} (x : StateVec r) (c : StateCluster r)
    (cs : List (StateCluster r)) :
    ∃ y ∈ c :: cs, clusterMargin x y = minClusterMargin x c cs := by
  induction cs generalizing c with
  | nil => exact ⟨c, List.mem_singleton_self c, rfl⟩
  | cons c' cs ih =>
    rw [minClusterMargin]
    obtain ⟨y, hy_mem, hy_eq⟩ := ih c'
    rcases le_total (clusterMargin x c) (minClusterMargin x c' cs) with hle | hle
    · exact ⟨c, List.mem_cons_self, (min_eq_left hle).symm⟩
    · exact ⟨y, List.mem_cons_of_mem c hy_mem, hy_eq.trans (min_eq_right hle).symm⟩

/-- Updates the first cluster in a list whose `clusterMargin` is at most $m$. -/
noncomputable def insertIntoMinCluster {r : ℕ} (x : StateVec r) (cost m : ℝ) :
    List (StateCluster r) → List (StateCluster r)
  | [] => []
  | c :: cs => by
    classical
    exact if clusterMargin x c ≤ m then updateStateCluster c x cost :: cs
    else c :: insertIntoMinCluster x cost m cs

private lemma mem_insertIntoMinCluster_imp {r : ℕ} (x : StateVec r) (cost m : ℝ)
    (l : List (StateCluster r)) {y : StateCluster r}
    (hy : y ∈ insertIntoMinCluster x cost m l) :
    y ∈ l ∨ ∃ c ∈ l, clusterMargin x c ≤ m ∧ y = updateStateCluster c x cost := by
  classical
  induction l with
  | nil => cases hy
  | cons c cs ih =>
    rw [insertIntoMinCluster] at hy
    split_ifs at hy with hle
    · rcases List.mem_cons.mp hy with rfl | hcs
      · exact Or.inr ⟨c, List.mem_cons_self, hle, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem c hcs)
    · rcases List.mem_cons.mp hy with rfl | hcs
      · exact Or.inl List.mem_cons_self
      · rcases ih hcs with h1 | ⟨c₀, hc₀, hm₀, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem c h1)
        · exact Or.inr ⟨c₀, List.mem_cons_of_mem c hc₀, hm₀, rfl⟩

private lemma exists_mem_insertIntoMinCluster_of_mem {r : ℕ} (x : StateVec r) (cost m : ℝ)
    (l : List (StateCluster r)) {c₀ : StateCluster r} (hc₀ : c₀ ∈ l) :
    c₀ ∈ insertIntoMinCluster x cost m l ∨
      (clusterMargin x c₀ ≤ m ∧
        updateStateCluster c₀ x cost ∈ insertIntoMinCluster x cost m l) := by
  classical
  induction l with
  | nil => cases hc₀
  | cons c cs ih =>
    rw [insertIntoMinCluster]
    split_ifs with hle
    · rcases List.mem_cons.mp hc₀ with rfl | hcs
      · exact Or.inr ⟨hle, List.mem_cons_self⟩
      · exact Or.inl (List.mem_cons_of_mem _ hcs)
    · rcases List.mem_cons.mp hc₀ with rfl | hcs
      · exact Or.inl List.mem_cons_self
      · rcases ih hcs with h1 | ⟨hm₀, h2⟩
        · exact Or.inl (List.mem_cons_of_mem c h1)
        · exact Or.inr ⟨hm₀, List.mem_cons_of_mem c h2⟩

private lemma exists_updated_insertIntoMinCluster {r : ℕ} (x : StateVec r) (cost m : ℝ)
    (l : List (StateCluster r)) (hex : ∃ y ∈ l, clusterMargin x y ≤ m) :
    ∃ c ∈ l, updateStateCluster c x cost ∈ insertIntoMinCluster x cost m l := by
  classical
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons c cs ih =>
    rw [insertIntoMinCluster]
    split_ifs with hle
    · exact ⟨c, List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨y, hy_mem, hy_le⟩ := hex
      rcases List.mem_cons.mp hy_mem with rfl | hcs
      · exact (hle hy_le).elim
      · obtain ⟨w, hw_mem, hw_ins⟩ := ih ⟨y, hcs, hy_le⟩
        exact ⟨w, List.mem_cons_of_mem c hw_mem, List.mem_cons_of_mem c hw_ins⟩

/-- Online $\ell_\infty$ cluster assignment step: finds a cluster $c$ minimizing
$\max(\|x - c.\mathrm{minState}\|_\infty, \|x - c.\mathrm{maxState}\|_\infty)$; if this margin is
at most $\varepsilon$, updates $c$ with $(x, \mathrm{cost})$, otherwise appends a singleton
cluster. -/
@[expose] noncomputable def assignStateCluster {r : ℕ} (ε : ℝ) (clusters : List (StateCluster r))
    (x : StateVec r) (cost : ℝ) : List (StateCluster r) := by
  classical
  exact match clusters with
  | [] => [singletonStateCluster x cost]
  | c :: cs =>
    let m := minClusterMargin x c cs
    if m ≤ ε then insertIntoMinCluster x cost m (c :: cs)
    else (c :: cs) ++ [singletonStateCluster x cost]

/-- Assigning a point to an empty cluster list creates a singleton cluster list. -/
@[simp, grind =]
theorem assignStateCluster_nil {r : ℕ} (ε : ℝ) (x : StateVec r) (cost : ℝ) :
    assignStateCluster ε [] x cost = [singletonStateCluster x cost] := by
  classical
  rfl

/-- Every cluster present after `assignStateCluster` is either an existing cluster, an update of an
existing cluster with margin at most $\varepsilon$, or a newly created singleton cluster. -/
theorem mem_assignStateCluster_cases {r : ℕ} (ε : ℝ) (clusters : List (StateCluster r))
    (x : StateVec r) (cost : ℝ) {y : StateCluster r}
    (hy : y ∈ assignStateCluster ε clusters x cost) :
    y ∈ clusters ∨
      (∃ c ∈ clusters, clusterMargin x c ≤ ε ∧ y = updateStateCluster c x cost) ∨
      y = singletonStateCluster x cost := by
  classical
  cases clusters with
  | nil => rw [assignStateCluster_nil, List.mem_singleton] at hy; exact Or.inr (Or.inr hy)
  | cons c cs =>
    change y ∈ (if minClusterMargin x c cs ≤ ε then
      insertIntoMinCluster x cost (minClusterMargin x c cs) (c :: cs)
      else (c :: cs) ++ [singletonStateCluster x cost]) at hy
    split_ifs at hy with hm
    · rcases mem_insertIntoMinCluster_imp x cost (minClusterMargin x c cs) (c :: cs) hy with
        h1 | ⟨c₀, hc₀, hm₀, rfl⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨c₀, hc₀, hm₀.trans hm, rfl⟩)
    · rcases List.mem_append.mp hy with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr (List.mem_singleton.mp h2))

/-- Every existing cluster $c \in \mathrm{clusters}$ either persists unchanged or is updated to
`updateStateCluster c x cost` after `assignStateCluster`. -/
theorem exists_mem_assignStateCluster_of_mem {r : ℕ} (ε : ℝ) (clusters : List (StateCluster r))
    (x : StateVec r) (cost : ℝ) {c : StateCluster r} (hc : c ∈ clusters) :
    c ∈ assignStateCluster ε clusters x cost ∨
      updateStateCluster c x cost ∈ assignStateCluster ε clusters x cost := by
  classical
  cases clusters with
  | nil => cases hc
  | cons c₀ cs =>
    change (c ∈ if minClusterMargin x c₀ cs ≤ ε then
      insertIntoMinCluster x cost (minClusterMargin x c₀ cs) (c₀ :: cs)
      else (c₀ :: cs) ++ [singletonStateCluster x cost]) ∨
      (updateStateCluster c x cost ∈ if minClusterMargin x c₀ cs ≤ ε then
      insertIntoMinCluster x cost (minClusterMargin x c₀ cs) (c₀ :: cs)
      else (c₀ :: cs) ++ [singletonStateCluster x cost])
    split_ifs with hm
    · rcases exists_mem_insertIntoMinCluster_of_mem x cost (minClusterMargin x c₀ cs)
        (c₀ :: cs) hc with h1 | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · exact Or.inl (List.mem_append_left _ hc)

/-- After `assignStateCluster`, the newly inserted state $x$ is represented either by an updated
existing cluster or by a newly appended singleton cluster. -/
theorem exists_new_cluster_mem_assignStateCluster {r : ℕ} (ε : ℝ)
    (clusters : List (StateCluster r)) (x : StateVec r) (cost : ℝ) :
    singletonStateCluster x cost ∈ assignStateCluster ε clusters x cost ∨
      ∃ c ∈ clusters,
        updateStateCluster c x cost ∈ assignStateCluster ε clusters x cost := by
  classical
  cases clusters with
  | nil => rw [assignStateCluster_nil]; exact Or.inl List.mem_cons_self
  | cons c₀ cs =>
    change (singletonStateCluster x cost ∈ if minClusterMargin x c₀ cs ≤ ε then
      insertIntoMinCluster x cost (minClusterMargin x c₀ cs) (c₀ :: cs)
      else (c₀ :: cs) ++ [singletonStateCluster x cost]) ∨
      (∃ c ∈ c₀ :: cs, updateStateCluster c x cost ∈ if minClusterMargin x c₀ cs ≤ ε then
      insertIntoMinCluster x cost (minClusterMargin x c₀ cs) (c₀ :: cs)
      else (c₀ :: cs) ++ [singletonStateCluster x cost])
    split_ifs with hm
    · obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_eq_minClusterMargin x c₀ cs
      exact Or.inr (exists_updated_insertIntoMinCluster x cost (minClusterMargin x c₀ cs)
        (c₀ :: cs) ⟨y, hy_mem, hy_eq.le⟩)
    · exact Or.inl (List.mem_append_right _ List.mem_cons_self)

/-- Sequential online $\ell_\infty$ clustering of a list of `(state, cost)` pairs. -/
@[expose] noncomputable def clusterStateList {r : ℕ} (ε : ℝ) (pts : List (StateVec r × ℝ)) :
    List (StateCluster r) :=
  pts.foldl (fun clusters p ↦ assignStateCluster ε clusters p.1 p.2) []

/-- Definitional unfolding of `clusterStateList`. -/
theorem clusterStateList_def {r : ℕ} (ε : ℝ) (pts : List (StateVec r × ℝ)) :
    clusterStateList ε pts =
      pts.foldl (fun clusters p ↦ assignStateCluster ε clusters p.1 p.2) [] := rfl

/-- Clustering an empty list yields `[]`. -/
@[simp, grind =]
theorem clusterStateList_nil {r : ℕ} (ε : ℝ) :
    clusterStateList ε ([] : List (StateVec r × ℝ)) = [] := rfl

/-- Recursive helper defining exact reachable state sets $\mathcal{N}_k^*$. -/
@[expose] noncomputable def exactReachableStatesAux {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (M₀ : StateVec r) : ℕ → Set (StateVec r)
  | 0 => {M₀}
  | k + 1 =>
    if hk : k < S then
      let s : Fin S := ⟨k, hk⟩
      {M' | ∃ M ∈ exactReachableStatesAux P hf M₀ k,
        ∃ a : {a // a ∈ P.actionSet s},
          M' = TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
            (P.grid.tau s.succ - P.grid.tau s.castSucc) M}
    else exactReachableStatesAux P hf M₀ k

/-- Exact reachable state set $\mathcal{N}_s^*$ at epoch $s : \mathrm{Fin}\,(S + 1)$. -/
@[expose] noncomputable def exactReachableStates {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (M₀ : StateVec r) (s : Fin (S + 1)) : Set (StateVec r) :=
  exactReachableStatesAux P hf M₀ s.val

/-- At epoch $0$, `exactReachableStates` is the singleton $\{M_0\}$. -/
@[simp, grind =]
theorem exactReachableStates_zero {r d S : ℕ} (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (M₀ : StateVec r) : exactReachableStates P hf M₀ 0 = {M₀} := rfl

/-- Membership characterization for `exactReachableStates` at epoch $s + 1$. -/
theorem mem_exactReachableStates_succ {r d S : ℕ} (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (M₀ : StateVec r) (s : Fin S) (M' : StateVec r) :
    M' ∈ exactReachableStates P hf M₀ s.succ ↔
      ∃ M ∈ exactReachableStates P hf M₀ s.castSucc,
        ∃ a : {a // a ∈ P.actionSet s},
          M' = TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
            (P.grid.tau s.succ - P.grid.tau s.castSucc) M := by
  change M' ∈ exactReachableStatesAux P hf M₀ (s.val + 1) ↔ _
  rw [exactReachableStatesAux]
  split_ifs with h
  · rfl
  · exact (h s.isLt).elim

/-- Every discrete action sequence produces an `epochFlowState` in `exactReachableStates`. -/
theorem epochFlowState_mem_exactReachableStates {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (M₀ : StateVec r) (x : ∀ s : Fin S, {a // a ∈ P.actionSet s}) (s : Fin (S + 1)) :
    epochFlowState P.field (fun j ↦ hf j (x j).1 (x j).2) P.grid.tau M₀ s ∈
      exactReachableStates P hf M₀ s := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, ∃ hk : k ≤ S, s = ⟨k, Nat.lt_succ_of_le hk⟩ :=
    ⟨s.val, Nat.le_of_lt_succ s.isLt, Fin.ext rfl⟩
  induction k with
  | zero =>
    change epochFlowState P.field (fun j ↦ hf j (x j).1 (x j).2) P.grid.tau M₀ 0 ∈
      exactReachableStates P hf M₀ 0
    rw [epochFlowState_zero, exactReachableStates_zero]
    exact Set.mem_singleton M₀
  | succ m ih =>
    let j : Fin S := ⟨m, hk⟩
    change epochFlowState P.field (fun i ↦ hf i (x i).1 (x i).2) P.grid.tau M₀ j.succ ∈
      exactReachableStates P hf M₀ j.succ
    rw [epochFlowState_succ, mem_exactReachableStates_succ]
    exact ⟨_, ih (Nat.le_of_succ_le hk), x j, rfl⟩

/-- Single-epoch action transition map on `StateVec r`. -/
@[expose] noncomputable def flowStepAction {r d : ℕ} (A : Finset (Fin d → ℝ))
    (f : (Fin d → ℝ) → StateVec r → StateVec r) {K : ℝ≥0}
    (hf : ∀ a ∈ A, LipschitzWith K (f a)) (dt : ℝ) (M : StateVec r)
    (a : {a // a ∈ A}) : StateVec r :=
  TauCeti.flowOfLipschitz (f a.1) (hf a.1 a.2) dt M

/-- Single-epoch propagation of cluster centroids across admissible actions. -/
noncomputable def stepClusteredStates {r d : ℕ} (A : Finset (Fin d → ℝ))
    (f : (Fin d → ℝ) → StateVec r → StateVec r) {K : ℝ≥0}
    (hf : ∀ a ∈ A, LipschitzWith K (f a)) (dt : ℝ) (clusters : List (StateCluster r)) :
    List (StateVec r) :=
  (clusters.map StateCluster.centroid).flatMap fun M ↦
    A.attach.toList.map (flowStepAction A f hf dt M)

/-- Recursive helper defining clustered reachable state lists $\mathcal{N}_k$. -/
@[expose] noncomputable def clusteredReachableStatesAux {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (ε : ℝ) (M₀ : StateVec r) : ℕ → List (StateVec r)
  | 0 => [M₀]
  | k + 1 =>
    if hk : k < S then
      let s : Fin S := ⟨k, hk⟩
      let clusters := clusterStateList ε
        ((clusteredReachableStatesAux P hf ε M₀ k).map (fun M ↦ (M, (0 : ℝ))))
      stepClusteredStates (P.actionSet s) (P.field s) (hf s)
        (P.grid.tau s.succ - P.grid.tau s.castSucc) clusters
    else clusteredReachableStatesAux P hf ε M₀ k

/-- Clustered reachable state list $\mathcal{N}_s$ at epoch $s : \mathrm{Fin}\,(S + 1)$, defined by
$\mathcal{N}_0 = [M_0]$ and obtaining $\mathcal{N}_{k+1}$ by clustering $\mathcal{N}_k$ via
`clusterStateList` and propagating cluster centroids across epoch $k$. -/
@[expose] noncomputable def clusteredReachableStates {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (ε : ℝ) (M₀ : StateVec r) (s : Fin (S + 1)) : List (StateVec r) :=
  clusteredReachableStatesAux P hf ε M₀ s.val

/-- At epoch $0$, `clusteredReachableStates` is `[M₀]`. -/
@[simp, grind =]
theorem clusteredReachableStates_zero {r d S : ℕ} (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (ε : ℝ) (M₀ : StateVec r) : clusteredReachableStates P hf ε M₀ 0 = [M₀] := rfl

/-- Membership characterization for `clusteredReachableStates` at epoch $s + 1$. -/
theorem mem_clusteredReachableStates_succ {r d S : ℕ} (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (ε : ℝ) (M₀ : StateVec r) (s : Fin S) (M' : StateVec r) :
    M' ∈ clusteredReachableStates P hf ε M₀ s.succ ↔
      ∃ c ∈ clusterStateList ε
          ((clusteredReachableStates P hf ε M₀ s.castSucc).map (fun M ↦ (M, (0 : ℝ)))),
        ∃ a : {a // a ∈ P.actionSet s},
          M' = TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
            (P.grid.tau s.succ - P.grid.tau s.castSucc) c.centroid := by
  change M' ∈ clusteredReachableStatesAux P hf ε M₀ (s.val + 1) ↔ _
  rw [clusteredReachableStatesAux]
  split_ifs with h
  · simp only [stepClusteredStates, flowStepAction, List.mem_flatMap, List.mem_map,
      Finset.mem_toList, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨M, ⟨c, hc, rfl⟩, a, rfl⟩; exact ⟨c, hc, a, rfl⟩
    · rintro ⟨c, hc, a, rfl⟩; exact ⟨c.centroid, ⟨c, hc, rfl⟩, a, rfl⟩
  · exact (h s.isLt).elim

end PaperLib.StateClusteringDP
