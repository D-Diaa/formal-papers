module

public import PaperLib.Optimization.Control.ContractionIQC.SignalSpace

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contracting Nonlinear State-Space Systems, Incremental IQCs, and Robust Invertibility

Discrete-time nonlinear state-space systems $x_{t+1} = f(x_t, u_t)$, $y_t = h(x_t, u_t)$ on
finite-dimensional Euclidean spaces (`stateSeq`, `outputSeq`, `invStateTransition`), contraction
(`IsContractingStateSpace`), incremental IQCs ($\delta\mathrm{IQC}$, `HasDeltaIQC`,
`IsStateSpaceLipschitz`, `IsStateSpaceInvLipschitz`, `IsStateSpaceStronglyIODissipative`),
robust invertibility (`IsRobustlyInvertible`, `isRobustlyInvertible_of_contracting_lipschitz`,
`exists_inv_of_step_lipschitz`), orthogonal block cascades (`appendVec`, `fstVec`, `sndVec`,
`cascadeTransition`, `cascadeReadout`, `cascadeInvReadout`, `isRobustlyInvertible_cascade`),
incremental Lyapunov dissipation certificates (`dissipativeStateSpace_contracting`,
`dissipativeStateSpace_isStateSpaceStronglyIODissipative`, `dissipativeStateSpace_exists_inv`,
`isRobustlyInvertible_of_dissipative`), steady states (`existsUnique_fixedPoint_of_contracting`),
and small-gain feedback interconnections (`feedbackTransition`, `feedbackSmallGain_wellPosed`,
`feedbackSmallGain_contracting`), all proved `sorry`-free under standard Lean axioms in
`namespace PaperLib.Optimization`.

## References

- W. Lohmiller and J.-J. E. Slotine, "On contraction analysis for non-linear systems,"
  *Automatica* 34(6):683–696, 1998.
- J. C. Willems, "Dissipative dynamical systems part I: General theory," *Arch. Ration. Mech. Anal.*
  45:321–351, 1972.
- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral
  quadratic constraints," *SIAM J. Optim.* 26(1):57–95, 2016 (`arXiv:1408.3595v4`).
- M. Revay, R. Wang, and I. R. Manchester, "Recurrent equilibrium networks: Flexible dynamic models
  with guaranteed stability and robustness," *IEEE Trans. Autom. Control* 69(5):2855–2870, 2024
  (`arXiv:2104.05942v3`).
- M. Vidyasagar, *Nonlinear Systems Analysis*, 2nd ed., SIAM, 2002.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Discrete-Time Nonlinear State-Space Rollouts and Inverse Transitions -/

section Rollout

section
variable {n m p : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))

/-- Discrete-time nonlinear state trajectory `x_{t+1} = f x_t (u t)` initialized at `x₀`. -/
def stateSeq (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) := Nat.rec x₀ (fun t x ↦ f x (u t))

/-- Definitional unfolding of `PaperLib.Optimization.stateSeq`. -/
theorem stateSeq_def (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    stateSeq f x₀ u = Nat.rec x₀ (fun t x ↦ f x (u t)) := by rfl

/-- Initial state of `PaperLib.Optimization.stateSeq` at time `0`. -/
@[simp, grind =]
theorem stateSeq_zero (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    stateSeq f x₀ u 0 = x₀ := by rfl

/-- One-step state transition of `PaperLib.Optimization.stateSeq`. -/
@[simp, grind =]
theorem stateSeq_succ (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    stateSeq f x₀ u (t + 1) = f (stateSeq f x₀ u t) (u t) := by rfl

/-- Discrete-time nonlinear output trajectory `y_t = h x_t (u t)`. -/
def outputSeq (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    EuclideanSpace ℝ (Fin p) := h (stateSeq f x₀ u t) (u t)

/-- Definitional unfolding of `PaperLib.Optimization.outputSeq`. -/
theorem outputSeq_def (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    outputSeq f h x₀ u = fun t ↦ h (stateSeq f x₀ u t) (u t) := by rfl

/-- Pointwise evaluation of `PaperLib.Optimization.outputSeq`. -/
@[simp, grind =]
theorem outputSeq_apply (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (t : ℕ) : outputSeq f h x₀ u t = h (stateSeq f x₀ u t) (u t) := by rfl

/-- Prefix congruence for `PaperLib.Optimization.stateSeq`: agreement of inputs on `s < t`
implies equality of states at time `t`. -/
theorem stateSeq_congr (x₀ : EuclideanSpace ℝ (Fin n))
    {u u' : ℕ → EuclideanSpace ℝ (Fin m)} {t : ℕ} (hu : ∀ s < t, u' s = u s) :
    stateSeq f x₀ u' t = stateSeq f x₀ u t := by
  induction t with | zero => rfl | succ k ih =>
    rw [stateSeq_succ, stateSeq_succ, ih (fun s hs ↦ hu s (Nat.lt_succ_of_lt hs)),
      hu k (Nat.lt_succ_self k)]

/-- Prefix congruence for `PaperLib.Optimization.outputSeq`: agreement of inputs on `s ≤ t`
implies equality of outputs at time `t`. -/
theorem outputSeq_congr (x₀ : EuclideanSpace ℝ (Fin n))
    {u u' : ℕ → EuclideanSpace ℝ (Fin m)} {t : ℕ} (hu : ∀ s ≤ t, u' s = u s) :
    outputSeq f h x₀ u' t = outputSeq f h x₀ u t := by
  rw [outputSeq_apply, outputSeq_apply,
    stateSeq_congr f x₀ (fun s hs ↦ hu s (Nat.le_of_lt hs)), hu t le_rfl]

/-- For every initial state `x₀`, `PaperLib.Optimization.outputSeq f h x₀` is causal from
$\ell^m$ to $\ell^p$. -/
theorem isCausalOperator_outputSeq (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsCausalOperator (outputSeq f h x₀) :=
  fun _ _ _ hu _ ht ↦ outputSeq_congr f h x₀ (fun s hs ↦ hu s (hs.trans ht))

/-- Time-shift (semigroup) property of `PaperLib.Optimization.stateSeq`. -/
theorem stateSeq_add (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (t₁ t₂ : ℕ) :
    stateSeq f x₀ u (t₁ + t₂) = stateSeq f (stateSeq f x₀ u t₁) (fun k ↦ u (t₁ + k)) t₂ := by
  induction t₂ with | zero => rfl | succ k ih =>
    rw [← Nat.add_assoc, stateSeq_succ, stateSeq_succ, ih]

/-- Time-shift property of `PaperLib.Optimization.outputSeq`. -/
theorem outputSeq_add (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (t₁ t₂ : ℕ) :
    outputSeq f h x₀ u (t₁ + t₂) =
      outputSeq f h (stateSeq f x₀ u t₁) (fun k ↦ u (t₁ + k)) t₂ := by
  rw [outputSeq_apply, outputSeq_apply, stateSeq_add]

end

section
variable {n m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (h hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))

/-- Inverse state transition `f x (hInv x y)` driven by desired output `y` and inverse readout
map `hInv`. -/
def invStateTransition (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) := f x (hInv x y)

/-- Definitional unfolding of `PaperLib.Optimization.invStateTransition`. -/
theorem invStateTransition_def : invStateTransition f hInv = fun x y ↦ f x (hInv x y) := by rfl

/-- Pointwise evaluation of `PaperLib.Optimization.invStateTransition`. -/
@[simp, grind =]
theorem invStateTransition_apply (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    invStateTransition f hInv x y = f x (hInv x y) := by rfl

/-- Exact state recovery when feeding the forward output trajectory into `invStateTransition`. -/
theorem stateSeq_invStateTransition_outputSeq (hLeft : ∀ x u, hInv x (h x u) = u)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    stateSeq (invStateTransition f hInv) x₀ (outputSeq f h x₀ u) t = stateSeq f x₀ u t := by
  induction t with | zero => rfl | succ k ih =>
    rw [stateSeq_succ, stateSeq_succ, invStateTransition_apply, ih, outputSeq_apply, hLeft]

/-- Exact input recovery: the inverse state-space system is a left inverse of the forward
state-space system from any matching initial state `x₀`. -/
theorem outputSeq_invStateTransition_cancel (hLeft : ∀ x u, hInv x (h x u) = u)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    outputSeq (invStateTransition f hInv) hInv x₀ (outputSeq f h x₀ u) = u := by
  funext t; rw [outputSeq_apply, stateSeq_invStateTransition_outputSeq f h hInv hLeft x₀ u t,
    outputSeq_apply, hLeft]

/-- State trajectory matching when driving the forward system by the inverse rollout output. -/
theorem stateSeq_outputSeq_invStateTransition
    (x₀ : EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    stateSeq f x₀ (outputSeq (invStateTransition f hInv) hInv x₀ y) t =
      stateSeq (invStateTransition f hInv) x₀ y t := by
  induction t with | zero => rfl | succ k ih =>
    rw [stateSeq_succ, stateSeq_succ, invStateTransition_apply, ih, outputSeq_apply]

/-- Exact output recovery: the inverse state-space system is a right inverse of the forward
state-space system from any matching initial state `x₀`. -/
theorem outputSeq_cancel_invStateTransition (hRight : ∀ x y, h x (hInv x y) = y)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) :
    outputSeq f h x₀ (outputSeq (invStateTransition f hInv) hInv x₀ y) = y := by
  funext t; rw [outputSeq_apply, stateSeq_outputSeq_invStateTransition f hInv x₀ y t,
    outputSeq_apply, hRight]

end

end Rollout

/-! ### 2. Contraction, Incremental IQCs, and Robust Invertibility -/

section ContractionDeltaIQC

variable {n m p : ℕ}

/-- A discrete-time state transition map `f` is *$(\kappa, \alpha)$-contracting*
($\kappa \ge 1$, $0 \le \alpha < 1$) if trajectories driven by any common input `u` satisfy
$\|x_t(b, u) - x_t(a, u)\| \le \kappa \alpha^t \|b - a\|$ for all $a, b \in \mathbb{R}^n$ and
$t \in \mathbb{N}$. -/
@[expose] def IsContractingStateSpace
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (κ α : ℝ) : Prop :=
  1 ≤ κ ∧ 0 ≤ α ∧ α < 1 ∧
    ∀ a b u t, ‖stateSeq f b u t - stateSeq f a u t‖ ≤ κ * α ^ t * ‖b - a‖

/-- Characterization of `PaperLib.Optimization.IsContractingStateSpace`. -/
@[grind =]
theorem isContractingStateSpace_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {κ α : ℝ} : IsContractingStateSpace f κ α ↔ 1 ≤ κ ∧ 0 ≤ α ∧ α < 1 ∧
      ∀ a b u t, ‖stateSeq f b u t - stateSeq f a u t‖ ≤ κ * α ^ t * ‖b - a‖ := Iff.rfl

/-- A state-space system `(f, h)` satisfies an *incremental integral quadratic constraint*
($\delta\mathrm{IQC}$) with supply rate $s(\Delta u, \Delta y)$ if there exists a nonnegative
initial-state penalty $\kappa(a, b) \ge 0$ with $\kappa(a, a) = 0$ such that
$\sum_{t=0}^T s(u'_t - u_t, y'_t - y_t) \ge -\kappa(a, b)$ for all $a, b, u, u', T$. -/
@[expose] def HasDeltaIQC
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) → ℝ) : Prop :=
  ∃ κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
    (∀ a b, 0 ≤ κ a b) ∧ (∀ a, κ a a = 0) ∧ ∀ a b u u' T,
      (∑ t ∈ Finset.range (T + 1),
        s (u' t - u t) (outputSeq f h b u' t - outputSeq f h a u t)) ≥ -κ a b

/-- Characterization of `PaperLib.Optimization.HasDeltaIQC`. -/
@[grind =]
theorem hasDeltaIQC_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
    {s : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) → ℝ} :
    HasDeltaIQC f h s ↔ ∃ κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ a b, 0 ≤ κ a b) ∧ (∀ a, κ a a = 0) ∧ ∀ a b u u' T,
        (∑ t ∈ Finset.range (T + 1),
          s (u' t - u t) (outputSeq f h b u' t - outputSeq f h a u t)) ≥ -κ a b := Iff.rfl

/-- A state-space system `(f, h)` is *$\nu$-state-space Lipschitz* ($\nu > 0$) if it satisfies the
$\delta\mathrm{IQC}$ with supply rate
$s(\Delta u, \Delta y) = \nu^2 \|\Delta u\|^2 - \|\Delta y\|^2$. -/
@[expose] def IsStateSpaceLipschitz
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (ν : ℝ) :
    Prop :=
  0 < ν ∧ HasDeltaIQC f h (fun du dy ↦ ν ^ 2 * ‖du‖ ^ 2 - ‖dy‖ ^ 2)

/-- Characterization of `PaperLib.Optimization.IsStateSpaceLipschitz`. -/
@[grind =]
theorem isStateSpaceLipschitz_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)} {ν : ℝ} :
    IsStateSpaceLipschitz f h ν ↔
      0 < ν ∧ HasDeltaIQC f h (fun du dy ↦ ν ^ 2 * ‖du‖ ^ 2 - ‖dy‖ ^ 2) := Iff.rfl

/-- A state-space system `(f, h)` is *$\mu$-state-space inverse Lipschitz* ($\mu > 0$) if it
satisfies the $\delta\mathrm{IQC}$ with supply rate
$s(\Delta u, \Delta y) = \|\Delta y\|^2 - \mu^2 \|\Delta u\|^2$. -/
@[expose] def IsStateSpaceInvLipschitz
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) (μ : ℝ) :
    Prop :=
  0 < μ ∧ HasDeltaIQC f h (fun du dy ↦ ‖dy‖ ^ 2 - μ ^ 2 * ‖du‖ ^ 2)

/-- Characterization of `PaperLib.Optimization.IsStateSpaceInvLipschitz`. -/
@[grind =]
theorem isStateSpaceInvLipschitz_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)} {μ : ℝ} :
    IsStateSpaceInvLipschitz f h μ ↔
      0 < μ ∧ HasDeltaIQC f h (fun du dy ↦ ‖dy‖ ^ 2 - μ ^ 2 * ‖du‖ ^ 2) := Iff.rfl

/-- A square state-space system `(f, h)` is *$(\sigma, \eta)$-state-space strongly I/O
dissipative* ($\sigma > 0$, $\eta > 0$, $\sigma \eta \le 1$) if it satisfies the
$\delta\mathrm{IQC}$ with supply rate
$s(\Delta u, \Delta y) = 2 \langle \Delta y, \Delta u \rangle - \sigma \|\Delta u\|^2 -
\eta \|\Delta y\|^2$. -/
@[expose] def IsStateSpaceStronglyIODissipative
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ η : ℝ) : Prop :=
  0 < σ ∧ 0 < η ∧ σ * η ≤ 1 ∧
    HasDeltaIQC f h (fun du dy ↦ 2 * ⟪dy, du⟫_ℝ - σ * ‖du‖ ^ 2 - η * ‖dy‖ ^ 2)

/-- Characterization of `PaperLib.Optimization.IsStateSpaceStronglyIODissipative`. -/
@[grind =]
theorem isStateSpaceStronglyIODissipative_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ η : ℝ} :
    IsStateSpaceStronglyIODissipative f h σ η ↔
      0 < σ ∧ 0 < η ∧ σ * η ≤ 1 ∧
        HasDeltaIQC f h (fun du dy ↦ 2 * ⟪dy, du⟫_ℝ - σ * ‖du‖ ^ 2 - η * ‖dy‖ ^ 2) := Iff.rfl

section
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}

/-- From any common initial state `a`, a $\nu$-state-space Lipschitz system induces a
$\nu$-truncated Lipschitz signal operator from $\ell^m$ to $\ell^p$. -/
theorem IsStateSpaceLipschitz.isTruncLipschitz
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
    {ν : ℝ} (hLip : IsStateSpaceLipschitz f h ν) (a : EuclideanSpace ℝ (Fin n)) :
    IsTruncLipschitz (outputSeq f h a) ν := by
  refine ⟨hLip.1, fun u u' T ↦ ?_⟩
  obtain ⟨κ, _, hκ0, hiqc⟩ := hLip.2; have hsum := hiqc a a u u' T
  rw [hκ0 a, neg_zero, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [← Real.sqrt_sq (mul_nonneg hLip.1.le (truncNorm_nonneg _ _))]
  exact Real.le_sqrt_of_sq_le (by
    rw [sq_truncNorm, mul_pow, sq_truncNorm]; simp only [Pi.sub_apply]; linarith)

/-- From any common initial state `a`, a $\mu$-state-space inverse-Lipschitz system induces a
$\mu$-truncated inverse-Lipschitz signal operator from $\ell^m$ to $\ell^p$. -/
theorem IsStateSpaceInvLipschitz.isTruncInvLipschitz
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
    {μ : ℝ} (hInvLip : IsStateSpaceInvLipschitz f h μ) (a : EuclideanSpace ℝ (Fin n)) :
    IsTruncInvLipschitz (outputSeq f h a) μ := by
  refine ⟨hInvLip.1, fun u u' T ↦ ?_⟩
  obtain ⟨κ, _, hκ0, hiqc⟩ := hInvLip.2; have hsum := hiqc a a u u' T
  rw [hκ0 a, neg_zero, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hsq : (μ * truncNorm (u' - u) T) ^ 2 ≤
      truncNorm (outputSeq f h a u' - outputSeq f h a u) T ^ 2 := by
    rw [mul_pow, sq_truncNorm, sq_truncNorm]; simp only [Pi.sub_apply]; linarith
  simpa only [Real.sqrt_sq (mul_nonneg hInvLip.1.le (truncNorm_nonneg _ _)),
    Real.sqrt_sq (truncNorm_nonneg _ _)] using Real.sqrt_le_sqrt hsq

/-- From any common initial state `a`, a state-space system that is both $\nu$-Lipschitz and
$\mu$-inverse Lipschitz ($\mu \le \nu$) induces a $(\mu, \nu)$-truncated bi-Lipschitz signal
operator from $\ell^m$ to $\ell^p$. -/
theorem IsStateSpaceLipschitz.isTruncBiLipschitz
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
    {ν μ : ℝ} (hLip : IsStateSpaceLipschitz f h ν) (hInvLip : IsStateSpaceInvLipschitz f h μ)
    (hμν : μ ≤ ν) (a : EuclideanSpace ℝ (Fin n)) : IsTruncBiLipschitz (outputSeq f h a) μ ν :=
  ⟨hInvLip.1, hμν, hLip.isTruncLipschitz a, hInvLip.isTruncInvLipschitz a⟩

/-- From any common initial state `a`, a $(\sigma, \eta)$-state-space strongly I/O dissipative
system induces a $(\sigma, \eta)$-strongly I/O monotone signal operator on $\ell^m$. -/
theorem IsStateSpaceStronglyIODissipative.isStronglyIOMonotone
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ η : ℝ} (hDiss : IsStateSpaceStronglyIODissipative f h σ η)
    (a : EuclideanSpace ℝ (Fin n)) : IsStronglyIOMonotone (outputSeq f h a) σ η := by
  refine ⟨hDiss.1, hDiss.2.1, hDiss.2.2.1, fun u u' T ↦ ?_⟩
  obtain ⟨κ, _, hκ0, hiqc⟩ := hDiss.2.2.2
  have hsum := hiqc a a u u' T; rw [hκ0 a, neg_zero] at hsum
  have hexp : (∑ t ∈ Finset.range (T + 1),
      (2 * ⟪outputSeq f h a u' t - outputSeq f h a u t, u' t - u t⟫_ℝ - σ * ‖u' t - u t‖ ^ 2 -
        η * ‖outputSeq f h a u' t - outputSeq f h a u t‖ ^ 2)) =
      2 * truncInner (outputSeq f h a u' - outputSeq f h a u) (u' - u) T -
        σ * truncNorm (u' - u) T ^ 2 -
        η * truncNorm (outputSeq f h a u' - outputSeq f h a u) T ^ 2 := by
    rw [truncInner_def, sq_truncNorm, sq_truncNorm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]
  linarith

private lemma geom_sum_le_one_div_one_sub {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (T : ℕ) :
    (∑ t ∈ Finset.range (T + 1), r ^ t) ≤ 1 / (1 - r) := by
  rw [le_div_iff₀' (sub_pos.mpr hr₁), Finset.mul_sum]
  simp_rw [show ∀ t : ℕ, (1 - r) * r ^ t = r ^ t - r ^ (t + 1) from fun t ↦ by ring,
    Finset.sum_range_sub']; simp [pow_nonneg hr₀ (T + 1)]

/-- Initial-state sensitivity bound: if `f` is $(\kappa, \alpha)$-contracting and `h` is
$\gamma$-Lipschitz in the state variable, then for any common input `u` and horizon `T`,
`truncNorm (outputSeq f h b u - outputSeq f h a u) T ≤ (γ * κ / √(1 - α^2)) * ‖b - a‖`. -/
theorem truncNorm_outputSeq_sub_initial_le
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
    {κ α γ : ℝ} (hf : IsContractingStateSpace f κ α)
    (hγ : 0 ≤ γ) (hhState : ∀ x x' u, ‖h x' u - h x u‖ ≤ γ * ‖x' - x‖)
    (a b : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm (outputSeq f h b u - outputSeq f h a u) T ≤
      (γ * κ / Real.sqrt (1 - α ^ 2)) * ‖b - a‖ := by
  rcases hf with ⟨hκ, hα₀, hα₁, hcontr⟩
  set A : ℝ := γ * κ * ‖b - a‖
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hγ (by linarith)) (norm_nonneg _)
  have hterm : ∀ t, ‖(outputSeq f h b u - outputSeq f h a u) t‖ ^ 2 ≤ A ^ 2 * (α ^ 2) ^ t := fun t ↦
    (show (A * α ^ t) ^ 2 = A ^ 2 * (α ^ 2) ^ t by
        rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul]) ▸ pow_le_pow_left₀ (norm_nonneg _) (by
      simp only [Pi.sub_apply, outputSeq_apply, A]; linarith [hhState (stateSeq f a u t)
        (stateSeq f b u t) (u t), mul_le_mul_of_nonneg_left (hcontr a b u t) hγ]) 2
  have hsum : (∑ t ∈ Finset.range (T + 1), ‖(outputSeq f h b u - outputSeq f h a u) t‖ ^ 2) ≤
      A ^ 2 / (1 - α ^ 2) := by
    have hs1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (T + 1)) ↦ hterm t
    rw [← Finset.mul_sum] at hs1
    linarith [mul_le_mul_of_nonneg_left (geom_sum_le_one_div_one_sub (sq_nonneg α) (by nlinarith) T)
      (sq_nonneg A), show A ^ 2 * (1 / (1 - α ^ 2)) = A ^ 2 / (1 - α ^ 2) by ring]
  exact (truncNorm_def _ _ ▸ Real.sqrt_le_sqrt hsum).trans_eq (by
    rw [Real.sqrt_div (sq_nonneg A), Real.sqrt_sq hA]; simp only [A]; ring)

end

/-- A state-space system `(f, h)` with inverse readout `hInv` is *robustly invertible* if `h x`
and `hInv x` are pointwise mutual inverses for every state `x` and there exist nonnegative gains
`lamXU, lamXY, lamYU, lamUY` bounding the inverse input error and forward output error under
arbitrary initial-state mismatch `‖a - b‖` and signal perturbations `dy, du` on every finite
horizon `T`. -/
@[expose] def IsRobustlyInvertible
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Prop :=
  (∀ x y, h x (hInv x y) = y) ∧ (∀ x u, hInv x (h x u) = u) ∧
    ∃ lamXU lamXY lamYU lamUY : ℝ, 0 ≤ lamXU ∧ 0 ≤ lamXY ∧ 0 ≤ lamYU ∧ 0 ≤ lamUY ∧
      ∀ a b u y du dy T,
        truncNorm (outputSeq (invStateTransition f hInv) hInv b (outputSeq f h a u + dy) - u) T ≤
          lamXU * ‖a - b‖ + lamYU * truncNorm dy T ∧
        truncNorm (outputSeq f h a (outputSeq (invStateTransition f hInv) hInv b y + du) - y) T ≤
          lamXY * ‖a - b‖ + lamUY * truncNorm du T

section
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}

/-- Characterization of `PaperLib.Optimization.IsRobustlyInvertible`. -/
@[grind =]
theorem isRobustlyInvertible_iff
    {h hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} :
    IsRobustlyInvertible f h hInv ↔
      (∀ x y, h x (hInv x y) = y) ∧ (∀ x u, hInv x (h x u) = u) ∧
        ∃ lamXU lamXY lamYU lamUY : ℝ, 0 ≤ lamXU ∧ 0 ≤ lamXY ∧ 0 ≤ lamYU ∧ 0 ≤ lamUY ∧
          ∀ a b u y du dy T,
            truncNorm
              (outputSeq (invStateTransition f hInv) hInv b (outputSeq f h a u + dy) - u) T ≤
                lamXU * ‖a - b‖ + lamYU * truncNorm dy T ∧
            truncNorm
              (outputSeq f h a (outputSeq (invStateTransition f hInv) hInv b y + du) - y) T ≤
                lamXY * ‖a - b‖ + lamUY * truncNorm du T := Iff.rfl

private theorem robustInvertibility_bounds_of_trunc
    {h hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {κ α γ κHat αHat γHat ν μ : ℝ}
    (hRight : ∀ x y, h x (hInv x y) = y) (hLeft : ∀ x u, hInv x (h x u) = u)
    (hf : IsContractingStateSpace f κ α)
    (hfInv : IsContractingStateSpace (invStateTransition f hInv) κHat αHat)
    (hγ : 0 ≤ γ) (hhState : ∀ x x' u, ‖h x' u - h x u‖ ≤ γ * ‖x' - x‖)
    (hγHat : 0 ≤ γHat) (hhInvState : ∀ x x' y, ‖hInv x' y - hInv x y‖ ≤ γHat * ‖x' - x‖)
    (hTruncLip : ∀ a, IsTruncLipschitz (outputSeq f h a) ν)
    (hTruncInvLip : ∀ b, IsTruncInvLipschitz (outputSeq f h b) μ)
    (a b : EuclideanSpace ℝ (Fin n)) (u y du dy : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm (outputSeq (invStateTransition f hInv) hInv b (outputSeq f h a u + dy) - u) T ≤
        (γHat * κHat / Real.sqrt (1 - αHat ^ 2)) * ‖a - b‖ + (1 / μ) * truncNorm dy T ∧
      truncNorm (outputSeq f h a (outputSeq (invStateTransition f hInv) hInv b y + du) - y) T ≤
        (γ * κ / Real.sqrt (1 - α ^ 2)) * ‖a - b‖ + ν * truncNorm du T := by
  set fInv := invStateTransition f hInv
  set y₀ := outputSeq f h a u; set u₀ := outputSeq fInv hInv b y; refine ⟨?_, ?_⟩
  · have hμ := (hTruncInvLip b).1
    have hi := (hTruncInvLip b).2 (outputSeq fInv hInv b y₀) (outputSeq fInv hInv b (y₀ + dy)) T
    rw [outputSeq_cancel_invStateTransition f h hInv hRight b (y₀ + dy),
      outputSeq_cancel_invStateTransition f h hInv hRight b y₀, add_sub_cancel_left] at hi
    have h1 := mul_le_mul_of_nonneg_left hi (one_div_nonneg.mpr hμ.le)
    rw [← mul_assoc, one_div_mul_cancel hμ.ne', one_mul] at h1
    have h2 := norm_sub_rev b a ▸ truncNorm_outputSeq_sub_initial_le hfInv hγHat hhInvState a b y₀ T
    rw [show outputSeq fInv hInv b (y₀ + dy) - u = (outputSeq fInv hInv b (y₀ + dy) -
        outputSeq fInv hInv b y₀) + (outputSeq fInv hInv b y₀ - outputSeq fInv hInv a y₀) by
      rw [← outputSeq_invStateTransition_cancel f h hInv hLeft a u]; abel]
    exact (truncNorm_add_le _ _ T).trans (by linarith)
  · have h1 := add_sub_cancel_left u₀ du ▸ (hTruncLip a).2 u₀ (u₀ + du) T
    have h2 := truncNorm_outputSeq_sub_initial_le hf hγ hhState b a u₀ T
    rw [show outputSeq f h a (u₀ + du) - y = (outputSeq f h a (u₀ + du) - outputSeq f h a u₀) +
        (outputSeq f h a u₀ - outputSeq f h b u₀) by
      rw [← outputSeq_cancel_invStateTransition f h hInv hRight b y]; abel]
    exact (truncNorm_add_le _ _ T).trans (by linarith)

/-- Explicit finite-horizon robust invertibility bounds for a contracting state-space system with
state-Lipschitz readout and inverse readout and $\delta\mathrm{IQC}$ bi-Lipschitz gains. -/
theorem robustInvertibility_bounds_of_contracting_lipschitz
    {h hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {κ α γ κHat αHat γHat ν μ : ℝ}
    (hRight : ∀ x y, h x (hInv x y) = y) (hLeft : ∀ x u, hInv x (h x u) = u)
    (hf : IsContractingStateSpace f κ α)
    (hfInv : IsContractingStateSpace (invStateTransition f hInv) κHat αHat)
    (hγ : 0 ≤ γ) (hhState : ∀ x x' u, ‖h x' u - h x u‖ ≤ γ * ‖x' - x‖)
    (hγHat : 0 ≤ γHat) (hhInvState : ∀ x x' y, ‖hInv x' y - hInv x y‖ ≤ γHat * ‖x' - x‖)
    (hLip : IsStateSpaceLipschitz f h ν) (hInvLip : IsStateSpaceInvLipschitz f h μ)
    (a b : EuclideanSpace ℝ (Fin n)) (u y du dy : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm (outputSeq (invStateTransition f hInv) hInv b (outputSeq f h a u + dy) - u) T ≤
        (γHat * κHat / Real.sqrt (1 - αHat ^ 2)) * ‖a - b‖ + (1 / μ) * truncNorm dy T ∧
      truncNorm (outputSeq f h a (outputSeq (invStateTransition f hInv) hInv b y + du) - y) T ≤
        (γ * κ / Real.sqrt (1 - α ^ 2)) * ‖a - b‖ + ν * truncNorm du T :=
  robustInvertibility_bounds_of_trunc hRight hLeft hf hfInv hγ hhState hγHat hhInvState
    hLip.isTruncLipschitz hInvLip.isTruncInvLipschitz a b u y du dy T

/-- A contracting state-space system with state-Lipschitz readout and inverse readout and
$\delta\mathrm{IQC}$ bi-Lipschitz gains is robustly invertible. -/
theorem isRobustlyInvertible_of_contracting_lipschitz
    {h hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {κ α γ κHat αHat γHat ν μ : ℝ}
    (hRight : ∀ x y, h x (hInv x y) = y) (hLeft : ∀ x u, hInv x (h x u) = u)
    (hf : IsContractingStateSpace f κ α)
    (hfInv : IsContractingStateSpace (invStateTransition f hInv) κHat αHat)
    (hγ : 0 ≤ γ) (hhState : ∀ x x' u, ‖h x' u - h x u‖ ≤ γ * ‖x' - x‖)
    (hγHat : 0 ≤ γHat) (hhInvState : ∀ x x' y, ‖hInv x' y - hInv x y‖ ≤ γHat * ‖x' - x‖)
    (hLip : IsStateSpaceLipschitz f h ν) (hInvLip : IsStateSpaceInvLipschitz f h μ) :
    IsRobustlyInvertible f h hInv :=
  ⟨hRight, hLeft, γHat * κHat / Real.sqrt (1 - αHat ^ 2), γ * κ / Real.sqrt (1 - α ^ 2), 1 / μ, ν,
    div_nonneg (mul_nonneg hγHat (by linarith [hfInv.1])) (Real.sqrt_nonneg _),
    div_nonneg (mul_nonneg hγ (by linarith [hf.1])) (Real.sqrt_nonneg _),
    one_div_nonneg.mpr hInvLip.1.le, hLip.1.le, robustInvertibility_bounds_of_contracting_lipschitz
      hRight hLeft hf hfInv hγ hhState hγHat hhInvState hLip hInvLip⟩

/-- State-Lipschitzness of a right-inverse readout `hInv` under single-step state-Lipschitzness
and input strong inverse-Lipschitzness of `h`. -/
theorem invReadout_lipschitz_of_step_lipschitz
    {h hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Lhx μhu : ℝ} (hμhu : 0 < μhu) (hRight : ∀ x y, h x (hInv x y) = y)
    (hhx : ∀ x x' u, ‖h x' u - h x u‖ ≤ Lhx * ‖x' - x‖)
    (hhu : ∀ x u u', μhu * ‖u' - u‖ ≤ ‖h x u' - h x u‖)
    (x x' : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ‖hInv x' y - hInv x y‖ ≤ (Lhx / μhu) * ‖x' - x‖ := by
  have hlow := hhu x' (hInv x y) (hInv x' y)
  rw [show h x' (hInv x' y) - h x' (hInv x y) = -(h x' (hInv x y) - h x (hInv x y)) by
    rw [hRight x' y, hRight x y]; abel, norm_neg] at hlow
  rw [div_mul_eq_mul_div, le_div_iff₀' hμhu]; exact hlow.trans (hhx x x' (hInv x y))

/-- Single-step Lipschitz contraction criterion: if `f` is `α`-contractive in state and
`Lfu`-Lipschitz in input, while `h` is `Lhx`-Lipschitz in state and `μhu`-inverse Lipschitz in
input with `Lfu * Lhx < (1 - α) * μhu`, then `invStateTransition f hInv` is
`(1, α + Lfu * Lhx / μhu)`-contracting. -/
theorem invStateTransition_contracting_of_step_lipschitz
    {h hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {α Lfu Lhx μhu : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hLfu : 0 ≤ Lfu) (hLhx : 0 ≤ Lhx)
    (hμhu : 0 < μhu) (hCond : Lfu * Lhx < (1 - α) * μhu) (hRight : ∀ x y, h x (hInv x y) = y)
    (hfStep : ∀ x x' u u', ‖f x' u' - f x u‖ ≤ α * ‖x' - x‖ + Lfu * ‖u' - u‖)
    (hhx : ∀ x x' u, ‖h x' u - h x u‖ ≤ Lhx * ‖x' - x‖)
    (hhu : ∀ x u u', μhu * ‖u' - u‖ ≤ ‖h x u' - h x u‖) :
    IsContractingStateSpace (invStateTransition f hInv) 1 (α + Lfu * Lhx / μhu) := by
  have _ := hα₁; set αHat := α + Lfu * Lhx / μhu
  have hαHat₀ : 0 ≤ αHat := add_nonneg hα₀ (div_nonneg (mul_nonneg hLfu hLhx) hμhu.le)
  have hlt : αHat < 1 := by have := (div_lt_iff₀ hμhu).mpr hCond; linarith
  have hstep : ∀ x x' y, ‖invStateTransition f hInv x' y - invStateTransition f hInv x y‖ ≤
      αHat * ‖x' - x‖ := fun x x' y ↦ by
    have h1 := hfStep x x' (hInv x y) (hInv x' y)
    have h2 := mul_le_mul_of_nonneg_left
      (invReadout_lipschitz_of_step_lipschitz hμhu hRight hhx hhu x x' y) hLfu
    simp only [invStateTransition_apply]
    linarith [show α * ‖x' - x‖ + Lfu * ((Lhx / μhu) * ‖x' - x‖) = αHat * ‖x' - x‖ by
      simp [αHat]; ring]
  refine ⟨le_rfl, hαHat₀, hlt, fun a b u t ↦ ?_⟩
  induction t with | zero => simp | succ k ih =>
    rw [stateSeq_succ, stateSeq_succ, pow_succ']; have hm := mul_le_mul_of_nonneg_left ih hαHat₀
    exact (hstep _ _ _).trans (by nlinarith)

private lemma quad_add_sq_le {α r s : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (α * r + s) ^ 2 ≤ α * r ^ 2 + s ^ 2 / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  linarith [div_nonneg (mul_nonneg hα₀ (sq_nonneg ((1 - α) * r - s))) h1α.le,
    show α * r ^ 2 + s ^ 2 / (1 - α) - (α * r + s) ^ 2 =
      α * ((1 - α) * r - s) ^ 2 / (1 - α) by field_simp [h1α.ne']; ring]

private lemma sqrt_sum_sq_le_add_of_le {ι : Type*} (s : Finset ι) {f g h : ι → ℝ}
    (hle : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ f i + g i) :
    Real.sqrt (∑ i ∈ s, h i ^ 2) ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) + Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) :=
    by rw [← Real.sqrt_mul hA]; exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s f g)
  have hsum := Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (hle i hi).1 (hle i hi).2 2
  have hexp : ∑ i ∈ s, (f i + g i) ^ 2 =
      ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    simp_rw [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt (hsum.trans (by
    rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; linarith))

/-- Truncated $\ell^2$-Lipschitzness of the inverse output rollout under the single-step Lipschitz
contraction criterion (`Lfu * Lhx < (1 - α) * μhu`). -/
theorem isTruncLipschitz_invOutputSeq_of_step_lipschitz
    {h hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {α Lfu Lhx μhu : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hLfu : 0 ≤ Lfu) (hLhx : 0 ≤ Lhx)
    (hμhu : 0 < μhu) (hCond : Lfu * Lhx < (1 - α) * μhu) (hRight : ∀ x y, h x (hInv x y) = y)
    (hfStep : ∀ x x' u u', ‖f x' u' - f x u‖ ≤ α * ‖x' - x‖ + Lfu * ‖u' - u‖)
    (hhx : ∀ x x' u, ‖h x' u - h x u‖ ≤ Lhx * ‖x' - x‖)
    (hhu : ∀ x u u', μhu * ‖u' - u‖ ≤ ‖h x u' - h x u‖)
    (b : EuclideanSpace ℝ (Fin n)) :
    IsTruncLipschitz (outputSeq (invStateTransition f hInv) hInv b)
      (1 / (μhu - Lfu * Lhx / (1 - α))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hδ : 0 < μhu - Lfu * Lhx / (1 - α) := sub_pos.mpr ((div_lt_iff₀' h1α).mpr hCond)
  refine ⟨one_div_pos.mpr hδ, fun y y' T ↦ ?_⟩
  set fInv := invStateTransition f hInv
  let x := stateSeq fInv b y; let x' := stateSeq fInv b y'
  let u := outputSeq fInv hInv b y; let u' := outputSeq fInv hInv b y'
  let z : ℕ → ℝ := fun t ↦ ‖x' t - x t‖
  have hstep : ∀ t, z (t + 1) ^ 2 ≤ α * z t ^ 2 + (Lfu * ‖(u' - u) t‖) ^ 2 / (1 - α) := fun t ↦
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa [z, x, x', u, u', fInv, stateSeq_succ,
      invStateTransition_apply, outputSeq_apply] using hfStep (x t) (x' t) (u t) (u' t)) 2).trans
      (quad_add_sq_le hα₀ hα₁)
  have hsum_z : (1 - α) * ∑ t ∈ Finset.range (T + 1), z t ^ 2 ≤
      (Lfu ^ 2 / (1 - α)) * truncNorm (u' - u) T ^ 2 := by
    have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (T + 1)) ↦ hstep t
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow, ← Finset.sum_div,
      ← Finset.mul_sum] at hs
    rw [show (∑ t ∈ Finset.range (T + 1), ‖(u' - u) t‖ ^ 2) = truncNorm (u' - u) T ^ 2 by
      rw [sq_truncNorm]] at hs
    have htel := Finset.sum_range_sub (fun t ↦ z t ^ 2) (T + 1)
    rw [show z 0 = 0 by simp [z, x, x'], zero_pow two_ne_zero, sub_zero,
      Finset.sum_sub_distrib] at htel
    nlinarith [sq_nonneg (z (T + 1)), show Lfu ^ 2 * truncNorm (u' - u) T ^ 2 / (1 - α) =
      (Lfu ^ 2 / (1 - α)) * truncNorm (u' - u) T ^ 2 by ring]
  have hZ : Real.sqrt (∑ t ∈ Finset.range (T + 1), z t ^ 2) ≤
      (Lfu / (1 - α)) * truncNorm (u' - u) T := by
    have hdiv := div_le_div_of_nonneg_right hsum_z h1α.le
    rw [mul_div_cancel_left₀ _ h1α.ne'] at hdiv
    exact (Real.sqrt_le_sqrt (hdiv.trans_eq (by ring))).trans_eq
      (Real.sqrt_sq (mul_nonneg (div_nonneg hLfu h1α.le) (truncNorm_nonneg _ _)))
  have hcomb := sqrt_sum_sq_le_add_of_le (Finset.range (T + 1)) (f := fun t ↦ Lhx * z t)
    (g := fun t ↦ ‖(y' - y) t‖) (h := fun t ↦ μhu * ‖(u' - u) t‖) fun t _ ↦
      ⟨mul_nonneg hμhu.le (norm_nonneg _), by
        have hlow := hhu (x' t) (u t) (u' t)
        rw [show h (x' t) (u' t) - h (x' t) (u t) = (y' t - y t) - (h (x' t) (u t) - h (x t) (u t))
          by simp only [u, u', x, x', outputSeq_apply]; rw [hRight, hRight]; abel] at hlow
        dsimp only [z, Pi.sub_apply] at *
        linarith [hlow.trans (norm_sub_le _ _), hhx (x t) (x' t) (u t)]⟩
  have hscale : ∀ {c : ℝ} (_ : 0 ≤ c) (g : ℕ → ℝ), Real.sqrt (∑ t ∈ Finset.range (T + 1),
      (c * g t) ^ 2) = c * Real.sqrt (∑ t ∈ Finset.range (T + 1), g t ^ 2) := fun hc g ↦ by
    simp_rw [mul_pow, ← Finset.mul_sum]; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  rw [hscale hμhu.le _, hscale hLhx z, ← truncNorm_def (u' - u) T,
    ← truncNorm_def (y' - y) T] at hcomb
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' hδ]
  linarith [mul_le_mul_of_nonneg_left hZ hLhx,
    show Lhx * ((Lfu / (1 - α)) * truncNorm (u' - u) T) =
      (Lfu * Lhx / (1 - α)) * truncNorm (u' - u) T by ring]

/-- Existence of the inverse readout `hInv` and contraction/Lipschitz guarantees for the inverse
system under the single-step Lipschitz contraction criterion with pointwise surjectivity of `h`. -/
theorem exists_inv_of_step_lipschitz
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {α Lfu Lhx μhu : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hLfu : 0 ≤ Lfu) (hLhx : 0 ≤ Lhx)
    (hμhu : 0 < μhu) (hCond : Lfu * Lhx < (1 - α) * μhu) (hSurj : ∀ x, Function.Surjective (h x))
    (hfStep : ∀ x x' u u', ‖f x' u' - f x u‖ ≤ α * ‖x' - x‖ + Lfu * ‖u' - u‖)
    (hhx : ∀ x x' u, ‖h x' u - h x u‖ ≤ Lhx * ‖x' - x‖)
    (hhu : ∀ x u u', μhu * ‖u' - u‖ ≤ ‖h x u' - h x u‖) :
    ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      (∀ x y, h x (hInv x y) = y) ∧ (∀ x u, hInv x (h x u) = u) ∧
      IsContractingStateSpace (invStateTransition f hInv) 1 (α + Lfu * Lhx / μhu) ∧
      (∀ x x' y, ‖hInv x' y - hInv x y‖ ≤ (Lhx / μhu) * ‖x' - x‖) ∧
      (∀ b, IsTruncLipschitz (outputSeq (invStateTransition f hInv) hInv b)
        (1 / (μhu - Lfu * Lhx / (1 - α)))) := by
  let e := fun x ↦ Equiv.ofBijective (h x) ⟨fun u u' heq ↦ by
    have hle := hhu x u' u; rw [heq, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u - u')])), hSurj x⟩
  let hInv := fun x y ↦ (e x).symm y
  have hR : ∀ x y, h x (hInv x y) = y := fun x y ↦ (e x).apply_symm_apply y
  exact ⟨hInv, hR, fun x u ↦ (e x).symm_apply_apply u,
    invStateTransition_contracting_of_step_lipschitz hα₀ hα₁ hLfu hLhx hμhu hCond hR hfStep hhx hhu,
    invReadout_lipschitz_of_step_lipschitz hμhu hR hhx hhu,
    isTruncLipschitz_invOutputSeq_of_step_lipschitz hα₀ hα₁ hLfu hLhx hμhu hCond hR hfStep hhx hhu⟩

end

end ContractionDeltaIQC

/-! ### 3. Euclidean State Splitting and Cascade Composition -/

section CascadeComposition

/-- Concatenate `x₁ : EuclideanSpace ℝ (Fin n₁)` and `x₂ : EuclideanSpace ℝ (Fin n₂)` into a
joint vector in `EuclideanSpace ℝ (Fin (n₁ + n₂))`. -/
def appendVec {n₁ n₂ : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    EuclideanSpace ℝ (Fin (n₁ + n₂)) := WithLp.toLp 2 (Fin.append x₁ x₂)

/-- Definitional unfolding of `PaperLib.Optimization.appendVec`. -/
theorem appendVec_def {n₁ n₂ : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    appendVec x₁ x₂ = WithLp.toLp 2 (Fin.append x₁ x₂) := by rfl

/-- Extract the first `n₁` coordinates of `x : EuclideanSpace ℝ (Fin (n₁ + n₂))`. -/
def fstVec {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) : EuclideanSpace ℝ (Fin n₁) :=
  WithLp.toLp 2 (fun i : Fin n₁ ↦ x (Fin.castAdd n₂ i))

/-- Definitional unfolding of `PaperLib.Optimization.fstVec`. -/
theorem fstVec_def {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    fstVec x = WithLp.toLp 2 (fun i : Fin n₁ ↦ x (Fin.castAdd n₂ i)) := by rfl

/-- Extract the last `n₂` coordinates of `x : EuclideanSpace ℝ (Fin (n₁ + n₂))`. -/
def sndVec {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) : EuclideanSpace ℝ (Fin n₂) :=
  WithLp.toLp 2 (fun j : Fin n₂ ↦ x (Fin.natAdd n₁ j))

/-- Definitional unfolding of `PaperLib.Optimization.sndVec`. -/
theorem sndVec_def {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    sndVec x = WithLp.toLp 2 (fun j : Fin n₂ ↦ x (Fin.natAdd n₁ j)) := by rfl

/-- Extracting the first block of `PaperLib.Optimization.appendVec x₁ x₂` recovers `x₁`. -/
@[simp, grind =]
theorem fstVec_appendVec {n₁ n₂ : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    fstVec (appendVec x₁ x₂) = x₁ := by ext i; simp [fstVec_def, appendVec_def, Fin.append_left]

/-- Extracting the second block of `PaperLib.Optimization.appendVec x₁ x₂` recovers `x₂`. -/
@[simp, grind =]
theorem sndVec_appendVec {n₁ n₂ : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    sndVec (appendVec x₁ x₂) = x₂ := by ext j; simp [sndVec_def, appendVec_def, Fin.append_right]

/-- Reassembling `PaperLib.Optimization.fstVec x` and `PaperLib.Optimization.sndVec x` recovers
`x`. -/
@[simp, grind =]
theorem appendVec_fstVec_sndVec {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    appendVec (fstVec x) (sndVec x) = x := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
    simp [appendVec_def, fstVec_def, sndVec_def, Fin.append_left, Fin.append_right]

/-- `PaperLib.Optimization.appendVec` distributes over addition. -/
theorem appendVec_add {n₁ n₂ : ℕ}
    (x₁ y₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ y₂ : EuclideanSpace ℝ (Fin n₂)) :
    appendVec (x₁ + y₁) (x₂ + y₂) = appendVec x₁ x₂ + appendVec y₁ y₂ := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
    simp [appendVec_def, Fin.append_left, Fin.append_right]

/-- `PaperLib.Optimization.appendVec` distributes over subtraction. -/
theorem appendVec_sub {n₁ n₂ : ℕ}
    (x₁ y₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ y₂ : EuclideanSpace ℝ (Fin n₂)) :
    appendVec (x₁ - y₁) (x₂ - y₂) = appendVec x₁ x₂ - appendVec y₁ y₂ := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
    simp [appendVec_def, Fin.append_left, Fin.append_right]

/-- `PaperLib.Optimization.fstVec` distributes over subtraction. -/
theorem fstVec_sub {n₁ n₂ : ℕ} (x y : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    fstVec (x - y) = fstVec x - fstVec y := by ext i; simp [fstVec_def]

/-- `PaperLib.Optimization.sndVec` distributes over subtraction. -/
theorem sndVec_sub {n₁ n₂ : ℕ} (x y : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    sndVec (x - y) = sndVec x - sndVec y := by ext j; simp [sndVec_def]

/-- Pythagorean squared-norm identity for `PaperLib.Optimization.appendVec`:
`‖appendVec x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2`. -/
@[simp]
theorem sq_norm_appendVec {n₁ n₂ : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    ‖appendVec x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]; rw [Fin.sum_univ_add]; congr 1 <;>
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [appendVec_def, Fin.append_left, Fin.append_right]

/-- Orthogonal block decomposition of the squared Euclidean norm:
`‖x‖ ^ 2 = ‖fstVec x‖ ^ 2 + ‖sndVec x‖ ^ 2`. -/
theorem sq_norm_eq_sq_norm_fstVec_add_sndVec {n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    ‖x‖ ^ 2 = ‖fstVec x‖ ^ 2 + ‖sndVec x‖ ^ 2 := by
  conv_lhs => rw [← appendVec_fstVec_sndVec x, sq_norm_appendVec]

/-- Norm contraction of the first block projection: `‖fstVec x‖ ≤ ‖x‖`. -/
theorem norm_fstVec_le {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) : ‖fstVec x‖ ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (fstVec x)), ← Real.sqrt_sq (norm_nonneg x),
    sq_norm_eq_sq_norm_fstVec_add_sndVec]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖sndVec x‖])

/-- Norm contraction of the second block projection: `‖sndVec x‖ ≤ ‖x‖`. -/
theorem norm_sndVec_le {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) : ‖sndVec x‖ ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (sndVec x)), ← Real.sqrt_sq (norm_nonneg x),
    sq_norm_eq_sq_norm_fstVec_add_sndVec]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖fstVec x‖])

section CascadeRollout

section

variable {n₁ n₂ m₁ m₂ m₃ : ℕ}
  (f₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin n₁))
  (h₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin m₂))
  (f₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin n₂))
  (h₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin m₃))

/-- Series cascade state transition `(x₁, x₂) ↦ (f₁ x₁ u, f₂ x₂ (h₁ x₁ u))`. -/
def cascadeTransition (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) (u : EuclideanSpace ℝ (Fin m₁)) :
    EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
  appendVec (f₁ (fstVec x) u) (f₂ (sndVec x) (h₁ (fstVec x) u))

/-- Definitional unfolding of `PaperLib.Optimization.cascadeTransition`. -/
theorem cascadeTransition_def : cascadeTransition f₁ h₁ f₂ =
    fun x u ↦ appendVec (f₁ (fstVec x) u) (f₂ (sndVec x) (h₁ (fstVec x) u)) := by rfl

/-- Pointwise evaluation of `PaperLib.Optimization.cascadeTransition`. -/
@[simp, grind =]
theorem cascadeTransition_apply (x : EuclideanSpace ℝ (Fin (n₁ + n₂)))
    (u : EuclideanSpace ℝ (Fin m₁)) : cascadeTransition f₁ h₁ f₂ x u =
      appendVec (f₁ (fstVec x) u) (f₂ (sndVec x) (h₁ (fstVec x) u)) := by rfl

/-- Series cascade readout map `(x₁, x₂, u) ↦ h₂ x₂ (h₁ x₁ u)`. -/
def cascadeReadout (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) (u : EuclideanSpace ℝ (Fin m₁)) :
    EuclideanSpace ℝ (Fin m₃) := h₂ (sndVec x) (h₁ (fstVec x) u)

/-- Definitional unfolding of `PaperLib.Optimization.cascadeReadout`. -/
theorem cascadeReadout_def :
    cascadeReadout h₁ h₂ = fun x u ↦ h₂ (sndVec x) (h₁ (fstVec x) u) := by rfl

/-- Pointwise evaluation of `PaperLib.Optimization.cascadeReadout`. -/
@[simp, grind =]
theorem cascadeReadout_apply (x : EuclideanSpace ℝ (Fin (n₁ + n₂)))
    (u : EuclideanSpace ℝ (Fin m₁)) :
    cascadeReadout h₁ h₂ x u = h₂ (sndVec x) (h₁ (fstVec x) u) := by rfl

/-- State trajectory factorization of a series cascade system. -/
theorem stateSeq_cascade
    (x₀ : EuclideanSpace ℝ (Fin (n₁ + n₂))) (u : ℕ → EuclideanSpace ℝ (Fin m₁)) (t : ℕ) :
    stateSeq (cascadeTransition f₁ h₁ f₂) x₀ u t =
      appendVec (stateSeq f₁ (fstVec x₀) u t)
        (stateSeq f₂ (sndVec x₀) (outputSeq f₁ h₁ (fstVec x₀) u) t) := by
  induction t with | zero => simp [appendVec_fstVec_sndVec] | succ k ih =>
    simp [stateSeq_succ, ih]

/-- Output trajectory factorization of a series cascade system:
`outputSeq (cascadeTransition f₁ h₁ f₂) (cascadeReadout h₁ h₂) x₀ u =
  outputSeq f₂ h₂ (sndVec x₀) (outputSeq f₁ h₁ (fstVec x₀) u)`. -/
theorem outputSeq_cascade
    (x₀ : EuclideanSpace ℝ (Fin (n₁ + n₂))) (u : ℕ → EuclideanSpace ℝ (Fin m₁)) :
    outputSeq (cascadeTransition f₁ h₁ f₂) (cascadeReadout h₁ h₂) x₀ u =
      outputSeq f₂ h₂ (sndVec x₀) (outputSeq f₁ h₁ (fstVec x₀) u) := by
  funext t; simp [outputSeq_apply, stateSeq_cascade]

end

section

variable {n₁ n₂ m : ℕ}
  (f₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n₁))
  (h₁ hInv₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
  (f₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n₂))
  (h₂ hInv₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))

/-- Series cascade inverse readout map `(x₁, x₂, y) ↦ hInv₁ x₁ (hInv₂ x₂ y)`. -/
def cascadeInvReadout (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := hInv₁ (fstVec x) (hInv₂ (sndVec x) y)

/-- Definitional unfolding of `PaperLib.Optimization.cascadeInvReadout`. -/
theorem cascadeInvReadout_def :
    cascadeInvReadout hInv₁ hInv₂ = fun x y ↦ hInv₁ (fstVec x) (hInv₂ (sndVec x) y) := by rfl

/-- Pointwise evaluation of `PaperLib.Optimization.cascadeInvReadout`. -/
@[simp, grind =]
theorem cascadeInvReadout_apply (x : EuclideanSpace ℝ (Fin (n₁ + n₂)))
    (y : EuclideanSpace ℝ (Fin m)) :
    cascadeInvReadout hInv₁ hInv₂ x y = hInv₁ (fstVec x) (hInv₂ (sndVec x) y) := by rfl

/-- One-step inverse state transition of a series cascade system. -/
theorem invStateTransition_cascade (hRight₁ : ∀ x₁ v, h₁ x₁ (hInv₁ x₁ v) = v)
    (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) (y : EuclideanSpace ℝ (Fin m)) :
    invStateTransition (cascadeTransition f₁ h₁ f₂) (cascadeInvReadout hInv₁ hInv₂) x y =
      appendVec (invStateTransition f₁ hInv₁ (fstVec x) (hInv₂ (sndVec x) y))
        (invStateTransition f₂ hInv₂ (sndVec x) y) := by
  rw [invStateTransition_apply, cascadeTransition_apply, cascadeInvReadout_apply, hRight₁]; rfl

/-- Inverse state trajectory factorization of a series cascade system. -/
theorem stateSeq_invStateTransition_cascade (hRight₁ : ∀ x₁ v, h₁ x₁ (hInv₁ x₁ v) = v)
    (x₀ : EuclideanSpace ℝ (Fin (n₁ + n₂))) (y : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    stateSeq (invStateTransition (cascadeTransition f₁ h₁ f₂) (cascadeInvReadout hInv₁ hInv₂))
        x₀ y t =
      appendVec (stateSeq (invStateTransition f₁ hInv₁) (fstVec x₀)
          (outputSeq (invStateTransition f₂ hInv₂) hInv₂ (sndVec x₀) y) t)
        (stateSeq (invStateTransition f₂ hInv₂) (sndVec x₀) y t) := by
  induction t with | zero => simp [appendVec_fstVec_sndVec] | succ k ih =>
    rw [stateSeq_succ, ih, invStateTransition_cascade f₁ h₁ hInv₁ f₂ hInv₂ hRight₁]
    simp [stateSeq_succ]

/-- Inverse output trajectory factorization of a series cascade system: the inverse cascade
rollout equals the composition of the individual inverse rollouts in reverse order. -/
theorem outputSeq_invStateTransition_cascade (hRight₁ : ∀ x₁ v, h₁ x₁ (hInv₁ x₁ v) = v)
    (x₀ : EuclideanSpace ℝ (Fin (n₁ + n₂))) (y : ℕ → EuclideanSpace ℝ (Fin m)) :
    outputSeq (invStateTransition (cascadeTransition f₁ h₁ f₂) (cascadeInvReadout hInv₁ hInv₂))
        (cascadeInvReadout hInv₁ hInv₂) x₀ y =
      outputSeq (invStateTransition f₁ hInv₁) hInv₁ (fstVec x₀)
        (outputSeq (invStateTransition f₂ hInv₂) hInv₂ (sndVec x₀) y) := by
  funext t; simp [outputSeq_apply, stateSeq_invStateTransition_cascade f₁ h₁ hInv₁ f₂ hInv₂ hRight₁]

end

end CascadeRollout

/-- Series cascade composition of two robustly invertible state-space systems is robustly
invertible. -/
theorem isRobustlyInvertible_cascade {n₁ n₂ m : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n₁)}
    {h₁ hInv₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {f₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n₂)}
    {h₂ hInv₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hr₁ : IsRobustlyInvertible f₁ h₁ hInv₁) (hr₂ : IsRobustlyInvertible f₂ h₂ hInv₂) :
    IsRobustlyInvertible (cascadeTransition f₁ h₁ f₂) (cascadeReadout h₁ h₂)
      (cascadeInvReadout hInv₁ hInv₂) := by
  rcases hr₁ with ⟨hR₁, hL₁, lamXU₁, lamXY₁, lamYU₁, lamUY₁, hXU₁, hXY₁, hYU₁, hUY₁, hb₁⟩
  rcases hr₂ with ⟨hR₂, hL₂, lamXU₂, lamXY₂, lamYU₂, lamUY₂, hXU₂, hXY₂, hYU₂, hUY₂, hb₂⟩
  refine ⟨fun x y ↦ by simp [hR₁, hR₂], fun x u ↦ by simp [hL₂, hL₁],
    lamXU₁ + lamYU₁ * lamXU₂, lamXY₂ + lamUY₂ * lamXY₁, lamYU₁ * lamYU₂, lamUY₂ * lamUY₁,
    by positivity, by positivity, by positivity, by positivity, fun a b u y du dy T ↦ ?_⟩
  have ha₁ : ‖fstVec a - fstVec b‖ ≤ ‖a - b‖ := fstVec_sub a b ▸ norm_fstVec_le (a - b)
  have ha₂ : ‖sndVec a - sndVec b‖ ≤ ‖a - b‖ := sndVec_sub a b ▸ norm_sndVec_le (a - b)
  constructor
  · rw [outputSeq_cascade, outputSeq_invStateTransition_cascade _ _ _ _ _ hR₁]
    set v₁ := outputSeq f₁ h₁ (fstVec a) u
    set w := outputSeq (invStateTransition f₂ hInv₂) hInv₂ (sndVec b)
      (outputSeq f₂ h₂ (sndVec a) v₁ + dy)
    rw [show w = v₁ + (w - v₁) by abel]
    nlinarith [(hb₁ (fstVec a) (fstVec b) u v₁ 0 (w - v₁) T).1, (hb₂ (sndVec a) (sndVec b) v₁ y 0
      dy T).1, mul_le_mul_of_nonneg_left ha₁ hXU₁, mul_le_mul_of_nonneg_left ha₂ hXU₂,
      mul_le_mul_of_nonneg_left (hb₂ (sndVec a) (sndVec b) v₁ y 0 dy T).1 hYU₁]
  · rw [outputSeq_invStateTransition_cascade _ _ _ _ _ hR₁, outputSeq_cascade]
    set v₂ := outputSeq (invStateTransition f₂ hInv₂) hInv₂ (sndVec b) y
    set w := outputSeq f₁ h₁ (fstVec a)
      (outputSeq (invStateTransition f₁ hInv₁) hInv₁ (fstVec b) v₂ + du)
    rw [show w = v₂ + (w - v₂) by abel]
    nlinarith [(hb₂ (sndVec a) (sndVec b) u y (w - v₂) 0 T).2, (hb₁ (fstVec a) (fstVec b) u v₂ du
      0 T).2, mul_le_mul_of_nonneg_left ha₂ hXY₂, mul_le_mul_of_nonneg_left ha₁ hXY₁,
      mul_le_mul_of_nonneg_left (hb₁ (fstVec a) (fstVec b) u v₂ du 0 T).2 hUY₂]

end CascadeComposition

/-! ### 4. Incremental Lyapunov Dissipation, Steady States, and Small-Gain Theorems -/

section DissipationSmallGain

private theorem contractingStateSpace_of_lyapunov {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x)
    (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hstep : ∀ x' x v, V (f x' v) (f x v) ≤ α ^ 2 * V x' x) :
    IsContractingStateSpace f (Real.sqrt (c₂ / c₁)) α := by
  refine ⟨Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div hc₁).mpr hc₁₂), hα₀, hα₁, fun a b u t ↦ ?_⟩
  have hdecay : V (stateSeq f b u t) (stateSeq f a u t) ≤ (α ^ 2) ^ t * V b a := by
    induction t with | zero => simp | succ k ih =>
      rw [stateSeq_succ, stateSeq_succ, pow_succ', mul_assoc]
      exact (hstep _ _ _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg α))
  rw [← pow_mul, mul_comm 2 t, pow_mul] at hdecay
  have hV_le : c₁ * ‖stateSeq f b u t - stateSeq f a u t‖ ^ 2 ≤
      c₂ * (α ^ t) ^ 2 * ‖b - a‖ ^ 2 := by
    linarith [hV_lower (stateSeq f b u t) (stateSeq f a u t),
      mul_le_mul_of_nonneg_left (hV_upper b a) (sq_nonneg (α ^ t))]
  rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hα₀ t))
    (norm_nonneg _))]
  exact Real.le_sqrt_of_sq_le (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (hc₁.le.trans hc₁₂) hc₁.le)]
    linarith [(le_div_iff₀' hc₁).mpr hV_le, show c₂ / c₁ * (α ^ t) ^ 2 * ‖b - a‖ ^ 2 =
      c₂ * (α ^ t) ^ 2 * ‖b - a‖ ^ 2 / c₁ by ring])

private lemma storage_nonneg_diag {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x)
    (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2) :
    (∀ x' x, 0 ≤ V x' x) ∧ (∀ x, V x x = 0) :=
  let hn := fun x' x ↦ le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hV_lower x' x)
  ⟨hn, fun x ↦ le_antisymm (by simpa using hV_upper x x) (hn x x)⟩

private lemma io_scale_pos {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η < 1) :
    0 < ioLowerLip σ η ∧ ioLowerLip σ η < ioUpperLip σ η ∧
      0 < ioUpperLip σ η - ioLowerLip σ η ∧ 0 < ioLowerLip σ η + ioUpperLip σ η := by
  have hμ := ioLowerLip_pos hσ hη hση.le
  have hlt : ioLowerLip σ η < ioUpperLip σ η := by
    rw [ioLowerLip_def, ioUpperLip_def]
    exact div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr (sub_pos.mpr hση)]) hη
  exact ⟨hμ, hlt, sub_pos.mpr hlt, add_pos hμ (hμ.trans hlt)⟩

private lemma io_diss_quad_bounds {m : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η < 1)
    (du dy : EuclideanSpace ℝ (Fin m)) :
    (ioUpperLip σ η * (ioLowerLip σ η + ioUpperLip σ η) / (ioUpperLip σ η - ioLowerLip σ η)) *
        (2 * ⟪dy, du⟫_ℝ - σ * ‖du‖ ^ 2 - η * ‖dy‖ ^ 2) ≤
      ioUpperLip σ η ^ 2 * ‖du‖ ^ 2 - ‖dy‖ ^ 2 ∧
    (ioLowerLip σ η * (ioLowerLip σ η + ioUpperLip σ η) / (ioUpperLip σ η - ioLowerLip σ η)) *
        (2 * ⟪dy, du⟫_ℝ - σ * ‖du‖ ^ 2 - η * ‖dy‖ ^ 2) ≤
      ‖dy‖ ^ 2 - ioLowerLip σ η ^ 2 * ‖du‖ ^ 2 := by
  set μ := ioLowerLip σ η; set ν := ioUpperLip σ η
  obtain ⟨hμ, hlt, hνμ, hsum⟩ := io_scale_pos hσ hη hση
  have hσ_eq : σ = 2 * μ * ν / (μ + ν) := (two_mul_ioLowerLip_mul_ioUpperLip_div hη hση.le).symm
  have hη_eq : η = 2 / (μ + ν) := (two_div_ioLowerLip_add_ioUpperLip hη).symm
  have hsum_ne : μ + ν ≠ 0 := hsum.ne'; have hνμ_ne : ν - μ ≠ 0 := hνμ.ne'
  have hq : ∀ {k : ℝ}, 0 ≤ k → 0 ≤ ((μ + ν) / (ν - μ)) *
      (k ^ 2 * ‖du‖ ^ 2 - 2 * k * ⟪dy, du⟫_ℝ + ‖dy‖ ^ 2) := fun {k} hk ↦ by
    have hn : 0 ≤ ((μ + ν) / (ν - μ)) * ‖k • du - dy‖ ^ 2 :=
      mul_nonneg (div_nonneg hsum.le hνμ.le) (sq_nonneg _)
    rwa [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hk, real_inner_smul_left,
      real_inner_comm, show (k * ‖du‖) ^ 2 - 2 * (k * ⟪dy, du⟫_ℝ) + ‖dy‖ ^ 2 =
        k ^ 2 * ‖du‖ ^ 2 - 2 * k * ⟪dy, du⟫_ℝ + ‖dy‖ ^ 2 by ring] at hn
  have h1 : ν ^ 2 * ‖du‖ ^ 2 - ‖dy‖ ^ 2 = (ν * (μ + ν) / (ν - μ)) * (2 * ⟪dy, du⟫_ℝ -
      σ * ‖du‖ ^ 2 - η * ‖dy‖ ^ 2) + ((μ + ν) / (ν - μ)) * (ν ^ 2 * ‖du‖ ^ 2 -
      2 * ν * ⟪dy, du⟫_ℝ + ‖dy‖ ^ 2) := by rw [hσ_eq, hη_eq]; field_simp [hsum_ne, hνμ_ne]; ring
  have h2 : ‖dy‖ ^ 2 - μ ^ 2 * ‖du‖ ^ 2 = (μ * (μ + ν) / (ν - μ)) * (2 * ⟪dy, du⟫_ℝ -
      σ * ‖du‖ ^ 2 - η * ‖dy‖ ^ 2) + ((μ + ν) / (ν - μ)) * (μ ^ 2 * ‖du‖ ^ 2 -
      2 * μ * ⟪dy, du⟫_ℝ + ‖dy‖ ^ 2) := by rw [hσ_eq, hη_eq]; field_simp [hsum_ne, hνμ_ne]; ring
  exact ⟨by linarith [hq (hμ.trans hlt).le], by linarith [hq hμ.le]⟩

private lemma isVecStronglyIOMonotone_lower_lip {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ η : ℝ} (hg : IsVecStronglyIOMonotone g σ η) (u u' : EuclideanSpace ℝ (Fin m)) :
    ioLowerLip σ η * ‖u' - u‖ ≤ ‖g u' - g u‖ := by
  set μ := ioLowerLip σ η; set ν := ioUpperLip σ η
  have hμ := ioLowerLip_pos hg.1 hg.2.1 hg.2.2.1
  have hμν := ioLowerLip_le_ioUpperLip (σ := σ) hg.2.1
  have hsum : 0 < μ + ν := add_pos hμ (hμ.trans_le hμν)
  have hσ_eq : σ = 2 * μ * ν / (μ + ν) :=
    (two_mul_ioLowerLip_mul_ioUpperLip_div hg.2.1 hg.2.2.1).symm
  have hη_eq : η = 2 / (μ + ν) := (two_div_ioLowerLip_add_ioUpperLip hg.2.1).symm
  set a := ‖u' - u‖; set b := ‖g u' - g u‖
  have hprod : 0 ≤ (b - μ * a) * (ν * a - b) := by
    have hcomb := mul_le_mul_of_nonneg_left (by
      have := real_inner_le_norm (g u' - g u) (u' - u); linarith [hg.2.2.2 u u'] :
      σ * a ^ 2 + η * b ^ 2 ≤ 2 * (b * a)) hsum.le
    have hl : (μ + ν) * (σ * a ^ 2 + η * b ^ 2) = 2 * (μ * ν * a ^ 2 + b ^ 2) := by
      rw [hσ_eq, hη_eq]; field_simp [hsum.ne']
    linarith
  by_contra! hlt
  linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt)
    (sub_pos.mpr (hlt.trans_le (mul_le_mul_of_nonneg_right hμν (norm_nonneg _))))]

section
variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}

/-- Incremental Lyapunov contraction theorem: if `V` is quadratically bounded by
$c_1 \|x' - x\|^2 \le V(x', x) \le c_2 \|x' - x\|^2$ ($0 < c_1 \le c_2$) and satisfies the
incremental $(\sigma, \eta)$-dissipation inequality with contraction factor $\alpha \in [0, 1)$,
then `f` is $(\sqrt{c_2 / c_1}, \alpha)$-contracting. -/
theorem dissipativeStateSpace_contracting
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α σ η : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x)
    (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hη : 0 ≤ η)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - σ * ‖u' - u‖ ^ 2 - η * ‖h x' u' - h x u‖ ^ 2) :
    IsContractingStateSpace f (Real.sqrt (c₂ / c₁)) α := by
  refine contractingStateSpace_of_lyapunov f V hc₁ hc₁₂ hV_lower hV_upper hα₀ hα₁ fun x' x v ↦ ?_
  have h0 := hdiss x' x v v; simp only [sub_self, inner_zero_right, mul_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub] at h0
  linarith [mul_nonneg hη (sq_nonneg ‖h x' v - h x v‖)]

/-- An incremental quadratic storage function satisfying the $(\sigma, \eta)$-dissipation
inequality induces the corresponding $\delta\mathrm{IQC}$ with initial-state penalty
$\kappa(a, b) = V(b, a)$. -/
theorem dissipativeStateSpace_hasDeltaIQC
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α σ η : ℝ} (hc₁ : 0 < c₁) (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x)
    (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - σ * ‖u' - u‖ ^ 2 - η * ‖h x' u' - h x u‖ ^ 2) :
    HasDeltaIQC f h (fun du dy ↦ 2 * ⟪dy, du⟫_ℝ - σ * ‖du‖ ^ 2 - η * ‖dy‖ ^ 2) := by
  obtain ⟨hV_nonneg, hV_diag⟩ := storage_nonneg_diag V hc₁ hV_lower hV_upper
  refine ⟨fun a b ↦ V b a, fun a b ↦ hV_nonneg b a, hV_diag, fun a b u u' T ↦ ?_⟩
  have htel := Finset.sum_range_sub (fun t ↦ V (stateSeq f b u' t) (stateSeq f a u t)) (T + 1)
  rw [stateSeq_zero, stateSeq_zero] at htel
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (T + 1)) ↦ show
      V (stateSeq f b u' (t + 1)) (stateSeq f a u (t + 1)) - V (stateSeq f b u' t)
        (stateSeq f a u t) ≤ 2 * ⟪outputSeq f h b u' t - outputSeq f h a u t, u' t - u t⟫_ℝ -
        σ * ‖u' t - u t‖ ^ 2 - η * ‖outputSeq f h b u' t - outputSeq f h a u t‖ ^ 2 by
      have hd := hdiss (stateSeq f b u' t) (stateSeq f a u t) (u' t) (u t)
      have hVle := mul_le_of_le_one_left (hV_nonneg (stateSeq f b u' t) (stateSeq f a u t))
        (by nlinarith : α ^ 2 ≤ 1)
      rw [stateSeq_succ, stateSeq_succ, outputSeq_apply, outputSeq_apply]; linarith
  linarith [htel ▸ hsum, hV_nonneg (stateSeq f b u' (T + 1)) (stateSeq f a u (T + 1))]

private lemma hasDeltaIQC_of_quad_le
    {s₁ s₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hs₁ : HasDeltaIQC f h s₁) {c : ℝ} (hc : 0 ≤ c) (hpt : ∀ du dy, c * s₁ du dy ≤ s₂ du dy) :
    HasDeltaIQC f h s₂ := by
  obtain ⟨κ, hκ0, hκd, hiqc⟩ := hs₁
  refine ⟨fun a b ↦ c * κ a b, fun a b ↦ mul_nonneg hc (hκ0 a b), fun a ↦ by simp [hκd],
    fun a b u u' T ↦ ?_⟩
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (T + 1)) ↦
    hpt (u' t - u t) (outputSeq f h b u' t - outputSeq f h a u t)
  rw [← Finset.mul_sum] at hsum; linarith [mul_le_mul_of_nonneg_left (hiqc a b u u' T) hc]

/-- When $\sigma \eta < 1$, an incrementally $(\sigma, \eta)$-dissipative state-space system
is state-space Lipschitz with gain `ioUpperLip σ η`. -/
theorem dissipativeStateSpace_isStateSpaceLipschitz
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α σ η : ℝ} (hc₁ : 0 < c₁) (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x)
    (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η < 1)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - σ * ‖u' - u‖ ^ 2 - η * ‖h x' u' - h x u‖ ^ 2) :
    IsStateSpaceLipschitz f h (ioUpperLip σ η) := by
  obtain ⟨hμ, hlt, hνμ, hsum⟩ := io_scale_pos hσ hη hση
  exact ⟨hμ.trans hlt, hasDeltaIQC_of_quad_le (dissipativeStateSpace_hasDeltaIQC V hc₁ hV_lower
    hV_upper hα₀ hα₁ hdiss) (div_pos (mul_pos (hμ.trans hlt) hsum) hνμ).le
    fun du dy ↦ (io_diss_quad_bounds hσ hη hση du dy).1⟩

/-- When $\sigma \eta < 1$, an incrementally $(\sigma, \eta)$-dissipative state-space system
is state-space inverse Lipschitz with gain `ioLowerLip σ η`. -/
theorem dissipativeStateSpace_isStateSpaceInvLipschitz
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α σ η : ℝ} (hc₁ : 0 < c₁) (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x)
    (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η < 1)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - σ * ‖u' - u‖ ^ 2 - η * ‖h x' u' - h x u‖ ^ 2) :
    IsStateSpaceInvLipschitz f h (ioLowerLip σ η) := by
  obtain ⟨hμ, _, hνμ, hsum⟩ := io_scale_pos hσ hη hση
  exact ⟨hμ, hasDeltaIQC_of_quad_le
    (dissipativeStateSpace_hasDeltaIQC V hc₁ hV_lower hV_upper hα₀ hα₁ hdiss)
    (div_pos (mul_pos hμ hsum) hνμ).le fun du dy ↦ (io_diss_quad_bounds hσ hη hση du dy).2⟩

/-- For every fixed state `x`, the instantaneous readout map `u ↦ h x u` of an incrementally
$(\sigma, \eta)$-dissipative state-space system is $(\sigma, \eta)$-strongly I/O monotone on
$\mathbb{R}^m$. -/
theorem dissipativeStateSpace_isVecStronglyIOMonotone
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α σ η : ℝ} (hc₁ : 0 < c₁) (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x)
    (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2) (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η ≤ 1)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - σ * ‖u' - u‖ ^ 2 - η * ‖h x' u' - h x u‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) : IsVecStronglyIOMonotone (h x) σ η := by
  refine ⟨hσ, hη, hση, fun u u' ↦ ?_⟩
  obtain ⟨hV_nonneg, hV_diag⟩ := storage_nonneg_diag V hc₁ hV_lower hV_upper
  have hd := hdiss x x u' u; rw [hV_diag, mul_zero, sub_zero] at hd
  linarith [hV_nonneg (f x u') (f x u)]

/-- An incrementally $(\sigma, \eta)$-dissipative state-space system ($\sigma > 0$, $\eta > 0$,
$\sigma \eta \le 1$) is $(\sigma, \eta)$-state-space strongly I/O dissipative. -/
theorem dissipativeStateSpace_isStateSpaceStronglyIODissipative
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α σ η : ℝ} (hc₁ : 0 < c₁) (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x)
    (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η ≤ 1)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - σ * ‖u' - u‖ ^ 2 - η * ‖h x' u' - h x u‖ ^ 2) :
    IsStateSpaceStronglyIODissipative f h σ η :=
  ⟨hσ, hη, hση, dissipativeStateSpace_hasDeltaIQC V hc₁ hV_lower hV_upper hα₀ hα₁ hdiss⟩

/-- For every fixed initial state `a`, the input-to-output operator `outputSeq f h a` of an
incrementally $(\sigma, \eta)$-dissipative state-space system is $(\sigma, \eta)$-strongly I/O
monotone on $\ell^m$. -/
theorem dissipativeStateSpace_isStronglyIOMonotone
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α σ η : ℝ} (hc₁ : 0 < c₁) (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x)
    (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η ≤ 1)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - σ * ‖u' - u‖ ^ 2 - η * ‖h x' u' - h x u‖ ^ 2)
    (a : EuclideanSpace ℝ (Fin n)) : IsStronglyIOMonotone (outputSeq f h a) σ η :=
  (dissipativeStateSpace_isStateSpaceStronglyIODissipative
    V hc₁ hV_lower hV_upper hα₀ hα₁ hσ hη hση hdiss).isStronglyIOMonotone a

/-- Existence and structural preservation of the inverse readout `hInv`: for any incrementally
$(\sigma, \eta)$-dissipative state-space system, Minty's theorem yields an inverse readout `hInv`
such that `h x` and `hInv x` are mutual inverses, `invStateTransition f hInv` is
$(\sqrt{c_2 / c_1}, \alpha)$-contracting, and `(invStateTransition f hInv, hInv)` is incrementally
$(\eta, \sigma)$-dissipative. -/
theorem dissipativeStateSpace_exists_inv
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α σ η : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x) (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η ≤ 1)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - σ * ‖u' - u‖ ^ 2 - η * ‖h x' u' - h x u‖ ^ 2) :
    ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      (∀ x y, h x (hInv x y) = y) ∧ (∀ x u, hInv x (h x u) = u) ∧
      IsContractingStateSpace (invStateTransition f hInv) (Real.sqrt (c₂ / c₁)) α ∧
      HasDeltaIQC (invStateTransition f hInv) hInv
        (fun dy du ↦ 2 * ⟪du, dy⟫_ℝ - η * ‖dy‖ ^ 2 - σ * ‖du‖ ^ 2) ∧
      (∀ x, IsVecStronglyIOMonotone (hInv x) η σ) ∧
      (∀ b, IsStronglyIOMonotone (outputSeq (invStateTransition f hInv) hInv b) η σ) := by
  let e := fun x ↦ Equiv.ofBijective (h x) (dissipativeStateSpace_isVecStronglyIOMonotone
    V hc₁ hV_lower hV_upper hσ hη hση hdiss x).bijective
  let hInv := fun x y ↦ (e x).symm y
  have hR : ∀ x y, h x (hInv x y) = y := fun x y ↦ (e x).apply_symm_apply y
  have hdissInv : ∀ x' x y' y,
      V (invStateTransition f hInv x' y') (invStateTransition f hInv x y) - α ^ 2 * V x' x ≤
        2 * ⟪hInv x' y' - hInv x y, y' - y⟫_ℝ - η * ‖y' - y‖ ^ 2 -
          σ * ‖hInv x' y' - hInv x y‖ ^ 2 := fun x' x y' y ↦ by
    have hd := hdiss x' x (hInv x' y') (hInv x y)
    rw [hR x' y', hR x y, real_inner_comm] at hd; simp only [invStateTransition_apply]; linarith
  exact ⟨hInv, hR, fun x u ↦ (e x).symm_apply_apply u,
    dissipativeStateSpace_contracting V hc₁ hc₁₂ hV_lower hV_upper hα₀ hα₁ hσ.le hdissInv,
    dissipativeStateSpace_hasDeltaIQC V hc₁ hV_lower hV_upper hα₀ hα₁.le hdissInv,
    dissipativeStateSpace_isVecStronglyIOMonotone
      V hc₁ hV_lower hV_upper hη hσ (mul_comm η σ ▸ hση) hdissInv,
    dissipativeStateSpace_isStronglyIOMonotone V hc₁ hV_lower hV_upper hα₀ hα₁.le hη hσ
      (mul_comm η σ ▸ hση) hdissInv⟩

/-- State-Lipschitzness of any right-inverse readout `hInv`: if `(f, h)` is incrementally
$(\sigma, \eta)$-dissipative and `h` is $\gamma$-Lipschitz in the state variable, then `hInv` is
$(\gamma / \mathrm{ioLowerLip}\,\sigma\,\eta)$-Lipschitz in the state variable. -/
theorem invReadout_lipschitz_in_state
    {hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α σ η γ : ℝ} (hc₁ : 0 < c₁)
    (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x) (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2)
    (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η ≤ 1)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - σ * ‖u' - u‖ ^ 2 - η * ‖h x' u' - h x u‖ ^ 2)
    (hRight : ∀ x y, h x (hInv x y) = y) (hhState : ∀ x x' u, ‖h x' u - h x u‖ ≤ γ * ‖x' - x‖)
    (x x' : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ‖hInv x' y - hInv x y‖ ≤ (γ / ioLowerLip σ η) * ‖x' - x‖ := by
  have hlow := isVecStronglyIOMonotone_lower_lip
    (dissipativeStateSpace_isVecStronglyIOMonotone V hc₁ hV_lower hV_upper hσ hη hση hdiss x')
    (hInv x y) (hInv x' y)
  have hup : ‖h x' (hInv x' y) - h x' (hInv x y)‖ ≤ γ * ‖x' - x‖ := by
    rw [show h x' (hInv x' y) - h x' (hInv x y) = h x (hInv x y) - h x' (hInv x y) by
      rw [hRight x' y, hRight x y], norm_sub_rev]; exact hhState x x' (hInv x y)
  rw [div_mul_eq_mul_div, le_div_iff₀' (ioLowerLip_pos hσ hη hση)]; exact hlow.trans hup

/-- Every incrementally $(\sigma, \eta)$-dissipative state-space system whose readout is
$\gamma$-Lipschitz in the state variable admits an inverse readout `hInv` making `(f, h, hInv)`
robustly invertible. -/
theorem isRobustlyInvertible_of_dissipative
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α σ η γ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x) (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η ≤ 1)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - σ * ‖u' - u‖ ^ 2 - η * ‖h x' u' - h x u‖ ^ 2)
    (hγ : 0 ≤ γ) (hhState : ∀ x x' u, ‖h x' u - h x u‖ ≤ γ * ‖x' - x‖) :
    ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      IsRobustlyInvertible f h hInv := by
  obtain ⟨hInv, hRight, hLeft, hfInv_contr, _, _, _⟩ :=
    dissipativeStateSpace_exists_inv V hc₁ hc₁₂ hV_lower hV_upper hα₀ hα₁ hσ hη hση hdiss
  have hf_sio := dissipativeStateSpace_isStronglyIOMonotone
    V hc₁ hV_lower hV_upper hα₀ hα₁.le hσ hη hση hdiss
  have hμ := ioLowerLip_pos hσ hη hση
  exact ⟨hInv, hRight, hLeft, (γ / ioLowerLip σ η) * Real.sqrt (c₂ / c₁) / Real.sqrt (1 - α ^ 2),
    γ * Real.sqrt (c₂ / c₁) / Real.sqrt (1 - α ^ 2), 1 / ioLowerLip σ η, ioUpperLip σ η,
    by positivity, by positivity, by positivity, hμ.le.trans (ioLowerLip_le_ioUpperLip hη),
    robustInvertibility_bounds_of_trunc hRight hLeft
      (dissipativeStateSpace_contracting V hc₁ hc₁₂ hV_lower hV_upper hα₀ hα₁ hη.le hdiss)
      hfInv_contr hγ hhState (div_nonneg hγ hμ.le)
      (invReadout_lipschitz_in_state V hc₁ hV_lower hV_upper hσ hη hση hdiss hRight hhState)
      (fun a ↦ (hf_sio a).isTruncBiLipschitz.2.2.1) (fun b ↦ (hf_sio b).isTruncBiLipschitz.2.2.2)⟩

end

private lemma iterate_fixedPt {α : Type*} (g : α → α) {x : α} (hx : g x = x) (t : ℕ) :
    g^[t] x = x := by
  induction t with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hx]

/-- Existence and uniqueness of a steady-state fixed point `f xStar u₀ = xStar` under any constant
input `u₀` for a $(\kappa, \alpha)$-contracting state-space system, with exponential convergence
`‖stateSeq f x₀ (fun _ ↦ u₀) t - xStar‖ ≤ κ * α ^ t * ‖x₀ - xStar‖`. -/
theorem existsUnique_fixedPoint_of_contracting {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {κ α : ℝ} (hf : IsContractingStateSpace f κ α) (u₀ : EuclideanSpace ℝ (Fin m)) :
    (∃! xStar : EuclideanSpace ℝ (Fin n), f xStar u₀ = xStar) ∧
      ∀ xStar : EuclideanSpace ℝ (Fin n), f xStar u₀ = xStar →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ),
          ‖stateSeq f x₀ (fun _ ↦ u₀) t - xStar‖ ≤ κ * α ^ t * ‖x₀ - xStar‖ := by
  rcases hf with ⟨hκ, hα₀, hα₁, hcontr⟩
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ f x u₀
  have hiter : ∀ x t, stateSeq f x (fun _ ↦ u₀) t = g^[t] x := fun x t ↦ by
    induction t with | zero => rfl | succ k ih =>
      rw [stateSeq_succ, Function.iterate_succ_apply', ih]
  have hκ_pos : 0 < κ := by linarith
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁))
    (1 / (2 * κ)) (by positivity)
  have hk_spec : κ * α ^ k < 1 := by
    have hd := hk k le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hα₀ k)] at hd
    have hm := mul_lt_mul_of_pos_left hd hκ_pos
    linarith [show κ * (1 / (2 * κ)) = 1 / 2 by field_simp [hκ_pos.ne']]
  have hgk_contr : ContractingWith ⟨κ * α ^ k, mul_nonneg hκ_pos.le (pow_nonneg hα₀ k)⟩ (g^[k]) :=
    ⟨hk_spec, LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← hiter a k, ← hiter b k]; exact hcontr b a (fun _ ↦ u₀) k⟩
  exact ⟨⟨ContractingWith.fixedPoint (g^[k]) hgk_contr,
      ContractingWith.isFixedPt_fixedPoint_iterate hgk_contr,
      fun x hx ↦ ContractingWith.fixedPoint_unique hgk_contr (iterate_fixedPt g hx k)⟩,
    fun x hx x₀ t ↦ by simpa [hiter x t, iterate_fixedPt g hx t] using hcontr x x₀ (fun _ ↦ u₀) t⟩

/-- Algebraic feedback loop solver returning `(u₁, u₂)` solving `u₁ = w₁ - h₂ x₂ u₂` and
`u₂ = w₂ + h₁ x₁ u₁` whenever a solution exists. -/
noncomputable def feedbackLoopInputs {n₁ n₂ m₁ m₂ : ℕ}
    (h₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin m₂))
    (h₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin m₁))
    (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) (w : EuclideanSpace ℝ (Fin (m₁ + m₂))) :
    EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂) := by
  classical
  exact if h : ∃ u₁ : EuclideanSpace ℝ (Fin m₁),
      fstVec w - h₂ (sndVec x) (sndVec w + h₁ (fstVec x) u₁) = u₁ then
    (Classical.choose h, sndVec w + h₁ (fstVec x) (Classical.choose h))
  else (0, sndVec w)

/-- Closed-loop state transition of the negative feedback interconnection of `(f₁, h₁)` and
`(f₂, h₂)` driven by external reference input `w = (w₁, w₂)`. -/
noncomputable def feedbackTransition {n₁ n₂ m₁ m₂ : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin n₁))
    (h₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin m₂))
    (f₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin n₂))
    (h₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin m₁))
    (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) (w : EuclideanSpace ℝ (Fin (m₁ + m₂))) :
    EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
  let u := feedbackLoopInputs h₁ h₂ x w
  appendVec (f₁ (fstVec x) u.1) (f₂ (sndVec x) u.2)

/-- Definitional evaluation of `PaperLib.Optimization.feedbackTransition`. -/
theorem feedbackTransition_apply {n₁ n₂ m₁ m₂ : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin n₁))
    (h₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin m₂))
    (f₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin n₂))
    (h₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin m₁))
    (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) (w : EuclideanSpace ℝ (Fin (m₁ + m₂))) :
    feedbackTransition f₁ h₁ f₂ h₂ x w =
      let u := feedbackLoopInputs h₁ h₂ x w
      appendVec (f₁ (fstVec x) u.1) (f₂ (sndVec x) u.2) := by rfl

/-- Small-gain well-posedness of the algebraic negative feedback loop: whenever `h₁ x₁` is
`K₁`-Lipschitz and `h₂ x₂` is `K₂`-Lipschitz with `K₁ * K₂ < 1`, there exists a unique pair
`(u₁, u₂)` solving `u₁ = w₁ - h₂ x₂ u₂` and `u₂ = w₂ + h₁ x₁ u₁`. -/
theorem feedbackSmallGain_wellPosed {n₁ n₂ m₁ m₂ : ℕ}
    (h₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin m₂))
    (h₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin m₁))
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hh₁ : ∀ x₁ u₁ u₁', ‖h₁ x₁ u₁' - h₁ x₁ u₁‖ ≤ K₁ * ‖u₁' - u₁‖)
    (hK₂ : 0 ≤ K₂) (hh₂ : ∀ x₂ u₂ u₂', ‖h₂ x₂ u₂' - h₂ x₂ u₂‖ ≤ K₂ * ‖u₂' - u₂‖)
    (hSmallGain : K₁ * K₂ < 1) (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂))
    (w₁ : EuclideanSpace ℝ (Fin m₁)) (w₂ : EuclideanSpace ℝ (Fin m₂)) :
    ∃! p : EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂),
      p.1 = w₁ - h₂ x₂ p.2 ∧ p.2 = w₂ + h₁ x₁ p.1 := by
  let Φ := fun u₁ : EuclideanSpace ℝ (Fin m₁) ↦ w₁ - h₂ x₂ (w₂ + h₁ x₁ u₁)
  have hΦ : ContractingWith ⟨K₁ * K₂, mul_nonneg hK₁ hK₂⟩ Φ :=
    ⟨hSmallGain, LipschitzWith.of_dist_le_mul fun u₁ u₁' ↦ by
      rw [dist_eq_norm, dist_eq_norm]; change ‖Φ u₁ - Φ u₁'‖ ≤ (K₁ * K₂) * ‖u₁ - u₁'‖
      rw [show Φ u₁ - Φ u₁' = h₂ x₂ (w₂ + h₁ x₁ u₁') - h₂ x₂ (w₂ + h₁ x₁ u₁) by
        simp only [Φ]; abel, norm_sub_rev (h₂ x₂ (w₂ + h₁ x₁ u₁'))]
      have h1 := hh₂ x₂ (w₂ + h₁ x₁ u₁') (w₂ + h₁ x₁ u₁); simp only [add_sub_add_left_eq_sub] at h1
      have h2 := mul_le_mul_of_nonneg_left (hh₁ x₁ u₁ u₁') hK₂
      rw [norm_sub_rev (h₁ x₁ u₁'), norm_sub_rev u₁'] at h2
      linarith [show K₂ * (K₁ * ‖u₁ - u₁'‖) = (K₁ * K₂) * ‖u₁ - u₁'‖ by ring]⟩
  refine ⟨(ContractingWith.fixedPoint Φ hΦ, w₂ + h₁ x₁ (ContractingWith.fixedPoint Φ hΦ)),
    ⟨(ContractingWith.fixedPoint_isFixedPt hΦ).symm, rfl⟩, fun ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩ ↦ ?_⟩
  have heq₁ := ContractingWith.fixedPoint_unique hΦ (show Φ v₁ = v₁ by simp only [Φ, ← hv₂, ← hv₁])
  exact Prod.ext heq₁ (by simpa [heq₁] using hv₂)

/-- Fixed-point specification of `PaperLib.Optimization.feedbackLoopInputs` under small-gain
contraction. -/
theorem feedbackLoopInputs_spec {n₁ n₂ m₁ m₂ : ℕ}
    (h₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin m₂))
    (h₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin m₁))
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hh₁ : ∀ x₁ u₁ u₁', ‖h₁ x₁ u₁' - h₁ x₁ u₁‖ ≤ K₁ * ‖u₁' - u₁‖)
    (hK₂ : 0 ≤ K₂) (hh₂ : ∀ x₂ u₂ u₂', ‖h₂ x₂ u₂' - h₂ x₂ u₂‖ ≤ K₂ * ‖u₂' - u₂‖)
    (hSmallGain : K₁ * K₂ < 1)
    (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) (w : EuclideanSpace ℝ (Fin (m₁ + m₂))) :
    let u := feedbackLoopInputs h₁ h₂ x w
    u.1 = fstVec w - h₂ (sndVec x) u.2 ∧ u.2 = sndVec w + h₁ (fstVec x) u.1 := by
  classical
  obtain ⟨p, ⟨hp₁, hp₂⟩, _⟩ := feedbackSmallGain_wellPosed h₁ h₂ hK₁ hh₁ hK₂ hh₂ hSmallGain
    (fstVec x) (sndVec x) (fstVec w) (sndVec w)
  have hex : ∃ u₁, fstVec w - h₂ (sndVec x) (sndVec w + h₁ (fstVec x) u₁) = u₁ :=
    ⟨p.1, by rw [← hp₂, ← hp₁]⟩
  dsimp only [feedbackLoopInputs]; rw [dite_eq_left hex]
  exact ⟨(Classical.choose_spec hex).symm, rfl⟩

private lemma readout_lipschitz_of_diss {n m₁ m₂ : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin m₂))
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {c₁ c₂ α γ : ℝ} (hc₁ : 0 < c₁) (hγ : 0 ≤ γ)
    (hV_lower : ∀ x' x, c₁ * ‖x' - x‖ ^ 2 ≤ V x' x) (hV_upper : ∀ x' x, V x' x ≤ c₂ * ‖x' - x‖ ^ 2)
    (hdiss : ∀ x' x u' u, V (f x' u') (f x u) - α ^ 2 * V x' x ≤
      γ ^ 2 * ‖u' - u‖ ^ 2 - ‖h x' u' - h x u‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) (u u' : EuclideanSpace ℝ (Fin m₁)) :
    ‖h x u' - h x u‖ ≤ γ * ‖u' - u‖ := by
  obtain ⟨hVnn, hVd⟩ := storage_nonneg_diag V hc₁ hV_lower hV_upper
  have hd := hdiss x x u' u; rw [hVd, mul_zero, sub_zero] at hd
  rw [← Real.sqrt_sq (mul_nonneg hγ (norm_nonneg _))]
  exact Real.le_sqrt_of_sq_le (by rw [mul_pow]; linarith [hVnn (f x u') (f x u)])

private lemma weightedStorage_bounds {n₁ n₂ : ℕ}
    (V₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → ℝ)
    (V₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂) → ℝ)
    {c₁₁ c₁₂ c₂₁ c₂₂ lam : ℝ} (hlam : 0 < lam)
    (hV₁_lower : ∀ x₁' x₁, c₁₁ * ‖x₁' - x₁‖ ^ 2 ≤ V₁ x₁' x₁)
    (hV₁_upper : ∀ x₁' x₁, V₁ x₁' x₁ ≤ c₁₂ * ‖x₁' - x₁‖ ^ 2)
    (hV₂_lower : ∀ x₂' x₂, c₂₁ * ‖x₂' - x₂‖ ^ 2 ≤ V₂ x₂' x₂)
    (hV₂_upper : ∀ x₂' x₂, V₂ x₂' x₂ ≤ c₂₂ * ‖x₂' - x₂‖ ^ 2)
    (x' x : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    min c₁₁ (lam * c₂₁) * ‖x' - x‖ ^ 2 ≤
        V₁ (fstVec x') (fstVec x) + lam * V₂ (sndVec x') (sndVec x) ∧
      V₁ (fstVec x') (fstVec x) + lam * V₂ (sndVec x') (sndVec x) ≤
        max c₁₂ (lam * c₂₂) * ‖x' - x‖ ^ 2 := by
  have h1L := hV₁_lower (fstVec x') (fstVec x); have h2L := hV₂_lower (sndVec x') (sndVec x)
  have h1U := hV₁_upper (fstVec x') (fstVec x); have h2U := hV₂_upper (sndVec x') (sndVec x)
  rw [← fstVec_sub] at h1L h1U; rw [← sndVec_sub] at h2L h2U
  have hsplit := sq_norm_eq_sq_norm_fstVec_add_sndVec (x' - x)
  exact ⟨by rw [hsplit, mul_add]; nlinarith [min_le_left c₁₁ (lam * c₂₁),
      min_le_right c₁₁ (lam * c₂₁), sq_nonneg ‖fstVec (x' - x)‖, sq_nonneg ‖sndVec (x' - x)‖],
    by rw [hsplit, mul_add]; nlinarith [le_max_left c₁₂ (lam * c₂₂),
      le_max_right c₁₂ (lam * c₂₂), sq_nonneg ‖fstVec (x' - x)‖, sq_nonneg ‖sndVec (x' - x)‖]⟩

/-- Small-gain contraction theorem for negative feedback interconnections: if `(f₁, h₁)` and
`(f₂, h₂)` admit quadratic storage functions `V₁, V₂` with contraction rates $\alpha_1, \alpha_2
\in [0, 1)$ and incremental $\ell^2$-gains $\gamma_1, \gamma_2 \ge 0$ satisfying
$\gamma_1 \gamma_2 < 1$, then the closed-loop transition `feedbackTransition f₁ h₁ f₂ h₂` is
contracting with rate $\max(\alpha_1, \alpha_2)$ via the weighted storage
$V_1 + \lambda V_2$ where $\lambda = (\gamma_1^2 + 1) / (\gamma_2^2 + 1)$. -/
theorem feedbackSmallGain_contracting {n₁ n₂ m₁ m₂ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin n₁)}
    {h₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin m₂)}
    {f₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin n₂)}
    {h₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin m₁)}
    (V₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → ℝ)
    (V₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂) → ℝ)
    {c₁₁ c₁₂ α₁ γ₁ c₂₁ c₂₂ α₂ γ₂ : ℝ} (hc₁₁ : 0 < c₁₁) (hc₁ : c₁₁ ≤ c₁₂)
    (hV₁_lower : ∀ x₁' x₁, c₁₁ * ‖x₁' - x₁‖ ^ 2 ≤ V₁ x₁' x₁)
    (hV₁_upper : ∀ x₁' x₁, V₁ x₁' x₁ ≤ c₁₂ * ‖x₁' - x₁‖ ^ 2)
    (hα₁₀ : 0 ≤ α₁) (hα₁₁ : α₁ < 1) (hγ₁ : 0 ≤ γ₁)
    (hdiss₁ : ∀ x₁' x₁ u₁' u₁, V₁ (f₁ x₁' u₁') (f₁ x₁ u₁) - α₁ ^ 2 * V₁ x₁' x₁ ≤
      γ₁ ^ 2 * ‖u₁' - u₁‖ ^ 2 - ‖h₁ x₁' u₁' - h₁ x₁ u₁‖ ^ 2)
    (hc₂₁ : 0 < c₂₁) (hc₂ : c₂₁ ≤ c₂₂)
    (hV₂_lower : ∀ x₂' x₂, c₂₁ * ‖x₂' - x₂‖ ^ 2 ≤ V₂ x₂' x₂)
    (hV₂_upper : ∀ x₂' x₂, V₂ x₂' x₂ ≤ c₂₂ * ‖x₂' - x₂‖ ^ 2)
    (hα₂₀ : 0 ≤ α₂) (hα₂₁ : α₂ < 1) (hγ₂ : 0 ≤ γ₂)
    (hdiss₂ : ∀ x₂' x₂ u₂' u₂, V₂ (f₂ x₂' u₂') (f₂ x₂ u₂) - α₂ ^ 2 * V₂ x₂' x₂ ≤
      γ₂ ^ 2 * ‖u₂' - u₂‖ ^ 2 - ‖h₂ x₂' u₂' - h₂ x₂ u₂‖ ^ 2)
    (hSmallGain : γ₁ * γ₂ < 1) :
    let lam := (γ₁ ^ 2 + 1) / (γ₂ ^ 2 + 1)
    let c₁ := min c₁₁ (lam * c₂₁)
    let c₂ := max c₁₂ (lam * c₂₂)
    IsContractingStateSpace (feedbackTransition f₁ h₁ f₂ h₂)
      (Real.sqrt (c₂ / c₁)) (max α₁ α₂) := by
  dsimp only []
  have hh₁ := readout_lipschitz_of_diss f₁ h₁ V₁ hc₁₁ hγ₁ hV₁_lower hV₁_upper hdiss₁
  have hh₂ := readout_lipschitz_of_diss f₂ h₂ V₂ hc₂₁ hγ₂ hV₂_lower hV₂_upper hdiss₂
  set lam : ℝ := (γ₁ ^ 2 + 1) / (γ₂ ^ 2 + 1); have hden : 0 < γ₂ ^ 2 + 1 := by positivity
  have hlam : 0 < lam := div_pos (by positivity) hden
  have hsg2 : (γ₁ * γ₂) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hγ₁ hγ₂]
  have hγ₁_lam : γ₁ ^ 2 ≤ lam := (le_div_iff₀ hden).mpr (by nlinarith)
  have hlam_γ₂ : lam * γ₂ ^ 2 ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hden]; nlinarith
  let V : EuclideanSpace ℝ (Fin (n₁ + n₂)) → EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℝ :=
    fun x' x ↦ V₁ (fstVec x') (fstVec x) + lam * V₂ (sndVec x') (sndVec x)
  have hVb := weightedStorage_bounds V₁ V₂ hlam hV₁_lower hV₁_upper hV₂_lower hV₂_upper
  refine contractingStateSpace_of_lyapunov (feedbackTransition f₁ h₁ f₂ h₂) V
    (lt_min hc₁₁ (mul_pos hlam hc₂₁)) ((min_le_min hc₁ (mul_le_mul_of_nonneg_left hc₂
      hlam.le)).trans min_le_max) (fun x' x ↦ (hVb x' x).1) (fun x' x ↦ (hVb x' x).2)
    (le_max_of_le_left hα₁₀) (max_lt hα₁₁ hα₂₁) fun x' x w ↦ ?_
  obtain ⟨hu₁, hu₂⟩ := feedbackLoopInputs_spec h₁ h₂ hγ₁ hh₁ hγ₂ hh₂ hSmallGain x w
  obtain ⟨hu₁', hu₂'⟩ := feedbackLoopInputs_spec h₁ h₂ hγ₁ hh₁ hγ₂ hh₂ hSmallGain x' w
  set u := feedbackLoopInputs h₁ h₂ x w; set u' := feedbackLoopInputs h₁ h₂ x' w
  set dy₁ := h₁ (fstVec x') u'.1 - h₁ (fstVec x) u.1
  set dy₂ := h₂ (sndVec x') u'.2 - h₂ (sndVec x) u.2
  have hd1 := hdiss₁ (fstVec x') (fstVec x) u'.1 u.1
  have hd2 := hdiss₂ (sndVec x') (sndVec x) u'.2 u.2
  rw [show u'.1 - u.1 = -dy₂ by rw [hu₁', hu₁]; simp [dy₂], norm_neg] at hd1
  rw [show u'.2 - u.2 = dy₁ by rw [hu₂', hu₂]; simp [dy₁]] at hd2
  have ha1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα₁₀ (le_max_left α₁ α₂) 2)
    (le_trans (mul_nonneg hc₁₁.le (sq_nonneg _)) (hV₁_lower (fstVec x') (fstVec x)))
  have ha2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hα₂₀ (le_max_right α₁ α₂) 2)
    (le_trans (mul_nonneg hc₂₁.le (sq_nonneg _)) (hV₂_lower (sndVec x') (sndVec x)))) hlam.le
  have ht1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam_γ₂) (sq_nonneg ‖dy₁‖)
  have ht2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hγ₁_lam) (sq_nonneg ‖dy₂‖)
  rw [show V (feedbackTransition f₁ h₁ f₂ h₂ x' w) (feedbackTransition f₁ h₁ f₂ h₂ x w) =
    V₁ (f₁ (fstVec x') u'.1) (f₁ (fstVec x) u.1) + lam * V₂ (f₂ (sndVec x') u'.2)
      (f₂ (sndVec x) u.2) by dsimp only [V, u, u']; simp [feedbackTransition]]
  linarith [mul_le_mul_of_nonneg_left hd2 hlam.le]

end DissipationSmallGain

/-! ### 5. Non-Vacuity Witness -/

private lemma fin1_norm_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = v 0 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

private lemma fin1_inner (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  simp [PiLp.inner_apply]; ring

private example :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x u ↦ (1 / 4 : ℝ) • x + (1 / 8 : ℝ) • u
    let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x u ↦ (1 / 8 : ℝ) • x + (1 / 2 : ℝ) • u
    (∃ hInv, IsRobustlyInvertible f h hInv ∧
      IsRobustlyInvertible (cascadeTransition f h f) (cascadeReadout h h)
        (cascadeInvReadout hInv hInv) ∧
      IsContractingStateSpace (invStateTransition f hInv) 1
        (1 / 4 + (1 / 8) * (1 / 8) / (1 / 2))) ∧
    IsStateSpaceStronglyIODissipative f h (1 / 2) (1 / 2) ∧
    IsContractingStateSpace (feedbackTransition f h f h) 1 (3 / 4) ∧
    (∃! xStar, f xStar 0 = xStar) := by
  let f := fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) • x + (1 / 8 : ℝ) • u
  let h := fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 8 : ℝ) • x + (1 / 2 : ℝ) • u
  let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x' x ↦ ‖x' - x‖ ^ 2
  have hdiss : ∀ x' x u' u, V (f x' u') (f x u) - (3 / 4 : ℝ) ^ 2 * V x' x ≤
      2 * ⟪h x' u' - h x u, u' - u⟫_ℝ - (1 / 2 : ℝ) * ‖u' - u‖ ^ 2 -
        (1 / 2 : ℝ) * ‖h x' u' - h x u‖ ^ 2 := fun x' x u' u ↦ by
    simp only [V, f, h, fin1_norm_sq, fin1_inner, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg ((x' 0 - x 0) + 4 * (u' 0 - u 0)), sq_nonneg (x' 0 - x 0),
      sq_nonneg (u' 0 - u 0)]
  have hdissSG : ∀ x' x u' u, V (f x' u') (f x u) - (3 / 4 : ℝ) ^ 2 * V x' x ≤
      (3 / 4 : ℝ) ^ 2 * ‖u' - u‖ ^ 2 - ‖h x' u' - h x u‖ ^ 2 := fun x' x u' u ↦ by
    simp only [V, f, h, fin1_norm_sq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (2 * (x' 0 - x 0) - (u' 0 - u 0)), sq_nonneg (x' 0 - x 0),
      sq_nonneg (u' 0 - u 0)]
  have hhx : ∀ x x' u, ‖h x' u - h x u‖ ≤ (1 / 8 : ℝ) * ‖x' - x‖ := fun x x' u ↦ by
    rw [show h x' u - h x u = (1 / 8 : ℝ) • (x' - x) by simp [h, smul_sub],
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hVl : ∀ x' x, (1 : ℝ) * ‖x' - x‖ ^ 2 ≤ V x' x := fun _ _ ↦ by simp [V]
  have hVu : ∀ x' x, V x' x ≤ (1 : ℝ) * ‖x' - x‖ ^ 2 := fun _ _ ↦ by simp [V]
  obtain ⟨hInv, hrb⟩ := isRobustlyInvertible_of_dissipative V one_pos le_rfl hVl hVu
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdiss (by norm_num) hhx
  have hcInv := invStateTransition_contracting_of_step_lipschitz (f := f) (h := h) (hInv := hInv)
    (α := 1 / 4) (Lfu := 1 / 8) (Lhx := 1 / 8) (μhu := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrb.1 (fun x x' u u' ↦ by
      rw [show f x' u' - f x u = (1 / 4 : ℝ) • (x' - x) + (1 / 8 : ℝ) • (u' - u) by
        simp only [f, smul_sub]; abel]
      exact (norm_add_le _ _).trans (by simp [norm_smul]))
    hhx (fun x u u' ↦ by rw [show h x u' - h x u = (1 / 2 : ℝ) • (u' - u) by simp [h, smul_sub],
      norm_smul, Real.norm_of_nonneg (by norm_num)])
  have hsg := feedbackSmallGain_contracting V V one_pos le_rfl hVl hVu (by norm_num) (by norm_num)
    (by norm_num) hdissSG one_pos le_rfl hVl hVu (by norm_num) (by norm_num) (by norm_num)
    hdissSG (by norm_num)
  have hfc := dissipativeStateSpace_contracting V one_pos le_rfl hVl hVu
    (by norm_num) (by norm_num) (by norm_num) hdiss
  norm_num at hsg hfc
  exact ⟨⟨hInv, hrb, isRobustlyInvertible_cascade hrb hrb, hcInv⟩,
    dissipativeStateSpace_isStateSpaceStronglyIODissipative V (c₂ := 1) one_pos hVl hVu
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdiss,
    hsg, (existsUnique_fixedPoint_of_contracting hfc 0).1⟩

end PaperLib.Optimization
