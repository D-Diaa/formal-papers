module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Periodic-Reset Controlled Transitions, Policies, Rollouts, and Cost Definitions

This module defines the core objects of infinite-horizon discounted stochastic control with
mandatory periodic resets at elapsed age $k \ge 1$ and optional earlier resets to a distinguished
post-reset state $\zeta \in X$, parameterized directly on measurable spaces $(X, U, W)$:

1. **Post-reset pseudo-state and pseudo-age** (`ProbabilityTheory.pseudoState`,
   `ProbabilityTheory.pseudoAge`): branchwise definitions $\xi_\zeta(x, r)$ and $\tau(t, r)$, real
   module affine formula (`ProbabilityTheory.pseudoState_eq_affine`), and real-cast multiplicative
   formula (`ProbabilityTheory.cast_pseudoAge_eq_mul`).
2. **Causal and stationary Markov reset policies and rollouts**
   (`ProbabilityTheory.CausalResetPolicy`, `ProbabilityTheory.StationaryResetPolicy`):
   disturbance-adapted policies with one-epoch shift `ProbabilityTheory.CausalResetPolicy.shift`,
   stationary policies with causal embedding `ProbabilityTheory.CausalResetPolicy.ofStationary`,
   pathwise and finite-prefix rollouts (`ProbabilityTheory.resetRollout`,
   `ProbabilityTheory.resetRolloutFin`, `ProbabilityTheory.stationaryResetRolloutFin`), and
   single-epoch realized costs (`ProbabilityTheory.resetStepRealizedCost`).
3. **Cost regularity, expected discounted costs, and policy admissibility**
   (`ProbabilityTheory.IsExpectationBoundedReset`, `ProbabilityTheory.IsIntegrableCoreReset`,
   `ProbabilityTheory.IsMeasurablePeriodicReset`, `ProbabilityTheory.expectedEpochCost`,
   `ProbabilityTheory.expectedFiniteResetCost`, `ProbabilityTheory.expectedInfiniteResetCost`,
   `ProbabilityTheory.IsAdmissibleCausalResetAt`, `ProbabilityTheory.IsAdmissibleCausalResetPolicy`,
   `ProbabilityTheory.IsAdmissibleStationaryResetPolicy`): core predicates, recursive expected
   costs, and one-epoch shift closure of local causal admissibility.

## Main declarations

* `ProbabilityTheory.pseudoState`, `ProbabilityTheory.pseudoAge`: post-reset pseudo-state and age.
* `ProbabilityTheory.CausalResetPolicy`, `ProbabilityTheory.StationaryResetPolicy`,
  `ProbabilityTheory.CausalResetPolicy.shift`, `ProbabilityTheory.CausalResetPolicy.ofStationary`:
  causal and stationary Markov reset policies, one-epoch shift, and causal embedding.
* `ProbabilityTheory.resetRollout`, `ProbabilityTheory.resetRolloutFin`,
  `ProbabilityTheory.stationaryResetRolloutFin`, `ProbabilityTheory.resetStepRealizedCost`:
  pathwise and finite-prefix state-age rollouts and single-epoch realized cost $C_n$.
* `ProbabilityTheory.IsExpectationBoundedReset`, `ProbabilityTheory.IsIntegrableCoreReset`,
  `ProbabilityTheory.IsMeasurablePeriodicReset`: cost-regularity and joint measurability predicates.
* `ProbabilityTheory.expectedEpochCost`, `ProbabilityTheory.expectedFiniteResetCost`,
  `ProbabilityTheory.expectedInfiniteResetCost`: single-epoch, $N$-epoch, and infinite-horizon
  expected discounted costs.
* `ProbabilityTheory.IsAdmissibleCausalResetAt`, `ProbabilityTheory.IsAdmissibleCausalResetPolicy`,
  `ProbabilityTheory.IsAdmissibleStationaryResetPolicy`: causal and stationary policy admissibility.
* `ProbabilityTheory.exists_nontrivial_isExpectationBoundedReset`,
  `ProbabilityTheory.exists_not_isExpectationBoundedReset`,
  `ProbabilityTheory.exists_nontrivial_isIntegrableCoreReset`,
  `ProbabilityTheory.exists_not_isIntegrableCoreReset`,
  `ProbabilityTheory.exists_nontrivial_isAdmissibleCausalResetAt`,
  `ProbabilityTheory.exists_not_isAdmissibleCausalResetAt`,
  `ProbabilityTheory.exists_nontrivial_isAdmissibleCausalResetPolicy`,
  `ProbabilityTheory.exists_not_isAdmissibleCausalResetPolicy`,
  `ProbabilityTheory.exists_nontrivial_isAdmissibleStationaryResetPolicy`,
  `ProbabilityTheory.exists_not_isAdmissibleStationaryResetPolicy`,
  `ProbabilityTheory.exists_nontrivial_isMeasurablePeriodicReset`,
  `ProbabilityTheory.exists_not_isMeasurablePeriodicReset`: nontrivial positive and negative
  non-vacuity witnesses for all six periodic-reset predicates.
-/

@[expose] public section

namespace ProbabilityTheory

/-- Post-reset pseudo-state $\xi_\zeta(x, r)$ equal to $\zeta$ when $r = \mathrm{true}$ and to $x$
when $r = \mathrm{false}$. -/
def pseudoState {X : Type*} (ζ x : X) (r : Bool) : X := if r then ζ else x

/-- Definitional formula for `pseudoState ζ x r`. -/
lemma pseudoState_def {X : Type*} (ζ x : X) (r : Bool) :
    pseudoState ζ x r = if r then ζ else x := rfl

/-- Resetting (`r = true`) sends the pseudo-state to the reset state $\zeta$. -/
@[simp, grind =] lemma pseudoState_true {X : Type*} (ζ x : X) : pseudoState ζ x true = ζ := rfl

/-- Not resetting (`r = false`) leaves the state $x$ unchanged. -/
@[simp, grind =] lemma pseudoState_false {X : Type*} (ζ x : X) : pseudoState ζ x false = x := rfl

/-- At the reset state $x = \zeta$, `pseudoState ζ ζ r` equals $\zeta$ for either reset choice. -/
@[simp, grind =] lemma pseudoState_self {X : Type*} (ζ : X) (r : Bool) :
    pseudoState ζ ζ r = ζ := by cases r <;> rfl

/-- Closure of a state subset $S$ under `pseudoState` whenever $\zeta \in S$ and $x \in S$. -/
lemma pseudoState_mem {X : Type*} {S : Set X} {ζ x : X} (hζ : ζ ∈ S) (hx : x ∈ S) (r : Bool) :
    pseudoState ζ x r ∈ S := by cases r <;> [exact hx; exact hζ]

/-- In any real module $E$, `pseudoState ζ x r` equals $(1 - \mathbf{1}_r)\cdot x +
\mathbf{1}_r \cdot \zeta$. -/
theorem pseudoState_eq_affine {E : Type*} [AddCommMonoid E] [Module ℝ E] (ζ x : E) (r : Bool) :
    pseudoState ζ x r =
      (1 - if r then (1 : ℝ) else 0) • x + (if r then (1 : ℝ) else 0) • ζ := by
  cases r <;> simp

/-- Post-reset pseudo-age $\tau(t, r) \in \mathbb{N}$ equal to $0$ when $r = \mathrm{true}$ and to
$t$ when $r = \mathrm{false}$. -/
def pseudoAge (t : ℕ) (r : Bool) : ℕ := if r then 0 else t

/-- Definitional formula for `pseudoAge t r`. -/
lemma pseudoAge_def (t : ℕ) (r : Bool) : pseudoAge t r = if r then 0 else t := rfl

/-- Resetting (`r = true`) resets the elapsed age to `0`. -/
@[simp, grind =] lemma pseudoAge_true (t : ℕ) : pseudoAge t true = 0 := rfl

/-- Not resetting (`r = false`) preserves the elapsed age `t`. -/
@[simp, grind =] lemma pseudoAge_false (t : ℕ) : pseudoAge t false = t := rfl

/-- At age `0`, `pseudoAge 0 r` equals `0` for either reset choice. -/
@[simp, grind =] lemma pseudoAge_zero (r : Bool) : pseudoAge 0 r = 0 := by cases r <;> rfl

/-- The post-reset pseudo-age never exceeds the pre-reset elapsed age: $\tau(t, r) \le t$. -/
lemma pseudoAge_le (t : ℕ) (r : Bool) : pseudoAge t r ≤ t := by
  cases r <;> [exact le_rfl; exact Nat.zero_le t]

/-- In $\mathbb{R}$, the cast of `pseudoAge t r` equals $(1 - \mathbf{1}_r)\,t$, matching
$\tau(t, r) = (1 - r)\,t$. -/
theorem cast_pseudoAge_eq_mul (t : ℕ) (r : Bool) :
    ((pseudoAge t r : ℕ) : ℝ) = (1 - if r then (1 : ℝ) else 0) * (t : ℝ) := by
  cases r <;> simp

/-- A causal disturbance-adapted reset policy $\pi = (r_{\pi, n}, u_{\pi, n})_{n \in \mathbb{N}}$
mapping initial state-age pairs $(x_0, t_0)$ and disturbance prefixes $w_{0:n-1} : \mathrm{Fin}\,n
\to W$ to reset decisions and control actions. -/
@[ext]
structure CausalResetPolicy (X U W : Type*) where
  /-- Epoch-$n$ reset decision rule $r_{\pi, n}(x_0, t_0, w_{0:n-1}) \in \mathrm{Bool}$. -/
  reset : X → ℕ → ∀ n : ℕ, (Fin n → W) → Bool
  /-- Epoch-$n$ post-reset control rule $u_{\pi, n}(x_0, t_0, w_{0:n-1}) \in U$. -/
  control : X → ℕ → ∀ n : ℕ, (Fin n → W) → U

/-- A stationary Markov reset policy $(r_\pi, u_\pi)$ on state space $X$, elapsed age $\mathbb{N}$,
and control space $U$. -/
@[ext]
structure StationaryResetPolicy (X U : Type*) where
  /-- Stationary reset indicator $r_\pi(x, t) \in \mathrm{Bool}$. -/
  reset : X → ℕ → Bool
  /-- Stationary post-reset control rule $u_\pi(x, t) \in U$. -/
  control : X → ℕ → U

section PoliciesAndRollout

variable {X U W : Type*}

/-- One-epoch shift $\pi^{(x_0, t_0, w_0)}$ of a `CausalResetPolicy` after observing $(x_0, t_0)$
and initial disturbance $w_0 \in W$. -/
@[simps]
def CausalResetPolicy.shift (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) (w₀ : W) :
    CausalResetPolicy X U W where
  reset _ _ n v := π.reset x₀ t₀ (n + 1) (Fin.cons w₀ v)
  control _ _ n v := π.control x₀ t₀ (n + 1) (Fin.cons w₀ v)

/-- Definitional formula for `CausalResetPolicy.shift π x₀ t₀ w₀`. -/
lemma CausalResetPolicy.shift_def (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) (w₀ : W) :
    π.shift x₀ t₀ w₀ = ⟨fun _ _ n v ↦ π.reset x₀ t₀ (n + 1) (Fin.cons w₀ v),
      fun _ _ n v ↦ π.control x₀ t₀ (n + 1) (Fin.cons w₀ v)⟩ := rfl

/-- Finite-prefix state-age rollout $(x_n(v), t_n(v)) \in X \times \mathbb{N}$ along disturbance
prefix $v : \mathrm{Fin}\,n \to W$. -/
def resetRolloutFin (ζ : X) (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) : ∀ n : ℕ, (Fin n → W) → X × ℕ
  | 0, _ => (x₀, t₀)
  | n + 1, v =>
    let vInit : Fin n → W := fun i ↦ v i.castSucc
    let xt := resetRolloutFin ζ h π x₀ t₀ n vInit
    let r := π.reset x₀ t₀ n vInit
    (h (pseudoState ζ xt.1 r) (pseudoAge xt.2 r) (π.control x₀ t₀ n vInit) (v (Fin.last n)),
      pseudoAge xt.2 r + 1)

/-- Base case of `resetRolloutFin` at epoch `0`, returning the initial state-age pair `(x₀, t₀)`. -/
@[simp, grind =]
lemma resetRolloutFin_zero (ζ : X) (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) (v : Fin 0 → W) : resetRolloutFin ζ h π x₀ t₀ 0 v = (x₀, t₀) := rfl

/-- One-step recursion of `resetRolloutFin` at epoch `n + 1`. -/
@[simp, grind =]
lemma resetRolloutFin_succ (ζ : X) (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) (n : ℕ) (v : Fin (n + 1) → W) :
    resetRolloutFin ζ h π x₀ t₀ (n + 1) v =
      (h (pseudoState ζ (resetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).1
          (π.reset x₀ t₀ n (fun i ↦ v i.castSucc)))
        (pseudoAge (resetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2
          (π.reset x₀ t₀ n (fun i ↦ v i.castSucc)))
        (π.control x₀ t₀ n (fun i ↦ v i.castSucc)) (v (Fin.last n)),
        pseudoAge (resetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2
          (π.reset x₀ t₀ n (fun i ↦ v i.castSucc)) + 1) := rfl

/-- Pathwise state-age rollout $(x_n, t_n)_{n \in \mathbb{N}}$ generated from $(x_0, t_0)$ along
$\omega : \mathbb{N} \to W$ under reset state $\zeta$, transition $h$, and causal policy $\pi$. -/
def resetRollout (ζ : X) (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) (ω : ℕ → W) (n : ℕ) : X × ℕ :=
  resetRolloutFin ζ h π x₀ t₀ n (fun i : Fin n ↦ ω i.1)

/-- Definitional formula for `resetRollout` in terms of `resetRolloutFin`. -/
lemma resetRollout_def (ζ : X) (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) (ω : ℕ → W) (n : ℕ) :
    resetRollout ζ h π x₀ t₀ ω n = resetRolloutFin ζ h π x₀ t₀ n (fun i : Fin n ↦ ω i.1) := rfl

/-- Base case of `resetRollout` at epoch `0`, returning `(x₀, t₀)`. -/
@[simp, grind =]
lemma resetRollout_zero (ζ : X) (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) (ω : ℕ → W) : resetRollout ζ h π x₀ t₀ ω 0 = (x₀, t₀) := rfl

/-- One-step recursion of `resetRollout` at epoch `n + 1` along sample path `ω`. -/
@[simp, grind =]
lemma resetRollout_succ (ζ : X) (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) (ω : ℕ → W) (n : ℕ) :
    resetRollout ζ h π x₀ t₀ ω (n + 1) =
      let xt := resetRollout ζ h π x₀ t₀ ω n
      let r := π.reset x₀ t₀ n (fun i : Fin n ↦ ω i.1)
      (h (pseudoState ζ xt.1 r) (pseudoAge xt.2 r) (π.control x₀ t₀ n (fun i : Fin n ↦ ω i.1))
        (ω n), pseudoAge xt.2 r + 1) := by
  simp only [resetRollout_def, resetRolloutFin_succ, Fin.val_castSucc, Fin.val_last]

private lemma fin_cons_castSucc_eq {n : ℕ} (w₀ : W) (v : Fin (n + 1) → W) :
    (fun i : Fin (n + 1) ↦ (Fin.cons w₀ v : Fin (n + 2) → W) i.castSucc) =
      Fin.cons w₀ (fun j : Fin n ↦ v j.castSucc) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

/-- One-epoch shift identity for `resetRolloutFin` along a prepended disturbance prefix
`Fin.cons w₀ v`. -/
lemma resetRolloutFin_cons (ζ : X) (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) (w₀ : W) : ∀ (n : ℕ) (v : Fin n → W),
      resetRolloutFin ζ h π x₀ t₀ (n + 1) (Fin.cons w₀ v) =
        resetRolloutFin ζ h (π.shift x₀ t₀ w₀)
          (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
            (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) n v
  | 0, v => by
    have h0 : (fun i : Fin 0 ↦ (Fin.cons w₀ v : Fin 1 → W) i.castSucc) = Fin.elim0 :=
      Subsingleton.elim _ _
    simp only [resetRolloutFin_succ, resetRolloutFin_zero, h0, Fin.cons_zero, Fin.last_zero]
  | m + 1, v => by
    rw [resetRolloutFin_succ, fin_cons_castSucc_eq, resetRolloutFin_cons ζ h π x₀ t₀ w₀ m]
    simp only [resetRolloutFin_succ, CausalResetPolicy.shift_reset,
      CausalResetPolicy.shift_control, Fin.cons_last]

/-- Closed-loop finite-prefix state-age rollout generated directly by a `StationaryResetPolicy`. -/
def stationaryResetRolloutFin (ζ : X) (h : X → ℕ → U → W → X) (π : StationaryResetPolicy X U)
    (x₀ : X) (t₀ : ℕ) : ∀ n : ℕ, (Fin n → W) → X × ℕ
  | 0, _ => (x₀, t₀)
  | n + 1, v =>
    let xt := stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)
    let r := π.reset xt.1 xt.2
    (h (pseudoState ζ xt.1 r) (pseudoAge xt.2 r) (π.control xt.1 xt.2) (v (Fin.last n)),
      pseudoAge xt.2 r + 1)

/-- Base case of `stationaryResetRolloutFin` at epoch `0`, returning `(x₀, t₀)`. -/
@[simp, grind =]
lemma stationaryResetRolloutFin_zero (ζ : X) (h : X → ℕ → U → W → X)
    (π : StationaryResetPolicy X U) (x₀ : X) (t₀ : ℕ) (v : Fin 0 → W) :
    stationaryResetRolloutFin ζ h π x₀ t₀ 0 v = (x₀, t₀) := rfl

/-- One-step recursion of `stationaryResetRolloutFin` at epoch `n + 1`. -/
@[simp, grind =]
lemma stationaryResetRolloutFin_succ (ζ : X) (h : X → ℕ → U → W → X)
    (π : StationaryResetPolicy X U) (x₀ : X) (t₀ : ℕ) (n : ℕ) (v : Fin (n + 1) → W) :
    stationaryResetRolloutFin ζ h π x₀ t₀ (n + 1) v =
      (h (pseudoState ζ (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).1
          (π.reset (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).1
            (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2))
        (pseudoAge (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2
          (π.reset (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).1
            (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2))
        (π.control (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).1
          (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2) (v (Fin.last n)),
        pseudoAge (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2
          (π.reset (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).1
            (stationaryResetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2) + 1) := rfl

/-- Causal embedding of a `StationaryResetPolicy` by evaluating $(r_\pi, u_\pi)$ along
`stationaryResetRolloutFin`. -/
@[simps]
def CausalResetPolicy.ofStationary (ζ : X) (h : X → ℕ → U → W → X)
    (π : StationaryResetPolicy X U) : CausalResetPolicy X U W where
  reset x₀ t₀ n v :=
    π.reset (stationaryResetRolloutFin ζ h π x₀ t₀ n v).1
      (stationaryResetRolloutFin ζ h π x₀ t₀ n v).2
  control x₀ t₀ n v :=
    π.control (stationaryResetRolloutFin ζ h π x₀ t₀ n v).1
      (stationaryResetRolloutFin ζ h π x₀ t₀ n v).2

/-- Definitional formula for `CausalResetPolicy.ofStationary ζ h π`. -/
lemma CausalResetPolicy.ofStationary_def (ζ : X) (h : X → ℕ → U → W → X)
    (π : StationaryResetPolicy X U) :
    CausalResetPolicy.ofStationary ζ h π =
      ⟨fun x₀ t₀ n v ↦ π.reset (stationaryResetRolloutFin ζ h π x₀ t₀ n v).1
          (stationaryResetRolloutFin ζ h π x₀ t₀ n v).2,
        fun x₀ t₀ n v ↦ π.control (stationaryResetRolloutFin ζ h π x₀ t₀ n v).1
          (stationaryResetRolloutFin ζ h π x₀ t₀ n v).2⟩ := rfl

/-- The causal rollout of `CausalResetPolicy.ofStationary ζ h π` coincides with
`stationaryResetRolloutFin`. -/
@[simp, grind =]
lemma resetRolloutFin_ofStationary (ζ : X) (h : X → ℕ → U → W → X)
    (π : StationaryResetPolicy X U) (x₀ : X) (t₀ : ℕ) : ∀ (n : ℕ) (v : Fin n → W),
      resetRolloutFin ζ h (CausalResetPolicy.ofStationary ζ h π) x₀ t₀ n v =
        stationaryResetRolloutFin ζ h π x₀ t₀ n v
  | 0, _ => rfl
  | n + 1, v => by
    rw [resetRolloutFin_succ, resetRolloutFin_ofStationary ζ h π x₀ t₀ n,
      stationaryResetRolloutFin_succ]; rfl

/-- One-epoch Markov shift identity for `stationaryResetRolloutFin` along `Fin.cons w₀ u`. -/
lemma stationaryResetRolloutFin_cons (ζ : X) (h : X → ℕ → U → W → X)
    (π : StationaryResetPolicy X U) (x₀ : X) (t₀ : ℕ) (w₀ : W) : ∀ (m : ℕ) (u : Fin m → W),
      stationaryResetRolloutFin ζ h π x₀ t₀ (m + 1) (Fin.cons w₀ u) =
        stationaryResetRolloutFin ζ h π
          (h (pseudoState ζ x₀ (π.reset x₀ t₀)) (pseudoAge t₀ (π.reset x₀ t₀))
            (π.control x₀ t₀) w₀) (pseudoAge t₀ (π.reset x₀ t₀) + 1) m u
  | 0, u => by simp only [stationaryResetRolloutFin_succ, stationaryResetRolloutFin_zero,
      Fin.last_zero, Fin.cons_zero]
  | m + 1, u => by
    rw [stationaryResetRolloutFin_succ, fin_cons_castSucc_eq,
      stationaryResetRolloutFin_cons ζ h π x₀ t₀ w₀ m]
    simp only [stationaryResetRolloutFin_succ, Fin.cons_last]

/-- Realized epoch-$n$ cost $C_n(\pi, x_0, t_0; v) = g(\xi_n, \tau_n, u_n, w_n) +
r_n\,s(x_n, t_n, w_n)$ along disturbance prefix $v : \mathrm{Fin}\,(n + 1) \to W$. -/
def resetStepRealizedCost (ζ : X) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
    (s : X → ℕ → W → ℝ) (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) (n : ℕ)
    (v : Fin (n + 1) → W) : ℝ :=
  let vInit : Fin n → W := fun i ↦ v i.castSucc
  let xt := resetRolloutFin ζ h π x₀ t₀ n vInit
  let r := π.reset x₀ t₀ n vInit
  g (pseudoState ζ xt.1 r) (pseudoAge xt.2 r) (π.control x₀ t₀ n vInit) (v (Fin.last n)) +
    if r then s xt.1 xt.2 (v (Fin.last n)) else 0

/-- Evaluation formula for `resetStepRealizedCost` at epoch `n` and disturbance prefix `v`. -/
@[simp, grind =]
lemma resetStepRealizedCost_apply (ζ : X) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
    (s : X → ℕ → W → ℝ) (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) (n : ℕ)
    (v : Fin (n + 1) → W) :
    resetStepRealizedCost ζ h g s π x₀ t₀ n v =
      g (pseudoState ζ (resetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).1
          (π.reset x₀ t₀ n (fun i ↦ v i.castSucc)))
        (pseudoAge (resetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2
          (π.reset x₀ t₀ n (fun i ↦ v i.castSucc)))
        (π.control x₀ t₀ n (fun i ↦ v i.castSucc)) (v (Fin.last n)) +
        if π.reset x₀ t₀ n (fun i ↦ v i.castSucc) then
          s (resetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).1
            (resetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2 (v (Fin.last n))
        else 0 := rfl

/-- Along an infinite sample path $\omega : \mathbb{N} \to W$, `resetStepRealizedCost` evaluates
$g$ and $s$ along `resetRollout`. -/
theorem resetStepRealizedCost_prefix (ζ : X) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
    (s : X → ℕ → W → ℝ) (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) (ω : ℕ → W) (n : ℕ) :
    resetStepRealizedCost ζ h g s π x₀ t₀ n (fun i : Fin (n + 1) ↦ ω i.1) =
      let xt := resetRollout ζ h π x₀ t₀ ω n
      let r := π.reset x₀ t₀ n (fun i : Fin n ↦ ω i.1)
      g (pseudoState ζ xt.1 r) (pseudoAge xt.2 r) (π.control x₀ t₀ n (fun i : Fin n ↦ ω i.1))
        (ω n) + if r then s xt.1 xt.2 (ω n) else 0 := by
  simp only [resetStepRealizedCost_apply, resetRollout_def, Fin.val_castSucc, Fin.val_last]

/-- One-epoch shift identity for `resetStepRealizedCost` along `Fin.cons w₀ v`. -/
lemma resetStepRealizedCost_cons (ζ : X) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
    (s : X → ℕ → W → ℝ) (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) (w₀ : W) (n : ℕ)
    (v : Fin (n + 1) → W) :
    resetStepRealizedCost ζ h g s π x₀ t₀ (n + 1) (Fin.cons w₀ v) =
      resetStepRealizedCost ζ h g s (π.shift x₀ t₀ w₀)
        (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
        (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) n v := by
  simp only [resetStepRealizedCost_apply, fin_cons_castSucc_eq, resetRolloutFin_cons,
    CausalResetPolicy.shift_reset, CausalResetPolicy.shift_control, Fin.cons_last]

/-- One-epoch Markov shift identity for `resetStepRealizedCost` under a stationary policy embedded
via `CausalResetPolicy.ofStationary`. -/
lemma resetStepRealizedCost_ofStationary_cons (ζ : X) (h : X → ℕ → U → W → X)
    (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (π : StationaryResetPolicy X U)
    (x₀ : X) (t₀ : ℕ) (w₀ : W) (n : ℕ) (v : Fin (n + 1) → W) :
    resetStepRealizedCost ζ h g s (CausalResetPolicy.ofStationary ζ h π) x₀ t₀ (n + 1)
        (Fin.cons w₀ v) =
      resetStepRealizedCost ζ h g s (CausalResetPolicy.ofStationary ζ h π)
        (h (pseudoState ζ x₀ (π.reset x₀ t₀)) (pseudoAge t₀ (π.reset x₀ t₀))
          (π.control x₀ t₀) w₀) (pseudoAge t₀ (π.reset x₀ t₀) + 1) n v := by
  rw [resetStepRealizedCost_apply, fin_cons_castSucc_eq]
  simp only [resetStepRealizedCost_apply, resetRolloutFin_ofStationary,
    CausalResetPolicy.ofStationary_reset, CausalResetPolicy.ofStationary_control,
    stationaryResetRolloutFin_cons, Fin.cons_last]

/-- Nonnegativity of `resetStepRealizedCost` whenever both stage cost `g` and reset cost `s` are
pointwise nonnegative. -/
lemma resetStepRealizedCost_nonneg {ζ : X} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ}
    {s : X → ℕ → W → ℝ} (hg : ∀ ξ τ u w, 0 ≤ g ξ τ u w) (hs : ∀ x t w, 0 ≤ s x t w)
    (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) (n : ℕ) (v : Fin (n + 1) → W) :
    0 ≤ resetStepRealizedCost ζ h g s π x₀ t₀ n v := by
  rw [resetStepRealizedCost_apply]; refine add_nonneg (hg _ _ _ _) ?_
  split_ifs <;> [exact hs _ _ _; exact le_rfl]

end PoliciesAndRollout

section CostBounds

open MeasureTheory

variable {X U W : Type*} [MeasurableSpace W]

/-- $\mu$-expectation-bounded regularity on $S$: there exists $C \ge 0$ such that
$w \mapsto g(\xi, \tau, u, w)$ and $w \mapsto s(x, t, w)$ are $\mu$-integrable with integrals at
most $C$ for all $\xi, x \in S$, $0 \le \tau < k$, $u \in U_0(\xi, \tau)$, and $0 \le t \le k$. -/
def IsExpectationBoundedReset (μ : Measure W) (S : Set X) (k : ℕ) (U₀ : X → ℕ → Set U)
    (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ ξ ∈ S, ∀ τ < k, ∀ u ∈ U₀ ξ τ,
      Integrable (fun w : W ↦ g ξ τ u w) μ ∧ (∫ w : W, g ξ τ u w ∂μ) ≤ C) ∧
    (∀ x ∈ S, ∀ t ≤ k,
      Integrable (fun w : W ↦ s x t w) μ ∧ (∫ w : W, s x t w ∂μ) ≤ C)

/-- Characterization of `IsExpectationBoundedReset` by a uniform $\mu$-integral bound on stage and
reset costs. -/
@[simp, grind =]
lemma isExpectationBoundedReset_iff {μ : Measure W} {S : Set X} {k : ℕ} {U₀ : X → ℕ → Set U}
    {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ} :
    IsExpectationBoundedReset μ S k U₀ g s ↔
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ ξ ∈ S, ∀ τ < k, ∀ u ∈ U₀ ξ τ,
          Integrable (fun w : W ↦ g ξ τ u w) μ ∧ (∫ w : W, g ξ τ u w ∂μ) ≤ C) ∧
        (∀ x ∈ S, ∀ t ≤ k,
          Integrable (fun w : W ↦ s x t w) μ ∧ (∫ w : W, s x t w ∂μ) ≤ C) := Iff.rfl

/-- $\mu$-integrable-core regularity on $S$: there exists a nonnegative $B \in L^1(\mu)$ dominating
$g(\xi, \tau, u, w)$ and $s(x, t, w)$ pointwise on $S$. -/
def IsIntegrableCoreReset (μ : Measure W) (S : Set X) (k : ℕ) (U₀ : X → ℕ → Set U)
    (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) : Prop :=
  ∃ B : W → ℝ, Integrable B μ ∧ (∀ w : W, 0 ≤ B w) ∧
    (∀ ξ ∈ S, ∀ τ < k, ∀ u ∈ U₀ ξ τ, ∀ w : W, g ξ τ u w ≤ B w) ∧
    (∀ x ∈ S, ∀ t ≤ k, ∀ w : W, s x t w ≤ B w)

/-- Characterization of `IsIntegrableCoreReset` by a nonnegative $\mu$-integrable dominating
envelope $B$. -/
@[simp, grind =]
lemma isIntegrableCoreReset_iff {μ : Measure W} {S : Set X} {k : ℕ} {U₀ : X → ℕ → Set U}
    {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ} :
    IsIntegrableCoreReset μ S k U₀ g s ↔
      ∃ B : W → ℝ, Integrable B μ ∧ (∀ w : W, 0 ≤ B w) ∧
        (∀ ξ ∈ S, ∀ τ < k, ∀ u ∈ U₀ ξ τ, ∀ w : W, g ξ τ u w ≤ B w) ∧
        (∀ x ∈ S, ∀ t ≤ k, ∀ w : W, s x t w ≤ B w) := Iff.rfl

/-- Expected single-epoch realized cost $c_n(\pi, x_0, t_0)$ under disturbance law $\mu$, defined
recursively via the one-epoch shifted policy $\pi^{(x_0, t_0, w_0)}$. -/
noncomputable def expectedEpochCost (μ : Measure W) (ζ : X) (h : X → ℕ → U → W → X)
    (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) :
    ℕ → CausalResetPolicy X U W → X → ℕ → ℝ
  | 0, π, x₀, t₀ =>
    let r₀ := π.reset x₀ t₀ 0 Fin.elim0
    ∫ w₀, (g (pseudoState ζ x₀ r₀) (pseudoAge t₀ r₀) (π.control x₀ t₀ 0 Fin.elim0) w₀ +
      if r₀ then s x₀ t₀ w₀ else 0) ∂μ
  | n + 1, π, x₀, t₀ =>
    let r₀ := π.reset x₀ t₀ 0 Fin.elim0
    ∫ w₀, expectedEpochCost μ ζ h g s n (π.shift x₀ t₀ w₀)
      (h (pseudoState ζ x₀ r₀) (pseudoAge t₀ r₀) (π.control x₀ t₀ 0 Fin.elim0) w₀)
      (pseudoAge t₀ r₀ + 1) ∂μ

/-- Base case $c_0(\pi, x_0, t_0)$ of `expectedEpochCost` at epoch `0`. -/
@[simp, grind =]
lemma expectedEpochCost_zero (μ : Measure W) (ζ : X) (h : X → ℕ → U → W → X)
    (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) :
    expectedEpochCost μ ζ h g s 0 π x₀ t₀ =
      ∫ w₀, (g (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀ +
        if π.reset x₀ t₀ 0 Fin.elim0 then s x₀ t₀ w₀ else 0) ∂μ := rfl

/-- Inductive step $c_{n+1}(\pi, x_0, t_0)$ of `expectedEpochCost` via the shifted policy. -/
@[simp, grind =]
lemma expectedEpochCost_succ (μ : Measure W) (ζ : X) (h : X → ℕ → U → W → X)
    (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (n : ℕ) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) :
    expectedEpochCost μ ζ h g s (n + 1) π x₀ t₀ =
      ∫ w₀, expectedEpochCost μ ζ h g s n (π.shift x₀ t₀ w₀)
        (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
        (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) ∂μ := rfl

/-- $N$-epoch expected discounted cost $J_{\pi, N}(x_0, t_0)$ under disturbance law $\mu$ and
discount factor $\gamma \in \mathbb{R}$. -/
noncomputable def expectedFiniteResetCost (μ : Measure W) (ζ : X) (γ : ℝ)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) :
    ℕ → CausalResetPolicy X U W → X → ℕ → ℝ
  | 0, _, _, _ => 0
  | N + 1, π, x₀, t₀ =>
    let r₀ := π.reset x₀ t₀ 0 Fin.elim0
    expectedEpochCost μ ζ h g s 0 π x₀ t₀ +
      γ * ∫ w₀, expectedFiniteResetCost μ ζ γ h g s N (π.shift x₀ t₀ w₀)
        (h (pseudoState ζ x₀ r₀) (pseudoAge t₀ r₀) (π.control x₀ t₀ 0 Fin.elim0) w₀)
        (pseudoAge t₀ r₀ + 1) ∂μ

/-- Base case $J_{\pi, 0}(x_0, t_0) = 0$ of `expectedFiniteResetCost` at horizon `0`. -/
@[simp, grind =]
lemma expectedFiniteResetCost_zero (μ : Measure W) (ζ : X) (γ : ℝ) (h : X → ℕ → U → W → X)
    (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) : expectedFiniteResetCost μ ζ γ h g s 0 π x₀ t₀ = 0 := rfl

/-- Recursive Bellman-style expansion of `expectedFiniteResetCost` at horizon `N + 1`. -/
@[simp, grind =]
lemma expectedFiniteResetCost_succ (μ : Measure W) (ζ : X) (γ : ℝ) (h : X → ℕ → U → W → X)
    (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (N : ℕ) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) :
    expectedFiniteResetCost μ ζ γ h g s (N + 1) π x₀ t₀ =
      expectedEpochCost μ ζ h g s 0 π x₀ t₀ +
        γ * ∫ w₀, expectedFiniteResetCost μ ζ γ h g s N (π.shift x₀ t₀ w₀)
          (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
            (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) ∂μ := rfl

/-- Infinite-horizon expected discounted cost
$J_\pi(x_0, t_0) = \sum_{n=0}^\infty \gamma^n c_n(\pi, x_0, t_0)$. -/
noncomputable def expectedInfiniteResetCost (μ : Measure W) (ζ : X) (γ : ℝ)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ)
    (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) : ℝ :=
  ∑' n : ℕ, γ ^ n * expectedEpochCost μ ζ h g s n π x₀ t₀

/-- Series evaluation formula for `expectedInfiniteResetCost` at policy `π` and `(x₀, t₀)`. -/
@[simp, grind =]
lemma expectedInfiniteResetCost_apply (μ : Measure W) (ζ : X) (γ : ℝ) (h : X → ℕ → U → W → X)
    (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (π : CausalResetPolicy X U W)
    (x₀ : X) (t₀ : ℕ) :
    expectedInfiniteResetCost μ ζ γ h g s π x₀ t₀ =
      ∑' n : ℕ, γ ^ n * expectedEpochCost μ ζ h g s n π x₀ t₀ := rfl

/-- Nonnegativity of `expectedEpochCost` whenever both stage cost `g` and reset cost `s` are
pointwise nonnegative. -/
lemma expectedEpochCost_nonneg {μ : Measure W} {ζ : X} {h : X → ℕ → U → W → X}
    {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}
    (hg : ∀ ξ τ u w, 0 ≤ g ξ τ u w) (hs : ∀ x t w, 0 ≤ s x t w)
    (n : ℕ) (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) :
    0 ≤ expectedEpochCost μ ζ h g s n π x₀ t₀ := by
  induction n generalizing π x₀ t₀ with
  | zero =>
    rw [expectedEpochCost_zero]; refine integral_nonneg fun _ ↦ add_nonneg (hg _ _ _ _) ?_
    split_ifs <;> [exact hs _ _ _; exact le_rfl]
  | succ _ ih => exact integral_nonneg fun _ ↦ ih _ _ _

end CostBounds

section CausalAdmissibility

variable {X U W : Type*} [MeasurableSpace U] [MeasurableSpace W]

/-- Local admissibility of a `CausalResetPolicy` from $(x_0, t_0)$: at every epoch $n$,
$r_{\pi, n}(x_0, t_0, \cdot)$ and $u_{\pi, n}(x_0, t_0, \cdot)$ are measurable on $W^n$, and every
$v \in W^n$ satisfies $t_n(v) \le k$, $\tau_n(v) < k$, and $u_n(v) \in U_0(\xi_n(v), \tau_n(v))$. -/
def IsAdmissibleCausalResetAt (ζ : X) (k : ℕ) (U₀ : X → ℕ → Set U) (h : X → ℕ → U → W → X)
    (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) : Prop :=
  ∀ n : ℕ,
    Measurable (fun v : Fin n → W ↦ π.reset x₀ t₀ n v) ∧
      Measurable (fun v : Fin n → W ↦ π.control x₀ t₀ n v) ∧
      (∀ v : Fin n → W,
        (resetRolloutFin ζ h π x₀ t₀ n v).2 ≤ k ∧
          pseudoAge (resetRolloutFin ζ h π x₀ t₀ n v).2 (π.reset x₀ t₀ n v) < k ∧
          π.control x₀ t₀ n v ∈
            U₀ (pseudoState ζ (resetRolloutFin ζ h π x₀ t₀ n v).1 (π.reset x₀ t₀ n v))
              (pseudoAge (resetRolloutFin ζ h π x₀ t₀ n v).2 (π.reset x₀ t₀ n v)))

/-- Epochwise characterization of `IsAdmissibleCausalResetAt`. -/
@[simp, grind =]
lemma isAdmissibleCausalResetAt_iff {ζ : X} {k : ℕ} {U₀ : X → ℕ → Set U}
    {h : X → ℕ → U → W → X} {π : CausalResetPolicy X U W} {x₀ : X} {t₀ : ℕ} :
    IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀ ↔
      ∀ n : ℕ,
        Measurable (fun v : Fin n → W ↦ π.reset x₀ t₀ n v) ∧
          Measurable (fun v : Fin n → W ↦ π.control x₀ t₀ n v) ∧
          (∀ v : Fin n → W,
            (resetRolloutFin ζ h π x₀ t₀ n v).2 ≤ k ∧
              pseudoAge (resetRolloutFin ζ h π x₀ t₀ n v).2 (π.reset x₀ t₀ n v) < k ∧
              π.control x₀ t₀ n v ∈
                U₀ (pseudoState ζ (resetRolloutFin ζ h π x₀ t₀ n v).1 (π.reset x₀ t₀ n v))
                  (pseudoAge (resetRolloutFin ζ h π x₀ t₀ n v).2 (π.reset x₀ t₀ n v))) := Iff.rfl

/-- Global admissibility of a `CausalResetPolicy` on $S$: `IsAdmissibleCausalResetAt` holds for
all $x_0 \in S$ and $0 \le t_0 \le k$. -/
def IsAdmissibleCausalResetPolicy (S : Set X) (ζ : X) (k : ℕ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W) : Prop :=
  ∀ x₀ ∈ S, ∀ t₀ ≤ k, IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀

/-- Characterization of `IsAdmissibleCausalResetPolicy` as local admissibility for all $x_0 \in S$
and $0 \le t_0 \le k$. -/
@[simp, grind =]
lemma isAdmissibleCausalResetPolicy_iff {S : Set X} {ζ : X} {k : ℕ} {U₀ : X → ℕ → Set U}
    {h : X → ℕ → U → W → X} {π : CausalResetPolicy X U W} :
    IsAdmissibleCausalResetPolicy S ζ k U₀ h π ↔
      ∀ x₀ ∈ S, ∀ t₀ ≤ k, IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀ := Iff.rfl

/-- One-epoch shift closure of local causal policy admissibility. -/
theorem IsAdmissibleCausalResetAt.shift {ζ : X} {k : ℕ} {U₀ : X → ℕ → Set U}
    {h : X → ℕ → U → W → X} {π : CausalResetPolicy X U W} {x₀ : X} {t₀ : ℕ}
    (ha : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀) (w₀ : W) :
    IsAdmissibleCausalResetAt ζ k U₀ h (π.shift x₀ t₀ w₀)
      (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
        (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
      (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) := by
  intro n
  have hcons : Measurable (fun v : Fin n → W ↦ (Fin.cons w₀ v : Fin (n + 1) → W)) :=
    measurable_pi_iff.mpr fun i ↦ Fin.cases (by simp [measurable_const])
      (fun j ↦ by simp [measurable_pi_apply j]) i
  refine ⟨((ha (n + 1)).1).comp hcons, ((ha (n + 1)).2.1).comp hcons, fun v ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa only [resetRolloutFin_cons] using ((ha (n + 1)).2.2 (Fin.cons w₀ v)).1
  · simpa only [resetRolloutFin_cons, CausalResetPolicy.shift_reset] using
      ((ha (n + 1)).2.2 (Fin.cons w₀ v)).2.1
  · simpa only [resetRolloutFin_cons, CausalResetPolicy.shift_reset,
      CausalResetPolicy.shift_control] using ((ha (n + 1)).2.2 (Fin.cons w₀ v)).2.2

end CausalAdmissibility

section StationaryAdmissibility

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Admissibility of a `StationaryResetPolicy` on $S$: $(r_\pi, u_\pi)$ are jointly measurable on
$X \times \mathbb{N}$, $r_\pi(x, k) = \mathrm{true}$ on $S$, and
$u_\pi(x, t) \in U_0(\xi_\zeta(x, r_\pi(x, t)), \tau(t, r_\pi(x, t)))$ for $x \in S$ and $t \le k$.
-/
def IsAdmissibleStationaryResetPolicy (S : Set X) (ζ : X) (k : ℕ) (U₀ : X → ℕ → Set U)
    (π : StationaryResetPolicy X U) : Prop :=
  Measurable (fun p : X × ℕ ↦ π.reset p.1 p.2) ∧
    Measurable (fun p : X × ℕ ↦ π.control p.1 p.2) ∧
    (∀ x ∈ S, π.reset x k = true) ∧
    (∀ x ∈ S, ∀ t ≤ k,
      π.control x t ∈ U₀ (pseudoState ζ x (π.reset x t)) (pseudoAge t (π.reset x t)))

/-- Characterization of `IsAdmissibleStationaryResetPolicy` by joint measurability, mandatory
reset at age $k$, and action feasibility on $S$. -/
@[simp, grind =]
lemma isAdmissibleStationaryResetPolicy_iff {S : Set X} {ζ : X} {k : ℕ} {U₀ : X → ℕ → Set U}
    {π : StationaryResetPolicy X U} :
    IsAdmissibleStationaryResetPolicy S ζ k U₀ π ↔
      Measurable (fun p : X × ℕ ↦ π.reset p.1 p.2) ∧
        Measurable (fun p : X × ℕ ↦ π.control p.1 p.2) ∧
        (∀ x ∈ S, π.reset x k = true) ∧
        (∀ x ∈ S, ∀ t ≤ k,
          π.control x t ∈ U₀ (pseudoState ζ x (π.reset x t)) (pseudoAge t (π.reset x t))) :=
  Iff.rfl

/-- Under an admissible stationary reset policy with reset period $k \ge 1$, the post-reset
pseudo-age $\tau(t, r_\pi(x, t))$ is strictly less than $k$ for all $x \in S$ and $t \le k$. -/
lemma IsAdmissibleStationaryResetPolicy.pseudoAge_lt {S : Set X} {ζ : X} {k : ℕ} (hk : 1 ≤ k)
    {U₀ : X → ℕ → Set U} {π : StationaryResetPolicy X U}
    (hπ : IsAdmissibleStationaryResetPolicy S ζ k U₀ π) {x : X} (hx : x ∈ S) {t : ℕ}
    (ht : t ≤ k) : pseudoAge t (π.reset x t) < k := by
  have hpos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  rcases lt_or_eq_of_le ht with hlt | rfl
  · cases π.reset x t <;> simp [hlt, hpos]
  · simp [hπ.2.2.1 x hx, hpos]

end StationaryAdmissibility

section SystemRegularity

variable {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]

/-- Measurability, nonnegativity, feasibility nonemptiness, and forward $S$-invariance regularity
of a periodic-reset controlled system $(S, k, U_0, h, g, s)$ on measurable spaces $(X, U, W)$. -/
def IsMeasurablePeriodicReset (S : Set X) (k : ℕ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) : Prop :=
  Measurable (fun p : X × ℕ × U × W ↦ h p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    Measurable (fun p : X × ℕ × U × W ↦ g p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    Measurable (fun p : X × ℕ × W ↦ s p.1 p.2.1 p.2.2) ∧
    (∀ ξ τ u w, 0 ≤ g ξ τ u w) ∧ (∀ x t w, 0 ≤ s x t w) ∧
    (∀ ξ ∈ S, ∀ τ < k, (U₀ ξ τ).Nonempty) ∧
    (∀ ξ ∈ S, ∀ τ < k, ∀ u ∈ U₀ ξ τ, ∀ w : W, h ξ τ u w ∈ S)

/-- Characterization of `IsMeasurablePeriodicReset` by joint measurability, nonnegativity,
nonempty feasible controls, and forward $S$-invariance. -/
@[simp, grind =]
lemma isMeasurablePeriodicReset_iff {S : Set X} {k : ℕ} {U₀ : X → ℕ → Set U}
    {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ} :
    IsMeasurablePeriodicReset S k U₀ h g s ↔
      Measurable (fun p : X × ℕ × U × W ↦ h p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        Measurable (fun p : X × ℕ × U × W ↦ g p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        Measurable (fun p : X × ℕ × W ↦ s p.1 p.2.1 p.2.2) ∧
        (∀ ξ τ u w, 0 ≤ g ξ τ u w) ∧ (∀ x t w, 0 ≤ s x t w) ∧
        (∀ ξ ∈ S, ∀ τ < k, (U₀ ξ τ).Nonempty) ∧
        (∀ ξ ∈ S, ∀ τ < k, ∀ u ∈ U₀ ξ τ, ∀ w : W, h ξ τ u w ∈ S) := Iff.rfl

end SystemRegularity

section PeriodicResetWitnesses

open MeasureTheory

private def alternatingResetPolicy : CausalResetPolicy ℝ ℝ ℝ where
  reset _ t₀ n _ := decide (n = 0 ∧ t₀ = 2) || decide (n % 2 = 1)
  control _ _ _ _ := 0

private lemma alternatingResetPolicy_admissible :
    IsAdmissibleCausalResetPolicy (Set.Icc (0 : ℝ) 1) 0 2 (fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ))
      (fun ξ _ u w ↦ max (ξ + u - max w 0) 0) alternatingResetPolicy := by
  have hreset : ∀ (x₀ : ℝ) (t₀ n : ℕ) (v : Fin n → ℝ),
      alternatingResetPolicy.reset x₀ t₀ n v = (decide (n = 0 ∧ t₀ = 2) || decide (n % 2 = 1)) :=
    fun _ _ _ _ ↦ rfl
  have hctrl : ∀ (x₀ : ℝ) (t₀ n : ℕ) (v : Fin n → ℝ),
      alternatingResetPolicy.control x₀ t₀ n v = 0 := fun _ _ _ _ ↦ rfl
  intro x₀ hx₀ t₀ ht₀
  have hinv : ∀ (n : ℕ) (v : Fin n → ℝ),
      (resetRolloutFin 0 (fun ξ _ u w ↦ max (ξ + u - max w 0) 0) alternatingResetPolicy x₀ t₀ n v).1
          ∈ Set.Icc (0 : ℝ) 1 ∧
        (resetRolloutFin 0 (fun ξ _ u w ↦ max (ξ + u - max w 0) 0)
            alternatingResetPolicy x₀ t₀ n v).2 ≤
          if n = 0 then t₀ else if n % 2 = 1 then 2 else 1 := by
    intro n
    induction n with
    | zero =>
      intro v
      exact ⟨hx₀, le_rfl⟩
    | succ n ih =>
      intro v
      obtain ⟨hx_n, ht_n⟩ := ih (fun i ↦ v i.castSucc)
      have hpx : pseudoState (0 : ℝ)
          (resetRolloutFin 0 (fun ξ _ u w ↦ max (ξ + u - max w 0) 0)
            alternatingResetPolicy x₀ t₀ n (fun i ↦ v i.castSucc)).1
          (alternatingResetPolicy.reset x₀ t₀ n (fun i ↦ v i.castSucc)) ∈ Set.Icc (0 : ℝ) 1 :=
        pseudoState_mem (S := Set.Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ hx_n _
      refine ⟨⟨le_max_right _ _, ?_⟩, ?_⟩
      · rw [resetRolloutFin_succ, hctrl]
        exact max_le (sub_le_iff_le_add.mpr (by linarith [hpx.2, le_max_right (v (Fin.last n)) 0]))
          zero_le_one
      · rw [resetRolloutFin_succ, hreset]
        rcases eq_or_ne n 0 with rfl | hn0
        · simp only [↓reduceIte, Nat.zero_mod, zero_ne_one, decide_false, Bool.or_false,
            true_and] at ht_n ⊢
          by_cases ht2 : t₀ = 2
          · simp [ht2]
          · simp only [ht2, decide_false, pseudoAge_false, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, ↓reduceIte]
            omega
        · by_cases hodd : n % 2 = 1
          · have heven : (n + 1) % 2 ≠ 1 := by omega
            simp [hn0, hodd, heven]
          · have hodd' : (n + 1) % 2 = 1 := by omega
            simp only [hn0, ↓reduceIte, hodd] at ht_n
            simp only [hn0, false_and, decide_false, hodd, Bool.or_false, pseudoAge_false,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hodd']
            omega
  intro n
  refine ⟨measurable_const, measurable_const, fun v ↦ ?_⟩
  obtain ⟨hx_n, ht_n⟩ := hinv n v
  have hpx : pseudoState (0 : ℝ)
      (resetRolloutFin 0 (fun ξ _ u w ↦ max (ξ + u - max w 0) 0)
        alternatingResetPolicy x₀ t₀ n v).1
      (alternatingResetPolicy.reset x₀ t₀ n v) ∈ Set.Icc (0 : ℝ) 1 :=
    pseudoState_mem (S := Set.Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ hx_n _
  refine ⟨?_, ?_, ?_⟩
  · split_ifs at ht_n <;> omega
  · rw [hreset]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [↓reduceIte] at ht_n
      by_cases ht2 : t₀ = 2
      · simp [ht2]
      · simp only [true_and, ht2, decide_false, Nat.zero_mod, zero_ne_one, Bool.or_false,
          pseudoAge_false]
        omega
    · by_cases hodd : n % 2 = 1
      · simp [hodd]
      · simp only [hn0, ↓reduceIte, hodd] at ht_n
        simp only [hn0, false_and, decide_false, hodd, Bool.or_false, pseudoAge_false]
        omega
  · rw [hctrl]
    exact ⟨le_rfl, sub_nonneg.mpr hpx.2⟩

/-- Positive non-vacuity witness for `ProbabilityTheory.IsExpectationBoundedReset` on nontrivial
state, control, and disturbance spaces ($\mathbb{R}$) under a probability measure. -/
theorem exists_nontrivial_isExpectationBoundedReset :
    ∃ (X U W : Type) (_ : Nontrivial X) (_ : Nontrivial U) (_ : Nontrivial W)
      (_ : MeasurableSpace W) (μ : Measure W) (_ : IsProbabilityMeasure μ) (S : Set X)
      (U₀ : X → ℕ → Set U) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ),
      S.Nonempty ∧ IsExpectationBoundedReset μ S 2 U₀ g s := by
  refine ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, Measure.dirac 0,
    Measure.dirac.isProbabilityMeasure, Set.Icc 0 1, fun ξ _ ↦ Set.Icc 0 (1 - ξ),
    fun _ _ u _ ↦ |u|, fun x _ _ ↦ 1 + |x|, ⟨0, le_rfl, zero_le_one⟩,
    2, zero_le_two, fun ξ hξ _ _ u hu ↦ ⟨integrable_const _, ?_⟩,
    fun x hx _ _ ↦ ⟨integrable_const _, ?_⟩⟩
  · simp only [integral_const, probReal_univ, one_smul, abs_of_nonneg hu.1]
    linarith [hξ.1, hu.2]
  · simp only [integral_const, probReal_univ, one_smul, abs_of_nonneg hx.1]
    linarith [hx.2]

/-- Negative non-tautology witness showing that `ProbabilityTheory.IsExpectationBoundedReset` fails
for unbounded stage costs on $\mathbb{R}$. -/
theorem exists_not_isExpectationBoundedReset :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (S : Set ℝ) (U₀ : ℝ → ℕ → Set ℝ)
      (g : ℝ → ℕ → ℝ → ℝ → ℝ) (s : ℝ → ℕ → ℝ → ℝ),
      ¬ IsExpectationBoundedReset μ S 2 U₀ g s := by
  refine ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure, Set.univ, fun _ _ ↦ Set.univ,
    fun ξ _ _ _ ↦ |ξ|, fun _ _ _ ↦ 0, ?_⟩
  rintro ⟨C, hC, hg, _⟩
  have hle := (hg (C + 1) trivial 0 (by decide) 0 trivial).2
  simp only [integral_const, probReal_univ, one_smul,
    abs_of_nonneg (by linarith : 0 ≤ C + 1)] at hle
  linarith

/-- Positive non-vacuity witness for `ProbabilityTheory.IsIntegrableCoreReset` on nontrivial state,
control, and disturbance spaces ($\mathbb{R}$) under a probability measure. -/
theorem exists_nontrivial_isIntegrableCoreReset :
    ∃ (X U W : Type) (_ : Nontrivial X) (_ : Nontrivial U) (_ : Nontrivial W)
      (_ : MeasurableSpace W) (μ : Measure W) (_ : IsProbabilityMeasure μ) (S : Set X)
      (U₀ : X → ℕ → Set U) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ),
      S.Nonempty ∧ IsIntegrableCoreReset μ S 2 U₀ g s :=
  ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, Measure.dirac 0,
    Measure.dirac.isProbabilityMeasure, Set.Icc 0 1, fun ξ _ ↦ Set.Icc 0 (1 - ξ),
    fun _ _ u _ ↦ |u|, fun x _ _ ↦ 1 + |x|, ⟨0, le_rfl, zero_le_one⟩,
    fun _ ↦ 2, integrable_const 2, fun _ ↦ zero_le_two,
    fun _ hξ _ _ u hu _ ↦ by dsimp only; rw [abs_of_nonneg hu.1]; linarith [hξ.1, hu.2],
    fun x hx _ _ _ ↦ by dsimp only; rw [abs_of_nonneg hx.1]; linarith [hx.2]⟩

/-- Negative non-tautology witness showing that `ProbabilityTheory.IsIntegrableCoreReset` fails for
unbounded stage costs on $\mathbb{R}$. -/
theorem exists_not_isIntegrableCoreReset :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (S : Set ℝ) (U₀ : ℝ → ℕ → Set ℝ)
      (g : ℝ → ℕ → ℝ → ℝ → ℝ) (s : ℝ → ℕ → ℝ → ℝ),
      ¬ IsIntegrableCoreReset μ S 2 U₀ g s := by
  refine ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure, Set.univ, fun _ _ ↦ Set.univ,
    fun ξ _ _ _ ↦ |ξ|, fun _ _ _ ↦ 0, ?_⟩
  rintro ⟨B, _, hB0, hg, _⟩
  have hle : |B 0 + 1| ≤ B 0 := hg (B 0 + 1) trivial 0 (by decide) 0 trivial 0
  rw [abs_of_nonneg (by linarith [hB0 0] : 0 ≤ B 0 + 1)] at hle
  linarith

/-- Positive non-vacuity witness for `ProbabilityTheory.IsAdmissibleCausalResetAt` on nontrivial
state, control, and disturbance spaces ($\mathbb{R}$), with a policy exercising both reset and
no-reset actions. -/
theorem exists_nontrivial_isAdmissibleCausalResetAt :
    ∃ (X U W : Type) (_ : Nontrivial X) (_ : Nontrivial U) (_ : Nontrivial W)
      (_ : MeasurableSpace U) (_ : MeasurableSpace W) (ζ : X) (U₀ : X → ℕ → Set U)
      (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W) (x₀ : X) (t₀ : ℕ) (w₀ : W),
      IsAdmissibleCausalResetAt ζ 2 U₀ h π x₀ t₀ ∧
        π.reset x₀ t₀ 0 Fin.elim0 ≠ π.reset x₀ t₀ 1 (fun _ ↦ w₀) :=
  ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 0,
    fun ξ _ ↦ Set.Icc 0 (1 - ξ), fun ξ _ u w ↦ max (ξ + u - max w 0) 0, alternatingResetPolicy,
    1 / 2, 1, 0,
    alternatingResetPolicy_admissible (1 / 2) ⟨by norm_num, by norm_num⟩ 1 (by decide),
    by decide⟩

/-- Negative non-tautology witness showing that `ProbabilityTheory.IsAdmissibleCausalResetAt` fails
at mandatory reset age $t_0 = 2$ for a never-resetting policy on $\mathbb{R}$. -/
theorem exists_not_isAdmissibleCausalResetAt :
    ∃ (π : CausalResetPolicy ℝ ℝ ℝ),
      ¬ IsAdmissibleCausalResetAt (0 : ℝ) 2 (fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ))
          (fun ξ _ u w ↦ max (ξ + u - max w 0) 0) π 0 2 :=
  ⟨⟨fun _ _ _ _ ↦ false, fun _ _ _ _ ↦ 0⟩, fun ha ↦ by
    have hlt := ((ha 0).2.2 Fin.elim0).2.1
    simp at hlt⟩

/-- Positive non-vacuity witness for `ProbabilityTheory.IsAdmissibleCausalResetPolicy` on
nontrivial state, control, and disturbance spaces ($\mathbb{R}$), with a policy exercising both
reset and no-reset actions. -/
theorem exists_nontrivial_isAdmissibleCausalResetPolicy :
    ∃ (X U W : Type) (_ : Nontrivial X) (_ : Nontrivial U) (_ : Nontrivial W)
      (_ : MeasurableSpace U) (_ : MeasurableSpace W) (S : Set X) (ζ : X) (U₀ : X → ℕ → Set U)
      (h : X → ℕ → U → W → X) (π : CausalResetPolicy X U W) (x₀ : X) (w₀ : W),
      x₀ ∈ S ∧ IsAdmissibleCausalResetPolicy S ζ 2 U₀ h π ∧
        π.reset x₀ 1 0 Fin.elim0 ≠ π.reset x₀ 1 1 (fun _ ↦ w₀) :=
  ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Set.Icc 0 1, 0, fun ξ _ ↦ Set.Icc 0 (1 - ξ), fun ξ _ u w ↦ max (ξ + u - max w 0) 0,
    alternatingResetPolicy, 1 / 2, 0, ⟨by norm_num, by norm_num⟩,
    alternatingResetPolicy_admissible, by decide⟩

/-- Negative non-tautology witness showing that `ProbabilityTheory.IsAdmissibleCausalResetPolicy`
fails for a never-resetting causal policy on $\mathbb{R}$. -/
theorem exists_not_isAdmissibleCausalResetPolicy :
    ∃ (π : CausalResetPolicy ℝ ℝ ℝ),
      ¬ IsAdmissibleCausalResetPolicy (Set.Icc (0 : ℝ) 1) 0 2
          (fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ)) (fun ξ _ u w ↦ max (ξ + u - max w 0) 0) π :=
  ⟨⟨fun _ _ _ _ ↦ false, fun _ _ _ _ ↦ 0⟩, fun hπ ↦ by
    have hlt := ((hπ 0 ⟨le_rfl, zero_le_one⟩ 2 le_rfl 0).2.2 Fin.elim0).2.1
    simp at hlt⟩

/-- Positive non-vacuity witness for `ProbabilityTheory.IsAdmissibleStationaryResetPolicy` on
nontrivial state and control spaces ($\mathbb{R}$), with a threshold reset policy exercising both
reset and no-reset actions. -/
theorem exists_nontrivial_isAdmissibleStationaryResetPolicy :
    ∃ (X U : Type) (_ : Nontrivial X) (_ : Nontrivial U) (_ : MeasurableSpace X)
      (_ : MeasurableSpace U) (S : Set X) (ζ : X) (U₀ : X → ℕ → Set U)
      (π : StationaryResetPolicy X U),
      ζ ∈ S ∧ IsAdmissibleStationaryResetPolicy S ζ 2 U₀ π ∧ π.reset ζ 0 ≠ π.reset ζ 2 := by
  let πs : StationaryResetPolicy ℝ ℝ := ⟨fun _ t ↦ decide (2 ≤ t), fun _ _ ↦ 0⟩
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, Set.Icc 0 1, 0,
    fun ξ _ ↦ Set.Icc 0 (1 - ξ), πs, ⟨le_rfl, zero_le_one⟩,
    ⟨(Measurable.of_discrete (f := fun t : ℕ ↦ decide (2 ≤ t))).comp measurable_snd,
      measurable_const, fun _ _ ↦ by simp [πs], fun x hx t _ ↦ ?_⟩, by decide⟩
  dsimp only [πs]
  cases decide (2 ≤ t)
  · exact ⟨le_rfl, sub_nonneg.mpr hx.2⟩
  · exact ⟨le_rfl, by norm_num⟩

/-- Negative non-tautology witness showing that
`ProbabilityTheory.IsAdmissibleStationaryResetPolicy` fails for a never-resetting stationary policy
on $\mathbb{R}$. -/
theorem exists_not_isAdmissibleStationaryResetPolicy :
    ∃ (π : StationaryResetPolicy ℝ ℝ),
      ¬ IsAdmissibleStationaryResetPolicy (Set.Icc (0 : ℝ) 1) 0 2
          (fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ)) π :=
  ⟨⟨fun _ _ ↦ false, fun _ _ ↦ 0⟩, fun hπ ↦ by
    have hf := hπ.2.2.1 0 ⟨le_rfl, zero_le_one⟩
    simp at hf⟩

/-- Positive non-vacuity witness for `ProbabilityTheory.IsMeasurablePeriodicReset` on nontrivial
state, control, and disturbance spaces ($\mathbb{R}$). -/
theorem exists_nontrivial_isMeasurablePeriodicReset :
    ∃ (X U W : Type) (_ : Nontrivial X) (_ : Nontrivial U) (_ : Nontrivial W)
      (_ : MeasurableSpace X) (_ : MeasurableSpace U) (_ : MeasurableSpace W) (S : Set X)
      (U₀ : X → ℕ → Set U) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
      (s : X → ℕ → W → ℝ),
      S.Nonempty ∧ IsMeasurablePeriodicReset S 2 U₀ h g s := by
  refine ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Set.Icc 0 1, fun ξ _ ↦ Set.Icc 0 (1 - ξ),
    fun ξ _ u w ↦ max (ξ + u - max w 0) 0, fun _ _ u _ ↦ |u|, fun x _ _ ↦ 1 + |x|,
    ⟨0, le_rfl, zero_le_one⟩,
    ((measurable_fst.add measurable_snd.snd.fst).sub
        (measurable_snd.snd.snd.max measurable_const)).max measurable_const,
    continuous_abs.measurable.comp measurable_snd.snd.fst,
    measurable_const.add (continuous_abs.measurable.comp measurable_fst),
    fun _ _ u _ ↦ abs_nonneg u, fun x _ _ ↦ add_nonneg zero_le_one (abs_nonneg x),
    fun _ hx _ _ ↦ ⟨0, le_rfl, sub_nonneg.mpr hx.2⟩, fun ξ _ _ _ u hu w ↦ ⟨le_max_right _ _, ?_⟩⟩
  exact max_le (sub_le_iff_le_add.mpr ((le_sub_iff_add_le'.mp hu.2).trans
    (le_add_of_nonneg_right (le_max_right w 0)))) zero_le_one

/-- Negative non-tautology witness showing that `ProbabilityTheory.IsMeasurablePeriodicReset` fails
when feasible control sets are empty on $\mathbb{R}$. -/
theorem exists_not_isMeasurablePeriodicReset :
    ∃ (S : Set ℝ) (U₀ : ℝ → ℕ → Set ℝ) (h : ℝ → ℕ → ℝ → ℝ → ℝ) (g : ℝ → ℕ → ℝ → ℝ → ℝ)
      (s : ℝ → ℕ → ℝ → ℝ), ¬ IsMeasurablePeriodicReset S 2 U₀ h g s :=
  ⟨Set.Icc 0 1, fun _ _ ↦ ∅, fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0, fun _ _ _ ↦ 0,
    fun hm ↦ Set.not_nonempty_empty
      (hm.2.2.2.2.2.1 0 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) 0 (by decide))⟩

end PeriodicResetWitnesses

end ProbabilityTheory
