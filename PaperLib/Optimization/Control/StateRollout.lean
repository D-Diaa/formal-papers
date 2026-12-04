module

public import PaperLib.Optimization.Control.Controllability.Basic

/-!
# Nonlinear Discrete-Time State Rollout and Causal Output

General discrete-time nonlinear state rollout, causal output evaluation, trajectory uniqueness,
and recovery of linear matrix trajectories over arbitrary state, input, and output types:

1. **Nonlinear state rollout (`PaperLib.Dynamics.stateRollout`)**: `x (k + 1) = f k (x k) (u k)`
   from `x 0 = x₀`, `Nat.rec` form, strict causality, Markov time-shift, trajectory uniqueness,
   and `Matrix.controlTrajectory` recovery.
2. **Causal rolled-out output (`PaperLib.Dynamics.rolledOutOutput`)**: readout along
   `stateRollout`, causal congruence (`t ≤ k` for controls, `t < k` for dynamics), and
   time-shift.

## Main declarations

- `PaperLib.Dynamics.stateRollout`, `PaperLib.Dynamics.stateRollout_def`,
  `PaperLib.Dynamics.stateRollout_zero`, `PaperLib.Dynamics.stateRollout_succ`,
  `PaperLib.Dynamics.stateRollout_congr`, `PaperLib.Dynamics.stateRollout_congr_control`,
  `PaperLib.Dynamics.stateRollout_add`,
  `PaperLib.Dynamics.isStateTrajectory_iff_eq_stateRollout`,
  `PaperLib.Dynamics.isStateTrajectoryUpTo_iff_eq_stateRollout`,
  `PaperLib.Dynamics.eq_stateRollout_of_lt`,
  `PaperLib.Dynamics.stateRollout_linear_eq_controlTrajectory`.
- `PaperLib.Dynamics.rolledOutOutput`, `PaperLib.Dynamics.rolledOutOutput_def`,
  `PaperLib.Dynamics.rolledOutOutput_apply`, `PaperLib.Dynamics.rolledOutOutput_congr`,
  `PaperLib.Dynamics.rolledOutOutput_congr_control`,
  `PaperLib.Dynamics.rolledOutOutput_add`.
-/

public section

namespace PaperLib.Dynamics

/-! ### Nonlinear discrete-time state rollout -/

section StateRollout
variable {S U : Type*}

/-- Discrete-time nonlinear state trajectory `k ↦ stateRollout f x₀ u k` starting at `x₀ : S`
under transition map `f : ℕ → S → U → S` and input `u : ℕ → U`: `0 ↦ x₀`,
`k + 1 ↦ f k (stateRollout f x₀ u k) (u k)`. -/
@[expose]
def stateRollout (f : ℕ → S → U → S) (x₀ : S) (u : ℕ → U) : ℕ → S
  | 0 => x₀
  | k + 1 => f k (stateRollout f x₀ u k) (u k)

/-- Structural `Nat.rec` characterization of `PaperLib.Dynamics.stateRollout`. -/
theorem stateRollout_def (f : ℕ → S → U → S) (x₀ : S) (u : ℕ → U) :
    stateRollout f x₀ u = Nat.rec x₀ (fun k xk ↦ f k xk (u k)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [stateRollout, ih]

/-- At step `0`, `PaperLib.Dynamics.stateRollout f x₀ u 0` equals the initial state `x₀`. -/
@[simp, grind =]
lemma stateRollout_zero (f : ℕ → S → U → S) (x₀ : S) (u : ℕ → U) :
    stateRollout f x₀ u 0 = x₀ := rfl

/-- One-step nonlinear transition equation for `PaperLib.Dynamics.stateRollout`:
`stateRollout f x₀ u (k + 1) = f k (stateRollout f x₀ u k) (u k)`. -/
@[simp, grind =]
lemma stateRollout_succ (f : ℕ → S → U → S) (x₀ : S) (u : ℕ → U) (k : ℕ) :
    stateRollout f x₀ u (k + 1) = f k (stateRollout f x₀ u k) (u k) := rfl

/-- **Strict causality** of `PaperLib.Dynamics.stateRollout`: the state at step `k` depends only on
the transition maps `f t` and control inputs `u t` at strictly earlier times `t < k`. -/
theorem stateRollout_congr {f₁ f₂ : ℕ → S → U → S} {x₀ : S} {u₁ u₂ : ℕ → U}
    {k : ℕ} (hf : ∀ t < k, f₁ t = f₂ t) (hu : ∀ t < k, u₁ t = u₂ t) :
    stateRollout f₁ x₀ u₁ k = stateRollout f₂ x₀ u₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stateRollout_succ, stateRollout_succ,
      ih (fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hu t (Nat.lt_succ_of_lt ht)),
      hf k (Nat.lt_succ_self k), hu k (Nat.lt_succ_self k)]

/-- Input-only strict causality of `PaperLib.Dynamics.stateRollout` for a fixed transition law
`f`. -/
theorem stateRollout_congr_control {f : ℕ → S → U → S} {x₀ : S} {u₁ u₂ : ℕ → U}
    {k : ℕ} (hu : ∀ t < k, u₁ t = u₂ t) :
    stateRollout f x₀ u₁ k = stateRollout f x₀ u₂ k :=
  stateRollout_congr (fun _ _ ↦ rfl) hu

/-- **Markov semigroup / time-shift property** of `PaperLib.Dynamics.stateRollout`: advancing
`m + n` steps from `x₀` equals advancing `n` steps from `stateRollout f x₀ u m` under the
`m`-shifted dynamics and controls. -/
theorem stateRollout_add (f : ℕ → S → U → S) (x₀ : S) (u : ℕ → U) (m n : ℕ) :
    stateRollout f x₀ u (m + n) =
      stateRollout (fun k ↦ f (m + k)) (stateRollout f x₀ u m) (fun k ↦ u (m + k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, stateRollout_succ, stateRollout_succ, ih]

/-- **Infinite-horizon trajectory uniqueness**: a sequence `x : ℕ → S` satisfies `x 0 = x₀`
and `x (k + 1) = f k (x k) (u k)` for all `k : ℕ` if and only if `x = stateRollout f x₀ u`. -/
theorem isStateTrajectory_iff_eq_stateRollout (f : ℕ → S → U → S) (x₀ : S) (u : ℕ → U)
    (x : ℕ → S) :
    (x 0 = x₀ ∧ ∀ k, x (k + 1) = f k (x k) (u k)) ↔ x = stateRollout f x₀ u := by
  refine ⟨fun ⟨hx₀, hstep⟩ ↦ funext fun k ↦ ?_, fun h ↦ ?_⟩
  · induction k with | zero => exact hx₀ | succ k ih => rw [hstep k, ih, stateRollout_succ]
  · exact h ▸ ⟨rfl, fun _ ↦ rfl⟩

/-- **Finite-horizon trajectory uniqueness**: a sequence `x : ℕ → S` satisfies `x 0 = x₀` and
`x (k + 1) = f k (x k) (u k)` for all `k < T` if and only if `x k = stateRollout f x₀ u k` for
all `k ≤ T`. -/
theorem isStateTrajectoryUpTo_iff_eq_stateRollout (f : ℕ → S → U → S) (x₀ : S)
    (u : ℕ → U) (x : ℕ → S) (T : ℕ) :
    (x 0 = x₀ ∧ ∀ k < T, x (k + 1) = f k (x k) (u k)) ↔
      ∀ k ≤ T, x k = stateRollout f x₀ u k := by
  refine ⟨fun ⟨hx₀, hstep⟩ k hk ↦ ?_, fun heq ↦ ⟨heq 0 (Nat.zero_le T), ?_⟩⟩
  · induction k with
    | zero => exact hx₀
    | succ k ih => rw [hstep k hk, ih (Nat.le_of_succ_le hk), stateRollout_succ]
  · intro k hk; rw [heq (k + 1) hk, heq k hk.le, stateRollout_succ]

/-- Pointwise finite-horizon uniqueness of `PaperLib.Dynamics.stateRollout` on `0 ≤ k ≤ T` from
initial agreement and one-step recurrence for `k < T`. -/
theorem eq_stateRollout_of_lt {f : ℕ → S → U → S} {x₀ : S} {u : ℕ → U} {x : ℕ → S}
    {T : ℕ} (hx₀ : x 0 = x₀) (hstep : ∀ k < T, x (k + 1) = f k (x k) (u k))
    {k : ℕ} (hk : k ≤ T) :
    x k = stateRollout f x₀ u k :=
  (isStateTrajectoryUpTo_iff_eq_stateRollout f x₀ u x T).mp ⟨hx₀, hstep⟩ k hk

end StateRollout

/-! ### Linear recovery bridge -/

section LinearRecovery
open Matrix
variable {R n m : Type*} [CommRing R] [Fintype n] [Fintype m]

/-- **Linear recovery bridge**: specializing `PaperLib.Dynamics.stateRollout` to time-invariant
linear dynamics `f _ x u = A *ᵥ x + B *ᵥ u` over a commutative ring recovers
`Matrix.controlTrajectory A B x₀ u`. -/
theorem stateRollout_linear_eq_controlTrajectory (A : Matrix n n R) (B : Matrix n m R)
    (x₀ : n → R) (u : ℕ → m → R) :
    stateRollout (fun _ x v ↦ A *ᵥ x + B *ᵥ v) x₀ u =
      Matrix.controlTrajectory A B x₀ u := by
  funext k; induction k with | zero => rfl | succ k ih => simp [ih]

end LinearRecovery

/-! ### Causal rolled-out output -/

section RolledOutOutput
variable {S U Y : Type*}

/-- Output sequence obtained by evaluating readout map `g : ℕ → S → U → Y` along
`stateRollout f x₀ u k` and current control `u k`. -/
@[expose]
def rolledOutOutput (g : ℕ → S → U → Y) (f : ℕ → S → U → S) (x₀ : S)
    (u : ℕ → U) (k : ℕ) : Y :=
  g k (stateRollout f x₀ u k) (u k)

/-- Function-level definitional identity for `PaperLib.Dynamics.rolledOutOutput`. -/
theorem rolledOutOutput_def (g : ℕ → S → U → Y) (f : ℕ → S → U → S) (x₀ : S)
    (u : ℕ → U) :
    rolledOutOutput g f x₀ u = fun k ↦ g k (stateRollout f x₀ u k) (u k) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.rolledOutOutput`. -/
@[simp, grind =]
lemma rolledOutOutput_apply (g : ℕ → S → U → Y) (f : ℕ → S → U → S) (x₀ : S)
    (u : ℕ → U) (k : ℕ) :
    rolledOutOutput g f x₀ u k = g k (stateRollout f x₀ u k) (u k) := rfl

/-- **Causal congruence** of `PaperLib.Dynamics.rolledOutOutput`: the output at step `k` depends
only on `g k`, transition maps `f t` for `t < k`, and control inputs `u t` for `t ≤ k`. -/
theorem rolledOutOutput_congr {g₁ g₂ : ℕ → S → U → Y}
    {f₁ f₂ : ℕ → S → U → S} {x₀ : S} {u₁ u₂ : ℕ → U} {k : ℕ}
    (hg : g₁ k = g₂ k) (hf : ∀ t < k, f₁ t = f₂ t) (hu : ∀ t ≤ k, u₁ t = u₂ t) :
    rolledOutOutput g₁ f₁ x₀ u₁ k = rolledOutOutput g₂ f₂ x₀ u₂ k := by
  rw [rolledOutOutput_apply, rolledOutOutput_apply, hg,
    stateRollout_congr hf fun t ht ↦ hu t ht.le, hu k le_rfl]

/-- Input-only causal congruence of `PaperLib.Dynamics.rolledOutOutput` for fixed `g` and `f`. -/
theorem rolledOutOutput_congr_control {g : ℕ → S → U → Y} {f : ℕ → S → U → S}
    {x₀ : S} {u₁ u₂ : ℕ → U} {k : ℕ} (hu : ∀ t ≤ k, u₁ t = u₂ t) :
    rolledOutOutput g f x₀ u₁ k = rolledOutOutput g f x₀ u₂ k :=
  rolledOutOutput_congr rfl (fun _ _ ↦ rfl) hu

/-- **Time-shift property** of `PaperLib.Dynamics.rolledOutOutput` along `m + n`. -/
theorem rolledOutOutput_add (g : ℕ → S → U → Y) (f : ℕ → S → U → S)
    (x₀ : S) (u : ℕ → U) (m n : ℕ) :
    rolledOutOutput g f x₀ u (m + n) =
      rolledOutOutput (fun k ↦ g (m + k)) (fun k ↦ f (m + k))
        (stateRollout f x₀ u m) (fun k ↦ u (m + k)) n := by
  simp [rolledOutOutput_apply, stateRollout_add]

end RolledOutOutput

end PaperLib.Dynamics
