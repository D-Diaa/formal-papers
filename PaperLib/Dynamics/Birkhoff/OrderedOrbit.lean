module

public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

/-!
# Birkhoff Ordered Orbits, Sturmian Discrepancy, and Rotation Numbers

In circle dynamics, annular twist maps, and Aubry–Mather theory, individual trajectories lifted to
the universal cover $\mathbb{R}$ of $\mathbb{R}/\mathbb{Z}$ preserve the cyclic order of integer
translates even when no global circle homeomorphism is specified. This module develops the order,
discrepancy, and rotation-number theory of bi-infinite sequences $x : \mathbb{Z} \to \mathbb{R}$
satisfying Birkhoff's non-crossing condition:

- **Birkhoff and strictly Birkhoff orbits**: weak (`Dynamics.IsBirkhoffOrbit`), strict
  (`Dynamics.IsStrictlyBirkhoffOrbit`), and $(p, q)$-periodic (`Dynamics.IsPeriodicBirkhoffOrbit`)
  orbit predicates, the asymptotic rotation number (`Dynamics.birkhoffRotationNumber`), rigid linear
  orbits (`Dynamics.linearBirkhoffOrbit`), Sturmian mechanical orbits (`Dynamics.sturmianOrbit`),
  and the unit-step orbit (`Dynamics.stepBirkhoffOrbit`).
- **Symmetries, circle lifts, and Sturmian increments**: characterization of strictly Birkhoff
  orbits via two-sided invariance of $x(n_1) + m \le x(n_2)$, closure under additive constants, time
  shifts, time-space reversal, and integer linear shears, generation from monotone unit-periodic
  lifts and `CircleDeg1Lift` / `CircleDeg1Liftˣ`, and balanced Sturmian increments.
- **Uniform unit discrepancy and rotation numbers**: uniform $\le 1$ (and $< 1$ for strictly
  Birkhoff orbits) discrepancy of increments, Cauchy convergence and basepoint independence of
  $(x(n_0 + n) - x(n_0))/n \to \rho(x)$, uniform deviation $|x(n + k) - x(n) - k\rho(x)| \le 1$
  (strict $< 1$ for strictly Birkhoff orbits), sharp integer-part bounds, and symmetry formulas.
- **Periodic orbits, `CircleDeg1Lift` bridge, and separation**: rational rotation number $p/q$ of
  $(p, q)$-periodic Birkhoff orbits, single-index periodicity propagation for strictly Birkhoff
  orbits, agreement $\rho(x) = \tau(F)$ along `CircleDeg1Lift` orbits, periodic-orbit existence for
  continuous `CircleDeg1Lift`s of rational translation number, and separation witnesses.

## Main declarations

- `Dynamics.IsBirkhoffOrbit`, `Dynamics.IsStrictlyBirkhoffOrbit`,
  `Dynamics.IsPeriodicBirkhoffOrbit`, `Dynamics.birkhoffRotationNumber`.
- `Dynamics.linearBirkhoffOrbit`, `Dynamics.sturmianOrbit`, `Dynamics.stepBirkhoffOrbit`.
- `Dynamics.isStrictlyBirkhoffOrbit_iff_le_iff`, `Dynamics.isBirkhoffOrbit_of_circleDeg1Lift`,
  `Dynamics.isBirkhoffOrbit_of_monotone_periodic`,
  `Dynamics.isStrictlyBirkhoffOrbit_circleDeg1LiftUnits_zpow`,
  `Dynamics.isStrictlyBirkhoffOrbit_of_leftInverse_rightInverse`.
- `Dynamics.IsBirkhoffOrbit.abs_sub_sub_le_one`,
  `Dynamics.IsStrictlyBirkhoffOrbit.abs_sub_sub_lt_one`,
  `Dynamics.IsBirkhoffOrbit.tendsto_birkhoffRotationNumber`,
  `Dynamics.IsBirkhoffOrbit.tendsto_birkhoffRotationNumber_add`,
  `Dynamics.IsBirkhoffOrbit.abs_sub_sub_mul_birkhoffRotationNumber_le_one`.
- `Dynamics.IsPeriodicBirkhoffOrbit.birkhoffRotationNumber_eq`,
  `Dynamics.IsStrictlyBirkhoffOrbit.isPeriodicBirkhoffOrbit_of_eq`,
  `Dynamics.birkhoffRotationNumber_eq_translationNumber`,
  `Dynamics.exists_isPeriodicBirkhoffOrbit_of_translationNumber_eq_div`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Dynamics

noncomputable section

/-! ### Core Definitions -/

/-- A bi-infinite real sequence `x : ℤ → ℝ` is a *Birkhoff orbit* if integer translates of `x`
never reverse strict inequality under time translation: whenever `x n₁ + m < x n₂` for
`n₁ n₂ m : ℤ`, every shift `k : ℤ` satisfies `x (n₁ + k) + m ≤ x (n₂ + k)`. -/
def IsBirkhoffOrbit (x : ℤ → ℝ) : Prop :=
  ∀ n₁ n₂ k m : ℤ, x n₁ + (m : ℝ) < x n₂ → x (n₁ + k) + (m : ℝ) ≤ x (n₂ + k)

/-- Definitional unfolding of `Dynamics.IsBirkhoffOrbit`. -/
theorem isBirkhoffOrbit_def (x : ℤ → ℝ) :
    IsBirkhoffOrbit x =
      ∀ n₁ n₂ k m : ℤ, x n₁ + (m : ℝ) < x n₂ → x (n₁ + k) + (m : ℝ) ≤ x (n₂ + k) := rfl

/-- Characterization of `Dynamics.IsBirkhoffOrbit`. -/
@[simp, grind =]
theorem isBirkhoffOrbit_iff {x : ℤ → ℝ} :
    IsBirkhoffOrbit x ↔
      ∀ n₁ n₂ k m : ℤ, x n₁ + (m : ℝ) < x n₂ → x (n₁ + k) + (m : ℝ) ≤ x (n₂ + k) := Iff.rfl

/-- A bi-infinite real sequence `x : ℤ → ℝ` is a *strictly Birkhoff orbit* if strict inequality of
integer translates is preserved under every integer time shift: whenever `x n₁ + m < x n₂` for
`n₁ n₂ m : ℤ`, every shift `k : ℤ` satisfies `x (n₁ + k) + m < x (n₂ + k)`. -/
def IsStrictlyBirkhoffOrbit (x : ℤ → ℝ) : Prop :=
  ∀ n₁ n₂ k m : ℤ, x n₁ + (m : ℝ) < x n₂ → x (n₁ + k) + (m : ℝ) < x (n₂ + k)

/-- Definitional unfolding of `Dynamics.IsStrictlyBirkhoffOrbit`. -/
theorem isStrictlyBirkhoffOrbit_def (x : ℤ → ℝ) :
    IsStrictlyBirkhoffOrbit x =
      ∀ n₁ n₂ k m : ℤ, x n₁ + (m : ℝ) < x n₂ → x (n₁ + k) + (m : ℝ) < x (n₂ + k) := rfl

/-- Characterization of `Dynamics.IsStrictlyBirkhoffOrbit`. -/
@[simp, grind =]
theorem isStrictlyBirkhoffOrbit_iff {x : ℤ → ℝ} :
    IsStrictlyBirkhoffOrbit x ↔
      ∀ n₁ n₂ k m : ℤ, x n₁ + (m : ℝ) < x n₂ → x (n₁ + k) + (m : ℝ) < x (n₂ + k) := Iff.rfl

/-- For integers `p q : ℤ`, a sequence `x : ℤ → ℝ` is a *`(p, q)`-periodic Birkhoff orbit* if
`1 ≤ q`, `x` is a Birkhoff orbit, and `x (n + q) = x n + p` for all `n : ℤ`. -/
def IsPeriodicBirkhoffOrbit (p q : ℤ) (x : ℤ → ℝ) : Prop :=
  1 ≤ q ∧ IsBirkhoffOrbit x ∧ ∀ n : ℤ, x (n + q) = x n + (p : ℝ)

/-- Definitional unfolding of `Dynamics.IsPeriodicBirkhoffOrbit`. -/
theorem isPeriodicBirkhoffOrbit_def (p q : ℤ) (x : ℤ → ℝ) :
    IsPeriodicBirkhoffOrbit p q x =
      (1 ≤ q ∧ IsBirkhoffOrbit x ∧ ∀ n : ℤ, x (n + q) = x n + (p : ℝ)) := rfl

/-- Characterization of `Dynamics.IsPeriodicBirkhoffOrbit`. -/
@[simp, grind =]
theorem isPeriodicBirkhoffOrbit_iff {p q : ℤ} {x : ℤ → ℝ} :
    IsPeriodicBirkhoffOrbit p q x ↔
      1 ≤ q ∧ IsBirkhoffOrbit x ∧ ∀ n : ℤ, x (n + q) = x n + (p : ℝ) := Iff.rfl

/-- The period `q` of a `(p, q)`-periodic Birkhoff orbit satisfies `1 ≤ q`. -/
theorem IsPeriodicBirkhoffOrbit.one_le {p q : ℤ} {x : ℤ → ℝ}
    (h : IsPeriodicBirkhoffOrbit p q x) : 1 ≤ q := h.1

/-- Every `(p, q)`-periodic Birkhoff orbit is a Birkhoff orbit. -/
theorem IsPeriodicBirkhoffOrbit.isBirkhoffOrbit {p q : ℤ} {x : ℤ → ℝ}
    (h : IsPeriodicBirkhoffOrbit p q x) : IsBirkhoffOrbit x := h.2.1

/-- Every `(p, q)`-periodic Birkhoff orbit satisfies `x (n + q) = x n + p` for all `n : ℤ`. -/
theorem IsPeriodicBirkhoffOrbit.add_period {p q : ℤ} {x : ℤ → ℝ}
    (h : IsPeriodicBirkhoffOrbit p q x) (n : ℤ) : x (n + q) = x n + (p : ℝ) := h.2.2 n

/-- The *Birkhoff orbit rotation number* `ρ(x)` of a sequence `x : ℤ → ℝ`, defined as the limit of
`(x n - x 0) / n` as `n → ∞` in `ℕ` when that limit exists in `ℝ`, and `0` otherwise. -/
def birkhoffRotationNumber (x : ℤ → ℝ) : ℝ :=
  @ite ℝ (∃ ρ : ℝ, Tendsto (fun n : ℕ ↦ (x n - x 0) / (n : ℝ)) atTop (𝓝 ρ))
    (Classical.propDecidable _) (limUnder atTop (fun n : ℕ ↦ (x n - x 0) / (n : ℝ))) 0

/-- Definitional unfolding of `Dynamics.birkhoffRotationNumber`. -/
theorem birkhoffRotationNumber_def (x : ℤ → ℝ) :
    birkhoffRotationNumber x =
      @ite ℝ (∃ ρ : ℝ, Tendsto (fun n : ℕ ↦ (x n - x 0) / (n : ℝ)) atTop (𝓝 ρ))
        (Classical.propDecidable _) (limUnder atTop (fun n : ℕ ↦ (x n - x 0) / (n : ℝ))) 0 := rfl

/-- When `(x n - x 0) / n` converges to `ρ` as `n → ∞` in `ℕ`, `birkhoffRotationNumber x = ρ`. -/
theorem birkhoffRotationNumber_eq_of_tendsto {x : ℤ → ℝ} {ρ : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (x n - x 0) / (n : ℝ)) atTop (𝓝 ρ)) :
    birkhoffRotationNumber x = ρ := by
  have hex : ∃ ρ' : ℝ, Tendsto (fun n : ℕ ↦ (x n - x 0) / (n : ℝ)) atTop (𝓝 ρ') := ⟨ρ, h⟩
  simp only [birkhoffRotationNumber, hex, ↓reduceIte, h.limUnder_eq]

/-- When `(x n - x 0) / n` does not converge in `ℝ`, `birkhoffRotationNumber x` defaults to `0`. -/
theorem birkhoffRotationNumber_of_not_convergent {x : ℤ → ℝ}
    (h : ¬ ∃ ρ : ℝ, Tendsto (fun n : ℕ ↦ (x n - x 0) / (n : ℝ)) atTop (𝓝 ρ)) :
    birkhoffRotationNumber x = 0 := by
  simp only [birkhoffRotationNumber, h, ↓reduceIte]

/-- The rigid linear orbit `n ↦ n * α + θ` on `ℤ` with slope `α` and phase `θ`. -/
def linearBirkhoffOrbit (α θ : ℝ) (n : ℤ) : ℝ := (n : ℝ) * α + θ

/-- Definitional unfolding of `Dynamics.linearBirkhoffOrbit`. -/
theorem linearBirkhoffOrbit_def (α θ : ℝ) :
    linearBirkhoffOrbit α θ = fun n : ℤ ↦ (n : ℝ) * α + θ := rfl

/-- Pointwise evaluation of `Dynamics.linearBirkhoffOrbit`. -/
@[simp, grind =]
theorem linearBirkhoffOrbit_apply (α θ : ℝ) (n : ℤ) :
    linearBirkhoffOrbit α θ n = (n : ℝ) * α + θ := rfl

/-- The Sturmian lower mechanical orbit `n ↦ ⌊n * α + θ⌋` on `ℤ` with slope `α` and phase `θ`. -/
def sturmianOrbit (α θ : ℝ) (n : ℤ) : ℝ := (⌊(n : ℝ) * α + θ⌋ : ℝ)

/-- Definitional unfolding of `Dynamics.sturmianOrbit`. -/
theorem sturmianOrbit_def (α θ : ℝ) :
    sturmianOrbit α θ = fun n : ℤ ↦ (⌊(n : ℝ) * α + θ⌋ : ℝ) := rfl

/-- Pointwise evaluation of `Dynamics.sturmianOrbit`. -/
@[simp, grind =]
theorem sturmianOrbit_apply (α θ : ℝ) (n : ℤ) :
    sturmianOrbit α θ n = (⌊(n : ℝ) * α + θ⌋ : ℝ) := rfl

/-- The unit-step sequence taking value `0` for `n ≤ 0` and `1` for `1 ≤ n`, witnessing a weak
Birkhoff orbit that does not arise from any `CircleDeg1Lift`. -/
def stepBirkhoffOrbit (n : ℤ) : ℝ := if 1 ≤ n then 1 else 0

/-- Definitional unfolding of `Dynamics.stepBirkhoffOrbit`. -/
theorem stepBirkhoffOrbit_def :
    stepBirkhoffOrbit = fun n : ℤ ↦ if 1 ≤ n then (1 : ℝ) else 0 := rfl

/-- Pointwise evaluation of `Dynamics.stepBirkhoffOrbit`. -/
@[simp, grind =]
theorem stepBirkhoffOrbit_apply (n : ℤ) :
    stepBirkhoffOrbit n = if 1 ≤ n then 1 else 0 := rfl

/-! ### Symmetries, Circle-Lift Orbits, and Sturmian Mechanical Sequences -/

/-- Every strictly Birkhoff orbit is a Birkhoff orbit. -/
theorem IsStrictlyBirkhoffOrbit.isBirkhoffOrbit {x : ℤ → ℝ} (hx : IsStrictlyBirkhoffOrbit x) :
    IsBirkhoffOrbit x :=
  fun n₁ n₂ k m h ↦ (hx n₁ n₂ k m h).le

/-- A sequence `x : ℤ → ℝ` is strictly Birkhoff if and only if non-strict inequalities between
integer translates are invariant under every integer time shift. -/
theorem isStrictlyBirkhoffOrbit_iff_le_iff {x : ℤ → ℝ} :
    IsStrictlyBirkhoffOrbit x ↔
      ∀ n₁ n₂ k m : ℤ, x n₁ + (m : ℝ) ≤ x n₂ ↔ x (n₁ + k) + (m : ℝ) ≤ x (n₂ + k) := by
  constructor
  · intro hx n₁ n₂ k m
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · by_contra! hlt
      have hback := hx (n₂ + k) (n₁ + k) (-k) (-m) (by push_cast; linarith)
      simp only [add_neg_cancel_right, Int.cast_neg] at hback; linarith
    · by_contra! hlt
      have hfwd := hx n₂ n₁ k (-m) (by push_cast; linarith)
      simp only [Int.cast_neg] at hfwd; linarith
  · intro hiff n₁ n₂ k m hlt
    by_contra! hle
    have hback := (hiff n₂ n₁ k (-m)).mpr (by push_cast; linarith)
    simp only [Int.cast_neg] at hback; linarith

/-- Along a strictly Birkhoff orbit, non-strict integer-translate inequalities are preserved in both
directions by every integer time shift. -/
theorem IsStrictlyBirkhoffOrbit.add_int_le_iff {x : ℤ → ℝ} (hx : IsStrictlyBirkhoffOrbit x)
    (n₁ n₂ k m : ℤ) : x n₁ + (m : ℝ) ≤ x n₂ ↔ x (n₁ + k) + (m : ℝ) ≤ x (n₂ + k) :=
  isStrictlyBirkhoffOrbit_iff_le_iff.mp hx n₁ n₂ k m

/-- Along a strictly Birkhoff orbit, integer-translate equalities `x n₁ + m = x n₂` are preserved in
both directions by every integer time shift. -/
theorem IsStrictlyBirkhoffOrbit.add_int_eq_iff {x : ℤ → ℝ} (hx : IsStrictlyBirkhoffOrbit x)
    (n₁ n₂ k m : ℤ) : x n₁ + (m : ℝ) = x n₂ ↔ x (n₁ + k) + (m : ℝ) = x (n₂ + k) := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h1 := (hx.add_int_le_iff n₁ n₂ k m).mp heq.le
    have h2 := (hx.add_int_le_iff n₂ n₁ k (-m)).mp (by push_cast; linarith)
    simp only [Int.cast_neg] at h2; linarith
  · have h1 := (hx.add_int_le_iff n₁ n₂ k m).mpr heq.le
    have h2 := (hx.add_int_le_iff n₂ n₁ k (-m)).mpr (by push_cast; linarith)
    simp only [Int.cast_neg] at h2; linarith

/-- Adding a real constant `c` preserves the Birkhoff orbit property. -/
theorem IsBirkhoffOrbit.add_const {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x) (c : ℝ) :
    IsBirkhoffOrbit (fun n ↦ x n + c) :=
  fun n₁ n₂ k m hlt ↦ by linarith [hx n₁ n₂ k m (by linarith)]

/-- Adding a real constant `c` preserves the strictly Birkhoff orbit property. -/
theorem IsStrictlyBirkhoffOrbit.add_const {x : ℤ → ℝ} (hx : IsStrictlyBirkhoffOrbit x) (c : ℝ) :
    IsStrictlyBirkhoffOrbit (fun n ↦ x n + c) :=
  fun n₁ n₂ k m hlt ↦ by linarith [hx n₁ n₂ k m (by linarith)]

/-- Shifting time by an integer `s` preserves the Birkhoff orbit property. -/
theorem IsBirkhoffOrbit.shift {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x) (s : ℤ) :
    IsBirkhoffOrbit (fun n ↦ x (n + s)) :=
  fun n₁ n₂ k m hlt ↦ by simpa only [add_right_comm _ k s] using hx (n₁ + s) (n₂ + s) k m hlt

/-- Shifting time by an integer `s` preserves the strictly Birkhoff orbit property. -/
theorem IsStrictlyBirkhoffOrbit.shift {x : ℤ → ℝ} (hx : IsStrictlyBirkhoffOrbit x) (s : ℤ) :
    IsStrictlyBirkhoffOrbit (fun n ↦ x (n + s)) :=
  fun n₁ n₂ k m hlt ↦ by simpa only [add_right_comm _ k s] using hx (n₁ + s) (n₂ + s) k m hlt

/-- Simultaneous time and space reversal `n ↦ -x (-n)` preserves the Birkhoff orbit property. -/
theorem IsBirkhoffOrbit.neg_comp_neg {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x) :
    IsBirkhoffOrbit (fun n ↦ -x (-n)) := by
  intro n₁ n₂ k m hlt
  have hrev := hx (-n₂) (-n₁) (-k) m (by linarith)
  simp only [← neg_add] at hrev; linarith

/-- Simultaneous time and space reversal `n ↦ -x (-n)` preserves `IsStrictlyBirkhoffOrbit`. -/
theorem IsStrictlyBirkhoffOrbit.neg_comp_neg {x : ℤ → ℝ} (hx : IsStrictlyBirkhoffOrbit x) :
    IsStrictlyBirkhoffOrbit (fun n ↦ -x (-n)) := by
  intro n₁ n₂ k m hlt
  have hrev := hx (-n₂) (-n₁) (-k) m (by linarith)
  simp only [← neg_add] at hrev; linarith

/-- Shearing a Birkhoff orbit by `n ↦ x n + a * n` (`a : ℤ`) preserves `IsBirkhoffOrbit`. -/
theorem IsBirkhoffOrbit.add_int_mul {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x) (a : ℤ) :
    IsBirkhoffOrbit (fun n ↦ x n + (a : ℝ) * (n : ℝ)) := by
  intro n₁ n₂ k m hlt
  have hle := hx n₁ n₂ k (m + a * (n₁ - n₂)) (by push_cast; linarith)
  push_cast at hle ⊢; linarith

/-- Shearing a strictly Birkhoff orbit by `n ↦ x n + a * n` (`a : ℤ`) preserves
`IsStrictlyBirkhoffOrbit`. -/
theorem IsStrictlyBirkhoffOrbit.add_int_mul {x : ℤ → ℝ} (hx : IsStrictlyBirkhoffOrbit x) (a : ℤ) :
    IsStrictlyBirkhoffOrbit (fun n ↦ x n + (a : ℝ) * (n : ℝ)) := by
  intro n₁ n₂ k m hlt
  have hlt_step := hx n₁ n₂ k (m + a * (n₁ - n₂)) (by push_cast; linarith)
  push_cast at hlt_step ⊢; linarith

private lemma circleDeg1Lift_pow_orbit (F : CircleDeg1Lift) {x : ℤ → ℝ}
    (hx : ∀ n : ℤ, x (n + 1) = F (x n)) (n : ℤ) :
    ∀ j : ℕ, (F ^ j) (x n) = x (n + (j : ℤ))
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ', CircleDeg1Lift.mul_apply, circleDeg1Lift_pow_orbit F hx n j, ← hx]
    push_cast; ring_nf

private lemma circleDeg1Lift_orbit_neg_step (F : CircleDeg1Lift) {x : ℤ → ℝ}
    (hx : ∀ n : ℤ, x (n + 1) = F (x n)) {n₁ n₂ k m : ℤ} (hk : ¬ 0 ≤ k)
    (hge : x (n₂ + k) ≤ x (n₁ + k) + (m : ℝ)) : x n₂ ≤ x n₁ + (m : ℝ) := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
  have hstep := (F ^ j).mono (show x (n₂ + k) + ((-m : ℤ) : ℝ) ≤ x (n₁ + k) by push_cast; linarith)
  rw [(F ^ j).map_add_int, circleDeg1Lift_pow_orbit F hx (n₂ + k) j,
    circleDeg1Lift_pow_orbit F hx (n₁ + k) j, show n₂ + k + (j : ℤ) = n₂ by omega,
    show n₁ + k + (j : ℤ) = n₁ by omega, Int.cast_neg] at hstep
  linarith

/-- Every bi-infinite orbit `x : ℤ → ℝ` of `F : CircleDeg1Lift` satisfying `x (n + 1) = F (x n)` for
all `n : ℤ` is a Birkhoff orbit. -/
theorem isBirkhoffOrbit_of_circleDeg1Lift (F : CircleDeg1Lift) {x : ℤ → ℝ}
    (hx : ∀ n : ℤ, x (n + 1) = F (x n)) : IsBirkhoffOrbit x := by
  intro n₁ n₂ k m hlt
  by_cases hk : 0 ≤ k
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [← circleDeg1Lift_pow_orbit F hx n₁ j, ← circleDeg1Lift_pow_orbit F hx n₂ j,
      ← (F ^ j).map_add_int]
    exact (F ^ j).mono hlt.le
  · by_contra! hgt; linarith [circleDeg1Lift_orbit_neg_step F hx hk hgt.le]

/-- Every bi-infinite orbit `x : ℤ → ℝ` of a monotone unit-periodic map `F : ℝ → ℝ` (`F (t + 1) =
F t + 1`) satisfying `x (n + 1) = F (x n)` for all `n : ℤ` is a Birkhoff orbit. -/
theorem isBirkhoffOrbit_of_monotone_periodic {F : ℝ → ℝ} (hmono : Monotone F)
    (hper : ∀ t : ℝ, F (t + 1) = F t + 1) {x : ℤ → ℝ} (hx : ∀ n : ℤ, x (n + 1) = F (x n)) :
    IsBirkhoffOrbit x :=
  isBirkhoffOrbit_of_circleDeg1Lift ⟨⟨F, hmono⟩, hper⟩ hx

/-- Every bi-infinite orbit `x : ℤ → ℝ` of a strictly monotone unit-periodic map `F : ℝ → ℝ`
(`F (t + 1) = F t + 1`) satisfying `x (n + 1) = F (x n)` for all `n : ℤ` is strictly Birkhoff. -/
theorem isStrictlyBirkhoffOrbit_of_strictMono_periodic {F : ℝ → ℝ} (hstrict : StrictMono F)
    (hper : ∀ t : ℝ, F (t + 1) = F t + 1) {x : ℤ → ℝ} (hx : ∀ n : ℤ, x (n + 1) = F (x n)) :
    IsStrictlyBirkhoffOrbit x := by
  let F' : CircleDeg1Lift := ⟨⟨F, hstrict.monotone⟩, hper⟩
  intro n₁ n₂ k m hlt
  by_cases hk : 0 ≤ k
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [← circleDeg1Lift_pow_orbit F' hx n₁ j, ← circleDeg1Lift_pow_orbit F' hx n₂ j,
      ← (F' ^ j).map_add_int, CircleDeg1Lift.coe_pow]
    exact (hstrict.iterate j) hlt
  · by_contra! hge; linarith [circleDeg1Lift_orbit_neg_step F' hx hk hge]

/-- For every invertible degree-one circle lift `F : CircleDeg1Liftˣ` and initial point `x₀ : ℝ`,
the bi-infinite `ℤ`-orbit `n ↦ (F ^ n) x₀` is a strictly Birkhoff orbit. -/
theorem isStrictlyBirkhoffOrbit_circleDeg1LiftUnits_zpow (F : CircleDeg1Liftˣ) (x₀ : ℝ) :
    IsStrictlyBirkhoffOrbit (fun n : ℤ ↦ ((F ^ n : CircleDeg1Liftˣ) : ℝ → ℝ) x₀) := by
  refine isStrictlyBirkhoffOrbit_of_strictMono_periodic
    (CircleDeg1Lift.toOrderIso F).strictMono (F : CircleDeg1Lift).map_add_one fun n ↦ ?_
  rw [add_comm n 1, zpow_add, zpow_one]; rfl

/-- If `F : ℝ → ℝ` is monotone, commutes with unit translation (`F (t + 1) = F t + 1`), and has a
two-sided inverse `F_inv : ℝ → ℝ`, then for every `x₀ : ℝ` the two-sided iterate orbit sending
`n ≥ 0` to `F^[n.toNat] x₀` and `n < 0` to `F_inv^[(-n).toNat] x₀` is strictly Birkhoff. -/
theorem isStrictlyBirkhoffOrbit_of_leftInverse_rightInverse {F F_inv : ℝ → ℝ}
    (hmono : Monotone F) (hper : ∀ t : ℝ, F (t + 1) = F t + 1)
    (hleft : Function.LeftInverse F_inv F) (hright : Function.RightInverse F_inv F) (x₀ : ℝ) :
    IsStrictlyBirkhoffOrbit
      (fun n : ℤ ↦ if 0 ≤ n then F^[n.toNat] x₀ else F_inv^[(-n).toNat] x₀) := by
  refine isStrictlyBirkhoffOrbit_of_strictMono_periodic
    (hmono.strictMono_of_injective hleft.injective) hper fun n ↦ ?_
  by_cases hn : 0 ≤ n
  · simp only [hn, show 0 ≤ n + 1 by omega, ↓reduceIte,
      show (n + 1).toNat = n.toNat + 1 by omega, Function.iterate_succ_apply']
  · by_cases hn1 : 0 ≤ n + 1
    · obtain rfl : n = -1 := by omega
      simp only [show ¬(0 ≤ (-1 : ℤ)) by omega, show (0 : ℤ) ≤ -1 + 1 by omega, ↓reduceIte]
      simpa using (hright x₀).symm
    · simp only [hn, hn1, ↓reduceIte, show (-n).toNat = (-(n + 1)).toNat + 1 by omega,
        Function.iterate_succ_apply']
      exact (hright _).symm

/-- Every rigid linear orbit `linearBirkhoffOrbit α θ` (`n ↦ n * α + θ`) is strictly Birkhoff. -/
theorem isStrictlyBirkhoffOrbit_linearBirkhoffOrbit (α θ : ℝ) :
    IsStrictlyBirkhoffOrbit (linearBirkhoffOrbit α θ) := by
  intro n₁ n₂ k m hlt
  simp only [linearBirkhoffOrbit_apply] at hlt ⊢; push_cast; linarith

/-- Every rigid linear orbit `linearBirkhoffOrbit α θ` is a Birkhoff orbit. -/
theorem isBirkhoffOrbit_linearBirkhoffOrbit (α θ : ℝ) :
    IsBirkhoffOrbit (linearBirkhoffOrbit α θ) :=
  (isStrictlyBirkhoffOrbit_linearBirkhoffOrbit α θ).isBirkhoffOrbit

/-- Every Sturmian lower mechanical orbit `sturmianOrbit α θ` (`n ↦ ⌊n * α + θ⌋`) is Birkhoff. -/
theorem isBirkhoffOrbit_sturmianOrbit (α θ : ℝ) :
    IsBirkhoffOrbit (sturmianOrbit α θ) := by
  intro n₁ n₂ k m hlt
  simp only [sturmianOrbit_apply] at hlt ⊢
  have hlt_int : ⌊(n₁ : ℝ) * α + θ⌋ + m < ⌊(n₂ : ℝ) * α + θ⌋ := by exact_mod_cast hlt
  have hle_real : ((⌊(n₁ : ℝ) * α + θ⌋ + m + 1 : ℤ) : ℝ) ≤ (⌊(n₂ : ℝ) * α + θ⌋ : ℝ) :=
    Int.cast_le.mpr (by omega)
  have hstep_real : ((n₁ + k : ℤ) : ℝ) * α + θ + (m : ℝ) ≤ ((n₂ + k : ℤ) : ℝ) * α + θ := by
    have hn₁_lt := Int.lt_floor_add_one ((n₁ : ℝ) * α + θ)
    have hn₂_ge := Int.floor_le ((n₂ : ℝ) * α + θ)
    push_cast at hle_real ⊢; linarith
  have hfloor := Int.floor_mono hstep_real
  rw [Int.floor_add_intCast] at hfloor
  exact_mod_cast hfloor

/-- Every `k`-step integer increment `⌊(n + k) * α + θ⌋ - ⌊n * α + θ⌋` of a Sturmian lower
mechanical sequence equals either `⌊k * α⌋` or `⌈k * α⌉` (the balanced-word property). -/
theorem floor_add_mul_sub_floor_eq_floor_or_ceil (α θ : ℝ) (n k : ℤ) :
    ⌊((n + k : ℤ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋ = ⌊(k : ℝ) * α⌋ ∨
      ⌊((n + k : ℤ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋ = ⌈(k : ℝ) * α⌉ := by
  set d : ℤ := ⌊((n + k : ℤ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋
  set a : ℤ := ⌊(k : ℝ) * α⌋
  set b : ℤ := ⌈(k : ℝ) * α⌉
  have hu1 : (n : ℝ) * α + θ - 1 < (⌊(n : ℝ) * α + θ⌋ : ℝ) := Int.sub_one_lt_floor _
  have hu2 : (⌊(n : ℝ) * α + θ⌋ : ℝ) ≤ (n : ℝ) * α + θ := Int.floor_le _
  have hv1 : ((n + k : ℤ) : ℝ) * α + θ - 1 < (⌊((n + k : ℤ) : ℝ) * α + θ⌋ : ℝ) :=
    Int.sub_one_lt_floor _
  have hv2 : (⌊((n + k : ℤ) : ℝ) * α + θ⌋ : ℝ) ≤ ((n + k : ℤ) : ℝ) * α + θ := Int.floor_le _
  have ha : (a : ℝ) ≤ (k : ℝ) * α := Int.floor_le _
  have hb : (k : ℝ) * α ≤ (b : ℝ) := Int.le_ceil _
  have hab : b ≤ a + 1 := Int.ceil_le.mpr (by push_cast; exact (Int.lt_floor_add_one _).le)
  have hd_gt : ((a - 1 : ℤ) : ℝ) < (d : ℝ) := by
    dsimp only [d]; rw [Int.cast_sub, Int.cast_sub, Int.cast_one]
    have hv1' : ((n : ℝ) + (k : ℝ)) * α + θ - 1 < (⌊((n + k : ℤ) : ℝ) * α + θ⌋ : ℝ) := by
      simpa only [Int.cast_add] using hv1
    linarith
  have hd_lt : (d : ℝ) < ((b + 1 : ℤ) : ℝ) := by
    dsimp only [d]; rw [Int.cast_sub, Int.cast_add b 1, Int.cast_one]
    have hv2' : (⌊((n + k : ℤ) : ℝ) * α + θ⌋ : ℝ) ≤ ((n : ℝ) + (k : ℝ)) * α + θ := by
      simpa only [Int.cast_add] using hv2
    linarith
  have had : a - 1 < d := Int.cast_lt.mp hd_gt
  have hdb : d < b + 1 := Int.cast_lt.mp hd_lt
  omega

/-- Every `k`-step real increment `sturmianOrbit α θ (n + k) - sturmianOrbit α θ n` belongs to the
two-element set `{⌊k * α⌋, ⌈k * α⌉}`. -/
theorem sturmianOrbit_add_sub_mem (α θ : ℝ) (n k : ℤ) :
    sturmianOrbit α θ (n + k) - sturmianOrbit α θ n ∈
      ({(⌊(k : ℝ) * α⌋ : ℝ), (⌈(k : ℝ) * α⌉ : ℝ)} : Set ℝ) := by
  simp only [sturmianOrbit_apply, ← Int.cast_sub, mem_insert_iff, mem_singleton_iff]
  exact (floor_add_mul_sub_floor_eq_floor_or_ceil α θ n k).imp
    (congrArg Int.cast) (congrArg Int.cast)

/-! ### Uniform Unit Discrepancy and Existence of the Orbit Rotation Number -/

private lemma sub_sub_le_one {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x) (k₁ k₂ d : ℤ) :
    (x (k₁ + d) - x k₁) - (x (k₂ + d) - x k₂) ≤ 1 := by
  by_contra! hgt
  set A : ℝ := x k₁ - x k₂
  set m : ℤ := ⌊A⌋ + 1
  have hlt : x k₁ + ((-m : ℤ) : ℝ) < x k₂ := by
    have hA : A < (m : ℝ) := by
      simp only [m, Int.cast_add, Int.cast_one]; exact Int.lt_floor_add_one A
    simp only [A, Int.cast_neg] at hA ⊢; linarith
  have hle := hx k₁ k₂ d (-m) hlt
  have hm_le : (m : ℝ) ≤ A + 1 := by
    simp only [m, Int.cast_add, Int.cast_one]; linarith [Int.floor_le A]
  simp only [A, Int.cast_neg] at hle hm_le; linarith

/-- Uniform unit discrepancy of increments for a Birkhoff orbit: any two `d`-step increments differ
by at most `1` in absolute value. -/
theorem IsBirkhoffOrbit.abs_sub_sub_le_one {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x) (k₁ k₂ d : ℤ) :
    |(x (k₁ + d) - x k₁) - (x (k₂ + d) - x k₂)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [sub_sub_le_one hx k₂ k₁ d], sub_sub_le_one hx k₁ k₂ d⟩

private lemma sub_sub_lt_one {x : ℤ → ℝ} (hx : IsStrictlyBirkhoffOrbit x) (k₁ k₂ d : ℤ) :
    (x (k₁ + d) - x k₁) - (x (k₂ + d) - x k₂) < 1 := by
  set A : ℝ := x k₁ - x k₂
  set m : ℤ := ⌊A⌋ + 1
  have hlt : x k₁ + ((-m : ℤ) : ℝ) < x k₂ := by
    have hA : A < (m : ℝ) := by
      simp only [m, Int.cast_add, Int.cast_one]; exact Int.lt_floor_add_one A
    simp only [A, Int.cast_neg] at hA ⊢; linarith
  have hstep := hx k₁ k₂ d (-m) hlt
  have hm_le : (m : ℝ) ≤ A + 1 := by
    simp only [m, Int.cast_add, Int.cast_one]; linarith [Int.floor_le A]
  simp only [A, Int.cast_neg] at hstep hm_le; linarith

/-- Strict unit discrepancy of increments for a strictly Birkhoff orbit: any two `d`-step
increments differ by strictly less than `1` in absolute value. -/
theorem IsStrictlyBirkhoffOrbit.abs_sub_sub_lt_one {x : ℤ → ℝ} (hx : IsStrictlyBirkhoffOrbit x)
    (k₁ k₂ d : ℤ) : |(x (k₁ + d) - x k₁) - (x (k₂ + d) - x k₂)| < 1 :=
  abs_lt.mpr ⟨by linarith [sub_sub_lt_one hx k₂ k₁ d], sub_sub_lt_one hx k₁ k₂ d⟩

private lemma abs_telescope_sub_mul_le {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x) (n k : ℤ) :
    ∀ q : ℕ, |(x (n + ((q + 1 : ℕ) : ℤ) * k) - x n) - ((q + 1 : ℕ) : ℝ) * (x (n + k) - x n)| ≤
      (q : ℝ)
  | 0 => by simp
  | q + 1 => by
    have hstep := hx.abs_sub_sub_le_one (n + ((q + 1 : ℕ) : ℤ) * k) n k
    have hih := abs_telescope_sub_mul_le hx n k q
    rw [show n + ((q + 1 + 1 : ℕ) : ℤ) * k = (n + ((q + 1 : ℕ) : ℤ) * k) + k by push_cast; ring]
    rw [abs_le] at hstep hih ⊢
    push_cast at hstep hih ⊢
    exact ⟨by linarith, by linarith⟩

/-- For every Birkhoff orbit `x`, the average increment `(x n - x 0) / n` converges in `ℝ` to
`birkhoffRotationNumber x` as `n → ∞` in `ℕ`. -/
theorem IsBirkhoffOrbit.tendsto_birkhoffRotationNumber {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x) :
    Tendsto (fun n : ℕ ↦ (x n - x 0) / (n : ℝ)) atTop (𝓝 (birkhoffRotationNumber x)) := by
  let v : ℕ → ℝ := fun m ↦ (x ((m + 1 : ℕ) : ℤ) - x 0) / ((m + 1 : ℕ) : ℝ)
  have hv_dist : ∀ m n : ℕ, dist (v m) (v n) ≤ 1 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by
    intro m n
    have hmn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 := abs_telescope_sub_mul_le hx 0 ((n + 1 : ℕ) : ℤ) m
    have h2 := abs_telescope_sub_mul_le hx 0 ((m + 1 : ℕ) : ℤ) n
    simp only [zero_add] at h1 h2
    rw [mul_comm ((n + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ)] at h2
    have hcross : |((n + 1 : ℕ) : ℝ) * (x ((m + 1 : ℕ) : ℤ) - x 0) -
        ((m + 1 : ℕ) : ℝ) * (x ((n + 1 : ℕ) : ℤ) - x 0)| ≤
          ((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) := by
      have hsum : (m : ℝ) + (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      rw [abs_le] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
    rw [Real.dist_eq, show v m - v n = (((n + 1 : ℕ) : ℝ) * (x ((m + 1 : ℕ) : ℤ) - x 0) -
        ((m + 1 : ℕ) : ℝ) * (x ((n + 1 : ℕ) : ℤ) - x 0)) /
          (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) by simp only [v]; field_simp,
      abs_div, abs_of_pos hmn_pos, show 1 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) =
        (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) by
          field_simp; ring]
    exact div_le_div_of_nonneg_right hcross hmn_pos.le
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hbd : ∀ k : ℕ, K ≤ k → 1 / ((k + 1 : ℕ) : ℝ) < ε / 2 := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hkK : 2 / ε < ((k + 1 : ℕ) : ℝ) :=
        hK.trans_le (by exact_mod_cast Nat.le_add_right_of_le hk)
      rw [div_lt_iff₀ hε] at hkK; rw [div_lt_iff₀ hk_pos]; linarith
    linarith [hv_dist m n, hbd m hm, hbd n hn]
  obtain ⟨ρ, hρ⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have h_tendsto : Tendsto (fun n : ℕ ↦ (x n - x 0) / (n : ℝ)) atTop (𝓝 ρ) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa only [v, Nat.cast_add, Nat.cast_one] using hρ)
  rwa [birkhoffRotationNumber_eq_of_tendsto h_tendsto]

/-- Every `k`-step increment of a Birkhoff orbit deviates from `k * birkhoffRotationNumber x` by at
most `1` in absolute value, uniformly across all `n k : ℤ`. -/
theorem IsBirkhoffOrbit.abs_sub_sub_mul_birkhoffRotationNumber_le_one {x : ℤ → ℝ}
    (hx : IsBirkhoffOrbit x) (n k : ℤ) :
    |x (n + k) - x n - (k : ℝ) * birkhoffRotationNumber x| ≤ 1 := by
  have hmul_pos : ∀ p : ℕ, 0 < p →
      Tendsto (fun q : ℕ ↦ (x (((q + 1 : ℕ) : ℤ) * (p : ℤ)) - x 0) / ((q + 1 : ℕ) : ℝ))
        atTop (𝓝 ((p : ℝ) * birkhoffRotationNumber x)) := fun p hp_pos ↦ by
    have hsub : Tendsto (fun q : ℕ ↦ (q + 1) * p) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun q hq ↦ by nlinarith⟩
    refine (hx.tendsto_birkhoffRotationNumber.comp hsub |>.const_mul (p : ℝ)).congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    push_cast; field_simp
  have hmul_tendsto :
      Tendsto (fun q : ℕ ↦ (x (((q + 1 : ℕ) : ℤ) * k) - x 0) / ((q + 1 : ℕ) : ℝ))
        atTop (𝓝 ((k : ℝ) * birkhoffRotationNumber x)) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [mul_zero, sub_self, zero_div, Int.cast_zero, zero_mul, tendsto_const_nhds]
    · by_cases hk_pos : 0 < k
      · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hk_pos.le
        simpa only [Int.cast_natCast] using hmul_pos p (by omega)
      · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
        have hpos_lim := hmul_pos p (by omega)
        have hsum_zero : Tendsto
            (fun q : ℕ ↦ ((x (((q + 1 : ℕ) : ℤ) * k) - x 0) +
              (x (((q + 1 : ℕ) : ℤ) * (p : ℤ)) - x 0)) / ((q + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          rw [tendsto_iff_dist_tendsto_zero]
          refine squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ ?_)
            ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1))
          dsimp only [Function.comp_def]
          have hq_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hq_pos, Nat.cast_add, Nat.cast_one]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hsym := hx.abs_sub_sub_le_one (((q + 1 : ℕ) : ℤ) * k) 0
            (((q + 1 : ℕ) : ℤ) * (p : ℤ))
          rw [show ((q + 1 : ℕ) : ℤ) * k + ((q + 1 : ℕ) : ℤ) * (p : ℤ) = 0 by
            rw [show k = -(p : ℤ) by omega]; ring, zero_add] at hsym
          rw [abs_le] at hsym ⊢; push_cast at hsym ⊢
          exact ⟨by linarith [hsym.2], by linarith [hsym.1]⟩
        have hdiff := hsum_zero.sub hpos_lim
        rw [show 0 - (p : ℝ) * birkhoffRotationNumber x = (k : ℝ) * birkhoffRotationNumber x by
          rw [show k = -(p : ℤ) by omega]; push_cast; ring] at hdiff
        exact hdiff.congr fun q ↦ by ring
  refine le_of_tendsto' (tendsto_const_nhds.sub hmul_tendsto).abs fun q ↦ ?_
  have hq_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have htel := abs_telescope_sub_mul_le hx n k q
  have hbase := hx.abs_sub_sub_le_one n 0 (((q + 1 : ℕ) : ℤ) * k)
  rw [zero_add] at hbase
  rw [show (x (n + k) - x n) - (x (((q + 1 : ℕ) : ℤ) * k) - x 0) / ((q + 1 : ℕ) : ℝ) =
    (((q + 1 : ℕ) : ℝ) * (x (n + k) - x n) - (x (((q + 1 : ℕ) : ℤ) * k) - x 0)) /
      ((q + 1 : ℕ) : ℝ) by field_simp, abs_div, abs_of_pos hq_pos, div_le_one hq_pos]
  have hq1 : (q : ℝ) + 1 = ((q + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [abs_le] at htel hbase ⊢
  exact ⟨by linarith, by linarith⟩

/-- Every `k`-step increment of a strictly Birkhoff orbit deviates from
`k * birkhoffRotationNumber x` by strictly less than `1` in absolute value. -/
theorem IsStrictlyBirkhoffOrbit.abs_sub_sub_mul_birkhoffRotationNumber_lt_one {x : ℤ → ℝ}
    (hx : IsStrictlyBirkhoffOrbit x) (n k : ℤ) :
    |x (n + k) - x n - (k : ℝ) * birkhoffRotationNumber x| < 1 := by
  have h1 := hx.abs_sub_sub_lt_one (n + k) n k
  have h2 := hx.isBirkhoffOrbit.abs_sub_sub_mul_birkhoffRotationNumber_le_one n (k + k)
  rw [← add_assoc n k k] at h2
  have hid : 2 * (x (n + k) - x n - (k : ℝ) * birkhoffRotationNumber x) =
      (x (n + k + k) - x n - ((k + k : ℤ) : ℝ) * birkhoffRotationNumber x) -
        ((x (n + k + k) - x (n + k)) - (x (n + k) - x n)) := by push_cast; ring
  rw [abs_lt] at h1 ⊢; rw [abs_le] at h2
  exact ⟨by linarith, by linarith⟩

/-- Basepoint independence of `birkhoffRotationNumber`: for every `n₀ : ℤ`, `(x (n₀ + n) - x n₀)/n`
converges to `birkhoffRotationNumber x` as `n → ∞` in `ℕ`. -/
theorem IsBirkhoffOrbit.tendsto_birkhoffRotationNumber_add {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x)
    (n₀ : ℤ) :
    Tendsto (fun n : ℕ ↦ (x (n₀ + n) - x n₀) / (n : ℝ)) atTop (𝓝 (birkhoffRotationNumber x)) := by
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1))
  dsimp only [Function.comp_def]
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, div_sub' hn_pos.ne', abs_div, abs_of_pos hn_pos, Nat.cast_add, Nat.cast_one]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hdev := hx.abs_sub_sub_mul_birkhoffRotationNumber_le_one n₀ ((n + 1 : ℕ) : ℤ)
  push_cast at hdev ⊢; exact hdev

/-- Lower integer-part bound for increments of a Birkhoff orbit: for all `n k : ℤ`,
`⌊k * birkhoffRotationNumber x⌋ - 1 ≤ ⌊x (n + k) - x n⌋`. -/
theorem IsBirkhoffOrbit.floor_mul_birkhoffRotationNumber_sub_one_le_floor_sub {x : ℤ → ℝ}
    (hx : IsBirkhoffOrbit x) (n k : ℤ) :
    ⌊(k : ℝ) * birkhoffRotationNumber x⌋ - 1 ≤ ⌊x (n + k) - x n⌋ := by
  rw [Int.le_floor, Int.cast_sub, Int.cast_one]
  have hdev := (abs_le.mp (hx.abs_sub_sub_mul_birkhoffRotationNumber_le_one n k)).1
  linarith [Int.floor_le ((k : ℝ) * birkhoffRotationNumber x)]

/-- Sharp unconditional upper integer-part bound for increments of a Birkhoff orbit: for all
`n k : ℤ`, `⌊x (n + k) - x n⌋ ≤ ⌊k * birkhoffRotationNumber x⌋ + 1`. -/
theorem IsBirkhoffOrbit.floor_sub_le_floor_mul_birkhoffRotationNumber_add_one {x : ℤ → ℝ}
    (hx : IsBirkhoffOrbit x) (n k : ℤ) :
    ⌊x (n + k) - x n⌋ ≤ ⌊(k : ℝ) * birkhoffRotationNumber x⌋ + 1 := by
  have hdev := (abs_le.mp (hx.abs_sub_sub_mul_birkhoffRotationNumber_le_one n k)).2
  simpa only [Int.floor_add_one] using
    Int.floor_mono (show x (n + k) - x n ≤ (k : ℝ) * birkhoffRotationNumber x + 1 by linarith)

/-- Whenever `k * birkhoffRotationNumber x` is not an integer, every Birkhoff orbit satisfies the
ceiling bound `⌊x (n + k) - x n⌋ ≤ ⌈k * birkhoffRotationNumber x⌉`. -/
theorem IsBirkhoffOrbit.floor_sub_le_ceil_mul_birkhoffRotationNumber_of_ne_int {x : ℤ → ℝ}
    (hx : IsBirkhoffOrbit x) {n k : ℤ}
    (hne : ∀ m : ℤ, (k : ℝ) * birkhoffRotationNumber x ≠ (m : ℝ)) :
    ⌊x (n + k) - x n⌋ ≤ ⌈(k : ℝ) * birkhoffRotationNumber x⌉ := by
  have hle := hx.floor_sub_le_floor_mul_birkhoffRotationNumber_add_one n k
  have hfl_lt :
      (⌊(k : ℝ) * birkhoffRotationNumber x⌋ : ℝ) < (k : ℝ) * birkhoffRotationNumber x :=
    lt_of_le_of_ne (Int.floor_le _) (hne _).symm
  have hlt_int := Int.cast_lt.mp (hfl_lt.trans_le (Int.le_ceil _))
  omega

/-- For every strictly Birkhoff orbit, `⌊x (n + k) - x n⌋ ≤ ⌈k * birkhoffRotationNumber x⌉` holds
unconditionally for all `n k : ℤ`. -/
theorem IsStrictlyBirkhoffOrbit.floor_sub_le_ceil_mul_birkhoffRotationNumber {x : ℤ → ℝ}
    (hx : IsStrictlyBirkhoffOrbit x) (n k : ℤ) :
    ⌊x (n + k) - x n⌋ ≤ ⌈(k : ℝ) * birkhoffRotationNumber x⌉ := by
  have hdev := (abs_lt.mp (hx.abs_sub_sub_mul_birkhoffRotationNumber_lt_one n k)).2
  have hceil := Int.le_ceil ((k : ℝ) * birkhoffRotationNumber x)
  have hfl := Int.floor_le (x (n + k) - x n)
  have hlt_real :
      (⌊x (n + k) - x n⌋ : ℝ) < ((⌈(k : ℝ) * birkhoffRotationNumber x⌉ + 1 : ℤ) : ℝ) := by
    push_cast; linarith
  have hlt_int := Int.cast_lt.mp hlt_real
  omega

/-- Shift invariance of `birkhoffRotationNumber` for Birkhoff orbits. -/
theorem IsBirkhoffOrbit.birkhoffRotationNumber_shift {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x)
    (s : ℤ) : birkhoffRotationNumber (fun n ↦ x (n + s)) = birkhoffRotationNumber x := by
  refine birkhoffRotationNumber_eq_of_tendsto ?_
  refine (hx.tendsto_birkhoffRotationNumber_add s).congr fun n ↦ ?_
  rw [zero_add, add_comm s (n : ℤ)]

/-- Additive constant invariance of `birkhoffRotationNumber` for arbitrary sequences `x : ℤ → ℝ`. -/
theorem birkhoffRotationNumber_add_const (x : ℤ → ℝ) (c : ℝ) :
    birkhoffRotationNumber (fun n ↦ x n + c) = birkhoffRotationNumber x := by
  let avgVal : (ℕ → ℝ) → ℝ := fun u ↦
    @ite ℝ (∃ ρ : ℝ, Tendsto u atTop (𝓝 ρ)) (Classical.propDecidable _) (limUnder atTop u) 0
  change avgVal (fun n : ℕ ↦ ((x n + c) - (x 0 + c)) / (n : ℝ)) =
    avgVal (fun n : ℕ ↦ (x n - x 0) / (n : ℝ))
  exact congrArg avgVal (funext fun n ↦ by ring)

/-- Invariance of `birkhoffRotationNumber` under simultaneous time and space reversal
`n ↦ -x (-n)` for Birkhoff orbits. -/
theorem IsBirkhoffOrbit.birkhoffRotationNumber_neg_comp_neg {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x) :
    birkhoffRotationNumber (fun n ↦ -x (-n)) = birkhoffRotationNumber x := by
  refine birkhoffRotationNumber_eq_of_tendsto ((tendsto_add_atTop_iff_nat 1).mp ?_)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1))
  dsimp only [Function.comp_def]
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, div_sub' hn_pos.ne', abs_div, abs_of_pos hn_pos, Nat.cast_add, Nat.cast_one]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hdev := hx.abs_sub_sub_mul_birkhoffRotationNumber_le_one
    (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
  rw [neg_add_cancel] at hdev; rw [neg_zero]
  convert hdev using 2; push_cast; ring

/-- Integer linear shear formula for `birkhoffRotationNumber`: shearing a Birkhoff orbit `x` by
`n ↦ x n + a * n` (`a : ℤ`) shifts its rotation number by `a`. -/
theorem IsBirkhoffOrbit.birkhoffRotationNumber_add_int_mul {x : ℤ → ℝ} (hx : IsBirkhoffOrbit x)
    (a : ℤ) :
    birkhoffRotationNumber (fun n ↦ x n + (a : ℝ) * (n : ℝ)) =
      birkhoffRotationNumber x + (a : ℝ) := by
  refine birkhoffRotationNumber_eq_of_tendsto ((tendsto_add_atTop_iff_nat 1).mp ?_)
  have hbase :
      Tendsto (fun n : ℕ ↦ (x ((n + 1 : ℕ) : ℤ) - x 0) / ((n + 1 : ℕ) : ℝ) + (a : ℝ))
        atTop (𝓝 (birkhoffRotationNumber x + (a : ℝ))) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hx.tendsto_birkhoffRotationNumber).add tendsto_const_nhds
  refine hbase.congr fun n ↦ ?_
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast at hn_ne ⊢; field_simp; ring

/-! ### Periodic Birkhoff Orbits, Circle Translation Numbers, and Separation -/

/-- Every `(p, q)`-periodic Birkhoff orbit (`1 ≤ q`) has rational rotation number `p / q`. -/
theorem IsPeriodicBirkhoffOrbit.birkhoffRotationNumber_eq {p q : ℤ} {x : ℤ → ℝ}
    (hx : IsPeriodicBirkhoffOrbit p q x) :
    birkhoffRotationNumber x = (p : ℝ) / (q : ℝ) := by
  have hiter : ∀ m : ℕ, x ((m : ℤ) * q) = x 0 + (m : ℝ) * (p : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (((m + 1 : ℕ) : ℤ) * q) = (m : ℤ) * q + q by push_cast; ring, hx.add_period, ih]
      push_cast; ring
  have hdiff_zero : |(p : ℝ) - (q : ℝ) * birkhoffRotationNumber x| = 0 := by
    by_contra hne
    have hpos : 0 < |(p : ℝ) - (q : ℝ) * birkhoffRotationNumber x| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / |(p : ℝ) - (q : ℝ) * birkhoffRotationNumber x|)
    have hdev := hx.isBirkhoffOrbit.abs_sub_sub_mul_birkhoffRotationNumber_le_one 0 ((m : ℤ) * q)
    rw [zero_add, hiter m, show x 0 + (m : ℝ) * (p : ℝ) - x 0 -
        (((m : ℤ) * q : ℤ) : ℝ) * birkhoffRotationNumber x =
          (m : ℝ) * ((p : ℝ) - (q : ℝ) * birkhoffRotationNumber x) by push_cast; ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hdev
    linarith [(div_lt_iff₀ hpos).mp hm]
  have hpq : (p : ℝ) = (q : ℝ) * birkhoffRotationNumber x :=
    sub_eq_zero.mp (abs_eq_zero.mp hdiff_zero)
  have hq_ne : (q : ℝ) ≠ 0 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hx.one_le
    linarith
  exact eq_div_of_mul_eq hq_ne (by linarith)

/-- If a strictly Birkhoff orbit `x` satisfies `x (n₀ + q) = x n₀ + p` at a single index `n₀ : ℤ`,
then `x (n + q) = x n + p` holds at every index `n : ℤ`. -/
theorem IsStrictlyBirkhoffOrbit.add_period_of_eq {p q n₀ : ℤ} {x : ℤ → ℝ}
    (hx : IsStrictlyBirkhoffOrbit x) (h0 : x (n₀ + q) = x n₀ + (p : ℝ)) (n : ℤ) :
    x (n + q) = x n + (p : ℝ) := by
  have hn := (hx.add_int_eq_iff (n₀ + q) n₀ (n - n₀) (-p)).mp (by push_cast; linarith)
  rw [show n₀ + q + (n - n₀) = n + q by ring, show n₀ + (n - n₀) = n by ring, Int.cast_neg] at hn
  linarith

/-- If a strictly Birkhoff orbit `x` satisfies `x (n₀ + q) = x n₀ + p` at a single index `n₀ : ℤ`
with `1 ≤ q`, then `x` is a `(p, q)`-periodic Birkhoff orbit. -/
theorem IsStrictlyBirkhoffOrbit.isPeriodicBirkhoffOrbit_of_eq {p q n₀ : ℤ} {x : ℤ → ℝ}
    (hx : IsStrictlyBirkhoffOrbit x) (hq : 1 ≤ q) (h0 : x (n₀ + q) = x n₀ + (p : ℝ)) :
    IsPeriodicBirkhoffOrbit p q x :=
  ⟨hq, hx.isBirkhoffOrbit, hx.add_period_of_eq h0⟩

/-- Every bi-infinite orbit `x : ℤ → ℝ` of `F : CircleDeg1Lift` satisfying `x (n + 1) = F (x n)` for
all `n : ℤ` has `birkhoffRotationNumber x = F.translationNumber`. -/
theorem birkhoffRotationNumber_eq_translationNumber (F : CircleDeg1Lift) {x : ℤ → ℝ}
    (hx : ∀ n : ℤ, x (n + 1) = F (x n)) :
    birkhoffRotationNumber x = F.translationNumber := by
  refine birkhoffRotationNumber_eq_of_tendsto ?_
  refine (F.tendsto_translationNumber (x 0)).congr fun n ↦ ?_
  rw [circleDeg1Lift_pow_orbit F hx 0 n, zero_add]

/-- Every bi-infinite orbit `x : ℤ → ℝ` of `F : CircleDeg1Lift` satisfies the ceiling increment
bound `⌊x (n + k) - x n⌋ ≤ ⌈k * birkhoffRotationNumber x⌉` unconditionally for all `n k : ℤ`. -/
theorem floor_sub_le_ceil_mul_birkhoffRotationNumber_of_circleDeg1Lift (F : CircleDeg1Lift)
    {x : ℤ → ℝ} (hx : ∀ n : ℤ, x (n + 1) = F (x n)) (n k : ℤ) :
    ⌊x (n + k) - x n⌋ ≤ ⌈(k : ℝ) * birkhoffRotationNumber x⌉ := by
  rw [birkhoffRotationNumber_eq_translationNumber F hx]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hstrict : x (n + k) - x n < (k : ℝ) * F.translationNumber + 1 := by
      by_cases hk_pos : 0 < k
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk_pos.le
        rw [← circleDeg1Lift_pow_orbit F hx n j]
        have hlt := (F ^ j).map_lt_add_translationNumber_add_one (x n)
        rw [CircleDeg1Lift.translationNumber_pow] at hlt; push_cast; linarith
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
        have hback : x n = (F ^ j) (x (n + k)) := by
          rw [circleDeg1Lift_pow_orbit F hx (n + k) j]; exact congrArg x (by omega)
        have hgt : x (n + k) + (F ^ j).translationNumber - 1 < (F ^ j) (x (n + k)) := by
          by_contra! hle
          have hceil_le := Int.le_ceil (F ^ j).translationNumber
          have hτ_le := (F ^ j).translationNumber_le_of_le_add_int
            (m := ⌈(F ^ j).translationNumber⌉ - 1) (x := x (n + k)) (by push_cast; linarith)
          have hceil_lt := Int.ceil_lt_add_one (F ^ j).translationNumber
          push_cast at hτ_le; linarith
        rw [CircleDeg1Lift.translationNumber_pow, ← hback] at hgt
        rw [show (k : ℝ) = -(j : ℝ) by rw [show k = -(j : ℤ) by omega]; push_cast; ring]
        linarith
    have hceil := Int.le_ceil ((k : ℝ) * F.translationNumber)
    have hfl := Int.floor_le (x (n + k) - x n)
    have hlt_real :
        (⌊x (n + k) - x n⌋ : ℝ) < ((⌈(k : ℝ) * F.translationNumber⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have hlt_int := Int.cast_lt.mp hlt_real
    omega

/-- If `F : CircleDeg1Lift` is continuous and has rational translation number `p / q` (`1 ≤ q`),
there exists a bi-infinite orbit `x : ℤ → ℝ` of `F` that is a `(p, q)`-periodic Birkhoff orbit with
`birkhoffRotationNumber x = p / q`. -/
theorem exists_isPeriodicBirkhoffOrbit_of_translationNumber_eq_div (F : CircleDeg1Lift)
    (hcont : Continuous F) {p q : ℤ} (hq : 1 ≤ q) (hτ : F.translationNumber = (p : ℝ) / (q : ℝ)) :
    ∃ x : ℤ → ℝ,
      (∀ n : ℤ, x (n + 1) = F (x n)) ∧
        IsPeriodicBirkhoffOrbit p q x ∧
        birkhoffRotationNumber x = (p : ℝ) / (q : ℝ) := by
  obtain ⟨q_nat, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
  have hq_pos : 0 < q_nat := by omega
  have hq_ne : (q_nat : ℤ) ≠ 0 := by omega
  obtain ⟨x₀, hx₀⟩ := (F.translationNumber_eq_rat_iff hcont hq_pos).mp (by simpa using hτ)
  let x : ℤ → ℝ :=
    fun n ↦ (F ^ (n % (q_nat : ℤ)).toNat) x₀ + ((n / (q_nat : ℤ) : ℤ) : ℝ) * (p : ℝ)
  have hx_orbit : ∀ n : ℤ, x (n + 1) = F (x n) := by
    intro n
    set r : ℤ := n % (q_nat : ℤ)
    set m : ℤ := n / (q_nat : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg n hq_ne
    have hrq : r < (q_nat : ℤ) := Int.emod_lt_of_pos n (by omega)
    have hdiv_mod : m * (q_nat : ℤ) + r = n := by
      simpa only [r, m, mul_comm] using Int.mul_ediv_add_emod n (q_nat : ℤ)
    have hFx : F (x n) = (F ^ (r.toNat + 1)) x₀ + (m : ℝ) * (p : ℝ) := by
      simp only [x, r, m]
      rw [show (m : ℝ) * (p : ℝ) = ((m * p : ℤ) : ℝ) by push_cast; ring, F.map_add_int,
        ← CircleDeg1Lift.mul_apply, ← pow_succ']
    by_cases hr1 : r + 1 < (q_nat : ℤ)
    · have hn1_eq : n + 1 = (r + 1) + m * (q_nat : ℤ) := by linarith
      have hmod1 : (n + 1) % (q_nat : ℤ) = r + 1 := by
        rw [hn1_eq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hr1]
      have hdiv1 : (n + 1) / (q_nat : ℤ) = m := by
        rw [hn1_eq, Int.add_mul_ediv_right _ _ hq_ne, Int.ediv_eq_zero_of_lt (by omega) hr1,
          zero_add]
      simp only [x, hmod1, hdiv1, show (r + 1).toNat = r.toNat + 1 by omega, hFx]
    · have hr_eq : r + 1 = (q_nat : ℤ) := by omega
      have hn1_eq : n + 1 = (m + 1) * (q_nat : ℤ) := by
        calc
          n + 1 = m * (q_nat : ℤ) + (r + 1) := by linarith
          _ = (m + 1) * (q_nat : ℤ) := by rw [hr_eq]; ring
      simp only [x, show (n + 1) % (q_nat : ℤ) = 0 by rw [hn1_eq, Int.mul_emod_left],
        show (n + 1) / (q_nat : ℤ) = m + 1 by rw [hn1_eq, Int.mul_ediv_cancel _ hq_ne],
        Int.toNat_zero, pow_zero, CircleDeg1Lift.coe_one, id_eq, hFx,
        show r.toNat + 1 = q_nat by omega, hx₀]
      push_cast; ring
  have hx_per : ∀ n : ℤ, x (n + (q_nat : ℤ)) = x n + (p : ℝ) := fun n ↦ by
    simp only [x, show (n + (q_nat : ℤ)) % (q_nat : ℤ) = n % (q_nat : ℤ) by simp,
      show (n + (q_nat : ℤ)) / (q_nat : ℤ) = n / (q_nat : ℤ) + 1 by
        simpa using Int.add_mul_ediv_right n 1 hq_ne]
    push_cast; ring
  refine ⟨x, hx_orbit, ⟨hq, isBirkhoffOrbit_of_circleDeg1Lift F hx_orbit, hx_per⟩, ?_⟩
  rw [birkhoffRotationNumber_eq_translationNumber F hx_orbit, hτ]

/-- The rotation number of the rigid linear orbit `linearBirkhoffOrbit α θ` is `α`. -/
@[simp, grind =]
theorem birkhoffRotationNumber_linearBirkhoffOrbit (α θ : ℝ) :
    birkhoffRotationNumber (linearBirkhoffOrbit α θ) = α := by
  refine birkhoffRotationNumber_eq_of_tendsto ((tendsto_add_atTop_iff_nat 1).mp ?_)
  refine tendsto_const_nhds.congr fun n ↦ ?_
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [linearBirkhoffOrbit_apply, Int.cast_zero, zero_mul, zero_add]
  push_cast; field_simp; ring

/-- The rotation number of the Sturmian lower mechanical orbit `sturmianOrbit α θ` is `α`. -/
@[simp, grind =]
theorem birkhoffRotationNumber_sturmianOrbit (α θ : ℝ) :
    birkhoffRotationNumber (sturmianOrbit α θ) = α := by
  refine birkhoffRotationNumber_eq_of_tendsto ((tendsto_add_atTop_iff_nat 1).mp ?_)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat 2).comp (tendsto_add_atTop_nat 1))
  dsimp only [Function.comp_def]
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, div_sub' hn_pos.ne', abs_div, abs_of_pos hn_pos, Nat.cast_add, Nat.cast_one]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [sturmianOrbit_apply, Int.cast_zero, zero_mul, zero_add]
  have h1 := Int.sub_one_lt_floor ((((n + 1 : ℕ) : ℤ) : ℝ) * α + θ)
  have h2 := Int.floor_le ((((n + 1 : ℕ) : ℤ) : ℝ) * α + θ)
  have h3 := Int.sub_one_lt_floor θ
  have h4 := Int.floor_le θ
  push_cast at h1 h2 ⊢; rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-! ### Separation and Non-Vacuity Witnesses -/

/-- The Sturmian orbit `sturmianOrbit (1 / 2) 0` (`n ↦ ⌊n / 2⌋`) is a Birkhoff orbit. -/
theorem isBirkhoffOrbit_sturmianOrbit_half_zero :
    IsBirkhoffOrbit (sturmianOrbit (1 / 2) 0) :=
  isBirkhoffOrbit_sturmianOrbit (1 / 2) 0

/-- The Sturmian orbit `sturmianOrbit (1 / 2) 0` has rotation number `1 / 2`. -/
theorem birkhoffRotationNumber_sturmianOrbit_half_zero :
    birkhoffRotationNumber (sturmianOrbit (1 / 2) 0) = 1 / 2 :=
  birkhoffRotationNumber_sturmianOrbit (1 / 2) 0

/-- The Sturmian orbit `sturmianOrbit (1 / 2) 0` (`n ↦ ⌊n / 2⌋`) is not strictly Birkhoff,
separating `IsBirkhoffOrbit` from `IsStrictlyBirkhoffOrbit`. -/
theorem not_isStrictlyBirkhoffOrbit_sturmianOrbit_half_zero :
    ¬ IsStrictlyBirkhoffOrbit (sturmianOrbit (1 / 2) 0) := by
  intro hstrict
  have hfl1 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlt : sturmianOrbit (1 / 2) 0 1 + ((0 : ℤ) : ℝ) < sturmianOrbit (1 / 2) 0 2 := by
    simp only [sturmianOrbit_apply, Int.cast_one, one_mul, add_zero, Int.cast_zero, Int.cast_ofNat]
    rw [hfl1, show ⌊(2 : ℝ) * (1 / 2)⌋ = 1 by norm_num]; norm_num
  have hshift := hstrict 1 2 (-1) 0 hlt
  simp only [sturmianOrbit_apply, Int.reduceAdd, Int.cast_zero, zero_mul, add_zero, Int.cast_one,
    one_mul] at hshift
  rw [Int.floor_zero, hfl1] at hshift; norm_num at hshift

/-- The oscillating sequence `n ↦ (-1 : ℝ) ^ n` is not a Birkhoff orbit. -/
theorem not_isBirkhoffOrbit_neg_one_zpow :
    ¬ IsBirkhoffOrbit (fun n : ℤ ↦ (-1 : ℝ) ^ n) := by
  intro hx; have hdisc := hx.abs_sub_sub_le_one 0 1 1; norm_num at hdisc

/-- The unit-step sequence `stepBirkhoffOrbit` (`0` for `n ≤ 0` and `1` for `1 ≤ n`) is a Birkhoff
orbit. -/
theorem isBirkhoffOrbit_stepBirkhoffOrbit : IsBirkhoffOrbit stepBirkhoffOrbit := by
  intro n₁ n₂ k m hlt
  let s : ℤ → ℤ := fun n ↦ if 1 ≤ n then 1 else 0
  have hs : ∀ n : ℤ, stepBirkhoffOrbit n = (s n : ℝ) := fun n ↦ by
    simp only [stepBirkhoffOrbit_apply, s]; split_ifs <;> simp
  rw [hs n₁, hs n₂] at hlt; rw [hs (n₁ + k), hs (n₂ + k)]
  have hlt_real : ((s n₁ + m : ℤ) : ℝ) < (s n₂ : ℝ) := by simpa only [Int.cast_add] using hlt
  have hlt_int : s n₁ + m < s n₂ := Int.cast_lt.mp hlt_real
  have hle_int : s (n₁ + k) + m ≤ s (n₂ + k) := by
    dsimp only [s] at hlt_int ⊢; split_ifs at hlt_int ⊢ <;> omega
  exact_mod_cast hle_int

/-- The unit-step Birkhoff orbit `stepBirkhoffOrbit` has rotation number `0`. -/
@[simp, grind =]
theorem birkhoffRotationNumber_stepBirkhoffOrbit :
    birkhoffRotationNumber stepBirkhoffOrbit = 0 := by
  refine birkhoffRotationNumber_eq_of_tendsto ((tendsto_add_atTop_iff_nat 1).mp ?_)
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  refine h1.congr fun n ↦ ?_
  simp only [stepBirkhoffOrbit_apply, Nat.cast_add, Nat.cast_one, show (1 : ℤ) ≤ (n : ℤ) + 1 by
    omega, show ¬(1 ≤ (0 : ℤ)) by omega, ↓reduceIte, sub_zero]

/-- The unit-step Birkhoff orbit `stepBirkhoffOrbit` does not arise as an orbit of any
`CircleDeg1Lift`, demonstrating that `IsBirkhoffOrbit` strictly generalizes circle-lift orbits. -/
theorem not_exists_circleDeg1Lift_stepBirkhoffOrbit :
    ¬ ∃ F : CircleDeg1Lift, ∀ n : ℤ, stepBirkhoffOrbit (n + 1) = F (stepBirkhoffOrbit n) := by
  rintro ⟨F, hF⟩
  have h0 := hF 0; have h1 := hF 1
  simp only [stepBirkhoffOrbit_apply, zero_add, le_refl, show ¬(1 ≤ (0 : ℤ)) by omega,
    show (1 : ℤ) ≤ 1 + 1 by omega, ↓reduceIte] at h0 h1
  linarith [show F 1 = F 0 + 1 by simpa only [zero_add] using F.map_add_one 0]

/-- Counterexample showing that for a general weak Birkhoff orbit `x`, the ceiling bound
`⌊x (n + k) - x n⌋ ≤ ⌈k * birkhoffRotationNumber x⌉` fails when `k * birkhoffRotationNumber x` is
an integer: at `n = 0, k = 1`, `stepBirkhoffOrbit` gives `1 ≤ 0`. -/
theorem not_floor_sub_le_ceil_mul_birkhoffRotationNumber_stepBirkhoffOrbit :
    ¬ (⌊stepBirkhoffOrbit (0 + 1) - stepBirkhoffOrbit 0⌋ ≤
        ⌈(1 : ℝ) * birkhoffRotationNumber stepBirkhoffOrbit⌉) := by
  rw [birkhoffRotationNumber_stepBirkhoffOrbit]; simp only [stepBirkhoffOrbit_apply]; norm_num

/-- Non-vacuity witness: there exists a strictly Birkhoff orbit on `ℤ → ℝ`. -/
theorem exists_isStrictlyBirkhoffOrbit : ∃ x : ℤ → ℝ, IsStrictlyBirkhoffOrbit x :=
  ⟨linearBirkhoffOrbit 1 0, isStrictlyBirkhoffOrbit_linearBirkhoffOrbit 1 0⟩

/-- Separation witness: there exists a Birkhoff orbit on `ℤ → ℝ` that is not strictly Birkhoff. -/
theorem exists_isBirkhoffOrbit_and_not_isStrictlyBirkhoffOrbit :
    ∃ x : ℤ → ℝ, IsBirkhoffOrbit x ∧ ¬ IsStrictlyBirkhoffOrbit x :=
  ⟨sturmianOrbit (1 / 2) 0, isBirkhoffOrbit_sturmianOrbit_half_zero,
    not_isStrictlyBirkhoffOrbit_sturmianOrbit_half_zero⟩

/-- Negative witness: there exists a sequence `x : ℤ → ℝ` that is not a Birkhoff orbit. -/
theorem exists_not_isBirkhoffOrbit : ∃ x : ℤ → ℝ, ¬ IsBirkhoffOrbit x :=
  ⟨fun n : ℤ ↦ (-1 : ℝ) ^ n, not_isBirkhoffOrbit_neg_one_zpow⟩

/-- Positive witness for `(1, 2)`-periodic Birkhoff orbits. -/
theorem exists_isPeriodicBirkhoffOrbit : ∃ x : ℤ → ℝ, IsPeriodicBirkhoffOrbit 1 2 x := by
  refine ⟨sturmianOrbit (1 / 2) 0, by omega, isBirkhoffOrbit_sturmianOrbit_half_zero, fun n ↦ ?_⟩
  simp only [sturmianOrbit_apply, Int.cast_one]
  rw [show ((n + 2 : ℤ) : ℝ) * (1 / 2 : ℝ) + 0 = ((n : ℝ) * (1 / 2 : ℝ) + 0) + (1 : ℤ) by
    push_cast; ring, Int.floor_add_intCast, Int.cast_add, Int.cast_one]

/-- Separation witness: there exists a Birkhoff orbit that is not `(1, 2)`-periodic. -/
theorem exists_isBirkhoffOrbit_and_not_isPeriodicBirkhoffOrbit :
    ∃ x : ℤ → ℝ, IsBirkhoffOrbit x ∧ ¬ IsPeriodicBirkhoffOrbit 1 2 x := by
  refine ⟨linearBirkhoffOrbit 0 0, isBirkhoffOrbit_linearBirkhoffOrbit 0 0, fun hper ↦ ?_⟩
  have hrot := hper.birkhoffRotationNumber_eq
  rw [birkhoffRotationNumber_linearBirkhoffOrbit] at hrot; norm_num at hrot

end

end Dynamics
