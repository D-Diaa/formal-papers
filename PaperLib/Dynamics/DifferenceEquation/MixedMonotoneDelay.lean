module

public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Mixed-Monotone Delay Difference Equations and Pseudo-Fixed-Point Squeezing

This module develops autonomous higher-order (delay) difference equations under both chronological
and lag-ordered indexing conventions, generalized-quadrant ($\tau$-monotone) scalar delay operators,
coupled extremal vertex squeezing steps, pseudo-fixed points, and global attractivity:

1. **Lag-ordered delay recurrences and reversal duality**: `Dynamics.IsLagDelaySolution`,
   `Dynamics.lagRevOp`, and `Dynamics.lagDelayOrbit` for $k$-lag equations
   $x_{n+k} = F(x_{n+k-1}, \dots, x_n)$ indexed from most recent state (`0`) to oldest lag
   (`k - 1`), with involutive `Fin.rev` equivalence to `Dynamics.IsDelaySolution` and
   `Dynamics.delayOrbit`.
2. **$\tau$-order extremal vertices, mixed monotonicity, and pseudo-fixed points**: lower and upper
   orientation vertices `Dynamics.tauLowerVertex` ($P_\tau(a, b)$) and `Dynamics.tauUpperVertex`
   ($P_\tau^t(a, b)$), identification of $[P_\tau(a, b), P_\tau^t(a, b)]_\tau$ with $[a, b]^m$,
   scalar mixed monotonicity `Dynamics.IsTauMonotoneOn`, the competitive planar map
   `Dynamics.tauPairStep`, and `Dynamics.IsPseudoFixedPtOn` / `Dynamics.HasNoPseudoFixedPtsOn`.
3. **Single-box squeezing and global attractivity**: monotone-antitone convergence of
   `Dynamics.tauPairStep` iterates on invariant boxes $[a_0, b_0] \subseteq I$, blockwise delay
   sandwiching, forward invariance, and global convergence of both `Dynamics.IsDelaySolution` /
   `Dynamics.delayOrbit` and `Dynamics.IsLagDelaySolution` / `Dynamics.lagDelayOrbit` on
   order-connected intervals $I \subseteq \mathbb{R}$ when $F$ has no pseudo-fixed points in $I$.
4. **Examples and sharpness**: a mixed-monotone two-step rational delay operator
   `Dynamics.mixedDelayStep` on $[0, \infty)$ whose orbits converge to $1$, and a period-$2$
   counterexample on $(0, 2)$ via `Dynamics.flipDelayStep` showing necessity of
   `Dynamics.HasNoPseudoFixedPtsOn`.

## Main declarations

- `Dynamics.IsLagDelaySolution`, `Dynamics.lagRevOp`, `Dynamics.lagDelayOrbit`,
  `Dynamics.isLagDelaySolution_iff_isDelaySolution_lagRevOp`: lag-ordered delay recurrences,
  canonical orbits, and `Fin.rev` duality with `Dynamics.IsDelaySolution`.
- `Dynamics.tauLowerVertex`, `Dynamics.tauUpperVertex`, `Dynamics.orthantLE_tauLowerVertex_iff`,
  `Dynamics.orthantInterval_tauLowerVertex_eq_pi`: $\tau$-extremal vertices and box equivalence.
- `Dynamics.IsTauMonotoneOn`, `Dynamics.isTauMonotoneOn_of_coord`,
  `Dynamics.isTauMonotoneOn_iff_coord`, `Dynamics.isTauMonotoneOn_lagRevOp_iff`: $\tau$-monotonicity
  and coordinatewise criteria.
- `Dynamics.tauPairStep`, `Dynamics.IsPseudoFixedPtOn`, `Dynamics.HasNoPseudoFixedPtsOn`,
  `Dynamics.hasNoPseudoFixedPtsOn_iff_le`,
  `Dynamics.hasNoPseudoFixedPtsOn_const_false_iff_no_twoCycle`: planar vertex iteration and
  pseudo-fixed-point characterizations.
- `Dynamics.tauPairStep_iterate_bounds`, `Dynamics.exists_tendsto_tauPairStep_of_le`,
  `Dynamics.tendsto_tauPairStep_of_le`, `Dynamics.mem_Icc_tauPairStep_of_eventually_delay`,
  `Dynamics.tendsto_of_eventually_delay_tauMonotone_box`,
  `Dynamics.tendsto_of_isDelaySolution_tauMonotone`, `Dynamics.tendsto_delayOrbit_of_tauMonotone`,
  `Dynamics.tendsto_of_isLagDelaySolution_tauMonotone`,
  `Dynamics.tendsto_lagDelayOrbit_of_tauMonotone`,
  `Dynamics.existsUnique_fixedPt_and_tendsto_delayOrbit_of_tauMonotone`: squeezing and global
  attractivity theorems (with both weak and strict box-covering variants).
- `Dynamics.mixedDelayStep`, `Dynamics.tendsto_delayOrbit_mixedDelayStep`,
  `Dynamics.tendsto_lagDelayOrbit_mixedDelayStep`, `Dynamics.isPseudoFixedPtOn_flipDelayStep`,
  `Dynamics.flipDelayStep_sharpness_hasNoPseudoFixedPtsOn`: mixed-monotone convergence
  example and pseudo-fixed-point sharpness counterexample.
-/

@[expose] public section

open scoped Topology

namespace Dynamics

open PaperLib.Dynamics

/-! ### 1. Lag-ordered delay recurrences and `Fin.rev` duality -/

section LagDelayRecurrence

variable {α : Type*} {k : ℕ}

/-- A sequence `x : ℕ → α` solves the autonomous `k`-lag difference equation
$x_{n+k} = F(x_{n+k-1}, \dots, x_n)$ (most recent state at index `0`) if
`x (n + k) = F (fun i ↦ x (n + (k - 1 - i.1)))` holds for every `n : ℕ`. -/
def IsLagDelaySolution (F : (Fin k → α) → α) (x : ℕ → α) : Prop :=
  ∀ n : ℕ, x (n + k) = F (fun i : Fin k ↦ x (n + (k - 1 - i.1)))

theorem isLagDelaySolution_def (F : (Fin k → α) → α) (x : ℕ → α) :
    IsLagDelaySolution F x = ∀ n : ℕ, x (n + k) = F (fun i : Fin k ↦ x (n + (k - 1 - i.1))) := rfl

theorem isLagDelaySolution_iff {F : (Fin k → α) → α} {x : ℕ → α} :
    IsLagDelaySolution F x ↔ ∀ n : ℕ, x (n + k) = F (fun i : Fin k ↦ x (n + (k - 1 - i.1))) :=
  Iff.rfl

/-- Applying `IsLagDelaySolution` at index `n` yields the `k`-lag recurrence identity. -/
theorem IsLagDelaySolution.apply {F : (Fin k → α) → α} {x : ℕ → α}
    (hx : IsLagDelaySolution F x) (n : ℕ) :
    x (n + k) = F (fun i : Fin k ↦ x (n + (k - 1 - i.1))) := hx n

/-- Autonomous lag-ordered delay solutions are invariant under forward shifts `n ↦ x (m + n)`. -/
theorem IsLagDelaySolution.shift {F : (Fin k → α) → α} {x : ℕ → α}
    (hx : IsLagDelaySolution F x) (m : ℕ) : IsLagDelaySolution F (fun n ↦ x (m + n)) :=
  fun n ↦ by simpa only [Nat.add_assoc] using hx (m + n)

/-- Step operators agreeing on `s^k` have the same lag-ordered solutions taking values in `s`. -/
theorem IsLagDelaySolution.congr {F G : (Fin k → α) → α} {x : ℕ → α} {s : Set α}
    (hx : IsLagDelaySolution F x) (hxs : ∀ n : ℕ, x n ∈ s)
    (hFG : Set.EqOn F G (Set.univ.pi fun _ : Fin k ↦ s)) : IsLagDelaySolution G x :=
  fun n ↦ (hx n).trans (hFG fun i _ ↦ hxs (n + (k - 1 - i.1)))

/-- Constant sequence `fun _ ↦ c` solves `IsLagDelaySolution F` iff `F (fun _ ↦ c) = c`. -/
theorem isLagDelaySolution_const_iff {F : (Fin k → α) → α} {c : α} :
    IsLagDelaySolution F (fun _ ↦ c) ↔ F (fun _ ↦ c) = c :=
  ⟨fun h ↦ (h 0).symm, fun h _ ↦ h.symm⟩

/-- Coordinate-reversal adapter sending chronological history `u` to `F (u ∘ Fin.rev)`. -/
def lagRevOp (F : (Fin k → α) → α) : (Fin k → α) → α := fun u ↦ F (u ∘ Fin.rev)

theorem lagRevOp_def (F : (Fin k → α) → α) : lagRevOp F = fun u ↦ F (u ∘ Fin.rev) := rfl

@[simp, grind =] theorem lagRevOp_apply (F : (Fin k → α) → α) (u : Fin k → α) :
    lagRevOp F u = F (u ∘ Fin.rev) := rfl

/-- `lagRevOp` is an involution on `k`-argument step operators. -/
@[simp] theorem lagRevOp_lagRevOp (F : (Fin k → α) → α) : lagRevOp (lagRevOp F) = F := by
  ext u; simp only [lagRevOp_apply]; congr 1; ext i; simp

/-- `lagRevOp F` agrees with `F` on constant histories `fun _ ↦ c`. -/
theorem lagRevOp_const (F : (Fin k → α) → α) (c : α) :
    lagRevOp F (fun _ ↦ c) = F (fun _ ↦ c) := rfl

/-- Exact bridge: `IsLagDelaySolution F x` iff `IsDelaySolution (lagRevOp F) x`. -/
theorem isLagDelaySolution_iff_isDelaySolution_lagRevOp {F : (Fin k → α) → α} {x : ℕ → α} :
    IsLagDelaySolution F x ↔ IsDelaySolution (lagRevOp F) x := by
  simp only [isLagDelaySolution_iff, isDelaySolution_iff, lagRevOp_apply]
  refine forall_congr' fun n ↦ ?_
  have hfun : (fun i : Fin k ↦ x (n + (k - 1 - i.1))) =
      ((fun i : Fin k ↦ x (n + i.1)) ∘ Fin.rev) := by
    ext i; simp only [Function.comp_apply, Fin.val_rev]; congr 1; omega
  rw [hfun]

/-- Symmetrical bridge: `IsDelaySolution F y` iff `IsLagDelaySolution (lagRevOp F) y`. -/
theorem isDelaySolution_iff_isLagDelaySolution_lagRevOp {F : (Fin k → α) → α} {y : ℕ → α} :
    IsDelaySolution F y ↔ IsLagDelaySolution (lagRevOp F) y := by
  rw [isLagDelaySolution_iff_isDelaySolution_lagRevOp, lagRevOp_lagRevOp]

/-- Canonical trajectory of $x_{n+k} = F(x_{n+k-1}, \dots, x_n)$ from lag-ordered initial history
`init : Fin k → α` (`init 0` = $x_{k-1}$ down to `init (k - 1)` = $x_0$). -/
def lagDelayOrbit (F : (Fin k → α) → α) (init : Fin k → α) : ℕ → α :=
  delayOrbit (lagRevOp F) (init ∘ Fin.rev)

theorem lagDelayOrbit_def (F : (Fin k → α) → α) (init : Fin k → α) :
    lagDelayOrbit F init = delayOrbit (lagRevOp F) (init ∘ Fin.rev) := rfl

@[simp, grind =] theorem lagDelayOrbit_lt (F : (Fin k → α) → α) (init : Fin k → α)
    {n : ℕ} (h : n < k) : lagDelayOrbit F init n = init (Fin.rev ⟨n, h⟩) := by
  simp [lagDelayOrbit_def, h]

/-- Evaluating `lagDelayOrbit F init` at `k - 1 - i.1` recovers the `i`-th lag entry `init i`. -/
theorem lagDelayOrbit_sub (F : (Fin k → α) → α) (init : Fin k → α) (i : Fin k) :
    lagDelayOrbit F init (k - 1 - i.1) = init i := by
  have hlt : k - 1 - i.1 < k := by omega
  rw [lagDelayOrbit_lt F init hlt]
  congr 1; ext; simp only [Fin.val_rev]; omega

@[simp, grind =] theorem lagDelayOrbit_add (F : (Fin k → α) → α) (init : Fin k → α) (n : ℕ) :
    lagDelayOrbit F init (n + k) =
      F (fun i : Fin k ↦ lagDelayOrbit F init (n + (k - 1 - i.1))) := by
  rw [lagDelayOrbit_def, delayOrbit_add, lagRevOp_apply]
  congr 1; ext i; simp only [Function.comp_apply, Fin.val_rev]; congr 1; omega

/-- Every `lagDelayOrbit F init` is a lag-ordered delay solution for `F`. -/
theorem isLagDelaySolution_lagDelayOrbit (F : (Fin k → α) → α) (init : Fin k → α) :
    IsLagDelaySolution F (lagDelayOrbit F init) :=
  isLagDelaySolution_iff_isDelaySolution_lagRevOp.mpr (isDelaySolution_delayOrbit _ _)

/-- Uniqueness of lag-ordered delay solutions given the first `k` terms. -/
theorem eq_lagDelayOrbit_of_isLagDelaySolution {F : (Fin k → α) → α} {x : ℕ → α}
    (hx : IsLagDelaySolution F x) :
    x = lagDelayOrbit F (fun i : Fin k ↦ x (k - 1 - i.1)) := by
  have hinit : ((fun i : Fin k ↦ x (k - 1 - i.1)) ∘ Fin.rev) = fun j : Fin k ↦ x j.1 := by
    ext j; simp only [Function.comp_apply, Fin.val_rev]; congr 1; omega
  rw [lagDelayOrbit_def, hinit]
  exact eq_delayOrbit_of_isDelaySolution (isLagDelaySolution_iff_isDelaySolution_lagRevOp.mp hx)

/-- Characterization of `IsLagDelaySolution` via equality with `lagDelayOrbit`. -/
theorem isLagDelaySolution_iff_eq_lagDelayOrbit {F : (Fin k → α) → α} {x : ℕ → α} :
    IsLagDelaySolution F x ↔ x = lagDelayOrbit F (fun i : Fin k ↦ x (k - 1 - i.1)) :=
  ⟨eq_lagDelayOrbit_of_isLagDelaySolution, fun h ↦ h ▸ isLagDelaySolution_lagDelayOrbit F _⟩

/-- Diagonal fixed points generate constant `lagDelayOrbit` trajectories. -/
theorem lagDelayOrbit_const_of_fixed {F : (Fin k → α) → α} {c : α}
    (hc : F (fun _ : Fin k ↦ c) = c) :
    lagDelayOrbit F (fun _ : Fin k ↦ c) = fun _ : ℕ ↦ c :=
  delayOrbit_const_of_fixed hc

/-- Forward invariance of `s` along `lagDelayOrbit F init` when `F` maps `s^k` into `s`. -/
theorem lagDelayOrbit_mem_of_mapsTo {F : (Fin k → α) → α} {s : Set α} {init : Fin k → α}
    (hmaps : Set.MapsTo F (Set.univ.pi fun _ : Fin k ↦ s) s)
    (hinit : ∀ i : Fin k, init i ∈ s) (n : ℕ) :
    lagDelayOrbit F init n ∈ s :=
  delayOrbit_mem_of_mapsTo (fun _ hu ↦ hmaps fun i _ ↦ hu i.rev trivial) (fun i ↦ hinit i.rev) n

end LagDelayRecurrence

/-! ### 2. Mixed-monotone ($\tau$-order) vertices, squeezing steps, and pseudo-fixed points -/

section TauVerticesAndMonotonicity

/-- Lower $\tau$-extremal vertex $P_\tau(a, b)$ placing `a` where `τ i = true` and `b` where
`τ i = false`. -/
def tauLowerVertex {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a b : α) : Fin m → α :=
  fun i ↦ if τ i then a else b

/-- Upper $\tau$-extremal vertex $P_\tau^t(a, b)$ placing `b` where `τ i = true` and `a` where
`τ i = false`. -/
def tauUpperVertex {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a b : α) : Fin m → α :=
  fun i ↦ if τ i then b else a

theorem tauLowerVertex_def {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a b : α) :
    tauLowerVertex τ a b = fun i ↦ if τ i then a else b := rfl

theorem tauUpperVertex_def {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a b : α) :
    tauUpperVertex τ a b = fun i ↦ if τ i then b else a := rfl

@[simp, grind =] theorem tauLowerVertex_apply {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a b : α)
    (i : Fin m) : tauLowerVertex τ a b i = if τ i then a else b := rfl

@[simp, grind =] theorem tauUpperVertex_apply {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a b : α)
    (i : Fin m) : tauUpperVertex τ a b i = if τ i then b else a := rfl

/-- `tauUpperVertex τ a b` equals `tauLowerVertex τ b a`. -/
theorem tauUpperVertex_eq_swap {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a b : α) :
    tauUpperVertex τ a b = tauLowerVertex τ b a := rfl

@[simp] theorem tauLowerVertex_same {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a : α) :
    tauLowerVertex τ a a = fun _ ↦ a := by ext i; simp

@[simp] theorem tauUpperVertex_same {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a : α) :
    tauUpperVertex τ a a = fun _ ↦ a := by ext i; simp

@[simp] theorem tauLowerVertex_const_true {α : Type*} {m : ℕ} (a b : α) :
    tauLowerVertex (fun _ : Fin m ↦ true) a b = fun _ ↦ a := rfl

@[simp] theorem tauUpperVertex_const_true {α : Type*} {m : ℕ} (a b : α) :
    tauUpperVertex (fun _ : Fin m ↦ true) a b = fun _ ↦ b := rfl

@[simp] theorem tauLowerVertex_const_false {α : Type*} {m : ℕ} (a b : α) :
    tauLowerVertex (fun _ : Fin m ↦ false) a b = fun _ ↦ b := rfl

@[simp] theorem tauUpperVertex_const_false {α : Type*} {m : ℕ} (a b : α) :
    tauUpperVertex (fun _ : Fin m ↦ false) a b = fun _ ↦ a := rfl

/-- Reversing coordinates commutes with `tauLowerVertex` by reversing `τ`. -/
theorem tauLowerVertex_comp_rev {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a b : α) :
    tauLowerVertex τ a b ∘ Fin.rev = tauLowerVertex (τ ∘ Fin.rev) a b := rfl

/-- Reversing coordinates commutes with `tauUpperVertex` by reversing `τ`. -/
theorem tauUpperVertex_comp_rev {α : Type*} {m : ℕ} (τ : Fin m → Bool) (a b : α) :
    tauUpperVertex τ a b ∘ Fin.rev = tauUpperVertex (τ ∘ Fin.rev) a b := rfl

/-- Membership of `tauLowerVertex τ a b` in `s^m` when `a, b ∈ s`. -/
theorem tauLowerVertex_mem_pi {α : Type*} {m : ℕ} {s : Set α} (τ : Fin m → Bool)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) : tauLowerVertex τ a b ∈ Set.univ.pi (fun _ ↦ s) := by
  intro i _
  simp only [tauLowerVertex_apply]
  split_ifs
  · exact ha
  · exact hb

/-- Membership of `tauUpperVertex τ a b` in `s^m` when `a, b ∈ s`. -/
theorem tauUpperVertex_mem_pi {α : Type*} {m : ℕ} {s : Set α} (τ : Fin m → Bool)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) : tauUpperVertex τ a b ∈ Set.univ.pi (fun _ ↦ s) :=
  tauLowerVertex_mem_pi τ hb ha

/-- If `a ≤ b`, then `tauLowerVertex τ a b` precedes `tauUpperVertex τ a b` in `OrthantLE τ`. -/
theorem orthantLE_tauLowerVertex_tauUpperVertex {m : ℕ} {τ : Fin m → Bool} {a b : ℝ}
    (hab : a ≤ b) : OrthantLE τ (tauLowerVertex τ a b) (tauUpperVertex τ a b) := by
  rw [orthantLE_iff_ite]; intro i
  simp only [tauLowerVertex_apply, tauUpperVertex_apply]; split_ifs <;> exact hab

/-- Shrinking `[a₁, b₁]` to `[a₂, b₂]` (`a₁ ≤ a₂`, `b₂ ≤ b₁`) increases `tauLowerVertex` in
`OrthantLE τ`. -/
theorem orthantLE_tauLowerVertex_tauLowerVertex {m : ℕ} {τ : Fin m → Bool} {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    OrthantLE τ (tauLowerVertex τ a₁ b₁) (tauLowerVertex τ a₂ b₂) := by
  rw [orthantLE_iff_ite]; intro i
  simp only [tauLowerVertex_apply]
  split_ifs
  · exact ha
  · exact hb

/-- Shrinking `[a₁, b₁]` to `[a₂, b₂]` (`a₁ ≤ a₂`, `b₂ ≤ b₁`) decreases `tauUpperVertex` in
`OrthantLE τ`. -/
theorem orthantLE_tauUpperVertex_tauUpperVertex {m : ℕ} {τ : Fin m → Bool} {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    OrthantLE τ (tauUpperVertex τ a₂ b₂) (tauUpperVertex τ a₁ b₁) :=
  orthantLE_tauLowerVertex_tauLowerVertex hb ha

/-- Sandwiching `u : Fin m → ℝ` between `tauLowerVertex τ a b` and `tauUpperVertex τ a b` in
`OrthantLE τ` is equivalent to `∀ i, u i ∈ Set.Icc a b` for every orientation `τ`. -/
theorem orthantLE_tauLowerVertex_iff {m : ℕ} {τ : Fin m → Bool} {a b : ℝ} {u : Fin m → ℝ} :
    OrthantLE τ (tauLowerVertex τ a b) u ∧ OrthantLE τ u (tauUpperVertex τ a b) ↔
      ∀ i : Fin m, u i ∈ Set.Icc a b := by
  simp only [orthantLE_iff_ite, tauLowerVertex_apply, tauUpperVertex_apply, Set.mem_Icc]
  rw [← forall_and]
  refine forall_congr' fun i ↦ ?_
  split_ifs <;> tauto

/-- The $\tau$-order interval between `tauLowerVertex τ a b` and `tauUpperVertex τ a b` equals the
coordinate cube `Set.univ.pi (fun _ ↦ Set.Icc a b)`. -/
@[simp] theorem orthantInterval_tauLowerVertex_eq_pi {m : ℕ} (τ : Fin m → Bool) (a b : ℝ) :
    orthantInterval τ (tauLowerVertex τ a b) (tauUpperVertex τ a b) =
      Set.univ.pi (fun _ ↦ Set.Icc a b) := by
  ext u
  simp only [mem_orthantInterval_iff, Set.mem_univ_pi, orthantLE_tauLowerVertex_iff]

/-- A scalar delay operator `F : (Fin m → ℝ) → ℝ` is $\tau$-monotone on `I : Set ℝ` if `F u ≤ F v`
whenever `u, v ∈ I^m` satisfy `OrthantLE τ u v`. -/
def IsTauMonotoneOn {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) (I : Set ℝ) : Prop :=
  ∀ ⦃u⦄, u ∈ Set.univ.pi (fun _ ↦ I) → ∀ ⦃v⦄, v ∈ Set.univ.pi (fun _ ↦ I) →
    OrthantLE τ u v → F u ≤ F v

theorem isTauMonotoneOn_def {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) (I : Set ℝ) :
    IsTauMonotoneOn τ F I =
      (∀ ⦃u⦄, u ∈ Set.univ.pi (fun _ ↦ I) → ∀ ⦃v⦄, v ∈ Set.univ.pi (fun _ ↦ I) →
        OrthantLE τ u v → F u ≤ F v) := rfl

theorem isTauMonotoneOn_iff {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ}
    {I : Set ℝ} :
    IsTauMonotoneOn τ F I ↔
      ∀ ⦃u⦄, u ∈ Set.univ.pi (fun _ ↦ I) → ∀ ⦃v⦄, v ∈ Set.univ.pi (fun _ ↦ I) →
        OrthantLE τ u v → F u ≤ F v := Iff.rfl

/-- Subset restriction of `IsTauMonotoneOn`. -/
theorem IsTauMonotoneOn.mono {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ} {I J : Set ℝ}
    (h : IsTauMonotoneOn τ F I) (hJI : J ⊆ I) : IsTauMonotoneOn τ F J :=
  fun _ hu _ hv hle ↦ h (fun i hi ↦ hJI (hu i hi)) (fun i hi ↦ hJI (hv i hi)) hle

/-- For `τ = fun _ ↦ true`, `IsTauMonotoneOn` coincides with `MonotoneOn` on `I^m`. -/
theorem isTauMonotoneOn_const_true_iff {m : ℕ} {F : (Fin m → ℝ) → ℝ} {I : Set ℝ} :
    IsTauMonotoneOn (fun _ : Fin m ↦ true) F I ↔ MonotoneOn F (Set.univ.pi fun _ ↦ I) := by
  simp only [isTauMonotoneOn_iff, MonotoneOn, orthantLE_true_iff]

/-- For `τ = fun _ ↦ false`, `IsTauMonotoneOn` coincides with `AntitoneOn` on `I^m`. -/
theorem isTauMonotoneOn_const_false_iff {m : ℕ} {F : (Fin m → ℝ) → ℝ} {I : Set ℝ} :
    IsTauMonotoneOn (fun _ : Fin m ↦ false) F I ↔ AntitoneOn F (Set.univ.pi fun _ ↦ I) := by
  have hfalse : ∀ {u v : Fin m → ℝ}, OrthantLE (fun _ : Fin m ↦ false) u v ↔ v ≤ u := by
    intro u v; simp [orthantLE_iff, Pi.le_def]
  simp only [isTauMonotoneOn_iff, AntitoneOn, hfalse]
  constructor <;> intro h u hu v hv hle <;> exact h hv hu hle

/-- Coordinatewise monotonicity criterion for `IsTauMonotoneOn` via one-dimensional slices. -/
theorem isTauMonotoneOn_of_coord {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ} {I : Set ℝ}
    (hcoord : ∀ (w : Fin m → ℝ), (∀ j, w j ∈ I) → ∀ i : Fin m,
      if τ i then MonotoneOn (fun t ↦ F (Function.update w i t)) I
      else AntitoneOn (fun t ↦ F (Function.update w i t)) I) :
    IsTauMonotoneOn τ F I := by
  intro u hu v hv huv
  rw [orthantLE_iff_ite] at huv
  let w : ℕ → Fin m → ℝ := fun k j ↦ if j.1 < k then v j else u j
  have hw_mem : ∀ k j, w k j ∈ I := fun k j ↦ by
    dsimp only [w]
    split_ifs
    · exact hv j trivial
    · exact hu j trivial
  have hstep : ∀ k : ℕ, k ≤ m → F u ≤ F (w k) := by
    intro k hk
    induction k with
    | zero =>
      have hw0 : w 0 = u := by ext j; simp [w]
      rw [hw0]
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      let idx : Fin m := ⟨k, hk_lt⟩
      have hw_u : Function.update (w k) idx (u idx) = w k := by
        ext j
        rcases eq_or_ne j idx with rfl | hj
        · simp [w, idx]
        · simp [hj]
      have hw_v : Function.update (w k) idx (v idx) = w (k + 1) := by
        ext j
        rcases eq_or_ne j idx with rfl | hj
        · simp [w, idx]
        · have hne : j.1 ≠ k := fun hval ↦ hj (Fin.ext hval)
          have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
          simp [hj, w, hiff]
      have hslice := hcoord (w k) (hw_mem k) idx
      have hk_le : F (w k) ≤ F (w (k + 1)) := by
        rw [← hw_u, ← hw_v]
        have hord := huv idx
        cases hτ : τ idx <;> rw [hτ] at hslice hord
        · simp only [Bool.false_eq_true, ↓reduceIte] at hslice hord
          exact hslice (hv idx trivial) (hu idx trivial) hord
        · simp only [↓reduceIte] at hslice hord
          exact hslice (hu idx trivial) (hv idx trivial) hord
      exact (ih (Nat.le_of_lt hk_lt)).trans hk_le
  have hwm : w m = v := by ext j; simp [w, j.2]
  simpa only [hwm] using hstep m le_rfl

/-- Exact equivalence between `IsTauMonotoneOn τ F I` and coordinatewise slice monotonicity. -/
theorem isTauMonotoneOn_iff_coord {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ} {I : Set ℝ} :
    IsTauMonotoneOn τ F I ↔
      ∀ (w : Fin m → ℝ), (∀ j, w j ∈ I) → ∀ i : Fin m,
        if τ i then MonotoneOn (fun t ↦ F (Function.update w i t)) I
        else AntitoneOn (fun t ↦ F (Function.update w i t)) I := by
  refine ⟨fun hmono w hw i ↦ ?_, isTauMonotoneOn_of_coord⟩
  have hupd_mem : ∀ {t : ℝ}, t ∈ I → Function.update w i t ∈ Set.univ.pi (fun _ ↦ I) := by
    intro t ht j _
    rcases eq_or_ne j i with rfl | hj
    · simp [ht]
    · simp [hj, hw j]
  cases hτ : τ i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · intro s hs t ht hst
    refine hmono (hupd_mem ht) (hupd_mem hs) (orthantLE_iff_ite.mpr fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | hj
    · simp [hτ, hst]
    · simp [hj]
  · intro s hs t ht hst
    refine hmono (hupd_mem hs) (hupd_mem ht) (orthantLE_iff_ite.mpr fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | hj
    · simp [hτ, hst]
    · simp [hj]

/-- `lagRevOp` transports `IsTauMonotoneOn τ F I` to `IsTauMonotoneOn (τ ∘ Fin.rev) (lagRevOp F) I`.
-/
theorem isTauMonotoneOn_lagRevOp_iff {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ}
    {I : Set ℝ} :
    IsTauMonotoneOn (τ ∘ Fin.rev) (lagRevOp F) I ↔ IsTauMonotoneOn τ F I := by
  have horth : ∀ {u v : Fin m → ℝ},
      OrthantLE (τ ∘ Fin.rev) u v ↔ OrthantLE τ (u ∘ Fin.rev) (v ∘ Fin.rev) := fun {u v} ↦ by
    simp only [orthantLE_iff, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h i.rev, fun h i ↦ by simpa using h i.rev⟩
  constructor
  · intro h u hu v hv huv
    have h' := @h (u ∘ Fin.rev) (fun i _ ↦ hu i.rev trivial)
      (v ∘ Fin.rev) (fun i _ ↦ hv i.rev trivial)
      (horth.mpr (by simpa [Function.comp_def] using huv))
    simpa [lagRevOp_apply, Function.comp_def] using h'
  · intro h u hu v hv huv
    exact h (fun i _ ↦ hu i.rev trivial) (fun i _ ↦ hv i.rev trivial) (horth.mp huv)

/-- Coupled two-dimensional squeezing step sending `p = (a, b)` to
`(F (tauLowerVertex τ a b), F (tauUpperVertex τ a b))`. -/
def tauPairStep {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (F (tauLowerVertex τ p.1 p.2), F (tauUpperVertex τ p.1 p.2))

theorem tauPairStep_def {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) (p : ℝ × ℝ) :
    tauPairStep τ F p = (F (tauLowerVertex τ p.1 p.2), F (tauUpperVertex τ p.1 p.2)) := rfl

@[simp, grind =] theorem tauPairStep_fst {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ)
    (p : ℝ × ℝ) : (tauPairStep τ F p).1 = F (tauLowerVertex τ p.1 p.2) := rfl

@[simp, grind =] theorem tauPairStep_snd {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ)
    (p : ℝ × ℝ) : (tauPairStep τ F p).2 = F (tauUpperVertex τ p.1 p.2) := rfl

@[simp] theorem tauPairStep_diag {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) (x : ℝ) :
    tauPairStep τ F (x, x) = (F (fun _ ↦ x), F (fun _ ↦ x)) := by ext <;> simp

/-- `tauPairStep τ F` commutes with `Prod.swap` on `ℝ × ℝ`. -/
theorem tauPairStep_swap {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) (p : ℝ × ℝ) :
    tauPairStep τ F p.swap = (tauPairStep τ F p).swap := rfl

/-- `tauPairStep` is invariant under simultaneous coordinate reversal of `τ` and `F`. -/
@[simp] theorem tauPairStep_lagRevOp {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) :
    tauPairStep (τ ∘ Fin.rev) (lagRevOp F) = tauPairStep τ F := by
  ext ⟨a, b⟩ <;> simp [lagRevOp_apply, Function.comp_def, tauLowerVertex_def, tauUpperVertex_def]

/-- When `F` is $\tau$-monotone on `I`, `tauPairStep τ F` is competitive on `I ×ˢ I`. -/
theorem IsTauMonotoneOn.isCompetitiveOn_tauPairStep {m : ℕ} {τ : Fin m → Bool}
    {F : (Fin m → ℝ) → ℝ} {I : Set ℝ} (hmono : IsTauMonotoneOn τ F I) :
    IsCompetitiveOn (tauPairStep τ F) (I ×ˢ I) := by
  rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ ⟨ha, hb⟩
  exact ⟨hmono (tauLowerVertex_mem_pi τ ha₁ hb₁) (tauLowerVertex_mem_pi τ ha₂ hb₂)
      (orthantLE_tauLowerVertex_tauLowerVertex ha hb),
    hmono (tauUpperVertex_mem_pi τ ha₂ hb₂) (tauUpperVertex_mem_pi τ ha₁ hb₁)
      (orthantLE_tauUpperVertex_tauUpperVertex ha hb)⟩

/-- Continuity of `F` on `I^m` implies continuity of `tauPairStep τ F` on `I ×ˢ I`. -/
theorem continuousOn_tauPairStep {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ} {I : Set ℝ}
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I)) :
    ContinuousOn (tauPairStep τ F) (I ×ˢ I) := by
  have hlow : Continuous (fun p : ℝ × ℝ ↦ tauLowerVertex τ p.1 p.2) :=
    continuous_pi fun i ↦ by
      cases hτ : τ i <;> simp only [tauLowerVertex_apply, hτ]
      · exact continuous_snd
      · exact continuous_fst
  have hhigh : Continuous (fun p : ℝ × ℝ ↦ tauUpperVertex τ p.1 p.2) :=
    continuous_pi fun i ↦ by
      cases hτ : τ i <;> simp only [tauUpperVertex_apply, hτ]
      · exact continuous_fst
      · exact continuous_snd
  exact (hcont.comp hlow.continuousOn fun _ (hp : _ ∈ I ×ˢ I) ↦
    tauLowerVertex_mem_pi τ hp.1 hp.2).prodMk
    (hcont.comp hhigh.continuousOn fun _ (hp : _ ∈ I ×ˢ I) ↦
      tauUpperVertex_mem_pi τ hp.1 hp.2)

/-- Off-diagonal pair `(a, b)` in `I × I` (`a ≠ b`) fixed by `tauPairStep τ F`. -/
def IsPseudoFixedPtOn {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) (I : Set ℝ)
    (a b : ℝ) : Prop :=
  a ∈ I ∧ b ∈ I ∧ a ≠ b ∧ F (tauLowerVertex τ a b) = a ∧ F (tauUpperVertex τ a b) = b

theorem isPseudoFixedPtOn_def {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) (I : Set ℝ)
    (a b : ℝ) :
    IsPseudoFixedPtOn τ F I a b =
      (a ∈ I ∧ b ∈ I ∧ a ≠ b ∧ F (tauLowerVertex τ a b) = a ∧ F (tauUpperVertex τ a b) = b) := rfl

@[simp, grind =] theorem isPseudoFixedPtOn_iff {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ}
    {I : Set ℝ} {a b : ℝ} :
    IsPseudoFixedPtOn τ F I a b ↔
      a ∈ I ∧ b ∈ I ∧ a ≠ b ∧ F (tauLowerVertex τ a b) = a ∧ F (tauUpperVertex τ a b) = b :=
  Iff.rfl

/-- Symmetry of pseudo-fixed points under swapping `a` and `b`. -/
theorem IsPseudoFixedPtOn.symm {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ} {I : Set ℝ}
    {a b : ℝ} (h : IsPseudoFixedPtOn τ F I a b) : IsPseudoFixedPtOn τ F I b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

/-- Characterization of `IsPseudoFixedPtOn` as an off-diagonal fixed point of `tauPairStep τ F`. -/
theorem isPseudoFixedPtOn_iff_tauPairStep {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ}
    {I : Set ℝ} {a b : ℝ} :
    IsPseudoFixedPtOn τ F I a b ↔
      a ∈ I ∧ b ∈ I ∧ a ≠ b ∧ Function.IsFixedPt (tauPairStep τ F) (a, b) := by
  simp [IsPseudoFixedPtOn, Function.IsFixedPt, Prod.ext_iff, tauPairStep_def]

/-- Predicate asserting that `F` admits no off-diagonal $\tau$-pseudo-fixed points in `I`. -/
def HasNoPseudoFixedPtsOn {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) (I : Set ℝ) : Prop :=
  ∀ a b : ℝ, ¬ IsPseudoFixedPtOn τ F I a b

theorem hasNoPseudoFixedPtsOn_def {m : ℕ} (τ : Fin m → Bool) (F : (Fin m → ℝ) → ℝ) (I : Set ℝ) :
    HasNoPseudoFixedPtsOn τ F I = ∀ a b : ℝ, ¬ IsPseudoFixedPtOn τ F I a b := rfl

theorem hasNoPseudoFixedPtsOn_iff {m : ℕ} {τ : Fin m → Bool}
    {F : (Fin m → ℝ) → ℝ} {I : Set ℝ} :
    HasNoPseudoFixedPtsOn τ F I ↔ ∀ a b : ℝ, ¬ IsPseudoFixedPtOn τ F I a b := Iff.rfl

/-- `HasNoPseudoFixedPtsOn τ F I` iff every `tauPairStep τ F` fixed point in `I × I` has `a = b`. -/
theorem hasNoPseudoFixedPtsOn_iff_eq {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ}
    {I : Set ℝ} :
    HasNoPseudoFixedPtsOn τ F I ↔
      ∀ a ∈ I, ∀ b ∈ I, F (tauLowerVertex τ a b) = a → F (tauUpperVertex τ a b) = b → a = b := by
  refine ⟨fun h a ha b hb hlow hhigh ↦ by_contra fun hne ↦ h a b ⟨ha, hb, hne, hlow, hhigh⟩, ?_⟩
  rintro h a b ⟨ha, hb, hne, hlow, hhigh⟩
  exact hne (h a ha b hb hlow hhigh)

/-- Ordered-pair reduction `a ≤ b` for `HasNoPseudoFixedPtsOn τ F I`. -/
theorem hasNoPseudoFixedPtsOn_iff_le {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ}
    {I : Set ℝ} :
    HasNoPseudoFixedPtsOn τ F I ↔
      ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
        F (tauLowerVertex τ a b) = a → F (tauUpperVertex τ a b) = b → a = b := by
  rw [hasNoPseudoFixedPtsOn_iff_eq]
  refine ⟨fun h a ha b hb _ ↦ h a ha b hb, fun h a ha b hb hlow hhigh ↦ ?_⟩
  rcases le_total a b with hab | hba
  · exact h a ha b hb hab hlow hhigh
  · exact (h b hb a ha hba hhigh hlow).symm

/-- `HasNoPseudoFixedPtsOn` is invariant under simultaneous coordinate reversal of `τ` and `F`. -/
theorem hasNoPseudoFixedPtsOn_lagRevOp_iff {m : ℕ} {τ : Fin m → Bool}
    {F : (Fin m → ℝ) → ℝ} {I : Set ℝ} :
    HasNoPseudoFixedPtsOn (τ ∘ Fin.rev) (lagRevOp F) I ↔ HasNoPseudoFixedPtsOn τ F I := by
  simp only [hasNoPseudoFixedPtsOn_iff, isPseudoFixedPtOn_iff_tauPairStep, tauPairStep_lagRevOp]

/-- For `τ = fun _ ↦ true`, uniqueness of diagonal fixed points implies `HasNoPseudoFixedPtsOn`. -/
theorem hasNoPseudoFixedPtsOn_const_true_of_unique_fixed {m : ℕ} {F : (Fin m → ℝ) → ℝ} {I : Set ℝ}
    (huniq : ∀ x ∈ I, ∀ y ∈ I, F (fun _ ↦ x) = x → F (fun _ ↦ y) = y → x = y) :
    HasNoPseudoFixedPtsOn (fun _ : Fin m ↦ true) F I :=
  hasNoPseudoFixedPtsOn_iff_eq.mpr fun a ha b hb hlow hhigh ↦ huniq a ha b hb hlow hhigh

/-- For `τ = fun _ ↦ false`, `HasNoPseudoFixedPtsOn` is equivalent to absence of $2$-cycles of the
diagonal map `u ↦ F (fun _ ↦ u)` in `I`. -/
theorem hasNoPseudoFixedPtsOn_const_false_iff_no_twoCycle {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    {I : Set ℝ} :
    HasNoPseudoFixedPtsOn (fun _ : Fin m ↦ false) F I ↔
      ∀ x ∈ I, ∀ y ∈ I, F (fun _ ↦ x) = y → F (fun _ ↦ y) = x → x = y := by
  rw [hasNoPseudoFixedPtsOn_iff_eq]
  simp only [tauLowerVertex_const_false, tauUpperVertex_const_false]
  exact ⟨fun h x hx y hy hxy hyx ↦ h x hx y hy hyx hxy,
    fun h a ha b hb hba hab ↦ h a ha b hb hab hba⟩

/-- Uniqueness of `xbar` on the diagonal plus `HasNoPseudoFixedPtsOn` forces `a = xbar ∧ b = xbar`.
-/
theorem eq_of_fixed_and_hasNoPseudoFixedPtsOn {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ}
    {I : Set ℝ} {xbar : ℝ}
    (huniq_fix : ∀ x ∈ I, F (fun _ : Fin m ↦ x) = x → x = xbar)
    (hno_pseudo : HasNoPseudoFixedPtsOn τ F I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hlow : F (tauLowerVertex τ a b) = a) (hhigh : F (tauUpperVertex τ a b) = b) :
    a = xbar ∧ b = xbar := by
  have hab : a = b := hasNoPseudoFixedPtsOn_iff_eq.mp hno_pseudo a ha b hb hlow hhigh
  subst hab
  simp only [tauLowerVertex_same] at hlow
  exact ⟨huniq_fix a ha hlow, huniq_fix a ha hlow⟩

end TauVerticesAndMonotonicity

/-! ### 3. Single-box squeezing and global convergence for mixed-monotone delay equations -/

section MixedMonotoneGlobal

variable {m : ℕ} {τ : Fin m → Bool} {F : (Fin m → ℝ) → ℝ} {I : Set ℝ} {xbar : ℝ}

/-- Monotone nested interval bounds `a₀ ≤ a_r ≤ a_{r+1} ≤ b_{r+1} ≤ b_r ≤ b₀` for iterates
`(a_r, b_r) = (tauPairStep τ F)^[r] (a₀, b₀)` on a $\tau$-contracting box `[a₀, b₀] ⊆ I`. -/
theorem tauPairStep_iterate_bounds
    {a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (hmono : IsTauMonotoneOn τ F I)
    (ha₀_step : a₀ ≤ F (tauLowerVertex τ a₀ b₀))
    (hb₀_step : F (tauUpperVertex τ a₀ b₀) ≤ b₀) (r : ℕ) :
    a₀ ≤ ((tauPairStep τ F)^[r] (a₀, b₀)).1 ∧
      ((tauPairStep τ F)^[r] (a₀, b₀)).1 ≤ ((tauPairStep τ F)^[r + 1] (a₀, b₀)).1 ∧
      ((tauPairStep τ F)^[r + 1] (a₀, b₀)).1 ≤ ((tauPairStep τ F)^[r + 1] (a₀, b₀)).2 ∧
      ((tauPairStep τ F)^[r + 1] (a₀, b₀)).2 ≤ ((tauPairStep τ F)^[r] (a₀, b₀)).2 ∧
      ((tauPairStep τ F)^[r] (a₀, b₀)).2 ≤ b₀ := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have ha₀_mem : a₀ ∈ I := hsub ⟨le_rfl, hab₀⟩
    have hb₀_mem : b₀ ∈ I := hsub ⟨hab₀, le_rfl⟩
    exact ⟨le_rfl, ha₀_step,
      hmono (tauLowerVertex_mem_pi τ ha₀_mem hb₀_mem) (tauUpperVertex_mem_pi τ ha₀_mem hb₀_mem)
        (orthantLE_tauLowerVertex_tauUpperVertex hab₀),
      hb₀_step, le_rfl⟩
  | succ r ih =>
    rcases ih with ⟨ha_low, ha_inc, hab_r1, hb_dec, hb_high⟩
    let pr := (tauPairStep τ F)^[r] (a₀, b₀)
    let pr1 := (tauPairStep τ F)^[r + 1] (a₀, b₀)
    have hpr_a : pr.1 ∈ I := hsub ⟨ha_low, ha_inc.trans (hab_r1.trans (hb_dec.trans hb_high))⟩
    have hpr_b : pr.2 ∈ I := hsub ⟨ha_low.trans (ha_inc.trans (hab_r1.trans hb_dec)), hb_high⟩
    have hpr1_a : pr1.1 ∈ I := hsub ⟨ha_low.trans ha_inc, hab_r1.trans (hb_dec.trans hb_high)⟩
    have hpr1_b : pr1.2 ∈ I := hsub ⟨ha_low.trans (ha_inc.trans hab_r1), hb_dec.trans hb_high⟩
    have hstep1 : pr1 = tauPairStep τ F pr := Function.iterate_succ_apply' (tauPairStep τ F) r _
    have hstep2 : (tauPairStep τ F)^[r + 2] (a₀, b₀) = tauPairStep τ F pr1 :=
      Function.iterate_succ_apply' (tauPairStep τ F) (r + 1) _
    rw [hstep2]
    dsimp only [tauPairStep_fst, tauPairStep_snd]
    have ha_next : pr1.1 ≤ F (tauLowerVertex τ pr1.1 pr1.2) :=
      (congrArg Prod.fst hstep1).trans_le
        (hmono (tauLowerVertex_mem_pi τ hpr_a hpr_b) (tauLowerVertex_mem_pi τ hpr1_a hpr1_b)
          (orthantLE_tauLowerVertex_tauLowerVertex ha_inc hb_dec))
    have hmid_next : F (tauLowerVertex τ pr1.1 pr1.2) ≤ F (tauUpperVertex τ pr1.1 pr1.2) :=
      hmono (tauLowerVertex_mem_pi τ hpr1_a hpr1_b) (tauUpperVertex_mem_pi τ hpr1_a hpr1_b)
        (orthantLE_tauLowerVertex_tauUpperVertex hab_r1)
    have hb_next : F (tauUpperVertex τ pr1.1 pr1.2) ≤ pr1.2 :=
      (hmono (tauUpperVertex_mem_pi τ hpr1_a hpr1_b) (tauUpperVertex_mem_pi τ hpr_a hpr_b)
        (orthantLE_tauUpperVertex_tauUpperVertex ha_inc hb_dec)).trans_eq
        (congrArg Prod.snd hstep1).symm
    exact ⟨ha_low.trans ha_inc, ha_next, hmid_next, hb_next, hb_dec.trans hb_high⟩

/-- Convergence of squeezing iterates `(tauPairStep τ F)^[r] (a₀, b₀)` on `[a₀, b₀] ⊆ I` to an
ordered fixed point `(aStar, bStar)` of `tauPairStep τ F`. -/
theorem exists_tendsto_tauPairStep_of_le
    {a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (ha₀_step : a₀ ≤ F (tauLowerVertex τ a₀ b₀))
    (hb₀_step : F (tauUpperVertex τ a₀ b₀) ≤ b₀) :
    ∃ aStar bStar : ℝ,
      aStar ∈ Set.Icc a₀ b₀ ∧ bStar ∈ Set.Icc a₀ b₀ ∧ aStar ≤ bStar ∧
      F (tauLowerVertex τ aStar bStar) = aStar ∧
      F (tauUpperVertex τ aStar bStar) = bStar ∧
      Filter.Tendsto (fun r : ℕ ↦ (tauPairStep τ F)^[r] (a₀, b₀))
        Filter.atTop (𝓝 (aStar, bStar)) := by
  let aSeq : ℕ → ℝ := fun r ↦ ((tauPairStep τ F)^[r] (a₀, b₀)).1
  let bSeq : ℕ → ℝ := fun r ↦ ((tauPairStep τ F)^[r] (a₀, b₀)).2
  have hbnds := fun r ↦ tauPairStep_iterate_bounds hab₀ hsub hmono ha₀_step hb₀_step r
  have ha_mem_Icc : ∀ r, aSeq r ∈ Set.Icc a₀ b₀ := fun r ↦
    ⟨(hbnds r).1,
      (hbnds r).2.1.trans ((hbnds r).2.2.1.trans ((hbnds r).2.2.2.1.trans (hbnds r).2.2.2.2))⟩
  have hb_mem_Icc : ∀ r, bSeq r ∈ Set.Icc a₀ b₀ := fun r ↦
    ⟨(hbnds r).1.trans ((hbnds r).2.1.trans ((hbnds r).2.2.1.trans (hbnds r).2.2.2.1)),
      (hbnds r).2.2.2.2⟩
  let aStar : ℝ := ⨆ r : ℕ, aSeq r
  let bStar : ℝ := ⨅ r : ℕ, bSeq r
  have ha_tend : Filter.Tendsto aSeq Filter.atTop (𝓝 aStar) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun r ↦ (hbnds r).2.1)
      ⟨b₀, by rintro _ ⟨r, rfl⟩; exact (ha_mem_Icc r).2⟩
  have hb_tend : Filter.Tendsto bSeq Filter.atTop (𝓝 bStar) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun r ↦ (hbnds r).2.2.2.1)
      ⟨a₀, by rintro _ ⟨r, rfl⟩; exact (hb_mem_Icc r).1⟩
  have hp_tend : Filter.Tendsto (fun r : ℕ ↦ (tauPairStep τ F)^[r] (a₀, b₀))
      Filter.atTop (𝓝 (aStar, bStar)) := ha_tend.prodMk_nhds hb_tend
  have haStar_Icc : aStar ∈ Set.Icc a₀ b₀ :=
    isClosed_Icc.mem_of_tendsto ha_tend (Filter.Eventually.of_forall ha_mem_Icc)
  have hbStar_Icc : bStar ∈ Set.Icc a₀ b₀ :=
    isClosed_Icc.mem_of_tendsto hb_tend (Filter.Eventually.of_forall hb_mem_Icc)
  have habStar : aStar ≤ bStar :=
    le_of_tendsto_of_tendsto ha_tend hb_tend
      (Filter.Eventually.of_forall fun r ↦
        (hbnds r).2.1.trans ((hbnds r).2.2.1.trans (hbnds r).2.2.2.1))
  have hwithin : Filter.Tendsto (fun r : ℕ ↦ (tauPairStep τ F)^[r] (a₀, b₀))
      Filter.atTop (𝓝[I ×ˢ I] (aStar, bStar)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
      (Filter.Eventually.of_forall fun r ↦ ⟨hsub (ha_mem_Icc r), hsub (hb_mem_Icc r)⟩)
  have hstep_tend :=
    ((continuousOn_tauPairStep (τ := τ) hcont) (aStar, bStar)
      ⟨hsub haStar_Icc, hsub hbStar_Icc⟩).tendsto.comp hwithin
  have hshift_tend : Filter.Tendsto
      (fun r : ℕ ↦ tauPairStep τ F ((tauPairStep τ F)^[r] (a₀, b₀)))
      Filter.atTop (𝓝 (aStar, bStar)) := by
    simpa only [Function.iterate_succ_apply'] using
      (Filter.tendsto_add_atTop_iff_nat 1).mpr hp_tend
  have hfix : tauPairStep τ F (aStar, bStar) = (aStar, bStar) :=
    tendsto_nhds_unique hstep_tend hshift_tend
  exact ⟨aStar, bStar, haStar_Icc, hbStar_Icc, habStar,
    congrArg Prod.fst hfix, congrArg Prod.snd hfix, hp_tend⟩

/-- When `(xbar, xbar)` is the unique ordered fixed point of `tauPairStep τ F` in `I × I`,
squeezing iterates from `[a₀, b₀] ⊆ I` converge to `(xbar, xbar)`. -/
theorem tendsto_tauPairStep_of_le
    {a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_pair : ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
      F (tauLowerVertex τ a b) = a → F (tauUpperVertex τ a b) = b → a = xbar ∧ b = xbar)
    (ha₀_step : a₀ ≤ F (tauLowerVertex τ a₀ b₀))
    (hb₀_step : F (tauUpperVertex τ a₀ b₀) ≤ b₀) :
    Filter.Tendsto (fun r : ℕ ↦ (tauPairStep τ F)^[r] (a₀, b₀))
      Filter.atTop (𝓝 (xbar, xbar)) := by
  obtain ⟨aStar, bStar, haIcc, hbIcc, habStar, hlow, hhigh, htend⟩ :=
    exists_tendsto_tauPairStep_of_le hab₀ hsub hcont hmono ha₀_step hb₀_step
  obtain ⟨rfl, rfl⟩ := huniq_pair aStar (hsub haIcc) bStar (hsub hbIcc) habStar hlow hhigh
  exact htend

/-- Blockwise $\tau$-sandwich lemma: if `y` enters `[a₀, b₀] ⊆ I` on `m` consecutive steps starting
at `N` and satisfies $y_{n+m} = F(y_n, \dots, y_{n+m-1})$ thereafter, then `y (N + k)` lies in
`Set.Icc a_r b_r` for all `k ≥ r * m`, where `(a_r, b_r) = (tauPairStep τ F)^[r] (a₀, b₀)`. -/
theorem mem_Icc_tauPairStep_of_eventually_delay
    {a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (hmono : IsTauMonotoneOn τ F I)
    (ha₀_step : a₀ ≤ F (tauLowerVertex τ a₀ b₀))
    (hb₀_step : F (tauUpperVertex τ a₀ b₀) ≤ b₀)
    {y : ℕ → ℝ} {N : ℕ}
    (hinit : ∀ j < m, y (N + j) ∈ Set.Icc a₀ b₀)
    (hrec : ∀ n ≥ N, y (n + m) = F (fun i : Fin m ↦ y (n + i))) :
    ∀ (r k : ℕ), r * m ≤ k →
      y (N + k) ∈ Set.Icc
        (((tauPairStep τ F)^[r] (a₀, b₀)).1)
        (((tauPairStep τ F)^[r] (a₀, b₀)).2) := by
  have ha₀_mem : a₀ ∈ I := hsub ⟨le_rfl, hab₀⟩
  have hb₀_mem : b₀ ∈ I := hsub ⟨hab₀, le_rfl⟩
  have hbase : ∀ k : ℕ, y (N + k) ∈ Set.Icc a₀ b₀ := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      by_cases hk : k < m
      · exact hinit k hk
      · have hy_step : y (N + k) = F (fun i : Fin m ↦ y (N + (k - m + i))) := by
          have hkm : N + k = (N + (k - m)) + m := by omega
          rw [hkm, hrec (N + (k - m)) (by omega)]; congr 1; ext i; congr 1; omega
        have hu_Icc : ∀ i : Fin m, y (N + (k - m + i)) ∈ Set.Icc a₀ b₀ :=
          fun i ↦ ihk (k - m + i) (by omega)
        have hu_mem : (fun i : Fin m ↦ y (N + (k - m + i))) ∈ Set.univ.pi (fun _ ↦ I) :=
          fun i _ ↦ hsub (hu_Icc i)
        obtain ⟨horth_low, horth_high⟩ := (orthantLE_tauLowerVertex_iff (τ := τ)).mpr hu_Icc
        rw [hy_step]
        exact ⟨ha₀_step.trans (hmono (tauLowerVertex_mem_pi τ ha₀_mem hb₀_mem) hu_mem horth_low),
          (hmono hu_mem (tauUpperVertex_mem_pi τ ha₀_mem hb₀_mem) horth_high).trans hb₀_step⟩
  intro r
  induction r with
  | zero => intro k _; simpa using hbase k
  | succ r ihr =>
    intro k hk
    have hsucc : (r + 1) * m = r * m + m := Nat.succ_mul r m
    have hy_step : y (N + k) = F (fun i : Fin m ↦ y (N + (k - m + i))) := by
      have hkm : N + k = (N + (k - m)) + m := by omega
      rw [hkm, hrec (N + (k - m)) (by omega)]; congr 1; ext i; congr 1; omega
    have hbnds := tauPairStep_iterate_bounds hab₀ hsub hmono ha₀_step hb₀_step r
    let pr := (tauPairStep τ F)^[r] (a₀, b₀)
    have hpr_a : pr.1 ∈ I :=
      hsub ⟨hbnds.1, hbnds.2.1.trans (hbnds.2.2.1.trans (hbnds.2.2.2.1.trans hbnds.2.2.2.2))⟩
    have hpr_b : pr.2 ∈ I :=
      hsub ⟨hbnds.1.trans (hbnds.2.1.trans (hbnds.2.2.1.trans hbnds.2.2.2.1)), hbnds.2.2.2.2⟩
    have hu_Icc : ∀ i : Fin m, y (N + (k - m + i)) ∈ Set.Icc pr.1 pr.2 :=
      fun i ↦ ihr (k - m + i) (by omega)
    have hu_mem : (fun i : Fin m ↦ y (N + (k - m + i))) ∈ Set.univ.pi (fun _ ↦ I) :=
      fun i _ ↦ hsub (hbase (k - m + i))
    obtain ⟨horth_low, horth_high⟩ := (orthantLE_tauLowerVertex_iff (τ := τ)).mpr hu_Icc
    rw [Function.iterate_succ_apply' (tauPairStep τ F) r (a₀, b₀), hy_step]
    exact ⟨hmono (tauLowerVertex_mem_pi τ hpr_a hpr_b) hu_mem horth_low,
      hmono hu_mem (tauUpperVertex_mem_pi τ hpr_a hpr_b) horth_high⟩

/-- Single-box eventual delay convergence: on a $\tau$-contracting box `[a₀, b₀] ⊆ I` (`m > 0`)
where `(xbar, xbar)` is the only ordered fixed point of `tauPairStep τ F` in `I × I`, eventual
delay trajectories stay in `[a₀, b₀]` and converge to `xbar`. -/
theorem tendsto_of_eventually_delay_tauMonotone_box
    (hm : 0 < m) {a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_pair : ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
      F (tauLowerVertex τ a b) = a → F (tauUpperVertex τ a b) = b → a = xbar ∧ b = xbar)
    (ha₀_step : a₀ ≤ F (tauLowerVertex τ a₀ b₀))
    (hb₀_step : F (tauUpperVertex τ a₀ b₀) ≤ b₀)
    {y : ℕ → ℝ} {N : ℕ}
    (hinit : ∀ j < m, y (N + j) ∈ Set.Icc a₀ b₀)
    (hrec : ∀ n ≥ N, y (n + m) = F (fun i : Fin m ↦ y (n + i))) :
    (∀ n ≥ N, y n ∈ Set.Icc a₀ b₀) ∧ Filter.Tendsto y Filter.atTop (𝓝 xbar) := by
  have hsandwich :=
    mem_Icc_tauPairStep_of_eventually_delay hab₀ hsub hmono ha₀_step hb₀_step hinit hrec
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hnk : N + (n - N) = n := by omega
    rw [← hnk]
    simpa using hsandwich 0 (n - N) (by omega)
  · have hdiv : Filter.Tendsto (fun k : ℕ ↦ k / m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun R ↦
        ⟨R * m, fun k hk ↦ (Nat.le_div_iff_mul_le hm).mpr hk⟩
    have hp_tend :=
      (tendsto_tauPairStep_of_le hab₀ hsub hcont hmono huniq_pair ha₀_step hb₀_step).comp hdiv
    have ha_tend : Filter.Tendsto
        (fun k : ℕ ↦ ((tauPairStep τ F)^[k / m] (a₀, b₀)).1) Filter.atTop (𝓝 xbar) :=
      continuous_fst.continuousAt.tendsto.comp hp_tend
    have hb_tend : Filter.Tendsto
        (fun k : ℕ ↦ ((tauPairStep τ F)^[k / m] (a₀, b₀)).2) Filter.atTop (𝓝 xbar) :=
      continuous_snd.continuousAt.tendsto.comp hp_tend
    have hshift : Filter.Tendsto (fun k : ℕ ↦ y (k + N)) Filter.atTop (𝓝 xbar) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ha_tend hb_tend (fun k ↦ ?_) (fun k ↦ ?_) <;>
      · rw [Nat.add_comm k N]
        have hmem := hsandwich (k / m) k (Nat.div_mul_le_self k m)
        first | exact hmem.1 | exact hmem.2
    exact (Filter.tendsto_add_atTop_iff_nat N).mp hshift

/-- Single-box lag-ordered delay convergence: if `m > 0`, `[a₀, b₀] ⊆ I` is a $\tau$-contracting
box, `F` is continuous and $\tau$-monotone on `I^m`, and `(xbar, xbar)` is the only ordered fixed
point of `tauPairStep τ F` in `I × I`, then every `IsLagDelaySolution F x` entering `[a₀, b₀]` on
`m` consecutive steps stays in `[a₀, b₀]` thereafter and converges to `xbar`. -/
theorem tendsto_of_isLagDelaySolution_tauMonotone_box
    (hm : 0 < m) {a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀) (hsub : Set.Icc a₀ b₀ ⊆ I)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_pair : ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
      F (tauLowerVertex τ a b) = a → F (tauUpperVertex τ a b) = b → a = xbar ∧ b = xbar)
    (ha₀_step : a₀ ≤ F (tauLowerVertex τ a₀ b₀))
    (hb₀_step : F (tauUpperVertex τ a₀ b₀) ≤ b₀)
    {x : ℕ → ℝ} (hx : IsLagDelaySolution F x) {N : ℕ}
    (hinit : ∀ j < m, x (N + j) ∈ Set.Icc a₀ b₀) :
    (∀ n ≥ N, x n ∈ Set.Icc a₀ b₀) ∧ Filter.Tendsto x Filter.atTop (𝓝 xbar) := by
  have hrev_cont : ContinuousOn (lagRevOp F) (Set.univ.pi fun _ : Fin m ↦ I) :=
    hcont.comp (continuous_pi fun i ↦ continuous_apply i.rev).continuousOn
      fun _ hu i _ ↦ hu i.rev trivial
  have hlow_eq : ∀ u v : ℝ,
      tauLowerVertex (τ ∘ Fin.rev) u v ∘ Fin.rev = tauLowerVertex τ u v := fun u v ↦ by
    ext i; simp [tauLowerVertex_def]
  have hhigh_eq : ∀ u v : ℝ,
      tauUpperVertex (τ ∘ Fin.rev) u v ∘ Fin.rev = tauUpperVertex τ u v := fun u v ↦ by
    ext i; simp [tauUpperVertex_def]
  have hy : IsDelaySolution (lagRevOp F) x :=
    isLagDelaySolution_iff_isDelaySolution_lagRevOp.mp hx
  exact tendsto_of_eventually_delay_tauMonotone_box (τ := τ ∘ Fin.rev) hm hab₀ hsub hrev_cont
    (isTauMonotoneOn_lagRevOp_iff.mpr hmono)
    (fun a ha b hb hab hlow hhigh ↦ huniq_pair a ha b hb hab
      (by simpa only [lagRevOp_apply, hlow_eq] using hlow)
      (by simpa only [lagRevOp_apply, hhigh_eq] using hhigh))
    (by simpa only [lagRevOp_apply, hlow_eq] using ha₀_step)
    (by simpa only [lagRevOp_apply, hhigh_eq] using hb₀_step)
    hinit (fun n _ ↦ hy n)

private lemma hbox_of_lt (hm : 0 < m)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I,
        a₀ < F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) < b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀)) :
    ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ ≤ b₀ ∧
        a₀ ≤ F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) ≤ b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀) := by
  intro X₀ hX₀
  obtain ⟨a₀, ha₀, b₀, hb₀, ha_lt, hb_lt, hlow, hhigh⟩ := hbox X₀ hX₀
  have hIcc := (orthantLE_tauLowerVertex_iff (τ := τ)).mp ⟨hlow, hhigh⟩ ⟨0, hm⟩
  exact ⟨a₀, ha₀, b₀, hb₀, hIcc.1.trans hIcc.2, ha_lt.le, hb_lt.le, hlow, hhigh⟩

private lemma hbox_lagRevOp
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ ≤ b₀ ∧
        a₀ ≤ F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) ≤ b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀)) :
    ∀ Y₀ : Fin m → ℝ, (∀ i, Y₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ ≤ b₀ ∧
        a₀ ≤ lagRevOp F (tauLowerVertex (τ ∘ Fin.rev) a₀ b₀) ∧
        lagRevOp F (tauUpperVertex (τ ∘ Fin.rev) a₀ b₀) ≤ b₀ ∧
        OrthantLE (τ ∘ Fin.rev) (tauLowerVertex (τ ∘ Fin.rev) a₀ b₀) Y₀ ∧
        OrthantLE (τ ∘ Fin.rev) Y₀ (tauUpperVertex (τ ∘ Fin.rev) a₀ b₀) := by
  intro Y₀ hY₀
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, ha_step, hb_step, hlow, hhigh⟩ :=
    hbox (Y₀ ∘ Fin.rev) fun i ↦ hY₀ i.rev
  have hY_Icc : ∀ j : Fin m, Y₀ j ∈ Set.Icc a₀ b₀ := fun j ↦ by
    simpa using (orthantLE_tauLowerVertex_iff (τ := τ)).mp ⟨hlow, hhigh⟩ j.rev
  obtain ⟨hlow', hhigh'⟩ := (orthantLE_tauLowerVertex_iff (τ := τ ∘ Fin.rev)).mpr hY_Icc
  have hlow_eq : tauLowerVertex (τ ∘ Fin.rev) a₀ b₀ ∘ Fin.rev = tauLowerVertex τ a₀ b₀ := by
    ext i; simp [tauLowerVertex_def]
  have hhigh_eq : tauUpperVertex (τ ∘ Fin.rev) a₀ b₀ ∘ Fin.rev = tauUpperVertex τ a₀ b₀ := by
    ext i; simp [tauUpperVertex_def]
  exact ⟨a₀, ha₀, b₀, hb₀, hab₀,
    by simpa only [lagRevOp_apply, hlow_eq] using ha_step,
    by simpa only [lagRevOp_apply, hhigh_eq] using hb_step,
    hlow', hhigh'⟩

/-- Forward invariance of an order-connected interval `I` along `delayOrbit F init` under
$\tau$-monotonicity and $\tau$-contracting box covering. -/
theorem delayOrbit_mem_of_tauMonotone
    (hI : I.OrdConnected) (hmono : IsTauMonotoneOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ ≤ b₀ ∧
        a₀ ≤ F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) ≤ b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀))
    {init : Fin m → ℝ} (hinit : ∀ i : Fin m, init i ∈ I) (n : ℕ) :
    delayOrbit F init n ∈ I := by
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, ha_step, hb_step, hlow, hhigh⟩ := hbox init hinit
  have hsub : Set.Icc a₀ b₀ ⊆ I := hI.out ha₀ hb₀
  have hinit_Icc := (orthantLE_tauLowerVertex_iff (τ := τ)).mp ⟨hlow, hhigh⟩
  have hmem := mem_Icc_tauPairStep_of_eventually_delay (N := 0) hab₀ hsub hmono ha_step hb_step
    (fun j hj ↦ by rw [Nat.zero_add, delayOrbit_lt _ _ hj]; exact hinit_Icc ⟨j, hj⟩)
    (fun k _ ↦ delayOrbit_add F init k) 0 n (by omega)
  rw [Nat.zero_add] at hmem
  exact hsub ⟨hmem.1, hmem.2⟩

/-- **Global Attractivity for $\tau$-Monotone Delay Equations** (`IsDelaySolution` form): on an
order-connected interval `I ⊆ ℝ` (`m > 0`), continuity, $\tau$-monotonicity, uniqueness of `xbar`
on the diagonal, `HasNoPseudoFixedPtsOn`, and $\tau$-contracting box covering imply `y_n → xbar`
for every delay solution entering `I` on `m` consecutive steps. -/
theorem tendsto_of_isDelaySolution_tauMonotone
    (hm : 0 < m) (hI : I.OrdConnected)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_fix : ∀ x ∈ I, F (fun _ : Fin m ↦ x) = x → x = xbar)
    (hno_pseudo : HasNoPseudoFixedPtsOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ ≤ b₀ ∧
        a₀ ≤ F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) ≤ b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀))
    {y : ℕ → ℝ} (hy : IsDelaySolution F y) (hinit : ∃ N : ℕ, ∀ j < m, y (N + j) ∈ I) :
    Filter.Tendsto y Filter.atTop (𝓝 xbar) := by
  obtain ⟨N, hN⟩ := hinit
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, ha_step, hb_step, hlow, hhigh⟩ :=
    hbox (fun i : Fin m ↦ y (N + i)) fun i ↦ hN i.1 i.2
  have hinit_Icc := (orthantLE_tauLowerVertex_iff (τ := τ)).mp ⟨hlow, hhigh⟩
  exact (tendsto_of_eventually_delay_tauMonotone_box hm hab₀ (hI.out ha₀ hb₀) hcont hmono
    (fun _ ha _ hb _ ↦ eq_of_fixed_and_hasNoPseudoFixedPtsOn huniq_fix hno_pseudo ha hb)
    ha_step hb_step (fun j hj ↦ hinit_Icc ⟨j, hj⟩) (fun n _ ↦ hy n)).2

/-- Strict-inequality box-covering variant of `tendsto_of_isDelaySolution_tauMonotone`. -/
theorem tendsto_of_isDelaySolution_tauMonotone_lt
    (hm : 0 < m) (hI : I.OrdConnected)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_fix : ∀ x ∈ I, F (fun _ : Fin m ↦ x) = x → x = xbar)
    (hno_pseudo : HasNoPseudoFixedPtsOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I,
        a₀ < F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) < b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀))
    {y : ℕ → ℝ} (hy : IsDelaySolution F y) (hinit : ∃ N : ℕ, ∀ j < m, y (N + j) ∈ I) :
    Filter.Tendsto y Filter.atTop (𝓝 xbar) :=
  tendsto_of_isDelaySolution_tauMonotone hm hI hcont hmono huniq_fix hno_pseudo
    (hbox_of_lt hm hbox) hy hinit

/-- Global convergence `delayOrbit F init n → xbar` for every initial history `init` in `I`. -/
theorem tendsto_delayOrbit_of_tauMonotone
    (hm : 0 < m) (hI : I.OrdConnected)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_fix : ∀ x ∈ I, F (fun _ : Fin m ↦ x) = x → x = xbar)
    (hno_pseudo : HasNoPseudoFixedPtsOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ ≤ b₀ ∧
        a₀ ≤ F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) ≤ b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀))
    {init : Fin m → ℝ} (hinit : ∀ i : Fin m, init i ∈ I) :
    Filter.Tendsto (delayOrbit F init) Filter.atTop (𝓝 xbar) :=
  tendsto_of_isDelaySolution_tauMonotone hm hI hcont hmono huniq_fix hno_pseudo hbox
    (isDelaySolution_delayOrbit F init)
    ⟨0, fun j hj ↦ by rw [Nat.zero_add, delayOrbit_lt _ _ hj]; exact hinit ⟨j, hj⟩⟩

/-- Strict-inequality box-covering variant of `tendsto_delayOrbit_of_tauMonotone`. -/
theorem tendsto_delayOrbit_of_tauMonotone_lt
    (hm : 0 < m) (hI : I.OrdConnected)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_fix : ∀ x ∈ I, F (fun _ : Fin m ↦ x) = x → x = xbar)
    (hno_pseudo : HasNoPseudoFixedPtsOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I,
        a₀ < F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) < b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀))
    {init : Fin m → ℝ} (hinit : ∀ i : Fin m, init i ∈ I) :
    Filter.Tendsto (delayOrbit F init) Filter.atTop (𝓝 xbar) :=
  tendsto_delayOrbit_of_tauMonotone hm hI hcont hmono huniq_fix hno_pseudo
    (hbox_of_lt hm hbox) hinit

/-- Forward invariance of an order-connected interval `I` along `lagDelayOrbit F init`. -/
theorem lagDelayOrbit_mem_of_tauMonotone
    (hI : I.OrdConnected) (hmono : IsTauMonotoneOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ ≤ b₀ ∧
        a₀ ≤ F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) ≤ b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀))
    {init : Fin m → ℝ} (hinit : ∀ i : Fin m, init i ∈ I) (n : ℕ) :
    lagDelayOrbit F init n ∈ I :=
  delayOrbit_mem_of_tauMonotone (τ := τ ∘ Fin.rev) hI (isTauMonotoneOn_lagRevOp_iff.mpr hmono)
    (hbox_lagRevOp hbox) (fun i ↦ hinit i.rev) n

/-- **Global Attractivity for Lag-Ordered $\tau$-Monotone Delay Equations** (`IsLagDelaySolution`
form): global convergence $x_n \to \bar{x}$ for $x_{n+m} = F(x_{n+m-1}, \dots, x_n)$ on `I`. -/
theorem tendsto_of_isLagDelaySolution_tauMonotone
    (hm : 0 < m) (hI : I.OrdConnected)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_fix : ∀ x ∈ I, F (fun _ : Fin m ↦ x) = x → x = xbar)
    (hno_pseudo : HasNoPseudoFixedPtsOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ ≤ b₀ ∧
        a₀ ≤ F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) ≤ b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀))
    {x : ℕ → ℝ} (hx : IsLagDelaySolution F x) (hinit : ∃ N : ℕ, ∀ j < m, x (N + j) ∈ I) :
    Filter.Tendsto x Filter.atTop (𝓝 xbar) := by
  have hrev_cont : ContinuousOn (lagRevOp F) (Set.univ.pi fun _ : Fin m ↦ I) :=
    hcont.comp (continuous_pi fun i ↦ continuous_apply i.rev).continuousOn
      fun u hu i _ ↦ hu i.rev trivial
  exact tendsto_of_isDelaySolution_tauMonotone (τ := τ ∘ Fin.rev) hm hI hrev_cont
    (isTauMonotoneOn_lagRevOp_iff.mpr hmono) huniq_fix
    (hasNoPseudoFixedPtsOn_lagRevOp_iff.mpr hno_pseudo) (hbox_lagRevOp hbox)
    (isLagDelaySolution_iff_isDelaySolution_lagRevOp.mp hx) hinit

/-- Strict-inequality box-covering variant of `tendsto_of_isLagDelaySolution_tauMonotone`. -/
theorem tendsto_of_isLagDelaySolution_tauMonotone_lt
    (hm : 0 < m) (hI : I.OrdConnected)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_fix : ∀ x ∈ I, F (fun _ : Fin m ↦ x) = x → x = xbar)
    (hno_pseudo : HasNoPseudoFixedPtsOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I,
        a₀ < F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) < b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀))
    {x : ℕ → ℝ} (hx : IsLagDelaySolution F x) (hinit : ∃ N : ℕ, ∀ j < m, x (N + j) ∈ I) :
    Filter.Tendsto x Filter.atTop (𝓝 xbar) :=
  tendsto_of_isLagDelaySolution_tauMonotone hm hI hcont hmono huniq_fix hno_pseudo
    (hbox_of_lt hm hbox) hx hinit

/-- Global convergence `lagDelayOrbit F init n → xbar` for every lag-ordered history in `I`. -/
theorem tendsto_lagDelayOrbit_of_tauMonotone
    (hm : 0 < m) (hI : I.OrdConnected)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_fix : ∀ x ∈ I, F (fun _ : Fin m ↦ x) = x → x = xbar)
    (hno_pseudo : HasNoPseudoFixedPtsOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ ≤ b₀ ∧
        a₀ ≤ F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) ≤ b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀))
    {init : Fin m → ℝ} (hinit : ∀ i : Fin m, init i ∈ I) :
    Filter.Tendsto (lagDelayOrbit F init) Filter.atTop (𝓝 xbar) :=
  tendsto_of_isLagDelaySolution_tauMonotone hm hI hcont hmono huniq_fix hno_pseudo hbox
    (isLagDelaySolution_lagDelayOrbit F init)
    ⟨0, fun j hj ↦ by rw [Nat.zero_add, lagDelayOrbit_lt _ _ hj]; exact hinit _⟩

/-- Strict-inequality box-covering variant of `tendsto_lagDelayOrbit_of_tauMonotone`. -/
theorem tendsto_lagDelayOrbit_of_tauMonotone_lt
    (hm : 0 < m) (hI : I.OrdConnected)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq_fix : ∀ x ∈ I, F (fun _ : Fin m ↦ x) = x → x = xbar)
    (hno_pseudo : HasNoPseudoFixedPtsOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I,
        a₀ < F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) < b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀))
    {init : Fin m → ℝ} (hinit : ∀ i : Fin m, init i ∈ I) :
    Filter.Tendsto (lagDelayOrbit F init) Filter.atTop (𝓝 xbar) :=
  tendsto_lagDelayOrbit_of_tauMonotone hm hI hcont hmono huniq_fix hno_pseudo
    (hbox_of_lt hm hbox) hinit

/-- Existence, uniqueness, forward invariance, and global attractivity of the equilibrium on a
nonempty order-connected interval `I ⊆ ℝ` under at-most-one diagonal fixed point and
`HasNoPseudoFixedPtsOn`. -/
theorem existsUnique_fixedPt_and_tendsto_delayOrbit_of_tauMonotone
    (hm : 0 < m) (hI : I.OrdConnected) (hne : I.Nonempty)
    (hcont : ContinuousOn F (Set.univ.pi fun _ : Fin m ↦ I))
    (hmono : IsTauMonotoneOn τ F I)
    (huniq : ∀ x ∈ I, ∀ y ∈ I, F (fun _ : Fin m ↦ x) = x → F (fun _ : Fin m ↦ y) = y → x = y)
    (hno_pseudo : HasNoPseudoFixedPtsOn τ F I)
    (hbox : ∀ X₀ : Fin m → ℝ, (∀ i, X₀ i ∈ I) →
      ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ ≤ b₀ ∧
        a₀ ≤ F (tauLowerVertex τ a₀ b₀) ∧ F (tauUpperVertex τ a₀ b₀) ≤ b₀ ∧
        OrthantLE τ (tauLowerVertex τ a₀ b₀) X₀ ∧ OrthantLE τ X₀ (tauUpperVertex τ a₀ b₀)) :
    ∃! xbar : ℝ, xbar ∈ I ∧ F (fun _ : Fin m ↦ xbar) = xbar ∧
      ∀ init : Fin m → ℝ, (∀ i, init i ∈ I) →
        (∀ n : ℕ, delayOrbit F init n ∈ I) ∧
          Filter.Tendsto (delayOrbit F init) Filter.atTop (𝓝 xbar) := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, ha_step, hb_step, -, -⟩ := hbox (fun _ ↦ z₀) fun _ ↦ hz₀
  have hsub : Set.Icc a₀ b₀ ⊆ I := hI.out ha₀ hb₀
  obtain ⟨aStar, bStar, haIcc, hbIcc, habStar, hlow, hhigh, -⟩ :=
    exists_tendsto_tauPairStep_of_le hab₀ hsub hcont hmono ha_step hb_step
  have hab_eq := hasNoPseudoFixedPtsOn_iff_le.mp hno_pseudo aStar (hsub haIcc) bStar (hsub hbIcc)
    habStar hlow hhigh
  subst hab_eq
  simp only [tauLowerVertex_same] at hlow
  have haStar_mem : aStar ∈ I := hsub haIcc
  have huniq_aStar : ∀ x ∈ I, F (fun _ : Fin m ↦ x) = x → x = aStar :=
    fun x hx hfx ↦ huniq x hx aStar haStar_mem hfx hlow
  refine ⟨aStar, ⟨haStar_mem, hlow, fun init hinit ↦
    ⟨delayOrbit_mem_of_tauMonotone hI hmono hbox hinit,
      tendsto_delayOrbit_of_tauMonotone hm hI hcont hmono huniq_aStar hno_pseudo hbox hinit⟩⟩, ?_⟩
  rintro x' ⟨hx'_mem, hx'_fix, -⟩
  exact huniq_aStar x' hx'_mem hx'_fix

end MixedMonotoneGlobal

/-! ### 4. Concrete mixed-monotone witness and pseudo-fixed-point sharpness counterexample -/

section Witnesses

/-- Concrete genuinely mixed-monotone two-step rational delay operator
$F_{\pm}(u_0, u_1) = \frac{u_0}{3} + \frac{4}{3(1 + u_1)}$ on $[0, \infty)$ with orientation
`![true, false]` and unique equilibrium $1$. -/
noncomputable def mixedDelayStep (u : Fin 2 → ℝ) : ℝ :=
  u 0 / 3 + 4 / (3 * (1 + u 1))

theorem mixedDelayStep_def (u : Fin 2 → ℝ) :
    mixedDelayStep u = u 0 / 3 + 4 / (3 * (1 + u 1)) := rfl

@[simp, grind =] theorem mixedDelayStep_apply (u : Fin 2 → ℝ) :
    mixedDelayStep u = u 0 / 3 + 4 / (3 * (1 + u 1)) := rfl

/-- `mixedDelayStep` is not monotone non-decreasing on `[0, ∞)^2`. -/
theorem not_monotoneOn_mixedDelayStep :
    ¬ MonotoneOn mixedDelayStep (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) := by
  intro hmono
  have hu : (![0, 0] : Fin 2 → ℝ) ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) :=
    fun i _ ↦ by fin_cases i <;> norm_num
  have hv : (![0, 1] : Fin 2 → ℝ) ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) :=
    fun i _ ↦ by fin_cases i <;> norm_num
  have hle := hmono hu hv fun i ↦ by fin_cases i <;> norm_num
  norm_num [mixedDelayStep_apply] at hle

/-- `mixedDelayStep` is not antitone on `[0, ∞)^2`. -/
theorem not_antitoneOn_mixedDelayStep :
    ¬ AntitoneOn mixedDelayStep (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) := by
  intro hanti
  have hu : (![0, 0] : Fin 2 → ℝ) ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) :=
    fun i _ ↦ by fin_cases i <;> norm_num
  have hv : (![3, 0] : Fin 2 → ℝ) ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) :=
    fun i _ ↦ by fin_cases i <;> norm_num
  have hle := hanti hu hv fun i ↦ by fin_cases i <;> norm_num
  norm_num [mixedDelayStep_apply] at hle

/-- `mixedDelayStep` is `![true, false]`-monotone on `[0, ∞)`. -/
theorem isTauMonotoneOn_mixedDelayStep :
    IsTauMonotoneOn ![true, false] mixedDelayStep (Set.Ici (0 : ℝ)) := by
  intro u _ v hv huv
  rw [orthantLE_iff_ite, Fin.forall_fin_two] at huv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true] at huv
  have hv1 : 0 ≤ v 1 := hv 1 trivial
  have hfrac : 4 / (3 * (1 + u 1)) ≤ 4 / (3 * (1 + v 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [huv.2])
  simp only [mixedDelayStep_apply]
  linarith [huv.1]

/-- `1` is the unique diagonal fixed point of `mixedDelayStep` in `[0, ∞)`. -/
theorem fixed_mixedDelayStep_iff {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    mixedDelayStep (fun _ : Fin 2 ↦ x) = x ↔ x = 1 := by
  change 0 ≤ x at hx
  refine ⟨fun hfix ↦ ?_, fun h ↦ by subst h; norm_num [mixedDelayStep_apply]⟩
  simp only [mixedDelayStep_apply] at hfix
  have hdenom : 3 * (1 + x) ≠ 0 := by linarith
  have hmul := congrArg (· * (3 * (1 + x))) hfix
  field_simp [hdenom] at hmul
  have hquad : (x - 1) * (x + 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hquad with h1 | h2 <;> linarith

/-- `mixedDelayStep` admits no `![true, false]`-pseudo-fixed points in `[0, ∞)`. -/
theorem hasNoPseudoFixedPtsOn_mixedDelayStep :
    HasNoPseudoFixedPtsOn ![true, false] mixedDelayStep (Set.Ici (0 : ℝ)) := by
  rw [hasNoPseudoFixedPtsOn_iff_le]
  intro a ha b hb _ hlow hhigh
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  simp only [mixedDelayStep_apply, tauLowerVertex_apply, tauUpperVertex_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true] at hlow hhigh
  have hb1 : 3 * (1 + b) ≠ 0 := by linarith
  have ha1 : 3 * (1 + a) ≠ 0 := by linarith
  have heq_a : a * (1 + b) = 2 := by field_simp [hb1] at hlow; linarith
  have heq_b : b * (1 + a) = 2 := by field_simp [ha1] at hhigh; linarith
  linarith

private lemma mixedDelayStep_box_lt :
    ∀ X₀ : Fin 2 → ℝ, (∀ i, X₀ i ∈ Set.Ici (0 : ℝ)) →
      ∃ a₀ ∈ Set.Ici (0 : ℝ), ∃ b₀ ∈ Set.Ici (0 : ℝ),
        a₀ < mixedDelayStep (tauLowerVertex ![true, false] a₀ b₀) ∧
        mixedDelayStep (tauUpperVertex ![true, false] a₀ b₀) < b₀ ∧
        OrthantLE ![true, false] (tauLowerVertex ![true, false] a₀ b₀) X₀ ∧
        OrthantLE ![true, false] X₀ (tauUpperVertex ![true, false] a₀ b₀) := by
  intro X₀ hX₀
  let b₀ : ℝ := max 3 (max (X₀ 0) (X₀ 1))
  have hb3 : 3 ≤ b₀ := le_max_left _ _
  have hb_mem : b₀ ∈ Set.Ici (0 : ℝ) := by change 0 ≤ b₀; linarith
  have hIcc : ∀ i : Fin 2, X₀ i ∈ Set.Icc (0 : ℝ) b₀ := fun i ↦ by
    fin_cases i
    · exact ⟨hX₀ 0, (le_max_left (X₀ 0) (X₀ 1)).trans (le_max_right 3 _)⟩
    · exact ⟨hX₀ 1, (le_max_right (X₀ 0) (X₀ 1)).trans (le_max_right 3 _)⟩
  obtain ⟨hlow, hhigh⟩ := (orthantLE_tauLowerVertex_iff (τ := ![true, false])).mpr hIcc
  refine ⟨0, (le_rfl : (0 : ℝ) ≤ 0), b₀, hb_mem, ?_, ?_, hlow, hhigh⟩
  · simp only [mixedDelayStep_apply, tauLowerVertex_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true]
    have hpos : 0 < 4 / (3 * (1 + b₀)) := div_pos (by norm_num) (by linarith)
    linarith
  · simp only [mixedDelayStep_apply, tauUpperVertex_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true]
    linarith

private lemma continuousOn_mixedDelayStep :
    ContinuousOn mixedDelayStep (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) := by
  have hnum0 : ContinuousOn (fun u : Fin 2 → ℝ ↦ u 0 / 3)
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) :=
    ((continuous_apply 0).div_const 3).continuousOn
  have hden : ContinuousOn (fun u : Fin 2 → ℝ ↦ 3 * (1 + u 1))
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) :=
    (continuous_const.mul (continuous_const.add (continuous_apply 1))).continuousOn
  exact hnum0.add (continuousOn_const.div hden fun u hu ↦ by
    have h1 : 0 ≤ u 1 := hu 1 trivial
    linarith)

/-- Global convergence witness for chronological delay orbits of `mixedDelayStep` on `[0, ∞)`. -/
theorem tendsto_delayOrbit_mixedDelayStep {init : Fin 2 → ℝ}
    (hinit : ∀ i : Fin 2, init i ∈ Set.Ici (0 : ℝ)) :
    (∀ n : ℕ, delayOrbit mixedDelayStep init n ∈ Set.Ici (0 : ℝ)) ∧
      Filter.Tendsto (delayOrbit mixedDelayStep init) Filter.atTop (𝓝 1) :=
  ⟨delayOrbit_mem_of_tauMonotone Set.ordConnected_Ici isTauMonotoneOn_mixedDelayStep
      (hbox_of_lt (by decide) mixedDelayStep_box_lt) hinit,
    tendsto_delayOrbit_of_tauMonotone_lt (by decide) Set.ordConnected_Ici
      continuousOn_mixedDelayStep isTauMonotoneOn_mixedDelayStep
      (fun _ hx ↦ (fixed_mixedDelayStep_iff hx).mp)
      hasNoPseudoFixedPtsOn_mixedDelayStep mixedDelayStep_box_lt hinit⟩

/-- Global convergence witness for lag-ordered delay orbits of `mixedDelayStep` on `[0, ∞)`. -/
theorem tendsto_lagDelayOrbit_mixedDelayStep {init : Fin 2 → ℝ}
    (hinit : ∀ i : Fin 2, init i ∈ Set.Ici (0 : ℝ)) :
    (∀ n : ℕ, lagDelayOrbit mixedDelayStep init n ∈ Set.Ici (0 : ℝ)) ∧
      Filter.Tendsto (lagDelayOrbit mixedDelayStep init) Filter.atTop (𝓝 1) :=
  ⟨lagDelayOrbit_mem_of_tauMonotone Set.ordConnected_Ici isTauMonotoneOn_mixedDelayStep
      (hbox_of_lt (by decide) mixedDelayStep_box_lt) hinit,
    tendsto_lagDelayOrbit_of_tauMonotone_lt (by decide) Set.ordConnected_Ici
      continuousOn_mixedDelayStep isTauMonotoneOn_mixedDelayStep
      (fun _ hx ↦ (fixed_mixedDelayStep_iff hx).mp)
      hasNoPseudoFixedPtsOn_mixedDelayStep mixedDelayStep_box_lt hinit⟩

/-- On `(0, 2)` with orientation `![false]`, `flipDelayStep` ($u \mapsto 2 - u_0$) has `(1/2, 3/2)`
as a pseudo-fixed point, so `HasNoPseudoFixedPtsOn` fails. -/
theorem isPseudoFixedPtOn_flipDelayStep :
    IsPseudoFixedPtOn ![false] flipDelayStep (Set.Ioo (0 : ℝ) 2) (1 / 2) (3 / 2) ∧
      ¬ HasNoPseudoFixedPtsOn ![false] flipDelayStep (Set.Ioo (0 : ℝ) 2) := by
  have hpseudo : IsPseudoFixedPtOn ![false] flipDelayStep (Set.Ioo (0 : ℝ) 2) (1 / 2) (3 / 2) := by
    simp only [isPseudoFixedPtOn_iff, flipDelayStep_apply, tauLowerVertex_apply,
      tauUpperVertex_apply, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
    norm_num
  exact ⟨hpseudo, fun hno ↦ hno (1 / 2) (3 / 2) hpseudo⟩

/-- **Sharpness of `HasNoPseudoFixedPtsOn`**: on `(0, 2)` with `τ = ![false]`, `flipDelayStep` is
continuous, $\tau$-monotone, has `1` as its unique diagonal fixed point, and satisfies the
$\tau$-contracting box-covering condition on `(0, 2)`, yet its orbit from `1/2` oscillates with
period $2$ and fails to converge to `1` because `(1/2, 3/2)` is a pseudo-fixed point. -/
theorem flipDelayStep_sharpness_hasNoPseudoFixedPtsOn :
    (Set.Ioo (0 : ℝ) 2).OrdConnected ∧
      ContinuousOn flipDelayStep (Set.univ.pi fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 2) ∧
      IsTauMonotoneOn ![false] flipDelayStep (Set.Ioo (0 : ℝ) 2) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 2, flipDelayStep (fun _ : Fin 1 ↦ x) = x ↔ x = 1) ∧
      (∀ X₀ : Fin 1 → ℝ, (∀ i, X₀ i ∈ Set.Ioo (0 : ℝ) 2) →
        ∃ a₀ ∈ Set.Ioo (0 : ℝ) 2, ∃ b₀ ∈ Set.Ioo (0 : ℝ) 2, a₀ ≤ b₀ ∧
          a₀ ≤ flipDelayStep (tauLowerVertex ![false] a₀ b₀) ∧
          flipDelayStep (tauUpperVertex ![false] a₀ b₀) ≤ b₀ ∧
          OrthantLE ![false] (tauLowerVertex ![false] a₀ b₀) X₀ ∧
          OrthantLE ![false] X₀ (tauUpperVertex ![false] a₀ b₀)) ∧
      ¬ HasNoPseudoFixedPtsOn ![false] flipDelayStep (Set.Ioo (0 : ℝ) 2) ∧
      ¬ Filter.Tendsto (delayOrbit flipDelayStep (fun _ ↦ (1 / 2 : ℝ))) Filter.atTop (𝓝 1) := by
  have hbase := delayOrbit_flipDelayStep_mem_and_not_tendsto
  refine ⟨Set.ordConnected_Ioo, hbase.2.2.1, ?_, ?_, ?_, isPseudoFixedPtOn_flipDelayStep.2,
    hbase.2.2.2.2.2.2⟩
  · intro u _ v _ huv
    rw [orthantLE_iff_ite, Fin.forall_fin_one] at huv
    simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte] at huv
    simp only [flipDelayStep_apply]; linarith
  · intro x _
    simp only [flipDelayStep_apply]
    constructor <;> intro h <;> linarith
  · intro X₀ hX₀
    obtain ⟨h0, h2⟩ := hX₀ 0
    let a₀ : ℝ := min (X₀ 0) (2 - X₀ 0)
    let b₀ : ℝ := max (X₀ 0) (2 - X₀ 0)
    have ha₀ : a₀ ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_min h0 (by linarith), (min_le_left _ _).trans_lt h2⟩
    have hb₀ : b₀ ∈ Set.Ioo (0 : ℝ) 2 := ⟨h0.trans_le (le_max_left _ _), max_lt h2 (by linarith)⟩
    have hsum : a₀ + b₀ = 2 := by
      have hm := min_add_max (X₀ 0) (2 - X₀ 0)
      dsimp only [a₀, b₀]; linarith
    have hIcc : ∀ i : Fin 1, X₀ i ∈ Set.Icc a₀ b₀ := fun i ↦ by
      fin_cases i; exact ⟨min_le_left _ _, le_max_left _ _⟩
    obtain ⟨hlow, hhigh⟩ := (orthantLE_tauLowerVertex_iff (τ := ![false])).mpr hIcc
    refine ⟨a₀, ha₀, b₀, hb₀, (min_le_left _ _).trans (le_max_left _ _), ?_, ?_, hlow, hhigh⟩ <;>
    · simp only [flipDelayStep_apply, tauLowerVertex_apply, tauUpperVertex_apply,
        Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
      linarith

end Witnesses

end Dynamics
