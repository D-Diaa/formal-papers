module

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.FixedPoint.HomogeneousGreenGauge
public import TauCeti.Analysis.Polynomial.L1Norm

import PaperLib.LinearAlgebra.Matrix.CompanionRegular
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Iterated Delay Expansion Operators, Companion Iteration, and the $\ell^1$ Schur Criterion

This module develops the forward-substitution delay expansion method for higher-order autonomous
scalar difference equations $x_{n+1} = F_0(x_n, x_{n-1}, \dots, x_{n-k})$ in Lean under standard
Lean axioms:

1. **State-space step map, iterated delay expansion, and padded delay operators**:
   `Dynamics.delayStepMap` realizes the $(k + 1)$-dimensional state-space vectorization
   $u \mapsto (F_0(u), u_0, \dots, u_{k-1})$, `Dynamics.delayExpand` defines the $m$-step
   forward-substitution operator $F_m$ recursively via
   $F_{m+1}(u) = F_m(F_0(u), u_0, \dots, u_{k-1})$ and identifies it with $F_0 \circ S_{F_0}^{[m]}$,
   and `Dynamics.delayExpandPadded` defines the $(k + 1 + m)$-lag operator $F_m^*$ acting on the
   shifted window $(x_{n-m}, \dots, x_{n-m-k})$.
2. **Scalar fixed-point preservation, first-argument monotonicity invariance, and solution
   embedding**: `Dynamics.IsScalarFixedPt` characterizes constant equilibria $F(x, \dots, x) = x$,
   `Dynamics.delayExpand_const_sub_eq_sum` establishes the telescoping identity along constant
   histories, `Dynamics.isScalarFixedPt_of_isScalarFixedPt_delayExpand_succ` and
   `Dynamics.isScalarFixedPt_delayExpand_succ_iff_of_monotone_first` prove that weak monotonicity in
   the leading argument rules out spurious equilibria on any linear order, and
   `Dynamics.delayExpand_solution_of_rec` / `Dynamics.delayExpandPadded_solution_of_rec` embed
   every solution of the $(k + 1)$-lag recurrence into all expanded recurrences.
3. **Linear delay expansion, companion matrices, and characteristic polynomial factorization**:
   `Dynamics.linearDelayOp`, `Dynamics.delayCompanion`, `Dynamics.delayExpandCoeffs`,
   `Dynamics.delayExpandCompanion`, `Dynamics.delayCharPoly`, and `Dynamics.delayAuxPoly` formalize
   linear delay expansion over general rings, proving `delayExpand (linearDelayOp a) m =
   linearDelayOp (delayExpandCoeffs a m)`, exact characteristic polynomials via Kostant companion
   reindexing, and `delayCharPoly a m = delayCharPoly a 0 * delayAuxPoly a m`.
4. **Polynomial $\ell^1$ norm, unit-disk root bounds, Schur equivalence, and $C^1$ chain-rule
   linearization**: the canonical `Polynomial.l1Norm` satisfies
   `(delayCharPoly a m).l1Norm = 1 + l1Norm (delayExpandCoeffs a m)`, triangle-inequality bounds
   yield open and closed unit-disk root inclusion, transpose companion iteration yields
   `(delayCompanion a).IsSchurStable ↔ ∃ m, l1Norm (delayExpandCoeffs a m) < 1`
   (`↔ ∃ m, (delayCharPoly a m).l1Norm < 2`), and `Dynamics.delayGrad_delayExpand_const`
   identifies the coordinate gradient of $F_m$ at a differentiable equilibrium with
   `delayExpandCoeffs`, implying local asymptotic stability of `delayStepMap F₀`.
5. **Concrete witnesses**: explicit `Fin 2 → ℝ` witnesses (`![5 / 4, -3 / 8]`, `![1, 0]`, and
   `u ↦ -u 0`) establishing non-vacuity when direct one-step $\ell^1$ contraction fails and
   sharpness of both `< 1` and leading-argument monotonicity.

## Main declarations

- `Dynamics.delayStepMap`, `Dynamics.delayExpand`, `Dynamics.delayExpandPadded`,
  `Dynamics.delayExpand_eq_comp_iterate`, `Dynamics.delayExpand_add`.
- `Dynamics.IsScalarFixedPt`, `Dynamics.isScalarFixedPt_delayExpand_of_isScalarFixedPt`,
  `Dynamics.isScalarFixedPt_delayExpandPadded_iff`, `Dynamics.delayExpand_const_sub_eq_sum`,
  `Dynamics.isScalarFixedPt_of_isScalarFixedPt_delayExpand_succ`,
  `Dynamics.isScalarFixedPt_delayExpand_succ_iff_of_monotone_first`,
  `Dynamics.delayExpand_solution_of_rec`, `Dynamics.delayExpandPadded_solution_of_rec`.
- `Dynamics.linearDelayOp`, `Dynamics.delayCompanion`, `Dynamics.delayExpandCoeffs`,
  `Dynamics.delayExpandCompanion`, `Dynamics.delayCharPoly`, `Dynamics.delayAuxPoly`,
  `Dynamics.delayExpand_linearDelayOp`, `Dynamics.charpoly_delayCompanion`,
  `Dynamics.charpoly_delayExpandCompanion`, `Dynamics.delayCharPoly_eq_mul`.
- `Dynamics.l1Norm_delayCharPoly`,
  `Dynamics.hasRootsInUnitDisk_delayCharPoly_of_l1Norm_lt_one`,
  `Dynamics.hasRootsInClosedUnitDisk_delayCharPoly_of_l1Norm_le_one`,
  `Dynamics.isSchurStable_delayCompanion_iff_exists_l1Norm_lt_one`,
  `Dynamics.isSchurStable_delayCompanion_iff_exists_poly_l1Norm_lt_two`.
- `Dynamics.delayGrad`, `Dynamics.jacobianMatrix_delayStepMap`,
  `Dynamics.differentiableAt_delayExpand_const`, `Dynamics.delayGrad_delayExpand_const`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStepMap_of_exists_l1Norm_lt_one`.
- `Dynamics.delayWitnessCoeffs`, `Dynamics.isSchurStable_delayCompanion_delayWitnessCoeffs`,
  `Dynamics.delayUnitRootCoeffs`, `Dynamics.not_isSchurStable_delayCompanion_delayUnitRootCoeffs`,
  `Dynamics.exists_spurious_scalarFixedPt_without_monotone`.
-/

@[expose] public section

open Filter Polynomial
open scoped Topology Matrix

namespace Dynamics

open PaperLib.Dynamics (l1Norm l1Norm_def l1Norm_zero continuous_l1Norm)

/-! ### 1. State-space step map, iterated delay expansion, and padded delay operator -/

section DelayExpansion

variable {α : Type*} {k : ℕ}

/-- First-order state-space step map associated to `F₀ : (Fin (k + 1) → α) → α`, sending `u` to
`(F₀ u, u_0, ..., u_{k-1})`. -/
def delayStepMap (F₀ : (Fin (k + 1) → α) → α) (u : Fin (k + 1) → α) : Fin (k + 1) → α :=
  Fin.cons (F₀ u) (Fin.init u)

/-- Definitional equality for `Dynamics.delayStepMap`. -/
theorem delayStepMap_def (F₀ : (Fin (k + 1) → α) → α) (u : Fin (k + 1) → α) :
    delayStepMap F₀ u = Fin.cons (F₀ u) (Fin.init u) := rfl

/-- Coordinate `0` of `delayStepMap F₀ u` equals `F₀ u`. -/
@[simp, grind =] theorem delayStepMap_zero (F₀ : (Fin (k + 1) → α) → α) (u : Fin (k + 1) → α) :
    delayStepMap F₀ u 0 = F₀ u := by simp [delayStepMap_def]

/-- Coordinate `j.succ` of `delayStepMap F₀ u` shifts `u` by one lag (`u j.castSucc`). -/
@[simp, grind =] theorem delayStepMap_succ (F₀ : (Fin (k + 1) → α) → α) (u : Fin (k + 1) → α)
    (j : Fin k) : delayStepMap F₀ u j.succ = u j.castSucc := by simp [delayStepMap_def, Fin.init]

/-- Iterated forward-substitution delay expansion $F_m : (\mathrm{Fin}\;(k + 1) \to \alpha) \to
\alpha$ of $F_0$, defined recursively by $F_0 = F_0$ and
$F_{m+1}(u) = F_m(F_0(u), u_0, \dots, u_{k-1})$. -/
def delayExpand (F₀ : (Fin (k + 1) → α) → α) : ℕ → ((Fin (k + 1) → α) → α)
  | 0 => F₀
  | m + 1 => fun u ↦ delayExpand F₀ m (delayStepMap F₀ u)

/-- Base case `delayExpand F₀ 0 = F₀`. -/
@[simp, grind =] theorem delayExpand_zero (F₀ : (Fin (k + 1) → α) → α) : delayExpand F₀ 0 = F₀ :=
  rfl

/-- Recursive step `delayExpand F₀ (m + 1) u = delayExpand F₀ m (delayStepMap F₀ u)`. -/
@[simp, grind =] theorem delayExpand_succ (F₀ : (Fin (k + 1) → α) → α) (m : ℕ)
    (u : Fin (k + 1) → α) : delayExpand F₀ (m + 1) u = delayExpand F₀ m (delayStepMap F₀ u) := rfl

/-- Explicit `Fin.cons` / `Fin.init` form of the recursive step for `delayExpand`. -/
theorem delayExpand_succ_cons (F₀ : (Fin (k + 1) → α) → α) (m : ℕ) (u : Fin (k + 1) → α) :
    delayExpand F₀ (m + 1) u = delayExpand F₀ m (Fin.cons (F₀ u) (Fin.init u)) := rfl

/-- First delay expansion `F₁(u) = F₀(F₀(u), u_0, ..., u_{k-1})`. -/
theorem delayExpand_one (F₀ : (Fin (k + 1) → α) → α) (u : Fin (k + 1) → α) :
    delayExpand F₀ 1 u = F₀ (Fin.cons (F₀ u) (Fin.init u)) := rfl

/-- Identification of the $m$-th delay expansion with composition along iterates of `delayStepMap`:
`delayExpand F₀ m u = F₀ ((delayStepMap F₀)^[m] u)`. -/
theorem delayExpand_eq_comp_iterate (F₀ : (Fin (k + 1) → α) → α) (m : ℕ) (u : Fin (k + 1) → α) :
    delayExpand F₀ m u = F₀ ((delayStepMap F₀)^[m] u) := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => rw [delayExpand_succ, ih, Function.iterate_succ_apply]

/-- Addition law `delayExpand F₀ (m₁ + m₂) u = delayExpand F₀ m₁ ((delayStepMap F₀)^[m₂] u)`. -/
theorem delayExpand_add (F₀ : (Fin (k + 1) → α) → α) (m₁ m₂ : ℕ) (u : Fin (k + 1) → α) :
    delayExpand F₀ (m₁ + m₂) u = delayExpand F₀ m₁ ((delayStepMap F₀)^[m₂] u) := by
  rw [delayExpand_eq_comp_iterate, delayExpand_eq_comp_iterate, Function.iterate_add_apply]

/-- Outer-step formula `delayExpand F₀ (m + 1) u = F₀ (delayStepMap F₀ ((delayStepMap F₀)^[m] u))`.
-/
theorem delayExpand_succ_outer (F₀ : (Fin (k + 1) → α) → α) (m : ℕ) (u : Fin (k + 1) → α) :
    delayExpand F₀ (m + 1) u = F₀ (delayStepMap F₀ ((delayStepMap F₀)^[m] u)) := by
  rw [delayExpand_eq_comp_iterate, Function.iterate_succ_apply']

/-- Padded $(k + 1 + m)$-lag operator $F_m^*$ associated to `delayExpand F₀ m`, ignoring the first
`m` components and evaluating `delayExpand F₀ m` on `j ↦ u ⟨m + j, _⟩`. -/
def delayExpandPadded (F₀ : (Fin (k + 1) → α) → α) (m : ℕ) (u : Fin (k + 1 + m) → α) : α :=
  delayExpand F₀ m (fun j : Fin (k + 1) ↦ u ⟨m + j.1, by omega⟩)

/-- Definitional unfolding of `Dynamics.delayExpandPadded`. -/
theorem delayExpandPadded_def (F₀ : (Fin (k + 1) → α) → α) (m : ℕ) (u : Fin (k + 1 + m) → α) :
    delayExpandPadded F₀ m u =
      delayExpand F₀ m (fun j : Fin (k + 1) ↦ u ⟨m + j.1, by omega⟩) := rfl

/-- Evaluation of `Dynamics.delayExpandPadded`. -/
@[simp, grind =] theorem delayExpandPadded_apply (F₀ : (Fin (k + 1) → α) → α) (m : ℕ)
    (u : Fin (k + 1 + m) → α) :
    delayExpandPadded F₀ m u =
      delayExpand F₀ m (fun j : Fin (k + 1) ↦ u ⟨m + j.1, by omega⟩) := rfl

/-- At `m = 0`, `delayExpandPadded F₀ 0` coincides with `F₀`. -/
theorem delayExpandPadded_zero (F₀ : (Fin (k + 1) → α) → α) (u : Fin (k + 1 + 0) → α) :
    delayExpandPadded F₀ 0 u = F₀ u := by
  simp only [delayExpandPadded_apply, delayExpand_zero, Nat.zero_add]

end DelayExpansion

/-! ### 2. Scalar equilibria, monotonicity fixed-point invariance, and solution embedding -/

section FixedPointsAndSolutions

variable {α : Type*}

/-- A point `x : α` is a **scalar fixed point** (equilibrium) of `F : (Fin n → α) → α` if
`F (fun _ ↦ x) = x`. -/
def IsScalarFixedPt {n : ℕ} (F : (Fin n → α) → α) (x : α) : Prop := F (fun _ : Fin n ↦ x) = x

/-- Definitional equality for `Dynamics.IsScalarFixedPt`. -/
theorem isScalarFixedPt_def {n : ℕ} (F : (Fin n → α) → α) (x : α) :
    IsScalarFixedPt F x = (F (fun _ : Fin n ↦ x) = x) := rfl

/-- Characterization of `Dynamics.IsScalarFixedPt`. -/
@[simp, grind =] theorem isScalarFixedPt_iff {n : ℕ} {F : (Fin n → α) → α} {x : α} :
    IsScalarFixedPt F x ↔ F (fun _ : Fin n ↦ x) = x := Iff.rfl

/-- Equivalence between `IsDelaySolution F (fun _ ↦ x)` and `IsScalarFixedPt F x`. -/
theorem isDelaySolution_const_iff_isScalarFixedPt {n : ℕ} {F : (Fin n → α) → α} {x : α} :
    IsDelaySolution F (fun _ ↦ x) ↔ IsScalarFixedPt F x := isDelaySolution_const_iff

section EquilibriumProperties

variable {k : ℕ}

private lemma fin_cons_const (x : α) :
    Fin.cons x (fun _ : Fin k ↦ x) = (fun _ : Fin (k + 1) ↦ x) := by
  ext i; cases i using Fin.cases <;> rfl

/-- Action of `delayStepMap F₀` on a constant tuple `fun _ ↦ x`. -/
theorem delayStepMap_const (F₀ : (Fin (k + 1) → α) → α) (x : α) :
    delayStepMap F₀ (fun _ : Fin (k + 1) ↦ x) = Fin.cons (F₀ (fun _ ↦ x)) (fun _ ↦ x) := by
  ext i; cases i using Fin.cases <;> simp

/-- Every scalar fixed point `x` of `F₀` makes `(x, ..., x)` a fixed point of `delayStepMap F₀`. -/
theorem delayStepMap_const_of_isScalarFixedPt {F₀ : (Fin (k + 1) → α) → α} {x : α}
    (hx : IsScalarFixedPt F₀ x) : delayStepMap F₀ (fun _ : Fin (k + 1) ↦ x) = fun _ ↦ x := by
  rw [delayStepMap_const, hx, fin_cons_const]

/-- Iterates of `delayStepMap F₀` fix `(x, ..., x)` whenever `IsScalarFixedPt F₀ x`. -/
theorem iterate_delayStepMap_const_of_isScalarFixedPt {F₀ : (Fin (k + 1) → α) → α} {x : α}
    (hx : IsScalarFixedPt F₀ x) (m : ℕ) :
    (delayStepMap F₀)^[m] (fun _ : Fin (k + 1) ↦ x) = fun _ ↦ x :=
  Function.IsFixedPt.iterate (delayStepMap_const_of_isScalarFixedPt hx) m

/-- Evaluation of `delayExpand F₀ (m + 1)` on a constant tuple `(x, ..., x)`. -/
theorem delayExpand_const_succ (F₀ : (Fin (k + 1) → α) → α) (m : ℕ) (x : α) :
    delayExpand F₀ (m + 1) (fun _ ↦ x) =
      delayExpand F₀ m (Fin.cons (F₀ (fun _ ↦ x)) (fun _ ↦ x)) := by
  rw [delayExpand_succ, delayStepMap_const]

/-- Every scalar equilibrium of `F₀` is preserved by `delayExpand F₀ m` for all `m : ℕ`. -/
theorem isScalarFixedPt_delayExpand_of_isScalarFixedPt {F₀ : (Fin (k + 1) → α) → α} {x : α}
    (hx : IsScalarFixedPt F₀ x) (m : ℕ) : IsScalarFixedPt (delayExpand F₀ m) x := by
  rw [isScalarFixedPt_iff, delayExpand_eq_comp_iterate,
    iterate_delayStepMap_const_of_isScalarFixedPt hx, hx]

/-- Scalar equilibria of `delayExpandPadded F₀ m` coincide with those of `delayExpand F₀ m`. -/
theorem isScalarFixedPt_delayExpandPadded_iff (F₀ : (Fin (k + 1) → α) → α) (m : ℕ)
    (x : α) : IsScalarFixedPt (delayExpandPadded F₀ m) x ↔ IsScalarFixedPt (delayExpand F₀ m) x :=
  Iff.rfl

/-- Telescoping identity for constant-tuple evaluations of `delayExpand` on an additive commutative
group: `F_{m+1}(x, ..., x) - F_0(x, ..., x)` equals the sum over `j ≤ m` of
`F_j(y, x, ..., x) - F_j(x, x, ..., x)` where `y = F_0(x, ..., x)`. -/
theorem delayExpand_const_sub_eq_sum [AddCommGroup α] (F₀ : (Fin (k + 1) → α) → α) (m : ℕ) (x : α) :
    delayExpand F₀ (m + 1) (fun _ ↦ x) - F₀ (fun _ ↦ x) =
      ∑ j ∈ Finset.range (m + 1),
        (delayExpand F₀ j (Fin.cons (F₀ (fun _ ↦ x)) (fun _ ↦ x)) -
          delayExpand F₀ j (fun _ ↦ x)) := by
  simp_rw [← delayExpand_const_succ]
  rw [Finset.sum_range_sub (fun j ↦ delayExpand F₀ j (fun _ ↦ x)) (m + 1), delayExpand_zero]

/-- **Equilibrium invariance under leading-argument monotonicity**: on any linear order `α`, if for
each `j ≤ m` the map `t ↦ delayExpand F₀ j (Fin.cons t (fun _ ↦ x))` is monotone nondecreasing and
`x` is a scalar fixed point of `delayExpand F₀ (m + 1)`, then `x` is a scalar fixed point of `F₀`.
-/
theorem isScalarFixedPt_of_isScalarFixedPt_delayExpand_succ [LinearOrder α]
    {F₀ : (Fin (k + 1) → α) → α} {x : α} {m : ℕ}
    (hmono : ∀ j ≤ m, Monotone (fun t ↦ delayExpand F₀ j (Fin.cons t (fun _ ↦ x))))
    (hfix : IsScalarFixedPt (delayExpand F₀ (m + 1)) x) : IsScalarFixedPt F₀ x := by
  rw [isScalarFixedPt_iff] at hfix ⊢
  set y : α := F₀ (fun _ ↦ x)
  rcases le_total x y with hxy | hyx
  · have hge : ∀ j ≤ m + 1, y ≤ delayExpand F₀ j (fun _ ↦ x) := by
      intro j; induction j with
      | zero => intro _; exact le_rfl
      | succ j ih =>
        intro hj
        calc y ≤ delayExpand F₀ j (fun _ ↦ x) := ih (Nat.le_of_succ_le hj)
          _ = delayExpand F₀ j (Fin.cons x (fun _ ↦ x)) := by rw [fin_cons_const]
          _ ≤ delayExpand F₀ j (Fin.cons y (fun _ ↦ x)) := hmono j (Nat.le_of_succ_le_succ hj) hxy
          _ = delayExpand F₀ (j + 1) (fun _ ↦ x) := (delayExpand_const_succ F₀ j x).symm
    exact le_antisymm ((hge (m + 1) le_rfl).trans_eq hfix) hxy
  · have hle : ∀ j ≤ m + 1, delayExpand F₀ j (fun _ ↦ x) ≤ y := by
      intro j; induction j with
      | zero => intro _; exact le_rfl
      | succ j ih =>
        intro hj
        calc delayExpand F₀ (j + 1) (fun _ ↦ x)
            = delayExpand F₀ j (Fin.cons y (fun _ ↦ x)) := delayExpand_const_succ F₀ j x
          _ ≤ delayExpand F₀ j (Fin.cons x (fun _ ↦ x)) := hmono j (Nat.le_of_succ_le_succ hj) hyx
          _ = delayExpand F₀ j (fun _ ↦ x) := by rw [fin_cons_const]
          _ ≤ y := ih (Nat.le_of_succ_le hj)
    exact le_antisymm hyx (hfix.symm.trans_le (hle (m + 1) le_rfl))

/-- Under leading-argument monotonicity for all `j ≤ m` at `x`, scalar fixed points of
`delayExpand F₀ (m + 1)`, `delayExpand F₀ m`, and `F₀` all coincide at `x`. -/
theorem isScalarFixedPt_delayExpand_succ_iff_of_monotone_first [LinearOrder α]
    {F₀ : (Fin (k + 1) → α) → α} {x : α} {m : ℕ}
    (hmono : ∀ j ≤ m, Monotone (fun t ↦ delayExpand F₀ j (Fin.cons t (fun _ ↦ x)))) :
    (IsScalarFixedPt (delayExpand F₀ (m + 1)) x ↔ IsScalarFixedPt F₀ x) ∧
      (IsScalarFixedPt (delayExpand F₀ (m + 1)) x ↔ IsScalarFixedPt (delayExpand F₀ m) x) := by
  have hiff₀ : IsScalarFixedPt (delayExpand F₀ (m + 1)) x ↔ IsScalarFixedPt F₀ x :=
    ⟨isScalarFixedPt_of_isScalarFixedPt_delayExpand_succ hmono,
      fun hx ↦ isScalarFixedPt_delayExpand_of_isScalarFixedPt hx (m + 1)⟩
  refine ⟨hiff₀, hiff₀.trans ⟨fun hx ↦ isScalarFixedPt_delayExpand_of_isScalarFixedPt hx m, ?_⟩⟩
  cases m with
  | zero => exact id
  | succ m' =>
    exact isScalarFixedPt_of_isScalarFixedPt_delayExpand_succ fun j hj ↦
      hmono j (Nat.le_succ_of_le hj)

/-- Action of `delayStepMap F₀` on a descending lag window `j ↦ x (n + (k - j))` of any solution
`x : ℕ → α` to $x_{n+k+1} = F_0(x_{n+k}, \dots, x_n)$. -/
theorem delayStepMap_window_of_rec {F₀ : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hsol : ∀ n : ℕ, x (n + (k + 1)) = F₀ (fun j : Fin (k + 1) ↦ x (n + (k - j.1)))) (n : ℕ) :
    delayStepMap F₀ (fun j : Fin (k + 1) ↦ x (n + (k - j.1))) =
      fun j : Fin (k + 1) ↦ x (n + 1 + (k - j.1)) := by
  ext i; cases i using Fin.cases with
  | zero => simp only [delayStepMap_zero, Fin.val_zero, Nat.sub_zero, ← hsol n]; congr 1; omega
  | succ j => simp only [delayStepMap_succ, Fin.val_castSucc, Fin.val_succ]; congr 1; omega

/-- Iterated action of `delayStepMap F₀` on a descending lag window of a solution `x : ℕ → α`. -/
theorem iterate_delayStepMap_window_of_rec {F₀ : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hsol : ∀ n : ℕ, x (n + (k + 1)) = F₀ (fun j : Fin (k + 1) ↦ x (n + (k - j.1)))) (m n : ℕ) :
    (delayStepMap F₀)^[m] (fun j : Fin (k + 1) ↦ x (n + (k - j.1))) =
      fun j : Fin (k + 1) ↦ x (n + m + (k - j.1)) := by
  induction m generalizing n with
  | zero => ext j; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, delayStepMap_window_of_rec hsol n, ih (n + 1)]
    ext j; congr 1; omega

/-- **Solution embedding for `delayExpand`**: every solution `x : ℕ → α` of the $(k + 1)$-lag
recurrence for `F₀` satisfies $x_{n+k+1+m} = F_m(x_{n+k}, \dots, x_n)$ for all `m, n : ℕ`. -/
theorem delayExpand_solution_of_rec {F₀ : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hsol : ∀ n : ℕ, x (n + (k + 1)) = F₀ (fun j : Fin (k + 1) ↦ x (n + (k - j.1)))) (m n : ℕ) :
    x (n + (k + 1 + m)) = delayExpand F₀ m (fun j : Fin (k + 1) ↦ x (n + (k - j.1))) := by
  rw [delayExpand_eq_comp_iterate, iterate_delayStepMap_window_of_rec hsol m n, ← hsol (n + m)]
  congr 1; omega

/-- **Solution embedding for `delayExpandPadded`**: every solution `x : ℕ → α` of the $(k + 1)$-lag
recurrence for `F₀` is also a solution of the $(k + 1 + m)$-lag recurrence for
`delayExpandPadded F₀ m`. -/
theorem delayExpandPadded_solution_of_rec {F₀ : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hsol : ∀ n : ℕ, x (n + (k + 1)) = F₀ (fun j : Fin (k + 1) ↦ x (n + (k - j.1)))) (m n : ℕ) :
    x (n + (k + 1 + m)) =
      delayExpandPadded F₀ m (fun j : Fin (k + 1 + m) ↦ x (n + (k + m - j.1))) := by
  rw [delayExpandPadded_apply, delayExpand_solution_of_rec hsol m n]
  congr 1; ext j; dsimp only; congr 1; omega

end EquilibriumProperties

end FixedPointsAndSolutions

/-! ### 3. Linear delay operator, companion matrices, and characteristic polynomial factorization -/

section LinearDelayExpansion

/-- Linear $(k + 1)$-lag operator $u \mapsto \sum_{j=0}^k a_j u_j$ over a semiring `R`. -/
def linearDelayOp {R : Type*} [Semiring R] {k : ℕ} (a u : Fin (k + 1) → R) : R :=
  ∑ j : Fin (k + 1), a j * u j

/-- Definitional unfolding of `Dynamics.linearDelayOp`. -/
theorem linearDelayOp_def {R : Type*} [Semiring R] {k : ℕ} (a u : Fin (k + 1) → R) :
    linearDelayOp a u = ∑ j : Fin (k + 1), a j * u j := rfl

/-- Evaluation formula for `Dynamics.linearDelayOp`. -/
@[simp, grind =] theorem linearDelayOp_apply {R : Type*} [Semiring R] {k : ℕ}
    (a u : Fin (k + 1) → R) : linearDelayOp a u = ∑ j : Fin (k + 1), a j * u j := rfl

/-- Identification of `linearDelayOp a u` with `a ⬝ᵥ u`. -/
theorem linearDelayOp_eq_dotProduct {R : Type*} [Semiring R] {k : ℕ} (a u : Fin (k + 1) → R) :
    linearDelayOp a u = a ⬝ᵥ u := rfl

/-- `linearDelayOp a 0 = 0`. -/
theorem linearDelayOp_zero_right {R : Type*} [Semiring R] {k : ℕ} (a : Fin (k + 1) → R) :
    linearDelayOp a 0 = 0 := by simp

/-- Top-row / unit-subdiagonal **delay companion matrix** associated to `a : Fin n → R`, with row
`0` equal to `a`, unit subdiagonal `j.val + 1 = i.val`, and `0` elsewhere. -/
def delayCompanion {R : Type*} [Zero R] [One R] {n : ℕ} (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val = 0 then a j else if j.val + 1 = i.val then 1 else 0

/-- Definitional equality for `Dynamics.delayCompanion`. -/
theorem delayCompanion_def {R : Type*} [Zero R] [One R] {n : ℕ} (a : Fin n → R) :
    delayCompanion a =
      Matrix.of fun i j ↦ if i.val = 0 then a j else if j.val + 1 = i.val then 1 else 0 := rfl

/-- Entry formula for `Dynamics.delayCompanion`. -/
theorem delayCompanion_apply {R : Type*} [Zero R] [One R] {n : ℕ} (a : Fin n → R) (i j : Fin n) :
    delayCompanion a i j = if i.val = 0 then a j else if j.val + 1 = i.val then 1 else 0 := rfl

/-- Row `0` of `delayCompanion a` on `Fin (k + 1)` equals `a`. -/
@[simp, grind =] theorem delayCompanion_zero {R : Type*} [Zero R] [One R] {k : ℕ}
    (a : Fin (k + 1) → R) (j : Fin (k + 1)) : delayCompanion a 0 j = a j := rfl

/-- Row `i.succ` of `delayCompanion a` on `Fin (k + 1)` is the unit vector at `i.castSucc`. -/
@[simp, grind =] theorem delayCompanion_succ {R : Type*} [Zero R] [One R] {k : ℕ}
    (a : Fin (k + 1) → R) (i : Fin k) (j : Fin (k + 1)) :
    delayCompanion a i.succ j = if j = i.castSucc then 1 else 0 := by
  simp only [delayCompanion_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.ext_iff,
    Fin.val_castSucc]
  by_cases h : j.val = i.val <;> simp [h]

/-- Subdiagonal entry `delayCompanion a i.succ i.castSucc = 1`. -/
theorem delayCompanion_succ_castSucc {R : Type*} [Zero R] [One R] {k : ℕ} (a : Fin (k + 1) → R)
    (i : Fin k) : delayCompanion a i.succ i.castSucc = 1 := by simp

/-- Over any semiring `R`, multiplying `delayCompanion a` by `u` coincides with
`delayStepMap (linearDelayOp a) u`. -/
theorem delayCompanion_mulVec {R : Type*} [Semiring R] {k : ℕ} (a u : Fin (k + 1) → R) :
    delayCompanion a *ᵥ u = delayStepMap (linearDelayOp a) u := by
  ext i; cases i using Fin.cases <;> simp [Matrix.mulVec, dotProduct]

/-- Iterating `delayStepMap (linearDelayOp a)` $m$ times equals multiplying by
`(delayCompanion a) ^ m`. -/
theorem iterate_delayStepMap_linearDelayOp {R : Type*} [Semiring R] {k : ℕ} (a : Fin (k + 1) → R)
    (m : ℕ) (u : Fin (k + 1) → R) :
    (delayStepMap (linearDelayOp a))^[m] u = ((delayCompanion a) ^ m) *ᵥ u := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ← delayCompanion_mulVec, ih, Matrix.mulVec_mulVec, ← pow_succ]

/-- Action of `(delayCompanion a)ᵀ` at a non-last index `p.castSucc`. -/
theorem transpose_delayCompanion_mulVec_castSucc {R : Type*} [Semiring R] {k : ℕ}
    (a v : Fin (k + 1) → R) (p : Fin k) :
    ((delayCompanion a)ᵀ *ᵥ v) p.castSucc = a p.castSucc * v 0 + v p.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply, delayCompanion_zero, delayCompanion_succ]
  have hsum :
      (∑ i : Fin k, (if p.castSucc = i.castSucc then (1 : R) else 0) * v i.succ) = v p.succ := by
    rw [Fintype.sum_eq_single p]; · simp
    intro i hi; simp [show p.castSucc ≠ i.castSucc from fun h ↦ hi (Fin.castSucc_inj.mp h).symm]
  rw [hsum]

/-- Action of `(delayCompanion a)ᵀ` at the last index `Fin.last k`. -/
theorem transpose_delayCompanion_mulVec_last {R : Type*} [Semiring R] {k : ℕ}
    (a v : Fin (k + 1) → R) :
    ((delayCompanion a)ᵀ *ᵥ v) (Fin.last k) = a (Fin.last k) * v 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply, delayCompanion_zero, delayCompanion_succ]
  have hsum : (∑ i : Fin k, (if Fin.last k = i.castSucc then (1 : R) else 0) * v i.succ) = 0 :=
    Fintype.sum_eq_zero _ fun i ↦ by
      have hne : Fin.last k ≠ i.castSucc := fun h ↦
        i.isLt.ne' (by simpa [Fin.val_last] using congrArg Fin.val h)
      simp [hne]
  rw [hsum, add_zero]

/-- Expanded linear coefficient sequence $V_m = (J_0^\top)^m V_0$ for `a : Fin (k + 1) → R`. -/
def delayExpandCoeffs {R : Type*} [Semiring R] {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    Fin (k + 1) → R := ((delayCompanion a)ᵀ ^ m) *ᵥ a

/-- Definitional equality for `Dynamics.delayExpandCoeffs`. -/
theorem delayExpandCoeffs_def {R : Type*} [Semiring R] {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    delayExpandCoeffs a m = ((delayCompanion a)ᵀ ^ m) *ᵥ a := rfl

/-- At `m = 0`, `delayExpandCoeffs a 0 = a`. -/
@[simp, grind =] theorem delayExpandCoeffs_zero {R : Type*} [Semiring R] {k : ℕ}
    (a : Fin (k + 1) → R) : delayExpandCoeffs a 0 = a := by simp [delayExpandCoeffs_def]

/-- Matrix-vector step recurrence `delayExpandCoeffs a (m + 1) =
(delayCompanion a)ᵀ *ᵥ delayExpandCoeffs a m`. -/
theorem delayExpandCoeffs_succ {R : Type*} [Semiring R] {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    delayExpandCoeffs a (m + 1) = (delayCompanion a)ᵀ *ᵥ delayExpandCoeffs a m := by
  rw [delayExpandCoeffs_def, delayExpandCoeffs_def, pow_succ', Matrix.mulVec_mulVec]

/-- Coordinate recurrence for `delayExpandCoeffs` on indices `p.castSucc` (`0 ≤ p < k`):
`b_{m+1, p} = a_p * b_{m, 0} + b_{m, p+1}`. -/
@[simp] theorem delayExpandCoeffs_succ_castSucc {R : Type*} [Semiring R] {k : ℕ}
    (a : Fin (k + 1) → R) (m : ℕ) (p : Fin k) :
    delayExpandCoeffs a (m + 1) p.castSucc =
      a p.castSucc * delayExpandCoeffs a m 0 + delayExpandCoeffs a m p.succ := by
  rw [delayExpandCoeffs_succ, transpose_delayCompanion_mulVec_castSucc]

/-- Coordinate recurrence for `delayExpandCoeffs` at `Fin.last k`: `b_{m+1, k} = a_k * b_{m, 0}`.
-/
@[simp] theorem delayExpandCoeffs_succ_last {R : Type*} [Semiring R] {k : ℕ}
    (a : Fin (k + 1) → R) (m : ℕ) :
    delayExpandCoeffs a (m + 1) (Fin.last k) = a (Fin.last k) * delayExpandCoeffs a m 0 := by
  rw [delayExpandCoeffs_succ, transpose_delayCompanion_mulVec_last]

/-- Over any commutative semiring `R`, the $m$-th delay expansion of `linearDelayOp a` is the
linear delay operator with coefficient vector `delayExpandCoeffs a m`. -/
theorem delayExpand_linearDelayOp {R : Type*} [CommSemiring R] {k : ℕ} (a : Fin (k + 1) → R)
    (m : ℕ) : delayExpand (linearDelayOp a) m = linearDelayOp (delayExpandCoeffs a m) := by
  funext u
  rw [delayExpand_eq_comp_iterate, iterate_delayStepMap_linearDelayOp,
    linearDelayOp_eq_dotProduct, linearDelayOp_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_pow, ← delayExpandCoeffs_def]

/-- Padded $(k + 1 + m) \times (k + 1 + m)$ companion matrix $J_m$ whose top row has `m` leading
zeros followed by `b : Fin (k + 1) → R`, and `1` along the subdiagonal. -/
def delayExpandCompanion {R : Type*} [Zero R] [One R] {k : ℕ} (b : Fin (k + 1) → R) (m : ℕ) :
    Matrix (Fin (k + 1 + m)) (Fin (k + 1 + m)) R :=
  delayCompanion (fun idx : Fin (k + 1 + m) ↦
    if h : m ≤ idx.1 then b ⟨idx.1 - m, by omega⟩ else 0)

/-- Definitional equality for `Dynamics.delayExpandCompanion`. -/
theorem delayExpandCompanion_def {R : Type*} [Zero R] [One R] {k : ℕ} (b : Fin (k + 1) → R)
    (m : ℕ) :
    delayExpandCompanion b m =
      delayCompanion (fun idx : Fin (k + 1 + m) ↦
        if h : m ≤ idx.1 then b ⟨idx.1 - m, by omega⟩ else 0) := rfl

section CharPoly

variable {R : Type*} [CommRing R]

private lemma coeff_finset_sum_eq {ι : Type*} (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

/-- Characteristic polynomial $p_m(\lambda) = \lambda^{k+1+m} - \sum_{j=0}^k b_{m,j}
\lambda^{k-j}$ of the $m$-th linear delay expansion. -/
noncomputable def delayCharPoly {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) : R[X] :=
  X ^ (k + 1 + m) - ∑ j : Fin (k + 1), C (delayExpandCoeffs a m j) * X ^ (k - j.1)

/-- Definitional equality for `Dynamics.delayCharPoly`. -/
theorem delayCharPoly_def {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    delayCharPoly a m =
      X ^ (k + 1 + m) - ∑ j : Fin (k + 1), C (delayExpandCoeffs a m j) * X ^ (k - j.1) := rfl

/-- Auxiliary quotient polynomial $q_m(\lambda) = \lambda^m + \sum_{i=0}^{m-1} b_{i,0}
\lambda^{m-1-i}$ introduced by the $m$-step linear delay expansion. -/
noncomputable def delayAuxPoly {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) : R[X] :=
  X ^ m + ∑ i : Fin m, C (delayExpandCoeffs a i.1 0) * X ^ (m - 1 - i.1)

/-- Definitional equality for `Dynamics.delayAuxPoly`. -/
theorem delayAuxPoly_def {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    delayAuxPoly a m = X ^ m + ∑ i : Fin m, C (delayExpandCoeffs a i.1 0) * X ^ (m - 1 - i.1) := rfl

/-- Base case `delayAuxPoly a 0 = 1`. -/
@[simp, grind =] theorem delayAuxPoly_zero {k : ℕ} (a : Fin (k + 1) → R) : delayAuxPoly a 0 = 1 :=
  by simp [delayAuxPoly_def]

/-- Step recurrence `delayAuxPoly a (m + 1) = X * delayAuxPoly a m + C (delayExpandCoeffs a m 0)`.
-/
theorem delayAuxPoly_succ {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    delayAuxPoly a (m + 1) = X * delayAuxPoly a m + C (delayExpandCoeffs a m 0) := by
  rw [delayAuxPoly_def, delayAuxPoly_def]
  simp only [Nat.add_sub_cancel]
  rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one, mul_add,
    Finset.mul_sum, ← pow_succ']
  have hsum :
      (∑ i : Fin m, C (delayExpandCoeffs a i.castSucc.1 0) * X ^ (m - i.castSucc.1)) =
        ∑ i : Fin m, X * (C (delayExpandCoeffs a i.1 0) * X ^ (m - 1 - i.1)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hexp : m - i.1 = (m - 1 - i.1) + 1 := by omega
      simp only [Fin.val_castSucc, hexp, pow_succ]; ring
  rw [hsum, add_assoc]

/-- First auxiliary polynomial `q₁(X) = X + C (a 0)`. -/
theorem delayAuxPoly_one {k : ℕ} (a : Fin (k + 1) → R) : delayAuxPoly a 1 = X + C (a 0) := by
  rw [delayAuxPoly_succ, delayAuxPoly_zero, mul_one, delayExpandCoeffs_zero]

/-- Second auxiliary polynomial `q₂(X) = X ^ 2 + C (a 0) * X + C (delayExpandCoeffs a 1 0)`. -/
theorem delayAuxPoly_two {k : ℕ} (a : Fin (k + 1) → R) :
    delayAuxPoly a 2 = X ^ 2 + C (a 0) * X + C (delayExpandCoeffs a 1 0) := by
  rw [delayAuxPoly_succ, delayAuxPoly_one]; ring

private lemma submatrix_revPerm_kostantCompanion_neg {n : ℕ} (c : Fin n → R) :
    (Matrix.kostantCompanion (-c)).submatrix Fin.revPerm Fin.revPerm = delayCompanion c := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.revPerm_apply, Matrix.kostantCompanion_apply,
    delayCompanion_apply, Fin.val_rev, Pi.neg_apply, Fin.rev_rev, neg_neg]
  split_ifs <;> first | rfl | omega

/-- Over any commutative ring `R`, `(delayCompanion c).charpoly =
X ^ n - ∑ j : Fin n, C (c j) * X ^ (n - 1 - j.1)`. -/
theorem charpoly_delayCompanion_general {n : ℕ} (c : Fin n → R) :
    (delayCompanion c).charpoly = X ^ n - ∑ j : Fin n, C (c j) * X ^ (n - 1 - j.1) := by
  have hreindex : (delayCompanion c).charpoly = (Matrix.kostantCompanion (-c)).charpoly := by
    rw [← submatrix_revPerm_kostantCompanion_neg c]
    simpa [Matrix.reindex_apply] using
      Matrix.charpoly_reindex Fin.revPerm.symm (Matrix.kostantCompanion (-c))
  rw [hreindex, Matrix.charpoly_kostantCompanion]
  have hsum :
      (∑ j : Fin n, C ((-c) (Fin.rev j)) * X ^ j.val) =
        -∑ j : Fin n, C (c j) * X ^ (n - 1 - j.val) := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : n - (j.val + 1) = n - 1 - j.val := by omega
    simp [Pi.neg_apply, Fin.val_rev, hexp]
  rw [hsum, sub_eq_add_neg]

/-- Characteristic polynomial `(delayCompanion a).charpoly = delayCharPoly a 0`. -/
theorem charpoly_delayCompanion {k : ℕ} (a : Fin (k + 1) → R) :
    (delayCompanion a).charpoly = delayCharPoly a 0 := by
  rw [charpoly_delayCompanion_general, delayCharPoly_def, delayExpandCoeffs_zero]; rfl

/-- Characteristic polynomial of `delayExpandCompanion b m` for any `b : Fin (k + 1) → R`. -/
theorem charpoly_delayExpandCompanion_of_coeffs {k : ℕ} (b : Fin (k + 1) → R) (m : ℕ) :
    (delayExpandCompanion b m).charpoly =
      X ^ (k + 1 + m) - ∑ j : Fin (k + 1), C (b j) * X ^ (k - j.1) := by
  rw [delayExpandCompanion_def, charpoly_delayCompanion_general]; congr 1
  let e : Fin m ⊕ Fin (k + 1) ≃ Fin (k + 1 + m) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm m (k + 1)))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hleft :
      (∑ i : Fin m,
        C (if h : m ≤ (e (Sum.inl i)).1 then b ⟨(e (Sum.inl i)).1 - m, by omega⟩ else 0) *
          X ^ (k + 1 + m - 1 - (e (Sum.inl i)).1)) = 0 :=
    Fintype.sum_eq_zero _ fun i ↦ by
      have hlt : ¬ m ≤ (e (Sum.inl i)).1 := by
        have hv : (e (Sum.inl i)).1 = i.1 := by simp [e]
        rw [hv]; exact Nat.not_le_of_lt i.isLt
      simp [hlt]
  have hright :
      (∑ j : Fin (k + 1),
        C (if h : m ≤ (e (Sum.inr j)).1 then b ⟨(e (Sum.inr j)).1 - m, by omega⟩ else 0) *
          X ^ (k + 1 + m - 1 - (e (Sum.inr j)).1)) =
        ∑ j : Fin (k + 1), C (b j) * X ^ (k - j.1) :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hval : (e (Sum.inr j)).1 = m + j.1 := by
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
          Fin.val_natAdd]
      have hge : m ≤ (e (Sum.inr j)).1 := by rw [hval]; exact Nat.le_add_right m j.1
      have hidx : (⟨(e (Sum.inr j)).1 - m, by omega⟩ : Fin (k + 1)) = j := by ext; simp [hval]
      simp only [hge, ↓reduceDIte, hidx]; congr 2; omega
  rw [hleft, zero_add, hright]

/-- Characteristic polynomial `(delayExpandCompanion (delayExpandCoeffs a m) m).charpoly =
delayCharPoly a m`. -/
theorem charpoly_delayExpandCompanion {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    (delayExpandCompanion (delayExpandCoeffs a m) m).charpoly = delayCharPoly a m := by
  rw [charpoly_delayExpandCompanion_of_coeffs, delayCharPoly_def]

/-- Polynomial step identity `p_{m+1}(X) = X * p_m(X) + b_{m,0} * p_0(X)`. -/
theorem delayCharPoly_succ {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    delayCharPoly a (m + 1) =
      X * delayCharPoly a m + C (delayExpandCoeffs a m 0) * delayCharPoly a 0 := by
  set b := delayExpandCoeffs a m
  have hX :
      X * delayCharPoly a m =
        X ^ (k + 1 + (m + 1)) - C (b 0) * X ^ (k + 1) -
          ∑ p : Fin k, C (b p.succ) * X ^ (k - p.1) := by
    rw [delayCharPoly_def, mul_sub, Finset.mul_sum, Fin.sum_univ_succ, ← pow_succ',
      Nat.add_assoc (k + 1) m 1]
    have h0 : X * (C (b 0) * X ^ (k - (0 : Fin (k + 1)).1)) = C (b 0) * X ^ (k + 1) := by
      simp only [Fin.val_zero, Nat.sub_zero]; ring
    have htail :
        (∑ p : Fin k, X * (C (b p.succ) * X ^ (k - p.succ.1))) =
          ∑ p : Fin k, C (b p.succ) * X ^ (k - p.1) :=
      Finset.sum_congr rfl fun p _ ↦ by
        have hexp : k - p.1 = (k - (p.1 + 1)) + 1 := by omega
        simp only [Fin.val_succ, hexp, pow_succ]; ring
    rw [h0, htail, sub_sub]
  have h0 :
      C (b 0) * delayCharPoly a 0 =
        C (b 0) * X ^ (k + 1) -
          ((∑ p : Fin k, C (a p.castSucc * b 0) * X ^ (k - p.1)) +
            C (a (Fin.last k) * b 0)) := by
    change C (b 0) *
        (X ^ (k + 1) - ∑ j : Fin (k + 1), C (delayExpandCoeffs a 0 j) * X ^ (k - j.1)) = _
    rw [delayExpandCoeffs_zero, mul_sub, Finset.mul_sum, Fin.sum_univ_castSucc, Fin.val_last,
      Nat.sub_self, pow_zero, mul_one]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.val_castSucc, ← mul_assoc, ← C_mul, mul_comm (b 0)]
    · rw [← C_mul, mul_comm (b 0)]
  have hnext :
      delayCharPoly a (m + 1) =
        X ^ (k + 1 + (m + 1)) -
          ((∑ p : Fin k, C (a p.castSucc * b 0 + b p.succ) * X ^ (k - p.1)) +
            C (a (Fin.last k) * b 0)) := by
    rw [delayCharPoly_def, Fin.sum_univ_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one,
      delayExpandCoeffs_succ_last]
    congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [delayExpandCoeffs_succ_castSucc, Fin.val_castSucc]
  have hcomb :
      (∑ p : Fin k, C (a p.castSucc * b 0 + b p.succ) * X ^ (k - p.1)) =
        (∑ p : Fin k, C (a p.castSucc * b 0) * X ^ (k - p.1)) +
          ∑ p : Fin k, C (b p.succ) * X ^ (k - p.1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_add, add_mul]
  rw [hX, h0, hnext, hcomb]; ring

/-- **Characteristic polynomial factorization (`delayCharPoly_eq_mul`)**: over any commutative ring
`R`, `delayCharPoly a m = delayCharPoly a 0 * delayAuxPoly a m` for all `m : ℕ`. -/
theorem delayCharPoly_eq_mul {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    delayCharPoly a m = delayCharPoly a 0 * delayAuxPoly a m := by
  induction m with
  | zero => rw [delayAuxPoly_zero, mul_one]
  | succ m ih =>
    rw [delayAuxPoly_succ, mul_add, ← mul_left_comm, ← ih, mul_comm (delayCharPoly a 0),
      ← delayCharPoly_succ]

/-- Companion-matrix characteristic polynomial factorization:
`(delayExpandCompanion (delayExpandCoeffs a m) m).charpoly =
(delayCompanion a).charpoly * delayAuxPoly a m`. -/
theorem charpoly_delayExpandCompanion_eq_mul {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    (delayExpandCompanion (delayExpandCoeffs a m) m).charpoly =
      (delayCompanion a).charpoly * delayAuxPoly a m := by
  rw [charpoly_delayExpandCompanion, charpoly_delayCompanion, delayCharPoly_eq_mul]

/-! ### 4. Coefficients of `delayCharPoly`, `Polynomial.l1Norm`, and Schur criterion -/

private lemma coeff_delayCharPoly_lower_sum_eq_zero {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ)
    {n : ℕ} (hn : k < n) :
    (∑ j : Fin (k + 1), (C (delayExpandCoeffs a m j) * X ^ (k - j.1)).coeff n) = 0 :=
  Fintype.sum_eq_zero _ fun j ↦ by rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> [omega; simp]

/-- Leading coefficient of `delayCharPoly a m` at degree `k + 1 + m` equals `1`. -/
@[simp] theorem coeff_delayCharPoly_top {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    (delayCharPoly a m).coeff (k + 1 + m) = 1 := by
  rw [delayCharPoly_def, coeff_sub, coeff_X_pow_self, coeff_finset_sum_eq,
    coeff_delayCharPoly_lower_sum_eq_zero a m (by omega), sub_zero]

/-- Coefficients of `delayCharPoly a m` strictly above `k + 1 + m` vanish. -/
theorem coeff_delayCharPoly_of_gt {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) {n : ℕ}
    (hn : k + 1 + m < n) : (delayCharPoly a m).coeff n = 0 := by
  rw [delayCharPoly_def, coeff_sub, coeff_X_pow, coeff_finset_sum_eq,
    coeff_delayCharPoly_lower_sum_eq_zero a m (by omega), sub_zero]
  split_ifs <;> [omega; rfl]

/-- Gap coefficients of `delayCharPoly a m` in `k + 1 ≤ n < k + 1 + m` vanish. -/
theorem coeff_delayCharPoly_mid {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) {n : ℕ}
    (hlo : k + 1 ≤ n) (hhi : n < k + 1 + m) : (delayCharPoly a m).coeff n = 0 := by
  rw [delayCharPoly_def, coeff_sub, coeff_X_pow, coeff_finset_sum_eq,
    coeff_delayCharPoly_lower_sum_eq_zero a m (by omega), sub_zero]
  split_ifs <;> [omega; rfl]

/-- Low-degree coefficients of `delayCharPoly a m` for `n < k + 1`:
`(delayCharPoly a m).coeff n = -delayExpandCoeffs a m ⟨k - n, _⟩`. -/
theorem coeff_delayCharPoly_lt {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) {n : ℕ} (hn : n < k + 1) :
    (delayCharPoly a m).coeff n = -delayExpandCoeffs a m ⟨k - n, by omega⟩ := by
  rw [delayCharPoly_def, coeff_sub, coeff_X_pow, coeff_finset_sum_eq]
  have h1 : (if n = k + 1 + m then (1 : R) else 0) = 0 := by split_ifs <;> [omega; rfl]
  rw [h1, zero_sub]; congr 1
  rw [Fintype.sum_eq_single (⟨k - n, by omega⟩ : Fin (k + 1))]
  · rw [coeff_C_mul, coeff_X_pow]; dsimp only; split_ifs <;> [simp; omega]
  · intro j hj; rw [coeff_C_mul, coeff_X_pow]
    split_ifs with heq
    · exfalso; apply hj; ext; dsimp only; omega
    · simp

/-- Degree bound `(delayCharPoly a m).natDegree ≤ k + 1 + m`. -/
theorem natDegree_delayCharPoly_le {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    (delayCharPoly a m).natDegree ≤ k + 1 + m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ coeff_delayCharPoly_of_gt a m hn

/-- Over a nontrivial commutative ring, `delayCharPoly a m` has exact degree `k + 1 + m`. -/
theorem natDegree_delayCharPoly [Nontrivial R] {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    (delayCharPoly a m).natDegree = k + 1 + m :=
  le_antisymm (natDegree_delayCharPoly_le a m)
    (le_natDegree_of_ne_zero (by rw [coeff_delayCharPoly_top]; exact one_ne_zero))

/-- Over any commutative ring `R`, `delayCharPoly a m` is monic. -/
theorem monic_delayCharPoly {k : ℕ} (a : Fin (k + 1) → R) (m : ℕ) :
    (delayCharPoly a m).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, natDegree_delayCharPoly, coeff_delayCharPoly_top]

end CharPoly

end LinearDelayExpansion

section SchurCriterion

/-- Exact identity `(delayCharPoly a m).l1Norm = 1 + l1Norm (delayExpandCoeffs a m)`. -/
@[simp] theorem l1Norm_delayCharPoly {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) :
    (delayCharPoly a m).l1Norm = 1 + l1Norm (delayExpandCoeffs a m) := by
  rw [Polynomial.l1Norm_eq_sum_range, natDegree_delayCharPoly]
  simp only [Real.norm_eq_abs]
  rw [Finset.sum_range_succ, coeff_delayCharPoly_top, abs_one,
    Finset.sum_range_add _ (k + 1) m]
  have hmid : (∑ i ∈ Finset.range m, |(delayCharPoly a m).coeff (k + 1 + i)|) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi_lt : i < m := Finset.mem_range.mp hi
      rw [coeff_delayCharPoly_mid a m (Nat.le_add_right _ _) (by omega), abs_zero]
  have hlow :
      (∑ n ∈ Finset.range (k + 1), |(delayCharPoly a m).coeff n|) =
        l1Norm (delayExpandCoeffs a m) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hrev :
        (∑ i : Fin (k + 1), |(delayCharPoly a m).coeff i.1|) =
          ∑ i : Fin (k + 1), |delayExpandCoeffs a m (Fin.rev i)| :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [coeff_delayCharPoly_lt a m i.isLt, abs_neg]
        have hidx : (⟨k - i.1, by omega⟩ : Fin (k + 1)) = Fin.rev i := by ext; simp [Fin.val_rev]
        rw [hidx]
    rw [hrev, l1Norm_def, ← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hmid, add_zero, hlow, add_comm]

/-- Equivalence `(delayCharPoly a m).l1Norm < 2 ↔ l1Norm (delayExpandCoeffs a m) < 1`. -/
theorem l1Norm_delayCharPoly_lt_two_iff {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) :
    (delayCharPoly a m).l1Norm < 2 ↔ l1Norm (delayExpandCoeffs a m) < 1 := by
  rw [l1Norm_delayCharPoly]; constructor <;> intro h <;> linarith

/-- **Triangle-inequality open unit-disk root bound**: if `d i < n` for all `i ∈ s` and
`∑ i ∈ s, |c i| < 1`, then `X ^ n - ∑ i ∈ s, C (c i) * X ^ (d i)` has all complex roots strictly
inside the open unit disk. -/
theorem hasRootsInUnitDisk_X_pow_sub_of_sum_abs_lt_one {ι : Type*} (s : Finset ι) (n : ℕ)
    (c : ι → ℝ) (d : ι → ℕ) (hd : ∀ i ∈ s, d i < n) (hsum : ∑ i ∈ s, |c i| < 1) :
    (X ^ n - ∑ i ∈ s, C (c i) * X ^ (d i)).HasRootsInUnitDisk := by
  rw [Polynomial.hasRootsInUnitDisk_iff]
  intro z hz
  simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, Complex.coe_algebraMap,
    sub_eq_zero] at hz
  by_contra hge; push Not at hge
  have hzn_pos : 0 < ‖z‖ ^ n := pow_pos (zero_lt_one.trans_le hge) n
  have hnorm_eq : ‖z‖ ^ n = ‖∑ i ∈ s, (c i : ℂ) * z ^ (d i)‖ := by rw [← norm_pow, hz]
  have hle : ‖∑ i ∈ s, (c i : ℂ) * z ^ (d i)‖ ≤ (∑ i ∈ s, |c i|) * ‖z‖ ^ n := by
    calc ‖∑ i ∈ s, (c i : ℂ) * z ^ (d i)‖
        ≤ ∑ i ∈ s, ‖(c i : ℂ) * z ^ (d i)‖ := norm_sum_le s _
      _ = ∑ i ∈ s, |c i| * ‖z‖ ^ (d i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      _ ≤ ∑ i ∈ s, |c i| * ‖z‖ ^ n := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge (hd i hi).le) (abs_nonneg _)
      _ = (∑ i ∈ s, |c i|) * ‖z‖ ^ n := (Finset.sum_mul s _ _).symm
  exact lt_irrefl (‖z‖ ^ n)
    ((hnorm_eq.trans_le hle).trans_lt ((mul_lt_mul_of_pos_right hsum hzn_pos).trans_eq (one_mul _)))

/-- If `l1Norm (delayExpandCoeffs a m) < 1`, then `(delayCharPoly a m).HasRootsInUnitDisk`. -/
theorem hasRootsInUnitDisk_delayCharPoly_of_l1Norm_lt_one {k : ℕ} {a : Fin (k + 1) → ℝ} {m : ℕ}
    (hl1 : l1Norm (delayExpandCoeffs a m) < 1) : (delayCharPoly a m).HasRootsInUnitDisk := by
  rw [delayCharPoly_def]
  exact hasRootsInUnitDisk_X_pow_sub_of_sum_abs_lt_one Finset.univ (k + 1 + m)
    (delayExpandCoeffs a m) (fun j ↦ k - j.1) (fun _ _ ↦ by omega) (by simpa [l1Norm_def] using hl1)

/-- If `(delayCharPoly a m).l1Norm < 2`, then `(delayCharPoly a m).HasRootsInUnitDisk`. -/
theorem hasRootsInUnitDisk_delayCharPoly_of_poly_l1Norm_lt_two {k : ℕ} {a : Fin (k + 1) → ℝ}
    {m : ℕ} (hp : (delayCharPoly a m).l1Norm < 2) : (delayCharPoly a m).HasRootsInUnitDisk :=
  hasRootsInUnitDisk_delayCharPoly_of_l1Norm_lt_one
    ((l1Norm_delayCharPoly_lt_two_iff a m).mp hp)

/-- Closed unit-disk root bound: if `l1Norm (delayExpandCoeffs a m) ≤ 1`, then `delayCharPoly a m`
has all complex roots inside `‖z‖ ≤ 1`. -/
theorem hasRootsInClosedUnitDisk_delayCharPoly_of_l1Norm_le_one {k : ℕ} {a : Fin (k + 1) → ℝ}
    {m : ℕ} (hl1 : l1Norm (delayExpandCoeffs a m) ≤ 1) :
    (delayCharPoly a m).HasRootsInClosedUnitDisk := by
  set b : Fin (k + 1) → ℝ := delayExpandCoeffs a m
  rw [Polynomial.hasRootsInClosedUnitDisk_iff]
  intro z hz
  rw [delayCharPoly_def] at hz
  simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, Complex.coe_algebraMap,
    sub_eq_zero] at hz
  by_contra hgt; push Not at hgt
  have hnorm_eq : ‖z‖ ^ (k + 1 + m) = ‖∑ j : Fin (k + 1), Complex.ofReal (b j) * z ^ (k - j.1)‖ :=
    by rw [← norm_pow, hz]
  have hle :
      ‖∑ j : Fin (k + 1), Complex.ofReal (b j) * z ^ (k - j.1)‖ ≤ l1Norm b * ‖z‖ ^ k := by
    calc ‖∑ j : Fin (k + 1), Complex.ofReal (b j) * z ^ (k - j.1)‖
        ≤ ∑ j : Fin (k + 1), ‖Complex.ofReal (b j) * z ^ (k - j.1)‖ := norm_sum_le _ _
      _ = ∑ j : Fin (k + 1), |b j| * ‖z‖ ^ (k - j.1) := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      _ ≤ ∑ j : Fin (k + 1), |b j| * ‖z‖ ^ k := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hgt.le (Nat.sub_le k j.1)) (abs_nonneg _)
      _ = l1Norm b * ‖z‖ ^ k := by rw [l1Norm_def, Finset.sum_mul]
  have hzk_nn : 0 ≤ ‖z‖ ^ k := pow_nonneg (zero_lt_one.trans hgt).le k
  have hpow_lt : ‖z‖ ^ k < ‖z‖ ^ (k + 1 + m) := pow_lt_pow_right₀ hgt (by omega)
  exact lt_irrefl (‖z‖ ^ (k + 1 + m))
    ((hnorm_eq.trans_le hle).trans_lt
      (((mul_le_mul_of_nonneg_right hl1 hzk_nn).trans_eq (one_mul _)).trans_lt hpow_lt))

/-- If `delayCompanion a` is Schur stable, then `delayExpandCoeffs a m → 0` as `m → ∞`. -/
theorem tendsto_delayExpandCoeffs_zero_of_isSchurStable {k : ℕ} {a : Fin (k + 1) → ℝ}
    (hA : (delayCompanion a).IsSchurStable) : Tendsto (delayExpandCoeffs a) atTop (𝓝 0) := by
  have hT : Tendsto (fun m : ℕ ↦ (delayCompanion a)ᵀ ^ m) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hA.transpose
  have hcont : Continuous (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ↦ M *ᵥ a) :=
    continuous_pi fun i ↦ by
      have hentry (j : Fin (k + 1)) :
          Continuous fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ↦ M i j :=
        (continuous_apply j).comp (continuous_apply i)
      change Continuous fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ↦
        ∑ j : Fin (k + 1), M i j * a j
      exact continuous_finsetSum Finset.univ fun j _ ↦ (hentry j).mul continuous_const
  have hlim := (hcont.tendsto 0).comp hT
  rwa [Matrix.zero_mulVec] at hlim

/-- If `delayCompanion a` is Schur stable, then `l1Norm (delayExpandCoeffs a m) → 0` as `m → ∞`. -/
theorem tendsto_l1Norm_delayExpandCoeffs_zero_of_isSchurStable {k : ℕ} {a : Fin (k + 1) → ℝ}
    (hA : (delayCompanion a).IsSchurStable) :
    Tendsto (fun m : ℕ ↦ l1Norm (delayExpandCoeffs a m)) atTop (𝓝 0) := by
  have hlim := (continuous_l1Norm.tendsto (0 : Fin (k + 1) → ℝ)).comp
    (tendsto_delayExpandCoeffs_zero_of_isSchurStable hA)
  rwa [l1Norm_zero] at hlim

/-- Schur stability of `delayExpandCompanion (delayExpandCoeffs a m) m` implies Schur stability of
`delayCompanion a`. -/
theorem isSchurStable_delayCompanion_of_isSchurStable_delayExpandCompanion {k : ℕ}
    {a : Fin (k + 1) → ℝ} {m : ℕ}
    (hm : (delayExpandCompanion (delayExpandCoeffs a m) m).IsSchurStable) :
    (delayCompanion a).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    charpoly_delayExpandCompanion_eq_mul, Polynomial.hasRootsInUnitDisk_mul_iff] at hm
  exact Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk.mpr hm.1

/-- If `l1Norm (delayExpandCoeffs a m) < 1`, then `delayExpandCompanion (delayExpandCoeffs a m) m`
is Schur stable. -/
theorem isSchurStable_delayExpandCompanion_of_l1Norm_lt_one {k : ℕ} {a : Fin (k + 1) → ℝ} {m : ℕ}
    (hl1 : l1Norm (delayExpandCoeffs a m) < 1) :
    (delayExpandCompanion (delayExpandCoeffs a m) m).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, charpoly_delayExpandCompanion]
  exact hasRootsInUnitDisk_delayCharPoly_of_l1Norm_lt_one hl1

/-- If `l1Norm (delayExpandCoeffs a m) < 1` for some `m : ℕ`, then `delayCompanion a` is Schur
stable. -/
theorem isSchurStable_delayCompanion_of_l1Norm_lt_one {k : ℕ} {a : Fin (k + 1) → ℝ} {m : ℕ}
    (hl1 : l1Norm (delayExpandCoeffs a m) < 1) : (delayCompanion a).IsSchurStable :=
  isSchurStable_delayCompanion_of_isSchurStable_delayExpandCompanion
    (isSchurStable_delayExpandCompanion_of_l1Norm_lt_one hl1)

/-- **Necessary and sufficient $\ell^1$ delay-expansion Schur criterion**: `delayCompanion a` is
Schur stable if and only if there exists `m : ℕ` with `l1Norm (delayExpandCoeffs a m) < 1`. -/
theorem isSchurStable_delayCompanion_iff_exists_l1Norm_lt_one {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (delayCompanion a).IsSchurStable ↔ ∃ m : ℕ, l1Norm (delayExpandCoeffs a m) < 1 :=
  ⟨fun hA ↦
    ((tendsto_l1Norm_delayExpandCoeffs_zero_of_isSchurStable hA).eventually
      (Iio_mem_nhds zero_lt_one)).exists,
    fun ⟨_, hm⟩ ↦ isSchurStable_delayCompanion_of_l1Norm_lt_one hm⟩

/-- **Polynomial $\ell^1$-norm characterization of Schur stability**: `delayCompanion a` is Schur
stable if and only if there exists `m : ℕ` with `(delayCharPoly a m).l1Norm < 2`. -/
theorem isSchurStable_delayCompanion_iff_exists_poly_l1Norm_lt_two {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (delayCompanion a).IsSchurStable ↔ ∃ m : ℕ, (delayCharPoly a m).l1Norm < 2 := by
  rw [isSchurStable_delayCompanion_iff_exists_l1Norm_lt_one]
  exact exists_congr fun m ↦ (l1Norm_delayCharPoly_lt_two_iff a m).symm

end SchurCriterion

/-! ### 5. Nonlinear $C^1$ gradient chain-rule bridge and local asymptotic stability -/

section NonlinearLinearization

/-- Coordinate gradient vector `j ↦ fderiv ℝ F u (Pi.single j 1)` of `F : (Fin n → ℝ) → ℝ` at `u`.
-/
noncomputable def delayGrad {n : ℕ} (F : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ fderiv ℝ F u (Pi.single j 1)

/-- Definitional equality for `Dynamics.delayGrad`. -/
theorem delayGrad_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) :
    delayGrad F u = fun j ↦ fderiv ℝ F u (Pi.single j 1) := rfl

/-- Coordinate `j` of `delayGrad F u` equals `fderiv ℝ F u (Pi.single j 1)`. -/
@[simp, grind =] theorem delayGrad_apply {n : ℕ} (F : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (j : Fin n) :
    delayGrad F u j = fderiv ℝ F u (Pi.single j 1) := rfl

/-- When `F` is Fréchet differentiable at `u`, `delayGrad F u j` equals the $j$-th partial
derivative `deriv (fun t ↦ F (Function.update u j t)) (u j)`. -/
theorem delayGrad_apply_eq_deriv {n : ℕ} {F : (Fin n → ℝ) → ℝ} {u : Fin n → ℝ}
    (hdiff : DifferentiableAt ℝ F u) (j : Fin n) :
    delayGrad F u j = deriv (fun t : ℝ ↦ F (Function.update u j t)) (u j) := by
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun v _ ↦ F v
  have hG : HasFDerivAt G ((ContinuousLinearMap.pi fun _ : Fin n ↦ fderiv ℝ F u)) u :=
    hasFDerivAt_pi.mpr fun _ ↦ hdiff.hasFDerivAt
  have hjac := jacobianMatrix_apply_eq_deriv hG.differentiableAt j j
  rwa [jacobianMatrix_apply, hG.fderiv, ContinuousLinearMap.pi_apply] at hjac

private lemma clm_pi_apply_eq_sum {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = ∑ j : Fin n, L (Pi.single j 1) * v j := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- If `F₀ : (Fin (k + 1) → ℝ) → ℝ` is Fréchet differentiable at `u`, then `delayStepMap F₀` has
Fréchet derivative `Matrix.toLin' (delayCompanion (delayGrad F₀ u))` at `u`. -/
theorem hasFDerivAt_delayStepMap {k : ℕ} {F₀ : (Fin (k + 1) → ℝ) → ℝ} {u : Fin (k + 1) → ℝ}
    (hdiff : DifferentiableAt ℝ F₀ u) :
    HasFDerivAt (delayStepMap F₀)
      (Matrix.toLin' (delayCompanion (delayGrad F₀ u))).toContinuousLinearMap u := by
  let L : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    (Matrix.toLin' (delayCompanion (delayGrad F₀ u))).toContinuousLinearMap
  have hL : L = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp L := by
    ext v i; rfl
  change HasFDerivAt (delayStepMap F₀) L u
  rw [hL]
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  cases i using Fin.cases with
  | zero =>
    have hproj : (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (k + 1))).comp L = fderiv ℝ F₀ u := by
      ext v
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        delayCompanion_zero, delayGrad_apply]
      exact (clm_pi_apply_eq_sum (fderiv ℝ F₀ u) v).symm
    rw [hproj]
    simpa only [delayStepMap_zero] using hdiff.hasFDerivAt
  | succ p =>
    have hproj :
        (ContinuousLinearMap.proj (R := ℝ) p.succ).comp L =
          ContinuousLinearMap.proj (R := ℝ) p.castSucc := by
      ext v; simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [hproj]
    simpa only [delayStepMap_succ] using hasFDerivAt_apply p.castSucc u

/-- Differentiability of `delayStepMap F₀` at `u` from differentiability of `F₀` at `u`. -/
theorem differentiableAt_delayStepMap {k : ℕ} {F₀ : (Fin (k + 1) → ℝ) → ℝ} {u : Fin (k + 1) → ℝ}
    (hdiff : DifferentiableAt ℝ F₀ u) : DifferentiableAt ℝ (delayStepMap F₀) u :=
  (hasFDerivAt_delayStepMap hdiff).differentiableAt

/-- Coordinate Jacobian matrix `jacobianMatrix (delayStepMap F₀) u =
delayCompanion (delayGrad F₀ u)` at any differentiable point `u`. -/
theorem jacobianMatrix_delayStepMap {k : ℕ} {F₀ : (Fin (k + 1) → ℝ) → ℝ} {u : Fin (k + 1) → ℝ}
    (hdiff : DifferentiableAt ℝ F₀ u) :
    jacobianMatrix (delayStepMap F₀) u = delayCompanion (delayGrad F₀ u) :=
  jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_delayStepMap hdiff)

/-- At a differentiable scalar fixed point `xbar` of `F₀`, every `delayExpand F₀ m` is Fréchet
differentiable at `(xbar, ..., xbar)`. -/
theorem differentiableAt_delayExpand_const {k : ℕ} {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) (m : ℕ) :
    DifferentiableAt ℝ (delayExpand F₀ m) (fun _ ↦ xbar) := by
  induction m with
  | zero => exact hdiff
  | succ m ih =>
    change DifferentiableAt ℝ (delayExpand F₀ m ∘ delayStepMap F₀) (fun _ ↦ xbar)
    refine DifferentiableAt.comp (fun _ ↦ xbar) ?_ (differentiableAt_delayStepMap hdiff)
    rwa [delayStepMap_const_of_isScalarFixedPt hfix]

/-- **$C^1$ chain-rule gradient bridge**: at a scalar equilibrium `xbar` where `F₀` is Fréchet
differentiable, `delayGrad (delayExpand F₀ m) (fun _ ↦ xbar) =
delayExpandCoeffs (delayGrad F₀ (fun _ ↦ xbar)) m`. -/
theorem delayGrad_delayExpand_const {k : ℕ} {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) (m : ℕ) :
    delayGrad (delayExpand F₀ m) (fun _ ↦ xbar) =
      delayExpandCoeffs (delayGrad F₀ (fun _ ↦ xbar)) m := by
  set u₀ : Fin (k + 1) → ℝ := fun _ ↦ xbar
  induction m with
  | zero => rw [delayExpand_zero, delayExpandCoeffs_zero]
  | succ m ih =>
    have hstep_fix : delayStepMap F₀ u₀ = u₀ := delayStepMap_const_of_isScalarFixedPt hfix
    have hdm : DifferentiableAt ℝ (delayExpand F₀ m) (delayStepMap F₀ u₀) := by
      rw [hstep_fix]; exact differentiableAt_delayExpand_const hfix hdiff m
    have hdS : DifferentiableAt ℝ (delayStepMap F₀) u₀ := differentiableAt_delayStepMap hdiff
    ext j
    have hcomp : delayExpand F₀ (m + 1) = delayExpand F₀ m ∘ delayStepMap F₀ := rfl
    rw [delayGrad_apply, hcomp, fderiv_comp u₀ hdm hdS, hstep_fix, ContinuousLinearMap.comp_apply,
      (hasFDerivAt_delayStepMap hdiff).fderiv, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, clm_pi_apply_eq_sum (fderiv ℝ (delayExpand F₀ m) u₀)]
    change (delayGrad (delayExpand F₀ m) u₀) ⬝ᵥ
        (delayCompanion (delayGrad F₀ u₀) *ᵥ Pi.single j 1) =
      delayExpandCoeffs (delayGrad F₀ u₀) (m + 1) j
    rw [ih, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← delayExpandCoeffs_succ,
      dotProduct_single, mul_one]

/-- Equality of $\ell^1$ norms between `delayGrad (delayExpand F₀ m) (fun _ ↦ xbar)` and
`delayExpandCoeffs (delayGrad F₀ (fun _ ↦ xbar)) m` at a differentiable scalar equilibrium. -/
theorem l1Norm_delayGrad_delayExpand_const {k : ℕ} {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) (m : ℕ) :
    l1Norm (delayGrad (delayExpand F₀ m) (fun _ ↦ xbar)) =
      l1Norm (delayExpandCoeffs (delayGrad F₀ (fun _ ↦ xbar)) m) := by
  rw [delayGrad_delayExpand_const hfix hdiff m]

/-- At a differentiable scalar equilibrium `xbar` of `F₀`, `jacobianMatrix (delayStepMap F₀)
(fun _ ↦ xbar)` is Schur stable iff `∃ m, l1Norm (delayGrad (delayExpand F₀ m) (fun _ ↦ xbar))
< 1`. -/
theorem isSchurStable_jacobianMatrix_delayStepMap_iff {k : ℕ} {F₀ : (Fin (k + 1) → ℝ) → ℝ}
    {xbar : ℝ} (hfix : IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) :
    (jacobianMatrix (delayStepMap F₀) (fun _ ↦ xbar)).IsSchurStable ↔
      ∃ m : ℕ, l1Norm (delayGrad (delayExpand F₀ m) (fun _ ↦ xbar)) < 1 := by
  rw [jacobianMatrix_delayStepMap hdiff, isSchurStable_delayCompanion_iff_exists_l1Norm_lt_one]
  exact exists_congr fun m ↦ by rw [l1Norm_delayGrad_delayExpand_const hfix hdiff m]

/-- **Nonlinear $\ell^1$ delay-expansion local asymptotic stability criterion**: if `xbar` is a
differentiable scalar equilibrium of `F₀` and `l1Norm (delayGrad (delayExpand F₀ m) (fun _ ↦ xbar))
< 1` for some `m : ℕ`, then `(xbar, ..., xbar)` is locally asymptotically stable under
`delayStepMap F₀`. -/
theorem isDiscreteLocallyAsymptoticallyStable_delayStepMap_of_exists_l1Norm_lt_one {k : ℕ}
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ} (hfix : IsScalarFixedPt F₀ xbar)
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar))
    (hex : ∃ m : ℕ, l1Norm (delayGrad (delayExpand F₀ m) (fun _ ↦ xbar)) < 1) :
    IsDiscreteLocallyAsymptoticallyStable (delayStepMap F₀) (fun _ ↦ xbar) := by
  have hschur : (delayCompanion (delayGrad F₀ (fun _ ↦ xbar))).IsSchurStable := by
    rw [← jacobianMatrix_delayStepMap hdiff,
      isSchurStable_jacobianMatrix_delayStepMap_iff hfix hdiff]
    exact hex
  exact isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable
    (delayStepMap_const_of_isScalarFixedPt hfix) (hasFDerivAt_delayStepMap hdiff)
    (fun _ ↦ rfl) hschur

end NonlinearLinearization

/-! ### 6. Concrete positive and sharpness witnesses -/

section Witnesses

/-- Positive `Fin 2 → ℝ` witness coefficients `![5 / 4, -3 / 8]` whose one-step $\ell^1$ norm
exceeds `1` (`13 / 8 > 1`), while the $4$-th delay expansion contracts strictly below `1`
(`1963 / 2048 < 1`). -/
noncomputable def delayWitnessCoeffs : Fin 2 → ℝ := ![5 / 4, -3 / 8]

/-- Direct $\ell^1$ norm of `delayWitnessCoeffs` equals `13 / 8 > 1`. -/
theorem l1Norm_delayWitnessCoeffs :
    l1Norm delayWitnessCoeffs = 13 / 8 ∧ 1 < l1Norm delayWitnessCoeffs := by
  have hval : l1Norm delayWitnessCoeffs = 13 / 8 := by
    rw [l1Norm_def, Fin.sum_univ_two]; norm_num [delayWitnessCoeffs]
  exact ⟨hval, by linarith⟩

/-- At `m = 4`, `l1Norm (delayExpandCoeffs delayWitnessCoeffs 4) = 1963 / 2048 < 1`. -/
theorem l1Norm_delayExpandCoeffs_delayWitnessCoeffs_four :
    l1Norm (delayExpandCoeffs delayWitnessCoeffs 4) = 1963 / 2048 ∧
      l1Norm (delayExpandCoeffs delayWitnessCoeffs 4) < 1 := by
  have hstep (m : ℕ) :
      delayExpandCoeffs delayWitnessCoeffs (m + 1) 0 =
        (5 / 4) * delayExpandCoeffs delayWitnessCoeffs m 0 +
          delayExpandCoeffs delayWitnessCoeffs m 1 ∧
      delayExpandCoeffs delayWitnessCoeffs (m + 1) 1 =
        (-3 / 8) * delayExpandCoeffs delayWitnessCoeffs m 0 := by
    have h0 := delayExpandCoeffs_succ_castSucc delayWitnessCoeffs m (0 : Fin 1)
    have h1 := delayExpandCoeffs_succ_last delayWitnessCoeffs m
    change delayExpandCoeffs delayWitnessCoeffs (m + 1) 0 =
      delayWitnessCoeffs 0 * delayExpandCoeffs delayWitnessCoeffs m 0 +
        delayExpandCoeffs delayWitnessCoeffs m 1 at h0
    change delayExpandCoeffs delayWitnessCoeffs (m + 1) 1 =
      delayWitnessCoeffs 1 * delayExpandCoeffs delayWitnessCoeffs m 0 at h1
    rw [h0, h1]; simp [delayWitnessCoeffs]
  have hb0_0 : delayExpandCoeffs delayWitnessCoeffs 0 0 = 5 / 4 := by simp [delayWitnessCoeffs]
  have hb0_1 : delayExpandCoeffs delayWitnessCoeffs 0 1 = -3 / 8 := by simp [delayWitnessCoeffs]
  have hb1 : delayExpandCoeffs delayWitnessCoeffs 1 0 = 19 / 16 ∧
      delayExpandCoeffs delayWitnessCoeffs 1 1 = -15 / 32 := by
    rw [(hstep 0).1, (hstep 0).2, hb0_0, hb0_1]; norm_num
  have hb2 : delayExpandCoeffs delayWitnessCoeffs 2 0 = 65 / 64 ∧
      delayExpandCoeffs delayWitnessCoeffs 2 1 = -57 / 128 := by
    rw [(hstep 1).1, (hstep 1).2, hb1.1, hb1.2]; norm_num
  have hb3 : delayExpandCoeffs delayWitnessCoeffs 3 0 = 211 / 256 ∧
      delayExpandCoeffs delayWitnessCoeffs 3 1 = -195 / 512 := by
    rw [(hstep 2).1, (hstep 2).2, hb2.1, hb2.2]; norm_num
  have hb4 : delayExpandCoeffs delayWitnessCoeffs 4 0 = 665 / 1024 ∧
      delayExpandCoeffs delayWitnessCoeffs 4 1 = -633 / 2048 := by
    rw [(hstep 3).1, (hstep 3).2, hb3.1, hb3.2]; norm_num
  have hl1 : l1Norm (delayExpandCoeffs delayWitnessCoeffs 4) = 1963 / 2048 := by
    rw [l1Norm_def, Fin.sum_univ_two, hb4.1, hb4.2]; norm_num
  exact ⟨hl1, by linarith⟩

/-- At `m = 4`, `(delayCharPoly delayWitnessCoeffs 4).l1Norm = 4011 / 2048 < 2`. -/
theorem l1Norm_delayCharPoly_delayWitnessCoeffs_four :
    (delayCharPoly delayWitnessCoeffs 4).l1Norm = 4011 / 2048 ∧
      (delayCharPoly delayWitnessCoeffs 4).l1Norm < 2 := by
  have hp : (delayCharPoly delayWitnessCoeffs 4).l1Norm = 4011 / 2048 := by
    rw [l1Norm_delayCharPoly, l1Norm_delayExpandCoeffs_delayWitnessCoeffs_four.1]; norm_num
  exact ⟨hp, by linarith⟩

/-- `delayCompanion delayWitnessCoeffs` is Schur stable, certified by the $4$-step delay expansion
despite `1 < l1Norm delayWitnessCoeffs`. -/
theorem isSchurStable_delayCompanion_delayWitnessCoeffs :
    (delayCompanion delayWitnessCoeffs).IsSchurStable :=
  isSchurStable_delayCompanion_of_l1Norm_lt_one l1Norm_delayExpandCoeffs_delayWitnessCoeffs_four.2

/-- Unit-root boundary `Fin 2 → ℝ` coefficients `![1, 0]` proving sharpness of `< 1` in
`isSchurStable_delayCompanion_iff_exists_l1Norm_lt_one`. -/
noncomputable def delayUnitRootCoeffs : Fin 2 → ℝ := ![1, 0]

/-- Every delay expansion of `delayUnitRootCoeffs = ![1, 0]` equals `![1, 0]`. -/
theorem delayExpandCoeffs_delayUnitRootCoeffs (m : ℕ) :
    delayExpandCoeffs delayUnitRootCoeffs m = delayUnitRootCoeffs := by
  induction m with
  | zero => exact delayExpandCoeffs_zero delayUnitRootCoeffs
  | succ m ih =>
    ext i; fin_cases i
    · change delayExpandCoeffs delayUnitRootCoeffs (m + 1) 0 = delayUnitRootCoeffs 0
      have h0 := delayExpandCoeffs_succ_castSucc delayUnitRootCoeffs m (0 : Fin 1)
      change delayExpandCoeffs delayUnitRootCoeffs (m + 1) 0 =
        delayUnitRootCoeffs 0 * delayExpandCoeffs delayUnitRootCoeffs m 0 +
          delayExpandCoeffs delayUnitRootCoeffs m 1 at h0
      rw [h0, ih]; simp [delayUnitRootCoeffs]
    · change delayExpandCoeffs delayUnitRootCoeffs (m + 1) 1 = delayUnitRootCoeffs 1
      have h1 := delayExpandCoeffs_succ_last delayUnitRootCoeffs m
      change delayExpandCoeffs delayUnitRootCoeffs (m + 1) 1 =
        delayUnitRootCoeffs 1 * delayExpandCoeffs delayUnitRootCoeffs m 0 at h1
      rw [h1, ih]; simp [delayUnitRootCoeffs]

/-- For `delayUnitRootCoeffs = ![1, 0]`, `l1Norm (delayExpandCoeffs delayUnitRootCoeffs m) = 1` for
all `m : ℕ` (never `< 1`). -/
theorem l1Norm_delayExpandCoeffs_delayUnitRootCoeffs (m : ℕ) :
    l1Norm (delayExpandCoeffs delayUnitRootCoeffs m) = 1 := by
  rw [delayExpandCoeffs_delayUnitRootCoeffs, l1Norm_def, Fin.sum_univ_two]
  norm_num [delayUnitRootCoeffs]

/-- `delayCharPoly delayUnitRootCoeffs 0` vanishes at `1`, and `delayCompanion delayUnitRootCoeffs`
is not Schur stable. -/
theorem not_isSchurStable_delayCompanion_delayUnitRootCoeffs :
    (delayCharPoly delayUnitRootCoeffs 0).eval 1 = 0 ∧
      ¬ (delayCompanion delayUnitRootCoeffs).IsSchurStable := by
  refine ⟨?_, ?_⟩
  · rw [delayCharPoly_def, delayExpandCoeffs_zero, Fin.sum_univ_two]; simp [delayUnitRootCoeffs]
  · rw [isSchurStable_delayCompanion_iff_exists_l1Norm_lt_one]
    push Not; intro m; rw [l1Norm_delayExpandCoeffs_delayUnitRootCoeffs m]

/-- Sharpness of leading-argument monotonicity in
`isScalarFixedPt_of_isScalarFixedPt_delayExpand_succ`: for `F₀ u = -u 0` on `Fin 2 → ℝ`, `1` is a
spurious scalar fixed point of `delayExpand F₀ 1` that is not a scalar fixed point of `F₀`. -/
theorem exists_spurious_scalarFixedPt_without_monotone :
    ∃ F₀ : (Fin 2 → ℝ) → ℝ,
      IsScalarFixedPt (delayExpand F₀ 1) 1 ∧ ¬ IsScalarFixedPt F₀ 1 := by
  refine ⟨fun u ↦ -u 0, ?_, ?_⟩
  · simp
  · rw [isScalarFixedPt_iff]; norm_num

end Witnesses

end Dynamics
