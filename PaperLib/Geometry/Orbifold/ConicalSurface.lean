module

public import PaperLib.Geometry.Orbifold.RiemannSurface
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conical Surface Divisor Weights, Euler Characteristic, and Hyperbolic Area

This module formalizes conical divisor weights $\alpha = (\alpha_1, \dots, \alpha_n) \in (0, 1]^n$
on a marked compact Riemann surface of genus $g$ (encoding cone angles $\theta_i = 2\pi(1 -
\alpha_i) \in [0, 2\pi)$), the conical divisor degree $\sum_{i=1}^n \alpha_i$, the conical Euler
characteristic $\chi(g, \alpha) = 2 - 2g - \sum_{i=1}^n \alpha_i$, the McOwen--Troyanov conical
hyperbolic area $A(g, \alpha) = -\pi \chi(g, \alpha)$ (equivalently $2\pi$ times half-area under
Gauss--Bonnet normalization $\kappa = -1$, matching the sign of $-\chi(g, \alpha)$), the
log-canonical positivity criterion $A(g, \alpha) > 0 \iff 2 - 2g < \sum_{i=1}^n \alpha_i$, and the
bridge equating $\chi(\sigma.\mathrm{genus}, \alpha)$ with the orbifold Euler characteristic
$\chi_{\mathrm{orb}}(\sigma)$ when weights match $1 - 1/m_i$ at elliptic cone points and $1$ at
cusps.

## Main declarations

- `Orbifold.ConicalDivisorWeights`: structure of conical divisor weights $\alpha : \mathrm{Fin}\,n
  \to (0, 1]$, with `mk_weights` and `instInhabited`.
- `Orbifold.conicalDivisorDegree`: total weight $\sum_{i=1}^n \alpha_i$.
- `Orbifold.conicalEulerChar`: conical Euler characteristic $2 - 2g - \sum_{i=1}^n \alpha_i$.
- `Orbifold.conicalHyperbolicArea`: conical hyperbolic area $-\pi \chi(g, \alpha)$.
- `Orbifold.conicalHyperbolicArea_pos_iff`, `Orbifold.conicalHyperbolicArea_genus_zero_iff`:
  McOwen--Troyanov log-canonical positivity criterion.
- `Orbifold.conicalEulerChar_eq_orbifoldEulerChar`: agreement with
  `RiemannSurfaceSignature.orbifoldEulerChar`.
- `Orbifold.exists_nondegenerate_conicalDivisorWeights`,
  `Orbifold.exists_nonhyperbolic_conicalDivisorWeights_le_two`: positive and negative non-vacuity
  witnesses.
-/

public section

noncomputable section

namespace Orbifold

/-! ### 1. Conical Divisor Weights, Degree, Euler Characteristic, and Area -/

/-- Conical divisor weights $\alpha = (\alpha_1, \dots, \alpha_n) \in (0, 1]^n$ at $n$ marked
points, corresponding to cone angles $\theta_i = 2\pi(1 - \alpha_i) \in [0, 2\pi)$ (with
$\alpha_i = 1$ representing a cusp). -/
@[ext]
structure ConicalDivisorWeights (n : ℕ) : Type where
  /-- Weight function assigning $\alpha_i \in \mathbb{R}$ to each marked point $i$. -/
  weights : Fin n → ℝ
  /-- Strict positivity $\alpha_i > 0$ (cone angle strictly less than $2\pi$). -/
  pos : ∀ i, 0 < weights i
  /-- Log-canonical upper bound $\alpha_i \le 1$ (nonnegative cone angle). -/
  le_one : ∀ i, weights i ≤ 1

namespace ConicalDivisorWeights

@[simp] lemma mk_weights {n : ℕ} (weights : Fin n → ℝ) (pos : ∀ i, 0 < weights i)
    (le_one : ∀ i, weights i ≤ 1) :
    (ConicalDivisorWeights.mk weights pos le_one).weights = weights := (rfl)

/-- Default `Inhabited` instance on `ConicalDivisorWeights n`, assigning cuspidal weight $1$ to
every marked point. -/
instance instInhabited (n : ℕ) : Inhabited (ConicalDivisorWeights n) :=
  ⟨⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ le_rfl⟩⟩

end ConicalDivisorWeights

/-- Total conical divisor degree $\sum_{i=1}^n \alpha_i$. -/
def conicalDivisorDegree {n : ℕ} (α : ConicalDivisorWeights n) : ℝ := ∑ i, α.weights i

lemma conicalDivisorDegree_def {n : ℕ} (α : ConicalDivisorWeights n) :
    conicalDivisorDegree α = ∑ i, α.weights i := (rfl)

/-- Conical Euler characteristic $\chi(g, \alpha) = 2 - 2g - \sum_{i=1}^n \alpha_i$. -/
def conicalEulerChar (g : ℕ) {n : ℕ} (α : ConicalDivisorWeights n) : ℝ :=
  2 - 2 * (g : ℝ) - conicalDivisorDegree α

lemma conicalEulerChar_def (g : ℕ) {n : ℕ} (α : ConicalDivisorWeights n) :
    conicalEulerChar g α = 2 - 2 * (g : ℝ) - conicalDivisorDegree α := (rfl)

/-- Conical hyperbolic area $A(g, \alpha) = -\pi \chi(g, \alpha)$ in curvature $-1$
normalization. -/
def conicalHyperbolicArea (g : ℕ) {n : ℕ} (α : ConicalDivisorWeights n) : ℝ :=
  -Real.pi * conicalEulerChar g α

lemma conicalHyperbolicArea_def (g : ℕ) {n : ℕ} (α : ConicalDivisorWeights n) :
    conicalHyperbolicArea g α = -Real.pi * conicalEulerChar g α := (rfl)

/-! ### 2. McOwen--Troyanov Log-Canonical Positivity Criterion -/

theorem conicalDivisorDegree_nonneg {n : ℕ} (α : ConicalDivisorWeights n) :
    0 ≤ conicalDivisorDegree α := by
  rw [conicalDivisorDegree_def]
  exact Finset.sum_nonneg fun i _ ↦ le_of_lt (α.pos i)

theorem conicalDivisorDegree_le {n : ℕ} (α : ConicalDivisorWeights n) :
    conicalDivisorDegree α ≤ (n : ℝ) := by
  rw [conicalDivisorDegree_def]
  calc
    ∑ i : Fin n, α.weights i ≤ ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ α.le_one i
    _ = (n : ℝ) := by simp

/-- McOwen--Troyanov log-canonical positivity criterion: the conical hyperbolic area is strictly
positive if and only if $2 - 2g < \sum_{i=1}^n \alpha_i$. -/
theorem conicalHyperbolicArea_pos_iff (g : ℕ) {n : ℕ} (α : ConicalDivisorWeights n) :
    0 < conicalHyperbolicArea g α ↔ 2 - 2 * (g : ℝ) < conicalDivisorDegree α := by
  rw [conicalHyperbolicArea_def, conicalEulerChar_def]
  constructor
  · intro h
    have hneg : 2 - 2 * (g : ℝ) - conicalDivisorDegree α < 0 := by
      nlinarith [Real.pi_pos]
    linarith
  · intro h
    have hneg : 0 < -(2 - 2 * (g : ℝ) - conicalDivisorDegree α) := by linarith
    have hmul : 0 < Real.pi * -(2 - 2 * (g : ℝ) - conicalDivisorDegree α) :=
      mul_pos Real.pi_pos hneg
    linarith

/-- Genus-zero specialization of McOwen--Troyanov positivity: $A(0, \alpha) > 0$ if and only if
$\sum_{i=1}^n \alpha_i > 2$. -/
theorem conicalHyperbolicArea_genus_zero_iff {n : ℕ} (α : ConicalDivisorWeights n) :
    0 < conicalHyperbolicArea 0 α ↔ 2 < conicalDivisorDegree α := by
  simpa using conicalHyperbolicArea_pos_iff 0 α

/-! ### 3. Bridge to Orbifold Riemann Surface Signatures -/

private lemma sum_list_ramificationDefect_cast_eq_fin_sum (l : List ℕ) :
    ((l.map PaperLib.FuchsianSignature.ramificationDefect).sum : ℝ) =
      ∑ i : Fin l.length, (1 - 1 / ((l[i.val] : ℕ) : ℝ)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 1
    rw [PaperLib.FuchsianSignature.ramificationDefect_eq_one_sub_one_div]
    push_cast
    rfl

theorem conicalEulerChar_eq_orbifoldEulerChar (σ : RiemannSurfaceSignature)
    (α : ConicalDivisorWeights (σ.branchPeriods.length + σ.numCusps))
    (hcone : ∀ i : Fin σ.branchPeriods.length,
      α.weights (Fin.castAdd σ.numCusps i) = 1 - 1 / ((σ.branchPeriods[i.val] : ℕ) : ℝ))
    (hcusp : ∀ j : Fin σ.numCusps,
      α.weights (Fin.natAdd σ.branchPeriods.length j) = 1) :
    conicalEulerChar σ.genus α = (σ.orbifoldEulerChar : ℝ) := by
  rw [conicalEulerChar_def, conicalDivisorDegree_def,
    RiemannSurfaceSignature.orbifoldEulerChar_def, RiemannSurfaceSignature.eulerMeasure_def]
  have hsplit : ∑ k : Fin (σ.branchPeriods.length + σ.numCusps), α.weights k =
      (∑ i : Fin σ.branchPeriods.length, α.weights (Fin.castAdd σ.numCusps i)) +
        (∑ j : Fin σ.numCusps, α.weights (Fin.natAdd σ.branchPeriods.length j)) :=
    Fin.sum_univ_add (fun k ↦ α.weights k)
  rw [hsplit]
  have hcone_sum : (∑ i : Fin σ.branchPeriods.length, α.weights (Fin.castAdd σ.numCusps i)) =
      ((σ.branchPeriods.map PaperLib.FuchsianSignature.ramificationDefect).sum : ℝ) := by
    rw [sum_list_ramificationDefect_cast_eq_fin_sum]
    refine Finset.sum_congr rfl fun i _ ↦ hcone i
  have hcusp_sum : (∑ j : Fin σ.numCusps, α.weights (Fin.natAdd σ.branchPeriods.length j)) =
      (σ.numCusps : ℝ) := by
    calc
      ∑ j : Fin σ.numCusps, α.weights (Fin.natAdd σ.branchPeriods.length j) =
          ∑ _j : Fin σ.numCusps, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hcusp j
      _ = (σ.numCusps : ℝ) := by simp
  rw [hcone_sum, hcusp_sum]
  push_cast
  ring

/-! ### 4. Non-Vacuity Witnesses -/

/-- Positive non-vacuity witness: genus $0$ with $4$ cone points of weights
$(1/2, 2/3, 3/4, 4/5)$, giving $\chi = -43/60$ and positive hyperbolic area. -/
theorem exists_nondegenerate_conicalDivisorWeights :
    ∃ α : ConicalDivisorWeights 4,
      conicalEulerChar 0 α = -(43 / 60 : ℝ) ∧ 0 < conicalHyperbolicArea 0 α := by
  let w : Fin 4 → ℝ := ![1 / 2, 2 / 3, 3 / 4, 4 / 5]
  have hw_pos : ∀ i, 0 < w i := by
    intro i; fin_cases i <;> norm_num [w]
  have hw_le : ∀ i, w i ≤ 1 := by
    intro i; fin_cases i <;> norm_num [w]
  refine ⟨⟨w, hw_pos, hw_le⟩, ?_, ?_⟩
  · rw [conicalEulerChar_def, conicalDivisorDegree_def, ConicalDivisorWeights.mk_weights]
    simp only [Nat.cast_zero, mul_zero, sub_zero, Fin.sum_univ_four]
    norm_num [w]
  · rw [conicalHyperbolicArea_genus_zero_iff, conicalDivisorDegree_def,
      ConicalDivisorWeights.mk_weights]
    simp only [Fin.sum_univ_four]
    norm_num [w]

/-- Negative non-vacuity witness: genus $0$ with $2$ cuspidal weights $(1, 1)$, giving
$\chi = 0$ and non-positive hyperbolic area. -/
theorem exists_nonhyperbolic_conicalDivisorWeights_le_two :
    ∃ α : ConicalDivisorWeights 2,
      conicalEulerChar 0 α = 0 ∧ ¬ 0 < conicalHyperbolicArea 0 α := by
  let w : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨⟨w, fun _ ↦ one_pos, fun _ ↦ le_rfl⟩, ?_, ?_⟩
  · rw [conicalEulerChar_def, conicalDivisorDegree_def, ConicalDivisorWeights.mk_weights]
    simp only [Nat.cast_zero, mul_zero, sub_zero, Fin.sum_univ_two]
    norm_num [w]
  · rw [conicalHyperbolicArea_genus_zero_iff, conicalDivisorDegree_def,
      ConicalDivisorWeights.mk_weights]
    simp only [Fin.sum_univ_two]
    norm_num [w]

end Orbifold

end

end
