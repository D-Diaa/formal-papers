/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Fractional.LinearFractional.Basic
public import PaperLib.Optimization.NonlinearProgramming.Dinkelbach
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Parametric Fractional Programming: Dinkelbach–Schaible Superlinear Convergence & Homogenization

Universe-polymorphic theory of parametric scalar and generalized minimax fractional programming,
Schaible Q-superlinear convergence, and Charnes–Cooper homogenization under standard Lean axioms:
1–2. `FractionalProgram`, `dinkelbachAux`/`dinkelbachMaxAux`, concavity, slope/Lipschitz, root.
3–4. `dinkelbach_optimal_iff_root_zero`, `dinkelbach_convexConcave_monotone`, `QuasiconvexOn`.
5–6. `dinkelbachIter_qSuperlinear`, compact convergence, `GeneralizedFractionalProgram` (Q-linear).
7–8. `charnesCooper_linearFractional_equiv`, `matrixInequalityLFP`, positive/negative witnesses.

Anchored 1-to-1.
-/

public section

open Filter Set
open scoped Topology Matrix

namespace PaperLib.Optimization.FractionalGlobal

universe u v

/-! ### 1. Fractional Program Carrier and Optimality Predicates -/

section CoreProgram

variable {X : Type u}

/-- Scalar nonlinear fractional program $\inf_{x \in K} f(x)/g(x)$ (or $\sup$) over
`feasible : Set X` with strictly positive denominator `den x > 0` on `feasible`. -/
@[ext] structure FractionalProgram (X : Type u) where
  /-- Feasible set `K ⊆ X`. -/ feasible : Set X
  /-- Numerator objective function `f : X → ℝ`. -/ num : X → ℝ
  /-- Denominator objective function `g : X → ℝ`. -/ den : X → ℝ
  /-- Positivity of denominator `g x > 0` on `K`. -/ den_pos : ∀ x ∈ feasible, 0 < den x

namespace FractionalProgram

/-- Fractional objective `P.num x / P.den x`. -/
noncomputable def ratio (P : FractionalProgram X) (x : X) : ℝ := P.num x / P.den x
theorem ratio_def (P : FractionalProgram X) : P.ratio = fun x ↦ P.num x / P.den x := by rfl
@[simp, grind =] theorem ratio_apply (P : FractionalProgram X) (x : X) :
    P.ratio x = P.num x / P.den x := by rfl
theorem den_ne (P : FractionalProgram X) {x : X} (hx : x ∈ P.feasible) : P.den x ≠ 0 :=
  (P.den_pos x hx).ne'
theorem den_nonneg (P : FractionalProgram X) {x : X} (hx : x ∈ P.feasible) : 0 ≤ P.den x :=
  (P.den_pos x hx).le

/-- Global minimizer predicate for `P.ratio` over `P.feasible`. -/
def IsMinimizer (P : FractionalProgram X) (x : X) : Prop :=
  x ∈ P.feasible ∧ IsMinOn P.ratio P.feasible x
theorem isMinimizer_def (P : FractionalProgram X) :
    P.IsMinimizer = fun x ↦ x ∈ P.feasible ∧ IsMinOn P.ratio P.feasible x := by rfl
@[simp, grind =] theorem isMinimizer_iff (P : FractionalProgram X) (x : X) :
    P.IsMinimizer x ↔ x ∈ P.feasible ∧ IsMinOn P.ratio P.feasible x := by rfl
theorem IsMinimizer.mem {P : FractionalProgram X} {x : X} (hx : P.IsMinimizer x) :
    x ∈ P.feasible := hx.1
theorem IsMinimizer.isMinOn {P : FractionalProgram X} {x : X} (hx : P.IsMinimizer x) :
    IsMinOn P.ratio P.feasible x := hx.2
theorem IsMinimizer.ratio_le {P : FractionalProgram X} {x y : X}
    (hx : P.IsMinimizer x) (hy : y ∈ P.feasible) : P.ratio x ≤ P.ratio y := hx.2 hy
theorem IsMinimizer.isLeast {P : FractionalProgram X} {x : X} (hx : P.IsMinimizer x) :
    IsLeast (P.ratio '' P.feasible) (P.ratio x) :=
  ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 hy⟩
theorem IsMinimizer.csInf_eq {P : FractionalProgram X} {x : X} (hx : P.IsMinimizer x) :
    sInf (P.ratio '' P.feasible) = P.ratio x := hx.isLeast.csInf_eq
/-- Global maximizer predicate for `P.ratio` over `P.feasible`. -/
def IsMaximizer (P : FractionalProgram X) (x : X) : Prop :=
  x ∈ P.feasible ∧ IsMaxOn P.ratio P.feasible x
theorem isMaximizer_def (P : FractionalProgram X) :
    P.IsMaximizer = fun x ↦ x ∈ P.feasible ∧ IsMaxOn P.ratio P.feasible x := by rfl
@[simp, grind =] theorem isMaximizer_iff (P : FractionalProgram X) (x : X) :
    P.IsMaximizer x ↔ x ∈ P.feasible ∧ IsMaxOn P.ratio P.feasible x := by rfl
theorem IsMaximizer.mem {P : FractionalProgram X} {x : X} (hx : P.IsMaximizer x) :
    x ∈ P.feasible := hx.1
theorem IsMaximizer.isMaxOn {P : FractionalProgram X} {x : X} (hx : P.IsMaximizer x) :
    IsMaxOn P.ratio P.feasible x := hx.2
theorem IsMaximizer.le_ratio {P : FractionalProgram X} {x y : X}
    (hx : P.IsMaximizer x) (hy : y ∈ P.feasible) : P.ratio y ≤ P.ratio x := hx.2 hy
theorem IsMaximizer.isGreatest {P : FractionalProgram X} {x : X} (hx : P.IsMaximizer x) :
    IsGreatest (P.ratio '' P.feasible) (P.ratio x) :=
  ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 hy⟩
theorem IsMaximizer.csSup_eq {P : FractionalProgram X} {x : X} (hx : P.IsMaximizer x) :
    sSup (P.ratio '' P.feasible) = P.ratio x := hx.isGreatest.csSup_eq
/-- Global minimizer of $f(x) - \lambda g(x)$ over `P.feasible`. -/
def IsAuxMinimizer (P : FractionalProgram X) (lam : ℝ) (x : X) : Prop :=
  x ∈ P.feasible ∧ IsMinOn (Optimization.dinkelbachObj P.num P.den lam) P.feasible x
theorem isAuxMinimizer_def (P : FractionalProgram X) (lam : ℝ) : P.IsAuxMinimizer lam = fun x ↦
    x ∈ P.feasible ∧ IsMinOn (Optimization.dinkelbachObj P.num P.den lam) P.feasible x := by rfl
@[simp, grind =] theorem isAuxMinimizer_iff (P : FractionalProgram X) (lam : ℝ) (x : X) :
    P.IsAuxMinimizer lam x ↔ x ∈ P.feasible ∧
      IsMinOn (Optimization.dinkelbachObj P.num P.den lam) P.feasible x := by rfl
theorem isAuxMinimizer_iff_sub (P : FractionalProgram X) (lam : ℝ) (x : X) :
    P.IsAuxMinimizer lam x ↔ x ∈ P.feasible ∧
      ∀ y ∈ P.feasible, P.num x - lam * P.den x ≤ P.num y - lam * P.den y := by
  simp [isAuxMinimizer_iff, isMinOn_iff, Optimization.dinkelbachObj_apply]
theorem IsAuxMinimizer.mem {P : FractionalProgram X} {lam : ℝ} {x : X}
    (hx : P.IsAuxMinimizer lam x) : x ∈ P.feasible := hx.1
theorem IsAuxMinimizer.isMinOn {P : FractionalProgram X} {lam : ℝ} {x : X}
    (hx : P.IsAuxMinimizer lam x) :
    IsMinOn (Optimization.dinkelbachObj P.num P.den lam) P.feasible x := hx.2
theorem IsAuxMinimizer.le {P : FractionalProgram X} {lam : ℝ} {x y : X}
    (hx : P.IsAuxMinimizer lam x) (hy : y ∈ P.feasible) :
    P.num x - lam * P.den x ≤ P.num y - lam * P.den y := by
  simpa [Optimization.dinkelbachObj_apply] using hx.2 hy
/-- Global maximizer of $f(x) - \lambda g(x)$ over `P.feasible`. -/
def IsAuxMaximizer (P : FractionalProgram X) (lam : ℝ) (x : X) : Prop :=
  x ∈ P.feasible ∧ IsMaxOn (fun y ↦ P.num y - lam * P.den y) P.feasible x
theorem isAuxMaximizer_def (P : FractionalProgram X) (lam : ℝ) : P.IsAuxMaximizer lam =
    fun x ↦ x ∈ P.feasible ∧ IsMaxOn (fun y ↦ P.num y - lam * P.den y) P.feasible x := by rfl
@[simp, grind =] theorem isAuxMaximizer_iff (P : FractionalProgram X) (lam : ℝ) (x : X) :
    P.IsAuxMaximizer lam x ↔
      x ∈ P.feasible ∧ IsMaxOn (fun y ↦ P.num y - lam * P.den y) P.feasible x := by rfl
end FractionalProgram
end CoreProgram

/-! ### 2. Dinkelbach Parametric Value Functions, Concavity, Slope Bounds, and Lipschitz Theory -/

section ParametricValue
variable {X : Type u}

/-- Parametric Dinkelbach minimization value function
$F(\lambda) = \inf_{x \in K} (f(x) - \lambda g(x))$, defined via `Optimization.dinkelbachVal`. -/
noncomputable def dinkelbachAux (P : FractionalProgram X) (lam : ℝ) : ℝ :=
  Optimization.dinkelbachVal P.num P.den P.feasible lam
theorem dinkelbachAux_def (P : FractionalProgram X) :
    dinkelbachAux P = Optimization.dinkelbachVal P.num P.den P.feasible := by rfl
@[simp, grind =] theorem dinkelbachAux_apply (P : FractionalProgram X) (lam : ℝ) :
    dinkelbachAux P lam = Optimization.dinkelbachVal P.num P.den P.feasible lam := by rfl
theorem dinkelbachAux_eq_sInf (P : FractionalProgram X) (lam : ℝ) :
    dinkelbachAux P lam = sInf ((fun x ↦ P.num x - lam * P.den x) '' P.feasible) := by
  rw [dinkelbachAux_apply, Optimization.dinkelbachVal_def, Optimization.dinkelbachObj_def]

/-- Dual parametric Dinkelbach maximization value function
$F_{\max}(\lambda) = \sup_{x \in K} (f(x) - \lambda g(x))$. -/
noncomputable def dinkelbachMaxAux (P : FractionalProgram X) (lam : ℝ) : ℝ :=
  sSup ((fun x ↦ P.num x - lam * P.den x) '' P.feasible)
theorem dinkelbachMaxAux_def (P : FractionalProgram X) : dinkelbachMaxAux P =
    fun lam ↦ sSup ((fun x ↦ P.num x - lam * P.den x) '' P.feasible) := by rfl
@[simp, grind =] theorem dinkelbachMaxAux_apply (P : FractionalProgram X) (lam : ℝ) :
    dinkelbachMaxAux P lam = sSup ((fun x ↦ P.num x - lam * P.den x) '' P.feasible) := by rfl

theorem dinkelbachAux_le_of_mem {P : FractionalProgram X} {lam : ℝ}
    (hbdd : BddBelow ((fun x ↦ P.num x - lam * P.den x) '' P.feasible))
    {x : X} (hx : x ∈ P.feasible) : dinkelbachAux P lam ≤ P.num x - lam * P.den x :=
  dinkelbachAux_eq_sInf P lam ▸ csInf_le hbdd ⟨x, hx, rfl⟩
theorem le_dinkelbachAux_iff {P : FractionalProgram X} {lam c : ℝ} (hKne : P.feasible.Nonempty)
    (hbdd : BddBelow ((fun x ↦ P.num x - lam * P.den x) '' P.feasible)) :
    c ≤ dinkelbachAux P lam ↔ ∀ x ∈ P.feasible, c ≤ P.num x - lam * P.den x := by
  rw [dinkelbachAux_eq_sInf, le_csInf_iff hbdd (hKne.image _)]; simp
theorem FractionalProgram.IsAuxMinimizer.dinkelbachAux_eq {P : FractionalProgram X}
    {lam : ℝ} {xStar : X} (hx : P.IsAuxMinimizer lam xStar) :
    dinkelbachAux P lam = P.num xStar - lam * P.den xStar := by
  simpa [dinkelbachAux_apply, Optimization.dinkelbachObj_apply] using
    Optimization.IsMinOn.dinkelbachVal_eq hx.1 hx.2
theorem le_dinkelbachMaxAux_of_mem {P : FractionalProgram X} {lam : ℝ}
    (hbdd : BddAbove ((fun x ↦ P.num x - lam * P.den x) '' P.feasible))
    {x : X} (hx : x ∈ P.feasible) : P.num x - lam * P.den x ≤ dinkelbachMaxAux P lam :=
  le_csSup hbdd ⟨x, hx, rfl⟩
theorem dinkelbachMaxAux_le_iff {P : FractionalProgram X} {lam c : ℝ} (hKne : P.feasible.Nonempty)
    (hbdd : BddAbove ((fun x ↦ P.num x - lam * P.den x) '' P.feasible)) :
    dinkelbachMaxAux P lam ≤ c ↔ ∀ x ∈ P.feasible, P.num x - lam * P.den x ≤ c := by
  rw [dinkelbachMaxAux_apply, csSup_le_iff hbdd (hKne.image _)]; simp
theorem FractionalProgram.IsAuxMaximizer.dinkelbachMaxAux_eq {P : FractionalProgram X}
    {lam : ℝ} {xStar : X} (hx : P.IsAuxMaximizer lam xStar) :
    dinkelbachMaxAux P lam = P.num xStar - lam * P.den xStar := by
  rw [dinkelbachMaxAux_apply]
  exact le_antisymm (csSup_le ⟨_, xStar, hx.1, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hx.2 hy))
    (le_csSup hx.2.bddAbove ⟨xStar, hx.1, rfl⟩)

/-- Concavity of `dinkelbachAux P` on $\mathbb{R}$. -/
theorem concaveOn_dinkelbachAux (P : FractionalProgram X) (hKne : P.feasible.Nonempty)
    (hbdd : ∀ r, BddBelow ((fun x ↦ P.num x - r * P.den x) '' P.feasible)) :
    ConcaveOn ℝ Set.univ (dinkelbachAux P) := by
  simpa [dinkelbachAux_def, Optimization.dinkelbachObj_def] using
    Optimization.concaveOn_dinkelbachVal_of_bddBelow hKne fun r ↦ by
      simpa [Optimization.dinkelbachObj_def] using hbdd r

/-- Convexity of `-dinkelbachAux P` on $\mathbb{R}$. -/
theorem convexOn_neg_dinkelbachAux (P : FractionalProgram X) (hKne : P.feasible.Nonempty)
    (hbdd : ∀ r, BddBelow ((fun x ↦ P.num x - r * P.den x) '' P.feasible)) :
    ConvexOn ℝ Set.univ (fun lam ↦ -dinkelbachAux P lam) :=
  (concaveOn_dinkelbachAux P hKne hbdd).neg

/-- Convexity of `dinkelbachMaxAux P` on $\mathbb{R}$. -/
theorem convexOn_dinkelbachMaxAux (P : FractionalProgram X) (hKne : P.feasible.Nonempty)
    (hbdd : ∀ r, BddAbove ((fun x ↦ P.num x - r * P.den x) '' P.feasible)) :
    ConvexOn ℝ Set.univ (dinkelbachMaxAux P) := by
  refine ⟨convex_univ, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [dinkelbachMaxAux_le_iff hKne (hbdd (a * r₁ + b * r₂))]; intro x hx
  have h := congrArg (· * P.num x) hab; rw [one_mul, add_mul] at h
  rw [show P.num x - (a * r₁ + b * r₂) * P.den x =
      a * (P.num x - r₁ * P.den x) + b * (P.num x - r₂ * P.den x) by linarith]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_dinkelbachMaxAux_of_mem (hbdd r₁) hx) ha)
    (mul_le_mul_of_nonneg_left (le_dinkelbachMaxAux_of_mem (hbdd r₂) hx) hb)

/-- Uniform bounds `m ≤ P.den x ≤ M` and `BddBelow (P.ratio '' P.feasible)` imply
`BddBelow` of every parametric auxiliary image. -/
theorem bddBelow_auxObj_of_bddBelow_ratio (P : FractionalProgram X) {m M : ℝ}
    (hden_lb : ∀ x ∈ P.feasible, m ≤ P.den x) (hden_ub : ∀ x ∈ P.feasible, P.den x ≤ M)
    (hbdd : BddBelow (P.ratio '' P.feasible)) (lam : ℝ) :
    BddBelow ((fun x ↦ P.num x - lam * P.den x) '' P.feasible) := by
  obtain ⟨L, hL⟩ := hbdd; refine ⟨min (m * (L - lam)) (M * (L - lam)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩; have hgpos := P.den_pos x hx
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right (hL ⟨x, hx, rfl⟩) lam) hgpos.le
  dsimp only; rw [show P.num x - lam * P.den x = P.den x * (P.num x / P.den x - lam) by
    rw [mul_sub, mul_div_cancel₀ _ hgpos.ne', mul_comm]]
  rcases le_total 0 (L - lam) with hnn | hnp
  · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right (hden_lb x hx) hnn).trans h1)
  · exact (min_le_right _ _).trans ((mul_le_mul_of_nonpos_right (hden_ub x hx) hnp).trans h1)

private lemma dinkelbachAux_sub_lb (P : FractionalProgram X) (hKne : P.feasible.Nonempty)
    {m : ℝ} (hden_lb : ∀ x ∈ P.feasible, m ≤ P.den x)
    (hbdd : ∀ r, BddBelow ((fun x ↦ P.num x - r * P.den x) '' P.feasible))
    {lam mu : ℝ} (hle : lam ≤ mu) :
    m * (mu - lam) ≤ dinkelbachAux P lam - dinkelbachAux P mu := by
  suffices h : dinkelbachAux P mu + m * (mu - lam) ≤ dinkelbachAux P lam by linarith
  rw [le_dinkelbachAux_iff hKne (hbdd lam)]; intro x hx
  linarith [dinkelbachAux_le_of_mem (hbdd mu) hx,
    mul_le_mul_of_nonneg_right (hden_lb x hx) (sub_nonneg.mpr hle)]

/-- Two-sided quantitative slope bounds for `dinkelbachAux P`:
$m (\mu - \lambda) \le F(\lambda) - F(\mu) \le M (\mu - \lambda)$ for $\lambda \le \mu$. -/
theorem dinkelbachAux_sub_bounds (P : FractionalProgram X) (hKne : P.feasible.Nonempty) {m M : ℝ}
    (hden_lb : ∀ x ∈ P.feasible, m ≤ P.den x) (hden_ub : ∀ x ∈ P.feasible, P.den x ≤ M)
    (hbdd : ∀ r, BddBelow ((fun x ↦ P.num x - r * P.den x) '' P.feasible))
    {lam mu : ℝ} (hle : lam ≤ mu) :
    m * (mu - lam) ≤ dinkelbachAux P lam - dinkelbachAux P mu ∧
      dinkelbachAux P lam - dinkelbachAux P mu ≤ M * (mu - lam) := by
  refine ⟨dinkelbachAux_sub_lb P hKne hden_lb hbdd hle, ?_⟩
  suffices h : dinkelbachAux P lam - M * (mu - lam) ≤ dinkelbachAux P mu by linarith
  rw [le_dinkelbachAux_iff hKne (hbdd mu)]; intro x hx
  linarith [dinkelbachAux_le_of_mem (hbdd lam) hx,
    mul_le_mul_of_nonneg_right (hden_ub x hx) (sub_nonneg.mpr hle)]

theorem strictAnti_dinkelbachAux (P : FractionalProgram X) (hKne : P.feasible.Nonempty) {m : ℝ}
    (hm : 0 < m) (hden_lb : ∀ x ∈ P.feasible, m ≤ P.den x)
    (hbdd : ∀ r, BddBelow ((fun x ↦ P.num x - r * P.den x) '' P.feasible)) :
    StrictAnti (dinkelbachAux P) := fun _ _ hlt ↦ by
  linarith [dinkelbachAux_sub_lb P hKne hden_lb hbdd hlt.le, mul_pos hm (sub_pos.mpr hlt)]

theorem lipschitzWith_dinkelbachAux (P : FractionalProgram X) {M : ℝ} (hM : 0 ≤ M)
    (hden_ub : ∀ x ∈ P.feasible, P.den x ≤ M)
    (hbdd : ∀ r, BddBelow ((fun x ↦ P.num x - r * P.den x) '' P.feasible)) :
    LipschitzWith ⟨M, hM⟩ (dinkelbachAux P) := by
  refine LipschitzWith.of_le_add_mul ⟨M, hM⟩ fun (lam mu : ℝ) ↦ ?_
  change dinkelbachAux P lam ≤ dinkelbachAux P mu + M * dist lam mu
  rcases P.feasible.eq_empty_or_nonempty with hEmp | hKne
  · simp only [dinkelbachAux_eq_sInf, hEmp, Set.image_empty, Real.sInf_empty]
    linarith [mul_nonneg hM (dist_nonneg : 0 ≤ dist lam mu)]
  · rcases le_total lam mu with hle | hle
    · have hb := (dinkelbachAux_sub_bounds P hKne (fun _ hx ↦ P.den_nonneg hx) hden_ub hbdd hle).2
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at *; linarith
    · have hb := (dinkelbachAux_sub_bounds P hKne (fun _ hx ↦ P.den_nonneg hx) hden_ub hbdd hle).1
      linarith [mul_nonneg hM (dist_nonneg : 0 ≤ dist lam mu)]

theorem continuous_dinkelbachAux (P : FractionalProgram X) {M : ℝ} (hM : 0 ≤ M)
    (hden_ub : ∀ x ∈ P.feasible, P.den x ≤ M)
    (hbdd : ∀ r, BddBelow ((fun x ↦ P.num x - r * P.den x) '' P.feasible)) :
    Continuous (dinkelbachAux P) := (lipschitzWith_dinkelbachAux P hM hden_ub hbdd).continuous

/-- At $r^\star = \inf_{x \in K} f(x)/g(x)$, `dinkelbachAux P rStar = 0`. -/
theorem dinkelbachAux_sInf_ratio_eq_zero (P : FractionalProgram X)
    (hKne : P.feasible.Nonempty) {m M : ℝ} (hm : 0 < m)
    (hden_lb : ∀ x ∈ P.feasible, m ≤ P.den x) (hden_ub : ∀ x ∈ P.feasible, P.den x ≤ M)
    (hbdd : BddBelow (P.ratio '' P.feasible)) :
    dinkelbachAux P (sInf (P.ratio '' P.feasible)) = 0 := by
  set rStar : ℝ := sInf (P.ratio '' P.feasible); have ⟨x₀, hx₀⟩ := hKne
  have hMpos : 0 < M := lt_of_lt_of_le hm ((hden_lb x₀ hx₀).trans (hden_ub x₀ hx₀))
  have hbdd_r := bddBelow_auxObj_of_bddBelow_ratio P hden_lb hden_ub hbdd rStar
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨_, ⟨x, hx, rfl⟩, hrx⟩ :=
      (csInf_lt_iff hbdd (hKne.image _)).mp (lt_add_of_pos_right rStar (div_pos hε hMpos))
    have hg := P.den_pos x hx
    rw [zero_add]; refine (dinkelbachAux_le_of_mem hbdd_r hx).trans ?_
    rw [show P.num x - rStar * P.den x = P.den x * (P.ratio x - rStar) by
      rw [FractionalProgram.ratio_apply, mul_sub, mul_div_cancel₀ _ hg.ne', mul_comm]]
    exact (mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add'.mpr hrx).le hg.le).trans
      ((mul_le_mul_of_nonneg_right (hden_ub x hx) (div_pos hε hMpos).le).trans
        (mul_div_cancel₀ ε hMpos.ne').le)
  · rw [le_dinkelbachAux_iff hKne hbdd_r]; intro x hx
    have hr := mul_le_mul_of_nonneg_right (csInf_le hbdd ⟨x, hx, rfl⟩) (P.den_nonneg hx)
    rw [FractionalProgram.ratio_apply, div_mul_cancel₀ _ (P.den_ne hx)] at hr; linarith

/-- Root uniqueness and exact identification
`dinkelbachAux P lam = 0 ↔ lam = sInf (P.ratio '' K)`. -/
theorem existsUnique_dinkelbachAux_eq_zero (P : FractionalProgram X)
    (hKne : P.feasible.Nonempty) {m M : ℝ} (hm : 0 < m)
    (hden_lb : ∀ x ∈ P.feasible, m ≤ P.den x) (hden_ub : ∀ x ∈ P.feasible, P.den x ≤ M)
    (hbdd : BddBelow (P.ratio '' P.feasible)) :
    (∃! lam : ℝ, dinkelbachAux P lam = 0) ∧
      ∀ lam : ℝ, dinkelbachAux P lam = 0 ↔ lam = sInf (P.ratio '' P.feasible) := by
  have hanti := strictAnti_dinkelbachAux P hKne hm hden_lb
    (bddBelow_auxObj_of_bddBelow_ratio P hden_lb hden_ub hbdd)
  have hz := dinkelbachAux_sInf_ratio_eq_zero P hKne hm hden_lb hden_ub hbdd
  exact ⟨⟨_, hz, fun _ h ↦ hanti.injective (h.trans hz.symm)⟩,
    fun _ ↦ ⟨fun h ↦ hanti.injective (h.trans hz.symm), fun he ↦ he ▸ hz⟩⟩

theorem dinkelbachMaxAux_sub_bounds (P : FractionalProgram X)
    (hKne : P.feasible.Nonempty) {m M : ℝ}
    (hden_lb : ∀ x ∈ P.feasible, m ≤ P.den x) (hden_ub : ∀ x ∈ P.feasible, P.den x ≤ M)
    (hbdd : ∀ r, BddAbove ((fun x ↦ P.num x - r * P.den x) '' P.feasible))
    {lam mu : ℝ} (hle : lam ≤ mu) :
    m * (mu - lam) ≤ dinkelbachMaxAux P lam - dinkelbachMaxAux P mu ∧
      dinkelbachMaxAux P lam - dinkelbachMaxAux P mu ≤ M * (mu - lam) := by
  constructor
  · suffices h : dinkelbachMaxAux P mu ≤ dinkelbachMaxAux P lam - m * (mu - lam) by linarith
    rw [dinkelbachMaxAux_le_iff hKne (hbdd mu)]; intro x hx
    linarith [le_dinkelbachMaxAux_of_mem (hbdd lam) hx,
      mul_le_mul_of_nonneg_right (hden_lb x hx) (sub_nonneg.mpr hle)]
  · suffices h : dinkelbachMaxAux P lam ≤ dinkelbachMaxAux P mu + M * (mu - lam) by linarith
    rw [dinkelbachMaxAux_le_iff hKne (hbdd lam)]; intro x hx
    linarith [le_dinkelbachMaxAux_of_mem (hbdd mu) hx,
      mul_le_mul_of_nonneg_right (hden_ub x hx) (sub_nonneg.mpr hle)]

end ParametricValue

/-! ### 3. Exact Optimality Criterion Guarding `sInf` Totalization -/

section OptimalityCriterion

variable {X : Type u}

/-- **Exact Dinkelbach Optimality Criterion** guarding `sInf` totalization via `BddBelow`. -/
theorem dinkelbach_optimal_iff_root_zero (P : FractionalProgram X) {xStar : X}
    (hxStar : xStar ∈ P.feasible) : P.IsMinimizer xStar ↔
      BddBelow ((fun y ↦ P.num y - P.ratio xStar * P.den y) '' P.feasible) ∧
        dinkelbachAux P (P.ratio xStar) = 0 := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hbdd, hroot⟩ ↦ ⟨hxStar, isMinOn_iff.mpr fun y hy ↦ ?_⟩⟩
  · have hz : P.num xStar - P.ratio xStar * P.den xStar = 0 := by
      rw [FractionalProgram.ratio_apply, div_mul_cancel₀ _ (P.den_ne hxStar), sub_self]
    have haux : P.IsAuxMinimizer (P.ratio xStar) xStar := by
      rw [FractionalProgram.isAuxMinimizer_iff_sub]; refine ⟨hxStar, fun y hy ↦ ?_⟩
      have hle := hmin.ratio_le hy
      rw [FractionalProgram.ratio_apply P y, le_div_iff₀ (P.den_pos y hy)] at hle; linarith
    exact ⟨by simpa [Optimization.dinkelbachObj_def] using haux.isMinOn.bddBelow,
      by rw [haux.dinkelbachAux_eq, hz]⟩
  · have hle : 0 ≤ P.num y - P.ratio xStar * P.den y := hroot ▸ dinkelbachAux_le_of_mem hbdd hy
    change P.ratio xStar ≤ P.num y / P.den y; rw [le_div_iff₀ (P.den_pos y hy)]; linarith

theorem dinkelbach_isMinimizer_iff_mem_and_root_zero (P : FractionalProgram X) (xStar : X) :
    P.IsMinimizer xStar ↔ xStar ∈ P.feasible ∧
      BddBelow ((fun y ↦ P.num y - P.ratio xStar * P.den y) '' P.feasible) ∧
        dinkelbachAux P (P.ratio xStar) = 0 :=
  ⟨fun h ↦ ⟨h.mem, (dinkelbach_optimal_iff_root_zero P h.mem).mp h⟩,
    fun ⟨hx, h⟩ ↦ (dinkelbach_optimal_iff_root_zero P hx).mpr h⟩

theorem dinkelbach_optimal_iff_root_zero_of_bddBelow (P : FractionalProgram X) {xStar : X}
    (hxStar : xStar ∈ P.feasible)
    (hbdd : BddBelow ((fun y ↦ P.num y - P.ratio xStar * P.den y) '' P.feasible)) :
    P.IsMinimizer xStar ↔ dinkelbachAux P (P.ratio xStar) = 0 := by
  rw [dinkelbach_optimal_iff_root_zero P hxStar, and_iff_right hbdd]

theorem dinkelbach_optimal_iff_root_zero_of_isCompact [TopologicalSpace X]
    (P : FractionalProgram X) (hKc : IsCompact P.feasible)
    (hnum : ContinuousOn P.num P.feasible) (hden : ContinuousOn P.den P.feasible)
    {xStar : X} (hxStar : xStar ∈ P.feasible) :
    P.IsMinimizer xStar ↔ dinkelbachAux P (P.ratio xStar) = 0 :=
  dinkelbach_optimal_iff_root_zero_of_bddBelow P hxStar (by
    simpa [Optimization.dinkelbachObj_def] using
      Optimization.bddBelow_image_dinkelbachObj hKc hnum hden (P.ratio xStar))

theorem dinkelbach_optimal_of_root_zero (P : FractionalProgram X) {lam : ℝ} {xStar : X}
    (hroot : dinkelbachAux P lam = 0) (haux : P.IsAuxMinimizer lam xStar) :
    P.ratio xStar = lam ∧ P.IsMinimizer xStar :=
  have h := Optimization.isMinOn_div_of_dinkelbachVal_eq_zero P.den_pos hroot haux.1 haux.2
  ⟨h.1, haux.1, h.2⟩

theorem dinkelbach_max_optimal_iff_root_zero (P : FractionalProgram X) {xStar : X}
    (hxStar : xStar ∈ P.feasible) : P.IsMaximizer xStar ↔
      BddAbove ((fun y ↦ P.num y - P.ratio xStar * P.den y) '' P.feasible) ∧
        dinkelbachMaxAux P (P.ratio xStar) = 0 := by
  refine ⟨fun hmax ↦ ?_, fun ⟨hbdd, hroot⟩ ↦ ⟨hxStar, isMaxOn_iff.mpr fun y hy ↦ ?_⟩⟩
  · have hz : P.num xStar - P.ratio xStar * P.den xStar = 0 := by
      rw [FractionalProgram.ratio_apply, div_mul_cancel₀ _ (P.den_ne hxStar), sub_self]
    have haux : P.IsAuxMaximizer (P.ratio xStar) xStar := ⟨hxStar, isMaxOn_iff.mpr fun y hy ↦ by
      have hle := hmax.le_ratio hy
      rw [FractionalProgram.ratio_apply P y, div_le_iff₀ (P.den_pos y hy)] at hle; linarith [hz]⟩
    exact ⟨haux.2.bddAbove, by rw [haux.dinkelbachMaxAux_eq, hz]⟩
  · have hle : P.num y - P.ratio xStar * P.den y ≤ 0 := hroot ▸ le_dinkelbachMaxAux_of_mem hbdd hy
    change P.num y / P.den y ≤ P.ratio xStar; rw [div_le_iff₀ (P.den_pos y hy)]; linarith

end OptimalityCriterion

/-! ### 4. Convex-Concave Fractional Programming and Dinkelbach Monotonicity -/

section ConvexConcaveAndMonotone
section VectorSpaceConvexity
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
theorem convexOn_dinkelbachObj_of_convex_concave (P : FractionalProgram E)
    (hnum : ConvexOn ℝ P.feasible P.num) (hden : ConcaveOn ℝ P.feasible P.den)
    {lam : ℝ} (hlam : 0 ≤ lam) : ConvexOn ℝ P.feasible (fun x ↦ P.num x - lam * P.den x) :=
  hnum.sub (by simpa [smul_eq_mul] using hden.smul hlam)
private lemma quasiconvexOn_ratio_of_sub_convex (P : FractionalProgram E)
    (hconv : Convex ℝ P.feasible) (hsub : ∀ x ∈ P.feasible, ∀ y ∈ P.feasible,
      ConvexOn ℝ P.feasible (fun z ↦ P.num z - max (P.ratio x) (P.ratio y) * P.den z)) :
    QuasiconvexOn ℝ P.feasible P.ratio := by
  rw [quasiconvexOn_iff_le_max]; refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set t : ℝ := max (P.ratio x) (P.ratio y)
  have hfx : P.num x - t * P.den x ≤ 0 := by
    have hr := (div_le_iff₀ (P.den_pos x hx)).mp (le_max_left (P.ratio x) (P.ratio y)); linarith
  have hfy : P.num y - t * P.den y ≤ 0 := by
    have hr := (div_le_iff₀ (P.den_pos y hy)).mp (le_max_right (P.ratio x) (P.ratio y)); linarith
  have hle_c := (hsub x hx y hy).2 hx hy ha hb hab; simp only [smul_eq_mul] at hle_c
  have hnp : P.num (a • x + b • y) - t * P.den (a • x + b • y) ≤ 0 := hle_c.trans
    (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hfx, mul_nonpos_of_nonneg_of_nonpos hb hfy])
  rw [FractionalProgram.ratio_apply, div_le_iff₀ (P.den_pos _ (hconv hx hy ha hb hab))]; linarith
theorem quasiconvexOn_ratio_of_convex_concave_nonneg (P : FractionalProgram E)
    (hnum : ConvexOn ℝ P.feasible P.num) (hden : ConcaveOn ℝ P.feasible P.den)
    (hnum_nn : ∀ x ∈ P.feasible, 0 ≤ P.num x) : QuasiconvexOn ℝ P.feasible P.ratio :=
  quasiconvexOn_ratio_of_sub_convex P hnum.1 fun x hx _ _ ↦
    convexOn_dinkelbachObj_of_convex_concave P hnum hden
      ((div_nonneg (hnum_nn x hx) (P.den_nonneg hx)).trans (le_max_left _ _))
theorem quasiconvexOn_ratio_of_convex_affine (P : FractionalProgram E)
    (hnum : ConvexOn ℝ P.feasible P.num)
    (hden_conv : ConvexOn ℝ P.feasible P.den) (hden_conc : ConcaveOn ℝ P.feasible P.den) :
    QuasiconvexOn ℝ P.feasible P.ratio :=
  quasiconvexOn_ratio_of_sub_convex P hnum.1 fun x _ y _ ↦ by
    rcases le_total 0 (max (P.ratio x) (P.ratio y)) with hnn | hnp
    · exact convexOn_dinkelbachObj_of_convex_concave P hnum hden_conc hnn
    · exact (hnum.add (by simpa [smul_eq_mul] using hden_conv.smul (neg_nonneg.mpr hnp))).congr
        fun z _ ↦ by dsimp [FractionalProgram.ratio]; ring
theorem quasiconvexOn_ratio_of_convex_affineMap (P : FractionalProgram E)
    (hnum : ConvexOn ℝ P.feasible P.num) (d : E →ᵃ[ℝ] ℝ)
    (hd : ∀ x ∈ P.feasible, P.den x = d x) : QuasiconvexOn ℝ P.feasible P.ratio :=
  quasiconvexOn_ratio_of_convex_affine P hnum
    (((convexOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))).comp_affineMap d).subset
      (Set.subset_univ _) hnum.1 |>.congr fun x hx ↦ (hd x hx).symm)
    (((concaveOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))).comp_affineMap d).subset
      (Set.subset_univ _) hnum.1 |>.congr fun x hx ↦ (hd x hx).symm)
theorem quasiconcaveOn_ratio_of_concave_convex_nonneg (P : FractionalProgram E)
    (hnum : ConcaveOn ℝ P.feasible P.num) (hden : ConvexOn ℝ P.feasible P.den)
    (hnum_nn : ∀ x ∈ P.feasible, 0 ≤ P.num x) : QuasiconcaveOn ℝ P.feasible P.ratio := by
  rw [quasiconcaveOn_iff_min_le]; refine ⟨hnum.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set t : ℝ := min (P.ratio x) (P.ratio y)
  have htx : 0 ≤ t := le_min (div_nonneg (hnum_nn x hx) (P.den_nonneg hx))
    (div_nonneg (hnum_nn y hy) (P.den_nonneg hy))
  have hfx : 0 ≤ P.num x - t * P.den x :=
    by have hr := (le_div_iff₀ (P.den_pos x hx)).mp (min_le_left (P.ratio x) (P.ratio y)); linarith
  have hfy : 0 ≤ P.num y - t * P.den y :=
    by have hr := (le_div_iff₀ (P.den_pos y hy)).mp (min_le_right (P.ratio x) (P.ratio y)); linarith
  have hge := (hnum.sub (by simpa [smul_eq_mul] using hden.smul htx)).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hge
  have hnn : 0 ≤ P.num (a • x + b • y) - t * P.den (a • x + b • y) :=
    (add_nonneg (mul_nonneg ha hfx) (mul_nonneg hb hfy)).trans hge
  rw [FractionalProgram.ratio_apply, le_div_iff₀ (P.den_pos _ (hnum.1 hx hy ha hb hab))]; linarith
end VectorSpaceConvexity

section SequenceMonotonicity
variable {X : Type u}
theorem dinkelbachSeq_antitone (P : FractionalProgram X) {x : ℕ → X} {r : ℕ → ℝ}
    (hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r)
    (hx0 : x 0 ∈ P.feasible) (hr0 : r 0 = P.ratio (x 0)) : Antitone r :=
  hseq.antitone P.den_pos ⟨x 0, hx0, hr0.symm.le⟩
theorem dinkelbachSeq_aux_monotone (P : FractionalProgram X) {x : ℕ → X} {r : ℕ → ℝ}
    (hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r)
    (hx0 : x 0 ∈ P.feasible) (hr0 : r 0 = P.ratio (x 0)) :
    Monotone (fun k ↦ dinkelbachAux P (r k)) := by
  have hanti := dinkelbachSeq_antitone P hseq hx0 hr0; refine monotone_nat_of_le_succ fun k ↦ ?_
  have hmk : P.IsAuxMinimizer (r k) (x (k + 1)) := ⟨hseq.mem_succ k, hseq.isMinOn_succ k⟩
  have hmk1 : P.IsAuxMinimizer (r (k + 1)) (x (k + 2)) :=
    ⟨hseq.mem_succ (k + 1), hseq.isMinOn_succ (k + 1)⟩
  rw [hmk.dinkelbachAux_eq, hmk1.dinkelbachAux_eq]
  linarith [hmk.le (hseq.mem_succ (k + 1)),
    mul_le_mul_of_nonneg_right (hanti (Nat.le_succ k)) (P.den_nonneg (hseq.mem_succ (k + 1)))]
theorem dinkelbachSeq_aux_nonpos (P : FractionalProgram X) {x : ℕ → X} {r : ℕ → ℝ}
    (hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r)
    (hx0 : x 0 ∈ P.feasible) (hr0 : r 0 = P.ratio (x 0)) (k : ℕ) : dinkelbachAux P (r k) ≤ 0 :=
  hseq.dinkelbachVal_nonpos P.den_pos ⟨x 0, hx0, hr0.symm.le⟩ k

/-- **Schaible's Denominator Monotonicity**. -/
theorem dinkelbachSeq_den_antitone_of_lt (P : FractionalProgram X) {x : ℕ → X} {r : ℕ → ℝ}
    (hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r)
    (k : ℕ) (hlt : r (k + 1) < r k) : P.den (x (k + 2)) ≤ P.den (x (k + 1)) := by
  have h1 := hseq.isMinOn_succ k (hseq.mem_succ (k + 1))
  have h2 := hseq.isMinOn_succ (k + 1) (hseq.mem_succ k)
  simp only [Set.mem_ofPred_eq, Optimization.dinkelbachObj_apply] at h1 h2
  linarith [nonneg_of_mul_nonneg_right
    (show 0 ≤ (r k - r (k + 1)) * (P.den (x (k + 1)) - P.den (x (k + 2))) by linarith)
    (sub_pos.mpr hlt)]
end SequenceMonotonicity

section CombinedConvexMonotone
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- **Convex-Concave Fractional Programming & Dinkelbach Monotonicity**. -/
theorem dinkelbach_convexConcave_monotone (P : FractionalProgram E)
    (hnum : ConvexOn ℝ P.feasible P.num) (hden : ConcaveOn ℝ P.feasible P.den)
    (hnum_nn : ∀ x ∈ P.feasible, 0 ≤ P.num x)
    {x : ℕ → E} {r : ℕ → ℝ} (hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r)
    (hx0 : x 0 ∈ P.feasible) (hr0 : r 0 = P.ratio (x 0)) :
    (∀ lam : ℝ, 0 ≤ lam → ConvexOn ℝ P.feasible (fun y ↦ P.num y - lam * P.den y)) ∧
      QuasiconvexOn ℝ P.feasible P.ratio ∧ Antitone r ∧
      Monotone (fun k ↦ dinkelbachAux P (r k)) ∧ (∀ k, dinkelbachAux P (r k) ≤ 0) ∧
      (∀ k, r (k + 1) < r k → P.den (x (k + 2)) ≤ P.den (x (k + 1))) :=
  ⟨fun _ hlam ↦ convexOn_dinkelbachObj_of_convex_concave P hnum hden hlam,
    quasiconvexOn_ratio_of_convex_concave_nonneg P hnum hden hnum_nn,
    dinkelbachSeq_antitone P hseq hx0 hr0, dinkelbachSeq_aux_monotone P hseq hx0 hr0,
    dinkelbachSeq_aux_nonpos P hseq hx0 hr0, dinkelbachSeq_den_antitone_of_lt P hseq⟩
end CombinedConvexMonotone
end ConvexConcaveAndMonotone

/-! ### 5. Schaible (1976) Q-Linear and Q-Superlinear Convergence -/

section SuperlinearConvergence
section AlgebraicRates
variable {X : Type u}

theorem dinkelbachIter_oneStep_contraction (P : FractionalProgram X)
    {x : ℕ → X} {r : ℕ → ℝ} (hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r)
    {xStar : X} (hxStar : P.IsMinimizer xStar) (k : ℕ) :
    0 ≤ r (k + 1) - P.ratio xStar ∧ r (k + 1) - P.ratio xStar ≤
        (1 - P.den xStar / P.den (x (k + 1))) * (r k - P.ratio xStar) := by
  have hmin_k1 : P.ratio xStar ≤ r (k + 1) := by
    rw [hseq.ratio_succ k]; exact hxStar.ratio_le (hseq.mem_succ k)
  have hc := hseq.iter_sub_le_mul_one_sub_div P.den_pos hxStar.mem k
  rw [← FractionalProgram.ratio_apply P xStar, mul_comm] at hc; exact ⟨sub_nonneg.mpr hmin_k1, hc⟩

theorem dinkelbachIter_qLinear_bound (P : FractionalProgram X)
    {m M : ℝ} (hm : 0 < m)
    (hden_lb : ∀ y ∈ P.feasible, m ≤ P.den y) (hden_ub : ∀ y ∈ P.feasible, P.den y ≤ M)
    {x : ℕ → X} {r : ℕ → ℝ} (hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r)
    {xStar : X} (hxStar : P.IsMinimizer xStar) (hr0 : P.ratio xStar ≤ r 0) (k : ℕ) :
    r k - P.ratio xStar ≤ (1 - m / M) ^ k * (r 0 - P.ratio xStar) := by
  have hmM := (hden_lb xStar hxStar.mem).trans (hden_ub xStar hxStar.mem)
  have hq : 0 ≤ 1 - m / M := sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le hm hmM)).mpr hmM)
  have hnn : ∀ j, 0 ≤ r j - P.ratio xStar := fun j ↦ match j with
    | 0 => sub_nonneg.mpr hr0 | n + 1 => (dinkelbachIter_oneStep_contraction P hseq hxStar n).1
  induction k with
  | zero => simp
  | succ j ih =>
    have hlb := div_le_div₀ (P.den_nonneg hxStar.mem) (hden_lb xStar hxStar.mem)
      (P.den_pos _ (hseq.mem_succ j)) (hden_ub _ (hseq.mem_succ j))
    exact (dinkelbachIter_oneStep_contraction P hseq hxStar j).2.trans
      ((mul_le_mul_of_nonneg_right (sub_le_sub_left hlb 1) (hnn j)).trans
        ((mul_le_mul_of_nonneg_left ih hq).trans (by ring_nf; rfl)))

/-- **Schaible (1976) Q-superlinear convergence**. -/
theorem dinkelbachIter_qSuperlinear (P : FractionalProgram X)
    {x : ℕ → X} {r : ℕ → ℝ} (hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r)
    {xStar : X} (hxStar : P.IsMinimizer xStar)
    (htend : Tendsto (fun k ↦ P.den (x (k + 1))) atTop (𝓝 (P.den xStar))) :
    (∀ ε > 0, ∀ᶠ k in atTop, r (k + 1) - P.ratio xStar ≤ ε * (r k - P.ratio xStar)) ∧
      ((∀ k, r k ≠ P.ratio xStar) →
        Tendsto (fun k ↦ (r (k + 1) - P.ratio xStar) / (r k - P.ratio xStar)) atTop (𝓝 0)) := by
  have hfac : Tendsto (fun k ↦ 1 - P.den xStar / P.den (x (k + 1))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k ↦ P.den xStar / P.den (x (k + 1))) atTop (𝓝 1) := by
      rw [← div_self (P.den_ne hxStar.mem)]
      exact tendsto_const_nhds.div htend (P.den_ne hxStar.mem)
    rw [← sub_self (1 : ℝ)]; exact tendsto_const_nhds.sub hdiv
  refine ⟨fun ε hε ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hfac (Iio_mem_nhds hε))
    refine eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
    cases k with
    | zero => omega
    | succ m =>
      exact (dinkelbachIter_oneStep_contraction P hseq hxStar (m + 1)).2.trans
        (mul_le_mul_of_nonneg_right (hN (m + 1) (by omega)).le
          (dinkelbachIter_oneStep_contraction P hseq hxStar m).1)
  · rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_add_atTop_iff_nat 1).mpr hfac) (fun m ↦ div_nonneg
        (dinkelbachIter_oneStep_contraction P hseq hxStar (m + 1)).1
        (dinkelbachIter_oneStep_contraction P hseq hxStar m).1) fun m ↦
      (div_le_iff₀ (lt_of_le_of_ne (dinkelbachIter_oneStep_contraction P hseq hxStar m).1
        (Ne.symm (sub_ne_zero.mpr (hne (m + 1)))))).mpr
        (dinkelbachIter_oneStep_contraction P hseq hxStar (m + 1)).2

end AlgebraicRates

section TopologicalUniqueMinimizer

variable {X : Type u} [TopologicalSpace X]

theorem tendsto_dinkelbachIter_of_isCompact_unique (P : FractionalProgram X)
    (hKc : IsCompact P.feasible)
    (hnum : ContinuousOn P.num P.feasible) (hden : ContinuousOn P.den P.feasible)
    {xStar : X} (hxStar : P.IsMinimizer xStar) (huniq : ∀ y, P.IsMinimizer y → y = xStar)
    {x : ℕ → X} {r : ℕ → ℝ} (hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r) :
    Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xStar) := by
  have htend_r := Optimization.tendsto_of_isDinkelbachSeq_of_isLeast ⟨xStar, hxStar.mem⟩ hKc
    hnum hden P.den_pos hseq hxStar.isLeast
  have htend_rat : Tendsto (fun k ↦ P.ratio (x (k + 1))) atTop (𝓝 (P.ratio xStar)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr htend_r).congr fun k ↦
      FractionalProgram.ratio_apply P (x (k + 1)) ▸ hseq.ratio_succ k
  rw [tendsto_nhds]; intro U hU hxU; set K' : Set X := P.feasible \ U
  rcases K'.eq_empty_or_nonempty with hK'e | hK'ne
  · exact Filter.Eventually.of_forall fun k ↦ by_contra fun hn ↦
      by have hk : x (k + 1) ∈ K' := ⟨hseq.mem_succ k, hn⟩; rwa [hK'e] at hk
  · obtain ⟨y₀, hy₀, hy₀_min⟩ := (hKc.diff hU).exists_isMinOn hK'ne
      ((hnum.div₀ hden fun y hy ↦ P.den_ne hy).mono Set.sdiff_subset)
    have hlt : P.ratio xStar < P.ratio y₀ := lt_of_le_of_ne (hxStar.ratio_le hy₀.1) fun heq ↦
      hy₀.2 (huniq y₀ ⟨hy₀.1, isMinOn_iff.mpr fun _ hz ↦ heq ▸ hxStar.ratio_le hz⟩ ▸ hxU)
    filter_upwards [htend_rat (Iio_mem_nhds hlt)] with k hk
    exact by_contra fun hn ↦ absurd hk (not_lt.mpr (hy₀_min ⟨hseq.mem_succ k, hn⟩))

theorem dinkelbachIter_qSuperlinear_of_isCompact_unique (P : FractionalProgram X)
    (hKc : IsCompact P.feasible)
    (hnum : ContinuousOn P.num P.feasible) (hden : ContinuousOn P.den P.feasible)
    {xStar : X} (hxStar : P.IsMinimizer xStar) (huniq : ∀ y, P.IsMinimizer y → y = xStar)
    {x : ℕ → X} {r : ℕ → ℝ} (hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r) :
    Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xStar) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, r (k + 1) - P.ratio xStar ≤ ε * (r k - P.ratio xStar)) ∧
      ((∀ k, r k ≠ P.ratio xStar) →
        Tendsto (fun k ↦ (r (k + 1) - P.ratio xStar) / (r k - P.ratio xStar)) atTop (𝓝 0)) :=
  have hx := tendsto_dinkelbachIter_of_isCompact_unique P hKc hnum hden hxStar huniq hseq
  ⟨hx, dinkelbachIter_qSuperlinear P hseq hxStar
    ((hden xStar hxStar.mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hx (Filter.Eventually.of_forall hseq.mem_succ)))⟩

end TopologicalUniqueMinimizer

end SuperlinearConvergence

/-! ### 6. Generalized Jagannathan–Crouzeix Minimax Fractional Programs -/

section GeneralizedFractional

/-- Generalized minimax fractional program $\inf_{x \in K} \max_{i \in I} f_i(x)/g_i(x)$. -/
@[ext] structure GeneralizedFractionalProgram (X : Type u) (I : Type v) where
  /-- Feasible set `K ⊆ X`. -/ feasible : Set X
  /-- Indexed numerator functions `f_i : X → ℝ`. -/ num : I → X → ℝ
  /-- Indexed denominator functions `g_i : X → ℝ`. -/ den : I → X → ℝ
  /-- Positivity of every denominator `g_i x > 0` on `K`. -/
  den_pos : ∀ i, ∀ x ∈ feasible, 0 < den i x

namespace GeneralizedFractionalProgram
variable {X : Type u} {I : Type v}
theorem den_ne (P : GeneralizedFractionalProgram X I) (i : I) {x : X} (hx : x ∈ P.feasible) :
    P.den i x ≠ 0 := (P.den_pos i x hx).ne'
theorem den_nonneg (P : GeneralizedFractionalProgram X I) (i : I) {x : X} (hx : x ∈ P.feasible) :
    0 ≤ P.den i x := (P.den_pos i x hx).le

section FintypeAPI
variable [Fintype I] [Nonempty I]

/-- Pointwise worst-case ratio `max_{i ∈ I} num i x / den i x`. -/
noncomputable def maxRatio (P : GeneralizedFractionalProgram X I) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ P.num i x / P.den i x
theorem maxRatio_def (P : GeneralizedFractionalProgram X I) : P.maxRatio =
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ P.num i x / P.den i x := by rfl
@[simp, grind =] theorem maxRatio_apply (P : GeneralizedFractionalProgram X I) (x : X) :
    P.maxRatio x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ P.num i x / P.den i x := by rfl
theorem le_maxRatio (P : GeneralizedFractionalProgram X I) (x : X) (i : I) :
    P.num i x / P.den i x ≤ P.maxRatio x :=
  Finset.le_sup' (fun j ↦ P.num j x / P.den j x) (Finset.mem_univ i)
theorem maxRatio_le_iff {P : GeneralizedFractionalProgram X I} {x : X} {c : ℝ} :
    P.maxRatio x ≤ c ↔ ∀ i, P.num i x / P.den i x ≤ c := by
  rw [maxRatio_apply, Finset.sup'_le_iff]; simp
theorem maxRatio_lt_iff {P : GeneralizedFractionalProgram X I} {x : X} {c : ℝ} :
    P.maxRatio x < c ↔ ∀ i, P.num i x / P.den i x < c := by
  rw [maxRatio_apply, Finset.sup'_lt_iff]; simp
theorem exists_eq_maxRatio (P : GeneralizedFractionalProgram X I) (x : X) :
    ∃ i, P.maxRatio x = P.num i x / P.den i x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ P.num j x / P.den j x)
  ⟨i, hi⟩

/-- Global minimizer predicate for `P.maxRatio` over `P.feasible`. -/
def IsGenMinimizer (P : GeneralizedFractionalProgram X I) (x : X) : Prop :=
  x ∈ P.feasible ∧ IsMinOn P.maxRatio P.feasible x
theorem isGenMinimizer_def (P : GeneralizedFractionalProgram X I) :
    P.IsGenMinimizer = fun x ↦ x ∈ P.feasible ∧ IsMinOn P.maxRatio P.feasible x := by rfl
@[simp, grind =] theorem isGenMinimizer_iff (P : GeneralizedFractionalProgram X I) (x : X) :
    P.IsGenMinimizer x ↔ x ∈ P.feasible ∧ IsMinOn P.maxRatio P.feasible x := by rfl

/-- Parametric Dinkelbach margin `max_{i ∈ I} (num i x - lam * den i x)`. -/
noncomputable def genMargin (P : GeneralizedFractionalProgram X I) (lam : ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ P.num i x - lam * P.den i x
theorem genMargin_def (P : GeneralizedFractionalProgram X I) (lam : ℝ) : P.genMargin lam =
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ P.num i x - lam * P.den i x := by rfl
@[simp, grind =] theorem genMargin_apply (P : GeneralizedFractionalProgram X I) (lam : ℝ) (x : X) :
    P.genMargin lam x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ P.num i x - lam * P.den i x := by rfl
theorem le_genMargin (P : GeneralizedFractionalProgram X I) (lam : ℝ) (x : X) (i : I) :
    P.num i x - lam * P.den i x ≤ P.genMargin lam x :=
  Finset.le_sup' (fun j ↦ P.num j x - lam * P.den j x) (Finset.mem_univ i)
theorem genMargin_le_iff {P : GeneralizedFractionalProgram X I} {lam : ℝ} {x : X} {c : ℝ} :
    P.genMargin lam x ≤ c ↔ ∀ i, P.num i x - lam * P.den i x ≤ c := by
  rw [genMargin_apply, Finset.sup'_le_iff]; simp
theorem genMargin_lt_iff {P : GeneralizedFractionalProgram X I} {lam : ℝ} {x : X} {c : ℝ} :
    P.genMargin lam x < c ↔ ∀ i, P.num i x - lam * P.den i x < c := by
  rw [genMargin_apply, Finset.sup'_lt_iff]; simp
theorem exists_eq_genMargin (P : GeneralizedFractionalProgram X I) (lam : ℝ) (x : X) :
    ∃ i, P.genMargin lam x = P.num i x - lam * P.den i x :=
  let ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ P.num j x - lam * P.den j x)
  ⟨i, hi⟩
theorem genMargin_nonpos_iff {P : GeneralizedFractionalProgram X I} {lam : ℝ} {x : X}
    (hx : x ∈ P.feasible) : P.genMargin lam x ≤ 0 ↔ P.maxRatio x ≤ lam := by
  rw [genMargin_le_iff, maxRatio_le_iff]
  exact forall_congr' fun i ↦ by rw [sub_nonpos, div_le_iff₀ (P.den_pos i x hx)]
theorem genMargin_lt_zero_iff {P : GeneralizedFractionalProgram X I} {lam : ℝ} {x : X}
    (hx : x ∈ P.feasible) : P.genMargin lam x < 0 ↔ P.maxRatio x < lam := by
  rw [genMargin_lt_iff, maxRatio_lt_iff]
  exact forall_congr' fun i ↦ by rw [sub_neg, div_lt_iff₀ (P.den_pos i x hx)]
theorem genMargin_nonneg_iff {P : GeneralizedFractionalProgram X I} {lam : ℝ} {x : X}
    (hx : x ∈ P.feasible) : 0 ≤ P.genMargin lam x ↔ lam ≤ P.maxRatio x := by
  rw [← not_lt, genMargin_lt_zero_iff hx, not_lt]
theorem genMargin_self {P : GeneralizedFractionalProgram X I} {x : X} (hx : x ∈ P.feasible) :
    P.genMargin (P.maxRatio x) x = 0 :=
  le_antisymm ((genMargin_nonpos_iff hx).mpr le_rfl) ((genMargin_nonneg_iff hx).mpr le_rfl)
end FintypeAPI
end GeneralizedFractionalProgram

section GenValueAndConvergence
variable {X : Type u} {I : Type v} [Fintype I] [Nonempty I]

/-- Generalized Dinkelbach auxiliary value `inf_{x ∈ K} max_{i ∈ I} (num i x - lam * den i x)`. -/
noncomputable def genDinkelbachAux (P : GeneralizedFractionalProgram X I) (lam : ℝ) : ℝ :=
  sInf (P.genMargin lam '' P.feasible)
theorem genDinkelbachAux_def (P : GeneralizedFractionalProgram X I) :
    genDinkelbachAux P = fun lam ↦ sInf (P.genMargin lam '' P.feasible) := by rfl
@[simp, grind =] theorem genDinkelbachAux_apply (P : GeneralizedFractionalProgram X I) (lam : ℝ) :
    genDinkelbachAux P lam = sInf (P.genMargin lam '' P.feasible) := by rfl
theorem genDinkelbachAux_le_of_mem {P : GeneralizedFractionalProgram X I} {lam : ℝ}
    (hbdd : BddBelow (P.genMargin lam '' P.feasible)) {x : X} (hx : x ∈ P.feasible) :
    genDinkelbachAux P lam ≤ P.genMargin lam x := csInf_le hbdd ⟨x, hx, rfl⟩
theorem le_genDinkelbachAux_iff {P : GeneralizedFractionalProgram X I} {lam c : ℝ}
    (hKne : P.feasible.Nonempty) (hbdd : BddBelow (P.genMargin lam '' P.feasible)) :
    c ≤ genDinkelbachAux P lam ↔ ∀ x ∈ P.feasible, c ≤ P.genMargin lam x := by
  rw [genDinkelbachAux_apply, le_csInf_iff hbdd (hKne.image _)]; simp

/-- **Generalized Dinkelbach Optimality Criterion** (guarding `sInf` totalization). -/
theorem genDinkelbach_optimal_iff_root_zero (P : GeneralizedFractionalProgram X I)
    {xStar : X} (hxStar : xStar ∈ P.feasible) : P.IsGenMinimizer xStar ↔
      BddBelow (P.genMargin (P.maxRatio xStar) '' P.feasible) ∧
        genDinkelbachAux P (P.maxRatio xStar) = 0 := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hbdd, hroot⟩ ↦ ⟨hxStar, isMinOn_iff.mpr fun y hy ↦
    (P.genMargin_nonneg_iff hy).mp (hroot ▸ genDinkelbachAux_le_of_mem hbdd hy)⟩⟩
  have hleast : IsLeast (P.genMargin (P.maxRatio xStar) '' P.feasible) 0 :=
    ⟨⟨xStar, hxStar, P.genMargin_self hxStar⟩,
      by rintro _ ⟨y, hy, rfl⟩; exact (P.genMargin_nonneg_iff hy).mpr (hmin.2 hy)⟩
  exact ⟨hleast.bddBelow, by rw [genDinkelbachAux_apply, hleast.csInf_eq]⟩

theorem genDinkelbach_optimal_iff_root_zero_of_bddBelow (P : GeneralizedFractionalProgram X I)
    {xStar : X} (hxStar : xStar ∈ P.feasible)
    (hbdd : BddBelow (P.genMargin (P.maxRatio xStar) '' P.feasible)) :
    P.IsGenMinimizer xStar ↔ genDinkelbachAux P (P.maxRatio xStar) = 0 := by
  rw [genDinkelbach_optimal_iff_root_zero P hxStar, and_iff_right hbdd]

theorem genDinkelbach_optimal_iff_root_zero_of_isCompact [TopologicalSpace X]
    (P : GeneralizedFractionalProgram X I) (hKc : IsCompact P.feasible)
    (hnum : ∀ i, ContinuousOn (P.num i) P.feasible)
    (hden : ∀ i, ContinuousOn (P.den i) P.feasible)
    {xStar : X} (hxStar : xStar ∈ P.feasible) :
    P.IsGenMinimizer xStar ↔ genDinkelbachAux P (P.maxRatio xStar) = 0 :=
  genDinkelbach_optimal_iff_root_zero_of_bddBelow P hxStar (hKc.image_of_continuousOn
    ((Finset.sup'_induction Finset.univ_nonempty
      (fun i y ↦ P.num i y - P.maxRatio xStar * P.den i y)
      (p := fun g : X → ℝ ↦ ContinuousOn g P.feasible) (fun _ hf _ hg ↦ hf.sup hg)
      (fun i _ ↦ (hnum i).sub (continuousOn_const.mul (hden i)))).congr fun y _ ↦
        by rw [P.genMargin_apply, Finset.sup'_apply])).bddBelow

private lemma genDinkelbachAux_sub_lb (P : GeneralizedFractionalProgram X I)
    (hKne : P.feasible.Nonempty) {m : ℝ} (hden_lb : ∀ i, ∀ x ∈ P.feasible, m ≤ P.den i x)
    (hbdd : ∀ r, BddBelow (P.genMargin r '' P.feasible)) {lam mu : ℝ} (hle : lam ≤ mu) :
    m * (mu - lam) ≤ genDinkelbachAux P lam - genDinkelbachAux P mu := by
  suffices h : genDinkelbachAux P mu + m * (mu - lam) ≤ genDinkelbachAux P lam by linarith
  rw [le_genDinkelbachAux_iff hKne (hbdd lam)]; intro x hx
  obtain ⟨i₁, hi₁⟩ := P.exists_eq_genMargin mu x
  linarith [genDinkelbachAux_le_of_mem (hbdd mu) hx, P.le_genMargin lam x i₁,
    mul_le_mul_of_nonneg_right (hden_lb i₁ x hx) (sub_nonneg.mpr hle), hi₁]

theorem genDinkelbachAux_sub_bounds (P : GeneralizedFractionalProgram X I)
    (hKne : P.feasible.Nonempty) {m M : ℝ}
    (hden_lb : ∀ i, ∀ x ∈ P.feasible, m ≤ P.den i x)
    (hden_ub : ∀ i, ∀ x ∈ P.feasible, P.den i x ≤ M)
    (hbdd : ∀ r, BddBelow (P.genMargin r '' P.feasible)) {lam mu : ℝ} (hle : lam ≤ mu) :
    m * (mu - lam) ≤ genDinkelbachAux P lam - genDinkelbachAux P mu ∧
      genDinkelbachAux P lam - genDinkelbachAux P mu ≤ M * (mu - lam) := by
  refine ⟨genDinkelbachAux_sub_lb P hKne hden_lb hbdd hle, ?_⟩
  suffices h : genDinkelbachAux P lam - M * (mu - lam) ≤ genDinkelbachAux P mu by linarith
  rw [le_genDinkelbachAux_iff hKne (hbdd mu)]; intro x hx
  obtain ⟨i₀, hi₀⟩ := P.exists_eq_genMargin lam x
  linarith [genDinkelbachAux_le_of_mem (hbdd lam) hx, P.le_genMargin mu x i₀,
    mul_le_mul_of_nonneg_right (hden_ub i₀ x hx) (sub_nonneg.mpr hle), hi₀]

theorem strictAnti_genDinkelbachAux (P : GeneralizedFractionalProgram X I)
    (hKne : P.feasible.Nonempty) {m : ℝ} (hm : 0 < m)
    (hden_lb : ∀ i, ∀ x ∈ P.feasible, m ≤ P.den i x)
    (hbdd : ∀ r, BddBelow (P.genMargin r '' P.feasible)) : StrictAnti (genDinkelbachAux P) :=
  fun _ _ hlt ↦ by
    linarith [genDinkelbachAux_sub_lb P hKne hden_lb hbdd hlt.le, mul_pos hm (sub_pos.mpr hlt)]

theorem lipschitzWith_genDinkelbachAux (P : GeneralizedFractionalProgram X I)
    {M : ℝ} (hM : 0 ≤ M) (hden_ub : ∀ i, ∀ x ∈ P.feasible, P.den i x ≤ M)
    (hbdd : ∀ r, BddBelow (P.genMargin r '' P.feasible)) :
    LipschitzWith ⟨M, hM⟩ (genDinkelbachAux P) := by
  refine LipschitzWith.of_le_add_mul ⟨M, hM⟩ fun (lam mu : ℝ) ↦ ?_
  change genDinkelbachAux P lam ≤ genDinkelbachAux P mu + M * dist lam mu
  rcases P.feasible.eq_empty_or_nonempty with hEmp | hKne
  · simp only [genDinkelbachAux_apply, hEmp, Set.image_empty, Real.sInf_empty]
    linarith [mul_nonneg hM (dist_nonneg : 0 ≤ dist lam mu)]
  · rcases le_total lam mu with hle | hle
    · have hb := (genDinkelbachAux_sub_bounds P hKne (fun i _ hx ↦ P.den_nonneg i hx)
        hden_ub hbdd hle).2
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at *; linarith
    · have hb := (genDinkelbachAux_sub_bounds P hKne (fun i _ hx ↦ P.den_nonneg i hx)
        hden_ub hbdd hle).1
      linarith [mul_nonneg hM (dist_nonneg : 0 ≤ dist lam mu)]

theorem continuous_genDinkelbachAux (P : GeneralizedFractionalProgram X I)
    {M : ℝ} (hM : 0 ≤ M) (hden_ub : ∀ i, ∀ x ∈ P.feasible, P.den i x ≤ M)
    (hbdd : ∀ r, BddBelow (P.genMargin r '' P.feasible)) : Continuous (genDinkelbachAux P) :=
  (lipschitzWith_genDinkelbachAux P hM hden_ub hbdd).continuous

theorem quasiconcaveOn_genDinkelbachAux (P : GeneralizedFractionalProgram X I)
    (hKne : P.feasible.Nonempty) (hbdd : ∀ r, BddBelow (P.genMargin r '' P.feasible)) :
    QuasiconcaveOn ℝ Set.univ (genDinkelbachAux P) := by
  refine Antitone.quasiconcaveOn fun lam mu hle ↦ ?_
  rw [le_genDinkelbachAux_iff hKne (hbdd lam)]; intro x hx
  refine (genDinkelbachAux_le_of_mem (hbdd mu) hx).trans ?_
  rw [GeneralizedFractionalProgram.genMargin_le_iff]; intro i
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hle (P.den_nonneg i hx)) (P.num i x)).trans
    (P.le_genMargin lam x i)

/-- Concavity of `genDinkelbachAux P` when all denominators coincide pointwise on `P.feasible`
(see `not_concaveOn_genDinkelbachAux_witness` for non-uniform sharpness). -/
theorem concaveOn_genDinkelbachAux (P : GeneralizedFractionalProgram X I)
    (hKne : P.feasible.Nonempty) (hden_eq : ∀ i j, ∀ x ∈ P.feasible, P.den i x = P.den j x)
    (hbdd : ∀ r, BddBelow (P.genMargin r '' P.feasible)) :
    ConcaveOn ℝ Set.univ (genDinkelbachAux P) := by
  classical
  let i₀ : I := Classical.arbitrary I
  let P₀ : FractionalProgram X :=
    { feasible := P.feasible, num := fun x ↦ Finset.univ.sup' Finset.univ_nonempty (P.num · x)
      den := P.den i₀, den_pos := P.den_pos i₀ }
  have hm_eq : ∀ lam, ∀ x ∈ P.feasible, P.genMargin lam x = P₀.num x - lam * P₀.den x := by
    intro lam x hx; refine le_antisymm ?_ ?_
    · rw [GeneralizedFractionalProgram.genMargin_le_iff]; intro i; rw [hden_eq i i₀ x hx]
      exact sub_le_sub_right (Finset.le_sup' (fun j ↦ P.num j x) (Finset.mem_univ i)) _
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ P.num j x)
      change Finset.univ.sup' Finset.univ_nonempty (fun j ↦ P.num j x) - lam * P.den i₀ x ≤ _
      rw [hi, ← hden_eq i i₀ x hx]; exact P.le_genMargin lam x i
  have him_eq : ∀ r, (fun x ↦ P₀.num x - r * P₀.den x) '' P₀.feasible =
      P.genMargin r '' P.feasible := fun r ↦ Set.ext fun _ ↦
    ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hm_eq r x hx⟩,
     by rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hm_eq r x hx).symm⟩⟩
  rw [show genDinkelbachAux P = dinkelbachAux P₀ by
    ext lam; rw [genDinkelbachAux_apply, dinkelbachAux_eq_sInf, him_eq lam]]
  exact concaveOn_dinkelbachAux P₀ hKne fun r ↦ him_eq r ▸ hbdd r

private lemma quasiconvexOn_maxRatio_of_each {E : Type u} [AddCommGroup E] [Module ℝ E]
    (P : GeneralizedFractionalProgram E I) (hconv : Convex ℝ P.feasible)
    (hq : ∀ i, QuasiconvexOn ℝ P.feasible fun x ↦ P.num i x / P.den i x) :
    QuasiconvexOn ℝ P.feasible P.maxRatio := by
  rw [quasiconvexOn_iff_le_max]; refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [GeneralizedFractionalProgram.maxRatio_le_iff]
  exact fun i ↦ ((quasiconvexOn_iff_le_max.mp (hq i)).2 hx hy ha hb hab).trans
    (max_le_max (P.le_maxRatio x i) (P.le_maxRatio y i))

theorem quasiconvexOn_maxRatio {E : Type u} [AddCommGroup E] [Module ℝ E]
    (P : GeneralizedFractionalProgram E I) (hconv : Convex ℝ P.feasible)
    (hnum : ∀ i, ConvexOn ℝ P.feasible (P.num i)) (hden : ∀ i, ConcaveOn ℝ P.feasible (P.den i))
    (hnum_nn : ∀ i, ∀ x ∈ P.feasible, 0 ≤ P.num i x) : QuasiconvexOn ℝ P.feasible P.maxRatio :=
  quasiconvexOn_maxRatio_of_each P hconv fun i ↦
    quasiconvexOn_ratio_of_convex_concave_nonneg ⟨P.feasible, P.num i, P.den i, P.den_pos i⟩
      (hnum i) (hden i) (hnum_nn i)

theorem quasiconvexOn_maxRatio_of_convex_affine {E : Type u} [AddCommGroup E] [Module ℝ E]
    (P : GeneralizedFractionalProgram E I) (hconv : Convex ℝ P.feasible)
    (hnum : ∀ i, ConvexOn ℝ P.feasible (P.num i))
    (hden_conv : ∀ i, ConvexOn ℝ P.feasible (P.den i))
    (hden_conc : ∀ i, ConcaveOn ℝ P.feasible (P.den i)) : QuasiconvexOn ℝ P.feasible P.maxRatio :=
  quasiconvexOn_maxRatio_of_each P hconv fun i ↦
    quasiconvexOn_ratio_of_convex_affine ⟨P.feasible, P.num i, P.den i, P.den_pos i⟩
      (hnum i) (hden_conv i) (hden_conc i)

/-- Generalized Dinkelbach-type iteration sequence `(x_k, r_k)` minimizing `P.genMargin (r k)`. -/
def IsGenDinkelbachSeq (P : GeneralizedFractionalProgram X I) (x : ℕ → X) (r : ℕ → ℝ) : Prop :=
  ∀ k, x (k + 1) ∈ P.feasible ∧
    IsMinOn (P.genMargin (r k)) P.feasible (x (k + 1)) ∧ r (k + 1) = P.maxRatio (x (k + 1))
theorem isGenDinkelbachSeq_def (P : GeneralizedFractionalProgram X I) (x : ℕ → X) (r : ℕ → ℝ) :
    IsGenDinkelbachSeq P x r = (∀ k, x (k + 1) ∈ P.feasible ∧
      IsMinOn (P.genMargin (r k)) P.feasible (x (k + 1)) ∧
      r (k + 1) = P.maxRatio (x (k + 1))) := by rfl
@[grind =] theorem isGenDinkelbachSeq_iff {P : GeneralizedFractionalProgram X I}
    {x : ℕ → X} {r : ℕ → ℝ} : IsGenDinkelbachSeq P x r ↔ ∀ k, x (k + 1) ∈ P.feasible ∧
      IsMinOn (P.genMargin (r k)) P.feasible (x (k + 1)) ∧
      r (k + 1) = P.maxRatio (x (k + 1)) := by rfl

theorem genDinkelbachSeq_antitone (P : GeneralizedFractionalProgram X I)
    {x : ℕ → X} {r : ℕ → ℝ} (hseq : IsGenDinkelbachSeq P x r)
    (hr0 : ∃ y ∈ P.feasible, P.maxRatio y ≤ r 0) : Antitone r := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hinv : ∀ n, ∃ y ∈ P.feasible, P.maxRatio y ≤ r n := fun n ↦ match n with
    | 0 => hr0 | m + 1 => ⟨x (m + 1), (hseq m).1, ((hseq m).2.2).symm.le⟩
  obtain ⟨y, hy, hyr⟩ := hinv k; rw [(hseq k).2.2]
  exact (P.genMargin_nonpos_iff (hseq k).1).mp
    (((hseq k).2.1 hy).trans ((P.genMargin_nonpos_iff hy).mpr hyr))

/-- **Global Q-linear convergence rate** of generalized Dinkelbach iteration. -/
theorem genDinkelbachSeq_qLinear_bound (P : GeneralizedFractionalProgram X I)
    {m M : ℝ} (hm : 0 < m) (hden_lb : ∀ i, ∀ y ∈ P.feasible, m ≤ P.den i y)
    (hden_ub : ∀ i, ∀ y ∈ P.feasible, P.den i y ≤ M) (hbdd : BddBelow (P.maxRatio '' P.feasible))
    {x : ℕ → X} {r : ℕ → ℝ} (hseq : IsGenDinkelbachSeq P x r)
    (hr0 : ∃ y ∈ P.feasible, P.maxRatio y ≤ r 0) (k : ℕ) :
    let rStar := sInf (P.maxRatio '' P.feasible)
    r k - rStar ≤ (1 - m / M) ^ k * (r 0 - rStar) := by
  intro rStar; have hanti := genDinkelbachSeq_antitone P hseq hr0
  have hrStar_le : ∀ j, rStar ≤ r j := fun j ↦ match j with
    | 0 => let ⟨y₀, hy₀, hy₀_le⟩ := hr0; (csInf_le hbdd ⟨y₀, hy₀, rfl⟩).trans hy₀_le
    | n + 1 => (hseq n).2.2 ▸ csInf_le hbdd ⟨x (n + 1), (hseq n).1, rfl⟩
  have hmM := (hden_lb (Classical.arbitrary I) (x 1) (hseq 0).1).trans
    (hden_ub (Classical.arbitrary I) (x 1) (hseq 0).1)
  have hMpos : 0 < M := lt_of_lt_of_le hm hmM
  have honeStep : ∀ j, r (j + 1) - rStar ≤ (1 - m / M) * (r j - rStar) := fun j ↦ by
    have hM_mul : M * (r (j + 1) - r j) ≤ P.genMargin (r j) (x (j + 1)) := by
      obtain ⟨i₀, hi₀⟩ := P.exists_eq_maxRatio (x (j + 1)); rw [← (hseq j).2.2] at hi₀
      have heq : P.den i₀ (x (j + 1)) * (r (j + 1) - r j) =
          P.num i₀ (x (j + 1)) - r j * P.den i₀ (x (j + 1)) := by
        rw [hi₀, mul_sub, mul_div_cancel₀ _ (P.den_ne i₀ (hseq j).1), mul_comm]
      exact (mul_le_mul_of_nonpos_right (hden_ub i₀ (x (j + 1)) (hseq j).1)
        (sub_nonpos.mpr (hanti (Nat.le_succ j)))).trans
        (heq ▸ P.le_genMargin (r j) (x (j + 1)) i₀)
    have hM_le : M * (r (j + 1) - r j) ≤ m * (rStar - r j) := le_of_forall_pos_le_add fun δ hδ ↦ by
      obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := (csInf_lt_iff hbdd
        ⟨P.maxRatio (x 1), x 1, (hseq 0).1, rfl⟩).mp (lt_add_of_pos_right rStar (div_pos hδ hMpos))
      obtain ⟨i₁, hi₁⟩ := P.exists_eq_genMargin (r j) y
      have hmin_y : P.genMargin (r j) (x (j + 1)) ≤ P.genMargin (r j) y := (hseq j).2.1 hy
      have hy_margin : P.genMargin (r j) y ≤ P.den i₁ y * (rStar + δ / M - r j) := by
        rw [hi₁, show P.num i₁ y - r j * P.den i₁ y =
            P.den i₁ y * (P.num i₁ y / P.den i₁ y - r j) by
          rw [mul_sub, mul_div_cancel₀ _ (P.den_ne i₁ hy), mul_comm]]
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub_right ((P.le_maxRatio y i₁).trans hy_lt.le) (r j)) (P.den_nonneg i₁ hy)
      have hdm := mul_div_cancel₀ δ hMpos.ne'
      linarith [mul_le_mul_of_nonpos_right (hden_lb i₁ y hy) (sub_nonpos.mpr (hrStar_le j)),
        mul_le_mul_of_nonneg_right (hden_ub i₁ y hy) (div_pos hδ hMpos).le]
    have hdiv : r (j + 1) - r j ≤ (m * (rStar - r j)) / M :=
      (le_div_iff₀ hMpos).mpr (by rw [mul_comm]; exact hM_le)
    linarith [show r (j + 1) - rStar = (r (j + 1) - r j) + (r j - rStar) by ring,
      show (m * (rStar - r j)) / M + (r j - rStar) = (1 - m / M) * (r j - rStar) by ring]
  induction k with
  | zero => simp
  | succ j ih => exact (honeStep j).trans ((mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr ((div_le_one hMpos).mpr hmM))).trans (by ring_nf; rfl))

theorem genDinkelbachSeq_tendsto (P : GeneralizedFractionalProgram X I)
    {m M : ℝ} (hm : 0 < m) (hden_lb : ∀ i, ∀ y ∈ P.feasible, m ≤ P.den i y)
    (hden_ub : ∀ i, ∀ y ∈ P.feasible, P.den i y ≤ M) (hbdd : BddBelow (P.maxRatio '' P.feasible))
    {x : ℕ → X} {r : ℕ → ℝ} (hseq : IsGenDinkelbachSeq P x r)
    (hr0 : ∃ y ∈ P.feasible, P.maxRatio y ≤ r 0) :
    Tendsto r atTop (𝓝 (sInf (P.maxRatio '' P.feasible))) := by
  set rStar := sInf (P.maxRatio '' P.feasible)
  have hmM := (hden_lb (Classical.arbitrary I) (x 1) (hseq 0).1).trans
    (hden_ub (Classical.arbitrary I) (x 1) (hseq 0).1)
  have hMpos : 0 < M := lt_of_lt_of_le hm hmM
  have hpow : Tendsto (fun k : ℕ ↦ (1 - m / M) ^ k * (r 0 - rStar)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ((div_le_one hMpos).mpr hmM))
      (sub_lt_self 1 (div_pos hm hMpos))).mul_const (r 0 - rStar)
  have hr_lb : ∀ k, rStar ≤ r k := fun k ↦ match k with
    | 0 => let ⟨y₀, hy₀, hy₀_le⟩ := hr0; (csInf_le hbdd ⟨y₀, hy₀, rfl⟩).trans hy₀_le
    | n + 1 => by rw [(hseq n).2.2]; exact csInf_le hbdd ⟨x (n + 1), (hseq n).1, rfl⟩
  simpa using (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun k ↦ sub_nonneg.mpr (hr_lb k))
    (genDinkelbachSeq_qLinear_bound P hm hden_lb hden_ub hbdd hseq hr0)).add_const rStar

end GenValueAndConvergence
end GeneralizedFractional

/-! ### 7. Charnes–Cooper Linear-Fractional Homogenization Equivalence -/

section CharnesCooper
section GeneralVectorSpace
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {ι : Type v}

/-- Linear-fractional program on `K ⊆ E` with constraints `A i x ≤ b i` and positive `d x + β`. -/
noncomputable def lfpProgram (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) : FractionalProgram E where
  feasible := Optimization.lfpFeasible K A b d β; num x := c x + α; den x := d x + β
  den_pos _ hx := Optimization.denom_pos_of_mem_lfpFeasible hx
@[simp, grind =] theorem lfpProgram_feasible (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) :
    (lfpProgram K A b c d α β).feasible = Optimization.lfpFeasible K A b d β := by rfl
@[simp, grind =] theorem lfpProgram_num (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) (x : E) : (lfpProgram K A b c d α β).num x = c x + α := by rfl
@[simp, grind =] theorem lfpProgram_den (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) (x : E) : (lfpProgram K A b c d α β).den x = d x + β := by rfl
theorem lfpProgram_ratio (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) (x : E) :
    (lfpProgram K A b c d α β).ratio x = Optimization.lfpObj c d α β x := by
  rw [FractionalProgram.ratio_apply, lfpProgram_num, lfpProgram_den, Optimization.lfpObj_apply]
theorem isMinimizer_lfpProgram_iff (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (c d : E →ₗ[ℝ] ℝ) (α β : ℝ) (x : E) :
    (lfpProgram K A b c d α β).IsMinimizer x ↔ x ∈ Optimization.lfpFeasible K A b d β ∧
      IsMinOn (Optimization.lfpObj c d α β) (Optimization.lfpFeasible K A b d β) x := by
  have hrat : (lfpProgram K A b c d α β).ratio = Optimization.lfpObj c d α β :=
    funext (lfpProgram_ratio K A b c d α β)
  rw [FractionalProgram.isMinimizer_iff, lfpProgram_feasible, hrat]

/-- Recession directions `{y ∈ K | (∀ i, A i y ≤ 0) ∧ d y = 1}` preventing Charnes–Cooper
homogenized closure equality. -/
def lfpRecessionCone (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (d : E →ₗ[ℝ] ℝ) : Set E :=
  {y ∈ K | (∀ i, A i y ≤ 0) ∧ d y = 1}
theorem lfpRecessionCone_def (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (d : E →ₗ[ℝ] ℝ) :
    lfpRecessionCone K A d = {y ∈ K | (∀ i, A i y ≤ 0) ∧ d y = 1} := by rfl
@[grind =] theorem mem_lfpRecessionCone_iff
    {K : Set E} {A : ι → E →ₗ[ℝ] ℝ} {d : E →ₗ[ℝ] ℝ} {y : E} :
    y ∈ lfpRecessionCone K A d ↔ y ∈ K ∧ (∀ i, A i y ≤ 0) ∧ d y = 1 := by rfl

theorem charnesCooperFeasible_eq_homog_iff (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) : Optimization.charnesCooperFeasible K A b d β =
      Optimization.charnesCooperHomogFeasible K A b d β ↔ lfpRecessionCone K A d = ∅ := by
  refine ⟨fun heq ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_, fun hrec ↦ subset_antisymm
    (Optimization.charnesCooperFeasible_subset_homog K A b d β) fun p hp ↦ ?_⟩
  · have hmem : (y, (0 : ℝ)) ∈ Optimization.charnesCooperFeasible K A b d β := heq ▸
      Optimization.mem_charnesCooperHomogFeasible_iff.mpr
        ⟨hy.1, le_rfl, fun i ↦ by simpa using hy.2.1 i, by simpa using hy.2.2⟩
    exact lt_irrefl 0 (Optimization.mem_charnesCooperFeasible_iff.mp hmem).2.1
  · rw [Optimization.mem_charnesCooperHomogFeasible_iff] at hp
    rcases eq_or_lt_of_le hp.2.1 with hp0 | hp_pos
    · exact absurd ⟨hp.1, fun i ↦ by simpa [← hp0] using hp.2.2.1 i,
        by simpa [← hp0] using hp.2.2.2⟩ (Set.eq_empty_iff_forall_notMem.mp hrec p.1)
    · exact Optimization.mem_charnesCooperFeasible_iff.mpr ⟨hp.1, hp_pos, hp.2.2.1, hp.2.2.2⟩

/-- Charnes–Cooper equivalence onto the closed homogenized feasible set when the recession cone
is empty. -/
noncomputable def charnesCooperEquivHomog (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (hrec : lfpRecessionCone K A d = ∅) :
    Optimization.lfpFeasible K A b d β ≃ Optimization.charnesCooperHomogFeasible K A b d β :=
  have heq := (charnesCooperFeasible_eq_homog_iff K A b d β).mpr hrec
  (Optimization.charnesCooperEquiv K A b d β hK).trans
    { toFun := fun p ↦ ⟨p.1, heq ▸ p.2⟩, invFun := fun p ↦ ⟨p.1, heq.symm ▸ p.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
@[simp, grind =] theorem charnesCooperEquivHomog_apply (K : Set E) (A : ι → E →ₗ[ℝ] ℝ)
    (b : ι → ℝ) (d : E →ₗ[ℝ] ℝ) (β : ℝ)
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) (hrec : lfpRecessionCone K A d = ∅)
    (x : Optimization.lfpFeasible K A b d β) :
    (charnesCooperEquivHomog K A b d β hK hrec x : E × ℝ) =
      Optimization.charnesCooperMap d β x.1 := by
  exact Optimization.charnesCooperEquiv_apply hK x
@[simp, grind =] theorem charnesCooperEquivHomog_symm_apply (K : Set E) (A : ι → E →ₗ[ℝ] ℝ)
    (b : ι → ℝ) (d : E →ₗ[ℝ] ℝ) (β : ℝ)
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) (hrec : lfpRecessionCone K A d = ∅)
    (p : Optimization.charnesCooperHomogFeasible K A b d β) :
    ((charnesCooperEquivHomog K A b d β hK hrec).symm p : E) =
      Optimization.charnesCooperInv p.1 := by
  have heq := (charnesCooperFeasible_eq_homog_iff K A b d β).mpr hrec
  exact Optimization.charnesCooperEquiv_symm_apply hK ⟨p.1, heq.symm ▸ p.2⟩

/-- **Charnes–Cooper (1962) Closed-LP Homogenization Equivalence** when
`lfpRecessionCone K A d = ∅`. -/
theorem charnesCooper_linearFractional_equiv (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (c d : E →ₗ[ℝ] ℝ) (α β : ℝ)
    (hK : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (hrec : lfpRecessionCone K A d = ∅) :
    Optimization.charnesCooperFeasible K A b d β =
        Optimization.charnesCooperHomogFeasible K A b d β ∧
      Set.BijOn (Optimization.charnesCooperMap d β) (Optimization.lfpFeasible K A b d β)
        (Optimization.charnesCooperHomogFeasible K A b d β) ∧
      (∀ x : E, IsMinOn (Optimization.lfpObj c d α β) (Optimization.lfpFeasible K A b d β) x ↔
        IsMinOn (Optimization.charnesCooperObj c α)
          (Optimization.charnesCooperHomogFeasible K A b d β)
          (Optimization.charnesCooperMap d β x)) ∧
      (∀ p ∈ Optimization.charnesCooperHomogFeasible K A b d β,
        IsMinOn (Optimization.charnesCooperObj c α)
          (Optimization.charnesCooperHomogFeasible K A b d β) p ↔
          IsMinOn (Optimization.lfpObj c d α β) (Optimization.lfpFeasible K A b d β)
            (Optimization.charnesCooperInv p)) ∧
      sInf (Optimization.lfpObj c d α β '' Optimization.lfpFeasible K A b d β) =
        sInf (Optimization.charnesCooperObj c α ''
          Optimization.charnesCooperHomogFeasible K A b d β) ∧
      sSup (Optimization.lfpObj c d α β '' Optimization.lfpFeasible K A b d β) =
        sSup (Optimization.charnesCooperObj c α ''
          Optimization.charnesCooperHomogFeasible K A b d β) := by
  have heq := (charnesCooperFeasible_eq_homog_iff K A b d β).mpr hrec
  refine ⟨heq, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [heq] using Optimization.bijOn_charnesCooperMap (A := A) (b := b) (d := d) (β := β) hK
  · intro x; simpa [heq] using Optimization.isMinOn_lfpObj_iff_charnesCooper
      (A := A) (b := b) (c := c) (d := d) (α := α) (β := β) hK x
  · intro p hp; simpa [heq] using Optimization.isMinOn_charnesCooperObj_iff_lfp
      (A := A) (b := b) (c := c) (d := d) (α := α) (β := β) hK (heq ▸ hp)
  · rw [← heq]; exact Optimization.sInf_lfpObj_eq_sInf_charnesCooperObj hK
  · rw [← heq]; exact Optimization.sSup_lfpObj_eq_sSup_charnesCooperObj hK

end GeneralVectorSpace

section NormedAndFiniteDim

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type v}

theorem lfpRecessionCone_empty_of_isBounded (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (d : E →ₗ[ℝ] ℝ) (β : ℝ) (hK_add : ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → x + y ∈ K)
    (hK_smul : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (hne : (Optimization.lfpFeasible K A b d β).Nonempty)
    (hbdd : Bornology.IsBounded (Optimization.lfpFeasible K A b d β)) :
    lfpRecessionCone K A d = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro y hy
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr fun h0 ↦ (zero_ne_one (α := ℝ))
    (by simpa [h0] using hy.2.2)
  have hp : (y, (0 : ℝ)) ∈ Optimization.charnesCooperHomogFeasible K A b d β := by
    rw [Optimization.mem_charnesCooperHomogFeasible_iff]
    exact ⟨hy.1, le_rfl, fun i ↦ by simpa using hy.2.1 i, by simpa using hy.2.2⟩
  let s : ℝ := (R + ‖x₀‖ + 1) / ‖y‖
  have hs : 0 ≤ s := div_nonneg (by linarith [hR x₀ hx₀, norm_nonneg x₀]) hyn.le
  have hle := hR _
    (Optimization.add_smul_mem_lfpFeasible_of_homog_zero hK_add hK_smul hx₀ hp rfl hs)
  have htri := norm_sub_norm_le (s • y) (-x₀)
  simp only [norm_neg, norm_smul, Real.norm_of_nonneg hs, sub_neg_eq_add, add_comm] at htri
  linarith [div_mul_cancel₀ (R + ‖x₀‖ + 1) hyn.ne']

theorem charnesCooper_linearFractional_equiv_of_isBounded (K : Set E) (A : ι → E →ₗ[ℝ] ℝ)
    (b : ι → ℝ) (c d : E →ₗ[ℝ] ℝ) (α β : ℝ)
    (hK_add : ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → x + y ∈ K)
    (hK_smul : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (hne : (Optimization.lfpFeasible K A b d β).Nonempty)
    (hbdd : Bornology.IsBounded (Optimization.lfpFeasible K A b d β)) :
    Optimization.charnesCooperFeasible K A b d β =
        Optimization.charnesCooperHomogFeasible K A b d β ∧
      (∀ x : E, IsMinOn (Optimization.lfpObj c d α β) (Optimization.lfpFeasible K A b d β) x ↔
        IsMinOn (Optimization.charnesCooperObj c α)
          (Optimization.charnesCooperHomogFeasible K A b d β)
          (Optimization.charnesCooperMap d β x)) ∧
      sInf (Optimization.lfpObj c d α β '' Optimization.lfpFeasible K A b d β) =
        sInf (Optimization.charnesCooperObj c α ''
          Optimization.charnesCooperHomogFeasible K A b d β) :=
  have h := charnesCooper_linearFractional_equiv K A b c d α β hK_smul
    (lfpRecessionCone_empty_of_isBounded K A b d β hK_add hK_smul hne hbdd)
  ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩

theorem isCompact_charnesCooperHomogFeasible_of_isBounded [FiniteDimensional ℝ E]
    (K : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) (c d : E →ₗ[ℝ] ℝ) (α β : ℝ)
    (hK_closed : IsClosed K) (hK_add : ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → x + y ∈ K)
    (hK_smul : ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K)
    (hpos_base : ∀ x ∈ K, (∀ i, A i x ≤ b i) → 0 < d x + β)
    (hne : (Optimization.lfpFeasible K A b d β).Nonempty)
    (hbdd : Bornology.IsBounded (Optimization.lfpFeasible K A b d β)) :
    IsCompact (Optimization.charnesCooperHomogFeasible K A b d β) ∧
      ∃ pStar ∈ Optimization.charnesCooperHomogFeasible K A b d β,
        IsMinOn (Optimization.charnesCooperObj c α)
          (Optimization.charnesCooperHomogFeasible K A b d β) pStar ∧
        (lfpProgram K A b c d α β).IsMinimizer (Optimization.charnesCooperInv pStar) := by
  have hA_c : ∀ i, Continuous (A i) := fun i ↦ (A i).continuous_of_finiteDimensional
  have hd_c : Continuous d := d.continuous_of_finiteDimensional
  have hbase_cl : IsClosed (Optimization.lfpFeasible K A b d β) :=
    (show Optimization.lfpFeasible K A b d β = K ∩ ⋂ i, {x | A i x ≤ b i} from Set.ext fun x ↦ by
      simp only [Optimization.mem_lfpFeasible_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hpos_base x h.1 h.2⟩⟩) ▸
      hK_closed.inter (isClosed_iInter fun i ↦ isClosed_le (hA_c i) continuous_const)
  obtain ⟨x_d, hxd_mem, hxd_min⟩ := (Metric.isCompact_of_isClosed_isBounded hbase_cl
    hbdd).exists_isMinOn hne (hd_c.add continuous_const).continuousOn
  have hδ : 0 < d x_d + β := Optimization.denom_pos_of_mem_lfpFeasible hxd_mem
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hrec := lfpRecessionCone_empty_of_isBounded K A b d β hK_add hK_smul hne hbdd
  have hcc := (charnesCooperFeasible_eq_homog_iff K A b d β).mpr hrec
  have hhom_bdd : Bornology.IsBounded (Optimization.charnesCooperHomogFeasible K A b d β) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max (1 / (d x_d + β) * max R 0) (1 / (d x_d + β)), fun p hp ↦ ?_⟩
    rw [← hcc] at hp; have hx := Optimization.charnesCooperInv_mem_lfpFeasible hK_smul hp
    have hp' := Optimization.mem_charnesCooperFeasible_iff.mp hp
    have hmap := Optimization.charnesCooperMap_charnesCooperInv hp'.2.1.ne' hp'.2.2.2
    have hp2 : p.2 ≤ 1 / (d x_d + β) := by
      have he : p.2 = (d (Optimization.charnesCooperInv p) + β)⁻¹ := by
        simpa [Optimization.charnesCooperMap_apply] using congrArg Prod.snd hmap.symm
      rw [he, one_div]; exact inv_anti₀ hδ (hxd_min hx)
    have hp1 : ‖p.1‖ ≤ 1 / (d x_d + β) * max R 0 := by
      rw [show p.1 = p.2 • Optimization.charnesCooperInv p by
        rw [Optimization.charnesCooperInv_apply, smul_smul, mul_inv_cancel₀ hp'.2.1.ne', one_smul],
        norm_smul, Real.norm_of_nonneg hp'.2.1.le]
      exact mul_le_mul hp2 ((hR _ hx).trans (le_max_left R 0)) (norm_nonneg _) (by positivity)
    exact max_le (hp1.trans (le_max_left _ _))
      ((by rwa [Real.norm_of_nonneg hp'.2.1.le] : ‖p.2‖ ≤ _).trans (le_max_right _ _))
  have hhom_c := Metric.isCompact_of_isClosed_isBounded
    (Optimization.isClosed_charnesCooperHomogFeasible hK_closed hA_c hd_c) hhom_bdd
  have hobj_cont : ContinuousOn (Optimization.charnesCooperObj c α)
      (Optimization.charnesCooperHomogFeasible K A b d β) := by
    rw [Optimization.charnesCooperObj_def]
    exact ((c.continuous_of_finiteDimensional.comp continuous_fst).add
      (continuous_snd.mul continuous_const)).continuousOn
  obtain ⟨pStar, hpStar, hpStar_min⟩ := hhom_c.exists_isMinOn
    (hcc ▸ (Optimization.lfpFeasible_nonempty_iff_charnesCooperFeasible_nonempty hK_smul).mp hne)
    hobj_cont
  refine ⟨hhom_c, pStar, hpStar, hpStar_min, ?_⟩; rw [isMinimizer_lfpProgram_iff]
  exact ⟨Optimization.charnesCooperInv_mem_lfpFeasible hK_smul (hcc ▸ hpStar),
    ((charnesCooper_linearFractional_equiv K A b c d α β hK_smul hrec).2.2.2.1
      pStar hpStar).mp hpStar_min⟩

end NormedAndFiniteDim
section MatrixLP

/-- Dot-product linear functional `x ↦ v ⬝ᵥ x`. -/
def dotLinear {n : Type*} [Fintype n] (v : n → ℝ) : (n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := v ⬝ᵥ x; map_add' x y := dotProduct_add v x y
  map_smul' r x := by simp [dotProduct_smul, smul_eq_mul]
@[simp, grind =] theorem dotLinear_apply {n : Type*} [Fintype n] (v x : n → ℝ) :
    dotLinear v x = v ⬝ᵥ x := by rfl

/-- Standard matrix-inequality linear-fractional program on the nonnegative orthant `x ≥ 0`
subject to `A *ᵥ x ≤ b` and `d ⬝ᵥ x + β > 0`. -/
noncomputable def matrixInequalityLFP {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c d : n → ℝ) (α β : ℝ) : FractionalProgram (n → ℝ) :=
  lfpProgram {x : n → ℝ | ∀ j, 0 ≤ x j}
    (fun i ↦ LinearMap.proj i ∘ₗ Matrix.mulVecLin A) b (dotLinear c) (dotLinear d) α β
theorem matrixInequalityLFP_feasible_iff {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c d : n → ℝ) (α β : ℝ) (x : n → ℝ) :
    x ∈ (matrixInequalityLFP A b c d α β).feasible ↔
      (∀ j, 0 ≤ x j) ∧ (∀ i, (A *ᵥ x) i ≤ b i) ∧ 0 < d ⬝ᵥ x + β := by
  rw [matrixInequalityLFP, lfpProgram_feasible, Optimization.mem_lfpFeasible_iff]; rfl
theorem matrixInequalityLFP_ratio {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c d : n → ℝ) (α β : ℝ) (x : n → ℝ) :
    (matrixInequalityLFP A b c d α β).ratio x = (c ⬝ᵥ x + α) / (d ⬝ᵥ x + β) := by
  rw [matrixInequalityLFP, lfpProgram_ratio, Optimization.lfpObj_apply, dotLinear_apply,
    dotLinear_apply]

/-- **Matrix-LP Charnes–Cooper Homogenization Specialization**. -/
theorem matrixInequalityLFP_charnesCooper_equiv {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c d : n → ℝ) (α β : ℝ)
    (hrec : {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ (∀ i, (A *ᵥ y) i ≤ 0) ∧ d ⬝ᵥ y = 1} = ∅) :
    let K : Set (n → ℝ) := {x | ∀ j, 0 ≤ x j}
    let A_lin : m → (n → ℝ) →ₗ[ℝ] ℝ := fun i ↦ LinearMap.proj i ∘ₗ Matrix.mulVecLin A
    let H := Optimization.charnesCooperHomogFeasible K A_lin b (dotLinear d) β
    (∀ x : n → ℝ, (matrixInequalityLFP A b c d α β).IsMinimizer x ↔
        IsMinOn (Optimization.charnesCooperObj (dotLinear c) α) H
          (Optimization.charnesCooperMap (dotLinear d) β x) ∧
        x ∈ (matrixInequalityLFP A b c d α β).feasible) ∧
      sInf ((matrixInequalityLFP A b c d α β).ratio ''
          (matrixInequalityLFP A b c d α β).feasible) =
        sInf (Optimization.charnesCooperObj (dotLinear c) α '' H) := by
  intro K A_lin H
  have heq := charnesCooper_linearFractional_equiv K A_lin b (dotLinear c) (dotLinear d) α β
    (Optimization.isCone_nonnegOrthant n) (by
      simpa [lfpRecessionCone_def, K, A_lin, Matrix.mulVecLin_apply] using hrec)
  have hrat : (matrixInequalityLFP A b c d α β).ratio =
      Optimization.lfpObj (dotLinear c) (dotLinear d) α β :=
    funext (lfpProgram_ratio K A_lin b (dotLinear c) (dotLinear d) α β)
  have hfeas : (matrixInequalityLFP A b c d α β).feasible =
      Optimization.lfpFeasible K A_lin b (dotLinear d) β := rfl
  exact ⟨fun x ↦ by rw [FractionalProgram.isMinimizer_iff, hfeas, hrat, heq.2.2.1 x, and_comm],
    by rw [hfeas, hrat]; exact heq.2.2.2.2.1⟩
end MatrixLP
end CharnesCooper

/-! ### 8. Non-Vacuity, Superlinear, and Sharpness/Negative Witnesses -/

section Witnesses

/-- **Active Q-superlinear (quadratic) Dinkelbach witness** for $(x^2 + 1)/(x + 1)$ on $[0, 1]$. -/
private theorem fractionalProgram_qSuperlinear_witness :
    let P : FractionalProgram ℝ :=
      { feasible := Set.Icc (0 : ℝ) 1, num := fun x ↦ x ^ 2 + 1, den := fun x ↦ x + 1
        den_pos := fun x hx ↦ by linarith [hx.1] }
    let xStar : ℝ := Real.sqrt 2 - 1; let rStar : ℝ := 2 * Real.sqrt 2 - 2
    ∃ (x : ℕ → ℝ) (r : ℕ → ℝ), x 0 = 1 ∧ r 0 = 1 ∧ P.IsMinimizer xStar ∧
      (∀ y, P.IsMinimizer y → y = xStar) ∧ P.ratio xStar = rStar ∧ dinkelbachAux P rStar = 0 ∧
      Optimization.IsDinkelbachSeq P.feasible P.num P.den x r ∧ (∀ k, r k ≠ rStar) ∧
      Antitone r ∧ (∀ k, r (k + 1) < r k → P.den (x (k + 2)) ≤ P.den (x (k + 1))) ∧
      Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ (r (k + 1) - rStar) / (r k - rStar)) atTop (𝓝 0) := by
  intro P xStar rStar
  let step : ℝ → ℝ := fun rk ↦ ((rk / 2) ^ 2 + 1) / (rk / 2 + 1)
  let r : ℕ → ℝ := Nat.rec 1 (fun _ rk ↦ step rk)
  let x : ℕ → ℝ := Nat.rec 1 (fun k _ ↦ r k / 2)
  have hgt1 : 1 < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hxStar_mem : xStar ∈ P.feasible := ⟨by linarith,
    by linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)]⟩
  have hratio_star : P.ratio xStar = rStar := by
    rw [FractionalProgram.ratio_apply]; dsimp [P, xStar, rStar]
    field_simp [show Real.sqrt 2 - 1 + 1 ≠ 0 by linarith]; nlinarith [hsq2]
  have hgap : ∀ y : ℝ, P.num y - rStar * P.den y = (y - xStar) ^ 2 := fun y ↦ by
    dsimp [P, xStar, rStar]; nlinarith [hsq2]
  have hxStar_min : P.IsMinimizer xStar := ⟨hxStar_mem, isMinOn_iff.mpr fun y hy ↦ by
    rw [hratio_star, FractionalProgram.ratio_apply, le_div_iff₀ (P.den_pos y hy)]
    linarith [hgap y ▸ sq_nonneg (y - xStar)]⟩
  have huniq : ∀ y, P.IsMinimizer y → y = xStar := fun y hy ↦ by
    have he := le_antisymm (hy.ratio_le hxStar_mem) (hxStar_min.ratio_le hy.mem)
    rw [hratio_star, FractionalProgram.ratio_apply, div_eq_iff (P.den_ne hy.mem)] at he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← hgap y]; linarith))
  have hstep : ∀ rk, 0 ≤ rk → step rk - rStar = (rk - rStar) ^ 2 / (2 * rk + 4) := fun rk h ↦ by
    have hsq : rStar ^ 2 + 4 * rStar - 4 = 0 := by dsimp [rStar]; nlinarith [hsq2]
    dsimp [step]; field_simp [show rk / 2 + 1 ≠ 0 by linarith, show 2 * rk + 4 ≠ 0 by linarith]
    nlinarith [hsq]
  have hbounds : ∀ k, rStar < r k ∧ r k ≤ 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨by change rStar < 1; dsimp [rStar]; nlinarith [hsq2], le_rfl⟩
    | succ k ih =>
      have hpos := div_pos (sq_pos_of_pos (sub_pos.mpr ih.1))
        (by linarith [ih.1, hgt1] : 0 < 2 * r k + 4)
      refine ⟨by linarith [hstep (r k) (by linarith [ih.1, hgt1]),
        (rfl : r (k + 1) = step (r k))], ?_⟩
      change step (r k) ≤ 1; dsimp [step]; rw [div_le_one (by linarith [ih.1, hgt1])]
      nlinarith [ih.2]
  have hseq : Optimization.IsDinkelbachSeq P.feasible P.num P.den x r := by
    rw [Optimization.isDinkelbachSeq_iff]; intro k; have hk := hbounds k
    refine ⟨⟨by dsimp [x]; linarith [hk.1, hgt1], by dsimp [x]; linarith [hk.2]⟩,
      isMinOn_iff.mpr fun y _ ↦ ?_, rfl⟩
    simp only [Optimization.dinkelbachObj_apply, P, x]; nlinarith [sq_nonneg (y - r k / 2)]
  have hne : ∀ k, r k ≠ rStar := fun k ↦ (hbounds k).1.ne'
  have hqsup := dinkelbachIter_qSuperlinear_of_isCompact_unique P isCompact_Icc
    ((continuous_pow 2).add continuous_const).continuousOn
    (continuous_id.add continuous_const).continuousOn hxStar_min huniq hseq
  exact ⟨x, r, rfl, rfl, hxStar_min, huniq, hratio_star,
    hratio_star ▸ ((dinkelbach_optimal_iff_root_zero P hxStar_mem).mp hxStar_min).2, hseq, hne,
    dinkelbachSeq_antitone P hseq ⟨by norm_num [x], by norm_num [x]⟩
      (by rw [FractionalProgram.ratio_apply]; dsimp [r, x, P]; norm_num),
    dinkelbachSeq_den_antitone_of_lt P hseq, hqsup.1,
    hratio_star ▸ hqsup.2.2 fun k heq ↦ hne k (heq.trans hratio_star)⟩

/-- **Negative sharpness witness for quasiconvexity** with $f < 0$ and non-affine concave $g$. -/
private theorem not_quasiconvexOn_negNum_nonAffineConcaveDen_witness :
    let P : FractionalProgram ℝ :=
      { feasible := Set.Icc (-1 : ℝ) 1, num := fun _ ↦ -1, den := fun x ↦ 2 - x ^ 2
        den_pos := fun x hx ↦ by nlinarith [hx.1, hx.2] }
    ConvexOn ℝ P.feasible P.num ∧ ConcaveOn ℝ P.feasible P.den ∧
      (∀ x ∈ P.feasible, P.num x < 0) ∧ ¬ QuasiconvexOn ℝ P.feasible P.ratio := by
  intro P; have hIcc : Convex ℝ P.feasible := convex_Icc (-1 : ℝ) 1
  refine ⟨convexOn_const (-1) hIcc,
    ((concaveOn_const (2 : ℝ) convex_univ).sub (Even.convexOn_pow (by decide : Even 2))).subset
      (Set.subset_univ _) hIcc, fun _ _ ↦ by norm_num [P], fun hq ↦ ?_⟩
  have hle := (quasiconvexOn_iff_le_max.mp hq).2 (show (-1 : ℝ) ∈ P.feasible by simp [P])
    (show (1 : ℝ) ∈ P.feasible by simp [P]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, FractionalProgram.ratio_apply, P] at hle; norm_num at hle

/-- **Non-uniform generalized fractional programming witness**. -/
private theorem genFractionalProgram_fin2_witness :
    let P : GeneralizedFractionalProgram ℝ (Fin 2) :=
      { feasible := Set.Icc (0 : ℝ) 1, num := ![fun x ↦ 2 * x, fun x ↦ 2 - 2 * x]
        den := ![fun x ↦ 1 + x, fun x ↦ 2 - x]
        den_pos := fun i x hx ↦ by fin_cases i <;> dsimp <;> linarith [hx.1, hx.2] }
    P.IsGenMinimizer (1 / 2) ∧ P.maxRatio (1 / 2) = 2 / 3 ∧
      genDinkelbachAux P (2 / 3) = 0 ∧ ¬ P.IsGenMinimizer 0 ∧
      ∃ x r, x 0 = 0 ∧ r 0 = 1 ∧ IsGenDinkelbachSeq P x r ∧ ∀ k, r (k + 1) = 2 / 3 := by
  intro P; have hxStar : (1 / 2 : ℝ) ∈ P.feasible := ⟨by norm_num, by norm_num⟩
  have hval : P.maxRatio (1 / 2) = 2 / 3 := le_antisymm
    (by rw [GeneralizedFractionalProgram.maxRatio_le_iff]; intro i; fin_cases i <;>
      norm_num [P])
    ((by norm_num [P] : (2 / 3 : ℝ) ≤ P.num 0 (1 / 2) / P.den 0 (1 / 2)).trans
      (P.le_maxRatio (1 / 2) 0))
  have hmin : P.IsGenMinimizer (1 / 2) := ⟨hxStar, isMinOn_iff.mpr fun x hx ↦ by
    rw [hval]; rcases le_total x (1 / 2) with hxle | hxge
    · exact (by rw [le_div_iff₀ (by dsimp [P]; linarith [hx.2])]; dsimp [P]; linarith :
        2 / 3 ≤ P.num 1 x / P.den 1 x).trans (P.le_maxRatio x 1)
    · exact (by rw [le_div_iff₀ (by dsimp [P]; linarith [hx.1])]; dsimp [P]; linarith :
        2 / 3 ≤ P.num 0 x / P.den 0 x).trans (P.le_maxRatio x 0)⟩
  have hnot0 : ¬ P.IsGenMinimizer 0 := fun hz ↦ by
    have hle : P.maxRatio 0 ≤ P.maxRatio (1 / 2) := hz.2 hxStar
    have h1 : (1 : ℝ) ≤ P.maxRatio 0 :=
      (by norm_num [P] : (1 : ℝ) ≤ P.num 1 0 / P.den 1 0).trans (P.le_maxRatio 0 1)
    linarith [hval]
  have hseq : IsGenDinkelbachSeq P (fun k ↦ if k = 0 then 0 else 1 / 2)
      (fun k ↦ if k = 0 then 1 else 2 / 3) := fun k ↦ ⟨hxStar, isMinOn_iff.mpr fun y _ ↦ by
    rcases le_total y (1 / 2) with hy1 | hy2
    · refine (P.genMargin_le_iff.mpr fun i ↦ ?_).trans (P.le_genMargin _ y 1)
      fin_cases i <;> by_cases hk : k = 0 <;> simp [hk, P] <;> linarith
    · refine (P.genMargin_le_iff.mpr fun i ↦ ?_).trans (P.le_genMargin _ y 0)
      fin_cases i <;> by_cases hk : k = 0 <;> simp [hk, P] <;> linarith,
    by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hval]⟩
  exact ⟨hmin, hval, hval ▸ ((genDinkelbach_optimal_iff_root_zero P hxStar).mp hmin).2, hnot0,
    _, _, rfl, rfl, hseq, fun _ ↦ rfl⟩

/-- **Sharpness witness for non-concavity of generalized Dinkelbach value functions**. -/
private theorem not_concaveOn_genDinkelbachAux_witness :
    let P : GeneralizedFractionalProgram ℝ (Fin 2) :=
      { feasible := {0}, num := fun _ _ ↦ 0, den := fun i _ ↦ if i = 0 then 1 else 2
        den_pos := fun i _ _ ↦ by fin_cases i <;> norm_num }
    (∀ lam, genDinkelbachAux P lam = max (-lam) (-2 * lam)) ∧
      ¬ ConcaveOn ℝ Set.univ (genDinkelbachAux P) := by
  intro P
  have heq : ∀ lam, genDinkelbachAux P lam = max (-lam) (-2 * lam) := fun lam ↦ by
    rw [genDinkelbachAux_apply, Set.image_singleton, csInf_singleton]
    refine le_antisymm ?_ (max_le
      (by have h := P.le_genMargin lam 0 0; change 0 - lam * 1 ≤ _ at h; linarith)
      (by have h := P.le_genMargin lam 0 1; change 0 - lam * 2 ≤ _ at h; linarith))
    rw [GeneralizedFractionalProgram.genMargin_le_iff]; intro i; fin_cases i
    · change 0 - lam * 1 ≤ _; exact le_max_of_le_left (by linarith)
    · change 0 - lam * 2 ≤ _; exact le_max_of_le_right (by linarith)
  refine ⟨heq, fun hconc ↦ ?_⟩
  have hineq := hconc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, heq] at hineq; norm_num at hineq

/-- **Positive bounded matrix-LP Charnes–Cooper witness**. -/
private theorem charnesCooper_matrix_bounded_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![-1, 0]]
    let b : Fin 2 → ℝ := ![2, -1]; let c : Fin 2 → ℝ := ![2, 1]; let d : Fin 2 → ℝ := ![1, 2]
    let K : Set (Fin 2 → ℝ) := {x | ∀ j, 0 ≤ x j}
    let A_lin : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := fun i ↦ LinearMap.proj i ∘ₗ Matrix.mulVecLin A
    let xStar : Fin 2 → ℝ := ![1, 1]; let pStar : (Fin 2 → ℝ) × ℝ := (![1 / 4, 1 / 4], 1 / 4)
    {y : Fin 2 → ℝ | (∀ j, 0 ≤ y j) ∧ (∀ i, (A *ᵥ y) i ≤ 0) ∧ d ⬝ᵥ y = 1} = ∅ ∧
      Optimization.charnesCooperFeasible K A_lin b (dotLinear d) 1 =
        Optimization.charnesCooperHomogFeasible K A_lin b (dotLinear d) 1 ∧
      IsCompact (Optimization.charnesCooperHomogFeasible K A_lin b (dotLinear d) 1) ∧
      (matrixInequalityLFP A b c d 1 1).IsMinimizer xStar ∧
      IsMinOn (Optimization.charnesCooperObj (dotLinear c) 1)
        (Optimization.charnesCooperHomogFeasible K A_lin b (dotLinear d) 1) pStar ∧
      sInf ((matrixInequalityLFP A b c d 1 1).ratio ''
          (matrixInequalityLFP A b c d 1 1).feasible) = 1 := by
  intro A b c d K A_lin xStar pStar
  have hrec : {y : Fin 2 → ℝ | (∀ j, 0 ≤ y j) ∧ (∀ i, (A *ᵥ y) i ≤ 0) ∧ d ⬝ᵥ y = 1} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro y hy
    have hA0 : y 0 + y 1 ≤ 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hy.2.1 0
    linarith [hy.1 0, hy.1 1, show y 0 + 2 * y 1 = 1 by
      simpa [d, dotProduct, Fin.sum_univ_two] using hy.2.2]
  have hcc := (charnesCooperFeasible_eq_homog_iff K A_lin b (dotLinear d) 1).mpr
    (by simpa [lfpRecessionCone_def, K, A_lin, Matrix.mulVecLin_apply] using hrec)
  have hxStar : xStar ∈ (matrixInequalityLFP A b c d 1 1).feasible := by
    rw [matrixInequalityLFP_feasible_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [xStar], fun i ↦ by fin_cases i <;>
      norm_num [A, b, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      by norm_num [d, xStar, dotProduct, Fin.sum_univ_two]⟩
  have hbdd : Bornology.IsBounded (Optimization.lfpFeasible K A_lin b (dotLinear d) 1) := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨2, fun x hx ↦ ?_⟩
    rw [Optimization.mem_lfpFeasible_iff] at hx
    have hA0 : x 0 + x 1 ≤ 2 := by
      have h0 := hx.2.1 0; dsimp only [A_lin, LinearMap.comp_apply, LinearMap.proj_apply] at h0
      rw [Matrix.mulVecLin_apply] at h0
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro j; fin_cases j <;> dsimp
    · rw [abs_of_nonneg (hx.1 0)]; linarith [hx.1 1]
    · rw [abs_of_nonneg (hx.1 1)]; linarith [hx.1 0]
  have hcomp := (isCompact_charnesCooperHomogFeasible_of_isBounded K A_lin b (dotLinear c)
    (dotLinear d) 1 1
    (by rw [show K = ⋂ j : Fin 2, {x : Fin 2 → ℝ | 0 ≤ x j} by ext x; simp [K]]
        exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))
    (@fun _ _ hx hy j ↦ add_nonneg (hx j) (hy j)) (Optimization.isCone_nonnegOrthant (Fin 2))
    (fun x hx _ ↦ by
      have h0 : 0 ≤ dotLinear d x := by
        simpa [dotLinear_apply, d, dotProduct, Fin.sum_univ_two] using
          add_nonneg (hx 0) (mul_nonneg (by norm_num) (hx 1))
      linarith)
    ⟨xStar, hxStar⟩ hbdd).1
  have hxStar_val : (matrixInequalityLFP A b c d 1 1).ratio xStar = 1 := by
    rw [matrixInequalityLFP_ratio]; norm_num [c, d, xStar, dotProduct, Fin.sum_univ_two]
  have hxStar_min : (matrixInequalityLFP A b c d 1 1).IsMinimizer xStar := ⟨hxStar,
    isMinOn_iff.mpr fun x hx ↦ by
      rw [matrixInequalityLFP_feasible_iff] at hx
      have hA0 : x 0 + x 1 ≤ 2 := by
        simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx.2.1 0
      have hA1 : -x 0 ≤ -1 := by
        simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx.2.1 1
      rw [hxStar_val, matrixInequalityLFP_ratio, le_div_iff₀ hx.2.2]
      simp only [c, d, dotProduct, Fin.sum_univ_two]; norm_num; linarith [hA0, hA1]⟩
  have hmap : Optimization.charnesCooperMap (dotLinear d) 1 xStar = pStar := by
    rw [Optimization.charnesCooperMap_apply, show dotLinear d xStar + 1 = 4 by
      simp [d, xStar, dotProduct, Fin.sum_univ_two]; norm_num]
    ext i <;> [fin_cases i <;> norm_num [xStar, pStar]; norm_num [pStar]]
  exact ⟨hrec, hcc, hcomp, hxStar_min, hmap ▸
    (((matrixInequalityLFP_charnesCooper_equiv A b c d 1 1 hrec).1 xStar).mp hxStar_min).1,
    hxStar_min.csInf_eq.trans hxStar_val⟩

/-- **Negative sharpness witness for Charnes–Cooper recession**. -/
private theorem charnesCooper_recession_sharpness_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ j, 0 ≤ x j}
    let A : Fin 0 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := fun i ↦ Fin.elim0 i
    let b : Fin 0 → ℝ := fun i ↦ Fin.elim0 i
    let d : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) + (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    (![1, 0] : Fin 2 → ℝ) ∈ lfpRecessionCone K A d ∧
      Optimization.charnesCooperFeasible K A b d 1 ≠
        Optimization.charnesCooperHomogFeasible K A b d 1 := by
  intro K A b d
  have hmem : (![1, 0] : Fin 2 → ℝ) ∈ lfpRecessionCone K A d :=
    ⟨fun j ↦ by fin_cases j <;> norm_num, fun i ↦ Fin.elim0 i, by simp [d]⟩
  exact ⟨hmem, (charnesCooperFeasible_eq_homog_iff K A b d 1).not.mpr
    (Set.nonempty_iff_ne_empty.mp ⟨![1, 0], hmem⟩)⟩

end Witnesses

end PaperLib.Optimization.FractionalGlobal
