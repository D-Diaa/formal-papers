/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Liénard Vector Fields, Filippov Energy, Global Forward Flow, and Poincaré Return Map

This module develops the foundational analytic theory for $C^1$ planar Liénard systems
$\dot{x} = y - F(x)$, $\dot{y} = -g(x)$ on $\mathbb{R} \times \mathbb{R}$ under standard Lean
axioms:

1. **Vector field and Filippov energy**:
   `Analysis.DelayKrasovskiiLienard.lienardPlaneVectorField`,
   `Analysis.DelayKrasovskiiLienard.lienardFilippovEnergy`, smoothness, Fréchet derivative, odd
   symmetry, energy dissipation $\frac{d}{dt} E(\gamma(t)) = -g(x(t)) F(x(t))$, and compactness of
   energy sublevels (`isCompact_sublevel_lienardFilippovEnergy`).
2. **Liénard–Filippov system hypotheses and bridges**:
   `Analysis.DelayKrasovskiiLienard.IsLienardLimitCycleSystem`, projection and equivalence APIs,
   `Analysis.DelayKrasovskiiLienard.IsLienardLimitCycleSystem.of_damping_potential`,
   `Analysis.DelayKrasovskiiLienard.isLienardLimitCycleSystem_vanDerPol`, and
   `Analysis.DelayKrasovskiiLienard.IsLienardLimitCycleSystem.existsUnique_dampingZero`.
3. **Global forward flow**:
   `Analysis.DelayKrasovskiiLienard.lienardFlowMap`, semigroup cocycle, odd symmetry, origin
   invariance, forward/backward uniqueness, and joint continuity (`continuousOn_lienardFlowMap`).
4. **Half-return crossing times and Poincaré half-return map**:
   `Analysis.DelayKrasovskiiLienard.lienardHalfReturnTime`,
   `Analysis.DelayKrasovskiiLienard.lienardPoincareReturn`,
   `Analysis.DelayKrasovskiiLienard.lienardHalfReturnMaxX`, orbital half-return specification
   (`lienardHalfReturn_spec`), positivity, and continuity on $(0, \infty)$, together with the
   concrete Van der Pol flow witness `lienardEnergyFlow_vanDerPol_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Analysis.DelayKrasovskiiLienard

/-! ### 1. Planar Liénard Vector Field and Filippov Energy -/

section VectorFieldAndEnergy

/-- Planar Liénard vector field $(x, y) \mapsto (y - F(x), -g(x))$ on
$\mathbb{R} \times \mathbb{R}$. -/
@[expose]
def lienardPlaneVectorField (F g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2 - F p.1, -g p.1)

/-- Unapplied definitional identity for `lienardPlaneVectorField`. -/
theorem lienardPlaneVectorField_def (F g : ℝ → ℝ) :
    lienardPlaneVectorField F g = fun p ↦ (p.2 - F p.1, -g p.1) := rfl

/-- Pointwise evaluation of `lienardPlaneVectorField`. -/
@[simp, grind =]
theorem lienardPlaneVectorField_apply (F g : ℝ → ℝ) (p : ℝ × ℝ) :
    lienardPlaneVectorField F g p = (p.2 - F p.1, -g p.1) := rfl

/-- Equilibrium value of `lienardPlaneVectorField` at the origin when $F(0) = g(0) = 0$. -/
theorem lienardPlaneVectorField_zero {F g : ℝ → ℝ} (hF : F 0 = 0) (hg : g 0 = 0) :
    lienardPlaneVectorField F g (0, 0) = (0, 0) := by
  simp [lienardPlaneVectorField_apply, hF, hg]

/-- Odd symmetry of `lienardPlaneVectorField` when both $F$ and $g$ are odd. -/
theorem lienardPlaneVectorField_neg {F g : ℝ → ℝ} (hF : Function.Odd F) (hg : Function.Odd g)
    (p : ℝ × ℝ) : lienardPlaneVectorField F g (-p) = -lienardPlaneVectorField F g p := by
  ext <;> simp [lienardPlaneVectorField_apply, hF p.1, hg p.1]; ring

/-- Smoothness (`ContDiff`) of `lienardPlaneVectorField` from smoothness of $F$ and $g$. -/
theorem contDiff_lienardPlaneVectorField {F g : ℝ → ℝ} {n : ℕ∞ω}
    (hF : ContDiff ℝ n F) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (lienardPlaneVectorField F g) :=
  (contDiff_snd.sub (hF.comp contDiff_fst)).prodMk (hg.comp contDiff_fst).neg

/-- Explicit Fréchet derivative of `lienardPlaneVectorField` at $p = (x, y)$. -/
theorem hasFDerivAt_lienardPlaneVectorField {F g : ℝ → ℝ} {p : ℝ × ℝ} {F' g' : ℝ}
    (hF : HasDerivAt F F' p.1) (hg : HasDerivAt g g' p.1) :
    HasFDerivAt (lienardPlaneVectorField F g)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ) - (F' • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (-g' • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fun_sub
    (hF.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)).prodMk
    (((hg.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fun_neg).congr_fderiv
      (by rw [neg_smul]))

/-- Liénard–Filippov energy functional $E(x, y) = \int_0^x g(s)\,ds + y^2 / 2$. -/
@[expose]
noncomputable def lienardFilippovEnergy (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..p.1, g s) + p.2 ^ 2 / 2

/-- Unapplied definitional identity for `lienardFilippovEnergy`. -/
theorem lienardFilippovEnergy_def (g : ℝ → ℝ) :
    lienardFilippovEnergy g = fun p ↦ (∫ s in (0 : ℝ)..p.1, g s) + p.2 ^ 2 / 2 := rfl

/-- Pointwise evaluation of `lienardFilippovEnergy`. -/
@[simp, grind =]
theorem lienardFilippovEnergy_apply (g : ℝ → ℝ) (p : ℝ × ℝ) :
    lienardFilippovEnergy g p = (∫ s in (0 : ℝ)..p.1, g s) + p.2 ^ 2 / 2 := rfl

/-- Zero energy at the origin. -/
theorem lienardFilippovEnergy_zero (g : ℝ → ℝ) : lienardFilippovEnergy g (0, 0) = 0 := by
  simp [lienardFilippovEnergy_apply]

private lemma odd_potential_even (g : ℝ → ℝ) (hg_odd : Function.Odd g) (x : ℝ) :
    (∫ s in (0 : ℝ)..(-x), g s) = ∫ s in (0 : ℝ)..x, g s := by
  have hsub := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := x)
  rw [neg_zero, intervalIntegral.integral_congr fun s _ ↦ hg_odd s,
    intervalIntegral.integral_neg, intervalIntegral.integral_symm 0 (-x)] at hsub
  linarith

private lemma potential_nonneg_of_odd {g : ℝ → ℝ} (hg_odd : Function.Odd g)
    (hg_pos : ∀ x > 0, 0 < g x) (x : ℝ) : 0 ≤ ∫ s in (0 : ℝ)..x, g s := by
  have hg0 : g 0 = 0 := by have h := hg_odd 0; rw [neg_zero] at h; linarith
  have hnn : ∀ y ≥ 0, 0 ≤ ∫ s in (0 : ℝ)..y, g s := fun y hy ↦
    intervalIntegral.integral_nonneg hy fun s hs ↦
      (eq_or_lt_of_le hs.1).elim (fun h ↦ h ▸ hg0.ge) fun h ↦ (hg_pos s h).le
  exact (le_total 0 x).elim (hnn x) fun hx ↦
    (odd_potential_even g hg_odd x).symm ▸ hnn (-x) (neg_nonneg.mpr hx)

/-- Nonnegativity of `lienardFilippovEnergy` for odd restoring forces positive on $(0, \infty)$. -/
theorem lienardFilippovEnergy_nonneg {g : ℝ → ℝ} (hg_odd : Function.Odd g)
    (hg_pos : ∀ x > 0, 0 < g x) (p : ℝ × ℝ) : 0 ≤ lienardFilippovEnergy g p :=
  add_nonneg (potential_nonneg_of_odd hg_odd hg_pos p.1) (by positivity)

private lemma hasDerivWithinAt_lienardFilippovEnergy {F g : ℝ → ℝ} (hg : Continuous g)
    {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (lienardPlaneVectorField F g (γ t)) s t) :
    HasDerivWithinAt (fun u ↦ lienardFilippovEnergy g (γ u))
      (-g (γ t).1 * F (γ t).1) s t := by
  have hx : HasDerivWithinAt (fun u ↦ (γ u).1) ((γ t).2 - F (γ t).1) s t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have hy : HasDerivWithinAt (fun u ↦ (γ u).2) (-g (γ t).1) s t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have hG := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (γ t).1)
    (hg.stronglyMeasurableAtFilter volume (𝓝 (γ t).1)) hg.continuousAt
  have hG' : HasDerivWithinAt (fun u ↦ ∫ r in (0 : ℝ)..(γ u).1, g r)
      (g (γ t).1 * ((γ t).2 - F (γ t).1)) s t := by
    simpa only [Function.comp_def] using hG.comp_hasDerivWithinAt t hx
  have hy' : HasDerivWithinAt (fun u ↦ (γ u).2 ^ 2 / 2) ((γ t).2 * (-g (γ t).1)) s t := by
    simpa only [Pi.pow_apply] using ((hy.pow 2).div_const 2).congr_deriv (by ring)
  exact (hG'.add hy').congr_deriv (by ring)

/-- Derivative of `lienardFilippovEnergy` along any solution of `lienardPlaneVectorField F g`:
$\frac{d}{dt} E(\gamma(t)) = -g(x(t)) F(x(t))$. -/
theorem hasDerivAt_lienardFilippovEnergy {F g : ℝ → ℝ} (hg : Continuous g)
    {γ : ℝ → ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ (lienardPlaneVectorField F g (γ t)) t) :
    HasDerivAt (fun s ↦ lienardFilippovEnergy g (γ s)) (-g (γ t).1 * F (γ t).1) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_lienardFilippovEnergy hg hγ.hasDerivWithinAt)

private lemma continuous_lienardFilippovEnergy {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (lienardFilippovEnergy g) :=
  ((continuous_iff_continuousAt.mpr fun x ↦
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt).continuousAt).comp
    continuous_fst).add ((continuous_snd.pow 2).div_const 2)

/-- Compactness of every sublevel set $\{p \in \mathbb{R}^2 : E(p) \le C\}$ of
`lienardFilippovEnergy`. -/
theorem isCompact_sublevel_lienardFilippovEnergy {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_odd : Function.Odd g) (hg_pos : ∀ x > 0, 0 < g x)
    (hg_top : Tendsto (fun x ↦ ∫ s in (0 : ℝ)..x, g s) atTop atTop) (C : ℝ) :
    IsCompact {p : ℝ × ℝ | lienardFilippovEnergy g p ≤ C} := by
  let G : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  obtain ⟨B₁, hB₁⟩ := (tendsto_atTop.mp hg_top (max C 0 + 1)).exists_forall_of_atTop
  refine (isCompact_closedBall ((0 : ℝ), (0 : ℝ))
    (max (max B₁ 0) (Real.sqrt (2 * max C 0)))).of_isClosed_subset
    (isClosed_le (continuous_lienardFilippovEnergy hg_cont) continuous_const) fun p hp ↦ ?_
  have hp_le : lienardFilippovEnergy g p ≤ max C 0 := hp.trans (le_max_left _ _)
  have hG_nn := potential_nonneg_of_odd hg_odd hg_pos p.1
  have hG_le : G p.1 ≤ max C 0 := by
    rw [lienardFilippovEnergy_apply] at hp_le; linarith [sq_nonneg p.2]
  have hp1 : |p.1| ≤ max B₁ 0 := by
    by_contra hgt
    have hge := hB₁ |p.1| ((le_max_left B₁ 0).trans_lt (not_le.mp hgt)).le
    have hev : G |p.1| = G p.1 := (le_total 0 p.1).elim (fun h1 ↦ by rw [abs_of_nonneg h1])
      fun h1 ↦ by rw [abs_of_nonpos h1]; exact odd_potential_even g hg_odd p.1
    dsimp only [G] at hev; linarith
  have hp2 : |p.2| ≤ Real.sqrt (2 * max C 0) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [lienardFilippovEnergy_apply] at hp_le; linarith)
  rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (hp1.trans (le_max_left _ _)) (hp2.trans (le_max_right _ _))

end VectorFieldAndEnergy

/-! ### 2. `IsLienardLimitCycleSystem` Hypotheses and Bridges -/

section SystemClass

/-- Standard $C^1$ Liénard–Filippov hypotheses ensuring a unique, globally attracting limit
cycle for $\dot{x} = y - F(x)$, $\dot{y} = -g(x)$:
$F, g$ are $C^1$ and odd, $g > 0$ on $(0, \infty)$ with $\int_0^x g(s)\,ds \to +\infty$,
$F < 0$ on $(0, a)$, $F > 0$ and monotone on $(a, \infty)$ for some $a > 0$, and $F(x) \to +\infty$
as $x \to +\infty$. -/
@[expose]
def IsLienardLimitCycleSystem (F g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧ Function.Odd F ∧ ContDiff ℝ 1 g ∧ Function.Odd g ∧
    (∀ x > 0, 0 < g x) ∧ Tendsto (fun x ↦ ∫ s in (0 : ℝ)..x, g s) atTop atTop ∧
    (∃ a > 0, (∀ x ∈ Set.Ioo 0 a, F x < 0) ∧ (∀ x > a, 0 < F x) ∧
      MonotoneOn F (Set.Ioi a)) ∧ Tendsto F atTop atTop

/-- Definitional equality for `IsLienardLimitCycleSystem`. -/
theorem isLienardLimitCycleSystem_def (F g : ℝ → ℝ) :
    IsLienardLimitCycleSystem F g =
      (ContDiff ℝ 1 F ∧ Function.Odd F ∧ ContDiff ℝ 1 g ∧ Function.Odd g ∧
        (∀ x > 0, 0 < g x) ∧ Tendsto (fun x ↦ ∫ s in (0 : ℝ)..x, g s) atTop atTop ∧
        (∃ a > 0, (∀ x ∈ Set.Ioo 0 a, F x < 0) ∧ (∀ x > a, 0 < F x) ∧
          MonotoneOn F (Set.Ioi a)) ∧ Tendsto F atTop atTop) :=
  rfl

/-- Equivalence characterization for `IsLienardLimitCycleSystem`. -/
theorem isLienardLimitCycleSystem_iff {F g : ℝ → ℝ} :
    IsLienardLimitCycleSystem F g ↔
      ContDiff ℝ 1 F ∧ Function.Odd F ∧ ContDiff ℝ 1 g ∧ Function.Odd g ∧
        (∀ x > 0, 0 < g x) ∧ Tendsto (fun x ↦ ∫ s in (0 : ℝ)..x, g s) atTop atTop ∧
        (∃ a > 0, (∀ x ∈ Set.Ioo 0 a, F x < 0) ∧ (∀ x > a, 0 < F x) ∧
          MonotoneOn F (Set.Ioi a)) ∧ Tendsto F atTop atTop :=
  Iff.rfl

/-- $C^1$ regularity of $F$ extracted from `IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.contDiff_F {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) : ContDiff ℝ 1 F := hsys.1

/-- Odd symmetry of $F$ extracted from `IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.odd_F {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) : Function.Odd F := hsys.2.1

/-- $C^1$ regularity of $g$ extracted from `IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.contDiff_g {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) : ContDiff ℝ 1 g := hsys.2.2.1

/-- Odd symmetry of $g$ extracted from `IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.odd_g {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) : Function.Odd g := hsys.2.2.2.1

/-- Strict positivity of $g$ on $(0, \infty)$ extracted from `IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.g_pos {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) : ∀ x > 0, 0 < g x := hsys.2.2.2.2.1

/-- Potential coercivity extracted from `IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.tendsto_potential_atTop {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) :
    Tendsto (fun x ↦ ∫ s in (0 : ℝ)..x, g s) atTop atTop := hsys.2.2.2.2.2.1

/-- Existence of the positive damping threshold $a > 0$ extracted from
`IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.exists_damping_zero {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) :
    ∃ a > 0, (∀ x ∈ Set.Ioo 0 a, F x < 0) ∧ (∀ x > a, 0 < F x) ∧
      MonotoneOn F (Set.Ioi a) := hsys.2.2.2.2.2.2.1

/-- Growth $F(x) \to +\infty$ extracted from `IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.tendsto_F_atTop {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) : Tendsto F atTop atTop := hsys.2.2.2.2.2.2.2

/-- Odd symmetry forces $F(0) = 0$ for any `IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.f_zero {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) : F 0 = 0 := by
  have h := hsys.odd_F 0; rw [neg_zero] at h; linarith

/-- Odd symmetry forces $g(0) = 0$ for any `IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.g_zero {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) : g 0 = 0 := by
  have h := hsys.odd_g 0; rw [neg_zero] at h; linarith

/-- Continuity and sign change force $F(a) = 0$ at the damping threshold $a > 0$. -/
theorem IsLienardLimitCycleSystem.dampingZero_val {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {a : ℝ} (ha : 0 < a)
    (hneg : ∀ x ∈ Set.Ioo 0 a, F x < 0) (hpos : ∀ x > a, 0 < F x) : F a = 0 :=
  le_antisymm
    (le_of_tendsto (hsys.contDiff_F.continuous.continuousWithinAt : Tendsto F (𝓝[<] a) (𝓝 (F a)))
      (by filter_upwards [Ioo_mem_nhdsLT ha] with x hx; exact (hneg x hx).le))
    (ge_of_tendsto (hsys.contDiff_F.continuous.continuousWithinAt : Tendsto F (𝓝[>] a) (𝓝 (F a)))
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hpos x hx).le))

/-- Uniqueness of the positive zero of $F$ for any `IsLienardLimitCycleSystem F g`. -/
theorem IsLienardLimitCycleSystem.existsUnique_dampingZero {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) : ∃! a : ℝ, 0 < a ∧ F a = 0 := by
  obtain ⟨a, ha, hneg, hpos, _⟩ := hsys.exists_damping_zero
  refine ⟨a, ⟨ha, hsys.dampingZero_val ha hneg hpos⟩, fun a' ⟨ha', hFa'⟩ ↦ ?_⟩
  rcases lt_trichotomy a' a with hlt | rfl | hgt
  · exact absurd hFa' (hneg a' ⟨ha', hlt⟩).ne
  · rfl
  · exact absurd hFa' (hpos a' hgt).ne'

/-- Equality of any positive zero $a$ of $F$ with the threshold $a'$ from `exists_damping_zero`. -/
theorem IsLienardLimitCycleSystem.dampingZero_eq_of_spec {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {a a' : ℝ} (ha : 0 < a) (hFa : F a = 0)
    (ha' : 0 < a') (hneg' : ∀ x ∈ Ioo 0 a', F x < 0) (hpos' : ∀ x > a', 0 < F x) : a = a' := by
  obtain ⟨_, _, huniq⟩ := hsys.existsUnique_dampingZero
  exact (huniq a ⟨ha, hFa⟩).trans (huniq a' ⟨ha', hsys.dampingZero_val ha' hneg' hpos'⟩).symm

/-- Bridge from second-order Liénard damping/potential data $(\mu, h, V)$ to
`IsLienardLimitCycleSystem` for $F(x) = \mu \int_0^x h(s)\,ds$ and $g = V'$. -/
theorem IsLienardLimitCycleSystem.of_damping_potential {μ : ℝ} {h V : ℝ → ℝ}
    (hμ : 0 < μ) (hh_cd : ContDiff ℝ 1 h) (hh_even : Function.Even h)
    (hV_cd : ContDiff ℝ 2 V) (hV_even : Function.Even V)
    (hV_pos : ∀ x > 0, 0 < deriv V x) (hV_top : Tendsto V atTop atTop)
    (h_zero : ∃ a > 0, (∀ x ∈ Set.Ioo 0 a, (∫ s in (0 : ℝ)..x, h s) < 0) ∧
      (∀ x > a, 0 < ∫ s in (0 : ℝ)..x, h s) ∧
      MonotoneOn (fun x ↦ ∫ s in (0 : ℝ)..x, h s) (Set.Ioi a))
    (h_top : Tendsto (fun x ↦ ∫ s in (0 : ℝ)..x, h s) atTop atTop) :
    IsLienardLimitCycleSystem (fun x ↦ μ * ∫ s in (0 : ℝ)..x, h s) (deriv V) := by
  have hprim_d : ∀ x : ℝ, HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, h s) (h x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hh_cd.continuous.intervalIntegrable 0 x)
      (hh_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hh_cd.continuous.continuousAt
  have hprim_cd : ContDiff ℝ 1 (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, h s) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hprim_d x).differentiableAt, fun htop ↦ by simp at htop, ?_⟩
    rw [show deriv (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, h s) = h from funext fun x ↦ (hprim_d x).deriv]
    exact hh_cd.of_le (by norm_num)
  have hV_cd' : ContDiff ℝ 1 (deriv V) :=
    (contDiff_succ_iff_deriv.mp (hV_cd : ContDiff ℝ ((1 : ℕ∞ω) + 1) V)).2.2
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable (by norm_num)
  refine ⟨contDiff_const.mul hprim_cd, fun x ↦ ?_, hV_cd', fun x ↦ ?_, hV_pos, ?_, ?_,
      h_top.const_mul_atTop hμ⟩
  · have hsub := intervalIntegral.integral_comp_neg h (a := (0 : ℝ)) (b := x)
    rw [neg_zero, intervalIntegral.integral_congr fun s _ ↦ hh_even s,
      intervalIntegral.integral_symm 0 (-x)] at hsub
    dsimp only
    rw [show (∫ s in (0 : ℝ)..(-x), h s) = -(∫ s in (0 : ℝ)..x, h s) by linarith, mul_neg]
  · have hcomp : HasDerivAt (fun s ↦ V (-s)) (-deriv V (-x)) x := by
      simpa [Function.comp_def, mul_comm] using (hV_diff (-x)).hasDerivAt.scomp x (hasDerivAt_neg x)
    rw [show (fun s ↦ V (-s)) = V from funext hV_even] at hcomp; linarith [hcomp.deriv]
  · have heq : (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, deriv V s) = fun x ↦ V x - V 0 := funext fun x ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hV_diff s).hasDerivAt)
        (hV_cd'.continuous.intervalIntegrable 0 x)
    rw [heq]; exact hV_top.atTop_add tendsto_const_nhds
  · obtain ⟨a, ha, hneg, hpos, hmono⟩ := h_zero
    exact ⟨a, ha, fun x hx ↦ mul_neg_of_pos_of_neg hμ (hneg x hx),
      fun x hx ↦ mul_pos hμ (hpos x hx), fun _ hx _ hy hxy ↦
        mul_le_mul_of_nonneg_left (hmono hx hy hxy) hμ.le⟩

/-- Every Van der Pol oscillator with parameter $\mu > 0$ satisfies `IsLienardLimitCycleSystem`. -/
theorem isLienardLimitCycleSystem_vanDerPol {μ : ℝ} (hμ : 0 < μ) :
    IsLienardLimitCycleSystem (fun x ↦ μ * (x ^ 3 / 3 - x)) id := by
  have hint_id : ∀ x : ℝ, (∫ s in (0 : ℝ)..x, id s) = x ^ 2 / 2 := fun x ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
      simpa using ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
      (continuous_id.intervalIntegrable 0 x)).trans (by ring)
  have hsq3 : ∀ {x : ℝ}, Real.sqrt 3 < x → 3 < x ^ 2 := fun {x} hx ↦ by
    have hx_pos : 0 < x := (Real.sqrt_pos.mpr (by norm_num)).trans hx
    rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact sq_lt_sq' (by linarith [Real.sqrt_nonneg 3]) hx
  refine ⟨contDiff_const.mul (((contDiff_id.pow 3).div_const 3).sub contDiff_id),
    fun x ↦ by ring, contDiff_id, fun _ ↦ rfl, fun _ hx ↦ hx, ?_,
    ⟨Real.sqrt 3, Real.sqrt_pos.mpr (by norm_num), ?_, ?_, ?_⟩, ?_⟩
  · simp_rw [hint_id]
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  · intro x hx
    have hx3 : x ^ 2 < 3 := by
      rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact sq_lt_sq' (by linarith [hx.1, Real.sqrt_nonneg 3]) hx.2
    exact mul_neg_of_pos_of_neg hμ (by nlinarith [hx.1])
  · intro x hx
    have hx_pos : 0 < x := (Real.sqrt_pos.mpr (by norm_num)).trans hx
    have := hsq3 hx; exact mul_pos hμ (by nlinarith [hx_pos])
  · intro x hx y hy hxy
    have := hsq3 hx; have hx_pos : 0 < x := (Real.sqrt_pos.mpr (by norm_num)).trans hx
    dsimp only; nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ (y ^ 2 + y * x + x ^ 2) / 3 - 1 by nlinarith)]
  · rw [show (fun x : ℝ ↦ μ * (x ^ 3 / 3 - x)) = fun x ↦ μ * (x * (x ^ 2 / 3 - 1)) by
      funext _; ring]
    exact (tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)))).const_mul_atTop
      hμ

end SystemClass

/-! ### 3. Global Forward Flow on $\mathbb{R} \times \mathbb{R}$ -/

section GlobalFlow

private lemma exists_energy_rate_bound {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x : ℝ, -g x * F x ≤ M₀ := by
  obtain ⟨a, ha, _, hF_pos, _⟩ := hsys.exists_damping_zero
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    ((hsys.contDiff_g.continuous.neg).mul hsys.contDiff_F.continuous).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  rcases le_or_gt |x| a with hle | hgt
  · exact (le_abs_self _).trans ((hB x (abs_le.mp hle)).trans (le_max_left _ _))
  · have heven : g x * F x = g |x| * F |x| := (le_total 0 x).elim
      (fun h1 ↦ by rw [abs_of_nonneg h1])
      fun h1 ↦ by rw [abs_of_nonpos h1, hsys.odd_g x, hsys.odd_F x]; ring
    have hpos_abs := mul_nonneg (hsys.g_pos |x| (ha.trans hgt)).le (hF_pos |x| hgt).le
    exact (show -g x * F x ≤ 0 by nlinarith).trans (le_max_right _ _)

private lemma energy_bound_along_plane_sol {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {T M₀ : ℝ} (hbound : ∀ x : ℝ, -g x * F x ≤ M₀) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (lienardPlaneVectorField F g (γ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, lienardFilippovEnergy g (γ t) ≤ lienardFilippovEnergy g (γ 0) + M₀ * t := by
  intro t ht
  have hd : ∀ r ∈ Icc 0 t, HasDerivWithinAt (fun s ↦ lienardFilippovEnergy g (γ s) - M₀ * s)
      (-g (γ r).1 * F (γ r).1 - M₀) (Icc 0 t) r := fun r hr ↦
    ((hasDerivWithinAt_lienardFilippovEnergy hsys.contDiff_g.continuous
      ((hγ r ⟨hr.1, hr.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))).sub
      ((hasDerivAt_id r).const_mul M₀).hasDerivWithinAt).congr_deriv (by simp)
  have hle := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun r hr ↦ (hd r hr).continuousWithinAt)
    (fun r hr ↦ (hd r (interior_subset hr)).mono interior_subset)
    (fun r _ ↦ sub_nonpos.mpr (hbound (γ r).1))) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  simp only [mul_zero, sub_zero] at hle; linarith

private lemma exists_globalPlaneSol {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (lienardPlaneVectorField F g) univ p₀ γ ∧
      ∀ δ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (lienardPlaneVectorField F g) univ p₀ δ →
        EqOn δ γ (Ici 0) := by
  have hv_lip : LocallyLipschitzOn (univ : Set (ℝ × ℝ)) (lienardPlaneVectorField F g) :=
    (contDiff_lienardPlaneVectorField hsys.contDiff_F
      hsys.contDiff_g).locallyLipschitz.locallyLipschitzOn
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ p₀) with
    ⟨γ, hγ, huniq⟩ | ⟨T_max, _, γ, _, hγ, _, hexit⟩
  · exact ⟨γ, hγ, huniq⟩
  · obtain ⟨M₀, hM₀, hbound⟩ := exists_energy_rate_bound hsys
    obtain ⟨t₀, ht₀, hout⟩ :=
      hexit {q | lienardFilippovEnergy g q ≤ lienardFilippovEnergy g p₀ + M₀ * T_max}
      (isCompact_sublevel_lienardFilippovEnergy hsys.contDiff_g.continuous
        hsys.odd_g hsys.g_pos hsys.tendsto_potential_atTop _) (subset_univ _)
    have hE := energy_bound_along_plane_sol hsys hbound
      (fun r hr ↦ (hγ.restrict_Icc ht₀.1 ht₀.2).hasDerivWithinAt hr) t₀ ⟨ht₀.1, le_rfl⟩
    rw [(hγ.restrict_Icc ht₀.1 ht₀.2).apply_zero] at hE
    exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩
      (hE.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht₀.2.le hM₀) _)))

/-- Global forward semiflow $(t, p_0) \mapsto \varphi(t, p_0)$ of `lienardPlaneVectorField F g`
on $\mathbb{R} \times \mathbb{R}$ (returning $p_0$ outside `IsLienardLimitCycleSystem F g`). -/
noncomputable def lienardFlowMap (F g : ℝ → ℝ) (t : ℝ) (p₀ : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if h : IsLienardLimitCycleSystem F g then (exists_globalPlaneSol h p₀).choose t else p₀

private lemma flowMap_eq_choose {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) :
    (fun t ↦ lienardFlowMap F g t p₀) = (exists_globalPlaneSol hsys p₀).choose := by
  classical
  funext t; dsimp only [lienardFlowMap]; exact dite_eq_left hsys

private lemma isGlobalForwardODESol_flow {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (lienardPlaneVectorField F g) univ p₀
      (fun t ↦ lienardFlowMap F g t p₀) := by
  rw [flowMap_eq_choose hsys p₀]; exact (exists_globalPlaneSol hsys p₀).choose_spec.1

/-- Definitional evaluation of `lienardFlowMap` at time $t = 0$. -/
@[simp]
theorem lienardFlowMap_zero (F g : ℝ → ℝ) (p₀ : ℝ × ℝ) : lienardFlowMap F g 0 p₀ = p₀ := by
  classical
  by_cases h : IsLienardLimitCycleSystem F g
  · exact (isGlobalForwardODESol_flow h p₀).apply_zero
  · dsimp only [lienardFlowMap]; exact dite_eq_right h

/-- Right-derivative identity for `lienardFlowMap` on $[0, \infty)$. -/
theorem hasDerivWithinAt_lienardFlowMap {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ lienardFlowMap F g s p₀)
      (lienardPlaneVectorField F g (lienardFlowMap F g t p₀)) (Ici 0) t :=
  (isGlobalForwardODESol_flow hsys p₀).hasDerivWithinAt ht

/-- Interior derivative identity for `lienardFlowMap` for all $t > 0$. -/
theorem hasDerivAt_lienardFlowMap {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ lienardFlowMap F g s p₀)
      (lienardPlaneVectorField F g (lienardFlowMap F g t p₀)) t :=
  (isGlobalForwardODESol_flow hsys p₀).hasDerivAt ht

/-- Backward-in-time uniqueness on $[a, b]$: any two `lienardPlaneVectorField F g` solutions on
$[a, b]$ matching at $b$ agree identically on $[a, b]$. -/
theorem lienardFlowMap_eqOn_of_hasDerivWithinAt_right {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hγ₁ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₁ (lienardPlaneVectorField F g (γ₁ t)) (Icc a b) t)
    (hγ₂ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₂ (lienardPlaneVectorField F g (γ₂ t)) (Icc a b) t)
    (hb : γ₁ b = γ₂ b) : EqOn γ₁ γ₂ (Icc a b) := by
  have hv_lip : LocallyLipschitzOn (univ : Set (ℝ × ℝ))
      (fun y ↦ -lienardPlaneVectorField F g y) :=
    (contDiff_lienardPlaneVectorField hsys.contDiff_F
      hsys.contDiff_g).neg.locallyLipschitz.locallyLipschitzOn
  have hmaps : MapsTo (fun s : ℝ ↦ b - s) (Icc 0 (b - a)) (Icc a b) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsol (γ : ℝ → ℝ × ℝ)
      (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (lienardPlaneVectorField F g (γ t)) (Icc a b) t) :
      ODE.IsLocalForwardODESol (fun y ↦ -lienardPlaneVectorField F g y) univ (γ b) (b - a)
        (fun s ↦ γ (b - s)) :=
    ⟨sub_nonneg.mpr hab, by simp, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      simpa only [Function.comp_def, neg_one_smul] using
        (hγ (b - s) (hmaps hs)).scomp s ((hasDerivAt_id' s).const_sub b).hasDerivWithinAt hmaps⟩
  have hsol₂ := hsol γ₂ hγ₂; rw [← hb] at hsol₂
  intro t ht
  simpa only [sub_sub_cancel] using ODE.eqOn_Icc_of_locallyLipschitzOn hv_lip
    (hsol γ₁ hγ₁) hsol₂ ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩

/-- Forward uniqueness: any solution on $[0, \infty)$ agrees with `lienardFlowMap`. -/
theorem eqOn_lienardFlowMap_of_hasDerivWithinAt {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {γ : ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} (hγ0 : γ 0 = p₀)
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (lienardPlaneVectorField F g (γ t)) (Ici 0) t) :
    EqOn γ (fun t ↦ lienardFlowMap F g t p₀) (Ici 0) := by
  rw [flowMap_eq_choose hsys p₀]
  exact (exists_globalPlaneSol hsys p₀).choose_spec.2 γ ⟨hγ0, fun _ _ ↦ mem_univ _, hγ⟩

/-- Forward semigroup law for `lienardFlowMap`. -/
theorem lienardFlowMap_add {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    lienardFlowMap F g (t + s) p₀ = lienardFlowMap F g t (lienardFlowMap F g s p₀) :=
  ODE.eqOn_Ici_of_locallyLipschitzOn
    (contDiff_lienardPlaneVectorField hsys.contDiff_F
      hsys.contDiff_g).locallyLipschitz.locallyLipschitzOn
    ((isGlobalForwardODESol_flow hsys p₀).shift hs)
    (isGlobalForwardODESol_flow hsys (lienardFlowMap F g s p₀)) ht

/-- Odd spatial symmetry of `lienardFlowMap`. -/
theorem lienardFlowMap_neg_state {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lienardFlowMap F g t (-p₀) = -lienardFlowMap F g t p₀ :=
  (eqOn_lienardFlowMap_of_hasDerivWithinAt hsys (γ := fun u ↦ -lienardFlowMap F g u p₀)
    (p₀ := -p₀) (by simp) fun s hs ↦
      ((hasDerivWithinAt_lienardFlowMap hsys p₀ hs).fun_neg).congr_deriv
        (lienardPlaneVectorField_neg hsys.odd_F hsys.odd_g _).symm) ht |>.symm

/-- Equilibrium invariance at the origin. -/
@[simp]
theorem lienardFlowMap_zero_state {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {t : ℝ} (ht : 0 ≤ t) : lienardFlowMap F g t (0, 0) = (0, 0) :=
  (eqOn_lienardFlowMap_of_hasDerivWithinAt hsys rfl fun s _ ↦
    (hasDerivAt_const s ((0 : ℝ), (0 : ℝ))).hasDerivWithinAt.congr_deriv
      (lienardPlaneVectorField_zero hsys.f_zero hsys.g_zero).symm) ht |>.symm

/-- Non-vanishing of forward trajectories starting away from $(0, 0)$. -/
theorem lienardFlowMap_eq_zero_iff {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {p₀ : ℝ × ℝ} {t : ℝ} (ht : 0 ≤ t) :
    lienardFlowMap F g t p₀ = (0, 0) ↔ p₀ = (0, 0) := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact lienardFlowMap_zero_state hsys ht⟩
  simpa only [lienardFlowMap_zero] using lienardFlowMap_eqOn_of_hasDerivWithinAt_right hsys ht
    (fun s hs ↦ (hasDerivWithinAt_lienardFlowMap hsys p₀ hs.1).mono Icc_subset_Ici_self)
    (fun s _ ↦ (hasDerivAt_const s ((0 : ℝ), (0 : ℝ))).hasDerivWithinAt.congr_deriv
      (lienardPlaneVectorField_zero hsys.f_zero hsys.g_zero).symm)
    h0 ⟨le_rfl, ht⟩

/-- Joint continuity of `lienardFlowMap` on $[0, \infty) \times (\mathbb{R} \times \mathbb{R})$. -/
theorem continuousOn_lienardFlowMap {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ lienardFlowMap F g q.1 q.2) (Ici 0 ×ˢ univ) := by
  intro ⟨t₀, p₀⟩ hp₀
  have ht₀ : 0 ≤ t₀ := hp₀.1; let T : ℝ := t₀ + 1; have hT : 0 < T := by positivity
  let φ := lienardFlowMap F g
  obtain ⟨M₀, hM₀, hbound⟩ := exists_energy_rate_bound hsys
  obtain ⟨E_init, hE_init⟩ := (isCompact_closedBall p₀ 1).exists_bound_of_continuousOn
    (continuous_lienardFilippovEnergy hsys.contDiff_g.continuous).continuousOn
  let K_trap : Set (ℝ × ℝ) := {z | lienardFilippovEnergy g z ≤ max E_init 0 + M₀ * T}
  have hK_comp : IsCompact K_trap := isCompact_sublevel_lienardFilippovEnergy
    hsys.contDiff_g.continuous hsys.odd_g hsys.g_pos hsys.tendsto_potential_atTop _
  have hV_cd := contDiff_lienardPlaneVectorField hsys.contDiff_F hsys.contDiff_g
  obtain ⟨L, hL⟩ := (hV_cd.locallyLipschitz.locallyLipschitzOn.mono
    (subset_univ _)).exists_lipschitzOnWith_of_compact hK_comp
  obtain ⟨M_f, hM_f⟩ := hK_comp.exists_bound_of_continuousOn hV_cd.continuous.continuousOn
  have htrap : ∀ p ∈ Metric.closedBall p₀ 1, ∀ s ∈ Icc 0 T, φ s p ∈ K_trap := fun p hp s hs ↦ by
    have hE := energy_bound_along_plane_sol hsys hbound (γ := fun r ↦ φ r p)
      (fun r hr ↦ (hasDerivWithinAt_lienardFlowMap hsys p hr.1).mono Icc_subset_Ici_self) s hs
    rw [show φ 0 p = p from lienardFlowMap_zero F g p] at hE
    exact hE.trans (add_le_add ((le_abs_self _).trans ((hE_init p hp).trans (le_max_left _ _)))
      (mul_le_mul_of_nonneg_left hs.2 hM₀))
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  let η₁ := ε / (2 * Real.exp ((L : ℝ) * T)); let η₂ := ε / (2 * (M_f + 1))
  let δ := min 1 (min η₁ η₂)
  have hM_nn : 0 ≤ M_f := (norm_nonneg _).trans (hM_f p₀ (by
    simpa [φ] using htrap p₀ (Metric.mem_closedBall_self zero_le_one) 0 ⟨le_rfl, hT.le⟩))
  refine ⟨δ, lt_min zero_lt_one (lt_min (by positivity) (by positivity)),
    fun ⟨t, p⟩ ⟨ht0, _⟩ hd ↦ ?_⟩
  have hdt : |t - t₀| < δ := by simpa only [Real.dist_eq] using (le_max_left _ _).trans_lt hd
  have hdp : dist p p₀ < δ := (le_max_right _ _).trans_lt hd
  have ht_Icc : t ∈ Icc 0 T :=
    ⟨ht0, by dsimp [T]; linarith [(abs_lt.mp (hdt.trans_le (min_le_left _ _))).2]⟩
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ ↦ lienardPlaneVectorField F g) (s := fun _ ↦ K_trap) (K := L)
    (a := 0) (b := T) (f := fun s ↦ φ s p) (g := fun s ↦ φ s p₀) (δ := dist p p₀)
    (fun _ _ ↦ hL) ((isGlobalForwardODESol_flow hsys p).restrict_Icc hT.le).continuousOn
    (fun s hs ↦ (isGlobalForwardODESol_flow hsys p).hasDerivWithinAt_Ici hs.1)
    (fun s hs ↦ htrap p (hdp.trans_le (min_le_left _ _)).le s (Ico_subset_Icc_self hs))
    ((isGlobalForwardODESol_flow hsys p₀).restrict_Icc hT.le).continuousOn
    (fun s hs ↦ (isGlobalForwardODESol_flow hsys p₀).hasDerivWithinAt_Ici hs.1)
    (fun s hs ↦ htrap p₀ (Metric.mem_closedBall_self zero_le_one) s (Ico_subset_Icc_self hs))
    (by simp [φ]) t ht_Icc
  simp only [sub_zero] at hgron
  have hpart1 : dist (φ t p) (φ t p₀) < ε / 2 := by
    have h1 := hdp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_Icc.2 L.coe_nonneg)
    calc dist (φ t p) (φ t p₀) ≤ dist p p₀ * Real.exp ((L : ℝ) * t) := hgron
      _ ≤ dist p p₀ * Real.exp ((L : ℝ) * T) := mul_le_mul_of_nonneg_left h2 dist_nonneg
      _ < η₁ * Real.exp ((L : ℝ) * T) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ = ε / 2 := by dsimp [η₁]; field_simp
  have hpart2 : dist (φ t p₀) (φ t₀ p₀) < ε / 2 := by
    have h1 := hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ φ s p₀) (f' := fun s ↦ lienardPlaneVectorField F g (φ s p₀))
      (s := Icc 0 T) (C := M_f)
      (fun s hs ↦
        (isGlobalForwardODESol_flow hsys p₀).restrict_Icc hT.le |>.hasDerivWithinAt hs)
      (fun s hs ↦ hM_f (φ s p₀) (htrap p₀ (Metric.mem_closedBall_self zero_le_one) s hs))
      (convex_Icc 0 T) ⟨ht₀, by dsimp [T]; linarith⟩ ht_Icc
    rw [← dist_eq_norm, Real.norm_eq_abs] at hmv
    calc dist (φ t p₀) (φ t₀ p₀) ≤ M_f * |t - t₀| := hmv
      _ ≤ (M_f + 1) * |t - t₀| := by gcongr; linarith
      _ < (M_f + 1) * η₂ := mul_lt_mul_of_pos_left h1 (by linarith)
      _ = ε / 2 := by dsimp [η₂]; field_simp
  linarith [dist_triangle (φ t p) (φ t p₀) (φ t₀ p₀)]

/-- First-coordinate derivative of `lienardFlowMap` for $t > 0$. -/
theorem hasDerivAt_lienardFlowMap_fst {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (lienardFlowMap F g s p₀).1)
      ((lienardFlowMap F g t p₀).2 - F (lienardFlowMap F g t p₀).1) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_lienardFlowMap hsys p₀ ht)

/-- Second-coordinate derivative of `lienardFlowMap` for $t > 0$. -/
theorem hasDerivAt_lienardFlowMap_snd {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (lienardFlowMap F g s p₀).2) (-g (lienardFlowMap F g t p₀).1) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_lienardFlowMap hsys p₀ ht)

/-- First-coordinate continuity of `lienardFlowMap` on $[0, \infty)$. -/
theorem continuousOn_lienardFlowMap_fst {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) : ContinuousOn (fun t ↦ (lienardFlowMap F g t p₀).1) (Ici 0) := fun t ht ↦
  continuousAt_fst.comp_continuousWithinAt ((isGlobalForwardODESol_flow hsys p₀).continuousOn t ht)

/-- Second-coordinate continuity of `lienardFlowMap` on $[0, \infty)$. -/
theorem continuousOn_lienardFlowMap_snd {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    (p₀ : ℝ × ℝ) : ContinuousOn (fun t ↦ (lienardFlowMap F g t p₀).2) (Ici 0) := fun t ht ↦
  continuousAt_snd.comp_continuousWithinAt ((isGlobalForwardODESol_flow hsys p₀).continuousOn t ht)

/-- Energy change identity along `lienardFlowMap` over $[a, b] \subseteq [0, \infty)$. -/
theorem energy_sub_eq_integral_lienardFlowMap {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) (p₀ : ℝ × ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, -g (lienardFlowMap F g t p₀).1 * F (lienardFlowMap F g t p₀).1 =
      lienardFilippovEnergy g (lienardFlowMap F g b p₀) -
        lienardFilippovEnergy g (lienardFlowMap F g a p₀) := by
  have hf := (isGlobalForwardODESol_flow hsys p₀).continuousOn.mono
    fun t (ht : t ∈ Icc a b) ↦ ha.trans ht.1
  have hcont_d : ContinuousOn (fun t ↦ -g (lienardFlowMap F g t p₀).1 *
      F (lienardFlowMap F g t p₀).1) (Icc a b) :=
    ((hsys.contDiff_g.continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn hf)).neg).mul
      (hsys.contDiff_F.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hf))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((continuous_lienardFilippovEnergy hsys.contDiff_g.continuous).comp_continuousOn hf)
    (fun t ht ↦ hasDerivAt_lienardFilippovEnergy hsys.contDiff_g.continuous
      (hasDerivAt_lienardFlowMap hsys p₀ (ha.trans_lt ht.1)))
    (hcont_d.intervalIntegrable_of_Icc hab)

end GlobalFlow

/-! ### 4. Half-Return Crossing Times and Poincaré Half-Return Map -/

section PoincareReturn

private lemma eventually_neg_of_hasDerivWithinAt_neg {ψ : ℝ → ℝ} {d : ℝ}
    (hψ0 : ψ 0 = 0) (hd : d < 0) (hderiv : HasDerivWithinAt ψ d (Ici 0) 0) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ψ t < 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ hx ↦ ⟨hx.le, hx.ne'⟩)) (isOpen_Iio.mem_nhds hd))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hlt : slope ψ 0 t < 0 := hball
    ⟨by rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2, ht.1⟩
  rwa [slope_def_field, hψ0, sub_zero, sub_zero, div_lt_iff₀ ht.1, zero_mul] at hlt

private lemma not_all_neg_Ioo_of_hasDerivAt_neg {ψ : ℝ → ℝ} {t' d : ℝ}
    (ht' : 0 < t') (hψ : ψ t' = 0) (hd : d < 0) (hderiv : HasDerivAt ψ d t') :
    ¬ ∀ s ∈ Ioo 0 t', ψ s < 0 := by
  intro hall
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono t' (s := Iio t') fun _ hs ↦ ne_of_lt hs)) (isOpen_Iio.mem_nhds hd))
  let s : ℝ := max (t' / 2) (t' - δ / 2)
  have hs_lt : s < t' := max_lt (half_lt_self ht') (by linarith)
  have hs_pos : 0 < s := lt_of_lt_of_le (half_pos ht') (le_max_left _ _)
  have hsl : slope ψ t' s < 0 := hball ⟨by
    rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    linarith [le_max_right (t' / 2) (t' - δ / 2)], hs_lt⟩
  rw [slope_def_field, hψ, sub_zero, div_neg_iff] at hsl
  rcases hsl with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [hall s ⟨hs_pos, hs_lt⟩]

private lemma linear_drop_of_deriv_le {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioo a b, f' t ≤ -c) : f b ≤ f a - c * (b - a) := by
  have hanti : AntitoneOn (fun t ↦ f t + c * t) (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) (hcont.add (continuousOn_const.mul continuousOn_id))
      (fun t ht ↦ by rw [interior_Icc] at ht; exact ((hderiv t ht).fun_add
        ((hasDerivAt_id' t).const_mul c)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd := ((hderiv t ht).fun_add ((hasDerivAt_id' t).const_mul c)).congr_deriv
          (show f' t + c * 1 = f' t + c by ring)
        rw [hd.deriv]; linarith [hle t ht]
  linarith [hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]

private lemma sInf_first_zero_of_pos {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ici 0))
    (h0 : 0 < φ 0) (hne : {t : ℝ | 0 < t ∧ φ t ≤ 0}.Nonempty) :
    let t₀ := sInf {t : ℝ | 0 < t ∧ φ t ≤ 0}
    0 < t₀ ∧ φ t₀ = 0 ∧ ∀ t ∈ Ico 0 t₀, 0 < φ t := by
  let S := {t : ℝ | 0 < t ∧ φ t ≤ 0}; have hbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.le⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcont.continuousWithinAt (x := 0) le_rfl (isOpen_Ioi.mem_nhds h0))
  have ht₀ : 0 < sInf S := lt_of_lt_of_le hδ (le_csInf hne fun t ht ↦ by
    by_contra hlt; exact (not_le.mpr (hsub ⟨by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]; exact not_le.mp hlt,
      ht.1.le⟩)) ht.2)
  have hpos : ∀ t ∈ Ico 0 (sInf S), 0 < φ t := fun t ht ↦
    (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ h0) fun htp ↦ by
      by_contra hle; exact absurd (csInf_le hbdd ⟨htp, not_lt.mp hle⟩) ht.2.not_ge
  have hle : φ (sInf S) ≤ 0 := by
    by_contra hlt
    obtain ⟨η, hη, hsub'⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont.continuousWithinAt ht₀.le (isOpen_Ioi.mem_nhds (not_le.mp hlt)))
    obtain ⟨t, ht_S, ht_dist⟩ := Metric.mem_closure_iff.mp (csInf_mem_closure hne hbdd) η hη
    exact (not_le.mpr (hsub' ⟨by simpa [mem_ball, dist_comm] using ht_dist, ht_S.1.le⟩)) ht_S.2
  have hge : 0 ≤ φ (sInf S) := ge_of_tendsto ((hcont.continuousWithinAt ht₀.le).mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht₀) fun _ h ↦ h.1.le)))
    (by filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht; exact (hpos t ⟨ht.1.le, ht.2⟩).le)
  exact ⟨ht₀, le_antisymm hle hge, hpos⟩

/-- Every trajectory starting at $p_0$ with $x_0 \ge 0$ and $y_0 > F(x_0)$ hits the characteristic
curve $y = F(x)$ at some first positive time $t_1 > 0$ with $x(t_1) > 0$. -/
theorem lienardHalfReturn_turnTime_exists {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {p₀ : ℝ × ℝ} (hx₀ : 0 ≤ p₀.1) (hy₀ : F p₀.1 < p₀.2) :
    ∃ t₁ > 0, (lienardFlowMap F g t₁ p₀).2 = F (lienardFlowMap F g t₁ p₀).1 ∧
      (∀ t ∈ Ico 0 t₁, F (lienardFlowMap F g t p₀).1 < (lienardFlowMap F g t p₀).2) ∧
      StrictMonoOn (fun t ↦ (lienardFlowMap F g t p₀).1) (Icc 0 t₁) ∧
      StrictAntiOn (fun t ↦ (lienardFlowMap F g t p₀).2) (Icc 0 t₁) ∧
      0 < (lienardFlowMap F g t₁ p₀).1 := by
  let x := fun t ↦ (lienardFlowMap F g t p₀).1
  let y := fun t ↦ (lienardFlowMap F g t p₀).2
  have hx_c := continuousOn_lienardFlowMap_fst hsys p₀
  have hy_c := continuousOn_lienardFlowMap_snd hsys p₀
  have hdiff_c : ContinuousOn (fun t ↦ y t - F (x t)) (Ici 0) :=
    hy_c.sub (hsys.contDiff_F.continuous.comp_continuousOn hx_c)
  have hS₁_ne : {t : ℝ | 0 < t ∧ y t - F (x t) ≤ 0}.Nonempty := by
    by_contra hne
    have hall : ∀ t ≥ 0, F (x t) < y t := fun t ht ↦ (eq_or_lt_of_le ht).elim
      (fun h ↦ by simpa [x, y, ← h] using hy₀) fun hp ↦ by
        by_contra hle; exact hne ⟨t, hp, sub_nonpos.mpr (not_lt.mp hle)⟩
    have hx_mono : StrictMonoOn x (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0) hx_c
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hasDerivAt_lienardFlowMap_fst hsys p₀ ht).deriv]
        exact sub_pos.mpr (hall t ht.le)
    have hx_pos : ∀ t > 0, 0 < x t := fun t ht ↦
      hx₀.trans_lt (by simpa [x] using hx_mono self_mem_Ici ht.le ht)
    have hy_anti : StrictAntiOn y (Ici 0) := strictAntiOn_of_deriv_neg (convex_Ici 0) hy_c
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hasDerivAt_lienardFlowMap_snd hsys p₀ ht).deriv]
        exact neg_lt_zero.mpr (hsys.g_pos _ (hx_pos t ht))
    obtain ⟨X, hX⟩ := (tendsto_atTop.mp hsys.tendsto_F_atTop (p₀.2 + 1)).exists_forall_of_atTop
    have hx_lt_X : ∀ t ≥ 0, x t < max X 1 := fun t ht ↦ by
      by_contra hle
      have hFx := hX (x t) ((le_max_left X 1).trans (not_lt.mp hle))
      have hy_le : y t ≤ p₀.2 := by simpa [y] using hy_anti.antitoneOn self_mem_Ici ht ht
      linarith [hall t ht]
    obtain ⟨u₀, hu₀, hmin_g⟩ := isCompact_Icc.exists_isMinOn
      ⟨x 1, left_mem_Icc.mpr (hx_lt_X 1 zero_le_one).le⟩ hsys.contDiff_g.continuous.continuousOn
    have hmg : 0 < g u₀ := hsys.g_pos u₀ ((hx_pos 1 zero_lt_one).trans_le hu₀.1)
    obtain ⟨v₀, _, hmin_F⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, left_mem_Icc.mpr (le_trans zero_le_one (le_max_right X 1))⟩
      hsys.contDiff_F.continuous.continuousOn
    let T_big : ℝ := max 1 (1 + (y 1 - F v₀ + 1) / g u₀)
    have hT1 : 1 ≤ T_big := le_max_left _ _
    have hdrop := linear_drop_of_deriv_le (f := y) (f' := fun s ↦ -g (x s)) (c := g u₀) hT1
      (hy_c.mono fun _ hs ↦ le_trans zero_le_one hs.1)
      (fun s hs ↦ hasDerivAt_lienardFlowMap_snd hsys p₀ (lt_of_lt_of_le zero_lt_one hs.1.le))
      fun s hs ↦ by
        have hle_g : g u₀ ≤ g (x s) := hmin_g ⟨(hx_mono zero_le_one
          (le_trans zero_le_one hs.1.le) hs.1).le, (hx_lt_X s (le_trans zero_le_one hs.1.le)).le⟩
        linarith
    have hmul : y 1 - F v₀ + 1 ≤ g u₀ * (T_big - 1) := by
      have h := mul_le_mul_of_nonneg_left (show (y 1 - F v₀ + 1) / g u₀ ≤ T_big - 1 by
        linarith [le_max_right (1 : ℝ) (1 + (y 1 - F v₀ + 1) / g u₀)]) hmg.le
      rwa [mul_div_cancel₀ _ hmg.ne'] at h
    have hmF : F v₀ ≤ F (x T_big) := hmin_F ⟨(hx_pos T_big (zero_lt_one.trans_le hT1)).le,
      (hx_lt_X T_big (le_trans zero_le_one hT1)).le⟩
    linarith [hall T_big (le_trans zero_le_one hT1)]
  obtain ⟨ht₁_pos, ht₁_eq0, ht₁_mem⟩ :=
    sInf_first_zero_of_pos hdiff_c (by simpa [x, y] using sub_pos.mpr hy₀) hS₁_ne
  set t₁ := sInf {t : ℝ | 0 < t ∧ y t - F (x t) ≤ 0}
  have ht₁_lt : ∀ t ∈ Ico 0 t₁, F (x t) < y t := fun t ht ↦ sub_pos.mp (ht₁_mem t ht)
  have hx_mono : StrictMonoOn x (Icc 0 t₁) := strictMonoOn_of_deriv_pos (convex_Icc 0 t₁)
    (hx_c.mono Icc_subset_Ici_self) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hasDerivAt_lienardFlowMap_fst hsys p₀ ht.1).deriv]
      exact sub_pos.mpr (ht₁_lt t ⟨ht.1.le, ht.2⟩)
  have hx_pos : ∀ t ∈ Ioc 0 t₁, 0 < x t := fun t ht ↦
    hx₀.trans_lt (by simpa [x] using hx_mono ⟨le_rfl, ht₁_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1)
  have hy_anti : StrictAntiOn y (Icc 0 t₁) := strictAntiOn_of_deriv_neg (convex_Icc 0 t₁)
    (hy_c.mono Icc_subset_Ici_self) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hasDerivAt_lienardFlowMap_snd hsys p₀ ht.1).deriv]
      exact neg_lt_zero.mpr (hsys.g_pos _ (hx_pos t ⟨ht.1, ht.2.le⟩))
  exact ⟨t₁, ht₁_pos, sub_eq_zero.mp ht₁_eq0, ht₁_lt, hx_mono, hy_anti, hx_pos t₁ ⟨ht₁_pos, le_rfl⟩⟩

/-- Every trajectory starting at $p_0$ with $x_0 > 0$ and $y_0 \le F(x_0)$ returns to the
negative $y$-axis at some first positive time $t_2 > 0$. -/
theorem lienardHalfReturn_returnTime_exists {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {p₀ : ℝ × ℝ} (hx₀ : 0 < p₀.1) (hy₀ : p₀.2 ≤ F p₀.1) :
    ∃ t₂ > 0, (lienardFlowMap F g t₂ p₀).1 = 0 ∧ (lienardFlowMap F g t₂ p₀).2 < 0 ∧
      (∀ t ∈ Ioo 0 t₂, 0 < (lienardFlowMap F g t p₀).1 ∧
        (lienardFlowMap F g t p₀).2 < F (lienardFlowMap F g t p₀).1) ∧
      StrictAntiOn (fun t ↦ (lienardFlowMap F g t p₀).1) (Icc 0 t₂) ∧
      StrictAntiOn (fun t ↦ (lienardFlowMap F g t p₀).2) (Icc 0 t₂) := by
  let x := fun t ↦ (lienardFlowMap F g t p₀).1
  let y := fun t ↦ (lienardFlowMap F g t p₀).2
  have hx_c := continuousOn_lienardFlowMap_fst hsys p₀
  have hy_c := continuousOn_lienardFlowMap_snd hsys p₀
  have hdiff_c : ContinuousOn (fun t ↦ y t - F (x t)) (Ici 0) :=
    hy_c.sub (hsys.contDiff_F.continuous.comp_continuousOn hx_c)
  have hstart : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, y t < F (x t) := by
    rcases eq_or_lt_of_le hy₀ with heq | hlt
    · have h0 : HasDerivWithinAt (fun t ↦ lienardFlowMap F g t p₀)
          (lienardPlaneVectorField F g p₀) (Ici 0) 0 := by
        simpa only [lienardFlowMap_zero] using hasDerivWithinAt_lienardFlowMap hsys p₀ le_rfl
      have hF_d : HasDerivAt F (deriv F p₀.1) (x 0) := by
        rw [show x 0 = p₀.1 by simp [x]]
        exact (hsys.contDiff_F.differentiable one_ne_zero p₀.1).hasDerivAt
      have hdF : HasDerivWithinAt (fun t ↦ F (x t))
          (deriv F p₀.1 * (p₀.2 - F p₀.1)) (Ici 0) 0 :=
        (hF_d.comp_hasDerivWithinAt 0
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 h0)).congr_deriv
          (by simp [lienardPlaneVectorField_apply])
      have hψ_d : HasDerivWithinAt (fun t ↦ y t - F (x t)) (-g p₀.1) (Ici 0) 0 :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 h0).fun_sub
          hdF).congr_deriv (by simp [lienardPlaneVectorField_apply, heq])
      obtain ⟨δ, hδ, hneg⟩ := eventually_neg_of_hasDerivWithinAt_neg (by simp [x, y, heq])
        (neg_lt_zero.mpr (hsys.g_pos _ hx₀)) hψ_d
      exact ⟨δ, hδ, fun t ht ↦ sub_neg.mp (hneg t ht)⟩
    · have h0_lt : y 0 - F (x 0) < 0 := by simpa [x, y] using sub_neg.mpr hlt
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
        (hdiff_c.continuousWithinAt (x := 0) le_rfl (isOpen_Iio.mem_nhds h0_lt))
      exact ⟨δ, hδ, fun t ht ↦ sub_neg.mp (hsub ⟨by
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2, ht.1.le⟩)⟩
  obtain ⟨δ₀, hδ₀, hneg_start⟩ := hstart
  have hbelow_of_pos : ∀ {T : ℝ}, 0 < T → (∀ t ∈ Ioo 0 T, 0 < x t) →
      ∀ t ∈ Ioo 0 T, y t < F (x t) := fun {T} _ hx_pos t ht ↦ by
    by_contra hge
    let U := {s ∈ Ioo 0 T | F (x s) ≤ y s}; have hU_ne : U.Nonempty := ⟨t, ht, not_lt.mp hge⟩
    let t' := sInf U; have hU_bdd : BddBelow U := ⟨0, fun _ hs ↦ hs.1.1.le⟩
    have ht'_pos : 0 < t' := (lt_min hδ₀ ht.1).trans_le (le_csInf hU_ne fun s hs ↦ by
      by_contra hlt
      linarith [hneg_start s ⟨hs.1.1, (not_le.mp hlt).trans_le (min_le_left _ _)⟩, hs.2])
    have ht'_lt : t' < T := (csInf_le hU_bdd ⟨ht, not_lt.mp hge⟩).trans_lt ht.2
    have hless : ∀ s ∈ Ioo 0 t', y s - F (x s) < 0 := fun s hs ↦ by
      by_contra hns
      exact absurd (csInf_le hU_bdd ⟨⟨hs.1, hs.2.trans ht'_lt⟩, sub_nonneg.mp (not_lt.mp hns)⟩)
        hs.2.not_ge
    have heq' : y t' - F (x t') = 0 := by
      have hle := le_of_tendsto ((hdiff_c.continuousWithinAt ht'_pos.le).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht'_pos) fun _ h ↦ h.1.le)))
        (by filter_upwards [Ioo_mem_nhdsLT ht'_pos] with s hs; exact (hless s hs).le)
      have hge' : 0 ≤ y t' - F (x t') := by
        by_contra hlt'
        obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
          (hdiff_c.continuousWithinAt ht'_pos.le (isOpen_Iio.mem_nhds (not_le.mp hlt')))
        obtain ⟨s, hs_U, hs_dist⟩ := Metric.mem_closure_iff.mp
          (csInf_mem_closure hU_ne hU_bdd) η hη
        linarith [show y s - F (x s) < 0 from hsub ⟨by simpa [mem_ball, dist_comm] using hs_dist,
          hs_U.1.1.le⟩, hs_U.2]
      linarith
    have hdF : HasDerivAt (fun s ↦ F (x s)) (deriv F (x t') * (y t' - F (x t'))) t' :=
      ((hsys.contDiff_F.differentiable one_ne_zero (x t')).hasDerivAt).comp t'
        (hasDerivAt_lienardFlowMap_fst hsys p₀ ht'_pos)
    have hψ_d : HasDerivAt (fun s ↦ y s - F (x s)) (-g (x t')) t' :=
      ((hasDerivAt_lienardFlowMap_snd hsys p₀ ht'_pos).fun_sub hdF).congr_deriv
        (by rw [show deriv F (x t') * (y t' - F (x t')) = 0 by rw [heq', mul_zero], sub_zero])
    exact not_all_neg_Ioo_of_hasDerivAt_neg ht'_pos heq'
      (neg_lt_zero.mpr (hsys.g_pos _ (hx_pos t' ⟨ht'_pos, ht'_lt⟩))) hψ_d hless
  obtain ⟨a, ha, hF_neg, _, _⟩ := hsys.exists_damping_zero
  have hS₂_ne : {t : ℝ | 0 < t ∧ x t ≤ 0}.Nonempty := by
    by_contra hne
    have hx_pos : ∀ t > 0, 0 < x t := fun t ht ↦ by by_contra hle; exact hne ⟨t, ht, not_lt.mp hle⟩
    have hy_below : ∀ t > 0, y t < F (x t) := fun t ht ↦
      hbelow_of_pos (T := t + 1) (by positivity) (fun s hs ↦ hx_pos s hs.1) t ⟨ht, by linarith⟩
    have hx_anti : StrictAntiOn x (Ici 0) := strictAntiOn_of_deriv_neg (convex_Ici 0) hx_c
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hasDerivAt_lienardFlowMap_fst hsys p₀ ht).deriv]
        exact sub_neg.mpr (hy_below t ht)
    have hx_le : ∀ t ≥ 0, x t ≤ p₀.1 :=
      fun t ht ↦ by simpa [x] using hx_anti.antitoneOn self_mem_Ici ht ht
    have hy_anti : StrictAntiOn y (Ici 0) := strictAntiOn_of_deriv_neg (convex_Ici 0) hy_c
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hasDerivAt_lienardFlowMap_snd hsys p₀ ht).deriv]
        exact neg_lt_zero.mpr (hsys.g_pos _ (hx_pos t ht))
    obtain ⟨v₀, _, hmin_F⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hx₀.le⟩
      hsys.contDiff_F.continuous.continuousOn
    have hy_bd : ∀ t ≥ 0, F v₀ - 1 < y t := fun t ht ↦ by
      by_contra hle
      have hxt : 0 < x t :=
        (eq_or_lt_of_le ht).elim (fun h ↦ by simpa [x, ← h] using hx₀) (hx_pos t)
      have hdrop := linear_drop_of_deriv_le (f := x) (f' := fun s ↦ y s - F (x s))
        (a := t) (b := t + x t + 1) (c := 1) (by linarith) (hx_c.mono fun s hs ↦ ht.trans hs.1)
        (fun s hs ↦ hasDerivAt_lienardFlowMap_fst hsys p₀ (ht.trans_lt hs.1)) fun s hs ↦ by
          have h1 := (hy_anti ht (ht.trans hs.1.le) hs.1).le.trans (not_lt.mp hle)
          have h2 : F v₀ ≤ F (x s) :=
            hmin_F ⟨(hx_pos s (ht.trans_lt hs.1)).le, hx_le s (ht.trans_lt hs.1).le⟩
          linarith
      linarith [hx_pos (t + x t + 1) (by linarith)]
    have hx_small : ∀ δ > 0, ∃ t > 0, x t < δ := fun δ hδ ↦ by
      by_contra hge
      have hδ_le : ∀ t ≥ 0, min δ p₀.1 ≤ x t := fun t ht ↦ (eq_or_lt_of_le ht).elim
        (fun h ↦ by simp [x, ← h])
        fun htp ↦ (min_le_left _ _).trans (not_lt.mp fun hlt ↦ hge ⟨t, htp, hlt⟩)
      obtain ⟨u₀, hu₀, hmin_g⟩ := isCompact_Icc.exists_isMinOn
        ⟨min δ p₀.1, left_mem_Icc.mpr (min_le_right _ _)⟩ hsys.contDiff_g.continuous.continuousOn
      have hmg : 0 < g u₀ := hsys.g_pos u₀ ((lt_min hδ hx₀).trans_le hu₀.1)
      let T : ℝ := (y 0 - (F v₀ - 1) + 1) / g u₀
      have hT : 0 ≤ T := by have := hy_bd 0 le_rfl; positivity
      have hdrop := linear_drop_of_deriv_le (f := y) (f' := fun s ↦ -g (x s)) (c := g u₀) hT
        (hy_c.mono fun _ hs ↦ hs.1)
        (fun s hs ↦ hasDerivAt_lienardFlowMap_snd hsys p₀ hs.1) fun s hs ↦ by
          have hle_g : g u₀ ≤ g (x s) := hmin_g ⟨hδ_le s hs.1.le, hx_le s hs.1.le⟩; linarith
      have hm : g u₀ * (T - 0) = y 0 - (F v₀ - 1) + 1 := by
        dsimp [T]; rw [sub_zero, mul_div_cancel₀ _ hmg.ne']
      linarith [hy_bd T hT]
    obtain ⟨T₁, hT₁_pos, hT₁_a⟩ := hx_small a ha
    have hyT₁_neg : y T₁ < 0 := (hy_below T₁ hT₁_pos).trans (hF_neg _ ⟨hx_pos T₁ hT₁_pos, hT₁_a⟩)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
      hsys.contDiff_F.continuous.continuousAt (-y T₁ / 2) (by linarith)
    obtain ⟨T₂', hT₂'_pos, hT₂'_x⟩ := hx_small δ hδ_pos
    let T₂ : ℝ := max T₁ T₂'; have hT₂_pos : 0 < T₂ := hT₁_pos.trans_le (le_max_left _ _)
    have hden : 0 < (-y T₁) / 2 := by linarith
    have hxT₂ := hx_pos T₂ hT₂_pos
    have hdrop := linear_drop_of_deriv_le (f := x) (f' := fun s ↦ y s - F (x s))
      (a := T₂) (b := T₂ + (x T₂ + 1) / ((-y T₁) / 2)) (c := (-y T₁) / 2)
      (by linarith [div_pos (by linarith : 0 < x T₂ + 1) hden])
      (hx_c.mono fun s hs ↦ hT₂_pos.le.trans hs.1)
      (fun s hs ↦ hasDerivAt_lienardFlowMap_fst hsys p₀ (hT₂_pos.trans hs.1)) fun s hs ↦ by
        have hxs := (hx_anti hT₂'_pos.le (hT₂_pos.le.trans hs.1.le)
          ((le_max_right T₁ T₂').trans_lt hs.1)).trans hT₂'_x
        have hdist_s : dist (x s) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (hx_pos s (hT₂_pos.trans hs.1))]; exact hxs
        have hF_s := abs_lt.mp (by
          simpa [Real.dist_eq, hsys.f_zero] using hδ_ball hdist_s)
        have hy_s := (hy_anti hT₁_pos.le (hT₂_pos.le.trans hs.1.le)
          ((le_max_left T₁ T₂').trans_lt hs.1)).le
        linarith
    have hm : ((-y T₁) / 2) * (T₂ + (x T₂ + 1) / ((-y T₁) / 2) - T₂) = x T₂ + 1 := by
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hden.ne']
    linarith [hx_pos (T₂ + (x T₂ + 1) / ((-y T₁) / 2))
      (by linarith [div_pos (by linarith : 0 < x T₂ + 1) hden])]
  obtain ⟨ht₂_pos, hx_t₂, hx_Ioo_pos⟩ :=
    sInf_first_zero_of_pos hx_c (by simpa [x] using hx₀) hS₂_ne
  set t₂ := sInf {t : ℝ | 0 < t ∧ x t ≤ 0}
  have hbelow : ∀ t ∈ Ioo 0 t₂, 0 < x t ∧ y t < F (x t) := fun t ht ↦
    ⟨hx_Ioo_pos t ⟨ht.1.le, ht.2⟩,
      hbelow_of_pos ht₂_pos (fun s hs ↦ hx_Ioo_pos s ⟨hs.1.le, hs.2⟩) t ht⟩
  have hx_anti : StrictAntiOn x (Icc 0 t₂) := strictAntiOn_of_deriv_neg (convex_Icc 0 t₂)
    (hx_c.mono Icc_subset_Ici_self) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hasDerivAt_lienardFlowMap_fst hsys p₀ ht.1).deriv]
      exact sub_neg.mpr (hbelow t ht).2
  have hy_anti : StrictAntiOn y (Icc 0 t₂) := strictAntiOn_of_deriv_neg (convex_Icc 0 t₂)
    (hy_c.mono Icc_subset_Ici_self) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hasDerivAt_lienardFlowMap_snd hsys p₀ ht.1).deriv]
      exact neg_lt_zero.mpr (hsys.g_pos _ (hbelow t ht).1)
  have hy_t₂_neg : y t₂ < 0 := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hx_c.continuousWithinAt ht₂_pos.le
        (isOpen_Iio.mem_nhds (by change x t₂ < a; rw [show x t₂ = 0 from hx_t₂]; exact ha)))
    let s := max (t₂ / 2) (t₂ - δ / 2)
    have hs_mem : s ∈ Ioo 0 t₂ := ⟨lt_of_lt_of_le (half_pos ht₂_pos) (le_max_left _ _),
      max_lt (half_lt_self ht₂_pos) (by linarith)⟩
    have hs_ball : s ∈ ball t₂ δ := by
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
      linarith [le_max_right (t₂ / 2) (t₂ - δ / 2)]
    have hys := (hbelow s hs_mem).2.trans
      (hF_neg _ ⟨(hbelow s hs_mem).1, hsub ⟨hs_ball, hs_mem.1.le⟩⟩)
    exact (hy_anti ⟨hs_mem.1.le, hs_mem.2.le⟩ ⟨ht₂_pos.le, le_rfl⟩ hs_mem.2).trans hys
  exact ⟨t₂, ht₂_pos, hx_t₂, hy_t₂_neg, hbelow, hx_anti, hy_anti⟩

/-- First positive crossing time $t_2(y_0) > 0$ at which the forward trajectory from $(0, y_0)$
returns to the $y$-axis (returning $0$ if outside `IsLienardLimitCycleSystem` or $y_0 \le 0$). -/
noncomputable def lienardHalfReturnTime (F g : ℝ → ℝ) (y₀ : ℝ) : ℝ := by
  classical
  exact if _ : IsLienardLimitCycleSystem F g ∧ 0 < y₀ then
    sInf {t : ℝ | 0 < t ∧ (lienardFlowMap F g t (0, y₀)).1 ≤ 0} else 0

/-- Poincaré half-return map $P(y_0) = -y(t_2(y_0))$ on $(0, \infty)$ (returning $0$ if outside
`IsLienardLimitCycleSystem` or $y_0 \le 0$). -/
noncomputable def lienardPoincareReturn (F g : ℝ → ℝ) (y₀ : ℝ) : ℝ := by
  classical
  exact if _ : IsLienardLimitCycleSystem F g ∧ 0 < y₀ then
    -(lienardFlowMap F g (lienardHalfReturnTime F g y₀) (0, y₀)).2 else 0

/-- Maximum horizontal excursion $x_{\max}(y_0)$ on $[0, t_2(y_0)]$. -/
noncomputable def lienardHalfReturnMaxX (F g : ℝ → ℝ) (y₀ : ℝ) : ℝ := by
  classical
  exact if _ : IsLienardLimitCycleSystem F g ∧ 0 < y₀ then
    sSup ((fun t ↦ (lienardFlowMap F g t (0, y₀)).1) '' Icc 0 (lienardHalfReturnTime F g y₀))
  else 0

/-- Complete orbital description on $[0, t_2(y_0)]$ of the half-return trajectory from $(0, y_0)$
for $y_0 > 0$. -/
theorem lienardHalfReturn_spec {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    let t₂ := lienardHalfReturnTime F g y₀
    ∃ t₁ ∈ Ioo 0 t₂,
      (lienardFlowMap F g t₁ (0, y₀)).1 = lienardHalfReturnMaxX F g y₀ ∧
      (lienardFlowMap F g t₁ (0, y₀)).2 = F (lienardFlowMap F g t₁ (0, y₀)).1 ∧
      StrictMonoOn (fun t ↦ (lienardFlowMap F g t (0, y₀)).1) (Icc 0 t₁) ∧
      StrictAntiOn (fun t ↦ (lienardFlowMap F g t (0, y₀)).1) (Icc t₁ t₂) ∧
      StrictAntiOn (fun t ↦ (lienardFlowMap F g t (0, y₀)).2) (Icc 0 t₂) ∧
      (∀ t ∈ Ico 0 t₁, F (lienardFlowMap F g t (0, y₀)).1 < (lienardFlowMap F g t (0, y₀)).2) ∧
      (∀ t ∈ Ioo t₁ t₂, (lienardFlowMap F g t (0, y₀)).2 < F (lienardFlowMap F g t (0, y₀)).1) ∧
      (∀ t ∈ Ioo 0 t₂, 0 < (lienardFlowMap F g t (0, y₀)).1) ∧
      lienardFlowMap F g t₂ (0, y₀) = (0, -lienardPoincareReturn F g y₀) ∧
      0 < lienardPoincareReturn F g y₀ := by
  classical
  have hy₀' : F ((0 : ℝ), y₀).1 < ((0 : ℝ), y₀).2 := by simpa [hsys.f_zero] using hy₀
  obtain ⟨t₁, ht₁_pos, ht₁_eq, ht₁_abv, hx_mono₁, hy_anti₁, hx₁_pos⟩ :=
    lienardHalfReturn_turnTime_exists hsys le_rfl hy₀'
  obtain ⟨t_rem, ht_rem_pos, hrem_x0, hrem_yneg, hrem_blw, hrem_xa, hrem_ya⟩ :=
    lienardHalfReturn_returnTime_exists hsys hx₁_pos ht₁_eq.le
  let T₂ := t₁ + t_rem
  have hshift : ∀ s ≥ 0, lienardFlowMap F g (s + t₁) (0, y₀) =
      lienardFlowMap F g s (lienardFlowMap F g t₁ (0, y₀)) :=
    fun s hs ↦ lienardFlowMap_add hsys (0, y₀) hs ht₁_pos.le
  have hT₂_eq : lienardFlowMap F g T₂ (0, y₀) =
      lienardFlowMap F g t_rem (lienardFlowMap F g t₁ (0, y₀)) := by
    rw [show T₂ = t_rem + t₁ by ring]; exact hshift t_rem ht_rem_pos.le
  have hT₂_x0 : (lienardFlowMap F g T₂ (0, y₀)).1 = 0 := by rw [hT₂_eq]; exact hrem_x0
  have hx_Ioo_pos : ∀ t ∈ Ioo 0 T₂, 0 < (lienardFlowMap F g t (0, y₀)).1 := fun t ht ↦ by
    rcases le_or_gt t t₁ with hle | hgt
    · simpa using hx_mono₁ ⟨le_rfl, ht₁_pos.le⟩ ⟨ht.1.le, hle⟩ ht.1
    · have h1 := (hrem_blw (t - t₁) ⟨sub_pos.mpr hgt, by linarith [ht.2]⟩).1
      rwa [← hshift (t - t₁) (sub_nonneg.mpr hgt.le), sub_add_cancel] at h1
  have ht₂_eq : lienardHalfReturnTime F g y₀ = T₂ := by
    rw [show lienardHalfReturnTime F g y₀ =
      sInf {t : ℝ | 0 < t ∧ (lienardFlowMap F g t (0, y₀)).1 ≤ 0} from dite_eq_left ⟨hsys, hy₀⟩]
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨by linarith, hT₂_x0.le⟩)
      (le_csInf ⟨T₂, by linarith, hT₂_x0.le⟩ fun t ht ↦ by
        by_contra hlt; linarith [hx_Ioo_pos t ⟨ht.1, not_le.mp hlt⟩, ht.2])
  have hP_eq : lienardPoincareReturn F g y₀ = -(lienardFlowMap F g T₂ (0, y₀)).2 := by
    dsimp only [lienardPoincareReturn]; rw [dite_eq_left ⟨hsys, hy₀⟩, ht₂_eq]
  have hx_anti₂ : StrictAntiOn (fun t ↦ (lienardFlowMap F g t (0, y₀)).1) (Icc t₁ T₂) := by
    intro a ha b hb hab
    have hlt := hrem_xa ⟨sub_nonneg.mpr ha.1, by linarith [hb.2, ha.2]⟩
      ⟨sub_nonneg.mpr (ha.1.trans hab.le), by linarith [hb.2]⟩ (sub_lt_sub_right hab t₁)
    dsimp only at hlt ⊢
    rwa [← hshift (a - t₁) (sub_nonneg.mpr ha.1), ← hshift (b - t₁)
      (sub_nonneg.mpr (ha.1.trans hab.le)), sub_add_cancel, sub_add_cancel] at hlt
  have hy_anti_all : StrictAntiOn (fun t ↦ (lienardFlowMap F g t (0, y₀)).2) (Icc 0 T₂) := by
    intro a ha b hb hab
    rcases le_total a t₁ with ha₁ | ha₁ <;> rcases le_total b t₁ with hb₁ | hb₁
    · exact hy_anti₁ ⟨ha.1, ha₁⟩ ⟨hb.1, hb₁⟩ hab
    · rcases eq_or_lt_of_le hb₁ with rfl | hb₁_lt
      · exact hy_anti₁ ⟨ha.1, ha₁⟩ ⟨ht₁_pos.le, le_rfl⟩ hab
      · have h2 := hrem_ya ⟨le_rfl, ht_rem_pos.le⟩ ⟨sub_nonneg.mpr hb₁, by linarith [hb.2]⟩
          (sub_pos.mpr hb₁_lt)
        dsimp only at h2
        rw [← hshift (b - t₁) (sub_nonneg.mpr hb₁), sub_add_cancel, lienardFlowMap_zero] at h2
        exact h2.trans_le (hy_anti₁.antitoneOn ⟨ha.1, ha₁⟩ ⟨ht₁_pos.le, le_rfl⟩ ha₁)
    · linarith
    · have hlt := hrem_ya ⟨sub_nonneg.mpr ha₁, by linarith [ha.2]⟩
        ⟨sub_nonneg.mpr hb₁, by linarith [hb.2]⟩ (sub_lt_sub_right hab t₁)
      dsimp only at hlt ⊢
      rwa [← hshift (a - t₁) (sub_nonneg.mpr ha₁), ← hshift (b - t₁) (sub_nonneg.mpr hb₁),
        sub_add_cancel, sub_add_cancel] at hlt
  have hmax_eq : lienardHalfReturnMaxX F g y₀ = (lienardFlowMap F g t₁ (0, y₀)).1 := by
    dsimp only [lienardHalfReturnMaxX]; rw [dite_eq_left ⟨hsys, hy₀⟩, ht₂_eq]
    refine le_antisymm (csSup_le ⟨_, t₁, ⟨ht₁_pos.le, by linarith⟩, rfl⟩ ?_)
      (le_csSup (isCompact_Icc.image_of_continuousOn
        ((continuousOn_lienardFlowMap_fst hsys (0, y₀)).mono
          fun _ (hs : _ ∈ Icc 0 T₂) ↦ hs.1)).bddAbove ⟨t₁, ⟨ht₁_pos.le, by linarith⟩, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact (le_total t t₁).elim (fun h ↦ hx_mono₁.monotoneOn ⟨ht.1, h⟩ ⟨ht₁_pos.le, le_rfl⟩ h)
      fun h ↦ hx_anti₂.antitoneOn ⟨le_rfl, by linarith⟩ ⟨h, ht.2⟩ h
  rw [ht₂_eq]
  refine ⟨t₁, ⟨ht₁_pos, by linarith⟩, hmax_eq.symm, ht₁_eq, hx_mono₁, hx_anti₂, hy_anti_all,
    ht₁_abv, fun t ht ↦ ?_, hx_Ioo_pos, Prod.ext hT₂_x0 (by rw [hP_eq, neg_neg]),
    by rw [hP_eq, neg_pos, hT₂_eq]; exact hrem_yneg⟩
  have h1 := (hrem_blw (t - t₁) ⟨sub_pos.mpr ht.1, by linarith [ht.2]⟩).2
  rwa [← hshift (t - t₁) (sub_nonneg.mpr ht.1.le), sub_add_cancel] at h1

/-- Positivity of the Poincaré half-return map on $(0, \infty)$. -/
theorem lienardPoincareReturn_pos {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y₀ : ℝ} (hy₀ : 0 < y₀) : 0 < lienardPoincareReturn F g y₀ :=
  (lienardHalfReturn_spec hsys hy₀).choose_spec.2.2.2.2.2.2.2.2.2.2

/-- Continuity of the first crossing time $t_2$ on $(0, \infty)$. -/
theorem continuousOn_lienardHalfReturnTime {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) :
    ContinuousOn (lienardHalfReturnTime F g) (Set.Ioi 0) := by
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ lienardFlowMap F g (max q.1 0) (0, q.2)
  have hψ_c : Continuous ψ := (continuousOn_lienardFlowMap hsys).comp_continuous
    ((continuous_fst.max continuous_const).prodMk (continuous_const.prodMk continuous_snd))
    fun q ↦ ⟨le_max_right q.1 0, mem_univ _⟩
  intro y₀ hy₀; rw [continuousWithinAt_iff_continuousAt (isOpen_Ioi.mem_nhds hy₀)]
  obtain ⟨_, ht₂_mem, _, _, _, _, _, _, _, hx_pos, hret, hP_pos⟩ :=
    lienardHalfReturn_spec hsys hy₀
  set t₂ := lienardHalfReturnTime F g y₀; have ht₂_pos : 0 < t₂ := ht₂_mem.1.trans ht₂_mem.2
  rw [Metric.continuousAt_iff]; intro ε hε
  let ε' := min (ε / 2) (t₂ / 4); have hε' : 0 < ε' := lt_min (half_pos hε) (by linarith)
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp
    (((continuous_snd.comp hψ_c).sub (hsys.contDiff_F.continuous.comp
      (continuous_fst.comp hψ_c))).continuousAt (x := (0, y₀))) (y₀ / 2) (half_pos hy₀)
  let δ₁ := min (η / 2) (t₂ / 4); have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hη) (by linarith)
  have hδ₁_lt : δ₁ < t₂ - ε' := by
    have : ε' ≤ t₂ / 4 := min_le_right _ _; have : δ₁ ≤ t₂ / 4 := min_le_right _ _; linarith
  obtain ⟨_, v, _, hv, hIu, hy₀v, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := δ₁) (b := t₂ - ε')) (isCompact_singleton (x := y₀))
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ))
      (continuous_fst.comp hψ_c)) fun q hq ↦ by
      rcases q with ⟨t, y⟩; obtain ⟨ht, hy⟩ := hq; rw [mem_singleton_iff] at hy; subst hy
      have ht_oo : t ∈ Ioo 0 t₂ := ⟨hδ₁_pos.trans_le ht.1, ht.2.trans_lt (by linarith)⟩
      simpa [ψ, max_eq_left ht_oo.1.le] using hx_pos t ht_oo
  have hder_t₂ : HasDerivAt (fun t ↦ (lienardFlowMap F g t (0, y₀)).1)
      (-lienardPoincareReturn F g y₀) t₂ := by
    simpa [hret, hsys.f_zero] using hasDerivAt_lienardFlowMap_fst hsys (0, y₀) ht₂_pos
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hasDerivAt_iff_tendsto_slope.mp hder_t₂).mono_left
      (nhdsWithin_mono t₂ (s := Ioi t₂) fun _ hs ↦ ne_of_gt hs))
        (isOpen_Iio.mem_nhds (neg_lt_zero.mpr hP_pos)))
  let sPos := t₂ + min (ρ / 2) (ε' / 2)
  have hsPos_gt : t₂ < sPos := by linarith [lt_min (half_pos hρ) (half_pos hε')]
  have hsPos_lt : sPos < t₂ + ε' := by linarith [min_le_right (ρ / 2) (ε' / 2)]
  have hsPos_neg₀ : (lienardFlowMap F g sPos (0, y₀)).1 < 0 := by
    have hsl := hρ_ball ⟨by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsPos_gt)]
                            linarith [min_le_left (ρ / 2) (ε' / 2)], hsPos_gt⟩
    change slope (fun t ↦ (lienardFlowMap F g t (0, y₀)).1) t₂ sPos < 0 at hsl
    rwa [slope_def_field, show (lienardFlowMap F g t₂ (0, y₀)).1 = 0 by rw [hret], sub_zero,
      div_lt_iff₀ (sub_pos.mpr hsPos_gt), zero_mul] at hsl
  obtain ⟨r₃, hr₃, hr₃_ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_fst.comp hψ_c).comp (Continuous.prodMk_right sPos)).continuousAt
    (-(lienardFlowMap F g sPos (0, y₀)).1 / 2) (by linarith)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (isOpen_Ioi.mem_nhds hy₀)
      (Metric.ball_mem_nhds y₀ (lt_min (half_pos hη) hr₃))) (hv.mem_nhds (hy₀v rfl)))
  refine ⟨δ, hδ, fun {y} hy_dist ↦ ?_⟩
  obtain ⟨⟨hy_pos, hy_ball⟩, hy_v⟩ := hδ_sub hy_dist
  have hy_η : |y - y₀| < η / 2 := by
    simpa only [Real.dist_eq] using hy_ball.trans_le (min_le_left _ _)
  have hx_pos_lo : ∀ t ∈ Ioo 0 (t₂ - ε'), 0 < (lienardFlowMap F g t (0, y)).1 := fun t ht ↦ by
    rcases le_or_gt t δ₁ with hle | hgt
    · have hmono : StrictMonoOn (fun s ↦ (lienardFlowMap F g s (0, y)).1) (Icc 0 δ₁) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 δ₁)
          ((continuousOn_lienardFlowMap_fst hsys (0, y)).mono fun _ hs ↦ hs.1) fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hasDerivAt_lienardFlowMap_fst hsys (0, y) hs.1).deriv]
            have hdist : dist (s, y) (0, y₀) < η := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs.1]
              exact max_lt ((hs.2.trans_le (min_le_left _ _)).trans (half_lt_self hη))
                (hy_η.trans (half_lt_self hη))
            have hval := abs_lt.mp (by
              simpa [Real.dist_eq, ψ, max_eq_left hs.1.le, hsys.f_zero,
                lienardFlowMap_zero] using hη_ball hdist)
            linarith
      simpa using hmono ⟨le_rfl, hδ₁_pos.le⟩ ⟨ht.1.le, hle⟩ ht.1
    · simpa [ψ, max_eq_left ht.1.le] using huv (mk_mem_prod (hIu ⟨hgt.le, ht.2.le⟩) hy_v)
  have hsPos_neg : (lienardFlowMap F g sPos (0, y)).1 < 0 := by
    have hval := abs_lt.mp (by
      simpa [Real.dist_eq, ψ, max_eq_left (ht₂_pos.trans hsPos_gt).le] using
        hr₃_ball (hy_ball.trans_le (min_le_right _ _)))
    linarith
  have ht₂_lo : t₂ - ε' ≤ lienardHalfReturnTime F g y := by
    by_contra hlt; have hs_y := lienardHalfReturn_spec hsys hy_pos
    have hx0 : (lienardFlowMap F g (lienardHalfReturnTime F g y) (0, y)).1 = 0 := by
      rw [hs_y.choose_spec.2.2.2.2.2.2.2.2.2.1]
    linarith [hx_pos_lo _ ⟨hs_y.choose_spec.1.1.trans hs_y.choose_spec.1.2, not_le.mp hlt⟩]
  have ht₂_hi : lienardHalfReturnTime F g y ≤ sPos := by
    have hdef : lienardHalfReturnTime F g y =
        sInf {t : ℝ | 0 < t ∧ (lienardFlowMap F g t (0, y)).1 ≤ 0} := by
      dsimp only [lienardHalfReturnTime]; exact dite_eq_left ⟨hsys, hy_pos⟩
    rw [hdef]; exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht₂_pos.trans hsPos_gt, hsPos_neg.le⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [show ε' ≤ ε / 2 from min_le_left _ _],
    by linarith [show ε' ≤ ε / 2 from min_le_left _ _]⟩

/-- Continuity of the Poincaré half-return map $P$ on $(0, \infty)$. -/
theorem continuousOn_lienardPoincareReturn {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) :
    ContinuousOn (lienardPoincareReturn F g) (Set.Ioi 0) := by
  have heq : EqOn (lienardPoincareReturn F g)
      (fun y ↦ -(lienardFlowMap F g (lienardHalfReturnTime F g y) (0, y)).2) (Ioi 0) :=
    fun y (hy : 0 < y) ↦ by dsimp only [lienardPoincareReturn]; rw [dite_eq_left ⟨hsys, hy⟩]
  refine (ContinuousOn.neg (continuous_snd.comp_continuousOn
    ((continuousOn_lienardFlowMap hsys).comp
      ((continuousOn_lienardHalfReturnTime hsys).prodMk (continuousOn_const.prodMk continuousOn_id))
      fun y (hy : 0 < y) ↦ ⟨((lienardHalfReturn_spec hsys hy).choose_spec.1.1.trans
        (lienardHalfReturn_spec hsys hy).choose_spec.1.2).le, mem_univ _⟩))).congr heq

end PoincareReturn

/-! ### 5. Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness: the unit-parameter Van der Pol oscillator ($\mu = 1$)
satisfies `IsLienardLimitCycleSystem`, has odd flow symmetry, and has strictly positive
Poincaré half-return at $y_0 = 1$. -/
theorem lienardEnergyFlow_vanDerPol_witness :
    let F : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - x
    IsLienardLimitCycleSystem F id ∧
      0 < lienardPoincareReturn F id 1 ∧
      ∀ t ≥ 0, lienardFlowMap F id t (0, -1) = -lienardFlowMap F id t (0, 1) := by
  intro F
  have hF : F = fun x : ℝ ↦ 1 * (x ^ 3 / 3 - x) := funext fun x ↦ (one_mul _).symm
  have hsys : IsLienardLimitCycleSystem F id := hF ▸ isLienardLimitCycleSystem_vanDerPol zero_lt_one
  refine ⟨hsys, lienardPoincareReturn_pos hsys zero_lt_one, fun t ht ↦ ?_⟩
  simpa using lienardFlowMap_neg_state hsys (0, 1) ht

end Witness

end Analysis.DelayKrasovskiiLienard
