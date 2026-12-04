/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sharpness Counterexamples for Singularly Perturbed Reaction-Diffusion Equations

Hypothesis-sharpness witnesses (under standard Lean axioms) demonstrating that each structural
hypothesis and parameter threshold in the Melenk--Schwab regularity and asymptotic boundary-layer
decomposition theorems is sharp:

1. **Sharpness of uniform reaction positivity $c_b > 0$**:
   `exists_bvp_solution_unbounded_without_reaction_positivity` proves that at $b \equiv 0$ on the
   unit disk with $f \equiv 1$, the smooth classical solution
   $u_\varepsilon(x_1, x_2) = (1 - x_1^2 - x_2^2) / (4 \varepsilon^2)$ blows up at rate
   $O(\varepsilon^{-2})$ in $L^2(\Omega)$ as $\varepsilon \to 0^+$.
2. **Sharpness of the boundary-layer decay threshold $\beta < \sqrt{c_b}$**:
   `not_exists_bdyLayer_decay_above_sqrt_cb` proves that for any $\beta > \sqrt{c_b} > 0$, the
   homogeneous boundary-layer profile $e^{-\sqrt{c_b} \rho / \varepsilon}$ violates
   $e^{-\sqrt{c_b} \rho / \varepsilon} \le C e^{-\beta \rho / \varepsilon}$ as
   $\varepsilon \to 0^+$.
3. **Sharpness of existential outer analytic growth constant $K_w$**:
   `exists_analytic_rhs_violating_sub_unit_factorial_bound` proves that on the unit disk with
   $b \equiv 1$ and $f(x_1, x_2) = (1 + 4 x_1^2)^{-1}$, the outer limit $w_0 = f / b$ violates
   $|\partial_x^n w_0(x)| \le C d^n n!$ for every $d \in [0, 1)$ and $C > 0$.

## Main results

* `PaperLib.PDE.frontier_ellipse_eq`, `PaperLib.PDE.isConnected_frontier_ellipse`,
  `PaperLib.PDE.isConnected_frontier_unitDisk`
* `PaperLib.PDE.exists_bvp_solution_unbounded_without_reaction_positivity`
* `PaperLib.PDE.not_exists_bdyLayer_decay_above_sqrt_cb`
* `PaperLib.PDE.exists_analytic_rhs_violating_sub_unit_factorial_bound`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.

## Tags

singular perturbation, reaction-diffusion, sharpness, counterexample, boundary layer
-/

public section

noncomputable section

namespace PaperLib.PDE

open _root_.MeasureTheory Metric Set Filter
open scoped ContDiff Topology

/-- The frontier of `{x : ℝ × ℝ | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 < 1}` is the level curve
`{x : ℝ × ℝ | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 = 1}`. -/
theorem frontier_ellipse_eq (a₁ a₂ : ℝ) :
    frontier {x : ℝ × ℝ | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 < 1} =
      {x : ℝ × ℝ | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 = 1} := by
  let E : Set (ℝ × ℝ) := {x | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 < 1}
  have hopen : IsOpen E := isOpen_lt (by fun_prop) continuous_const
  ext p
  rw [show {x : ℝ × ℝ | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 < 1} = E from rfl, hopen.frontier_eq]
  constructor
  · rintro ⟨hcl, hnot⟩
    have hsub : E ⊆ {x : ℝ × ℝ | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 ≤ 1} :=
      fun x (hx : (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 < 1) ↦
        show (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 ≤ 1 from hx.le
    have hle : (p.1 / a₁) ^ 2 + (p.2 / a₂) ^ 2 ≤ 1 :=
      closure_minimal hsub (isClosed_le (by fun_prop) continuous_const) hcl
    exact le_antisymm hle (not_lt.mp hnot)
  · intro hp
    have hp1 : (p.1 / a₁) ^ 2 + (p.2 / a₂) ^ 2 = 1 := hp
    refine ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_, by dsimp [E]; linarith⟩
    let δ : ℝ := min (1 / 2) (r / (2 * (|p.1| + |p.2| + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨((1 - δ) * p.1, (1 - δ) * p.2), ?_, ?_⟩
    · dsimp [E]
      calc ((1 - δ) * p.1 / a₁) ^ 2 + ((1 - δ) * p.2 / a₂) ^ 2
          = (1 - δ) ^ 2 * ((p.1 / a₁) ^ 2 + (p.2 / a₂) ^ 2) := by ring
        _ = (1 - δ) ^ 2 := by rw [hp1, mul_one]
        _ < 1 := by nlinarith
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |p.1 - (1 - δ) * p.1| < r := by
        rw [show p.1 - (1 - δ) * p.1 = δ * p.1 by ring, abs_mul, abs_of_pos hδ_pos]
        have hle : δ * (|p.1| + |p.2| + 1) ≤ r / 2 := by
          have := mul_le_mul_of_nonneg_right
            (min_le_right (1 / 2) (r / (2 * (|p.1| + |p.2| + 1))))
            (by positivity : 0 ≤ |p.1| + |p.2| + 1)
          exact this.trans_eq (by field_simp [show (0 : ℝ) < |p.1| + |p.2| + 1 by positivity])
        nlinarith [abs_nonneg p.1, abs_nonneg p.2]
      have h2 : |p.2 - (1 - δ) * p.2| < r := by
        rw [show p.2 - (1 - δ) * p.2 = δ * p.2 by ring, abs_mul, abs_of_pos hδ_pos]
        have hle : δ * (|p.1| + |p.2| + 1) ≤ r / 2 := by
          have := mul_le_mul_of_nonneg_right
            (min_le_right (1 / 2) (r / (2 * (|p.1| + |p.2| + 1))))
            (by positivity : 0 ≤ |p.1| + |p.2| + 1)
          exact this.trans_eq (by field_simp [show (0 : ℝ) < |p.1| + |p.2| + 1 by positivity])
        nlinarith [abs_nonneg p.1, abs_nonneg p.2]
      exact max_lt h1 h2

/-- The frontier of any open axis-aligned ellipse $\{(x/a_1)^2 + (y/a_2)^2 < 1\}$ ($a_1, a_2 > 0$)
is connected. -/
theorem isConnected_frontier_ellipse {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsConnected (frontier {x : ℝ × ℝ | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 < 1}) := by
  rw [frontier_ellipse_eq a₁ a₂]
  let gPos : ℝ → ℝ × ℝ := fun t ↦ (a₁ * t, a₂ * Real.sqrt (1 - t ^ 2))
  let gNeg : ℝ → ℝ × ℝ := fun t ↦ (a₁ * t, -a₂ * Real.sqrt (1 - t ^ 2))
  have hcPos : IsConnected (gPos '' Icc (-1 : ℝ) 1) :=
    (isConnected_Icc (by norm_num)).image gPos (by dsimp [gPos]; fun_prop)
  have hcNeg : IsConnected (gNeg '' Icc (-1 : ℝ) 1) :=
    (isConnected_Icc (by norm_num)).image gNeg (by dsimp [gNeg]; fun_prop)
  have hmeet : ((gPos '' Icc (-1 : ℝ) 1) ∩ (gNeg '' Icc (-1 : ℝ) 1)).Nonempty :=
    ⟨(a₁, 0), ⟨1, ⟨by norm_num, le_rfl⟩, by simp [gPos]⟩,
      ⟨1, ⟨by norm_num, le_rfl⟩, by simp [gNeg]⟩⟩
  have hunion : {x : ℝ × ℝ | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 = 1} =
      (gPos '' Icc (-1 : ℝ) 1) ∪ (gNeg '' Icc (-1 : ℝ) 1) := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      dsimp at hxy
      let t : ℝ := x / a₁
      have _ht2 : t ^ 2 ≤ 1 := by dsimp [t]; nlinarith [sq_nonneg (y / a₂)]
      have ht_mem : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
      have hy_sq : (y / a₂) ^ 2 = 1 - t ^ 2 := by dsimp [t]; linarith
      have hy_abs : |y / a₂| = Real.sqrt (1 - t ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs, hy_sq]
      rw [abs_div, abs_of_pos ha₂, div_eq_iff ha₂.ne'] at hy_abs
      rcases le_total 0 y with hy0 | hy0
      · left
        refine ⟨t, ht_mem, ?_⟩
        dsimp [gPos, t]
        rw [mul_div_cancel₀ x ha₁.ne', ← abs_of_nonneg hy0, hy_abs, mul_comm]
      · right
        refine ⟨t, ht_mem, ?_⟩
        dsimp [gNeg, t]
        rw [mul_div_cancel₀ x ha₁.ne']
        have hneg : y = -(Real.sqrt (1 - t ^ 2) * a₂) := by
          have := abs_of_nonpos hy0; linarith
        exact Prod.ext rfl (by linarith)
    · rintro (⟨t, ht, hpt⟩ | ⟨t, ht, hpt⟩)
      · rcases Prod.mk.injEq _ _ _ _ |>.mp hpt with ⟨rfl, rfl⟩
        dsimp [gPos]
        have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        rw [mul_div_cancel_left₀ t ha₁.ne', mul_div_cancel_left₀ _ ha₂.ne', Real.sq_sqrt ht2]
        ring
      · rcases Prod.mk.injEq _ _ _ _ |>.mp hpt with ⟨rfl, rfl⟩
        dsimp [gNeg]
        have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hdiv : -a₂ * Real.sqrt (1 - t ^ 2) / a₂ = -Real.sqrt (1 - t ^ 2) := by
          field_simp [ha₂.ne']
        rw [mul_div_cancel_left₀ t ha₁.ne', hdiv, neg_sq, Real.sq_sqrt ht2]
        ring
  rw [hunion]
  exact hcPos.union hmeet hcNeg

/-- The frontier of the open unit disk $\{x_1^2 + x_2^2 < 1\}$ is connected. -/
theorem isConnected_frontier_unitDisk :
    IsConnected (frontier {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 1}) := by
  simpa using isConnected_frontier_ellipse zero_lt_one zero_lt_one

/-- **Sharpness of $c_b > 0$ ($O(\varepsilon^{-2})$ blowup at $b \equiv 0$):** on the open unit
disk $\Omega = \{x_1^2 + x_2^2 < 1\}$ with smooth real-analytic $b \equiv 0$ and $f \equiv 1$,
every $\varepsilon \in (0, 1]$ admits the smooth classical solution
$u_\varepsilon(x_1, x_2) = (1 - x_1^2 - x_2^2) / (4 \varepsilon^2)$, yet no $\varepsilon$-uniform
$L^2(\Omega)$ bound holds across $\varepsilon \in (0, 1]$. -/
theorem exists_bvp_solution_unbounded_without_reaction_positivity :
    let Ω : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 < 1}
    IsAnalyticBoundedDomain2D Ω ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1,
        ∃ u : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u ∧
          SatisfiesReactionDiffusionBVP2D Ω ε (fun _ ↦ 0) (fun _ ↦ 1) u) ∧
      ¬ ∃ C > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) u → SatisfiesReactionDiffusionBVP2D Ω ε (fun _ ↦ 0) (fun _ ↦ 1) u →
          Real.sqrt (∫ pt in Ω, (u pt) ^ 2) ≤ C := by
  intro Ω
  let uSol : ℝ → ℝ × ℝ → ℝ := fun ε pt ↦ (1 - pt.1 ^ 2 - pt.2 ^ 2) / (4 * ε ^ 2)
  have hu_bvp : ∀ ε ∈ Ioc (0 : ℝ) 1,
      ContDiff ℝ (⊤ : ℕ∞) (uSol ε) ∧
        SatisfiesReactionDiffusionBVP2D Ω ε (fun _ ↦ 0) (fun _ ↦ 1) (uSol ε) := by
    intro ε ⟨hε0, _⟩
    refine ⟨by dsimp [uSol]; fun_prop, fun pt _ ↦ ?_, fun pt hpt ↦ ?_⟩
    · have hx2 : planarIteratedPartial 2 0 (uSol ε) pt.1 pt.2 = -2 / (4 * ε ^ 2) := by
        rw [planarIteratedPartial_def]
        simp only [iteratedDeriv_zero, iteratedDeriv_succ]
        have hd1 : (deriv fun s : ℝ ↦ (1 - s ^ 2 - pt.2 ^ 2) / (4 * ε ^ 2)) =
            fun s ↦ (-2 * s) / (4 * ε ^ 2) := funext fun s ↦ by
          have h := ((((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).fun_pow 2)).fun_sub
            (hasDerivAt_const s (pt.2 ^ 2))).div_const (4 * ε ^ 2))
          exact h.deriv.trans (by simp only [id_eq]; ring)
        rw [hd1]
        exact (((hasDerivAt_id pt.1).const_mul (-2 : ℝ)).div_const (4 * ε ^ 2)).deriv.trans
          (by ring)
      have hy2 : planarIteratedPartial 0 2 (uSol ε) pt.1 pt.2 = -2 / (4 * ε ^ 2) := by
        rw [planarIteratedPartial_def]
        simp only [iteratedDeriv_zero, iteratedDeriv_succ]
        have hd1 : (deriv fun t : ℝ ↦ (1 - pt.1 ^ 2 - t ^ 2) / (4 * ε ^ 2)) =
            fun t ↦ (-2 * t) / (4 * ε ^ 2) := funext fun t ↦ by
          have h := (((hasDerivAt_const t (1 - pt.1 ^ 2)).fun_sub
            ((hasDerivAt_id t).fun_pow 2)).div_const (4 * ε ^ 2))
          exact h.deriv.trans (by simp only [id_eq]; ring)
        rw [hd1]
        exact (((hasDerivAt_id pt.2).const_mul (-2 : ℝ)).div_const (4 * ε ^ 2)).deriv.trans
          (by ring)
      rw [reactionDiffusionOp2D_def, planarLaplacian_def, hx2, hy2]
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0.ne'
      field_simp [hε2]
      ring
    · have hopen : IsOpen Ω := isOpen_lt (by fun_prop) continuous_const
      rw [hopen.frontier_eq] at hpt
      have hsub : Ω ⊆ {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ 1} :=
        fun x (hx : x.1 ^ 2 + x.2 ^ 2 < 1) ↦ show x.1 ^ 2 + x.2 ^ 2 ≤ 1 from hx.le
      have hle : pt.1 ^ 2 + pt.2 ^ 2 ≤ 1 :=
        closure_minimal hsub (isClosed_le (by fun_prop) continuous_const) hpt.1
      have heq1 : pt.1 ^ 2 + pt.2 ^ 2 = 1 := le_antisymm hle (not_lt.mp hpt.2)
      simp [uSol, show 1 - pt.1 ^ 2 - pt.2 ^ 2 = 1 - (pt.1 ^ 2 + pt.2 ^ 2) by ring, heq1]
  refine ⟨isAnalyticBoundedDomain2D_unitDisk,
    fun ε hε ↦ ⟨uSol ε, (hu_bvp ε hε).1, (hu_bvp ε hε).2⟩, ?_⟩
  rintro ⟨C, hC, hbd⟩
  let ε : ℝ := min (1 / 2) (1 / (4 * Real.sqrt (C + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hbound := hbd ε ⟨hε0, hε1⟩ (uSol ε) (hu_bvp ε ⟨hε0, hε1⟩).1 (hu_bvp ε ⟨hε0, hε1⟩).2
  let Q : Set (ℝ × ℝ) := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
  have hQ_sub : Q ⊆ Ω := fun pt ⟨hx, hy⟩ ↦ by
    dsimp [Ω]; nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hΩ_bdd : Bornology.IsBounded Ω := isAnalyticBoundedDomain2D_unitDisk.2.2.1
  have hint_Ω : IntegrableOn (fun pt ↦ (uSol ε pt) ^ 2) Ω volume :=
    (((hu_bvp ε ⟨hε0, hε1⟩).1.continuous.pow 2).continuousOn.integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hQ_lo : (1 / (8 * ε ^ 2)) ^ 2 ≤ ∫ pt in Q, (uSol ε pt) ^ 2 := by
    have hpt_lo : ∀ pt ∈ Q, (1 / (8 * ε ^ 2)) ^ 2 ≤ (uSol ε pt) ^ 2 := fun pt ⟨hx, hy⟩ ↦ by
      have hnum : 1 / 2 ≤ 1 - pt.1 ^ 2 - pt.2 ^ 2 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
      have hval : 1 / (8 * ε ^ 2) ≤ uSol ε pt := by
        dsimp [uSol]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ε]
      exact pow_le_pow_left₀ (by positivity) hval 2
    have hmeasQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    have hvolQ : Measure.real volume Q = 1 := by
      dsimp [Q]
      rw [Measure.volume_eq_prod, Measure.real, Measure.prod_prod]
      norm_num
    calc (1 / (8 * ε ^ 2)) ^ 2
        = Measure.real volume Q * (1 / (8 * ε ^ 2)) ^ 2 := by rw [hvolQ, one_mul]
      _ = ∫ _ in Q, (1 / (8 * ε ^ 2)) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ pt in Q, (uSol ε pt) ^ 2 :=
          setIntegral_mono_on (continuousOn_const.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)) (hint_Ω.mono_set hQ_sub) hmeasQ hpt_lo
  have hΩ_lo : (1 / (8 * ε ^ 2)) ^ 2 ≤ ∫ pt in Ω, (uSol ε pt) ^ 2 :=
    hQ_lo.trans (setIntegral_mono_set hint_Ω (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hQ_sub))
  have hsqrt_lo : 1 / (8 * ε ^ 2) ≤ Real.sqrt (∫ pt in Ω, (uSol ε pt) ^ 2) := by
    have h := Real.sqrt_le_sqrt hΩ_lo
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (8 * ε ^ 2))] at h
  have hε_le : ε ≤ 1 / (4 * Real.sqrt (C + 1)) := min_le_right _ _
  have hε2_le : 8 * ε ^ 2 ≤ 1 / (2 * (C + 1)) := by
    have hsq : ε ^ 2 ≤ (1 / (4 * Real.sqrt (C + 1))) ^ 2 :=
      pow_le_pow_left₀ hε0.le hε_le 2
    have hrhs : 8 * (1 / (4 * Real.sqrt (C + 1))) ^ 2 = 1 / (2 * (C + 1)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hpos : (0 : ℝ) < C + 1 := by positivity
      field_simp [hpos.ne']
      ring
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_eq hrhs
  have hgt : 2 * (C + 1) ≤ 1 / (8 * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hε2_le (by positivity : 0 ≤ 2 * (C + 1))
    rwa [mul_one_div_cancel (by positivity)] at this
  linarith

/-- **Sharpness of boundary-layer decay threshold $\beta < \sqrt{c_b}$**: for any $c_b > 0$,
$\beta > \sqrt{c_b}$, and $\rho > 0$, the homogeneous boundary-layer profile
$U_\varepsilon(\rho) = e^{-\sqrt{c_b} \rho / \varepsilon}$ solving
$-\varepsilon^2 U_\varepsilon'' + c_b U_\varepsilon = 0$ with $U_\varepsilon(0) = 1$ violates
$U_\varepsilon(\rho) \le C e^{-\beta \rho / \varepsilon}$ as $\varepsilon \to 0^+$. -/
theorem not_exists_bdyLayer_decay_above_sqrt_cb {cb β ρ : ℝ} (hcb : 0 < cb)
    (hβ : Real.sqrt cb < β) (hρ : 0 < ρ) :
    (∀ ε > 0,
      iteratedDeriv 2 (fun r ↦ Real.exp (-Real.sqrt cb * r / ε)) ρ * (-ε ^ 2) +
        cb * Real.exp (-Real.sqrt cb * ρ / ε) = 0) ∧
      ¬ ∃ C > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
        Real.exp (-Real.sqrt cb * ρ / ε) ≤ C * Real.exp (-β * ρ / ε) := by
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · let a : ℝ := -Real.sqrt cb / ε
    have hfun : (fun r ↦ Real.exp (-Real.sqrt cb * r / ε)) = fun r ↦ Real.exp (a * r) :=
      funext fun r ↦ by dsimp [a]; ring_nf
    have harg : -Real.sqrt cb * ρ / ε = a * ρ := by dsimp [a]; ring
    rw [hfun, harg, iteratedDeriv_succ', iteratedDeriv_one]
    have hd1 : (deriv fun r ↦ Real.exp (a * r)) = fun r ↦ a * Real.exp (a * r) :=
      funext fun r ↦
        (((hasDerivAt_id r).const_mul a).exp).deriv.trans (by simp only [id_eq]; ring)
    rw [hd1]
    have hd2 : deriv (fun r ↦ a * Real.exp (a * r)) ρ = a ^ 2 * Real.exp (a * ρ) :=
      ((((hasDerivAt_id ρ).const_mul a).exp).const_mul a).deriv.trans
        (by simp only [id_eq]; ring)
    rw [hd2]
    have hsq : a ^ 2 * (-ε ^ 2) = -cb := by
      dsimp [a]
      rw [div_pow, neg_sq, Real.sq_sqrt hcb.le]
      field_simp [hε.ne']
    calc a ^ 2 * Real.exp (a * ρ) * (-ε ^ 2) + cb * Real.exp (a * ρ)
        = (a ^ 2 * (-ε ^ 2) + cb) * Real.exp (a * ρ) := by ring
      _ = 0 := by rw [hsq]; ring
  · rintro ⟨C, hC, hbd⟩
    let δ : ℝ := (β - Real.sqrt cb) * ρ
    have hδ : 0 < δ := mul_pos (sub_pos.mpr hβ) hρ
    let M : ℝ := max 1 (Real.log (C + 1))
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let ε : ℝ := min 1 (δ / (2 * M))
    have hε0 : 0 < ε := lt_min zero_lt_one (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hle := hbd ε ⟨hε0, hε1⟩
    have hdiv : 2 * M ≤ δ / ε := by
      rw [le_div_iff₀ hε0]
      exact (mul_le_mul_of_nonneg_left (min_le_right 1 (δ / (2 * M))) (by positivity)).trans_eq
        (by field_simp [hM.ne'])
    have hexp_gt : C < Real.exp (δ / ε) := by
      calc C < C + 1 := lt_add_one C
        _ = Real.exp (Real.log (C + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp M := Real.exp_le_exp.mpr (le_max_right _ _)
        _ < Real.exp (2 * M) := Real.exp_lt_exp.mpr (by linarith)
        _ ≤ Real.exp (δ / ε) := Real.exp_le_exp.mpr hdiv
    have hprod : Real.exp (-Real.sqrt cb * ρ / ε) =
        Real.exp (δ / ε) * Real.exp (-β * ρ / ε) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [δ]
      field_simp [hε0.ne']
      ring
    rw [hprod] at hle
    have := (mul_le_mul_iff_left₀ (Real.exp_pos (-β * ρ / ε))).mp hle
    linarith

/-- **Sharpness of existential outer analytic growth constant $K_w$**: on the open unit disk
$\Omega = \{x_1^2 + x_2^2 < 1\}$, $b \equiv 1$ and $f(x_1, x_2) = (1 + 4 x_1^2)^{-1}$ satisfy
`IsAnalyticReactionDiffusion2D`, yet for every $d \in [0, 1)$ and $C > 0$, the outer limit
$w_0 = f / b = f$ violates $|\partial_x^n w_0(x)| \le C d^n n!$ inside $\Omega$. -/
theorem exists_analytic_rhs_violating_sub_unit_factorial_bound :
    let Ω : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 < 1}
    let f : ℝ × ℝ → ℝ := fun x ↦ (1 + 4 * x.1 ^ 2)⁻¹
    IsAnalyticReactionDiffusion2D Ω (fun _ ↦ 1) f ∧
      ∀ d ∈ Ico (0 : ℝ) 1, ∀ C > 0, ∃ n : ℕ, ∃ x ∈ Ω,
        C * d ^ n * (n.factorial : ℝ) < |planarIteratedPartial n 0 f x.1 x.2| := by
  intro Ω f
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    dsimp [f]
    exact ContDiff.inv (by fun_prop) fun x ↦ by positivity
  have hf_an : ∀ p : ℝ × ℝ, AnalyticAt ℝ f p := fun p ↦ by
    dsimp [f]
    exact AnalyticAt.inv (analyticAt_const.add (analyticAt_const.mul (analyticAt_fst.pow 2)))
      (by positivity)
  have hΩ_bdd : Bornology.IsBounded Ω := isAnalyticBoundedDomain2D_unitDisk.2.2.1
  obtain ⟨Cf, hCf, γf, hγf, hf_bd⟩ := exists_planarIteratedPartial_factorial_bound_of_isCompact
    hΩ_bdd.isCompact_closure hf_cd (fun p _ ↦ hf_an p)
  have hdata : IsAnalyticReactionDiffusion2D Ω (fun _ ↦ 1) f := by
    refine ⟨Cf, hCf, γf, hγf, 1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      contDiff_const, hf_cd, fun α₁ α₂ pt hpt ↦ (hf_bd α₁ α₂ pt (subset_closure hpt)).2,
      fun α₁ α₂ pt _ ↦ ?_, fun _ _ ↦ le_rfl⟩
    rw [planarIteratedPartial_const]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [abs_zero]; positivity
  refine ⟨hdata, fun d ⟨hd0, hd1⟩ C _hC ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ (1 + 4 * t ^ 2)⁻¹
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := ContDiff.inv (by fun_prop) fun t ↦ by positivity
  have hg_even : ∀ k : ℕ, |iteratedDeriv (2 * k) g 0| = 4 ^ k * ((2 * k).factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp [g]
    | succ k ih =>
      let p : ℝ → ℝ := fun t ↦ 1 + 4 * t ^ 2
      have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p := by dsimp [p]; fun_prop
      have hprod : p * g = fun _ ↦ (1 : ℝ) :=
        funext fun t ↦ mul_inv_cancel₀ (by dsimp [p]; positivity)
      have hle_top : ((2 * k + 2 : ℕ) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) :=
        WithTop.coe_le_coe.mpr (le_top : ((2 * k + 2 : ℕ) : ℕ∞) ≤ ⊤)
      have hleib := iteratedDeriv_mul (n := 2 * k + 2) (x := (0 : ℝ))
        (hp_cd.contDiffAt.of_le hle_top) (hg_cd.contDiffAt.of_le hle_top)
      have hzero : iteratedDeriv (2 * k + 2) (p * g) 0 = 0 := by
        rw [hprod, iteratedDeriv_succ', deriv_const']
        simp
      rw [hzero] at hleib
      have hd1p : deriv p = fun t ↦ 8 * t := funext fun t ↦ by
        have hd := ((hasDerivAt_const t (1 : ℝ)).fun_add
          (((hasDerivAt_id t).fun_pow 2).const_mul 4)).deriv
        exact hd.trans (by simp only [id_eq]; ring)
      have hd2p : deriv (fun t : ℝ ↦ 8 * t) = fun _ ↦ 8 := funext fun t ↦
        ((hasDerivAt_id t).const_mul (8 : ℝ)).deriv.trans (by ring)
      have hp0 : iteratedDeriv 0 p 0 = 1 := by simp [p]
      have hp1 : iteratedDeriv 1 p 0 = 0 := by
        rw [iteratedDeriv_one, hd1p]; ring
      have hp2 : iteratedDeriv 2 p 0 = 8 := by
        rw [iteratedDeriv_succ', hd1p, iteratedDeriv_one, hd2p]
      have hp_ge3 : ∀ j : ℕ, 3 ≤ j → iteratedDeriv j p 0 = 0 := fun j hj ↦ by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
        rw [iteratedDeriv_succ', hd1p, iteratedDeriv_succ', hd2p, iteratedDeriv_succ',
          deriv_const']
        simp
      have hsum : ∑ i ∈ Finset.range (2 * k + 3),
          ((2 * k + 2).choose i : ℝ) * iteratedDeriv i p 0 *
            iteratedDeriv (2 * k + 2 - i) g 0 =
          iteratedDeriv (2 * k + 2) g 0 +
            ((2 * k + 2).choose 2 : ℝ) * 8 * iteratedDeriv (2 * k) g 0 := by
        rw [show 2 * k + 3 = 3 + (2 * k) by omega, Finset.sum_range_add]
        have htail : ∑ x ∈ Finset.range (2 * k),
            ((2 * k + 2).choose (3 + x) : ℝ) * iteratedDeriv (3 + x) p 0 *
              iteratedDeriv (2 * k + 2 - (3 + x)) g 0 = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by rw [hp_ge3 (3 + x) (by omega)]; ring
        rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
          hp0, hp1, hp2]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, mul_zero, zero_mul,
          add_zero, show 2 * k + 2 - 2 = 2 * k by omega]
      have hchoose2 : ((2 * k + 2).choose 2 : ℝ) * 8 =
          4 * ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
        rw [Nat.choose_two_right, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
        have heven : 2 ∣ (2 * k + 2) * (2 * k + 1) :=
          dvd_mul_of_dvd_left ⟨k + 1, by ring⟩ _
        rw [Nat.cast_div heven (by norm_num)]
        push_cast
        ring
      have hterm : ((2 * k + 2).choose 2 : ℝ) * 8 * iteratedDeriv (2 * k) g 0 =
          4 * ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * iteratedDeriv (2 * k) g 0 := by
        rw [hchoose2]
      have hrec : iteratedDeriv (2 * k + 2) g 0 =
          -(4 * ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * iteratedDeriv (2 * k) g 0) := by
        linarith [hleib.trans hsum, hterm]
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, hrec, abs_neg, abs_mul,
        abs_of_nonneg (by positivity), ih, show 2 * k + 2 = (2 * k + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 4)
  refine ⟨2 * k, (0, 0), by simp [Ω], ?_⟩
  have hval : |planarIteratedPartial (2 * k) 0 f 0 0| = 4 ^ k * ((2 * k).factorial : ℝ) := by
    simpa [planarIteratedPartial_def, f, g] using hg_even k
  rw [hval]
  have hd_pow : d ^ (2 * k) ≤ 1 := pow_le_one₀ hd0 hd1.le
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc C * d ^ (2 * k) * ((2 * k).factorial : ℝ)
      ≤ C * 1 * ((2 * k).factorial : ℝ) := by gcongr
    _ = C * ((2 * k).factorial : ℝ) := by ring
    _ < 4 ^ k * ((2 * k).factorial : ℝ) := mul_lt_mul_of_pos_right hk hfac_pos

end PaperLib.PDE
