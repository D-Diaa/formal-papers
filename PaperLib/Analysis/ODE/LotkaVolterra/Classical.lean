/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Classical Predator--Prey Lotka--Volterra ODE System

Complete theory of the classical predator--prey Lotka--Volterra ordinary differential equation
system on `[0, ∞)`:
```
m₁'(t) = α * m₁(t) - β * m₁(t) * m₂(t)
m₂'(t) = -δ * m₂(t) + γ * m₁(t) * m₂(t)
```
with positive interaction parameters `α β δ γ : ℝ` (`0 < α`, `0 < β`, `0 < δ`, `0 < γ`).

## Main declarations

* `ODE.IsLotkaVolterraSol`, `ODE.isLotkaVolterraSol_def`, `ODE.isLotkaVolterraSol_iff`:
  solution predicate on `Set.Ici (0 : ℝ)` and its defining characterization.
* `ODE.lotkaVolterraEquil`, `ODE.lotkaVolterraEquil_def`, `ODE.lotkaVolterraEquil_fst`,
  `ODE.lotkaVolterraEquil_snd`, `ODE.isLotkaVolterraSol_const_equil`,
  `ODE.eq_lotkaVolterraEquil_of_deriv_zero`: unique positive equilibrium `(δ / γ, α / β)`.
* `ODE.lotkaVolterraHamiltonian`, `ODE.lotkaVolterraHamiltonian_def`,
  `ODE.lotkaVolterraHamiltonian_apply`, `ODE.lotkaVolterraHamiltonian_min`,
  `ODE.lotkaVolterraHamiltonian_eq_min_iff`, `ODE.hasDerivAt_lotkaVolterraHamiltonian`,
  `ODE.lotkaVolterraHamiltonian_const`: conserved Hamiltonian, strict global minimum at
  `(δ / γ, α / β)`, and conservation along positive solutions.
* `ODE.lotkaVolterra_fst_eq_exp_integral`, `ODE.lotkaVolterra_snd_eq_exp_integral`,
  `ODE.pos_of_isLotkaVolterraSol`: integrating-factor exponential representation and strict
  positivity preservation on `[0, ∞)`.
* `ODE.isCompact_lotkaVolterraSublevel`, `ODE.isCompact_lotkaVolterraLevelSet`,
  `ODE.exists_bounds_of_isLotkaVolterraSol`, `ODE.exists_pos_dist_bounds_of_isLotkaVolterraSol`:
  compactness of positive Hamiltonian sublevel and level sets, uniform positive component bounds,
  and uniform positive distance bounds away from `(δ / γ, α / β)` for non-equilibrium orbits.
* `ODE.exists_isLotkaVolterraSol`, `ODE.eqOn_of_isLotkaVolterraSol`: global existence on `[0, ∞)`
  (via clamped log-coordinates and `ODE.globalSolution`) and uniqueness on `[0, ∞)`.
* `ODE.exists_period_of_isLotkaVolterraSol`: periodicity of all positive solutions on `[0, ∞)`
  and nontriviality of non-equilibrium periodic orbits.
* `ODE.exists_lotkaVolterra_nonEquil_witness`: concrete non-equilibrium periodic witness with
  `(α, β, δ, γ) = (1, 1/2, 1/2, 3/20)` and `(x₀, y₀) = (4, 3) ≠ (10/3, 2)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ODE

/-! ### 1. Lotka--Volterra Solution Predicate and Equilibria -/

/-- Predicate asserting that `(m₁, m₂)` solves the classical predator--prey Lotka--Volterra ODE
system `m₁' = α * m₁ - β * m₁ * m₂`, `m₂' = -δ * m₂ + γ * m₁ * m₂` on `[0, ∞)`. -/
def IsLotkaVolterraSol (α β δ γ : ℝ) (m₁ m₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivAt m₁ (α * m₁ t - β * m₁ t * m₂ t) t ∧
    HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t

/-- Explicit defining formula for `ODE.IsLotkaVolterraSol`. -/
theorem isLotkaVolterraSol_def (α β δ γ : ℝ) (m₁ m₂ : ℝ → ℝ) :
    IsLotkaVolterraSol α β δ γ m₁ m₂ =
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt m₁ (α * m₁ t - β * m₁ t * m₂ t) t ∧
        HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t) := rfl

@[simp, grind =]
theorem isLotkaVolterraSol_iff (α β δ γ : ℝ) (m₁ m₂ : ℝ → ℝ) :
    IsLotkaVolterraSol α β δ γ m₁ m₂ ↔
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt m₁ (α * m₁ t - β * m₁ t * m₂ t) t ∧
        HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t := Iff.rfl

/-- First-component derivative along a Lotka--Volterra solution on `[0, ∞)`. -/
theorem IsLotkaVolterraSol.hasDerivAt_fst {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt m₁ (α * m₁ t - β * m₁ t * m₂ t) t :=
  (hsol t ht).1

/-- Second-component derivative along a Lotka--Volterra solution on `[0, ∞)`. -/
theorem IsLotkaVolterraSol.hasDerivAt_snd {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t :=
  (hsol t ht).2

/-- Continuity of the first component of a Lotka--Volterra solution on `[0, ∞)`. -/
theorem IsLotkaVolterraSol.continuousOn_fst {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) :
    ContinuousOn m₁ (Set.Ici 0) :=
  fun _ ht ↦ (hsol.hasDerivAt_fst ht).continuousAt.continuousWithinAt

/-- Continuity of the second component of a Lotka--Volterra solution on `[0, ∞)`. -/
theorem IsLotkaVolterraSol.continuousOn_snd {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) :
    ContinuousOn m₂ (Set.Ici 0) :=
  fun _ ht ↦ (hsol.hasDerivAt_snd ht).continuousAt.continuousWithinAt

/-- Unique positive equilibrium `(δ / γ, α / β)` of the classical Lotka--Volterra system. -/
noncomputable def lotkaVolterraEquil (α β δ γ : ℝ) : ℝ × ℝ := (δ / γ, α / β)

/-- Explicit defining formula for `ODE.lotkaVolterraEquil`. -/
theorem lotkaVolterraEquil_def (α β δ γ : ℝ) :
    lotkaVolterraEquil α β δ γ = (δ / γ, α / β) := rfl

@[simp, grind =]
theorem lotkaVolterraEquil_fst (α β δ γ : ℝ) :
    (lotkaVolterraEquil α β δ γ).1 = δ / γ := rfl

@[simp, grind =]
theorem lotkaVolterraEquil_snd (α β δ γ : ℝ) :
    (lotkaVolterraEquil α β δ γ).2 = α / β := rfl

/-- When all four interaction parameters are positive, `ODE.lotkaVolterraEquil` lies in the open
positive quadrant. -/
theorem lotkaVolterraEquil_pos {α β δ γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) :
    0 < (lotkaVolterraEquil α β δ γ).1 ∧ 0 < (lotkaVolterraEquil α β δ γ).2 :=
  ⟨div_pos hδ hγ, div_pos hα hβ⟩

/-- The constant trajectory at `(δ / γ, α / β)` is a Lotka--Volterra solution whenever `β ≠ 0`
and `γ ≠ 0`. -/
theorem isLotkaVolterraSol_const_equil {α β δ γ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    IsLotkaVolterraSol α β δ γ
      (fun _ ↦ (lotkaVolterraEquil α β δ γ).1)
      (fun _ ↦ (lotkaVolterraEquil α β δ γ).2) := by
  intro t _
  have h₁ : α * (δ / γ) - β * (δ / γ) * (α / β) = 0 := by field_simp [hβ, hγ]; ring
  have h₂ : -δ * (α / β) + γ * (δ / γ) * (α / β) = 0 := by field_simp [hβ, hγ]; ring
  refine ⟨?_, ?_⟩
  · simpa only [lotkaVolterraEquil_fst, lotkaVolterraEquil_snd, h₁] using
      hasDerivAt_const t (δ / γ)
  · simpa only [lotkaVolterraEquil_fst, lotkaVolterraEquil_snd, h₂] using
      hasDerivAt_const t (α / β)

/-- Uniqueness of the positive (nonzero-coordinate) equilibrium: any `(x, y)` with `x ≠ 0`,
`y ≠ 0` at which the Lotka--Volterra vector field vanishes equals `ODE.lotkaVolterraEquil`. -/
theorem eq_lotkaVolterraEquil_of_deriv_zero {α β δ γ x y : ℝ}
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h₁ : α * x - β * x * y = 0) (h₂ : -δ * y + γ * x * y = 0) :
    (x, y) = lotkaVolterraEquil α β δ γ := by
  have hx_eq : x = δ / γ := by
    have hfac : (-δ + γ * x) * y = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hzero | hy0
    · exact eq_div_of_mul_eq hγ (by linarith)
    · exact False.elim (hy hy0)
  have hy_eq : y = α / β := by
    have hfac : x * (α - β * y) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hx0 | hzero
    · exact False.elim (hx hx0)
    · exact eq_div_of_mul_eq hβ (by linarith)
  ext <;> simp [hx_eq, hy_eq]

/-- Any constant Lotka--Volterra solution with nonzero components equals
`ODE.lotkaVolterraEquil`. -/
theorem eq_lotkaVolterraEquil_of_isLotkaVolterraSol_const {α β δ γ x y : ℝ}
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hsol : IsLotkaVolterraSol α β δ γ (fun _ ↦ x) (fun _ ↦ y)) :
    (x, y) = lotkaVolterraEquil α β δ γ := by
  have h₁ : α * x - β * x * y = 0 := (hsol.hasDerivAt_fst le_rfl).unique (hasDerivAt_const 0 x)
  have h₂ : -δ * y + γ * x * y = 0 := (hsol.hasDerivAt_snd le_rfl).unique (hasDerivAt_const 0 y)
  exact eq_lotkaVolterraEquil_of_deriv_zero hβ hγ hx hy h₁ h₂

/-! ### 2. Conserved Hamiltonian and Global Minimum -/

/-- Classical conserved Hamiltonian
`H(x, y) = γ * x - δ * log x + β * y - α * log y` of the predator--prey Lotka--Volterra
system. -/
noncomputable def lotkaVolterraHamiltonian (α β δ γ x y : ℝ) : ℝ :=
  γ * x - δ * Real.log x + β * y - α * Real.log y

/-- Explicit defining formula for `ODE.lotkaVolterraHamiltonian`. -/
theorem lotkaVolterraHamiltonian_def (α β δ γ : ℝ) :
    lotkaVolterraHamiltonian α β δ γ = fun x y ↦
      γ * x - δ * Real.log x + β * y - α * Real.log y := rfl

@[simp, grind =]
theorem lotkaVolterraHamiltonian_apply (α β δ γ x y : ℝ) :
    lotkaVolterraHamiltonian α β δ γ x y =
      γ * x - δ * Real.log x + β * y - α * Real.log y := rfl

private lemma linearSubLog_sub_min_eq {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    (a * z - b * Real.log z) - (a * (b / a) - b * Real.log (b / a)) =
      b * (a * z / b - 1 - Real.log (a * z / b)) := by
  have hlog : Real.log (a * z / b) = Real.log z - Real.log (b / a) := by
    rw [show a * z / b = z / (b / a) by field_simp [ha.ne', hb.ne']]
    exact Real.log_div hz.ne' (div_pos hb ha).ne'
  rw [hlog]
  field_simp [ha.ne', hb.ne']
  ring

private lemma linearSubLog_min {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    a * (b / a) - b * Real.log (b / a) ≤ a * z - b * Real.log z := by
  have hlog_le := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hz) hb)
  have hdiff : 0 ≤ (a * z - b * Real.log z) - (a * (b / a) - b * Real.log (b / a)) := by
    rw [linearSubLog_sub_min_eq ha hb hz]
    exact mul_nonneg hb.le (sub_nonneg.mpr hlog_le)
  linarith

private lemma linearSubLog_eq_min_iff {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    a * z - b * Real.log z = a * (b / a) - b * Real.log (b / a) ↔ z = b / a := by
  constructor
  · intro heq
    have hdiff : b * (a * z / b - 1 - Real.log (a * z / b)) = 0 := by
      rw [← linearSubLog_sub_min_eq ha hb hz, heq, sub_self]
    have h0 : a * z / b - 1 - Real.log (a * z / b) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hb.ne'
    have hone : a * z / b = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos (mul_pos ha hz) hb) hne
      linarith
    exact eq_div_of_mul_eq ha.ne' (by rw [mul_comm, (div_eq_one_iff_eq hb.ne').mp hone])
  · intro hz_eq
    rw [hz_eq]

private lemma linearSubLog_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : ℝ, 0 < z → a * z - b * Real.log z ≤ M →
      c ≤ z ∧ z ≤ C := by
  let c : ℝ := Real.exp (-M / b)
  let K : ℝ := 2 * (M - b - b * Real.log (a / (2 * b))) / a
  refine ⟨c, max c K, Real.exp_pos _, le_max_left _ _, fun z hz hle ↦ ⟨?_, ?_⟩⟩
  · have hlog : -M / b ≤ Real.log z := by
      rw [div_le_iff₀ hb]
      nlinarith [mul_pos ha hz]
    simpa [c, Real.exp_log hz] using Real.exp_le_exp.mpr hlog
  · have hdiv : a * z / (2 * b) = a / (2 * b) * z := by ring
    have hlog1 : Real.log (a * z / (2 * b)) ≤ a * z / (2 * b) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hz) (by positivity))
    have hlog2 : Real.log (a * z / (2 * b)) = Real.log (a / (2 * b)) + Real.log z := by
      rw [hdiv]
      exact Real.log_mul (div_pos ha (by positivity)).ne' hz.ne'
    have hupper : b * Real.log z ≤ a * z / 2 - b - b * Real.log (a / (2 * b)) := by
      have hmul : b * (Real.log (a / (2 * b)) + Real.log z) ≤ b * (a * z / (2 * b) - 1) := by
        exact mul_le_mul_of_nonneg_left (hlog2 ▸ hlog1) hb.le
      have hsimp : b * (a * z / (2 * b) - 1) = a * z / 2 - b := by field_simp [hb.ne']
      linarith
    have hzK : z ≤ K := by
      dsimp only [K]
      rw [le_div_iff₀ ha]
      linarith
    exact hzK.trans (le_max_right _ _)

/-- **Global minimum of the Lotka--Volterra Hamiltonian.** For `0 < α, β, δ, γ` and `0 < x, y`,
`H(x, y)` attains its global minimum at the equilibrium `(δ / γ, α / β)`. -/
theorem lotkaVolterraHamiltonian_min {α β δ γ x y : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (hx : 0 < x) (hy : 0 < y) :
    lotkaVolterraHamiltonian α β δ γ (δ / γ) (α / β) ≤
      lotkaVolterraHamiltonian α β δ γ x y := by
  simp only [lotkaVolterraHamiltonian_apply]
  have h1 := linearSubLog_min hγ hδ hx
  have h2 := linearSubLog_min hβ hα hy
  linarith

/-- **Strictness of the Hamiltonian minimum.** For `0 < α, β, δ, γ` and `0 < x, y`, `H(x, y)`
equals its minimum value if and only if `(x, y) = (δ / γ, α / β)`. -/
theorem lotkaVolterraHamiltonian_eq_min_iff {α β δ γ x y : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (hx : 0 < x) (hy : 0 < y) :
    lotkaVolterraHamiltonian α β δ γ x y =
      lotkaVolterraHamiltonian α β δ γ (δ / γ) (α / β) ↔ x = δ / γ ∧ y = α / β := by
  constructor
  · intro heq
    have h1 : γ * (δ / γ) - δ * Real.log (δ / γ) ≤ γ * x - δ * Real.log x :=
      linearSubLog_min hγ hδ hx
    have h2 : β * (α / β) - α * Real.log (α / β) ≤ β * y - α * Real.log y :=
      linearSubLog_min hβ hα hy
    simp only [lotkaVolterraHamiltonian_apply] at heq
    have heq1 : γ * x - δ * Real.log x = γ * (δ / γ) - δ * Real.log (δ / γ) := by linarith
    have heq2 : β * y - α * Real.log y = β * (α / β) - α * Real.log (α / β) := by linarith
    exact ⟨(linearSubLog_eq_min_iff hγ hδ hx).mp heq1,
      (linearSubLog_eq_min_iff hβ hα hy).mp heq2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Zero derivative of the Hamiltonian along a positive solution.** Along any positive
Lotka--Volterra solution on `[0, ∞)`, `t ↦ H(m₁ t, m₂ t)` has derivative `0` at every `t ≥ 0`. -/
theorem hasDerivAt_lotkaVolterraHamiltonian {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂)
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < m₁ t ∧ 0 < m₂ t) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ lotkaVolterraHamiltonian α β δ γ (m₁ s) (m₂ s)) 0 t := by
  intro t ht
  have hm₁_pos : 0 < m₁ t := (hpos t ht).1
  have hm₂_pos : 0 < m₂ t := (hpos t ht).2
  have hd₁ := hsol.hasDerivAt_fst ht
  have hd₂ := hsol.hasDerivAt_snd ht
  have hlog₁ := hd₁.log hm₁_pos.ne'
  have hlog₂ := hd₂.log hm₂_pos.ne'
  have hsum := ((hd₁.const_mul γ).sub (hlog₁.const_mul δ)).add (hd₂.const_mul β) |>.sub
    (hlog₂.const_mul α)
  refine hsum.congr_deriv ?_
  field_simp [hm₁_pos.ne', hm₂_pos.ne']
  ring

/-- **Conservation of the Lotka--Volterra Hamiltonian.** Along any positive Lotka--Volterra
solution on `[0, ∞)`, `H(m₁ t, m₂ t) = H(m₁ 0, m₂ 0)` for all `t ≥ 0`. -/
theorem lotkaVolterraHamiltonian_const {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂)
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < m₁ t ∧ 0 < m₂ t) :
    ∀ t ≥ 0, lotkaVolterraHamiltonian α β δ γ (m₁ t) (m₂ t) =
      lotkaVolterraHamiltonian α β δ γ (m₁ 0) (m₂ 0) := by
  intro t ht
  have hderiv := hasDerivAt_lotkaVolterraHamiltonian hsol hpos
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le) self_mem_Ici ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h

/-! ### 3. Exponential Integral Representation and Positivity Preservation -/

private lemma exp_neg_integral_of_deriv {f g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    (hf : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt f (-g u * f u) u) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 * Real.exp (-∫ s in (0 : ℝ)..t, g s) := by
  have hsol_exp := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
    hg.neg (fun u hu ↦ (hf u hu).hasDerivWithinAt.congr_deriv (by simp [smul_eq_mul]))
    self_mem_Ici ht
  rw [hsol_exp, smul_eq_mul, mul_comm]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg]

/-- **Exponential integral representation of the first component.** Along any Lotka--Volterra
solution on `[0, ∞)`, `m₁ t = m₁ 0 * exp (-∫ s in 0..t, (β * m₂ s - α))` for all `t ≥ 0`. -/
theorem lotkaVolterra_fst_eq_exp_integral {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) {t : ℝ} (ht : 0 ≤ t) :
    m₁ t = m₁ 0 * Real.exp (-∫ s in (0 : ℝ)..t, (β * m₂ s - α)) :=
  exp_neg_integral_of_deriv (g := fun s ↦ β * m₂ s - α)
    ((continuousOn_const.mul hsol.continuousOn_snd).sub continuousOn_const)
    (fun u hu ↦ (hsol.hasDerivAt_fst hu).congr_deriv (by ring)) ht

/-- **Exponential integral representation of the second component.** Along any Lotka--Volterra
solution on `[0, ∞)`, `m₂ t = m₂ 0 * exp (-∫ s in 0..t, (δ - γ * m₁ s))` for all `t ≥ 0`. -/
theorem lotkaVolterra_snd_eq_exp_integral {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) {t : ℝ} (ht : 0 ≤ t) :
    m₂ t = m₂ 0 * Real.exp (-∫ s in (0 : ℝ)..t, (δ - γ * m₁ s)) :=
  exp_neg_integral_of_deriv (g := fun s ↦ δ - γ * m₁ s)
    (continuousOn_const.sub (continuousOn_const.mul hsol.continuousOn_fst))
    (fun u hu ↦ (hsol.hasDerivAt_snd hu).congr_deriv (by ring)) ht

/-- **Positivity preservation.** Any Lotka--Volterra solution on `[0, ∞)` with strictly positive
initial data `0 < m₁ 0` and `0 < m₂ 0` remains strictly positive for all `t ≥ 0`. -/
theorem pos_of_isLotkaVolterraSol {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) (hm₁ : 0 < m₁ 0) (hm₂ : 0 < m₂ 0) :
    ∀ t ≥ 0, 0 < m₁ t ∧ 0 < m₂ t := by
  intro t ht
  rw [lotkaVolterra_fst_eq_exp_integral hsol ht, lotkaVolterra_snd_eq_exp_integral hsol ht]
  exact ⟨mul_pos hm₁ (Real.exp_pos _), mul_pos hm₂ (Real.exp_pos _)⟩

/-- Hamiltonian conservation assuming only positive initial data `0 < m₁ 0` and `0 < m₂ 0`. -/
theorem lotkaVolterraHamiltonian_const_of_init_pos {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) (hm₁ : 0 < m₁ 0) (hm₂ : 0 < m₂ 0) :
    ∀ t ≥ 0, lotkaVolterraHamiltonian α β δ γ (m₁ t) (m₂ t) =
      lotkaVolterraHamiltonian α β δ γ (m₁ 0) (m₂ 0) :=
  lotkaVolterraHamiltonian_const hsol (pos_of_isLotkaVolterraSol hsol hm₁ hm₂)

/-! ### 4. Sublevel Compactness, Uniform Bounds, and Positive Equilibrium Gap -/

private lemma lotkaVolterraSublevel_subset_box {α β δ γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (C : ℝ) :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < c₂ ∧ c₂ ≤ C₂ ∧
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ lotkaVolterraHamiltonian α β δ γ p.1 p.2 ≤ C} ⊆
        Set.Icc c₁ C₁ ×ˢ Set.Icc c₂ C₂ := by
  let M₁ : ℝ := C - (β * (α / β) - α * Real.log (α / β))
  let M₂ : ℝ := C - (γ * (δ / γ) - δ * Real.log (δ / γ))
  obtain ⟨c₁, C₁, hc₁, hc₁C₁, hbd₁⟩ := linearSubLog_bounds hγ hδ M₁
  obtain ⟨c₂, C₂, hc₂, hc₂C₂, hbd₂⟩ := linearSubLog_bounds hβ hα M₂
  refine ⟨c₁, C₁, c₂, C₂, hc₁, hc₁C₁, hc₂, hc₂C₂, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hH⟩
  simp only [lotkaVolterraHamiltonian_apply] at hH
  have hy_min : β * (α / β) - α * Real.log (α / β) ≤ β * y - α * Real.log y :=
    linearSubLog_min hβ hα hy
  have hx_min : γ * (δ / γ) - δ * Real.log (δ / γ) ≤ γ * x - δ * Real.log x :=
    linearSubLog_min hγ hδ hx
  have hx_bound : γ * x - δ * Real.log x ≤ M₁ := by dsimp only [M₁]; linarith
  have hy_bound : β * y - α * Real.log y ≤ M₂ := by dsimp only [M₂]; linarith
  exact ⟨hbd₁ x hx hx_bound, hbd₂ y hy hy_bound⟩

private lemma continuousOn_lotkaVolterraHamiltonian_box {α β δ γ c₁ C₁ c₂ C₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ContinuousOn (fun p : ℝ × ℝ ↦ lotkaVolterraHamiltonian α β δ γ p.1 p.2)
      (Set.Icc c₁ C₁ ×ˢ Set.Icc c₂ C₂) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Set.Icc c₁ C₁ ×ˢ Set.Icc c₂ C₂) :=
    continuous_fst.continuousOn
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Set.Icc c₁ C₁ ×ˢ Set.Icc c₂ C₂) :=
    continuous_snd.continuousOn
  have hlog1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log p.1)
      (Set.Icc c₁ C₁ ×ˢ Set.Icc c₂ C₂) :=
    h1.log fun p hp ↦ (hc₁.trans_le hp.1.1).ne'
  have hlog2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log p.2)
      (Set.Icc c₁ C₁ ×ˢ Set.Icc c₂ C₂) :=
    h2.log fun p hp ↦ (hc₂.trans_le hp.2.1).ne'
  simp only [lotkaVolterraHamiltonian_apply]
  exact (((continuousOn_const.mul h1).sub (continuousOn_const.mul hlog1)).add
    (continuousOn_const.mul h2)).sub (continuousOn_const.mul hlog2)

private lemma isCompact_lotkaVolterra_preimage {α β δ γ C : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    {S : Set ℝ} (hS_closed : IsClosed S) (hS_le : ∀ z ∈ S, z ≤ C) :
    IsCompact {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
      lotkaVolterraHamiltonian α β δ γ p.1 p.2 ∈ S} := by
  obtain ⟨c₁, C₁, c₂, C₂, hc₁, _, hc₂, _, hsub⟩ :=
    lotkaVolterraSublevel_subset_box hα hβ hδ hγ C
  let K : Set (ℝ × ℝ) := Set.Icc c₁ C₁ ×ˢ Set.Icc c₂ C₂
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lotkaVolterraHamiltonian α β δ γ p.1 p.2) K :=
    continuousOn_lotkaVolterraHamiltonian_box hc₁ hc₂
  have heq : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ lotkaVolterraHamiltonian α β δ γ p.1 p.2 ∈ S} =
      K ∩ (fun p : ℝ × ℝ ↦ lotkaVolterraHamiltonian α β δ γ p.1 p.2) ⁻¹' S := by
    ext p
    refine ⟨fun hp ↦ ⟨hsub ⟨hp.1, hp.2.1, hS_le _ hp.2.2⟩, hp.2.2⟩, fun ⟨hpK, hpS⟩ ↦ ?_⟩
    exact ⟨hc₁.trans_le hpK.1.1, hc₂.trans_le hpK.2.1, hpS⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (hH_cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hS_closed)
    inter_subset_left

/-- **Compactness of positive Lotka--Volterra Hamiltonian sublevel sets.** -/
private theorem isCompact_lotkaVolterraSublevel {α β δ γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (C : ℝ) :
    IsCompact {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
      lotkaVolterraHamiltonian α β δ γ p.1 p.2 ≤ C} :=
  isCompact_lotkaVolterra_preimage hα hβ hδ hγ isClosed_Iic fun _ hz ↦ hz

/-- **Compactness of positive Lotka--Volterra Hamiltonian level sets.** -/
theorem isCompact_lotkaVolterraLevelSet {α β δ γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (H₀ : ℝ) :
    IsCompact {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
      lotkaVolterraHamiltonian α β δ γ p.1 p.2 = H₀} :=
  isCompact_lotkaVolterra_preimage hα hβ hδ hγ isClosed_singleton fun _ hz ↦ le_of_eq hz

/-- **Uniform positive upper and lower bounds along positive Lotka--Volterra trajectories.**
For `0 < α, β, δ, γ` and any solution with `0 < m₁ 0, 0 < m₂ 0`, there exist `0 < c₁ ≤ C₁` and
`0 < c₂ ≤ C₂` bounding `m₁ t` and `m₂ t` uniformly for all `t ≥ 0`. -/
theorem exists_bounds_of_isLotkaVolterraSol {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) (hm₁ : 0 < m₁ 0) (hm₂ : 0 < m₂ 0) :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < c₂ ∧ c₂ ≤ C₂ ∧
      ∀ t ≥ 0, c₁ ≤ m₁ t ∧ m₁ t ≤ C₁ ∧ c₂ ≤ m₂ t ∧ m₂ t ≤ C₂ := by
  let H₀ : ℝ := lotkaVolterraHamiltonian α β δ γ (m₁ 0) (m₂ 0)
  let L : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ lotkaVolterraHamiltonian α β δ γ p.1 p.2 = H₀}
  have hL_compact : IsCompact L := isCompact_lotkaVolterraLevelSet hα hβ hδ hγ H₀
  have hL_ne : L.Nonempty := ⟨(m₁ 0, m₂ 0), hm₁, hm₂, rfl⟩
  obtain ⟨p₁, hp₁_mem, hp₁_min⟩ := hL_compact.exists_isMinOn hL_ne continuous_fst.continuousOn
  obtain ⟨q₁, hq₁_mem, hq₁_max⟩ := hL_compact.exists_isMaxOn hL_ne continuous_fst.continuousOn
  obtain ⟨p₂, hp₂_mem, hp₂_min⟩ := hL_compact.exists_isMinOn hL_ne continuous_snd.continuousOn
  obtain ⟨q₂, hq₂_mem, hq₂_max⟩ := hL_compact.exists_isMaxOn hL_ne continuous_snd.continuousOn
  have hpos := pos_of_isLotkaVolterraSol hsol hm₁ hm₂
  have hH := lotkaVolterraHamiltonian_const hsol hpos
  refine ⟨p₁.1, q₁.1, p₂.2, q₂.2, hp₁_mem.1, hp₁_min hq₁_mem, hp₂_mem.2.1, hp₂_min hq₂_mem,
    fun t ht ↦ ?_⟩
  have hmem : (m₁ t, m₂ t) ∈ L := ⟨(hpos t ht).1, (hpos t ht).2, hH t ht⟩
  exact ⟨hp₁_min hmem, hq₁_max hmem, hp₂_min hmem, hq₂_max hmem⟩

/-- **Positive uniform equilibrium gap for non-equilibrium orbits.** If
`(m₁ 0, m₂ 0) ≠ (δ / γ, α / β)` with positive initial data, the supremum distance
`max |p.1 - δ / γ| |p.2 - α / β|` attains a strictly positive minimum `c₀ > 0` and maximum
`C₀ ≥ c₀` on the Hamiltonian level set through `(m₁ 0, m₂ 0)`, yielding uniform positive
two-sided bounds for all `t ≥ 0`. -/
theorem exists_pos_dist_bounds_of_isLotkaVolterraSol {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) (hm₁ : 0 < m₁ 0) (hm₂ : 0 < m₂ 0)
    (hne : (m₁ 0, m₂ 0) ≠ (δ / γ, α / β)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      (∀ t ≥ 0, c₀ ≤ max |m₁ t - δ / γ| |m₂ t - α / β| ∧
        max |m₁ t - δ / γ| |m₂ t - α / β| ≤ C₀) ∧
      (∃ p ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
        lotkaVolterraHamiltonian α β δ γ p.1 p.2 =
          lotkaVolterraHamiltonian α β δ γ (m₁ 0) (m₂ 0)},
        max |p.1 - δ / γ| |p.2 - α / β| = c₀) ∧
      (∃ p ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
        lotkaVolterraHamiltonian α β δ γ p.1 p.2 =
          lotkaVolterraHamiltonian α β δ γ (m₁ 0) (m₂ 0)},
        max |p.1 - δ / γ| |p.2 - α / β| = C₀) ∧
      (∀ p ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
        lotkaVolterraHamiltonian α β δ γ p.1 p.2 =
          lotkaVolterraHamiltonian α β δ γ (m₁ 0) (m₂ 0)},
        c₀ ≤ max |p.1 - δ / γ| |p.2 - α / β| ∧
          max |p.1 - δ / γ| |p.2 - α / β| ≤ C₀) := by
  let L : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
      lotkaVolterraHamiltonian α β δ γ p.1 p.2 =
        lotkaVolterraHamiltonian α β δ γ (m₁ 0) (m₂ 0)}
  let d : ℝ × ℝ → ℝ := fun p ↦ max |p.1 - δ / γ| |p.2 - α / β|
  have hL_compact : IsCompact L :=
    isCompact_lotkaVolterraLevelSet hα hβ hδ hγ (lotkaVolterraHamiltonian α β δ γ (m₁ 0) (m₂ 0))
  have hL_ne : L.Nonempty := ⟨(m₁ 0, m₂ 0), hm₁, hm₂, rfl⟩
  have hd_cont : Continuous d :=
    ((continuous_fst.sub continuous_const).abs).max ((continuous_snd.sub continuous_const).abs)
  obtain ⟨pmin, hpmin_mem, hpmin_is⟩ := hL_compact.exists_isMinOn hL_ne hd_cont.continuousOn
  obtain ⟨pmax, hpmax_mem, hpmax_is⟩ := hL_compact.exists_isMaxOn hL_ne hd_cont.continuousOn
  have hpmin_ne : pmin ≠ (δ / γ, α / β) := by
    intro heq
    have hH0 : lotkaVolterraHamiltonian α β δ γ (m₁ 0) (m₂ 0) =
        lotkaVolterraHamiltonian α β δ γ (δ / γ) (α / β) := by
      rw [← hpmin_mem.2.2, heq]
    have hxy := (lotkaVolterraHamiltonian_eq_min_iff hα hβ hδ hγ hm₁ hm₂).mp hH0
    exact hne (Prod.ext hxy.1 hxy.2)
  have hc₀_pos : 0 < d pmin := by
    dsimp only [d]
    by_cases h1 : pmin.1 = δ / γ
    · have h2 : pmin.2 ≠ α / β := fun h2 ↦ hpmin_ne (Prod.ext h1 h2)
      exact lt_max_of_lt_right (abs_pos.mpr (sub_ne_zero.mpr h2))
    · exact lt_max_of_lt_left (abs_pos.mpr (sub_ne_zero.mpr h1))
  have hpos := pos_of_isLotkaVolterraSol hsol hm₁ hm₂
  have hH := lotkaVolterraHamiltonian_const hsol hpos
  refine ⟨d pmin, d pmax, hc₀_pos, hpmin_is hpmax_mem, fun t ht ↦ ?_,
    ⟨pmin, hpmin_mem, rfl⟩, ⟨pmax, hpmax_mem, rfl⟩, fun p hp ↦ ⟨hpmin_is hp, hpmax_is hp⟩⟩
  have hmem : (m₁ t, m₂ t) ∈ L := ⟨(hpos t ht).1, (hpos t ht).2, hH t ht⟩
  exact ⟨hpmin_is hmem, hpmax_is hmem⟩

/-! ### 5. Global Existence and Uniqueness of Positive Solutions -/

private noncomputable def clampReal (R z : ℝ) : ℝ := max (-R) (min R z)

private lemma clampReal_mem_Icc {R : ℝ} (hR : 0 ≤ R) (z : ℝ) :
    clampReal R z ∈ Set.Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampReal_eq_self {R z : ℝ} (hz : z ∈ Set.Icc (-R) R) :
    clampReal R z = z := by
  dsimp only [clampReal]
  rw [min_eq_right hz.2, max_eq_right hz.1]

private lemma abs_clampReal_sub_le (R a b : ℝ) :
    |clampReal R a - clampReal R b| ≤ |a - b| := by
  have h1 := abs_max_sub_max_le_max (-R) (min R a) (-R) (min R b)
  have h2 := abs_min_sub_min_le_max R a R b
  simp only [sub_self, abs_zero] at h1 h2
  calc
    |clampReal R a - clampReal R b| ≤ max 0 |min R a - min R b| := h1
    _ = |min R a - min R b| := max_eq_right (abs_nonneg _)
    _ ≤ max 0 |a - b| := h2
    _ = |a - b| := max_eq_right (abs_nonneg _)

private noncomputable def clampedLVField (α β δ γ R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (α - β * Real.exp (clampReal R p.2), -δ + γ * Real.exp (clampReal R p.1))

private lemma lipschitzWith_clampedLVField {α β δ γ R : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hR : 0 ≤ R) :
    LipschitzWith ⟨max β γ * Real.exp R, by positivity⟩ (clampedLVField α β δ γ R) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  have hexp_clamp : ∀ a b : ℝ,
      |Real.exp (clampReal R a) - Real.exp (clampReal R b)| ≤ Real.exp R * |a - b| := by
    intro a b
    have hlip : |Real.exp (clampReal R a) - Real.exp (clampReal R b)| ≤
        Real.exp R * |clampReal R a - clampReal R b| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt)
          (fun z hz ↦ by
            simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)] using
              Real.exp_le_exp.mpr hz.2)
          (clampReal_mem_Icc hR b) (clampReal_mem_Icc hR a)
    exact hlip.trans (mul_le_mul_of_nonneg_left (abs_clampReal_sub_le R a b) (Real.exp_pos R).le)
  have hcoord : ∀ {k x y : ℝ}, 0 < k → k ≤ max β γ →
      |k * (Real.exp (clampReal R x) - Real.exp (clampReal R y))| ≤
        max β γ * Real.exp R * |x - y| := by
    intro k x y hk hkle
    rw [abs_mul, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left (hexp_clamp x y) hk.le).trans
      (by rw [← mul_assoc]; gcongr)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · have hsub : (clampedLVField α β δ γ R p).1 - (clampedLVField α β δ γ R q).1 =
        -(β * (Real.exp (clampReal R p.2) - Real.exp (clampReal R q.2))) := by
      dsimp [clampedLVField]; ring
    rw [hsub, abs_neg]
    exact (hcoord hβ (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  · have hsub : (clampedLVField α β δ γ R p).2 - (clampedLVField α β δ γ R q).2 =
        γ * (Real.exp (clampReal R p.1) - Real.exp (clampReal R q.1)) := by
      dsimp [clampedLVField]; ring
    rw [hsub]
    exact (hcoord hγ (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

/-- **Global existence of positive Lotka--Volterra solutions.** For any `0 < α, β, δ, γ` and
positive initial condition `(x₀, y₀)` (`0 < x₀`, `0 < y₀`), there exists a classical
Lotka--Volterra solution `(m₁, m₂)` on `[0, ∞)` with `m₁ 0 = x₀` and `m₂ 0 = y₀`. -/
theorem exists_isLotkaVolterraSol {α β δ γ x₀ y₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    ∃ m₁ m₂ : ℝ → ℝ,
      IsLotkaVolterraSol α β δ γ m₁ m₂ ∧ m₁ 0 = x₀ ∧ m₂ 0 = y₀ := by
  let H₀ : ℝ := lotkaVolterraHamiltonian α β δ γ x₀ y₀
  obtain ⟨c₁, C₁, c₂, C₂, hc₁, _, hc₂, _, hbox⟩ :=
    lotkaVolterraSublevel_subset_box hα hβ hδ hγ (H₀ + 1)
  let R : ℝ := max (max |Real.log c₁| |Real.log C₁|) (max |Real.log c₂| |Real.log C₂|) + 1
  have hR_pos : 0 < R := by positivity
  have hlog_box : ∀ {c C z : ℝ}, 0 < c → c ≤ Real.exp z → Real.exp z ≤ C →
      |Real.log c| ≤ R → |Real.log C| ≤ R → z ∈ Set.Icc (-R) R :=
    fun hc hlo hhi hRc hRC ↦
      ⟨(neg_le_neg hRc).trans ((neg_abs_le _).trans
          ((Real.log_le_log hc hlo).trans_eq (Real.log_exp _))),
        ((Real.log_le_log (Real.exp_pos _) hhi).trans_eq' (Real.log_exp _)).trans
          ((le_abs_self _).trans hRC)⟩
  have hsub_log : ∀ u v : ℝ, lotkaVolterraHamiltonian α β δ γ (Real.exp u) (Real.exp v) ≤ H₀ + 1 →
      u ∈ Set.Icc (-R) R ∧ v ∈ Set.Icc (-R) R := fun u v hle ↦ by
    have hmem : (Real.exp u, Real.exp v) ∈ Set.Icc c₁ C₁ ×ˢ Set.Icc c₂ C₂ :=
      hbox ⟨Real.exp_pos u, Real.exp_pos v, hle⟩
    have hR0 : max (max |Real.log c₁| |Real.log C₁|) (max |Real.log c₂| |Real.log C₂|) ≤ R := by
      dsimp [R]; linarith
    exact ⟨hlog_box hc₁ hmem.1.1 hmem.1.2
        ((le_max_left _ _).trans ((le_max_left _ _).trans hR0))
        ((le_max_right _ _).trans ((le_max_left _ _).trans hR0)),
      hlog_box hc₂ hmem.2.1 hmem.2.2
        ((le_max_left _ _).trans ((le_max_right _ _).trans hR0))
        ((le_max_right _ _).trans ((le_max_right _ _).trans hR0))⟩
  have hLip := lipschitzWith_clampedLVField (α := α) (δ := δ) hβ hγ hR_pos.le
  let γsol : ℝ → ℝ × ℝ := ODE.globalSolution (clampedLVField α β δ γ R) hLip
    (Real.log x₀, Real.log y₀)
  let u : ℝ → ℝ := fun t ↦ (γsol t).1
  let v : ℝ → ℝ := fun t ↦ (γsol t).2
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (α - β * Real.exp (clampReal R (v t))) t := fun t ↦
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t
      (ODE.hasDerivAt_globalSolution _ hLip _ t)
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (-δ + γ * Real.exp (clampReal R (u t))) t := fun t ↦
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t
      (ODE.hasDerivAt_globalSolution _ hLip _ t)
  let h : ℝ → ℝ := fun t ↦ lotkaVolterraHamiltonian α β δ γ (Real.exp (u t)) (Real.exp (v t))
  have hh_cont : Continuous h := by
    have hu_cont : Continuous u :=
      continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
    have hv_cont : Continuous v :=
      continuous_iff_continuousAt.mpr fun t ↦ (hv_deriv t).continuousAt
    simp only [h, lotkaVolterraHamiltonian_apply, Real.log_exp]
    exact (((continuous_const.mul (Real.continuous_exp.comp hu_cont)).sub
      (continuous_const.mul hu_cont)).add
      (continuous_const.mul (Real.continuous_exp.comp hv_cont))).sub
      (continuous_const.mul hv_cont)
  have h0 := ODE.globalSolution_zero (clampedLVField α β δ γ R) hLip (Real.log x₀, Real.log y₀)
  have hu0 : u 0 = Real.log x₀ := congrArg Prod.fst h0
  have hv0 : v 0 = Real.log y₀ := congrArg Prod.snd h0
  have hh0 : h 0 = H₀ := by dsimp [h, H₀]; rw [hu0, hv0, Real.exp_log hx₀, Real.exp_log hy₀]
  let A : Set ℝ := {t : ℝ | h t = H₀}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    have hlt : h t₀ < H₀ + 1 := by linarith [show h t₀ = H₀ from ht₀]
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (hh_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt))
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    have hderiv_ball : ∀ r ∈ Metric.ball t₀ ε, HasDerivAt h 0 r := fun r hr ↦ by
      have hbox_r := hsub_log (u r) (v r) (le_of_lt (hball hr))
      have hd_u : HasDerivAt u (α - β * Real.exp (v r)) r := by
        simpa [clampReal_eq_self hbox_r.2] using hu_deriv r
      have hd_v : HasDerivAt v (-δ + γ * Real.exp (u r)) r := by
        simpa [clampReal_eq_self hbox_r.1] using hv_deriv r
      have hh_eq : h = fun z ↦ γ * Real.exp (u z) - δ * u z + β * Real.exp (v z) - α * v z := by
        ext z; simp [h, lotkaVolterraHamiltonian_apply, Real.log_exp]
      rw [hh_eq]
      exact ((((hd_u.exp.const_mul γ).sub (hd_u.const_mul δ)).add
        (hd_v.exp.const_mul β)).sub (hd_v.const_mul α)).congr_deriv (by ring)
    have hdiff := (convex_ball t₀ ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hderiv_ball r hr).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le)
      (Metric.mem_ball_self hε) hs
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff
    exact hdiff.trans ht₀
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨isClosed_singleton.preimage hh_cont, hA_open⟩
    ⟨0, hh0⟩
  let m₁ : ℝ → ℝ := fun t ↦ Real.exp (u t)
  let m₂ : ℝ → ℝ := fun t ↦ Real.exp (v t)
  refine ⟨m₁, m₂, fun t _ ↦ ?_, by dsimp [m₁]; rw [hu0, Real.exp_log hx₀],
      by dsimp [m₂]; rw [hv0, Real.exp_log hy₀]⟩
  have htA : h t = H₀ := Set.eq_univ_iff_forall.mp hA_univ t
  have hbox_t := hsub_log (u t) (v t) (by linarith)
  have hd_u : HasDerivAt u (α - β * Real.exp (v t)) t := by
    simpa [clampReal_eq_self hbox_t.2] using hu_deriv t
  have hd_v : HasDerivAt v (-δ + γ * Real.exp (u t)) t := by
    simpa [clampReal_eq_self hbox_t.1] using hv_deriv t
  exact ⟨hd_u.exp.congr_deriv (by dsimp [m₁, m₂]; ring),
    hd_v.exp.congr_deriv (by dsimp [m₁, m₂]; ring)⟩

private noncomputable def lvField (α β δ γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (α * p.1 - β * p.1 * p.2, -δ * p.2 + γ * p.1 * p.2)

private lemma abs_bilinear_sub_le {a b R d : ℝ} {p q : ℝ × ℝ}
    (hp1 : |p.1| ≤ R) (hq2 : |q.2| ≤ R) (h1 : |p.1 - q.1| ≤ d) (h2 : |p.2 - q.2| ≤ d) :
    |(a * p.1 + b * p.1 * p.2) - (a * q.1 + b * q.1 * q.2)| ≤ (|a| + 2 * |b| * R) * d := by
  have hR : 0 ≤ R := (abs_nonneg p.1).trans hp1
  have hd : 0 ≤ d := (abs_nonneg (p.1 - q.1)).trans h1
  have hid : (a * p.1 + b * p.1 * p.2) - (a * q.1 + b * q.1 * q.2) =
      a * (p.1 - q.1) + b * (p.1 * (p.2 - q.2) + (p.1 - q.1) * q.2) := by ring
  rw [hid]
  calc
    |a * (p.1 - q.1) + b * (p.1 * (p.2 - q.2) + (p.1 - q.1) * q.2)|
        ≤ |a * (p.1 - q.1)| + |b * (p.1 * (p.2 - q.2) + (p.1 - q.1) * q.2)| := abs_add_le _ _
    _ = |a| * |p.1 - q.1| + |b| * |p.1 * (p.2 - q.2) + (p.1 - q.1) * q.2| := by
      rw [abs_mul, abs_mul]
    _ ≤ |a| * |p.1 - q.1| + |b| * (|p.1| * |p.2 - q.2| + |p.1 - q.1| * |q.2|) := by
      gcongr; simpa only [abs_mul] using abs_add_le (p.1 * (p.2 - q.2)) ((p.1 - q.1) * q.2)
    _ ≤ |a| * d + |b| * (R * d + d * R) := by gcongr
    _ = (|a| + 2 * |b| * R) * d := by ring

private lemma lipschitzOnWith_lvField (α β δ γ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨max (|α| + 2 * |β| * R) (|δ| + 2 * |γ| * R), by positivity⟩
      (lvField α β δ γ) (Metric.closedBall (0 : ℝ × ℝ) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hp hq
  have hfst : |p.1 - q.1| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hsnd : |p.2 - q.2| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have hc1 := abs_bilinear_sub_le (a := α) (b := -β)
    ((norm_fst_le p).trans hp) ((norm_snd_le q).trans hq) hfst hsnd
  have hc2 := abs_bilinear_sub_le (a := -δ) (b := γ) (p := p.swap) (q := q.swap)
    ((norm_snd_le p).trans hp) ((norm_fst_le q).trans hq) hsnd hfst
  simp only [abs_neg] at hc1 hc2
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le
    ((le_of_eq_of_le (by dsimp [lvField]; ring_nf) hc1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
    ((le_of_eq_of_le (by dsimp [lvField, Prod.swap]; ring_nf) hc2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

private lemma lv_unique_of_deriv {α β δ γ T : ℝ} {f g : ℝ → ℝ × ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hf' : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f (lvField α β δ γ (f t)) (Set.Ici t) t)
    (hg' : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt g (lvField α β δ γ (g t)) (Set.Ici t) t)
    (h0 : f 0 = g 0) : Set.EqOn f g (Set.Icc 0 T) := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.bddAbove_image hf_cont.norm
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.bddAbove_image hg_cont.norm
  let R : ℝ := max 0 (max Mf Mg)
  have hfs : ∀ t ∈ Set.Ico 0 T, f t ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hMf ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hgs : ∀ t ∈ Set.Ico 0 T, g t ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hMg ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  exact ODE_solution_unique_of_mem_Icc_right
    (fun _ _ ↦ lipschitzOnWith_lvField α β δ γ (le_max_left 0 _))
    hf_cont hf' hfs hg_cont hg' hgs h0

/-- **Uniqueness of Lotka--Volterra solutions on `[0, ∞)`.** Any two solutions on `[0, ∞)`
sharing the same initial values `(m₁ 0, m₂ 0)` agree identically on `Set.Ici (0 : ℝ)`. -/
theorem eqOn_of_isLotkaVolterraSol {α β δ γ : ℝ} {m₁ m₂ n₁ n₂ : ℝ → ℝ}
    (hm : IsLotkaVolterraSol α β δ γ m₁ m₂) (hn : IsLotkaVolterraSol α β δ γ n₁ n₂)
    (h₀₁ : m₁ 0 = n₁ 0) (h₀₂ : m₂ 0 = n₂ 0) :
    Set.EqOn m₁ n₁ (Set.Ici 0) ∧ Set.EqOn m₂ n₂ (Set.Ici 0) := by
  suffices hpair : ∀ T : ℝ,
      Set.EqOn (fun t ↦ (m₁ t, m₂ t)) (fun t ↦ (n₁ t, n₂ t)) (Set.Icc 0 T) from
    ⟨fun t ht ↦ congrArg Prod.fst (hpair t ⟨ht, le_rfl⟩),
      fun t ht ↦ congrArg Prod.snd (hpair t ⟨ht, le_rfl⟩)⟩
  intro T
  exact lv_unique_of_deriv
    ((hm.continuousOn_fst.prodMk hm.continuousOn_snd).mono Icc_subset_Ici_self)
    ((hn.continuousOn_fst.prodMk hn.continuousOn_snd).mono Icc_subset_Ici_self)
    (fun t ht ↦ ((hm.hasDerivAt_fst ht.1).prodMk (hm.hasDerivAt_snd ht.1)).hasDerivWithinAt)
    (fun t ht ↦ ((hn.hasDerivAt_fst ht.1).prodMk (hn.hasDerivAt_snd ht.1)).hasDerivWithinAt)
    (Prod.ext h₀₁ h₀₂)

/-! ### 6. Periodicity of Positive Solutions -/

private lemma isLotkaVolterraSol_shift {α β δ γ s : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) (hs : 0 ≤ s) :
    IsLotkaVolterraSol α β δ γ (fun t ↦ m₁ (t + s)) (fun t ↦ m₂ (t + s)) := by
  intro t ht
  have hts : 0 ≤ t + s := add_nonneg ht hs
  have hadd : HasDerivAt (fun u ↦ u + s) 1 t := (hasDerivAt_id t).add_const s
  exact ⟨by simpa only [Function.comp_def, mul_one] using (hsol.hasDerivAt_fst hts).comp t hadd,
    by simpa only [Function.comp_def, mul_one] using (hsol.hasDerivAt_snd hts).comp t hadd⟩

private lemma exists_snd_eq_equil_of_isLotkaVolterraSol {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) (hm₁ : 0 < m₁ 0) (hm₂ : 0 < m₂ 0)
    (hne : (m₁ 0, m₂ 0) ≠ (δ / γ, α / β)) :
    ∃ t₁ ≥ 0, m₂ t₁ = α / β := by
  have hpos := pos_of_isLotkaVolterraSol hsol hm₁ hm₂
  obtain ⟨c₁, C₁, c₂, C₂, hc₁', _, hc₂', _, hLV_bd⟩ :=
    exists_bounds_of_isLotkaVolterraSol hα hβ hδ hγ hsol hm₁ hm₂
  obtain ⟨c₀, _, hc₀, _, hd_bd, -⟩ :=
    exists_pos_dist_bounds_of_isLotkaVolterraSol hα hβ hδ hγ hsol hm₁ hm₂ hne
  by_contra! hno
  have hL_ex : ∃ L : ℝ, Tendsto m₁ atTop (𝓝 L) := by
    rcases lt_or_gt_of_ne (hno 0 le_rfl) with hlt0 | hgt0
    · have hlt : ∀ t ≥ 0, m₂ t < α / β := fun t ht ↦ by
        by_contra! hge
        obtain ⟨s, hs, hms⟩ := intermediate_value_Icc ht
          (hsol.continuousOn_snd.mono Icc_subset_Ici_self) ⟨hlt0.le, hge⟩
        exact hno s hs.1 hms
      have hmono : MonotoneOn m₁ (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        hsol.continuousOn_fst (fun t ht ↦ (hsol.hasDerivAt_fst
          (interior_Ici (a := (0 : ℝ)) ▸ ht).le).hasDerivWithinAt)
        (fun t ht ↦ by rw [interior_Ici] at ht; nlinarith [(lt_div_iff₀ hβ).mp (hlt t ht.le),
          (hpos t ht.le).1])
      exact ⟨_, TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici hmono
        ⟨C₁, by rintro _ ⟨t, ht, rfl⟩; exact (hLV_bd t ht).2.1⟩⟩
    · have hgt : ∀ t ≥ 0, α / β < m₂ t := fun t ht ↦ by
        by_contra! hle
        obtain ⟨s, hs, hms⟩ := intermediate_value_Icc' ht
          (hsol.continuousOn_snd.mono Icc_subset_Ici_self) ⟨hle, hgt0.le⟩
        exact hno s hs.1 hms
      have hanti : AntitoneOn m₁ (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        hsol.continuousOn_fst (fun t ht ↦ (hsol.hasDerivAt_fst
          (interior_Ici (a := (0 : ℝ)) ▸ ht).le).hasDerivWithinAt)
        (fun t ht ↦ by rw [interior_Ici] at ht; nlinarith [(div_lt_iff₀ hβ).mp (hgt t ht.le),
          (hpos t ht.le).1])
      exact ⟨_, TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hanti
        ⟨c₁, by rintro _ ⟨t, ht, rfl⟩; exact (hLV_bd t ht).1⟩⟩
  obtain ⟨L, hL⟩ := hL_ex
  have hL_pos : 0 < L := hc₁'.trans_le
    (ge_of_tendsto hL ((eventually_ge_atTop 0).mono fun t ht ↦ (hLV_bd t ht).1))
  have hL_eq : L = δ / γ := by
    by_contra hL_ne
    let ε := |L - δ / γ| / 2; have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hL_ne))
    let κ := γ * ε; have hκ : 0 < κ := mul_pos hγ hε
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hL) ε hε
    let T := max T₀ 0; have hT : 0 ≤ T := le_max_right _ _
    have hC₂_pos : 0 < C₂ :=
      hc₂'.trans_le ((hLV_bd 0 le_rfl).2.2.1.trans (hLV_bd 0 le_rfl).2.2.2)
    let T' := T + (C₂ + 1) / (κ * c₂)
    have hTT' : T < T' := lt_add_of_pos_right T (div_pos (by linarith) (mul_pos hκ hc₂'))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope m₂
      (fun s ↦ -δ * m₂ s + γ * m₁ s * m₂ s) hTT'
      (hsol.continuousOn_snd.mono (fun s hs ↦ hT.trans hs.1))
      (fun s hs ↦ hsol.hasDerivAt_snd (hT.trans hs.1.le))
    have hm1_close : |m₁ ξ - L| < ε := by
      simpa [Real.dist_eq] using hT₀ ξ ((le_max_left _ _).trans hξ.1.le)
    have hm1_far : ε ≤ |m₁ ξ - δ / γ| := by
      have := abs_sub_le L (m₁ ξ) (δ / γ)
      rw [abs_sub_comm L (m₁ ξ)] at this; dsimp [ε] at hm1_close ⊢; linarith
    have hgm : κ ≤ |γ * m₁ ξ - δ| := by
      rw [show γ * m₁ ξ - δ = γ * (m₁ ξ - δ / γ) by field_simp [hγ.ne'], abs_mul, abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left hm1_far hγ.le
    have hm2_ge : c₂ ≤ m₂ ξ := (hLV_bd ξ (hT.trans hξ.1.le)).2.2.1
    have hd_ge : κ * c₂ ≤ |(m₂ T' - m₂ T) / (T' - T)| := by
      rw [← hslope, show -δ * m₂ ξ + γ * m₁ ξ * m₂ ξ = (γ * m₁ ξ - δ) * m₂ ξ by ring,
        abs_mul, abs_of_pos (hc₂'.trans_le hm2_ge)]
      exact mul_le_mul hgm hm2_ge hc₂'.le (abs_nonneg _)
    rw [abs_div, abs_of_pos (sub_pos.mpr hTT')] at hd_ge
    have hmul := (le_div_iff₀ (sub_pos.mpr hTT')).mp hd_ge
    have hEqT : κ * c₂ * (T' - T) = C₂ + 1 := by
      dsimp [T']; rw [add_sub_cancel_left, mul_div_cancel₀ _ (mul_pos hκ hc₂').ne']
    have hm2T := hLV_bd T hT; have hm2T' := hLV_bd T' (hT.trans hTT'.le)
    have habs : |m₂ T' - m₂ T| ≤ C₂ := abs_le.mpr
      ⟨by linarith [hm2T.2.2.2, hm2T'.2.2.1, hc₂'], by linarith [hm2T'.2.2.2, hm2T.2.2.1, hc₂']⟩
    linarith
  rw [hL_eq] at hL hL_pos
  have hs : ∀ n : ℕ, ∃ s ∈ Ioo (n : ℝ) (n + 1),
      α * m₁ s - β * m₁ s * m₂ s = m₁ (n + 1) - m₁ n := fun n ↦ by
    obtain ⟨s, hs, hEq⟩ := exists_hasDerivAt_eq_slope m₁
      (fun u ↦ α * m₁ u - β * m₁ u * m₂ u) (by linarith : (n : ℝ) < n + 1)
      (hsol.continuousOn_fst.mono (fun u hu ↦ (Nat.cast_nonneg n).trans hu.1))
      (fun u hu ↦ hsol.hasDerivAt_fst ((Nat.cast_nonneg n).trans hu.1.le))
    exact ⟨s, hs, by rw [hEq, add_sub_cancel_left, div_one]⟩
  choose s hs_mem hs_eq using hs
  have hs1_lim : Tendsto (fun n : ℕ ↦ m₁ (s n)) atTop (𝓝 (δ / γ)) :=
    hL.comp (tendsto_atTop_mono (fun n ↦ (hs_mem n).1.le) tendsto_natCast_atTop_atTop)
  have hdiff_lim : Tendsto (fun n : ℕ ↦ m₁ (n + 1) - m₁ n) atTop (𝓝 0) := by
    simpa using (hL.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
      (hL.comp tendsto_natCast_atTop_atTop)
  have hquot_lim : Tendsto (fun n : ℕ ↦ (m₁ (n + 1) - m₁ n) / m₁ (s n)) atTop (𝓝 0) := by
    rw [← zero_div (δ / γ)]; exact hdiff_lim.div hs1_lim hL_pos.ne'
  have hs2_lim : Tendsto (fun n : ℕ ↦ m₂ (s n)) atTop (𝓝 (α / β)) := by
    have hs2_eq : ∀ n : ℕ, m₂ (s n) = (α - (m₁ (n + 1) - m₁ n) / m₁ (s n)) / β := fun n ↦ by
      have hm1s : m₁ (s n) ≠ 0 := (hpos (s n) ((Nat.cast_nonneg n).trans (hs_mem n).1.le)).1.ne'
      have := hs_eq n; field_simp [hm1s, hβ.ne'] at this ⊢; linarith
    simp_rw [hs2_eq]; simpa using (tendsto_const_nhds.sub hquot_lim).div_const β
  have hmax_lim : Tendsto (fun n : ℕ ↦ max |m₁ (s n) - δ / γ| |m₂ (s n) - α / β|)
      atTop (𝓝 0) := by
    simpa using ((hs1_lim.sub_const (δ / γ)).abs).max ((hs2_lim.sub_const (α / β)).abs)
  exact hc₀.not_ge (ge_of_tendsto' hmax_lim fun n ↦
    (hd_bd (s n) ((Nat.cast_nonneg n).trans (hs_mem n).1.le)).1)

private lemma exists_gt_snd_eq_equil_of_isLotkaVolterraSol {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) (hm₁ : 0 < m₁ 0) (hm₂ : 0 < m₂ 0)
    (hne : (m₁ 0, m₂ 0) ≠ (δ / γ, α / β)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ s' > s, m₂ s' = α / β := by
  have hpos := pos_of_isLotkaVolterraSol hsol hm₁ hm₂
  have hε : ∃ ε > 0, m₂ (s + ε) ≠ α / β := by
    by_contra! hconst
    let r : ℝ := s + 1; have hr : 0 ≤ r := by linarith
    have hev : m₂ =ᶠ[𝓝 r] fun _ ↦ α / β := by
      filter_upwards
        [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : r ∈ Set.Ioo s (s + 2))] with u hu
      simpa only [add_sub_cancel] using hconst (u - s) (sub_pos.mpr hu.1)
    have hEq0 : -δ * m₂ r + γ * m₁ r * m₂ r = 0 :=
      (hsol.hasDerivAt_snd hr).unique ((hasDerivAt_const r (α / β)).congr_of_eventuallyEq hev)
    have hm₂r : m₂ r = α / β := hconst 1 zero_lt_one
    have hm₁r : m₁ r = δ / γ := eq_div_of_mul_eq hγ.ne' (by
      linarith [(mul_eq_zero.mp (by rw [← hm₂r]; linarith : (-δ + γ * m₁ r) * (α / β) = 0)
        ).resolve_right (div_pos hα hβ).ne'])
    have hH := lotkaVolterraHamiltonian_const hsol hpos r hr
    rw [hm₁r, hm₂r] at hH
    have hxy := (lotkaVolterraHamiltonian_eq_min_iff hα hβ hδ hγ hm₁ hm₂).mp hH.symm
    exact hne (Prod.ext hxy.1 hxy.2)
  obtain ⟨ε, hε_pos, hne_eps⟩ := hε
  have hsε : 0 ≤ s + ε := by linarith
  obtain ⟨t₁, ht₁, hm₂_eq⟩ := exists_snd_eq_equil_of_isLotkaVolterraSol hα hβ hδ hγ
    (isLotkaVolterraSol_shift hsol hsε)
    (by simpa only [zero_add] using (hpos (s + ε) hsε).1)
    (by simpa only [zero_add] using (hpos (s + ε) hsε).2)
    (fun h ↦ hne_eps (by simpa only [zero_add] using congrArg Prod.snd h))
  exact ⟨t₁ + (s + ε), by linarith, hm₂_eq⟩

private lemma linearSubLog_inj_of_same_side {a b x₁ x₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hside : (x₁ < b / a ∧ x₂ < b / a) ∨ (b / a < x₁ ∧ b / a < x₂))
    (heq : a * x₁ - b * Real.log x₁ = a * x₂ - b * Real.log x₂) : x₁ = x₂ := by
  let f : ℝ → ℝ := fun x ↦ a * x - b * Real.log x
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (a - b / x) x := fun x hx ↦
    (((hasDerivAt_id x).const_mul a).sub ((Real.hasDerivAt_log hx.ne').const_mul b)).congr_deriv
      (by simp [div_eq_mul_inv])
  rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hanti : StrictAntiOn f (Set.Ioo 0 (b / a)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (b / a))
        ((continuousOn_const.mul continuousOn_id).sub
          (continuousOn_const.mul (continuousOn_id.log fun x hx ↦ hx.1.ne'))) fun x hx ↦ ?_
      rw [interior_Ioo] at hx; rw [(hf_deriv x hx.1).deriv]
      linarith [(lt_div_iff₀ hx.1).mpr (by linarith [(lt_div_iff₀ ha).mp hx.2] : a * x < b)]
    exact hanti.injOn ⟨hx₁, h1⟩ ⟨hx₂, h2⟩ heq
  · have hmono : StrictMonoOn f (Set.Ioi (b / a)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi (b / a))
        ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul
          (continuousOn_id.log fun x hx ↦ ((div_pos hb ha).trans hx).ne'))) fun x hx ↦ ?_
      rw [interior_Ioi] at hx
      have hx_pos : 0 < x := (div_pos hb ha).trans hx
      rw [(hf_deriv x hx_pos).deriv]
      linarith [(div_lt_iff₀ hx_pos).mpr (by linarith [(div_lt_iff₀ ha).mp hx] : b < a * x)]
    exact hmono.injOn h1 h2 heq

private lemma exists_same_side_of_three {a b c d : ℝ} (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d) :
    ((a < d ∧ b < d) ∨ (d < a ∧ d < b)) ∨ ((a < d ∧ c < d) ∨ (d < a ∧ d < c)) ∨
    ((b < d ∧ c < d) ∨ (d < b ∧ d < c)) := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb <;>
    rcases lt_or_gt_of_ne hc with hc | hc <;> tauto

private lemma eq_at_zero_of_eq_later {α β δ γ s₁ s₂ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂)
    (hm₁_eq : m₁ s₁ = m₁ s₂) (hm₂_eq : m₂ s₁ = m₂ s₂) :
    m₁ (s₂ - s₁) = m₁ 0 ∧ m₂ (s₂ - s₁) = m₂ 0 := by
  have hcont : ∀ s : ℝ, s₁ ≤ s → ContinuousOn (fun t ↦ (m₁ (s - t), m₂ (s - t)))
      (Set.Icc 0 s₁) := fun s hs ↦
    (hsol.continuousOn_fst.prodMk hsol.continuousOn_snd).comp
      (continuous_const.sub continuous_id).continuousOn fun t ht ↦ by
        simp only [Set.mem_Ici]; linarith [ht.2]
  have hderiv : ∀ s : ℝ, s₁ ≤ s → ∀ t ∈ Set.Ico 0 s₁,
      HasDerivWithinAt (fun u ↦ (m₁ (s - u), m₂ (s - u)))
        (lvField (-α) (-β) (-δ) (-γ) (m₁ (s - t), m₂ (s - t))) (Set.Ici t) t := fun s hs t ht ↦ by
    have hst : 0 ≤ s - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun u ↦ s - u) (-1) t := (hasDerivAt_id t).const_sub s
    have hd1 : HasDerivAt (fun u ↦ m₁ (s - u))
        (-(α * m₁ (s - t) - β * m₁ (s - t) * m₂ (s - t))) t := by
      simpa only [Function.comp_def, mul_neg_one] using (hsol.hasDerivAt_fst hst).comp t hsub
    have hd2 : HasDerivAt (fun u ↦ m₂ (s - u))
        (-(-δ * m₂ (s - t) + γ * m₁ (s - t) * m₂ (s - t))) t := by
      simpa only [Function.comp_def, mul_neg_one] using (hsol.hasDerivAt_snd hst).comp t hsub
    exact ((hd1.prodMk hd2).congr_deriv (by ext <;> dsimp [lvField] <;> ring)).hasDerivWithinAt
  have hs₁_eq := (lv_unique_of_deriv (hcont s₁ le_rfl) (hcont s₂ hs₁₂.le) (hderiv s₁ le_rfl)
    (hderiv s₂ hs₁₂.le) (Prod.ext (by simp [hm₁_eq]) (by simp [hm₂_eq]))) ⟨hs₁, le_rfl⟩
  exact ⟨by simpa using (congrArg Prod.fst hs₁_eq).symm,
    by simpa using (congrArg Prod.snd hs₁_eq).symm⟩

/-- **Periodicity of positive classical Lotka--Volterra solutions.** Every solution `(m₁, m₂)`
on `[0, ∞)` with `0 < m₁ 0` and `0 < m₂ 0` is periodic with some period `T > 0`. Whenever
`(m₁ 0, m₂ 0) ≠ (δ / γ, α / β)`, the periodic orbit is strictly non-constant on `(0, T)`. -/
theorem exists_period_of_isLotkaVolterraSol {α β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hsol : IsLotkaVolterraSol α β δ γ m₁ m₂) (hm₁ : 0 < m₁ 0) (hm₂ : 0 < m₂ 0) :
    ∃ T > 0, (∀ t ≥ 0, m₁ (t + T) = m₁ t ∧ m₂ (t + T) = m₂ t) ∧
      ((m₁ 0, m₂ 0) ≠ (δ / γ, α / β) → ∃ s ∈ Set.Ioo 0 T, (m₁ s, m₂ s) ≠ (m₁ 0, m₂ 0)) := by
  by_cases hne : (m₁ 0, m₂ 0) = (δ / γ, α / β)
  · obtain ⟨heq₁, heq₂⟩ := eqOn_of_isLotkaVolterraSol hsol
      (isLotkaVolterraSol_const_equil (α := α) (δ := δ) hβ.ne' hγ.ne')
      (by simpa only [lotkaVolterraEquil_fst] using congrArg Prod.fst hne)
      (by simpa only [lotkaVolterraEquil_snd] using congrArg Prod.snd hne)
    exact ⟨1, zero_lt_one, fun t ht ↦
      ⟨by rw [heq₁ (by linarith : 0 ≤ t + 1), heq₁ ht],
        by rw [heq₂ (by linarith : 0 ≤ t + 1), heq₂ ht]⟩, fun hne' ↦ False.elim (hne' hne)⟩
  · obtain ⟨s₁, hs₁, hm₂₁⟩ := exists_gt_snd_eq_equil_of_isLotkaVolterraSol
      hα hβ hδ hγ hsol hm₁ hm₂ hne le_rfl
    obtain ⟨s₂, hs₂, hm₂₂⟩ := exists_gt_snd_eq_equil_of_isLotkaVolterraSol
      hα hβ hδ hγ hsol hm₁ hm₂ hne hs₁.le
    obtain ⟨s₃, hs₃, hm₂₃⟩ := exists_gt_snd_eq_equil_of_isLotkaVolterraSol
      hα hβ hδ hγ hsol hm₁ hm₂ hne (hs₁.trans hs₂).le
    have hpos := pos_of_isLotkaVolterraSol hsol hm₁ hm₂
    have hH := lotkaVolterraHamiltonian_const hsol hpos
    have hm₁_ne : ∀ {t : ℝ}, 0 ≤ t → m₂ t = α / β → m₁ t ≠ δ / γ := fun ht hm₂t hm₁t ↦ by
      have hHt := hH _ ht; rw [hm₁t, hm₂t] at hHt
      have hxy := (lotkaVolterraHamiltonian_eq_min_iff hα hβ hδ hγ hm₁ hm₂).mp hHt.symm
      exact hne (Prod.ext hxy.1 hxy.2)
    have hmk : ∀ {u v : ℝ}, 0 ≤ u → u < v → m₂ u = α / β → m₂ v = α / β →
        (m₁ u < δ / γ ∧ m₁ v < δ / γ) ∨ (δ / γ < m₁ u ∧ δ / γ < m₁ v) →
        ∃ si sj : ℝ, 0 ≤ si ∧ si < sj ∧ m₁ si = m₁ sj ∧ m₂ si = m₂ sj := by
      intro u v hu huv hm₂u hm₂v hside
      have hHuv := (hH u hu).trans (hH v (hu.trans huv.le)).symm
      simp only [lotkaVolterraHamiltonian_apply, hm₂u, hm₂v] at hHuv
      exact ⟨u, v, hu, huv, linearSubLog_inj_of_same_side hγ hδ (hpos u hu).1
        (hpos v (hu.trans huv.le)).1 hside (by linarith), hm₂u.trans hm₂v.symm⟩
    have hs₁0 : 0 ≤ s₁ := hs₁.le; have hs₂0 : 0 ≤ s₂ := (hs₁.trans hs₂).le
    have hs₃0 : 0 ≤ s₃ := (hs₁.trans (hs₂.trans hs₃)).le
    obtain ⟨si, sj, hsi0, hsij, hm₁_eq, hm₂_eq⟩ : ∃ si sj : ℝ,
        0 ≤ si ∧ si < sj ∧ m₁ si = m₁ sj ∧ m₂ si = m₂ sj := by
      rcases exists_same_side_of_three (hm₁_ne hs₁0 hm₂₁) (hm₁_ne hs₂0 hm₂₂)
          (hm₁_ne hs₃0 hm₂₃) with h12 | h13 | h23
      · exact hmk hs₁0 hs₂ hm₂₁ hm₂₂ h12
      · exact hmk hs₁0 (hs₂.trans hs₃) hm₂₁ hm₂₃ h13
      · exact hmk hs₂0 hs₃ hm₂₂ hm₂₃ h23
    let T : ℝ := sj - si
    have hT : 0 < T := sub_pos.mpr hsij
    obtain ⟨hT₁, hT₂⟩ := eq_at_zero_of_eq_later hsol hsi0 hsij hm₁_eq hm₂_eq
    obtain ⟨hper₁, hper₂⟩ := eqOn_of_isLotkaVolterraSol (isLotkaVolterraSol_shift hsol hT.le) hsol
      (by simpa only [zero_add] using hT₁) (by simpa only [zero_add] using hT₂)
    refine ⟨T, hT, fun t ht ↦ ⟨hper₁ ht, hper₂ ht⟩, fun _ ↦ ?_⟩
    by_contra! hconst
    let r : ℝ := T / 2
    have hr_mem : r ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
    have hr0 : 0 ≤ r := hr_mem.1.le
    have hev₁ : m₁ =ᶠ[𝓝 r] fun _ ↦ m₁ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr_mem] with u hu; exact congrArg Prod.fst (hconst u hu)
    have hev₂ : m₂ =ᶠ[𝓝 r] fun _ ↦ m₂ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr_mem] with u hu; exact congrArg Prod.snd (hconst u hu)
    have heq := eq_lotkaVolterraEquil_of_deriv_zero hβ.ne' hγ.ne'
      (hpos r hr0).1.ne' (hpos r hr0).2.ne'
      ((hsol.hasDerivAt_fst hr0).unique ((hasDerivAt_const r (m₁ 0)).congr_of_eventuallyEq hev₁))
      ((hsol.hasDerivAt_snd hr0).unique ((hasDerivAt_const r (m₂ 0)).congr_of_eventuallyEq hev₂))
    rw [hconst r hr_mem, lotkaVolterraEquil_def] at heq
    exact hne heq

/-! ### 7. Concrete Intended-Domain Witness -/

/-- Concrete non-equilibrium intended-domain witness with `(α, β, δ, γ) = (1, 1/2, 1/2, 3/20)`
and initial state `(4, 3) ≠ (10/3, 2)`: global existence, positivity, positive uniform distance
bounds away from `(10/3, 2)`, and non-constant periodicity. -/
theorem exists_lotkaVolterra_nonEquil_witness :
    lotkaVolterraEquil (1 : ℝ) (1 / 2) (1 / 2) (3 / 20) = (10 / 3, 2) ∧
    ((4 : ℝ), (3 : ℝ)) ≠ lotkaVolterraEquil 1 (1 / 2) (1 / 2) (3 / 20) ∧
    ∃ m₁ m₂ : ℝ → ℝ,
      IsLotkaVolterraSol (1 : ℝ) (1 / 2) (1 / 2) (3 / 20) m₁ m₂ ∧
      m₁ 0 = 4 ∧ m₂ 0 = 3 ∧
      (∀ t ≥ 0, 0 < m₁ t ∧ 0 < m₂ t) ∧
      (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
        ∀ t ≥ 0, c₀ ≤ max |m₁ t - 10 / 3| |m₂ t - 2| ∧
          max |m₁ t - 10 / 3| |m₂ t - 2| ≤ C₀) ∧
      (∃ T > 0, (∀ t ≥ 0, m₁ (t + T) = m₁ t ∧ m₂ (t + T) = m₂ t) ∧
        ∃ s ∈ Set.Ioo 0 T, (m₁ s, m₂ s) ≠ (4, 3)) := by
  have hequil : lotkaVolterraEquil (1 : ℝ) (1 / 2) (1 / 2) (3 / 20) = (10 / 3, 2) := by
    simp only [lotkaVolterraEquil_def]; norm_num
  have hne : ((4 : ℝ), (3 : ℝ)) ≠ lotkaVolterraEquil 1 (1 / 2) (1 / 2) (3 / 20) := by
    rw [hequil]; intro h; have := congrArg Prod.fst h; norm_num at this
  obtain ⟨m₁, m₂, hsol, hm₁0, hm₂0⟩ := exists_isLotkaVolterraSol
    (α := (1 : ℝ)) (β := 1 / 2) (δ := 1 / 2) (γ := 3 / 20) (x₀ := 4) (y₀ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos := pos_of_isLotkaVolterraSol hsol (by norm_num [hm₁0]) (by norm_num [hm₂0])
  have hne' : (m₁ 0, m₂ 0) ≠ ((1 / 2 : ℝ) / (3 / 20), (1 : ℝ) / (1 / 2)) := by
    rw [hm₁0, hm₂0]; simpa only [lotkaVolterraEquil_def] using hne
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hbd, -⟩ := exists_pos_dist_bounds_of_isLotkaVolterraSol
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsol
    (by norm_num [hm₁0]) (by norm_num [hm₂0]) hne'
  obtain ⟨T, hT, hper, hnonconst⟩ := exists_period_of_isLotkaVolterraSol
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsol
    (by norm_num [hm₁0]) (by norm_num [hm₂0])
  obtain ⟨s, hs, hsne⟩ := hnonconst hne'
  exact ⟨hequil, hne, m₁, m₂, hsol, hm₁0, hm₂0, hpos,
    ⟨c₀, C₀, hc₀, hc₀C₀, fun t ht ↦ by have hbt := hbd t ht; norm_num at hbt ⊢; exact hbt⟩,
    ⟨T, hT, hper, s, hs, by simpa [hm₁0, hm₂0] using hsne⟩⟩

end ODE
