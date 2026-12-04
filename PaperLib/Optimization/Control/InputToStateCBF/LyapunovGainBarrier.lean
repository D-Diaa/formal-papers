module

public import PaperLib.Optimization.Control.ControlBarrier
public import PaperLib.Optimization.Control.DiscreteISS.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete-Time Input-to-State Stability, Nonlinear Small-Gain, and Control Barrier Functions

Discrete-time Sontag comparison function calculus with $\mathcal{K}_\infty$ inversion,
dissipative and geometric ISS-Lyapunov sufficiency, the Jiang--Teel--Praly nonlinear discrete-time
small-gain theorem for two coupled subsystems, and Ames-type discrete exponential, nonlinear
class-$\mathcal{K}$, and input-to-state safety (ISSf) control barrier functions on seminormed
spaces, proved under standard Lean axioms.

## Main declarations

- **Comparison functions and $\mathcal{K}_\infty$ inversion**: `IsClassK`, `IsClassKInfty`,
  `IsClassKL`, transport equivalences (`isClassK_iff_ode`, `isClassKInfty_iff_ode`,
  `isClassKL_iff_ode`), closure laws (`comp`, `const_mul`, `add`, `max`, `min`), weak triangle
  inequalities, and `classKInftyInv` with `IsClassKInfty.surjOn_Ici`,
  `IsClassKInfty.isClassKInfty_inv`, `IsClassKInfty.classKInftyInv_apply_self`,
  `IsClassKInfty.apply_classKInftyInv`, and `IsClassKInfty.classKInftyInv_comp`.
- **Discrete-time trajectories and ISS-Lyapunov sufficiency**: `discreteStepTraj`, `prefixSupNorm`,
  `IsDiscreteISS`, `IsDiscreteISSLyapunov`, `discreteISSLyapunov_implies_iss`, and
  `discreteISS_of_geometricLyapunov`.
- **Nonlinear discrete small-gain theorem**: `discreteSmallGain_interconnection_iss` and
  `discreteSmallGain_interconnection_iss_add`.
- **Discrete control barrier functions and ISSf**: `safeSuperlevelSet`, `IsDiscreteExpCBF`,
  `IsDiscreteAdmissibleExpCBF`, `discreteCBF_forwardInvariance`,
  `discreteCBF_forwardInvariance_of_admissible`, `discreteCBF_forwardInvariance_classK`, and
  `discreteCBF_issf_invariant`.
- **Witnesses**: `witness_classKInfty_sq_sqrt`, `witness_discreteISSLyapunov_linear`,
  `witness_nonlinear_smallGain_interconnection`, `witness_smallGain_id_sharpness`, and
  `witness_discreteExpCBF`.

## Formalization notes

None.
-/

public section

open Filter Metric Set Topology
namespace Optimization.SelfConcordantISSQuantum

/-! ## 1. Comparison Function Classes, Closure Laws, and Class-`K∞` Inversion -/

section ComparisonClasses
/-- Class $\mathcal{K}$: continuous on `[0, ∞)`, vanishing at `0`, strictly increasing on `[0, ∞)`.
-/
@[expose] def IsClassK (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ StrictMonoOn γ (Ici 0)
theorem isClassK_def (γ : ℝ → ℝ) :
    IsClassK γ = (ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ StrictMonoOn γ (Ici 0)) := rfl
@[simp, grind =]
theorem isClassK_iff {γ : ℝ → ℝ} :
    IsClassK γ ↔ ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ StrictMonoOn γ (Ici 0) := Iff.rfl
/-- Exact agreement between `IsClassK` and `ODE.IsClassK`. -/
theorem isClassK_iff_ode {γ : ℝ → ℝ} : IsClassK γ ↔ ODE.IsClassK γ := Iff.rfl
/-- Class $\mathcal{K}_\infty$: class $\mathcal{K}$ and diverging to `+∞` as `r → +∞`. -/
@[expose] def IsClassKInfty (γ : ℝ → ℝ) : Prop := IsClassK γ ∧ Tendsto γ atTop atTop
theorem isClassKInfty_def (γ : ℝ → ℝ) :
    IsClassKInfty γ = (IsClassK γ ∧ Tendsto γ atTop atTop) := rfl
@[simp, grind =]
theorem isClassKInfty_iff {γ : ℝ → ℝ} :
    IsClassKInfty γ ↔
      (ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ StrictMonoOn γ (Ici 0)) ∧
        Tendsto γ atTop atTop := Iff.rfl
/-- Exact agreement between `IsClassKInfty` and `ODE.IsClassKInf`. -/
theorem isClassKInfty_iff_ode {γ : ℝ → ℝ} : IsClassKInfty γ ↔ ODE.IsClassKInf γ := Iff.rfl
/-- Class $\mathcal{KL}$: class $\mathcal{K}$ in `r` for `0 ≤ t`, antitone tending to `0` in `t`. -/
@[expose] def IsClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → IsClassK (fun r ↦ β r t)) ∧
    (∀ r, 0 ≤ r → AntitoneOn (fun t ↦ β r t) (Ici 0) ∧ Tendsto (fun t ↦ β r t) atTop (𝓝 0))
theorem isClassKL_def (β : ℝ → ℝ → ℝ) :
    IsClassKL β = ((∀ t, 0 ≤ t → IsClassK (fun r ↦ β r t)) ∧
      (∀ r, 0 ≤ r → AntitoneOn (fun t ↦ β r t) (Ici 0) ∧
        Tendsto (fun t ↦ β r t) atTop (𝓝 0))) := rfl
@[simp, grind =]
theorem isClassKL_iff {β : ℝ → ℝ → ℝ} :
    IsClassKL β ↔
      (∀ t, 0 ≤ t → ContinuousOn (fun r ↦ β r t) (Ici 0) ∧ β 0 t = 0 ∧
        StrictMonoOn (fun r ↦ β r t) (Ici 0)) ∧
      (∀ r, 0 ≤ r → AntitoneOn (fun t ↦ β r t) (Ici 0) ∧
        Tendsto (fun t ↦ β r t) atTop (𝓝 0)) := Iff.rfl
/-- Exact agreement between `IsClassKL` and `ODE.IsClassKL`. -/
theorem isClassKL_iff_ode {β : ℝ → ℝ → ℝ} : IsClassKL β ↔ ODE.IsClassKL β := Iff.rfl
namespace IsClassK
variable {γ γ₁ γ₂ : ℝ → ℝ}
theorem to_ode (h : IsClassK γ) : ODE.IsClassK γ := h
theorem continuousOn (h : IsClassK γ) : ContinuousOn γ (Ici 0) := h.1
theorem map_zero (h : IsClassK γ) : γ 0 = 0 := h.2.1
theorem strictMonoOn (h : IsClassK γ) : StrictMonoOn γ (Ici 0) := h.2.2
theorem monotoneOn (h : IsClassK γ) : MonotoneOn γ (Ici 0) := h.strictMonoOn.monotoneOn
theorem nonneg (h : IsClassK γ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ γ r := ODE.IsClassK.nonneg h hr
theorem pos (h : IsClassK γ) {r : ℝ} (hr : 0 < r) : 0 < γ r := ODE.IsClassK.pos h hr
theorem lt_of_apply_lt (h : IsClassK γ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hlt : γ r₁ < γ r₂) : r₁ < r₂ := ODE.IsClassK.lt_of_apply_lt h hr₁ hr₂ hlt
theorem le_of_apply_le (h : IsClassK γ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hle : γ r₁ ≤ γ r₂) : r₁ ≤ r₂ := ODE.IsClassK.le_of_apply_le h hr₁ hr₂ hle
theorem comp (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) : IsClassK (γ₁ ∘ γ₂) := ODE.IsClassK.comp h₁ h₂
theorem const_mul (h : IsClassK γ) {c : ℝ} (hc : 0 < c) : IsClassK (fun r ↦ c * γ r) :=
  ODE.IsClassK.const_mul h hc
theorem add (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) : IsClassK (fun r ↦ γ₁ r + γ₂ r) :=
  ODE.IsClassK.add h₁ h₂
/-- Class $\mathcal{K}$ is closed under pointwise maximum. -/
theorem max (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) : IsClassK (fun r ↦ Max.max (γ₁ r) (γ₂ r)) :=
  ⟨fun r hr ↦ (h₁.continuousOn r hr).max (h₂.continuousOn r hr),
    by simp only [h₁.map_zero, h₂.map_zero, max_self],
    fun _ ha _ hb hab ↦ max_lt_max (h₁.strictMonoOn ha hb hab) (h₂.strictMonoOn ha hb hab)⟩
/-- Class $\mathcal{K}$ is closed under pointwise minimum. -/
theorem min (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) : IsClassK (fun r ↦ Min.min (γ₁ r) (γ₂ r)) :=
  ⟨fun r hr ↦ (h₁.continuousOn r hr).min (h₂.continuousOn r hr),
    by simp only [h₁.map_zero, h₂.map_zero, min_self],
    fun _ ha _ hb hab ↦ min_lt_min (h₁.strictMonoOn ha hb hab) (h₂.strictMonoOn ha hb hab)⟩
/-- Weak triangle inequality (sum form) for class-$\mathcal{K}$ functions. -/
theorem apply_add_le (h : IsClassK γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    γ (a + b) ≤ γ (2 * a) + γ (2 * b) := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  rcases le_total a b with hle | hle
  · linarith [h.monotoneOn hab (show (0 : ℝ) ≤ 2 * b by linarith) (show a + b ≤ 2 * b by linarith),
      h.nonneg (show 0 ≤ 2 * a by linarith)]
  · linarith [h.monotoneOn hab (show (0 : ℝ) ≤ 2 * a by linarith) (show a + b ≤ 2 * a by linarith),
      h.nonneg (show 0 ≤ 2 * b by linarith)]
/-- Weak triangle inequality (max form) for class-$\mathcal{K}$ functions. -/
theorem apply_add_le_max (h : IsClassK γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    γ (a + b) ≤ Max.max (γ (2 * a)) (γ (2 * b)) := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  rcases le_total a b with hle | hle
  · exact (h.monotoneOn hab (show (0 : ℝ) ≤ 2 * b by linarith)
      (show a + b ≤ 2 * b by linarith)).trans (le_max_right _ _)
  · exact (h.monotoneOn hab (show (0 : ℝ) ≤ 2 * a by linarith)
      (show a + b ≤ 2 * a by linarith)).trans (le_max_left _ _)
end IsClassK
theorem isClassK_id : IsClassK (id : ℝ → ℝ) := ODE.isClassK_id
theorem isClassK_mul_left {c : ℝ} (hc : 0 < c) : IsClassK (fun r ↦ c * r) :=
  ODE.isClassK_mul_left hc
theorem isClassK_pow {n : ℕ} (hn : n ≠ 0) : IsClassK (fun r : ℝ ↦ r ^ n) := ODE.isClassK_pow hn
namespace IsClassKInfty
variable {γ γ₁ γ₂ : ℝ → ℝ}
theorem to_ode (h : IsClassKInfty γ) : ODE.IsClassKInf γ := h
theorem isClassK (h : IsClassKInfty γ) : IsClassK γ := h.1
theorem tendsto_atTop (h : IsClassKInfty γ) : Tendsto γ atTop atTop := h.2
theorem comp (h₁ : IsClassKInfty γ₁) (h₂ : IsClassKInfty γ₂) : IsClassKInfty (γ₁ ∘ γ₂) :=
  ODE.IsClassKInf.comp h₁ h₂
theorem const_mul (h : IsClassKInfty γ) {c : ℝ} (hc : 0 < c) :
    IsClassKInfty (fun r ↦ c * γ r) := ODE.IsClassKInf.const_mul h hc
theorem add (h₁ : IsClassKInfty γ₁) (h₂ : IsClassKInfty γ₂) :
    IsClassKInfty (fun r ↦ γ₁ r + γ₂ r) := ODE.IsClassKInf.add h₁ h₂
/-- Class $\mathcal{K}_\infty$ is closed under pointwise maximum. -/
theorem max (h₁ : IsClassKInfty γ₁) (h₂ : IsClassKInfty γ₂) :
    IsClassKInfty (fun r ↦ Max.max (γ₁ r) (γ₂ r)) :=
  ⟨h₁.isClassK.max h₂.isClassK, Filter.tendsto_atTop.mpr fun b ↦ by
    filter_upwards [h₁.tendsto_atTop.eventually_ge_atTop b] with r hr
    exact hr.trans (le_max_left _ _)⟩
/-- Class $\mathcal{K}_\infty$ is closed under pointwise minimum. -/
theorem min (h₁ : IsClassKInfty γ₁) (h₂ : IsClassKInfty γ₂) :
    IsClassKInfty (fun r ↦ Min.min (γ₁ r) (γ₂ r)) :=
  ⟨h₁.isClassK.min h₂.isClassK, Filter.tendsto_atTop.mpr fun b ↦ by
    filter_upwards [h₁.tendsto_atTop.eventually_ge_atTop b,
      h₂.tendsto_atTop.eventually_ge_atTop b] with r h1 h2
    exact le_min h1 h2⟩
theorem apply_add_le (h : IsClassKInfty γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    γ (a + b) ≤ γ (2 * a) + γ (2 * b) := h.isClassK.apply_add_le ha hb
theorem apply_add_le_max (h : IsClassKInfty γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    γ (a + b) ≤ Max.max (γ (2 * a)) (γ (2 * b)) := h.isClassK.apply_add_le_max ha hb
/-- Surjectivity of a class-$\mathcal{K}_\infty$ function onto `[0, ∞)`. -/
theorem surjOn_Ici (h : IsClassKInfty γ) : SurjOn γ (Ici 0) (Ici 0) := by
  intro y hy
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (h.tendsto_atTop.eventually_ge_atTop y)
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc (le_max_right R₀ 0)
    (h.isClassK.continuousOn.mono Icc_subset_Ici_self)
    ⟨by simpa [h.isClassK.map_zero] using (show (0 : ℝ) ≤ y from hy),
      hR₀ (Max.max R₀ 0) (le_max_left R₀ 0)⟩
  exact ⟨x, hx.1, hgx⟩
end IsClassKInfty
theorem isClassKInfty_id : IsClassKInfty (id : ℝ → ℝ) := ODE.isClassKInf_id
theorem isClassKInfty_mul_left {c : ℝ} (hc : 0 < c) : IsClassKInfty (fun r ↦ c * r) :=
  ODE.isClassKInf_mul_left hc
theorem isClassKInfty_pow {n : ℕ} (hn : n ≠ 0) : IsClassKInfty (fun r : ℝ ↦ r ^ n) :=
  ODE.isClassKInf_pow hn
/-- Canonical supremum inverse of a class-$\mathcal{K}_\infty$ function on `[0, ∞)`, extended by
`0` on `(-∞, 0)`. -/
@[expose] noncomputable def classKInftyInv (γ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then sSup {x : ℝ | 0 ≤ x ∧ γ x ≤ y} else 0
theorem classKInftyInv_def (γ : ℝ → ℝ) (y : ℝ) :
    classKInftyInv γ y = if 0 ≤ y then sSup {x : ℝ | 0 ≤ x ∧ γ x ≤ y} else 0 := rfl
namespace IsClassKInfty
variable {γ γ₁ γ₂ : ℝ → ℝ}
theorem classKInftyInv_apply_self (h : IsClassKInfty γ) {x : ℝ} (hx : 0 ≤ x) :
    classKInftyInv γ (γ x) = x := by
  simp only [classKInftyInv_def, h.isClassK.nonneg hx, ↓reduceIte]
  exact IsGreatest.csSup_eq ⟨⟨hx, le_rfl⟩, fun _ ht ↦ h.isClassK.le_of_apply_le ht.1 hx ht.2⟩
theorem apply_classKInftyInv (h : IsClassKInfty γ) {y : ℝ} (hy : 0 ≤ y) :
    γ (classKInftyInv γ y) = y := by
  obtain ⟨x, hx, rfl⟩ := h.surjOn_Ici hy; rw [h.classKInftyInv_apply_self hx]
theorem classKInftyInv_zero (h : IsClassKInfty γ) : classKInftyInv γ 0 = 0 := by
  simpa only [h.isClassK.map_zero] using h.classKInftyInv_apply_self le_rfl
theorem classKInftyInv_nonneg (h : IsClassKInfty γ) (y : ℝ) : 0 ≤ classKInftyInv γ y := by
  by_cases hy : 0 ≤ y
  · obtain ⟨x, hx, rfl⟩ := h.surjOn_Ici hy; rwa [h.classKInftyInv_apply_self hx]
  · simp only [classKInftyInv_def, hy, ↓reduceIte, le_rfl]
theorem classKInftyInv_le_iff (h : IsClassKInfty γ) {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    classKInftyInv γ y ≤ x ↔ y ≤ γ x :=
  ⟨fun hle ↦ by simpa only [h.apply_classKInftyInv hy] using
      h.isClassK.monotoneOn (h.classKInftyInv_nonneg y) hx hle,
    fun hle ↦ h.isClassK.le_of_apply_le (h.classKInftyInv_nonneg y) hx
      (by rwa [h.apply_classKInftyInv hy])⟩
theorem le_classKInftyInv_iff (h : IsClassKInfty γ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ classKInftyInv γ y ↔ γ x ≤ y :=
  ⟨fun hle ↦ by simpa only [h.apply_classKInftyInv hy] using
      h.isClassK.monotoneOn hx (h.classKInftyInv_nonneg y) hle,
    fun hle ↦ h.isClassK.le_of_apply_le hx (h.classKInftyInv_nonneg y)
      (by rwa [h.apply_classKInftyInv hy])⟩
theorem isClassKInfty_inv (h : IsClassKInfty γ) : IsClassKInfty (classKInftyInv γ) := by
  refine ⟨⟨Metric.continuousOn_iff.mpr fun y₀ hy₀ ε hε ↦ ?_, h.classKInftyInv_zero,
    fun a ha b hb hab ↦ h.isClassK.lt_of_apply_lt (h.classKInftyInv_nonneg a)
      (h.classKInftyInv_nonneg b) (by rwa [h.apply_classKInftyInv ha,
        h.apply_classKInftyInv hb])⟩,
    Filter.tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨γ (Max.max B 0), fun y hy ↦
      (le_max_left B 0).trans ((h.le_classKInftyInv_iff (le_max_right B 0)
        ((h.isClassK.nonneg (le_max_right B 0)).trans hy)).mpr hy)⟩⟩
  set x₀ := classKInftyInv γ y₀
  have hx₀ : 0 ≤ x₀ := h.classKInftyInv_nonneg y₀
  have hx₀' : 0 ≤ x₀ + ε / 2 := by linarith
  have hγx₀ : γ x₀ = y₀ := h.apply_classKInftyInv hy₀
  have hδ₂_pos : 0 < γ (x₀ + ε / 2) - y₀ :=
    sub_pos.mpr (hγx₀ ▸ h.isClassK.strictMonoOn hx₀ hx₀' (by linarith))
  have hlo : ∃ δ₁ > 0, ∀ y ∈ Ici (0 : ℝ), y₀ - δ₁ < y → x₀ - ε < classKInftyInv γ y := by
    rcases eq_or_lt_of_le hx₀ with hx₀0 | hx₀_pos
    · exact ⟨1, zero_lt_one, fun y _ _ ↦ by linarith [h.classKInftyInv_nonneg y]⟩
    · set x_l := Max.max (x₀ - ε / 2) 0
      refine ⟨y₀ - γ x_l, sub_pos.mpr (hγx₀ ▸ h.isClassK.strictMonoOn (le_max_right _ _) hx₀
        (max_lt (by linarith) hx₀_pos)), fun y hy hylt ↦ ?_⟩
      have hlt := h.isClassK.lt_of_apply_lt (le_max_right _ _) (h.classKInftyInv_nonneg y)
        (by rw [h.apply_classKInftyInv hy]; linarith)
      linarith [le_max_left (x₀ - ε / 2) 0]
  obtain ⟨δ₁, hδ₁_pos, hlo_bound⟩ := hlo
  refine ⟨Min.min δ₁ (γ (x₀ + ε / 2) - y₀), lt_min hδ₁_pos hδ₂_pos, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hup := h.isClassK.lt_of_apply_lt (h.classKInftyInv_nonneg y) hx₀'
    (by rw [h.apply_classKInftyInv hy]; linarith [(lt_min_iff.mp hdist.2).2])
  exact ⟨by linarith [hlo_bound y hy (by linarith [(lt_min_iff.mp (neg_lt.mp hdist.1)).1])],
    by linarith⟩
/-- Inverse of a composition: `(γ₁ ∘ γ₂)⁻¹(y) = γ₂⁻¹(γ₁⁻¹(y))` on `[0, ∞)`. -/
theorem classKInftyInv_comp (h₁ : IsClassKInfty γ₁) (h₂ : IsClassKInfty γ₂) {y : ℝ} (hy : 0 ≤ y) :
    classKInftyInv (γ₁ ∘ γ₂) y = classKInftyInv γ₂ (classKInftyInv γ₁ y) := by
  have hval : (γ₁ ∘ γ₂) (classKInftyInv γ₂ (classKInftyInv γ₁ y)) = y := by
    simp only [Function.comp_apply, h₂.apply_classKInftyInv (h₁.classKInftyInv_nonneg y),
      h₁.apply_classKInftyInv hy]
  simpa only [hval] using
    (h₁.comp h₂).classKInftyInv_apply_self (h₂.classKInftyInv_nonneg (classKInftyInv γ₁ y))
end IsClassKInfty
namespace IsClassKL
variable {β β₁ β₂ : ℝ → ℝ → ℝ}
theorem to_ode (h : IsClassKL β) : ODE.IsClassKL β := h
theorem isClassK_left (h : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) : IsClassK (fun r ↦ β r t) :=
  h.1 t ht
theorem antitoneOn_right (h : IsClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (fun t ↦ β r t) (Ici 0) := (h.2 r hr).1
theorem tendsto_right (h : IsClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun t ↦ β r t) atTop (𝓝 0) := (h.2 r hr).2
theorem map_zero_left (h : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) : β 0 t = 0 :=
  (h.isClassK_left ht).map_zero
theorem nonneg (h : IsClassKL β) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : 0 ≤ β r t :=
  (h.isClassK_left ht).nonneg hr
theorem const_mul (h : IsClassKL β) {c : ℝ} (hc : 0 < c) : IsClassKL (fun r t ↦ c * β r t) :=
  ODE.IsClassKL.const_mul h hc
/-- Class $\mathcal{KL}$ is closed under pointwise addition. -/
theorem add (h₁ : IsClassKL β₁) (h₂ : IsClassKL β₂) :
    IsClassKL (fun r t ↦ β₁ r t + β₂ r t) :=
  ⟨fun _ ht ↦ (h₁.isClassK_left ht).add (h₂.isClassK_left ht),
    fun _ hr ↦ ⟨fun _ ht₁ _ ht₂ hle ↦
      add_le_add (h₁.antitoneOn_right hr ht₁ ht₂ hle) (h₂.antitoneOn_right hr ht₁ ht₂ hle),
      by simpa only [add_zero] using (h₁.tendsto_right hr).add (h₂.tendsto_right hr)⟩⟩
/-- Class $\mathcal{KL}$ is closed under pointwise maximum. -/
theorem max (h₁ : IsClassKL β₁) (h₂ : IsClassKL β₂) :
    IsClassKL (fun r t ↦ Max.max (β₁ r t) (β₂ r t)) :=
  ⟨fun _ ht ↦ (h₁.isClassK_left ht).max (h₂.isClassK_left ht),
    fun r hr ↦ ⟨fun _ ht₁ _ ht₂ hle ↦
      max_le_max (h₁.antitoneOn_right hr ht₁ ht₂ hle) (h₂.antitoneOn_right hr ht₁ ht₂ hle),
      by simpa only [max_self] using (h₁.tendsto_right hr).max (h₂.tendsto_right hr)⟩⟩
/-- Class $\mathcal{KL}$ is closed under pointwise minimum. -/
theorem min (h₁ : IsClassKL β₁) (h₂ : IsClassKL β₂) :
    IsClassKL (fun r t ↦ Min.min (β₁ r t) (β₂ r t)) :=
  ⟨fun _ ht ↦ (h₁.isClassK_left ht).min (h₂.isClassK_left ht),
    fun r hr ↦ ⟨fun _ ht₁ _ ht₂ hle ↦
      min_le_min (h₁.antitoneOn_right hr ht₁ ht₂ hle) (h₂.antitoneOn_right hr ht₁ ht₂ hle),
      by simpa only [min_self] using (h₁.tendsto_right hr).min (h₂.tendsto_right hr)⟩⟩
theorem comp_left (h : IsClassKL β) {γ : ℝ → ℝ} (hγ : IsClassK γ) :
    IsClassKL (fun r t ↦ β (γ r) t) := ODE.IsClassKL.comp_left h hγ
theorem comp_outer {γ : ℝ → ℝ} (hγ : IsClassK γ) (h : IsClassKL β) :
    IsClassKL (fun r t ↦ γ (β r t)) := ODE.IsClassKL.comp_outer hγ h
end IsClassKL
theorem isClassKL_mul_exp {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    IsClassKL (fun r t ↦ C * r * Real.exp (-c * t)) := ODE.isClassKL_mul_exp hC hc
end ComparisonClasses

/-! ## 2. Discrete-Time ISS from Dissipative and Geometric ISS-Lyapunov Functions -/
section DiscreteISSLyapunov
/-- Discrete-time controlled trajectory generated by `x_{k+1} = f x_k u_k` starting from `x₀`. -/
@[expose] def discreteStepTraj {E U : Type*} (f : E → U → E) (x₀ : E) (u : ℕ → U) : ℕ → E :=
  PaperLib.Dynamics.stateRollout (fun _ x w ↦ f x w) x₀ u
theorem discreteStepTraj_def {E U : Type*} (f : E → U → E) (x₀ : E) (u : ℕ → U) :
    discreteStepTraj f x₀ u = Nat.rec x₀ (fun k xk ↦ f xk (u k)) :=
  PaperLib.Dynamics.stateRollout_def (fun _ x w ↦ f x w) x₀ u
/-- Definitional agreement between `discreteStepTraj` and `PaperLib.Dynamics.stateRollout`. -/
theorem discreteStepTraj_eq_stateRollout {E U : Type*} (f : E → U → E) (x₀ : E) (u : ℕ → U) :
    discreteStepTraj f x₀ u = PaperLib.Dynamics.stateRollout (fun _ x w ↦ f x w) x₀ u := rfl
@[simp, grind =]
theorem discreteStepTraj_zero {E U : Type*} (f : E → U → E) (x₀ : E) (u : ℕ → U) :
    discreteStepTraj f x₀ u 0 = x₀ :=
  PaperLib.Dynamics.stateRollout_zero (fun _ x w ↦ f x w) x₀ u
@[simp, grind =]
theorem discreteStepTraj_succ {E U : Type*} (f : E → U → E) (x₀ : E) (u : ℕ → U) (k : ℕ) :
    discreteStepTraj f x₀ u (k + 1) = f (discreteStepTraj f x₀ u k) (u k) :=
  PaperLib.Dynamics.stateRollout_succ (fun _ x w ↦ f x w) x₀ u k
/-- Semigroup time-shift identity for `discreteStepTraj`. -/
theorem discreteStepTraj_add {E U : Type*} (f : E → U → E) (x₀ : E) (u : ℕ → U) (m n : ℕ) :
    discreteStepTraj f x₀ u (m + n) =
      discreteStepTraj f (discreteStepTraj f x₀ u m) (fun k ↦ u (m + k)) n :=
  PaperLib.Dynamics.stateRollout_add (fun _ x w ↦ f x w) x₀ u m n
/-- Finite-horizon prefix supremum norm `sup_{j < k} ‖u j‖` (defined to be `0` when `k = 0`). -/
@[expose] noncomputable def prefixSupNorm {U : Type*} [SeminormedAddCommGroup U]
    (u : ℕ → U) (k : ℕ) : ℝ :=
  if hk : k = 0 then 0
  else Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ fun j : Fin k ↦ ‖u j‖
theorem prefixSupNorm_def {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) (k : ℕ) :
    prefixSupNorm u k =
      if hk : k = 0 then 0
      else Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
        fun j : Fin k ↦ ‖u j‖ := rfl
@[simp, grind =]
theorem prefixSupNorm_zero {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) :
    prefixSupNorm u 0 = 0 := by simp [prefixSupNorm_def]
theorem prefixSupNorm_nonneg {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) (k : ℕ) :
    0 ≤ prefixSupNorm u k := by
  by_cases hk : k = 0
  · simp only [prefixSupNorm_def, hk, ↓reduceDIte, le_rfl]
  · simp only [prefixSupNorm_def, hk, ↓reduceDIte]
    exact (norm_nonneg (u 0)).trans
      (Finset.le_sup' (fun j : Fin k ↦ ‖u j‖) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hk⟩))
theorem norm_le_prefixSupNorm {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) {j k : ℕ}
    (hjk : j < k) : ‖u j‖ ≤ prefixSupNorm u k := by
  have hk : k ≠ 0 := by omega
  simp only [prefixSupNorm_def, hk, ↓reduceDIte]
  exact Finset.le_sup' (fun i : Fin k ↦ ‖u i‖) (Finset.mem_univ ⟨j, hjk⟩)
theorem prefixSupNorm_le_iff {U : Type*} [SeminormedAddCommGroup U] {u : ℕ → U} {k : ℕ} {B : ℝ}
    (hB : 0 ≤ B) : prefixSupNorm u k ≤ B ↔ ∀ j < k, ‖u j‖ ≤ B :=
  ⟨fun h _ hj ↦ (norm_le_prefixSupNorm u hj).trans h, fun hw ↦ by
    by_cases hk : k = 0
    · simp only [prefixSupNorm_def, hk, ↓reduceDIte]; exact hB
    · simp only [prefixSupNorm_def, hk, ↓reduceDIte]
      exact Finset.sup'_le _ _ fun j _ ↦ hw j.1 j.2⟩
theorem prefixSupNorm_mono {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) :
    Monotone (prefixSupNorm u) := fun _ _ h ↦
  (prefixSupNorm_le_iff (prefixSupNorm_nonneg u _)).mpr fun _ hj ↦
    norm_le_prefixSupNorm u (lt_of_lt_of_le hj h)
theorem prefixSupNorm_succ {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) (k : ℕ) :
    prefixSupNorm u (k + 1) = Max.max (prefixSupNorm u k) ‖u k‖ := by
  refine le_antisymm ?_ (max_le (prefixSupNorm_mono u (Nat.le_succ k))
    (norm_le_prefixSupNorm u (Nat.lt_succ_self k)))
  rw [prefixSupNorm_le_iff (le_max_of_le_left (prefixSupNorm_nonneg u k))]
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact (norm_le_prefixSupNorm u hlt).trans (le_max_left _ _)
  · exact le_max_right _ _
theorem prefixSupNorm_shift_le {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) (m k : ℕ) :
    prefixSupNorm (fun j ↦ u (m + j)) k ≤ prefixSupNorm u (m + k) :=
  (prefixSupNorm_le_iff (prefixSupNorm_nonneg u (m + k))).mpr fun _ hj ↦
    norm_le_prefixSupNorm u (by omega)
/-- Discrete-time Input-to-State Stability (ISS) for `x_{k+1} = f x_k u_k` in causal prefix-sup
form: `‖x_k‖ ≤ β ‖x₀‖ k + γ (prefixSupNorm u k)`. -/
@[expose] def IsDiscreteISS {E U : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup U]
    (f : E → U → E) : Prop :=
  ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassK γ ∧
    ∀ (x₀ : E) (u : ℕ → U) (k : ℕ),
      ‖discreteStepTraj f x₀ u k‖ ≤ β ‖x₀‖ k + γ (prefixSupNorm u k)
theorem isDiscreteISS_def {E U : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup U]
    (f : E → U → E) :
    IsDiscreteISS f = (∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassK γ ∧
      ∀ (x₀ : E) (u : ℕ → U) (k : ℕ),
        ‖discreteStepTraj f x₀ u k‖ ≤ β ‖x₀‖ k + γ (prefixSupNorm u k)) := rfl
@[simp, grind =]
theorem isDiscreteISS_iff {E U : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup U]
    {f : E → U → E} :
    IsDiscreteISS f ↔ ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassK γ ∧
      ∀ (x₀ : E) (u : ℕ → U) (k : ℕ),
        ‖discreteStepTraj f x₀ u k‖ ≤ β ‖x₀‖ k + γ (prefixSupNorm u k) := Iff.rfl
/-- Transport from causal prefix-sup `IsDiscreteISS` to bounded-input `Dynamics.HasDiscreteISS`
at the origin. -/
theorem IsDiscreteISS.toHasDiscreteISS {E U : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup U] {f : E → U → E} (hf : IsDiscreteISS f) :
    Dynamics.HasDiscreteISS f 0 := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := hf
  refine ⟨β, γ, hβ.to_ode, hγ.to_ode, fun x₀ u hbdd k ↦ ?_⟩
  have hsup_nn : 0 ≤ sSup (Set.range fun s ↦ ‖u s‖) :=
    (norm_nonneg (u 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hpre_le : prefixSupNorm u k ≤ sSup (Set.range fun s ↦ ‖u s‖) :=
    (prefixSupNorm_le_iff hsup_nn).mpr fun j _ ↦ le_csSup hbdd ⟨j, rfl⟩
  simpa only [sub_zero, ← discreteStepTraj_eq_stateRollout] using (hbound x₀ u k).trans
    (add_le_add le_rfl (hγ.monotoneOn (prefixSupNorm_nonneg u k) hsup_nn hpre_le))
/-- Dissipative discrete-time ISS-Lyapunov certificate `V : E → ℝ` for `f : E → U → E`. -/
@[expose] def IsDiscreteISSLyapunov {E U : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup U] (f : E → U → E) (V : E → ℝ) (α₁ α₂ α₃ σ : ℝ → ℝ) : Prop :=
  IsClassKInfty α₁ ∧ IsClassKInfty α₂ ∧ IsClassKInfty α₃ ∧ IsClassK σ ∧
    (∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
    (∀ (x : E) (u : U), V (f x u) - V x ≤ -α₃ ‖x‖ + σ ‖u‖)
theorem isDiscreteISSLyapunov_def {E U : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup U] (f : E → U → E) (V : E → ℝ) (α₁ α₂ α₃ σ : ℝ → ℝ) :
    IsDiscreteISSLyapunov f V α₁ α₂ α₃ σ =
      (IsClassKInfty α₁ ∧ IsClassKInfty α₂ ∧ IsClassKInfty α₃ ∧ IsClassK σ ∧
        (∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
        (∀ (x : E) (u : U), V (f x u) - V x ≤ -α₃ ‖x‖ + σ ‖u‖)) := rfl
@[simp, grind =]
theorem isDiscreteISSLyapunov_iff {E U : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup U] {f : E → U → E} {V : E → ℝ} {α₁ α₂ α₃ σ : ℝ → ℝ} :
    IsDiscreteISSLyapunov f V α₁ α₂ α₃ σ ↔
      IsClassKInfty α₁ ∧ IsClassKInfty α₂ ∧ IsClassKInfty α₃ ∧ IsClassK σ ∧
        (∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
        (∀ (x : E) (u : U), V (f x u) - V x ≤ -α₃ ‖x‖ + σ ‖u‖) := Iff.rfl
/-- Bidirectional equivalence between `IsDiscreteISSLyapunov` and
`Dynamics.IsDiscreteISSLyapunovAt` at the origin `0`. -/
theorem isDiscreteISSLyapunov_iff_at_zero {E U : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup U] {f : E → U → E} {V : E → ℝ} {α₁ α₂ α₃ σ : ℝ → ℝ} :
    IsDiscreteISSLyapunov f V α₁ α₂ α₃ σ ↔
      Dynamics.IsDiscreteISSLyapunovAt f 0 V α₁ α₂ α₃ σ := by
  simp only [isDiscreteISSLyapunov_iff, Dynamics.isDiscreteISSLyapunovAt_iff, sub_zero,
    isClassKInfty_iff_ode, isClassK_iff_ode]
/-- **Dissipative ISS-Lyapunov Sufficiency (Jiang--Wang 2001)**: every discrete-time system
admitting a dissipative ISS-Lyapunov function `(V, α₁, α₂, α₃, σ)` is `IsDiscreteISS`. -/
theorem discreteISSLyapunov_implies_iss {E U : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup U] {f : E → U → E} {V : E → ℝ} {α₁ α₂ α₃ σ : ℝ → ℝ}
    (hV : IsDiscreteISSLyapunov f V α₁ α₂ α₃ σ) : IsDiscreteISS f := by
  obtain ⟨β, γ, hβ, hγ, hiss⟩ := Dynamics.isDiscreteISS_of_isDiscreteISSLyapunov
    (isDiscreteISSLyapunov_iff_at_zero.mp hV)
  refine ⟨β, γ, hβ, hγ, fun x₀ u k ↦ ?_⟩
  let uTrunc : ℕ → U := fun j ↦ if j < k then u j else 0
  have htraj_eq : discreteStepTraj f x₀ u k =
      PaperLib.Dynamics.stateRollout (fun _ x w ↦ f x w) x₀ uTrunc k := by
    rw [discreteStepTraj_eq_stateRollout]
    exact PaperLib.Dynamics.stateRollout_congr (fun _ _ ↦ rfl) fun j hj ↦ by simp [uTrunc, hj]
  have hle_pre : ∀ j : ℕ, ‖uTrunc j‖ ≤ prefixSupNorm u k := fun j ↦ by
    by_cases hj : j < k
    · simpa only [uTrunc, hj, ↓reduceIte] using norm_le_prefixSupNorm u hj
    · simpa only [uTrunc, hj, ↓reduceIte, norm_zero] using prefixSupNorm_nonneg u k
  have hbdd : BddAbove (Set.range fun j ↦ ‖uTrunc j‖) :=
    ⟨prefixSupNorm u k, by rintro _ ⟨j, rfl⟩; exact hle_pre j⟩
  have hsup_le : sSup (Set.range fun j ↦ ‖uTrunc j‖) ≤ prefixSupNorm u k :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hle_pre j)
  have hsup_nn : 0 ≤ sSup (Set.range fun j ↦ ‖uTrunc j‖) :=
    (norm_nonneg (uTrunc 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hbound := hiss x₀ uTrunc hbdd k
  rw [sub_zero, sub_zero, ← htraj_eq] at hbound
  exact hbound.trans (add_le_add le_rfl (hγ.monotoneOn hsup_nn (prefixSupNorm_nonneg u k) hsup_le))
/-- **Geometric / Exponential Discrete ISS-Lyapunov Theorem**: if `V` satisfies
class-$\mathcal{K}_\infty$ sandwich bounds `α₁ ‖x‖ ≤ V x ≤ α₂ ‖x‖` and a geometric descent
inequality `V (f x u) ≤ ρ * V x + σ ‖u‖` with `0 ≤ ρ < 1` and `σ ∈ IsClassK`, then `f` satisfies
an explicit exponentially decaying ISS bound and `IsDiscreteISS f`. -/
theorem discreteISS_of_geometricLyapunov {E U : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup U] {f : E → U → E} {V : E → ℝ} {α₁ α₂ σ : ℝ → ℝ} {ρ : ℝ}
    (hα₁ : IsClassKInfty α₁) (hα₂ : IsClassKInfty α₂) (hσ : IsClassK σ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsand : ∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)
    (hstep : ∀ (x : E) (u : U), V (f x u) ≤ ρ * V x + σ ‖u‖) :
    IsDiscreteISS f ∧ IsDiscreteISSLyapunov f V α₁ α₂ (fun r ↦ (1 - ρ) * α₁ r) σ := by
  refine ⟨?_, ⟨hα₁, hα₂, hα₁.const_mul (sub_pos.mpr hρ1), hσ, hsand, fun x u ↦ by
    nlinarith [hstep x u, (hsand x).1]⟩⟩
  let c : ℝ := 1 - ρ
  have hc_pos : 0 < c := sub_pos.mpr hρ1
  let α₁_inv := classKInftyInv α₁
  have hα₁_inv := hα₁.isClassKInfty_inv
  have hβ_inner : IsClassKL (fun r t ↦ α₂ r * Real.exp (-c * t)) :=
    ⟨fun t _ ↦ by convert hα₂.isClassK.const_mul (Real.exp_pos (-c * t)) using 1; ext r; ring,
      fun r hr ↦ ⟨fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith)) (hα₂.isClassK.nonneg hr), by
        simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) tendsto_id)).const_mul (α₂ r)⟩⟩
  refine ⟨fun r t ↦ α₁_inv (2 * (α₂ r * Real.exp (-c * t))), fun r ↦ α₁_inv (2 * (σ r / c)),
    (hβ_inner.const_mul two_pos).comp_outer hα₁_inv.isClassK, by
      convert hα₁_inv.isClassK.comp ((hσ.const_mul (inv_pos.mpr hc_pos)).const_mul two_pos) using 1
      ext r; simp only [Function.comp_def, α₁_inv, div_eq_mul_inv]; ring_nf, fun x₀ u k ↦ ?_⟩
  let S := prefixSupNorm u k
  have hS_nn : 0 ≤ S := prefixSupNorm_nonneg u k
  have hV_step : ∀ j ≤ k, V (discreteStepTraj f x₀ u j) ≤
      ρ ^ j * V x₀ + ((1 - ρ ^ j) / c) * σ S := fun j hj ↦ by
    induction j with
    | zero => simp [c]
    | succ j ih =>
      have hj_lt : j < k := Nat.lt_of_succ_le hj
      have hVj := ih hj_lt.le
      have hσ_le := hσ.monotoneOn (norm_nonneg _) hS_nn (norm_le_prefixSupNorm u hj_lt)
      rw [discreteStepTraj_succ]
      calc V (f (discreteStepTraj f x₀ u j) (u j))
          ≤ ρ * V (discreteStepTraj f x₀ u j) + σ ‖u j‖ := hstep _ _
        _ ≤ ρ * (ρ ^ j * V x₀ + ((1 - ρ ^ j) / c) * σ S) + σ S := by nlinarith [hρ0, hσ_le]
        _ = ρ ^ (j + 1) * V x₀ + ((1 - ρ ^ (j + 1)) / c) * σ S := by
            rw [pow_succ']; field_simp [hc_pos.ne']; ring
  have hpow_exp : ρ ^ k ≤ Real.exp (-c * (k : ℝ)) :=
    (pow_le_pow_left₀ hρ0 (b := Real.exp (-c)) (by linarith [Real.add_one_le_exp (-c)]) k).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf)
  have hmul_exp : ρ ^ k * V x₀ ≤ α₂ ‖x₀‖ * Real.exp (-c * (k : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (hsand x₀).2 (pow_nonneg hρ0 k)).trans ?_
    rw [mul_comm (ρ ^ k)]; exact mul_le_mul_of_nonneg_left hpow_exp
      (hα₂.isClassK.nonneg (norm_nonneg x₀))
  have hmul_σ : ((1 - ρ ^ k) / c) * σ S ≤ σ S / c :=
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (b := 1) (by linarith [pow_nonneg hρ0 k]) hc_pos.le)
      (hσ.nonneg hS_nn)).trans_eq (by ring)
  have ha_nn : 0 ≤ α₂ ‖x₀‖ * Real.exp (-c * (k : ℝ)) :=
    mul_nonneg (hα₂.isClassK.nonneg (norm_nonneg x₀)) (Real.exp_pos _).le
  have hb_nn : 0 ≤ σ S / c := div_nonneg (hσ.nonneg hS_nn) hc_pos.le
  have hnorm_le := (hα₁.le_classKInftyInv_iff (norm_nonneg _) (add_nonneg ha_nn hb_nn)).mpr
    ((hsand (discreteStepTraj f x₀ u k)).1.trans (by linarith [hV_step k le_rfl]))
  rcases le_max_iff.mp (hnorm_le.trans (hα₁_inv.apply_add_le_max ha_nn hb_nn)) with hl | hr
  · exact hl.trans (le_add_of_nonneg_right (hα₁_inv.isClassK.nonneg (by linarith)))
  · exact hr.trans (le_add_of_nonneg_left (hα₁_inv.isClassK.nonneg (by linarith)))

end DiscreteISSLyapunov

/-! ## 3. Jiang--Teel--Praly Nonlinear Discrete-Time Small-Gain Theorem -/

section DiscreteSmallGain
private lemma coupled_swap_eq {E₁ E₂ U₁ U₂ : Type*}
    (f₁ : E₁ → E₂ → U₁ → E₁) (f₂ : E₂ → E₁ → U₂ → E₂)
    (x₁₀ : E₁) (x₂₀ : E₂) (u₁ : ℕ → U₁) (u₂ : ℕ → U₂) (k : ℕ) :
    discreteStepTraj (fun p q ↦ (f₂ p.1 p.2 q.1, f₁ p.2 p.1 q.2))
      (x₂₀, x₁₀) (fun j ↦ (u₂ j, u₁ j)) k =
      ((discreteStepTraj (fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2))
        (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j)) k).2,
       (discreteStepTraj (fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2))
        (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j)) k).1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [discreteStepTraj_succ, ih]
private lemma subseq_proj_fst {E₁ E₂ U₁ U₂ : Type*}
    (f₁ : E₁ → E₂ → U₁ → E₁) (f₂ : E₂ → E₁ → U₂ → E₂)
    (x₁₀ : E₁) (x₂₀ : E₂) (u₁ : ℕ → U₁) (u₂ : ℕ → U₂) (k : ℕ) :
    let F : E₁ × E₂ → U₁ × U₂ → E₁ × E₂ := fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2)
    let z := discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j))
    (z k).1 = discreteStepTraj (fun x p ↦ f₁ x p.1 p.2) x₁₀ (fun j ↦ ((z j).2, u₁ j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [discreteStepTraj_succ] at ih ⊢
    exact congrArg (fun x ↦ f₁ x _ _) ih
private noncomputable def intervalMaxNorm {E : Type*} [SeminormedAddCommGroup E]
    (z : ℕ → E) (a b : ℕ) : ℝ :=
  if h : a ≤ b then
    (Finset.Icc a b).sup' ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun j ↦ ‖z j‖
  else ‖z a‖
private lemma intervalMaxNorm_nonneg {E : Type*} [SeminormedAddCommGroup E]
    (z : ℕ → E) (a b : ℕ) : 0 ≤ intervalMaxNorm z a b := by
  by_cases hab : a ≤ b
  · simp only [intervalMaxNorm, hab, ↓reduceDIte]
    exact (norm_nonneg (z a)).trans
      (Finset.le_sup' (fun j ↦ ‖z j‖) (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
  · simp only [intervalMaxNorm, hab, ↓reduceDIte]; exact norm_nonneg _
private lemma norm_le_intervalMaxNorm {E : Type*} [SeminormedAddCommGroup E]
    (z : ℕ → E) {a j b : ℕ} (haj : a ≤ j) (hjb : j ≤ b) :
    ‖z j‖ ≤ intervalMaxNorm z a b := by
  have hab : a ≤ b := haj.trans hjb
  simp only [intervalMaxNorm, hab, ↓reduceDIte]
  exact Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_Icc.mpr ⟨haj, hjb⟩)
private lemma intervalMaxNorm_le_iff {E : Type*} [SeminormedAddCommGroup E]
    (z : ℕ → E) {a b : ℕ} (hab : a ≤ b) {B : ℝ} :
    intervalMaxNorm z a b ≤ B ↔ ∀ j, a ≤ j → j ≤ b → ‖z j‖ ≤ B := by
  simp only [intervalMaxNorm, hab, ↓reduceDIte]
  exact ⟨fun h j haj hjb ↦ (Finset.le_sup' (fun i ↦ ‖z i‖)
      (Finset.mem_Icc.mpr ⟨haj, hjb⟩)).trans h,
    fun h ↦ Finset.sup'_le _ _ fun j hj ↦ h j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2⟩
private lemma prefixSupNorm_shift_le_intervalMaxNorm {E : Type*} [SeminormedAddCommGroup E]
    (z : ℕ → E) {a k b : ℕ} (hk : a + k ≤ b) :
    prefixSupNorm (fun j ↦ z (a + j)) k ≤ intervalMaxNorm z a b :=
  (prefixSupNorm_le_iff (intervalMaxNorm_nonneg z a b)).mpr fun j hj ↦
    norm_le_intervalMaxNorm z (Nat.le_add_right a j) (by omega)
private lemma prefixSupNorm_le_intervalMaxNorm {E : Type*} [SeminormedAddCommGroup E]
    (z : ℕ → E) {k N : ℕ} (hk : k ≤ N) : prefixSupNorm z k ≤ intervalMaxNorm z 0 N :=
  (prefixSupNorm_le_iff (intervalMaxNorm_nonneg z 0 N)).mpr fun _ hj ↦
    norm_le_intervalMaxNorm z (Nat.zero_le _) (hj.le.trans hk)
private lemma monotoneOn_max2 {γ : ℝ → ℝ} (hγ : IsClassK γ) {x a b : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : x ≤ Max.max a b) :
    γ x ≤ Max.max (γ a) (γ b) :=
  (le_max_iff.mp hle).elim (fun h ↦ (hγ.monotoneOn hx ha h).trans (le_max_left _ _))
    (fun h ↦ (hγ.monotoneOn hx hb h).trans (le_max_right _ _))
private lemma monotoneOn_max3 {γ : ℝ → ℝ} (hγ : IsClassK γ) {x a b c : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hle : x ≤ Max.max a (Max.max b c)) :
    γ x ≤ Max.max (γ a) (Max.max (γ b) (γ c)) :=
  (le_max_iff.mp hle).elim (fun h ↦ (hγ.monotoneOn hx ha h).trans (le_max_left _ _))
    (fun h ↦ (monotoneOn_max2 hγ hx hb hc h).trans (le_max_right _ _))
private lemma max3_subst_mid {x a b c d e f : ℝ}
    (h1 : x ≤ Max.max a (Max.max b c)) (h2 : b ≤ Max.max d (Max.max e f)) :
    x ≤ Max.max (Max.max (Max.max a d) (Max.max c f)) e := by
  simp only [le_max_iff] at h1 h2 ⊢; grind
private lemma smallGain_fixedPoint_elim {γ₁₂ γ₂₁ : ℝ → ℝ}
    (hsg : ∀ s > 0, γ₁₂ (γ₂₁ s) < s) {x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hle : x ≤ Max.max C (γ₁₂ (γ₂₁ x))) : x ≤ C :=
  (le_max_iff.mp hle).elim id fun h2 ↦
    (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hC) (fun hp ↦ absurd (hsg x hp) (not_lt_of_ge h2))
private lemma intervalMaxNorm_coupled_fst_le {E₁ E₂ U₁ U₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂]
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₂ → E₁ → U₂ → E₂}
    {β₁ : ℝ → ℝ → ℝ} {γ₁₂ γ₁u : ℝ → ℝ}
    (hβ₁ : IsClassKL β₁) (hγ₁₂ : IsClassK γ₁₂) (hγ₁u : IsClassK γ₁u)
    (hiss₁ : ∀ (x₁₀ : E₁) (v₂ : ℕ → E₂) (v₁ : ℕ → U₁) (k : ℕ),
      ‖discreteStepTraj (fun x p ↦ f₁ x p.1 p.2) x₁₀ (fun j ↦ (v₂ j, v₁ j)) k‖ ≤
        Max.max (β₁ ‖x₁₀‖ k)
          (Max.max (γ₁₂ (prefixSupNorm v₂ k)) (γ₁u (prefixSupNorm v₁ k))))
    (x₁₀ : E₁) (x₂₀ : E₂) (u₁ : ℕ → U₁) (u₂ : ℕ → U₂) (N : ℕ) :
    let F : E₁ × E₂ → U₁ × U₂ → E₁ × E₂ := fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2)
    let z := discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j))
    let r₀ := Max.max ‖x₁₀‖ ‖x₂₀‖
    let Umax := Max.max (prefixSupNorm u₁ N) (prefixSupNorm u₂ N)
    intervalMaxNorm (fun k ↦ (z k).1) 0 N ≤
      Max.max (Max.max r₀ (β₁ r₀ 0))
        (Max.max (γ₁₂ (intervalMaxNorm (fun k ↦ (z k).2) 0 N)) (γ₁u Umax)) := by
  intro F z r₀ Umax
  have hr₀_nn : 0 ≤ r₀ := le_max_of_le_left (norm_nonneg x₁₀)
  have hU_nn : 0 ≤ Umax := le_max_of_le_left (prefixSupNorm_nonneg u₁ N)
  have hM₂_nn : 0 ≤ intervalMaxNorm (fun k ↦ (z k).2) 0 N := intervalMaxNorm_nonneg _ 0 N
  refine (intervalMaxNorm_le_iff _ (Nat.zero_le N)).mpr fun k _ hk ↦ ?_
  have h1 := hiss₁ x₁₀ (fun j ↦ (z j).2) u₁ k
  rw [← subseq_proj_fst f₁ f₂ x₁₀ x₂₀ u₁ u₂ k] at h1
  have hβ_le : β₁ ‖x₁₀‖ k ≤ Max.max r₀ (β₁ r₀ 0) :=
    ((hβ₁.antitoneOn_right (norm_nonneg x₁₀) le_rfl (Nat.cast_nonneg k) (Nat.cast_nonneg k)).trans
      ((hβ₁.isClassK_left le_rfl).monotoneOn (norm_nonneg x₁₀) hr₀_nn (le_max_left _ _))).trans
      (le_max_right _ _)
  have hγ₁₂_le := hγ₁₂.monotoneOn (prefixSupNorm_nonneg _ k) hM₂_nn
    (prefixSupNorm_le_intervalMaxNorm (fun k ↦ (z k).2) hk)
  have hγ₁u_le := hγ₁u.monotoneOn (prefixSupNorm_nonneg u₁ k) hU_nn
    ((prefixSupNorm_mono u₁ hk).trans (le_max_left _ _))
  exact h1.trans (max_le_max hβ_le (max_le_max hγ₁₂_le hγ₁u_le))
private lemma smallGain_finiteHorizon_bound {E₁ E₂ U₁ U₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂]
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₂ → E₁ → U₂ → E₂}
    {β₁ β₂ : ℝ → ℝ → ℝ} {γ₁₂ γ₁u γ₂₁ γ₂u : ℝ → ℝ}
    (hβ₁ : IsClassKL β₁) (hβ₂ : IsClassKL β₂)
    (hγ₁₂ : IsClassK γ₁₂) (hγ₁u : IsClassK γ₁u)
    (hγ₂₁ : IsClassK γ₂₁) (hγ₂u : IsClassK γ₂u)
    (hsg : ∀ s > 0, γ₁₂ (γ₂₁ s) < s)
    (hiss₁ : ∀ (x₁₀ : E₁) (v₂ : ℕ → E₂) (v₁ : ℕ → U₁) (k : ℕ),
      ‖discreteStepTraj (fun x p ↦ f₁ x p.1 p.2) x₁₀ (fun j ↦ (v₂ j, v₁ j)) k‖ ≤
        Max.max (β₁ ‖x₁₀‖ k)
          (Max.max (γ₁₂ (prefixSupNorm v₂ k)) (γ₁u (prefixSupNorm v₁ k))))
    (hiss₂ : ∀ (x₂₀ : E₂) (v₁ : ℕ → E₁) (v₂ : ℕ → U₂) (k : ℕ),
      ‖discreteStepTraj (fun x p ↦ f₂ x p.1 p.2) x₂₀ (fun j ↦ (v₁ j, v₂ j)) k‖ ≤
        Max.max (β₂ ‖x₂₀‖ k)
          (Max.max (γ₂₁ (prefixSupNorm v₁ k)) (γ₂u (prefixSupNorm v₂ k))))
    (x₁₀ : E₁) (x₂₀ : E₂) (u₁ : ℕ → U₁) (u₂ : ℕ → U₂) (N : ℕ) :
    let F : E₁ × E₂ → U₁ × U₂ → E₁ × E₂ := fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2)
    let z := discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j))
    let r₀ := Max.max ‖x₁₀‖ ‖x₂₀‖
    let Umax := Max.max (prefixSupNorm u₁ N) (prefixSupNorm u₂ N)
    let α₀ : ℝ → ℝ := fun r ↦
      let a := Max.max (Max.max r (β₁ r 0)) (γ₁₂ (Max.max r (β₂ r 0)))
      Max.max a (Max.max (Max.max r (β₂ r 0)) (γ₂₁ a))
    let γ₀ : ℝ → ℝ := fun s ↦
      let g := Max.max (γ₁u s) (γ₁₂ (γ₂u s))
      Max.max g (Max.max (γ₂u s) (γ₂₁ g))
    ∀ k ≤ N, Max.max ‖(z k).1‖ ‖(z k).2‖ ≤ Max.max (α₀ r₀) (γ₀ Umax) := by
  intro F z r₀ Umax α₀ γ₀
  let x₁ := fun k ↦ (z k).1
  let x₂ := fun k ↦ (z k).2
  let M₁ := intervalMaxNorm x₁ 0 N
  let M₂ := intervalMaxNorm x₂ 0 N
  have hM₁_nn : 0 ≤ M₁ := intervalMaxNorm_nonneg x₁ 0 N
  have hM₂_nn : 0 ≤ M₂ := intervalMaxNorm_nonneg x₂ 0 N
  have hr₀_nn : 0 ≤ r₀ := le_max_of_le_left (norm_nonneg x₁₀)
  have hU_nn : 0 ≤ Umax := le_max_of_le_left (prefixSupNorm_nonneg u₁ N)
  let B₁ : ℝ := Max.max r₀ (β₁ r₀ 0)
  let B₂ : ℝ := Max.max r₀ (β₂ r₀ 0)
  have hB₁_nn : 0 ≤ B₁ := le_max_of_le_left hr₀_nn
  have hB₂_nn : 0 ≤ B₂ := le_max_of_le_left hr₀_nn
  have hM₁_bd := intervalMaxNorm_coupled_fst_le (f₂ := f₂) hβ₁ hγ₁₂ hγ₁u hiss₁ x₁₀ x₂₀ u₁ u₂ N
  have hM₂_bd : M₂ ≤ Max.max B₂ (Max.max (γ₂₁ M₁) (γ₂u Umax)) := by
    have hsw := intervalMaxNorm_coupled_fst_le (f₂ := f₁) hβ₂ hγ₂₁ hγ₂u hiss₂ x₂₀ x₁₀ u₂ u₁ N
    dsimp only at hsw
    have hfst : (fun k ↦ (discreteStepTraj (fun p q ↦ (f₂ p.1 p.2 q.1, f₁ p.2 p.1 q.2))
        (x₂₀, x₁₀) (fun j ↦ (u₂ j, u₁ j)) k).1) = x₂ :=
      funext fun k ↦ congrArg Prod.fst (coupled_swap_eq f₁ f₂ x₁₀ x₂₀ u₁ u₂ k)
    have hsnd : (fun k ↦ (discreteStepTraj (fun p q ↦ (f₂ p.1 p.2 q.1, f₁ p.2 p.1 q.2))
        (x₂₀, x₁₀) (fun j ↦ (u₂ j, u₁ j)) k).2) = x₁ :=
      funext fun k ↦ congrArg Prod.snd (coupled_swap_eq f₁ f₂ x₁₀ x₂₀ u₁ u₂ k)
    rw [hfst, hsnd, max_comm ‖x₂₀‖ ‖x₁₀‖, max_comm (prefixSupNorm u₂ N) (prefixSupNorm u₁ N)] at hsw
    exact hsw
  let A₁ : ℝ := Max.max B₁ (γ₁₂ B₂)
  let G₁ : ℝ := Max.max (γ₁u Umax) (γ₁₂ (γ₂u Umax))
  have hC₁_nn : 0 ≤ Max.max A₁ G₁ := le_max_of_le_left (le_max_of_le_left hB₁_nn)
  have hγ₁₂_M₂ := monotoneOn_max3 hγ₁₂ hM₂_nn hB₂_nn (hγ₂₁.nonneg hM₁_nn) (hγ₂u.nonneg hU_nn) hM₂_bd
  have hM₁_le : M₁ ≤ Max.max A₁ G₁ :=
    smallGain_fixedPoint_elim hsg hM₁_nn hC₁_nn (max3_subst_mid hM₁_bd hγ₁₂_M₂)
  have hγ₂₁_M₁ := monotoneOn_max2 hγ₂₁ hM₁_nn (le_max_of_le_left hB₁_nn)
    (le_max_of_le_left (hγ₁u.nonneg hU_nn)) hM₁_le
  intro k hk
  have hx₁_bd : ‖x₁ k‖ ≤ Max.max (α₀ r₀) (γ₀ Umax) :=
    (norm_le_intervalMaxNorm x₁ (Nat.zero_le k) hk).trans
      (hM₁_le.trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
  have hx₂_bd : ‖x₂ k‖ ≤ Max.max (α₀ r₀) (γ₀ Umax) := by
    refine (norm_le_intervalMaxNorm x₂ (Nat.zero_le k) hk).trans
      (hM₂_bd.trans (max_le ?_ (max_le ?_ ?_)))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact hγ₂₁_M₁.trans (max_le
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  exact max_le hx₁_bd hx₂_bd
private lemma coupled_fst_shift_bound {E₁ E₂ U₁ U₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂]
    {f₁ : E₁ → E₂ → U₁ → E₁} {f₂ : E₂ → E₁ → U₂ → E₂}
    {β₁ : ℝ → ℝ → ℝ} {γ₁₂ γ₁u : ℝ → ℝ}
    (hγ₁₂ : IsClassK γ₁₂) (hγ₁u : IsClassK γ₁u)
    (hiss₁ : ∀ (x₁₀ : E₁) (v₂ : ℕ → E₂) (v₁ : ℕ → U₁) (k : ℕ),
      ‖discreteStepTraj (fun x p ↦ f₁ x p.1 p.2) x₁₀ (fun j ↦ (v₂ j, v₁ j)) k‖ ≤
        Max.max (β₁ ‖x₁₀‖ k)
          (Max.max (γ₁₂ (prefixSupNorm v₂ k)) (γ₁u (prefixSupNorm v₁ k))))
    (x₁₀ : E₁) (x₂₀ : E₂) (u₁ : ℕ → U₁) (u₂ : ℕ → U₂)
    {s d t : ℕ} (hsd : s + d ≤ t) :
    let F : E₁ × E₂ → U₁ × U₂ → E₁ × E₂ := fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2)
    let z := discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j))
    let U := Max.max (prefixSupNorm u₁ t) (prefixSupNorm u₂ t)
    ‖(z (s + d)).1‖ ≤ Max.max (β₁ ‖(z s).1‖ d)
      (Max.max (γ₁₂ (intervalMaxNorm (fun k ↦ (z k).2) s t)) (γ₁u U)) := by
  intro F z U
  have hU_nn : 0 ≤ U := le_max_of_le_left (prefixSupNorm_nonneg u₁ t)
  have hz_shift := discreteStepTraj_add F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j)) s d
  have hproj_s := subseq_proj_fst f₁ f₂ (z s).1 (z s).2
    (fun j ↦ u₁ (s + j)) (fun j ↦ u₂ (s + j)) d
  have hx₁_shift : (z (s + d)).1 =
      discreteStepTraj (fun x p ↦ f₁ x p.1 p.2) (z s).1
        (fun j ↦ ((z (s + j)).2, u₁ (s + j))) d := by
    rw [congrArg Prod.fst hz_shift, hproj_s]
    refine congrArg (fun (seq : ℕ → E₂ × U₁) ↦
      discreteStepTraj (fun x (p : E₂ × U₁) ↦ f₁ x p.1 p.2) (z s).1 seq d) ?_
    funext j
    have hz_j := discreteStepTraj_add F (x₁₀, x₂₀) (fun l ↦ (u₁ l, u₂ l)) s j
    exact Prod.ext (congrArg Prod.snd hz_j.symm) rfl
  rw [hx₁_shift]
  have hiss_s := hiss₁ (z s).1 (fun j ↦ (z (s + j)).2) (fun j ↦ u₁ (s + j)) d
  have hγ₁₂_le := hγ₁₂.monotoneOn (prefixSupNorm_nonneg _ d)
    (intervalMaxNorm_nonneg (fun k ↦ (z k).2) s t)
    (prefixSupNorm_shift_le_intervalMaxNorm (fun k ↦ (z k).2) hsd)
  have hγ₁u_le := hγ₁u.monotoneOn (prefixSupNorm_nonneg _ d) hU_nn
    ((prefixSupNorm_shift_le u₁ s d).trans ((prefixSupNorm_mono u₁ hsd).trans (le_max_left _ _)))
  exact hiss_s.trans (max_le_max le_rfl (max_le_max hγ₁₂_le hγ₁u_le))
private lemma smallGain_compact_gap {γ₁₂ γ₂₁ : ℝ → ℝ}
    (hγ₁₂ : IsClassK γ₁₂) (hγ₂₁ : IsClassK γ₂₁)
    (hsg : ∀ s > 0, γ₁₂ (γ₂₁ s) < s) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Icc a b, γ₁₂ (γ₂₁ s) ≤ s - δ := by
  let g : ℝ → ℝ := fun s ↦ s - γ₁₂ (γ₂₁ s)
  have hg_cont : ContinuousOn g (Icc a b) :=
    continuousOn_id.sub ((hγ₁₂.continuousOn.comp hγ₂₁.continuousOn
      fun _ hs ↦ hγ₂₁.nonneg hs).mono fun _ hs ↦ ha.le.trans hs.1)
  obtain ⟨sstar, hsstar, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hg_cont
  refine ⟨g sstar, sub_pos.mpr (hsg sstar (lt_of_lt_of_le ha hsstar.1)), fun s hs ↦ ?_⟩
  have hle : g sstar ≤ g s := hmin hs
  dsimp only [g] at hle ⊢
  linarith
/-- **Jiang--Teel--Praly Nonlinear Discrete-Time Small-Gain Theorem**:
for two interconnected discrete-time subsystems `x₁(k+1) = f₁ (x₁ k) (x₂ k) (u₁ k)` and
`x₂(k+1) = f₂ (x₂ k) (x₁ k) (u₂ k)` satisfying max-ISS with gains `(β₁, γ₁₂, γ₁u)` and
`(β₂, γ₂₁, γ₂u)` and nonlinear small-gain condition `∀ s > 0, γ₁₂ (γ₂₁ s) < s`, there exist
`β ∈ IsClassKL` and `γ ∈ IsClassK` such that every coupled trajectory satisfies
`max ‖x₁ k‖ ‖x₂ k‖ ≤ max (β (max ‖x₁ 0‖ ‖x₂ 0‖) k) (γ (max ‖u₁‖_{<k} ‖u₂‖_{<k}))`. -/
theorem discreteSmallGain_interconnection_iss {E₁ E₂ U₁ U₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂]
    (f₁ : E₁ → E₂ → U₁ → E₁) (f₂ : E₂ → E₁ → U₂ → E₂)
    {β₁ β₂ : ℝ → ℝ → ℝ} {γ₁₂ γ₁u γ₂₁ γ₂u : ℝ → ℝ}
    (hβ₁ : IsClassKL β₁) (hβ₂ : IsClassKL β₂)
    (hγ₁₂ : IsClassK γ₁₂) (hγ₁u : IsClassK γ₁u)
    (hγ₂₁ : IsClassK γ₂₁) (hγ₂u : IsClassK γ₂u)
    (hsg : ∀ s > 0, γ₁₂ (γ₂₁ s) < s)
    (hiss₁ : ∀ (x₁₀ : E₁) (v₂ : ℕ → E₂) (v₁ : ℕ → U₁) (k : ℕ),
      ‖discreteStepTraj (fun x p ↦ f₁ x p.1 p.2) x₁₀ (fun j ↦ (v₂ j, v₁ j)) k‖ ≤
        Max.max (β₁ ‖x₁₀‖ k)
          (Max.max (γ₁₂ (prefixSupNorm v₂ k)) (γ₁u (prefixSupNorm v₁ k))))
    (hiss₂ : ∀ (x₂₀ : E₂) (v₁ : ℕ → E₁) (v₂ : ℕ → U₂) (k : ℕ),
      ‖discreteStepTraj (fun x p ↦ f₂ x p.1 p.2) x₂₀ (fun j ↦ (v₁ j, v₂ j)) k‖ ≤
        Max.max (β₂ ‖x₂₀‖ k)
          (Max.max (γ₂₁ (prefixSupNorm v₁ k)) (γ₂u (prefixSupNorm v₂ k)))) :
    ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassK γ ∧
      ∀ (x₁₀ : E₁) (x₂₀ : E₂) (u₁ : ℕ → U₁) (u₂ : ℕ → U₂) (k : ℕ),
        let F : E₁ × E₂ → U₁ × U₂ → E₁ × E₂ := fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2)
        let z := discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j))
        Max.max ‖(z k).1‖ ‖(z k).2‖ ≤
          Max.max (β (Max.max ‖x₁₀‖ ‖x₂₀‖) k)
            (γ (Max.max (prefixSupNorm u₁ k) (prefixSupNorm u₂ k))) := by
  let F : E₁ × E₂ → U₁ × U₂ → E₁ × E₂ := fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2)
  let B₁f : ℝ → ℝ := fun r ↦ Max.max r (β₁ r 0)
  let B₂f : ℝ → ℝ := fun r ↦ Max.max r (β₂ r 0)
  have hB₁f : IsClassK B₁f := isClassK_id.max (hβ₁.isClassK_left le_rfl)
  have hB₂f : IsClassK B₂f := isClassK_id.max (hβ₂.isClassK_left le_rfl)
  let A₁f : ℝ → ℝ := fun r ↦ Max.max (B₁f r) (γ₁₂ (B₂f r))
  let α₀ : ℝ → ℝ := fun r ↦ Max.max (A₁f r) (Max.max (B₂f r) (γ₂₁ (A₁f r)))
  have hA₁f : IsClassK A₁f := hB₁f.max (hγ₁₂.comp hB₂f)
  have hα₀ : IsClassK α₀ := hA₁f.max (hB₂f.max (hγ₂₁.comp hA₁f))
  let G₁f : ℝ → ℝ := fun s ↦ Max.max (γ₁u s) (γ₁₂ (γ₂u s))
  let γ₀ : ℝ → ℝ := fun s ↦ Max.max (G₁f s) (Max.max (γ₂u s) (γ₂₁ (G₁f s)))
  let γ_in : ℝ → ℝ := fun s ↦ Max.max (γ₀ s) (Max.max (γ₂u s) (γ₂₁ (γ₀ s)))
  have hG₁f : IsClassK G₁f := hγ₁u.max (hγ₁₂.comp hγ₂u)
  have hγ₀ : IsClassK γ₀ := hG₁f.max (hγ₂u.max (hγ₂₁.comp hG₁f))
  have hγ_in : IsClassK γ_in := hγ₀.max (hγ₂u.max (hγ₂₁.comp hγ₀))
  let ψ : (E₁ × E₂) × (ℕ → U₁ × U₂) → ℕ → ℝ := fun p t ↦
    let z := discreteStepTraj F p.1 p.2
    Max.max
      (Max.max ‖(z t).1‖ ‖(z t).2‖ -
        γ_in (Max.max (prefixSupNorm (fun j ↦ (p.2 j).1) t)
          (prefixSupNorm (fun j ↦ (p.2 j).2) t))) 0
  let r₀_fn : (E₁ × E₂) × (ℕ → U₁ × U₂) → ℝ := fun p ↦ Max.max ‖p.1.1‖ ‖p.1.2‖
  have hr₀_nn : ∀ p, 0 ≤ r₀_fn p := fun p ↦ le_max_of_le_left (norm_nonneg p.1.1)
  have hψ_nn : ∀ p t, 0 ≤ ψ p t := fun _ _ ↦ le_max_right _ _
  have hstab_raw : ∀ (x₁₀ : E₁) (x₂₀ : E₂) (u₁ : ℕ → U₁) (u₂ : ℕ → U₂) (N k : ℕ), k ≤ N →
      let z := discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j))
      Max.max ‖(z k).1‖ ‖(z k).2‖ ≤
        Max.max (α₀ (Max.max ‖x₁₀‖ ‖x₂₀‖))
          (γ₀ (Max.max (prefixSupNorm u₁ N) (prefixSupNorm u₂ N))) :=
    fun x₁₀ x₂₀ u₁ u₂ N k hk ↦ smallGain_finiteHorizon_bound hβ₁ hβ₂ hγ₁₂ hγ₁u hγ₂₁ hγ₂u
      hsg hiss₁ hiss₂ x₁₀ x₂₀ u₁ u₂ N k hk
  have hψ_stab : ∀ p t, ψ p t ≤ α₀ (r₀_fn p) := fun ⟨⟨x₁₀, x₂₀⟩, u⟩ t ↦ by
    let u₁ : ℕ → U₁ := fun j ↦ (u j).1
    let u₂ : ℕ → U₂ := fun j ↦ (u j).2
    have hu_eq : u = fun j ↦ (u₁ j, u₂ j) := funext fun j ↦ Prod.eta (u j)
    have hbd := hstab_raw x₁₀ x₂₀ u₁ u₂ t t le_rfl
    rw [← hu_eq] at hbd
    have hγ_le : γ₀ (Max.max (prefixSupNorm u₁ t) (prefixSupNorm u₂ t)) ≤
        γ_in (Max.max (prefixSupNorm u₁ t) (prefixSupNorm u₂ t)) := le_max_left _ _
    have hγ_nn : 0 ≤ γ_in (Max.max (prefixSupNorm u₁ t) (prefixSupNorm u₂ t)) :=
      hγ_in.nonneg (le_max_of_le_left (prefixSupNorm_nonneg u₁ t))
    have hα_nn : 0 ≤ α₀ (Max.max ‖x₁₀‖ ‖x₂₀‖) := hα₀.nonneg (hr₀_nn ⟨⟨x₁₀, x₂₀⟩, u⟩)
    refine max_le ?_ hα_nn
    change Max.max ‖(discreteStepTraj F (x₁₀, x₂₀) u t).1‖
        ‖(discreteStepTraj F (x₁₀, x₂₀) u t).2‖ -
      γ_in (Max.max (prefixSupNorm u₁ t) (prefixSupNorm u₂ t)) ≤ α₀ (Max.max ‖x₁₀‖ ‖x₂₀‖)
    rcases le_max_iff.mp hbd with h1 | h2 <;> linarith
  have hψ_decay : ∀ R ε : ℝ, 0 < R → 0 < ε →
      ∃ T : ℕ, ∀ p, r₀_fn p ≤ R → ∀ t ≥ T, ψ p t ≤ ε := by
    intro R ε hR hε
    let R_max := α₀ R
    have hR_max_nn : 0 ≤ R_max := hα₀.nonneg hR.le
    let ε₁ := ε / 2
    have hε₁_pos : 0 < ε₁ := half_pos hε
    obtain ⟨δ₂_pre, hδ₂_pre, hγ₂₁_ε₁⟩ := hγ₂₁.to_ode.exists_pos_forall_lt hε₁_pos
    let ε_low := Min.min ε₁ (δ₂_pre / 2)
    have hε_low_pos : 0 < ε_low := lt_min hε₁_pos (half_pos hδ₂_pre)
    obtain ⟨δ, hδ_pos, hgap⟩ := smallGain_compact_gap hγ₁₂ hγ₂₁ hsg hε_low_pos (le_max_right _ _)
    let step_gap := δ / 2
    have hstep_gap_pos : 0 < step_gap := half_pos hδ_pos
    obtain ⟨δ₁₂, hδ₁₂_pos, hγ₁₂_small⟩ := hγ₁₂.to_ode.exists_pos_forall_lt
      (lt_min hε_low_pos hstep_gap_pos)
    let ε₀ := Min.min ε_low (δ₁₂ / 2)
    have hε₀_pos : 0 < ε₀ := lt_min hε_low_pos (half_pos hδ₁₂_pos)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (((hβ₁.tendsto_right hR_max_nn).comp
      tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hε₀_pos))
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (((hβ₂.tendsto_right hR_max_nn).comp
      tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hε₀_pos))
    let T₀ := Max.max T₁ T₂
    have hβ₁_T₀ : ∀ r, 0 ≤ r → r ≤ R_max → β₁ r T₀ ≤ ε₀ := fun r hr0 hrR ↦
      ((hβ₁.isClassK_left (Nat.cast_nonneg T₀)).monotoneOn hr0 hR_max_nn hrR).trans
        (hT₁ T₀ (le_max_left T₁ T₂))
    have hβ₂_T₀ : ∀ r, 0 ≤ r → r ≤ R_max → β₂ r T₀ ≤ ε₀ := fun r hr0 hrR ↦
      ((hβ₂.isClassK_left (Nat.cast_nonneg T₀)).monotoneOn hr0 hR_max_nn hrR).trans
        (hT₂ T₀ (le_max_right T₁ T₂))
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (R_max / step_gap)
    have hm : R_max ≤ (m : ℝ) * step_gap := ((div_lt_iff₀ hstep_gap_pos).mp hm_gt).le
    refine ⟨m * (2 * T₀) + T₀, fun ⟨⟨x₁₀, x₂₀⟩, u⟩ hr₀ t ht ↦ ?_⟩
    let u₁ : ℕ → U₁ := fun j ↦ (u j).1
    let u₂ : ℕ → U₂ := fun j ↦ (u j).2
    have hu_eq : u = fun j ↦ (u₁ j, u₂ j) := funext fun j ↦ Prod.eta (u j)
    let z := discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j))
    let x₁ := fun k ↦ (z k).1
    let x₂ := fun k ↦ (z k).2
    let U := Max.max (prefixSupNorm u₁ t) (prefixSupNorm u₂ t)
    have hU_nn : 0 ≤ U := le_max_of_le_left (prefixSupNorm_nonneg u₁ t)
    let G₀ := γ₀ U
    let G_u := γ_in U
    have hG_u_nn : 0 ≤ G_u := hγ_in.nonneg hU_nn
    have hG₀_le_Gu : G₀ ≤ G_u := le_max_left _ _
    have hγ₂u_le_Gu : γ₂u U ≤ G_u := le_trans (le_max_left _ _) (le_max_right _ _)
    have hγ₂₁_G₀_le_Gu : γ₂₁ G₀ ≤ G_u := le_trans (le_max_right _ _) (le_max_right _ _)
    have hγ₁u_le_G₀ : γ₁u U ≤ G₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hγ₁₂u_le_G₀ : γ₁₂ (γ₂u U) ≤ G₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    have hcap : ∀ k ≤ t, Max.max ‖x₁ k‖ ‖x₂ k‖ ≤ Max.max R_max G₀ := fun k hk ↦
      (hstab_raw x₁₀ x₂₀ u₁ u₂ t k hk).trans
        (max_le_max (hα₀.monotoneOn (hr₀_nn ⟨⟨x₁₀, x₂₀⟩, u⟩) hR.le hr₀) le_rfl)
    rcases lt_or_ge R_max G₀ with hR_lt_G | hG_le_R
    · have hzt := hcap t le_rfl
      rw [max_eq_right hR_lt_G.le] at hzt
      have hzt' : Max.max ‖(discreteStepTraj F (x₁₀, x₂₀) u t).1‖
          ‖(discreteStepTraj F (x₁₀, x₂₀) u t).2‖ ≤ G₀ := by simpa [z, x₁, x₂, hu_eq] using hzt
      refine max_le ?_ hε.le
      change Max.max ‖(discreteStepTraj F (x₁₀, x₂₀) u t).1‖
          ‖(discreteStepTraj F (x₁₀, x₂₀) u t).2‖ - G_u ≤ ε
      linarith [hzt'.trans hG₀_le_Gu]
    · have hcap_R : ∀ k ≤ t, Max.max ‖x₁ k‖ ‖x₂ k‖ ≤ R_max := fun k hk ↦ by
        have h1 := hcap k hk; rwa [max_eq_left hG_le_R] at h1
      have hshift₁ : ∀ (s d : ℕ), s + d ≤ t → ‖x₁ (s + d)‖ ≤ Max.max (β₁ ‖x₁ s‖ d)
            (Max.max (γ₁₂ (intervalMaxNorm x₂ s t)) (γ₁u U)) := fun s d hsd ↦
        coupled_fst_shift_bound hγ₁₂ hγ₁u hiss₁ x₁₀ x₂₀ u₁ u₂ hsd
      have hshift₂ : ∀ (s d : ℕ), s + d ≤ t → ‖x₂ (s + d)‖ ≤ Max.max (β₂ ‖x₂ s‖ d)
            (Max.max (γ₂₁ (intervalMaxNorm x₁ s t)) (γ₂u U)) := fun s d hsd ↦ by
        have hsw := coupled_fst_shift_bound (f₁ := f₂) (f₂ := f₁) hγ₂₁ hγ₂u hiss₂
          x₂₀ x₁₀ u₂ u₁ hsd
        have hfst : ∀ k, (discreteStepTraj (fun p q ↦ (f₂ p.1 p.2 q.1, f₁ p.2 p.1 q.2))
            (x₂₀, x₁₀) (fun j ↦ (u₂ j, u₁ j)) k).1 = x₂ k :=
          fun k ↦ congrArg Prod.fst (coupled_swap_eq f₁ f₂ x₁₀ x₂₀ u₁ u₂ k)
        have hsnd : (fun k ↦ (discreteStepTraj (fun p q ↦ (f₂ p.1 p.2 q.1, f₁ p.2 p.1 q.2))
            (x₂₀, x₁₀) (fun j ↦ (u₂ j, u₁ j)) k).2) = x₁ :=
          funext fun k ↦ congrArg Prod.snd (coupled_swap_eq f₁ f₂ x₁₀ x₂₀ u₁ u₂ k)
        simpa only [hfst, hsnd, max_comm (prefixSupNorm u₂ t) (prefixSupNorm u₁ t)] using hsw
      have htail₁ : ∀ s ≤ t, s + 2 * T₀ ≤ t → intervalMaxNorm x₁ (s + 2 * T₀) t ≤
            Max.max (Max.max ε_low G₀) (intervalMaxNorm x₁ s t - step_gap) := by
        intro s hst hs2T
        have hsT : s + T₀ ≤ t := by omega
        have hI₂_bd : intervalMaxNorm x₂ (s + T₀) t ≤
            Max.max ε₀ (Max.max (γ₂₁ (intervalMaxNorm x₁ s t)) (γ₂u U)) := by
          refine (intervalMaxNorm_le_iff x₂ hsT).mpr fun j hj1 _ ↦ ?_
          have h2_j := hshift₂ s (j - s) (by omega)
          rw [Nat.add_sub_of_le (by omega : s ≤ j)] at h2_j
          have hβ₂_bd : β₂ ‖x₂ s‖ ((j - s : ℕ) : ℝ) ≤ ε₀ :=
            (hβ₂.antitoneOn_right (norm_nonneg (x₂ s)) (Nat.cast_nonneg T₀)
              (Nat.cast_nonneg (j - s)) (Nat.cast_le.mpr (by omega : T₀ ≤ j - s))).trans
              (hβ₂_T₀ ‖x₂ s‖ (norm_nonneg _) ((le_max_right _ _).trans (hcap_R s hst)))
          exact h2_j.trans (max_le_max hβ₂_bd le_rfl)
        have hI₁_bd : intervalMaxNorm x₁ (s + 2 * T₀) t ≤
            Max.max ε₀ (Max.max (γ₁₂ (intervalMaxNorm x₂ (s + T₀) t)) (γ₁u U)) := by
          refine (intervalMaxNorm_le_iff x₁ hs2T).mpr fun j hj1 _ ↦ ?_
          have h1_j := hshift₁ (s + T₀) (j - (s + T₀)) (by omega)
          rw [Nat.add_sub_of_le (by omega : s + T₀ ≤ j)] at h1_j
          have hβ₁_bd : β₁ ‖x₁ (s + T₀)‖ ((j - (s + T₀) : ℕ) : ℝ) ≤ ε₀ :=
            (hβ₁.antitoneOn_right (norm_nonneg _) (Nat.cast_nonneg T₀)
              (Nat.cast_nonneg (j - (s + T₀))) (Nat.cast_le.mpr (by omega))).trans
              (hβ₁_T₀ _ (norm_nonneg _) ((le_max_left _ _).trans (hcap_R (s + T₀) hsT)))
          exact h1_j.trans (max_le_max hβ₁_bd le_rfl)
        have hI₁_nn : 0 ≤ intervalMaxNorm x₁ s t := intervalMaxNorm_nonneg x₁ s t
        have hγ₁₂_I₂ := monotoneOn_max3 hγ₁₂ (intervalMaxNorm_nonneg x₂ (s + T₀) t) hε₀_pos.le
          (hγ₂₁.nonneg hI₁_nn) (hγ₂u.nonneg hU_nn) hI₂_bd
        have hγ₁₂_ε₀_lt : γ₁₂ ε₀ < Min.min ε_low step_gap :=
          hγ₁₂_small ε₀ ⟨hε₀_pos.le, (min_le_right _ _).trans_lt (half_lt_self hδ₁₂_pos)⟩
        have hI₁_step : intervalMaxNorm x₁ (s + 2 * T₀) t ≤
            Max.max (Max.max ε_low G₀) (γ₁₂ (γ₂₁ (intervalMaxNorm x₁ s t))) := by
          refine (max3_subst_mid hI₁_bd hγ₁₂_I₂).trans (max_le_max (max_le (max_le
            ((min_le_left _ _).trans (le_max_left _ _))
            ((hγ₁₂_ε₀_lt.le.trans (min_le_left _ _)).trans (le_max_left _ _)))
            (max_le (hγ₁u_le_G₀.trans (le_max_right _ _))
              (hγ₁₂u_le_G₀.trans (le_max_right _ _)))) le_rfl)
        rcases le_max_iff.mp hI₁_step with hlow | hcomp
        · exact hlow.trans (le_max_left _ _)
        · rcases le_or_gt (intervalMaxNorm x₁ s t) ε_low with hs_le_ε | hs_gt_ε
          · have hγ₁₂_le : γ₁₂ (γ₂₁ (intervalMaxNorm x₁ s t)) ≤ γ₁₂ (γ₂₁ ε_low) :=
              hγ₁₂.monotoneOn (hγ₂₁.nonneg hI₁_nn) (hγ₂₁.nonneg hε_low_pos.le)
                (hγ₂₁.monotoneOn hI₁_nn hε_low_pos.le hs_le_ε)
            exact (hcomp.trans (hγ₁₂_le.trans (hsg ε_low hε_low_pos).le)).trans
              (le_trans (le_max_left _ _) (le_max_left _ _))
          · have hs_le_Rmax : intervalMaxNorm x₁ s t ≤ R_max :=
              (intervalMaxNorm_le_iff x₁ hst).mpr fun _ _ hj2 ↦
                (le_max_left _ _).trans (hcap_R _ hj2)
            have hgap_s := hgap (intervalMaxNorm x₁ s t)
              ⟨hs_gt_ε.le, hs_le_Rmax.trans (le_max_left _ _)⟩
            exact (hcomp.trans (by dsimp [step_gap] at *; linarith)).trans (le_max_right _ _)
      have hchain : ∀ k : ℕ, k * (2 * T₀) ≤ t →
          intervalMaxNorm x₁ (k * (2 * T₀)) t ≤
            Max.max (Max.max ε_low G₀) (R_max - (k : ℝ) * step_gap) := fun k ↦ by
        induction k with
        | zero =>
          intro _
          have h0 : intervalMaxNorm x₁ 0 t ≤ R_max :=
            (intervalMaxNorm_le_iff x₁ (Nat.zero_le t)).mpr fun j _ hj2 ↦
              (le_max_left ‖x₁ j‖ ‖x₂ j‖).trans (hcap_R j hj2)
          simp only [Nat.cast_zero, zero_mul, sub_zero]
          exact h0.trans (le_max_right _ _)
        | succ k ih =>
          intro hk_le
          have hk_prev : k * (2 * T₀) ≤ t := by nlinarith
          have hk_step_eq : (k + 1) * (2 * T₀) = k * (2 * T₀) + 2 * T₀ := by ring
          rw [hk_step_eq]
          rcases le_max_iff.mp (htail₁ (k * (2 * T₀)) hk_prev (hk_step_eq ▸ hk_le)) with h1 | h2
          · exact h1.trans (le_max_left _ _)
          · rcases le_max_iff.mp (ih hk_prev) with hih1 | hih2
            · refine le_trans ?_ (le_max_left _ _); linarith [hstep_gap_pos]
            · refine le_trans ?_ (le_max_right _ _); push_cast; linarith
      have hm_le_t : m * (2 * T₀) ≤ t := by omega
      have hx₁_tail : intervalMaxNorm x₁ (m * (2 * T₀)) t ≤ Max.max ε_low G₀ := by
        rcases le_max_iff.mp (hchain m hm_le_t) with h1 | h2
        · exact h1
        · exact (h2.trans (by linarith)).trans (le_max_of_le_left hε_low_pos.le)
      have hx₁_t : ‖x₁ t‖ ≤ Max.max ε_low G₀ :=
        (norm_le_intervalMaxNorm x₁ hm_le_t le_rfl).trans hx₁_tail
      have hx₂_t_raw := hshift₂ (m * (2 * T₀)) (t - m * (2 * T₀)) (by omega)
      rw [Nat.add_sub_of_le hm_le_t] at hx₂_t_raw
      have hβ₂_t : β₂ ‖x₂ (m * (2 * T₀))‖ ((t - m * (2 * T₀) : ℕ) : ℝ) ≤ ε₀ :=
        (hβ₂.antitoneOn_right (norm_nonneg _) (Nat.cast_nonneg T₀)
          (Nat.cast_nonneg (t - m * (2 * T₀))) (Nat.cast_le.mpr (by omega))).trans
          (hβ₂_T₀ _ (norm_nonneg _) ((le_max_right _ _).trans (hcap_R (m * (2 * T₀)) hm_le_t)))
      have hγ₂₁_t : γ₂₁ (intervalMaxNorm x₁ (m * (2 * T₀)) t) ≤ Max.max ε₁ G_u := by
        have hm' := hγ₂₁.monotoneOn (intervalMaxNorm_nonneg x₁ _ _)
          (le_max_of_le_left hε_low_pos.le) hx₁_tail
        rcases le_total ε_low G₀ with hεG | hεG
        · rw [max_eq_right hεG] at hm'; exact (hm'.trans hγ₂₁_G₀_le_Gu).trans (le_max_right _ _)
        · rw [max_eq_left hεG] at hm'
          have hγ_ε := hγ₂₁_ε₁ ε_low
            ⟨hε_low_pos.le, (min_le_right _ _).trans_lt (half_lt_self hδ₂_pre)⟩
          exact (hm'.trans hγ_ε.le).trans (le_max_left _ _)
      have hε₁_le : ε₁ ≤ ε := by dsimp [ε₁]; linarith
      have hε_low_le : ε_low ≤ Max.max ε G_u :=
        ((min_le_left _ _).trans hε₁_le).trans (le_max_left ε G_u)
      have hx₁_final : ‖x₁ t‖ ≤ Max.max ε G_u :=
        hx₁_t.trans (max_le hε_low_le (hG₀_le_Gu.trans (le_max_right ε G_u)))
      have hx₂_final : ‖x₂ t‖ ≤ Max.max ε G_u :=
        hx₂_t_raw.trans (max_le ((hβ₂_t.trans (min_le_left _ _)).trans hε_low_le)
          (max_le (hγ₂₁_t.trans (max_le (hε₁_le.trans (le_max_left ε G_u)) (le_max_right ε G_u)))
            (hγ₂u_le_Gu.trans (le_max_right ε G_u))))
      have hmax_zt : Max.max ‖x₁ t‖ ‖x₂ t‖ ≤ G_u + ε :=
        (max_le hx₁_final hx₂_final).trans (max_le (by linarith) (by linarith [hG_u_nn]))
      refine max_le ?_ hε.le
      change Max.max ‖(discreteStepTraj F (x₁₀, x₂₀) u t).1‖
          ‖(discreteStepTraj F (x₁₀, x₂₀) u t).2‖ - G_u ≤ ε
      have hzt_eq : Max.max ‖(discreteStepTraj F (x₁₀, x₂₀) u t).1‖
          ‖(discreteStepTraj F (x₁₀, x₂₀) u t).2‖ = Max.max ‖x₁ t‖ ‖x₂ t‖ := by
        simp [z, x₁, x₂, hu_eq]
      rw [hzt_eq]; linarith
  obtain ⟨β_raw, hβ_raw, hβ_bound⟩ := Dynamics.exists_isClassKL_of_uniform_decay hα₀ hr₀_nn
    hψ_nn hψ_stab hψ_decay
  refine ⟨fun r t ↦ 2 * β_raw r t, fun s ↦ 2 * γ_in s, hβ_raw.const_mul two_pos,
    hγ_in.const_mul two_pos, fun x₁₀ x₂₀ u₁ u₂ k ↦ ?_⟩
  have h1 := hβ_bound ⟨(x₁₀, x₂₀), fun j ↦ (u₁ j, u₂ j)⟩ k
  let M := Max.max ‖(discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j)) k).1‖
      ‖(discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j)) k).2‖
  let G := γ_in (Max.max (prefixSupNorm u₁ k) (prefixSupNorm u₂ k))
  let B := β_raw (Max.max ‖x₁₀‖ ‖x₂₀‖) k
  have hM_le : M ≤ B + G := by have h1' : M - G ≤ B := (le_max_left (M - G) 0).trans h1; linarith
  rcases le_total B G with hBG | hGB
  · refine le_trans ?_ (le_max_right _ _); change M ≤ 2 * G; linarith
  · refine le_trans ?_ (le_max_left _ _); change M ≤ 2 * B; linarith
/-- Sum-form corollary of `discreteSmallGain_interconnection_iss`. -/
theorem discreteSmallGain_interconnection_iss_add {E₁ E₂ U₁ U₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂]
    (f₁ : E₁ → E₂ → U₁ → E₁) (f₂ : E₂ → E₁ → U₂ → E₂)
    {β₁ β₂ : ℝ → ℝ → ℝ} {γ₁₂ γ₁u γ₂₁ γ₂u : ℝ → ℝ}
    (hβ₁ : IsClassKL β₁) (hβ₂ : IsClassKL β₂)
    (hγ₁₂ : IsClassK γ₁₂) (hγ₁u : IsClassK γ₁u)
    (hγ₂₁ : IsClassK γ₂₁) (hγ₂u : IsClassK γ₂u)
    (hsg : ∀ s > 0, γ₁₂ (γ₂₁ s) < s)
    (hiss₁ : ∀ (x₁₀ : E₁) (v₂ : ℕ → E₂) (v₁ : ℕ → U₁) (k : ℕ),
      ‖discreteStepTraj (fun x p ↦ f₁ x p.1 p.2) x₁₀ (fun j ↦ (v₂ j, v₁ j)) k‖ ≤
        Max.max (β₁ ‖x₁₀‖ k)
          (Max.max (γ₁₂ (prefixSupNorm v₂ k)) (γ₁u (prefixSupNorm v₁ k))))
    (hiss₂ : ∀ (x₂₀ : E₂) (v₁ : ℕ → E₁) (v₂ : ℕ → U₂) (k : ℕ),
      ‖discreteStepTraj (fun x p ↦ f₂ x p.1 p.2) x₂₀ (fun j ↦ (v₁ j, v₂ j)) k‖ ≤
        Max.max (β₂ ‖x₂₀‖ k)
          (Max.max (γ₂₁ (prefixSupNorm v₁ k)) (γ₂u (prefixSupNorm v₂ k)))) :
    ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassK γ ∧
      ∀ (x₁₀ : E₁) (x₂₀ : E₂) (u₁ : ℕ → U₁) (u₂ : ℕ → U₂) (k : ℕ),
        let F : E₁ × E₂ → U₁ × U₂ → E₁ × E₂ := fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2)
        let z := discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j))
        Max.max ‖(z k).1‖ ‖(z k).2‖ ≤
          β (Max.max ‖x₁₀‖ ‖x₂₀‖) k +
            γ (Max.max (prefixSupNorm u₁ k) (prefixSupNorm u₂ k)) := by
  obtain ⟨β, γ, hβ, hγ, hmax⟩ := discreteSmallGain_interconnection_iss f₁ f₂ hβ₁ hβ₂ hγ₁₂ hγ₁u
    hγ₂₁ hγ₂u hsg hiss₁ hiss₂
  refine ⟨β, γ, hβ, hγ, fun x₁₀ x₂₀ u₁ u₂ k ↦ ?_⟩
  have h1 := hmax x₁₀ x₂₀ u₁ u₂ k
  have hr_nn : 0 ≤ Max.max ‖x₁₀‖ ‖x₂₀‖ := le_max_of_le_left (norm_nonneg x₁₀)
  have hu_nn : 0 ≤ Max.max (prefixSupNorm u₁ k) (prefixSupNorm u₂ k) :=
    le_max_of_le_left (prefixSupNorm_nonneg u₁ k)
  have hβ_nn := hβ.nonneg hr_nn (Nat.cast_nonneg k)
  have hγ_nn := hγ.nonneg hu_nn
  rcases le_max_iff.mp h1 with hb | hg <;> linarith

end DiscreteSmallGain

/-! ## 4. Ames-Type Discrete Exponential, Class-`K`, and ISSf Control Barrier Functions -/

section DiscreteCBF
/-- Safe superlevel set `{x | 0 ≤ h x}` associated with a barrier function `h : E → ℝ`. -/
@[expose] def safeSuperlevelSet {E : Type*} (h : E → ℝ) : Set E := Dynamics.safeSet h
theorem safeSuperlevelSet_def {E : Type*} (h : E → ℝ) :
    safeSuperlevelSet h = {x | 0 ≤ h x} := Dynamics.safeSet_def h
/-- Definitional agreement between `safeSuperlevelSet` and `Dynamics.safeSet`. -/
theorem safeSuperlevelSet_eq_safeSet {E : Type*} (h : E → ℝ) :
    safeSuperlevelSet h = Dynamics.safeSet h := rfl
@[simp, grind =]
theorem mem_safeSuperlevelSet_iff {E : Type*} (h : E → ℝ) (x : E) :
    x ∈ safeSuperlevelSet h ↔ 0 ≤ h x := Dynamics.mem_safeSet_iff h x
/-- Discrete exponential control barrier function (CBF) predicate for feedback `k : E → U`. -/
@[expose] def IsDiscreteExpCBF {E U : Type*} (f : E → U → E) (h : E → ℝ) (α : ℝ)
    (k : E → U) : Prop :=
  0 < α ∧ α ≤ 1 ∧ ∀ x, 0 ≤ h x → h (f x (k x)) - h x ≥ -α * h x
theorem isDiscreteExpCBF_def {E U : Type*} (f : E → U → E) (h : E → ℝ) (α : ℝ) (k : E → U) :
    IsDiscreteExpCBF f h α k =
      (0 < α ∧ α ≤ 1 ∧ ∀ x, 0 ≤ h x → h (f x (k x)) - h x ≥ -α * h x) := rfl
@[simp, grind =]
theorem isDiscreteExpCBF_iff {E U : Type*} {f : E → U → E} {h : E → ℝ} {α : ℝ} {k : E → U} :
    IsDiscreteExpCBF f h α k ↔
      0 < α ∧ α ≤ 1 ∧ ∀ x, 0 ≤ h x → h (f x (k x)) - h x ≥ -α * h x := Iff.rfl
/-- Existential admissible-input discrete exponential CBF predicate over `U_set : Set U`. -/
@[expose] def IsDiscreteAdmissibleExpCBF {E U : Type*} (f : E → U → E) (h : E → ℝ) (α : ℝ)
    (U_set : Set U) : Prop :=
  0 < α ∧ α ≤ 1 ∧ ∀ x, 0 ≤ h x → ∃ u ∈ U_set, h (f x u) - h x ≥ -α * h x
theorem isDiscreteAdmissibleExpCBF_def {E U : Type*} (f : E → U → E) (h : E → ℝ) (α : ℝ)
    (U_set : Set U) :
    IsDiscreteAdmissibleExpCBF f h α U_set =
      (0 < α ∧ α ≤ 1 ∧ ∀ x, 0 ≤ h x → ∃ u ∈ U_set, h (f x u) - h x ≥ -α * h x) := rfl
@[simp, grind =]
theorem isDiscreteAdmissibleExpCBF_iff {E U : Type*} {f : E → U → E} {h : E → ℝ} {α : ℝ}
    {U_set : Set U} :
    IsDiscreteAdmissibleExpCBF f h α U_set ↔
      0 < α ∧ α ≤ 1 ∧ ∀ x, 0 ≤ h x → ∃ u ∈ U_set, h (f x u) - h x ≥ -α * h x := Iff.rfl
/-- **Discrete Exponential CBF Forward Invariance and Safety Margin Theorem**:
under `IsDiscreteExpCBF f h α k`, `safeSuperlevelSet h` is forward invariant and satisfies
`(1 - α) ^ n * h x₀ ≤ h (traj x₀ n)`. -/
theorem discreteCBF_forwardInvariance {E U : Type*} {f : E → U → E} {h : E → ℝ} {α : ℝ}
    {k : E → U} (hcbf : IsDiscreteExpCBF f h α k) :
    let traj : E → ℕ → E := fun x₀ ↦ discreteStepTraj (fun x _ ↦ f x (k x)) x₀ (fun _ ↦ ())
    ∀ x₀, x₀ ∈ safeSuperlevelSet h → ∀ n : ℕ,
      traj x₀ n ∈ safeSuperlevelSet h ∧ (1 - α) ^ n * h x₀ ≤ h (traj x₀ n) := by
  intro traj x₀ hx₀ n; obtain ⟨_, hα1, hstep⟩ := hcbf
  have h1m_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  induction n with
  | zero => simpa [traj] using hx₀
  | succ n ih =>
    have hmargin : (1 - α) ^ (n + 1) * h x₀ ≤ h (traj x₀ (n + 1)) := by
      have hpow : (1 - α) ^ (n + 1) * h x₀ ≤ (1 - α) * h (traj x₀ n) := by
        rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 h1m_nn
      change (1 - α) ^ (n + 1) * h x₀ ≤ h (f (traj x₀ n) (k (traj x₀ n)))
      linarith [hstep (traj x₀ n) ih.1]
    exact ⟨(mul_nonneg (pow_nonneg h1m_nn (n + 1)) hx₀).trans hmargin, hmargin⟩
/-- Existential admissible-input version of `discreteCBF_forwardInvariance`. -/
theorem discreteCBF_forwardInvariance_of_admissible {E U : Type*} {f : E → U → E} {h : E → ℝ}
    {α : ℝ} {U_set : Set U} (hcbf : IsDiscreteAdmissibleExpCBF f h α U_set)
    {x₀ : E} (hx₀ : x₀ ∈ safeSuperlevelSet h) :
    ∃ u : ℕ → U, (∀ n : ℕ, u n ∈ U_set) ∧ ∀ n : ℕ,
      discreteStepTraj f x₀ u n ∈ safeSuperlevelSet h ∧
        (1 - α) ^ n * h x₀ ≤ h (discreteStepTraj f x₀ u n) := by
  classical
  obtain ⟨_, hα1, hex⟩ := hcbf
  have h1m_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  let build : ℕ → Σ' x : E, 0 ≤ h x := Nat.rec ⟨x₀, hx₀⟩ fun _ prev ↦
    ⟨f prev.1 (Classical.choose (hex prev.1 prev.2)),
      (mul_nonneg h1m_nn prev.2).trans
        (by linarith [(Classical.choose_spec (hex prev.1 prev.2)).2])⟩
  let u : ℕ → U := fun n ↦ Classical.choose (hex (build n).1 (build n).2)
  have htraj_eq : ∀ n : ℕ, discreteStepTraj f x₀ u n = (build n).1 := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [discreteStepTraj_succ, ih]
  refine ⟨u, fun n ↦ (Classical.choose_spec (hex (build n).1 (build n).2)).1, fun n ↦ ?_⟩
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    have hstep := (Classical.choose_spec (hex (build n).1 (build n).2)).2
    rw [discreteStepTraj_succ, htraj_eq n]
    have hmargin : (1 - α) ^ (n + 1) * h x₀ ≤ h (f (build n).1 (u n)) := by
      have h2 : (1 - α) ^ (n + 1) * h x₀ ≤ (1 - α) * h (build n).1 := by
        rw [pow_succ', mul_assoc, ← htraj_eq n]; exact mul_le_mul_of_nonneg_left ih.2 h1m_nn
      linarith
    exact ⟨(mul_nonneg (pow_nonneg h1m_nn (n + 1)) hx₀).trans hmargin, hmargin⟩
/-- **Nonlinear Class-$\mathcal{K}$ Discrete CBF Forward Invariance**:
if `κ` satisfies `∀ r ≥ 0, κ r ≤ r` and `h (f x (k x)) - h x ≥ -κ (h x)` on `safeSuperlevelSet h`,
then `safeSuperlevelSet h` is forward invariant. -/
theorem discreteCBF_forwardInvariance_classK {E U : Type*} {f : E → U → E} {h : E → ℝ}
    {κ : ℝ → ℝ} {k : E → U} (hκ_le : ∀ r, 0 ≤ r → κ r ≤ r)
    (hcbf : ∀ x, 0 ≤ h x → h (f x (k x)) - h x ≥ -κ (h x)) :
    let traj : E → ℕ → E := fun x₀ ↦ discreteStepTraj (fun x _ ↦ f x (k x)) x₀ (fun _ ↦ ())
    ∀ x₀, x₀ ∈ safeSuperlevelSet h → ∀ n : ℕ, traj x₀ n ∈ safeSuperlevelSet h := by
  intro traj x₀ hx₀ n
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    change 0 ≤ h (f (traj x₀ n) (k (traj x₀ n))); linarith [hcbf (traj x₀ n) ih, hκ_le _ ih]
/-- **Robust / Input-to-State Safety (ISSf) Discrete CBF Theorem**:
for `0 < α ≤ 1` and `d ≥ 0`, if `h (f x (k x) w) - h x ≥ -α * h x - d` holds on
`{x | -(d / α) ≤ h x}`, then `safeSuperlevelSet h ⊆ {x | -(d / α) ≤ h x}`, `{x | -(d / α) ≤ h x}`
is forward invariant, and every trajectory satisfies
`(1 - α) ^ n * (h x₀ + d / α) - d / α ≤ h (x n)`. -/
theorem discreteCBF_issf_invariant {E U W : Type*} {f : E → U → W → E} {h : E → ℝ}
    {α d : ℝ} {k : E → U} (hα0 : 0 < α) (hα1 : α ≤ 1) (hd : 0 ≤ d)
    (hcbf : ∀ x w, -(d / α) ≤ h x → h (f x (k x) w) - h x ≥ -α * h x - d) :
    let safe_d : Set E := {x | -(d / α) ≤ h x}
    let traj : E → (ℕ → W) → ℕ → E := fun x₀ w ↦ discreteStepTraj (fun x wt ↦ f x (k x) wt) x₀ w
    safeSuperlevelSet h ⊆ safe_d ∧
      ∀ x₀ ∈ safe_d, ∀ w : ℕ → W, ∀ n : ℕ,
        traj x₀ w n ∈ safe_d ∧
          (1 - α) ^ n * (h x₀ + d / α) - d / α ≤ h (traj x₀ w n) := by
  intro safe_d traj
  refine ⟨fun x hx ↦ show -(d / α) ≤ h x by
    linarith [div_nonneg hd hα0.le, show (0 : ℝ) ≤ h x from hx], fun x₀ hx₀ w n ↦ ?_⟩
  have h1m_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hshift_nn : 0 ≤ h x₀ + d / α := by linarith [show -(d / α) ≤ h x₀ from hx₀]
  induction n with
  | zero => simpa [traj] using hx₀
  | succ n ih =>
    have hpow : (1 - α) ^ (n + 1) * (h x₀ + d / α) ≤ (1 - α) * (h (traj x₀ w n) + d / α) := by
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith [ih.2]) h1m_nn
    dsimp only [traj]; rw [discreteStepTraj_succ]
    have hmargin : (1 - α) ^ (n + 1) * (h x₀ + d / α) - d / α ≤
        h (f (traj x₀ w n) (k (traj x₀ w n)) (w n)) := by
      linarith [hcbf (traj x₀ w n) (w n) ih.1, mul_div_cancel₀ d hα0.ne']
    exact ⟨show -(d / α) ≤ h (f (traj x₀ w n) (k (traj x₀ w n)) (w n)) by
      linarith [mul_nonneg (pow_nonneg h1m_nn (n + 1)) hshift_nn], hmargin⟩

end DiscreteCBF

/-! ## 5. Concrete Non-Degenerate and Sharpness Witnesses -/

section Witnesses
/-- **Class-`K∞` inverse witness**: `γ r = r ^ 2` belongs to `IsClassKInfty` and its canonical
inverse agrees with `Real.sqrt` on `[0, ∞)`. -/
theorem witness_classKInfty_sq_sqrt :
    let γ : ℝ → ℝ := fun r ↦ r ^ 2
    IsClassKInfty γ ∧ IsClassKInfty (classKInftyInv γ) ∧
      (∀ r, 0 ≤ r → classKInftyInv γ r = Real.sqrt r) := by
  intro γ
  have hγ : IsClassKInfty γ := isClassKInfty_pow two_ne_zero
  refine ⟨hγ, hγ.isClassKInfty_inv, fun r hr ↦ ?_⟩
  have h1 := hγ.classKInftyInv_apply_self (Real.sqrt_nonneg r)
  rwa [show γ (Real.sqrt r) = r from Real.sq_sqrt hr] at h1
/-- **Discrete dissipative and geometric ISS-Lyapunov witness**: `f x u = (1 / 2) * x + u` on `ℝ`
with `V x = |x|` satisfies `IsDiscreteISSLyapunov` and `IsDiscreteISS`. -/
theorem witness_discreteISSLyapunov_linear :
    let f : ℝ → ℝ → ℝ := fun x u ↦ (1 / 2 : ℝ) * x + u
    IsDiscreteISSLyapunov f (fun x ↦ |x|) id id (fun r ↦ (1 / 2 : ℝ) * r) id ∧ IsDiscreteISS f := by
  intro f
  have hres := discreteISS_of_geometricLyapunov (f := f) (V := fun x ↦ |x|)
    isClassKInfty_id isClassKInfty_id isClassK_id (ρ := 1 / 2) (by norm_num) (by norm_num)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun x u ↦ by
      simp only [f, Real.norm_eq_abs, id_eq]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]))
  have heq : (fun r : ℝ ↦ (1 - 1 / 2 : ℝ) * id r) = fun r ↦ (1 / 2 : ℝ) * r := by
    ext r; dsimp; ring
  rw [heq] at hres
  exact ⟨hres.2, hres.1⟩
/-- **Nonlinear small-gain witness**: the coupled contraction
`f₁ x₁ x₂ u₁ = (1 / 4) * x₂ + (1 / 2) * u₁` and
`f₂ x₂ x₁ u₂ = (1 / 2) * (x₁ / (1 + |x₁|)) + (1 / 2) * u₂`
with gains `γ₁₂(s) = s / 2` and `γ₂₁(s) = s / (1 + s)` satisfies `∀ s > 0, γ₁₂ (γ₂₁ s) < s` and
global interconnection ISS by `discreteSmallGain_interconnection_iss`. -/
theorem witness_nonlinear_smallGain_interconnection :
    let γ₁₂ : ℝ → ℝ := fun s ↦ s / 2
    let γ₂₁ : ℝ → ℝ := fun s ↦ s / (1 + s)
    let f₁ : ℝ → ℝ → ℝ → ℝ := fun _ x₂ u₁ ↦ (1 / 4 : ℝ) * x₂ + (1 / 2 : ℝ) * u₁
    let f₂ : ℝ → ℝ → ℝ → ℝ := fun _ x₁ u₂ ↦ (1 / 2 : ℝ) * (x₁ / (1 + |x₁|)) + (1 / 2 : ℝ) * u₂
    IsClassK γ₁₂ ∧ IsClassK γ₂₁ ∧ (∀ s > 0, γ₁₂ (γ₂₁ s) < s) ∧
      ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassK γ ∧
        ∀ (x₁₀ x₂₀ : ℝ) (u₁ u₂ : ℕ → ℝ) (k : ℕ),
          let F : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ := fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2)
          let z := discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j))
          Max.max ‖(z k).1‖ ‖(z k).2‖ ≤
            Max.max (β (Max.max ‖x₁₀‖ ‖x₂₀‖) k)
              (γ (Max.max (prefixSupNorm u₁ k) (prefixSupNorm u₂ k))) := by
  intro γ₁₂ γ₂₁ f₁ f₂
  have hγ₁₂ : IsClassK γ₁₂ := by
    convert isClassK_mul_left (by norm_num : (0 : ℝ) < 1 / 2) using 1; ext s; ring
  have hγ₂₁ : IsClassK γ₂₁ := ODE.isClassK_div_one_add
  have hsg : ∀ s > 0, γ₁₂ (γ₂₁ s) < s := fun s hs ↦ by
    dsimp [γ₁₂, γ₂₁]; linarith [div_le_self hs.le (by linarith : (1 : ℝ) ≤ 1 + s)]
  have hβ₁ : IsClassKL (fun r t ↦ r * Real.exp (-t)) := by
    convert isClassKL_mul_exp zero_lt_one zero_lt_one using 1; ext r t; simp
  have half_avg : ∀ a b : ℝ, (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b ≤ Max.max a b := fun a b ↦ by
    linarith [le_max_left a b, le_max_right a b]
  have hiss₁ : ∀ (x₁₀ : ℝ) (v₂ v₁ : ℕ → ℝ) (k : ℕ),
      ‖discreteStepTraj (fun x p ↦ f₁ x p.1 p.2) x₁₀ (fun j ↦ (v₂ j, v₁ j)) k‖ ≤
        Max.max (‖x₁₀‖ * Real.exp (-(k : ℝ)))
          (Max.max (γ₁₂ (prefixSupNorm v₂ k)) (prefixSupNorm v₁ k)) := fun x₁₀ v₂ v₁ k ↦ by
    cases k with
    | zero => simp [Real.exp_zero]
    | succ k =>
      have hv₂ := by simpa [Real.norm_eq_abs] using norm_le_prefixSupNorm v₂ (Nat.lt_succ_self k)
      have hv₁ := by simpa [Real.norm_eq_abs] using norm_le_prefixSupNorm v₁ (Nat.lt_succ_self k)
      simp only [discreteStepTraj_succ, f₁, Real.norm_eq_abs, γ₁₂]
      have htri : |(1 / 4 : ℝ) * v₂ k + (1 / 2 : ℝ) * v₁ k| ≤
          (1 / 4 : ℝ) * |v₂ k| + (1 / 2 : ℝ) * |v₁ k| := (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
      refine (htri.trans ?_).trans (le_max_right _ _)
      linarith [half_avg (prefixSupNorm v₂ (k + 1) / 2) (prefixSupNorm v₁ (k + 1))]
  have hiss₂ : ∀ (x₂₀ : ℝ) (v₁ v₂ : ℕ → ℝ) (k : ℕ),
      ‖discreteStepTraj (fun x p ↦ f₂ x p.1 p.2) x₂₀ (fun j ↦ (v₁ j, v₂ j)) k‖ ≤
        Max.max (‖x₂₀‖ * Real.exp (-(k : ℝ)))
          (Max.max (γ₂₁ (prefixSupNorm v₁ k)) (prefixSupNorm v₂ k)) := fun x₂₀ v₁ v₂ k ↦ by
    cases k with
    | zero => simp [Real.exp_zero]
    | succ k =>
      have hv₁ := by simpa [Real.norm_eq_abs] using norm_le_prefixSupNorm v₁ (Nat.lt_succ_self k)
      have hv₂ := by simpa [Real.norm_eq_abs] using norm_le_prefixSupNorm v₂ (Nat.lt_succ_self k)
      simp only [discreteStepTraj_succ, f₂, Real.norm_eq_abs, γ₂₁]
      have htri : |(1 / 2 : ℝ) * (v₁ k / (1 + |v₁ k|)) + (1 / 2 : ℝ) * v₂ k| ≤
          (1 / 2 : ℝ) * (|v₁ k| / (1 + |v₁ k|)) + (1 / 2 : ℝ) * |v₂ k| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_div, abs_of_pos (show 0 < 1 + |v₁ k| by linarith [abs_nonneg (v₁ k)])])
      have hfrac := hγ₂₁.monotoneOn (abs_nonneg _) (prefixSupNorm_nonneg v₁ (k + 1)) hv₁
      refine (htri.trans ?_).trans (le_max_right _ _)
      linarith [half_avg (prefixSupNorm v₁ (k + 1) / (1 + prefixSupNorm v₁ (k + 1)))
        (prefixSupNorm v₂ (k + 1))]
  exact ⟨hγ₁₂, hγ₂₁, hsg, discreteSmallGain_interconnection_iss f₁ f₂ hβ₁ hβ₁
    hγ₁₂ isClassK_id hγ₂₁ isClassK_id hsg hiss₁ hiss₂⟩
/-- **Sharpness counterexample for the small-gain condition**: when `γ₁₂ = id` and `γ₂₁ = id`,
the coupled swap system `x₁(k+1) = x₂(k)`, `x₂(k+1) = x₁(k)` fails to decay to `0` from `(1, 1)`
under zero external input. -/
theorem witness_smallGain_id_sharpness :
    let f₁ : ℝ → ℝ → ℝ → ℝ := fun _ x₂ _ ↦ x₂
    let f₂ : ℝ → ℝ → ℝ → ℝ := fun _ x₁ _ ↦ x₁
    let F : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ := fun p q ↦ (f₁ p.1 p.2 q.1, f₂ p.2 p.1 q.2)
    (∀ (k : ℕ), discreteStepTraj F (1, 1) (fun _ ↦ (0, 0)) k = (1, 1)) ∧
      ¬ ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassK γ ∧
        ∀ (x₁₀ x₂₀ : ℝ) (u₁ u₂ : ℕ → ℝ) (k : ℕ),
          let z := discreteStepTraj F (x₁₀, x₂₀) (fun j ↦ (u₁ j, u₂ j))
          Max.max ‖(z k).1‖ ‖(z k).2‖ ≤
            Max.max (β (Max.max ‖x₁₀‖ ‖x₂₀‖) k)
              (γ (Max.max (prefixSupNorm u₁ k) (prefixSupNorm u₂ k))) := by
  intro f₁ f₂ F
  have hconst : ∀ k : ℕ, discreteStepTraj F (1, 1) (fun _ ↦ (0, 0)) k = (1, 1) := fun k ↦ by
    induction k with | zero => rfl | succ k ih => simp only [discreteStepTraj_succ, ih, F, f₁, f₂]
  refine ⟨hconst, ?_⟩
  rintro ⟨β, γ, hβ, hγ, hbound⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((hβ.tendsto_right zero_le_one).comp
    tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hbd := hbound 1 1 (fun _ ↦ 0) (fun _ ↦ 0) N
  have hpre : prefixSupNorm (fun _ : ℕ ↦ (0 : ℝ)) N = 0 :=
    le_antisymm ((prefixSupNorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (prefixSupNorm_nonneg _ N)
  dsimp only at hbd; rw [hconst N, hpre] at hbd
  change Max.max ‖(1 : ℝ)‖ ‖(1 : ℝ)‖ ≤
    Max.max (β (Max.max ‖(1 : ℝ)‖ ‖(1 : ℝ)‖) ↑N) (γ (Max.max 0 0)) at hbd
  simp only [Real.norm_eq_abs, abs_one, max_self, hγ.map_zero] at hbd
  rcases le_max_iff.mp hbd with h1 | h2 <;> linarith [show β 1 (N : ℝ) < 1 / 2 from hN N le_rfl]
/-- **Discrete Exponential Control Barrier Function Witness**: on `ℝ`, `h x = 1 - x` with
`f x u = x + u` and `k x = -(1 / 2) * x` satisfies `IsDiscreteExpCBF f h (1 / 2) k` and keeps
`traj x₀ n ≤ 1` with exponential margin `(1 / 2) ^ n * (1 - x₀) ≤ 1 - traj x₀ n`. -/
theorem witness_discreteExpCBF :
    let h : ℝ → ℝ := fun x ↦ 1 - x
    let f : ℝ → ℝ → ℝ := fun x u ↦ x + u
    let k : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x
    IsDiscreteExpCBF f h (1 / 2) k ∧
      ∀ x₀, x₀ ≤ 1 → ∀ n : ℕ,
        let traj := discreteStepTraj (fun x _ ↦ f x (k x)) x₀ (fun _ ↦ ())
        traj n ≤ 1 ∧ (1 / 2 : ℝ) ^ n * (1 - x₀) ≤ 1 - traj n := by
  intro h f k
  have hcbf : IsDiscreteExpCBF f h (1 / 2) k :=
    ⟨by norm_num, by norm_num, fun x hx ↦ by dsimp [h, f, k] at hx ⊢; linarith⟩
  refine ⟨hcbf, fun x₀ hx₀ n ↦ ?_⟩
  have hinv := discreteCBF_forwardInvariance hcbf x₀
    ((mem_safeSuperlevelSet_iff h x₀).mpr (by dsimp [h]; linarith)) n
  refine ⟨by
      have h1 := (mem_safeSuperlevelSet_iff h _).mp hinv.1; dsimp [h] at h1; linarith, ?_⟩
  convert hinv.2 using 2; norm_num
/-- **Admissible Discrete Exponential CBF Witness**: on `ℝ`, `h x = 1 - x`, `f x u = x + u`,
and `U_set = {u | u ≤ 0}` satisfy `IsDiscreteAdmissibleExpCBF f h (1 / 2) U_set` and certify an
admissible safe input sequence from every `x₀ ≤ 1`. -/
theorem witness_discreteAdmissibleExpCBF :
    let h : ℝ → ℝ := fun x ↦ 1 - x
    let f : ℝ → ℝ → ℝ := fun x u ↦ x + u
    let U_set : Set ℝ := {u | u ≤ 0}
    IsDiscreteAdmissibleExpCBF f h (1 / 2) U_set ∧
      ∀ x₀, x₀ ≤ 1 → ∃ u : ℕ → ℝ, (∀ n, u n ∈ U_set) ∧ ∀ n,
        discreteStepTraj f x₀ u n ≤ 1 ∧
          (1 / 2 : ℝ) ^ n * (1 - x₀) ≤ 1 - discreteStepTraj f x₀ u n := by
  intro h f U_set
  have hcbf : IsDiscreteAdmissibleExpCBF f h (1 / 2) U_set :=
    ⟨by norm_num, by norm_num,
      fun x hx ↦ ⟨0, show (0 : ℝ) ≤ 0 from le_rfl, by dsimp [h, f] at hx ⊢; linarith⟩⟩
  refine ⟨hcbf, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨u, hu, hsafe⟩ := discreteCBF_forwardInvariance_of_admissible hcbf
    ((mem_safeSuperlevelSet_iff h x₀).mpr (by dsimp [h]; linarith))
  exact ⟨u, hu, fun n ↦ ⟨by
      have h1 := (mem_safeSuperlevelSet_iff h _).mp (hsafe n).1; dsimp [h] at h1; linarith,
    by convert (hsafe n).2 using 2; norm_num⟩⟩

end Witnesses
end Optimization.SelfConcordantISSQuantum
