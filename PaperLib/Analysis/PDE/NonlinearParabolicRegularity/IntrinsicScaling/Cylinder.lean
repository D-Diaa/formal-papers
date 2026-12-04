/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.MetricSpace.Holder

/-!
# Aronson–Bénilan Retention and DiBenedetto Intrinsic Parabolic Cylinders

This module establishes the general Aronson–Bénilan time-weighted retention monotonicity and
positivity persistence law, constructs DiBenedetto's intrinsic backward parabolic cylinders
$Q^\theta_\rho(t_0, x_0)$ on `TauCeti.ParabolicSpaceTime E` with boundary, monotonicity, and
oscillation-contraction cylinder nesting properties, and proves parabolic Hölder regularity from
geometric cylinder oscillation decay. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.Analysis.PDE.intrinsicParabolicCylinder`: DiBenedetto's intrinsic backward parabolic
  cylinder $Q^\theta_\rho(t_0, x_0)$ on `TauCeti.ParabolicSpaceTime E`.
* `PaperLib.Analysis.PDE.parabolicOscillationHolderExp`: parabolic Hölder exponent
  $\min(1, \log \eta / \log c)$ associated with geometric scale factor `c` and oscillation
  contraction factor `η`.

## Main results

* `PaperLib.Analysis.PDE.monotoneOn_rpow_mul_of_aronsonBenilan`,
  `PaperLib.Analysis.PDE.div_rpow_mul_le_of_aronsonBenilan`,
  `PaperLib.Analysis.PDE.pos_of_aronsonBenilan`:
  Aronson–Bénilan time-weighted monotonicity, pointwise retention lower bound, and strict
  positivity persistence.
* `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_def`,
  `PaperLib.Analysis.PDE.mem_intrinsicParabolicCylinder_iff`,
  `PaperLib.Analysis.PDE.ofCoords_mem_intrinsicParabolicCylinder_iff`,
  `PaperLib.Analysis.PDE.ofCoords_self_mem_intrinsicParabolicCylinder`,
  `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_nonempty`,
  `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_nonempty_iff`,
  `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_eq_empty_of_nonpos`,
  `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_eq_empty_of_theta_nonpos`,
  `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_zero_radius`,
  `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_zero_theta`,
  `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_subset_of_theta_le`,
  `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_subset_of_radius_le`,
  `PaperLib.Analysis.PDE.ofCoords_add_one_notMem_intrinsicParabolicCylinder`,
  `PaperLib.Analysis.PDE.mul_rpow_le_of_intrinsic_scaling`,
  `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_subset_of_rpow_le`,
  `PaperLib.Analysis.PDE.mul_rpow_le_and_intrinsicParabolicCylinder_subset`,
  `PaperLib.Analysis.PDE.intrinsicParabolicCylinder_subset_of_le_oscillation_factor`,
  `PaperLib.Analysis.PDE.exists_ofCoords_same_time_notMem_intrinsicParabolicCylinder`:
  DiBenedetto intrinsic backward parabolic cylinder API, boundary and monotonicity
  characterizations, non-vacuity and separation witnesses, and oscillation-contraction cylinder
  nesting.
* `PaperLib.Analysis.PDE.parabolicOscillationHolderExp_def`,
  `PaperLib.Analysis.PDE.parabolicOscillationHolderExp_le_one`,
  `PaperLib.Analysis.PDE.parabolicOscillationHolderExp_one_right`,
  `PaperLib.Analysis.PDE.parabolicOscillationHolderExp_self`,
  `PaperLib.Analysis.PDE.parabolicOscillationHolderExp_nonneg`,
  `PaperLib.Analysis.PDE.parabolicOscillationHolderExp_pos`,
  `PaperLib.Analysis.PDE.parabolicOscillationHolderExp_mem_Ioc`,
  `PaperLib.Analysis.PDE.le_rpow_parabolicOscillationHolderExp`,
  `PaperLib.Analysis.PDE.abs_sub_le_of_parabolic_oscillation_decay`,
  `PaperLib.Analysis.PDE.holderOnWith_of_parabolic_oscillation_decay`: parabolic Hölder regularity
  from geometric cylinder oscillation decay on `TauCeti.ParabolicSpaceTime E`.

## References

* D. G. Aronson and P. Bénilan, *Régularité des solutions de l'équation des milieux poreux dans
  $\mathbf{R}^N$*, *C. R. Acad. Sci. Paris Sér. A-B* **288** (1979), no. 2, 103--105.
* E. DiBenedetto, *Degenerate Parabolic Equations*, Universitext, Springer-Verlag, New York, 1993,
  Ch. II--IV, ISBN 0-387-94020-0.

## Tags

Aronson-Benilan estimate, DiBenedetto intrinsic scaling, parabolic cylinder, parabolic Holder
regularity
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Set TauCeti
open scoped NNReal Topology

/-! ### Aronson–Bénilan retention monotonicity and positivity persistence -/

section AronsonBenilan

/-- Aronson–Bénilan time-weighted retention monotonicity: if $t_1 > 0$, $t \mapsto u(t, x)$ is
continuous on $[t_1, t_2]$ and differentiable on $(t_1, t_2)$, and satisfies the Aronson–Bénilan
differential inequality $-\frac{\alpha}{t} u(t, x) \le \partial_t u(t, x)$ on $(t_1, t_2)$, then
$t \mapsto t^\alpha u(t, x)$ is nondecreasing on $[t_1, t_2]$. -/
theorem monotoneOn_rpow_mul_of_aronsonBenilan {X : Type*} {t₁ t₂ α : ℝ} (ht₁ : 0 < t₁)
    {u : ℝ → X → ℝ} {x : X}
    (hc : ContinuousOn (fun t ↦ u t x) (Icc t₁ t₂))
    (hd : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hab : ∀ t ∈ Ioo t₁ t₂, -(α / t) * u t x ≤ deriv (fun s ↦ u s x) t) :
    MonotoneOn (fun t ↦ t ^ α * u t x) (Icc t₁ t₂) := by
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ α) (Icc t₁ t₂) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ht₁ ht.1).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) (hcont_pow.mul hc) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht ↦ ((Real.hasDerivAt_rpow_const (Or.inl (ht₁.trans ht.1).ne')
      ).differentiableAt.mul (hd t ht)).differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have ht_pos : 0 < t := ht₁.trans ht.1
    have hderiv_prod :
        HasDerivAt (fun s ↦ s ^ α * u s x)
          (α * t ^ (α - 1) * u t x + t ^ α * deriv (fun s ↦ u s x) t) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).mul (hd t ht).hasDerivAt
    rw [hderiv_prod.deriv, Real.rpow_sub ht_pos, Real.rpow_one,
      show α * (t ^ α / t) * u t x + t ^ α * deriv (fun s ↦ u s x) t =
        t ^ α * (deriv (fun s ↦ u s x) t + α / t * u t x) by ring]
    exact mul_nonneg (Real.rpow_nonneg ht_pos.le α) (by linarith [hab t ht])

/-- Pointwise Aronson–Bénilan retention lower bound: under the Aronson–Bénilan differential
inequality on $(t_1, t_2)$ ($t_1 > 0$), for all $s, t \in [t_1, t_2]$ with $s \le t$ one has
$(s / t)^\alpha u(s, x) \le u(t, x)$. -/
theorem div_rpow_mul_le_of_aronsonBenilan {X : Type*} {t₁ t₂ α : ℝ} (ht₁ : 0 < t₁)
    {u : ℝ → X → ℝ} {x : X}
    (hc : ContinuousOn (fun t ↦ u t x) (Icc t₁ t₂))
    (hd : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hab : ∀ t ∈ Ioo t₁ t₂, -(α / t) * u t x ≤ deriv (fun s ↦ u s x) t)
    {s t : ℝ} (hs : s ∈ Icc t₁ t₂) (ht : t ∈ Icc t₁ t₂) (hst : s ≤ t) :
    (s / t) ^ α * u s x ≤ u t x := by
  have hs_pos : 0 < s := lt_of_lt_of_le ht₁ hs.1
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht.1
  rw [Real.div_rpow hs_pos.le ht_pos.le α, div_mul_eq_mul_div,
    div_le_iff₀ (Real.rpow_pos_of_pos ht_pos α), mul_comm (u t x)]
  exact monotoneOn_rpow_mul_of_aronsonBenilan ht₁ hc hd hab hs ht hst

/-- Strict positivity persistence under the Aronson–Bénilan differential inequality: if
$u(t_1, x) > 0$ ($t_1 > 0$), then $u(t, x) > 0$ for every $t \in [t_1, t_2]$. -/
theorem pos_of_aronsonBenilan {X : Type*} {t₁ t₂ α : ℝ} (ht₁ : 0 < t₁)
    {u : ℝ → X → ℝ} {x : X}
    (hc : ContinuousOn (fun t ↦ u t x) (Icc t₁ t₂))
    (hd : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hab : ∀ t ∈ Ioo t₁ t₂, -(α / t) * u t x ≤ deriv (fun s ↦ u s x) t)
    (hu₁ : 0 < u t₁ x) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    0 < u t x :=
  (mul_pos (Real.rpow_pos_of_pos (div_pos ht₁ (lt_of_lt_of_le ht₁ ht.1)) α) hu₁).trans_le
    (div_rpow_mul_le_of_aronsonBenilan ht₁ hc hd hab ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

end AronsonBenilan

/-! ### DiBenedetto intrinsic backward parabolic cylinders -/

section IntrinsicCylinder

variable {E : Type*} [PseudoMetricSpace E]

/-- DiBenedetto's intrinsic backward parabolic cylinder
$Q^\theta_\rho(t_0, x_0) = \{(x, t) \in \mathcal{P}(E) \mid
t \in (t_0 - \theta \rho^p, t_0] \text{ and } d_E(x, x_0) < \rho\}$ on parabolic space-time
`TauCeti.ParabolicSpaceTime E`. -/
def intrinsicParabolicCylinder (t₀ : ℝ) (x₀ : E) (p θ ρ : ℝ) : Set (ParabolicSpaceTime E) :=
  {z : ParabolicSpaceTime E | z.time ∈ Ioc (t₀ - θ * ρ ^ p) t₀ ∧ dist z.space x₀ < ρ}

/-- Definitional unfolding of `intrinsicParabolicCylinder`. -/
theorem intrinsicParabolicCylinder_def (t₀ : ℝ) (x₀ : E) (p θ ρ : ℝ) :
    intrinsicParabolicCylinder t₀ x₀ p θ ρ =
      {z : ParabolicSpaceTime E | z.time ∈ Ioc (t₀ - θ * ρ ^ p) t₀ ∧ dist z.space x₀ < ρ} := by
  rfl

/-- Membership characterization for `intrinsicParabolicCylinder`: a space-time point belongs to
$Q^\theta_\rho(t_0, x_0)$ iff its time lies in $(t_0 - \theta \rho^p, t_0]$ and its spatial
distance to $x_0$ is strictly less than $\rho$. -/
@[grind =]
theorem mem_intrinsicParabolicCylinder_iff {t₀ : ℝ} {x₀ : E} {p θ ρ : ℝ}
    {z : ParabolicSpaceTime E} :
    z ∈ intrinsicParabolicCylinder t₀ x₀ p θ ρ ↔
      z.time ∈ Ioc (t₀ - θ * ρ ^ p) t₀ ∧ dist z.space x₀ < ρ := by rfl

/-- Coordinate form of membership in `intrinsicParabolicCylinder` for
`ParabolicSpaceTime.ofCoords x t`. -/
theorem ofCoords_mem_intrinsicParabolicCylinder_iff {t₀ : ℝ} {x₀ : E} {p θ ρ : ℝ}
    (x : E) (t : ℝ) :
    ParabolicSpaceTime.ofCoords x t ∈ intrinsicParabolicCylinder t₀ x₀ p θ ρ ↔
      t ∈ Ioc (t₀ - θ * ρ ^ p) t₀ ∧ dist x x₀ < ρ := by
  simp [mem_intrinsicParabolicCylinder_iff]

/-- When $\theta > 0$ and $\rho > 0$, the top-center vertex $(x_0, t_0)$ belongs to the intrinsic
backward parabolic cylinder $Q^\theta_\rho(t_0, x_0)$. -/
theorem ofCoords_self_mem_intrinsicParabolicCylinder (t₀ : ℝ) (x₀ : E) (p : ℝ) {θ ρ : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) :
    ParabolicSpaceTime.ofCoords x₀ t₀ ∈ intrinsicParabolicCylinder t₀ x₀ p θ ρ := by
  simp [mem_intrinsicParabolicCylinder_iff, mul_pos hθ (Real.rpow_pos_of_pos hρ p), hρ]

/-- When $\theta > 0$ and $\rho > 0$, the intrinsic backward parabolic cylinder
$Q^\theta_\rho(t_0, x_0)$ is nonempty. -/
theorem intrinsicParabolicCylinder_nonempty (t₀ : ℝ) (x₀ : E) (p : ℝ) {θ ρ : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) :
    (intrinsicParabolicCylinder t₀ x₀ p θ ρ).Nonempty :=
  ⟨ParabolicSpaceTime.ofCoords x₀ t₀, ofCoords_self_mem_intrinsicParabolicCylinder t₀ x₀ p hθ hρ⟩

/-- When $\rho \le 0$, the intrinsic backward parabolic cylinder $Q^\theta_\rho(t_0, x_0)$ is
empty. -/
theorem intrinsicParabolicCylinder_eq_empty_of_nonpos (t₀ : ℝ) (x₀ : E) (p θ : ℝ) {ρ : ℝ}
    (hρ : ρ ≤ 0) :
    intrinsicParabolicCylinder t₀ x₀ p θ ρ = ∅ := by
  ext z
  simp only [mem_intrinsicParabolicCylinder_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro _
  exact hρ.trans dist_nonneg

/-- When $\theta \le 0$, the intrinsic backward parabolic cylinder $Q^\theta_\rho(t_0, x_0)$ is
empty. -/
theorem intrinsicParabolicCylinder_eq_empty_of_theta_nonpos (t₀ : ℝ) (x₀ : E) (p : ℝ) {θ : ℝ}
    (ρ : ℝ) (hθ : θ ≤ 0) :
    intrinsicParabolicCylinder t₀ x₀ p θ ρ = ∅ := by
  ext z
  simp only [mem_intrinsicParabolicCylinder_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hz_time, hz_space⟩
  have hρ : 0 < ρ := dist_nonneg.trans_lt hz_space
  have hnonpos : θ * ρ ^ p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ (Real.rpow_nonneg hρ.le p)
  linarith [hz_time.1, hz_time.2]

/-- An intrinsic backward parabolic cylinder $Q^\theta_\rho(t_0, x_0)$ is nonempty if and only if
$\theta > 0$ and $\rho > 0$. -/
theorem intrinsicParabolicCylinder_nonempty_iff (t₀ : ℝ) (x₀ : E) (p θ ρ : ℝ) :
    (intrinsicParabolicCylinder t₀ x₀ p θ ρ).Nonempty ↔ 0 < θ ∧ 0 < ρ := by
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_intrinsicParabolicCylinder_iff] at hz
    have hρ : 0 < ρ := dist_nonneg.trans_lt hz.2
    have hθρ : 0 < θ * ρ ^ p := by linarith [hz.1.1, hz.1.2]
    exact ⟨pos_of_mul_pos_left hθρ (Real.rpow_nonneg hρ.le p), hρ⟩
  · rintro ⟨hθ, hρ⟩
    exact intrinsicParabolicCylinder_nonempty t₀ x₀ p hθ hρ

/-- At zero spatial radius ($\rho = 0$), `intrinsicParabolicCylinder` is empty. -/
@[simp]
theorem intrinsicParabolicCylinder_zero_radius (t₀ : ℝ) (x₀ : E) (p θ : ℝ) :
    intrinsicParabolicCylinder t₀ x₀ p θ 0 = ∅ :=
  intrinsicParabolicCylinder_eq_empty_of_nonpos t₀ x₀ p θ le_rfl

/-- At zero time-scaling parameter ($\theta = 0$), `intrinsicParabolicCylinder` is empty. -/
@[simp]
theorem intrinsicParabolicCylinder_zero_theta (t₀ : ℝ) (x₀ : E) (p ρ : ℝ) :
    intrinsicParabolicCylinder t₀ x₀ p 0 ρ = ∅ :=
  intrinsicParabolicCylinder_eq_empty_of_theta_nonpos t₀ x₀ p ρ le_rfl

/-- Monotonicity of `intrinsicParabolicCylinder` in the time-scaling parameter $\theta$. -/
@[gcongr]
theorem intrinsicParabolicCylinder_subset_of_theta_le (t₀ : ℝ) (x₀ : E) (p : ℝ) {θ₁ θ₂ : ℝ}
    (ρ : ℝ) (hθ : θ₁ ≤ θ₂) :
    intrinsicParabolicCylinder t₀ x₀ p θ₁ ρ ⊆ intrinsicParabolicCylinder t₀ x₀ p θ₂ ρ := by
  intro z hz
  rw [mem_intrinsicParabolicCylinder_iff] at hz ⊢
  have hρ : 0 < ρ := dist_nonneg.trans_lt hz.2
  have hmul : θ₁ * ρ ^ p ≤ θ₂ * ρ ^ p := mul_le_mul_of_nonneg_right hθ (Real.rpow_nonneg hρ.le p)
  exact ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩

/-- Monotonicity of `intrinsicParabolicCylinder` in the spatial radius $\rho$ when $\theta \ge 0$
and $p \ge 0$. -/
@[gcongr]
theorem intrinsicParabolicCylinder_subset_of_radius_le (t₀ : ℝ) (x₀ : E) {p θ ρ₁ ρ₂ : ℝ}
    (hθ : 0 ≤ θ) (hp : 0 ≤ p) (hρ : ρ₁ ≤ ρ₂) :
    intrinsicParabolicCylinder t₀ x₀ p θ ρ₁ ⊆ intrinsicParabolicCylinder t₀ x₀ p θ ρ₂ := by
  intro z hz
  rw [mem_intrinsicParabolicCylinder_iff] at hz ⊢
  have hρ₁ : 0 < ρ₁ := dist_nonneg.trans_lt hz.2
  have hpow : ρ₁ ^ p ≤ ρ₂ ^ p := Real.rpow_le_rpow hρ₁.le hρ hp
  have hmul : θ * ρ₁ ^ p ≤ θ * ρ₂ ^ p := mul_le_mul_of_nonneg_left hpow hθ
  exact ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2.trans_le hρ⟩

/-- Future space-time points $(x_0, t_0 + 1)$ lie strictly outside the backward cylinder
$Q^\theta_\rho(t_0, x_0)$. -/
theorem ofCoords_add_one_notMem_intrinsicParabolicCylinder (t₀ : ℝ) (x₀ : E) (p θ ρ : ℝ) :
    ParabolicSpaceTime.ofCoords x₀ (t₀ + 1) ∉ intrinsicParabolicCylinder t₀ x₀ p θ ρ := by
  simp [mem_intrinsicParabolicCylinder_iff]

/-- Intrinsic time-window contraction under DiBenedetto oscillation scaling: if $\omega > 0$,
$c_0 > 0$, $\eta > 0$, $\rho > 0$, $c > 0$, and $c^p \le \eta^{p - 2}$, then with
$\theta = (\omega / c_0)^{2 - p}$, $\theta' = (\eta \omega / c_0)^{2 - p}$, and $\rho' = c \rho$,
one has $\theta' (\rho')^p \le \theta \rho^p$. -/
theorem mul_rpow_le_of_intrinsic_scaling (p : ℝ) {ω c₀ η ρ c : ℝ}
    (hω : 0 < ω) (hc₀ : 0 < c₀) (hη : 0 < η) (hρ : 0 < ρ) (hc : 0 < c)
    (hcη : c ^ p ≤ η ^ (p - 2)) :
    (η * ω / c₀) ^ (2 - p) * (c * ρ) ^ p ≤ (ω / c₀) ^ (2 - p) * ρ ^ p := by
  have hωc : 0 < ω / c₀ := div_pos hω hc₀
  have hprod : η ^ (2 - p) * c ^ p ≤ 1 := by
    calc η ^ (2 - p) * c ^ p ≤ η ^ (2 - p) * η ^ (p - 2) :=
          mul_le_mul_of_nonneg_left hcη (Real.rpow_nonneg hη.le _)
      _ = η ^ ((2 - p) + (p - 2)) := (Real.rpow_add hη _ _).symm
      _ = 1 := by ring_nf; exact Real.rpow_zero η
  rw [mul_div_assoc, Real.mul_rpow hη.le hωc.le, Real.mul_rpow hc.le hρ.le]
  calc η ^ (2 - p) * (ω / c₀) ^ (2 - p) * (c ^ p * ρ ^ p)
      = (η ^ (2 - p) * c ^ p) * ((ω / c₀) ^ (2 - p) * ρ ^ p) := by ring
    _ ≤ 1 * ((ω / c₀) ^ (2 - p) * ρ ^ p) :=
      mul_le_mul_of_nonneg_right hprod
        (mul_nonneg (Real.rpow_nonneg hωc.le _) (Real.rpow_nonneg hρ.le _))
    _ = (ω / c₀) ^ (2 - p) * ρ ^ p := one_mul _

/-- DiBenedetto's intrinsic backward parabolic cylinder nesting: when an oscillation level
$\omega > 0$ contracts to $\eta \omega$ ($\eta > 0$) and the spatial radius $\rho > 0$ contracts
to $c \rho$ ($0 < c \le 1$) with $c^p \le \eta^{p - 2}$, the rescaled cylinder
$Q^{\theta'}_{\rho'}(t_0, x_0)$ is contained in $Q^\theta_\rho(t_0, x_0)$. -/
theorem intrinsicParabolicCylinder_subset_of_rpow_le (t₀ : ℝ) (x₀ : E) (p : ℝ)
    {ω c₀ η ρ c : ℝ} (hω : 0 < ω) (hc₀ : 0 < c₀) (hη : 0 < η) (hρ : 0 < ρ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hcη : c ^ p ≤ η ^ (p - 2)) :
    intrinsicParabolicCylinder t₀ x₀ p ((η * ω / c₀) ^ (2 - p)) (c * ρ) ⊆
      intrinsicParabolicCylinder t₀ x₀ p ((ω / c₀) ^ (2 - p)) ρ := fun z hz ↦ by
  rw [mem_intrinsicParabolicCylinder_iff] at hz ⊢
  have htime_le := mul_rpow_le_of_intrinsic_scaling p hω hc₀ hη hρ hc0 hcη
  exact ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2.trans_le (mul_le_of_le_one_left hρ.le hc1)⟩

/-- DiBenedetto's intrinsic backward parabolic cylinder nesting with strict spatial contraction
($0 < c < 1$) and positive oscillation factor ($\eta > 0$): if $\omega > 0$, $c_0 > 0$,
$\rho > 0$, and $c^p \le \eta^{p - 2}$, then $\theta' (\rho')^p \le \theta \rho^p$,
$\rho' < \rho$, and $Q^{\theta'}_{\rho'}(t_0, x_0) \subseteq Q^\theta_\rho(t_0, x_0)$. -/
theorem mul_rpow_le_and_intrinsicParabolicCylinder_subset (t₀ : ℝ) (x₀ : E) (p : ℝ)
    {ω c₀ η ρ c : ℝ} (hω : 0 < ω) (hc₀ : 0 < c₀) (hη : 0 < η) (hρ : 0 < ρ)
    (hc0 : 0 < c) (hc1 : c < 1) (hcη : c ^ p ≤ η ^ (p - 2)) :
    (η * ω / c₀) ^ (2 - p) * (c * ρ) ^ p ≤ (ω / c₀) ^ (2 - p) * ρ ^ p ∧
      c * ρ < ρ ∧
      intrinsicParabolicCylinder t₀ x₀ p ((η * ω / c₀) ^ (2 - p)) (c * ρ) ⊆
        intrinsicParabolicCylinder t₀ x₀ p ((ω / c₀) ^ (2 - p)) ρ :=
  ⟨mul_rpow_le_of_intrinsic_scaling p hω hc₀ hη hρ hc0 hcη, mul_lt_of_lt_one_left hρ hc1,
    intrinsicParabolicCylinder_subset_of_rpow_le t₀ x₀ p hω hc₀ hη hρ hc0 hc1.le hcη⟩

/-- Degenerate-parabolic specialization ($p \ge 2$, $\eta \in (0, 1)$) of DiBenedetto's intrinsic
cylinder nesting: for any spatial contraction factor $0 < c \le \eta$, the compatibility condition
$c^p \le \eta^{p - 2}$, strict radius contraction $c \rho < \rho$, time-window contraction, and
cylinder inclusion all hold automatically. -/
theorem intrinsicParabolicCylinder_subset_of_le_oscillation_factor (t₀ : ℝ) (x₀ : E)
    {p ω c₀ η ρ c : ℝ} (hp : 2 ≤ p) (hω : 0 < ω) (hc₀ : 0 < c₀) (hη0 : 0 < η) (hη1 : η < 1)
    (hρ : 0 < ρ) (hc0 : 0 < c) (hcη_le : c ≤ η) :
    (η * ω / c₀) ^ (2 - p) * (c * ρ) ^ p ≤ (ω / c₀) ^ (2 - p) * ρ ^ p ∧
      c * ρ < ρ ∧
      intrinsicParabolicCylinder t₀ x₀ p ((η * ω / c₀) ^ (2 - p)) (c * ρ) ⊆
        intrinsicParabolicCylinder t₀ x₀ p ((ω / c₀) ^ (2 - p)) ρ := by
  have hc1 : c < 1 := hcη_le.trans_lt hη1
  have hcη : c ^ p ≤ η ^ (p - 2) :=
    (Real.rpow_le_rpow hc0.le hcη_le (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hη0 hη1.le (by linarith))
  exact mul_rpow_le_and_intrinsicParabolicCylinder_subset
    t₀ x₀ p hω hc₀ hη0 hρ hc0 hc1 hcη

end IntrinsicCylinder

/-- Spatial non-tautology witness for `intrinsicParabolicCylinder` on any nontrivial real normed
space $E$: at time $t_0$ itself, there exists $x \in E$ with $(x, t_0) \notin Q^\theta_\rho(t_0,
x_0)$. -/
theorem exists_ofCoords_same_time_notMem_intrinsicParabolicCylinder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (t₀ : ℝ) (x₀ : E) (p θ ρ : ℝ) :
    ∃ x : E, ParabolicSpaceTime.ofCoords x t₀ ∉ intrinsicParabolicCylinder t₀ x₀ p θ ρ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R : ℝ := max ρ 0 + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨x₀ + (R / ‖v‖) • v, ?_⟩
  rw [ofCoords_mem_intrinsicParabolicCylinder_iff, not_and_or]; right
  rw [not_lt, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg hR_pos.le hvn.le), div_mul_cancel₀ _ hvn.ne']
  exact (le_max_left ρ 0).trans (by linarith)

/-! ### Parabolic Hölder regularity from geometric cylinder oscillation decay -/

section ParabolicOscillationHolder

/-- The parabolic Hölder exponent $\gamma = \min\bigl(1, \frac{\log \eta}{\log c}\bigr)$ extracted
from geometric oscillation decay factor $\eta \in (0, 1)$ over geometric parabolic scales
$c^k R_0$ ($c \in (0, 1)$). -/
def parabolicOscillationHolderExp (c η : ℝ) : ℝ :=
  min 1 (Real.log η / Real.log c)

/-- Definitional unfolding of `parabolicOscillationHolderExp`. -/
theorem parabolicOscillationHolderExp_def (c η : ℝ) :
    parabolicOscillationHolderExp c η = min 1 (Real.log η / Real.log c) := by rfl

/-- `parabolicOscillationHolderExp c η` is at most $1$ for all $c, \eta \in \mathbb{R}$. -/
theorem parabolicOscillationHolderExp_le_one (c η : ℝ) :
    parabolicOscillationHolderExp c η ≤ 1 := min_le_left 1 _

/-- At $\eta = 1$, the parabolic oscillation Hölder exponent vanishes. -/
@[simp]
theorem parabolicOscillationHolderExp_one_right (c : ℝ) :
    parabolicOscillationHolderExp c 1 = 0 := by
  simp [parabolicOscillationHolderExp_def]

/-- When $c = \eta \in (0, 1)$, the parabolic oscillation Hölder exponent equals $1$. -/
theorem parabolicOscillationHolderExp_self {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    parabolicOscillationHolderExp c c = 1 := by
  rw [parabolicOscillationHolderExp_def, div_self (Real.log_neg hc0 hc1).ne, min_self]

/-- For $c \in (0, 1)$ and $\eta \in (0, 1]$, `parabolicOscillationHolderExp c η` is
nonnegative. -/
theorem parabolicOscillationHolderExp_nonneg {c η : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    0 ≤ parabolicOscillationHolderExp c η := by
  rw [parabolicOscillationHolderExp_def, le_min_iff]
  exact ⟨zero_le_one, div_nonneg_of_nonpos (Real.log_nonpos hη0.le hη1) (Real.log_neg hc0 hc1).le⟩

/-- For $c, \eta \in (0, 1)$, the parabolic oscillation Hölder exponent
$\gamma = \min(1, \log \eta / \log c)$ is strictly positive. -/
theorem parabolicOscillationHolderExp_pos {c η : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hη0 : 0 < η) (hη1 : η < 1) :
    0 < parabolicOscillationHolderExp c η := by
  rw [parabolicOscillationHolderExp_def, lt_min_iff]
  exact ⟨zero_lt_one, div_pos_of_neg_of_neg (Real.log_neg hη0 hη1) (Real.log_neg hc0 hc1)⟩

/-- For $c, \eta \in (0, 1)$, `parabolicOscillationHolderExp c η` lies in $(0, 1]$. -/
theorem parabolicOscillationHolderExp_mem_Ioc {c η : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hη0 : 0 < η) (hη1 : η < 1) :
    parabolicOscillationHolderExp c η ∈ Ioc 0 1 :=
  ⟨parabolicOscillationHolderExp_pos hc0 hc1 hη0 hη1, parabolicOscillationHolderExp_le_one c η⟩

/-- For $c \in (0, 1)$ and $\eta > 0$, the oscillation contraction factor satisfies
$\eta \le c^{\mathrm{parabolicOscillationHolderExp}(c, \eta)}$. -/
theorem le_rpow_parabolicOscillationHolderExp {c η : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hη0 : 0 < η) :
    η ≤ c ^ parabolicOscillationHolderExp c η := by
  have hexact : c ^ (Real.log η / Real.log c) = η := by
    rw [Real.rpow_def_of_pos hc0, mul_div_cancel₀ _ (Real.log_neg hc0 hc1).ne, Real.exp_log hη0]
  exact hexact.symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le (min_le_right 1 _))

/-- Parabolic Hölder continuity from geometric cylinder oscillation decay on
`TauCeti.ParabolicSpaceTime E`: if $|u| \le M$ on $S \subseteq \mathcal{P}(E)$ and the oscillation
over parabolic balls of radius $c^k R_0$ ($R_0 > 0$, $c, \eta \in (0, 1)$) decays by
$\omega_0 \eta^k$, then $u$ satisfies the explicit parabolic $\gamma$-Hölder estimate on $S$ with
$\gamma = \min(1, \log \eta / \log c)$. -/
theorem abs_sub_le_of_parabolic_oscillation_decay {E : Type*} [MetricSpace E]
    {S : Set (ParabolicSpaceTime E)} {u : ParabolicSpaceTime E → ℝ} {M R₀ ω₀ c η : ℝ}
    (hbound : ∀ z ∈ S, |u z| ≤ M)
    (hR₀ : 0 < R₀) (hc0 : 0 < c) (hc1 : c < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hosc : ∀ z₀ ∈ S, ∀ k : ℕ, ∀ z ∈ S, dist z z₀ < c ^ k * R₀ → |u z - u z₀| ≤ ω₀ * η ^ k)
    {z w : ParabolicSpaceTime E} (hz : z ∈ S) (hw : w ∈ S) :
    let γ := parabolicOscillationHolderExp c η
    |u z - u w| ≤ max (ω₀ / (η * R₀ ^ γ)) (2 * M / R₀ ^ γ) * dist z w ^ γ := by
  classical
  set γ := parabolicOscillationHolderExp c η
  have hγ_pos : 0 < γ := parabolicOscillationHolderExp_pos hc0 hc1 hη0 hη1
  have hM_nonneg : 0 ≤ M := (abs_nonneg (u z)).trans (hbound z hz)
  have hω₀_nonneg : 0 ≤ ω₀ := by simpa using hosc w hw 0 w hw (by simpa using hR₀)
  have hR₀γ_pos : 0 < R₀ ^ γ := Real.rpow_pos_of_pos hR₀ γ
  set d := dist z w with hd_def
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ d) with hd0 | hd_pos
  · -- Step 1: Coincident points ($d = 0$).
    simp [dist_eq_zero.mp hd0.symm, hd_def.trans hd0.symm, Real.zero_rpow hγ_pos.ne']
  · by_cases hdR : R₀ ≤ d
    · -- Step 2: Macroscopic separation ($d \ge R_0$) via the uniform $L^\infty$ bound.
      have h1 : 1 ≤ (d / R₀) ^ γ := Real.one_le_rpow ((one_le_div hR₀).mpr hdR) hγ_pos.le
      calc |u z - u w| ≤ |u z| + |u w| := abs_sub _ _
        _ ≤ 2 * M * 1 := by linarith [hbound z hz, hbound w hw]
        _ ≤ 2 * M * (d / R₀) ^ γ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * M / R₀ ^ γ) * d ^ γ := by rw [Real.div_rpow hd_pos.le hR₀.le γ]; ring
        _ ≤ max (ω₀ / (η * R₀ ^ γ)) (2 * M / R₀ ^ γ) * d ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd_pos.le γ)
    · -- Step 3: Dyadic-type scale matching ($0 < d < R_0$) via least scale $c^m R_0 \le d$.
      push Not at hdR
      have hex : ∃ m : ℕ, c ^ m * R₀ ≤ d := by
        have htend : Tendsto (fun m : ℕ ↦ c ^ m * R₀) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const R₀
        obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hd_pos)).exists
        exact ⟨m, hm.le⟩
      set m := Nat.find hex
      have hm_le : c ^ m * R₀ ≤ d := Nat.find_spec hex
      have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, pow_zero, one_mul] at hm_le; linarith
      set k := m - 1
      have hmk : k + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne)
      have hd_lt : d < c ^ k * R₀ := not_le.mp (Nat.find_min hex (by omega))
      have hd_ge : c ^ (k + 1) * R₀ ≤ d := by rwa [hmk]
      have hηc : η ≤ c ^ γ := le_rpow_parabolicOscillationHolderExp hc0 hc1 hη0
      have hcγ_pos : 0 < c ^ γ := Real.rpow_pos_of_pos hc0 γ
      have hpow_eq : (c ^ γ) ^ (k + 1) = (c ^ (k + 1)) ^ γ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, mul_comm γ, Real.rpow_mul hc0.le,
          Real.rpow_natCast]
      calc |u z - u w| ≤ ω₀ * η ^ k := hosc w hw k z hz hd_lt
        _ ≤ ω₀ * (c ^ γ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη0.le hηc k) hω₀_nonneg
        _ = (ω₀ / (c ^ γ * R₀ ^ γ)) * (c ^ (k + 1) * R₀) ^ γ := by
          rw [Real.mul_rpow (pow_nonneg hc0.le _) hR₀.le, ← hpow_eq, pow_succ]
          field_simp [hcγ_pos.ne', hR₀γ_pos.ne']
        _ ≤ (ω₀ / (η * R₀ ^ γ)) * d ^ γ :=
          mul_le_mul
            (div_le_div_of_nonneg_left hω₀_nonneg (mul_pos hη0 hR₀γ_pos)
              (mul_le_mul_of_nonneg_right hηc hR₀γ_pos.le))
            (Real.rpow_le_rpow (mul_nonneg (pow_nonneg hc0.le _) hR₀.le) hd_ge hγ_pos.le)
            (Real.rpow_nonneg (mul_nonneg (pow_nonneg hc0.le _) hR₀.le) γ)
            (div_nonneg hω₀_nonneg (mul_pos hη0 hR₀γ_pos).le)
        _ ≤ max (ω₀ / (η * R₀ ^ γ)) (2 * M / R₀ ^ γ) * d ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_pos.le γ)

/-- Bundled `HolderOnWith` corollary for geometric parabolic cylinder oscillation decay on
`TauCeti.ParabolicSpaceTime E`. -/
theorem holderOnWith_of_parabolic_oscillation_decay {E : Type*} [MetricSpace E]
    {S : Set (ParabolicSpaceTime E)} {u : ParabolicSpaceTime E → ℝ} {M R₀ ω₀ c η : ℝ}
    (hbound : ∀ z ∈ S, |u z| ≤ M)
    (hR₀ : 0 < R₀) (hc0 : 0 < c) (hc1 : c < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hosc : ∀ z₀ ∈ S, ∀ k : ℕ, ∀ z ∈ S, dist z z₀ < c ^ k * R₀ → |u z - u z₀| ≤ ω₀ * η ^ k) :
    let γ := parabolicOscillationHolderExp c η
    HolderOnWith (max (ω₀ / (η * R₀ ^ γ)) (2 * M / R₀ ^ γ)).toNNReal γ.toNNReal u S := by
  set γ := parabolicOscillationHolderExp c η
  by_cases hS : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hS
    have hM_nonneg : 0 ≤ M := (abs_nonneg (u z₀)).trans (hbound z₀ hz₀)
    have hR₀γ_pos : 0 < R₀ ^ γ := Real.rpow_pos_of_pos hR₀ γ
    have hC_nonneg : 0 ≤ max (ω₀ / (η * R₀ ^ γ)) (2 * M / R₀ ^ γ) :=
      (div_nonneg (by positivity) hR₀γ_pos.le).trans (le_max_right _ _)
    refine HolderOnWith.of_dist_le fun z hz w hw ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ hC_nonneg,
      Real.coe_toNNReal _ (parabolicOscillationHolderExp_pos hc0 hc1 hη0 hη1).le]
    exact abs_sub_le_of_parabolic_oscillation_decay hbound hR₀ hc0 hc1 hη0 hη1 hosc hz hw
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact holderOnWith_empty _ _ _

end ParabolicOscillationHolder

end PaperLib.Analysis.PDE
