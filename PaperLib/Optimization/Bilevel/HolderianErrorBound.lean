/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Hölderian Error Bounds and Uniform Inverse Continuity for Bilevel Optimization

Metric-space regularity predicates and sublevel-localization lemmas for global optimization and
bilevel programming:

1. **Metric distance bridges for closed thickenings**:
   real-valued `Metric.infDist` characterizations of `Metric.cthickening r S`.
2. **Hölderian error bounds (`PaperLib.Optimization.HasHolderianErrorBound`)**:
   projection and monotonicity API, sublevel-to-thickening containment
   (`mem_cthickening_of_sub_le`), exterior level-gap lower bounds
   (`sub_gt_of_notMem_cthickening`), and argmin membership under closedness (`mem_of_le_min`).
3. **Uniform inverse continuity near a target set
   (`PaperLib.Optimization.HasUniformInverseContinuityOn`)**:
   projection and monotonicity API, localization of thickened minimizers inside balls around
   `θStar`, uniform Hölder control, and exterior gap bounds (`sub_gt_of_dist_gt_on`,
   `HasUniformInverseContinuityOn.sub_gt_of_dist_gt`).
4. **Concrete examples**:
   quadratic objective `(x - a) ^ 2` on `ℝ` (`hasHolderianErrorBound_sub_sq`), absolute value
   on `[-1, 1]` (`hasUniformInverseContinuityOn_abs_Icc`), and bounded plateau non-example
   (`not_hasHolderianErrorBound_trunc_sq`).

## Main definitions

* `PaperLib.Optimization.HasHolderianErrorBound`: Hölderian error bound around a target set `Θ`
  with global lower bound `L_min`, scale `η > 0`, exponent `ν > 0`, and sublevel threshold
  `L_inf > 0`.
* `PaperLib.Optimization.HasUniformInverseContinuityOn`: uniform Hölder inverse continuity of an
  objective `G` over closed thickenings of `Θ` near a reference point `θStar`.

## Main results

* `PaperLib.Optimization.mem_cthickening_iff_infDist_le`,
  `PaperLib.Optimization.infDist_le_of_mem_cthickening`,
  `PaperLib.Optimization.mem_cthickening_of_infDist_le`: real-valued `Metric.infDist`
  characterizations of `Metric.cthickening`.
* `PaperLib.Optimization.HasHolderianErrorBound.mem_cthickening_of_sub_le`,
  `PaperLib.Optimization.HasHolderianErrorBound.sub_gt_of_notMem_cthickening`,
  `PaperLib.Optimization.HasHolderianErrorBound.mem_of_le_min`: sublevel localization, exterior
  gap lower bounds, and closed-set minimizer membership.
* `PaperLib.Optimization.sub_gt_of_dist_gt_on`,
  `PaperLib.Optimization.HasUniformInverseContinuityOn.sub_gt_of_dist_gt`: exterior
  objective-gap bounds on general sets and thickened level sets.
* `PaperLib.Optimization.hasHolderianErrorBound_sub_sq`,
  `PaperLib.Optimization.hasUniformInverseContinuityOn_abs_Icc`,
  `PaperLib.Optimization.not_hasHolderianErrorBound_trunc_sq`: quadratic, absolute-value, and
  truncated-plateau examples.

## References

* J.-S. Pang, *Error bounds in mathematical programming*, Math. Program. **79** (1997), 299–332,
  doi:10.1007/BF02614322.
* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings*, 2nd ed.,
  Springer, 2014, ISBN 978-1-4939-1036-6.

## Tags

error bound, Hölderian error bound, uniform inverse continuity, metric thickening,
bilevel optimization
-/

public section

namespace PaperLib.Optimization

section ThickeningBridge

variable {X : Type*} [PseudoMetricSpace X]

/-- In a pseudometric space, if `0 ≤ r` and `S` is nonempty, `x ∈ Metric.cthickening r S` is
equivalent to `Metric.infDist x S ≤ r`. -/
theorem mem_cthickening_iff_infDist_le {x : X} {r : ℝ} {S : Set X} (hr : 0 ≤ r)
    (hS : S.Nonempty) :
    x ∈ Metric.cthickening r S ↔ Metric.infDist x S ≤ r := by
  rw [Metric.mem_cthickening_iff, Metric.infDist]
  constructor
  · intro h
    exact ENNReal.toReal_le_of_le_ofReal hr h
  · intro h
    exact (ENNReal.ofReal_toReal (Metric.infEDist_ne_top hS)).symm.trans_le
      (ENNReal.ofReal_le_ofReal h)

/-- Membership in `Metric.cthickening r S` implies `Metric.infDist x S ≤ r` for `0 ≤ r`. -/
theorem infDist_le_of_mem_cthickening {x : X} {r : ℝ} {S : Set X} (hr : 0 ≤ r)
    (hx : x ∈ Metric.cthickening r S) : Metric.infDist x S ≤ r := by
  rw [Metric.mem_cthickening_iff] at hx
  exact ENNReal.toReal_le_of_le_ofReal hr hx

/-- If `0 ≤ r` and `S` is nonempty, `Metric.infDist x S ≤ r` implies
`x ∈ Metric.cthickening r S`. -/
theorem mem_cthickening_of_infDist_le {x : X} {r : ℝ} {S : Set X} (hr : 0 ≤ r)
    (hS : S.Nonempty) (hx : Metric.infDist x S ≤ r) : x ∈ Metric.cthickening r S :=
  (mem_cthickening_iff_infDist_le hr hS).mpr hx

end ThickeningBridge

section HolderianErrorBound

variable {X : Type*} [PseudoMetricSpace X]

/-- **Hölderian error bound** for `L : X → ℝ` around a target set `Θ : Set X` with global lower
bound `L_min`, scale `η > 0`, exponent `ν > 0`, and sublevel threshold `L_inf > 0`.

Note that when `Θ = ∅`, `Metric.infDist x ∅ = 0` by Mathlib convention, so geometric
consequences such as `mem_cthickening_of_sub_le` assume `Θ.Nonempty`. -/
@[expose] def HasHolderianErrorBound (L : X → ℝ) (Θ : Set X) (L_min η ν L_inf : ℝ) : Prop :=
  0 < η ∧ 0 < ν ∧ 0 < L_inf ∧ (∀ x : X, L_min ≤ L x) ∧
    ∀ x : X, L x - L_min ≤ L_inf → Metric.infDist x Θ ≤ η⁻¹ * (L x - L_min) ^ ν

/-- Definitional unfolding of `PaperLib.Optimization.HasHolderianErrorBound`. -/
theorem hasHolderianErrorBound_def (L : X → ℝ) (Θ : Set X) (L_min η ν L_inf : ℝ) :
    HasHolderianErrorBound L Θ L_min η ν L_inf =
      (0 < η ∧ 0 < ν ∧ 0 < L_inf ∧ (∀ x : X, L_min ≤ L x) ∧
        ∀ x : X, L x - L_min ≤ L_inf → Metric.infDist x Θ ≤ η⁻¹ * (L x - L_min) ^ ν) := rfl

/-- Characterization of `PaperLib.Optimization.HasHolderianErrorBound`. -/
theorem hasHolderianErrorBound_iff {L : X → ℝ} {Θ : Set X} {L_min η ν L_inf : ℝ} :
    HasHolderianErrorBound L Θ L_min η ν L_inf ↔
      0 < η ∧ 0 < ν ∧ 0 < L_inf ∧ (∀ x : X, L_min ≤ L x) ∧
        ∀ x : X, L x - L_min ≤ L_inf → Metric.infDist x Θ ≤ η⁻¹ * (L x - L_min) ^ ν := Iff.rfl

/-- Positivity of the scaling constant `η` in a Hölderian error bound. -/
theorem HasHolderianErrorBound.eta_pos {L : X → ℝ} {Θ : Set X} {L_min η ν L_inf : ℝ}
    (hL : HasHolderianErrorBound L Θ L_min η ν L_inf) : 0 < η :=
  hL.1

/-- Positivity of the Hölder exponent `ν` in a Hölderian error bound. -/
theorem HasHolderianErrorBound.nu_pos {L : X → ℝ} {Θ : Set X} {L_min η ν L_inf : ℝ}
    (hL : HasHolderianErrorBound L Θ L_min η ν L_inf) : 0 < ν :=
  hL.2.1

/-- Positivity of the sublevel threshold `L_inf` in a Hölderian error bound. -/
theorem HasHolderianErrorBound.sublevel_pos {L : X → ℝ} {Θ : Set X} {L_min η ν L_inf : ℝ}
    (hL : HasHolderianErrorBound L Θ L_min η ν L_inf) : 0 < L_inf :=
  hL.2.2.1

/-- Global lower-bound property `L_min ≤ L x` from a Hölderian error bound. -/
theorem HasHolderianErrorBound.le_apply {L : X → ℝ} {Θ : Set X} {L_min η ν L_inf : ℝ}
    (hL : HasHolderianErrorBound L Θ L_min η ν L_inf) (x : X) : L_min ≤ L x :=
  hL.2.2.2.1 x

/-- Distance-to-`Θ` inequality on the `L_inf`-sublevel set from a Hölderian error bound. -/
theorem HasHolderianErrorBound.infDist_le {L : X → ℝ} {Θ : Set X} {L_min η ν L_inf : ℝ}
    (hL : HasHolderianErrorBound L Θ L_min η ν L_inf) {x : X} (hx : L x - L_min ≤ L_inf) :
    Metric.infDist x Θ ≤ η⁻¹ * (L x - L_min) ^ ν :=
  hL.2.2.2.2 x hx

/-- A Hölderian error bound remains valid upon decreasing the positive scale constant `η`. -/
theorem HasHolderianErrorBound.mono_eta {L : X → ℝ} {Θ : Set X} {L_min η η' ν L_inf : ℝ}
    (hL : HasHolderianErrorBound L Θ L_min η ν L_inf) (hη' : 0 < η') (hle : η' ≤ η) :
    HasHolderianErrorBound L Θ L_min η' ν L_inf := by
  refine ⟨hη', hL.nu_pos, hL.sublevel_pos, hL.le_apply, fun x hx ↦ ?_⟩
  have hrpow : 0 ≤ (L x - L_min) ^ ν := Real.rpow_nonneg (sub_nonneg.mpr (hL.le_apply x)) ν
  have hinv : η⁻¹ ≤ η'⁻¹ := (inv_le_inv₀ hL.eta_pos hη').mpr hle
  exact (hL.infDist_le hx).trans (mul_le_mul_of_nonneg_right hinv hrpow)

/-- A Hölderian error bound remains valid upon shrinking the positive sublevel threshold
`L_inf`. -/
theorem HasHolderianErrorBound.mono_sublevel {L : X → ℝ} {Θ : Set X}
    {L_min η ν L_inf L_inf' : ℝ} (hL : HasHolderianErrorBound L Θ L_min η ν L_inf)
    (hL_inf' : 0 < L_inf') (hle : L_inf' ≤ L_inf) :
    HasHolderianErrorBound L Θ L_min η ν L_inf' :=
  ⟨hL.eta_pos, hL.nu_pos, hL_inf', hL.le_apply, fun _ hx ↦ hL.infDist_le (hx.trans hle)⟩

/-- A Hölderian error bound remains valid upon enlarging a nonempty target set `Θ ⊆ Θ'`. -/
theorem HasHolderianErrorBound.mono_set {L : X → ℝ} {Θ Θ' : Set X} {L_min η ν L_inf : ℝ}
    (hL : HasHolderianErrorBound L Θ L_min η ν L_inf) (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Θ') :
    HasHolderianErrorBound L Θ' L_min η ν L_inf :=
  ⟨hL.eta_pos, hL.nu_pos, hL.sublevel_pos, hL.le_apply,
    fun _ hx ↦ (Metric.infDist_le_infDist_of_subset hsub hΘ).trans (hL.infDist_le hx)⟩

/-- Under a Hölderian error bound, any point in the sublevel set
`L x - L_min ≤ min L_inf ((η * r) ^ (1 / ν))` lies in the closed `r`-thickening of `Θ`. -/
theorem HasHolderianErrorBound.mem_cthickening_of_sub_le {L : X → ℝ} {Θ : Set X}
    {L_min η ν L_inf r : ℝ} (hL : HasHolderianErrorBound L Θ L_min η ν L_inf)
    (hr : 0 < r) (hΘ : Θ.Nonempty) {x : X}
    (hx : L x - L_min ≤ min L_inf ((η * r) ^ (1 / ν))) :
    x ∈ Metric.cthickening r Θ := by
  rcases hL with ⟨hη, hν, _, hmin, hbound⟩
  have h1 : L x - L_min ≤ L_inf := hx.trans (min_le_left _ _)
  have h2 : L x - L_min ≤ (η * r) ^ (1 / ν) := hx.trans (min_le_right _ _)
  have hdist : Metric.infDist x Θ ≤ η⁻¹ * (L x - L_min) ^ ν := hbound x h1
  have hrpow : (L x - L_min) ^ ν ≤ η * r := by
    have hpow := Real.rpow_le_rpow (sub_nonneg.mpr (hmin x)) h2 hν.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν.ne', Real.rpow_one] at hpow
    exact hpow
  have hle_r : Metric.infDist x Θ ≤ r := by
    calc
      Metric.infDist x Θ ≤ η⁻¹ * (L x - L_min) ^ ν := hdist
      _ ≤ η⁻¹ * (η * r) := mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr hη.le)
      _ = r := inv_mul_cancel_left₀ hη.ne' r
  exact (mem_cthickening_iff_infDist_le hr.le hΘ).mpr hle_r

/-- Contrapositive exterior level-gap bound: points outside `Metric.cthickening r Θ` satisfy
`min L_inf ((η * r) ^ (1 / ν)) < L x - L_min`. -/
theorem HasHolderianErrorBound.sub_gt_of_notMem_cthickening {L : X → ℝ} {Θ : Set X}
    {L_min η ν L_inf r : ℝ} (hL : HasHolderianErrorBound L Θ L_min η ν L_inf)
    (hr : 0 < r) (hΘ : Θ.Nonempty) {x : X} (hx : x ∉ Metric.cthickening r Θ) :
    min L_inf ((η * r) ^ (1 / ν)) < L x - L_min := by
  by_contra hle
  exact hx (hL.mem_cthickening_of_sub_le hr hΘ (not_lt.mp hle))

/-- On a closed nonempty set `Θ`, any point attaining `L x ≤ L_min` under a Hölderian error bound
belongs to `Θ`. -/
theorem HasHolderianErrorBound.mem_of_le_min {L : X → ℝ} {Θ : Set X}
    {L_min η ν L_inf : ℝ} (hL : HasHolderianErrorBound L Θ L_min η ν L_inf)
    (hΘ_closed : IsClosed Θ) (hΘ : Θ.Nonempty) {x : X} (hx : L x ≤ L_min) :
    x ∈ Θ := by
  rcases hL with ⟨_, hν, hL_inf, hmin, hbound⟩
  have heq : L x - L_min = 0 := le_antisymm (sub_nonpos.mpr hx) (sub_nonneg.mpr (hmin x))
  have hle : Metric.infDist x Θ ≤ 0 := by
    have hb := hbound x (by rw [heq]; exact hL_inf.le)
    rw [heq, Real.zero_rpow hν.ne', mul_zero] at hb
    exact hb
  have h0 : Metric.infDist x Θ = 0 := le_antisymm hle Metric.infDist_nonneg
  exact hΘ_closed.closure_eq ▸ (hΘ_closed.mem_iff_infDist_zero hΘ).mpr h0

end HolderianErrorBound

section UniformInverseContinuity

variable {X : Type*} [PseudoMetricSpace X]

/-- **Uniform inverse continuity near `Θ`**: for every thickening radius `r_G ∈ (0, R_G]`, there
is a minimizer `θTilde` of `G` over `Metric.cthickening r_G Θ` lying in
`Metric.closedBall θStar r_G` and satisfying the uniform Hölder growth bound with constants
`η_G, ν_G, G_inf > 0`. -/
@[expose] def HasUniformInverseContinuityOn (G : X → ℝ) (Θ : Set X) (θStar : X)
    (R_G η_G ν_G G_inf : ℝ) : Prop :=
  0 < R_G ∧ 0 < η_G ∧ 0 < ν_G ∧ 0 < G_inf ∧
    ∀ r_G : ℝ, 0 < r_G → r_G ≤ R_G →
      ∃ θTilde : X, θTilde ∈ Metric.closedBall θStar r_G ∧
        θTilde ∈ Metric.cthickening r_G Θ ∧ IsMinOn G (Metric.cthickening r_G Θ) θTilde ∧
        ∀ θ ∈ Metric.cthickening r_G Θ, G θ - G θTilde ≤ G_inf →
          dist θ θTilde ≤ η_G⁻¹ * (G θ - G θTilde) ^ ν_G

/-- Definitional unfolding of `PaperLib.Optimization.HasUniformInverseContinuityOn`. -/
theorem hasUniformInverseContinuityOn_def (G : X → ℝ) (Θ : Set X) (θStar : X)
    (R_G η_G ν_G G_inf : ℝ) :
    HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf =
      (0 < R_G ∧ 0 < η_G ∧ 0 < ν_G ∧ 0 < G_inf ∧
        ∀ r_G : ℝ, 0 < r_G → r_G ≤ R_G →
          ∃ θTilde : X, θTilde ∈ Metric.closedBall θStar r_G ∧
            θTilde ∈ Metric.cthickening r_G Θ ∧ IsMinOn G (Metric.cthickening r_G Θ) θTilde ∧
            ∀ θ ∈ Metric.cthickening r_G Θ, G θ - G θTilde ≤ G_inf →
              dist θ θTilde ≤ η_G⁻¹ * (G θ - G θTilde) ^ ν_G) := rfl

/-- Characterization of `PaperLib.Optimization.HasUniformInverseContinuityOn`. -/
theorem hasUniformInverseContinuityOn_iff {G : X → ℝ} {Θ : Set X} {θStar : X}
    {R_G η_G ν_G G_inf : ℝ} :
    HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf ↔
      0 < R_G ∧ 0 < η_G ∧ 0 < ν_G ∧ 0 < G_inf ∧
        ∀ r_G : ℝ, 0 < r_G → r_G ≤ R_G →
          ∃ θTilde : X, θTilde ∈ Metric.closedBall θStar r_G ∧
            θTilde ∈ Metric.cthickening r_G Θ ∧ IsMinOn G (Metric.cthickening r_G Θ) θTilde ∧
            ∀ θ ∈ Metric.cthickening r_G Θ, G θ - G θTilde ≤ G_inf →
              dist θ θTilde ≤ η_G⁻¹ * (G θ - G θTilde) ^ ν_G := Iff.rfl

/-- Positivity of the radius threshold `R_G` in uniform inverse continuity. -/
theorem HasUniformInverseContinuityOn.radius_pos {G : X → ℝ} {Θ : Set X} {θStar : X}
    {R_G η_G ν_G G_inf : ℝ} (hG : HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf) :
    0 < R_G :=
  hG.1

/-- Positivity of the scaling constant `η_G` in uniform inverse continuity. -/
theorem HasUniformInverseContinuityOn.eta_pos {G : X → ℝ} {Θ : Set X} {θStar : X}
    {R_G η_G ν_G G_inf : ℝ} (hG : HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf) :
    0 < η_G :=
  hG.2.1

/-- Positivity of the Hölder exponent `ν_G` in uniform inverse continuity. -/
theorem HasUniformInverseContinuityOn.nu_pos {G : X → ℝ} {Θ : Set X} {θStar : X}
    {R_G η_G ν_G G_inf : ℝ} (hG : HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf) :
    0 < ν_G :=
  hG.2.2.1

/-- Positivity of the objective-gap threshold `G_inf` in uniform inverse continuity. -/
theorem HasUniformInverseContinuityOn.gap_pos {G : X → ℝ} {Θ : Set X} {θStar : X}
    {R_G η_G ν_G G_inf : ℝ} (hG : HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf) :
    0 < G_inf :=
  hG.2.2.2.1

/-- Existence of a localized minimizer with Hölder growth on `Metric.cthickening r_G Θ` for
every `r_G ∈ (0, R_G]`. -/
theorem HasUniformInverseContinuityOn.exists_minimizer {G : X → ℝ} {Θ : Set X} {θStar : X}
    {R_G η_G ν_G G_inf r_G : ℝ}
    (hG : HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf)
    (hr0 : 0 < r_G) (hrR : r_G ≤ R_G) :
    ∃ θTilde : X, θTilde ∈ Metric.closedBall θStar r_G ∧
      θTilde ∈ Metric.cthickening r_G Θ ∧ IsMinOn G (Metric.cthickening r_G Θ) θTilde ∧
      ∀ θ ∈ Metric.cthickening r_G Θ, G θ - G θTilde ≤ G_inf →
        dist θ θTilde ≤ η_G⁻¹ * (G θ - G θTilde) ^ ν_G :=
  hG.2.2.2.2 r_G hr0 hrR

/-- Uniform inverse continuity remains valid upon shrinking the radius threshold `R_G`. -/
theorem HasUniformInverseContinuityOn.mono_radius {G : X → ℝ} {Θ : Set X} {θStar : X}
    {R_G R_G' η_G ν_G G_inf : ℝ}
    (hG : HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf)
    (hR' : 0 < R_G') (hle : R_G' ≤ R_G) :
    HasUniformInverseContinuityOn G Θ θStar R_G' η_G ν_G G_inf :=
  ⟨hR', hG.eta_pos, hG.nu_pos, hG.gap_pos,
    fun _ hr0 hrR ↦ hG.exists_minimizer hr0 (hrR.trans hle)⟩

/-- Uniform inverse continuity remains valid upon decreasing the positive scale `η_G`. -/
theorem HasUniformInverseContinuityOn.mono_eta {G : X → ℝ} {Θ : Set X} {θStar : X}
    {R_G η_G η_G' ν_G G_inf : ℝ}
    (hG : HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf)
    (hη' : 0 < η_G') (hle : η_G' ≤ η_G) :
    HasUniformInverseContinuityOn G Θ θStar R_G η_G' ν_G G_inf := by
  refine ⟨hG.radius_pos, hη', hG.nu_pos, hG.gap_pos, fun r_G hr0 hrR ↦ ?_⟩
  rcases hG.exists_minimizer hr0 hrR with ⟨θTilde, hball, hthick, hmin, hinv⟩
  refine ⟨θTilde, hball, hthick, hmin, fun θ hθ hle_inf ↦ ?_⟩
  have hrpow : 0 ≤ (G θ - G θTilde) ^ ν_G :=
    Real.rpow_nonneg (sub_nonneg.mpr (hmin hθ)) ν_G
  have hinv_le : η_G⁻¹ ≤ η_G'⁻¹ := (inv_le_inv₀ hG.eta_pos hη').mpr hle
  exact (hinv θ hθ hle_inf).trans (mul_le_mul_of_nonneg_right hinv_le hrpow)

/-- Uniform inverse continuity remains valid upon shrinking the positive gap threshold `G_inf`. -/
theorem HasUniformInverseContinuityOn.mono_gap {G : X → ℝ} {Θ : Set X} {θStar : X}
    {R_G η_G ν_G G_inf G_inf' : ℝ}
    (hG : HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf)
    (hG' : 0 < G_inf') (hle : G_inf' ≤ G_inf) :
    HasUniformInverseContinuityOn G Θ θStar R_G η_G ν_G G_inf' := by
  refine ⟨hG.radius_pos, hG.eta_pos, hG.nu_pos, hG', fun r_G hr0 hrR ↦ ?_⟩
  rcases hG.exists_minimizer hr0 hrR with ⟨θTilde, hball, hthick, hmin, hinv⟩
  exact ⟨θTilde, hball, hthick, hmin, fun θ hθ hle_inf ↦ hinv θ hθ (hle_inf.trans hle)⟩

/-- Exterior objective-gap estimate for points inside a set `S` lying strictly outside a ball of
radius `η⁻¹ * gap ^ ν` around a minimizer `θTilde` of `G` on `S` satisfying a local Hölder
growth bound. -/
theorem sub_gt_of_dist_gt_on {G : X → ℝ} {S : Set X} {θTilde : X}
    {η ν G_inf gap : ℝ} (hη : 0 < η) (hν : 0 < ν)
    (hmin : IsMinOn G S θTilde)
    (hinv : ∀ θ ∈ S, G θ - G θTilde ≤ G_inf →
      dist θ θTilde ≤ η⁻¹ * (G θ - G θTilde) ^ ν)
    (hgap_le : gap ≤ G_inf)
    {θ : X} (hθ : θ ∈ S)
    (hdist : η⁻¹ * gap ^ ν < dist θ θTilde) :
    gap < G θ - G θTilde := by
  by_contra hle
  have hgap' : G θ - G θTilde ≤ gap := not_lt.mp hle
  have hle_inf : G θ - G θTilde ≤ G_inf := hgap'.trans hgap_le
  have hbound : dist θ θTilde ≤ η⁻¹ * (G θ - G θTilde) ^ ν := hinv θ hθ hle_inf
  have hmin_le : 0 ≤ G θ - G θTilde := sub_nonneg.mpr (hmin hθ)
  have hrpow : (G θ - G θTilde) ^ ν ≤ gap ^ ν := Real.rpow_le_rpow hmin_le hgap' hν.le
  have hcontra : dist θ θTilde ≤ η⁻¹ * gap ^ ν :=
    hbound.trans (mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr hη.le))
  linarith

/-- Exterior objective-gap estimate for points inside `Metric.cthickening r_G Θ` lying strictly
outside a ball of radius `η_G⁻¹ * gap ^ ν_G` around the thickened minimizer `θTilde`. -/
theorem HasUniformInverseContinuityOn.sub_gt_of_dist_gt {G : X → ℝ} {Θ : Set X} {θTilde : X}
    {η_G ν_G G_inf r_G gap : ℝ}
    (hG_pos : 0 < η_G ∧ 0 < ν_G ∧ 0 < G_inf)
    (hmin : IsMinOn G (Metric.cthickening r_G Θ) θTilde)
    (hinv : ∀ θ ∈ Metric.cthickening r_G Θ, G θ - G θTilde ≤ G_inf →
      dist θ θTilde ≤ η_G⁻¹ * (G θ - G θTilde) ^ ν_G)
    (hgap_le : gap ≤ G_inf)
    {θ : X} (hθ : θ ∈ Metric.cthickening r_G Θ)
    (hdist : η_G⁻¹ * gap ^ ν_G < dist θ θTilde) :
    gap < G θ - G θTilde :=
  sub_gt_of_dist_gt_on hG_pos.1 hG_pos.2.1 hmin hinv hgap_le hθ hdist

end UniformInverseContinuity

section Witnesses

/-- Concrete Hölderian error bound witness: `L x = (x - a) ^ 2` around `Θ = {a}` on `ℝ`
satisfies `HasHolderianErrorBound (fun x ↦ (x - a) ^ 2) {a} 0 1 (1 / 2) 1`. -/
theorem hasHolderianErrorBound_sub_sq (a : ℝ) :
    HasHolderianErrorBound (fun x : ℝ ↦ (x - a) ^ 2) {a} 0 1 (1 / 2) 1 := by
  refine ⟨one_pos, by norm_num, one_pos, fun x ↦ sq_nonneg _, fun x _ ↦ ?_⟩
  rw [inv_one, one_mul, sub_zero, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  have hdist : Metric.infDist x ({a} : Set ℝ) = dist x a := Metric.infDist_singleton
  rw [hdist, Real.dist_eq]

/-- Concrete uniform inverse-continuity witness on a non-singleton set: on `ℝ`, with
`Θ = Set.Icc (-1 : ℝ) 1`, `G x = |x|`, and `θStar = 0`, `HasUniformInverseContinuityOn` holds
with `R_G = 1, η_G = 1, ν_G = 1, G_inf = 1` (taking `θTilde = 0`). -/
theorem hasUniformInverseContinuityOn_abs_Icc :
    HasUniformInverseContinuityOn (fun x : ℝ ↦ |x|) (Set.Icc (-1 : ℝ) 1) 0 1 1 1 1 := by
  refine ⟨one_pos, one_pos, one_pos, one_pos, fun r_G hr0 _ ↦ ?_⟩
  refine ⟨0, Metric.mem_closedBall_self hr0.le,
    Metric.self_subset_cthickening (Set.Icc (-1 : ℝ) 1) (by norm_num), fun θ _ ↦ ?_, fun θ _ _ ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, abs_zero, abs_nonneg]
  · simp only [abs_zero, sub_zero, Real.dist_eq, inv_one, Real.rpow_one, one_mul, le_refl]

/-- Failure of a Hölderian error bound on a bounded plateau: for `L x = min (x ^ 2) 1` around `{0}`
and `L_inf = 2`, points `|x| > 1` satisfy `L x - 0 = 1 ≤ 2` while `infDist x {0} = |x|` grows
unboundedly. -/
theorem not_hasHolderianErrorBound_trunc_sq :
    ¬ ∃ η ν : ℝ, HasHolderianErrorBound (fun x : ℝ ↦ min (x ^ 2) 1) {0} 0 η ν 2 := by
  rintro ⟨η, ν, hη, _, _, _, hbound⟩
  set x : ℝ := η⁻¹ * 1 ^ ν + 1
  have hx_le : min (x ^ 2) 1 - 0 ≤ 2 := by
    have : min (x ^ 2) 1 ≤ 1 := min_le_right _ _
    linarith
  have hcontra := hbound x hx_le
  dsimp only at hcontra
  have hmin1 : min (x ^ 2) 1 = 1 := by
    have hx1 : 1 ≤ x := by
      have : 0 ≤ η⁻¹ * (1 : ℝ) ^ ν := by positivity
      linarith
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    exact min_eq_right hx2
  rw [hmin1, sub_zero, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs] at hcontra
  have hx_pos : 0 ≤ x := by positivity
  rw [abs_of_nonneg hx_pos] at hcontra
  linarith

end Witnesses

end PaperLib.Optimization
