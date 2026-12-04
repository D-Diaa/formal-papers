/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-Step Piecewise-Constant Neumann Sturm–Liouville Spectral Analysis

This module develops the exact spectral, eigenfunction, monotonicity, and asymptotic theory for
the piecewise-constant one-dimensional Neumann Sturm–Liouville eigenvalue problem on `[0, 1]`
with two-step potential `ρ(t) = z` on `[0, p]` and `ρ(t) = Z` on `(p, 1]`, modeling
`(a^2 / 2) u'' - ρ u = ν u` with `u'(0) = u'(1) = 0` and `C¹` interface matching at `t = p`:

1. **Two-step potential, solution predicate, and scaling**: `ODE.twoStepPotential`,
   `ODE.IsTwoStepNeumannSol`, and the scaling equivalence `ODE.isTwoStepNeumannSol_rescaled_iff`
   relating `[0, τ]` with diffusion `a * τ` to `[0, 1]` with diffusion `a`.
2. **Exact `C¹` eigenfunction classification**: explicit characteristic function
   `ODE.twoStepCharFn` and eigenfunction `ODE.twoStepEigenfunction` on `(-Z, -z)`, uniqueness
   of `u 0 = 0` trivial solutions, the full `iff` classification
   `ODE.isTwoStepNeumannSol_iff_twoStepCharFn`, nonexistence for `ν ≥ -z`
   (`ODE.eq_zero_of_isTwoStepNeumannSol_of_le_neg`), and trigonometric classification for `ν < -Z`
   (`ODE.isTwoStepNeumannSol_lt_iff`).
3. **Singularities, monotonicity, and dominant eigenvalue**: singularities
   `ODE.twoStepSingularity`, strict monotonicity of `ODE.twoStepCharFn` on every
   singularity-free subinterval of `(-Z, -z)` (including
   `Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z)`),
   existence and uniqueness of `ODE.dominantEigenvalue`, proof that it is the strictly largest
   eigenvalue admitting a nontrivial solution, and positivity of `ODE.twoStepEigenfunction` on
   `[0, 1]`.
4. **Limiting properties of the dominant eigenvalue**: `ODE.dominantEigenvalue_mem_Ioo`,
   `ODE.tendsto_dominantEigenvalue_p_zero`, `ODE.tendsto_dominantEigenvalue_a_zero`, and
   `ODE.tendsto_dominantEigenvalue_a_atTop`.
5. **Nontrivial witnesses**: concrete active and negative witnesses for
   `z = 2`, `Z = 40`, `p = 1 / 4`, `a = 1`.

## Main declarations

* `ODE.twoStepPotential`, `ODE.twoStepPotential_def`, `ODE.twoStepPotential_of_le`,
  `ODE.twoStepPotential_of_gt`.
* `ODE.IsTwoStepNeumannSol`, `ODE.isTwoStepNeumannSol_def`, `ODE.isTwoStepNeumannSol_iff`,
  `ODE.isTwoStepNeumannSol_rescaled_iff`.
* `ODE.twoStepLeftFreq`, `ODE.twoStepLeftFreq_def`, `ODE.twoStepRightRate`,
  `ODE.twoStepRightRate_def`, `ODE.twoStepCharFn`, `ODE.twoStepCharFn_def`,
  `ODE.twoStepEigenfunction`, `ODE.twoStepEigenfunction_def`, `ODE.twoStepEigenfunction_zero`,
  `ODE.twoStepEigenfunction_of_le`, `ODE.twoStepEigenfunction_of_gt`,
  `ODE.twoStepEigenfunction_at_p`, `ODE.isTwoStepNeumannSol_of_eq_zero`,
  `ODE.isTwoStepNeumannSol_iff_twoStepCharFn`, `ODE.eq_zero_of_isTwoStepNeumannSol_of_le_neg`,
  `ODE.twoStepSubCharFn`, `ODE.twoStepSubCharFn_def`, `ODE.twoStepSubEigenfunction`,
  `ODE.twoStepSubEigenfunction_def`, `ODE.isTwoStepNeumannSol_lt_iff`.
* `ODE.twoStepSingularity`, `ODE.twoStepSingularity_def`, `ODE.twoStepSingularity_lt_neg`,
  `ODE.strictMonoOn_twoStepCharFn_of_mem_singularityFree`, `ODE.strictMonoOn_twoStepCharFn_I0`,
  `ODE.unique_twoStepCharFn_eq_zero_of_singularityFree`, `ODE.exists_dominantEigenvalue`,
  `ODE.dominantEigenvalue`, `ODE.dominantEigenvalue_def`, `ODE.dominantEigenvalue_spec`,
  `ODE.dominantEigenvalue_unique`, `ODE.isTwoStepNeumannSol_dominantEigenvalue`,
  `ODE.le_dominantEigenvalue_of_isTwoStepNeumannSol`, `ODE.twoStepEigenfunction_pos_of_dominant`.
* `ODE.dominantEigenvalue_mem_Ioo`, `ODE.tendsto_dominantEigenvalue_p_zero`,
  `ODE.tendsto_dominantEigenvalue_a_zero`, `ODE.tendsto_dominantEigenvalue_a_atTop`.
* `ODE.dominantEigenvalue_witness_mem_Ioo`, `ODE.twoStepEigenfunction_witness_pos`,
  `ODE.not_nontrivial_isTwoStepNeumannSol_ge_neg_witness`.
-/

@[expose] public section

open Filter Set Topology

namespace ODE

/-! ## 1. Two-Step Potential, Solution Predicate, and Scaling -/

section PotentialAndPredicate

/-- Two-step potential equal to `z` on `(-∞, p]` and `Z` on `(p, ∞)`. -/
noncomputable def twoStepPotential (z Z p t : ℝ) : ℝ := if t ≤ p then z else Z

/-- Defining formula for `ODE.twoStepPotential`. -/
theorem twoStepPotential_def (z Z p t : ℝ) :
    twoStepPotential z Z p t = if t ≤ p then z else Z := rfl

@[simp, grind =]
theorem twoStepPotential_of_le {z Z p t : ℝ} (ht : t ≤ p) :
    twoStepPotential z Z p t = z := ite_eq_left_iff.mpr fun h ↦ (h ht).elim

@[simp, grind =]
theorem twoStepPotential_of_gt {z Z p t : ℝ} (ht : p < t) :
    twoStepPotential z Z p t = Z := ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim

/-- Predicate asserting that `u : ℝ → ℝ` is a `C¹` solution on `[0, 1]` of the two-step
Neumann Sturm–Liouville eigenvalue problem `(a^2 / 2) u'' - ρ u = ν u` with `u'(0) = u'(1) = 0`,
where `ρ` equals `z` on `[0, p]` and `Z` on `(p, 1]`. -/
def IsTwoStepNeumannSol (z Z p a ν : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 1) ∧
    ∃ u' : ℝ → ℝ, ContinuousOn u' (Icc 0 1) ∧
      (∀ t ∈ Icc 0 1, HasDerivWithinAt u (u' t) (Icc 0 1) t) ∧
      u' 0 = 0 ∧ u' 1 = 0 ∧
      (∀ t ∈ Ioo 0 p, HasDerivAt u' (2 * (ν + z) / a ^ 2 * u t) t) ∧
      (∀ t ∈ Ioo p 1, HasDerivAt u' (2 * (ν + Z) / a ^ 2 * u t) t)

/-- Defining formula for `ODE.IsTwoStepNeumannSol`. -/
theorem isTwoStepNeumannSol_def (z Z p a ν : ℝ) (u : ℝ → ℝ) :
    IsTwoStepNeumannSol z Z p a ν u =
      (ContinuousOn u (Icc 0 1) ∧
        ∃ u' : ℝ → ℝ, ContinuousOn u' (Icc 0 1) ∧
          (∀ t ∈ Icc 0 1, HasDerivWithinAt u (u' t) (Icc 0 1) t) ∧
          u' 0 = 0 ∧ u' 1 = 0 ∧
          (∀ t ∈ Ioo 0 p, HasDerivAt u' (2 * (ν + z) / a ^ 2 * u t) t) ∧
          (∀ t ∈ Ioo p 1, HasDerivAt u' (2 * (ν + Z) / a ^ 2 * u t) t)) := rfl

@[simp, grind =]
theorem isTwoStepNeumannSol_iff (z Z p a ν : ℝ) (u : ℝ → ℝ) :
    IsTwoStepNeumannSol z Z p a ν u ↔
      ContinuousOn u (Icc 0 1) ∧
        ∃ u' : ℝ → ℝ, ContinuousOn u' (Icc 0 1) ∧
          (∀ t ∈ Icc 0 1, HasDerivWithinAt u (u' t) (Icc 0 1) t) ∧
          u' 0 = 0 ∧ u' 1 = 0 ∧
          (∀ t ∈ Ioo 0 p, HasDerivAt u' (2 * (ν + z) / a ^ 2 * u t) t) ∧
          (∀ t ∈ Ioo p 1, HasDerivAt u' (2 * (ν + Z) / a ^ 2 * u t) t) := Iff.rfl

/-- Scaling equivalence between the two-step Neumann Sturm–Liouville problem on `[0, τ]` with
diffusion parameter `a * τ` and breakpoint `p * τ`, and the normalized problem on `[0, 1]` with
diffusion parameter `a` and breakpoint `p`, via `ũ(t) = u(t / τ)`. -/
theorem isTwoStepNeumannSol_rescaled_iff {z Z p a ν τ : ℝ} (hτ : 0 < τ) (u : ℝ → ℝ) :
    (ContinuousOn (fun t ↦ u (t / τ)) (Icc 0 τ) ∧
      ∃ v' : ℝ → ℝ, ContinuousOn v' (Icc 0 τ) ∧
        (∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun s ↦ u (s / τ)) (v' t) (Icc 0 τ) t) ∧
        v' 0 = 0 ∧ v' τ = 0 ∧
        (∀ t ∈ Ioo 0 (p * τ), HasDerivAt v' (2 * (ν + z) / (a * τ) ^ 2 * u (t / τ)) t) ∧
        (∀ t ∈ Ioo (p * τ) τ, HasDerivAt v' (2 * (ν + Z) / (a * τ) ^ 2 * u (t / τ)) t)) ↔
      IsTwoStepNeumannSol z Z p a ν u := by
  have hmul_maps : MapsTo (fun s : ℝ ↦ s * τ) (Icc 0 1) (Icc 0 τ) :=
    fun _ hs ↦ ⟨mul_nonneg hs.1 hτ.le, by nlinarith [hs.2]⟩
  have hdiv_maps : MapsTo (fun t : ℝ ↦ t / τ) (Icc 0 τ) (Icc 0 1) :=
    fun _ ht ↦ ⟨div_nonneg ht.1 hτ.le, (div_le_one hτ).mpr ht.2⟩
  constructor
  · rintro ⟨hu_cont, v', hv'_cont, hv', hv'0, hv'τ, hv'1, hv'2⟩
    refine ⟨(hu_cont.comp ((continuous_id.mul_const τ).continuousOn (s := Icc 0 1)) hmul_maps).congr
        fun s _ ↦ by simp [Function.comp_apply, mul_div_cancel_right₀ _ hτ.ne'],
      fun s ↦ τ * v' (s * τ),
      continuousOn_const.mul
        (hv'_cont.comp ((continuous_id.mul_const τ).continuousOn (s := Icc 0 1)) hmul_maps),
      fun s hs ↦ ?_, by simp [hv'0], by simp [hv'τ], fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hd2 : HasDerivWithinAt (fun x ↦ x * τ) τ (Icc 0 1) s := by
        simpa using ((hasDerivAt_id s).mul_const τ).hasDerivWithinAt
      exact (((hv' (s * τ) (hmul_maps hs)).comp s hd2 hmul_maps).congr
        (fun x _ ↦ by simp [Function.comp_apply, mul_div_cancel_right₀ _ hτ.ne'])
        (by simp [Function.comp_apply, mul_div_cancel_right₀ _ hτ.ne'])).congr_deriv (mul_comm _ _)
    · have hd2 : HasDerivAt (fun x ↦ x * τ) τ s := by simpa using (hasDerivAt_id s).mul_const τ
      refine ((hv'1 (s * τ) ⟨mul_pos hs.1 hτ, mul_lt_mul_of_pos_right hs.2 hτ⟩).comp s
        hd2 |>.const_mul τ).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hτ.ne']; field_simp [hτ.ne']
    · have hd2 : HasDerivAt (fun x ↦ x * τ) τ s := by simpa using (hasDerivAt_id s).mul_const τ
      refine ((hv'2 (s * τ) ⟨mul_lt_mul_of_pos_right hs.1 hτ,
        (mul_lt_iff_lt_one_left hτ).mpr hs.2⟩).comp s hd2 |>.const_mul τ).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hτ.ne']; field_simp [hτ.ne']
  · rintro ⟨hu_cont, u', hu'_cont, hu', hu'0, hu'1, hu'1', hu'2'⟩
    refine ⟨hu_cont.comp ((continuous_id.div_const τ).continuousOn (s := Icc 0 τ)) hdiv_maps,
      fun t ↦ u' (t / τ) / τ,
      (hu'_cont.comp ((continuous_id.div_const τ).continuousOn (s := Icc 0 τ))
        hdiv_maps).div_const τ, fun t ht ↦ ?_,
      by simp [hu'0], by simp [div_self hτ.ne', hu'1], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hd2 : HasDerivWithinAt (fun x ↦ x / τ) (1 / τ) (Icc 0 τ) t := by
        simpa using ((hasDerivAt_id t).div_const τ).hasDerivWithinAt
      exact ((hu' (t / τ) (hdiv_maps ht)).comp t hd2 hdiv_maps).congr_deriv (by ring)
    · exact (((hu'1' (t / τ) ⟨div_pos ht.1 hτ, (div_lt_iff₀ hτ).mpr ht.2⟩).comp t
        (by simpa using (hasDerivAt_id t).div_const τ) |>.div_const τ).congr_deriv
        (by field_simp [hτ.ne']))
    · exact (((hu'2' (t / τ) ⟨(lt_div_iff₀ hτ).mpr ht.1, (div_lt_one hτ).mpr ht.2⟩).comp t
        (by simpa using (hasDerivAt_id t).div_const τ) |>.div_const τ).congr_deriv
        (by field_simp [hτ.ne']))

end PotentialAndPredicate

/-! ## 2. ODE Uniqueness Helpers and Spectral Classification -/

section ODEHelpers

/-- Constant-function helper on `[c, d]` from zero within-derivative. -/
private lemma eq_of_hasDerivWithinAt_zero {c d t₀ : ℝ} {f : ℝ → ℝ} (ht₀ : t₀ ∈ Icc c d)
    (hf : ∀ t ∈ Icc c d, HasDerivWithinAt f 0 (Icc c d) t) {t : ℝ} (ht : t ∈ Icc c d) :
    f t = f t₀ := by
  have hle : ‖f t - f t₀‖ ≤ (0 : ℝ) * ‖t - t₀‖ :=
    (convex_Icc c d).norm_image_sub_le_of_norm_hasDerivWithin_le hf (fun _ _ ↦ by simp) ht₀ ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hle

/-- Uniqueness for `y'' = -κ^2 * y` on `[c, d]` from `y t₀ = 0` and `y' t₀ = 0`. -/
private lemma eqOn_zero_Icc_of_second_order_neg {c d t₀ κ : ℝ} {y y' : ℝ → ℝ}
    (ht₀ : t₀ ∈ Icc c d)
    (hy : ∀ t ∈ Icc c d, HasDerivWithinAt y (y' t) (Icc c d) t)
    (hy' : ∀ t ∈ Icc c d, HasDerivWithinAt y' (-(κ ^ 2) * y t) (Icc c d) t)
    (hy0 : y t₀ = 0) (hy'0 : y' t₀ = 0) :
    EqOn y 0 (Icc c d) := by
  let E : ℝ → ℝ := fun t ↦ y' t * y' t + κ ^ 2 * (y t * y t)
  have hE_deriv : ∀ t ∈ Icc c d, HasDerivWithinAt E 0 (Icc c d) t := fun t ht ↦
    (((hy' t ht).mul (hy' t ht)).add (((hy t ht).mul (hy t ht)).const_mul (κ ^ 2))).congr_deriv
      (by ring)
  have hy'_zero : ∀ t ∈ Icc c d, y' t = 0 := fun t ht ↦ by
    have htE : E t = 0 :=
      (eq_of_hasDerivWithinAt_zero ht₀ hE_deriv ht).trans (by simp [E, hy0, hy'0])
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (κ * y t), sq_nonneg (y' t), htE])
  intro t ht
  exact (eq_of_hasDerivWithinAt_zero ht₀
    (fun s hs ↦ by simpa [hy'_zero s hs] using hy s hs) ht).trans hy0

/-- Uniqueness for `y'' = ω^2 * y` on `[c, d]` from `y t₀ = 0` and `y' t₀ = 0`. -/
private lemma eqOn_zero_Icc_of_second_order_pos {c d t₀ ω : ℝ} {y y' : ℝ → ℝ}
    (ht₀ : t₀ ∈ Icc c d)
    (hy : ∀ t ∈ Icc c d, HasDerivWithinAt y (y' t) (Icc c d) t)
    (hy' : ∀ t ∈ Icc c d, HasDerivWithinAt y' (ω ^ 2 * y t) (Icc c d) t)
    (hy0 : y t₀ = 0) (hy'0 : y' t₀ = 0) :
    EqOn y 0 (Icc c d) := by
  have hcomb : ∀ sgn : ℝ, sgn ^ 2 = 1 → ∀ t ∈ Icc c d, y' t + sgn * ω * y t = 0 := by
    intro sgn hsgn t ht
    let g : ℝ → ℝ := fun x ↦ Real.exp (-(sgn * ω) * x) * (y' x + sgn * ω * y x)
    have hg_deriv : ∀ x ∈ Icc c d, HasDerivWithinAt g 0 (Icc c d) x := fun x hx ↦ by
      have he : HasDerivWithinAt (fun r ↦ Real.exp (-(sgn * ω) * r))
          (-(sgn * ω) * Real.exp (-(sgn * ω) * x)) (Icc c d) x :=
        (((Real.hasDerivAt_exp (-(sgn * ω) * x)).comp x
          ((hasDerivAt_id x).const_mul (-(sgn * ω)))).congr_deriv (by ring)).hasDerivWithinAt
      refine (he.mul ((hy' x hx).fun_add ((hy x hx).const_mul (sgn * ω)))).congr_deriv ?_
      have hsgn2 : (sgn * ω) ^ 2 = ω ^ 2 := by rw [mul_pow, hsgn, one_mul]
      linear_combination -(Real.exp (-(sgn * ω) * x) * y x) * hsgn2
    have hgt : g t = 0 :=
      (eq_of_hasDerivWithinAt_zero ht₀ hg_deriv ht).trans (by simp [g, hy0, hy'0])
    exact (mul_eq_zero.mp hgt).resolve_left (Real.exp_pos _).ne'
  have hy'_zero : ∀ t ∈ Icc c d, y' t = 0 := fun t ht ↦ by
    linarith [hcomb 1 (by norm_num) t ht, hcomb (-1) (by norm_num) t ht]
  intro t ht
  exact (eq_of_hasDerivWithinAt_zero ht₀
    (fun s hs ↦ by simpa [hy'_zero s hs] using hy s hs) ht).trans hy0

/-- Uniqueness for `y'' = c_coeff * y` on `[c, d]` from `y t₀ = 0` and `y' t₀ = 0`. -/
private lemma eqOn_zero_Icc_of_second_order {c d t₀ c_coeff : ℝ} {y y' : ℝ → ℝ}
    (ht₀ : t₀ ∈ Icc c d)
    (hy : ∀ t ∈ Icc c d, HasDerivWithinAt y (y' t) (Icc c d) t)
    (hy' : ∀ t ∈ Icc c d, HasDerivWithinAt y' (c_coeff * y t) (Icc c d) t)
    (hy0 : y t₀ = 0) (hy'0 : y' t₀ = 0) :
    EqOn y 0 (Icc c d) := by
  by_cases hc : 0 ≤ c_coeff
  · exact eqOn_zero_Icc_of_second_order_pos (ω := Real.sqrt c_coeff) ht₀ hy
      (fun t ht ↦ by simpa [Real.sq_sqrt hc] using hy' t ht) hy0 hy'0
  · exact eqOn_zero_Icc_of_second_order_neg (κ := Real.sqrt (-c_coeff)) ht₀ hy
      (fun t ht ↦ by simpa [Real.sq_sqrt (by linarith : 0 ≤ -c_coeff)] using hy' t ht) hy0 hy'0

/-- Upgrading `HasDerivAt` on `(c, d)` plus continuity on `[c, d]` to `HasDerivWithinAt` on
`[c, d]`. -/
private lemma hasDerivWithinAt_Icc_of_Ioo {c d c_coeff : ℝ} {y y' : ℝ → ℝ}
    (hcd : c < d) (hy_cont : ContinuousOn y (Icc c d)) (hy'_cont : ContinuousOn y' (Icc c d))
    (hy' : ∀ t ∈ Ioo c d, HasDerivAt y' (c_coeff * y t) t) :
    ∀ t ∈ Icc c d, HasDerivWithinAt y' (c_coeff * y t) (Icc c d) t := by
  let F : ℝ → ℝ := fun t ↦ c_coeff * y t
  have hF_cont : ContinuousOn F (Icc c d) := continuousOn_const.mul hy_cont
  intro t ht
  by_cases htc : t = c
  · rw [htc, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousWithinAt_iff.mp (hF_cont c ⟨le_rfl, hcd.le⟩) ε hε
    refine ⟨min δ (d - c), lt_min hδ (sub_pos.mpr hcd), fun x hx hdist ↦ ?_⟩
    have hcx : c < x := lt_of_le_of_ne hx.1.1 (Ne.symm (by simpa using hx.2))
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope y' (f' := F) hcx
      (hy'_cont.mono (Icc_subset_Icc_right hx.1.2)) fun s hs ↦ hy' s ⟨hs.1, hs.2.trans_le hx.1.2⟩
    have hxc : x - c < min δ (d - c) := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.1)] using hdist
    have hξ_dist : dist ξ c < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      exact lt_of_lt_of_le (by linarith [hξ.2]) (min_le_left _ _)
    simpa [slope_def_field, hξ_eq, F] using hFδ ⟨hξ.1.le, hξ.2.le.trans hx.1.2⟩ hξ_dist
  · by_cases htd : t = d
    · rw [htd, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousWithinAt_iff.mp (hF_cont d ⟨hcd.le, le_rfl⟩) ε hε
      refine ⟨min δ (d - c), lt_min hδ (sub_pos.mpr hcd), fun x hx hdist ↦ ?_⟩
      have hxd : x < d := lt_of_le_of_ne hx.1.2 (by simpa using hx.2)
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope y' (f' := F) hxd
        (hy'_cont.mono (Icc_subset_Icc_left hx.1.1)) fun s hs ↦ hy' s ⟨hx.1.1.trans_lt hs.1, hs.2⟩
      have hdx : d - x < min δ (d - c) := by
        have h1 : |x - d| < min δ (d - c) := by simpa [Real.dist_eq] using hdist
        rwa [abs_of_neg (sub_neg.mpr hxd), neg_sub] at h1
      have hξ_dist : dist ξ d < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2), neg_sub]
        exact lt_of_lt_of_le (by linarith [hξ.1]) (min_le_left _ _)
      have hslope : slope y' d x = F ξ := by
        rw [slope_def_field, hξ_eq]
        field_simp [sub_ne_zero.mpr hxd.ne, sub_ne_zero.mpr hxd.ne']; ring
      simpa [hslope, F] using hFδ ⟨hx.1.1.trans hξ.1.le, hξ.2.le⟩ hξ_dist
    · exact (hy' t ⟨lt_of_le_of_ne ht.1 (Ne.symm htc), lt_of_le_of_ne ht.2 htd⟩).hasDerivWithinAt

/-- Two-interval uniqueness: if `(u, u')` solves `u'' = c₁ u` on `(0, p)` and `u'' = c₂ u` on
`(p, 1)` with `u 0 = 0` and `u' 0 = 0`, then `u = 0` on `[0, 1]`. -/
private lemma eqOn_zero_Icc_of_two_step {p c₁ c₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 1)) (hu'_cont : ContinuousOn u' (Icc 0 1))
    (hu : ∀ t ∈ Icc 0 1, HasDerivWithinAt u (u' t) (Icc 0 1) t)
    (hu'1 : ∀ t ∈ Ioo 0 p, HasDerivAt u' (c₁ * u t) t)
    (hu'2 : ∀ t ∈ Ioo p 1, HasDerivAt u' (c₂ * u t) t) (hu0 : u 0 = 0) (hu'0 : u' 0 = 0) :
    EqOn u 0 (Icc 0 1) := by
  have hsub1 : Icc 0 p ⊆ Icc 0 1 := Icc_subset_Icc_right hp1.le
  have hsub2 : Icc p 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hp0.le
  have hleft_zero : EqOn u 0 (Icc 0 p) := eqOn_zero_Icc_of_second_order ⟨le_rfl, hp0.le⟩
    (fun t ht ↦ (hu t (hsub1 ht)).mono hsub1)
    (hasDerivWithinAt_Icc_of_Ioo hp0 (hu_cont.mono hsub1) (hu'_cont.mono hsub1) hu'1) hu0 hu'0
  have hu_p : u p = 0 := hleft_zero ⟨hp0.le, le_rfl⟩
  have hu'_p : u' p = 0 := by
    have hud := (uniqueDiffOn_Icc hp0) p ⟨hp0.le, le_rfl⟩
    exact (((hu p (hsub1 ⟨hp0.le, le_rfl⟩)).mono hsub1).derivWithin hud).symm.trans
      (((hasDerivWithinAt_const p (Icc 0 p) (0 : ℝ)).congr
        (fun s hs ↦ hleft_zero hs) hu_p).derivWithin hud)
  have hright_zero : EqOn u 0 (Icc p 1) := eqOn_zero_Icc_of_second_order ⟨le_rfl, hp1.le⟩
    (fun t ht ↦ (hu t (hsub2 ht)).mono hsub2)
    (hasDerivWithinAt_Icc_of_Ioo hp1 (hu_cont.mono hsub2) (hu'_cont.mono hsub2) hu'2) hu_p hu'_p
  intro t ht
  rcases le_total t p with htp | hpt
  · exact hleft_zero ⟨ht.1, htp⟩
  · exact hright_zero ⟨hpt, ht.2⟩

/-- General piecewise `C¹` solution verification from two smooth branch functions `(uL, u'L)` and
`(uR, u'R)` matching in value and derivative at `t = p`. -/
private lemma isTwoStepNeumannSol_of_piecewise {z Z p a ν : ℝ} {u uL uR u'L u'R : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hu_eq : ∀ t ∈ Icc 0 1, u t = if t ≤ p then uL t else uR t)
    (huL_cont : Continuous uL) (huR_cont : Continuous uR)
    (hu'L_cont : Continuous u'L) (hu'R_cont : Continuous u'R)
    (hu_match : uL p = uR p) (hu'_match : u'L p = u'R p)
    (huL_d : ∀ t, HasDerivAt uL (u'L t) t) (huR_d : ∀ t, HasDerivAt uR (u'R t) t)
    (hu'L_d : ∀ t, HasDerivAt u'L (2 * (ν + z) / a ^ 2 * uL t) t)
    (hu'R_d : ∀ t, HasDerivAt u'R (2 * (ν + Z) / a ^ 2 * uR t) t)
    (h0 : u'L 0 = 0) (h1 : u'R 1 = 0) :
    IsTwoStepNeumannSol z Z p a ν u := by
  let u0 : ℝ → ℝ := fun t ↦ if t ≤ p then uL t else uR t
  let u' : ℝ → ℝ := fun t ↦ if t ≤ p then u'L t else u'R t
  have hu0_cont : Continuous u0 := Continuous.if_le huL_cont huR_cont
    continuous_id continuous_const (fun t ht ↦ by rw [ht, hu_match])
  have hu'_cont : Continuous u' := Continuous.if_le hu'L_cont hu'R_cont
    continuous_id continuous_const (fun t ht ↦ by rw [ht, hu'_match])
  have hu_eqOn_rev : EqOn u u0 (Icc 0 1) := fun t ht ↦ hu_eq t ht
  refine ⟨hu0_cont.continuousOn.congr hu_eqOn_rev, u', hu'_cont.continuousOn, ?_,
    by simp [u', hp0.le, h0], by simp [u', not_le.mpr hp1, h1], ?_, ?_⟩
  · intro t ht
    have hderiv_all : HasDerivAt u0 (u' t) t := by
      rcases lt_trichotomy t p with hlt | rfl | hgt
      · rw [show u' t = u'L t from ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
        exact (huL_d t).congr_of_eventuallyEq (Filter.mem_of_superset (Iio_mem_nhds hlt)
          fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ (h hx.le).elim)
      · have hu0_self : u0 t = uL t := ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim
        have hL : HasDerivWithinAt u0 (u'L t) (Iic t) t := ((huL_d t).hasDerivWithinAt).congr
          (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ (h hx).elim) hu0_self
        have hR : HasDerivWithinAt u0 (u'R t) (Ici t) t := ((huR_d t).hasDerivWithinAt).congr
          (fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hu0_self.trans hu_match)
            fun hxp ↦ ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hxp h).elim)
          (hu0_self.trans hu_match)
        rw [show u' t = u'L t from ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
        have hU := hL.union (by rwa [← hu'_match] at hR)
        rw [Iic_union_Ici] at hU; exact hU.hasDerivAt Filter.univ_mem
      · rw [show u' t = u'R t from ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim]
        exact (huR_d t).congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds hgt)
          fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim)
    exact hderiv_all.hasDerivWithinAt.congr hu_eqOn_rev (hu_eqOn_rev ht)
  · intro t ht
    rw [hu_eq t ⟨ht.1.le, ht.2.le.trans hp1.le⟩, ite_eq_left_iff.mpr fun h ↦ (h ht.2.le).elim]
    exact (hu'L_d t).congr_of_eventuallyEq (Filter.mem_of_superset (Iio_mem_nhds ht.2)
      fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ (h hx.le).elim)
  · intro t ht
    rw [hu_eq t ⟨hp0.le.trans ht.1.le, ht.2.le⟩,
      ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht.1 h).elim]
    exact (hu'R_d t).congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds ht.1)
      fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim)

private lemma hasDerivAt_mul_cos_mul (α κ t : ℝ) :
    HasDerivAt (fun x ↦ α * Real.cos (κ * x)) (-(α * κ * Real.sin (κ * t))) t :=
  (((Real.hasDerivAt_cos (κ * t)).comp t ((hasDerivAt_id t).const_mul κ)).const_mul α).congr_deriv
    (by ring)

private lemma hasDerivAt_neg_mul_sin_mul (α κ t : ℝ) :
    HasDerivAt (fun x ↦ -(α * κ * Real.sin (κ * x))) (-(κ ^ 2) * (α * Real.cos (κ * t))) t := by
  have h1 := ((Real.hasDerivAt_sin (κ * t)).comp t ((hasDerivAt_id t).const_mul κ)).const_mul
    (-(α * κ))
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv (by ring)
  dsimp [Function.comp_apply]; rw [neg_mul, mul_assoc]

private lemma hasDerivAt_mul_cosh_one_sub (β ω t : ℝ) :
    HasDerivAt (fun x ↦ β * Real.cosh (ω * (1 - x))) (-(β * ω * Real.sinh (ω * (1 - t)))) t := by
  have harg := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul ω
  refine (((Real.hasDerivAt_cosh (ω * (1 - t))).comp t harg).const_mul β).congr_deriv ?_; ring

private lemma hasDerivAt_neg_mul_sinh_one_sub (β ω t : ℝ) :
    HasDerivAt (fun x ↦ -(β * ω * Real.sinh (ω * (1 - x))))
      (ω ^ 2 * (β * Real.cosh (ω * (1 - t)))) t := by
  have harg := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul ω
  have h1 := ((Real.hasDerivAt_sinh (ω * (1 - t))).comp t harg).const_mul (-(β * ω))
  have h2 : (fun x ↦ -(β * ω) * Real.sinh (ω * (1 - x))) =
      fun x ↦ -(β * ω * Real.sinh (ω * (1 - x))) := by ext x; ring
  refine (h2 ▸ h1).congr_deriv ?_; ring

private lemma hasDerivAt_mul_cos_one_sub (β κ t : ℝ) :
    HasDerivAt (fun x ↦ β * Real.cos (κ * (1 - x))) (β * κ * Real.sin (κ * (1 - t))) t := by
  have harg := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul κ
  refine (((Real.hasDerivAt_cos (κ * (1 - t))).comp t harg).const_mul β).congr_deriv ?_; ring

private lemma hasDerivAt_mul_sin_one_sub (β κ t : ℝ) :
    HasDerivAt (fun x ↦ β * κ * Real.sin (κ * (1 - x)))
      (-(κ ^ 2) * (β * Real.cos (κ * (1 - t)))) t := by
  have harg := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul κ
  refine (((Real.hasDerivAt_sin (κ * (1 - t))).comp t harg).const_mul (β * κ)).congr_deriv ?_; ring

private lemma eq_branch_on_Icc {c d t₀ coeff : ℝ} {u u' v v' : ℝ → ℝ}
    (hcd : c < d) (hsub : Icc c d ⊆ Icc 0 1) (ht₀ : t₀ ∈ Icc c d)
    (hu_cont : ContinuousOn u (Icc 0 1)) (hu'_cont : ContinuousOn u' (Icc 0 1))
    (hu_d : ∀ t ∈ Icc 0 1, HasDerivWithinAt u (u' t) (Icc 0 1) t)
    (hu'I : ∀ t ∈ Ioo c d, HasDerivAt u' (coeff * u t) t)
    (hv_d : ∀ t, HasDerivAt v (v' t) t) (hv'_d : ∀ t, HasDerivAt v' (coeff * v t) t)
    (huv0 : u t₀ = v t₀) (hu'v'0 : u' t₀ = v' t₀) :
    (∀ t ∈ Icc c d, u t = v t) ∧ (∀ t ∈ Icc c d, u' t = v' t) := by
  have hu_I := hasDerivWithinAt_Icc_of_Ioo hcd (hu_cont.mono hsub) (hu'_cont.mono hsub) hu'I
  have hdiff : EqOn (u - v) 0 (Icc c d) := eqOn_zero_Icc_of_second_order (c_coeff := coeff) ht₀
    (fun t ht ↦ ((hu_d t (hsub ht)).mono hsub).sub (hv_d t).hasDerivWithinAt)
    (fun t ht ↦ by
      convert (hu_I t ht).sub (hv'_d t).hasDerivWithinAt using 1
      simp only [Pi.sub_apply]; ring)
    (sub_eq_zero.mpr huv0) (sub_eq_zero.mpr hu'v'0)
  have hu_on : ∀ t ∈ Icc c d, u t = v t := fun t ht ↦ sub_eq_zero.mp (hdiff ht)
  refine ⟨hu_on, fun t ht ↦ ?_⟩
  have hud := (uniqueDiffOn_Icc hcd) t ht
  exact (((hu_d t (hsub ht)).mono hsub).derivWithin hud).symm.trans
    (((hv_d t).hasDerivWithinAt.congr (fun s hs ↦ hu_on s hs) (hu_on t ht)).derivWithin hud)

private lemma eq_cos_on_Icc_left {z p a ν : ℝ} {u u' : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hν : ν < -z)
    (hu_cont : ContinuousOn u (Icc 0 1)) (hu'_cont : ContinuousOn u' (Icc 0 1))
    (hu_d : ∀ t ∈ Icc 0 1, HasDerivWithinAt u (u' t) (Icc 0 1) t) (hu'0 : u' 0 = 0)
    (hu'L : ∀ t ∈ Ioo 0 p, HasDerivAt u' (2 * (ν + z) / a ^ 2 * u t) t) :
    let κz := Real.sqrt (2 * (-ν - z)) / a
    (∀ t ∈ Icc 0 p, u t = u 0 * Real.cos (κz * t)) ∧
      (∀ t ∈ Icc 0 p, u' t = -(u 0 * κz * Real.sin (κz * t))) := by
  intro κz
  have hκsq : -(κz ^ 2) = 2 * (ν + z) / a ^ 2 := by
    simp only [κz, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (-ν - z))]; ring
  exact eq_branch_on_Icc hp0 (Icc_subset_Icc_right hp1.le) ⟨le_rfl, hp0.le⟩ hu_cont hu'_cont hu_d
    hu'L (hasDerivAt_mul_cos_mul (u 0) κz)
    (fun t ↦ by simpa [hκsq] using hasDerivAt_neg_mul_sin_mul (u 0) κz t) (by simp) (by simp [hu'0])

private lemma eq_cosh_on_Icc_right {Z p a ν : ℝ} {u u' : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hν : -Z < ν)
    (hu_cont : ContinuousOn u (Icc 0 1)) (hu'_cont : ContinuousOn u' (Icc 0 1))
    (hu_d : ∀ t ∈ Icc 0 1, HasDerivWithinAt u (u' t) (Icc 0 1) t) (hu'_end : u' 1 = 0)
    (hu'R : ∀ t ∈ Ioo p 1, HasDerivAt u' (2 * (ν + Z) / a ^ 2 * u t) t) :
    let ωZ := Real.sqrt (2 * (ν + Z)) / a
    (∀ t ∈ Icc p 1, u t = u 1 * Real.cosh (ωZ * (1 - t))) ∧
      (∀ t ∈ Icc p 1, u' t = -(u 1 * ωZ * Real.sinh (ωZ * (1 - t)))) := by
  intro ωZ
  have hωsq : ωZ ^ 2 = 2 * (ν + Z) / a ^ 2 := by
    simp only [ωZ, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (ν + Z))]
  exact eq_branch_on_Icc hp1 (Icc_subset_Icc_left hp0.le) ⟨hp1.le, le_rfl⟩ hu_cont hu'_cont hu_d
    hu'R (hasDerivAt_mul_cosh_one_sub (u 1) ωZ)
    (fun t ↦ by simpa [hωsq] using hasDerivAt_neg_mul_sinh_one_sub (u 1) ωZ t)
    (by simp) (by simp [hu'_end])

private lemma eq_cos_on_Icc_right {Z p a ν : ℝ} {u u' : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hν : ν < -Z)
    (hu_cont : ContinuousOn u (Icc 0 1)) (hu'_cont : ContinuousOn u' (Icc 0 1))
    (hu_d : ∀ t ∈ Icc 0 1, HasDerivWithinAt u (u' t) (Icc 0 1) t) (hu'_end : u' 1 = 0)
    (hu'R : ∀ t ∈ Ioo p 1, HasDerivAt u' (2 * (ν + Z) / a ^ 2 * u t) t) :
    let κZ := Real.sqrt (2 * (-ν - Z)) / a
    (∀ t ∈ Icc p 1, u t = u 1 * Real.cos (κZ * (1 - t))) ∧
      (∀ t ∈ Icc p 1, u' t = u 1 * κZ * Real.sin (κZ * (1 - t))) := by
  intro κZ
  have hκsq : -(κZ ^ 2) = 2 * (ν + Z) / a ^ 2 := by
    simp only [κZ, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (-ν - Z))]; ring
  exact eq_branch_on_Icc hp1 (Icc_subset_Icc_left hp0.le) ⟨hp1.le, le_rfl⟩ hu_cont hu'_cont hu_d
    hu'R (hasDerivAt_mul_cos_one_sub (u 1) κZ)
    (fun t ↦ by simpa [hκsq] using hasDerivAt_mul_sin_one_sub (u 1) κZ t)
    (by simp) (by simp [hu'_end])

end ODEHelpers

section Classification

/-- Left wavenumber `κ_z(ν) = √(2 * (-ν - z)) / a` on `(-∞, -z]`. -/
noncomputable def twoStepLeftFreq (z a ν : ℝ) : ℝ := Real.sqrt (2 * (-ν - z)) / a

/-- Defining formula for `ODE.twoStepLeftFreq`. -/
theorem twoStepLeftFreq_def (z a ν : ℝ) :
    twoStepLeftFreq z a ν = Real.sqrt (2 * (-ν - z)) / a := rfl

/-- Right exponential decay rate `ω_Z(ν) = √(2 * (ν + Z)) / a` on `[-Z, ∞)`. -/
noncomputable def twoStepRightRate (Z a ν : ℝ) : ℝ := Real.sqrt (2 * (ν + Z)) / a

/-- Defining formula for `ODE.twoStepRightRate`. -/
theorem twoStepRightRate_def (Z a ν : ℝ) :
    twoStepRightRate Z a ν = Real.sqrt (2 * (ν + Z)) / a := rfl

/-- Characteristic function for eigenvalues `ν ∈ (-Z, -z)` of the two-step Neumann problem:
`f(ν) = tanh(ω_Z * (1 - p)) - (κ_z / ω_Z) * tan(κ_z * p)`. -/
noncomputable def twoStepCharFn (z Z p a ν : ℝ) : ℝ :=
  Real.tanh (twoStepRightRate Z a ν * (1 - p)) -
    (twoStepLeftFreq z a ν / twoStepRightRate Z a ν) * Real.tan (twoStepLeftFreq z a ν * p)

/-- Defining formula for `ODE.twoStepCharFn`. -/
theorem twoStepCharFn_def (z Z p a ν : ℝ) :
    twoStepCharFn z Z p a ν = Real.tanh (twoStepRightRate Z a ν * (1 - p)) -
      (twoStepLeftFreq z a ν / twoStepRightRate Z a ν) * Real.tan (twoStepLeftFreq z a ν * p) := rfl

/-- Explicit `C¹` candidate eigenfunction on `[0, 1]` for `ν ∈ (-Z, -z)` with `u(0) = α`. -/
noncomputable def twoStepEigenfunction (z Z p a ν α t : ℝ) : ℝ :=
  if t ≤ p then α * Real.cos (twoStepLeftFreq z a ν * t)
  else α * (Real.cos (twoStepLeftFreq z a ν * p) / Real.cosh (twoStepRightRate Z a ν * (1 - p))) *
    Real.cosh (twoStepRightRate Z a ν * (1 - t))

/-- Defining formula for `ODE.twoStepEigenfunction`. -/
theorem twoStepEigenfunction_def (z Z p a ν α t : ℝ) :
    twoStepEigenfunction z Z p a ν α t =
      if t ≤ p then α * Real.cos (twoStepLeftFreq z a ν * t)
      else α * (Real.cos (twoStepLeftFreq z a ν * p) /
          Real.cosh (twoStepRightRate Z a ν * (1 - p))) *
        Real.cosh (twoStepRightRate Z a ν * (1 - t)) := rfl

@[grind =]
theorem twoStepEigenfunction_zero {z Z p a ν α : ℝ} (hp : 0 ≤ p) :
    twoStepEigenfunction z Z p a ν α 0 = α := by simp [twoStepEigenfunction_def, hp]

@[simp, grind =]
theorem twoStepEigenfunction_of_le {z Z p a ν α t : ℝ} (ht : t ≤ p) :
    twoStepEigenfunction z Z p a ν α t = α * Real.cos (twoStepLeftFreq z a ν * t) :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

@[simp, grind =]
theorem twoStepEigenfunction_of_gt {z Z p a ν α t : ℝ} (ht : p < t) :
    twoStepEigenfunction z Z p a ν α t = α * (Real.cos (twoStepLeftFreq z a ν * p) /
      Real.cosh (twoStepRightRate Z a ν * (1 - p))) *
        Real.cosh (twoStepRightRate Z a ν * (1 - t)) :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim

@[grind =]
theorem twoStepEigenfunction_at_p {z Z p a ν α : ℝ} :
    twoStepEigenfunction z Z p a ν α p = α * Real.cos (twoStepLeftFreq z a ν * p) :=
  twoStepEigenfunction_of_le le_rfl

/-- Any solution of `ODE.IsTwoStepNeumannSol` satisfying `u 0 = 0` vanishes identically on
`[0, 1]`. -/
theorem isTwoStepNeumannSol_of_eq_zero {z Z p a ν : ℝ} {u : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hu : IsTwoStepNeumannSol z Z p a ν u) (hu0 : u 0 = 0) :
    ∀ t ∈ Icc 0 1, u t = 0 := by
  rcases hu with ⟨hu_cont, u', hu'_cont, hu_d, hu'0, _, hu'L, hu'R⟩
  exact eqOn_zero_Icc_of_two_step hp0 hp1 hu_cont hu'_cont hu_d hu'L hu'R hu0 hu'0

private lemma cos_ne_zero_of_twoStepCharFn_eq_zero {z Z p a ν : ℝ}
    (hp1 : p < 1) (ha : 0 < a) (hν : ν ∈ Ioo (-Z) (-z)) (hf : twoStepCharFn z Z p a ν = 0) :
    Real.cos (twoStepLeftFreq z a ν * p) ≠ 0 := by
  intro hcos
  have hω_pos : 0 < twoStepRightRate Z a ν :=
    div_pos (Real.sqrt_pos.mpr (by linarith [hν.1])) ha
  rw [twoStepCharFn_def, Real.tan_eq_sin_div_cos, hcos, div_zero, mul_zero, sub_zero] at hf
  have htanh_pos : 0 < Real.tanh (twoStepRightRate Z a ν * (1 - p)) :=
    (Real.tanh_lt_tanh_iff.mpr (mul_pos hω_pos (sub_pos.mpr hp1))).trans_le' (by simp)
  linarith

/-- Explicit `C¹` verification for `twoStepEigenfunction` on `[0, 1]` when `ν ∈ (-Z, -z)` and
`twoStepCharFn z Z p a ν = 0`. -/
private lemma isTwoStepNeumannSol_twoStepEigenfunction {z Z p a ν α : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hν : ν ∈ Ioo (-Z) (-z))
    (hf : twoStepCharFn z Z p a ν = 0) :
    IsTwoStepNeumannSol z Z p a ν (twoStepEigenfunction z Z p a ν α) := by
  let κz := twoStepLeftFreq z a ν; let ωZ := twoStepRightRate Z a ν
  let β := α * (Real.cos (κz * p) / Real.cosh (ωZ * (1 - p)))
  have hω_ne : ωZ ≠ 0 := (div_pos (Real.sqrt_pos.mpr (by linarith [hν.1])) ha).ne'
  have hcosh_ne : Real.cosh (ωZ * (1 - p)) ≠ 0 := (Real.cosh_pos _).ne'
  have hcos_ne : Real.cos (κz * p) ≠ 0 := cos_ne_zero_of_twoStepCharFn_eq_zero hp1 ha hν hf
  have hκsq : -(κz ^ 2) = 2 * (ν + z) / a ^ 2 := by
    simp only [κz, twoStepLeftFreq_def, div_pow,
      Real.sq_sqrt (by linarith [hν.2] : 0 ≤ 2 * (-ν - z))]; ring
  have hωsq : ωZ ^ 2 = 2 * (ν + Z) / a ^ 2 := by
    simp only [ωZ, twoStepRightRate_def, div_pow,
      Real.sq_sqrt (by linarith [hν.1] : 0 ≤ 2 * (ν + Z))]
  refine isTwoStepNeumannSol_of_piecewise hp0 hp1
    (uL := fun t ↦ α * Real.cos (κz * t)) (uR := fun t ↦ β * Real.cosh (ωZ * (1 - t)))
    (u'L := fun t ↦ -(α * κz * Real.sin (κz * t)))
    (u'R := fun t ↦ -(β * ωZ * Real.sinh (ωZ * (1 - t))))
    (fun t _ ↦ by by_cases ht : t ≤ p <;>
      simp [ht, twoStepEigenfunction_of_gt, lt_of_not_ge, κz, ωZ, β])
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by simp only [β]; rw [mul_assoc, div_mul_cancel₀ _ hcosh_ne]) ?_
    (hasDerivAt_mul_cos_mul α κz) (hasDerivAt_mul_cosh_one_sub β ωZ)
    (fun t ↦ by simpa [hκsq] using hasDerivAt_neg_mul_sin_mul α κz t)
    (fun t ↦ by simpa [hωsq] using hasDerivAt_neg_mul_sinh_one_sub β ωZ t) (by simp) (by simp)
  rw [twoStepCharFn_def] at hf
  change Real.tanh (ωZ * (1 - p)) - (κz / ωZ) * Real.tan (κz * p) = 0 at hf
  rw [sub_eq_zero, Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos, div_mul_div_comm,
    div_eq_div_iff hcosh_ne (mul_ne_zero hω_ne hcos_ne)] at hf
  dsimp only [β]
  rw [← neg_inj, neg_neg, neg_neg,
    show α * (Real.cos (κz * p) / Real.cosh (ωZ * (1 - p))) * ωZ * Real.sinh (ωZ * (1 - p)) =
      α * (Real.sinh (ωZ * (1 - p)) * (ωZ * Real.cos (κz * p))) / Real.cosh (ωZ * (1 - p)) by ring,
    eq_div_iff hcosh_ne]
  linear_combination -(α * hf)

/-- Full `iff` classification of solutions `u` of `ODE.IsTwoStepNeumannSol` for `ν ∈ (-Z, -z)`
satisfying `u 0 ≠ 0`. -/
theorem isTwoStepNeumannSol_iff_twoStepCharFn {z Z p a ν : ℝ} {u : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hν : ν ∈ Ioo (-Z) (-z)) :
    (IsTwoStepNeumannSol z Z p a ν u ∧ u 0 ≠ 0) ↔
      (twoStepCharFn z Z p a ν = 0 ∧ u 0 ≠ 0 ∧
        ∀ t ∈ Icc 0 1, u t = twoStepEigenfunction z Z p a ν (u 0) t) := by
  let κz := twoStepLeftFreq z a ν; let ωZ := twoStepRightRate Z a ν
  have hκ_pos : 0 < κz := div_pos (Real.sqrt_pos.mpr (by linarith [hν.2])) ha
  have hω_pos : 0 < ωZ := div_pos (Real.sqrt_pos.mpr (by linarith [hν.1])) ha
  constructor
  · rintro ⟨⟨hu_cont, u', hu'_cont, hu_d, hu'0, hu'_end, hu'L, hu'R⟩, hu0_ne⟩
    obtain ⟨hu_on_L, hu'_on_L⟩ := eq_cos_on_Icc_left hp0 hp1 hν.2 hu_cont hu'_cont hu_d hu'0 hu'L
    obtain ⟨hu_on_R, hu'_on_R⟩ :=
      eq_cosh_on_Icc_right hp0 hp1 hν.1 hu_cont hu'_cont hu_d hu'_end hu'R
    have hcosh_ne : Real.cosh (ωZ * (1 - p)) ≠ 0 := (Real.cosh_pos _).ne'
    have hp_val : u 0 * Real.cos (κz * p) = u 1 * Real.cosh (ωZ * (1 - p)) :=
      (hu_on_L p ⟨hp0.le, le_rfl⟩).symm.trans (hu_on_R p ⟨le_rfl, hp1.le⟩)
    have hp_deriv : -(u 0 * κz * Real.sin (κz * p)) = -(u 1 * ωZ * Real.sinh (ωZ * (1 - p))) :=
      (hu'_on_L p ⟨hp0.le, le_rfl⟩).symm.trans (hu'_on_R p ⟨le_rfl, hp1.le⟩)
    have hu1_eq : u 1 = u 0 * (Real.cos (κz * p) / Real.cosh (ωZ * (1 - p))) := by
      rw [mul_div_assoc', eq_div_iff hcosh_ne]; exact hp_val.symm
    have hcos_ne : Real.cos (κz * p) ≠ 0 := fun hcos ↦ by
      have hu1_zero : u 1 = 0 :=
        (mul_eq_zero.mp (by rw [← hp_val, hcos, mul_zero])).resolve_right hcosh_ne
      have hsin : Real.sin (κz * p) = 0 :=
        (mul_eq_zero.mp (by rw [hu1_zero, zero_mul, zero_mul, neg_zero] at hp_deriv; linarith)
          ).resolve_left (mul_ne_zero hu0_ne hκ_pos.ne')
      have hsq := Real.sin_sq_add_cos_sq (κz * p); rw [hsin, hcos] at hsq; norm_num at hsq
    have hchar : twoStepCharFn z Z p a ν = 0 := by
      rw [twoStepCharFn_def]
      change Real.tanh (ωZ * (1 - p)) - (κz / ωZ) * Real.tan (κz * p) = 0
      rw [Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos, sub_eq_zero, div_mul_div_comm,
        div_eq_div_iff hcosh_ne (mul_ne_zero hω_pos.ne' hcos_ne)]
      refine mul_left_cancel₀ hu0_ne ?_
      have h1 : u 0 * κz * Real.sin (κz * p) =
          u 0 * (Real.cos (κz * p) * ωZ * Real.sinh (ωZ * (1 - p))) /
            Real.cosh (ωZ * (1 - p)) := by
        calc u 0 * κz * Real.sin (κz * p) = u 1 * ωZ * Real.sinh (ωZ * (1 - p)) := by
              linarith [hp_deriv]
          _ = _ := by rw [hu1_eq]; ring
      rw [eq_div_iff hcosh_ne] at h1; linear_combination -h1
    refine ⟨hchar, hu0_ne, fun t ht ↦ ?_⟩
    by_cases htp : t ≤ p
    · rw [twoStepEigenfunction_of_le htp]; exact hu_on_L t ⟨ht.1, htp⟩
    · rw [twoStepEigenfunction_of_gt (lt_of_not_ge htp), ← hu1_eq]
      exact hu_on_R t ⟨(lt_of_not_ge htp).le, ht.2⟩
  · rintro ⟨hf, hu0_ne, hu_eq⟩
    rcases isTwoStepNeumannSol_twoStepEigenfunction (α := u 0) hp0 hp1 ha hν hf with
      ⟨hv_cont, v', hv'_cont, hv_d, hv'0, hv'_end, hv'L, hv'R⟩
    have h_rev : EqOn u (twoStepEigenfunction z Z p a ν (u 0)) (Icc 0 1) := fun t ht ↦ hu_eq t ht
    exact ⟨⟨hv_cont.congr h_rev, v', hv'_cont, fun t ht ↦ (hv_d t ht).congr h_rev (h_rev ht),
      hv'0, hv'_end, fun t ht ↦ by rw [hu_eq t ⟨ht.1.le, ht.2.le.trans hp1.le⟩]; exact hv'L t ht,
      fun t ht ↦ by rw [hu_eq t ⟨hp0.le.trans ht.1.le, ht.2.le⟩]; exact hv'R t ht⟩, hu0_ne⟩

/-- Nonexistence of nontrivial solutions for `ν ≥ -z`: any `C¹` solution of
`ODE.IsTwoStepNeumannSol` for `ν ≥ -z` vanishes identically on `[0, 1]`. -/
theorem eq_zero_of_isTwoStepNeumannSol_of_le_neg {z Z p a ν : ℝ} {u : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hzZ : z < Z) (hν : -z ≤ ν)
    (hu : IsTwoStepNeumannSol z Z p a ν u) :
    ∀ t ∈ Icc 0 1, u t = 0 := by
  rcases hu with ⟨hu_cont, u', hu'_cont, hu_d, hu'0, hu'_end, hu'L, hu'R⟩
  have hsub1 : Icc 0 p ⊆ Icc 0 1 := Icc_subset_Icc_right hp1.le
  have hsub2 : Icc p 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hp0.le
  have hc1_nn : 0 ≤ 2 * (ν + z) / a ^ 2 := div_nonneg (by linarith) (sq_nonneg a)
  have hc2_pos : 0 < 2 * (ν + Z) / a ^ 2 := div_pos (by linarith) (sq_pos_of_pos ha)
  let G : ℝ → ℝ := fun t ↦ u t * u' t
  have hG_mono : ∀ {c d coeff : ℝ}, c < d → Icc c d ⊆ Icc 0 1 → 0 ≤ coeff →
      (∀ t ∈ Ioo c d, HasDerivAt u' (coeff * u t) t) → MonotoneOn G (Icc c d) := by
    intro c d coeff hcd hsub hcoeff hu'I
    refine monotoneOn_of_deriv_nonneg (convex_Icc c d) ((hu_cont.mul hu'_cont).mono hsub) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      have hd1 := (hu_d t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Ioo_subset_Icc_self.trans hsub))
      exact (hd1.mul (hu'I t ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hd1 := (hu_d t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Ioo_subset_Icc_self.trans hsub))
      change 0 ≤ deriv (u * u') t; rw [(hd1.mul (hu'I t ht)).deriv]
      nlinarith [sq_nonneg (u' t), sq_nonneg (u t)]
  have hG_mono1 := hG_mono hp0 hsub1 hc1_nn hu'L
  have hG_mono2 := hG_mono hp1 hsub2 hc2_pos.le hu'R
  have hGp_zero : G p = 0 := le_antisymm
    (by simpa [G, hu'_end] using hG_mono2 ⟨le_rfl, hp1.le⟩ ⟨hp1.le, le_rfl⟩ hp1.le)
    (by simpa [G, hu'0] using hG_mono1 ⟨le_rfl, hp0.le⟩ ⟨hp0.le, le_rfl⟩ hp0.le)
  have hG_zero_R : ∀ t ∈ Icc p 1, G t = 0 := fun t ht ↦ by
    linarith [hG_mono2 ⟨le_rfl, hp1.le⟩ ht ht.1, hG_mono2 ht ⟨hp1.le, le_rfl⟩ ht.2,
      show G 1 = 0 by simp [G, hu'_end]]
  have hu_zero_IooR : ∀ t ∈ Ioo p 1, u t = 0 := fun t ht ↦ by
    have hd1 := (hu_d t (hsub2 (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1, hp0]) (by linarith [ht.2]))
    have hdG : HasDerivAt G (u' t * u' t + u t * (2 * (ν + Z) / a ^ 2 * u t)) t :=
      (hd1.mul (hu'R t ht)).congr_deriv (by ring)
    have hsum0 := hdG.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun x hx ↦
        hG_zero_R x (Ioo_subset_Icc_self hx)))
    have hsq : 2 * (ν + Z) / a ^ 2 * u t ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u' t)]
    exact sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (u t), mul_le_mul_of_nonneg_left (sq_nonneg (u t)) hc2_pos.le])
  have hne_Ioo : (𝓝[Ioo p 1] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hp1.ne]; exact ⟨le_rfl, hp1.le⟩)
  have hu_p : u p = 0 := tendsto_nhds_unique
    ((hu_cont p ⟨hp0.le, hp1.le⟩).tendsto.mono_left
      (nhdsWithin_mono p (Ioo_subset_Icc_self.trans hsub2)))
    (tendsto_const_nhds.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hu_zero_IooR x hx).symm))
  have hu'_p : u' p = 0 := by
    have h0_Ioo : ∀ t ∈ Ioo p 1, u' t = 0 := fun t ht ↦
      ((hu_d t (hsub2 (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (by linarith [ht.1, hp0]) (by linarith [ht.2]))).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun x hx ↦ hu_zero_IooR x hx))
    exact tendsto_nhds_unique ((hu'_cont p ⟨hp0.le, hp1.le⟩).tendsto.mono_left
      (nhdsWithin_mono p (Ioo_subset_Icc_self.trans hsub2)))
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (h0_Ioo x hx).symm))
  have hu_left_zero : EqOn u 0 (Icc 0 p) := eqOn_zero_Icc_of_second_order ⟨hp0.le, le_rfl⟩
    (fun t ht ↦ (hu_d t (hsub1 ht)).mono hsub1)
    (hasDerivWithinAt_Icc_of_Ioo hp0 (hu_cont.mono hsub1) (hu'_cont.mono hsub1) hu'L) hu_p hu'_p
  have hu_right_zero : EqOn u 0 (Icc p 1) := eqOn_zero_Icc_of_second_order ⟨le_rfl, hp1.le⟩
    (fun t ht ↦ (hu_d t (hsub2 ht)).mono hsub2)
    (hasDerivWithinAt_Icc_of_Ioo hp1 (hu_cont.mono hsub2) (hu'_cont.mono hsub2) hu'R) hu_p hu'_p
  exact fun t ht ↦ (le_total t p).elim (fun htp ↦ hu_left_zero ⟨ht.1, htp⟩)
    fun hpt ↦ hu_right_zero ⟨hpt, ht.2⟩

/-- Characteristic function for eigenvalues `ν < -Z` (both subintervals oscillatory). -/
noncomputable def twoStepSubCharFn (z Z p a ν : ℝ) : ℝ :=
  (twoStepLeftFreq z a ν / twoStepLeftFreq Z a ν) * Real.tan (twoStepLeftFreq z a ν * p) +
    Real.tan (twoStepLeftFreq Z a ν * (1 - p))

/-- Defining formula for `ODE.twoStepSubCharFn`. -/
theorem twoStepSubCharFn_def (z Z p a ν : ℝ) :
    twoStepSubCharFn z Z p a ν =
      (twoStepLeftFreq z a ν / twoStepLeftFreq Z a ν) * Real.tan (twoStepLeftFreq z a ν * p) +
        Real.tan (twoStepLeftFreq Z a ν * (1 - p)) := rfl

/-- Explicit `C¹` eigenfunction candidate for `ν < -Z` with `u(0) = α`. -/
noncomputable def twoStepSubEigenfunction (z Z p a ν α t : ℝ) : ℝ :=
  let κz := twoStepLeftFreq z a ν; let κZ := twoStepLeftFreq Z a ν
  if t ≤ p then α * Real.cos (κz * t)
  else α * (Real.cos (κz * p) / Real.cos (κZ * (1 - p))) * Real.cos (κZ * (1 - t))

/-- Defining formula for `ODE.twoStepSubEigenfunction`. -/
theorem twoStepSubEigenfunction_def (z Z p a ν α t : ℝ) :
    twoStepSubEigenfunction z Z p a ν α t =
      if t ≤ p then α * Real.cos (twoStepLeftFreq z a ν * t)
      else α * (Real.cos (twoStepLeftFreq z a ν * p) /
          Real.cos (twoStepLeftFreq Z a ν * (1 - p))) *
        Real.cos (twoStepLeftFreq Z a ν * (1 - t)) := rfl

/-- Characterization of `ν < -Z` solutions with `u 0 ≠ 0` when `cos(κ_Z * (1 - p)) ≠ 0`. -/
theorem isTwoStepNeumannSol_lt_iff {z Z p a ν : ℝ} {u : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hzZ : z < Z) (hν : ν < -Z)
    (hcosZ : Real.cos (twoStepLeftFreq Z a ν * (1 - p)) ≠ 0) :
    (IsTwoStepNeumannSol z Z p a ν u ∧ u 0 ≠ 0) ↔
      (Real.cos (twoStepLeftFreq z a ν * p) ≠ 0 ∧ twoStepSubCharFn z Z p a ν = 0 ∧ u 0 ≠ 0 ∧
        ∀ t ∈ Icc 0 1, u t = twoStepSubEigenfunction z Z p a ν (u 0) t) := by
  let κz := twoStepLeftFreq z a ν; let κZ := twoStepLeftFreq Z a ν
  have hκz_pos : 0 < κz := div_pos (Real.sqrt_pos.mpr (by linarith)) ha
  have hκZ_pos : 0 < κZ := div_pos (Real.sqrt_pos.mpr (by linarith)) ha
  have hcosZ' : Real.cos (κZ * (1 - p)) ≠ 0 := hcosZ
  constructor
  · rintro ⟨⟨hu_cont, u', hu'_cont, hu_d, hu'0, hu'_end, hu'L, hu'R⟩, hu0_ne⟩
    obtain ⟨hu_on_L, hu'_on_L⟩ :=
      eq_cos_on_Icc_left hp0 hp1 (by linarith) hu_cont hu'_cont hu_d hu'0 hu'L
    obtain ⟨hu_on_R, hu'_on_R⟩ := eq_cos_on_Icc_right hp0 hp1 hν hu_cont hu'_cont hu_d hu'_end hu'R
    have hp_val : u 0 * Real.cos (κz * p) = u 1 * Real.cos (κZ * (1 - p)) :=
      (hu_on_L p ⟨hp0.le, le_rfl⟩).symm.trans (hu_on_R p ⟨le_rfl, hp1.le⟩)
    have hp_deriv : -(u 0 * κz * Real.sin (κz * p)) = u 1 * κZ * Real.sin (κZ * (1 - p)) :=
      (hu'_on_L p ⟨hp0.le, le_rfl⟩).symm.trans (hu'_on_R p ⟨le_rfl, hp1.le⟩)
    have hu1_eq : u 1 = u 0 * (Real.cos (κz * p) / Real.cos (κZ * (1 - p))) := by
      rw [mul_div_assoc', eq_div_iff hcosZ']; exact hp_val.symm
    have hcosz_ne : Real.cos (κz * p) ≠ 0 := fun hcos ↦ by
      have hu1_zero : u 1 = 0 :=
        (mul_eq_zero.mp (by rw [← hp_val, hcos, mul_zero])).resolve_right hcosZ'
      have hsin : Real.sin (κz * p) = 0 :=
        (mul_eq_zero.mp (by rw [hu1_zero, zero_mul, zero_mul] at hp_deriv; linarith)).resolve_left
          (mul_ne_zero hu0_ne hκz_pos.ne')
      have hsq := Real.sin_sq_add_cos_sq (κz * p); rw [hsin, hcos] at hsq; norm_num at hsq
    have hchar : twoStepSubCharFn z Z p a ν = 0 := by
      rw [twoStepSubCharFn_def]
      change (κz / κZ) * Real.tan (κz * p) + Real.tan (κZ * (1 - p)) = 0
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_div_comm,
        div_add_div _ _ (mul_ne_zero hκZ_pos.ne' hcosz_ne) hcosZ', div_eq_zero_iff]
      left; refine mul_left_cancel₀ hu0_ne ?_
      have h1 : -(u 0 * κz * Real.sin (κz * p)) =
          u 0 * (Real.cos (κz * p) * κZ * Real.sin (κZ * (1 - p))) /
            Real.cos (κZ * (1 - p)) := by
        rw [hp_deriv, hu1_eq]; ring
      rw [eq_div_iff hcosZ'] at h1; linear_combination -h1
    refine ⟨hcosz_ne, hchar, hu0_ne, fun t ht ↦ ?_⟩
    by_cases htp : t ≤ p
    · rw [twoStepSubEigenfunction_def, ite_eq_left_iff.mpr fun h ↦ (h htp).elim]
      exact hu_on_L t ⟨ht.1, htp⟩
    · rw [twoStepSubEigenfunction_def,
        ite_eq_right_iff.mpr fun h ↦ (not_le.mpr (lt_of_not_ge htp) h).elim, ← hu1_eq]
      exact hu_on_R t ⟨(lt_of_not_ge htp).le, ht.2⟩
  · rintro ⟨hcosz_ne, hf, hu0_ne, hu_eq⟩
    have hcosz_ne' : Real.cos (κz * p) ≠ 0 := hcosz_ne
    refine ⟨?_, hu0_ne⟩
    let β := u 0 * (Real.cos (κz * p) / Real.cos (κZ * (1 - p)))
    have hκz_sq : -(κz ^ 2) = 2 * (ν + z) / a ^ 2 := by
      simp only [κz, twoStepLeftFreq_def, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (-ν - z))]
      ring
    have hκZ_sq : -(κZ ^ 2) = 2 * (ν + Z) / a ^ 2 := by
      simp only [κZ, twoStepLeftFreq_def, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (-ν - Z))]
      ring
    refine isTwoStepNeumannSol_of_piecewise hp0 hp1
      (uL := fun t ↦ u 0 * Real.cos (κz * t)) (uR := fun t ↦ β * Real.cos (κZ * (1 - t)))
      (u'L := fun t ↦ -(u 0 * κz * Real.sin (κz * t)))
      (u'R := fun t ↦ β * κZ * Real.sin (κZ * (1 - t)))
      (fun t ht ↦ by rw [hu_eq t ht, twoStepSubEigenfunction_def])
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by simp only [β]; rw [mul_assoc, div_mul_cancel₀ _ hcosZ']) ?_
      (hasDerivAt_mul_cos_mul (u 0) κz) (hasDerivAt_mul_cos_one_sub β κZ)
      (fun t ↦ by simpa [hκz_sq] using hasDerivAt_neg_mul_sin_mul (u 0) κz t)
      (fun t ↦ by simpa [hκZ_sq] using hasDerivAt_mul_sin_one_sub β κZ t) (by simp) (by simp)
    rw [twoStepSubCharFn_def] at hf
    change (κz / κZ) * Real.tan (κz * p) + Real.tan (κZ * (1 - p)) = 0 at hf
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_div_comm,
      div_add_div _ _ (mul_ne_zero hκZ_pos.ne' hcosz_ne') hcosZ', div_eq_zero_iff] at hf
    have hmatch := hf.resolve_right (mul_ne_zero (mul_ne_zero hκZ_pos.ne' hcosz_ne') hcosZ')
    dsimp only [β]
    rw [show u 0 * (Real.cos (κz * p) / Real.cos (κZ * (1 - p))) * κZ * Real.sin (κZ * (1 - p)) =
        u 0 * (κZ * Real.cos (κz * p) * Real.sin (κZ * (1 - p))) / Real.cos (κZ * (1 - p)) by ring,
      eq_div_iff hcosZ']
    linear_combination -(u 0 * hmatch)

end Classification

/-! ## 3. Singularities, Monotonicity, Dominant Eigenvalue, and Positivity -/

section DominantEigenvalue

/-- Singularity `ν_k* = -z - (a^2 / 2) * (((2 * k + 1) / (2 * p)) * π)^2` of
`ODE.twoStepCharFn` where `κ_z(ν_k*) * p = (k + 1 / 2) * π`. -/
noncomputable def twoStepSingularity (z p a : ℝ) (k : ℤ) : ℝ :=
  -z - a ^ 2 / 2 * (((2 * (k : ℝ) + 1) / (2 * p)) * Real.pi) ^ 2

/-- Defining formula for `ODE.twoStepSingularity`. -/
theorem twoStepSingularity_def (z p a : ℝ) (k : ℤ) :
    twoStepSingularity z p a k =
      -z - a ^ 2 / 2 * (((2 * (k : ℝ) + 1) / (2 * p)) * Real.pi) ^ 2 := rfl

@[simp]
theorem twoStepSingularity_lt_neg {z p a : ℝ} (hp0 : 0 < p) (ha : 0 < a) (k : ℤ) :
    twoStepSingularity z p a k < -z := by
  have hpi : (((2 * (k : ℝ) + 1) / (2 * p)) * Real.pi) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero ?_ (by positivity)) Real.pi_ne_zero
    intro hk; have h2 : (2 : ℤ) * k + 1 = 0 := by exact_mod_cast hk
    omega
  have hpos : 0 < a ^ 2 / 2 * (((2 * (k : ℝ) + 1) / (2 * p)) * Real.pi) ^ 2 :=
    mul_pos (by positivity) (sq_pos_iff.mpr hpi)
  rw [twoStepSingularity_def]; linarith

private lemma twoStepLeftFreq_pos {z a ν : ℝ} (ha : 0 < a) (hν : ν < -z) :
    0 < twoStepLeftFreq z a ν := div_pos (Real.sqrt_pos.mpr (by linarith)) ha

private lemma twoStepRightRate_pos {Z a ν : ℝ} (ha : 0 < a) (hν : -Z < ν) :
    0 < twoStepRightRate Z a ν := div_pos (Real.sqrt_pos.mpr (by linarith)) ha

private lemma twoStepLeftFreq_strictAntiOn {z a : ℝ} (ha : 0 < a) :
    StrictAntiOn (twoStepLeftFreq z a) (Iic (-z)) := fun _ _ _ hν₂ hlt ↦
  div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by linarith [hν₂.out]) (by linarith)) ha

private lemma twoStepRightRate_strictMonoOn {Z a : ℝ} (ha : 0 < a) :
    StrictMonoOn (twoStepRightRate Z a) (Ici (-Z)) := fun _ hν₁ _ _ hlt ↦
  div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by linarith [hν₁.out]) (by linarith)) ha

private lemma twoStepLeftFreq_mul_p_eq_of_singularity {z p a : ℝ} (hp0 : 0 < p) (ha : 0 < a)
    {k : ℤ} (hk : 0 ≤ k) :
    twoStepLeftFreq z a (twoStepSingularity z p a k) * p = Real.pi / 2 + (k : ℝ) * Real.pi := by
  have hk0 : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) / (2 * p) * Real.pi := by
    have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  rw [twoStepLeftFreq_def, twoStepSingularity_def]
  have hinner : 2 * (-(-z - a ^ 2 / 2 * (((2 * (k : ℝ) + 1) / (2 * p)) * Real.pi) ^ 2) - z) =
      (a * (((2 * (k : ℝ) + 1) / (2 * p)) * Real.pi)) ^ 2 := by ring
  rw [hinner, Real.sqrt_sq (mul_nonneg ha.le hk0), mul_div_cancel_left₀ _ ha.ne']
  field_simp [hp0.ne']; ring

private lemma twoStepLeftFreq_mul_p_mem_Ioo_of_singularity {z p a ν : ℝ}
    (hp0 : 0 < p) (ha : 0 < a) {k : ℤ} (hk : 0 ≤ k)
    (h_lo : twoStepSingularity z p a k < ν) (h_hi : ν < -z) :
    twoStepLeftFreq z a ν * p ∈ Ioo (0 : ℝ) (Real.pi / 2 + (k : ℝ) * Real.pi) := by
  refine ⟨mul_pos (twoStepLeftFreq_pos ha h_hi) hp0, ?_⟩
  rw [← twoStepLeftFreq_mul_p_eq_of_singularity hp0 ha hk]
  exact mul_lt_mul_of_pos_right
    (twoStepLeftFreq_strictAntiOn ha (twoStepSingularity_lt_neg hp0 ha k).le h_hi.le h_lo) hp0

private lemma twoStepLeftFreq_mul_p_mem_Ioo_I0 {z Z p a ν : ℝ}
    (hp0 : 0 < p) (ha : 0 < a) (hν : ν ∈ Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z)) :
    twoStepLeftFreq z a ν * p ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  simpa using twoStepLeftFreq_mul_p_mem_Ioo_of_singularity hp0 ha le_rfl
    (lt_of_le_of_lt (le_max_right _ _) hν.1) hν.2

private lemma ratio_strictAntiOn {z Z a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun ν ↦ twoStepLeftFreq z a ν / twoStepRightRate Z a ν) (Ioo (-Z) (-z)) :=
  fun _ hν₁ _ hν₂ hlt ↦ div_lt_div₀ (twoStepLeftFreq_strictAntiOn ha hν₁.2.le hν₂.2.le hlt)
    (twoStepRightRate_strictMonoOn ha hν₁.1.le hν₂.1.le hlt).le
    (twoStepLeftFreq_pos ha hν₁.2).le (twoStepRightRate_pos ha hν₁.1)

private lemma tan_mul_p_strictAntiOn_of_shifted {z Z p a : ℝ} (hp0 : 0 < p) (ha : 0 < a)
    (k : ℤ) {S : Set ℝ} (hS : S ⊆ Ioo (-Z) (-z))
    (hmap : ∀ ν ∈ S, twoStepLeftFreq z a ν * p ∈ Ioo ((k : ℝ) * Real.pi - Real.pi / 2)
      ((k : ℝ) * Real.pi + Real.pi / 2)) :
    StrictAntiOn (fun ν ↦ Real.tan (twoStepLeftFreq z a ν * p)) S := by
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have harg : twoStepLeftFreq z a ν₂ * p < twoStepLeftFreq z a ν₁ * p :=
    mul_lt_mul_of_pos_right
      (twoStepLeftFreq_strictAntiOn ha (hS hν₁).2.le (hS hν₂).2.le hlt) hp0
  have hs1 : twoStepLeftFreq z a ν₁ * p - (k : ℝ) * Real.pi ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [(hmap ν₁ hν₁).1], by linarith [(hmap ν₁ hν₁).2]⟩
  have hs2 : twoStepLeftFreq z a ν₂ * p - (k : ℝ) * Real.pi ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [(hmap ν₂ hν₂).1], by linarith [(hmap ν₂ hν₂).2]⟩
  simpa only [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, Real.tan_add_int_mul_pi] using
    Real.strictMonoOn_tan hs2 hs1 (by linarith)

/-- On any subinterval of `(-Z, -z)` where `κ_z(ν) * p ∈ [k * π, k * π + π / 2)`,
`ODE.twoStepCharFn` is strictly increasing. -/
theorem strictMonoOn_twoStepCharFn_of_mem_singularityFree {z Z p a : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (k : ℤ) {S : Set ℝ}
    (hS : S ⊆ Ioo (-Z) (-z))
    (htan : ∀ ν ∈ S, twoStepLeftFreq z a ν * p ∈ Ico ((k : ℝ) * Real.pi)
      ((k : ℝ) * Real.pi + Real.pi / 2)) :
    StrictMonoOn (twoStepCharFn z Z p a) S := by
  have htan_anti := tan_mul_p_strictAntiOn_of_shifted hp0 ha k hS fun ν hν ↦
    ⟨by linarith [(htan ν hν).1, Real.pi_pos], (htan ν hν).2⟩
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have h1 := hS hν₁; have h2 := hS hν₂
  rw [twoStepCharFn_def, twoStepCharFn_def]
  have htanh_lt : Real.tanh (twoStepRightRate Z a ν₁ * (1 - p)) <
      Real.tanh (twoStepRightRate Z a ν₂ * (1 - p)) :=
    Real.tanh_lt_tanh_iff.mpr (mul_lt_mul_of_pos_right
      (twoStepRightRate_strictMonoOn ha h1.1.le h2.1.le hlt) (sub_pos.mpr hp1))
  have htan2_nn : 0 ≤ Real.tan (twoStepLeftFreq z a ν₂ * p) := by
    have hm := htan ν₂ hν₂
    have htan_eq : Real.tan (twoStepLeftFreq z a ν₂ * p) =
        Real.tan (twoStepLeftFreq z a ν₂ * p - (k : ℝ) * Real.pi) := by
      simpa only [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg] using
        (Real.tan_add_int_mul_pi (twoStepLeftFreq z a ν₂ * p) (-k)).symm
    rw [htan_eq]
    exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [hm.1]) (by linarith [hm.2])
  have hprod : (twoStepLeftFreq z a ν₂ / twoStepRightRate Z a ν₂) *
        Real.tan (twoStepLeftFreq z a ν₂ * p) <
      (twoStepLeftFreq z a ν₁ / twoStepRightRate Z a ν₁) *
        Real.tan (twoStepLeftFreq z a ν₁ * p) :=
    mul_lt_mul' (ratio_strictAntiOn ha h1 h2 hlt).le (htan_anti hν₁ hν₂ hlt) htan2_nn
      (div_pos (twoStepLeftFreq_pos ha h1.2) (twoStepRightRate_pos ha h1.1))
  linarith

/-- Strict monotonicity of `ODE.twoStepCharFn` on the top singularity-free interval
`Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z)`. -/
theorem strictMonoOn_twoStepCharFn_I0 {z Z p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) :
    StrictMonoOn (twoStepCharFn z Z p a) (Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z)) :=
  strictMonoOn_twoStepCharFn_of_mem_singularityFree hp0 hp1 ha 0
    (fun _ hν ↦ ⟨lt_of_le_of_lt (le_max_left _ _) hν.1, hν.2⟩)
    fun _ hν ↦ let hm := twoStepLeftFreq_mul_p_mem_Ioo_I0 hp0 ha hν
      ⟨by simpa using hm.1.le, by simpa using hm.2⟩

private lemma twoStepCharFn_pos_of_tan_nonpos {z Z p a ν : ℝ} (hp1 : p < 1) (ha : 0 < a)
    (hν : ν ∈ Ioo (-Z) (-z)) (htan : Real.tan (twoStepLeftFreq z a ν * p) ≤ 0) :
    0 < twoStepCharFn z Z p a ν := by
  have htanh : 0 < Real.tanh (twoStepRightRate Z a ν * (1 - p)) :=
    (Real.tanh_lt_tanh_iff.mpr
      (mul_pos (twoStepRightRate_pos ha hν.1) (sub_pos.mpr hp1))).trans_le' (by simp)
  have hrat : 0 < twoStepLeftFreq z a ν / twoStepRightRate Z a ν :=
    div_pos (twoStepLeftFreq_pos ha hν.2) (twoStepRightRate_pos ha hν.1)
  rw [twoStepCharFn_def]; nlinarith

/-- Uniqueness of roots of `ODE.twoStepCharFn` inside any singularity-free interval
`Ioo (max (-Z) (twoStepSingularity z p a (k + 1))) (min (-z) (twoStepSingularity z p a k))`
for `k ≥ 0`. -/
theorem unique_twoStepCharFn_eq_zero_of_singularityFree {z Z p a : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (k : ℤ) (hk : 0 ≤ k) :
    ∀ ν₁ ∈ Ioo (max (-Z) (twoStepSingularity z p a (k + 1)))
      (min (-z) (twoStepSingularity z p a k)),
    ∀ ν₂ ∈ Ioo (max (-Z) (twoStepSingularity z p a (k + 1)))
      (min (-z) (twoStepSingularity z p a k)),
    twoStepCharFn z Z p a ν₁ = 0 → twoStepCharFn z Z p a ν₂ = 0 → ν₁ = ν₂ := by
  have hk_p1 : 0 ≤ k + 1 := by omega
  let I := Ioo (max (-Z) (twoStepSingularity z p a (k + 1)))
    (min (-z) (twoStepSingularity z p a k))
  let S := {ν ∈ I | twoStepLeftFreq z a ν * p ∈
    Ico (((k + 1 : ℤ) : ℝ) * Real.pi) (((k + 1 : ℤ) : ℝ) * Real.pi + Real.pi / 2)}
  have hS_sub : S ⊆ Ioo (-Z) (-z) := fun _ hν ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) hν.1.1, lt_of_lt_of_le hν.1.2 (min_le_left _ _)⟩
  have hmono : StrictMonoOn (twoStepCharFn z Z p a) S :=
    strictMonoOn_twoStepCharFn_of_mem_singularityFree hp0 hp1 ha (k + 1) hS_sub fun _ hν ↦ hν.2
  have hmem_S : ∀ ν ∈ I, twoStepCharFn z Z p a ν = 0 → ν ∈ S := by
    intro ν hν hzero
    have hνI : ν ∈ Ioo (-Z) (-z) :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hν.1, lt_of_lt_of_le hν.2 (min_le_left _ _)⟩
    have hhi : twoStepLeftFreq z a ν * p < ((k + 1 : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
      have hm := twoStepLeftFreq_mul_p_mem_Ioo_of_singularity hp0 ha hk_p1
        (lt_of_le_of_lt (le_max_right _ _) hν.1) hνI.2
      push_cast at hm ⊢; linarith [hm.2]
    have hlo : Real.pi / 2 + (k : ℝ) * Real.pi < twoStepLeftFreq z a ν * p := by
      rw [← twoStepLeftFreq_mul_p_eq_of_singularity hp0 ha hk]
      exact mul_lt_mul_of_pos_right (twoStepLeftFreq_strictAntiOn ha hνI.2.le
        (twoStepSingularity_lt_neg hp0 ha k).le (lt_of_lt_of_le hν.2 (min_le_right _ _))) hp0
    have htan_pos : 0 < Real.tan (twoStepLeftFreq z a ν * p) := by
      by_contra hle; rw [not_lt] at hle
      exact (twoStepCharFn_pos_of_tan_nonpos hp1 ha hνI hle).ne' hzero
    refine ⟨hν, ?_, hhi⟩
    by_contra hlt; rw [not_le] at hlt
    have htan_eq : Real.tan (twoStepLeftFreq z a ν * p) =
        Real.tan (twoStepLeftFreq z a ν * p - ((k + 1 : ℤ) : ℝ) * Real.pi) := by
      simpa only [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg] using
        (Real.tan_add_int_mul_pi (twoStepLeftFreq z a ν * p) (-(k + 1))).symm
    rw [htan_eq, ← neg_neg (twoStepLeftFreq z a ν * p - _), Real.tan_neg] at htan_pos
    have hpos_arg : 0 < -((twoStepLeftFreq z a ν * p - ((k + 1 : ℤ) : ℝ) * Real.pi)) := by
      push_cast at hlt ⊢; linarith
    have hlt_pi2 : -((twoStepLeftFreq z a ν * p - ((k + 1 : ℤ) : ℝ) * Real.pi)) <
        Real.pi / 2 := by push_cast; linarith
    linarith [Real.tan_pos_of_pos_of_lt_pi_div_two hpos_arg hlt_pi2]
  intro ν₁ hν₁ ν₂ hν₂ hz₁ hz₂
  exact hmono.injOn (hmem_S ν₁ hν₁ hz₁) (hmem_S ν₂ hν₂ hz₂) (hz₁.trans hz₂.symm)

private lemma continuousAt_twoStepLeftFreq {z a ν : ℝ} : ContinuousAt (twoStepLeftFreq z a) ν :=
  ((continuous_const.mul (continuous_neg.sub continuous_const)).sqrt.div_const a).continuousAt

private lemma continuousAt_twoStepRightRate {Z a ν : ℝ} :
    ContinuousAt (twoStepRightRate Z a) ν :=
  ((continuous_const.mul (continuous_id.add continuous_const)).sqrt.div_const a).continuousAt

private lemma tendsto_const_sub_atTop {c : ℝ} {f : ℝ → ℝ} {l : Filter ℝ}
    (hf : Tendsto f l atTop) : Tendsto (fun x ↦ c - f x) l atBot := by
  rw [tendsto_atBot]
  intro b
  filter_upwards [hf.eventually (eventually_ge_atTop (c - b))] with x hx using by linarith

private lemma continuousOn_twoStepCharFn_I0 {z Z p a : ℝ} (hp0 : 0 < p) (ha : 0 < a) :
    ContinuousOn (twoStepCharFn z Z p a) (Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z)) := by
  intro ν hν
  have hω_ne : twoStepRightRate Z a ν ≠ 0 :=
    (twoStepRightRate_pos ha (lt_of_le_of_lt (le_max_left _ _) hν.1)).ne'
  have hm := twoStepLeftFreq_mul_p_mem_Ioo_I0 hp0 ha hν
  have hcos_ne : Real.cos (twoStepLeftFreq z a ν * p) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩).ne'
  have htan : ContinuousAt (Real.tan ∘ fun x ↦ twoStepLeftFreq z a x * p) ν :=
    ContinuousAt.comp (Real.continuousAt_tan.mpr hcos_ne)
      (continuousAt_twoStepLeftFreq.mul continuousAt_const)
  exact ((Real.continuous_tanh.continuousAt.comp
      (continuousAt_twoStepRightRate.mul continuousAt_const)).sub
    ((continuousAt_twoStepLeftFreq.div continuousAt_twoStepRightRate hω_ne).mul
      htan)).continuousWithinAt

private lemma tendsto_twoStepCharFn_right_I0 {z Z p a : ℝ} (ha : 0 < a) (hzZ : z < Z) :
    Tendsto (twoStepCharFn z Z p a) (𝓝[<] (-z))
      (𝓝 (Real.tanh (twoStepRightRate Z a (-z) * (1 - p)))) := by
  have hω_ne : twoStepRightRate Z a (-z) ≠ 0 := (twoStepRightRate_pos ha (by linarith)).ne'
  have hκ_t : Tendsto (twoStepLeftFreq z a) (𝓝[<] (-z)) (𝓝 0) := by
    simpa [twoStepLeftFreq_def] using
      (continuousAt_twoStepLeftFreq (z := z) (a := a) (ν := -z)).continuousWithinAt.tendsto
  have hω_t : Tendsto (twoStepRightRate Z a) (𝓝[<] (-z)) (𝓝 (twoStepRightRate Z a (-z))) :=
    continuousAt_twoStepRightRate.continuousWithinAt.tendsto
  have htanh_t : Tendsto (fun ν ↦ Real.tanh (twoStepRightRate Z a ν * (1 - p))) (𝓝[<] (-z))
      (𝓝 (Real.tanh (twoStepRightRate Z a (-z) * (1 - p)))) :=
    Real.continuous_tanh.continuousAt.tendsto.comp (hω_t.mul tendsto_const_nhds)
  have htan_t : Tendsto (fun ν ↦ Real.tan (twoStepLeftFreq z a ν * p)) (𝓝[<] (-z)) (𝓝 0) :=
    ((Real.continuousAt_tan.mpr (by simp)).tendsto.comp (hκ_t.mul tendsto_const_nhds)).trans
      (by simp)
  exact ((htanh_t.sub ((Tendsto.div hκ_t hω_t hω_ne).mul htan_t)).congr'
    (Eventually.of_forall fun _ ↦ (twoStepCharFn_def _ _ _ _ _).symm)).trans (by simp)

private lemma tendsto_twoStepCharFn_left_I0 {z Z p a : ℝ} (hp0 : 0 < p) (ha : 0 < a)
    (hzZ : z < Z) :
    Tendsto (twoStepCharFn z Z p a) (𝓝[>] (max (-Z) (twoStepSingularity z p a 0))) atBot := by
  have htend_atBot : ∀ {lo : ℝ}, Tendsto (fun ν ↦ (twoStepLeftFreq z a ν / twoStepRightRate Z a ν) *
      Real.tan (twoStepLeftFreq z a ν * p)) (𝓝[>] lo) atTop →
      Tendsto (twoStepCharFn z Z p a) (𝓝[>] lo) atBot := fun {lo} hprod ↦
    tendsto_atBot_mono (fun ν ↦ by
      rw [twoStepCharFn_def]; linarith [Real.tanh_lt_one (twoStepRightRate Z a ν * (1 - p))])
      (tendsto_const_sub_atTop (c := (1 : ℝ)) hprod)
  by_cases hcmp : -Z ≤ twoStepSingularity z p a 0
  · rw [max_eq_right hcmp]
    set ν₀ := twoStepSingularity z p a 0
    have hν₀_lt : ν₀ < -z := twoStepSingularity_lt_neg hp0 ha 0
    have htan_atTop : Tendsto (fun ν ↦ Real.tan (twoStepLeftFreq z a ν * p)) (𝓝[>] ν₀) atTop := by
      refine Real.tendsto_tan_pi_div_two.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hm : Tendsto (fun ν ↦ twoStepLeftFreq z a ν * p) (𝓝[>] ν₀)
            (𝓝 (twoStepLeftFreq z a ν₀ * p)) :=
          (continuousAt_twoStepLeftFreq.mul continuousAt_const).continuousWithinAt.tendsto
        have hpi : twoStepLeftFreq z a ν₀ * p = Real.pi / 2 := by
          simpa using twoStepLeftFreq_mul_p_eq_of_singularity hp0 ha le_rfl (z := z) (a := a)
        rwa [hpi] at hm
      · exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hν₀_lt) fun ν hν ↦ by
          simpa using (twoStepLeftFreq_mul_p_mem_Ioo_of_singularity hp0 ha le_rfl hν.1 hν.2).2
    by_cases hEq : -Z = ν₀
    · have hω_t : Tendsto (twoStepRightRate Z a) (𝓝[>] ν₀) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa [twoStepRightRate_def, ← hEq] using
          (continuousAt_twoStepRightRate (Z := Z) (a := a) (ν := ν₀)).continuousWithinAt.tendsto,
          Filter.eventually_of_mem self_mem_nhdsWithin fun ν hν ↦
            twoStepRightRate_pos ha (hEq ▸ hν)⟩
      have hrat_atTop : Tendsto (fun ν ↦ twoStepLeftFreq z a ν / twoStepRightRate Z a ν)
          (𝓝[>] ν₀) atTop :=
        (continuousAt_twoStepLeftFreq.continuousWithinAt.tendsto.pos_mul_atTop
          (twoStepLeftFreq_pos ha hν₀_lt) (tendsto_inv_nhdsGT_zero.comp hω_t)).congr
          fun ν ↦ (div_eq_mul_inv _ _).symm
      exact htend_atBot (hrat_atTop.atTop_mul_atTop₀ htan_atTop)
    · have hltZ : -Z < ν₀ := lt_of_le_of_ne hcmp hEq
      have hrat_t : Tendsto (fun ν ↦ twoStepLeftFreq z a ν / twoStepRightRate Z a ν)
          (𝓝[>] ν₀) (𝓝 (twoStepLeftFreq z a ν₀ / twoStepRightRate Z a ν₀)) :=
        (continuousAt_twoStepLeftFreq.div continuousAt_twoStepRightRate
          (twoStepRightRate_pos ha hltZ).ne').continuousWithinAt.tendsto
      exact htend_atBot (hrat_t.pos_mul_atTop
        (div_pos (twoStepLeftFreq_pos ha hν₀_lt) (twoStepRightRate_pos ha hltZ)) htan_atTop)
  · rw [not_le] at hcmp; rw [max_eq_left hcmp.le]
    have hm_at_Z : twoStepLeftFreq z a (-Z) * p ∈ Ioo 0 (Real.pi / 2) := by
      simpa using twoStepLeftFreq_mul_p_mem_Ioo_of_singularity hp0 ha le_rfl hcmp (by linarith)
    have hcos_ne : Real.cos (twoStepLeftFreq z a (-Z) * p) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hm_at_Z.1, Real.pi_pos], hm_at_Z.2⟩).ne'
    have htan_at_Z : ContinuousAt (Real.tan ∘ fun ν ↦ twoStepLeftFreq z a ν * p) (-Z) :=
      ContinuousAt.comp (Real.continuousAt_tan.mpr hcos_ne)
        (continuousAt_twoStepLeftFreq.mul continuousAt_const)
    have hω_t : Tendsto (twoStepRightRate Z a) (𝓝[>] (-Z)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa [twoStepRightRate_def] using
        (continuousAt_twoStepRightRate (Z := Z) (a := a) (ν := -Z)).continuousWithinAt.tendsto,
        Filter.eventually_of_mem self_mem_nhdsWithin fun ν hν ↦ twoStepRightRate_pos ha hν⟩
    have hrat_atTop : Tendsto (fun ν ↦ twoStepLeftFreq z a ν / twoStepRightRate Z a ν)
        (𝓝[>] (-Z)) atTop :=
      (continuousAt_twoStepLeftFreq.continuousWithinAt.tendsto.pos_mul_atTop
        (twoStepLeftFreq_pos ha (by linarith)) (tendsto_inv_nhdsGT_zero.comp hω_t)).congr
        fun ν ↦ (div_eq_mul_inv _ _).symm
    exact htend_atBot (hrat_atTop.atTop_mul_pos
      (Real.tan_pos_of_pos_of_lt_pi_div_two hm_at_Z.1 hm_at_Z.2)
      htan_at_Z.continuousWithinAt.tendsto)

theorem exists_dominantEigenvalue {z Z p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    (hzZ : z < Z) :
    ∃ ν ∈ Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z), twoStepCharFn z Z p a ν = 0 := by
  let lo := max (-Z) (twoStepSingularity z p a 0)
  have hlo_lt : lo < -z := max_lt (by linarith) (twoStepSingularity_lt_neg hp0 ha 0)
  have htanh_pos : 0 < Real.tanh (twoStepRightRate Z a (-z) * (1 - p)) :=
    (Real.tanh_lt_tanh_iff.mpr
      (mul_pos (twoStepRightRate_pos ha (by linarith)) (sub_pos.mpr hp1))).trans_le' (by simp)
  obtain ⟨ν₁, hν₁_neg, hν₁_mem⟩ :=
    (((tendsto_twoStepCharFn_left_I0 hp0 ha hzZ).eventually (eventually_lt_atBot 0)).and
      (Ioo_mem_nhdsGT hlo_lt)).exists
  obtain ⟨ν₂, hν₂_pos, hν₂_mem⟩ :=
    (((tendsto_twoStepCharFn_right_I0 ha hzZ).eventually (Ioi_mem_nhds htanh_pos)).and
      (Ioo_mem_nhdsLT hlo_lt)).exists
  have h12 : ν₁ < ν₂ := by
    by_contra hle
    have := (strictMonoOn_twoStepCharFn_I0 hp0 hp1 ha).monotoneOn hν₂_mem hν₁_mem (not_lt.mp hle)
    linarith
  have hcont : ContinuousOn (twoStepCharFn z Z p a) (Icc ν₁ ν₂) :=
    (continuousOn_twoStepCharFn_I0 hp0 ha).mono fun x hx ↦
      ⟨lt_of_lt_of_le hν₁_mem.1 hx.1, lt_of_le_of_lt hx.2 hν₂_mem.2⟩
  obtain ⟨ν, hν_Ioo, hν_zero⟩ := intermediate_value_Ioo h12.le hcont ⟨hν₁_neg, hν₂_pos⟩
  exact ⟨ν, ⟨lt_of_lt_of_le hν₁_mem.1 hν_Ioo.1.le, lt_of_le_of_lt hν_Ioo.2.le hν₂_mem.2⟩, hν_zero⟩

/-- The dominant (strictly largest) eigenvalue `ν₀` of the two-step Neumann Sturm–Liouville
problem, lying in `Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z)`. Totalized to `0` outside
`0 < p ∧ p < 1 ∧ 0 < a ∧ z < Z`. -/
noncomputable def dominantEigenvalue (z Z p a : ℝ) : ℝ :=
  if h : 0 < p ∧ p < 1 ∧ 0 < a ∧ z < Z then
    Classical.choose (exists_dominantEigenvalue h.1 h.2.1 h.2.2.1 h.2.2.2) else 0

/-- Defining formula for `ODE.dominantEigenvalue`. -/
theorem dominantEigenvalue_def (z Z p a : ℝ) :
    dominantEigenvalue z Z p a = if h : 0 < p ∧ p < 1 ∧ 0 < a ∧ z < Z then
      Classical.choose (exists_dominantEigenvalue h.1 h.2.1 h.2.2.1 h.2.2.2) else 0 := rfl

/-- Specification of `ODE.dominantEigenvalue`: it lies in the top singularity-free interval
`Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z)` and is a zero of `ODE.twoStepCharFn`. -/
theorem dominantEigenvalue_spec {z Z p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    (hzZ : z < Z) :
    dominantEigenvalue z Z p a ∈ Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z) ∧
      twoStepCharFn z Z p a (dominantEigenvalue z Z p a) = 0 := by
  have h : 0 < p ∧ p < 1 ∧ 0 < a ∧ z < Z := ⟨hp0, hp1, ha, hzZ⟩
  rw [dominantEigenvalue_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec (exists_dominantEigenvalue h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- Uniqueness of `ODE.dominantEigenvalue`: any root of `ODE.twoStepCharFn` in
`Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z)` equals `ODE.dominantEigenvalue z Z p a`. -/
theorem dominantEigenvalue_unique {z Z p a ν : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    (hzZ : z < Z) (hν : ν ∈ Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z))
    (hf : twoStepCharFn z Z p a ν = 0) : ν = dominantEigenvalue z Z p a := by
  have hspec := dominantEigenvalue_spec hp0 hp1 ha hzZ
  exact (strictMonoOn_twoStepCharFn_I0 hp0 hp1 ha).injOn hν hspec.1 (hf.trans hspec.2.symm)

/-- The eigenfunction `ODE.twoStepEigenfunction` at `ODE.dominantEigenvalue` with amplitude `α`
satisfies `ODE.IsTwoStepNeumannSol`. -/
theorem isTwoStepNeumannSol_dominantEigenvalue {z Z p a α : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hzZ : z < Z) :
    IsTwoStepNeumannSol z Z p a (dominantEigenvalue z Z p a)
      (twoStepEigenfunction z Z p a (dominantEigenvalue z Z p a) α) :=
  let hspec := dominantEigenvalue_spec hp0 hp1 ha hzZ
  isTwoStepNeumannSol_twoStepEigenfunction hp0 hp1 ha
    ⟨lt_of_le_of_lt (le_max_left _ _) hspec.1.1, hspec.1.2⟩ hspec.2

/-- `ODE.dominantEigenvalue z Z p a` is the strictly largest real eigenvalue admitting a nontrivial
`ODE.IsTwoStepNeumannSol`. -/
theorem le_dominantEigenvalue_of_isTwoStepNeumannSol {z Z p a ν : ℝ} {u : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hzZ : z < Z)
    (hu : IsTwoStepNeumannSol z Z p a ν u) (hu_ne : ∃ t ∈ Icc 0 1, u t ≠ 0) :
    ν ≤ dominantEigenvalue z Z p a := by
  have hu0_ne : u 0 ≠ 0 := fun h0 ↦
    let ⟨t, ht, hne⟩ := hu_ne; hne (isTwoStepNeumannSol_of_eq_zero hp0 hp1 hu h0 t ht)
  have hlt : ν < -z := not_le.mp fun hle ↦
    hu0_ne (eq_zero_of_isTwoStepNeumannSol_of_le_neg hp0 hp1 ha hzZ hle hu 0 ⟨le_rfl, zero_le_one⟩)
  have hspec := dominantEigenvalue_spec hp0 hp1 ha hzZ
  by_cases h_in : ν ∈ Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z)
  · have hνI : ν ∈ Ioo (-Z) (-z) := ⟨lt_of_le_of_lt (le_max_left _ _) h_in.1, h_in.2⟩
    exact (dominantEigenvalue_unique hp0 hp1 ha hzZ h_in
      ((isTwoStepNeumannSol_iff_twoStepCharFn hp0 hp1 ha hνI).mp ⟨hu, hu0_ne⟩).1).le
  · exact (not_lt.mp fun hlt2 ↦ h_in ⟨hlt2, hlt⟩).trans hspec.1.1.le

/-- Positivity of the dominant eigenfunction on `[0, 1]` when `α > 0`. -/
theorem twoStepEigenfunction_pos_of_dominant {z Z p a α t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hzZ : z < Z) (hα : 0 < α) (ht : t ∈ Icc 0 1) :
    0 < twoStepEigenfunction z Z p a (dominantEigenvalue z Z p a) α t := by
  have hspec := dominantEigenvalue_spec hp0 hp1 ha hzZ
  have hm := twoStepLeftFreq_mul_p_mem_Ioo_I0 hp0 ha hspec.1
  have hκ_pos : 0 < twoStepLeftFreq z a (dominantEigenvalue z Z p a) :=
    twoStepLeftFreq_pos ha hspec.1.2
  have hcos_p : 0 < Real.cos (twoStepLeftFreq z a (dominantEigenvalue z Z p a) * p) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩
  by_cases htp : t ≤ p
  · rw [twoStepEigenfunction_of_le htp]
    exact mul_pos hα (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1, hκ_pos, Real.pi_pos],
      (mul_le_mul_of_nonneg_left htp hκ_pos.le).trans_lt hm.2⟩)
  · rw [twoStepEigenfunction_of_gt (lt_of_not_ge htp)]
    exact mul_pos (mul_pos hα (div_pos hcos_p (Real.cosh_pos _))) (Real.cosh_pos _)

end DominantEigenvalue

/-! ## 4. Limiting Properties of the Dominant Eigenvalue -/

section Limits

/-- **(a)** `ODE.dominantEigenvalue z Z p a ∈ Ioo (-Z) (-z)`. -/
theorem dominantEigenvalue_mem_Ioo {z Z p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    (hzZ : z < Z) :
    dominantEigenvalue z Z p a ∈ Ioo (-Z) (-z) :=
  let h := (dominantEigenvalue_spec hp0 hp1 ha hzZ).1
  ⟨lt_of_le_of_lt (le_max_left _ _) h.1, h.2⟩

/-- **(b)** As `p → 0⁺`, `ODE.dominantEigenvalue z Z p a → -Z`. -/
theorem tendsto_dominantEigenvalue_p_zero {z Z a : ℝ} (ha : 0 < a) (hzZ : z < Z) :
    Tendsto (fun p ↦ dominantEigenvalue z Z p a) (𝓝[>] 0) (𝓝 (-Z)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let ν₁ : ℝ := min (-Z + ε / 2) ((-Z + -z) / 2)
  have hν₁_Ioo : ν₁ ∈ Ioo (-Z) (-z) :=
    ⟨lt_min (by linarith) (by linarith), min_lt_iff.mpr (Or.inr (by linarith))⟩
  have hsing_atBot : Tendsto (fun p ↦ twoStepSingularity z p a 0) (𝓝[>] 0) atBot := by
    have hinv2 : Tendsto (fun p : ℝ ↦ (p ^ 2)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).pow 2,
        Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦ sq_pos_of_pos hp⟩)
    have hprod : Tendsto (fun p : ℝ ↦ (p ^ 2)⁻¹ * (a ^ 2 / 2 * (Real.pi / 2) ^ 2))
        (𝓝[>] 0) atTop :=
      hinv2.atTop_mul_pos (by positivity) tendsto_const_nhds
    refine tendsto_atBot_mono (fun p ↦ ?_) (tendsto_const_sub_atTop (c := -z) hprod)
    rw [twoStepSingularity_def, Int.cast_zero, mul_zero, zero_add]
    have heq : a ^ 2 / 2 * (1 / (2 * p) * Real.pi) ^ 2 =
        (p ^ 2)⁻¹ * (a ^ 2 / 2 * (Real.pi / 2) ^ 2) := by ring
    linarith
  have hchar_pos : 0 < Real.tanh (twoStepRightRate Z a ν₁ * 1) :=
    (Real.tanh_lt_tanh_iff.mpr (by simpa using twoStepRightRate_pos ha hν₁_Ioo.1)).trans_le'
      (by simp)
  have hchar_t : Tendsto (fun p ↦ twoStepCharFn z Z p a ν₁) (𝓝[>] 0)
      (𝓝 (Real.tanh (twoStepRightRate Z a ν₁ * (1 - 0)))) := by
    have hp_t : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have htanh_t : Tendsto (fun p ↦ Real.tanh (twoStepRightRate Z a ν₁ * (1 - p))) (𝓝[>] 0)
        (𝓝 (Real.tanh (twoStepRightRate Z a ν₁ * (1 - 0)))) :=
      Real.continuous_tanh.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hp_t))
    have htan_t : Tendsto (fun p ↦ Real.tan (twoStepLeftFreq z a ν₁ * p)) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuousAt_tan.mpr (by simp)).tendsto.comp
        (tendsto_const_nhds.mul hp_t)).trans (by simp)
    simpa only [twoStepCharFn_def, mul_zero, sub_zero] using htanh_t.sub
      (tendsto_const_nhds.mul htan_t)
  have hev : ∀ᶠ p in 𝓝[>] 0,
      p ∈ Ioo (0 : ℝ) 1 ∧ twoStepSingularity z p a 0 < ν₁ ∧ 0 < twoStepCharFn z Z p a ν₁ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      hsing_atBot.eventually (eventually_lt_atBot ν₁),
      hchar_t.eventually (Ioi_mem_nhds (by simpa using hchar_pos))] with p h1 h2 h3
      using ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
  rcases hmem ⟨hdist, hp⟩ with ⟨hp01, hsing_lt, hfn_pos⟩
  have hspec := dominantEigenvalue_spec hp01.1 hp01.2 ha hzZ
  have hν₁_I0 : ν₁ ∈ Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z) :=
    ⟨max_lt hν₁_Ioo.1 hsing_lt, hν₁_Ioo.2⟩
  have hlt_ν₁ : dominantEigenvalue z Z p a < ν₁ := by
    by_contra hle; rw [not_lt] at hle
    have := (strictMonoOn_twoStepCharFn_I0 hp01.1 hp01.2 ha).monotoneOn hν₁_I0 hspec.1 hle
    linarith [hspec.2]
  have hgt_Z := (dominantEigenvalue_mem_Ioo hp01.1 hp01.2 ha hzZ).1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [min_le_left (-Z + ε / 2) ((-Z + -z) / 2)]⟩

/-- **(c)** As `a → 0⁺`, `ODE.dominantEigenvalue z Z p a → -z`. -/
theorem tendsto_dominantEigenvalue_a_zero {z Z p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hzZ : z < Z) :
    Tendsto (fun a ↦ dominantEigenvalue z Z p a) (𝓝[>] 0) (𝓝 (-z)) := by
  have hsing_t : Tendsto (fun a ↦ twoStepSingularity z p a 0) (𝓝[>] 0) (𝓝 (-z)) := by
    have ha_t : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [twoStepSingularity_def] using (tendsto_const_nhds.sub (((ha_t.pow 2).div_const 2).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦
        (((2 * ((0 : ℤ) : ℝ) + 1) / (2 * p)) * Real.pi) ^ 2) (𝓝[>] 0) (𝓝 _))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsing_t tendsto_const_nhds
    (Filter.eventually_of_mem self_mem_nhdsWithin fun a ha ↦
      (le_max_right _ _).trans (dominantEigenvalue_spec hp0 hp1 ha hzZ).1.1.le)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun a ha ↦
      (dominantEigenvalue_spec hp0 hp1 ha hzZ).1.2.le)

private lemma tendsto_tanh_div_nhdsNE_zero :
    Tendsto (fun x : ℝ ↦ Real.tanh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hd := hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_tanh 0)
  simpa [slope_def_field, Real.tanh_zero] using
    hd.congr fun x ↦ by simp [slope_def_field, Real.tanh_zero]

private lemma tendsto_const_mul_inv_atTop_nhdsNE {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun a : ℝ ↦ c * a⁻¹) atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
      Tendsto (fun a : ℝ ↦ c * a⁻¹) atTop (𝓝 (c * 0))),
    Filter.eventually_of_mem (Ioi_mem_atTop 0) fun a ha ↦
      mul_ne_zero hc (inv_ne_zero (Set.mem_Ioi.mp ha).ne')⟩

/-- **(d)** As `a → ∞`, `ODE.dominantEigenvalue z Z p a → -p * z - (1 - p) * Z`. -/
theorem tendsto_dominantEigenvalue_a_atTop {z Z p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hzZ : z < Z) :
    Tendsto (fun a ↦ dominantEigenvalue z Z p a) atTop (𝓝 (-p * z - (1 - p) * Z)) := by
  let νinf := -p * z - (1 - p) * Z
  have hνinf_Ioo : νinf ∈ Ioo (-Z) (-z) := ⟨by nlinarith, by nlinarith⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ν₁ := max ((-Z + νinf) / 2) (νinf - ε / 2); let ν₂ := min ((-z + νinf) / 2) (νinf + ε / 2)
  have hν₁_Ioo : ν₁ ∈ Ioo (-Z) (-z) := ⟨lt_max_iff.mpr (Or.inl (by linarith [hνinf_Ioo.1])),
    max_lt (by linarith [hνinf_Ioo.1, hνinf_Ioo.2]) (by linarith [hνinf_Ioo.2])⟩
  have hν₂_Ioo : ν₂ ∈ Ioo (-Z) (-z) :=
    ⟨lt_min (by linarith [hνinf_Ioo.1, hνinf_Ioo.2]) (by linarith [hνinf_Ioo.1]),
     min_lt_iff.mpr (Or.inl (by linarith [hνinf_Ioo.2]))⟩
  have h_lim : ∀ ν ∈ Ioo (-Z) (-z), Tendsto (fun a ↦ a * twoStepCharFn z Z p a ν) atTop
      (𝓝 (2 * (ν - νinf) / Real.sqrt (2 * (ν + Z)))) := by
    intro ν hν
    let cZ := Real.sqrt (2 * (ν + Z)); let cz := Real.sqrt (2 * (-ν - z))
    have hcZ_pos : 0 < cZ := Real.sqrt_pos.mpr (by linarith [hν.1])
    have hcz_pos : 0 < cz := Real.sqrt_pos.mpr (by linarith [hν.2])
    have h_eq : ∀ᶠ a in atTop, a * twoStepCharFn z Z p a ν =
        cZ * (1 - p) * (Real.tanh ((cZ * (1 - p)) * a⁻¹) / ((cZ * (1 - p)) * a⁻¹)) -
          (cz ^ 2 / cZ) * p * (Real.tan ((cz * p) * a⁻¹) / ((cz * p) * a⁻¹)) := by
      refine Filter.eventually_of_mem (Ioi_mem_atTop 0) fun a ha ↦ ?_
      have ha_ne : a ≠ 0 := (Set.mem_Ioi.mp ha).ne'
      rw [twoStepCharFn_def, twoStepLeftFreq_def, twoStepRightRate_def]
      change a * (Real.tanh (cZ / a * (1 - p)) - (cz / a / (cZ / a)) * Real.tan (cz / a * p)) = _
      have h1 := mul_ne_zero (mul_ne_zero hcZ_pos.ne' (sub_pos.mpr hp1).ne') (inv_ne_zero ha_ne)
      have h2 := mul_ne_zero (mul_ne_zero hcz_pos.ne' hp0.ne') (inv_ne_zero ha_ne)
      rw [show cZ / a * (1 - p) = (cZ * (1 - p)) * a⁻¹ by ring,
        show cz / a * p = (cz * p) * a⁻¹ by ring, div_div_div_cancel_right₀ ha_ne cz cZ]
      field_simp [ha_ne, h1, h2, hcZ_pos.ne']
    have hlim_val : cZ * (1 - p) * 1 - (cz ^ 2 / cZ) * p * 1 = 2 * (ν - νinf) / cZ := by
      rw [eq_div_iff hcZ_pos.ne']
      calc (cZ * (1 - p) * 1 - (cz ^ 2 / cZ) * p * 1) * cZ
          = cZ ^ 2 * (1 - p) - cz ^ 2 * p := by field_simp [hcZ_pos.ne']
        _ = 2 * (ν - νinf) := by
            rw [Real.sq_sqrt (by linarith [hν.1]), Real.sq_sqrt (by linarith [hν.2])]
            dsimp [νinf]; ring
    refine Tendsto.congr' (EventuallyEq.symm h_eq) (hlim_val ▸ ?_)
    exact (tendsto_const_nhds.mul (tendsto_tanh_div_nhdsNE_zero.comp
        (tendsto_const_mul_inv_atTop_nhdsNE (mul_ne_zero hcZ_pos.ne' (sub_pos.mpr hp1).ne')))).sub
      (tendsto_const_nhds.mul (Real.tendsto_tan_div_nhdsNE_zero.comp
        (tendsto_const_mul_inv_atTop_nhdsNE (mul_ne_zero hcz_pos.ne' hp0.ne'))))
  have hsing_atBot : Tendsto (fun a ↦ twoStepSingularity z p a 0) atTop atBot := by
    have hpi : 0 < (((2 * ((0 : ℤ) : ℝ) + 1) / (2 * p)) * Real.pi) ^ 2 / 2 := by
      rw [Int.cast_zero, mul_zero, zero_add]; positivity
    have hprod := (tendsto_pow_atTop (by omega : 2 ≠ 0)).atTop_mul_pos hpi tendsto_const_nhds
    exact tendsto_atBot_mono (fun a ↦ by rw [twoStepSingularity_def]; linarith)
      (tendsto_const_sub_atTop (c := -z) hprod)
  have hν₁_lt : ν₁ < νinf := max_lt (by linarith [hνinf_Ioo.1]) (by linarith)
  have hν₂_gt : νinf < ν₂ := lt_min (by linarith [hνinf_Ioo.2]) (by linarith)
  have hneg_lim : 2 * (ν₁ - νinf) / Real.sqrt (2 * (ν₁ + Z)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr (by linarith [hν₁_Ioo.1]))
  have hpos_lim : 0 < 2 * (ν₂ - νinf) / Real.sqrt (2 * (ν₂ + Z)) :=
    div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith [hν₂_Ioo.1]))
  have hev_all : ∀ᶠ a in atTop, 0 < a ∧ twoStepSingularity z p a 0 < ν₁ ∧
      a * twoStepCharFn z Z p a ν₁ < 0 ∧ 0 < a * twoStepCharFn z Z p a ν₂ := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ), hsing_atBot.eventually (eventually_lt_atBot ν₁),
      (h_lim ν₁ hν₁_Ioo).eventually (Iio_mem_nhds hneg_lim),
      (h_lim ν₂ hν₂_Ioo).eventually (Ioi_mem_nhds hpos_lim)] with a h1 h2 h3 h4
      using ⟨h1, h2, h3, h4⟩
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨A, fun a ha ↦ ?_⟩
  rcases hA a ha with ⟨ha0, hsing, hfn1, hfn2⟩
  have hfn1' : twoStepCharFn z Z p a ν₁ < 0 := neg_of_mul_neg_right hfn1 ha0.le
  have hfn2' : 0 < twoStepCharFn z Z p a ν₂ := pos_of_mul_pos_right hfn2 ha0.le
  have hspec := dominantEigenvalue_spec hp0 hp1 ha0 hzZ
  have hν₁_I0 : ν₁ ∈ Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z) :=
    ⟨max_lt hν₁_Ioo.1 hsing, hν₁_Ioo.2⟩
  have hν₂_I0 : ν₂ ∈ Ioo (max (-Z) (twoStepSingularity z p a 0)) (-z) :=
    ⟨max_lt hν₂_Ioo.1 (hsing.trans (hν₁_lt.trans hν₂_gt)), hν₂_Ioo.2⟩
  have hmono := (strictMonoOn_twoStepCharFn_I0 (z := z) (Z := Z) hp0 hp1 ha0).monotoneOn
  have hgt_ν₁ : ν₁ < dominantEigenvalue z Z p a := by
    by_contra hle; linarith [hmono hspec.1 hν₁_I0 (not_lt.mp hle), hspec.2]
  have hlt_ν₂ : dominantEigenvalue z Z p a < ν₂ := by
    by_contra hle; linarith [hmono hν₂_I0 hspec.1 (not_lt.mp hle), hspec.2]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right ((-Z + νinf) / 2) (νinf - ε / 2)],
    by linarith [min_le_right ((-z + νinf) / 2) (νinf + ε / 2)]⟩

end Limits

/-! ## 5. Nontrivial Witnesses -/

section Witnesses

/-- Active witness: for `(z, Z, p, a) = (2, 40, 1 / 4, 1)`, `ODE.dominantEigenvalue` lies in
`(-40, -2)`. -/
theorem dominantEigenvalue_witness_mem_Ioo :
    dominantEigenvalue 2 40 (1 / 4) 1 ∈ Ioo (-40 : ℝ) (-2) :=
  dominantEigenvalue_mem_Ioo (by norm_num) (by norm_num) one_pos (by norm_num)

/-- Active witness: the dominant eigenfunction for `(2, 40, 1 / 4, 1)` with unit initial value
is strictly positive everywhere on `[0, 1]`. -/
theorem twoStepEigenfunction_witness_pos {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < twoStepEigenfunction 2 40 (1 / 4) 1 (dominantEigenvalue 2 40 (1 / 4) 1) 1 t :=
  twoStepEigenfunction_pos_of_dominant (by norm_num) (by norm_num) one_pos (by norm_num) one_pos ht

/-- Negative witness: at `ν = -1 ≥ -2`, there is no nontrivial solution to
`ODE.IsTwoStepNeumannSol 2 40 (1 / 4) 1 (-1)`. -/
theorem not_nontrivial_isTwoStepNeumannSol_ge_neg_witness :
    ¬ ∃ u : ℝ → ℝ, IsTwoStepNeumannSol 2 40 (1 / 4) 1 (-1) u ∧
      ∃ t ∈ Icc 0 1, u t ≠ 0 := by
  rintro ⟨u, hu, t, ht, hne⟩
  exact hne (eq_zero_of_isTwoStepNeumannSol_of_le_neg (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) hu t ht)

end Witnesses

end ODE
