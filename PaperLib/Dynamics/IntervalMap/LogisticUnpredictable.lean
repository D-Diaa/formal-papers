/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import PaperLib.Dynamics.Topological.UnpredictableFilter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unpredictable Logistic-Map Orbits and Exponentially Filtered Functions

This module realizes a concrete two-sided unpredictable orbit in $[0, 1]$ for the quadratic
logistic map $L_{3.91}(x) = 3.91\, x (1 - x)$ (reusing `Dynamics.logisticMap` from
`PaperLib.Dynamics.IntervalMap.TentLogistic`) via the contracting two-branch expanding-horseshoe
coding theorem of `PaperLib.Dynamics.Topological.UnpredictableFilter`, and applies the rate-$2$
exponential filter to obtain a concrete bounded, uniformly continuous, unpredictable real function
$\Theta : \mathbb{R} \to [0, 1/2]$.

## Main declarations

* `Dynamics.logisticUnpredictableOrbit391` (`_mem_Icc`, `_succ`),
  `Dynamics.isUnpredictableSeq_logisticUnpredictableOrbit391`.
* `Dynamics.logisticUnpredictableFunction` (`_def`, `_mem_Icc`),
  `Dynamics.continuous_logisticUnpredictableFunction`,
  `Dynamics.uniformContinuous_logisticUnpredictableFunction`,
  `Dynamics.abs_logisticUnpredictableFunction_le`,
  `Dynamics.isBounded_range_logisticUnpredictableFunction`,
  `Dynamics.isUnpredictable_logisticUnpredictableFunction`.
-/

public section

namespace Dynamics

open Set

section LogisticUnpredictable

private lemma expanding_of_abs_deriv_ge {F F' : ℝ → ℝ} {a b c : ℝ} (hF : Continuous F)
    (hderiv : ∀ x, HasDerivAt F (F' x) x) (hbound : ∀ x ∈ Set.Icc a b, c ≤ |F' x|) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, c * |x - y| ≤ |F x - F y| := by
  have hlt : ∀ u v, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v → c * (v - u) ≤ |F v - F u| := by
    intro u v hu hv huv
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope F F' huv hF.continuousOn fun t _ ↦ hderiv t
    have hpos : 0 < v - u := sub_pos.mpr huv
    have h1 := hbound ξ ⟨hu.1.trans hξ.1.le, hξ.2.le.trans hv.2⟩
    rw [hslope, abs_div, abs_of_pos hpos, le_div_iff₀ hpos] at h1
    exact h1
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_of_neg (sub_neg.mpr hxy), neg_sub, abs_sub_comm]; exact hlt x y hx hy hxy
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · rw [abs_of_pos (sub_pos.mpr hyx)]; exact hlt y x hy hx hyx

private lemma logistic391_deriv (x : ℝ) :
    HasDerivAt (logisticMap (391 / 100)) ((391 / 100) * (1 - 2 * x)) x := by
  rw [logisticMap_def]
  have hd := ((hasDerivAt_id x).const_mul (391 / 100 : ℝ)).mul
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  exact hd.congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)

private lemma logistic391_comp_deriv (x : ℝ) :
    HasDerivAt (fun t ↦ logisticMap (391 / 100) (logisticMap (391 / 100) t))
      ((391 / 100) ^ 2 * (1 - 2 * x) * (1 - 2 * logisticMap (391 / 100) x)) x :=
  ((logistic391_deriv (logisticMap (391 / 100) x)).comp x (logistic391_deriv x)).congr_deriv
    (by ring)

private lemma logistic391_cubic_lower_bound {u : ℝ} (hu : u ∈ Set.Icc (1 / 10 : ℝ) (3 / 5)) :
    (7 / 5 : ℝ) ≤ (391 / 100) ^ 2 * ((191 / 200) * u - (391 / 200) * u ^ 3) := by
  have hconc : ((191 / 200 : ℝ) * u - (391 / 200) * u ^ 3) - (18709 / 200000) -
      (11435 / 100000) * (u - 1 / 10) =
      (391 / 200) * (u - 1 / 10) * (3 / 5 - u) * (u + 7 / 10) := by ring
  have h1 : 0 ≤ u - 1 / 10 := sub_nonneg.mpr hu.1
  have h2 : 0 ≤ 3 / 5 - u := sub_nonneg.mpr hu.2
  have h3 : 0 ≤ u + 7 / 10 := by linarith [hu.1]
  have hrhs : 0 ≤ (391 / 200 : ℝ) * (u - 1 / 10) * (3 / 5 - u) * (u + 7 / 10) := by positivity
  have hf_ge : (18709 / 200000 : ℝ) ≤ (191 / 200) * u - (391 / 200) * u ^ 3 := by linarith
  exact (by norm_num : (7 / 5 : ℝ) ≤ (391 / 100) ^ 2 * (18709 / 200000)).trans
    (mul_le_mul_of_nonneg_left hf_ge (by positivity))

private lemma exists_logisticUnpredictableOrbit391 :
    ∃ ψ : ℤ → ℝ, (∀ n : ℤ, ψ n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n : ℤ, ψ (n + 1) = logisticMap (391 / 100) (ψ n)) ∧ IsUnpredictableSeq ψ := by
  set L : ℝ → ℝ := logisticMap (391 / 100)
  set F : ℝ → ℝ := fun x ↦ L (L x)
  have hL_cont : Continuous L := continuous_logisticMap (391 / 100)
  have hF_cont : Continuous F := hL_cont.comp hL_cont
  have hcov₀ : Set.Icc (1 / 5 : ℝ) (4 / 5) ⊆ F '' Set.Icc (1 / 5) (9 / 20) :=
    (Set.Icc_subset_Icc (by norm_num [F, L, logisticMap_apply])
      (by norm_num [F, L, logisticMap_apply])).trans
      (intermediate_value_Icc' (by norm_num) hF_cont.continuousOn)
  have hcov₁ : Set.Icc (1 / 5 : ℝ) (4 / 5) ⊆ F '' Set.Icc (11 / 20) (4 / 5) :=
    (Set.Icc_subset_Icc (by norm_num [F, L, logisticMap_apply])
      (by norm_num [F, L, logisticMap_apply])).trans
      (intermediate_value_Icc (by norm_num) hF_cont.continuousOn)
  have hexp₀ : ∀ x ∈ Set.Icc (1 / 5 : ℝ) (9 / 20), ∀ y ∈ Set.Icc (1 / 5 : ℝ) (9 / 20),
      (7 / 5 : ℝ) * |x - y| ≤ |F x - F y| :=
    expanding_of_abs_deriv_ge hF_cont logistic391_comp_deriv fun x hx ↦ by
      have hid : -((391 / 100 : ℝ) ^ 2 * (1 - 2 * x) * (1 - 2 * L x)) =
          (391 / 100) ^ 2 * ((191 / 200) * (1 - 2 * x) - (391 / 200) * (1 - 2 * x) ^ 3) := by
        simp only [L, logisticMap_apply]; ring
      have hlb := logistic391_cubic_lower_bound (u := 1 - 2 * x)
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [abs_of_neg (by linarith)]; linarith
  have hexp₁ : ∀ x ∈ Set.Icc (11 / 20 : ℝ) (4 / 5), ∀ y ∈ Set.Icc (11 / 20 : ℝ) (4 / 5),
      (7 / 5 : ℝ) * |x - y| ≤ |F x - F y| :=
    expanding_of_abs_deriv_ge hF_cont logistic391_comp_deriv fun x hx ↦ by
      have hid : (391 / 100 : ℝ) ^ 2 * (1 - 2 * x) * (1 - 2 * L x) =
          (391 / 100) ^ 2 * ((191 / 200) * (2 * x - 1) - (391 / 200) * (2 * x - 1) ^ 3) := by
        simp only [L, logisticMap_apply]; ring
      have hlb := logistic391_cubic_lower_bound (u := 2 * x - 1)
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨y, hy_mem, hy_orb, hy_unp⟩ := exists_twoSided_orbit_unpredictable_of_twoBranch_expanding
    hF_cont (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcov₀ hexp₀ hcov₁ hexp₁
  exact exists_twoSided_orbit_unpredictable_of_iterate_two hL_cont
    (mapsTo_logisticMap_unitInterval (by norm_num) (by norm_num))
    (fun k ↦ ⟨by linarith [(hy_mem k).1], by linarith [(hy_mem k).2]⟩)
    hy_orb hy_unp

/-- A concrete two-sided unpredictable orbit in `[0, 1]` of the logistic map
`Dynamics.logisticMap (391 / 100)`. -/
noncomputable def logisticUnpredictableOrbit391 : ℤ → ℝ :=
  Classical.choose exists_logisticUnpredictableOrbit391

/-- Every point of `Dynamics.logisticUnpredictableOrbit391` lies in `[0, 1]`. -/
theorem logisticUnpredictableOrbit391_mem_Icc (n : ℤ) :
    logisticUnpredictableOrbit391 n ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec exists_logisticUnpredictableOrbit391).1 n

/-- `Dynamics.logisticUnpredictableOrbit391` is a two-sided orbit of
`Dynamics.logisticMap (391 / 100)`. -/
theorem logisticUnpredictableOrbit391_succ (n : ℤ) :
    logisticUnpredictableOrbit391 (n + 1) =
      logisticMap (391 / 100) (logisticUnpredictableOrbit391 n) :=
  (Classical.choose_spec exists_logisticUnpredictableOrbit391).2.1 n

/-- `Dynamics.logisticUnpredictableOrbit391` is an unpredictable sequence. -/
theorem isUnpredictableSeq_logisticUnpredictableOrbit391 :
    IsUnpredictableSeq logisticUnpredictableOrbit391 :=
  (Classical.choose_spec exists_logisticUnpredictableOrbit391).2.2

private lemma norm_logisticUnpredictableOrbit391_le_one (n : ℤ) :
    ‖logisticUnpredictableOrbit391 n‖ ≤ 1 := by
  have h := logisticUnpredictableOrbit391_mem_Icc n
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- Concrete bounded, uniformly continuous, unpredictable real function obtained by applying the
rate-`2` exponential filter to `Dynamics.logisticUnpredictableOrbit391`. -/
noncomputable def logisticUnpredictableFunction : ℝ → ℝ :=
  expFilteredStep 2 logisticUnpredictableOrbit391

/-- Definitional unfolding of `Dynamics.logisticUnpredictableFunction`. -/
theorem logisticUnpredictableFunction_def :
    logisticUnpredictableFunction = expFilteredStep 2 logisticUnpredictableOrbit391 := by rfl

/-- `Dynamics.logisticUnpredictableFunction` is continuous on `ℝ`. -/
theorem continuous_logisticUnpredictableFunction :
    Continuous logisticUnpredictableFunction :=
  continuous_expFilteredStep two_pos norm_logisticUnpredictableOrbit391_le_one

/-- `Dynamics.logisticUnpredictableFunction` is uniformly continuous on `ℝ`. -/
theorem uniformContinuous_logisticUnpredictableFunction :
    UniformContinuous logisticUnpredictableFunction :=
  uniformContinuous_expFilteredStep two_pos norm_logisticUnpredictableOrbit391_le_one

/-- `Dynamics.logisticUnpredictableFunction` takes values in `[0, 1 / 2]`. -/
theorem logisticUnpredictableFunction_mem_Icc (t : ℝ) :
    logisticUnpredictableFunction t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rw [logisticUnpredictableFunction_def]
  simpa only [zero_div] using
    expFilteredStep_mem_Icc_of_mem_Icc two_pos logisticUnpredictableOrbit391_mem_Icc t

/-- Pointwise absolute-value bound `|logisticUnpredictableFunction t| ≤ 1 / 2`. -/
theorem abs_logisticUnpredictableFunction_le (t : ℝ) :
    |logisticUnpredictableFunction t| ≤ 1 / 2 := by
  have h := logisticUnpredictableFunction_mem_Icc t
  rw [abs_of_nonneg h.1]
  exact h.2

/-- `Dynamics.logisticUnpredictableFunction` has bounded range. -/
theorem isBounded_range_logisticUnpredictableFunction :
    Bornology.IsBounded (Set.range logisticUnpredictableFunction) :=
  isBounded_range_expFilteredStep two_pos norm_logisticUnpredictableOrbit391_le_one

/-- `Dynamics.logisticUnpredictableFunction` is unpredictable. -/
theorem isUnpredictable_logisticUnpredictableFunction :
    IsUnpredictable logisticUnpredictableFunction :=
  isUnpredictable_expFilteredStep two_pos norm_logisticUnpredictableOrbit391_le_one
    isUnpredictableSeq_logisticUnpredictableOrbit391

end LogisticUnpredictable

end Dynamics
