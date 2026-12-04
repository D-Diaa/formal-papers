/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Vidossich's Minimal-Period Inequality and Nagumo Second-Order Bounds

Reusable Layer 3 theory for minimal-period lower bounds on periodic orbits of autonomous
second-order differential equations in real Banach spaces and Nagumo-type uniform `C¹` a priori
bounds for periodic solutions of second-order Newtonian homotopies in real inner product spaces:

1. **Vidossich's minimal-period inequality**: for any continuous `p`-periodic mean-zero curve
   `V : ℝ → E` in a real Banach space `E` with half-period oscillation modulus `U`, we prove the
   pointwise and supremum bounds `p * ‖V t‖ ≤ 2 * ∫ u in 0..(p / 2), U u` and
   `p * sSup (Set.range (fun t ↦ ‖V t‖)) ≤ 2 * ∫ u in 0..(p / 2), U u`, together with the sharp
   Lipschitz specialization `‖V t‖ ≤ L * p / 4`.
2. **Double-Vidossich minimal-period bounds for second-order ODEs**: applying Vidossich's
   inequality sequentially to `deriv x` and `deriv (deriv x)` for any non-constant `p`-periodic
   `C²` solution of `x'' = -F(x)` with `F` `K`-Lipschitz on `closedBall 0 M`, we establish the
   sharp Banach-space lower bound `16 ≤ K * p ^ 2` (hence `16 / K ≤ p ^ 2` and `1 / K ≤ p ^ 2`),
   its Fréchet-derivative corollary on `closedBall 0 M`, and the rescaled Newtonian consequence
   `2 / (π * √K) ≤ |λ|` for non-constant `2π`-periodic solutions of `u'' = -λ² • F(u)`.
3. **Nagumo `C¹` a priori bounds for second-order Newtonian homotopies**: for a real inner product
   space `E`, vector field `F : E → E` satisfying the radial inward-pointing condition
   `∀ x, R < ‖x‖ → ⟪F x, x⟫_ℝ < 0`, and any `ρ ∈ [0, 1]`, every `p`-periodic `C²` solution of
   `x'' = -ρ • F(x) + (1 - ρ) • x` obeys `‖x t‖ ≤ R` and `‖deriv x t‖ ≤ (p / 2) * max M' R`
   (hence `‖deriv x t‖ ≤ p * (M' + R)`), yielding a uniform `ρ`-independent `C¹` bound in proper
   inner product spaces when `F` is continuous.
4. **Non-vacuity and sharpness witnesses**: active harmonic oscillator witness `cos t`,
   counterexample without the mean-zero assumption, sawtooth counterexample `Int.fract t - 1 / 2`
   demonstrating failure without continuity / wrap-around modulus, and linear and non-constant
   cosine Nagumo witnesses on `ℝ`.

## Main declarations

* `ODE.periodic_bddAbove_range_norm`: boundedness above of `Set.range (fun t ↦ ‖V t‖)` for a
  continuous periodic function.
* `ODE.vidossich_norm_le`, `ODE.vidossich_sSup_norm_le`, `ODE.vidossich_lipschitz_norm_le`,
  `ODE.vidossich_lipschitz_sSup_norm_le`: Vidossich's inequality in real Banach spaces and its
  Lipschitz specialization.
* `ODE.autonomous_secondOrder_sixteen_le_mul_period_sq`,
  `ODE.autonomous_secondOrder_period_sq_ge_sixteen_div`,
  `ODE.autonomous_secondOrder_period_sq_ge_inv`,
  `ODE.autonomous_secondOrder_period_sq_ge_sixteen_div_of_fderiv`,
  `ODE.autonomous_secondOrder_period_sq_ge_inv_of_fderiv`: double-Vidossich minimal-period lower
  bounds for autonomous second-order ODEs in real Banach spaces.
* `ODE.rescaled_secondOrder_sixteen_le`, `ODE.rescaled_secondOrder_two_pi_abs_ge`,
  `ODE.rescaled_secondOrder_two_pi_abs_ge_of_fderiv`: parameter separation bounds for rescaled
  periodic Newtonian systems `u'' = -λ² • F(u)`.
* `ODE.second_deriv_nonpos_of_isLocalMax`: second-derivative nonpositivity at a local maximum.
* `ODE.nagumo_norm_le`, `ODE.nagumo_deriv_norm_le_half_max`, `ODE.nagumo_deriv_norm_le`,
  `ODE.nagumo_exists_apriori_bound`: Nagumo `C⁰` and `C¹` a priori bounds for periodic solutions of
  second-order Newtonian homotopies in real inner product spaces.
* `ODE.vidossich_harmonic_oscillator_witness`, `ODE.vidossich_mean_zero_sharp`,
  `ODE.vidossich_sawtooth_continuity_sharp`, `ODE.nagumo_linear_witness`,
  `ODE.nagumo_cosine_witness`: active and sharpness witnesses.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace ODE

/-! ### 1. Periodic Helper Lemmas and Vidossich's Inequality -/

section PeriodicHelpers

private lemma periodic_exists_mem_Icc {α : Type*} {f : ℝ → α} {p : ℝ}
    (hf : Periodic f p) (hp : 0 < p) (a t : ℝ) :
    ∃ s ∈ Icc a (a + p), f s = f t := by
  let k : ℤ := ⌊(t - a) / p⌋
  refine ⟨t - (k : ℝ) * p, ⟨?_, ?_⟩, ?_⟩
  · have hle : (k : ℝ) ≤ (t - a) / p := Int.floor_le ((t - a) / p)
    have hmul : (k : ℝ) * p ≤ t - a := (le_div_iff₀ hp).mp hle
    linarith
  · have hlt : (t - a) / p < (k : ℝ) + 1 := Int.lt_floor_add_one ((t - a) / p)
    have hmul : t - a < ((k : ℝ) + 1) * p := (div_lt_iff₀ hp).mp hlt
    linarith
  · simpa [sub_eq_add_neg, zsmul_eq_mul] using hf.int_mul (-k) t

private lemma periodic_exists_isMaxOn_univ {g : ℝ → ℝ} {p : ℝ}
    (hg_cont : Continuous g) (hg_per : Periodic g p) (hp : 0 < p) (a : ℝ) :
    ∃ t₀ ∈ Icc a (a + p), ∀ t : ℝ, g t ≤ g t₀ := by
  have hne : (Icc a (a + p)).Nonempty := ⟨a, left_mem_Icc.mpr (by linarith)⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont.continuousOn
  refine ⟨t₀, ht₀_mem, fun t ↦ ?_⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := periodic_exists_mem_Icc hg_per hp a t
  rw [← hs_eq]
  exact ht₀_max hs_mem

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {p : ℝ} (hx_per : Periodic x p) : Periodic (deriv x) p := by
  intro t
  have hcomp : deriv (fun s ↦ x (s + p)) t = deriv x (t + p) := deriv_comp_add_const x p t
  have heq : (fun s ↦ x (s + p)) = x := funext hx_per
  rw [← hcomp, heq]

end PeriodicHelpers

section Vidossich

variable {E : Type*} [NormedAddCommGroup E]

/-- The norm range `Set.range (fun t ↦ ‖V t‖)` of a continuous `p`-periodic function `V : ℝ → E`
with `0 < p` is bounded above. -/
theorem periodic_bddAbove_range_norm {V : ℝ → E} {p : ℝ}
    (hV_cont : Continuous V) (hV_per : Periodic V p) (hp : 0 < p) :
    BddAbove (range fun t ↦ ‖V t‖) := by
  obtain ⟨t₀, _, ht₀⟩ :=
    periodic_exists_isMaxOn_univ hV_cont.norm (fun t ↦ congrArg norm (hV_per t)) hp 0
  refine ⟨‖V t₀‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ht₀ t

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- **Vidossich's minimal-period inequality (pointwise form)**: if `V : ℝ → E` is a continuous
`p`-periodic mean-zero curve in a real Banach space (`0 < p`), and `U : ℝ → ℝ` is interval
integrable on `[0, p / 2]` with `‖V t - V s‖ ≤ U (t - s)` whenever `0 ≤ t - s ≤ p / 2`, then
`p * ‖V t‖ ≤ 2 * ∫ u in 0..(p / 2), U u` for every `t : ℝ`. -/
theorem vidossich_norm_le {V : ℝ → E} {U : ℝ → ℝ} {p : ℝ}
    (hp : 0 < p) (hV_cont : Continuous V) (hV_per : Periodic V p)
    (hV_mean : ∫ t in (0 : ℝ)..p, V t = 0)
    (hU_int : IntervalIntegrable U volume 0 (p / 2))
    (hVU : ∀ s t : ℝ, 0 ≤ t - s → t - s ≤ p / 2 → ‖V t - V s‖ ≤ U (t - s)) :
    ∀ t : ℝ, p * ‖V t‖ ≤ 2 * ∫ u in (0 : ℝ)..(p / 2), U u := by
  intro t
  have hmean_shift : ∫ s in (t - p / 2)..(t + p / 2), V s = 0 := by
    have h1 := hV_per.intervalIntegral_add_eq (t - p / 2) 0
    have heq : t - p / 2 + p = t + p / 2 := by ring
    rw [heq, zero_add, hV_mean] at h1
    exact h1
  have hconst : ∫ _ in (t - p / 2)..(t + p / 2), V t = p • V t := by
    rw [intervalIntegral.integral_const]
    congr 1
    ring
  have hint_sub :
      ∫ s in (t - p / 2)..(t + p / 2), (V t - V s) = p • V t := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hV_cont.intervalIntegrable _ _), hconst, hmean_shift, sub_zero]
  have hsplit :
      p • V t =
        (∫ s in (t - p / 2)..t, (V t - V s)) + ∫ s in t..(t + p / 2), (V t - V s) := by
    rw [← hint_sub]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_const.sub hV_cont).intervalIntegrable _ _)
      ((continuous_const.sub hV_cont).intervalIntegrable _ _)).symm
  have hle_left : t - p / 2 ≤ t := by linarith
  have hle_right : t ≤ t + p / 2 := by linarith
  have hnorm_p : ‖p • V t‖ = p * ‖V t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  have hI1 : ‖∫ s in (t - p / 2)..t, (V t - V s)‖ ≤ ∫ u in (0 : ℝ)..(p / 2), U u := by
    calc
      ‖∫ s in (t - p / 2)..t, (V t - V s)‖
        ≤ ∫ s in (t - p / 2)..t, ‖V t - V s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle_left
      _ = ∫ u in (0 : ℝ)..(p / 2), ‖V t - V (t - u)‖ := by
          have hcomp := intervalIntegral.integral_comp_sub_left (fun s ↦ ‖V t - V s‖) t
            (a := (0 : ℝ)) (b := p / 2)
          simpa [sub_zero] using hcomp.symm
      _ ≤ ∫ u in (0 : ℝ)..(p / 2), U u := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ hU_int ?_
          · exact ((continuous_const.sub (hV_cont.comp (continuous_const.sub continuous_id))).norm
              ).intervalIntegrable _ _
          · intro u hu
            have hsub : t - (t - u) = u := by ring
            simpa [hsub] using hVU (t - u) t (by linarith [hu.1]) (by linarith [hu.2])
  have hI2 : ‖∫ s in t..(t + p / 2), (V t - V s)‖ ≤ ∫ u in (0 : ℝ)..(p / 2), U u := by
    calc
      ‖∫ s in t..(t + p / 2), (V t - V s)‖
        ≤ ∫ s in t..(t + p / 2), ‖V t - V s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle_right
      _ = ∫ u in (0 : ℝ)..(p / 2), ‖V t - V (t + u)‖ := by
          have hcomp := intervalIntegral.integral_comp_add_left (fun s ↦ ‖V t - V s‖) t
            (a := (0 : ℝ)) (b := p / 2)
          simpa [add_zero] using hcomp.symm
      _ ≤ ∫ u in (0 : ℝ)..(p / 2), U u := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ hU_int ?_
          · exact ((continuous_const.sub (hV_cont.comp (continuous_const.add continuous_id))).norm
              ).intervalIntegrable _ _
          · intro u hu
            rw [norm_sub_rev]
            have hsub : (t + u) - t = u := by ring
            simpa [hsub] using hVU t (t + u) (by linarith [hu.1]) (by linarith [hu.2])
  calc
    p * ‖V t‖ = ‖p • V t‖ := hnorm_p.symm
    _ = ‖(∫ s in (t - p / 2)..t, (V t - V s)) + ∫ s in t..(t + p / 2), (V t - V s)‖ := by
        rw [hsplit]
    _ ≤ ‖∫ s in (t - p / 2)..t, (V t - V s)‖ + ‖∫ s in t..(t + p / 2), (V t - V s)‖ :=
        norm_add_le _ _
    _ ≤ (∫ u in (0 : ℝ)..(p / 2), U u) + ∫ u in (0 : ℝ)..(p / 2), U u := add_le_add hI1 hI2
    _ = 2 * ∫ u in (0 : ℝ)..(p / 2), U u := by ring

/-- **Vidossich's minimal-period inequality (supremum form)**: under the hypotheses of
`ODE.vidossich_norm_le`, the range `Set.range (fun t ↦ ‖V t‖)` is nonempty and bounded above, and
`p * sSup (Set.range (fun t ↦ ‖V t‖)) ≤ 2 * ∫ u in 0..(p / 2), U u`. -/
theorem vidossich_sSup_norm_le {V : ℝ → E} {U : ℝ → ℝ} {p : ℝ}
    (hp : 0 < p) (hV_cont : Continuous V) (hV_per : Periodic V p)
    (hV_mean : ∫ t in (0 : ℝ)..p, V t = 0)
    (hU_int : IntervalIntegrable U volume 0 (p / 2))
    (hVU : ∀ s t : ℝ, 0 ≤ t - s → t - s ≤ p / 2 → ‖V t - V s‖ ≤ U (t - s)) :
    p * sSup (range fun t ↦ ‖V t‖) ≤ 2 * ∫ u in (0 : ℝ)..(p / 2), U u := by
  obtain ⟨t₀, _, ht₀⟩ :=
    periodic_exists_isMaxOn_univ hV_cont.norm (fun t ↦ congrArg norm (hV_per t)) hp 0
  have hgreatest : IsGreatest (range fun t ↦ ‖V t‖) ‖V t₀‖ := by
    refine ⟨⟨t₀, rfl⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ht₀ t
  rw [hgreatest.csSup_eq]
  exact vidossich_norm_le hp hV_cont hV_per hV_mean hU_int hVU t₀

/-- **Lipschitz specialization of Vidossich's inequality (pointwise form)**: if `V : ℝ → E` is
continuous, `p`-periodic (`0 < p`), mean-zero over `[0, p]`, and satisfies
`‖V t - V s‖ ≤ L * (t - s)` whenever `0 ≤ t - s ≤ p / 2`, then `‖V t‖ ≤ L * p / 4` for all `t`. -/
theorem vidossich_lipschitz_norm_le {V : ℝ → E} {L p : ℝ}
    (hp : 0 < p) (hV_cont : Continuous V) (hV_per : Periodic V p)
    (hV_mean : ∫ t in (0 : ℝ)..p, V t = 0)
    (hVL : ∀ s t : ℝ, 0 ≤ t - s → t - s ≤ p / 2 → ‖V t - V s‖ ≤ L * (t - s)) :
    ∀ t : ℝ, ‖V t‖ ≤ L * p / 4 := by
  have hU_int : IntervalIntegrable (fun u : ℝ ↦ L * u) volume 0 (p / 2) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hint : ∫ u in (0 : ℝ)..(p / 2), L * u = L * p ^ 2 / 8 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  intro t
  have h1 := vidossich_norm_le hp hV_cont hV_per hV_mean hU_int hVL t
  rw [hint] at h1
  nlinarith

/-- **Lipschitz specialization of Vidossich's inequality (supremum form)**: under the hypotheses of
`ODE.vidossich_lipschitz_norm_le`, `sSup (Set.range (fun t ↦ ‖V t‖)) ≤ L * p / 4`. -/
theorem vidossich_lipschitz_sSup_norm_le {V : ℝ → E} {L p : ℝ}
    (hp : 0 < p) (hV_cont : Continuous V) (hV_per : Periodic V p)
    (hV_mean : ∫ t in (0 : ℝ)..p, V t = 0)
    (hVL : ∀ s t : ℝ, 0 ≤ t - s → t - s ≤ p / 2 → ‖V t - V s‖ ≤ L * (t - s)) :
    sSup (range fun t ↦ ‖V t‖) ≤ L * p / 4 := by
  have hU_int : IntervalIntegrable (fun u : ℝ ↦ L * u) volume 0 (p / 2) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hint : ∫ u in (0 : ℝ)..(p / 2), L * u = L * p ^ 2 / 8 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have h1 := vidossich_sSup_norm_le hp hV_cont hV_per hV_mean hU_int hVL
  rw [hint] at h1
  nlinarith

end Vidossich

/-! ### 2. Double-Vidossich Minimal-Period Bounds for Autonomous Second-Order ODEs -/

section DoubleVidossich

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma norm_sub_le_sSup_deriv_mul {g : ℝ → E} {p : ℝ}
    (hg_diff : Differentiable ℝ g) (hdg_cont : Continuous (deriv g))
    (hdg_per : Periodic (deriv g) p) (hp : 0 < p) {s t : ℝ} (hst : s ≤ t) :
    ‖g t - g s‖ ≤ sSup (range fun τ ↦ ‖deriv g τ‖) * (t - s) := by
  have hbdd : BddAbove (range fun τ ↦ ‖deriv g τ‖) :=
    periodic_bddAbove_range_norm hdg_cont hdg_per hp
  have hftc : ∫ τ in s..t, deriv g τ = g t - g s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ (hg_diff τ).hasDerivAt) (hdg_cont.intervalIntegrable _ _)
  calc
    ‖g t - g s‖ = ‖∫ τ in s..t, deriv g τ‖ := by rw [hftc]
    _ ≤ ∫ τ in s..t, ‖deriv g τ‖ := intervalIntegral.norm_integral_le_integral_norm hst
    _ ≤ ∫ _ in s..t, sSup (range fun τ ↦ ‖deriv g τ‖) := by
        refine intervalIntegral.integral_mono_on hst (hdg_cont.norm.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) ?_
        intro τ _
        exact le_csSup hbdd ⟨τ, rfl⟩
    _ = sSup (range fun τ ↦ ‖deriv g τ‖) * (t - s) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- **Double-Vidossich minimal-period bound (multiplicative form)**: for any non-constant
`p`-periodic `C²` solution `x : ℝ → E` of the autonomous second-order ODE `x'' = -F(x)` in a real
Banach space staying in `closedBall 0 M`, where `F` is `K`-Lipschitz on `closedBall 0 M`, one has
`16 ≤ K * p ^ 2`. -/
theorem autonomous_secondOrder_sixteen_le_mul_period_sq {F : E → E} {x : ℝ → E} {M K p : ℝ}
    (hp : 0 < p) (hx_c2 : ContDiff ℝ 2 x) (hx_per : Periodic x p)
    (hx_nonconst : ∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂)
    (hx_ode : ∀ t : ℝ, deriv (deriv x) t = -F (x t))
    (hx_bound : ∀ t : ℝ, ‖x t‖ ≤ M)
    (hF_lip : ∀ y ∈ closedBall (0 : E) M, ∀ z ∈ closedBall (0 : E) M,
      ‖F y - F z‖ ≤ K * ‖y - z‖) :
    16 ≤ K * p ^ 2 := by
  have hx_diff : Differentiable ℝ x := hx_c2.differentiable (by norm_num)
  have hdx_c1 : ContDiff ℝ 1 (deriv x) := by
    simpa using (contDiff_succ_iff_deriv.mp hx_c2).2.2
  have hdx_cont : Continuous (deriv x) := hdx_c1.continuous
  have hdx_diff : Differentiable ℝ (deriv x) := hdx_c1.differentiable (by norm_num)
  have hddx_cont : Continuous (deriv (deriv x)) := (contDiff_one_iff_deriv.mp hdx_c1).2
  have hdx_per : Periodic (deriv x) p := periodic_deriv hx_per
  have hddx_per : Periodic (deriv (deriv x)) p := periodic_deriv hdx_per
  have hdx_mean : ∫ t in (0 : ℝ)..p, deriv x t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ (hx_diff τ).hasDerivAt)
      (hdx_cont.intervalIntegrable _ _)]
    have h0 : x p = x 0 := by simpa using hx_per 0
    rw [h0, sub_self]
  have hddx_mean : ∫ t in (0 : ℝ)..p, deriv (deriv x) t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ (hdx_diff τ).hasDerivAt)
      (hddx_cont.intervalIntegrable _ _)]
    have h0 : deriv x p = deriv x 0 := by simpa using hdx_per 0
    rw [h0, sub_self]
  have hK_nonneg : 0 ≤ K := by
    obtain ⟨t₁, t₂, hne⟩ := hx_nonconst
    have hpos : 0 < ‖x t₁ - x t₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hmem1 : x t₁ ∈ closedBall (0 : E) M := by simpa [mem_closedBall_zero_iff] using hx_bound t₁
    have hmem2 : x t₂ ∈ closedBall (0 : E) M := by simpa [mem_closedBall_zero_iff] using hx_bound t₂
    have hle := hF_lip (x t₁) hmem1 (x t₂) hmem2
    nlinarith [norm_nonneg (F (x t₁) - F (x t₂))]
  set S₁ : ℝ := sSup (range fun t ↦ ‖deriv x t‖)
  set S₂ : ℝ := sSup (range fun t ↦ ‖deriv (deriv x) t‖)
  have hS₁_le : S₁ ≤ S₂ * p / 4 := by
    refine vidossich_lipschitz_sSup_norm_le hp hdx_cont hdx_per hdx_mean ?_
    intro s t hst _
    exact norm_sub_le_sSup_deriv_mul hdx_diff hddx_cont hddx_per hp (by linarith)
  have hS₂_le : S₂ ≤ (K * S₁) * p / 4 := by
    refine vidossich_lipschitz_sSup_norm_le hp hddx_cont hddx_per hddx_mean ?_
    intro s t hst _
    have hmem_t : x t ∈ closedBall (0 : E) M := by simpa [mem_closedBall_zero_iff] using hx_bound t
    have hmem_s : x s ∈ closedBall (0 : E) M := by simpa [mem_closedBall_zero_iff] using hx_bound s
    calc
      ‖deriv (deriv x) t - deriv (deriv x) s‖
        = ‖-(F (x t) - F (x s))‖ := by rw [hx_ode t, hx_ode s]; abel_nf
      _ = ‖F (x t) - F (x s)‖ := norm_neg _
      _ ≤ K * ‖x t - x s‖ := hF_lip (x t) hmem_t (x s) hmem_s
      _ ≤ K * (S₁ * (t - s)) :=
          mul_le_mul_of_nonneg_left
            (norm_sub_le_sSup_deriv_mul hx_diff hdx_cont hdx_per hp (by linarith)) hK_nonneg
      _ = K * S₁ * (t - s) := by ring
  have hS₁_pos : 0 < S₁ := by
    by_contra hle
    push Not at hle
    have hbdd₁ : BddAbove (range fun t ↦ ‖deriv x t‖) :=
      periodic_bddAbove_range_norm hdx_cont hdx_per hp
    have hzero : ∀ t : ℝ, deriv x t = 0 := fun t ↦ by
      have hnt : ‖deriv x t‖ ≤ S₁ := le_csSup hbdd₁ ⟨t, rfl⟩
      exact norm_le_zero_iff.mp (hnt.trans hle)
    obtain ⟨t₁, t₂, hne⟩ := hx_nonconst
    exact hne (is_const_of_deriv_eq_zero hx_diff hzero t₁ t₂)
  have hcomb : S₁ ≤ (K * p ^ 2 / 16) * S₁ := by
    calc
      S₁ ≤ S₂ * p / 4 := hS₁_le
      _ ≤ ((K * S₁) * p / 4) * p / 4 := by
          gcongr
      _ = (K * p ^ 2 / 16) * S₁ := by ring
  nlinarith

/-- **Double-Vidossich minimal-period bound (`16 / K ≤ p ^ 2`)**: under the hypotheses of
`ODE.autonomous_secondOrder_sixteen_le_mul_period_sq` with `0 < K`, the period satisfies
`16 / K ≤ p ^ 2`. -/
theorem autonomous_secondOrder_period_sq_ge_sixteen_div {F : E → E} {x : ℝ → E} {M K p : ℝ}
    (hp : 0 < p) (hK : 0 < K) (hx_c2 : ContDiff ℝ 2 x) (hx_per : Periodic x p)
    (hx_nonconst : ∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂)
    (hx_ode : ∀ t : ℝ, deriv (deriv x) t = -F (x t))
    (hx_bound : ∀ t : ℝ, ‖x t‖ ≤ M)
    (hF_lip : ∀ y ∈ closedBall (0 : E) M, ∀ z ∈ closedBall (0 : E) M,
      ‖F y - F z‖ ≤ K * ‖y - z‖) :
    16 / K ≤ p ^ 2 := by
  rw [div_le_iff₀ hK, mul_comm]
  exact autonomous_secondOrder_sixteen_le_mul_period_sq hp hx_c2 hx_per hx_nonconst hx_ode
    hx_bound hF_lip

/-- **Vidossich minimal-period bound (`1 / K ≤ p ^ 2`)**: immediate consequence of
`ODE.autonomous_secondOrder_period_sq_ge_sixteen_div`. -/
theorem autonomous_secondOrder_period_sq_ge_inv {F : E → E} {x : ℝ → E} {M K p : ℝ}
    (hp : 0 < p) (hK : 0 < K) (hx_c2 : ContDiff ℝ 2 x) (hx_per : Periodic x p)
    (hx_nonconst : ∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂)
    (hx_ode : ∀ t : ℝ, deriv (deriv x) t = -F (x t))
    (hx_bound : ∀ t : ℝ, ‖x t‖ ≤ M)
    (hF_lip : ∀ y ∈ closedBall (0 : E) M, ∀ z ∈ closedBall (0 : E) M,
      ‖F y - F z‖ ≤ K * ‖y - z‖) :
    1 / K ≤ p ^ 2 := by
  have h16 := autonomous_secondOrder_period_sq_ge_sixteen_div hp hK hx_c2 hx_per hx_nonconst
    hx_ode hx_bound hF_lip
  have h1 : 1 / K ≤ 16 / K := div_le_div_of_nonneg_right (by norm_num) hK.le
  exact h1.trans h16

/-- **Fréchet-derivative minimal-period bound (`16 / K ≤ p ^ 2`)**: if `F : E → E` is
differentiable on `closedBall 0 M` with `‖fderiv ℝ F y‖ ≤ K` (`0 < K`), then every non-constant
`p`-periodic `C²` solution of `x'' = -F(x)` inside `closedBall 0 M` obeys `16 / K ≤ p ^ 2`. -/
theorem autonomous_secondOrder_period_sq_ge_sixteen_div_of_fderiv {F : E → E} {x : ℝ → E}
    {M K p : ℝ} (hp : 0 < p) (hK : 0 < K) (hx_c2 : ContDiff ℝ 2 x) (hx_per : Periodic x p)
    (hx_nonconst : ∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂)
    (hx_ode : ∀ t : ℝ, deriv (deriv x) t = -F (x t))
    (hx_bound : ∀ t : ℝ, ‖x t‖ ≤ M)
    (hF_diff : ∀ y ∈ closedBall (0 : E) M, DifferentiableAt ℝ F y)
    (hF_deriv : ∀ y ∈ closedBall (0 : E) M, ‖fderiv ℝ F y‖ ≤ K) :
    16 / K ≤ p ^ 2 := by
  refine autonomous_secondOrder_period_sq_ge_sixteen_div hp hK hx_c2 hx_per hx_nonconst hx_ode
    hx_bound ?_
  intro y hy z hz
  exact (convex_closedBall (0 : E) M).norm_image_sub_le_of_norm_fderiv_le hF_diff hF_deriv hz hy

/-- **Fréchet-derivative minimal-period bound (`1 / K ≤ p ^ 2`)**: corollary of
`ODE.autonomous_secondOrder_period_sq_ge_sixteen_div_of_fderiv`. -/
theorem autonomous_secondOrder_period_sq_ge_inv_of_fderiv {F : E → E} {x : ℝ → E}
    {M K p : ℝ} (hp : 0 < p) (hK : 0 < K) (hx_c2 : ContDiff ℝ 2 x) (hx_per : Periodic x p)
    (hx_nonconst : ∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂)
    (hx_ode : ∀ t : ℝ, deriv (deriv x) t = -F (x t))
    (hx_bound : ∀ t : ℝ, ‖x t‖ ≤ M)
    (hF_diff : ∀ y ∈ closedBall (0 : E) M, DifferentiableAt ℝ F y)
    (hF_deriv : ∀ y ∈ closedBall (0 : E) M, ‖fderiv ℝ F y‖ ≤ K) :
    1 / K ≤ p ^ 2 := by
  have h16 := autonomous_secondOrder_period_sq_ge_sixteen_div_of_fderiv hp hK hx_c2 hx_per
    hx_nonconst hx_ode hx_bound hF_diff hF_deriv
  have h1 : 1 / K ≤ 16 / K := div_le_div_of_nonneg_right (by norm_num) hK.le
  exact h1.trans h16

/-- **Rescaled Newtonian minimal-period bound**: any non-constant `p`-periodic `C²` solution
`u : ℝ → E` of `u'' = -lam ^ 2 • F(u)` staying in `closedBall 0 M`, where `F` is `K`-Lipschitz on
`closedBall 0 M`, satisfies `16 ≤ K * (p * lam) ^ 2`. -/
theorem rescaled_secondOrder_sixteen_le {F : E → E} {u : ℝ → E} {M K p lam : ℝ}
    (hp : 0 < p) (hu_c2 : ContDiff ℝ 2 u) (hu_per : Periodic u p)
    (hu_nonconst : ∃ t₁ t₂ : ℝ, u t₁ ≠ u t₂)
    (hu_ode : ∀ t : ℝ, deriv (deriv u) t = -(lam ^ 2) • F (u t))
    (hu_bound : ∀ t : ℝ, ‖u t‖ ≤ M)
    (hF_lip : ∀ y ∈ closedBall (0 : E) M, ∀ z ∈ closedBall (0 : E) M,
      ‖F y - F z‖ ≤ K * ‖y - z‖) :
    16 ≤ K * (p * lam) ^ 2 := by
  let Ftilde : E → E := fun y ↦ (lam ^ 2) • F y
  have hode : ∀ t : ℝ, deriv (deriv u) t = -Ftilde (u t) := fun t ↦ by
    simp only [Ftilde, neg_smul, hu_ode t]
  have hlip : ∀ y ∈ closedBall (0 : E) M, ∀ z ∈ closedBall (0 : E) M,
      ‖Ftilde y - Ftilde z‖ ≤ (lam ^ 2 * K) * ‖y - z‖ := by
    intro y hy z hz
    calc
      ‖Ftilde y - Ftilde z‖ = ‖(lam ^ 2) • (F y - F z)‖ := by simp only [Ftilde, smul_sub]
      _ = lam ^ 2 * ‖F y - F z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg lam)]
      _ ≤ lam ^ 2 * (K * ‖y - z‖) := mul_le_mul_of_nonneg_left (hF_lip y hy z hz) (sq_nonneg lam)
      _ = (lam ^ 2 * K) * ‖y - z‖ := by ring
  have h16 := autonomous_secondOrder_sixteen_le_mul_period_sq hp hu_c2 hu_per hu_nonconst hode
    hu_bound hlip
  linarith

/-- **Parameter separation from zero for `2π`-periodic rescaled Newtonian systems**: any
non-constant `2π`-periodic `C²` solution `u : ℝ → E` of `u'' = -lam ^ 2 • F(u)` staying in
`closedBall 0 M`, where `F` is `K`-Lipschitz on `closedBall 0 M` (`0 < K`), satisfies
`2 / (π * √K) ≤ |lam|` (bounded strictly away from `0`). -/
theorem rescaled_secondOrder_two_pi_abs_ge {F : E → E} {u : ℝ → E} {M K lam : ℝ}
    (hK : 0 < K) (hu_c2 : ContDiff ℝ 2 u) (hu_per : Periodic u (2 * Real.pi))
    (hu_nonconst : ∃ t₁ t₂ : ℝ, u t₁ ≠ u t₂)
    (hu_ode : ∀ t : ℝ, deriv (deriv u) t = -(lam ^ 2) • F (u t))
    (hu_bound : ∀ t : ℝ, ‖u t‖ ≤ M)
    (hF_lip : ∀ y ∈ closedBall (0 : E) M, ∀ z ∈ closedBall (0 : E) M,
      ‖F y - F z‖ ≤ K * ‖y - z‖) :
    2 / (Real.pi * Real.sqrt K) ≤ |lam| := by
  have h16 := rescaled_secondOrder_sixteen_le Real.two_pi_pos hu_c2 hu_per hu_nonconst hu_ode
    hu_bound hF_lip
  have hden_pos : 0 < Real.pi * Real.sqrt K := mul_pos Real.pi_pos (Real.sqrt_pos.mpr hK)
  have hsq : (2 / (Real.pi * Real.sqrt K)) ^ 2 ≤ |lam| ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hK.le, sq_abs, div_le_iff₀ (by positivity)]
    linarith
  have hnonneg : 0 ≤ 2 / (Real.pi * Real.sqrt K) := by positivity
  nlinarith [abs_nonneg lam]

/-- **Fréchet-derivative parameter separation for `2π`-periodic rescaled Newtonian systems**:
corollary of `ODE.rescaled_secondOrder_two_pi_abs_ge` under a uniform Fréchet derivative bound on
`closedBall 0 M`. -/
theorem rescaled_secondOrder_two_pi_abs_ge_of_fderiv {F : E → E} {u : ℝ → E} {M K lam : ℝ}
    (hK : 0 < K) (hu_c2 : ContDiff ℝ 2 u) (hu_per : Periodic u (2 * Real.pi))
    (hu_nonconst : ∃ t₁ t₂ : ℝ, u t₁ ≠ u t₂)
    (hu_ode : ∀ t : ℝ, deriv (deriv u) t = -(lam ^ 2) • F (u t))
    (hu_bound : ∀ t : ℝ, ‖u t‖ ≤ M)
    (hF_diff : ∀ y ∈ closedBall (0 : E) M, DifferentiableAt ℝ F y)
    (hF_deriv : ∀ y ∈ closedBall (0 : E) M, ‖fderiv ℝ F y‖ ≤ K) :
    2 / (Real.pi * Real.sqrt K) ≤ |lam| := by
  refine rescaled_secondOrder_two_pi_abs_ge hK hu_c2 hu_per hu_nonconst hu_ode hu_bound ?_
  intro y hy z hz
  exact (convex_closedBall (0 : E) M).norm_image_sub_le_of_norm_fderiv_le hF_diff hF_deriv hz hy

end DoubleVidossich

/-! ### 3. Nagumo `C¹` A Priori Bounds for Second-Order Newtonian Homotopies -/

section NagumoSecondOrder

/-- **Second-derivative test at a local maximum**: if `f : ℝ → ℝ` has a local maximum at `t₀`,
satisfies `HasDerivAt f (f' t) t` in a neighborhood of `t₀`, and `HasDerivAt f' f'' t₀`, then
`f'' ≤ 0`. -/
theorem second_deriv_nonpos_of_isLocalMax {f f' : ℝ → ℝ} {t₀ f'' : ℝ}
    (hmax : IsLocalMax f t₀) (hf : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' f'' t₀) : f'' ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hf'_zero : f' t₀ = 0 := hmax.hasDerivAt_eq_zero hf.self_of_nhds
  have hpos_ev : ∀ᶠ t in 𝓝[≠] t₀, 0 < slope f' t₀ t :=
    hf'.tendsto_slope.eventually (Ioi_mem_nhds hgt)
  rw [eventually_nhdsWithin_iff] at hpos_ev
  have hall : ∀ᶠ t in 𝓝 t₀,
      (f t ≤ f t₀ ∧ HasDerivAt f (f' t) t) ∧ (t ≠ t₀ → 0 < slope f' t₀ t) := by
    refine (hmax.and hf).and ?_
    filter_upwards [hpos_ev] with t ht hne
    exact ht hne
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hall
  have hlt_end : t₀ < t₀ + ε / 2 := by linarith
  have hsub_ball : ∀ t ∈ Icc t₀ (t₀ + ε / 2), dist t t₀ < ε := by
    intro t ht
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have hcont_on : ContinuousOn f (Icc t₀ (t₀ + ε / 2)) := fun t ht ↦
    (hε (hsub_ball t ht)).1.2.continuousAt.continuousWithinAt
  have hderiv_on : ∀ t ∈ Ioo t₀ (t₀ + ε / 2), HasDerivAt f (f' t) t := fun t ht ↦
    (hε (hsub_ball t ⟨ht.1.le, ht.2.le⟩)).1.2
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt_end hcont_on hderiv_on
  have hc_pos : 0 < slope f' t₀ c :=
    (hε (hsub_ball c ⟨hc_mem.1.le, hc_mem.2.le⟩)).2 (ne_of_gt hc_mem.1)
  rw [slope_def_field, hf'_zero, sub_zero] at hc_pos
  have hf'_c_pos : 0 < f' c := by
    have hsub_pos : 0 < c - t₀ := sub_pos.mpr hc_mem.1
    exact (div_pos_iff_of_pos_right hsub_pos).mp hc_pos
  have hend_le : f (t₀ + ε / 2) ≤ f t₀ :=
    (hε (hsub_ball (t₀ + ε / 2) ⟨hlt_end.le, le_rfl⟩)).1.1
  have hslope_nonpos : (f (t₀ + ε / 2) - f t₀) / (t₀ + ε / 2 - t₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hend_le) (by linarith)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Nagumo `C⁰` a priori bound**: let `E` be a real inner product space, `F : E → E`, and `R > 0`
satisfy `⟪F y, y⟫_ℝ < 0` whenever `R < ‖y‖`. Then for every `ρ ∈ [0, 1]` and every `p`-periodic
`C²` solution (`0 < p`) of `x'' = -ρ • F(x) + (1 - ρ) • x`, one has `‖x t‖ ≤ R` for all `t`. -/
theorem nagumo_norm_le {F : E → E} {x : ℝ → E} {R p ρ : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hA2 : ∀ y : E, R < ‖y‖ → ⟪F y, y⟫_ℝ < 0)
    (hx_c2 : ContDiff ℝ 2 x) (hx_per : Periodic x p)
    (hx_ode : ∀ t : ℝ, deriv (deriv x) t = -ρ • F (x t) + (1 - ρ) • x t) :
    ∀ t : ℝ, ‖x t‖ ≤ R := by
  have hx_diff : Differentiable ℝ x := hx_c2.differentiable (by norm_num)
  have hdx_c1 : ContDiff ℝ 1 (deriv x) := by
    simpa using (contDiff_succ_iff_deriv.mp hx_c2).2.2
  have hdx_diff : Differentiable ℝ (deriv x) := hdx_c1.differentiable (by norm_num)
  let q : ℝ → ℝ := fun t ↦ ⟪x t, x t⟫_ℝ
  let q' : ℝ → ℝ := fun t ↦ 2 * ⟪x t, deriv x t⟫_ℝ
  have hq_cont : Continuous q := hx_diff.continuous.inner hx_diff.continuous
  have hq_per : Periodic q p := fun t ↦ by simp only [q, hx_per t]
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t ↦ by
    have h := (hx_diff t).hasDerivAt.inner ℝ (hx_diff t).hasDerivAt
    have hcomm : ⟪x t, deriv x t⟫_ℝ + ⟪deriv x t, x t⟫_ℝ = 2 * ⟪x t, deriv x t⟫_ℝ := by
      rw [real_inner_comm (deriv x t) (x t)]; ring
    simpa only [q, q', hcomm] using h
  have hq'_deriv : ∀ t : ℝ,
      HasDerivAt q' (2 * (‖deriv x t‖ ^ 2 + ⟪x t, deriv (deriv x) t⟫_ℝ)) t := fun t ↦ by
    have h := ((hx_diff t).hasDerivAt.inner ℝ (hdx_diff t).hasDerivAt).const_mul (2 : ℝ)
    have hsq : ⟪deriv x t, deriv x t⟫_ℝ = ‖deriv x t‖ ^ 2 := real_inner_self_eq_norm_sq _
    have heq : 2 * (⟪x t, deriv (deriv x) t⟫_ℝ + ⟪deriv x t, deriv x t⟫_ℝ) =
        2 * (‖deriv x t‖ ^ 2 + ⟪x t, deriv (deriv x) t⟫_ℝ) := by
      rw [hsq]; ring
    simpa only [q', heq] using h
  obtain ⟨t₀, _, ht₀_max⟩ := periodic_exists_isMaxOn_univ hq_cont hq_per hp 0
  have hlocal_max : IsLocalMax q t₀ :=
    Filter.Eventually.of_forall (fun t ↦ ht₀_max t)
  have hq''_nonpos : 2 * (‖deriv x t₀‖ ^ 2 + ⟪x t₀, deriv (deriv x) t₀⟫_ℝ) ≤ 0 :=
    second_deriv_nonpos_of_isLocalMax hlocal_max (Filter.Eventually.of_forall hq_deriv)
      (hq'_deriv t₀)
  have hnorm_t₀ : ‖x t₀‖ ≤ R := by
    by_contra hgt
    push Not at hgt
    have hneg : ⟪F (x t₀), x t₀⟫_ℝ < 0 := hA2 (x t₀) hgt
    have hinner_eq :
        ⟪x t₀, deriv (deriv x) t₀⟫_ℝ =
          ρ * (-⟪F (x t₀), x t₀⟫_ℝ) + (1 - ρ) * ‖x t₀‖ ^ 2 := by
      rw [hx_ode t₀, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm (x t₀) (F (x t₀)), real_inner_self_eq_norm_sq]
      ring
    have hinner_pos : 0 < ⟪x t₀, deriv (deriv x) t₀⟫_ℝ := by
      rw [hinner_eq]
      rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
      · have hsq_pos : 0 < ‖x t₀‖ ^ 2 := sq_pos_of_pos (hR.trans hgt)
        linarith
      · have hterm1 : 0 < ρ * (-⟪F (x t₀), x t₀⟫_ℝ) := mul_pos hρ_pos (neg_pos.mpr hneg)
        have hterm2 : 0 ≤ (1 - ρ) * ‖x t₀‖ ^ 2 :=
          mul_nonneg (sub_nonneg.mpr hρ.2) (sq_nonneg _)
        linarith
    have : 0 < 2 * (‖deriv x t₀‖ ^ 2 + ⟪x t₀, deriv (deriv x) t₀⟫_ℝ) := by
      nlinarith [sq_nonneg ‖deriv x t₀‖]
    linarith
  intro t
  have hq_le : ‖x t‖ ^ 2 ≤ ‖x t₀‖ ^ 2 := by
    simpa only [q, real_inner_self_eq_norm_sq] using ht₀_max t
  have hsq_le : ‖x t‖ ^ 2 ≤ R ^ 2 := hq_le.trans (by nlinarith [norm_nonneg (x t₀)])
  nlinarith [norm_nonneg (x t)]

/-- **Sharp Nagumo `C¹` derivative bound (`(p / 2) * max M' R`)**: under the hypotheses of
`ODE.nagumo_norm_le` together with `‖F y‖ ≤ M'` for all `‖y‖ ≤ R`, every `p`-periodic `C²`
solution obeys `‖deriv x t‖ ≤ (p / 2) * max M' R` for all `t : ℝ`. -/
theorem nagumo_deriv_norm_le_half_max {F : E → E} {x : ℝ → E} {R M' p ρ : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hA2 : ∀ y : E, R < ‖y‖ → ⟪F y, y⟫_ℝ < 0)
    (hFM : ∀ y : E, ‖y‖ ≤ R → ‖F y‖ ≤ M')
    (hx_c2 : ContDiff ℝ 2 x) (hx_per : Periodic x p)
    (hx_ode : ∀ t : ℝ, deriv (deriv x) t = -ρ • F (x t) + (1 - ρ) • x t) :
    ∀ t : ℝ, ‖deriv x t‖ ≤ (p / 2) * max M' R := by
  have hx_le : ∀ t : ℝ, ‖x t‖ ≤ R := nagumo_norm_le hR hp hρ hA2 hx_c2 hx_per hx_ode
  have hx_diff : Differentiable ℝ x := hx_c2.differentiable (by norm_num)
  have hdx_c1 : ContDiff ℝ 1 (deriv x) := by
    simpa using (contDiff_succ_iff_deriv.mp hx_c2).2.2
  have hdx_diff : Differentiable ℝ (deriv x) := hdx_c1.differentiable (by norm_num)
  have hddx_cont : Continuous (deriv (deriv x)) := (contDiff_one_iff_deriv.mp hdx_c1).2
  have hmax_nonneg : 0 ≤ max M' R := le_max_of_le_right hR.le
  intro t
  by_cases hzero : deriv x t = 0
  · rw [hzero, norm_zero]
    positivity
  · let v : E := (‖deriv x t‖)⁻¹ • deriv x t
    have hv_norm : ‖v‖ = 1 := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzero)
    have hinner_t : ⟪deriv x t, v⟫_ℝ = ‖deriv x t‖ := by
      simp only [v, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hzero]
    let φ : ℝ → ℝ := fun s ↦ ⟪x s, v⟫_ℝ
    let ψ : ℝ → ℝ := fun s ↦ ⟪deriv x s, v⟫_ℝ
    have hφ_cont : Continuous φ := hx_diff.continuous.inner continuous_const
    have hφ_per : Periodic φ p := fun s ↦ by simp only [φ, hx_per s]
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (ψ s) s := fun s ↦ by
      simpa only [φ, ψ, inner_zero_right, zero_add] using
        (hx_diff s).hasDerivAt.inner ℝ (hasDerivAt_const s v)
    have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ ⟪deriv (deriv x) s, v⟫_ℝ s := fun s ↦ by
      simpa only [ψ, inner_zero_right, zero_add] using
        (hdx_diff s).hasDerivAt.inner ℝ (hasDerivAt_const s v)
    obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := periodic_exists_isMaxOn_univ hφ_cont hφ_per hp (t - p / 2)
    have hmax_φ : IsLocalMax φ t₁ := Filter.Eventually.of_forall ht₁_max
    have hψ_t₁ : ψ t₁ = 0 := hmax_φ.hasDerivAt_eq_zero (hφ_deriv t₁)
    have hftc : ∫ τ in t₁..t, ⟪deriv (deriv x) τ, v⟫_ℝ = ψ t - ψ t₁ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hψ_deriv τ) ((hddx_cont.inner continuous_const).intervalIntegrable _ _)
    have hbound_integrand : ∀ τ : ℝ, ‖⟪deriv (deriv x) τ, v⟫_ℝ‖ ≤ max M' R := fun τ ↦ by
      have hddx_le : ‖deriv (deriv x) τ‖ ≤ max M' R := by
        rw [hx_ode τ]
        calc
          ‖-ρ • F (x τ) + (1 - ρ) • x τ‖
            ≤ ‖-ρ • F (x τ)‖ + ‖(1 - ρ) • x τ‖ := norm_add_le _ _
          _ = ρ * ‖F (x τ)‖ + (1 - ρ) * ‖x τ‖ := by
              rw [neg_smul, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg hρ.1, abs_of_nonneg (sub_nonneg.mpr hρ.2)]
          _ ≤ ρ * M' + (1 - ρ) * R := add_le_add
              (mul_le_mul_of_nonneg_left (hFM (x τ) (hx_le τ)) hρ.1)
              (mul_le_mul_of_nonneg_left (hx_le τ) (sub_nonneg.mpr hρ.2))
          _ ≤ ρ * max M' R + (1 - ρ) * max M' R := add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left M' R) hρ.1)
              (mul_le_mul_of_nonneg_left (le_max_right M' R) (sub_nonneg.mpr hρ.2))
          _ = max M' R := by ring
      calc
        ‖⟪deriv (deriv x) τ, v⟫_ℝ‖ = |⟪deriv (deriv x) τ, v⟫_ℝ| := Real.norm_eq_abs _
        _ ≤ ‖deriv (deriv x) τ‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = ‖deriv (deriv x) τ‖ := by rw [hv_norm, mul_one]
        _ ≤ max M' R := hddx_le
    have hdist : |t - t₁| ≤ p / 2 := by
      rw [abs_le]
      constructor <;> linarith [ht₁_mem.1, ht₁_mem.2]
    have hnorm_ψ : ‖ψ t‖ ≤ max M' R * |t - t₁| := by
      have h1 : ψ t = ∫ τ in t₁..t, ⟪deriv (deriv x) τ, v⟫_ℝ := by rw [hftc, hψ_t₁, sub_zero]
      rw [h1]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun τ _ ↦ hbound_integrand τ)
    calc
      ‖deriv x t‖ = ψ t := hinner_t.symm
      _ ≤ ‖ψ t‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ max M' R * |t - t₁| := hnorm_ψ
      _ ≤ max M' R * (p / 2) := mul_le_mul_of_nonneg_left hdist hmax_nonneg
      _ = (p / 2) * max M' R := mul_comm _ _

/-- **Nagumo `C¹` derivative bound (`p * (M' + R)`)**: under the hypotheses of
`ODE.nagumo_deriv_norm_le_half_max`, every `p`-periodic `C²` solution obeys
`‖deriv x t‖ ≤ p * (M' + R)` for all `t : ℝ`. -/
theorem nagumo_deriv_norm_le {F : E → E} {x : ℝ → E} {R M' p ρ : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hA2 : ∀ y : E, R < ‖y‖ → ⟪F y, y⟫_ℝ < 0)
    (hFM : ∀ y : E, ‖y‖ ≤ R → ‖F y‖ ≤ M')
    (hx_c2 : ContDiff ℝ 2 x) (hx_per : Periodic x p)
    (hx_ode : ∀ t : ℝ, deriv (deriv x) t = -ρ • F (x t) + (1 - ρ) • x t) :
    ∀ t : ℝ, ‖deriv x t‖ ≤ p * (M' + R) := by
  have hx_le : ∀ t : ℝ, ‖x t‖ ≤ R := nagumo_norm_le hR hp hρ hA2 hx_c2 hx_per hx_ode
  have hM'_nonneg : 0 ≤ M' := (norm_nonneg (F (x 0))).trans (hFM (x 0) (hx_le 0))
  have hmax_le : max M' R ≤ M' + R := max_le (by linarith) (by linarith)
  intro t
  have hhalf := nagumo_deriv_norm_le_half_max hR hp hρ hA2 hFM hx_c2 hx_per hx_ode t
  calc
    ‖deriv x t‖ ≤ (p / 2) * max M' R := hhalf
    _ ≤ p * (M' + R) := by nlinarith

/-- **Uniform Nagumo `C¹` a priori bound in proper inner product spaces**: if `E` is a proper real
inner product space, `F : E → E` is continuous, `R > 0`, `p > 0`, and `⟪F y, y⟫_ℝ < 0` whenever
`R < ‖y‖`, then there exists `R₀ > 0` (independent of `ρ ∈ [0, 1]` and `x`) such that every
`p`-periodic `C²` solution of `x'' = -ρ • F(x) + (1 - ρ) • x` obeys `‖x t‖ ≤ R₀` and
`‖deriv x t‖ ≤ R₀` for all `t : ℝ`. -/
theorem nagumo_exists_apriori_bound [ProperSpace E] {F : E → E} {R p : ℝ}
    (hF_cont : Continuous F) (hR : 0 < R) (hp : 0 < p)
    (hA2 : ∀ y : E, R < ‖y‖ → ⟪F y, y⟫_ℝ < 0) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ → E, ContDiff ℝ 2 x → Periodic x p →
        (∀ t : ℝ, deriv (deriv x) t = -ρ • F (x t) + (1 - ρ) • x t) →
        ∀ t : ℝ, ‖x t‖ ≤ R₀ ∧ ‖deriv x t‖ ≤ R₀ := by
  obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image hF_cont.norm.continuousOn
  have hFM : ∀ y : E, ‖y‖ ≤ R → ‖F y‖ ≤ M' := fun y hy ↦
    hM' ⟨y, mem_closedBall_zero_iff.mpr hy, rfl⟩
  refine ⟨max R (p * (M' + R)), lt_of_lt_of_le hR (le_max_left _ _), ?_⟩
  intro ρ hρ x hx_c2 hx_per hx_ode t
  exact ⟨(nagumo_norm_le hR hp hρ hA2 hx_c2 hx_per hx_ode t).trans (le_max_left _ _),
    (nagumo_deriv_norm_le hR hp hρ hA2 hFM hx_c2 hx_per hx_ode t).trans (le_max_right _ _)⟩

end NagumoSecondOrder

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active witness for `ODE.autonomous_secondOrder_period_sq_ge_sixteen_div`: the harmonic
oscillator `x(t) = cos t` on `ℝ` (`F = id`, `p = 2π`, `K = 1`, `M = 1`) satisfies all hypotheses
and yields `16 / 1 ≤ (2π) ^ 2`. -/
theorem vidossich_harmonic_oscillator_witness :
    ContDiff ℝ 2 Real.cos ∧ Periodic Real.cos (2 * Real.pi) ∧
      (∃ t₁ t₂ : ℝ, Real.cos t₁ ≠ Real.cos t₂) ∧
      (∀ t : ℝ, deriv (deriv Real.cos) t = -Real.cos t) ∧
      (∀ t : ℝ, ‖Real.cos t‖ ≤ 1) ∧
      (16 : ℝ) / 1 ≤ (2 * Real.pi) ^ 2 := by
  have hc2 : ContDiff ℝ 2 Real.cos := Real.contDiff_cos
  have hper : Periodic Real.cos (2 * Real.pi) := Real.cos_periodic
  have hnc : ∃ t₁ t₂ : ℝ, Real.cos t₁ ≠ Real.cos t₂ :=
    ⟨0, Real.pi, by norm_num⟩
  have hode : ∀ t : ℝ, deriv (deriv Real.cos) t = -Real.cos t := fun t ↦ by
    have h1 : deriv Real.cos = fun s ↦ -Real.sin s := funext fun s ↦ Real.deriv_cos
    rw [h1]
    exact (Real.hasDerivAt_sin t).neg.deriv
  have hbound : ∀ t : ℝ, ‖Real.cos t‖ ≤ 1 := fun t ↦ by
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one t
  have h16 : (16 : ℝ) / 1 ≤ (2 * Real.pi) ^ 2 :=
    autonomous_secondOrder_period_sq_ge_sixteen_div (F := id) (M := 1) (K := 1)
      Real.two_pi_pos one_pos hc2 hper hnc hode hbound (fun y _ z _ ↦ by simp)
  exact ⟨hc2, hper, hnc, hode, hbound, h16⟩

/-- Sharpness witness for the mean-zero hypothesis in Vidossich's inequality: the constant
`1`-periodic function `V(t) = 1` with `U(u) = 0` satisfies continuity, periodicity, and the
oscillation bound everywhere, yet violates `1 * ‖V 0‖ ≤ 2 * ∫ u in 0..(1 / 2), U u`. -/
theorem vidossich_mean_zero_sharp :
    let V : ℝ → ℝ := fun _ ↦ 1
    let U : ℝ → ℝ := fun _ ↦ 0
    Continuous V ∧ Periodic V 1 ∧ IntervalIntegrable U volume 0 (1 / 2) ∧
      (∀ s t : ℝ, 0 ≤ t - s → t - s ≤ 1 / 2 → ‖V t - V s‖ ≤ U (t - s)) ∧
      ¬ (1 * ‖V 0‖ ≤ 2 * ∫ u in (0 : ℝ)..(1 / 2), U u) := by
  refine ⟨continuous_const, fun _ ↦ rfl, continuous_const.intervalIntegrable _ _, ?_, ?_⟩
  · intro s t _ _
    simp
  · simp

/-- Sharpness witness for continuity and wrap-around modulus in Vidossich's inequality: the
`1`-periodic sawtooth `V(t) = Int.fract t - 1 / 2` has zero mean over `[0, 1]` and satisfies
`‖V t - V s‖ ≤ U (t - s)` with `U(u) = u` for all `0 ≤ s ≤ t < 1` with `t - s ≤ 1 / 2` (hence
almost everywhere on `0 ≤ s ≤ t ≤ 1`), yet violates both the pointwise and supremum Vidossich
bounds (`1 / 2 > 1 / 4`). -/
theorem vidossich_sawtooth_continuity_sharp :
    let V : ℝ → ℝ := fun t ↦ Int.fract t - 1 / 2
    let U : ℝ → ℝ := fun u ↦ u
    Periodic V 1 ∧ (∫ t in (0 : ℝ)..1, V t = 0) ∧ IntervalIntegrable U volume 0 (1 / 2) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t < 1 → t - s ≤ 1 / 2 → ‖V t - V s‖ ≤ U (t - s)) ∧
      ¬ (1 * ‖V 0‖ ≤ 2 * ∫ u in (0 : ℝ)..(1 / 2), U u) ∧
      ¬ (1 * sSup (range fun t ↦ ‖V t‖) ≤ 2 * ∫ u in (0 : ℝ)..(1 / 2), U u) := by
  intro V U
  have hper : Periodic V 1 := fun t ↦ by simp [V, Int.fract_add_one]
  have hmean : ∫ t in (0 : ℝ)..1, V t = 0 := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → V t = t - 1 / 2 := by
      have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      have hlt : t < 1 := lt_of_le_of_ne hmem.2 ht
      simp [V, Int.fract_eq_self.mpr ⟨hmem.1.le, hlt⟩]
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const]
    norm_num
  have hintU : IntervalIntegrable U volume 0 (1 / 2) := continuous_id.intervalIntegrable _ _
  have hmod : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < 1 → t - s ≤ 1 / 2 → ‖V t - V s‖ ≤ U (t - s) := by
    intro s t hs hst ht _
    have hfs : Int.fract s = s := Int.fract_eq_self.mpr ⟨hs, lt_of_le_of_lt hst ht⟩
    have hft : Int.fract t = t := Int.fract_eq_self.mpr ⟨hs.trans hst, ht⟩
    simp only [V, U, hfs, hft, Real.norm_eq_abs]
    rw [show t - 1 / 2 - (s - 1 / 2) = t - s by ring, abs_of_nonneg (sub_nonneg.mpr hst)]
  have hrhs : 2 * ∫ u in (0 : ℝ)..(1 / 2), U u = 1 / 4 := by
    simp only [U, integral_id]
    norm_num
  have hV0 : ‖V 0‖ = 1 / 2 := by
    simp only [V, Int.fract_zero, Real.norm_eq_abs]
    norm_num
  have hnot_pt : ¬ (1 * ‖V 0‖ ≤ 2 * ∫ u in (0 : ℝ)..(1 / 2), U u) := by
    rw [hV0, hrhs]
    norm_num
  have hbdd : BddAbove (range fun t ↦ ‖V t‖) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [V, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]
  have hsSup_ge : 1 / 2 ≤ sSup (range fun t ↦ ‖V t‖) := by
    rw [← hV0]
    exact le_csSup hbdd ⟨0, rfl⟩
  have hnot_sup : ¬ (1 * sSup (range fun t ↦ ‖V t‖) ≤ 2 * ∫ u in (0 : ℝ)..(1 / 2), U u) := by
    rw [hrhs]
    linarith
  exact ⟨hper, hmean, hintU, hmod, hnot_pt, hnot_sup⟩

/-- Concrete linear Nagumo witness on `ℝ`: `F(x) = -x` with `R = 1` satisfies the inward radial
condition `⟪F x, x⟫_ℝ < 0` for `1 < ‖x‖`, and `x = 0` solves the homotopy for every `ρ ∈ [0, 1]`
under the uniform `C¹` a priori bound from `ODE.nagumo_exists_apriori_bound`. -/
theorem nagumo_linear_witness :
    let F : ℝ → ℝ := fun x ↦ -x
    Continuous F ∧ (∀ x : ℝ, 1 < ‖x‖ → ⟪F x, x⟫_ℝ < 0) ∧
      ∃ R₀ : ℝ, 0 < R₀ ∧
        ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ → ℝ, ContDiff ℝ 2 x → Periodic x (2 * Real.pi) →
          (∀ t : ℝ, deriv (deriv x) t = -ρ • F (x t) + (1 - ρ) • x t) →
          ∀ t : ℝ, ‖x t‖ ≤ R₀ ∧ ‖deriv x t‖ ≤ R₀ := by
  intro F
  have hcont : Continuous F := continuous_neg
  have hA2 : ∀ x : ℝ, 1 < ‖x‖ → ⟪F x, x⟫_ℝ < 0 := fun x hx ↦ by
    have hpos : 0 < x ^ 2 := by
      rw [Real.norm_eq_abs] at hx
      nlinarith [sq_abs x]
    simp only [F, RCLike.inner_apply, conj_trivial]
    nlinarith
  exact ⟨hcont, hA2, nagumo_exists_apriori_bound hcont one_pos Real.two_pi_pos hA2⟩

/-- Non-constant periodic orbit Nagumo witness on `ℝ`: `F(x) = (1 - 2 * max (|x| - 1) 0) * x` is
continuous, satisfies `⟪F x, x⟫_ℝ < 0` whenever `2 < ‖x‖`, and admits the non-constant
`2π`-periodic `C²` solution `x(t) = cos t` at `ρ = 1`, obeying the Nagumo `C⁰` and `C¹` bounds. -/
theorem nagumo_cosine_witness :
    let F : ℝ → ℝ := fun x ↦ (1 - 2 * max (|x| - 1) 0) * x
    Continuous F ∧ (∀ x : ℝ, 2 < ‖x‖ → ⟪F x, x⟫_ℝ < 0) ∧
      ContDiff ℝ 2 Real.cos ∧ Periodic Real.cos (2 * Real.pi) ∧
      (∃ t₁ t₂ : ℝ, Real.cos t₁ ≠ Real.cos t₂) ∧
      (∀ t : ℝ, deriv (deriv Real.cos) t = -(1 : ℝ) • F (Real.cos t) + ((1 : ℝ) - 1) • Real.cos t) ∧
      (∀ t : ℝ, ‖Real.cos t‖ ≤ 2 ∧ ‖deriv Real.cos t‖ ≤ 2 * Real.pi * (2 + 2)) := by
  intro F
  have hcont : Continuous F :=
    ((continuous_const.sub
      (continuous_const.mul ((continuous_abs.sub continuous_const).max continuous_const))).mul
      continuous_id)
  have hA2 : ∀ x : ℝ, 2 < ‖x‖ → ⟪F x, x⟫_ℝ < 0 := fun x hx ↦ by
    rw [Real.norm_eq_abs] at hx
    have hmax : max (|x| - 1) 0 = |x| - 1 := max_eq_left (by linarith)
    have hcoeff : 1 - 2 * (|x| - 1) < 0 := by linarith
    have hsq : 0 < x ^ 2 := by nlinarith [sq_abs x]
    simp only [F, hmax, RCLike.inner_apply, conj_trivial]
    nlinarith
  have hc2 : ContDiff ℝ 2 Real.cos := Real.contDiff_cos
  have hper : Periodic Real.cos (2 * Real.pi) := Real.cos_periodic
  have hnc : ∃ t₁ t₂ : ℝ, Real.cos t₁ ≠ Real.cos t₂ := ⟨0, Real.pi, by norm_num⟩
  have hode : ∀ t : ℝ,
      deriv (deriv Real.cos) t = -(1 : ℝ) • F (Real.cos t) + ((1 : ℝ) - 1) • Real.cos t := by
    intro t
    have hmax : max (|Real.cos t| - 1) 0 = 0 := max_eq_right (by linarith [Real.abs_cos_le_one t])
    have h1 : deriv Real.cos = fun s ↦ -Real.sin s := funext fun s ↦ Real.deriv_cos
    rw [h1]
    have h2 : deriv (fun s ↦ -Real.sin s) t = -Real.cos t := (Real.hasDerivAt_sin t).neg.deriv
    simp [F, hmax, h2]
  have hFM : ∀ y : ℝ, ‖y‖ ≤ 2 → ‖F y‖ ≤ 2 := fun y hy ↦ by
    rw [Real.norm_eq_abs] at hy ⊢
    simp only [F, abs_mul]
    have h1 : |1 - 2 * max (|y| - 1) 0| ≤ 1 := by
      rw [abs_le]
      rcases le_or_gt (|y| - 1) 0 with h | h
      · rw [max_eq_right h]; constructor <;> linarith
      · rw [max_eq_left h.le]; constructor <;> linarith
    calc
      |1 - 2 * max (|y| - 1) 0| * |y| ≤ 1 * |y| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg y)
      _ ≤ 2 := by linarith
  have hbounds : ∀ t : ℝ, ‖Real.cos t‖ ≤ 2 ∧ ‖deriv Real.cos t‖ ≤ 2 * Real.pi * (2 + 2) := fun t ↦
    ⟨nagumo_norm_le (ρ := 1) (by norm_num) Real.two_pi_pos (by simp) hA2 hc2 hper hode t,
      nagumo_deriv_norm_le (ρ := 1) (by norm_num) Real.two_pi_pos (by simp) hA2 hFM hc2 hper hode t⟩
  exact ⟨hcont, hA2, hc2, hper, hnc, hode, hbounds⟩

end Witnesses

end ODE
