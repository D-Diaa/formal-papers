/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Weighted Reverse Hardy Inequality and Radial Doubling for Truncated Wolff Potentials

This module establishes two reusable (under standard Lean axioms) integral estimates in
`TauCeti.PDE`:

1. **Weighted reverse Hardy inequality** (`TauCeti.PDE.lintegral_rpow_lintegral_Ioc_le`):
   for `0 < α`, `1 < γ`, and `R : ℝ`, bounds
   `∫⁻ r in Ioc 0 R, r ^ (α - 1) * (∫⁻ t in Ioc r R, g t / t) ^ γ` by an explicit constant times
   `∫⁻ t in Ioc 0 R, t ^ (α - 1) * g t ^ γ`.
2. **Radial doubling of the truncated Wolff integrand**
   (`TauCeti.PDE.lintegral_wolffIntegrand_two_mul_le_three_mul`): for `1 < p ≤ N`, bounded `Ω`,
   `D := Metric.diam Ω > 0`, and `x ∈ Ω`, bounds the `2 * r`-rescaled integral over `(0, 2 * D]`
   by `3 * truncatedWolffPotential (μ.restrict Ω) 1 p N (2 * D) x`.

## Main declarations

* `TauCeti.PDE.lintegral_rpow_lintegral_Ioc_le`
* `TauCeti.PDE.lintegral_wolffIntegrand_two_mul_le_three_mul`
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace TauCeti.PDE

/-! ### 1. Weighted Reverse Hardy Inequality and Radial Doubling -/

section HardyAndDoubling

/-- Weighted reverse Hardy inequality on $(0, R]$ in $\mathbb{R}_{\ge 0}^\infty$ for $\alpha > 0$,
$\gamma > 1$, $R \in \mathbb{R}$, and measurable $g : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$. -/
theorem lintegral_rpow_lintegral_Ioc_le {α γ R : ℝ} (hα : 0 < α) (hγ : 1 < γ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r in Ioc (0 : ℝ) R,
        ENNReal.ofReal (r ^ (α - 1)) * (∫⁻ t in Ioc r R, g t / ENNReal.ofReal t) ^ γ ≤
      ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1) * (α / 2)⁻¹) *
        ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (α - 1)) * g t ^ γ := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  set ε : ℝ := α / (2 * γ)
  set γ' : ℝ := γ / (γ - 1)
  have hε : 0 < ε := by positivity
  have hγ' : 1 < γ' := (one_lt_div hγ1).mpr (by linarith)
  have hγ'0 : 0 < γ' := zero_lt_one.trans hγ'
  have hconj : γ'.HolderConjugate γ :=
    Real.holderConjugate_iff.mpr ⟨hγ', by dsimp [γ']; field_simp; ring⟩
  have hεγ' : ε * γ' = α / (2 * (γ - 1)) := by dsimp [ε, γ']; field_simp
  have hεγ : ε * γ = α / 2 := by dsimp [ε]; field_simp
  have hγ_div_γ' : γ / γ' = γ - 1 := by dsimp [γ']; field_simp
  let f₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-ε - 1 / γ'))
  let f₂ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (ε - 1 / γ)) * g t
  have hf₁_meas : Measurable f₁ := by fun_prop
  have hf₂_meas : Measurable f₂ :=
    (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (ε - 1 / γ))).mul hg
  have hF_meas : Measurable fun p : ℝ × ℝ ↦
      {q : ℝ × ℝ | q.1 < q.2}.indicator
        (fun q ↦ ENNReal.ofReal (q.1 ^ (α / 2 - 1)) *
          (ENNReal.ofReal (q.2 ^ (α / 2 - 1)) * g q.2 ^ γ)) p := by
    refine Measurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
    exact (by fun_prop : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (α / 2 - 1))).mul
      ((by fun_prop : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.2 ^ (α / 2 - 1))).mul
        ((hg.comp measurable_snd).pow_const γ))
  have hpt : ∀ r ∈ Ioc (0 : ℝ) R,
      ENNReal.ofReal (r ^ (α - 1)) * (∫⁻ t in Ioc r R, g t / ENNReal.ofReal t) ^ γ ≤
        ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1)) *
          ∫⁻ t in Ioc (0 : ℝ) R,
            {q : ℝ × ℝ | q.1 < q.2}.indicator
              (fun q ↦ ENNReal.ofReal (q.1 ^ (α / 2 - 1)) *
                (ENNReal.ofReal (q.2 ^ (α / 2 - 1)) * g q.2 ^ γ)) (r, t) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hprod : ∀ t ∈ Ioc r R, g t / ENNReal.ofReal t = f₁ t * f₂ t := fun t ht ↦ by
      have ht0 : 0 < t := hr0.trans ht.1
      have hexp : (-ε - 1 / γ') + (ε - 1 / γ) = -1 := by
        have hsum : 1 / γ' + 1 / γ = 1 := by
          simpa [one_div] using hconj.inv_add_inv_eq_one
        linarith
      dsimp only [f₁, f₂]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), ← Real.rpow_add ht0,
        hexp, Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos ht0, div_eq_mul_inv, mul_comm]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc r R)) hconj
      hf₁_meas.aemeasurable hf₂_meas.aemeasurable
    have hf₁_int : ∫⁻ t in Ioc r R, f₁ t ^ γ' ≤ ENNReal.ofReal ((ε * γ')⁻¹ * r ^ (-ε * γ')) := by
      have hf₁_eq : ∀ t ∈ Ioc r R, f₁ t ^ γ' = ENNReal.ofReal (t ^ (-ε * γ' - 1)) := fun t ht ↦ by
        have ht0 : 0 < t := hr0.trans ht.1
        dsimp only [f₁]
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht0 _), ← Real.rpow_mul ht0.le]
        congr 2; field_simp [hγ'0.ne']
      rw [setLIntegral_congr_fun measurableSet_Ioc hf₁_eq]
      refine (lintegral_mono_set Ioc_subset_Ioi_self).trans_eq ?_
      rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith [mul_pos hε hγ'0]) hr0]
      congr 1
      rw [show -ε * γ' - 1 + 1 = -ε * γ' by ring]
      field_simp [(mul_pos hε hγ'0).ne']
    have hf₂_eq : ∀ t ∈ Ioc r R,
        f₂ t ^ γ = ENNReal.ofReal (t ^ (α / 2 - 1)) * g t ^ γ := fun t ht ↦ by
      have ht0 : 0 < t := hr0.trans ht.1
      dsimp only [f₂]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hγ0.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht0 _), ← Real.rpow_mul ht0.le]
      congr 3; rw [sub_mul, one_div_mul_cancel hγ0.ne', hεγ]
    have hrhs : (∫⁻ t in Ioc r R, g t / ENNReal.ofReal t) ^ γ ≤
        ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1) * r ^ (-(α / 2))) *
          ∫⁻ t in Ioc r R, ENNReal.ofReal (t ^ (α / 2 - 1)) * g t ^ γ := by
      rw [setLIntegral_congr_fun measurableSet_Ioc hprod]
      refine (ENNReal.rpow_le_rpow hhold hγ0.le).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hγ0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hγ0.ne', ENNReal.rpow_one, one_div_mul_eq_div, hγ_div_γ']
      have hf₁_pow : (∫⁻ t in Ioc r R, f₁ t ^ γ') ^ (γ - 1) ≤
          ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1) * r ^ (-(α / 2))) := by
        refine (ENNReal.rpow_le_rpow hf₁_int hγ1.le).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          Real.mul_rpow (inv_nonneg.mpr (mul_pos hε hγ'0).le) (Real.rpow_nonneg hr0.le _),
          ← Real.rpow_mul hr0.le, hεγ']
        congr 2
        rw [show -ε * γ' * (γ - 1) = -(ε * γ' * (γ - 1)) by ring, hεγ']
        congr 1; field_simp [hγ1.ne']
      rw [setLIntegral_congr_fun measurableSet_Ioc hf₂_eq]
      exact mul_le_mul_left hf₁_pow _
    have hsplit : ∀ t ∈ Ioc (0 : ℝ) R,
        {q : ℝ × ℝ | q.1 < q.2}.indicator
          (fun q ↦ ENNReal.ofReal (q.1 ^ (α / 2 - 1)) *
            (ENNReal.ofReal (q.2 ^ (α / 2 - 1)) * g q.2 ^ γ)) (r, t) =
          (Ioc r R).indicator (fun t ↦ ENNReal.ofReal (r ^ (α / 2 - 1)) *
            (ENNReal.ofReal (t ^ (α / 2 - 1)) * g t ^ γ)) t := fun t ht ↦ by
      by_cases hrt : r < t
      · rw [indicator_of_mem (show (r, t) ∈ {q : ℝ × ℝ | q.1 < q.2} from hrt),
          indicator_of_mem (show t ∈ Ioc r R from ⟨hrt, ht.2⟩)]
      · rw [indicator_of_notMem (show (r, t) ∉ {q : ℝ × ℝ | q.1 < q.2} from hrt),
          indicator_of_notMem (show t ∉ Ioc r R from fun h ↦ hrt h.1)]
    have hswap_r : ENNReal.ofReal (r ^ (α / 2 - 1)) *
          ∫⁻ t in Ioc r R, ENNReal.ofReal (t ^ (α / 2 - 1)) * g t ^ γ =
        ∫⁻ t in Ioc (0 : ℝ) R,
          {q : ℝ × ℝ | q.1 < q.2}.indicator
            (fun q ↦ ENNReal.ofReal (q.1 ^ (α / 2 - 1)) *
              (ENNReal.ofReal (q.2 ^ (α / 2 - 1)) * g q.2 ^ γ)) (r, t) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc hsplit, lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc_left hr0.le)]
      exact (lintegral_const_mul _
        ((by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (α / 2 - 1))).mul
          (hg.pow_const γ))).symm
    calc ENNReal.ofReal (r ^ (α - 1)) * (∫⁻ t in Ioc r R, g t / ENNReal.ofReal t) ^ γ
        ≤ ENNReal.ofReal (r ^ (α - 1)) *
            (ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1) * r ^ (-(α / 2))) *
              ∫⁻ t in Ioc r R, ENNReal.ofReal (t ^ (α / 2 - 1)) * g t ^ γ) :=
          mul_le_mul_right hrhs _
      _ = ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1)) *
            (ENNReal.ofReal (r ^ (α / 2 - 1)) *
              ∫⁻ t in Ioc r R, ENNReal.ofReal (t ^ (α / 2 - 1)) * g t ^ γ) := by
          rw [← mul_assoc, ← mul_assoc]; congr 1
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_left_comm, ← Real.rpow_add hr0]
          congr 2; ring
      _ = ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1)) *
            ∫⁻ t in Ioc (0 : ℝ) R,
              {q : ℝ × ℝ | q.1 < q.2}.indicator
                (fun q ↦ ENNReal.ofReal (q.1 ^ (α / 2 - 1)) *
                  (ENNReal.ofReal (q.2 ^ (α / 2 - 1)) * g q.2 ^ γ)) (r, t) := by
          rw [hswap_r]
  calc ∫⁻ r in Ioc (0 : ℝ) R,
        ENNReal.ofReal (r ^ (α - 1)) * (∫⁻ t in Ioc r R, g t / ENNReal.ofReal t) ^ γ
      ≤ ∫⁻ r in Ioc (0 : ℝ) R,
          ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1)) *
            ∫⁻ t in Ioc (0 : ℝ) R,
              {q : ℝ × ℝ | q.1 < q.2}.indicator
                (fun q ↦ ENNReal.ofReal (q.1 ^ (α / 2 - 1)) *
                  (ENNReal.ofReal (q.2 ^ (α / 2 - 1)) * g q.2 ^ γ)) (r, t) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1)) *
          ∫⁻ r in Ioc (0 : ℝ) R, ∫⁻ t in Ioc (0 : ℝ) R,
            {q : ℝ × ℝ | q.1 < q.2}.indicator
              (fun q ↦ ENNReal.ofReal (q.1 ^ (α / 2 - 1)) *
                (ENNReal.ofReal (q.2 ^ (α / 2 - 1)) * g q.2 ^ γ)) (r, t) :=
        lintegral_const_mul _ (hF_meas.lintegral_prod_right')
    _ = ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1)) *
          ∫⁻ t in Ioc (0 : ℝ) R, ∫⁻ r in Ioc (0 : ℝ) R,
            {q : ℝ × ℝ | q.1 < q.2}.indicator
              (fun q ↦ ENNReal.ofReal (q.1 ^ (α / 2 - 1)) *
                (ENNReal.ofReal (q.2 ^ (α / 2 - 1)) * g q.2 ^ γ)) (r, t) := by
        rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    _ = ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1)) *
          ∫⁻ t in Ioc (0 : ℝ) R,
            ENNReal.ofReal ((α / 2)⁻¹) * (ENNReal.ofReal (t ^ (α - 1)) * g t ^ γ) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have ht0 : 0 < t := ht.1
        have hsplit_t : ∀ r ∈ Ioc (0 : ℝ) R,
            {q : ℝ × ℝ | q.1 < q.2}.indicator
              (fun q ↦ ENNReal.ofReal (q.1 ^ (α / 2 - 1)) *
                (ENNReal.ofReal (q.2 ^ (α / 2 - 1)) * g q.2 ^ γ)) (r, t) =
              (Ioo (0 : ℝ) t).indicator
                (fun r ↦ ENNReal.ofReal (r ^ (α / 2 - 1)) *
                  (ENNReal.ofReal (t ^ (α / 2 - 1)) * g t ^ γ)) r := fun r hr ↦ by
          by_cases hrt : r < t
          · rw [indicator_of_mem (show (r, t) ∈ {q : ℝ × ℝ | q.1 < q.2} from hrt),
              indicator_of_mem (show r ∈ Ioo (0 : ℝ) t from ⟨hr.1, hrt⟩)]
          · rw [indicator_of_notMem (show (r, t) ∉ {q : ℝ × ℝ | q.1 < q.2} from hrt),
              indicator_of_notMem (show r ∉ Ioo (0 : ℝ) t from fun h ↦ hrt h.2)]
        rw [setLIntegral_congr_fun measurableSet_Ioc hsplit_t,
          lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)),
          lintegral_mul_const _ (by fun_prop),
          TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : (-1 : ℝ) < α / 2 - 1) ht0.le,
          show α / 2 - 1 + 1 = α / 2 by ring, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        rw [div_eq_mul_inv, mul_comm _ (α / 2)⁻¹, mul_assoc, ← Real.rpow_add ht0,
          show α / 2 + (α / 2 - 1) = α - 1 by ring,
          ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ = ENNReal.ofReal (((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1) * (α / 2)⁻¹) *
          ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (α - 1)) * g t ^ γ := by
        rw [lintegral_const_mul' (ENNReal.ofReal (α / 2)⁻¹)
            (fun t ↦ ENNReal.ofReal (t ^ (α - 1)) * g t ^ γ) ENNReal.ofReal_ne_top,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- Doubling of the integration radius `r ↦ 2 * r` in the Hedberg–Wolff integrand over
`(0, 2 * Metric.diam Ω]` for a bounded set `Ω` with `0 < Metric.diam Ω` and `x ∈ Ω`
($1 < p \le N$). -/
theorem lintegral_wolffIntegrand_two_mul_le_three_mul {N : ℕ} {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hΩb : Bornology.IsBounded Ω)
    (hD : 0 < Metric.diam Ω) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ∫⁻ r in Ioc (0 : ℝ) (2 * Metric.diam Ω),
        (μ.restrict Ω (Metric.ball x (2 * r)) *
          ENNReal.ofReal ((2 * r) ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) / ENNReal.ofReal r ≤
      3 * TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ) (2 * Metric.diam Ω) x := by
  set D : ℝ := Metric.diam Ω
  set μΩ : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict Ω
  have hθ : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp1)
  let h : ℝ → ℝ≥0∞ := fun s ↦
    (μΩ (Metric.ball x s) * ENNReal.ofReal (s ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
  have hsub_eq : ∫⁻ r in Ioc (0 : ℝ) (2 * D), h (2 * r) / ENNReal.ofReal r =
      ∫⁻ s in Ioc (0 : ℝ) (4 * D), h s / ENNReal.ofReal s := by
    have hrhs : ∀ r ∈ Ioc (0 : ℝ) (2 * D),
        h (2 * r) / ENNReal.ofReal r = h (2 * r) * ENNReal.ofReal (r ^ (-1 : ℝ)) := fun r hr ↦ by
      rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hr.1, div_eq_mul_inv]
    have hs_eq : ∀ s ∈ Ioc (0 : ℝ) (4 * D),
        h s / ENNReal.ofReal s = h s * ENNReal.ofReal (s ^ (-1 : ℝ)) := fun s hs ↦ by
      rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hs.1, div_eq_mul_inv]
    rw [setLIntegral_congr_fun measurableSet_Ioc hrhs,
      setLIntegral_congr_fun measurableSet_Ioc hs_eq,
      TauCeti.setLIntegral_comp_mul_left_mul_rpow h two_pos measurableSet_Ioc
        (S := Ioc (0 : ℝ) (4 * D)) (T := Ioc (0 : ℝ) (2 * D))
        (fun s ↦ by
          simp only [mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
        (fun _ hs ↦ hs.1.le) (-1)]
    simp
  have hsplit : ∫⁻ s in Ioc (0 : ℝ) (4 * D), h s / ENNReal.ofReal s =
      TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) (2 * D) x +
        ∫⁻ s in Ioc (2 * D) (4 * D), h s / ENNReal.ofReal s := by
    have hunion : Ioc (0 : ℝ) (4 * D) = Ioc (0 : ℝ) (2 * D) ∪ Ioc (2 * D) (4 * D) := by
      ext s; simp only [mem_union, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦
          if hle : s ≤ 2 * D then Or.inl ⟨h1, hle⟩ else Or.inr ⟨not_le.mp hle, h2⟩,
        fun h1 ↦ h1.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩)
          fun ⟨h1, h2⟩ ↦ ⟨(mul_pos two_pos hD).trans h1, h2⟩⟩
    rw [hunion, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    congr 1
    rw [TauCeti.truncatedWolffPotential_def]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp [h, TauCeti.wolffIntegrand_def]
  have hball_eq : ∀ {s : ℝ}, D < s → μΩ (Metric.ball x s) = μ Ω := fun {s} hs ↦ by
    have hΩ_sub : Ω ⊆ Metric.ball x s := fun z hz ↦ by
      rw [Metric.mem_ball]
      exact (Metric.dist_le_diam_of_mem hΩb hz hx).trans_lt hs
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_right.mpr hΩ_sub]
  set M : ℝ≥0∞ := (μ Ω * ENNReal.ofReal ((2 * D) ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
  have htail : ∫⁻ s in Ioc (2 * D) (4 * D), h s / ENNReal.ofReal s ≤ M := by
    have hpt : ∀ s ∈ Ioc (2 * D) (4 * D), h s / ENNReal.ofReal s ≤ M / ENNReal.ofReal (2 * D) :=
      fun s hs ↦ by
        have hDs : D < s := by linarith [hs.1]
        have hμs : μΩ (Metric.ball x s) = μ Ω := hball_eq hDs
        have hrpow : s ^ (p - (N : ℝ)) ≤ (2 * D) ^ (p - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hs.1.le (sub_nonpos.mpr hpN)
        have hs_le : h s ≤ M := by
          dsimp only [h, M]; rw [hμs]
          exact ENNReal.rpow_le_rpow (mul_le_mul_right (ENNReal.ofReal_le_ofReal hrpow) _) hθ.le
        exact ENNReal.div_le_div hs_le (ENNReal.ofReal_le_ofReal hs.1.le)
    calc ∫⁻ s in Ioc (2 * D) (4 * D), h s / ENNReal.ofReal s
        ≤ ∫⁻ _ in Ioc (2 * D) (4 * D), M / ENNReal.ofReal (2 * D) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = M / ENNReal.ofReal (2 * D) * ENNReal.ofReal (2 * D) := by
          rw [setLIntegral_const, Real.volume_Ioc, show 4 * D - 2 * D = 2 * D by ring]
      _ = M := ENNReal.div_mul_cancel
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  have hhead : M ≤ 2 * TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) (2 * D) x := by
    have hIoc_sub : Ioc D (2 * D) ⊆ Ioc (0 : ℝ) (2 * D) := Ioc_subset_Ioc_left hD.le
    have hpt : ∀ s ∈ Ioc D (2 * D),
        M / ENNReal.ofReal (2 * D) ≤ TauCeti.wolffIntegrand μΩ 1 p (N : ℝ) x s := fun s hs ↦ by
      have hμs : μΩ (Metric.ball x s) = μ Ω := hball_eq hs.1
      have hs0 : 0 < s := hD.trans hs.1
      have hrpow : (2 * D) ^ (p - (N : ℝ)) ≤ s ^ (p - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hs0 hs.2 (sub_nonpos.mpr hpN)
      have hM_le : M ≤ h s := by
        dsimp only [h, M]; rw [hμs]
        exact ENNReal.rpow_le_rpow (mul_le_mul_right (ENNReal.ofReal_le_ofReal hrpow) _) hθ.le
      rw [TauCeti.wolffIntegrand_def, one_mul]
      exact ENNReal.div_le_div hM_le (ENNReal.ofReal_le_ofReal hs.2)
    have hlow : M * 2⁻¹ ≤ TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) (2 * D) x := by
      calc M * 2⁻¹
          = M / ENNReal.ofReal (2 * D) * ENNReal.ofReal D := by
            rw [div_eq_mul_inv, mul_assoc, ENNReal.ofReal_mul zero_le_two,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hD).ne' ENNReal.ofReal_ne_top,
              mul_one, show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
        _ = ∫⁻ _ in Ioc D (2 * D), M / ENNReal.ofReal (2 * D) := by
            rw [setLIntegral_const, Real.volume_Ioc, show 2 * D - D = D by ring]
        _ ≤ ∫⁻ s in Ioc D (2 * D), TauCeti.wolffIntegrand μΩ 1 p (N : ℝ) x s :=
            setLIntegral_mono' measurableSet_Ioc hpt
        _ ≤ TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) (2 * D) x := by
            rw [TauCeti.truncatedWolffPotential_def]
            exact lintegral_mono_set hIoc_sub
    calc M = 2 * (M * 2⁻¹) := by
            rw [mul_comm M 2⁻¹, ← mul_assoc,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) (2 * D) x :=
          mul_le_mul_right hlow 2
  calc ∫⁻ r in Ioc (0 : ℝ) (2 * D), h (2 * r) / ENNReal.ofReal r
      = TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) (2 * D) x +
          ∫⁻ s in Ioc (2 * D) (4 * D), h s / ENNReal.ofReal s := hsub_eq.trans hsplit
    _ ≤ TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) (2 * D) x +
          2 * TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) (2 * D) x :=
        add_le_add le_rfl (htail.trans hhead)
    _ = 3 * TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) (2 * D) x := by
        rw [show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul]

end HardyAndDoubling

end TauCeti.PDE
