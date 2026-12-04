/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Dynamics.Topological.Unpredictable

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Unpredictable Solutions of Hyperbolic Linear Differential Equations

Poisson stability of whole-line Green integrals, unconditional uniqueness of Poisson-stable
solutions under exponential dichotomies, Banach-space oscillation transfer for bounded global
solutions of `x'(t) = A (x t) + g t`, and existence, uniqueness, and Hurwitz uniform asymptotic
stability of unpredictable solutions, together with nontrivial witnesses separating Hurwitz
stability from general hyperbolicity.

## Main declarations

* `ODE.isPoissonStableAlong_greenIntegral`, `ODE.isPoissonStable_greenIntegral`,
  `ODE.lipschitzWith_of_isLinearSol_of_bdd`, `ODE.uniformContinuous_of_isLinearSol_of_bdd`, and
  `ODE.eq_greenIntegral_of_isLinearSol_of_isPoissonStable`.
* `ODE.hasUnpredictabilityPropertyAlong_of_isLinearSol`.
* `ODE.isUnpredictable_uniformContinuous_bdd_greenIntegral`,
  `ODE.existsUnique_isUnpredictable_isLinearSol_of_dichotomy`,
  `ODE.existsUnique_isUnpredictable_isLinearSol_of_isSpectrallyHyperbolic`,
  `ODE.existsUnique_uniformContinuous_bdd_isUnpredictable_of_isSpectrallyHyperbolic`,
  and `ODE.existsUnique_isUnpredictable_isUniformlyAsymptoticallyStable_of_isHurwitzStable`.
* `ODE.exists_hurwitz_isUnpredictable_isUniformlyAsymptoticallyStable_witness` and
  `ODE.exists_hyperbolic_isUnpredictable_not_isUniformlyStable_witness`.
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped NNReal ENNReal

namespace ODE

/-! ### Poisson Stability of the Green Integral and Unconditional Uniqueness -/

section PoissonStableGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma lintegral_exp_tail_le {K α L : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hL : 0 ≤ L) (s : ℝ) :
    ∫⁻ r in (Icc (s - L) (s + L))ᶜ, ENNReal.ofReal (K * Real.exp (-(α * |s - r|))) ≤
      ENNReal.ofReal (2 * K / α * Real.exp (-α * L)) := by
  have hsub : (Icc (s - L) (s + L))ᶜ ⊆ Iic (s - L) ∪ Ioi (s + L) := fun r hr ↦
    (le_or_gt r (s - L)).elim Or.inl fun hlt ↦ Or.inr (lt_of_not_ge fun hle ↦ hr ⟨hlt.le, hle⟩)
  have hleft :
      ∫⁻ r in Iic (s - L), ENNReal.ofReal (K * Real.exp (-(α * |s - r|))) =
        ENNReal.ofReal (K / α * Real.exp (-α * L)) := by
    rw [setLIntegral_congr_fun
        (g := fun r ↦ ENNReal.ofReal (K * Real.exp (-α * s) * Real.exp (α * r)))
        measurableSet_Iic fun r hr ↦ by
        dsimp only
        rw [abs_of_nonneg (by linarith [mem_Iic.1 hr]), mul_assoc, ← Real.exp_add]
        congr 3; ring,
      ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Iic hα (s - L)).const_mul _)
        (.of_forall fun _ ↦ by positivity),
      integral_const_mul, integral_exp_mul_Iic hα (s - L)]
    congr 1
    rw [mul_div_assoc', mul_assoc, ← Real.exp_add, show -α * s + α * (s - L) = -α * L by ring]
    ring
  have hright :
      ∫⁻ r in Ioi (s + L), ENNReal.ofReal (K * Real.exp (-(α * |s - r|))) =
        ENNReal.ofReal (K / α * Real.exp (-α * L)) := by
    rw [setLIntegral_congr_fun
        (g := fun r ↦ ENNReal.ofReal (K * Real.exp (α * s) * Real.exp ((-α) * r)))
        measurableSet_Ioi fun r hr ↦ by
        dsimp only
        rw [abs_of_neg (by linarith [mem_Ioi.1 hr]), mul_assoc, ← Real.exp_add]
        congr 3; ring,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hα) (s + L)).const_mul _)
        (.of_forall fun _ ↦ by positivity),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hα) (s + L)]
    congr 1
    rw [neg_div_neg_eq, mul_div_assoc', mul_assoc, ← Real.exp_add,
      show α * s + -α * (s + L) = -α * L by ring]
    ring
  calc ∫⁻ r in (Icc (s - L) (s + L))ᶜ, ENNReal.ofReal (K * Real.exp (-(α * |s - r|)))
      ≤ ∫⁻ r in Iic (s - L) ∪ Ioi (s + L), ENNReal.ofReal (K * Real.exp (-(α * |s - r|))) :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ r in Iic (s - L), ENNReal.ofReal (K * Real.exp (-(α * |s - r|)))) +
          ∫⁻ r in Ioi (s + L), ENNReal.ofReal (K * Real.exp (-(α * |s - r|))) :=
        lintegral_union_le _ _ _
    _ = ENNReal.ofReal (2 * K / α * Real.exp (-α * L)) := by
        rw [hleft, hright, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Under an exponential dichotomy on a real Banach space, the whole-line Green integral preserves
Poisson stability along any diverging sequence `t : ℕ → ℝ`. -/
theorem isPoissonStableAlong_greenIntegral [CompleteSpace E] {A P : E →L[ℝ] E} {K α : ℝ≥0}
    {M : ℝ} {g : ℝ → E} {t : ℕ → ℝ}
    (hs : ∀ r : ℝ, 0 ≤ r → ∀ v : E, ‖exp (r • A) (P v)‖ ≤ K * Real.exp (-α * r) * ‖v‖)
    (hu : ∀ r : ℝ, r ≤ 0 → ∀ v : E, ‖exp (r • A) (v - P v)‖ ≤ K * Real.exp (α * r) * ‖v‖)
    (hα : 0 < α) (hg : Continuous g) (hgM : ∀ s : ℝ, ‖g s‖ ≤ M)
    (hP : Dynamics.IsPoissonStableAlong g t) :
    Dynamics.IsPoissonStableAlong (A.greenIntegral P g) t := by
  have hM : 0 ≤ M := (norm_nonneg (g 0)).trans (hgM 0)
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  obtain ⟨hP_tend, hP_unif⟩ := Dynamics.isPoissonStableAlong_iff.1 hP
  rw [Dynamics.isPoissonStableAlong_iff_forall_Icc]
  refine ⟨hP_tend, fun a b ↦ Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  let C : ℝ := 2 * (K : ℝ) / (α : ℝ); have hC : 0 ≤ C := by positivity
  have htail_tend :
      Tendsto (fun L : ℝ ↦ (4 * (K : ℝ) * M / (α : ℝ)) * Real.exp (-(α : ℝ) * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.2 hα'))).const_mul (4 * (K : ℝ) * M / (α : ℝ))
  obtain ⟨L, hL0, hL⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail_tend.eventually (gt_mem_nhds (half_pos hε)))).exists
  let η : ℝ := ε / (2 * (C + 1)); have hη : 0 < η := div_pos hε (by positivity)
  have hbulk_lt : C * η < ε / 2 := by
    dsimp only [η]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    (hP_unif (Icc (a - L) (b + L)) isCompact_Icc) η hη] with n hn s hs_mem
  have hdiff_eq :
      A.greenIntegral P g (s + t n) - A.greenIntegral P g s =
        A.greenIntegral P (fun r ↦ g (r + t n) - g r) s := by
    rw [← greenIntegral_comp_add_right]
    exact (A.greenIntegral_sub hs hu hα (hg.comp (continuous_id.add continuous_const))
      (fun r ↦ hgM (r + t n)) hg hgM s).symm
  let k : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((K : ℝ) * Real.exp (-((α : ℝ) * |s - r|)))
  have hbulk :
      ∫⁻ r in Icc (s - L) (s + L), k r * ‖g (r + t n) - g r‖ₑ ≤ ENNReal.ofReal (C * η) := by
    calc ∫⁻ r in Icc (s - L) (s + L), k r * ‖g (r + t n) - g r‖ₑ
        ≤ ∫⁻ r in Icc (s - L) (s + L), k r * ENNReal.ofReal η := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ ?_)
          gcongr; rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          have hdist := hn r ⟨by linarith [hr.1, hs_mem.1], by linarith [hr.2, hs_mem.2]⟩
          rw [dist_comm, dist_eq_norm] at hdist; exact hdist.le
      _ ≤ ∫⁻ r, k r * ENNReal.ofReal η := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (C * η) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_left_eq_self
              (fun x ↦ ENNReal.ofReal ((K : ℝ) * Real.exp (-((α : ℝ) * |x|)))) s,
            TauCeti.lintegral_ofReal_mul_exp_neg_mul_abs hα' K, ← ENNReal.ofReal_mul hC]
  have htail :
      ∫⁻ r in (Icc (s - L) (s + L))ᶜ, k r * ‖g (r + t n) - g r‖ₑ ≤
        ENNReal.ofReal ((4 * (K : ℝ) * M / (α : ℝ)) * Real.exp (-(α : ℝ) * L)) := by
    calc ∫⁻ r in (Icc (s - L) (s + L))ᶜ, k r * ‖g (r + t n) - g r‖ₑ
        ≤ ∫⁻ r in (Icc (s - L) (s + L))ᶜ, k r * ENNReal.ofReal (2 * M) :=
          lintegral_mono fun r ↦ by
            gcongr; rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal <| (norm_sub_le _ _).trans <| by
              linarith [hgM (r + t n), hgM r]
      _ = (∫⁻ r in (Icc (s - L) (s + L))ᶜ, k r) * ENNReal.ofReal (2 * M) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * (K : ℝ) / (α : ℝ) * Real.exp (-(α : ℝ) * L)) *
            ENNReal.ofReal (2 * M) := by
          gcongr; exact lintegral_exp_tail_le K.coe_nonneg hα' hL0.le s
      _ = ENNReal.ofReal ((4 * (K : ℝ) * M / (α : ℝ)) * Real.exp (-(α : ℝ) * L)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hbound :
      ‖A.greenIntegral P g (s + t n) - A.greenIntegral P g s‖ₑ ≤
        ENNReal.ofReal (C * η + (4 * (K : ℝ) * M / (α : ℝ)) * Real.exp (-(α : ℝ) * L)) := by
    rw [hdiff_eq]
    calc ‖A.greenIntegral P (fun r ↦ g (r + t n) - g r) s‖ₑ
        ≤ ∫⁻ r, k r * ‖g (r + t n) - g r‖ₑ :=
          A.enorm_greenIntegral_le hs hu (fun r ↦ g (r + t n) - g r) s
      _ = (∫⁻ r in Icc (s - L) (s + L), k r * ‖g (r + t n) - g r‖ₑ) +
            ∫⁻ r in (Icc (s - L) (s + L))ᶜ, k r * ‖g (r + t n) - g r‖ₑ :=
          (lintegral_add_compl _ measurableSet_Icc).symm
      _ ≤ ENNReal.ofReal (C * η + (4 * (K : ℝ) * M / (α : ℝ)) * Real.exp (-(α : ℝ) * L)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]; exact add_le_add hbulk htail
  rw [dist_comm, dist_eq_norm]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hbound
  linarith

/-- Under an exponential dichotomy on a real Banach space, the whole-line Green integral preserves
Poisson stability. -/
theorem isPoissonStable_greenIntegral [CompleteSpace E] {A P : E →L[ℝ] E} {K α : ℝ≥0}
    {M : ℝ} {g : ℝ → E}
    (hs : ∀ r : ℝ, 0 ≤ r → ∀ v : E, ‖exp (r • A) (P v)‖ ≤ K * Real.exp (-α * r) * ‖v‖)
    (hu : ∀ r : ℝ, r ≤ 0 → ∀ v : E, ‖exp (r • A) (v - P v)‖ ≤ K * Real.exp (α * r) * ‖v‖)
    (hα : 0 < α) (hg : Continuous g) (hgM : ∀ s : ℝ, ‖g s‖ ≤ M)
    (hP : Dynamics.IsPoissonStable g) :
    Dynamics.IsPoissonStable (A.greenIntegral P g) :=
  let ⟨t, ht⟩ := Dynamics.isPoissonStable_iff.1 hP
  Dynamics.isPoissonStable_iff.2 ⟨t, isPoissonStableAlong_greenIntegral hs hu hα hg hgM ht⟩

/-- Every globally bounded solution of `x' = A x + g` with bounded forcing `g` is Lipschitz with
constant `Real.toNNReal (‖A‖ * Mx + Mg)`. -/
theorem lipschitzWith_of_isLinearSol_of_bdd {A : E →L[ℝ] E} {g x : ℝ → E} {Mg Mx : ℝ}
    (hgM : ∀ s : ℝ, ‖g s‖ ≤ Mg) (hx : IsLinearSol A g x) (hxM : ∀ s : ℝ, ‖x s‖ ≤ Mx) :
    LipschitzWith (Real.toNNReal (‖A‖ * Mx + Mg)) x := by
  have hx' := isLinearSol_iff.1 hx
  have hnn : 0 ≤ ‖A‖ * Mx + Mg :=
    add_nonneg (mul_nonneg (norm_nonneg A) ((norm_nonneg (x 0)).trans (hxM 0)))
      ((norm_nonneg (g 0)).trans (hgM 0))
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hx' t).differentiableAt) fun t ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hnn, (hx' t).deriv]
  calc ‖A (x t) + g t‖ ≤ ‖A (x t)‖ + ‖g t‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖x t‖ + Mg := add_le_add (A.le_opNorm (x t)) (hgM t)
    _ ≤ ‖A‖ * Mx + Mg := by gcongr; exact hxM t

/-- Every globally bounded solution of `x' = A x + g` with bounded forcing `g` is uniformly
continuous. -/
theorem uniformContinuous_of_isLinearSol_of_bdd {A : E →L[ℝ] E} {g x : ℝ → E}
    (hg_bdd : Bornology.IsBounded (range g)) (hx : IsLinearSol A g x)
    (hx_bdd : Bornology.IsBounded (range x)) : UniformContinuous x := by
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.1 hg_bdd
  obtain ⟨Mx, hMx⟩ := isBounded_iff_forall_norm_le.1 hx_bdd
  exact (lipschitzWith_of_isLinearSol_of_bdd (fun s ↦ hMg (g s) ⟨s, rfl⟩) hx
    (fun s ↦ hMx (x s) ⟨s, rfl⟩)).uniformContinuous

/-- **Unconditional uniqueness of Poisson-stable solutions under an exponential dichotomy.**
Without assuming boundedness of `x`, every Poisson-stable global solution of `x' = A x + g` equals
the whole-line Green integral `A.greenIntegral P g`. -/
theorem eq_greenIntegral_of_isLinearSol_of_isPoissonStable [CompleteSpace E] {A P : E →L[ℝ] E}
    {K α : ℝ≥0} {M : ℝ} {g x : ℝ → E} (hAP : Commute A P)
    (hs : ∀ r : ℝ, 0 ≤ r → ∀ v : E, ‖exp (r • A) (P v)‖ ≤ K * Real.exp (-α * r) * ‖v‖)
    (hu : ∀ r : ℝ, r ≤ 0 → ∀ v : E, ‖exp (r • A) (v - P v)‖ ≤ K * Real.exp (α * r) * ‖v‖)
    (hα : 0 < α) (hg : Continuous g) (hgM : ∀ s : ℝ, ‖g s‖ ≤ M) (hx : IsLinearSol A g x)
    (hxP : Dynamics.IsPoissonStable x) : x = A.greenIntegral P g := by
  have hg_bdd : Bornology.IsBounded (range g) :=
    isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨s, rfl⟩; exact hgM s⟩
  let φ : ℝ → E := A.greenIntegral P g; let Mφ : ℝ := (2 * (K : ℝ) / (α : ℝ)) * M
  have hφ_sol : IsLinearSol A g φ := isLinearSol_greenIntegral hs hu hα hg hg_bdd
  have hφM (s : ℝ) : ‖φ s‖ ≤ Mφ := norm_greenIntegral_le hs hu hα hgM s
  let h : ℝ → E := x - φ; have hh_sol : IsLinearSol A 0 h := hφ_sol.sub_hom hx
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hcomm (r : ℝ) (v : E) : P (exp (r • A) v) = exp (r • A) (P v) := by
    simpa only [mul_apply_eq_comp] using (DFunLike.congr_fun ((hAP.smul_left r).exp_left.eq) v).symm
  obtain ⟨τ, hτ⟩ := Dynamics.isPoissonStable_iff.1 hxP
  obtain ⟨hτ_tend, hτ_unif⟩ := Dynamics.isPoissonStableAlong_iff.1 hτ
  have hexp_zero : Tendsto (fun n : ℕ ↦ (K : ℝ) * Real.exp (-(α : ℝ) * τ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.2 (NNReal.coe_pos.2 hα))).comp hτ_tend)).const_mul (K : ℝ)
  have hx_bdd : Bornology.IsBounded (range x) := by
    refine isBounded_iff_forall_norm_le.2 ⟨Mφ, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hx_lim : Tendsto (fun n : ℕ ↦ x (t + τ n)) atTop (𝓝 (x t)) :=
      Metric.tendsto_nhds.2 fun ε hε ↦ (Metric.tendstoUniformlyOn_iff.1
        (hτ_unif {t} isCompact_singleton) ε hε).mono fun n hn ↦ by
          simpa only [dist_comm] using hn t rfl
    have hh_ev_bdd : ∀ᶠ n : ℕ in atTop, ‖h (t + τ n)‖ ≤ ‖x t‖ + 1 + Mφ := by
      filter_upwards [Metric.tendsto_nhds.1 hx_lim 1 one_pos] with n hn
      have hsub : ‖x (t + τ n) - x t‖ < 1 := by simpa only [dist_eq_norm] using hn
      have hx_le : ‖x (t + τ n)‖ ≤ ‖x t‖ + 1 := by linarith [norm_sub_norm_le (x (t + τ n)) (x t)]
      exact (norm_sub_le (x (t + τ n)) (φ (t + τ n))).trans (by linarith [hφM (t + τ n)])
    have hQ0 : h t - P (h t) = 0 := norm_eq_zero.1 <| le_antisymm
      (ge_of_tendsto (by simpa only [zero_mul] using hexp_zero.mul_const (‖x t‖ + 1 + Mφ)) <| by
        filter_upwards [hτ_tend.eventually (eventually_ge_atTop (0 : ℝ)), hh_ev_bdd]
          with n hτ0 hhB
        rw [show h t = exp ((-τ n) • A) (h (t + τ n)) by
          simpa only [sub_add_cancel_left] using eq_exp_smul_of_isLinearSol_zero hh_sol t (t + τ n),
          hcomm, ← map_sub]
        refine (hu (-τ n) (by linarith) (h (t + τ n))).trans ?_
        rw [mul_neg, neg_mul]; gcongr)
      (norm_nonneg _)
    have hh_zero : Tendsto (fun n : ℕ ↦ h (t + τ n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hexp_zero.mul_const ‖h t‖)
      filter_upwards [hτ_tend.eventually (eventually_ge_atTop (0 : ℝ))] with n hτ0
      rw [show h (t + τ n) = exp (τ n • A) (P (h t)) by
        rw [(sub_eq_zero.1 hQ0).symm]
        simpa only [add_sub_cancel_left] using eq_exp_smul_of_isLinearSol_zero hh_sol (t + τ n) t]
      exact hs (τ n) hτ0 (h t)
    have hφ_lim : Tendsto (fun n : ℕ ↦ φ (t + τ n)) atTop (𝓝 (x t)) := by
      have hsub : (fun n : ℕ ↦ x (t + τ n) - h (t + τ n)) = fun n ↦ φ (t + τ n) :=
        funext fun n ↦ by simp only [h, Pi.sub_apply, sub_sub_cancel]
      rw [← hsub]; simpa only [sub_zero] using hx_lim.sub hh_zero
    exact le_of_tendsto hφ_lim.norm (.of_forall fun n ↦ hφM (t + τ n))
  exact eq_greenIntegral_of_isLinearSol_of_bdd hs hu hα hAP hg hg_bdd hx hx_bdd

end PoissonStableGreen

/-! ### Unconditional Banach-Space Oscillation Transfer -/

section OscillationTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma exists_max_oscillation_on_Icc {A : E →L[ℝ] E} {g x : ℝ → E} {ε η η₀ s₀ τ : ℝ}
    (hη : 0 < η) (hη_lt : η < η₀) (hg_cont : Continuous g)
    (hη₀_spec : ∀ ⦃a b : ℝ⦄, dist a b < η₀ → dist (g a) (g b) < ε / 4)
    (hx : IsLinearSol A g x) (hs₀ : ε ≤ ‖g (s₀ + τ) - g s₀‖) :
    ∃ r ∈ Icc s₀ (s₀ + η), η * ε / 2 ≤ (2 + η * ‖A‖) * ‖x (r + τ) - x r‖ := by
  let h : ℝ → E := fun r ↦ g (r + τ) - g r
  let v : ℝ → E := fun r ↦ x (r + τ) - x r
  have hcont_h : Continuous h :=
    (hg_cont.comp (continuous_id.add continuous_const)).sub hg_cont
  have hderiv_v (r : ℝ) : HasDerivAt v (A (v r) + h r) r :=
    ((isLinearSol_iff.1 (hx.shift τ) r).sub (isLinearSol_iff.1 hx r)).congr_deriv
      (by simp only [v, h, map_sub]; abel)
  have hcont_v : Continuous v :=
    continuous_iff_continuousAt.2 fun r ↦ (hderiv_v r).continuousAt
  have hcont_Av : Continuous fun r ↦ A (v r) := A.continuous.comp hcont_v
  have hosc : ∀ r ∈ Icc s₀ (s₀ + η), ‖h r - h s₀‖ ≤ ε / 2 := fun r hr ↦ by
    have hdist_r : dist r s₀ < η₀ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]; linarith [hr.2]
    have h1 : ‖g (r + τ) - g (s₀ + τ)‖ < ε / 4 := by
      simpa only [dist_eq_norm] using hη₀_spec (by
        simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hdist_r)
    have h2 : ‖g r - g s₀‖ < ε / 4 := by simpa only [dist_eq_norm] using hη₀_spec hdist_r
    rw [show h r - h s₀ = (g (r + τ) - g (s₀ + τ)) - (g r - g s₀) by dsimp only [h]; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hint_diff : ‖∫ r in s₀..(s₀ + η), (h r - h s₀)‖ ≤ (ε / 2) * η := by
    simpa only [add_sub_cancel_left, abs_of_pos hη] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀) (b := s₀ + η)
        (f := fun r ↦ h r - h s₀) (C := ε / 2) fun r hr ↦ by
          rw [Set.uIoc_of_le (by linarith : s₀ ≤ s₀ + η)] at hr; exact hosc r ⟨hr.1.le, hr.2⟩
  have hint_h_ge : η * ε / 2 ≤ ‖∫ r in s₀..(s₀ + η), h r‖ := by
    have hsub_eq : (∫ r in s₀..(s₀ + η), h r) - η • h s₀ = ∫ r in s₀..(s₀ + η), (h r - h s₀) := by
      rw [intervalIntegral.integral_sub (hcont_h.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
        add_sub_cancel_left]
    have hsmul_ge : η * ε ≤ ‖η • h s₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη.le]; exact mul_le_mul_of_nonneg_left hs₀ hη.le
    have htri : ‖η • h s₀‖ ≤
        ‖∫ r in s₀..(s₀ + η), h r‖ + ‖∫ r in s₀..(s₀ + η), (h r - h s₀)‖ := by
      rw [← hsub_eq]
      simpa only [sub_sub_cancel] using norm_sub_le (∫ r in s₀..(s₀ + η), h r)
        ((∫ r in s₀..(s₀ + η), h r) - η • h s₀)
    linarith
  obtain ⟨r₀, hr_mem, hr_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : s₀ ≤ s₀ + η))
      hcont_v.norm.continuousOn
  refine ⟨r₀, hr_mem, ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s₀) (b := s₀ + η)
    (fun r _ ↦ hderiv_v r) ((hcont_Av.add hcont_h).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hcont_Av.intervalIntegrable _ _)
    (hcont_h.intervalIntegrable _ _)] at hftc
  have hint_Av_le : ‖∫ r in s₀..(s₀ + η), A (v r)‖ ≤ ‖A‖ * ‖v r₀‖ * η := by
    simpa only [add_sub_cancel_left, abs_of_pos hη] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀) (b := s₀ + η)
        (f := fun r ↦ A (v r)) (C := ‖A‖ * ‖v r₀‖) fun r hr ↦ by
          rw [Set.uIoc_of_le (by linarith : s₀ ≤ s₀ + η)] at hr
          exact (A.le_opNorm (v r)).trans
            (mul_le_mul_of_nonneg_left (hr_max ⟨hr.1.le, hr.2⟩) (norm_nonneg A))
  have hle1 : ‖v (s₀ + η)‖ ≤ ‖v r₀‖ := hr_max ⟨by linarith, le_rfl⟩
  have hle2 : ‖v s₀‖ ≤ ‖v r₀‖ := hr_max ⟨le_rfl, by linarith⟩
  have hnorm_h : ‖∫ r in s₀..(s₀ + η), h r‖ ≤ (2 + η * ‖A‖) * ‖v r₀‖ := by
    rw [eq_sub_of_add_eq' hftc]
    calc ‖(v (s₀ + η) - v s₀) - ∫ r in s₀..(s₀ + η), A (v r)‖
        ≤ ‖v (s₀ + η) - v s₀‖ + ‖∫ r in s₀..(s₀ + η), A (v r)‖ := norm_sub_le _ _
      _ ≤ (‖v (s₀ + η)‖ + ‖v s₀‖) + ‖A‖ * ‖v r₀‖ * η := add_le_add (norm_sub_le _ _) hint_Av_le
      _ ≤ (2 + η * ‖A‖) * ‖v r₀‖ := by linarith
  exact hint_h_ge.trans hnorm_h

/-- **Banach-space unpredictability separation transfer.** For any bounded linear operator `A` on
any real Banach space `E` (without hyperbolicity or finite dimensionality), if `x` is a bounded
global solution of `x' = A x + g` with uniformly continuous bounded forcing `g`, then the
unpredictability separation property along `t` transfers from `g` to `x`. -/
theorem hasUnpredictabilityPropertyAlong_of_isLinearSol {A : E →L[ℝ] E} {g x : ℝ → E} {t : ℕ → ℝ}
    (hg_uc : UniformContinuous g) (hg_bdd : Bornology.IsBounded (range g))
    (hx : IsLinearSol A g x) (hx_bdd : Bornology.IsBounded (range x))
    (hu : Dynamics.HasUnpredictabilityPropertyAlong g t) :
    Dynamics.HasUnpredictabilityPropertyAlong x t := by
  obtain ⟨ε, hε, δ, hδ, s, hs_tend, hs⟩ := Dynamics.hasUnpredictabilityPropertyAlong_iff.1 hu
  obtain ⟨η₀, hη₀, hη₀_spec⟩ := Metric.uniformContinuous_iff.1 hg_uc (ε / 4) (by positivity)
  let η : ℝ := min δ (η₀ / 2)
  have hη : 0 < η := lt_min hδ (half_pos hη₀)
  have hη_lt : η < η₀ := (min_le_right _ _).trans_lt (half_lt_self hη₀)
  choose r hr_mem hr_ge using fun n ↦
    exists_max_oscillation_on_Icc hη hη_lt hg_uc.continuous hη₀_spec hx
      (by simpa only [dist_eq_norm] using hs n (s n) ⟨by linarith, by linarith⟩)
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.1 hg_bdd
  obtain ⟨Mx, hMx⟩ := isBounded_iff_forall_norm_le.1 hx_bdd
  have hlip := lipschitzWith_of_isLinearSol_of_bdd (fun u ↦ hMg (g u) ⟨u, rfl⟩) hx
    (fun u ↦ hMx (x u) ⟨u, rfl⟩)
  have hL0 : 0 ≤ ‖A‖ * Mx + Mg :=
    add_nonneg (mul_nonneg (norm_nonneg A) ((norm_nonneg (x 0)).trans (hMx (x 0) ⟨0, rfl⟩)))
      ((norm_nonneg (g 0)).trans (hMg (g 0) ⟨0, rfl⟩))
  let L : ℝ := ‖A‖ * Mx + Mg + 1; have hL : 0 < L := by dsimp only [L]; linarith
  have hx_lip (u w : ℝ) : ‖x u - x w‖ ≤ L * |u - w| := by
    have hd := hlip.dist_le_mul u w
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL0] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _))
  have hdenom : 0 < 2 + η * ‖A‖ := by positivity
  let ε₁ : ℝ := η * ε / (4 * (2 + η * ‖A‖)); have hε₁ : 0 < ε₁ := by positivity
  let δ₁ : ℝ := ε₁ / (2 * L); have hδ₁ : 0 < δ₁ := by positivity
  refine Dynamics.hasUnpredictabilityPropertyAlong_iff.2
    ⟨ε₁, hε₁, δ₁, hδ₁, r, tendsto_atTop_mono (fun n ↦ (hr_mem n).1) hs_tend, fun n u hu ↦ ?_⟩
  have h2ε₁ : 2 * ε₁ ≤ ‖x (r n + t n) - x (r n)‖ :=
    le_of_mul_le_mul_left ((show (2 + η * ‖A‖) * (2 * ε₁) = η * ε / 2 by
      dsimp only [ε₁]; field_simp; ring).symm ▸ hr_ge n) hdenom
  have hur : |u - r n| ≤ δ₁ := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hv_diff : ‖(x (r n + t n) - x (r n)) - (x (u + t n) - x u)‖ ≤ ε₁ := by
    rw [show (x (r n + t n) - x (r n)) - (x (u + t n) - x u) =
      (x (r n + t n) - x (u + t n)) - (x (r n) - x u) by abel]
    calc ‖(x (r n + t n) - x (u + t n)) - (x (r n) - x u)‖
        ≤ ‖x (r n + t n) - x (u + t n)‖ + ‖x (r n) - x u‖ := norm_sub_le _ _
      _ ≤ L * |(r n + t n) - (u + t n)| + L * |r n - u| := add_le_add (hx_lip _ _) (hx_lip _ _)
      _ = 2 * L * |u - r n| := by rw [add_sub_add_right_eq_sub, abs_sub_comm]; ring
      _ ≤ 2 * L * δ₁ := mul_le_mul_of_nonneg_left hur (by positivity)
      _ = ε₁ := by dsimp only [δ₁]; field_simp
  rw [dist_eq_norm]
  linarith [norm_sub_norm_le (x (r n + t n) - x (r n)) (x (u + t n) - x u)]

end OscillationTransfer

/-! ### Main Existence, Uniqueness, and Stability Theorems -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under an exponential dichotomy on a real Banach space, the Green integral of a uniformly
continuous bounded unpredictable forcing term `g` is a uniformly continuous, bounded,
unpredictable global solution of `x' = A x + g`. -/
theorem isUnpredictable_uniformContinuous_bdd_greenIntegral [CompleteSpace E] {A P : E →L[ℝ] E}
    {K α : ℝ≥0} {g : ℝ → E}
    (hs : ∀ r : ℝ, 0 ≤ r → ∀ v : E, ‖exp (r • A) (P v)‖ ≤ K * Real.exp (-α * r) * ‖v‖)
    (hu : ∀ r : ℝ, r ≤ 0 → ∀ v : E, ‖exp (r • A) (v - P v)‖ ≤ K * Real.exp (α * r) * ‖v‖)
    (hα : 0 < α) (hg_uc : UniformContinuous g) (hg_bdd : Bornology.IsBounded (range g))
    (hg_unp : Dynamics.IsUnpredictable g) :
    IsLinearSol A g (A.greenIntegral P g) ∧ UniformContinuous (A.greenIntegral P g) ∧
      Bornology.IsBounded (range (A.greenIntegral P g)) ∧
      Dynamics.IsUnpredictable (A.greenIntegral P g) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hg_bdd
  have hsol : IsLinearSol A g (A.greenIntegral P g) :=
    isLinearSol_greenIntegral hs hu hα hg_uc.continuous hg_bdd
  have hbdd : Bornology.IsBounded (range (A.greenIntegral P g)) :=
    isBounded_range_greenIntegral hs hu hα hg_bdd
  obtain ⟨t, ht_ps, ht_unp⟩ := Dynamics.isUnpredictable_iff.1 hg_unp
  exact ⟨hsol, uniformContinuous_of_isLinearSol_of_bdd hg_bdd hsol hbdd, hbdd,
    Dynamics.isUnpredictable_iff.2 ⟨t,
      isPoissonStableAlong_greenIntegral hs hu hα hg_uc.continuous (fun s ↦ hM (g s) ⟨s, rfl⟩)
        ht_ps,
      hasUnpredictabilityPropertyAlong_of_isLinearSol hg_uc hg_bdd hsol hbdd ht_unp⟩⟩

/-- **Unique unpredictable solution under an exponential dichotomy.** On any real Banach space,
under an exponential dichotomy with commuting projection `P`, `x' = A x + g` admits a unique
unpredictable global solution for every uniformly continuous bounded unpredictable `g`. -/
theorem existsUnique_isUnpredictable_isLinearSol_of_dichotomy [CompleteSpace E] {A P : E →L[ℝ] E}
    {K α : ℝ≥0} {g : ℝ → E} (hAP : Commute A P)
    (hs : ∀ r : ℝ, 0 ≤ r → ∀ v : E, ‖exp (r • A) (P v)‖ ≤ K * Real.exp (-α * r) * ‖v‖)
    (hu : ∀ r : ℝ, r ≤ 0 → ∀ v : E, ‖exp (r • A) (v - P v)‖ ≤ K * Real.exp (α * r) * ‖v‖)
    (hα : 0 < α) (hg_uc : UniformContinuous g) (hg_bdd : Bornology.IsBounded (range g))
    (hg_unp : Dynamics.IsUnpredictable g) :
    ∃! x : ℝ → E, IsLinearSol A g x ∧ Dynamics.IsUnpredictable x := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hg_bdd
  have hgreen := isUnpredictable_uniformContinuous_bdd_greenIntegral hs hu hα hg_uc hg_bdd hg_unp
  exact ⟨A.greenIntegral P g, ⟨hgreen.1, hgreen.2.2.2⟩, fun _ hy ↦
    eq_greenIntegral_of_isLinearSol_of_isPoissonStable hAP hs hu hα hg_uc.continuous
      (fun s ↦ hM (g s) ⟨s, rfl⟩) hy.1 hy.2.isPoissonStable⟩

/-- **Unique unpredictable solution for spectrally hyperbolic linear systems.** For spectrally
hyperbolic `A` on a finite-dimensional real normed space and uniformly continuous bounded
unpredictable `g`, `x' = A x + g` admits a unique unpredictable global solution. -/
theorem existsUnique_isUnpredictable_isLinearSol_of_isSpectrallyHyperbolic [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic) {g : ℝ → E} (hg_uc : UniformContinuous g)
    (hg_bdd : Bornology.IsBounded (range g)) (hg_unp : Dynamics.IsUnpredictable g) :
    ∃! x : ℝ → E, IsLinearSol A g x ∧ Dynamics.IsUnpredictable x := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨_, _, hAP, _, _, _, hα, hs, hu⟩ := hA.exists_dichotomy
  exact existsUnique_isUnpredictable_isLinearSol_of_dichotomy hAP hs hu hα hg_uc hg_bdd hg_unp

/-- For spectrally hyperbolic `A` on a finite-dimensional real normed space and uniformly continuous
bounded unpredictable `g`, there exists a unique uniformly continuous, bounded, unpredictable global
solution of `x' = A x + g`. -/
theorem existsUnique_uniformContinuous_bdd_isUnpredictable_of_isSpectrallyHyperbolic
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic) {g : ℝ → E}
    (hg_uc : UniformContinuous g) (hg_bdd : Bornology.IsBounded (range g))
    (hg_unp : Dynamics.IsUnpredictable g) :
    ∃! x : ℝ → E, IsLinearSol A g x ∧ UniformContinuous x ∧ Bornology.IsBounded (range x) ∧
      Dynamics.IsUnpredictable x := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨P, _, hAP, _, _, _, hα, hs, hu⟩ := hA.exists_dichotomy
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hg_bdd
  exact ⟨A.greenIntegral P g,
    isUnpredictable_uniformContinuous_bdd_greenIntegral hs hu hα hg_uc hg_bdd hg_unp,
    fun _ hy ↦ eq_greenIntegral_of_isLinearSol_of_isPoissonStable hAP hs hu hα hg_uc.continuous
      (fun s ↦ hM (g s) ⟨s, rfl⟩) hy.1 hy.2.2.2.isPoissonStable⟩

/-- **Unique uniformly asymptotically stable unpredictable solution for Hurwitz-stable systems.**
For Hurwitz-stable `A` on a finite-dimensional real normed space and uniformly continuous bounded
unpredictable `g`, `x' = A x + g` admits a uniformly continuous, bounded, unpredictable,
uniformly asymptotically stable solution `x`, and `x` is the unique unpredictable global
solution. -/
theorem existsUnique_isUnpredictable_isUniformlyAsymptoticallyStable_of_isHurwitzStable
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) {g : ℝ → E}
    (hg_uc : UniformContinuous g) (hg_bdd : Bornology.IsBounded (range g))
    (hg_unp : Dynamics.IsUnpredictable g) :
    ∃ x : ℝ → E, (IsLinearSol A g x ∧ UniformContinuous x ∧ Bornology.IsBounded (range x) ∧
      Dynamics.IsUnpredictable x ∧ IsUniformlyAsymptoticallyStable A g x) ∧
      ∀ y : ℝ → E, IsLinearSol A g y → Dynamics.IsUnpredictable y → y = x := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨P, _, hAP, _, _, _, hα, hs, hu⟩ := hA.isSpectrallyHyperbolic.exists_dichotomy
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hg_bdd
  have hgreen := isUnpredictable_uniformContinuous_bdd_greenIntegral hs hu hα hg_uc hg_bdd hg_unp
  exact ⟨A.greenIntegral P g,
    ⟨hgreen.1, hgreen.2.1, hgreen.2.2.1, hgreen.2.2.2,
      isUniformlyAsymptoticallyStable_of_isHurwitzStable hA hgreen.1⟩,
    fun _ hy hy_unp ↦ eq_greenIntegral_of_isLinearSol_of_isPoissonStable hAP hs hu hα
      hg_uc.continuous (fun s ↦ hM (g s) ⟨s, rfl⟩) hy hy_unp.isPoissonStable⟩

end MainTheorems

/-! ### Nontrivial Witnesses -/

section Witnesses

private lemma lipschitzWith_piecewiseLinearOfSeq_of_diff_le {s : ℤ → ℝ}
    (hs : ∀ n : ℤ, |s (n + 1) - s n| ≤ 1) :
    LipschitzWith 1 (Dynamics.piecewiseLinearOfSeq s) := by
  have hle : ∀ {x y : ℝ}, x ≤ y →
      |Dynamics.piecewiseLinearOfSeq s y - Dynamics.piecewiseLinearOfSeq s x| ≤ y - x := by
    have hind : ∀ (k : ℕ) (x y : ℝ), x ≤ y → ⌊y⌋ - ⌊x⌋ = (k : ℤ) →
        |Dynamics.piecewiseLinearOfSeq s y - Dynamics.piecewiseLinearOfSeq s x| ≤ y - x := by
      intro k; induction k with
      | zero =>
        intro x y hxy hfl
        rw [show Dynamics.piecewiseLinearOfSeq s y - Dynamics.piecewiseLinearOfSeq s x =
          (y - x) * (s (⌊x⌋ + 1) - s ⌊x⌋) by
            simp only [Dynamics.piecewiseLinearOfSeq_def, sub_eq_zero.1 hfl]; ring,
          abs_mul, abs_of_nonneg (sub_nonneg.2 hxy)]
        exact mul_le_of_le_one_right (sub_nonneg.2 hxy) (hs ⌊x⌋)
      | succ k ih =>
        intro x y hxy hfl
        let m : ℤ := ⌊x⌋ + 1
        have hxm : x ≤ (m : ℝ) := by dsimp only [m]; push_cast; exact (Int.lt_floor_add_one x).le
        have hmy : (m : ℝ) ≤ y :=
          (Int.cast_le.2 (show m ≤ ⌊y⌋ by dsimp only [m]; omega)).trans (Int.floor_le y)
        have h1 := ih (m : ℝ) y hmy (by rw [Int.floor_intCast]; dsimp only [m]; omega)
        have h2 : |Dynamics.piecewiseLinearOfSeq s (m : ℝ) - Dynamics.piecewiseLinearOfSeq s x| ≤
            (m : ℝ) - x := by
          rw [show Dynamics.piecewiseLinearOfSeq s (m : ℝ) - Dynamics.piecewiseLinearOfSeq s x =
            ((m : ℝ) - x) * (s (⌊x⌋ + 1) - s ⌊x⌋) by
              rw [Dynamics.piecewiseLinearOfSeq_int, Dynamics.piecewiseLinearOfSeq_def]
              dsimp only [m]; push_cast; ring,
            abs_mul, abs_of_nonneg (sub_nonneg.2 hxm)]
          exact mul_le_of_le_one_right (sub_nonneg.2 hxm) (hs ⌊x⌋)
        calc |Dynamics.piecewiseLinearOfSeq s y - Dynamics.piecewiseLinearOfSeq s x|
            ≤ |Dynamics.piecewiseLinearOfSeq s y - Dynamics.piecewiseLinearOfSeq s (m : ℝ)| +
                |Dynamics.piecewiseLinearOfSeq s (m : ℝ) - Dynamics.piecewiseLinearOfSeq s x| :=
              abs_sub_le _ _ _
          _ ≤ y - x := by linarith
    intro x y hxy
    exact hind (⌊y⌋ - ⌊x⌋).toNat x y hxy
      (Int.toNat_of_nonneg (sub_nonneg.2 (Int.floor_mono hxy))).symm
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]; exact hle hxy
  · rw [abs_of_nonneg (sub_nonneg.2 hyx)]; exact hle hyx

private lemma exists_uniformContinuous_bdd_isUnpredictable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ g : ℝ → E, UniformContinuous g ∧ Bornology.IsBounded (range g) ∧
      Dynamics.IsUnpredictable g := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let f : ℝ → ℝ := Dynamics.piecewiseLinearOfSeq Dynamics.unpredictableZeroOneSeq
  have hf_mem (n : ℤ) : Dynamics.unpredictableZeroOneSeq n ∈ Icc (0 : ℝ) 1 := by
    rw [Dynamics.unpredictableZeroOneSeq_def]; split_ifs <;> norm_num
  have hf_lip : LipschitzWith 1 f := lipschitzWith_piecewiseLinearOfSeq_of_diff_le fun n ↦
    abs_le.2 ⟨by linarith [(hf_mem n).2, (hf_mem (n + 1)).1],
      by linarith [(hf_mem n).1, (hf_mem (n + 1)).2]⟩
  refine ⟨fun t ↦ f t • v,
    (((ContinuousLinearMap.id ℝ ℝ).smulRight v).uniformContinuous).comp hf_lip.uniformContinuous,
    isBounded_iff_forall_norm_le.2 ⟨‖v‖, ?_⟩,
    (Dynamics.isUnpredictable_smul_const hv).2
      Dynamics.isUnpredictable_piecewiseLinearOfSeq_unpredictableZeroOneSeq⟩
  rintro _ ⟨t, rfl⟩
  have ht := Dynamics.piecewiseLinearOfSeq_mem_Icc hf_mem t
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg v) ht.2

/-- **Hurwitz-stable unpredictable solution witness.** On every nontrivial finite-dimensional real
normed space, there exist a Hurwitz-stable operator `A`, a uniformly continuous bounded
unpredictable forcing term `g`, and a uniformly continuous, bounded, unpredictable, uniformly
asymptotically stable solution `x` of `x' = A x + g`. -/
theorem exists_hurwitz_isUnpredictable_isUniformlyAsymptoticallyStable_witness {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ (A : E →L[ℝ] E) (g x : ℝ → E), A.IsHurwitzStable ∧ UniformContinuous g ∧
      Bornology.IsBounded (range g) ∧ Dynamics.IsUnpredictable g ∧ IsLinearSol A g x ∧
      UniformContinuous x ∧ Bornology.IsBounded (range x) ∧ Dynamics.IsUnpredictable x ∧
      IsUniformlyAsymptoticallyStable A g x := by
  obtain ⟨g, hg_uc, hg_bdd, hg_unp⟩ := exists_uniformContinuous_bdd_isUnpredictable (E := E)
  obtain ⟨x, ⟨hx_sol, hx_uc, hx_bdd, hx_unp, hx_uas⟩, _⟩ :=
    existsUnique_isUnpredictable_isUniformlyAsymptoticallyStable_of_isHurwitzStable
      (ContinuousLinearMap.isHurwitzStable_neg_id (E := E)) hg_uc hg_bdd hg_unp
  exact ⟨-(ContinuousLinearMap.id ℝ E), g, x, ContinuousLinearMap.isHurwitzStable_neg_id,
    hg_uc, hg_bdd, hg_unp, hx_sol, hx_uc, hx_bdd, hx_unp, hx_uas⟩

/-- **Hyperbolic non-Hurwitz unstable unpredictable solution witness.** On every nontrivial
finite-dimensional real normed space, there exist a spectrally hyperbolic non-Hurwitz operator `A`,
a uniformly continuous bounded unpredictable forcing term `g`, and a uniformly continuous, bounded,
unpredictable solution `x` of `x' = A x + g` that is not uniformly stable. -/
theorem exists_hyperbolic_isUnpredictable_not_isUniformlyStable_witness {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ (A : E →L[ℝ] E) (g x : ℝ → E), A.IsSpectrallyHyperbolic ∧ ¬ A.IsHurwitzStable ∧
      UniformContinuous g ∧ Bornology.IsBounded (range g) ∧ Dynamics.IsUnpredictable g ∧
      IsLinearSol A g x ∧ UniformContinuous x ∧ Bornology.IsBounded (range x) ∧
      Dynamics.IsUnpredictable x ∧ ¬ IsUniformlyStable A g x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨g, hg_uc, hg_bdd, hg_unp⟩ := exists_uniformContinuous_bdd_isUnpredictable (E := E)
  obtain ⟨x, ⟨hx_sol, hx_uc, hx_bdd, hx_unp⟩, _⟩ :=
    existsUnique_uniformContinuous_bdd_isUnpredictable_of_isSpectrallyHyperbolic
      (ContinuousLinearMap.isSpectrallyHyperbolic_id (E := E)) hg_uc hg_bdd hg_unp
  exact ⟨ContinuousLinearMap.id ℝ E, g, x, ContinuousLinearMap.isSpectrallyHyperbolic_id,
    ContinuousLinearMap.not_isHurwitzStable_id, hg_uc, hg_bdd, hg_unp, hx_sol, hx_uc, hx_bdd,
    hx_unp, not_isUniformlyStable_of_exists_pos_eigenvalue ⟨1, v, one_pos, hv, by simp⟩ g x⟩

end Witnesses

end ODE
