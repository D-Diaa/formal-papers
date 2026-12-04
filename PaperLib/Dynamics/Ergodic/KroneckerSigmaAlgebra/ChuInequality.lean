/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Uniform

/-!
# Chu's Conditional-Expectation Product Lower Bound

This module establishes Chu's lower bound for the product of conditional expectations of a
nonnegative essentially bounded function across finitely many sub-$\sigma$-algebras of a
probability space, together with its single-factor and indicator specializations and concrete
equality versus strict-inequality witnesses on `ZMod 2`. All results are proved unconditionally
under standard Lean axioms.

## Main results

* `MeasureTheory.chu_integral_prod_condExp_le`: for a probability measure `μ`, sub-$\sigma$-algebras
  `m : Fin ℓ → MeasurableSpace X` with `∀ i, m i ≤ mX`, and nonnegative `f ∈ L^∞(μ)`,
  `(∫ x, f x ∂μ) ^ (ℓ + 1) ≤ ∫ x, f x * ∏ i : Fin ℓ, μ[f | m i] x ∂μ`.
* `MeasureTheory.chu_integral_mul_condExp_le`: single-factor (`ℓ = 1`) specialization.
* `MeasureTheory.chu_integral_indicator_prod_condExp_le`: event-indicator specialization
  `A.indicator 1`.
* `MeasureTheory.exists_nontrivial_chu_strict_and_eq`: sharpness witness on `ZMod 2` with the
  uniform probability measure and `f = {0}.indicator 1`, attaining equality for `⊥` and strict
  inequality for the discrete $\sigma$-algebra.

## References

* Q. Chu, *Multiple recurrence for two commuting transformations*, Ergodic Theory and Dynamical
  Systems **31** (2011), no. 3, 771–792, doi:10.1017/S0143385710000258.
* T. Eisner, B. Farkas, M. Haase, and R. Nagel, *Operator Theoretic Aspects of Ergodic Theory*,
  Springer, Cham, 2015, doi:10.1007/978-3-319-16898-2.
* M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, Springer-Verlag,
  London, 2011, doi:10.1007/978-0-85729-021-2.
* H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton
  University Press, 1981, doi:10.1515/9781400855162.

## Tags

ergodic theory, conditional expectation, Chu inequality, probability
-/

public section

open Filter Finset Set
open scoped BigOperators Topology

namespace MeasureTheory

section ChuInequality

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure[mX] X}

private lemma aestronglyMeasurable_prod_shifted (ℓ : ℕ) (m : Fin ℓ → MeasurableSpace X)
    (hm : ∀ i, m i ≤ mX) (g : X → ℝ) (δ : ℝ) :
    AEStronglyMeasurable (fun x ↦ ∏ i : Fin ℓ, (μ[g | m i] x + δ) / (1 + δ)) μ :=
  Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
    ((stronglyMeasurable_condExp.mono (hm i)).aestronglyMeasurable.add
      aestronglyMeasurable_const).mul_const (1 + δ)⁻¹

private lemma chu_norm_one_shifted [IsProbabilityMeasure μ] (ℓ : ℕ)
    (m : Fin ℓ → MeasurableSpace X) (hm : ∀ i, m i ≤ mX)
    {g : X → ℝ} (hg_mem : MemLp g ⊤ μ) (hg_nonneg : 0 ≤ᵐ[μ] g)
    (hg_int : ∫ x, g x ∂μ = 1) {C : ℝ} (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ C)
    (hmg_bdd : ∀ i, ∀ᵐ x ∂μ, 0 ≤ μ[g | m i] x ∧ μ[g | m i] x ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ ∫ x, ((g x + δ) / (1 + δ)) * ∏ i : Fin ℓ, ((μ[g | m i] x + δ) / (1 + δ)) ∂μ := by
  -- Step 1: Normalize the shifted density `hδf = (g + δ) / (1 + δ)` and bound its conditional
  -- expectations uniformly away from zero and infinity.
  have hgi : Integrable g μ := hg_mem.integrable le_top
  have h1δ_pos : 0 < 1 + δ := by linarith
  let hδf : X → ℝ := fun x ↦ (g x + δ) / (1 + δ)
  have hh_meas : AEStronglyMeasurable hδf μ :=
    (hg_mem.aestronglyMeasurable.add aestronglyMeasurable_const).mul_const (1 + δ)⁻¹
  have hh_int_eq : ∫ x, hδf x ∂μ = 1 := by
    calc ∫ x, (g x + δ) / (1 + δ) ∂μ
        = (∫ x, (g x + δ) ∂μ) / (1 + δ) := integral_div _ _
      _ = ((∫ x, g x ∂μ) + ∫ _ : X, δ ∂μ) / (1 + δ) := by
          rw [integral_add hgi (integrable_const δ)]
      _ = (1 + δ) / (1 + δ) := by simp [hg_int]
      _ = 1 := div_self h1δ_pos.ne'
  let a : ℝ := δ / (1 + δ)
  let b : ℝ := (C + δ) / (1 + δ)
  have ha_pos : 0 < a := div_pos hδ h1δ_pos
  have hh_bdd : ∀ᵐ x ∂μ, a ≤ hδf x ∧ hδf x ≤ b := by
    filter_upwards [hg_nonneg, hg_bdd] with x hx0 hxb
    have hgx_le : g x ≤ C := (le_abs_self (g x)).trans hxb
    exact ⟨div_le_div_of_nonneg_right (by linarith [show 0 ≤ g x from hx0]) h1δ_pos.le,
      div_le_div_of_nonneg_right (by linarith) h1δ_pos.le⟩
  have hh_integrable : Integrable hδf μ :=
    Integrable.of_mem_Icc a b hh_meas.aemeasurable hh_bdd
  have hcond_eq : ∀ i, μ[hδf | m i] =ᵐ[μ] fun x ↦ (μ[g | m i] x + δ) / (1 + δ) := fun i ↦ by
    have h1 : μ[fun x ↦ (1 + δ)⁻¹ * g x + (1 + δ)⁻¹ * δ | m i] =ᵐ[μ]
        μ[fun x ↦ (1 + δ)⁻¹ * g x | m i] + μ[fun _ ↦ (1 + δ)⁻¹ * δ | m i] :=
      condExp_add (hgi.const_mul _) (integrable_const _) (m i)
    have h2 : μ[fun x ↦ (1 + δ)⁻¹ * g x | m i] =ᵐ[μ] fun x ↦ (1 + δ)⁻¹ * μ[g | m i] x :=
      condExp_smul (1 + δ)⁻¹ g (m i)
    have h3 : μ[fun _ : X ↦ (1 + δ)⁻¹ * δ | m i] = fun _ ↦ (1 + δ)⁻¹ * δ :=
      condExp_const (hm i) _
    have hh_rew : hδf = fun x ↦ (1 + δ)⁻¹ * g x + (1 + δ)⁻¹ * δ := by
      ext x; dsimp only [hδf]; ring
    rw [hh_rew]
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, h3]; ring
  have hcond_bdd : ∀ i, ∀ᵐ x ∂μ, a ≤ μ[hδf | m i] x ∧ μ[hδf | m i] x ≤ b := fun i ↦ by
    have ha_le : μ[fun _ ↦ a | m i] ≤ᵐ[μ] μ[hδf | m i] :=
      condExp_mono (integrable_const a) hh_integrable (hh_bdd.mono fun _ h ↦ h.1)
    have hle_b : μ[hδf | m i] ≤ᵐ[μ] μ[fun _ ↦ b | m i] :=
      condExp_mono hh_integrable (integrable_const b) (hh_bdd.mono fun _ h ↦ h.2)
    rw [condExp_const (hm i) a] at ha_le
    rw [condExp_const (hm i) b] at hle_b
    exact ha_le.and hle_b
  -- Step 2: Establish boundedness, integrability, and nonnegativity of the logarithmic terms
  -- `∫ hδf * log (μ[hδf | m i]) ∂μ` via pull-out and `t log t ≥ t - 1`.
  let B : ℝ := max |Real.log a| |Real.log b|
  have hlog_bdd : ∀ i, ∀ᵐ x ∂μ, ‖Real.log (μ[hδf | m i] x)‖ ≤ B := fun i ↦ by
    filter_upwards [hcond_bdd i] with x ⟨hxa, hxb⟩
    have h1 : Real.log a ≤ Real.log (μ[hδf | m i] x) := Real.log_le_log ha_pos hxa
    have h2 : Real.log (μ[hδf | m i] x) ≤ Real.log b :=
      Real.log_le_log (lt_of_lt_of_le ha_pos hxa) hxb
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log b|],
      h2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hlog_sm : ∀ i : Fin ℓ, StronglyMeasurable[m i] (fun x ↦ Real.log (μ[hδf | m i] x)) :=
    fun i ↦ (Real.measurable_log.comp stronglyMeasurable_condExp.measurable).stronglyMeasurable
  have hlog_int : ∀ i : Fin ℓ, Integrable (fun x ↦ hδf x * Real.log (μ[hδf | m i] x)) μ :=
    fun i ↦ by
      refine (hh_integrable.abs.const_mul B).mono'
        (hh_meas.mul ((hlog_sm i).mono (hm i)).aestronglyMeasurable) ?_
      filter_upwards [hlog_bdd i] with x hx
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hlog_int_nonneg : ∀ i : Fin ℓ, 0 ≤ ∫ x, hδf x * Real.log (μ[hδf | m i] x) ∂μ := by
    intro i
    let ui : X → ℝ := fun x ↦ Real.log (μ[hδf | m i] x)
    have hpull : μ[hδf * ui | m i] =ᵐ[μ] μ[hδf | m i] * ui :=
      condExp_mul_of_stronglyMeasurable_right (hlog_sm i) (hlog_int i) hh_integrable
    have hint_eq : ∫ x, hδf x * ui x ∂μ = ∫ x, μ[hδf | m i] x * ui x ∂μ := by
      calc ∫ x, hδf x * ui x ∂μ
          = ∫ x, μ[hδf * ui | m i] x ∂μ := (integral_condExp (hm i)).symm
        _ = ∫ x, μ[hδf | m i] x * ui x ∂μ := integral_congr_ae hpull
    rw [hint_eq]
    have hge : (fun x ↦ μ[hδf | m i] x - 1) ≤ᵐ[μ] (fun x ↦ μ[hδf | m i] x * ui x) := by
      filter_upwards [hcond_bdd i] with x ⟨hxa, _⟩
      have ht : 0 < μ[hδf | m i] x := lt_of_lt_of_le ha_pos hxa
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
      rw [Real.log_inv] at hlog_inv
      have hmul := mul_le_mul_of_nonneg_left hlog_inv ht.le
      rw [mul_sub, mul_inv_cancel₀ ht.ne', mul_one, mul_neg] at hmul
      dsimp only [ui]; linarith
    have hint_sub : ∫ x, (μ[hδf | m i] x - 1) ∂μ = 0 := by
      rw [integral_sub (integrable_condExp (m := m i) (f := hδf)) (integrable_const 1),
        integral_condExp (hm i), hh_int_eq, integral_const, probReal_univ, smul_eq_mul,
        mul_one, sub_self]
    have hui_int_c : Integrable (fun x ↦ μ[hδf | m i] x * ui x) μ := by
      refine ((integrable_condExp (m := m i) (f := hδf)).abs.const_mul B).mono'
        ((stronglyMeasurable_condExp.mono (hm i)).aestronglyMeasurable.mul
          ((hlog_sm i).mono (hm i)).aestronglyMeasurable) ?_
      filter_upwards [hlog_bdd i] with x hx
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    rw [← hint_sub]
    exact integral_mono_ae
      ((integrable_condExp (m := m i) (f := hδf)).sub (integrable_const 1)) hui_int_c hge
  -- Step 3: Apply `1 + u ≤ exp u` pointwise with `u = ∑ i, log (μ[hδf | m i])` and integrate.
  have hpt_ineq : (fun x ↦ hδf x + ∑ i : Fin ℓ, hδf x * Real.log (μ[hδf | m i] x)) ≤ᵐ[μ]
      (fun x ↦ hδf x * ∏ i : Fin ℓ, (μ[g | m i] x + δ) / (1 + δ)) := by
    have h_all_eq : ∀ᵐ x ∂μ, ∀ i : Fin ℓ, μ[hδf | m i] x = (μ[g | m i] x + δ) / (1 + δ) :=
      ae_all_iff.mpr hcond_eq
    have h_all_pos : ∀ᵐ x ∂μ, ∀ i : Fin ℓ, a ≤ μ[hδf | m i] x :=
      ae_all_iff.mpr fun i ↦ (hcond_bdd i).mono fun _ h ↦ h.1
    filter_upwards [hh_bdd, h_all_eq, h_all_pos] with x ⟨hx0, _⟩ heq hpos
    have hprod_eq : (∏ i : Fin ℓ, (μ[g | m i] x + δ) / (1 + δ)) =
        Real.exp (∑ i : Fin ℓ, Real.log (μ[hδf | m i] x)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← heq i, Real.exp_log (lt_of_lt_of_le ha_pos (hpos i))]
    have hexp := Real.add_one_le_exp (∑ i : Fin ℓ, Real.log (μ[hδf | m i] x))
    rw [← hprod_eq] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (le_trans ha_pos.le hx0)
    rw [mul_add, mul_one, Finset.mul_sum] at hmul
    linarith
  have hrhs_int : Integrable
      (fun x ↦ hδf x * ∏ i : Fin ℓ, (μ[g | m i] x + δ) / (1 + δ)) μ := by
    refine (integrable_const (b ^ (ℓ + 1))).mono'
      (hh_meas.mul (aestronglyMeasurable_prod_shifted ℓ m hm g δ)) ?_
    have h_all : ∀ᵐ x ∂μ, ∀ i : Fin ℓ, 0 ≤ μ[g | m i] x ∧ μ[g | m i] x ≤ C :=
      ae_all_iff.mpr hmg_bdd
    filter_upwards [hh_bdd, h_all] with x ⟨hx0, hxb⟩ hmgi
    have hhnn : 0 ≤ hδf x := le_trans ha_pos.le hx0
    have hpnn : 0 ≤ ∏ i : Fin ℓ, (μ[g | m i] x + δ) / (1 + δ) :=
      Finset.prod_nonneg fun i _ ↦ div_nonneg (by linarith [(hmgi i).1]) h1δ_pos.le
    rw [Real.norm_of_nonneg (mul_nonneg hhnn hpnn), pow_succ']
    refine mul_le_mul hxb ?_ hpnn (le_trans hhnn hxb)
    calc ∏ i : Fin ℓ, (μ[g | m i] x + δ) / (1 + δ)
        ≤ ∏ _i : Fin ℓ, b := Finset.prod_le_prod₀
          (fun i _ ↦ div_nonneg (by linarith [(hmgi i).1]) h1δ_pos.le)
          (fun i _ ↦ div_le_div_of_nonneg_right (by linarith [(hmgi i).2]) h1δ_pos.le)
      _ = b ^ ℓ := by simp
  have hsum_int : Integrable (fun x ↦ ∑ i : Fin ℓ, hδf x * Real.log (μ[hδf | m i] x)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hlog_int i
  have hint_le : ∫ x, (hδf x + ∑ i : Fin ℓ, hδf x * Real.log (μ[hδf | m i] x)) ∂μ ≤
      ∫ x, hδf x * ∏ i : Fin ℓ, (μ[g | m i] x + δ) / (1 + δ) ∂μ :=
    integral_mono_ae (hh_integrable.add hsum_int) hrhs_int hpt_ineq
  have hint_add : ∫ x, (hδf x + ∑ i : Fin ℓ, hδf x * Real.log (μ[hδf | m i] x)) ∂μ =
      ∫ x, hδf x ∂μ + ∑ i : Fin ℓ, ∫ x, hδf x * Real.log (μ[hδf | m i] x) ∂μ := by
    rw [integral_add hh_integrable hsum_int, integral_finsetSum Finset.univ fun i _ ↦ hlog_int i]
  rw [hint_add, hh_int_eq] at hint_le
  have hsum_nn : 0 ≤ ∑ i : Fin ℓ, ∫ x, hδf x * Real.log (μ[hδf | m i] x) ∂μ :=
    Finset.sum_nonneg fun i _ ↦ hlog_int_nonneg i
  linarith

private lemma chu_norm_one [IsProbabilityMeasure μ] (ℓ : ℕ)
    (m : Fin ℓ → MeasurableSpace X) (hm : ∀ i, m i ≤ mX)
    {g : X → ℝ} (hg_mem : MemLp g ⊤ μ) (hg_nonneg : 0 ≤ᵐ[μ] g)
    (hg_int : ∫ x, g x ∂μ = 1) :
    1 ≤ ∫ x, g x * ∏ i : Fin ℓ, μ[g | m i] x ∂μ := by
  let C : ℝ := (eLpNorm g ⊤ μ).toReal
  have hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hg_mem.aestronglyMeasurable] at hx
    simpa [C, toReal_eNorm] using
      (ENNReal.toReal_le_toReal eNorm_ne_top hg_mem.eLpNorm_lt_top.ne).mpr hx
  have hmg_bdd : ∀ i, ∀ᵐ x ∂μ, 0 ≤ μ[g | m i] x ∧ μ[g | m i] x ≤ C := fun i ↦ by
    have hgi : Integrable g μ := hg_mem.integrable le_top
    have h0 : 0 ≤ᵐ[μ] μ[g | m i] := condExp_nonneg hg_nonneg
    have hleC : g ≤ᵐ[μ] fun _ ↦ C := hg_bdd.mono fun x hx ↦ (le_abs_self (g x)).trans hx
    have hC : μ[g | m i] ≤ᵐ[μ] fun _ ↦ C := by
      have h := condExp_mono hgi (integrable_const C) hleC (m := m i)
      rwa [condExp_const (hm i) C] at h
    exact h0.and hC
  let F : ℕ → X → ℝ := fun n x ↦
    ((g x + ((n + 1 : ℝ))⁻¹) / (1 + ((n + 1 : ℝ))⁻¹)) *
      ∏ i : Fin ℓ, ((μ[g | m i] x + ((n + 1 : ℝ))⁻¹) / (1 + ((n + 1 : ℝ))⁻¹))
  have hlim_int : Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop
      (𝓝 (∫ x, g x * ∏ i : Fin ℓ, μ[g | m i] x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (C + 1) ^ (ℓ + 1)) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact ((hg_mem.aestronglyMeasurable.add aestronglyMeasurable_const).mul_const _).mul
        (aestronglyMeasurable_prod_shifted ℓ m hm g ((n + 1 : ℝ))⁻¹)
    · intro n
      have hδ_le1 : ((n + 1 : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hδ_nn : 0 ≤ ((n + 1 : ℝ))⁻¹ :=
        inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h1_pos : 0 < 1 + ((n + 1 : ℝ))⁻¹ := by linarith
      have h1_ge : (1 : ℝ) ≤ 1 + ((n + 1 : ℝ))⁻¹ := by linarith
      have h_all : ∀ᵐ x ∂μ, ∀ i : Fin ℓ, 0 ≤ μ[g | m i] x ∧ μ[g | m i] x ≤ C :=
        ae_all_iff.mpr hmg_bdd
      filter_upwards [hg_nonneg, hg_bdd, h_all] with x hxg0 hxgb hmgi
      have hgx_le : g x ≤ C := (le_abs_self (g x)).trans hxgb
      have hh0 : 0 ≤ (g x + ((n + 1 : ℝ))⁻¹) / (1 + ((n + 1 : ℝ))⁻¹) :=
        div_nonneg (add_nonneg hxg0 hδ_nn) h1_pos.le
      have hh1 : (g x + ((n + 1 : ℝ))⁻¹) / (1 + ((n + 1 : ℝ))⁻¹) ≤ C + 1 :=
        (div_le_self (add_nonneg hxg0 hδ_nn) h1_ge).trans (by linarith)
      have hp0 : 0 ≤ ∏ i : Fin ℓ, (μ[g | m i] x + ((n + 1 : ℝ))⁻¹) / (1 + ((n + 1 : ℝ))⁻¹) :=
        Finset.prod_nonneg fun i _ ↦ div_nonneg (add_nonneg (hmgi i).1 hδ_nn) h1_pos.le
      have hp1 : ∏ i : Fin ℓ, (μ[g | m i] x + ((n + 1 : ℝ))⁻¹) / (1 + ((n + 1 : ℝ))⁻¹) ≤
          (C + 1) ^ ℓ := by
        calc ∏ i : Fin ℓ, (μ[g | m i] x + ((n + 1 : ℝ))⁻¹) / (1 + ((n + 1 : ℝ))⁻¹)
            ≤ ∏ _i : Fin ℓ, (C + 1) := Finset.prod_le_prod₀
              (fun i _ ↦ div_nonneg (add_nonneg (hmgi i).1 hδ_nn) h1_pos.le)
              (fun i _ ↦ (div_le_self (add_nonneg (hmgi i).1 hδ_nn) h1_ge).trans
                (by linarith [(hmgi i).2]))
          _ = (C + 1) ^ ℓ := by simp
      rw [Real.norm_of_nonneg (mul_nonneg hh0 hp0), pow_succ']
      exact mul_le_mul hh1 hp1 hp0 (by
        have hCnn : 0 ≤ C := (abs_nonneg (g x)).trans hxgb
        linarith)
    · refine Eventually.of_forall fun x ↦ ?_
      have hδ_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
      have hshift (c : ℝ) :
          Tendsto (fun n : ℕ ↦ (c + ((n + 1 : ℝ))⁻¹) / (1 + ((n + 1 : ℝ))⁻¹)) atTop (𝓝 c) := by
        have haux : Tendsto (fun n : ℕ ↦ (c + ((n + 1 : ℝ))⁻¹) / (1 + ((n + 1 : ℝ))⁻¹))
            atTop (𝓝 ((c + 0) / (1 + 0))) :=
          (tendsto_const_nhds.add hδ_lim).div (tendsto_const_nhds.add hδ_lim) (by norm_num)
        simpa using haux
      exact (hshift (g x)).mul (tendsto_finsetProd Finset.univ fun i _ ↦ hshift (μ[g | m i] x))
  exact ge_of_tendsto hlim_int (Eventually.of_forall fun n : ℕ ↦
    chu_norm_one_shifted ℓ m hm hg_mem hg_nonneg hg_int hg_bdd hmg_bdd
      (inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])))

/-- **Chu's conditional-expectation product lower bound:** for any probability space `(X, mX, μ)`,
any `ℓ : ℕ` sub-$\sigma$-algebras `m i ≤ mX`, and any nonnegative `f ∈ L^∞(μ)`,
`(∫ x, f x ∂μ) ^ (ℓ + 1) ≤ ∫ x, f x * ∏ i : Fin ℓ, μ[f | m i] x ∂μ`. -/
theorem chu_integral_prod_condExp_le [IsProbabilityMeasure μ] (ℓ : ℕ)
    (m : Fin ℓ → MeasurableSpace X) (hm : ∀ i, m i ≤ mX)
    {f : X → ℝ} (hf_mem : MemLp f ⊤ μ) (hf_nonneg : 0 ≤ᵐ[μ] f) :
    (∫ x, f x ∂μ) ^ (ℓ + 1) ≤ ∫ x, f x * ∏ i : Fin ℓ, μ[f | m i] x ∂μ := by
  have hI_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae hf_nonneg
  rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
  · rw [← hI0, zero_pow (Nat.succ_ne_zero ℓ)]
    refine integral_nonneg_of_ae ?_
    have h_all : ∀ᵐ x ∂μ, ∀ i : Fin ℓ, 0 ≤ μ[f | m i] x :=
      ae_all_iff.mpr fun i ↦ condExp_nonneg hf_nonneg
    filter_upwards [hf_nonneg, h_all] with x hxg hmi
    exact mul_nonneg hxg (Finset.prod_nonneg fun i _ ↦ hmi i)
  · set I : ℝ := ∫ x, f x ∂μ
    let g : X → ℝ := fun x ↦ I⁻¹ * f x
    have hg_mem : MemLp g ⊤ μ := hf_mem.const_smul I⁻¹
    have hg_nonneg : 0 ≤ᵐ[μ] g := hf_nonneg.mono fun x hx ↦ mul_nonneg (inv_nonneg.mpr hIpos.le) hx
    have hg_int : ∫ x, g x ∂μ = 1 := by
      dsimp only [g]; rw [integral_const_mul, inv_mul_cancel₀ hIpos.ne']
    have h1 := chu_norm_one ℓ m hm hg_mem hg_nonneg hg_int
    have h_all : ∀ᵐ x ∂μ, ∀ i : Fin ℓ, μ[g | m i] x = I⁻¹ * μ[f | m i] x :=
      ae_all_iff.mpr fun i ↦ condExp_smul I⁻¹ f (m i)
    have h_scale : (fun x ↦ g x * ∏ i : Fin ℓ, μ[g | m i] x) =ᵐ[μ]
        fun x ↦ (I⁻¹) ^ (ℓ + 1) * (f x * ∏ i : Fin ℓ, μ[f | m i] x) := by
      filter_upwards [h_all] with x hx
      dsimp only [g]
      have hprod : ∏ i : Fin ℓ, μ[g | m i] x = (I⁻¹) ^ ℓ * ∏ i : Fin ℓ, μ[f | m i] x := by
        calc ∏ i : Fin ℓ, μ[g | m i] x
            = ∏ i : Fin ℓ, (I⁻¹ * μ[f | m i] x) := Finset.prod_congr rfl fun i _ ↦ hx i
          _ = (∏ _i : Fin ℓ, I⁻¹) * ∏ i : Fin ℓ, μ[f | m i] x := Finset.prod_mul_distrib
          _ = (I⁻¹) ^ ℓ * ∏ i : Fin ℓ, μ[f | m i] x := by simp
      rw [hprod, pow_succ']; ring
    rw [integral_congr_ae h_scale, integral_const_mul] at h1
    have hI_pow : (0 : ℝ) < I ^ (ℓ + 1) := pow_pos hIpos (ℓ + 1)
    have hmul := mul_le_mul_of_nonneg_left h1 hI_pow.le
    rw [mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hIpos.ne', one_pow, one_mul] at hmul
    exact hmul

/-- Single-factor specialization (`ℓ = 1`) of Chu's inequality. -/
theorem chu_integral_mul_condExp_le [IsProbabilityMeasure μ] {m : MeasurableSpace X}
    (hm : m ≤ mX) {f : X → ℝ} (hf_mem : MemLp f ⊤ μ) (hf_nonneg : 0 ≤ᵐ[μ] f) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x * μ[f | m] x ∂μ := by
  have h := chu_integral_prod_condExp_le 1 (fun _ ↦ m) (fun _ ↦ hm) hf_mem hf_nonneg
  simpa using h

/-- Event indicator specialization of Chu's inequality: for measurable `A ⊆ X`,
`(μ.real A) ^ (ℓ + 1) ≤ ∫ x, A.indicator 1 x * ∏ i : Fin ℓ, μ[A.indicator 1 | m i] x ∂μ`. -/
theorem chu_integral_indicator_prod_condExp_le [IsProbabilityMeasure μ] (ℓ : ℕ)
    (m : Fin ℓ → MeasurableSpace X) (hm : ∀ i, m i ≤ mX)
    {A : Set X} (hA : MeasurableSet A) :
    (μ.real A) ^ (ℓ + 1) ≤
      ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x *
        ∏ i : Fin ℓ, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m i] x ∂μ := by
  have hf_mem : MemLp (A.indicator fun _ ↦ (1 : ℝ)) ⊤ μ :=
    memLp_top_of_bound ((measurable_const.indicator hA).aestronglyMeasurable) 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])
  have hf_nn : 0 ≤ᵐ[μ] A.indicator (fun _ ↦ (1 : ℝ)) :=
    Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
  have hint : ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real A := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  simpa [hint] using chu_integral_prod_condExp_le ℓ m hm hf_mem hf_nn

end ChuInequality

section ChuWitnesses

/-- **Chu's inequality strict vs equality witnesses on `ZMod 2`:** for the indicator `1_{0}`
under uniform probability on `ZMod 2`, the trivial $\sigma$-algebra `⊥` achieves equality
`(1/2)^2 = 1/4`, whereas the discrete $\sigma$-algebra yields strict inequality `1/4 < 1/2`. -/
theorem exists_nontrivial_chu_strict_and_eq :
    ∃ (μ : Measure (ZMod 2)) (f : ZMod 2 → ℝ),
      Nontrivial (ZMod 2) ∧ IsProbabilityMeasure μ ∧
        MemLp f ⊤ μ ∧ 0 ≤ᵐ[μ] f ∧
        (∫ x, f x ∂μ) ^ 2 = ∫ x, f x * μ[f | ⊥] x ∂μ ∧
        (∫ x, f x ∂μ) ^ 2 < ∫ x, f x * μ[f | (inferInstance : MeasurableSpace (ZMod 2))] x ∂μ := by
  let μ : Measure (ZMod 2) := Measure.uniformOfFinset Finset.univ
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
  let f : ZMod 2 → ℝ := ({0} : Set (ZMod 2)).indicator fun _ ↦ (1 : ℝ)
  have hf_meas : Measurable f := measurable_const.indicator (measurableSet_singleton 0)
  have hf_mem : MemLp f ⊤ μ :=
    memLp_top_of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      dsimp only [f]; by_cases hx : x = 0 <;> simp [hx])
  have hf_nn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun x ↦ by
    dsimp only [f]; by_cases hx : x = 0 <;> simp [hx]
  have hsingle0 : μ.real {(0 : ZMod 2)} = (1 / 2 : ℝ) := by
    rw [measureReal_def, show μ = Measure.uniformOfFinset Finset.univ from rfl,
      Measure.uniformOfFinset_apply_singleton]
    simp
  have hint_f : ∫ x, f x ∂μ = 1 / 2 := by
    dsimp only [f]
    rw [integral_indicator (measurableSet_singleton 0), setIntegral_const, smul_eq_mul, mul_one,
      hsingle0]
  have heq_bot : (∫ x, f x ∂μ) ^ 2 = ∫ x, f x * μ[f | ⊥] x ∂μ := by
    rw [condExp_bot f, hint_f]
    simp only [integral_mul_const, hint_f, sq]
  have hlt_top : (∫ x, f x ∂μ) ^ 2 <
      ∫ x, f x * μ[f | (inferInstance : MeasurableSpace (ZMod 2))] x ∂μ := by
    rw [condExp_of_stronglyMeasurable le_rfl hf_meas.stronglyMeasurable
      (hf_mem.integrable le_top)]
    have hff : (fun x ↦ f x * f x) = f := by
      ext x; dsimp only [f]; by_cases hx : x = 0 <;> simp [hx]
    rw [hff, hint_f]
    norm_num
  exact ⟨μ, f, inferInstance, hprob, hf_mem, hf_nn, heq_bot, hlt_top⟩

end ChuWitnesses

end MeasureTheory
