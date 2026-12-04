/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.Carlson
import PaperLib.Probability.RandomMatrix.CircularMorris
import PaperLib.Probability.RandomMatrix.LaguerreSelbergBeta
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Complex Circular Dyson--Selberg Exponential Integral

This module proves, under standard Lean axioms, the integrability and exact Gamma-product
evaluation of the complex circular Dyson--Selberg exponential integral on $[0, 2\pi]^d$ for all
$d, m \in \mathbb{N}$ and $z, \tilde{\beta} \in \mathbb{C}$ with $\mathrm{Re}(\tilde{\beta}) > 0$.

## Main declarations

* `ProbabilityTheory.integrableOn_dysonCircular_exp_beta`: Lebesgue integrability of the
  circular Dyson--Selberg exponential integrand on $[0, 2\pi]^d$ for
  $\mathrm{Re}(\tilde{\beta}) > 0$.
* `ProbabilityTheory.dysonCircular_exp_beta_integral`: exact Gamma-product evaluation of the
  complex circular Dyson--Selberg exponential integral on $[0, 2\pi]^d$.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Pointwise Topology

namespace ProbabilityTheory

/-! ### Torus product measure and box-integral bridge -/

private def torusMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ zeroTwoPiProbMeasure

private instance isProbabilityMeasure_torusMeasure (d : ℕ) :
    IsProbabilityMeasure (torusMeasure d) := by dsimp only [torusMeasure]; infer_instance

private instance nullSingletonClass_zeroTwoPiProbMeasure :
    NullSingletonClass zeroTwoPiProbMeasure := ⟨fun x ↦ by
  rw [zeroTwoPiProbMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.singleton x),
    measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩

private lemma torusMeasure_eq_smul_volume_restrict (d : ℕ) :
    (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ •
        (volume : Measure (Fin d → ℝ)).restrict
          (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)) =
      torusMeasure d := by
  rw [show (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ = ((ENNReal.ofReal (2 * Real.pi))⁻¹) ^ d by
      rw [← ENNReal.inv_pow, ENNReal.ofReal_pow (by positivity)],
    MeasureTheory.volume_pi, Measure.restrict_pi_pi (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi))]
  symm; refine Measure.pi_eq fun s _ ↦ ?_; simp only [smul_apply, smul_eq_mul, Measure.pi_pi]
  rw [show (((ENNReal.ofReal (2 * Real.pi))⁻¹) ^ d) =
      ∏ _ : Fin d, (ENNReal.ofReal (2 * Real.pi))⁻¹ by simp [Finset.prod_const],
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [zeroTwoPiProbMeasure_def, smul_apply, smul_eq_mul]

private lemma setIntegral_box_div_two_pi_pow_eq_torusMeasure (d : ℕ) (f : (Fin d → ℝ) → ℂ) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        f φ / ((2 * Real.pi : ℂ) ^ d) = ∫ φ, f φ ∂(torusMeasure d) := by
  have hae : (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) =ᵐ[volume]
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [MeasureTheory.volume_pi]; exact Measure.pi_Ioc_ae_eq_pi_Icc.symm
  rw [setIntegral_congr_set hae, ← torusMeasure_eq_smul_volume_restrict d,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (pow_nonneg (by positivity) d),
    Complex.real_smul]
  simp only [div_eq_mul_inv, integral_mul_const]; push_cast; ring

/-! ### Integrand definitions, integrability, and `z`-reduction -/

private def dysonSinFactor {d : ℕ} (βtilde : ℂ) (φ : Fin d → ℝ) : ℂ :=
  ∏ n : Fin d, ∏ k ∈ Finset.Ioi n, ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ βtilde

private def dysonExpWeight {d : ℕ} (m : ℕ) (z : ℂ) (φ : Fin d → ℝ) : ℂ :=
  ∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
    Complex.exp (-Complex.I * (m : ℂ) * (φ n : ℂ))

private lemma measurable_cpow_const (w : ℂ) : Measurable (fun z : ℂ ↦ z ^ w) := by
  rw [show (fun z : ℂ ↦ z ^ w) =
      fun z ↦ if z = 0 then (if w = 0 then 1 else 0) else Complex.exp (Complex.log z * w) from
    funext fun z ↦ Complex.cpow_def z w]
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul_const w))

private lemma measurable_dysonSinFactor {d : ℕ} (βtilde : ℂ) :
    Measurable (dysonSinFactor (d := d) βtilde) :=
  Finset.measurable_prod _ fun n _ ↦ Finset.measurable_prod _ fun k _ ↦
    (measurable_cpow_const βtilde).comp (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (continuous_abs.measurable.comp (Real.continuous_sin.measurable.comp
        (((measurable_pi_apply n).sub (measurable_pi_apply k)).div_const 2)))))

private lemma measurable_dysonExpWeight {d : ℕ} (m : ℕ) (z : ℂ) :
    Measurable (dysonExpWeight (d := d) m z) :=
  Finset.measurable_prod _ fun n _ ↦
    let hφ : Measurable (fun φ : Fin d → ℝ ↦ (φ n : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_pi_apply n)
    (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul hφ)))).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul hφ))

private lemma two_mul_card_Ioi_sum : ∀ d : ℕ, 2 * ∑ n : Fin d, (Finset.Ioi n).card = d * (d - 1)
  | 0 => by simp
  | d + 1 => by
    rw [Fin.sum_univ_succ, mul_add, show (Finset.Ioi (0 : Fin (d + 1))).card = d by simp]
    simp_rw [show ∀ i : Fin d, (Finset.Ioi i.succ).card = (Finset.Ioi i).card from fun i ↦ by
      simp only [Fin.card_Ioi, Fin.val_succ]; omega]
    rw [two_mul_card_Ioi_sum d]; cases d with | zero => simp | succ d => simp; ring

private lemma card_Ioi_sum_eq (d : ℕ) : (∑ n : Fin d, (Finset.Ioi n).card) = d * (d - 1) / 2 := by
  rw [← two_mul_card_Ioi_sum d, Nat.mul_div_cancel_left _ zero_lt_two]

private lemma sum_Icc_sub_one : ∀ d : ℕ, (∑ n ∈ Finset.Icc (1 : ℕ) d, (n - 1)) = d * (d - 1) / 2
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos d), sum_Icc_sub_one d, Nat.add_sub_cancel,
      ← card_Ioi_sum_eq d, show (d + 1) * d = 2 * ((∑ n : Fin d, (Finset.Ioi n).card) + d) by
        rw [mul_add, two_mul_card_Ioi_sum d]
        cases d with | zero => simp | succ d => simp; ring,
      Nat.mul_div_cancel_left _ zero_lt_two]

private lemma norm_dysonSinFactor_le {d : ℕ} {βtilde : ℂ} (hβ : 0 < βtilde.re) (φ : Fin d → ℝ) :
    ‖dysonSinFactor βtilde φ‖ ≤ (2 : ℝ) ^ (((d * (d - 1) / 2 : ℕ) : ℝ) * βtilde.re) := by
  rw [dysonSinFactor, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (g := fun n ↦ ((2 : ℝ) ^ βtilde.re) ^
      (Finset.Ioi n).card) fun n _ ↦ by
    rw [norm_prod]; exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by
      have hnn : 0 ≤ 2 * |Real.sin ((φ n - φ k) / 2)| := by positivity
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hnn hβ.ne']
      exact Real.rpow_le_rpow hnn (by linarith [Real.abs_sin_le_one ((φ n - φ k) / 2)])
        hβ.le).trans_eq (Finset.prod_const _)).trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum, card_Ioi_sum_eq d, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, mul_comm βtilde.re]

private lemma norm_dysonExpWeight_le {d : ℕ} (m : ℕ) (z : ℂ) (φ : Fin d → ℝ) :
    ‖dysonExpWeight m z φ‖ ≤ Real.exp (d * ‖z‖) := by
  rw [dysonExpWeight, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (g := fun _ ↦ Real.exp ‖z‖)
    fun n _ ↦ by
      rw [norm_mul, show -Complex.I * (m : ℂ) * (φ n : ℂ) = (-((m : ℝ) * φ n) : ℝ) * Complex.I
          by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, show Complex.I * (φ n : ℂ) = (φ n : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]).trans_eq (by simp [Finset.prod_const,
          ← Real.exp_nat_mul])

/-- Integrability of the complex circular Dyson--Selberg exponential integrand on $[0, 2\pi]^d$
for all $d, m \in \mathbb{N}$, $z \in \mathbb{C}$, and $\mathrm{Re}(\tilde{\beta}) > 0$. -/
theorem integrableOn_dysonCircular_exp_beta
    (d m : ℕ) (z : ℂ) {βtilde : ℂ} (hβ : 0 < βtilde.re) :
    IntegrableOn
      (fun φ : Fin d → ℝ ↦
        (∏ n : Fin d, ∏ k ∈ Finset.Ioi n,
          ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ βtilde) *
          (∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
            Complex.exp (-Complex.I * (m : ℂ) * (φ n : ℂ))) /
          ((2 * Real.pi : ℂ) ^ d))
      (Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi))) := by
  let B : ℝ := (2 : ℝ) ^ (((d * (d - 1) / 2 : ℕ) : ℝ) * βtilde.re) * Real.exp (d * ‖z‖) /
    ‖(2 * Real.pi : ℂ) ^ d‖
  have hmeas : AEStronglyMeasurable (fun φ : Fin d → ℝ ↦ dysonSinFactor βtilde φ *
        dysonExpWeight m z φ / ((2 * Real.pi : ℂ) ^ d))
      (volume.restrict (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi))) :=
    (((measurable_dysonSinFactor βtilde).mul (measurable_dysonExpWeight m z)).div_const _
      ).aestronglyMeasurable
  have hfin : volume (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by
      rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin hmeas B
    (ae_restrict_of_ae (Filter.Eventually.of_forall fun φ ↦ ?_))
  change ‖dysonSinFactor βtilde φ * dysonExpWeight m z φ / ((2 * Real.pi : ℂ) ^ d)‖ ≤ B
  rw [norm_div, norm_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul (norm_dysonSinFactor_le hβ φ)
    (norm_dysonExpWeight_le m z φ) (norm_nonneg _) (by positivity)) (norm_nonneg _)

/-! ### Translation invariance on the torus and `z`-reduction -/

private lemma integral_zeroTwoPiProbMeasure_add (g : ℝ → ℂ)
    (hg : Function.Periodic g (2 * Real.pi)) (t : ℝ) :
    ∫ x, g (x + t) ∂zeroTwoPiProbMeasure = ∫ x, g x ∂zeroTwoPiProbMeasure := by
  rw [integral_zeroTwoPiProbMeasure, integral_zeroTwoPiProbMeasure]; congr 1
  rw [intervalIntegral.integral_comp_add_right g t, zero_add, add_comm (2 * Real.pi) t]
  simpa only [zero_add] using hg.intervalIntegral_add_eq t 0

private def realCons {n : ℕ} (x : ℝ) (w : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons x w

private lemma measurable_realCons {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : α → ℝ} {g : α → Fin n → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ realCons (f a) (g a)) :=
  Measurable.of_eval fun j ↦ by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simpa [realCons] using hf
    · simpa [realCons, Function.comp_def] using (measurable_pi_apply k).comp hg

private lemma piFinSuccAbove_zero_symm_eq_cons {n : ℕ} (x : ℝ) (w : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (x, w) = realCons x w := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0; ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · change (e (e.symm (x, w))).1 = x; simp [e]
  · change (e (e.symm (x, w))).2 k = w k; simp [e]

private lemma integral_torusMeasure_shift_all :
    ∀ {d : ℕ} (t : ℝ) (G : (Fin d → ℝ) → ℂ),
      Measurable G → (∃ C, ∀ φ, ‖G φ‖ ≤ C) →
      (∀ (j : Fin d) (φ : Fin d → ℝ),
        G (Function.update φ j (φ j + 2 * Real.pi)) = G φ) →
      ∫ φ, G (fun j ↦ φ j + t) ∂(torusMeasure d) = ∫ φ, G φ ∂(torusMeasure d)
  | 0, t, G, _, _, _ => by
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    have htriv : (fun j : Fin 0 ↦ φ j + t) = φ := funext fun j ↦ Fin.elim0 j
    simp only [htriv]
  | n + 1, t, G, hG_meas, ⟨C, hC⟩, hG_per => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ zeroTwoPiProbMeasure) 0
    have hpi_prod : ∀ H : (Fin (n + 1) → ℝ) → ℂ, ∫ φ, H φ ∂(torusMeasure (n + 1)) =
        ∫ p : ℝ × (Fin n → ℝ), H (realCons p.1 p.2)
          ∂(zeroTwoPiProbMeasure.prod (torusMeasure n)) := fun H ↦ by
      change ∫ φ, H φ ∂(Measure.pi fun _ : Fin (n + 1) ↦ zeroTwoPiProbMeasure) =
        ∫ p : ℝ × (Fin n → ℝ), H (realCons p.1 p.2)
          ∂(zeroTwoPiProbMeasure.prod (Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure))
      rw [← hmp.integral_comp']; refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
      have heφ : φ = realCons (e φ).1 (e φ).2 :=
        (e.symm_apply_apply φ).symm.trans (piFinSuccAbove_zero_symm_eq_cons (e φ).1 (e φ).2)
      change H φ = H (realCons (e φ).1 (e φ).2); rw [← heφ]
    have hshift_cons : ∀ (x : ℝ) (w : Fin n → ℝ),
        (fun j : Fin (n + 1) ↦ realCons x w j + t) = realCons (x + t) (fun k ↦ w k + t) :=
      fun _ _ ↦ funext fun j ↦ by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨_, rfl⟩ <;> simp [realCons]
    have hms : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ fun k ↦ p.2 k + t) :=
      Measurable.of_eval fun k ↦ ((measurable_pi_apply k).comp measurable_snd).add measurable_const
    have hint : ∀ {f : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ}, Measurable f →
        Integrable (fun p ↦ G (f p)) (zeroTwoPiProbMeasure.prod (torusMeasure n)) :=
      fun hf ↦ Integrable.of_bound (hG_meas.comp hf).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun _ ↦ hC _)
    have hint1 := hint (measurable_realCons (measurable_fst.add_const t) hms)
    have hint2 := hint (measurable_realCons measurable_fst hms)
    have hint0 := hint (measurable_realCons measurable_fst measurable_snd)
    have hM : ∫ p : ℝ × (Fin n → ℝ), G (realCons (p.1 + t) (fun k ↦ p.2 k + t))
          ∂(zeroTwoPiProbMeasure.prod (torusMeasure n)) =
        ∫ p : ℝ × (Fin n → ℝ), G (realCons p.1 (fun k ↦ p.2 k + t))
          ∂(zeroTwoPiProbMeasure.prod (torusMeasure n)) := by
      rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_); dsimp only
      refine integral_zeroTwoPiProbMeasure_add (fun x ↦ G (realCons x fun k ↦ w k + t))
        (fun x ↦ ?_) t
      have hupd : realCons (x + 2 * Real.pi) (fun k ↦ w k + t) =
          Function.update (realCons x (fun k ↦ w k + t)) 0
            (realCons x (fun k ↦ w k + t) 0 + 2 * Real.pi) := by
        ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨_, rfl⟩ <;> simp [realCons]
      dsimp only; rw [hupd, hG_per 0]
    rw [hpi_prod (fun φ ↦ G (fun j ↦ φ j + t)), hpi_prod G]
    simp_rw [hshift_cons]; rw [hM, integral_prod _ hint2, integral_prod _ hint0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    refine integral_torusMeasure_shift_all t (fun w : Fin n → ℝ ↦ G (realCons x w))
      (hG_meas.comp (measurable_realCons measurable_const measurable_id)) ⟨C, fun _ ↦ hC _⟩
      fun k w ↦ ?_
    have hupd : realCons x (Function.update w k (w k + 2 * Real.pi)) =
        Function.update (realCons x w) k.succ (realCons x w k.succ + 2 * Real.pi) := by
      ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
      · simp [realCons, (Fin.succ_ne_zero k).symm]
      · by_cases hlk : l = k
        · subst hlk; simp [realCons]
        · simp [realCons, Function.update_of_ne hlk, Fin.succ_inj.ne.mpr hlk]
    rw [hupd, hG_per k.succ]

private lemma dysonSinFactor_update_two_pi {d : ℕ} (βtilde : ℂ) (j : Fin d) (φ : Fin d → ℝ) :
    dysonSinFactor βtilde (Function.update φ j (φ j + 2 * Real.pi)) =
      dysonSinFactor βtilde φ := by
  simp only [dysonSinFactor]
  refine Finset.prod_congr rfl fun n _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_; congr 2
  by_cases hnj : n = j <;> by_cases hkj : k = j
  · subst hnj; subst hkj; simp
  · subst hnj; rw [Function.update_self, Function.update_of_ne hkj,
      show (φ n + 2 * Real.pi - φ k) / 2 = (φ n - φ k) / 2 + Real.pi by ring,
      Real.sin_add_pi, abs_neg]
  · subst hkj; rw [Function.update_of_ne hnj, Function.update_self,
      show (φ n - (φ k + 2 * Real.pi)) / 2 = (φ n - φ k) / 2 - Real.pi by ring,
      Real.sin_sub_pi, abs_neg]
  · rw [Function.update_of_ne hnj, Function.update_of_ne hkj]

private lemma dysonCircular_exp_z_reduction (d m : ℕ) (z : ℂ) {βtilde : ℂ} (hβ : 0 < βtilde.re) :
    ∫ φ, dysonSinFactor βtilde φ * dysonExpWeight m z φ ∂(torusMeasure d) =
      z ^ (m * d) * ∫ φ, dysonSinFactor βtilde φ * dysonExpWeight m 1 φ ∂(torusMeasure d) := by
  let S : (Fin d → ℝ) → ℂ := fun φ ↦ ∑ n : Fin d, Complex.exp (Complex.I * (φ n : ℂ))
  let Em : (Fin d → ℝ) → ℂ := fun φ ↦ ∏ n : Fin d, Complex.exp (-Complex.I * (m : ℂ) * (φ n : ℂ))
  let F : ℕ → (Fin d → ℝ) → ℂ := fun k φ ↦ dysonSinFactor βtilde φ * (S φ) ^ k * Em φ
  let term : ℂ → ℕ → (Fin d → ℝ) → ℂ := fun w k φ ↦ (w ^ k / (k.factorial : ℂ)) * F k φ
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun n _ ↦ Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply n)))
  have hEm_meas : Measurable Em :=
    Finset.measurable_prod _ fun n _ ↦ Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply n)))
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k ↦
    ((measurable_dysonSinFactor βtilde).mul (hS_meas.pow_const k)).mul hEm_meas
  have hS_norm : ∀ φ : Fin d → ℝ, ‖S φ‖ ≤ d := fun φ ↦
    (norm_sum_le _ _).trans_eq (by simp [show ∀ n : Fin d, ‖Complex.exp (Complex.I * (φ n : ℂ))‖ = 1
      from fun n ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]])
  have hEm_norm : ∀ φ : Fin d → ℝ, ‖Em φ‖ = 1 := fun φ ↦ by
    rw [norm_prod]; exact Finset.prod_eq_one fun n _ ↦ by
      rw [show -Complex.I * (m : ℂ) * (φ n : ℂ) = (-((m : ℝ) * φ n) : ℝ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let CV : ℝ := (2 : ℝ) ^ (((d * (d - 1) / 2 : ℕ) : ℝ) * βtilde.re)
  have hF_norm : ∀ k : ℕ, ∀ φ : Fin d → ℝ, ‖F k φ‖ ≤ CV * (d : ℝ) ^ k := fun k φ ↦ by
    dsimp only [F]; rw [norm_mul, norm_mul, hEm_norm, mul_one, norm_pow]
    exact mul_le_mul (norm_dysonSinFactor_le hβ φ) (pow_le_pow_left₀ (norm_nonneg _) (hS_norm φ) k)
      (pow_nonneg (norm_nonneg _) k) (by positivity)
  have hsum_pt : ∀ (w : ℂ) (φ : Fin d → ℝ),
      dysonSinFactor βtilde φ * dysonExpWeight m w φ = ∑' k : ℕ, term w k φ := fun w φ ↦ by
    have hprod : dysonExpWeight m w φ = Complex.exp (w * S φ) * Em φ := by
      simp only [dysonExpWeight, Finset.prod_mul_distrib, Em, ← Complex.exp_sum, S, Finset.mul_sum]
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (w * S φ)).tsum_eq
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    rw [hprod, ← hexp, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_; dsimp only [term, F]; rw [mul_pow, mul_div_right_comm]; ring
  have htsum_int : ∀ w : ℂ, ∫ φ, dysonSinFactor βtilde φ * dysonExpWeight m w φ ∂(torusMeasure d) =
      ∑' k : ℕ, (w ^ k / (k.factorial : ℂ)) * ∫ φ, F k φ ∂(torusMeasure d) := fun w ↦ by
    have hterm_le : ∀ k : ℕ, ∫⁻ φ, ‖term w k φ‖ₑ ∂(torusMeasure d) ≤
        ENNReal.ofReal (CV * ((‖w‖ * (d : ℝ)) ^ k / (k.factorial : ℝ))) := fun k ↦ by
      refine (lintegral_mono fun φ ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _)]; refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [term]; rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      calc (‖w‖ ^ k / (k.factorial : ℝ)) * ‖F k φ‖
          ≤ (‖w‖ ^ k / (k.factorial : ℝ)) * (CV * (d : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (hF_norm k φ) (by positivity)
        _ = CV * ((‖w‖ * (d : ℝ)) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
    have hnorm_sum : ∑' k : ℕ, ∫⁻ φ, ‖term w k φ‖ₑ ∂(torusMeasure d) ≠ ⊤ :=
      (lt_of_le_of_lt (tsum_le_tsum hterm_le)
        (((Real.summable_pow_div_factorial (‖w‖ * (d : ℝ))).mul_left CV).tsum_ofReal_lt_top)).ne
    simp_rw [hsum_pt w]
    rw [MeasureTheory.integral_tsum
      (fun k ↦ ((hF_meas k).const_mul _).aestronglyMeasurable) hnorm_sum]
    exact tsum_congr fun k ↦ integral_const_mul _ _
  have hvan : ∀ k : ℕ, k ≠ m * d → ∫ φ, F k φ ∂(torusMeasure d) = 0 := fun k hk ↦ by
    let t : ℝ := Real.pi / ((k : ℝ) - ((m * d : ℕ) : ℝ))
    have hden : ((k : ℝ) - ((m * d : ℕ) : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk)
    have hF_per : ∀ (j : Fin d) (φ : Fin d → ℝ),
        F k (Function.update φ j (φ j + 2 * Real.pi)) = F k φ := fun j φ ↦ by
      dsimp only [F]; rw [dysonSinFactor_update_two_pi]; congr 1
      · congr 2; dsimp only [S]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hnj : n = j
        · subst hnj; rw [Function.update_self, Complex.ofReal_add, mul_add, Complex.exp_add,
            show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_two_pi_mul_I, mul_one]
        · rw [Function.update_of_ne hnj]
      · dsimp only [Em]; refine Finset.prod_congr rfl fun n _ ↦ ?_
        by_cases hnj : n = j
        · subst hnj; rw [Function.update_self, Complex.ofReal_add, mul_add, Complex.exp_add,
            show -Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
              ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
        · rw [Function.update_of_ne hnj]
    have hshift := integral_torusMeasure_shift_all t (F k) (hF_meas k)
      ⟨CV * (d : ℝ) ^ k, hF_norm k⟩ hF_per
    have hneg : ∀ φ : Fin d → ℝ, F k (fun j ↦ φ j + t) = -F k φ := fun φ ↦ by
      dsimp only [F]
      have hV : dysonSinFactor βtilde (fun j ↦ φ j + t) = dysonSinFactor βtilde φ := by
        simp only [dysonSinFactor]
        exact Finset.prod_congr rfl fun n _ ↦ Finset.prod_congr rfl fun l _ ↦ by congr 2; ring
      have hS : (S (fun j ↦ φ j + t)) ^ k =
          Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * (S φ) ^ k := by
        have hS1 : S (fun j ↦ φ j + t) = Complex.exp (Complex.I * (t : ℂ)) * S φ := by
          simp only [S, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring
        rw [hS1, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
      have hE : Em (fun j ↦ φ j + t) =
          Complex.exp (-Complex.I * (m : ℂ) * (d : ℂ) * (t : ℂ)) * Em φ := by
        simp only [Em, show ∀ n : Fin d, Complex.exp (-Complex.I * (m : ℂ) * ((φ n + t : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * (φ n : ℂ)) from fun n ↦ by
            rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Complex.exp_nat_mul]; congr 2; ring
      have hpi_neg : Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (m : ℂ) * (d : ℂ) * (t : ℂ)) = -1 := by
        rw [← Complex.exp_add, show Complex.I * (k : ℂ) * (t : ℂ) +
            -Complex.I * (m : ℂ) * (d : ℂ) * (t : ℂ) =
            (((k : ℂ) - (m : ℂ) * (d : ℂ)) * (t : ℂ)) * Complex.I by ring]
        have htR : ((k : ℝ) - ((m * d : ℕ) : ℝ)) * t = Real.pi := mul_div_cancel₀ Real.pi hden
        have htC : ((k : ℂ) - (m : ℂ) * (d : ℂ)) * (t : ℂ) = (Real.pi : ℂ) := by
          simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
            Nat.cast_mul] using congr_arg Complex.ofReal htR
        rw [htC, Complex.exp_pi_mul_I]
      rw [hV, hS, hE, show dysonSinFactor βtilde φ *
          (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * S φ ^ k) *
          (Complex.exp (-Complex.I * (m : ℂ) * (d : ℂ) * (t : ℂ)) * Em φ) =
          (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * (m : ℂ) * (d : ℂ) * (t : ℂ))) * F k φ by
            dsimp only [F]; ring, hpi_neg, neg_one_mul]
    have hI_neg : ∫ φ, F k φ ∂(torusMeasure d) = -∫ φ, F k φ ∂(torusMeasure d) :=
      (hshift.symm.trans (integral_congr_ae (Filter.Eventually.of_forall hneg))).trans
        (integral_neg _)
    exact (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hI_neg :
      (2 : ℂ) * ∫ φ, F k φ ∂(torusMeasure d) = 0)).resolve_left two_ne_zero
  rw [htsum_int z, htsum_int 1, tsum_eq_single (m * d) (fun k hk ↦ by simp [hvan k hk]),
    tsum_eq_single (m * d) (fun k hk ↦ by simp [hvan k hk])]
  simp only [one_pow, one_div]; ring

/-! ### Even integers `βtilde = 2 * r` via Laguerre--Selberg polynomial continuation -/

private lemma integral_exp_exp_I_mul_exp_neg_int (k : ℤ) :
    ∫ t, Complex.exp (Complex.exp (Complex.I * (t : ℂ))) *
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) ∂zeroTwoPiProbMeasure =
      if 0 ≤ k then (k.toNat.factorial : ℂ)⁻¹ else 0 := by
  let term : ℕ → ℝ → ℂ := fun j t ↦
    (j.factorial : ℂ)⁻¹ * Complex.exp (Complex.I * (((j : ℤ) - k : ℤ) : ℂ) * (t : ℂ))
  have hsum_pt : ∀ t : ℝ, Complex.exp (Complex.exp (Complex.I * (t : ℂ))) *
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) = ∑' j : ℕ, term j t := fun t ↦ by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (Complex.exp (Complex.I * (t : ℂ)))).tsum_eq
    rw [← Complex.exp_eq_exp_ℂ] at hexp; rw [← hexp, ← tsum_mul_right]
    refine tsum_congr fun j ↦ ?_; dsimp only [term]
    rw [div_eq_mul_inv, mul_comm (Complex.exp (Complex.I * (t : ℂ)) ^ j), mul_assoc,
      ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 2; push_cast; ring
  have hmeas : ∀ j : ℕ, AEStronglyMeasurable (term j) zeroTwoPiProbMeasure := fun j ↦
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hterm_le : ∀ j : ℕ, ∫⁻ t, ‖term j t‖ₑ ∂zeroTwoPiProbMeasure ≤
      ENNReal.ofReal ((1 : ℝ) ^ j / (j.factorial : ℝ)) := fun j ↦ by
    refine (lintegral_mono fun t ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _)]; refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [term]; rw [norm_mul, norm_inv, Complex.norm_natCast,
      show Complex.I * (((j : ℤ) - k : ℤ) : ℂ) * (t : ℂ) =
        ((((j : ℤ) - k : ℤ) : ℝ) * t : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, one_pow, one_div]
  have hnorm_sum : ∑' j : ℕ, ∫⁻ t, ‖term j t‖ₑ ∂zeroTwoPiProbMeasure ≠ ⊤ :=
    (lt_of_le_of_lt (tsum_le_tsum hterm_le)
      (Real.summable_pow_div_factorial 1).tsum_ofReal_lt_top).ne
  simp_rw [hsum_pt]; rw [MeasureTheory.integral_tsum hmeas hnorm_sum]
  simp_rw [show ∀ j : ℕ, ∫ t, term j t ∂zeroTwoPiProbMeasure =
      (j.factorial : ℂ)⁻¹ * if (j : ℤ) - k = 0 then 1 else 0 from fun j ↦ by
    dsimp only [term]; rw [integral_const_mul, integral_exp_I_mul_zeroTwoPi ((j : ℤ) - k)]]
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]; rw [tsum_eq_single k.toNat]
    · simp [Int.toNat_of_nonneg hk]
    · intro j hj; simp [show (j : ℤ) - k ≠ 0 from fun h ↦ hj (by omega)]
  · simp only [hk, ↓reduceIte, show ∀ j : ℕ, (j : ℤ) - k ≠ 0 from fun j ↦ by omega,
      ↓reduceIte, mul_zero, tsum_zero]

private lemma integral_torusMeasure_prod_exp_exp_neg {d : ℕ} (c : Fin d → ℤ) :
    ∫ φ, (∏ n : Fin d, Complex.exp (Complex.exp (Complex.I * (φ n : ℂ))) *
        Complex.exp (-Complex.I * (c n : ℂ) * (φ n : ℂ))) ∂(torusMeasure d) =
      ∏ n : Fin d, if 0 ≤ c n then ((c n).toNat.factorial : ℂ)⁻¹ else 0 := by
  dsimp only [torusMeasure]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ ℝ)
    (fun n t ↦ Complex.exp (Complex.exp (Complex.I * (t : ℂ))) *
      Complex.exp (-Complex.I * (c n : ℂ) * (t : ℂ)))]
  exact Finset.prod_congr rfl fun n _ ↦ integral_exp_exp_I_mul_exp_neg_int (c n)

private def vandermondeEvenPoly (d r : ℕ) : MvPolynomial (Fin d) ℂ :=
  (∏ n : Fin d, ∏ k ∈ Finset.Ioi n, (MvPolynomial.X n - MvPolynomial.X k)) ^ (2 * r)

private def IsHomogDeg {d : ℕ} (deg : ℕ) (p : MvPolynomial (Fin d) ℂ) : Prop :=
  ∀ μ ∈ p.support, ∑ n : Fin d, μ n = deg

private lemma isHomogDeg_sub {d k : ℕ} {p q : MvPolynomial (Fin d) ℂ}
    (hp : IsHomogDeg k p) (hq : IsHomogDeg k q) : IsHomogDeg k (p - q) := fun μ hμ ↦
  (em (μ ∈ p.support)).elim (hp μ) fun h1 ↦ (em (μ ∈ q.support)).elim (hq μ) fun h2 ↦
    absurd (by simp [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2])
      (MvPolynomial.mem_support_iff.mp hμ)

private lemma isHomogDeg_mul {d k₁ k₂ : ℕ} {p q : MvPolynomial (Fin d) ℂ}
    (hp : IsHomogDeg k₁ p) (hq : IsHomogDeg k₂ q) : IsHomogDeg (k₁ + k₂) (p * q) := fun μ hμ ↦ by
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hμ)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, hp μ₁ hμ₁, hq μ₂ hμ₂]

private lemma isHomogDeg_one_zero {d : ℕ} : IsHomogDeg 0 (1 : MvPolynomial (Fin d) ℂ) :=
  fun μ hμ ↦ by rw [MvPolynomial.support_one] at hμ; obtain rfl := Finset.mem_singleton.mp hμ; simp

private lemma isHomogDeg_pow {d k : ℕ} {p : MvPolynomial (Fin d) ℂ} (hp : IsHomogDeg k p) :
    ∀ m : ℕ, IsHomogDeg (m * k) (p ^ m)
  | 0 => by simpa using isHomogDeg_one_zero
  | m + 1 => by rw [pow_succ, Nat.succ_mul]; exact isHomogDeg_mul (isHomogDeg_pow hp m) hp

private lemma isHomogDeg_X {d : ℕ} (n : Fin d) :
    IsHomogDeg 1 (MvPolynomial.X n : MvPolynomial (Fin d) ℂ) := fun μ hμ ↦ by
  rw [MvPolynomial.support_X] at hμ; obtain rfl := Finset.mem_singleton.mp hμ; simp

private lemma isHomogDeg_prod {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → ℕ)
    (p : ι → MvPolynomial (Fin d) ℂ) (hp : ∀ i ∈ s, IsHomogDeg (f i) (p i)) :
    IsHomogDeg (∑ i ∈ s, f i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogDeg_one_zero
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact isHomogDeg_mul (hp i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))

private lemma sum_support_vandermondeEvenPoly (d r : ℕ) {μ : Fin d →₀ ℕ}
    (hμ : μ ∈ (vandermondeEvenPoly d r).support) : ∑ n : Fin d, μ n = r * (d * (d - 1)) := by
  have h := (isHomogDeg_pow (isHomogDeg_prod (Finset.univ : Finset (Fin d))
    (fun n ↦ ∑ _ ∈ Finset.Ioi n, 1) _ fun n _ ↦ isHomogDeg_prod (Finset.Ioi n)
      (fun _ ↦ 1) _ fun k _ ↦ isHomogDeg_sub (isHomogDeg_X (d := d) n)
      (isHomogDeg_X (d := d) k)) (2 * r)) μ hμ
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  change ∑ n : Fin d, μ n = 2 * r * ∑ n : Fin d, (Finset.Ioi n).card at h
  rw [h, show 2 * r * ∑ n : Fin d, (Finset.Ioi n).card =
    r * (2 * ∑ n : Fin d, (Finset.Ioi n).card) by ring, two_mul_card_Ioi_sum d]

private lemma integral_Ioi_exp_neg_mul_pow (N : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * ((t : ℂ) ^ (N : ℂ)) = (N.factorial : ℂ) := by
  have hreal : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ N = (N.factorial : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial N, Real.Gamma_eq_integral (by positivity)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun t : ℝ ↦ ((Real.exp (-t) * t ^ N : ℝ) : ℂ)) fun t _ ↦ by
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.cpow_natCast,
      Complex.ofReal_pow]]
  have hof := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun t : ℝ ↦ Real.exp (-t) * t ^ N)
  simp only [Complex.coe_algebraMap] at hof
  rw [hof, hreal, Complex.ofReal_natCast]

private lemma integral_posOrthant_prod_exp_neg_mul_pow (d : ℕ) (e : Fin d → ℕ) :
    ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi (0 : ℝ)),
        ∏ n : Fin d, Complex.exp (-(x n : ℂ)) * ((x n : ℂ) ^ (e n : ℂ)) =
      ∏ n : Fin d, ((e n).factorial : ℂ) := by
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi
      (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) (fun _ : Fin d ↦ Set.Ioi (0 : ℝ)),
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ ℝ)
      (fun n t ↦ Complex.exp (-(t : ℂ)) * ((t : ℂ) ^ (e n : ℂ)))]
  exact Finset.prod_congr rfl fun n _ ↦ integral_Ioi_exp_neg_mul_pow (e n)

private lemma factorial_add_div_factorial_eq_prod_range (k μn : ℕ) :
    ((k + μn).factorial : ℂ) / (k.factorial : ℂ) =
      ∏ j ∈ Finset.range μn, ((k : ℂ) + (1 + (j : ℂ))) := by
  induction μn with
  | zero => simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  | succ μn ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc, ih,
      Finset.prod_range_succ, mul_comm]; push_cast; ring

private lemma prod_range_eval_neg_succ (M K : ℕ) :
    (∏ j ∈ Finset.range K, (-((M + 1 : ℕ) : ℂ) + (1 + (j : ℂ)))) =
      if K ≤ M then (-1 : ℂ) ^ K * (M.factorial : ℂ) * (((M - K).factorial : ℂ))⁻¹
      else 0 := by
  by_cases hKM : K ≤ M
  · simp only [hKM, ↓reduceIte]
    have hfac : ∀ j ∈ Finset.range K,
        (-((M + 1 : ℕ) : ℂ) + (1 + (j : ℂ))) = (-1 : ℂ) * ((M : ℂ) - (j : ℂ)) :=
      fun j _ ↦ by push_cast; ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hprod_mul : ((M - K).factorial : ℂ) * ∏ j ∈ Finset.range K, ((M : ℂ) - (j : ℂ)) =
        (M.factorial : ℂ) := by
      clear hfac; induction K with
      | zero => simp
      | succ K ih =>
        have hK : K ≤ M := Nat.le_of_succ_le hKM
        have hnat : (M - K).factorial = (M - K) * (M - (K + 1)).factorial := by
          rw [show M - K = (M - (K + 1)) + 1 by omega, Nat.factorial_succ]
        have hcast : ((M - (K + 1)).factorial : ℂ) * ((M : ℂ) - (K : ℂ)) =
            ((M - K).factorial : ℂ) := by
          have hc := congr_arg (Nat.cast (R := ℂ)) hnat
          rw [Nat.cast_mul, Nat.cast_sub hK] at hc; rw [hc, mul_comm]
        rw [Finset.prod_range_succ, ← mul_assoc, mul_right_comm _ _ ((M : ℂ) - (K : ℂ)),
          hcast, ih hK]
    have hne : ((M - K).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - K))
    rw [← hprod_mul]; field_simp [hne]
  · simp only [hKM, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_ge hKM)) ?_; push_cast; ring

private lemma laguerreSelberg_even_beta_poly_eq (d m r : ℕ) (hr : 1 ≤ r) :
    let M : ℕ := m + r * (d - 1)
    ∑ μ ∈ (vandermondeEvenPoly d r).support, (vandermondeEvenPoly d r).coeff μ *
          ∏ n : Fin d, (if μ n ≤ M then ((M - μ n).factorial : ℂ)⁻¹ else 0) =
      (-1 : ℂ) ^ (r * (d * (d - 1) / 2)) * ∏ n ∈ Finset.Icc (1 : ℕ) d,
        ((n * r).factorial : ℂ) / ((r.factorial : ℂ) * ((m + (d - n) * r).factorial : ℂ)) := by
  intro M
  let P : Polynomial ℂ := ∑ μ ∈ (vandermondeEvenPoly d r).support,
    Polynomial.C ((vandermondeEvenPoly d r).coeff μ) *
      ∏ n : Fin d, ∏ j ∈ Finset.range (μ n), (Polynomial.X + Polynomial.C (1 + (j : ℂ)))
  let Q : Polynomial ℂ := ∏ n ∈ Finset.Icc (1 : ℕ) d,
    Polynomial.C (((n * r).factorial : ℂ) / (r.factorial : ℂ)) *
      ∏ j ∈ Finset.range ((n - 1) * r), (Polynomial.X + Polynomial.C (1 + (j : ℂ)))
  have hPQ_nat : ∀ k : ℕ, Polynomial.eval (k : ℂ) P = Polynomial.eval (k : ℂ) Q := fun k ↦ by
    have hLS := laguerreSelberg_beta_integral d one_pos
      (show (0 : ℝ) < (((2 * r : ℕ) : ℂ)).re by
        rw [Complex.natCast_re]; exact Nat.cast_pos.mpr (by omega))
      (show (-1 : ℝ) < ((k : ℂ)).re by
        rw [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k])
    simp only [Complex.ofReal_one] at hLS
    have hL_eval : (∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi (0 : ℝ)),
          (∏ n : Fin d, ∏ j ∈ Finset.Ioi n, ((|x n - x j| : ℝ) : ℂ) ^ ((2 * r : ℕ) : ℂ)) *
            ∏ n : Fin d, Complex.exp (-(1 : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ (k : ℂ))) =
        (k.factorial : ℂ) ^ d * Polynomial.eval (k : ℂ) P := by
      have hcongr : ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi (0 : ℝ)),
            (∏ n : Fin d, ∏ j ∈ Finset.Ioi n, ((|x n - x j| : ℝ) : ℂ) ^ ((2 * r : ℕ) : ℂ)) *
              ∏ n : Fin d, Complex.exp (-(1 : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ (k : ℂ)) =
          ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi (0 : ℝ)),
            ∑ μ ∈ (vandermondeEvenPoly d r).support, (vandermondeEvenPoly d r).coeff μ *
              ∏ n : Fin d, Complex.exp (-(x n : ℂ)) * ((x n : ℂ) ^ ((k + μ n : ℕ) : ℂ)) := by
        refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun x hx ↦ ?_
        have hxpos : ∀ n : Fin d, 0 < x n := fun n ↦ hx n (Set.mem_univ n)
        have hV_eval : (∏ n : Fin d, ∏ j ∈ Finset.Ioi n,
              ((|x n - x j| : ℝ) : ℂ) ^ ((2 * r : ℕ) : ℂ)) =
            MvPolynomial.eval (fun n ↦ (x n : ℂ)) (vandermondeEvenPoly d r) := by
          simp_rw [show ∀ n j : Fin d, ((|x n - x j| : ℝ) : ℂ) ^ ((2 * r : ℕ) : ℂ) =
              ((x n : ℂ) - (x j : ℂ)) ^ (2 * r) from fun n j ↦ by
              rw [Complex.cpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
                ← Complex.ofReal_pow, pow_mul, pow_mul, sq_abs],
            vandermondeEvenPoly, map_pow, map_prod, map_sub, MvPolynomial.eval_X, Finset.prod_pow]
        rw [hV_eval]; conv_lhs => lhs; rw [MvPolynomial.as_sum (vandermondeEvenPoly d r)]
        simp only [map_sum, MvPolynomial.eval_monomial, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun n _ ↦ ?_
        rw [neg_mul, one_mul, Nat.cast_add,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hxpos n).ne'),
          Complex.cpow_natCast, Complex.cpow_natCast]; ring
      have hint_term : ∀ μ ∈ (vandermondeEvenPoly d r).support,
          IntegrableOn (fun x : Fin d → ℝ ↦ (vandermondeEvenPoly d r).coeff μ *
            ∏ n : Fin d, Complex.exp (-(x n : ℂ)) * ((x n : ℂ) ^ ((k + μ n : ℕ) : ℂ)))
            (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioi (0 : ℝ)) := fun μ _ ↦ by
        refine Integrable.const_mul ?_ _
        rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi
          (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) (fun _ : Fin d ↦ Set.Ioi (0 : ℝ))]
        exact Integrable.fintype_prod
          (f := fun (n : Fin d) (t : ℝ) ↦
            Complex.exp (-(t : ℂ)) * ((t : ℂ) ^ ((k + μ n : ℕ) : ℂ)))
          fun n ↦ by
            have h1d : Integrable (fun t : ℝ ↦ Real.exp (-1 * t) * t ^ ((k + μ n : ℕ) : ℝ))
                ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
              (integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((k + μ n : ℕ) : ℝ))
                (by linarith [Nat.cast_nonneg (α := ℝ) (k + μ n)]) zero_lt_one one_pos).congr_fun
                (fun t _ ↦ by dsimp only; rw [Real.rpow_one, mul_comm]) measurableSet_Ioi
            refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp h1d)
              (fun t ht ↦ ?_) measurableSet_Ioi
            simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp,
              Complex.ofReal_neg, neg_mul, one_mul, Complex.ofReal_cpow (le_of_lt ht),
              Complex.ofReal_natCast]
      rw [hcongr, integral_finsetSum _ hint_term]
      simp_rw [integral_const_mul, integral_posOrthant_prod_exp_neg_mul_pow]
      dsimp only [P]; rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_X]
      rw [mul_left_comm, show (k.factorial : ℂ) ^ d = ∏ _ : Fin d, (k.factorial : ℂ) by
          simp [Finset.prod_const], ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [← factorial_add_div_factorial_eq_prod_range k (μ n),
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    have hR_eval : (∏ n ∈ Finset.Icc (1 : ℕ) d, Complex.Gamma (1 +
      (n : ℂ) * ((2 * r : ℕ) : ℂ) / 2) *
          Complex.Gamma ((k : ℂ) + 1 + ((n : ℂ) - 1) * ((2 * r : ℕ) : ℂ) / 2) /
          ((1 : ℂ) ^ ((k : ℂ) + 1 + ((2 * r : ℕ) : ℂ) * ((d : ℂ) - 1) / 2) *
            Complex.Gamma (1 + ((2 * r : ℕ) : ℂ) / 2))) =
        (k.factorial : ℂ) ^ d * Polynomial.eval (k : ℂ) Q := by
      simp only [Complex.one_cpow, one_mul, Nat.cast_mul, Nat.cast_ofNat]; dsimp only [Q]
      rw [show (k.factorial : ℂ) ^ d = ∏ _ ∈ Finset.Icc (1 : ℕ) d, (k.factorial : ℂ) by
          simp [Finset.prod_const, Nat.card_Icc], Polynomial.eval_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_X]
      rw [show (1 : ℂ) + (n : ℂ) * (2 * (r : ℂ)) / 2 = ((n * r : ℕ) : ℂ) + 1 by push_cast; ring,
        show (1 : ℂ) + (2 * (r : ℂ)) / 2 = (r : ℂ) + 1 by ring,
        show (k : ℂ) + 1 + ((n : ℂ) - 1) * (2 * (r : ℂ)) / 2 = ((k + (n - 1) * r : ℕ) : ℂ) + 1 by
          rw [← Nat.cast_one, ← Nat.cast_sub hn1, Nat.cast_add, Nat.cast_mul]; push_cast; ring,
        Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
        Complex.Gamma_nat_eq_factorial, ← factorial_add_div_factorial_eq_prod_range k ((n - 1) * r)]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]
    rw [hL_eval, hR_eval] at hLS
    exact mul_left_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))) hLS
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q
    ((Set.infinite_range_of_injective Nat.cast_injective).mono (Set.range_subset_iff.mpr hPQ_nat))
  have hEval := congr_arg (Polynomial.eval (-((M + 1 : ℕ) : ℂ))) hPQ
  have hP_eval : Polynomial.eval (-((M + 1 : ℕ) : ℂ)) P = (M.factorial : ℂ) ^ d *
      ∑ μ ∈ (vandermondeEvenPoly d r).support, (vandermondeEvenPoly d r).coeff μ *
        ∏ n : Fin d, (if μ n ≤ M then ((M - μ n).factorial : ℂ)⁻¹ else 0) := by
    dsimp only [P]; rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    simp_rw [prod_range_eval_neg_succ M]; rw [mul_left_comm]; congr 1
    by_cases hall : ∀ n : Fin d, μ n ≤ M
    · have hprod_split : (∏ n : Fin d, (M.factorial : ℂ) *
            (if μ n ≤ M then ((M - μ n).factorial : ℂ)⁻¹ else 0)) =
          (∏ n : Fin d, (-1 : ℂ) ^ μ n) * ∏ n : Fin d, (if μ n ≤ M then
            (-1 : ℂ) ^ μ n * (M.factorial : ℂ) * ((M - μ n).factorial : ℂ)⁻¹ else 0) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun n _ ↦ ?_
        simp only [hall n, ↓reduceIte]
        have hsq : (-1 : ℂ) ^ μ n * (-1 : ℂ) ^ μ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [mul_assoc ((-1 : ℂ) ^ μ n), ← mul_assoc ((-1 : ℂ) ^ μ n), hsq, one_mul]
      have hneg_one : (∏ n : Fin d, (-1 : ℂ) ^ μ n) = 1 := by
        rw [Finset.prod_pow_eq_pow_sum, sum_support_vandermondeEvenPoly d r hμ,
          ← two_mul_card_Ioi_sum d, show r * (2 * ∑ n : Fin d, (Finset.Ioi n).card) =
            2 * (r * ∑ n : Fin d, (Finset.Ioi n).card) by ring, pow_mul]; norm_num
      symm; rw [show (M.factorial : ℂ) ^ d = ∏ _ : Fin d, (M.factorial : ℂ) by
        simp [Finset.prod_const], ← Finset.prod_mul_distrib, hprod_split, hneg_one, one_mul]
    · push Not at hall; obtain ⟨n₀, hn₀⟩ := hall; have hnot : ¬ μ n₀ ≤ M := not_le.mpr hn₀
      rw [Finset.prod_eq_zero (Finset.mem_univ n₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hnot),
        Finset.prod_eq_zero (Finset.mem_univ n₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hnot),
        mul_zero]
  have hQ_eval : Polynomial.eval (-((M + 1 : ℕ) : ℂ)) Q = (M.factorial : ℂ) ^ d *
      ((-1 : ℂ) ^ (r * (d * (d - 1) / 2)) * ∏ n ∈ Finset.Icc (1 : ℕ) d,
        ((n * r).factorial : ℂ) / ((r.factorial : ℂ) * ((m + (d - n) * r).factorial : ℂ))) := by
    dsimp only [Q]; simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X]
    have hfac : ∀ n ∈ Finset.Icc (1 : ℕ) d, (((n * r).factorial : ℂ) / (r.factorial : ℂ)) *
          (∏ j ∈ Finset.range ((n - 1) * r), (-((M + 1 : ℕ) : ℂ) + (1 + (j : ℂ)))) =
        (M.factorial : ℂ) * ((-1 : ℂ) ^ ((n - 1) * r) * (((n * r).factorial : ℂ) /
          ((r.factorial : ℂ) * ((m + (d - n) * r).factorial : ℂ)))) := fun n hn ↦ by
      have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hle1 : (n - 1) * r ≤ r * (d - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left r (Nat.sub_le_sub_right (Finset.mem_Icc.mp hn).2 1)
      have hKM : (n - 1) * r ≤ M := hle1.trans (Nat.le_add_left _ _)
      have hsub : M - (n - 1) * r = m + (d - n) * r := by
        rw [show M = m + r * (d - 1) from rfl, Nat.add_sub_assoc hle1, mul_comm r (d - 1),
          ← Nat.mul_sub_right_distrib]; congr 2; omega
      rw [prod_range_eval_neg_succ M ((n - 1) * r)]; simp only [hKM, ↓reduceIte]; rw [hsub]; ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul,
      sum_Icc_sub_one d, mul_comm (d * (d - 1) / 2) r]
  rw [hP_eval, hQ_eval] at hEval
  exact mul_left_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))) hEval

private lemma sin_half_sub_pow_two_mul (r : ℕ) (a b : ℝ) :
    ((2 * |Real.sin ((a - b) / 2)| : ℝ) : ℂ) ^ ((2 * r : ℕ) : ℂ) =
      (-1 : ℂ) ^ r * Complex.exp (-Complex.I * (r : ℂ) * ((a : ℂ) + (b : ℂ))) *
        (Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))) ^ (2 * r) := by
  have hcos : Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ))) +
      Complex.exp (-Complex.I * ((a : ℂ) - (b : ℂ))) = 2 * ((Real.cos (a - b) : ℝ) : ℂ) := by
    rw [show Complex.I * ((a : ℂ) - (b : ℂ)) = ((a - b : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * ((a : ℂ) - (b : ℂ)) = ((-(a - b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hbase : (Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))) ^ 2 *
      Complex.exp (-Complex.I * ((a : ℂ) + (b : ℂ))) =
      -(((2 * |Real.sin ((a - b) / 2)|) ^ 2 : ℝ) : ℂ) := by
    have h1 : Complex.exp (Complex.I * (a : ℂ)) ^ 2 * Complex.exp (-Complex.I * ((a : ℂ) +
        (b : ℂ))) = Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ))) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (Complex.I * (b : ℂ)) ^ 2 * Complex.exp (-Complex.I * ((a : ℂ) +
        (b : ℂ))) = Complex.exp (-Complex.I * ((a : ℂ) - (b : ℂ))) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    have h3 : Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (Complex.I * (b : ℂ)) *
        Complex.exp (-Complex.I * ((a : ℂ) + (b : ℂ))) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add, show Complex.I * (a : ℂ) + Complex.I * (b : ℂ) +
        -Complex.I * ((a : ℂ) + (b : ℂ)) = 0 by ring, Complex.exp_zero]
    have hsplit : (Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))) ^ 2 *
        Complex.exp (-Complex.I * ((a : ℂ) + (b : ℂ))) =
        Complex.exp (Complex.I * (a : ℂ)) ^ 2 * Complex.exp (-Complex.I * ((a : ℂ) + (b : ℂ))) +
          Complex.exp (Complex.I * (b : ℂ)) ^ 2 * Complex.exp (-Complex.I * ((a : ℂ) + (b : ℂ))) -
          2 * (Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (Complex.I * (b : ℂ)) *
            Complex.exp (-Complex.I * ((a : ℂ) + (b : ℂ)))) := by ring
    rw [hsplit, h1, h2, h3, mul_one, hcos]
    simpa using congr_arg Complex.ofReal (show 2 * Real.cos (a - b) - 2 =
      -(2 * |Real.sin ((a - b) / 2)|) ^ 2 by
      rw [show a - b = 2 * ((a - b) / 2) by ring, Real.cos_two_mul, Real.cos_sq',
        mul_pow, sq_abs]; ring)
  have hrpow := congr_arg (fun z : ℂ ↦ (-1 : ℂ) ^ r * z ^ r) hbase
  rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, Complex.ofReal_pow,
    show -(((2 * |Real.sin ((a - b) / 2)| : ℝ) : ℂ) ^ 2) =
      (-1 : ℂ) * (((2 * |Real.sin ((a - b) / 2)| : ℝ) : ℂ) ^ 2) by ring,
    mul_pow, ← mul_assoc ((-1 : ℂ) ^ r) ((-1 : ℂ) ^ r),
    show (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 by rw [← pow_add, ← two_mul, pow_mul]; norm_num,
    one_mul, ← pow_mul] at hrpow
  rw [Complex.cpow_natCast, ← hrpow, show (r : ℕ) * (-Complex.I * ((a : ℂ) + (b : ℂ))) =
    -Complex.I * (r : ℂ) * ((a : ℂ) + (b : ℂ)) by ring]; ring

private lemma prod_Ioi_mul_eq_prod_pow {d : ℕ} {M : Type*} [CommMonoid M] (f : Fin d → M) :
    (∏ n : Fin d, ∏ k ∈ Finset.Ioi n, (f n * f k)) = ∏ n : Fin d, f n ^ (d - 1) := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hswap : (∏ n : Fin d, ∏ k ∈ Finset.Ioi n, f k) =
      ∏ k : Fin d, ∏ _ ∈ Finset.Iio k, f k := Finset.prod_comm' fun _ _ ↦ by simp
  rw [hswap]; simp_rw [Finset.prod_const, Fin.card_Ioi, Fin.card_Iio, ← Finset.prod_mul_distrib,
    ← pow_add]
  refine Finset.prod_congr rfl fun n _ ↦ ?_; have hn : n.val < d := n.isLt; congr 1; omega

private lemma dysonCircular_exp_even_nat (d m r : ℕ) (hr : 1 ≤ r) :
    ∫ φ, dysonSinFactor ((2 * r : ℕ) : ℂ) φ * dysonExpWeight m 1 φ ∂(torusMeasure d) =
      ∏ n ∈ Finset.Icc (1 : ℕ) d, Complex.Gamma (1 + (n : ℂ) * ((2 * r : ℕ) : ℂ) / 2) /
        (Complex.Gamma (1 + ((2 * r : ℕ) : ℂ) / 2) *
          Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * ((2 * r : ℕ) : ℂ) / 2)) := by
  let M : ℕ := m + r * (d - 1)
  have hpt : ∀ φ : Fin d → ℝ, dysonSinFactor ((2 * r : ℕ) : ℂ) φ * dysonExpWeight m 1 φ =
      (-1 : ℂ) ^ (r * (d * (d - 1) / 2)) * ∑ μ ∈ (vandermondeEvenPoly d r).support,
        (vandermondeEvenPoly d r).coeff μ * ∏ n : Fin d,
          Complex.exp (Complex.exp (Complex.I * (φ n : ℂ))) *
            Complex.exp (-Complex.I * (((M : ℤ) - (μ n : ℤ) : ℤ) : ℂ) * (φ n : ℂ)) := fun φ ↦ by
    have hV1 : dysonSinFactor ((2 * r : ℕ) : ℂ) φ = (-1 : ℂ) ^ (r * (d * (d - 1) / 2)) *
        (∏ n : Fin d, Complex.exp (-Complex.I * ((r * (d - 1) : ℕ) : ℂ) * (φ n : ℂ))) *
        MvPolynomial.eval (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))
          (vandermondeEvenPoly d r) := by
      simp only [dysonSinFactor, sin_half_sub_pow_two_mul r]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
        card_Ioi_sum_eq d]
      rw [← pow_mul]
      have hexp_prod : (∏ n : Fin d, ∏ k ∈ Finset.Ioi n,
            Complex.exp (-Complex.I * (r : ℂ) * ((φ n : ℂ) + (φ k : ℂ)))) =
          ∏ n : Fin d, Complex.exp (-Complex.I * ((r * (d - 1) : ℕ) : ℂ) * (φ n : ℂ)) := by
        simp_rw [show ∀ n k : Fin d, Complex.exp (-Complex.I * (r : ℂ) * ((φ n : ℂ) + (φ k : ℂ))) =
            Complex.exp (-Complex.I * (r : ℂ) * (φ n : ℂ)) *
              Complex.exp (-Complex.I * (r : ℂ) * (φ k : ℂ)) from fun n k ↦ by
            rw [← Complex.exp_add]; congr 1; ring, prod_Ioi_mul_eq_prod_pow]
        exact Finset.prod_congr rfl fun n _ ↦ by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hpoly : (∏ n : Fin d, ∏ k ∈ Finset.Ioi n, (Complex.exp (Complex.I * (φ n : ℂ)) -
            Complex.exp (Complex.I * (φ k : ℂ))) ^ (2 * r)) =
          MvPolynomial.eval (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))
            (vandermondeEvenPoly d r) := by
        rw [vandermondeEvenPoly, map_pow, map_prod]
        simp_rw [map_prod, map_sub, MvPolynomial.eval_X, Finset.prod_pow]
      rw [hexp_prod, hpoly]
    have hV_sum : MvPolynomial.eval (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))
          (vandermondeEvenPoly d r) = ∑ μ ∈ (vandermondeEvenPoly d r).support,
          (vandermondeEvenPoly d r).coeff μ *
            ∏ n : Fin d, Complex.exp (Complex.I * (μ n : ℂ) * (φ n : ℂ)) := by
      conv_lhs => rw [MvPolynomial.as_sum (vandermondeEvenPoly d r)]
      simp only [map_sum, MvPolynomial.eval_monomial]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      congr 1; rw [Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      exact Finset.prod_congr rfl fun n _ ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hV1, hV_sum, mul_assoc ((-1 : ℂ) ^ (r * (d * (d - 1) / 2)) *
        ∏ n : Fin d, Complex.exp (-Complex.I * ((r * (d - 1) : ℕ) : ℂ) * (φ n : ℂ))),
      Finset.sum_mul, mul_assoc ((-1 : ℂ) ^ (r * (d * (d - 1) / 2))), Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [mul_assoc ((vandermondeEvenPoly d r).coeff μ),
      mul_left_comm _ ((vandermondeEvenPoly d r).coeff μ)]
    congr 1; simp only [dysonExpWeight, one_mul]; simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [mul_left_comm _ (Complex.exp (Complex.exp (Complex.I * (φ n : ℂ)))),
      mul_left_comm _ (Complex.exp (Complex.exp (Complex.I * (φ n : ℂ)))),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2; dsimp only [M]; push_cast; ring
  have hint_term : ∀ μ ∈ (vandermondeEvenPoly d r).support, Integrable (fun φ : Fin d → ℝ ↦
      (vandermondeEvenPoly d r).coeff μ * ∏ n : Fin d,
        Complex.exp (Complex.exp (Complex.I * (φ n : ℂ))) *
          Complex.exp (-Complex.I * (((M : ℤ) - (μ n : ℤ) : ℤ) : ℂ) * (φ n : ℂ)))
      (torusMeasure d) := fun μ _ ↦
    Integrable.const_mul (Integrable.of_bound (Finset.measurable_prod _ fun n _ ↦ by
      have hφ : Measurable (fun φ : Fin d → ℝ ↦ (φ n : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_pi_apply n)
      exact (Complex.continuous_exp.measurable.comp
        (Complex.continuous_exp.measurable.comp (measurable_const.mul hφ))).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul hφ))).aestronglyMeasurable
      (Real.exp d) (Filter.Eventually.of_forall fun φ ↦ by
        rw [norm_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (g := fun _ ↦ Real.exp 1)
          fun n _ ↦ by
            rw [norm_mul, show -Complex.I * (((M : ℤ) - (μ n : ℤ) : ℤ) : ℂ) * (φ n : ℂ) =
                (-((((M : ℤ) - (μ n : ℤ) : ℤ) : ℝ) * φ n) : ℝ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
            exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq
              (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]))).trans_eq
          (by simp [Finset.prod_const, ← Real.exp_nat_mul]))) _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_finsetSum _ hint_term]
  simp_rw [integral_const_mul, integral_torusMeasure_prod_exp_exp_neg]
  simp_rw [show ∀ (μ : Fin d →₀ ℕ) (n : Fin d), (if 0 ≤ (M : ℤ) - (μ n : ℤ) then
      (((M : ℤ) - (μ n : ℤ)).toNat.factorial : ℂ)⁻¹ else 0) =
      if μ n ≤ M then ((M - μ n).factorial : ℂ)⁻¹ else 0 from fun μ n ↦ by
    split_ifs <;> first | rfl | omega | (congr 3; omega)]
  rw [laguerreSelberg_even_beta_poly_eq d m r hr, ← mul_assoc,
    show (-1 : ℂ) ^ (r * (d * (d - 1) / 2)) * (-1 : ℂ) ^ (r * (d * (d - 1) / 2)) = 1 by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num, one_mul]
  have hGamma : ∀ n ∈ Finset.Icc (1 : ℕ) d,
      Complex.Gamma (1 + (n : ℂ) * ((2 * r : ℕ) : ℂ) / 2) /
          (Complex.Gamma (1 + ((2 * r : ℕ) : ℂ) / 2) *
            Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * ((2 * r : ℕ) : ℂ) / 2)) =
        ((n * r).factorial : ℂ) /
          ((r.factorial : ℂ) * ((m + (n - 1) * r).factorial : ℂ)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [show 1 + (n : ℂ) * ((2 * r : ℕ) : ℂ) / 2 = ((n * r : ℕ) : ℂ) + 1 by push_cast; ring,
      show 1 + ((2 * r : ℕ) : ℂ) / 2 = (r : ℂ) + 1 by push_cast; ring,
      show (m : ℂ) + 1 + ((n : ℂ) - 1) * ((2 * r : ℕ) : ℂ) / 2 =
        ((m + (n - 1) * r : ℕ) : ℂ) + 1 by
        rw [← Nat.cast_one, ← Nat.cast_sub hn1, Nat.cast_add, Nat.cast_mul]; push_cast; ring,
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial]
  rw [Finset.prod_congr rfl hGamma]; simp_rw [div_eq_mul_inv, mul_inv, Finset.prod_mul_distrib]
  congr 2; symm
  refine Finset.prod_nbij (fun n ↦ d + 1 - n)
    (fun n hn ↦ Finset.mem_Icc.mpr
      ⟨by have ⟨_, _⟩ := Finset.mem_Icc.mp hn; omega,
       by have ⟨_, _⟩ := Finset.mem_Icc.mp hn; omega⟩)
    (fun a ha b hb hab ↦ by
      have ⟨_, _⟩ := Finset.mem_Icc.mp ha; have ⟨_, _⟩ := Finset.mem_Icc.mp hb
      dsimp at hab; omega)
    (fun k hk ↦ ⟨d + 1 - k, Finset.mem_Icc.mpr
      ⟨by have ⟨_, _⟩ := Finset.mem_Icc.mp hk; omega,
       by have ⟨_, _⟩ := Finset.mem_Icc.mp hk; omega⟩,
      by have ⟨_, _⟩ := Finset.mem_Icc.mp hk; dsimp; omega⟩)
    (fun n hn ↦ by have ⟨_, _⟩ := Finset.mem_Icc.mp hn; rw [show d - (d + 1 - n) = n - 1 by omega])

/-! ### Analytic continuation to `Re(βtilde) > 0` via Stirling and Carlson's theorem -/

private def dysonLeft (d m : ℕ) (w : ℂ) : ℂ :=
  ∫ φ, dysonSinFactor (2 * w) φ * dysonExpWeight m 1 φ ∂(torusMeasure d)

private def dysonRight (d m : ℕ) (w : ℂ) : ℂ :=
  ∏ n ∈ Finset.Icc (1 : ℕ) d,
    Complex.Gamma (1 + (n : ℂ) * w) /
      (Complex.Gamma (1 + w) * Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * w))

private lemma ae_sin_half_sub_ne_zero (d : ℕ) :
    ∀ᵐ φ ∂(torusMeasure d), ∀ n : Fin d, ∀ k ∈ Finset.Ioi n, Real.sin ((φ n - φ k) / 2) ≠ 0 := by
  suffices hpair : ∀ p : Fin d × Fin d, p.1 ≠ p.2 →
      ∀ᵐ φ ∂(torusMeasure d), Real.sin ((φ p.1 - φ p.2) / 2) ≠ 0 by
    have hall : ∀ᵐ φ ∂(torusMeasure d), ∀ p : Fin d × Fin d,
        p.1 ≠ p.2 → Real.sin ((φ p.1 - φ p.2) / 2) ≠ 0 := ae_all_iff.mpr fun p ↦ by
      by_cases hp : p.1 = p.2
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hp h
      · filter_upwards [hpair p hp] with φ hφ _; exact hφ
    filter_upwards [hall] with φ hφ n k hk; exact hφ (n, k) (Finset.mem_Ioi.mp hk).ne
  rcases d with _ | d'
  · intro p _; exact Fin.elim0 p.1
  · intro ⟨n, k⟩ hnk
    rcases Fin.eq_self_or_eq_succAbove n k with rfl | ⟨j, rfl⟩
    · exact absurd rfl hnk
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) n
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (d' + 1) ↦ zeroTwoPiProbMeasure) n
      let S : Set (Fin (d' + 1) → ℝ) := {φ | Real.sin ((φ n - φ (n.succAbove j)) / 2) = 0}
      have hS : MeasurableSet S := (isClosed_eq (Real.continuous_sin.comp
        (((continuous_apply n).sub (continuous_apply (n.succAbove j))).div_const 2))
        continuous_const).measurableSet
      simp only [ae_iff, not_not]; change (Measure.pi fun _ ↦ zeroTwoPiProbMeasure) S = 0
      rw [← hmp.symm.measure_preimage hS.nullMeasurableSet,
        Measure.prod_apply_symm (hS.preimage e.symm.measurable)]
      have hslice : ∀ w : Fin d' → ℝ,
          zeroTwoPiProbMeasure ((fun x ↦ (x, w)) ⁻¹' (e.symm ⁻¹' S)) = 0 := fun w ↦ by
        refine measure_mono_null (fun x hx ↦ ?_) ((Set.countable_range
          (fun z : ℤ ↦ w j + 2 * (z : ℝ) * Real.pi)).measure_zero zeroTwoPiProbMeasure)
        have hx' : Real.sin ((e.symm (x, w) n - e.symm (x, w) (n.succAbove j)) / 2) = 0 := hx
        obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp (show Real.sin ((x - w j) / 2) = 0 from by
          simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hx')
        exact ⟨z, by linarith⟩
      simp_rw [hslice, lintegral_zero]

private lemma rpow_mul_abs_log_le {u x δ M : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2)
    (hδ : 0 < δ) (hx1 : δ ≤ x) (hx2 : x ≤ M) :
    u ^ (2 * x) * |Real.log u| ≤ max δ⁻¹ (2 ^ (2 * M) * Real.log 2) := by
  by_cases hu1 : u ≤ 1
  · have hlog : |Real.log u| ≤ δ⁻¹ * (u⁻¹) ^ δ := by
      rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1), ← Real.log_inv,
        show Real.log u⁻¹ = δ⁻¹ * (δ * Real.log u⁻¹) by field_simp [hδ.ne'],
        ← Real.log_rpow (inv_pos.mpr hu0)]
      exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans
        (sub_le_self _ zero_le_one)) (inv_nonneg.mpr hδ.le)
    calc u ^ (2 * x) * |Real.log u|
        ≤ u ^ (2 * δ) * (δ⁻¹ * (u⁻¹) ^ δ) := mul_le_mul
          (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)) hlog (abs_nonneg _)
            (by positivity)
      _ = δ⁻¹ * u ^ δ := by rw [Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le, mul_left_comm,
          ← Real.rpow_add hu0, show 2 * δ + -δ = δ by ring]
      _ ≤ δ⁻¹ * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hu0.le hu1 hδ.le)
          (inv_nonneg.mpr hδ.le)
      _ ≤ max δ⁻¹ (2 ^ (2 * M) * Real.log 2) := by rw [mul_one]; exact le_max_left _ _
  · push Not at hu1
    exact (mul_le_mul ((Real.rpow_le_rpow hu0.le hu2 (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))
      ((abs_of_nonneg (Real.log_nonneg hu1.le)).trans_le (Real.log_le_log hu0 hu2))
      (abs_nonneg _) (by positivity)).trans (le_max_right _ _)

private lemma dysonLeft_differentiableOn (d m : ℕ) :
    DifferentiableOn ℂ (dysonLeft d m) {w : ℂ | 0 < w.re} := by
  intro w₀ hw₀; change 0 < w₀.re at hw₀; refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨δ, hδ_eq, hδ⟩ : ∃ δ : ℝ, δ = w₀.re / 2 ∧ 0 < δ := ⟨w₀.re / 2, rfl, half_pos hw₀⟩
  obtain ⟨M, hM_eq⟩ : ∃ M : ℝ, M = w₀.re + δ := ⟨w₀.re + δ, rfl⟩
  let F : ℂ → (Fin d → ℝ) → ℂ := fun w φ ↦ dysonSinFactor (2 * w) φ * dysonExpWeight m 1 φ
  let L : (Fin d → ℝ) → ℂ := fun φ ↦
    ∑ n : Fin d, ∑ k ∈ Finset.Ioi n, (Real.log (2 * |Real.sin ((φ n - φ k) / 2)|) : ℂ)
  let F' : ℂ → (Fin d → ℝ) → ℂ :=
    fun w φ ↦ (2 * L φ) * Complex.exp (2 * w * L φ) * dysonExpWeight m 1 φ
  have hL_meas : Measurable L := Finset.measurable_sum _ fun n _ ↦ Finset.measurable_sum _
    fun k _ ↦ Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp
      (measurable_const.mul (continuous_abs.measurable.comp (Real.continuous_sin.measurable.comp
        (((measurable_pi_apply n).sub (measurable_pi_apply k)).div_const 2)))))
  let B : ℝ := max δ⁻¹ (2 ^ (2 * M) * Real.log 2)
  let C : ℝ := 2 * (d * d : ℕ) * (B * (2 ^ (2 * M)) ^ (d + d * d)) * Real.exp d
  have hF_meas : ∀ᶠ x in 𝓝 w₀, AEStronglyMeasurable (F x) (torusMeasure d) :=
    Filter.Eventually.of_forall fun x ↦
      ((measurable_dysonSinFactor (2 * x)).mul (measurable_dysonExpWeight m 1)).aestronglyMeasurable
  have hF_int : Integrable (F w₀) (torusMeasure d) := Integrable.of_bound
    ((measurable_dysonSinFactor (2 * w₀)).mul (measurable_dysonExpWeight m 1)).aestronglyMeasurable
    ((2 : ℝ) ^ (((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * w₀).re) * Real.exp (d * ‖(1 : ℂ)‖))
    (Filter.Eventually.of_forall fun φ ↦ by
      rw [norm_mul]; exact mul_le_mul (norm_dysonSinFactor_le (by simpa using hw₀) φ)
        (norm_dysonExpWeight_le m 1 φ) (norm_nonneg _) (by positivity))
  have hF'_meas : AEStronglyMeasurable (F' w₀) (torusMeasure d) :=
    (((measurable_const.mul hL_meas).mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul hL_meas))).mul (measurable_dysonExpWeight m 1)).aestronglyMeasurable
  have h_diff : ∀ᵐ φ ∂(torusMeasure d), ∀ x ∈ Metric.ball w₀ δ,
      HasDerivAt (fun w ↦ F w φ) (F' x φ) x := by
    filter_upwards [ae_sin_half_sub_ne_zero d] with φ hφ x _
    have hFeq : (fun w ↦ F w φ) =
        fun w ↦ Complex.exp (2 * w * L φ) * dysonExpWeight m 1 φ := by
      ext w; dsimp only [F, dysonSinFactor, L]; simp_rw [Finset.mul_sum, Complex.exp_sum]
      congr 1; refine Finset.prod_congr rfl fun n _ ↦ Finset.prod_congr rfl fun k hk ↦ ?_
      have hu0 : 0 < 2 * |Real.sin ((φ n - φ k) / 2)| := mul_pos two_pos (abs_pos.mpr (hφ n k hk))
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne'),
        ← Complex.ofReal_log hu0.le]; congr 1; ring
    have hd : HasDerivAt (fun w ↦ Complex.exp (2 * w * L φ) * dysonExpWeight m 1 φ)
        (F' x φ) x := by
      have hd1 : HasDerivAt (fun w ↦ 2 * w * L φ) (2 * L φ) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).mul_const (L φ)
      convert (hd1.cexp.mul_const (dysonExpWeight m 1 φ)) using 1; dsimp only [F']; ring
    exact hFeq ▸ hd
  have h_bound : ∀ᵐ φ ∂(torusMeasure d), ∀ x ∈ Metric.ball w₀ δ, ‖F' x φ‖ ≤ C := by
    filter_upwards [ae_sin_half_sub_ne_zero d] with φ hφ x hx
    have hx_dist : |x.re - w₀.re| < δ := by
      rw [Metric.mem_ball, Complex.dist_eq] at hx; rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm (x - w₀)).trans_lt hx
    have hx1 : δ ≤ x.re := by linarith [(abs_lt.mp hx_dist).1, hδ_eq]
    have hx2 : x.re ≤ M := by linarith [(abs_lt.mp hx_dist).2, hM_eq]
    have h2M : (1 : ℝ) ≤ 2 ^ (2 * M) := Real.one_le_rpow one_le_two (by linarith)
    let a : Fin d → Fin d → ℝ := fun n k ↦ (2 * |Real.sin ((φ n - φ k) / 2)|) ^ (2 * x.re)
    have hexp_norm : ‖Complex.exp (2 * x * L φ)‖ = ∏ n : Fin d, ∏ k ∈ Finset.Ioi n, a n k := by
      rw [Complex.norm_exp, show (2 * x * L φ).re = ∑ n : Fin d, ∑ k ∈ Finset.Ioi n,
          Real.log (2 * |Real.sin ((φ n - φ k) / 2)|) * (2 * x.re) by
          dsimp only [L]; simp only [Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero]; ring]
      simp_rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun n _ ↦ Finset.prod_congr rfl fun k hk ↦
        (Real.rpow_def_of_pos (mul_pos two_pos (abs_pos.mpr (hφ n k hk))) (2 * x.re)).symm
    have hfac_le : ∀ n : Fin d, ∀ k ∈ Finset.Ioi n, a n k ≤ 2 ^ (2 * M) := fun n k _ ↦
      (Real.rpow_le_rpow (by positivity) (by linarith [Real.abs_sin_le_one ((φ n - φ k) / 2)])
        (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    have hsub_le : ∀ (s : Finset (Fin d)) (g : Fin d → ℝ),
        (∀ k ∈ s, 0 ≤ g k ∧ g k ≤ 2 ^ (2 * M)) → ∏ k ∈ s, g k ≤ ((2 : ℝ) ^ (2 * M)) ^ d :=
      fun s g hg ↦ (Finset.prod_le_prod₀ (fun k hk ↦ (hg k hk).1) fun k hk ↦ (hg k hk).2).trans
        (by rw [Finset.prod_const]
            exact pow_le_pow_right₀ h2M ((Finset.card_le_univ s).trans_eq (by simp)))
    let l : Fin d → Fin d → ℝ := fun n k ↦ |Real.log (2 * |Real.sin ((φ n - φ k) / 2)|)|
    have hterm_le : ∀ n₀ : Fin d, ∀ k₀ ∈ Finset.Ioi n₀,
        ‖Complex.exp (2 * x * L φ)‖ * l n₀ k₀ ≤ B * (2 ^ (2 * M)) ^ (d + d * d) :=
      fun n₀ k₀ hk₀ ↦ by
        rw [hexp_norm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n₀),
          ← Finset.mul_prod_erase (Finset.Ioi n₀) _ hk₀]
        have hhead : a n₀ k₀ * l n₀ k₀ ≤ B := rpow_mul_abs_log_le
          (mul_pos two_pos (abs_pos.mpr (hφ n₀ k₀ hk₀)))
          (by linarith [Real.abs_sin_le_one ((φ n₀ - φ k₀) / 2)]) hδ hx1 hx2
        have htail1 : (∏ k ∈ (Finset.Ioi n₀).erase k₀, a n₀ k) ≤ ((2 : ℝ) ^ (2 * M)) ^ d :=
          hsub_le _ _ fun k hk ↦ ⟨by positivity, hfac_le n₀ k (Finset.mem_of_mem_erase hk)⟩
        have htail2 : (∏ n ∈ Finset.univ.erase n₀, ∏ k ∈ Finset.Ioi n, a n k) ≤
            ((2 : ℝ) ^ (2 * M)) ^ (d * d) :=
          ((Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun n _ ↦
            hsub_le _ _ fun k hk ↦ ⟨by positivity, hfac_le n k hk⟩).trans_eq
            (Finset.prod_const _)).trans (by
              rw [← pow_mul]; exact pow_le_pow_right₀ h2M
                (Nat.mul_le_mul_left d
                  ((Finset.card_le_univ (Finset.univ.erase n₀)).trans_eq (Fintype.card_fin d))))
        have hmul := mul_le_mul hhead (mul_le_mul htail1 htail2
          (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
          (by positivity)) (by positivity) (by positivity)
        rw [← pow_add] at hmul; convert hmul using 1; ring
    have hL_norm : ‖L φ‖ * ‖Complex.exp (2 * x * L φ)‖ ≤
        (d * d : ℕ) * (B * (2 ^ (2 * M)) ^ (d + d * d)) := by
      have hL1 : ‖L φ‖ ≤ ∑ n : Fin d, ∑ k ∈ Finset.Ioi n, l n k := by
        dsimp only [L]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by simp [l]))
      calc ‖L φ‖ * ‖Complex.exp (2 * x * L φ)‖
          ≤ (∑ n : Fin d, ∑ k ∈ Finset.Ioi n, l n k) * ‖Complex.exp (2 * x * L φ)‖ :=
            mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)
        _ = ∑ n : Fin d, ∑ k ∈ Finset.Ioi n, ‖Complex.exp (2 * x * L φ)‖ * l n k := by
            simp_rw [Finset.sum_mul, mul_comm _ ‖Complex.exp (2 * x * L φ)‖]
        _ ≤ ∑ _ : Fin d, ∑ _ ∈ (Finset.univ : Finset (Fin d)), B * (2 ^ (2 * M)) ^ (d + d * d) :=
            Finset.sum_le_sum fun n _ ↦ (Finset.sum_le_sum fun k hk ↦ hterm_le n k hk).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ by positivity)
        _ = (d * d : ℕ) * (B * (2 ^ (2 * M)) ^ (d + d * d)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    dsimp only [F']; rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hE := norm_dysonExpWeight_le m 1 φ; rw [norm_one, mul_one] at hE
    calc 2 * ‖L φ‖ * ‖Complex.exp (2 * x * L φ)‖ * ‖dysonExpWeight m 1 φ‖
        = 2 * (‖L φ‖ * ‖Complex.exp (2 * x * L φ)‖) * ‖dysonExpWeight m 1 φ‖ := by ring
      _ ≤ 2 * ((d * d : ℕ) * (B * (2 ^ (2 * M)) ^ (d + d * d))) * Real.exp d :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL_norm two_pos.le) hE (norm_nonneg _)
            (by positivity)
      _ = C := by dsimp only [C]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hδ)
    hF_meas hF_int hF'_meas h_bound (integrable_const C) h_diff).2.differentiableAt

private lemma dysonRight_differentiableOn (d m : ℕ) :
    DifferentiableOn ℂ (dysonRight d m) {w : ℂ | 0 < w.re} := by
  intro w hw; change 0 < w.re at hw; refine DifferentiableAt.differentiableWithinAt ?_
  have hfac : ∀ n : ℕ, 1 ≤ n → DifferentiableAt ℂ (fun z : ℂ ↦
      Complex.Gamma (1 + (n : ℂ) * z) /
        (Complex.Gamma (1 + z) * Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * z))) w := by
    intro n hn; have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hre_pos : ∀ {z : ℂ}, 0 < z.re → ∀ k : ℕ, z ≠ -(k : ℂ) := fun hz k hk ↦ by
      have := congrArg Complex.re hk
      simp only [Complex.neg_re, Complex.natCast_re] at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 0 < (1 + (n : ℂ) * w).re := by simp; nlinarith
    have h2 : 0 < (1 + w).re := by simp; linarith
    have h3 : 0 < ((m : ℂ) + 1 + ((n : ℂ) - 1) * w).re := by
      simp; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact DifferentiableAt.div ((Complex.differentiableAt_Gamma _ (hre_pos h1)).comp w
        ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)))
      (((Complex.differentiableAt_Gamma _ (hre_pos h2)).comp w
        ((differentiableAt_const _).add differentiableAt_id)).mul
        ((Complex.differentiableAt_Gamma _ (hre_pos h3)).comp w
          ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))))
      (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h2) (Complex.Gamma_ne_zero_of_re_pos h3))
  suffices hs : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
      DifferentiableAt ℂ (fun z : ℂ ↦ ∏ n ∈ s, Complex.Gamma (1 + (n : ℂ) * z) /
        (Complex.Gamma (1 + z) * Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * z))) w from
    hs (Finset.Icc 1 d) fun n hn ↦ (Finset.mem_Icc.mp hn).1
  intro s hs; induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    have hfn : DifferentiableAt ℂ (fun z ↦ (Complex.Gamma (1 + (a : ℂ) * z) /
          (Complex.Gamma (1 + z) * Complex.Gamma ((m : ℂ) + 1 + ((a : ℂ) - 1) * z))) *
        ∏ n ∈ s, Complex.Gamma (1 + (n : ℂ) * z) /
          (Complex.Gamma (1 + z) * Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * z))) w :=
      (hfac a (hs a (Finset.mem_insert_self a s))).mul
        (ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn))
    simpa only [Finset.prod_insert ha] using hfn

private lemma nat_le_two_pow_pred : ∀ {d : ℕ}, 1 ≤ d → d ≤ 2 ^ (d - 1)
  | 0, hd => by omega
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := nat_le_two_pow_pred (d := k + 1) (by omega)
    calc k + 2 ≤ 2 * (k + 1) := by omega
      _ ≤ 2 * 2 ^ (k + 1 - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [Nat.add_sub_cancel, ← pow_succ']

private lemma im_mul_arg_eq_abs {z : ℂ} : z.im * z.arg = |z.im| * |z.arg| := by
  by_cases h : 0 ≤ z.im
  · rw [abs_of_nonneg h, abs_of_nonneg (Complex.arg_nonneg_iff.mpr h)]
  · rw [abs_of_neg (not_le.mp h), abs_of_neg (not_le.mp (mt Complex.arg_nonneg_iff.mp h))]; ring

private lemma sin_abs_arg_eq {z : ℂ} : Real.sin |z.arg| = |z.im| / ‖z‖ := by
  by_cases h : 0 ≤ z.im
  · rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr h), Complex.sin_arg, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp (mt Complex.arg_nonneg_iff.mp h)), Real.sin_neg, Complex.sin_arg,
      abs_of_neg (not_le.mp h), neg_div]

private lemma abs_arg_le_of_im_mul_re_le {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re) (hz₂ : 0 < z₂.re)
    (h : |z₁.im| * z₂.re ≤ |z₂.im| * z₁.re) : |z₁.arg| ≤ |z₂.arg| := by
  have ha₁ : |z₁.arg| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg z₁.arg, Real.pi_pos], Complex.abs_arg_le_pi_div_two_iff.mpr hz₁.le⟩
  have ha₂ : |z₂.arg| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg z₂.arg, Real.pi_pos], Complex.abs_arg_le_pi_div_two_iff.mpr hz₂.le⟩
  refine (Real.strictMonoOn_sin.le_iff_le ha₁ ha₂).mp ?_; rw [sin_abs_arg_eq, sin_abs_arg_eq]
  have hn₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr fun e ↦ by rw [e, Complex.zero_re] at hz₁; linarith
  have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr fun e ↦ by rw [e, Complex.zero_re] at hz₂; linarith
  rw [div_le_div_iff₀ hn₁ hn₂, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, sq_abs, sq_abs]
  have h2 := mul_self_le_mul_self (by positivity) h
  rw [← sq, ← sq, mul_pow, mul_pow, sq_abs, sq_abs] at h2; linarith

private def stirlingMain (s : ℂ) : ℝ :=
  (s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * Real.pi) / 2

private lemma log_norm_Gamma_sub_stirlingMain_le {s : ℂ} (hs : 1 ≤ s.re) :
    |Real.log ‖Complex.Gamma s‖ - stirlingMain s| ≤ 2 := by
  have harg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; linarith
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (by linarith [Real.pi_pos]) harg hs0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  exact hst.trans (div_le_self zero_le_two (hs.trans (Complex.re_le_norm s)))

private lemma stirling_term_bound {m n : ℕ} (hn : 2 ≤ n) {w : ℂ} (hw : 1 ≤ w.re) :
    Real.log ‖Complex.Gamma (1 + (n : ℂ) * w)‖ - Real.log ‖Complex.Gamma (1 + w)‖ -
        Real.log ‖Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * w)‖ ≤
      ((n : ℝ) * Real.log n - ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ))) * w.re +
        (1 / 2 * Real.log n + (m : ℝ) + 17 / 2) := by
  let s₁ : ℂ := 1 + (n : ℂ) * w
  let s₂ : ℂ := 1 + w
  let s₃ : ℂ := (m : ℂ) + 1 + ((n : ℂ) - 1) * w
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hsub_cast : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hs₁_re : s₁.re = 1 + (n : ℝ) * w.re := by simp [s₁]
  have hs₁_im : s₁.im = (n : ℝ) * w.im := by simp [s₁]
  have hs₂_re : s₂.re = 1 + w.re := by simp [s₂]
  have hs₂_im : s₂.im = w.im := by simp [s₂]
  have hs₃_re : s₃.re = (m : ℝ) + 1 + ((n - 1 : ℕ) : ℝ) * w.re := by simp [s₃, hsub_cast]
  have hs₃_im : s₃.im = ((n - 1 : ℕ) : ℝ) * w.im := by simp [s₃, hsub_cast]
  have hr1 : 1 ≤ s₁.re := by rw [hs₁_re]; nlinarith
  have hr2 : 1 ≤ s₂.re := by rw [hs₂_re]; linarith
  have hr3 : 1 ≤ s₃.re := by rw [hs₃_re]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hst1 := (abs_le.mp (log_norm_Gamma_sub_stirlingMain_le hr1)).2
  have hst2 := (abs_le.mp (log_norm_Gamma_sub_stirlingMain_le hr2)).1
  have hst3 := (abs_le.mp (log_norm_Gamma_sub_stirlingMain_le hr3)).1
  have him_le : -(s₁.im * s₁.arg) + s₂.im * s₂.arg + s₃.im * s₃.arg ≤ 0 := by
    rw [im_mul_arg_eq_abs, im_mul_arg_eq_abs, im_mul_arg_eq_abs]
    have h21 : |s₂.arg| ≤ |s₁.arg| := abs_arg_le_of_im_mul_re_le (by linarith) (by linarith) <| by
      rw [hs₂_im, hs₁_im, hs₁_re, hs₂_re, abs_mul,
        abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]; nlinarith [abs_nonneg w.im]
    have h31 : |s₃.arg| ≤ |s₁.arg| := abs_arg_le_of_im_mul_re_le (by linarith) (by linarith) <| by
      rw [hs₃_im, hs₁_im, hs₁_re, hs₃_re, abs_mul, abs_mul,
        abs_of_nonneg (a := ((n - 1 : ℕ) : ℝ)) (Nat.cast_nonneg (n - 1)),
        abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
      have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) * ((m : ℝ) + 1) := by
        have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
      nlinarith [hle_n, abs_nonneg w.im]
    have hsum_im : |s₂.im| + |s₃.im| = |s₁.im| := by
      rw [hs₂_im, hs₃_im, hs₁_im, abs_mul, abs_mul,
        abs_of_nonneg (a := ((n - 1 : ℕ) : ℝ)) (Nat.cast_nonneg (n - 1)),
        abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n), ← hsub_cast]; ring
    nlinarith [h21, h31, hsum_im, abs_nonneg s₂.im, abs_nonneg s₃.im, abs_nonneg s₁.arg]
  have hw_norm : 1 ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
  have hw_norm_pos : 0 < ‖w‖ := by linarith
  have hnw_pos : 0 < (n : ℝ) * ‖w‖ := by positivity
  have hnorm1 : Real.log ‖s₁‖ ≤ Real.log n + Real.log ‖w‖ + ((n : ℝ) * ‖w‖)⁻¹ := by
    have hsp : 0 < ‖s₁‖ := norm_pos_iff.mpr fun e ↦ by rw [e, Complex.zero_re] at hr1; linarith
    calc Real.log ‖s₁‖ ≤ Real.log (1 + (n : ℝ) * ‖w‖) :=
          Real.log_le_log hsp ((norm_add_le _ _).trans_eq (by simp))
      _ = Real.log n + Real.log ‖w‖ + Real.log (1 + ((n : ℝ) * ‖w‖)⁻¹) := by
          rw [← Real.log_mul (by positivity) hw_norm_pos.ne',
            ← Real.log_mul hnw_pos.ne' (by positivity)]; congr 1; field_simp [hnw_pos.ne']; ring
      _ ≤ Real.log n + Real.log ‖w‖ + ((n : ℝ) * ‖w‖)⁻¹ := by
          gcongr
          simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((n : ℝ) * ‖w‖)⁻¹)
  have hnorm2 : Real.log ‖w‖ ≤ Real.log ‖s₂‖ := Real.log_le_log hw_norm_pos (by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, hs₂_re, hs₂_im]
    nlinarith)
  have hnorm3 : Real.log ((n - 1 : ℕ) : ℝ) + Real.log ‖w‖ ≤ Real.log ‖s₃‖ := by
    rw [← Real.log_mul (by positivity) hw_norm_pos.ne']; refine Real.log_le_log (by positivity) ?_
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, hs₃_re, hs₃_im]
    have hdiff : ((m : ℝ) + 1 + ((n - 1 : ℕ) : ℝ) * w.re) *
          ((m : ℝ) + 1 + ((n - 1 : ℕ) : ℝ) * w.re) +
          ((n - 1 : ℕ) : ℝ) * w.im * (((n - 1 : ℕ) : ℝ) * w.im) -
          ((n - 1 : ℕ) : ℝ) ^ 2 * (w.re * w.re + w.im * w.im) =
        ((m : ℝ) + 1) ^ 2 + 2 * ((m : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) * w.re := by ring
    have hpos : 0 ≤ ((m : ℝ) + 1) ^ 2 + 2 * ((m : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) * w.re := by
      positivity
    linarith
  have h1 : (s₁.re - 1 / 2) * Real.log ‖s₁‖ ≤
      (s₁.re - 1 / 2) * (Real.log n + Real.log ‖w‖) + 3 / 2 := by
    have hcoeff1 : (s₁.re - 1 / 2) * ((n : ℝ) * ‖w‖)⁻¹ ≤ 3 / 2 := by
      rw [hs₁_re, mul_inv_le_iff₀ hnw_pos]; nlinarith [Complex.re_le_norm w]
    have hmul := mul_le_mul_of_nonneg_left hnorm1 (by linarith : 0 ≤ s₁.re - 1 / 2)
    rw [mul_add] at hmul; linarith
  have h2 : (s₂.re - 1 / 2) * Real.log ‖w‖ ≤ (s₂.re - 1 / 2) * Real.log ‖s₂‖ :=
    mul_le_mul_of_nonneg_left hnorm2 (by linarith)
  have h3 : (s₃.re - 1 / 2) * (Real.log ((n - 1 : ℕ) : ℝ) + Real.log ‖w‖) ≤
      (s₃.re - 1 / 2) * Real.log ‖s₃‖ := mul_le_mul_of_nonneg_left hnorm3 (by linarith)
  have hlog_pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hlog_w_drop : -(((m : ℝ) + 1 / 2) * Real.log ‖w‖) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (by positivity) (Real.log_nonneg hw_norm))
  have hlog_n1_drop : -(((m : ℝ) + 1 / 2) * Real.log ((n - 1 : ℕ) : ℝ)) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (by positivity) (Real.log_nonneg hn2))
  have hdiff_s : stirlingMain s₁ - stirlingMain s₂ - stirlingMain s₃ ≤
      ((n : ℝ) * Real.log n - ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ))) * w.re +
        (1 / 2 * Real.log n + (m : ℝ) + 5 / 2) := by
    dsimp only [stirlingMain]
    have hre_comb : -s₁.re + s₂.re + s₃.re = (m : ℝ) + 1 := by
      rw [hs₁_re, hs₂_re, hs₃_re, ← hsub_cast]; ring
    have hlog_comb : (s₁.re - 1 / 2) * (Real.log n + Real.log ‖w‖) -
        (s₂.re - 1 / 2) * Real.log ‖w‖ -
        (s₃.re - 1 / 2) * (Real.log ((n - 1 : ℕ) : ℝ) + Real.log ‖w‖) =
        ((n : ℝ) * Real.log n - ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ))) * w.re +
          1 / 2 * Real.log n - ((m : ℝ) + 1 / 2) * Real.log ‖w‖ -
          ((m : ℝ) + 1 / 2) * Real.log ((n - 1 : ℕ) : ℝ) := by
      rw [hs₁_re, hs₂_re, hs₃_re, ← hsub_cast]; ring
    linarith [him_le, h1, h2, h3, hlog_pi, hlog_w_drop, hlog_n1_drop, hre_comb, hlog_comb]
  linarith [hst1, hst2, hst3, hdiff_s]

private lemma sum_Icc_mul_log_sub (d : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) d,
        ((n : ℝ) * Real.log n - ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ))) =
      (d : ℝ) * Real.log d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos d), ih, Nat.add_sub_cancel]; ring

private lemma dysonLeft_eq_dysonRight_of_pos (d m : ℕ) (hd : 1 ≤ d)
    {w : ℂ} (hw : 0 < w.re) : dysonLeft d m w = dysonRight d m w := by
  let A : ℝ := ((d * (d - 1) : ℕ) : ℝ) * Real.log 2
  let f : ℂ → ℂ := fun z ↦ Complex.exp (-(A : ℂ) * z) * dysonLeft d m z
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-(A : ℂ) * z) * dysonRight d m z
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re} :=
    ((differentiable_const _).mul differentiable_id).cexp.differentiableOn.mul
      (dysonLeft_differentiableOn d m)
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} :=
    ((differentiable_const _).mul differentiable_id).cexp.differentiableOn.mul
      (dysonRight_differentiableOn d m)
  have hf_poly : ∃ (C : ℝ) (M : ℕ), ∀ z : ℂ, 1 ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖) ^ M := by
    refine ⟨Real.exp d, 0, fun z hz ↦ ?_⟩; simp only [pow_zero, mul_one]
    have hLHS_le : ‖dysonLeft d m z‖ ≤ Real.exp (A * z.re) * Real.exp d := by
      have hpt : ∀ φ : Fin d → ℝ,
          ‖dysonSinFactor (2 * z) φ * dysonExpWeight m 1 φ‖ ≤
            Real.exp (A * z.re) * Real.exp d := fun φ ↦ by
        rw [norm_mul]
        have hsin : ‖dysonSinFactor (2 * z) φ‖ ≤ Real.exp (A * z.re) := by
          refine (norm_dysonSinFactor_le (by simpa using (by linarith : 0 < z.re)) φ).trans ?_
          rw [Real.rpow_def_of_pos two_pos]; refine Real.exp_le_exp.mpr ?_
          have hle : ((d * (d - 1) / 2 : ℕ) : ℝ) * 2 ≤ ((d * (d - 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self (d * (d - 1)) 2
          have hre2 : (2 * z).re = 2 * z.re := by simp
          dsimp only [A]
          rw [hre2, show Real.log 2 * (((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * z.re)) =
            (((d * (d - 1) / 2 : ℕ) : ℝ) * 2) * (Real.log 2 * z.re) by ring,
            mul_assoc ((d * (d - 1) : ℕ) : ℝ)]
          exact mul_le_mul_of_nonneg_right hle
            (mul_nonneg (Real.log_nonneg one_le_two) (zero_le_one.trans hz))
        have hexp := norm_dysonExpWeight_le m 1 φ; rw [norm_one, mul_one] at hexp
        exact mul_le_mul hsin hexp (norm_nonneg _) (by positivity)
      calc ‖∫ φ, dysonSinFactor (2 * z) φ * dysonExpWeight m 1 φ ∂(torusMeasure d)‖
          ≤ ∫ φ, ‖dysonSinFactor (2 * z) φ * dysonExpWeight m 1 φ‖ ∂(torusMeasure d) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Fin d → ℝ, Real.exp (A * z.re) * Real.exp d ∂(torusMeasure d) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall hpt)
        _ = Real.exp (A * z.re) * Real.exp d := by simp [measureReal_def]
    dsimp only [f]; rw [norm_mul, Complex.norm_exp, show (-(A : ℂ) * z).re = -(A * z.re) by simp]
    exact (mul_le_mul_of_nonneg_left hLHS_le (Real.exp_pos _).le).trans_eq
      (by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
  have hg_poly : ∃ (C : ℝ) (M : ℕ), ∀ z : ℂ, 1 ≤ z.re → ‖g z‖ ≤ C * (1 + ‖z‖) ^ M := by
    let C₀ : ℝ := (d : ℝ) * (1 / 2 * Real.log d + (m : ℝ) + 17 / 2 +
      |Real.log ‖Complex.Gamma ((m : ℂ) + 1)‖|)
    refine ⟨Real.exp C₀, 0, fun z hz ↦ ?_⟩; simp only [pow_zero, mul_one]
    have hlog_d_le : (d : ℝ) * Real.log d ≤ A := by
      have hlog := Real.log_le_log (by exact_mod_cast hd)
        (show (d : ℝ) ≤ (2 : ℝ) ^ (d - 1) by exact_mod_cast nat_le_two_pow_pred hd)
      rw [Real.log_pow] at hlog; dsimp only [A]; rw [Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d)
    have hGne : ∀ n ∈ Finset.Icc (1 : ℕ) d,
        Complex.Gamma (1 + (n : ℂ) * z) ≠ 0 ∧ Complex.Gamma (1 + z) ≠ 0 ∧
          Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * z) ≠ 0 := fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact ⟨Complex.Gamma_ne_zero_of_re_pos (by simp; nlinarith),
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith),
        Complex.Gamma_ne_zero_of_re_pos (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) m])⟩
    have hprod_pos : ∀ n ∈ Finset.Icc (1 : ℕ) d,
        0 < ‖Complex.Gamma (1 + (n : ℂ) * z) /
          (Complex.Gamma (1 + z) * Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * z))‖ :=
      fun n hn ↦ by
        obtain ⟨h1, h2, h3⟩ := hGne n hn; rw [norm_div, norm_mul]
        exact div_pos (norm_pos_iff.mpr h1) (mul_pos (norm_pos_iff.mpr h2) (norm_pos_iff.mpr h3))
    have hlog_sum : Real.log ‖g z‖ ≤ C₀ := by
      dsimp only [g, dysonRight]
      rw [norm_mul, Complex.norm_exp, show (-(A : ℂ) * z).re = -(A * z.re) by simp,
        norm_prod, Real.log_mul (Real.exp_pos _).ne' (Finset.prod_pos hprod_pos).ne',
        Real.log_exp, Real.log_prod (fun n hn ↦ (hprod_pos n hn).ne')]
      have hterm_all : ∀ n ∈ Finset.Icc (1 : ℕ) d,
          Real.log ‖Complex.Gamma (1 + (n : ℂ) * z) /
            (Complex.Gamma (1 + z) * Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * z))‖ ≤
            ((n : ℝ) * Real.log n - ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ))) * z.re +
              (1 / 2 * Real.log d + (m : ℝ) + 17 / 2 +
                |Real.log ‖Complex.Gamma ((m : ℂ) + 1)‖|) := fun n hn ↦ by
        obtain ⟨hn1, hnd⟩ := Finset.mem_Icc.mp hn; obtain ⟨hG1, hG2, hG3⟩ := hGne n hn
        rw [norm_div, norm_mul, Real.log_div (norm_ne_zero_iff.mpr hG1)
            (mul_ne_zero (norm_ne_zero_iff.mpr hG2) (norm_ne_zero_iff.mpr hG3)),
          Real.log_mul (norm_ne_zero_iff.mpr hG2) (norm_ne_zero_iff.mpr hG3)]
        rcases eq_or_lt_of_le hn1 with rfl | hn2
        · simp only [Nat.cast_one, one_mul, sub_self, zero_mul, add_zero, Real.log_one,
            mul_zero, zero_sub]
          have : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
          linarith [neg_le_abs (Real.log ‖Complex.Gamma ((m : ℂ) + 1)‖)]
        · have hb := stirling_term_bound (m := m) hn2 hz
          have hlog_nd : Real.log n ≤ Real.log d :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnd)
          linarith [abs_nonneg (Real.log ‖Complex.Gamma ((m : ℂ) + 1)‖)]
      calc -(A * z.re) + ∑ n ∈ Finset.Icc (1 : ℕ) d,
              Real.log ‖Complex.Gamma (1 + (n : ℂ) * z) /
                (Complex.Gamma (1 + z) * Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * z))‖
          ≤ -(A * z.re) + ∑ n ∈ Finset.Icc (1 : ℕ) d,
              (((n : ℝ) * Real.log n - ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ))) * z.re +
                (1 / 2 * Real.log d + (m : ℝ) + 17 / 2 +
                  |Real.log ‖Complex.Gamma ((m : ℂ) + 1)‖|)) :=
            add_le_add_right (Finset.sum_le_sum hterm_all) _
        _ = ((d : ℝ) * Real.log d - A) * z.re + C₀ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_Icc_mul_log_sub d,
              Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            dsimp only [C₀]; ring
        _ ≤ C₀ := by nlinarith
    have hg_pos : 0 < ‖g z‖ := by
      dsimp only [g, dysonRight]; rw [norm_mul, Complex.norm_exp, norm_prod]
      exact mul_pos (Real.exp_pos _) (Finset.prod_pos hprod_pos)
    exact (Real.exp_log hg_pos).symm.le.trans (Real.exp_le_exp.mpr hlog_sum)
  have hsub : {z : ℂ | (1 : ℝ) ≤ z.re} ⊆ {z : ℂ | (0 : ℝ) < z.re} := fun _ hz ↦ by
    change (1 : ℝ) ≤ _ at hz; change (0 : ℝ) < _; linarith
  have hCarlson := Complex.eqOn_of_polyGrowth_halfPlane_of_eq_shift (x₀ := 1) (N₀ := 0)
    (hf_diff.continuousOn.mono hsub) (hf_diff.mono fun _ hz ↦ by
      change (1 : ℝ) < _ at hz; change (0 : ℝ) < _; linarith) hf_poly
    (hg_diff.continuousOn.mono hsub) (hg_diff.mono fun _ hz ↦ by
      change (1 : ℝ) < _ at hz; change (0 : ℝ) < _; linarith) hg_poly
    (fun r _ ↦ by
      dsimp only [f, g]; congr 1; simp only [Complex.ofReal_one]
      rw [show (1 : ℂ) + (r : ℂ) = ((r + 1 : ℕ) : ℂ) by push_cast; ring]
      have heven := dysonCircular_exp_even_nat d m (r + 1) (by omega)
      dsimp only [dysonLeft, dysonRight]; simp only [Nat.cast_mul, Nat.cast_ofNat] at heven
      rw [heven]; refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [show (n : ℂ) * (2 * ((r + 1 : ℕ) : ℂ)) / 2 = (n : ℂ) * ((r + 1 : ℕ) : ℂ) by ring,
        show 2 * ((r + 1 : ℕ) : ℂ) / 2 = ((r + 1 : ℕ) : ℂ) by ring,
        show ((n : ℂ) - 1) * (2 * ((r + 1 : ℕ) : ℂ)) / 2 =
          ((n : ℂ) - 1) * ((r + 1 : ℕ) : ℂ) by ring])
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := fun a ha b hb u v hu hv _ ↦ by
    change 0 < (u • a + v • b).re; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le hu with rfl | _
    · nlinarith [show 0 < v by linarith, show 0 < b.re from hb]
    · nlinarith [show 0 < a.re from ha, mul_nonneg hv (show (0 : ℝ) ≤ b.re from hb.le)]
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := Filter.eventually_of_mem
    ((Complex.isOpen_re_gt 1).mem_nhds (by norm_num)) fun z hz ↦
      hCarlson (show (1 : ℝ) ≤ z.re from (show (1 : ℝ) < z.re from hz).le)
  have hfg_all :=
    (hf_diff.analyticOnNhd (Complex.isOpen_re_gt 0)).eqOn_of_preconnected_of_eventuallyEq
      (hg_diff.analyticOnNhd (Complex.isOpen_re_gt 0)) hconv.isPreconnected (by norm_num) hev hw
  dsimp only [f, g] at hfg_all; exact mul_left_cancel₀ (Complex.exp_ne_zero _) hfg_all

/-- Exact Gamma-product evaluation of the complex circular Dyson--Selberg exponential integral
on $[0, 2\pi]^d$ for all $d, m \in \mathbb{N}$, $z \in \mathbb{C}$, and
$\mathrm{Re}(\tilde{\beta}) > 0$. -/
theorem dysonCircular_exp_beta_integral
    (d m : ℕ) (z : ℂ) {βtilde : ℂ} (hβ : 0 < βtilde.re) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      (∏ n : Fin d, ∏ k ∈ Finset.Ioi n,
        ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ βtilde) *
        (∏ n : Fin d, Complex.exp (z * Complex.exp (Complex.I * (φ n : ℂ))) *
          Complex.exp (-Complex.I * (m : ℂ) * (φ n : ℂ))) /
        ((2 * Real.pi : ℂ) ^ d) =
      z ^ (m * d) *
        ∏ n ∈ Finset.Icc (1 : ℕ) d,
          Complex.Gamma (1 + (n : ℂ) * βtilde / 2) /
            (Complex.Gamma (1 + βtilde / 2) *
              Complex.Gamma ((m : ℂ) + 1 + ((n : ℂ) - 1) * βtilde / 2)) := by
  change ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      (dysonSinFactor βtilde φ * dysonExpWeight m z φ) / ((2 * Real.pi : ℂ) ^ d) = _
  rw [setIntegral_box_div_two_pi_pow_eq_torusMeasure]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [dysonSinFactor, dysonExpWeight, measureReal_def]
  · rw [dysonCircular_exp_z_reduction d m z hβ]
    have heq := dysonLeft_eq_dysonRight_of_pos d m hd (by simp [hβ] : 0 < (βtilde / 2).re)
    dsimp only [dysonLeft, dysonRight] at heq
    rw [show 2 * (βtilde / 2) = βtilde by ring] at heq; rw [heq]
    congr 1; exact Finset.prod_congr rfl fun n _ ↦ by ring

end ProbabilityTheory

end
