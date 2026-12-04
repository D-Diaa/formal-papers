module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Frullani, Power-Law, and Pareto-Tail Integral Identities

Elementary Lebesgue/Tonelli and 1D change-of-variable integral identities underlying the finite-tree
Pareto(`m`) Ruelle probability cascade:
- Frullani integral representation of `Real.log (a / b)` (`0 < a, b`),
- Fractional power integral `∫ t in Ioi 0, t ^ (-α - 1) * (1 - exp (-t * A))` (`0 < α < 1`),
- Gamma–Schwinger reciprocal power integral `A ^ (-n)` for `n ≥ 1`,
- Change-of-variable formula for `u ↦ y * (B * u) ^ (-1 / α)` on `Ioo 0 1`, yielding both the
  `k = 0` exponential-difference and `k ≥ 1` moment-tilt Pareto(`α`) limits as `B → ∞`,
- Binomial–exponential limit `(1 - a B / B) ^ (B - M) → exp (-c)` and `crpBlockFactor` Gamma
  reduction.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Gamma–Schwinger reciprocal power integrability & integral -/

section PowerAndFrullani

/-- **Gamma–Schwinger reciprocal power integrability** for `r > 0` and `A > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_Ioi {r A : ℝ} (hr : 0 < r) (hA : 0 < A) :
    IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * Real.exp (-t * A)) (Set.Ioi 0) := by
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (r - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hr
  have hf_img : (fun t : ℝ ↦ A * t) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext x; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, hx⟩ ↦ hx ▸ mul_pos hA ht,
      fun hx ↦ ⟨A⁻¹ * x, mul_pos (inv_pos.mpr hA) hx, by field_simp [hA.ne']⟩⟩
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ A * x) A (Set.Ioi 0) t := fun t _ ↦ by
    simpa using (hasDerivWithinAt_id t (Set.Ioi 0)).const_mul A
  have hinj : Set.InjOn (fun x : ℝ ↦ A * x) (Set.Ioi 0) :=
    fun _ _ _ _ hxy ↦ mul_left_cancel₀ hA.ne' hxy
  rw [← hf_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hderiv hinj] at hgam
  have hscaled := hgam.const_mul (A ^ (-r))
  refine hscaled.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  have ht0 : 0 < t := ht
  simp only [smul_eq_mul, abs_of_pos hA]
  rw [Real.mul_rpow hA.le ht0.le]
  have hpow : A ^ (-r) * (A * (A ^ (r - 1) * t ^ (r - 1))) = t ^ (r - 1) := by
    have hr1 : A ^ (-r) * A ^ (1 : ℝ) * A ^ (r - 1) = (1 : ℝ) := by
      rw [← Real.rpow_add hA, ← Real.rpow_add hA]
      simp [Real.rpow_zero]
    nth_rw 2 [← Real.rpow_one A]
    calc A ^ (-r) * (A ^ (1 : ℝ) * (A ^ (r - 1) * t ^ (r - 1)))
        = (A ^ (-r) * A ^ (1 : ℝ) * A ^ (r - 1)) * t ^ (r - 1) := by ring
      _ = t ^ (r - 1) := by rw [hr1, one_mul]
  calc A ^ (-r) * (A * (Real.exp (-(A * t)) * (A ^ (r - 1) * t ^ (r - 1))))
      = (A ^ (-r) * (A * (A ^ (r - 1) * t ^ (r - 1)))) * Real.exp (-t * A) := by ring_nf
    _ = t ^ (r - 1) * Real.exp (-t * A) := by rw [hpow]

/-- **Gamma–Schwinger reciprocal power integral** for `r > 0` and `A > 0`. -/
theorem integral_rpow_mul_exp_neg_Ioi {r A : ℝ} (hr : 0 < r) (hA : 0 < A) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-t * A) = A ^ (-r) * Real.Gamma r := by
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-t * A) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-(A * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hr hA, one_div, Real.inv_rpow hA.le,
    ← Real.rpow_neg hA.le]

private lemma integrableOn_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t * s)) (Set.Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_Ioi (r := 1) zero_lt_one hs).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
  simp [sub_self, Real.rpow_zero]

private lemma integral_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * s) = 1 / s := by
  have h := integral_rpow_mul_exp_neg_Ioi (r := 1) zero_lt_one hs
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * s) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (-t * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [sub_self, Real.rpow_zero]
  rw [hcongr, h, Real.Gamma_one, mul_one, Real.rpow_neg_one, one_div]

private lemma frullani_integrableOn_of_le {b a : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t * b) - Real.exp (-t * a)) / t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t * b) - Real.exp (-t * a)) / t = Real.log (a / b) := by
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  let μs : Measure ℝ := volume.restrict (Set.Ioc b a)
  have hF_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * p.2)) (μt.prod μs) :=
    (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_snd)).aestronglyMeasurable
  have hs_int (s : ℝ) (hs : s ∈ Set.Ioc b a) :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * s)) = ENNReal.ofReal (1 / s) := by
    have hspos : 0 < s := lt_of_lt_of_le hb hs.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_Ioi hspos)
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le), integral_exp_neg_mul_Ioi hspos]
  have hs_cont : ContinuousOn (fun s : ℝ ↦ 1 / s) (Set.Icc b a) := fun s hs ↦
    (continuousAt_const.div continuousAt_id
      (ne_of_gt (lt_of_lt_of_le hb hs.1))).continuousWithinAt
  have hs_fin : IntegrableOn (fun s : ℝ ↦ 1 / s) (Set.Ioc b a) :=
    hs_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs_val : ∫ s in Set.Ioc b a, (1 / s) = Real.log (a / b) := by
    rw [← intervalIntegral.integral_of_le hba]
    have hderiv : ∀ s ∈ Set.uIcc b a, HasDerivAt Real.log (1 / s) s := fun s hs ↦ by
      rw [Set.uIcc_of_le hba] at hs
      simpa [one_div] using Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hb hs.1))
    have hint : IntervalIntegrable (fun s : ℝ ↦ 1 / s) volume b a :=
      hs_cont.intervalIntegrable_of_Icc hba
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.log_div (lt_of_lt_of_le hb hba).ne' hb.ne']
  have hl_prod : ∫⁻ p, ‖Real.exp (-p.1 * p.2)‖ₑ ∂(μt.prod μs) < ⊤ := by
    have h1 : (fun p : ℝ × ℝ ↦ ‖Real.exp (-p.1 * p.2)‖ₑ) =
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1 * p.2)) := by
      ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [h1, lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1 * p.2)))
      (ENNReal.measurable_ofReal.comp_aemeasurable hF_meas.aemeasurable)]
    have hcongr : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (Real.exp (-t * s)) ∂μt) ∂μs =
        ∫⁻ s, ENNReal.ofReal (1 / s) ∂μs :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hs_int s hs
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hs_fin
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        one_div_nonneg.mpr (lt_of_lt_of_le hb hs.1.le).le)]
    exact ENNReal.ofReal_lt_top
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * p.2)) (μt.prod μs) :=
    ⟨hF_meas, hl_prod⟩
  have h_inner (t : ℝ) (ht : 0 < t) :
      ∫ s in Set.Ioc b a, Real.exp (-t * s) = (Real.exp (-t * b) - Real.exp (-t * a)) / t := by
    rw [← intervalIntegral.integral_of_le hba]
    have hderiv : ∀ s ∈ Set.uIcc b a,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-t * x) / t) (Real.exp (-t * s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -t * x) (-t) s := by
        simpa using (hasDerivAt_id s).const_mul (-t)
      refine (h1.exp.neg.div_const t).congr_deriv ?_
      field_simp [ht.ne']
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable b a)
    rw [h]
    ring
  have hint_t : IntegrableOn (fun t : ℝ ↦ (Real.exp (-t * b) - Real.exp (-t * a)) / t)
      (Set.Ioi 0) :=
    hF_int.integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ h_inner t ht)
  refine ⟨hint_t, ?_⟩
  have hcongr_t : ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t * b) - Real.exp (-t * a)) / t =
      ∫ t, (∫ s, Real.exp (-t * s) ∂μs) ∂μt :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (h_inner t ht).symm
  rw [hcongr_t, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  have hcongr_s : ∫ s, (∫ t, Real.exp (-t * s) ∂μt) ∂μs = ∫ s in Set.Ioc b a, (1 / s) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      integral_exp_neg_mul_Ioi (lt_of_lt_of_le hb hs.1.le)
  rw [hcongr_s, hs_val]

/-- Frullani integrability on `(0, ∞)` for any `0 < a, b`. -/
theorem frullani_integrableOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t * b) - Real.exp (-t * a)) / t) (Set.Ioi 0) := by
  rcases le_or_gt b a with hba | hab
  · exact (frullani_integrableOn_of_le hb hba).1
  · have h := (frullani_integrableOn_of_le ha hab.le).1.neg
    refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    simp only [Pi.neg_apply]; ring

/-- **Frullani integral identity**: for `0 < a, b`,
`∫ t in Ioi 0, (exp (-t * b) - exp (-t * a)) / t = log (a / b)`. -/
theorem frullani_integral_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t * b) - Real.exp (-t * a)) / t = Real.log (a / b) := by
  rcases le_or_gt b a with hba | hab
  · exact (frullani_integrableOn_of_le hb hba).2
  · have h := (frullani_integrableOn_of_le ha hab.le).2
    have hneg : ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t * b) - Real.exp (-t * a)) / t =
        -(∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t * a) - Real.exp (-t * b)) / t) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hneg, h, ← Real.log_inv, inv_div]

/-- Normalization constant `Γ(1 - α) / α` for the Laplace fractional power representation of
`A ^ α` (`0 < α < 1`). -/
noncomputable def paretoPowConst (α : ℝ) : ℝ := Real.Gamma (1 - α) / α

/-- Definitional expansion of `paretoPowConst`. -/
lemma paretoPowConst_def (α : ℝ) : paretoPowConst α = Real.Gamma (1 - α) / α := rfl

/-- Positivity of `paretoPowConst α` for `α ∈ (0, 1)`. -/
lemma paretoPowConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < paretoPowConst α :=
  div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)) hα0

private lemma integrableOn_rpow_neg_exp_Ioi {α y : ℝ} (hα1 : α < 1) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-α) * Real.exp (-t * y)) (Set.Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_Ioi (r := 1 - α) (sub_pos.mpr hα1) hy).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
  ring_nf

private lemma rpow_one_sub_exp_tonelli {α A : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 < A) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1) * (1 - Real.exp (-t * A))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-α - 1) * (1 - Real.exp (-t * A)) =
        paretoPowConst α * A ^ α := by
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  let μy : Measure ℝ := volume.restrict (Set.Ioc 0 A)
  have hF_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ (-α) * Real.exp (-p.1 * p.2))
      (μt.prod μy) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-α) * Real.exp (-p.1 * p.2))
        (Set.Ioi 0 ×ˢ Set.Ioc 0 A) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-α)) (Set.Ioi 0 ×ˢ Set.Ioc 0 A) :=
        continuousOn_fst.rpow_const fun p hp ↦ Or.inl (ne_of_gt hp.1)
      exact h1.mul (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_snd)).continuousOn
    rw [show μt.prod μy = (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.Ioc 0 A) by
      rw [Measure.prod_restrict]]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc)
  have ht_val (y : ℝ) (hy : 0 < y) :
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-α) * Real.exp (-t * y) =
        Real.Gamma (1 - α) * y ^ (α - 1) := by
    have h := integral_rpow_mul_exp_neg_Ioi (r := 1 - α) (sub_pos.mpr hα1) hy
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), t ^ (-α) * Real.exp (-t * y) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 - α) - 1) * Real.exp (-t * y) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
    rw [hcongr, h, mul_comm]
    congr 1
    rw [show -(1 - α) = α - 1 by ring]
  have hy_int : IntegrableOn (fun y : ℝ ↦ Real.Gamma (1 - α) * y ^ (α - 1)) (Set.Ioc 0 A) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.const_mul _
  have hy_val : ∫ y in Set.Ioc 0 A, Real.Gamma (1 - α) * y ^ (α - 1) =
      paretoPowConst α * A ^ α := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hA.le,
      integral_rpow (Or.inl (by linarith)), show α - 1 + 1 = α by ring,
      Real.zero_rpow hα0.ne', sub_zero]
    simp only [paretoPowConst_def]
    ring
  have hae_pos : ∀ᵐ p ∂(μt.prod μy), 0 ≤ p.1 ^ (-α) * Real.exp (-p.1 * p.2) := by
    have hmem : ∀ᵐ p ∂((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) A)),
        0 ≤ p.1 ^ (-α) * Real.exp (-p.1 * p.2) :=
      ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioc) fun p hp ↦
        mul_nonneg (Real.rpow_nonneg hp.1.le _) (Real.exp_pos _).le
    rwa [Measure.prod_restrict]
  have hl_prod : ∫⁻ p, ‖p.1 ^ (-α) * Real.exp (-p.1 * p.2)‖ₑ ∂(μt.prod μy) < ⊤ := by
    have h1 : ∀ᵐ p ∂(μt.prod μy), ‖p.1 ^ (-α) * Real.exp (-p.1 * p.2)‖ₑ =
        ENNReal.ofReal (p.1 ^ (-α) * Real.exp (-p.1 * p.2)) := by
      filter_upwards [hae_pos] with p hp
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hp]
    rw [lintegral_congr_ae h1, lintegral_prod_symm
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (-α) * Real.exp (-p.1 * p.2)))
      (ENNReal.measurable_ofReal.comp_aemeasurable hF_meas.aemeasurable)]
    have hs_int (y : ℝ) (hy : y ∈ Set.Ioc 0 A) :
        ∫⁻ t, ENNReal.ofReal (t ^ (-α) * Real.exp (-t * y)) ∂μt =
          ENNReal.ofReal (Real.Gamma (1 - α) * y ^ (α - 1)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_neg_exp_Ioi hα1 hy.1)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le),
        ht_val y hy.1]
    rw [setLIntegral_congr_fun measurableSet_Ioc hs_int,
      ← ofReal_integral_eq_lintegral_ofReal hy_int
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
          mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
            (Real.rpow_nonneg hy.1.le _))]
    exact ENNReal.ofReal_lt_top
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ (-α) * Real.exp (-p.1 * p.2)) (μt.prod μy) :=
    ⟨hF_meas, hl_prod⟩
  have h_inner (t : ℝ) (ht : 0 < t) :
      ∫ y in Set.Ioc 0 A, t ^ (-α) * Real.exp (-t * y) =
        t ^ (-α - 1) * (1 - Real.exp (-t * A)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hA.le]
    have hderiv : ∀ y ∈ Set.uIcc 0 A,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-t * x) / t) (Real.exp (-t * y)) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -t * x) (-t) y := by
        simpa using (hasDerivAt_id y).const_mul (-t)
      refine (h1.exp.neg.div_const t).congr_deriv ?_
      field_simp [ht.ne']
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 A)
    rw [h, mul_zero, Real.exp_zero, Real.rpow_sub ht, Real.rpow_one]
    ring
  have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1) * (1 - Real.exp (-t * A))) (Set.Ioi 0) :=
    hF_int.integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ h_inner t ht)
  refine ⟨hint_t, ?_⟩
  have hcongr_t : ∫ t in Set.Ioi (0 : ℝ), t ^ (-α - 1) * (1 - Real.exp (-t * A)) =
      ∫ t, (∫ y, t ^ (-α) * Real.exp (-t * y) ∂μy) ∂μt :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (h_inner t ht).symm
  rw [hcongr_t, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  have hcongr_y : ∫ y, (∫ t, t ^ (-α) * Real.exp (-t * y) ∂μt) ∂μy =
      ∫ y in Set.Ioc 0 A, Real.Gamma (1 - α) * y ^ (α - 1) :=
    setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ht_val y hy.1
  rw [hcongr_y, hy_val]

/-- Integrability of `t ↦ t ^ (-α - 1) * (1 - exp (-t * A))` on `(0, ∞)` for `0 < α < 1`,
`0 ≤ A`. -/
theorem integrableOn_rpow_one_sub_exp {α A : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 ≤ A) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1) * (1 - Real.exp (-t * A))) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · simp only [mul_zero, Real.exp_zero, sub_self, integrableOn_zero]
  · exact (rpow_one_sub_exp_tonelli hα0 hα1 hApos).1

/-- **Fractional power Laplace integral**: for `0 < α < 1` and `0 ≤ A`,
`∫ t in Ioi 0, t ^ (-α - 1) * (1 - exp (-t * A)) = paretoPowConst α * A ^ α`. -/
theorem integral_rpow_one_sub_exp {α A : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 ≤ A) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-α - 1) * (1 - Real.exp (-t * A)) =
      paretoPowConst α * A ^ α := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · simp [Real.zero_rpow hα0.ne']
  · exact (rpow_one_sub_exp_tonelli hα0 hα1 hApos).2

end PowerAndFrullani

/-! ### Pareto(`α`) change of variables and moment limits -/

section ParetoWeights

/-- Finite-`B` Pareto(`α`) weight `((B : ℝ) * u) ^ (-1 / α)` for `u ∈ (0, 1)`. -/
noncomputable def paretoWeight (α : ℝ) (B : ℕ) (u : ℝ) : ℝ :=
  ((B : ℝ) * u) ^ (-1 / α)

/-- Definitional expansion of `paretoWeight`. -/
lemma paretoWeight_def (α : ℝ) (B : ℕ) (u : ℝ) :
    paretoWeight α B u = ((B : ℝ) * u) ^ (-1 / α) := rfl

lemma paretoWeight_pos {α : ℝ} {B : ℕ} (hB : 1 ≤ B) {u : ℝ} (hu : 0 < u) :
    0 < paretoWeight α B u := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  exact Real.rpow_pos_of_pos (mul_pos hBp hu) _

private lemma pareto_image_Ioo {α : ℝ} (hα0 : 0 < α) {B : ℕ} (hB : 1 ≤ B)
    {y : ℝ} (hy : 0 < y) :
    (fun u : ℝ ↦ y * paretoWeight α B u) '' Set.Ioo (0 : ℝ) 1 =
      Set.Ioi (y * (B : ℝ) ^ (-1 / α)) := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  ext x
  simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, paretoWeight_def]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine mul_lt_mul_of_pos_left ?_ hy
    have hmul : (B : ℝ) * u < (B : ℝ) := by nlinarith
    exact Real.rpow_lt_rpow_of_neg (mul_pos hBp hu0) hmul (by
      rw [neg_div, neg_lt_zero]; positivity)
  · intro hx
    have hxy : (B : ℝ) ^ (-1 / α) < x / y := by rwa [lt_div_iff₀ hy, mul_comm]
    have hxpos : 0 < x := by
      have : 0 < y * (B : ℝ) ^ (-1 / α) := mul_pos hy (Real.rpow_pos_of_pos hBp _)
      linarith
    refine ⟨(B : ℝ)⁻¹ * (x / y) ^ (-α), ⟨?_, ?_⟩, ?_⟩
    · exact mul_pos (inv_pos.mpr hBp) (Real.rpow_pos_of_pos (div_pos hxpos hy) _)
    · have hpow_lt : (x / y) ^ (-α) < ((B : ℝ) ^ (-1 / α)) ^ (-α) :=
        Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hBp _) hxy (neg_lt_zero.mpr hα0)
      have hBpow : ((B : ℝ) ^ (-1 / α)) ^ (-α) = (B : ℝ) := by
        rw [← Real.rpow_mul hBp.le]
        have : (-1 / α) * (-α) = 1 := by field_simp [hα0.ne']
        rw [this, Real.rpow_one]
      rw [hBpow] at hpow_lt
      calc (B : ℝ)⁻¹ * (x / y) ^ (-α) < (B : ℝ)⁻¹ * (B : ℝ) :=
            mul_lt_mul_of_pos_left hpow_lt (inv_pos.mpr hBp)
        _ = 1 := inv_mul_cancel₀ hBp.ne'
    · have hBmul : (B : ℝ) * ((B : ℝ)⁻¹ * (x / y) ^ (-α)) = (x / y) ^ (-α) := by
        rw [← mul_assoc, mul_inv_cancel₀ hBp.ne', one_mul]
      rw [hBmul, ← Real.rpow_mul (div_pos hxpos hy).le]
      have : (-α) * (-1 / α) = 1 := by field_simp [hα0.ne']
      rw [this, Real.rpow_one, mul_div_cancel₀ _ hy.ne']

private lemma pareto_injOn_Ioo {α : ℝ} (hα0 : 0 < α) {B : ℕ} (hB : 1 ≤ B) {y : ℝ} (hy : 0 < y) :
    Set.InjOn (fun u : ℝ ↦ y * paretoWeight α B u) (Set.Ioo 0 1) := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  intro u hu v hv huv
  simp only [paretoWeight_def] at huv
  have huv' : ((B : ℝ) * u) ^ (-1 / α) = ((B : ℝ) * v) ^ (-1 / α) :=
    mul_left_cancel₀ hy.ne' huv
  have huv'' := congr_arg (fun z : ℝ ↦ z ^ (-α)) huv'
  rw [← Real.rpow_mul (mul_pos hBp hu.1).le, ← Real.rpow_mul (mul_pos hBp hv.1).le] at huv''
  have hexp : (-1 / α) * (-α) = 1 := by field_simp [hα0.ne']
  rw [hexp, Real.rpow_one, Real.rpow_one] at huv''
  exact mul_left_cancel₀ hBp.ne' huv''

private lemma pareto_deriv {α : ℝ} {B : ℕ} (hB : 1 ≤ B) {y u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ y * paretoWeight α B t)
      (-(y * (B : ℝ) ^ (-1 / α) / α) * u ^ (-1 / α - 1)) u := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have heq : (fun t : ℝ ↦ y * paretoWeight α B t) =ᶠ[𝓝 u]
      fun t : ℝ ↦ (y * (B : ℝ) ^ (-1 / α)) * t ^ (-1 / α) := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    simp only [paretoWeight_def, Real.mul_rpow hBp.le ht.le, mul_assoc]
  have hd : HasDerivAt (fun t : ℝ ↦ (y * (B : ℝ) ^ (-1 / α)) * t ^ (-1 / α))
      ((y * (B : ℝ) ^ (-1 / α)) * ((-1 / α) * u ^ (-1 / α - 1))) u :=
    (Real.hasDerivAt_rpow_const (p := -1 / α) (Or.inl hu.ne')).const_mul _
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  ring

private lemma pareto_abs_deriv_eq {α : ℝ} (hα0 : 0 < α) {B : ℕ} (hB : 1 ≤ B) {y u : ℝ}
    (hy : 0 < y) (hu : 0 < u) :
    |-(y * (B : ℝ) ^ (-1 / α) / α) * u ^ (-1 / α - 1)| =
      ((B : ℝ) / α) * y ^ (-α) * (y * paretoWeight α B u) ^ (α + 1) := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hcoeff_pos : 0 < y * (B : ℝ) ^ (-1 / α) / α :=
    div_pos (mul_pos hy (Real.rpow_pos_of_pos hBp _)) hα0
  have hrpow_pos : 0 < u ^ (-1 / α - 1) := Real.rpow_pos_of_pos hu _
  rw [abs_mul, abs_neg, abs_of_pos hcoeff_pos, abs_of_pos hrpow_pos]
  have h1 : (y * paretoWeight α B u) ^ (α + 1) =
      y ^ (α + 1) * (B : ℝ) ^ ((-1 / α) * (α + 1)) * u ^ ((-1 / α) * (α + 1)) := by
    simp only [paretoWeight_def]
    rw [Real.mul_rpow hy.le (Real.rpow_nonneg (mul_nonneg hBp.le hu.le) _),
      Real.mul_rpow hBp.le hu.le, Real.mul_rpow (Real.rpow_nonneg hBp.le _)
      (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hBp.le, ← Real.rpow_mul hu.le]
    ring
  rw [h1]
  have hy_pow : y ^ (-α) * y ^ (α + 1) = y := by rw [← Real.rpow_add hy]; simp
  have hB_pow : (B : ℝ) * (B : ℝ) ^ ((-1 / α) * (α + 1)) = (B : ℝ) ^ (-1 / α) := by
    nth_rw 1 [← Real.rpow_one (B : ℝ)]
    rw [← Real.rpow_add hBp]
    congr 1; field_simp [hα0.ne']; ring
  have hu_pow : u ^ ((-1 / α) * (α + 1)) = u ^ (-1 / α - 1) := by
    congr 1; field_simp [hα0.ne']; ring
  calc y * (B : ℝ) ^ (-1 / α) / α * u ^ (-1 / α - 1)
      = (1 / α) * y * (B : ℝ) ^ (-1 / α) * u ^ (-1 / α - 1) := by ring
    _ = (1 / α) * (y ^ (-α) * y ^ (α + 1)) * ((B : ℝ) * (B : ℝ) ^ ((-1 / α) * (α + 1))) *
          u ^ ((-1 / α) * (α + 1)) := by rw [hy_pow, hB_pow, hu_pow]
    _ = (B : ℝ) / α * y ^ (-α) *
          (y ^ (α + 1) * (B : ℝ) ^ (-1 / α * (α + 1)) * u ^ (-1 / α * (α + 1))) := by ring

/-- **Master Pareto(`α`) change-of-variable theorem**:
integrating `x ↦ x ^ (-α - 1) * h x` over `x > y * B ^ (-1 / α)` equals
`B / (α * y ^ α) * ∫ u in Ioo 0 1, h (y * paretoWeight α B u)`. -/
theorem pareto_change_of_var {α : ℝ} (hα0 : 0 < α) {B : ℕ} (hB : 1 ≤ B) {y : ℝ} (hy : 0 < y)
    (h : ℝ → ℝ) :
    (IntegrableOn (fun u : ℝ ↦ h (y * paretoWeight α B u)) (Set.Ioo 0 1) ↔
        IntegrableOn (fun x : ℝ ↦ x ^ (-α - 1) * h x) (Set.Ioi (y * (B : ℝ) ^ (-1 / α)))) ∧
      (B : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, h (y * paretoWeight α B u) =
        α * y ^ α *
          ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ (-α - 1) * h x := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  let f : ℝ → ℝ := fun u ↦ y * paretoWeight α B u
  let f' : ℝ → ℝ := fun u ↦ -(y * (B : ℝ) ^ (-1 / α) / α) * u ^ (-1 / α - 1)
  let g : ℝ → ℝ := fun x ↦ (α * (B : ℝ)⁻¹ * y ^ α) * (x ^ (-α - 1) * h x)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' u) (Set.Ioo 0 1) u :=
    fun u hu ↦ (pareto_deriv hB hu.1).hasDerivWithinAt
  have hfg (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : |f' u| • g (f u) = h (f u) := by
    rw [smul_eq_mul, pareto_abs_deriv_eq hα0 hB hy hu.1]
    have hfpos : 0 < f u := mul_pos hy (paretoWeight_pos hB hu.1)
    have hpow_x : (f u) ^ (α + 1) * (f u) ^ (-α - 1) = 1 := by
      rw [← Real.rpow_add hfpos]; simp
    have hpow_y : y ^ (-α) * y ^ α = 1 := by rw [← Real.rpow_add hy]; simp
    dsimp only [f, g]
    calc ((B : ℝ) / α * y ^ (-α) * (f u) ^ (α + 1)) *
            (α * (B : ℝ)⁻¹ * y ^ α * ((f u) ^ (-α - 1) * h (f u)))
        = (((B : ℝ) * (B : ℝ)⁻¹) * (α⁻¹ * α) * (y ^ (-α) * y ^ α) *
            ((f u) ^ (α + 1) * (f u) ^ (-α - 1))) * h (f u) := by ring
      _ = 1 * h (f u) := by
          rw [mul_inv_cancel₀ hBp.ne', inv_mul_cancel₀ hα0.ne', hpow_y, hpow_x]; ring
      _ = h (f u) := one_mul _
  have himg := pareto_image_Ioo hα0 hB hy
  have hinj := pareto_injOn_Ioo hα0 hB hy
  constructor
  · have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hderiv hinj g
    rw [himg] at hiff
    have hconst : (α * (B : ℝ)⁻¹ * y ^ α) ≠ 0 := by positivity
    have hg_iff : IntegrableOn g (Set.Ioi (y * (B : ℝ) ^ (-1 / α))) ↔
        IntegrableOn (fun x : ℝ ↦ x ^ (-α - 1) * h x) (Set.Ioi (y * (B : ℝ) ^ (-1 / α))) := by
      constructor
      · intro hg
        refine (hg.const_mul (α * (B : ℝ)⁻¹ * y ^ α)⁻¹).congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
        simp only [g]; field_simp [hconst]
      · intro hx
        exact hx.const_mul _
    have hcomp_iff : IntegrableOn (fun u : ℝ ↦ |f' u| • g (f u)) (Set.Ioo 0 1) ↔
        IntegrableOn (fun u : ℝ ↦ h (f u)) (Set.Ioo 0 1) :=
      integrableOn_congr_fun (fun u hu ↦ hfg u hu) measurableSet_Ioo
    exact hcomp_iff.symm.trans (hiff.symm.trans hg_iff)
  · have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
    rw [himg] at heq
    have hleft : ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), g x =
        (α * (B : ℝ)⁻¹ * y ^ α) *
          ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ (-α - 1) * h x := by
      simpa [g] using integral_const_mul (α * (B : ℝ)⁻¹ * y ^ α)
        (fun x : ℝ ↦ x ^ (-α - 1) * h x) (μ := volume.restrict (Set.Ioi (y * (B : ℝ) ^ (-1 / α))))
    have hright : ∫ u in Set.Ioo (0 : ℝ) 1, |f' u| • g (f u) =
        ∫ u in Set.Ioo (0 : ℝ) 1, h (f u) :=
      setIntegral_congr_fun measurableSet_Ioo hfg
    rw [hleft, hright] at heq
    calc (B : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, h (f u)
        = (B : ℝ) * ((α * (B : ℝ)⁻¹ * y ^ α) *
            ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ (-α - 1) * h x) := by rw [heq]
      _ = α * y ^ α * ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ (-α - 1) * h x := by
          field_simp [hBp.ne']

/-! #### Zero-moment exponential tail `k = 0` -/

/-- Exact truncated integral identity for `B * ∫ u in Ioo 0 1, (1 - exp (-y * paretoWeight α B u))`.
-/
theorem pareto_zero_moment_eq {α : ℝ} (hα0 : 0 < α) {B : ℕ} (hB : 1 ≤ B) {y : ℝ} (hy : 0 < y) :
    (B : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - Real.exp (-y * paretoWeight α B u)) =
      α * y ^ α * ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ (-α - 1) * (1 - Real.exp (-x)) := by
  have h := (pareto_change_of_var hα0 hB hy (fun x ↦ 1 - Real.exp (-x))).2
  simpa [neg_mul] using h

/-- Nonnegativity of `B * ∫ u in Ioo 0 1, (1 - exp (-y * paretoWeight α B u))`. -/
lemma pareto_zero_moment_nonneg {α : ℝ} {B : ℕ} (hB : 1 ≤ B) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (B : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - Real.exp (-y * paretoWeight α B u)) := by
  refine mul_nonneg (Nat.cast_nonneg B) (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_)
  have hw := paretoWeight_pos (α := α) hB hu.1
  linarith [Real.exp_le_one_iff.mpr (by nlinarith : -y * paretoWeight α B u ≤ 0)]

/-- Uniform upper bound `B * ∫ (1 - exp (-y w)) ≤ Γ(1 - α) * y ^ α` for all `B ≥ 1`, `y ≥ 0`. -/
theorem pareto_zero_moment_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {B : ℕ} (hB : 1 ≤ B)
    {y : ℝ} (hy : 0 ≤ y) :
    (B : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - Real.exp (-y * paretoWeight α B u)) ≤
      Real.Gamma (1 - α) * y ^ α := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [Real.zero_rpow hα0.ne']
  rw [pareto_zero_moment_eq hα0 hB hypos]
  have hint' : IntegrableOn (fun x : ℝ ↦ x ^ (-α - 1) * (1 - Real.exp (-x))) (Set.Ioi 0) := by
    simpa [mul_one] using integrableOn_rpow_one_sub_exp hα0 hα1 zero_le_one
  have hmono : ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ (-α - 1) * (1 - Real.exp (-x)) ≤
      ∫ x in Set.Ioi (0 : ℝ), x ^ (-α - 1) * (1 - Real.exp (-x)) := by
    refine setIntegral_mono_set hint' ?_ ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      exact mul_nonneg (Real.rpow_nonneg hx0.le _)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    · exact Eventually.of_forall <|
        Set.Ioi_subset_Ioi (mul_pos hypos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)).le
  have hval : ∫ x in Set.Ioi (0 : ℝ), x ^ (-α - 1) * (1 - Real.exp (-x)) = paretoPowConst α := by
    simpa [mul_one, Real.one_rpow] using integral_rpow_one_sub_exp hα0 hα1 zero_le_one
  calc α * y ^ α * ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ (-α - 1) * (1 - Real.exp (-x))
      ≤ α * y ^ α * paretoPowConst α := by
        rw [← hval]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = Real.Gamma (1 - α) * y ^ α := by
        simp only [paretoPowConst_def]
        field_simp [hα0.ne']

/-- Asymptotic limit as `B → ∞`:
`B * ∫ u in Ioo 0 1, (1 - exp (-y * paretoWeight α B u)) → Γ(1 - α) * y ^ α`. -/
theorem tendsto_pareto_zero_moment {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun B : ℕ ↦
        (B : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - Real.exp (-y * paretoWeight α B u)))
      atTop (𝓝 (Real.Gamma (1 - α) * y ^ α)) := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [Real.zero_rpow hα0.ne']
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-α - 1) * (1 - Real.exp (-x))) (Set.Ioi 0) := by
    simpa [mul_one] using integrableOn_rpow_one_sub_exp hα0 hα1 zero_le_one
  have hval : ∫ x in Set.Ioi (0 : ℝ), x ^ (-α - 1) * (1 - Real.exp (-x)) = paretoPowConst α := by
    simpa [mul_one, Real.one_rpow] using integral_rpow_one_sub_exp hα0 hα1 zero_le_one
  let c : ℕ → ℝ := fun B ↦ y * (B : ℝ) ^ (-1 / α)
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    have hpow : Tendsto (fun B : ℕ ↦ (B : ℝ) ^ (-1 / α)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by positivity : 0 < 1 / α)).comp
        tendsto_natCast_atTop_atTop).congr fun B ↦ by simp [neg_div]
    simpa [c, mul_zero] using hpow.const_mul y
  have hint_tail : Tendsto (fun B : ℕ ↦
      ∫ x in Set.Ioi (c B), x ^ (-α - 1) * (1 - Real.exp (-x))) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), x ^ (-α - 1) * (1 - Real.exp (-x)))) := by
    let F : ℕ → ℝ → ℝ := fun B x ↦
      Set.indicator (Set.Ioi (c B)) (fun t ↦ t ^ (-α - 1) * (1 - Real.exp (-t))) x
    have hF_lim : ∀ x ∈ Set.Ioi (0 : ℝ),
        Tendsto (fun B ↦ F B x) atTop (𝓝 (x ^ (-α - 1) * (1 - Real.exp (-x)))) := by
      intro x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hc_lim.eventually (gt_mem_nhds hx)] with B hB
      simp [F, Set.indicator_of_mem (show x ∈ Set.Ioi (c B) from hB)]
    have hF_eq (B : ℕ) (hB : 1 ≤ B) :
        ∫ x in Set.Ioi (c B), x ^ (-α - 1) * (1 - Real.exp (-x)) =
          ∫ x in Set.Ioi (0 : ℝ), F B x := by
      have hsub : Set.Ioi (c B) ⊆ Set.Ioi (0 : ℝ) :=
        Set.Ioi_subset_Ioi (mul_pos hypos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)).le
      dsimp only [F]
      rw [setIntegral_indicator (measurableSet_Ioi (a := c B)), Set.inter_eq_right.mpr hsub]
    have hdom := tendsto_integral_of_dominated_convergence
      (fun x : ℝ ↦ ‖x ^ (-α - 1) * (1 - Real.exp (-x))‖)
      (fun B ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioi)
      hint.norm (fun B ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
        norm_indicator_le_norm_self _ _)
      (ae_restrict_of_forall_mem measurableSet_Ioi hF_lim)
    refine hdom.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with B hB
    exact (hF_eq B hB).symm
  have hmul : Tendsto (fun B : ℕ ↦
      α * y ^ α * ∫ x in Set.Ioi (c B), x ^ (-α - 1) * (1 - Real.exp (-x)))
      atTop (𝓝 (Real.Gamma (1 - α) * y ^ α)) := by
    have hlim_eq : α * y ^ α * ∫ x in Set.Ioi (0 : ℝ), x ^ (-α - 1) * (1 - Real.exp (-x)) =
        Real.Gamma (1 - α) * y ^ α := by
      rw [hval]; simp only [paretoPowConst_def]; field_simp [hα0.ne']
    rw [← hlim_eq]
    exact hint_tail.const_mul (α * y ^ α)
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with B hB
  exact (pareto_zero_moment_eq hα0 hB hypos).symm

/-! #### Positive-moment tilt `k ≥ 1` -/

/-- Exact truncated integral identity for
`B * ∫ u in Ioo 0 1, paretoWeight α B u ^ k * exp (-y * paretoWeight α B u)` (`k ≥ 1`). -/
theorem pareto_pos_moment_integrableOn_and_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) {B : ℕ} (hB : 1 ≤ B) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun u : ℝ ↦ paretoWeight α B u ^ k * Real.exp (-y * paretoWeight α B u))
        (Set.Ioo 0 1) ∧
      (B : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          paretoWeight α B u ^ k * Real.exp (-y * paretoWeight α B u) =
        α * y ^ (α - (k : ℝ)) *
          ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ ((k : ℝ) - α - 1) * Real.exp (-x) := by
  let h : ℝ → ℝ := fun x ↦ (x / y) ^ k * Real.exp (-x)
  have hcv := pareto_change_of_var hα0 hB hy h
  have hfun_u : (fun u : ℝ ↦ h (y * paretoWeight α B u)) =
      fun u : ℝ ↦ paretoWeight α B u ^ k * Real.exp (-y * paretoWeight α B u) := by
    ext u
    simp only [h, mul_div_cancel_left₀ _ hy.ne', neg_mul]
  have hr_pos : 0 < (k : ℝ) - α := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have hint_0 : IntegrableOn (fun x : ℝ ↦ x ^ ((k : ℝ) - α - 1) * Real.exp (-x)) (Set.Ioi 0) := by
    simpa [mul_one] using integrableOn_rpow_mul_exp_neg_Ioi hr_pos zero_lt_one
  have hc_pos : 0 ≤ y * (B : ℝ) ^ (-1 / α) :=
    mul_nonneg hy.le (Real.rpow_nonneg (Nat.cast_nonneg B) _)
  have hint_c : IntegrableOn (fun x : ℝ ↦ x ^ (-α - 1) * h x)
      (Set.Ioi (y * (B : ℝ) ^ (-1 / α))) := by
    have hint_c0 := hint_0.mono_set (Set.Ioi_subset_Ioi hc_pos)
    refine (hint_c0.const_mul (y ^ (-(k : ℝ)))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    have hxpos : 0 < x := lt_of_le_of_lt hc_pos hx
    simp only [h, div_pow, ← Real.rpow_natCast x, ← Real.rpow_natCast y]
    have hpow : x ^ (-α - 1) * x ^ (k : ℝ) = x ^ ((k : ℝ) - α - 1) := by
      rw [← Real.rpow_add hxpos]; ring_nf
    calc y ^ (-(k : ℝ)) * (x ^ ((k : ℝ) - α - 1) * Real.exp (-x))
        = x ^ (-α - 1) * ((x ^ (k : ℝ) * y ^ (-(k : ℝ))) * Real.exp (-x)) := by
          rw [← hpow]; ring
      _ = x ^ (-α - 1) * (x ^ (k : ℝ) / y ^ (k : ℝ) * Real.exp (-x)) := by
          rw [Real.rpow_neg hy.le, div_eq_mul_inv]
  refine ⟨hfun_u ▸ hcv.1.mpr hint_c, ?_⟩
  rw [← hfun_u, hcv.2]
  have hcongr : ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ (-α - 1) * h x =
      y ^ (-(k : ℝ)) *
        ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ ((k : ℝ) - α - 1) * Real.exp (-x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hxpos : 0 < x := lt_of_le_of_lt hc_pos hx
    simp only [h, div_pow, ← Real.rpow_natCast x, ← Real.rpow_natCast y]
    have hpow : x ^ (-α - 1) * x ^ (k : ℝ) = x ^ ((k : ℝ) - α - 1) := by
      rw [← Real.rpow_add hxpos]; ring_nf
    rw [← hpow, div_eq_mul_inv, Real.rpow_neg hy.le]
    ring
  rw [hcongr, ← mul_assoc, mul_assoc α, ← Real.rpow_add hy, ← sub_eq_add_neg]

/-- Upper bound for the truncated `k ≥ 1` Pareto moment. -/
theorem pareto_pos_moment_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k)
    {B : ℕ} (hB : 1 ≤ B) {y : ℝ} (hy : 0 < y) :
    (B : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
        paretoWeight α B u ^ k * Real.exp (-y * paretoWeight α B u) ≤
      α * Real.Gamma ((k : ℝ) - α) * y ^ (α - (k : ℝ)) := by
  rw [(pareto_pos_moment_integrableOn_and_eq hα0 hα1 hk hB hy).2]
  have hr_pos : 0 < (k : ℝ) - α := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have hint_0 : IntegrableOn (fun x : ℝ ↦ x ^ ((k : ℝ) - α - 1) * Real.exp (-x)) (Set.Ioi 0) := by
    simpa [mul_one] using integrableOn_rpow_mul_exp_neg_Ioi hr_pos zero_lt_one
  have hc_pos : 0 ≤ y * (B : ℝ) ^ (-1 / α) :=
    mul_nonneg hy.le (Real.rpow_nonneg (Nat.cast_nonneg B) _)
  have hmono : ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ ((k : ℝ) - α - 1) * Real.exp (-x) ≤
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((k : ℝ) - α - 1) * Real.exp (-x) :=
    setIntegral_mono_set hint_0 (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
      (Eventually.of_forall (Set.Ioi_subset_Ioi hc_pos))
  have hgam : ∫ x in Set.Ioi (0 : ℝ), x ^ ((k : ℝ) - α - 1) * Real.exp (-x) =
      Real.Gamma ((k : ℝ) - α) := by
    rw [Real.Gamma_eq_integral hr_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _
  calc α * y ^ (α - (k : ℝ)) *
          ∫ x in Set.Ioi (y * (B : ℝ) ^ (-1 / α)), x ^ ((k : ℝ) - α - 1) * Real.exp (-x)
      ≤ α * y ^ (α - (k : ℝ)) * Real.Gamma ((k : ℝ) - α) := by
        rw [← hgam]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = α * Real.Gamma ((k : ℝ) - α) * y ^ (α - (k : ℝ)) := by ring

/-- Asymptotic limit as `B → ∞` for the `k ≥ 1` Pareto moment:
`B * ∫ u in Ioo 0 1, paretoWeight α B u ^ k * exp (-y * paretoWeight α B u) → α Γ(k - α) y^(α - k)`.
-/
theorem tendsto_pareto_pos_moment {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k)
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun B : ℕ ↦
        (B : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          paretoWeight α B u ^ k * Real.exp (-y * paretoWeight α B u))
      atTop (𝓝 (α * Real.Gamma ((k : ℝ) - α) * y ^ (α - (k : ℝ)))) := by
  have hr_pos : 0 < (k : ℝ) - α := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have hint_0 : IntegrableOn (fun x : ℝ ↦ x ^ ((k : ℝ) - α - 1) * Real.exp (-x)) (Set.Ioi 0) := by
    simpa [mul_one] using integrableOn_rpow_mul_exp_neg_Ioi hr_pos zero_lt_one
  have hgam : ∫ x in Set.Ioi (0 : ℝ), x ^ ((k : ℝ) - α - 1) * Real.exp (-x) =
      Real.Gamma ((k : ℝ) - α) := by
    rw [Real.Gamma_eq_integral hr_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _
  let c : ℕ → ℝ := fun B ↦ y * (B : ℝ) ^ (-1 / α)
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    have hpow : Tendsto (fun B : ℕ ↦ (B : ℝ) ^ (-1 / α)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by positivity : 0 < 1 / α)).comp
        tendsto_natCast_atTop_atTop).congr fun B ↦ by simp [neg_div]
    simpa [c, mul_zero] using hpow.const_mul y
  have hint_tail : Tendsto (fun B : ℕ ↦
      ∫ x in Set.Ioi (c B), x ^ ((k : ℝ) - α - 1) * Real.exp (-x)) atTop
      (𝓝 (Real.Gamma ((k : ℝ) - α))) := by
    rw [← hgam]
    let F : ℕ → ℝ → ℝ := fun B x ↦
      Set.indicator (Set.Ioi (c B)) (fun t ↦ t ^ ((k : ℝ) - α - 1) * Real.exp (-t)) x
    have hF_lim : ∀ x ∈ Set.Ioi (0 : ℝ),
        Tendsto (fun B ↦ F B x) atTop (𝓝 (x ^ ((k : ℝ) - α - 1) * Real.exp (-x))) := by
      intro x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hc_lim.eventually (gt_mem_nhds hx)] with B hB
      simp [F, Set.indicator_of_mem (show x ∈ Set.Ioi (c B) from hB)]
    have hF_eq (B : ℕ) (hB : 1 ≤ B) :
        ∫ x in Set.Ioi (c B), x ^ ((k : ℝ) - α - 1) * Real.exp (-x) =
          ∫ x in Set.Ioi (0 : ℝ), F B x := by
      have hsub : Set.Ioi (c B) ⊆ Set.Ioi (0 : ℝ) :=
        Set.Ioi_subset_Ioi (mul_pos hy (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)).le
      dsimp only [F]
      rw [setIntegral_indicator (measurableSet_Ioi (a := c B)), Set.inter_eq_right.mpr hsub]
    have hdom := tendsto_integral_of_dominated_convergence
      (fun x : ℝ ↦ ‖x ^ ((k : ℝ) - α - 1) * Real.exp (-x)‖)
      (fun B ↦ hint_0.aestronglyMeasurable.indicator measurableSet_Ioi)
      hint_0.norm (fun B ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
        norm_indicator_le_norm_self _ _)
      (ae_restrict_of_forall_mem measurableSet_Ioi hF_lim)
    refine hdom.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with B hB
    exact (hF_eq B hB).symm
  have hmul : Tendsto (fun B : ℕ ↦
      α * y ^ (α - (k : ℝ)) *
        ∫ x in Set.Ioi (c B), x ^ ((k : ℝ) - α - 1) * Real.exp (-x))
      atTop (𝓝 (α * Real.Gamma ((k : ℝ) - α) * y ^ (α - (k : ℝ)))) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hint_tail.const_mul (α * y ^ (α - (k : ℝ)))
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with B hB
  exact (pareto_pos_moment_integrableOn_and_eq hα0 hα1 hk hB hy).2.symm

end ParetoWeights

/-! ### Binomial–exponential limit and CRP Gamma reduction -/

section CRPFactors

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t
  let s : Set ℝ := Set.Icc (-|u|) |u|
  have hderiv : ∀ t ∈ s, HasDerivAt f (1 / (1 + t) - 1) t := by
    intro t ht
    have ht_le : |t| ≤ 1 / 2 := (abs_le.mpr ⟨ht.1, ht.2⟩).trans hu
    have ht1 : 1 + t ≠ 0 := by linarith [(abs_le.mp ht_le).1]
    exact ((((hasDerivAt_id t).const_add 1).log ht1).sub (hasDerivAt_id t)).congr_deriv
      (by simp [one_div])
  have hbound : ∀ t ∈ s, ‖1 / (1 + t) - 1‖ ≤ 2 * |u| := by
    intro t ht
    have ht_le : |t| ≤ |u| := abs_le.mpr ⟨ht.1, ht.2⟩
    have ht_half : |t| ≤ 1 / 2 := ht_le.trans hu
    have h1t_pos : 0 < 1 + t := by linarith [(abs_le.mp ht_half).1]
    have h1t : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp ht_half).1]
    have hrew : 1 / (1 + t) - 1 = -t / (1 + t) := by
      field_simp [h1t_pos.ne']; ring
    rw [Real.norm_eq_abs, hrew, abs_div, abs_neg, abs_of_pos h1t_pos, div_le_iff₀ h1t_pos]
    calc |t| ≤ |u| := ht_le
      _ = 2 * |u| * (1 / 2) := by ring
      _ ≤ 2 * |u| * (1 + t) := mul_le_mul_of_nonneg_left h1t (by positivity)
  have hu_mem : u ∈ s := ⟨neg_abs_le u, le_abs_self u⟩
  have h0_mem : (0 : ℝ) ∈ s := ⟨neg_nonpos.mpr (abs_nonneg u), abs_nonneg u⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hderiv t ht).differentiableAt)
    (fun t ht ↦ by rw [(hderiv t ht).deriv]; exact hbound t ht)
    (convex_Icc (-|u|) |u|) h0_mem hu_mem
  simpa [f, Real.norm_eq_abs, sq_abs, mul_assoc, ← pow_two] using hmvt

/-- Binomial-to-exponential limit with shifted exponent: if `a B → c`, then
`(1 - a B / B) ^ (B - M) → exp (-c)`. -/
theorem tendsto_one_sub_div_pow_sub {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) (M : ℕ) :
    Tendsto (fun B : ℕ ↦ (1 - a B / (B : ℝ)) ^ (B - M)) atTop (𝓝 (Real.exp (-c))) := by
  have hexp_arg : Tendsto (fun B : ℕ ↦ ((B - M : ℕ) : ℝ) * Real.log (1 - a B / (B : ℝ)))
      atTop (𝓝 (-c)) := by
    have hdiv_lim : Tendsto (fun B : ℕ ↦ a B / (B : ℝ)) atTop (𝓝 0) :=
      ha.div_atTop tendsto_natCast_atTop_atTop
    have hdiff_lim : Tendsto (fun B : ℕ ↦
        ((B - M : ℕ) : ℝ) * Real.log (1 + (-a B / (B : ℝ))) + a B) atTop (𝓝 0) := by
      have hzero : Tendsto (fun B : ℕ ↦ (M : ℝ) * (|a B| / (B : ℝ)) + 2 * (a B) ^ 2 / (B : ℝ))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun B : ℕ ↦ (M : ℝ) * (|a B| / (B : ℝ))) atTop (𝓝 0) := by
          simpa using (ha.abs.div_atTop tendsto_natCast_atTop_atTop).const_mul (M : ℝ)
        have h2 : Tendsto (fun B : ℕ ↦ 2 * (a B) ^ 2 / (B : ℝ)) atTop (𝓝 0) :=
          ((ha.pow 2).const_mul 2).div_atTop tendsto_natCast_atTop_atTop
        simpa using h1.add h2
      have hbound : ∀ᶠ B : ℕ in atTop,
          |((B - M : ℕ) : ℝ) * Real.log (1 + (-a B / (B : ℝ))) + a B| ≤
            (M : ℝ) * (|a B| / (B : ℝ)) + 2 * (a B) ^ 2 / (B : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop (max M 1),
          hdiv_lim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
          with B hB hBall
        have hBM : M ≤ B := hB.trans' (le_max_left _ _)
        have hB1 : 1 ≤ B := hB.trans' (le_max_right _ _)
        have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
        have hu : |-a B / (B : ℝ)| ≤ 1 / 2 := by
          rw [neg_div, abs_neg]
          simpa [Real.dist_eq, sub_zero, abs_div, abs_of_pos hBp] using hBall.le
        have hlog := abs_log_one_add_sub_le hu
        have hcast : ((B - M : ℕ) : ℝ) = (B : ℝ) - (M : ℝ) := Nat.cast_sub hBM
        have hid : ((B - M : ℕ) : ℝ) * Real.log (1 + (-a B / (B : ℝ))) + a B =
            ((B : ℝ) - (M : ℝ)) * (Real.log (1 + (-a B / (B : ℝ))) - (-a B / (B : ℝ))) +
              (M : ℝ) * (a B / (B : ℝ)) := by
          rw [hcast]; field_simp [hBp.ne']; ring
        have hbm_nn : 0 ≤ (B : ℝ) - (M : ℝ) := by rw [← hcast]; positivity
        have hbm_le : (B : ℝ) - (M : ℝ) ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) M]
        have hbound_err : |((B : ℝ) - (M : ℝ)) *
            (Real.log (1 + (-a B / (B : ℝ))) - (-a B / (B : ℝ)))| ≤ 2 * (a B) ^ 2 / (B : ℝ) := by
          rw [abs_mul, abs_of_nonneg hbm_nn]
          calc ((B : ℝ) - (M : ℝ)) * |Real.log (1 + (-a B / (B : ℝ))) - (-a B / (B : ℝ))|
              ≤ (B : ℝ) * (2 * (-a B / (B : ℝ)) ^ 2) :=
                mul_le_mul hbm_le hlog (abs_nonneg _) hBp.le
            _ = 2 * (a B) ^ 2 / (B : ℝ) := by field_simp [hBp.ne']
        have hbound_m : |(M : ℝ) * (a B / (B : ℝ))| ≤ (M : ℝ) * (|a B| / (B : ℝ)) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M), abs_div, abs_of_pos hBp]
        rw [hid]
        exact (abs_add_le _ _).trans (by linarith)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hzero.neg) hzero
        (hbound.mono fun _ h ↦ (abs_le.mp h).1) (hbound.mono fun _ h ↦ (abs_le.mp h).2)
    simpa [sub_eq_add_neg, neg_div] using hdiff_lim.sub ha
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max M 1),
    (ha.div_atTop tendsto_natCast_atTop_atTop).eventually
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with B hB hBall
  have hB1 : 1 ≤ B := hB.trans' (le_max_right _ _)
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
  have hpos : 0 < 1 - a B / (B : ℝ) := by
    have hlt : |a B / (B : ℝ)| < 1 / 2 := by
      simpa [Real.dist_eq, sub_zero, abs_div, abs_of_pos hBp] using hBall
    linarith [(abs_lt.mp hlt).2]
  simp only [Function.comp_apply, ← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]

/-- Falling-factorial Gamma factor `∏ a ∈ Ico 1 d, (a - m)` for a CRP block of size `d ≥ 1`. -/
def crpBlockFactor (m : ℝ) (d : ℕ) : ℝ := ∏ a ∈ Finset.Ico 1 d, ((a : ℝ) - m)

/-- Definitional expansion of `crpBlockFactor`. -/
lemma crpBlockFactor_def (m : ℝ) (d : ℕ) :
    crpBlockFactor m d = ∏ a ∈ Finset.Ico 1 d, ((a : ℝ) - m) := rfl

@[simp, grind =] lemma crpBlockFactor_one (m : ℝ) : crpBlockFactor m 1 = 1 := by
  simp [crpBlockFactor_def]

lemma crpBlockFactor_succ {m : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    crpBlockFactor m (d + 1) = crpBlockFactor m d * ((d : ℝ) - m) := by
  simp only [crpBlockFactor_def, Finset.prod_Ico_succ_top hd]

/-- Gamma reduction for CRP blocks: `Γ(d - m) = Γ(1 - m) * crpBlockFactor m d` (`1 ≤ d`, `m < 1`).
-/
theorem Gamma_sub_eq_Gamma_one_sub_mul_crpBlockFactor {m : ℝ} (hm : m < 1) {d : ℕ} (hd : 1 ≤ d) :
    Real.Gamma ((d : ℝ) - m) = Real.Gamma (1 - m) * crpBlockFactor m d := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hne : (k : ℝ) - m ≠ 0 := by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      linarith
    rw [Nat.cast_succ, show (k : ℝ) + 1 - m = ((k : ℝ) - m) + 1 by ring,
      Real.Gamma_add_one hne, ih, crpBlockFactor_succ hk]
    ring

end CRPFactors

end ProbabilityTheory
