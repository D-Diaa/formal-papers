module

public import PaperLib.Probability.ParabolicSPDE.BesselCalculus
public import PaperLib.Probability.ParabolicSPDE.BesselResidual

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scalar Subordination Majorants and Gaussian Factorization for Bessel Duality Kernels

For `0 < s < 2`, this module establishes:

* `exists_besselDualitySubordinateWeight`: an explicit positive subordination majorant weight `m`
  for `|besselDualityKernel s|` with `e^a m(a) ≤ C min(a^{-s/2}, a^{-(1 + s/2)})`.
* `exists_besselKernel_conv_abs_besselDualityKernel_le`: pointwise scalar domination
  `∫ u, G_s(u) |R_s(x - u)| du ≤ C G_s(x)` away from `0` (and everywhere when `d = 0`).
* `heatKernel_mul_heatKernel_sub`, `integrable_norm_mul_heatKernel`,
  `integral_norm_mul_heatKernel`: exact Gaussian product factorization and first-moment scaling.
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Real ENNReal Convolution RealInnerProductSpace

namespace ProbabilityTheory

section MeasureHelpers

theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le (a := _)

theorem lintegral_Ioi_Ioi_add_eq (F : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2 (p.1 + p.2)) :
    ∫⁻ b in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ), F b a (a + b) =
      ∫⁻ w in Ioi (0 : ℝ), ∫⁻ b in Ioo (0 : ℝ) w, F b (w - b) w := by
  set G : ℝ × ℝ → ℝ≥0∞ := fun p =>
    if 0 < p.1 ∧ p.1 < p.2 then F p.1 (p.2 - p.1) p.2 else 0
  have hG_meas : Measurable G := by
    have hcomp : Measurable fun p : ℝ × ℝ => F p.1 (p.2 - p.1) p.2 := by
      have heq : (fun p : ℝ × ℝ => F p.1 (p.2 - p.1) p.2) =
          (fun q : ℝ × ℝ => F q.1 q.2 (q.1 + q.2)) ∘
            (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) := by
        ext p; simp [add_sub_cancel]
      rw [heq]
      exact hF.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    exact Measurable.ite hset hcomp measurable_const
  have hlhs : ∫⁻ b in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ), F b a (a + b) =
      ∫⁻ b : ℝ, ∫⁻ w : ℝ, G (b, w) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun b => ?_
    by_cases hb : 0 < b
    · rw [Set.indicator_of_mem hb, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_sub_right_eq_self _ b]
      refine lintegral_congr fun w => ?_
      by_cases hw : b < w
      · have hwb : 0 < w - b := sub_pos.2 hw
        rw [Set.indicator_of_mem hwb, sub_add_cancel]
        simp [G, hb, hw]
      · have hwb : ¬ (0 < w - b) := by linarith
        rw [Set.indicator_of_notMem hwb]
        simp [G, hw]
    · rw [Set.indicator_of_notMem hb]
      symm
      exact (lintegral_eq_zero_iff (hG_meas.comp (measurable_const.prodMk measurable_id))).2
        (Eventually.of_forall fun w => by simp [G, hb])
  have hrhs : ∫⁻ w in Ioi (0 : ℝ), ∫⁻ b in Ioo (0 : ℝ) w, F b (w - b) w =
      ∫⁻ w : ℝ, ∫⁻ b : ℝ, G (b, w) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun w => ?_
    by_cases hw : 0 < w
    · rw [Set.indicator_of_mem hw, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun b => ?_
      by_cases hb : 0 < b ∧ b < w
      · rw [Set.indicator_of_mem hb]; simp [G, hb]
      · rw [Set.indicator_of_notMem hb]; simp [G, hb]
    · rw [Set.indicator_of_notMem hw]
      symm
      exact (lintegral_eq_zero_iff (hG_meas.comp (measurable_id.prodMk measurable_const))).2
        (Eventually.of_forall fun b => by
          have hnot : ¬ (0 < b ∧ b < w) := fun h => hw (h.1.trans h.2)
          simp [G, hnot])
  rw [hlhs, hrhs, lintegral_lintegral_swap hG_meas.aemeasurable]

theorem integrableOn_Ioo_rpow {α a : ℝ} (hα : -1 < α) :
    IntegrableOn (fun t : ℝ => t ^ α) (Ioo 0 a) volume :=
  (intervalIntegral.intervalIntegrable_rpow' hα).1.mono_set Ioo_subset_Ioc_self

theorem integral_Ioo_rpow {α a : ℝ} (hα : -1 < α) (ha : 0 < a) :
    ∫ t in Ioo (0 : ℝ) a, t ^ α = a ^ (α + 1) / (α + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

theorem integrableOn_Ioo_sub_left {f : ℝ → ℝ} {w a b : ℝ}
    (hf : IntegrableOn f (Ioo (w - b) (w - a)) volume) :
    IntegrableOn (fun t : ℝ => f (w - t)) (Ioo a b) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioo]
  rw [← integrable_indicator_iff measurableSet_Ioo] at hf
  have hcomp := hf.comp_sub_left w
  refine hcomp.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : t ∈ Ioo a b
  · have hw : w - t ∈ Ioo (w - b) (w - a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem hw]
  · have hw : w - t ∉ Ioo (w - b) (w - a) :=
      fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hw]

theorem setIntegral_Ioo_sub_left (f : ℝ → ℝ) (w a b : ℝ) :
    ∫ t in Ioo a b, f (w - t) = ∫ u in Ioo (w - b) (w - a), f u := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_sub_left_eq_self _ volume w]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  by_cases hu : u ∈ Ioo (w - b) (w - a)
  · have hw : w - u ∈ Ioo a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hw, sub_sub_cancel]
  · have hw : w - u ∉ Ioo a b := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hw]

theorem integrableOn_Ioi_rpow_min {α β : ℝ} (hα : -1 < α) (hβ : β < -1) :
    IntegrableOn (fun t : ℝ => min (t ^ α) (t ^ β)) (Ioi 0) volume := by
  have hm : Measurable (fun t : ℝ => min (t ^ α) (t ^ β)) :=
    (measurable_id.pow_const α).min (measurable_id.pow_const β)
  have h1 : IntegrableOn (fun t : ℝ => min (t ^ α) (t ^ β)) (Ioo 0 1) volume := by
    refine (integrableOn_Ioo_rpow hα).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht.1.le _))]
    exact min_le_left _ _
  have h2 : IntegrableOn (fun t : ℝ => min (t ^ α) (t ^ β)) (Ici 1) volume := by
    have hi : IntegrableOn (fun t : ℝ => t ^ β) (Ici 1) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_Ioi_rpow_of_lt hβ zero_lt_one)
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := by linarith [Set.mem_Ici.1 ht]
    rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg ht0 _))]
    exact min_le_right _ _
  rw [show Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 from (Ioo_union_Ici_eq_Ioi zero_lt_one).symm]
  exact h1.union h2

theorem integral_Ioi_rpow_min_le {α β : ℝ} (hα : -1 < α) (hβ : β < -1) :
    ∫ t in Ioi (0 : ℝ), min (t ^ α) (t ^ β) ≤ (α + 1)⁻¹ + (-(β + 1))⁻¹ := by
  have hi := integrableOn_Ioi_rpow_min hα hβ
  have hunion : Ioo (0 : ℝ) 1 ∪ Ici 1 = Ioi 0 := Ioo_union_Ici_eq_Ioi zero_lt_one
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2 h1.2
  rw [← hunion, setIntegral_union hdisj measurableSet_Ici
    (hi.mono_set Ioo_subset_Ioi_self) (hi.mono_set (Ici_subset_Ioi.2 zero_lt_one))]
  have hp1 : ∫ t in Ioo (0 : ℝ) 1, min (t ^ α) (t ^ β) ≤ (α + 1)⁻¹ := by
    calc ∫ t in Ioo (0 : ℝ) 1, min (t ^ α) (t ^ β)
        ≤ ∫ t in Ioo (0 : ℝ) 1, t ^ α :=
          setIntegral_mono_on (hi.mono_set Ioo_subset_Ioi_self)
            (integrableOn_Ioo_rpow hα) measurableSet_Ioo fun t _ => min_le_left _ _
      _ = (α + 1)⁻¹ := by
          rw [integral_Ioo_rpow hα zero_lt_one, Real.one_rpow, one_div]
  have hp2 : ∫ t in Ici (1 : ℝ), min (t ^ α) (t ^ β) ≤ (-(β + 1))⁻¹ := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    calc ∫ t in Ioi (1 : ℝ), min (t ^ α) (t ^ β)
        ≤ ∫ t in Ioi (1 : ℝ), t ^ β :=
          setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi zero_le_one))
            (integrableOn_Ioi_rpow_of_lt hβ zero_lt_one) measurableSet_Ioi
            fun t _ => min_le_right _ _
      _ = (-(β + 1))⁻¹ := by
          rw [integral_Ioi_rpow_of_lt hβ zero_lt_one, Real.one_rpow, neg_div, ← div_neg, one_div]
  exact add_le_add hp1 hp2

theorem measurable_heatKernel_prod (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun p : ℝ × E => heatKernel p.1 p.2) := by
  have heq : (fun p : ℝ × E => heatKernel p.1 p.2) = fun p : ℝ × E =>
      (4 * π * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) := by ext p; exact heatKernel_apply p.1 p.2
  rw [heq]
  exact ((measurable_const.mul measurable_fst).pow_const _).mul
    (Real.continuous_exp.measurable.comp
      ((measurable_snd.norm.pow_const 2).neg.div (measurable_const.mul measurable_fst)))

end MeasureHelpers

section DualityWeights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def dualityWeight1 (s a : ℝ) : ℝ :=
  (Real.Gamma (1 - s / 2))⁻¹ * a ^ (-(s / 2)) * Real.exp (-(2 * a))

private noncomputable def dualityWeight2 (s a : ℝ) : ℝ :=
  ∫ b in Ioo (0 : ℝ) a, besselResidualWeight s b * dualityWeight1 s (a - b)

private theorem dualityWeight1_nonneg {s a : ℝ} (hs2 : s < 2) (ha : 0 < a) :
    0 ≤ dualityWeight1 s a := by
  have hG : 0 < Real.Gamma (1 - s / 2) := Real.Gamma_pos_of_pos (by linarith)
  dsimp only [dualityWeight1]; positivity

private theorem measurable_dualityWeight1 (s : ℝ) : Measurable (dualityWeight1 s) :=
  (measurable_const.mul (measurable_id.pow_const _)).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg)

private theorem exp_mul_dualityWeight1_le {s a : ℝ} (hs2 : s < 2) (ha : 0 < a) :
    Real.exp a * dualityWeight1 s a ≤
      (Real.Gamma (1 - s / 2))⁻¹ * min (a ^ (-(s / 2))) (a ^ (-(1 + s / 2))) := by
  have hG : 0 < Real.Gamma (1 - s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have heq : Real.exp a * dualityWeight1 s a =
      (Real.Gamma (1 - s / 2))⁻¹ * (a ^ (-(s / 2)) * Real.exp (-a)) := by
    dsimp only [dualityWeight1]
    rw [mul_left_comm (Real.exp a), mul_assoc, ← Real.exp_add]
    congr 3; ring
  rw [heq, mul_min_of_nonneg _ _ (inv_nonneg.2 hG.le)]
  refine le_min ?_ ?_
  · gcongr
    exact mul_le_of_le_one_right (Real.rpow_nonneg ha.le _) (Real.exp_le_one_iff.2 (by linarith))
  · gcongr
    have hae : a * Real.exp (-a) ≤ 1 := by
      have h1 : a ≤ Real.exp a := le_trans (by linarith) (Real.add_one_le_exp a)
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos a)).2 h1
    have hpow : a ^ (-(1 + s / 2)) = a ^ (-(s / 2)) * a⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 1; ring
    rw [hpow]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha.le _)
    have hae' : Real.exp (-a) ≤ 1 / a := (le_div_iff₀' ha).2 hae
    simpa [one_div] using hae'

private theorem integrableOn_exp_mul_dualityWeight1 {s : ℝ} (hs2 : s < 2) :
    IntegrableOn (fun a : ℝ => Real.exp a * dualityWeight1 s a) (Ioi 0) volume := by
  have h1 := (integrableOn_Ioi_rpow_mul_exp_neg_mul (α := 1 - s / 2) (c := 1)
    (by linarith) zero_lt_one).const_mul (Real.Gamma (1 - s / 2))⁻¹
  refine IntegrableOn.congr_fun h1 (fun a _ => ?_) measurableSet_Ioi
  dsimp only [dualityWeight1]
  rw [show 1 - s / 2 - 1 = -(s / 2) by ring, one_mul, mul_left_comm (Real.exp a),
    mul_assoc, ← Real.exp_add]
  congr 3; ring

private theorem integral_exp_mul_dualityWeight1 {s : ℝ} (hs2 : s < 2) :
    ∫ a in Ioi (0 : ℝ), Real.exp a * dualityWeight1 s a = 1 := by
  have hGne : Real.Gamma (1 - s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcongr : ∫ a in Ioi (0 : ℝ), Real.exp a * dualityWeight1 s a =
      (Real.Gamma (1 - s / 2))⁻¹ *
        ∫ a in Ioi (0 : ℝ), a ^ ((1 - s / 2) - 1) * Real.exp (-(1 * a)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    dsimp only [dualityWeight1]
    rw [show 1 - s / 2 - 1 = -(s / 2) by ring, one_mul,
      mul_left_comm (Real.exp a), mul_assoc, ← Real.exp_add]
    congr 3; ring
  rw [hcongr, integral_Ioi_rpow_mul_exp_neg_mul (by linarith) zero_lt_one, Real.one_rpow, one_mul,
    inv_mul_cancel₀ hGne]

private theorem integrableOn_dualityWeight2_inner {s a : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    IntegrableOn (fun b : ℝ => besselResidualWeight s b * dualityWeight1 s (a - b))
      (Ioo 0 a) volume := by
  have hG : 0 < Real.Gamma (1 - s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hdom : IntegrableOn (fun b : ℝ => ((s / 2) * (Real.Gamma (1 - s / 2))⁻¹) *
      (a - b) ^ (-(s / 2))) (Ioo 0 a) volume := by
    have hr : IntegrableOn (fun t : ℝ => t ^ (-(s / 2))) (Ioo (a - a) (a - 0)) volume := by
      simpa [sub_self, sub_zero] using integrableOn_Ioo_rpow (α := -(s / 2)) (a := a) (by linarith)
    exact (integrableOn_Ioo_sub_left hr).const_mul _
  have hmeas : Measurable (fun b : ℝ => besselResidualWeight s b * dualityWeight1 s (a - b)) :=
    (stronglyMeasurable_besselResidualWeight s).measurable.mul
      ((measurable_dualityWeight1 s).comp (measurable_const.sub measurable_id))
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
  have hab : 0 < a - b := sub_pos.2 hb.2
  rw [Real.norm_of_nonneg (mul_nonneg (besselResidualWeight_nonneg hs0 hs2)
    (dualityWeight1_nonneg hs2 hab))]
  have hw := (besselResidualWeight_le_exp hs0 hs2 hb.1.le).trans
    (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by linarith [hb.1])))
  have hd : dualityWeight1 s (a - b) ≤ (Real.Gamma (1 - s / 2))⁻¹ * (a - b) ^ (-(s / 2)) := by
    dsimp only [dualityWeight1]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith))
  calc besselResidualWeight s b * dualityWeight1 s (a - b)
      ≤ (s / 2) * ((Real.Gamma (1 - s / 2))⁻¹ * (a - b) ^ (-(s / 2))) :=
        mul_le_mul hw hd (dualityWeight1_nonneg hs2 hab) (by linarith)
    _ = ((s / 2) * (Real.Gamma (1 - s / 2))⁻¹) * (a - b) ^ (-(s / 2)) := by ring

private theorem dualityWeight2_nonneg {s a : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    0 ≤ dualityWeight2 s a :=
  setIntegral_nonneg measurableSet_Ioo fun _ hb =>
    mul_nonneg (besselResidualWeight_nonneg hs0 hs2) (dualityWeight1_nonneg hs2 (sub_pos.2 hb.2))

private theorem measurable_dualityWeight2 (s : ℝ) : Measurable (dualityWeight2 s) := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      if p.2 ∈ Ioo (0 : ℝ) p.1 then
        besselResidualWeight s p.2 * dualityWeight1 s (p.1 - p.2)
      else 0) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    have hf : Measurable (fun p : ℝ × ℝ =>
        besselResidualWeight s p.2 * dualityWeight1 s (p.1 - p.2)) :=
      ((stronglyMeasurable_besselResidualWeight s).measurable.comp measurable_snd).mul
        ((measurable_dualityWeight1 s).comp (measurable_fst.sub measurable_snd))
    exact Measurable.ite hset hf measurable_const
  have heq : dualityWeight2 s = fun a =>
      ∫ b : ℝ, if b ∈ Ioo (0 : ℝ) a then
        besselResidualWeight s b * dualityWeight1 s (a - b) else 0 := by
    ext a; rw [dualityWeight2, ← integral_indicator measurableSet_Ioo]
    congr 1; ext b; simp [Set.indicator]
  rw [heq]
  exact hmeas.stronglyMeasurable.integral_prod_right.measurable

private theorem exists_exp_mul_dualityWeight2_le {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a →
      Real.exp a * dualityWeight2 s a ≤ C * min (a ^ (-(s / 2))) (a ^ (-(1 + s / 2))) := by
  obtain ⟨Cw, hCw, hCw_bd⟩ := exists_besselResidualWeight_le_rpow_exp hs0 hs2
  set C₁ : ℝ := (Real.Gamma (1 - s / 2))⁻¹
  have hC1 : 0 < C₁ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith))
  set B₁ : ℝ := C₁ * 2 ^ (s / 2) + s / 2
  set B₂ : ℝ := (C₁ + Cw) * 2 ^ (1 + s / 2)
  set C : ℝ := max B₁ B₂
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left B₁ B₂)
  refine ⟨C, hC, fun a ha => ?_⟩
  have hint : IntegrableOn (fun b : ℝ =>
      (Real.exp b * besselResidualWeight s b) * (Real.exp (a - b) * dualityWeight1 s (a - b)))
      (Ioo 0 a) volume := by
    refine IntegrableOn.congr_fun
      ((integrableOn_dualityWeight2_inner hs0 hs2).const_mul (Real.exp a))
      (fun b _ => ?_) measurableSet_Ioo
    have hexp : Real.exp a = Real.exp b * Real.exp (a - b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hrew : Real.exp a * dualityWeight2 s a =
      ∫ b in Ioo (0 : ℝ) a,
        (Real.exp b * besselResidualWeight s b) *
          (Real.exp (a - b) * dualityWeight1 s (a - b)) := by
    rw [dualityWeight2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
    have hexp : Real.exp a = Real.exp b * Real.exp (a - b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hsplit : Real.exp a * dualityWeight2 s a =
      (∫ b in Ioo (0 : ℝ) (a / 2),
        (Real.exp b * besselResidualWeight s b) *
          (Real.exp (a - b) * dualityWeight1 s (a - b))) +
      (∫ b in Ico (a / 2) a,
        (Real.exp b * besselResidualWeight s b) *
          (Real.exp (a - b) * dualityWeight1 s (a - b))) := by
    rw [hrew]
    have hunion : Ioo (0 : ℝ) (a / 2) ∪ Ico (a / 2) a = Ioo 0 a :=
      Ioo_union_Ico_eq_Ioo (half_pos ha) (half_lt_self ha).le
    have hdisj : Disjoint (Ioo (0 : ℝ) (a / 2)) (Ico (a / 2) a) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2.1 h1.2
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico
      (hint.mono_set (Ioo_subset_Ioo_right (half_lt_self ha).le))
      (hint.mono_set (Ico_subset_Ioo_left (half_pos ha)))]
  have hw_int : IntegrableOn (fun b : ℝ => Real.exp b * besselResidualWeight s b)
      (Ioi 0) volume := by
    have hm_dom : Measurable (fun b : ℝ => min (s / 2) (Cw * b ^ (-(1 + s / 2)))) :=
      measurable_const.min (measurable_const.mul (measurable_id.pow_const _))
    have hdom : IntegrableOn (fun b : ℝ => min (s / 2) (Cw * b ^ (-(1 + s / 2))))
        (Ioi 0) volume := by
      have h1 : IntegrableOn (fun b : ℝ => min (s / 2) (Cw * b ^ (-(1 + s / 2))))
          (Ioo 0 1) volume := by
        refine (integrableOn_const (C := s / 2) (hs := measure_Ioo_lt_top.ne)).mono'
          hm_dom.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
        rw [Real.norm_of_nonneg (le_min (by linarith) (by have := hb.1.le; positivity))]
        exact min_le_left _ _
      have h2 : IntegrableOn (fun b : ℝ => min (s / 2) (Cw * b ^ (-(1 + s / 2))))
          (Ici 1) volume := by
        have hi : IntegrableOn (fun b : ℝ => Cw * b ^ (-(1 + s / 2))) (Ici 1) volume :=
          (integrableOn_Ici_iff_integrableOn_Ioi).2
            ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul Cw)
        refine hi.mono' hm_dom.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with b hb
        have hb0 : 0 ≤ b := by linarith [Set.mem_Ici.1 hb]
        rw [Real.norm_of_nonneg (le_min (by linarith) (by positivity))]
        exact min_le_right _ _
      rw [show Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 from (Ioo_union_Ici_eq_Ioi zero_lt_one).symm]
      exact h1.union h2
    refine hdom.mono'
      (Real.continuous_exp.measurable.mul
        (stronglyMeasurable_besselResidualWeight s).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : 0 < b)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos b).le (besselResidualWeight_nonneg hs0 hs2))]
    refine le_min ?_ ?_
    · calc Real.exp b * besselResidualWeight s b
          ≤ Real.exp b * ((s / 2) * Real.exp (-b)) :=
            mul_le_mul_of_nonneg_left (besselResidualWeight_le_exp hs0 hs2 hb.le)
              (Real.exp_pos b).le
        _ = s / 2 := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · calc Real.exp b * besselResidualWeight s b
          ≤ Real.exp b * (Cw * b ^ (-(1 + s / 2)) * Real.exp (-b)) :=
            mul_le_mul_of_nonneg_left (hCw_bd b hb) (Real.exp_pos b).le
        _ = Cw * b ^ (-(1 + s / 2)) := by
            rw [mul_left_comm, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hd_int := integrableOn_exp_mul_dualityWeight1 hs2
  have h1_bound : ∀ (γ : ℝ), (∀ t : ℝ, 0 < t →
        Real.exp t * dualityWeight1 s t ≤ C₁ * t ^ (-γ)) → 0 < γ →
      ∫ b in Ioo (0 : ℝ) (a / 2),
          (Real.exp b * besselResidualWeight s b) *
            (Real.exp (a - b) * dualityWeight1 s (a - b)) ≤
        C₁ * 2 ^ γ * a ^ (-γ) := fun γ hγ hγ0 => by
    have hpt : ∀ b ∈ Ioo (0 : ℝ) (a / 2),
        (Real.exp b * besselResidualWeight s b) *
            (Real.exp (a - b) * dualityWeight1 s (a - b)) ≤
          (C₁ * 2 ^ γ * a ^ (-γ)) * (Real.exp b * besselResidualWeight s b) := fun b hb => by
      have hab : a / 2 ≤ a - b := by linarith [hb.2]
      have hpow : (a - b) ^ (-γ) ≤ 2 ^ γ * a ^ (-γ) := by
        calc (a - b) ^ (-γ)
            ≤ (a / 2) ^ (-γ) := Real.rpow_le_rpow_of_nonpos (half_pos ha) hab (by linarith)
          _ = 2 ^ γ * a ^ (-γ) := by
              rw [Real.div_rpow ha.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
                mul_comm]
      have hd := (hγ (a - b) (by linarith)).trans (mul_le_mul_of_nonneg_left hpow hC1.le)
      have hwnn : 0 ≤ Real.exp b * besselResidualWeight s b :=
        mul_nonneg (Real.exp_pos b).le (besselResidualWeight_nonneg hs0 hs2)
      calc (Real.exp b * besselResidualWeight s b) *
              (Real.exp (a - b) * dualityWeight1 s (a - b))
          ≤ (Real.exp b * besselResidualWeight s b) * (C₁ * (2 ^ γ * a ^ (-γ))) := by gcongr
        _ = (C₁ * 2 ^ γ * a ^ (-γ)) * (Real.exp b * besselResidualWeight s b) := by ring
    calc ∫ b in Ioo (0 : ℝ) (a / 2),
            (Real.exp b * besselResidualWeight s b) *
              (Real.exp (a - b) * dualityWeight1 s (a - b))
        ≤ ∫ b in Ioo (0 : ℝ) (a / 2),
            (C₁ * 2 ^ γ * a ^ (-γ)) * (Real.exp b * besselResidualWeight s b) :=
          setIntegral_mono_on (hint.mono_set (Ioo_subset_Ioo_right (half_lt_self ha).le))
            ((hw_int.mono_set Ioo_subset_Ioi_self).const_mul _) measurableSet_Ioo hpt
      _ ≤ ∫ b in Ioi (0 : ℝ),
            (C₁ * 2 ^ γ * a ^ (-γ)) * (Real.exp b * besselResidualWeight s b) :=
          setIntegral_mono_set (hw_int.const_mul _)
            ((ae_restrict_mem measurableSet_Ioi).mono fun b _ =>
              mul_nonneg (by positivity)
                (mul_nonneg (Real.exp_pos b).le (besselResidualWeight_nonneg hs0 hs2)))
            Ioo_subset_Ioi_self.eventuallySubset
      _ = C₁ * 2 ^ γ * a ^ (-γ) := by
          rw [integral_const_mul, integral_exp_mul_besselResidualWeight hs0 hs2, mul_one]
  have h2_bound : ∀ (M : ℝ), 0 ≤ M →
      (∀ b ∈ Ioo (a / 2) a, Real.exp b * besselResidualWeight s b ≤ M) →
      ∫ b in Ico (a / 2) a,
          (Real.exp b * besselResidualWeight s b) *
            (Real.exp (a - b) * dualityWeight1 s (a - b)) ≤ M := fun M hM hM_bd => by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioo]
    have hd_sub : IntegrableOn (fun b : ℝ => Real.exp (a - b) * dualityWeight1 s (a - b))
        (Ioo (a / 2) a) volume := by
      refine integrableOn_Ioo_sub_left (f := fun t => Real.exp t * dualityWeight1 s t) ?_
      rw [sub_self, show a - a / 2 = a / 2 by ring]
      exact hd_int.mono_set Ioo_subset_Ioi_self
    calc ∫ b in Ioo (a / 2) a,
            (Real.exp b * besselResidualWeight s b) *
              (Real.exp (a - b) * dualityWeight1 s (a - b))
        ≤ ∫ b in Ioo (a / 2) a, M * (Real.exp (a - b) * dualityWeight1 s (a - b)) :=
          setIntegral_mono_on (hint.mono_set (Ioo_subset_Ioo_left (half_pos ha).le))
            (hd_sub.const_mul M) measurableSet_Ioo fun b hb =>
              mul_le_mul_of_nonneg_right (hM_bd b hb)
                (mul_nonneg (Real.exp_pos _).le (dualityWeight1_nonneg hs2 (sub_pos.2 hb.2)))
      _ = M * ∫ b in Ioo (a / 2) a, Real.exp (a - b) * dualityWeight1 s (a - b) :=
          integral_const_mul _ _
      _ = M * ∫ t in Ioo (0 : ℝ) (a / 2), Real.exp t * dualityWeight1 s t := by
          rw [setIntegral_Ioo_sub_left (fun t => Real.exp t * dualityWeight1 s t) a (a / 2) a,
            sub_self, show a - a / 2 = a / 2 by ring]
      _ ≤ M * ∫ t in Ioi (0 : ℝ), Real.exp t * dualityWeight1 s t :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hd_int
            ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) =>
              mul_nonneg (Real.exp_pos t).le (dualityWeight1_nonneg hs2 ht))
            Ioo_subset_Ioi_self.eventuallySubset) hM
      _ = M := by rw [integral_exp_mul_dualityWeight1 hs2, mul_one]
  rcases le_or_gt a 1 with ha1 | ha1
  · have hmin : min (a ^ (-(s / 2))) (a ^ (-(1 + s / 2))) = a ^ (-(s / 2)) :=
      min_eq_left (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith))
    rw [hmin, hsplit]
    have hp1 := h1_bound (s / 2)
      (fun t ht => (exp_mul_dualityWeight1_le hs2 ht).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hC1.le)) (half_pos hs0)
    have hp2 := h2_bound (s / 2) (by linarith) fun b hb => by
      have hb0 : 0 < b := lt_trans (half_pos ha) hb.1
      calc Real.exp b * besselResidualWeight s b
          ≤ Real.exp b * ((s / 2) * Real.exp (-b)) :=
            mul_le_mul_of_nonneg_left (besselResidualWeight_le_exp hs0 hs2 hb0.le)
              (Real.exp_pos b).le
        _ = s / 2 := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hone : (1 : ℝ) ≤ a ^ (-(s / 2)) := by
      rw [Real.rpow_neg ha.le, one_le_inv_iff₀]
      exact ⟨by positivity, Real.rpow_le_one ha.le ha1 (by linarith)⟩
    calc (∫ b in Ioo (0 : ℝ) (a / 2), _) + (∫ b in Ico (a / 2) a, _)
        ≤ C₁ * 2 ^ (s / 2) * a ^ (-(s / 2)) + s / 2 := add_le_add hp1 hp2
      _ ≤ C₁ * 2 ^ (s / 2) * a ^ (-(s / 2)) + (s / 2) * a ^ (-(s / 2)) := by
          gcongr; exact le_mul_of_one_le_right (by linarith) hone
      _ = B₁ * a ^ (-(s / 2)) := by dsimp only [B₁]; ring
      _ ≤ C * a ^ (-(s / 2)) := by gcongr; exact le_max_left _ _
  · have hmin : min (a ^ (-(s / 2))) (a ^ (-(1 + s / 2))) = a ^ (-(1 + s / 2)) :=
      min_eq_right (Real.rpow_le_rpow_of_exponent_le ha1.le (by linarith))
    rw [hmin, hsplit]
    have hp1 := h1_bound (1 + s / 2)
      (fun t ht => (exp_mul_dualityWeight1_le hs2 ht).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hC1.le)) (by linarith)
    have hp2 := h2_bound (Cw * 2 ^ (1 + s / 2) * a ^ (-(1 + s / 2))) (by positivity) fun b hb => by
      have hb0 : 0 < b := lt_trans (half_pos ha) hb.1
      have hpow : b ^ (-(1 + s / 2)) ≤ 2 ^ (1 + s / 2) * a ^ (-(1 + s / 2)) := by
        calc b ^ (-(1 + s / 2))
            ≤ (a / 2) ^ (-(1 + s / 2)) :=
              Real.rpow_le_rpow_of_nonpos (half_pos ha) hb.1.le (by linarith)
          _ = 2 ^ (1 + s / 2) * a ^ (-(1 + s / 2)) := by
              rw [Real.div_rpow ha.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
                mul_comm]
      calc Real.exp b * besselResidualWeight s b
          ≤ Real.exp b * (Cw * b ^ (-(1 + s / 2)) * Real.exp (-b)) :=
            mul_le_mul_of_nonneg_left (hCw_bd b hb0) (Real.exp_pos b).le
        _ = Cw * b ^ (-(1 + s / 2)) := by
            rw [mul_left_comm, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cw * (2 ^ (1 + s / 2) * a ^ (-(1 + s / 2))) := by gcongr
        _ = Cw * 2 ^ (1 + s / 2) * a ^ (-(1 + s / 2)) := by ring
    calc (∫ b in Ioo (0 : ℝ) (a / 2), _) + (∫ b in Ico (a / 2) a, _)
        ≤ C₁ * 2 ^ (1 + s / 2) * a ^ (-(1 + s / 2)) +
            Cw * 2 ^ (1 + s / 2) * a ^ (-(1 + s / 2)) := add_le_add hp1 hp2
      _ = B₂ * a ^ (-(1 + s / 2)) := by dsimp only [B₂]; ring
      _ ≤ C * a ^ (-(1 + s / 2)) := by gcongr; exact le_max_right _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ofReal_shiftedBesselKernel_two_le_lintegral {s : ℝ} (hs2 : s < 2) (y : E) :
    ENNReal.ofReal (shiftedBesselKernel 2 (2 - s) y) ≤
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (dualityWeight1 s a * heatKernel a y) := by
  rw [shiftedBesselKernel_def, ← integral_const_mul]
  have hcongr : ∫ a in Ioi (0 : ℝ), (Real.Gamma ((2 - s) / 2))⁻¹ *
        (a ^ ((2 - s) / 2 - 1) * Real.exp (-(2 * a)) * heatKernel a y) =
      ∫ a in Ioi (0 : ℝ), if 0 < a then (Real.Gamma ((2 - s) / 2))⁻¹ *
        (a ^ ((2 - s) / 2 - 1) * Real.exp (-(2 * a)) * heatKernel a y) else 0 :=
    setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [Set.mem_Ioi.1 ha]
  rw [hcongr]
  refine (ofReal_integral_le_lintegral (μ := volume.restrict (Ioi (0 : ℝ))) fun a => by
    split_ifs with ha
    · have hG : 0 < Real.Gamma ((2 - s) / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hK := heatKernel_pos ha y
      positivity
    · exact le_rfl).trans (setLIntegral_mono' measurableSet_Ioi fun a ha => ?_)
  simp only [Set.mem_Ioi.1 ha, ↓reduceIte]
  apply le_of_eq; congr 1; dsimp only [dualityWeight1]
  rw [show (2 - s) / 2 = 1 - s / 2 by ring, show (1 - s / 2) - 1 = -(s / 2) by ring]; ring

private theorem ofReal_abs_besselDualityKernel_le_lintegral {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (y : E) :
    ENNReal.ofReal |besselDualityKernel s y| ≤
      ∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal ((dualityWeight1 s a + dualityWeight2 s a) * heatKernel a y) := by
  have h1 := ofReal_shiftedBesselKernel_two_le_lintegral hs2 y
  have hmK := measurable_heatKernel_prod E
  have h2 : ENNReal.ofReal ((besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) y) ≤
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (dualityWeight2 s a * heatKernel a y) := by
    have hconv_nn : ∀ u : E,
        0 ≤ besselResidualKernel s u * shiftedBesselKernel 2 (2 - s) (y - u) :=
      fun u => mul_nonneg (besselResidualKernel_nonneg hs0 hs2 u)
        (shiftedBesselKernel_nonneg 2 (by linarith) (y - u))
    have hstep1 : ENNReal.ofReal ((besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) y) ≤
        ∫⁻ u : E, ENNReal.ofReal (besselResidualKernel s u) *
          ENNReal.ofReal (shiftedBesselKernel 2 (2 - s) (y - u)) := by
      have hconv : (besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) y =
          ∫ u : E, besselResidualKernel s u * shiftedBesselKernel 2 (2 - s) (y - u) := by
        simp [convolution_def]
      rw [hconv]
      refine (ofReal_integral_le_lintegral hconv_nn).trans (le_of_eq (lintegral_congr fun u => ?_))
      exact ENNReal.ofReal_mul (besselResidualKernel_nonneg hs0 hs2 u)
    have hP_le : ∀ u : E, ENNReal.ofReal (besselResidualKernel s u) ≤
        ∫⁻ b in Ioi (0 : ℝ),
          ENNReal.ofReal (besselResidualWeight s b * heatKernel b u) := fun u => by
      rw [besselResidualKernel_def]
      have hcongr : ∫ b in Ioi (0 : ℝ), besselResidualWeight s b * heatKernel b u =
          ∫ b in Ioi (0 : ℝ), if 0 < b then besselResidualWeight s b * heatKernel b u else 0 :=
        setIntegral_congr_fun measurableSet_Ioi fun b hb => by simp [Set.mem_Ioi.1 hb]
      rw [hcongr]
      refine (ofReal_integral_le_lintegral fun b => by
        split_ifs with hb
        · exact mul_nonneg (besselResidualWeight_nonneg hs0 hs2) (heatKernel_pos hb u).le
        · exact le_rfl).trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun b hb => by
          simp [Set.mem_Ioi.1 hb]))
    have hstep2 : ∫⁻ u : E, ENNReal.ofReal (besselResidualKernel s u) *
          ENNReal.ofReal (shiftedBesselKernel 2 (2 - s) (y - u)) ≤
        ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ),
          ENNReal.ofReal (besselResidualWeight s b * dualityWeight1 s c *
            heatKernel (c + b) y) := by
      have hm1 : Measurable (fun p : E × ℝ =>
          ENNReal.ofReal (besselResidualWeight s p.2 * heatKernel p.2 p.1)) :=
        (((stronglyMeasurable_besselResidualWeight s).measurable.comp measurable_snd).mul
          (hmK.comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
      have hm2 : Measurable (fun p : E × ℝ =>
          ENNReal.ofReal (dualityWeight1 s p.2 * heatKernel p.2 (y - p.1))) :=
        (((measurable_dualityWeight1 s).comp measurable_snd).mul
          (hmK.comp (measurable_snd.prodMk (measurable_const.sub measurable_fst)))).ennreal_ofReal
      calc ∫⁻ u : E, ENNReal.ofReal (besselResidualKernel s u) *
              ENNReal.ofReal (shiftedBesselKernel 2 (2 - s) (y - u))
          ≤ ∫⁻ u : E, (∫⁻ b in Ioi (0 : ℝ),
                ENNReal.ofReal (besselResidualWeight s b * heatKernel b u)) *
              (∫⁻ c in Ioi (0 : ℝ),
                ENNReal.ofReal (dualityWeight1 s c * heatKernel c (y - u))) :=
            lintegral_mono fun u => mul_le_mul' (hP_le u)
              (ofReal_shiftedBesselKernel_two_le_lintegral hs2 (y - u))
        _ = ∫⁻ u : E, ∫⁻ b in Ioi (0 : ℝ),
              ENNReal.ofReal (besselResidualWeight s b * heatKernel b u) *
                (∫⁻ c in Ioi (0 : ℝ),
                  ENNReal.ofReal (dualityWeight1 s c * heatKernel c (y - u))) := by
            refine lintegral_congr fun u => ?_
            have hmb : Measurable (fun b : ℝ =>
                ENNReal.ofReal (besselResidualWeight s b * heatKernel b u)) :=
              hm1.comp (measurable_const.prodMk measurable_id)
            exact (lintegral_mul_const _ hmb).symm
        _ = ∫⁻ b in Ioi (0 : ℝ), ∫⁻ u : E,
              ENNReal.ofReal (besselResidualWeight s b * heatKernel b u) *
                (∫⁻ c in Ioi (0 : ℝ),
                  ENNReal.ofReal (dualityWeight1 s c * heatKernel c (y - u))) := by
            have hm_outer : Measurable (fun p : E × ℝ =>
                ENNReal.ofReal (besselResidualWeight s p.2 * heatKernel p.2 p.1) *
                  ∫⁻ c in Ioi (0 : ℝ),
                    ENNReal.ofReal (dualityWeight1 s c * heatKernel c (y - p.1))) :=
              hm1.mul (hm2.lintegral_prod_right'.comp measurable_fst)
            exact lintegral_lintegral_swap hm_outer.aemeasurable
        _ = ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), ∫⁻ u : E,
              ENNReal.ofReal (besselResidualWeight s b * heatKernel b u) *
                ENNReal.ofReal (dualityWeight1 s c * heatKernel c (y - u)) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun b _ => ?_
            have hswap : ∫⁻ u : E,
                  ENNReal.ofReal (besselResidualWeight s b * heatKernel b u) *
                    (∫⁻ c in Ioi (0 : ℝ),
                      ENNReal.ofReal (dualityWeight1 s c * heatKernel c (y - u))) =
                ∫⁻ u : E, ∫⁻ c in Ioi (0 : ℝ),
                  ENNReal.ofReal (besselResidualWeight s b * heatKernel b u) *
                    ENNReal.ofReal (dualityWeight1 s c * heatKernel c (y - u)) := by
              refine lintegral_congr fun u => ?_
              exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
            rw [hswap]
            have hm_in : Measurable (fun p : E × ℝ =>
                ENNReal.ofReal (besselResidualWeight s b * heatKernel b p.1) *
                  ENNReal.ofReal (dualityWeight1 s p.2 * heatKernel p.2 (y - p.1))) :=
              (hm1.comp (measurable_fst.prodMk measurable_const)).mul hm2
            exact lintegral_lintegral_swap hm_in.aemeasurable
        _ = ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ),
              ENNReal.ofReal (besselResidualWeight s b * dualityWeight1 s c *
                heatKernel (c + b) y) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) => ?_
            refine setLIntegral_congr_fun measurableSet_Ioi fun c (hc : 0 < c) => ?_
            have hconv_eq : ∫⁻ u : E,
                  ENNReal.ofReal (besselResidualWeight s b * heatKernel b u) *
                    ENNReal.ofReal (dualityWeight1 s c * heatKernel c (y - u)) =
                ENNReal.ofReal (besselResidualWeight s b * dualityWeight1 s c) *
                  ∫⁻ u : E, ENNReal.ofReal (heatKernel b u * heatKernel c (y - u)) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun u => ?_
              rw [ENNReal.ofReal_mul (besselResidualWeight_nonneg hs0 hs2),
                ENNReal.ofReal_mul (dualityWeight1_nonneg hs2 hc),
                ENNReal.ofReal_mul (besselResidualWeight_nonneg hs0 hs2),
                ENNReal.ofReal_mul (heatKernel_pos hb u).le]
              ring
            rw [hconv_eq]
            have hKconv : ∫⁻ u : E, ENNReal.ofReal (heatKernel b u * heatKernel c (y - u)) =
                ENNReal.ofReal (heatKernel (c + b) y) := by
              have hint_K : Integrable (fun u : E => heatKernel b u * heatKernel c (y - u))
                  volume := by
                have hmeas_K : Measurable (fun u : E => heatKernel b u * heatKernel c (y - u)) :=
                  (hmK.comp (measurable_const.prodMk measurable_id)).mul
                    (hmK.comp (measurable_const.prodMk (measurable_const.sub measurable_id)))
                refine ((integrable_heatKernel hb).const_mul
                  ((4 * π * c) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mono'
                  hmeas_K.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
                rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos hb u).le
                  (heatKernel_pos hc (y - u)).le), mul_comm ((4 * π * c) ^ _)]
                refine mul_le_mul_of_nonneg_left ?_ (heatKernel_pos hb u).le
                rw [heatKernel_apply]
                exact mul_le_of_le_one_right (by positivity)
                  (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
                    (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
              rw [← ofReal_integral_eq_lintegral_ofReal hint_K (Eventually.of_forall fun u =>
                mul_nonneg (heatKernel_pos hb u).le (heatKernel_pos hc (y - u)).le)]
              have hkc := congr_fun (heatKernel_convolution_heatKernel (E := E) hb hc) y
              rw [add_comm c b]
              simpa [convolution_def] using congr_arg ENNReal.ofReal hkc
            rw [hKconv, ← ENNReal.ofReal_mul (mul_nonneg (besselResidualWeight_nonneg hs0 hs2)
              (dualityWeight1_nonneg hs2 hc))]
    have hstep3 : ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ),
          ENNReal.ofReal (besselResidualWeight s b * dualityWeight1 s c *
            heatKernel (c + b) y) =
        ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (dualityWeight2 s a * heatKernel a y) := by
      have hF_meas : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (besselResidualWeight s p.1 * dualityWeight1 s p.2 *
            heatKernel (p.1 + p.2) y)) :=
        ((((stronglyMeasurable_besselResidualWeight s).measurable.comp measurable_fst).mul
          ((measurable_dualityWeight1 s).comp measurable_snd)).mul
            (hmK.comp ((measurable_fst.add measurable_snd).prodMk measurable_const))).ennreal_ofReal
      rw [lintegral_Ioi_Ioi_add_eq
        (fun b c w => ENNReal.ofReal (besselResidualWeight s b * dualityWeight1 s c *
          heatKernel w y)) hF_meas]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
      rw [ENNReal.ofReal_mul (dualityWeight2_nonneg hs0 hs2), dualityWeight2,
        ofReal_integral_eq_lintegral_ofReal (integrableOn_dualityWeight2_inner hs0 hs2)
          ((ae_restrict_mem measurableSet_Ioo).mono fun b hb =>
            mul_nonneg (besselResidualWeight_nonneg hs0 hs2)
              (dualityWeight1_nonneg hs2 (sub_pos.2 hb.2))),
        ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (besselResidualWeight_nonneg hs0 hs2)
        (dualityWeight1_nonneg hs2 (sub_pos.2 hb.2)))]
    exact (hstep1.trans hstep2).trans (le_of_eq hstep3)
  have h2s : 0 < 2 - s := by linarith
  have hconv_nonneg : 0 ≤ (besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) y := by
    have hconv : (besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) y =
        ∫ u : E, besselResidualKernel s u * shiftedBesselKernel 2 (2 - s) (y - u) := by
      simp [convolution_def]
    rw [hconv]
    exact integral_nonneg fun u => mul_nonneg (besselResidualKernel_nonneg hs0 hs2 u)
      (shiftedBesselKernel_nonneg 2 h2s (y - u))
  have habs : |besselDualityKernel s y| ≤
      shiftedBesselKernel 2 (2 - s) y +
        (besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) y := by
    rw [besselDualityKernel_def]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (shiftedBesselKernel_nonneg 2 h2s y), abs_of_nonneg hconv_nonneg])
  have hm_add : Measurable (fun a : ℝ => ENNReal.ofReal (dualityWeight1 s a * heatKernel a y)) :=
    ((measurable_dualityWeight1 s).mul
      (hmK.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
  calc ENNReal.ofReal |besselDualityKernel s y|
      ≤ ENNReal.ofReal (shiftedBesselKernel 2 (2 - s) y +
          (besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) y) :=
        ENNReal.ofReal_le_ofReal habs
    _ = ENNReal.ofReal (shiftedBesselKernel 2 (2 - s) y) +
          ENNReal.ofReal ((besselResidualKernel s ⋆ shiftedBesselKernel 2 (2 - s)) y) :=
        ENNReal.ofReal_add (shiftedBesselKernel_nonneg 2 h2s y) hconv_nonneg
    _ ≤ (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (dualityWeight1 s a * heatKernel a y)) +
          (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (dualityWeight2 s a * heatKernel a y)) :=
        add_le_add h1 h2
    _ = ∫⁻ a in Ioi (0 : ℝ),
          (ENNReal.ofReal (dualityWeight1 s a * heatKernel a y) +
            ENNReal.ofReal (dualityWeight2 s a * heatKernel a y)) :=
        (lintegral_add_left hm_add _).symm
    _ = ∫⁻ a in Ioi (0 : ℝ),
          ENNReal.ofReal ((dualityWeight1 s a + dualityWeight2 s a) * heatKernel a y) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
        rw [← ENNReal.ofReal_add
          (mul_nonneg (dualityWeight1_nonneg hs2 ha) (heatKernel_pos ha y).le)
          (mul_nonneg (dualityWeight2_nonneg hs0 hs2) (heatKernel_pos ha y).le), add_mul]

end DualityWeights

/-- Existence of a positive measurable subordination weight dominating `|besselDualityKernel s|`
with `e^a m(a) ≤ C min(a^{-s/2}, a^{-(1 + s/2)})`. -/
theorem exists_besselDualitySubordinateWeight
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ (m : ℝ → ℝ) (C : ℝ), Measurable m ∧ (∀ a, 0 < a → 0 ≤ m a) ∧ 0 < C ∧
      (∀ a, 0 < a → Real.exp a * m a ≤ C * min (a ^ (-(s / 2))) (a ^ (-(1 + s / 2)))) ∧
      (∀ y : E, ENNReal.ofReal |besselDualityKernel s y| ≤
        ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a y)) := by
  obtain ⟨C₂, hC₂, hC₂_bd⟩ := exists_exp_mul_dualityWeight2_le hs0 hs2
  set C₁ : ℝ := (Real.Gamma (1 - s / 2))⁻¹
  have hC₁ : 0 < C₁ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨fun a => dualityWeight1 s a + dualityWeight2 s a, C₁ + C₂,
    (measurable_dualityWeight1 s).add (measurable_dualityWeight2 s),
    fun a ha => add_nonneg (dualityWeight1_nonneg hs2 ha) (dualityWeight2_nonneg hs0 hs2),
    add_pos hC₁ hC₂, fun a ha => ?_,
    fun y => ofReal_abs_besselDualityKernel_le_lintegral hs0 hs2 y⟩
  rw [mul_add, add_mul]
  exact add_le_add (exp_mul_dualityWeight1_le hs2 ha) (hC₂_bd a ha)

section ScalarMajorant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_Ioo_rpow_mul_min_le {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w →
      IntegrableOn (fun b : ℝ => b ^ (s / 2 - 1) *
        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) (Ioo 0 w) volume ∧
      ∫ b in Ioo (0 : ℝ) w, b ^ (s / 2 - 1) *
          min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
        C * w ^ (s / 2 - 1) := by
  set Imin : ℝ := (1 - s / 2)⁻¹ + (s / 2)⁻¹
  set C : ℝ := 2 * (s / 2)⁻¹ + 2 ^ (1 - s / 2) * Imin
  have hImin : 0 < Imin := add_pos (inv_pos.2 (by linarith)) (inv_pos.2 (half_pos hs0))
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun w hw => ?_⟩
  have hmeas : Measurable (fun b : ℝ => b ^ (s / 2 - 1) *
      min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) :=
    (measurable_id.pow_const _).mul
      (((measurable_const.sub measurable_id).pow_const _).min
        ((measurable_const.sub measurable_id).pow_const _))
  have h1_int : IntegrableOn (fun b : ℝ => b ^ (s / 2 - 1) *
      min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) (Ioo 0 (w / 2)) volume := by
    refine ((integrableOn_Ioo_rpow (α := s / 2 - 1) (a := w / 2) (by linarith)).const_mul
      ((w / 2) ^ (-(s / 2)))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
    have hwb : w / 2 ≤ w - b := by linarith [hb.2]
    have hnn : 0 ≤ min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) :=
      le_min (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hb.1.le _) hnn), mul_comm]
    refine mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ?_) (Real.rpow_nonneg hb.1.le _)
    exact Real.rpow_le_rpow_of_nonpos (half_pos hw) hwb (by linarith)
  have h2_dom : IntegrableOn (fun b : ℝ =>
      min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) (Ico (w / 2) w) volume := by
    rw [integrableOn_Ico_iff_integrableOn_Ioo]
    refine integrableOn_Ioo_sub_left
      (f := fun t => min (t ^ (-(s / 2))) (t ^ (-(1 + s / 2)))) ?_
    rw [sub_self, show w - w / 2 = w / 2 by ring]
    exact (integrableOn_Ioi_rpow_min (α := -(s / 2)) (β := -(1 + s / 2))
      (by linarith) (by linarith)).mono_set Ioo_subset_Ioi_self
  have h2_int : IntegrableOn (fun b : ℝ => b ^ (s / 2 - 1) *
      min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) (Ico (w / 2) w) volume := by
    refine (h2_dom.const_mul ((w / 2) ^ (s / 2 - 1))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with b hb
    have hb0 : 0 < b := lt_of_lt_of_le (half_pos hw) hb.1
    have hwb0 : 0 < w - b := sub_pos.2 hb.2
    have hnn : 0 ≤ min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) :=
      le_min (Real.rpow_nonneg hwb0.le _) (Real.rpow_nonneg hwb0.le _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hb0.le _) hnn)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (half_pos hw) hb.1 (by linarith)) hnn
  have hunion : Ioo (0 : ℝ) (w / 2) ∪ Ico (w / 2) w = Ioo 0 w :=
    Ioo_union_Ico_eq_Ioo (half_pos hw) (half_lt_self hw).le
  have hdisj : Disjoint (Ioo (0 : ℝ) (w / 2)) (Ico (w / 2) w) :=
    Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2.1 h1.2
  have hint : IntegrableOn (fun b : ℝ => b ^ (s / 2 - 1) *
      min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) (Ioo 0 w) volume := by
    rw [← hunion]; exact h1_int.union h2_int
  refine ⟨hint, ?_⟩
  rw [← hunion, setIntegral_union hdisj measurableSet_Ico h1_int h2_int]
  have hp1 : ∫ b in Ioo (0 : ℝ) (w / 2), b ^ (s / 2 - 1) *
        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
      2 * (s / 2)⁻¹ * w ^ (s / 2 - 1) := by
    rcases le_or_gt w 1 with hw1 | hw1
    · have hpt : ∀ b ∈ Ioo (0 : ℝ) (w / 2), b ^ (s / 2 - 1) *
          min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
          (w / 2) ^ (-(s / 2)) * b ^ (s / 2 - 1) := fun b hb => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
          (Real.rpow_le_rpow_of_nonpos (half_pos hw) (show w / 2 ≤ w - b by linarith [hb.2])
            (by linarith))) (Real.rpow_nonneg hb.1.le _)
      have h1 : (1 : ℝ) ≤ w ^ (s / 2 - 1) := by
        rw [show s / 2 - 1 = -(1 - s / 2) by ring, Real.rpow_neg hw.le, one_le_inv_iff₀]
        exact ⟨by positivity, Real.rpow_le_one hw.le hw1 (by linarith)⟩
      calc ∫ b in Ioo (0 : ℝ) (w / 2), _
          ≤ ∫ b in Ioo (0 : ℝ) (w / 2), (w / 2) ^ (-(s / 2)) * b ^ (s / 2 - 1) :=
            setIntegral_mono_on h1_int
              ((integrableOn_Ioo_rpow (α := s / 2 - 1) (by linarith)).const_mul _)
              measurableSet_Ioo hpt
        _ = (w / 2) ^ (-(s / 2)) * ((w / 2) ^ (s / 2) / (s / 2)) := by
            rw [integral_const_mul, integral_Ioo_rpow (by linarith) (half_pos hw),
              show s / 2 - 1 + 1 = s / 2 by ring]
        _ = (s / 2)⁻¹ := by
            rw [div_eq_mul_inv ((w / 2) ^ (s / 2)), ← mul_assoc, ← Real.rpow_add (half_pos hw),
              neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ 2 * (s / 2)⁻¹ * w ^ (s / 2 - 1) := by
            have hs_inv : 0 < (s / 2)⁻¹ := inv_pos.2 (half_pos hs0)
            nlinarith
    · have hpt : ∀ b ∈ Ioo (0 : ℝ) (w / 2), b ^ (s / 2 - 1) *
          min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
          (w / 2) ^ (-(1 + s / 2)) * b ^ (s / 2 - 1) := fun b hb => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (half_pos hw) (show w / 2 ≤ w - b by linarith [hb.2])
            (by linarith))) (Real.rpow_nonneg hb.1.le _)
      have hpow : w ^ (-(1 : ℝ)) ≤ w ^ (s / 2 - 1) :=
        Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith)
      calc ∫ b in Ioo (0 : ℝ) (w / 2), _
          ≤ ∫ b in Ioo (0 : ℝ) (w / 2), (w / 2) ^ (-(1 + s / 2)) * b ^ (s / 2 - 1) :=
            setIntegral_mono_on h1_int
              ((integrableOn_Ioo_rpow (α := s / 2 - 1) (by linarith)).const_mul _)
              measurableSet_Ioo hpt
        _ = (w / 2) ^ (-(1 + s / 2)) * ((w / 2) ^ (s / 2) / (s / 2)) := by
            rw [integral_const_mul, integral_Ioo_rpow (by linarith) (half_pos hw),
              show s / 2 - 1 + 1 = s / 2 by ring]
        _ = 2 * (s / 2)⁻¹ * w ^ (-(1 : ℝ)) := by
            rw [div_eq_mul_inv ((w / 2) ^ (s / 2)), ← mul_assoc, ← Real.rpow_add (half_pos hw),
              show -(1 + s / 2) + s / 2 = -(1 : ℝ) by ring, Real.rpow_neg_one,
              Real.rpow_neg_one, inv_div, div_eq_mul_inv]
            ring
        _ ≤ 2 * (s / 2)⁻¹ * w ^ (s / 2 - 1) := by gcongr
  have hp2 : ∫ b in Ico (w / 2) w, b ^ (s / 2 - 1) *
        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
      2 ^ (1 - s / 2) * Imin * w ^ (s / 2 - 1) := by
    have hcoef : (w / 2) ^ (s / 2 - 1) = 2 ^ (1 - s / 2) * w ^ (s / 2 - 1) := by
      rw [Real.div_rpow hw.le zero_le_two, show s / 2 - 1 = -(1 - s / 2) by ring,
        Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    calc ∫ b in Ico (w / 2) w, _
        ≤ ∫ b in Ico (w / 2) w, (w / 2) ^ (s / 2 - 1) *
            min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) :=
          setIntegral_mono_on h2_int (h2_dom.const_mul _) measurableSet_Ico fun b hb =>
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (half_pos hw) hb.1 (by linarith))
              (le_min (Real.rpow_nonneg (sub_nonneg.2 hb.2.le) _)
                (Real.rpow_nonneg (sub_nonneg.2 hb.2.le) _))
      _ = (w / 2) ^ (s / 2 - 1) * ∫ b in Ioo (w / 2) w,
            min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) := by
          rw [integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioo]
      _ = (w / 2) ^ (s / 2 - 1) * ∫ t in Ioo (0 : ℝ) (w / 2),
            min (t ^ (-(s / 2))) (t ^ (-(1 + s / 2))) := by
          rw [setIntegral_Ioo_sub_left (fun t => min (t ^ (-(s / 2))) (t ^ (-(1 + s / 2))))
            w (w / 2) w, sub_self, show w - w / 2 = w / 2 by ring]
      _ ≤ (w / 2) ^ (s / 2 - 1) * ∫ t in Ioi (0 : ℝ),
            min (t ^ (-(s / 2))) (t ^ (-(1 + s / 2))) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set
              (integrableOn_Ioi_rpow_min (α := -(s / 2)) (β := -(1 + s / 2))
                (by linarith) (by linarith))
              ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) =>
                le_min (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _))
              Ioo_subset_Ioi_self.eventuallySubset)
            (Real.rpow_nonneg (half_pos hw).le _)
      _ ≤ (w / 2) ^ (s / 2 - 1) * Imin := by
          gcongr
          have h := integral_Ioi_rpow_min_le (α := -(s / 2)) (β := -(1 + s / 2))
            (by linarith) (by linarith)
          simpa only [Imin, show -(s / 2) + 1 = 1 - s / 2 by ring,
            show -(-(1 + s / 2) + 1) = s / 2 by ring] using h
      _ = 2 ^ (1 - s / 2) * Imin * w ^ (s / 2 - 1) := by rw [hcoef]; ring
  calc (∫ b in Ioo (0 : ℝ) (w / 2), _) + (∫ b in Ico (w / 2) w, _)
      ≤ 2 * (s / 2)⁻¹ * w ^ (s / 2 - 1) + 2 ^ (1 - s / 2) * Imin * w ^ (s / 2 - 1) :=
        add_le_add hp1 hp2
    _ = C * w ^ (s / 2 - 1) := by dsimp only [C]; ring

end ScalarMajorant

/-- Scalar subordination domination: for `0 < s < 2`,
`∫ u, G_s(u) |R_s(x - u)| du ≤ C G_s(x)` at every `x ≠ 0` (and everywhere when `d = 0`). -/
theorem exists_besselKernel_conv_abs_besselDualityKernel_le
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, x ≠ 0 ∨ Module.finrank ℝ E = 0 →
      Integrable (fun u : E => besselKernel s u * |besselDualityKernel s (x - u)|) volume ∧
      ∫ u : E, besselKernel s u * |besselDualityKernel s (x - u)| ≤ C * besselKernel s x := by
  obtain ⟨m, Cm, hm_meas, hm_nn, hCm, hm_bd, hm_dom⟩ :=
    exists_besselDualitySubordinateWeight E hs0 hs2
  obtain ⟨Ca, hCa, ha_bd⟩ := integral_Ioo_rpow_mul_min_le hs0 hs2
  set C : ℝ := Cm * Ca
  have hC : 0 < C := mul_pos hCm hCa
  refine ⟨C, hC, fun x hx => ?_⟩
  have hmK := measurable_heatKernel_prod E
  set W : ℝ → ℝ := fun b => (Real.Gamma (s / 2))⁻¹ * (b ^ (s / 2 - 1) * Real.exp (-b))
  have hW_meas : Measurable W :=
    measurable_const.mul ((measurable_id.pow_const _).mul
      (Real.continuous_exp.measurable.comp measurable_neg))
  have hW_nn : ∀ b : ℝ, 0 < b → 0 ≤ W b := fun b hb => by
    have hG : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs0)
    dsimp only [W]; positivity
  have hG_le : ∀ u : E, ENNReal.ofReal (besselKernel s u) ≤
      ∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (W b * heatKernel b u) := fun u => by
    rw [besselKernel_def, ← integral_const_mul]
    have hcongr : ∫ b in Ioi (0 : ℝ), (Real.Gamma (s / 2))⁻¹ *
          (b ^ (s / 2 - 1) * Real.exp (-b) * heatKernel b u) =
        ∫ b in Ioi (0 : ℝ), if 0 < b then W b * heatKernel b u else 0 :=
      setIntegral_congr_fun measurableSet_Ioi fun b hb => by
        simp only [Set.mem_Ioi.1 hb, ↓reduceIte, W]; ring
    rw [hcongr]
    refine (ofReal_integral_le_lintegral fun b => by
      split_ifs with hb
      · exact mul_nonneg (hW_nn b hb) (heatKernel_pos hb u).le
      · exact le_rfl).trans
        (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun b hb => by simp [Set.mem_Ioi.1 hb]))
  have hm1 : Measurable (fun p : E × ℝ => ENNReal.ofReal (W p.2 * heatKernel p.2 p.1)) :=
    ENNReal.measurable_ofReal.comp ((hW_meas.comp measurable_snd).mul
      (hmK.comp (measurable_snd.prodMk measurable_fst)))
  have hm2 : Measurable (fun p : E × ℝ => ENNReal.ofReal (m p.2 * heatKernel p.2 (x - p.1))) :=
    ENNReal.measurable_ofReal.comp ((hm_meas.comp measurable_snd).mul
      (hmK.comp (measurable_snd.prodMk (measurable_const.sub measurable_fst))))
  have hlint : ∫⁻ u : E, ENNReal.ofReal (besselKernel s u * |besselDualityKernel s (x - u)|) ≤
      ENNReal.ofReal (C * besselKernel s x) := by
    calc ∫⁻ u : E, ENNReal.ofReal (besselKernel s u * |besselDualityKernel s (x - u)|)
        = ∫⁻ u : E, ENNReal.ofReal (besselKernel s u) *
            ENNReal.ofReal |besselDualityKernel s (x - u)| :=
          lintegral_congr fun u => ENNReal.ofReal_mul (besselKernel_nonneg hs0 u)
      _ ≤ ∫⁻ u : E, (∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (W b * heatKernel b u)) *
            (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a (x - u))) :=
          lintegral_mono fun u => mul_le_mul' (hG_le u) (hm_dom (x - u))
      _ = ∫⁻ u : E, ∫⁻ b in Ioi (0 : ℝ),
            ENNReal.ofReal (W b * heatKernel b u) *
              ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a (x - u)) := by
          refine lintegral_congr fun u => ?_
          exact (lintegral_mul_const _ (hm1.comp (measurable_const.prodMk measurable_id))).symm
      _ = ∫⁻ b in Ioi (0 : ℝ), ∫⁻ u : E,
            ENNReal.ofReal (W b * heatKernel b u) *
              ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a (x - u)) := by
          have hm_out : Measurable (fun p : E × ℝ =>
              ENNReal.ofReal (W p.2 * heatKernel p.2 p.1) *
                ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a (x - p.1))) :=
            hm1.mul (hm2.lintegral_prod_right'.comp measurable_fst)
          exact lintegral_lintegral_swap hm_out.aemeasurable
      _ = ∫⁻ b in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ), ∫⁻ u : E,
            ENNReal.ofReal (W b * heatKernel b u) *
              ENNReal.ofReal (m a * heatKernel a (x - u)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun b _ => ?_
          have hswap : ∫⁻ u : E, ENNReal.ofReal (W b * heatKernel b u) *
                (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a (x - u))) =
              ∫⁻ u : E, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (W b * heatKernel b u) *
                ENNReal.ofReal (m a * heatKernel a (x - u)) := by
            refine lintegral_congr fun u => ?_
            exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
          rw [hswap]
          have hm_in : Measurable (fun p : E × ℝ =>
              ENNReal.ofReal (W b * heatKernel b p.1) *
                ENNReal.ofReal (m p.2 * heatKernel p.2 (x - p.1))) :=
            (hm1.comp (measurable_fst.prodMk measurable_const)).mul hm2
          exact lintegral_lintegral_swap hm_in.aemeasurable
      _ = ∫⁻ b in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ),
            ENNReal.ofReal (W b * m a * heatKernel (a + b) x) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) => ?_
          refine setLIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
          have hpull : ∫⁻ u : E, ENNReal.ofReal (W b * heatKernel b u) *
                ENNReal.ofReal (m a * heatKernel a (x - u)) =
              ENNReal.ofReal (W b * m a) *
                ∫⁻ u : E, ENNReal.ofReal (heatKernel b u * heatKernel a (x - u)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun u => ?_
            rw [ENNReal.ofReal_mul (hW_nn b hb), ENNReal.ofReal_mul (hm_nn a ha),
              ENNReal.ofReal_mul (hW_nn b hb), ENNReal.ofReal_mul (heatKernel_pos hb u).le]
            ring
          rw [hpull]
          have hint_K : Integrable (fun u : E => heatKernel b u * heatKernel a (x - u)) volume := by
            have hmeas_K : Measurable (fun u : E => heatKernel b u * heatKernel a (x - u)) :=
              (hmK.comp (measurable_const.prodMk measurable_id)).mul
                (hmK.comp (measurable_const.prodMk (measurable_const.sub measurable_id)))
            refine ((integrable_heatKernel hb).const_mul
              ((4 * π * a) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mono'
              hmeas_K.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos hb u).le
              (heatKernel_pos ha (x - u)).le), mul_comm ((4 * π * a) ^ _)]
            refine mul_le_mul_of_nonneg_left ?_ (heatKernel_pos hb u).le
            rw [heatKernel_apply]
            exact mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
          have hKconv : ∫⁻ u : E, ENNReal.ofReal (heatKernel b u * heatKernel a (x - u)) =
              ENNReal.ofReal (heatKernel (a + b) x) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_K (Eventually.of_forall fun u =>
              mul_nonneg (heatKernel_pos hb u).le (heatKernel_pos ha (x - u)).le)]
            have hkc := congr_fun (heatKernel_convolution_heatKernel (E := E) hb ha) x
            rw [add_comm a b]
            simpa [convolution_def] using congr_arg ENNReal.ofReal hkc
          rw [hKconv, ← ENNReal.ofReal_mul (mul_nonneg (hW_nn b hb) (hm_nn a ha))]
      _ = ∫⁻ w in Ioi (0 : ℝ), ∫⁻ b in Ioo (0 : ℝ) w,
            ENNReal.ofReal (W b * m (w - b) * heatKernel w x) := by
          have hF : Measurable (fun p : ℝ × ℝ =>
              ENNReal.ofReal (W p.1 * m p.2 * heatKernel (p.1 + p.2) x)) :=
            ENNReal.measurable_ofReal.comp
              (((hW_meas.comp measurable_fst).mul (hm_meas.comp measurable_snd)).mul
                (hmK.comp ((measurable_fst.add measurable_snd).prodMk measurable_const)))
          exact lintegral_Ioi_Ioi_add_eq
            (fun b a w => ENNReal.ofReal (W b * m a * heatKernel w x)) hF
      _ ≤ ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (C * W w * heatKernel w x) := by
          refine setLIntegral_mono' measurableSet_Ioi fun w (hw : 0 < w) => ?_
          have hG : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs0)
          have hK : 0 < heatKernel w x := heatKernel_pos hw x
          set coef : ℝ := Cm * (Real.Gamma (s / 2))⁻¹ * Real.exp (-w) * heatKernel w x
          have hpt : ∀ b ∈ Ioo (0 : ℝ) w,
              ENNReal.ofReal (W b * m (w - b) * heatKernel w x) ≤
                ENNReal.ofReal (coef * (b ^ (s / 2 - 1) *
                  min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))))) := fun b hb => by
            refine ENNReal.ofReal_le_ofReal ?_
            have hwb : 0 < w - b := sub_pos.2 hb.2
            have h1 := hm_bd (w - b) hwb
            have hexp : Real.exp (-b) * m (w - b) =
                Real.exp (-w) * (Real.exp (w - b) * m (w - b)) := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
            have hrew : W b * m (w - b) * heatKernel w x =
                (Real.Gamma (s / 2))⁻¹ * b ^ (s / 2 - 1) *
                  (Real.exp (-b) * m (w - b)) * heatKernel w x := by dsimp only [W]; ring
            rw [hrew, hexp]
            have hb0 : 0 ≤ b ^ (s / 2 - 1) := Real.rpow_nonneg hb.1.le _
            calc (Real.Gamma (s / 2))⁻¹ * b ^ (s / 2 - 1) *
                    (Real.exp (-w) * (Real.exp (w - b) * m (w - b))) * heatKernel w x
                ≤ (Real.Gamma (s / 2))⁻¹ * b ^ (s / 2 - 1) *
                    (Real.exp (-w) * (Cm * min ((w - b) ^ (-(s / 2)))
                      ((w - b) ^ (-(1 + s / 2))))) * heatKernel w x := by gcongr
              _ = coef * (b ^ (s / 2 - 1) * min ((w - b) ^ (-(s / 2)))
                    ((w - b) ^ (-(1 + s / 2)))) := by dsimp only [coef]; ring
          calc ∫⁻ b in Ioo (0 : ℝ) w, ENNReal.ofReal (W b * m (w - b) * heatKernel w x)
              ≤ ∫⁻ b in Ioo (0 : ℝ) w, ENNReal.ofReal (coef * (b ^ (s / 2 - 1) *
                  min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))))) :=
                setLIntegral_mono' measurableSet_Ioo hpt
            _ = ENNReal.ofReal (∫ b in Ioo (0 : ℝ) w, coef * (b ^ (s / 2 - 1) *
                  min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))))) := by
                rw [ofReal_integral_eq_lintegral_ofReal ((ha_bd w hw).1.const_mul coef)
                  ((ae_restrict_mem measurableSet_Ioo).mono fun b hb => by
                    have hwb : 0 ≤ w - b := sub_nonneg.2 hb.2.le
                    have hmn : 0 ≤ min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) :=
                      le_min (Real.rpow_nonneg hwb _) (Real.rpow_nonneg hwb _)
                    have hb0 : 0 ≤ b := hb.1.le
                    dsimp only [coef]; positivity)]
            _ ≤ ENNReal.ofReal (C * W w * heatKernel w x) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [integral_const_mul]
                have hcoef_nn : 0 ≤ coef := by dsimp only [coef]; positivity
                calc coef * ∫ b in Ioo (0 : ℝ) w, b ^ (s / 2 - 1) *
                        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))
                    ≤ coef * (Ca * w ^ (s / 2 - 1)) := by gcongr; exact (ha_bd w hw).2
                  _ = C * W w * heatKernel w x := by dsimp only [C, W, coef]; ring
      _ = ENNReal.ofReal (C * besselKernel s x) := by
          have hsub_int := integrableOn_shiftedBesselSubordinate (E := E) zero_lt_one hs0 hx
          have hCW_int : IntegrableOn (fun w : ℝ => C * W w * heatKernel w x) (Ioi 0) volume := by
            refine IntegrableOn.congr_fun
              (hsub_int.const_mul (C * (Real.Gamma (s / 2))⁻¹))
              (fun w _ => ?_) measurableSet_Ioi
            dsimp only [W]; rw [one_mul]; ring
          rw [← ofReal_integral_eq_lintegral_ofReal hCW_int
            ((ae_restrict_mem measurableSet_Ioi).mono fun w (hw : 0 < w) =>
              mul_nonneg (mul_nonneg hC.le (hW_nn w hw)) (heatKernel_pos hw x).le)]
          congr 1
          rw [besselKernel_def, ← mul_assoc, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
          dsimp only [W]; ring
  have hmeas_f : AEStronglyMeasurable
      (fun u : E => besselKernel s u * |besselDualityKernel s (x - u)|) volume :=
    (integrable_besselKernel hs0).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable
        ((integrable_besselDualityKernel hs0 hs2).comp_sub_left x).aestronglyMeasurable)
  have hf_nn : ∀ u : E, 0 ≤ besselKernel s u * |besselDualityKernel s (x - u)| := fun u =>
    mul_nonneg (besselKernel_nonneg hs0 u) (abs_nonneg _)
  have hfin : HasFiniteIntegral
      (fun u : E => besselKernel s u * |besselDualityKernel s (x - u)|) volume := by
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ u : E, ‖besselKernel s u * |besselDualityKernel s (x - u)|‖ₑ =
        ∫⁻ u : E, ENNReal.ofReal (besselKernel s u * |besselDualityKernel s (x - u)|) :=
      lintegral_congr fun u => by rw [Real.eNorm_eq_ofReal (hf_nn u)]
    rw [hcongr]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint_f : Integrable (fun u : E => besselKernel s u * |besselDualityKernel s (x - u)|)
      volume := ⟨hmeas_f, hfin⟩
  refine ⟨hint_f, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (besselKernel_nonneg hs0 x)),
    ofReal_integral_eq_lintegral_ofReal hint_f (Eventually.of_forall hf_nn)]
  exact hlint

section GaussianProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exact Gaussian product factorization for heat kernels:
`K_b(u) * K_a(z - u) = K_{a + b}(z) * K_{a b / (a + b)}(u - (b / (a + b)) • z)`. -/
theorem heatKernel_mul_heatKernel_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z u : E) :
    heatKernel b u * heatKernel a (z - u) =
      heatKernel (a + b) z *
        heatKernel (a * b / (a + b)) (u - (b / (a + b)) • z) := by
  have hab : 0 < a + b := add_pos ha hb
  rw [heatKernel_apply, heatKernel_apply, heatKernel_apply, heatKernel_apply]
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2
  have hpre : (4 * π * b) ^ p * (4 * π * a) ^ p =
      (4 * π * (a + b)) ^ p * (4 * π * (a * b / (a + b))) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp [hab.ne']
  have hexp : -‖u‖ ^ 2 / (4 * b) + -‖z - u‖ ^ 2 / (4 * a) =
      -‖z‖ ^ 2 / (4 * (a + b)) +
        -‖u - (b / (a + b)) • z‖ ^ 2 / (4 * (a * b / (a + b))) := by
    rw [norm_sub_sq_real z u, norm_sub_sq_real u ((b / (a + b)) • z),
      norm_smul, Real.norm_of_nonneg (div_nonneg hb.le hab.le),
      inner_smul_right, real_inner_comm z u]
    field_simp [ha.ne', hb.ne', hab.ne']; ring
  calc (4 * π * b) ^ p * Real.exp (-‖u‖ ^ 2 / (4 * b)) *
          ((4 * π * a) ^ p * Real.exp (-‖z - u‖ ^ 2 / (4 * a)))
      = ((4 * π * b) ^ p * (4 * π * a) ^ p) *
          Real.exp (-‖u‖ ^ 2 / (4 * b) + -‖z - u‖ ^ 2 / (4 * a)) := by
        rw [Real.exp_add]; ring
    _ = ((4 * π * (a + b)) ^ p * (4 * π * (a * b / (a + b))) ^ p) *
          Real.exp (-‖z‖ ^ 2 / (4 * (a + b)) +
            -‖u - (b / (a + b)) • z‖ ^ 2 / (4 * (a * b / (a + b)))) := by
        rw [hpre, hexp]
    _ = _ := by rw [Real.exp_add]; ring

/-- Integrability of the first moment `y ↦ ‖y‖ * K_σ(y)` for every `σ > 0`. -/
theorem integrable_norm_mul_heatKernel {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : E => ‖y‖ * heatKernel σ y) volume := by
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2
  set C : ℝ := 2 * Real.sqrt σ * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hmeas : Measurable (fun y : E => ‖y‖ * heatKernel σ y) :=
    continuous_norm.measurable.mul
      ((measurable_heatKernel_prod E).comp (measurable_const.prodMk measurable_id))
  refine ((integrable_heatKernel (E := E) (t := 2 * σ) (by positivity)).const_mul C).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg y) (heatKernel_pos hσ y).le)]
  rw [heatKernel_apply, heatKernel_apply]
  have hr : ‖y‖ ≤ 2 * Real.sqrt σ * Real.exp (‖y‖ ^ 2 / (8 * σ)) := by
    set r : ℝ := ‖y‖ / (2 * Real.sqrt σ)
    have h1' : r ≤ 1 + r ^ 2 / 2 := by nlinarith
    have h2' : 1 + r ^ 2 / 2 ≤ Real.exp (r ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (r ^ 2 / 2)]
    have hsq2 : r ^ 2 / 2 = ‖y‖ ^ 2 / (8 * σ) := by
      dsimp only [r]; rw [div_pow, mul_pow, Real.sq_sqrt hσ.le]; ring
    have hle : r ≤ Real.exp (‖y‖ ^ 2 / (8 * σ)) := by rw [← hsq2]; exact h1'.trans h2'
    have hden : 0 < 2 * Real.sqrt σ := by positivity
    rwa [div_le_iff₀ hden, mul_comm (Real.exp _)] at hle
  have hpre : (4 * π * σ) ^ p =
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) * (4 * π * (2 * σ)) ^ p := by
    have h4 : 0 ≤ 4 * π * σ := by have := Real.pi_pos; positivity
    have heq : 4 * π * (2 * σ) = 2 * (4 * π * σ) := by ring
    rw [heq, Real.mul_rpow zero_le_two h4, ← mul_assoc, ← Real.rpow_add zero_lt_two,
      show (Module.finrank ℝ E : ℝ) / 2 + p = 0 by dsimp only [p]; ring,
      Real.rpow_zero, one_mul]
  have hexp : Real.exp (‖y‖ ^ 2 / (8 * σ)) * Real.exp (-‖y‖ ^ 2 / (4 * σ)) =
      Real.exp (-‖y‖ ^ 2 / (4 * (2 * σ))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖y‖ * ((4 * π * σ) ^ p * Real.exp (-‖y‖ ^ 2 / (4 * σ)))
      ≤ (2 * Real.sqrt σ * Real.exp (‖y‖ ^ 2 / (8 * σ))) *
          ((4 * π * σ) ^ p * Real.exp (-‖y‖ ^ 2 / (4 * σ))) := by gcongr
    _ = 2 * Real.sqrt σ * (4 * π * σ) ^ p *
          (Real.exp (‖y‖ ^ 2 / (8 * σ)) * Real.exp (-‖y‖ ^ 2 / (4 * σ))) := by ring
    _ = C * ((4 * π * (2 * σ)) ^ p * Real.exp (-‖y‖ ^ 2 / (4 * (2 * σ)))) := by
        rw [hpre, hexp]; dsimp only [C]; ring

/-- Scaling identity for the Gaussian first moment:
`∫ y, ‖y‖ K_σ(y) dy = √σ * ∫ y, ‖y‖ K_1(y) dy`. -/
theorem integral_norm_mul_heatKernel {σ : ℝ} (hσ : 0 < σ) :
    ∫ y : E, ‖y‖ * heatKernel σ y = Real.sqrt σ * ∫ y : E, ‖y‖ * heatKernel 1 y := by
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun y : E => ‖y‖ * heatKernel σ y) (Real.sqrt σ) (hR := Real.sqrt_nonneg σ)
  simp only [smul_eq_mul] at hcomp
  set c : ℝ := (Real.sqrt σ ^ Module.finrank ℝ E)⁻¹
  have hscale : ∀ y : E, ‖Real.sqrt σ • y‖ * heatKernel σ (Real.sqrt σ • y) =
      (c * Real.sqrt σ) * (‖y‖ * heatKernel 1 y) := fun y => by
    rw [heatKernel_apply, heatKernel_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg σ),
      mul_pow, Real.sq_sqrt hσ.le]
    have hpre : (4 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
        c * (4 * π * 1) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      dsimp only [c]
      rw [show (4 * π * σ) = σ * (4 * π * 1) by ring,
        Real.mul_rpow hσ.le (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (σ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hσ.le,
        ← Real.rpow_neg hσ.le]
      congr 2; ring
    have hexp : -(σ * ‖y‖ ^ 2) / (4 * σ) = -‖y‖ ^ 2 / (4 * 1) := by field_simp [hσ.ne']
    rw [hpre, hexp]; ring
  have hlhs : ∫ y : E, ‖Real.sqrt σ • y‖ * heatKernel σ (Real.sqrt σ • y) =
      (c * Real.sqrt σ) * ∫ y : E, ‖y‖ * heatKernel 1 y := by
    simp_rw [hscale]; exact integral_const_mul _ _
  rw [hlhs] at hcomp
  have hpos : c ≠ 0 := inv_ne_zero (pow_ne_zero _ (Real.sqrt_pos.2 hσ).ne')
  exact mul_left_cancel₀ hpos (by rw [← hcomp, mul_assoc])

end GaussianProduct

end ProbabilityTheory
