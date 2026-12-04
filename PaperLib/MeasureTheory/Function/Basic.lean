module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Logarithmic Haar Integration and Rearrangement Functionals

Shared measure-theoretic infrastructure for Lorentz spaces (`LorentzSpace.lean`) and Calderón
normability (`CalderonNormability.lean`), built over the multiplicative Haar measure
`TauCeti.multHaar` (`dt / t` on `(0, ∞)`):

1. **Logarithmic Haar integration on `(0, ∞)`**: identification of lower integrals against
   `TauCeti.multHaar` with `∫⁻ u in Set.Ioi 0, H u * (ENNReal.ofReal u)⁻¹`
   (`MeasureTheory.lintegral_multHaar_eq`), unconditional dilation invariance under `s ↦ c * s`
   for `c > 0` (`MeasureTheory.setLIntegral_Ioi_comp_mul_left_mul_inv`), the unified `Lʳ(dt / t)`
   Minkowski / quasi-triangle inequality for all `0 < r` (`MeasureTheory.logHaar_Lp_add_le`), and
   divergence of `∫⁻ s in Set.Ioo 0 s₀, (ENNReal.ofReal s)⁻¹` for every `s₀ > 0`
   (`MeasureTheory.lintegral_Ioo_ofReal_inv_eq_top`).
2. **Shared Lorentz rearrangement functional**: `MeasureTheory.lorentzRearrFunctional R p q`,
   parameterized by an arbitrary nonnegative profile `R : ℝ → ℝ≥0∞` so that both the decreasing-
   rearrangement functional `eLorentzNorm` and Calderón's maximal functional `eMaximalLorentzNorm`
   are definitionally equal to `lorentzRearrFunctional (...) p q` and share monotonicity, scalar
   homogeneity, and vanishing lemmas.

## Main declarations

* `MeasureTheory.lintegral_multHaar_eq`, `MeasureTheory.setLIntegral_Ioi_comp_mul_left_mul_inv`,
  `MeasureTheory.logHaar_Lp_add_le`, `MeasureTheory.lintegral_Ioo_ofReal_inv_eq_top`.
* `MeasureTheory.lorentzRearrFunctional`, `MeasureTheory.lorentzRearrFunctional_def`,
  `MeasureTheory.lorentzRearrFunctional_exponent_zero_left`,
  `MeasureTheory.lorentzRearrFunctional_exponent_zero_right`,
  `MeasureTheory.lorentzRearrFunctional_top_right`,
  `MeasureTheory.lorentzRearrFunctional_eq_lintegral_rpow`,
  `MeasureTheory.lorentzRearrFunctional_mono`,
  `MeasureTheory.lorentzRearrFunctional_const_mul`,
  `MeasureTheory.lorentzRearrFunctional_zero`.
-/

public noncomputable section

open Set
open scoped ENNReal

namespace MeasureTheory

/-! ### Logarithmic Haar Integration on `(0, ∞)` -/

section LogarithmicHaar

/-- Lower integration of a measurable function `H : ℝ → ℝ≥0∞` against `TauCeti.multHaar` equals
its set lower integral over `Set.Ioi 0` with logarithmic weight `(ENNReal.ofReal u)⁻¹`. -/
theorem lintegral_multHaar_eq (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ u, H u ∂TauCeti.multHaar = ∫⁻ u in Ioi (0 : ℝ), H u * (ENNReal.ofReal u)⁻¹ := by
  rw [TauCeti.multHaar_def,
    lintegral_withDensity_eq_lintegral_mul _ measurable_inv.ennreal_ofReal hH]
  exact setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
    rw [Pi.mul_apply, ENNReal.ofReal_inv_of_pos hu, mul_comm]

/-- **Dilation invariance of logarithmic Haar lower integrals on `(0, ∞)`.** For any function
`g : ℝ → ℝ≥0∞` (without measurability assumptions) and any `c > 0`, substituting `u = c * s`
leaves `∫⁻ s in Set.Ioi 0, g s * (ENNReal.ofReal s)⁻¹` invariant. -/
theorem setLIntegral_Ioi_comp_mul_left_mul_inv (g : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ s in Ioi (0 : ℝ), g (c * s) * (ENNReal.ofReal s)⁻¹ =
      ∫⁻ u in Ioi (0 : ℝ), g u * (ENNReal.ofReal u)⁻¹ := by
  have hdil := TauCeti.setLIntegral_comp_mul_left_mul_rpow g hc measurableSet_Ioi
    (S := Ioi (0 : ℝ)) (T := Ioi (0 : ℝ))
    (fun s ↦ ⟨fun hs ↦ mul_pos hc hs, fun hs ↦ pos_of_mul_pos_right hs hc.le⟩)
    (fun s (hs : 0 < s) ↦ hs.le) (-1)
  rw [show -((-1 : ℝ) + 1) = 0 by norm_num, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hdil
  exact (setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
    rw [← ENNReal.ofReal_inv_of_pos hs, Real.rpow_neg_one]).trans
    (hdil.trans (setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [← ENNReal.ofReal_inv_of_pos hu, Real.rpow_neg_one]))

/-- **Logarithmic Haar `Lʳ` Minkowski / quasi-triangle inequality.** For measurable functions
`F, G : ℝ → ℝ≥0∞` and every real `r > 0`, the `Lʳ(dt / t)` functional satisfies the triangle
inequality with sharp constant `2 ^ max (1 / r - 1) 0` (equal to `1` for `r ≥ 1` and `2 ^ (1/r - 1)`
for `0 < r < 1`). -/
theorem logHaar_Lp_add_le {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ u in Ioi (0 : ℝ), (F u + G u) ^ r * (ENNReal.ofReal u)⁻¹) ^ (1 / r) ≤
      ENNReal.ofReal (2 ^ max (1 / r - 1) 0) *
        ((∫⁻ u in Ioi (0 : ℝ), F u ^ r * (ENNReal.ofReal u)⁻¹) ^ (1 / r) +
          (∫⁻ u in Ioi (0 : ℝ), G u ^ r * (ENNReal.ofReal u)⁻¹) ^ (1 / r)) := by
  rw [← lintegral_multHaar_eq (fun u ↦ (F u + G u) ^ r) ((hF.add hG).pow_const r),
    ← lintegral_multHaar_eq (fun u ↦ F u ^ r) (hF.pow_const r),
    ← lintegral_multHaar_eq (fun u ↦ G u ^ r) (hG.pow_const r)]
  rcases le_or_gt 1 r with hr1 | hr1
  · rw [max_eq_right (sub_nonpos.2 ((div_le_one hr).2 hr1)), Real.rpow_zero, ENNReal.ofReal_one,
      one_mul]
    exact ENNReal.lintegral_Lp_add_le (μ := TauCeti.multHaar) hF.aemeasurable hG.aemeasurable hr1
  · have h2 : (2 : ℝ≥0∞) ^ (1 / r - 1) = ENNReal.ofReal (2 ^ (1 / r - 1)) := by
      rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [max_eq_left (sub_nonneg.2 ((one_le_div hr).2 hr1.le)), ← h2]
    exact ENNReal.lintegral_Lp_add_le_of_le_one (μ := TauCeti.multHaar) hF.aemeasurable hr.le
      hr1.le

/-- **Divergence of `ds / s` near `0`.** For every `s₀ > 0`, the lower integral of
`(ENNReal.ofReal s)⁻¹` over `Set.Ioo 0 s₀` equals `∞`. -/
theorem lintegral_Ioo_ofReal_inv_eq_top {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∫⁻ s in Ioo (0 : ℝ) s₀, (ENNReal.ofReal s)⁻¹ = ∞ := by
  have heq : TauCeti.multHaar (Ioo 0 s₀) = ∫⁻ s in Ioo (0 : ℝ) s₀, (ENNReal.ofReal s)⁻¹ := by
    rw [TauCeti.multHaar_def, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_inv_of_pos hs.1
  rw [← heq]
  refine top_le_iff.1 (ENNReal.iSup_natCast ▸ iSup_le fun n : ℕ ↦ ?_)
  have ha : 0 < s₀ / 2 * Real.exp (-(n : ℝ)) := by positivity
  have hab : s₀ / 2 * Real.exp (-(n : ℝ)) ≤ s₀ / 2 :=
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by simp))
  have hsub : Ico (s₀ / 2 * Real.exp (-(n : ℝ))) (s₀ / 2) ⊆ Ioo 0 s₀ := fun s hs ↦
    ⟨ha.trans_le hs.1, hs.2.trans (half_lt_self hs₀)⟩
  have hmass : TauCeti.multHaar (Ico (s₀ / 2 * Real.exp (-(n : ℝ))) (s₀ / 2)) = (n : ℝ≥0∞) := by
    rw [TauCeti.multHaar_Ico ha hab, Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_exp, sub_add_cancel_left, neg_neg, ENNReal.ofReal_natCast]
  exact hmass ▸ measure_mono hsub

end LogarithmicHaar

/-! ### Shared Lorentz Rearrangement Functional -/

section RearrangementFunctional

/-- The **Lorentz rearrangement functional** applied to a profile `R : ℝ → ℝ≥0∞` with exponents
`p, q : ℝ≥0∞`: `0` when `p = 0 ∨ q = 0`, `⨆ s ∈ Set.Ioi 0, ENNReal.ofReal s ^ (p⁻¹).toReal * R s`
when `q = ∞`, and `(∫⁻ s in Set.Ioi 0, (ENNReal.ofReal s ^ (p⁻¹).toReal * R s) ^ q.toReal *
(ENNReal.ofReal s)⁻¹) ^ (q⁻¹).toReal` when `0 < q < ∞`. -/
@[expose]
def lorentzRearrFunctional (R : ℝ → ℝ≥0∞) (p q : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 0 ∨ q = 0 then 0
  else if q = ∞ then ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal * R s
  else (∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal s ^ (p⁻¹).toReal * R s) ^ q.toReal *
    (ENNReal.ofReal s)⁻¹) ^ (q⁻¹).toReal

/-- Definitional unfolding of `MeasureTheory.lorentzRearrFunctional`. -/
theorem lorentzRearrFunctional_def (R : ℝ → ℝ≥0∞) (p q : ℝ≥0∞) :
    lorentzRearrFunctional R p q =
      if p = 0 ∨ q = 0 then 0
      else if q = ∞ then ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal * R s
      else (∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal s ^ (p⁻¹).toReal * R s) ^ q.toReal *
        (ENNReal.ofReal s)⁻¹) ^ (q⁻¹).toReal := (rfl)

/-- `MeasureTheory.lorentzRearrFunctional` vanishes when the primary exponent `p` is `0`. -/
@[simp, grind =]
theorem lorentzRearrFunctional_exponent_zero_left (R : ℝ → ℝ≥0∞) (q : ℝ≥0∞) :
    lorentzRearrFunctional R 0 q = 0 := by simp [lorentzRearrFunctional]

/-- `MeasureTheory.lorentzRearrFunctional` vanishes when the secondary exponent `q` is `0`. -/
@[simp, grind =]
theorem lorentzRearrFunctional_exponent_zero_right (R : ℝ → ℝ≥0∞) (p : ℝ≥0∞) :
    lorentzRearrFunctional R p 0 = 0 := by simp [lorentzRearrFunctional]

/-- Evaluation of `MeasureTheory.lorentzRearrFunctional` at `q = ∞` for `p ≠ 0`. -/
theorem lorentzRearrFunctional_top_right (R : ℝ → ℝ≥0∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    lorentzRearrFunctional R p ∞ =
      ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal * R s := by
  simp [lorentzRearrFunctional, hp0]

/-- Logarithmic Haar integral formula for `MeasureTheory.lorentzRearrFunctional` when
`0 < q < ∞`. -/
theorem lorentzRearrFunctional_eq_lintegral_rpow (R : ℝ → ℝ≥0∞) {p q : ℝ≥0∞}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    lorentzRearrFunctional R p q =
      (∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal s ^ (p⁻¹).toReal * R s) ^ q.toReal *
        (ENNReal.ofReal s)⁻¹) ^ (q⁻¹).toReal := by
  simp [lorentzRearrFunctional, hp0, hq0, hqtop]

/-- Pointwise monotonicity of `MeasureTheory.lorentzRearrFunctional` in the profile `R`. -/
theorem lorentzRearrFunctional_mono {R₁ R₂ : ℝ → ℝ≥0∞} (h : ∀ s, R₁ s ≤ R₂ s)
    (p q : ℝ≥0∞) : lorentzRearrFunctional R₁ p q ≤ lorentzRearrFunctional R₂ p q := by
  by_cases hpq : p = 0 ∨ q = 0; · simp [lorentzRearrFunctional, hpq]
  push Not at hpq; rcases hpq with ⟨hp0, hq0⟩
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [lorentzRearrFunctional_top_right _ hp0, lorentzRearrFunctional_top_right _ hp0]
    exact iSup₂_mono fun s _ ↦ mul_le_mul_right (h s) _
  · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [lorentzRearrFunctional_eq_lintegral_rpow _ hp0 hq0 hqtop,
      lorentzRearrFunctional_eq_lintegral_rpow _ hp0 hq0 hqtop]
    exact ENNReal.rpow_le_rpow (lintegral_mono fun s ↦
      mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right (h s) _) hq.le) _)
      (ENNReal.toReal_nonneg (a := q⁻¹))

/-- Positive scalar homogeneity of `MeasureTheory.lorentzRearrFunctional` for a measurable profile
`R : ℝ → ℝ≥0∞`. -/
theorem lorentzRearrFunctional_const_mul {R : ℝ → ℝ≥0∞} (hR : Measurable R)
    (a p q : ℝ≥0∞) :
    lorentzRearrFunctional (fun s ↦ a * R s) p q = a * lorentzRearrFunctional R p q := by
  by_cases hpq : p = 0 ∨ q = 0; · simp [lorentzRearrFunctional, hpq]
  push Not at hpq; rcases hpq with ⟨hp0, hq0⟩
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [lorentzRearrFunctional_top_right _ hp0, lorentzRearrFunctional_top_right _ hp0]
    simp_rw [mul_left_comm _ a, ENNReal.mul_iSup]
  · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [lorentzRearrFunctional_eq_lintegral_rpow _ hp0 hq0 hqtop,
      lorentzRearrFunctional_eq_lintegral_rpow _ hp0 hq0 hqtop]
    have hmeas : Measurable fun s : ℝ ↦
        (ENNReal.ofReal s ^ (p⁻¹).toReal * R s) ^ q.toReal * (ENNReal.ofReal s)⁻¹ :=
      (((ENNReal.measurable_ofReal.pow_const _).mul hR).pow_const _).mul
        ENNReal.measurable_ofReal.fun_inv
    have hcongr : (∫⁻ s in Ioi (0 : ℝ),
          (ENNReal.ofReal s ^ (p⁻¹).toReal * (a * R s)) ^ q.toReal * (ENNReal.ofReal s)⁻¹) =
        a ^ q.toReal * ∫⁻ s in Ioi (0 : ℝ),
          (ENNReal.ofReal s ^ (p⁻¹).toReal * R s) ^ q.toReal * (ENNReal.ofReal s)⁻¹ := by
      rw [← lintegral_const_mul _ hmeas]
      exact setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [mul_left_comm _ a, ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_assoc]
    rw [hcongr, ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := q⁻¹)),
      ← ENNReal.rpow_mul, ENNReal.toReal_inv, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]

/-- `MeasureTheory.lorentzRearrFunctional` vanishes on the constant zero profile. -/
@[simp, grind =]
theorem lorentzRearrFunctional_zero (p q : ℝ≥0∞) :
    lorentzRearrFunctional (fun _ ↦ 0) p q = 0 := by
  simpa only [zero_mul] using
    lorentzRearrFunctional_const_mul (R := fun _ ↦ 0) measurable_const 0 p q

end RearrangementFunctional

end MeasureTheory
