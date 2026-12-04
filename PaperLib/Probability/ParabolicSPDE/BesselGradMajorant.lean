module

public import PaperLib.Probability.ParabolicSPDE.BesselMajorant

/-!
# Radial-Gradient Subordination Majorant for Bessel Duality Kernels

For `1 < s < 2`, this module constructs the auxiliary `L¹` subordination majorant
`besselGradAuxMajorant` and establishes the pointwise vector-field subordination bound
`exists_inner_besselRadGrad_conv_abs_besselDualityKernel_le`:
`∫ u, |⟪u, v⟫| H_s(u) |R_s(z - u)| du ≤ C (|⟪z, v⟫| H_s(z) + ‖v‖ M_s(z))`
at every `z ≠ 0` (and everywhere when `d = 0`).
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Real ENNReal Convolution RealInnerProductSpace

namespace ProbabilityTheory

section GradMajorant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Auxiliary `L¹` subordination majorant `M_s` controlling the lower-order error term in the
convolution of `|⟪·, v⟫| * besselRadGrad 1 s` with `|besselDualityKernel s|`. -/
noncomputable def besselGradAuxMajorant (s : ℝ) (x : E) : ℝ :=
  ∫ w in Ioi (0 : ℝ), (if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) *
    Real.exp (-w) * heatKernel w x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem besselGradAuxMajorant_def (s : ℝ) (x : E) :
    besselGradAuxMajorant s x =
      ∫ w in Ioi (0 : ℝ), (if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) *
        Real.exp (-w) * heatKernel w x := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem besselGradAuxMajorant_neg (s : ℝ) (x : E) :
    besselGradAuxMajorant s (-x) = besselGradAuxMajorant s x := by
  simp [besselGradAuxMajorant_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem besselGradAuxMajorant_nonneg (s : ℝ) (x : E) :
    0 ≤ besselGradAuxMajorant s x := by
  rw [besselGradAuxMajorant_def]
  refine setIntegral_nonneg measurableSet_Ioi fun w (hw : 0 < w) => ?_
  have hK := (heatKernel_pos hw x).le
  split_ifs <;> positivity

private theorem besselGradAuxWeight_le {s w : ℝ} (hs2 : s < 2) :
    (if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) ≤ w ^ (-(1 : ℝ) / 2) := by
  split_ifs with h1
  · exact le_rfl
  · exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) (by linarith)

/-- Integrability of the subordination integrand defining `besselGradAuxMajorant` at every
`x ≠ 0` (and everywhere if `d = 0`). -/
theorem integrableOn_besselGradAuxSubordinate {s : ℝ} (hs2 : s < 2) {x : E}
    (hx : x ≠ 0 ∨ Module.finrank ℝ E = 0) :
    IntegrableOn (fun w : ℝ => (if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) *
      Real.exp (-w) * heatKernel w x) (Ioi 0) volume := by
  have hmK := measurable_heatKernel_prod E
  have hmeas : Measurable (fun w : ℝ =>
      (if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) *
        Real.exp (-w) * heatKernel w x) :=
    ((Measurable.ite measurableSet_Iic (measurable_id.pow_const _) (measurable_id.pow_const _)).mul
      (Real.continuous_exp.measurable.comp measurable_neg)).mul
        (hmK.comp (measurable_id.prodMk measurable_const))
  have hdom : IntegrableOn (fun w : ℝ => w ^ (-(1 : ℝ) / 2) * Real.exp (-w) * heatKernel w x)
      (Ioi 0) volume := by
    rcases hx with hx0 | hd0
    · simpa only [one_mul] using integrableOn_rpow_exp_heatKernel_of_ne_zero (-(1 : ℝ) / 2)
        zero_lt_one hx0
    · have hK1 : ∀ w ∈ Ioi (0 : ℝ), heatKernel w x = 1 := fun w _ => by
        rw [heatKernel_apply, hd0]
        have hx0 : x = 0 := (Module.finrank_zero_iff.1 hd0).elim x 0
        simp [hx0]
      have hi := integrableOn_Ioi_rpow_mul_exp_neg_mul (α := 1 / 2) (c := 1)
        (by norm_num) zero_lt_one
      refine IntegrableOn.congr_fun hi (fun w hw => ?_) measurableSet_Ioi
      rw [hK1 w hw, mul_one, one_mul, show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by ring]
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
  have hK := (heatKernel_pos hw x).le
  have hnn : 0 ≤ (if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) := by
    split_ifs <;> positivity
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact besselGradAuxWeight_le hs2

/-- `besselGradAuxMajorant s` belongs to `L¹(E)` for every `s < 2`. -/
theorem integrable_besselGradAuxMajorant {s : ℝ} (hs2 : s < 2) :
    Integrable (besselGradAuxMajorant (E := E) s) volume := by
  have hmK := measurable_heatKernel_prod E
  set F : ℝ × E → ℝ := fun p =>
    (if p.1 ≤ 1 then p.1 ^ (-(1 : ℝ) / 2) else p.1 ^ (s / 2 - 2)) *
      Real.exp (-p.1) * heatKernel p.1 p.2
  have hF_meas : Measurable F :=
    ((Measurable.ite (measurableSet_Iic.preimage measurable_fst)
      (measurable_fst.pow_const _) (measurable_fst.pow_const _)).mul
        (Real.continuous_exp.measurable.comp measurable_fst.neg)).mul hmK
  have hprod : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun w (hw : 0 < w) => by
      dsimp only [F]
      exact (integrable_heatKernel (E := E) hw).const_mul
        ((if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) * Real.exp (-w)), ?_⟩
    have hdom := integrableOn_Ioi_rpow_mul_exp_neg_mul (α := 1 / 2) (c := 1)
      (by norm_num) zero_lt_one
    refine hdom.mono' hF_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    have hnn : 0 ≤ (if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) := by
      split_ifs <;> positivity
    have hint_val : ∫ x : E, ‖F (w, x)‖ =
        (if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) * Real.exp (-w) := by
      have hcongr : ∀ x : E, ‖F (w, x)‖ =
          ((if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) * Real.exp (-w)) *
            heatKernel w x := fun x => by
        dsimp only [F]
        exact Real.norm_of_nonneg (mul_nonneg (by positivity) (heatKernel_pos hw x).le)
      simp_rw [hcongr]
      rw [integral_const_mul, integral_heatKernel hw, mul_one]
    rw [hint_val, Real.norm_of_nonneg (by positivity), one_mul,
      show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by ring]
    gcongr
    exact besselGradAuxWeight_le hs2
  exact hprod.integral_prod_right

/-- Away from `0`, `besselGradAuxMajorant s x` is dominated by `2 Γ(s/2) besselRadGrad 1 s x`. -/
theorem besselGradAuxMajorant_le_besselRadGrad {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    {x : E} (hx : x ≠ 0) :
    besselGradAuxMajorant s x ≤ 2 * Real.Gamma (s / 2) * besselRadGrad 1 s x := by
  have hG : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs0)
  rw [besselGradAuxMajorant_def, besselRadGrad_def]
  have hrhs : 2 * Real.Gamma (s / 2) * ((Real.Gamma (s / 2))⁻¹ *
        ∫ w in Ioi (0 : ℝ), w ^ (s / 2 - 1) * Real.exp (-(1 * w)) *
          ((2 * w)⁻¹ * heatKernel w x)) =
      ∫ w in Ioi (0 : ℝ), w ^ (s / 2 - 2) * Real.exp (-w) * heatKernel w x := by
    rw [← mul_assoc, mul_assoc 2, mul_inv_cancel₀ hG.ne', mul_one, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) => ?_
    have hpow : w ^ (s / 2 - 1) * w⁻¹ = w ^ (s / 2 - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hw]; congr 1; ring
    rw [one_mul, mul_inv, ← hpow]; ring
  rw [hrhs]
  have hintR : IntegrableOn (fun w : ℝ => w ^ (s / 2 - 2) * Real.exp (-w) * heatKernel w x)
      (Ioi 0) volume := by
    have h := integrableOn_besselRadGradSubordinate (E := E) zero_lt_one (s := s) hx
    refine IntegrableOn.congr_fun (h.const_mul 2) (fun w (hw : 0 < w) => ?_) measurableSet_Ioi
    have hpow : w ^ (s / 2 - 1) * w⁻¹ = w ^ (s / 2 - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hw]; congr 1; ring
    rw [one_mul, mul_inv, ← hpow]; ring
  refine setIntegral_mono_on (integrableOn_besselGradAuxSubordinate hs2 (Or.inl hx))
    hintR measurableSet_Ioi fun w (hw : 0 < w) => ?_
  have hK := (heatKernel_pos hw x).le
  gcongr
  split_ifs with h1
  · exact Real.rpow_le_rpow_of_exponent_ge hw h1 (by linarith)
  · exact le_rfl

private theorem integral_Ioo_rpow_grad_mul_min_le {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w →
      IntegrableOn (fun b : ℝ => b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) (Ioo 0 w) volume ∧
      w ^ (-(1 : ℝ) / 2) * ∫ b in Ioo (0 : ℝ) w, b ^ (s / 2 - 3 / 2) *
          (w - b) ^ (1 / 2 : ℝ) *
          min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
        C * (if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) := by
  set Imin : ℝ := (3 / 2 - s / 2)⁻¹ + (s / 2 - 1 / 2)⁻¹
  set C₁ : ℝ := (s / 2 - 1 / 2)⁻¹ + (3 / 2 - s / 2)⁻¹
  set C₂ : ℝ := 2 * (s / 2 - 1 / 2)⁻¹ + 2 ^ (3 / 2 - s / 2) * Imin
  set C : ℝ := max C₁ C₂
  have hImin : 0 < Imin := add_pos (inv_pos.2 (by linarith)) (inv_pos.2 (by linarith))
  have hC1 : 0 < C₁ := add_pos (inv_pos.2 (by linarith)) (inv_pos.2 (by linarith))
  have hC : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨C, hC, fun w hw => ?_⟩
  have hprod_eq : ∀ b ∈ Ioo (0 : ℝ) w,
      (w - b) ^ (1 / 2 : ℝ) * min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) =
        min ((w - b) ^ (1 / 2 - s / 2)) ((w - b) ^ (-(1 / 2) - s / 2)) := fun b hb => by
    have hwb : 0 < w - b := sub_pos.2 hb.2
    rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hwb.le _),
      ← Real.rpow_add hwb, ← Real.rpow_add hwb,
      show 1 / 2 + -(s / 2) = 1 / 2 - s / 2 by ring,
      show 1 / 2 + -(1 + s / 2) = -(1 / 2) - s / 2 by ring]
  have hmeas : Measurable (fun b : ℝ => b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
      min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) :=
    ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
      (((measurable_const.sub measurable_id).pow_const _).min
        ((measurable_const.sub measurable_id).pow_const _))
  have h1_int : IntegrableOn (fun b : ℝ => b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
      min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) (Ioo 0 (w / 2)) volume := by
    refine ((integrableOn_Ioo_rpow (α := s / 2 - 3 / 2) (a := w / 2) (by linarith)).const_mul
      ((w / 2) ^ (1 / 2 - s / 2))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
    have hwb : w / 2 ≤ w - b := by linarith [hb.2]
    have hwb0 : 0 < w - b := by linarith
    have hnn : 0 ≤ (w - b) ^ (1 / 2 : ℝ) *
        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) :=
      mul_nonneg (Real.rpow_nonneg hwb0.le _)
        (le_min (Real.rpow_nonneg hwb0.le _) (Real.rpow_nonneg hwb0.le _))
    rw [mul_assoc, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hb.1.le _) hnn),
      hprod_eq b ⟨hb.1, hb.2.trans (half_lt_self hw)⟩, mul_comm]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (Real.rpow_le_rpow_of_nonpos (half_pos hw) hwb (by linarith))) (Real.rpow_nonneg hb.1.le _)
  have h2_dom : IntegrableOn (fun b : ℝ =>
      min ((w - b) ^ (1 / 2 - s / 2)) ((w - b) ^ (-(1 / 2) - s / 2))) (Ico (w / 2) w) volume := by
    rw [integrableOn_Ico_iff_integrableOn_Ioo]
    refine integrableOn_Ioo_sub_left
      (f := fun t => min (t ^ (1 / 2 - s / 2)) (t ^ (-(1 / 2) - s / 2))) ?_
    rw [sub_self, show w - w / 2 = w / 2 by ring]
    exact (integrableOn_Ioi_rpow_min (α := 1 / 2 - s / 2) (β := -(1 / 2) - s / 2)
      (by linarith) (by linarith)).mono_set Ioo_subset_Ioi_self
  have h2_int : IntegrableOn (fun b : ℝ => b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
      min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) (Ico (w / 2) w) volume := by
    refine (h2_dom.const_mul ((w / 2) ^ (s / 2 - 3 / 2))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with b hb
    have hb0 : 0 < b := lt_of_lt_of_le (half_pos hw) hb.1
    have hwb0 : 0 < w - b := sub_pos.2 hb.2
    rw [mul_assoc, hprod_eq b ⟨hb0, hb.2⟩]
    have hnn : 0 ≤ min ((w - b) ^ (1 / 2 - s / 2)) ((w - b) ^ (-(1 / 2) - s / 2)) :=
      le_min (Real.rpow_nonneg hwb0.le _) (Real.rpow_nonneg hwb0.le _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hb0.le _) hnn)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (half_pos hw) hb.1 (by linarith)) hnn
  have hunion : Ioo (0 : ℝ) (w / 2) ∪ Ico (w / 2) w = Ioo 0 w :=
    Ioo_union_Ico_eq_Ioo (half_pos hw) (half_lt_self hw).le
  have hdisj : Disjoint (Ioo (0 : ℝ) (w / 2)) (Ico (w / 2) w) :=
    Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2.1 h1.2
  have hint : IntegrableOn (fun b : ℝ => b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
      min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) (Ioo 0 w) volume := by
    rw [← hunion]; exact h1_int.union h2_int
  refine ⟨hint, ?_⟩
  rw [← hunion, setIntegral_union hdisj measurableSet_Ico h1_int h2_int, mul_add]
  split_ifs with hw1
  · have hp1 : w ^ (-(1 : ℝ) / 2) * ∫ b in Ioo (0 : ℝ) (w / 2),
          b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
            min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
        (s / 2 - 1 / 2)⁻¹ * w ^ (-(1 : ℝ) / 2) := by
      have hpt : ∀ b ∈ Ioo (0 : ℝ) (w / 2),
          b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
            min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
          (w / 2) ^ (1 / 2 - s / 2) * b ^ (s / 2 - 3 / 2) := fun b hb => by
        rw [mul_assoc, hprod_eq b ⟨hb.1, hb.2.trans (half_lt_self hw)⟩, mul_comm]
        exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
          (Real.rpow_le_rpow_of_nonpos (half_pos hw) (show w / 2 ≤ w - b by linarith [hb.2])
            (by linarith))) (Real.rpow_nonneg hb.1.le _)
      calc w ^ (-(1 : ℝ) / 2) * ∫ b in Ioo (0 : ℝ) (w / 2), _
          ≤ w ^ (-(1 : ℝ) / 2) * ∫ b in Ioo (0 : ℝ) (w / 2),
              (w / 2) ^ (1 / 2 - s / 2) * b ^ (s / 2 - 3 / 2) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on h1_int
                ((integrableOn_Ioo_rpow (α := s / 2 - 3 / 2) (by linarith)).const_mul _)
                measurableSet_Ioo hpt)
              (Real.rpow_nonneg hw.le _)
        _ = w ^ (-(1 : ℝ) / 2) *
              ((w / 2) ^ (1 / 2 - s / 2) * ((w / 2) ^ (s / 2 - 1 / 2) / (s / 2 - 1 / 2))) := by
            rw [integral_const_mul, integral_Ioo_rpow (by linarith) (half_pos hw),
              show s / 2 - 3 / 2 + 1 = s / 2 - 1 / 2 by ring]
        _ = (s / 2 - 1 / 2)⁻¹ * w ^ (-(1 : ℝ) / 2) := by
            rw [div_eq_mul_inv ((w / 2) ^ (s / 2 - 1 / 2)), ← mul_assoc ((w / 2) ^ _),
              ← Real.rpow_add (half_pos hw),
              show 1 / 2 - s / 2 + (s / 2 - 1 / 2) = 0 by ring, Real.rpow_zero, one_mul, mul_comm]
    have hp2 : w ^ (-(1 : ℝ) / 2) * ∫ b in Ico (w / 2) w,
          b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
            min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
        (3 / 2 - s / 2)⁻¹ * w ^ (-(1 : ℝ) / 2) := by
      have hdom_a : IntegrableOn (fun b : ℝ => (w - b) ^ (1 / 2 - s / 2))
          (Ico (w / 2) w) volume := by
        rw [integrableOn_Ico_iff_integrableOn_Ioo]
        refine integrableOn_Ioo_sub_left (f := fun t => t ^ (1 / 2 - s / 2)) ?_
        rw [sub_self, show w - w / 2 = w / 2 by ring]
        exact integrableOn_Ioo_rpow (α := 1 / 2 - s / 2) (by linarith)
      have hpt : ∀ b ∈ Ico (w / 2) w,
          b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
            min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
          (w / 2) ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 - s / 2) := fun b hb => by
        have hb0 : 0 < b := lt_of_lt_of_le (half_pos hw) hb.1
        rw [mul_assoc, hprod_eq b ⟨hb0, hb.2⟩]
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (half_pos hw) hb.1 (by linarith))
          (min_le_left _ _)
          (le_min (Real.rpow_nonneg (sub_nonneg.2 hb.2.le) _)
            (Real.rpow_nonneg (sub_nonneg.2 hb.2.le) _))
          (Real.rpow_nonneg (half_pos hw).le _)
      calc w ^ (-(1 : ℝ) / 2) * ∫ b in Ico (w / 2) w, _
          ≤ w ^ (-(1 : ℝ) / 2) * ∫ b in Ico (w / 2) w,
              (w / 2) ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 - s / 2) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on h2_int (hdom_a.const_mul _) measurableSet_Ico hpt)
              (Real.rpow_nonneg hw.le _)
        _ = w ^ (-(1 : ℝ) / 2) * ((w / 2) ^ (s / 2 - 3 / 2) *
              ∫ t in Ioo (0 : ℝ) (w / 2), t ^ (1 / 2 - s / 2)) := by
            rw [integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioo,
              setIntegral_Ioo_sub_left (fun t => t ^ (1 / 2 - s / 2)) w (w / 2) w,
              sub_self, show w - w / 2 = w / 2 by ring]
        _ = (3 / 2 - s / 2)⁻¹ * w ^ (-(1 : ℝ) / 2) := by
            rw [integral_Ioo_rpow (by linarith) (half_pos hw),
              show 1 / 2 - s / 2 + 1 = 3 / 2 - s / 2 by ring,
              div_eq_mul_inv ((w / 2) ^ (3 / 2 - s / 2)),
              ← mul_assoc ((w / 2) ^ _), ← Real.rpow_add (half_pos hw),
              show s / 2 - 3 / 2 + (3 / 2 - s / 2) = 0 by ring, Real.rpow_zero, one_mul, mul_comm]
    calc _ ≤ (s / 2 - 1 / 2)⁻¹ * w ^ (-(1 : ℝ) / 2) +
            (3 / 2 - s / 2)⁻¹ * w ^ (-(1 : ℝ) / 2) := add_le_add hp1 hp2
      _ = C₁ * w ^ (-(1 : ℝ) / 2) := by dsimp only [C₁]; ring
      _ ≤ C * w ^ (-(1 : ℝ) / 2) := by gcongr; exact le_max_left _ _
  · have hw_gt : 1 < w := lt_of_not_ge hw1
    have hp1 : w ^ (-(1 : ℝ) / 2) * ∫ b in Ioo (0 : ℝ) (w / 2),
          b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
            min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
        2 * (s / 2 - 1 / 2)⁻¹ * w ^ (s / 2 - 2) := by
      have hpt : ∀ b ∈ Ioo (0 : ℝ) (w / 2),
          b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
            min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
          (w / 2) ^ (-(1 / 2) - s / 2) * b ^ (s / 2 - 3 / 2) := fun b hb => by
        rw [mul_assoc, hprod_eq b ⟨hb.1, hb.2.trans (half_lt_self hw)⟩, mul_comm]
        exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (half_pos hw) (show w / 2 ≤ w - b by linarith [hb.2])
            (by linarith))) (Real.rpow_nonneg hb.1.le _)
      have hpow : w ^ (-(3 : ℝ) / 2) ≤ w ^ (s / 2 - 2) :=
        Real.rpow_le_rpow_of_exponent_le hw_gt.le (by linarith)
      calc w ^ (-(1 : ℝ) / 2) * ∫ b in Ioo (0 : ℝ) (w / 2), _
          ≤ w ^ (-(1 : ℝ) / 2) * ∫ b in Ioo (0 : ℝ) (w / 2),
              (w / 2) ^ (-(1 / 2) - s / 2) * b ^ (s / 2 - 3 / 2) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on h1_int
                ((integrableOn_Ioo_rpow (α := s / 2 - 3 / 2) (by linarith)).const_mul _)
                measurableSet_Ioo hpt)
              (Real.rpow_nonneg hw.le _)
        _ = w ^ (-(1 : ℝ) / 2) *
              ((w / 2) ^ (-(1 / 2) - s / 2) * ((w / 2) ^ (s / 2 - 1 / 2) / (s / 2 - 1 / 2))) := by
            rw [integral_const_mul, integral_Ioo_rpow (by linarith) (half_pos hw),
              show s / 2 - 3 / 2 + 1 = s / 2 - 1 / 2 by ring]
        _ = 2 * (s / 2 - 1 / 2)⁻¹ * w ^ (-(3 : ℝ) / 2) := by
            rw [div_eq_mul_inv ((w / 2) ^ (s / 2 - 1 / 2)), ← mul_assoc ((w / 2) ^ _),
              ← Real.rpow_add (half_pos hw),
              show -(1 / 2) - s / 2 + (s / 2 - 1 / 2) = -(1 : ℝ) by ring, Real.rpow_neg_one,
              inv_div, div_eq_mul_inv 2 w, show w ^ (-(3 : ℝ) / 2) = w ^ (-(1 : ℝ) / 2) * w⁻¹ by
                rw [← Real.rpow_neg_one, ← Real.rpow_add hw]; congr 1; ring]
            ring
        _ ≤ 2 * (s / 2 - 1 / 2)⁻¹ * w ^ (s / 2 - 2) :=
            mul_le_mul_of_nonneg_left hpow
              (mul_nonneg zero_le_two (inv_nonneg.2 (by linarith)))
    have hp2 : w ^ (-(1 : ℝ) / 2) * ∫ b in Ico (w / 2) w,
          b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
            min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
        2 ^ (3 / 2 - s / 2) * Imin * w ^ (s / 2 - 2) := by
      have hcoef : w ^ (-(1 : ℝ) / 2) * (w / 2) ^ (s / 2 - 3 / 2) =
          2 ^ (3 / 2 - s / 2) * w ^ (s / 2 - 2) := by
        rw [Real.div_rpow hw.le zero_le_two, show s / 2 - 3 / 2 = -(3 / 2 - s / 2) by ring,
          Real.rpow_neg zero_le_two, div_inv_eq_mul, ← mul_assoc, ← Real.rpow_add hw,
          show -(1 : ℝ) / 2 + -(3 / 2 - s / 2) = s / 2 - 2 by ring, mul_comm]
      have hpt : ∀ b ∈ Ico (w / 2) w,
          b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
            min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
          (w / 2) ^ (s / 2 - 3 / 2) *
            min ((w - b) ^ (1 / 2 - s / 2)) ((w - b) ^ (-(1 / 2) - s / 2)) := fun b hb => by
        have hb0 : 0 < b := lt_of_lt_of_le (half_pos hw) hb.1
        rw [mul_assoc, hprod_eq b ⟨hb0, hb.2⟩]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (half_pos hw) hb.1 (by linarith))
          (le_min (Real.rpow_nonneg (sub_nonneg.2 hb.2.le) _)
            (Real.rpow_nonneg (sub_nonneg.2 hb.2.le) _))
      calc w ^ (-(1 : ℝ) / 2) * ∫ b in Ico (w / 2) w, _
          ≤ w ^ (-(1 : ℝ) / 2) * ∫ b in Ico (w / 2) w,
              (w / 2) ^ (s / 2 - 3 / 2) *
                min ((w - b) ^ (1 / 2 - s / 2)) ((w - b) ^ (-(1 / 2) - s / 2)) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on h2_int (h2_dom.const_mul _) measurableSet_Ico hpt)
              (Real.rpow_nonneg hw.le _)
        _ = (w ^ (-(1 : ℝ) / 2) * (w / 2) ^ (s / 2 - 3 / 2)) *
              ∫ t in Ioo (0 : ℝ) (w / 2),
                min (t ^ (1 / 2 - s / 2)) (t ^ (-(1 / 2) - s / 2)) := by
            rw [integral_const_mul, ← mul_assoc, MeasureTheory.integral_Ico_eq_integral_Ioo,
              setIntegral_Ioo_sub_left
                (fun t => min (t ^ (1 / 2 - s / 2)) (t ^ (-(1 / 2) - s / 2))) w (w / 2) w,
              sub_self, show w - w / 2 = w / 2 by ring]
        _ ≤ (w ^ (-(1 : ℝ) / 2) * (w / 2) ^ (s / 2 - 3 / 2)) *
              ∫ t in Ioi (0 : ℝ), min (t ^ (1 / 2 - s / 2)) (t ^ (-(1 / 2) - s / 2)) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set
                (integrableOn_Ioi_rpow_min (α := 1 / 2 - s / 2) (β := -(1 / 2) - s / 2)
                  (by linarith) (by linarith))
                ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) =>
                  le_min (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _))
                Ioo_subset_Ioi_self.eventuallySubset)
              (mul_nonneg (Real.rpow_nonneg hw.le _) (Real.rpow_nonneg (half_pos hw).le _))
        _ ≤ (w ^ (-(1 : ℝ) / 2) * (w / 2) ^ (s / 2 - 3 / 2)) * Imin := by
            gcongr
            have h := integral_Ioi_rpow_min_le (α := 1 / 2 - s / 2) (β := -(1 / 2) - s / 2)
              (by linarith) (by linarith)
            simpa only [Imin, show 1 / 2 - s / 2 + 1 = 3 / 2 - s / 2 by ring,
              show -(-(1 / 2) - s / 2 + 1) = s / 2 - 1 / 2 by ring] using h
        _ = 2 ^ (3 / 2 - s / 2) * Imin * w ^ (s / 2 - 2) := by rw [hcoef]; ring
    calc _ ≤ 2 * (s / 2 - 1 / 2)⁻¹ * w ^ (s / 2 - 2) +
            2 ^ (3 / 2 - s / 2) * Imin * w ^ (s / 2 - 2) := add_le_add hp1 hp2
      _ = C₂ * w ^ (s / 2 - 2) := by dsimp only [C₂]; ring
      _ ≤ C * w ^ (s / 2 - 2) := by gcongr; exact le_max_right _ _

end GradMajorant

/-- Vector-field subordination domination: for `1 < s < 2`,
`∫ u, |⟪u, v⟫| H_s(u) |R_s(z - u)| du ≤ C (|⟪z, v⟫| H_s(z) + ‖v‖ M_s(z))`
at every `z ≠ 0` (and everywhere when `d = 0`). -/
theorem exists_inner_besselRadGrad_conv_abs_besselDualityKernel_le
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v z : E), z ≠ 0 ∨ Module.finrank ℝ E = 0 →
      Integrable (fun u : E => |⟪u, v⟫| * besselRadGrad 1 s u * |besselDualityKernel s (z - u)|)
        volume ∧
      ∫ u : E, |⟪u, v⟫| * besselRadGrad 1 s u * |besselDualityKernel s (z - u)| ≤
        C * (|⟪z, v⟫| * besselRadGrad 1 s z + ‖v‖ * besselGradAuxMajorant s z) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨m, Cm, hm_meas, hm_nn, hCm, hm_bd, hm_dom⟩ :=
    exists_besselDualitySubordinateWeight E hs0 hs2
  obtain ⟨Ca, hCa, ha_bd⟩ := integral_Ioo_rpow_mul_min_le hs0 hs2
  obtain ⟨Cb, hCb, hb_bd⟩ := integral_Ioo_rpow_grad_mul_min_le hs1 hs2
  set M₀ : ℝ := ∫ y : E, ‖y‖ * heatKernel 1 y
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun y =>
    mul_nonneg (norm_nonneg y) (heatKernel_pos zero_lt_one y).le
  set Ginv : ℝ := (Real.Gamma (s / 2))⁻¹
  have hGinv : 0 < Ginv := inv_pos.2 (Real.Gamma_pos_of_pos (half_pos hs0))
  set C : ℝ := max (Cm * Ca) (2⁻¹ * Ginv * Cm * M₀ * Cb + 1)
  have hC : 0 < C := lt_of_lt_of_le (mul_pos hCm hCa) (le_max_left _ _)
  refine ⟨C, hC, fun v z hz => ?_⟩
  rcases hz with hz0 | hd0
  · have hmK := measurable_heatKernel_prod E
    set W : ℝ → ℝ := fun b => Ginv * (b ^ (s / 2 - 1) * Real.exp (-b) * (2 * b)⁻¹)
    have hW_meas : Measurable W :=
      measurable_const.mul (((measurable_id.pow_const _).mul
        (Real.continuous_exp.measurable.comp measurable_neg)).mul
          (measurable_const.mul measurable_id).inv)
    have hW_nn : ∀ b : ℝ, 0 < b → 0 ≤ W b := fun b hb => by dsimp only [W]; positivity
    have hH_le : ∀ u : E, ENNReal.ofReal (|⟪u, v⟫| * besselRadGrad 1 s u) ≤
        ∫⁻ b in Ioi (0 : ℝ),
          ENNReal.ofReal (|⟪u, v⟫| * W b * heatKernel b u) := fun u => by
      rw [besselRadGrad_def, ← mul_assoc, ← integral_const_mul]
      have hcongr : ∫ b in Ioi (0 : ℝ), (|⟪u, v⟫| * (Real.Gamma (s / 2))⁻¹) *
            (b ^ (s / 2 - 1) * Real.exp (-(1 * b)) * ((2 * b)⁻¹ * heatKernel b u)) =
          ∫ b in Ioi (0 : ℝ), if 0 < b then |⟪u, v⟫| * W b * heatKernel b u else 0 :=
        setIntegral_congr_fun measurableSet_Ioi fun b hb => by
          simp only [Set.mem_Ioi.1 hb, ↓reduceIte, W, Ginv, one_mul]; ring
      rw [hcongr]
      refine (ofReal_integral_le_lintegral fun b => by
        split_ifs with hb
        · exact mul_nonneg (mul_nonneg (abs_nonneg _) (hW_nn b hb)) (heatKernel_pos hb u).le
        · exact le_rfl).trans
          (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun b hb => by
            simp [Set.mem_Ioi.1 hb]))
    have hm1 : Measurable (fun p : E × ℝ =>
        ENNReal.ofReal (|⟪p.1, v⟫| * W p.2 * heatKernel p.2 p.1)) :=
      ENNReal.measurable_ofReal.comp
        ((((continuous_inner.comp (continuous_fst.prodMk continuous_const)).abs.measurable).mul
          (hW_meas.comp measurable_snd)).mul
            (hmK.comp (measurable_snd.prodMk measurable_fst)))
    have hm2 : Measurable (fun p : E × ℝ =>
        ENNReal.ofReal (m p.2 * heatKernel p.2 (z - p.1))) :=
      ENNReal.measurable_ofReal.comp
        ((hm_meas.comp measurable_snd).mul
          (hmK.comp (measurable_snd.prodMk (measurable_const.sub measurable_fst))))
    have hstep_u : ∀ (b a : ℝ), 0 < b → 0 < a →
        ∫⁻ u : E, ENNReal.ofReal (|⟪u, v⟫| * heatKernel b u * heatKernel a (z - u)) ≤
          ENNReal.ofReal (((b / (a + b)) * |⟪z, v⟫| +
            ‖v‖ * Real.sqrt (a * b / (a + b)) * M₀) *
              heatKernel (a + b) z) := fun b a hb ha => by
      have hab : 0 < a + b := add_pos ha hb
      set σ : ℝ := a * b / (a + b)
      have hσ : 0 < σ := by positivity
      set c : E := (b / (a + b)) • z
      have hpt : ∀ u : E, |⟪u, v⟫| * heatKernel b u * heatKernel a (z - u) ≤
          ((b / (a + b)) * |⟪z, v⟫| * heatKernel (a + b) z) * heatKernel σ (u - c) +
            (‖v‖ * heatKernel (a + b) z) *
              (‖u - c‖ * heatKernel σ (u - c)) := fun u => by
        rw [mul_assoc, heatKernel_mul_heatKernel_sub ha hb z u]
        have htri : |⟪u, v⟫| ≤ (b / (a + b)) * |⟪z, v⟫| + ‖v‖ * ‖u - c‖ := by
          have hu : u = c + (u - c) := by abel
          have hadd : ⟪u, v⟫ = ⟪c, v⟫ + ⟪u - c, v⟫ := by conv_lhs => rw [hu]; rw [inner_add_left]
          calc |⟪u, v⟫| = |⟪c, v⟫ + ⟪u - c, v⟫| := by rw [hadd]
            _ ≤ |⟪c, v⟫| + |⟪u - c, v⟫| := abs_add_le _ _
            _ ≤ (b / (a + b)) * |⟪z, v⟫| + ‖v‖ * ‖u - c‖ := by
                refine add_le_add ?_ ?_
                · dsimp only [c]
                  rw [inner_smul_left, RCLike.conj_to_real, abs_mul,
                    abs_of_nonneg (div_nonneg hb.le hab.le)]
                · rw [mul_comm ‖v‖]; exact abs_real_inner_le_norm (u - c) v
        have hKK : 0 ≤ heatKernel (a + b) z * heatKernel σ (u - c) :=
          mul_nonneg (heatKernel_pos hab z).le (heatKernel_pos hσ (u - c)).le
        calc |⟪u, v⟫| * (heatKernel (a + b) z * heatKernel σ (u - c))
            ≤ ((b / (a + b)) * |⟪z, v⟫| + ‖v‖ * ‖u - c‖) *
                (heatKernel (a + b) z * heatKernel σ (u - c)) :=
              mul_le_mul_of_nonneg_right htri hKK
          _ = _ := by ring
      have hi1 : Integrable (fun u : E =>
          ((b / (a + b)) * |⟪z, v⟫| * heatKernel (a + b) z) * heatKernel σ (u - c)) volume :=
        ((integrable_heatKernel hσ).comp_sub_right c).const_mul _
      have hi2 : Integrable (fun u : E =>
          (‖v‖ * heatKernel (a + b) z) * (‖u - c‖ * heatKernel σ (u - c))) volume :=
        ((integrable_norm_mul_heatKernel hσ).comp_sub_right c).const_mul _
      calc ∫⁻ u : E, ENNReal.ofReal (|⟪u, v⟫| * heatKernel b u * heatKernel a (z - u))
          ≤ ∫⁻ u : E, ENNReal.ofReal
              (((b / (a + b)) * |⟪z, v⟫| * heatKernel (a + b) z) * heatKernel σ (u - c) +
                (‖v‖ * heatKernel (a + b) z) * (‖u - c‖ * heatKernel σ (u - c))) :=
            lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hpt u)
        _ = ENNReal.ofReal (∫ u : E,
              (((b / (a + b)) * |⟪z, v⟫| * heatKernel (a + b) z) * heatKernel σ (u - c) +
                (‖v‖ * heatKernel (a + b) z) * (‖u - c‖ * heatKernel σ (u - c)))) :=
            (ofReal_integral_eq_lintegral_ofReal (hi1.add hi2)
              (Eventually.of_forall fun u => by
                have hK1 := (heatKernel_pos hab z).le
                have hK2 := (heatKernel_pos hσ (u - c)).le
                dsimp only [Pi.add_apply]; positivity)).symm
        _ = ENNReal.ofReal (((b / (a + b)) * |⟪z, v⟫| +
              ‖v‖ * Real.sqrt (a * b / (a + b)) * M₀) * heatKernel (a + b) z) := by
            congr 1
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
              integral_sub_right_eq_self (fun y => heatKernel σ y) c,
              integral_sub_right_eq_self (fun y => ‖y‖ * heatKernel σ y) c,
              integral_heatKernel hσ, integral_norm_mul_heatKernel hσ]
            dsimp only [M₀, σ]; ring
    have hlint : ∫⁻ u : E, ENNReal.ofReal
          (|⟪u, v⟫| * besselRadGrad 1 s u * |besselDualityKernel s (z - u)|) ≤
        ENNReal.ofReal
          (C * (|⟪z, v⟫| * besselRadGrad 1 s z + ‖v‖ * besselGradAuxMajorant s z)) := by
      calc ∫⁻ u : E, ENNReal.ofReal
              (|⟪u, v⟫| * besselRadGrad 1 s u * |besselDualityKernel s (z - u)|)
          = ∫⁻ u : E, ENNReal.ofReal (|⟪u, v⟫| * besselRadGrad 1 s u) *
              ENNReal.ofReal |besselDualityKernel s (z - u)| :=
            lintegral_congr fun u =>
              ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (besselRadGrad_nonneg 1 hs0 u))
        _ ≤ ∫⁻ u : E,
              (∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (|⟪u, v⟫| * W b * heatKernel b u)) *
              (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a (z - u))) :=
            lintegral_mono fun u => mul_le_mul' (hH_le u) (hm_dom (z - u))
        _ = ∫⁻ u : E, ∫⁻ b in Ioi (0 : ℝ),
              ENNReal.ofReal (|⟪u, v⟫| * W b * heatKernel b u) *
                ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a (z - u)) := by
            refine lintegral_congr fun u => ?_
            exact (lintegral_mul_const _ (hm1.comp (measurable_const.prodMk measurable_id))).symm
        _ = ∫⁻ b in Ioi (0 : ℝ), ∫⁻ u : E,
              ENNReal.ofReal (|⟪u, v⟫| * W b * heatKernel b u) *
                ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a (z - u)) := by
            have hm_out : Measurable (fun p : E × ℝ =>
                ENNReal.ofReal (|⟪p.1, v⟫| * W p.2 * heatKernel p.2 p.1) *
                  ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a (z - p.1))) :=
              hm1.mul (hm2.lintegral_prod_right'.comp measurable_fst)
            exact lintegral_lintegral_swap hm_out.aemeasurable
        _ = ∫⁻ b in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ), ∫⁻ u : E,
              ENNReal.ofReal (|⟪u, v⟫| * W b * heatKernel b u) *
                ENNReal.ofReal (m a * heatKernel a (z - u)) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun b _ => ?_
            have hswap : ∫⁻ u : E, ENNReal.ofReal (|⟪u, v⟫| * W b * heatKernel b u) *
                  (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (m a * heatKernel a (z - u))) =
                ∫⁻ u : E, ∫⁻ a in Ioi (0 : ℝ),
                  ENNReal.ofReal (|⟪u, v⟫| * W b * heatKernel b u) *
                    ENNReal.ofReal (m a * heatKernel a (z - u)) := by
              refine lintegral_congr fun u => ?_
              exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
            rw [hswap]
            have hm_in : Measurable (fun p : E × ℝ =>
                ENNReal.ofReal (|⟪p.1, v⟫| * W b * heatKernel b p.1) *
                  ENNReal.ofReal (m p.2 * heatKernel p.2 (z - p.1))) :=
              (hm1.comp (measurable_fst.prodMk measurable_const)).mul hm2
            exact lintegral_lintegral_swap hm_in.aemeasurable
        _ ≤ ∫⁻ b in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ),
              ENNReal.ofReal (W b * m a * ((b / (a + b)) * |⟪z, v⟫| +
                ‖v‖ * Real.sqrt (a * b / (a + b)) * M₀) * heatKernel (a + b) z) := by
            refine setLIntegral_mono' measurableSet_Ioi fun b (hb : 0 < b) => ?_
            refine setLIntegral_mono' measurableSet_Ioi fun a (ha : 0 < a) => ?_
            have hpull : ∫⁻ u : E, ENNReal.ofReal (|⟪u, v⟫| * W b * heatKernel b u) *
                  ENNReal.ofReal (m a * heatKernel a (z - u)) =
                ENNReal.ofReal (W b * m a) *
                  ∫⁻ u : E, ENNReal.ofReal
                    (|⟪u, v⟫| * heatKernel b u * heatKernel a (z - u)) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun u => ?_
              rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hW_nn b hb)),
                ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (hm_nn a ha),
                ENNReal.ofReal_mul (hW_nn b hb),
                ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (heatKernel_pos hb u).le),
                ENNReal.ofReal_mul (abs_nonneg _)]
              ring
            rw [hpull]
            refine (mul_le_mul_right (hstep_u b a hb ha) _).trans (le_of_eq ?_)
            rw [← ENNReal.ofReal_mul (mul_nonneg (hW_nn b hb) (hm_nn a ha))]
            congr 1; ring
        _ = ∫⁻ w in Ioi (0 : ℝ), ∫⁻ b in Ioo (0 : ℝ) w,
              ENNReal.ofReal (W b * m (w - b) * ((b / w) * |⟪z, v⟫| +
                ‖v‖ * Real.sqrt ((w - b) * b / w) * M₀) * heatKernel w z) := by
            have hF : Measurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal (W p.1 * m p.2 * ((p.1 / (p.1 + p.2)) * |⟪z, v⟫| +
                  ‖v‖ * Real.sqrt (p.2 * p.1 / (p.1 + p.2)) * M₀) *
                    heatKernel (p.1 + p.2) z)) :=
              ENNReal.measurable_ofReal.comp
                ((((hW_meas.comp measurable_fst).mul (hm_meas.comp measurable_snd)).mul
                  (((measurable_fst.div (measurable_fst.add measurable_snd)).mul
                    measurable_const).add
                    ((measurable_const.mul (Real.continuous_sqrt.measurable.comp
                      ((measurable_snd.mul measurable_fst).div
                        (measurable_fst.add measurable_snd)))).mul measurable_const))).mul
                  (hmK.comp ((measurable_fst.add measurable_snd).prodMk measurable_const)))
            exact lintegral_Ioi_Ioi_add_eq
              (fun b a w => ENNReal.ofReal (W b * m a * ((b / w) * |⟪z, v⟫| +
                ‖v‖ * Real.sqrt (a * b / w) * M₀) * heatKernel w z)) hF
        _ ≤ ∫⁻ w in Ioi (0 : ℝ),
              ENNReal.ofReal (C * (|⟪z, v⟫| * W w +
                ‖v‖ * ((if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) *
                  Real.exp (-w))) * heatKernel w z) := by
            refine setLIntegral_mono' measurableSet_Ioi fun w (hw : 0 < w) => ?_
            have hK : 0 < heatKernel w z := heatKernel_pos hw z
            set aux : ℝ := if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)
            have haux_nn : 0 ≤ aux := by dsimp only [aux]; split_ifs <;> positivity
            set Acoef : ℝ :=
              2⁻¹ * Ginv * Cm * |⟪z, v⟫| * w⁻¹ * Real.exp (-w) * heatKernel w z
            set Bcoef : ℝ :=
              2⁻¹ * Ginv * Cm * ‖v‖ * M₀ * Real.exp (-w) * heatKernel w z
            have hA_nn : 0 ≤ Acoef := by dsimp only [Acoef]; positivity
            have hB_nn : 0 ≤ Bcoef := by dsimp only [Bcoef]; positivity
            have hpt : ∀ b ∈ Ioo (0 : ℝ) w,
                W b * m (w - b) * ((b / w) * |⟪z, v⟫| +
                    ‖v‖ * Real.sqrt ((w - b) * b / w) * M₀) * heatKernel w z ≤
                  Acoef * (b ^ (s / 2 - 1) *
                    min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) +
                  (Bcoef * w ^ (-(1 : ℝ) / 2)) *
                    (b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
                    min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) := fun b hb => by
              have hb0 : 0 < b := hb.1
              have hwb : 0 < w - b := sub_pos.2 hb.2
              have hm_le : Real.exp (-b) * m (w - b) ≤
                  Cm * Real.exp (-w) *
                    min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) := by
                have hexp : Real.exp (-b) * m (w - b) =
                    Real.exp (-w) * (Real.exp (w - b) * m (w - b)) := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
                rw [hexp]
                calc Real.exp (-w) * (Real.exp (w - b) * m (w - b))
                    ≤ Real.exp (-w) * (Cm * min ((w - b) ^ (-(s / 2)))
                        ((w - b) ^ (-(1 + s / 2)))) :=
                      mul_le_mul_of_nonneg_left (hm_bd (w - b) hwb) (Real.exp_pos _).le
                  _ = _ := by ring
              have hsqrt : Real.sqrt ((w - b) * b / w) =
                  w ^ (-(1 : ℝ) / 2) * b ^ (1 / 2 : ℝ) * (w - b) ^ (1 / 2 : ℝ) := by
                rw [Real.sqrt_eq_rpow, div_eq_mul_inv,
                  Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow hwb.le hb0.le, Real.inv_rpow hw.le, ← Real.rpow_neg hw.le]
                rw [show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]; ring
              have hpow1 : b ^ (s / 2 - 1) * (2 * b)⁻¹ * (b / w) =
                  2⁻¹ * w⁻¹ * b ^ (s / 2 - 1) := by
                rw [mul_inv, div_eq_mul_inv]; field_simp [hb0.ne', hw.ne']
              have hpow2 : b ^ (s / 2 - 1) * (2 * b)⁻¹ * b ^ (1 / 2 : ℝ) =
                  2⁻¹ * b ^ (s / 2 - 3 / 2) := by
                rw [mul_inv,
                  show b ^ (s / 2 - 1) * (2⁻¹ * b⁻¹) * b ^ (1 / 2 : ℝ) =
                    2⁻¹ * (b ^ (s / 2 - 1) * b⁻¹ * b ^ (1 / 2 : ℝ)) by ring,
                  ← Real.rpow_neg_one b, ← Real.rpow_add hb0, ← Real.rpow_add hb0]
                congr 2; ring
              have hrew : W b * m (w - b) * ((b / w) * |⟪z, v⟫| +
                    ‖v‖ * Real.sqrt ((w - b) * b / w) * M₀) * heatKernel w z =
                  Ginv * (Real.exp (-b) * m (w - b)) * heatKernel w z *
                    ((b ^ (s / 2 - 1) * (2 * b)⁻¹ * (b / w)) * |⟪z, v⟫| +
                      ‖v‖ * M₀ * w ^ (-(1 : ℝ) / 2) *
                        (b ^ (s / 2 - 1) * (2 * b)⁻¹ * b ^ (1 / 2 : ℝ)) *
                          (w - b) ^ (1 / 2 : ℝ)) := by
                rw [hsqrt]; dsimp only [W]; ring
              rw [hrew, hpow1, hpow2]
              have hpos_br : 0 ≤ 2⁻¹ * w⁻¹ * b ^ (s / 2 - 1) * |⟪z, v⟫| +
                  ‖v‖ * M₀ * w ^ (-(1 : ℝ) / 2) * (2⁻¹ * b ^ (s / 2 - 3 / 2)) *
                    (w - b) ^ (1 / 2 : ℝ) := by positivity
              calc Ginv * (Real.exp (-b) * m (w - b)) * heatKernel w z * _
                  ≤ Ginv * (Cm * Real.exp (-w) *
                      min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) *
                      heatKernel w z * _ := by gcongr
                _ = _ := by dsimp only [Acoef, Bcoef]; ring
            have hiA := (ha_bd w hw).1.const_mul Acoef
            have hiB := (hb_bd w hw).1.const_mul (Bcoef * w ^ (-(1 : ℝ) / 2))
            calc ∫⁻ b in Ioo (0 : ℝ) w, ENNReal.ofReal
                    (W b * m (w - b) * ((b / w) * |⟪z, v⟫| +
                      ‖v‖ * Real.sqrt ((w - b) * b / w) * M₀) * heatKernel w z)
                ≤ ∫⁻ b in Ioo (0 : ℝ) w, ENNReal.ofReal
                    (Acoef * (b ^ (s / 2 - 1) *
                        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) +
                      (Bcoef * w ^ (-(1 : ℝ) / 2)) * (b ^ (s / 2 - 3 / 2) *
                        (w - b) ^ (1 / 2 : ℝ) *
                        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))))) :=
                  setLIntegral_mono' measurableSet_Ioo fun b hb =>
                    ENNReal.ofReal_le_ofReal (hpt b hb)
              _ = ENNReal.ofReal (∫ b in Ioo (0 : ℝ) w,
                    (Acoef * (b ^ (s / 2 - 1) *
                        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))) +
                      (Bcoef * w ^ (-(1 : ℝ) / 2)) * (b ^ (s / 2 - 3 / 2) *
                        (w - b) ^ (1 / 2 : ℝ) *
                        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2)))))) :=
                  (ofReal_integral_eq_lintegral_ofReal (hiA.add hiB)
                    ((ae_restrict_mem measurableSet_Ioo).mono fun b hb => by
                      have hwb : 0 ≤ w - b := sub_nonneg.2 hb.2.le
                      have hmn : 0 ≤ min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) :=
                        le_min (Real.rpow_nonneg hwb _) (Real.rpow_nonneg hwb _)
                      have hb0 : 0 ≤ b := hb.1.le
                      dsimp only [Pi.add_apply]; positivity)).symm
              _ ≤ ENNReal.ofReal (C * (|⟪z, v⟫| * W w +
                    ‖v‖ * (aux * Real.exp (-w))) * heatKernel w z) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  rw [integral_add hiA hiB, integral_const_mul, integral_const_mul]
                  have hA_bd : Acoef * ∫ b in Ioo (0 : ℝ) w, b ^ (s / 2 - 1) *
                        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
                      (Cm * Ca) * (|⟪z, v⟫| * W w) * heatKernel w z := by
                    calc Acoef * _ ≤ Acoef * (Ca * w ^ (s / 2 - 1)) :=
                          mul_le_mul_of_nonneg_left (ha_bd w hw).2 hA_nn
                      _ = (Cm * Ca) * (|⟪z, v⟫| * W w) * heatKernel w z := by
                          dsimp only [Acoef, W]; rw [mul_inv]; ring
                  have hB_bd : (Bcoef * w ^ (-(1 : ℝ) / 2)) * ∫ b in Ioo (0 : ℝ) w,
                        b ^ (s / 2 - 3 / 2) * (w - b) ^ (1 / 2 : ℝ) *
                        min ((w - b) ^ (-(s / 2))) ((w - b) ^ (-(1 + s / 2))) ≤
                      (2⁻¹ * Ginv * Cm * M₀ * Cb + 1) *
                        (‖v‖ * (aux * Real.exp (-w))) * heatKernel w z := by
                    rw [mul_assoc Bcoef]
                    calc Bcoef * (w ^ (-(1 : ℝ) / 2) * _)
                        ≤ Bcoef * (Cb * aux) := mul_le_mul_of_nonneg_left (hb_bd w hw).2 hB_nn
                      _ = (2⁻¹ * Ginv * Cm * M₀ * Cb) *
                            (‖v‖ * (aux * Real.exp (-w))) * heatKernel w z := by
                          dsimp only [Bcoef]; ring
                      _ ≤ (2⁻¹ * Ginv * Cm * M₀ * Cb + 1) *
                            (‖v‖ * (aux * Real.exp (-w))) * heatKernel w z := by
                          gcongr; linarith
                  have hle1 : Cm * Ca ≤ C := le_max_left _ _
                  have hle2 : 2⁻¹ * Ginv * Cm * M₀ * Cb + 1 ≤ C := le_max_right _ _
                  calc _ ≤ (Cm * Ca) * (|⟪z, v⟫| * W w) * heatKernel w z +
                          (2⁻¹ * Ginv * Cm * M₀ * Cb + 1) *
                            (‖v‖ * (aux * Real.exp (-w))) * heatKernel w z :=
                        add_le_add hA_bd hB_bd
                    _ ≤ C * (|⟪z, v⟫| * W w) * heatKernel w z +
                          C * (‖v‖ * (aux * Real.exp (-w))) * heatKernel w z := by
                        have hW0 := hW_nn w hw
                        exact add_le_add
                          (mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_right hle1 (by positivity)) hK.le)
                          (mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_right hle2 (by positivity)) hK.le)
                    _ = _ := by ring
        _ = ENNReal.ofReal
              (C * (|⟪z, v⟫| * besselRadGrad 1 s z + ‖v‖ * besselGradAuxMajorant s z)) := by
            have hiW : IntegrableOn (fun w : ℝ => (C * |⟪z, v⟫|) * (W w * heatKernel w z))
                (Ioi 0) volume := by
              have h := integrableOn_besselRadGradSubordinate (E := E) zero_lt_one (s := s) hz0
              refine IntegrableOn.congr_fun (h.const_mul (C * |⟪z, v⟫| * Ginv))
                (fun w _ => ?_) measurableSet_Ioi
              dsimp only [W]; rw [one_mul]; ring
            have hiM : IntegrableOn (fun w : ℝ => (C * ‖v‖) *
                ((if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) *
                  Real.exp (-w) * heatKernel w z)) (Ioi 0) volume :=
              (integrableOn_besselGradAuxSubordinate hs2 (Or.inl hz0)).const_mul _
            have htot : IntegrableOn (fun w : ℝ => C * (|⟪z, v⟫| * W w +
                ‖v‖ * ((if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) *
                  Real.exp (-w))) * heatKernel w z) (Ioi 0) volume :=
              IntegrableOn.congr_fun (hiW.add hiM)
                (fun w _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
            rw [← ofReal_integral_eq_lintegral_ofReal htot
              ((ae_restrict_mem measurableSet_Ioi).mono fun w (hw : 0 < w) => by
                have hK := (heatKernel_pos hw z).le
                have hW0 := hW_nn w hw
                have haux : 0 ≤ (if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) := by
                  split_ifs <;> positivity
                positivity)]
            congr 1
            have hcongr : ∫ w in Ioi (0 : ℝ), C * (|⟪z, v⟫| * W w +
                  ‖v‖ * ((if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) *
                    Real.exp (-w))) * heatKernel w z =
                (∫ w in Ioi (0 : ℝ), (C * |⟪z, v⟫|) * (W w * heatKernel w z)) +
                (∫ w in Ioi (0 : ℝ), (C * ‖v‖) *
                  ((if w ≤ 1 then w ^ (-(1 : ℝ) / 2) else w ^ (s / 2 - 2)) *
                    Real.exp (-w) * heatKernel w z)) := by
              rw [← integral_add hiW hiM]
              exact setIntegral_congr_fun measurableSet_Ioi fun w _ => by ring
            rw [hcongr, integral_const_mul, integral_const_mul, ← besselGradAuxMajorant_def]
            have hW_int : ∫ w in Ioi (0 : ℝ), W w * heatKernel w z = besselRadGrad 1 s z := by
              rw [besselRadGrad_def, ← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
              dsimp only [W, Ginv]; rw [one_mul]; ring
            rw [hW_int]; ring
    have hH_meas : Measurable (fun u : E => besselRadGrad 1 s u) := by
      have hsub : Measurable (fun p : E × ℝ =>
          p.2 ^ (s / 2 - 1) * Real.exp (-(1 * p.2)) * ((2 * p.2)⁻¹ * heatKernel p.2 p.1)) :=
        (((measurable_snd.pow_const _).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd).neg)).mul
            ((measurable_const.mul measurable_snd).inv.mul
              (hmK.comp (measurable_snd.prodMk measurable_fst))))
      have heq : (fun u : E => besselRadGrad 1 s u) = fun u =>
          (Real.Gamma (s / 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
            t ^ (s / 2 - 1) * Real.exp (-(1 * t)) * ((2 * t)⁻¹ * heatKernel t u) :=
        funext fun u => besselRadGrad_def 1 s u
      rw [heq]
      exact (hsub.stronglyMeasurable.integral_prod_right.const_mul _).measurable
    set g : E → ℝ := fun u => |⟪u, v⟫| * besselRadGrad 1 s u * |besselDualityKernel s (z - u)|
    have h_in : AEStronglyMeasurable (fun u : E => |⟪u, v⟫|) volume :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).abs.aestronglyMeasurable
    have hmeas_f : AEStronglyMeasurable g volume :=
      (h_in.mul hH_meas.aestronglyMeasurable).mul
        (continuous_abs.comp_aestronglyMeasurable
          ((integrable_besselDualityKernel hs0 hs2).comp_sub_left z).aestronglyMeasurable)
    have hf_nn : ∀ u : E, 0 ≤ g u := fun u =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (besselRadGrad_nonneg 1 hs0 u)) (abs_nonneg _)
    have hfin : HasFiniteIntegral g volume := by
      rw [HasFiniteIntegral]
      have hcongr : ∫⁻ u : E, ‖g u‖ₑ = ∫⁻ u : E, ENNReal.ofReal (g u) :=
        lintegral_congr fun u => by rw [Real.eNorm_eq_ofReal (hf_nn u)]
      rw [hcongr]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    have hint_f : Integrable g volume := ⟨hmeas_f, hfin⟩
    refine ⟨hint_f, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (add_nonneg
      (mul_nonneg (abs_nonneg _) (besselRadGrad_nonneg 1 hs0 z))
      (mul_nonneg (norm_nonneg v) (besselGradAuxMajorant_nonneg s z)))),
      ofReal_integral_eq_lintegral_ofReal hint_f (Eventually.of_forall hf_nn)]
    exact hlint
  · have hsub : Subsingleton E := Module.finrank_zero_iff.1 hd0
    have hv0 : v = 0 := hsub.elim v 0
    subst hv0
    simp only [inner_zero_right, abs_zero, zero_mul, norm_zero, add_zero, mul_zero]
    exact ⟨integrable_zero _ _ _, by simp⟩

end ProbabilityTheory
