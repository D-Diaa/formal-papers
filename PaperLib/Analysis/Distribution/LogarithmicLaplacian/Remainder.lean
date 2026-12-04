module

public import PaperLib.Analysis.Distribution.LogarithmicLaplacian.HelmholtzHeat
public import PaperLib.Analysis.Distribution.LogarithmicLaplacian.Pointwise

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive Heat-Subordination Remainder of the Chen–Véron Kernel

This module isolates and analyzes the positive heat-subordination remainder `chenVeronRemainder`
(`R_log`) in the decomposition `Φ_log(x) = ψ_d ‖x‖ + R_log(x)` (`d ≥ 3`) under standard Lean
axioms:

1. **Heat-subordination difference weight** (`Distribution.helmholtzHeatWeight`):
   `h_t(v) = ∫_{s > 0} (v ^ (t - 1) - (v + s) ^ (t - 1)) e ^ (-s) ds`, satisfying
   `0 ≤ h_t(v) ≤ v ^ (t - 1)` for `t < 1` and `v > 0`.
2. **Exact decomposition of `Φ_log`**
   (`Distribution.integral_riesz_add_helmholtz_eq_add_chenVeronRemainder`): combining the Dirac
   Riesz kernel `(I_{2t} δ_0)(x)` with the improper ball Riesz limit of `ψ_d` cancels the singular
   endpoint at `t = 1` into `ψ_d ‖x‖ + R_log(x)`.
3. **Global Fubini/Tonelli pairing, local integrability, `L_0^1` membership, and exterior decay**
   (`Distribution.integrable_chenVeronRemainder_smul_and_integral_eq`,
   `Distribution.locallyIntegrable_chenVeronRemainder`,
   `Distribution.locallyIntegrable_helmholtz_add_chenVeronRemainder`,
   `Distribution.exists_norm_helmholtz_add_chenVeronRemainder_le_rpow`,
   `Distribution.memLogTail_helmholtz_add_chenVeronRemainder`,
   `Distribution.exists_norm_helmholtz_add_chenVeronRemainder_le_div_log`).

## Main declarations

* `Distribution.helmholtzHeatWeight`, `Distribution.chenVeronRemainder`: remainder weight `h_t(v)`
  and spatial kernel `R_log(x)`.
* `Distribution.integral_riesz_add_helmholtz_eq_add_chenVeronRemainder`: algebraic reduction of the
  `t ∈ [0, 1]` Riesz integrals to `ψ_d ‖x‖ + R_log(x)`.
* `Distribution.integrable_chenVeronRemainder_smul_and_integral_eq`: product Fubini theorem against
  bounded integrable test profiles `w : E → ℂ`.
* `Distribution.locallyIntegrable_helmholtz_add_chenVeronRemainder`,
  `Distribution.memLogTail_helmholtz_add_chenVeronRemainder`,
  `Distribution.exists_norm_helmholtz_add_chenVeronRemainder_le_div_log`: local integrability,
  `L_0^1(E)` membership, and `O(‖x‖ ^ ((3 - d) / 2) / log ‖x‖)` exterior decay for all `d ≥ 3`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Distribution

/-! ### 1. Heat-subordination difference weight `helmholtzHeatWeight` -/

section Weight

/-- Nonnegative heat-subordination difference weight
`h_t(v) = ∫ s in Ioi 0, (v ^ (t - 1) - (v + s) ^ (t - 1)) * exp (-s)`. -/
@[expose] def helmholtzHeatWeight (t v : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), (v ^ (t - 1) - (v + s) ^ (t - 1)) * Real.exp (-s)

/-- Definitional unfolding of `Distribution.helmholtzHeatWeight`. -/
theorem helmholtzHeatWeight_def (t v : ℝ) :
    helmholtzHeatWeight t v =
      ∫ s in Ioi (0 : ℝ), (v ^ (t - 1) - (v + s) ^ (t - 1)) * Real.exp (-s) := rfl

private lemma integrableOn_exp_neg_Ioi :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi (0 : ℝ)) volume ∧
      ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 :=
  ⟨by simpa using Real.GammaIntegral_convergent (s := 1) one_pos,
   by simpa [Real.Gamma_one] using (Real.Gamma_eq_integral one_pos).symm⟩

private lemma integrableOn_shift_rpow_mul_exp {t v : ℝ} (ht1 : t < 1) (hv : 0 < v) :
    IntegrableOn (fun s : ℝ ↦ (v + s) ^ (t - 1) * Real.exp (-s)) (Ioi 0) volume ∧
      0 ≤ ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) ∧
      ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) ≤ v ^ (t - 1) := by
  have hexp := integrableOn_exp_neg_Ioi
  have hint : IntegrableOn (fun s : ℝ ↦ (v + s) ^ (t - 1) * Real.exp (-s)) (Ioi 0) volume := by
    refine (hexp.1.const_mul (v ^ (t - 1))).mono'
      ((((measurable_const.add measurable_id).pow measurable_const).mul
        measurable_id.neg.exp).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hv (by linarith) (by linarith)) (Real.exp_pos _).le
  refine ⟨hint, setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le, ?_⟩
  calc ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s)
      ≤ ∫ s in Ioi (0 : ℝ), v ^ (t - 1) * Real.exp (-s) :=
        setIntegral_mono_on hint (hexp.1.const_mul _) measurableSet_Ioi fun s hs ↦
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hv (by linarith [mem_Ioi.mp hs]) (by linarith))
            (Real.exp_pos _).le
    _ = v ^ (t - 1) := by rw [integral_const_mul, hexp.2, mul_one]

/-- Explicit difference identity `h_t(v) = v ^ (t - 1) - ∫_{s > 0} (v + s) ^ (t - 1) e ^ (-s) ds`
for `t < 1` and `v > 0`. -/
theorem helmholtzHeatWeight_eq_sub {t v : ℝ} (ht1 : t < 1) (hv : 0 < v) :
    helmholtzHeatWeight t v =
      v ^ (t - 1) - ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) := by
  have hexp := integrableOn_exp_neg_Ioi
  have hsh := integrableOn_shift_rpow_mul_exp ht1 hv
  rw [helmholtzHeatWeight_def]
  have heq : (fun s : ℝ ↦ (v ^ (t - 1) - (v + s) ^ (t - 1)) * Real.exp (-s)) =
      fun s ↦ v ^ (t - 1) * Real.exp (-s) - (v + s) ^ (t - 1) * Real.exp (-s) :=
    funext fun _ ↦ sub_mul _ _ _
  rw [heq, integral_sub (hexp.1.const_mul _) hsh.1, integral_const_mul, hexp.2, mul_one]

/-- Nonnegativity of `helmholtzHeatWeight t v` for `t < 1` and `v > 0`. -/
theorem helmholtzHeatWeight_nonneg {t v : ℝ} (ht1 : t < 1) (hv : 0 < v) :
    0 ≤ helmholtzHeatWeight t v := by
  rw [helmholtzHeatWeight_eq_sub ht1 hv]
  exact sub_nonneg.mpr (integrableOn_shift_rpow_mul_exp ht1 hv).2.2

/-- Upper bound `helmholtzHeatWeight t v ≤ v ^ (t - 1)` for `t < 1` and `v > 0`. -/
theorem helmholtzHeatWeight_le_rpow {t v : ℝ} (ht1 : t < 1) (hv : 0 < v) :
    helmholtzHeatWeight t v ≤ v ^ (t - 1) := by
  rw [helmholtzHeatWeight_eq_sub ht1 hv]
  linarith [(integrableOn_shift_rpow_mul_exp ht1 hv).2.1]

private lemma measurable_helmholtzHeatWeight :
    Measurable fun p : ℝ × ℝ ↦ helmholtzHeatWeight p.1 p.2 := by
  let f_ite : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦
    if 0 < s then (p.2 ^ (p.1 - 1) - (p.2 + s) ^ (p.1 - 1)) * Real.exp (-s) else 0
  have h_ite : Measurable (Function.uncurry f_ite) := by
    change Measurable fun q : (ℝ × ℝ) × ℝ ↦
      if 0 < q.2 then (q.1.2 ^ (q.1.1 - 1) - (q.1.2 + q.2) ^ (q.1.1 - 1)) * Real.exp (-q.2) else 0
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ measurable_const
    have ht1 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 - 1 :=
      (measurable_fst.comp measurable_fst).sub measurable_const
    have hv : Measurable fun q : (ℝ × ℝ) × ℝ ↦ q.1.2 := measurable_snd.comp measurable_fst
    exact ((hv.pow ht1).sub ((hv.add measurable_snd).pow ht1)).mul measurable_snd.neg.exp
  have hsm : StronglyMeasurable fun p : ℝ × ℝ ↦ ∫ s : ℝ, f_ite p s :=
    h_ite.stronglyMeasurable.integral_prod_right
  have heq : (fun p : ℝ × ℝ ↦ helmholtzHeatWeight p.1 p.2) = fun p ↦ ∫ s : ℝ, f_ite p s := by
    ext ⟨t, v⟩
    rw [helmholtzHeatWeight_def, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (.of_forall fun s ↦ by by_cases hs : 0 < s <;> simp [f_ite, hs])
  rw [heq]
  exact hsm.measurable

end Weight

/-! ### 2. Remainder kernel `chenVeronRemainder`, Fubini pairing, and exterior decay -/

section Remainder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive heat-subordination remainder `R_log : E → ℝ` in `Φ_log(x) = ψ_d ‖x‖ + R_log(x)`:
`R_log(x) = ∫ t in Ioo 0 1, Γ(t)⁻¹ * ∫ v in Ioi 0, K_v(x) * h_t(v)` for `x ≠ 0` (and `0` at `0`). -/
@[expose] def chenVeronRemainder (x : E) : ℝ :=
  @ite ℝ (x = 0) (Classical.propDecidable _) 0
    (∫ t in Ioo (0 : ℝ) 1,
      (Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x * helmholtzHeatWeight t v)

/-- Definitional unfolding of `Distribution.chenVeronRemainder`. -/
theorem chenVeronRemainder_def (x : E) :
    chenVeronRemainder x =
      @ite ℝ (x = 0) (Classical.propDecidable _) 0
        (∫ t in Ioo (0 : ℝ) 1,
          (Real.Gamma t)⁻¹ *
            ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x * helmholtzHeatWeight t v) := rfl

@[simp, grind =]
theorem chenVeronRemainder_zero : chenVeronRemainder (0 : E) = 0 := by
  simp [chenVeronRemainder_def]

/-- Global nonnegativity `0 ≤ chenVeronRemainder x` for every `x : E`. -/
theorem chenVeronRemainder_nonneg (x : E) : 0 ≤ chenVeronRemainder x := by
  rw [chenVeronRemainder_def]
  split_ifs with hx
  · exact le_rfl
  · refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (inv_pos.mpr (Real.Gamma_pos_of_pos ht.1)).le
        (setIntegral_nonneg measurableSet_Ioi fun v (hv : 0 < v) ↦
          mul_nonneg (TauCeti.heatKernel_pos hv x).le (helmholtzHeatWeight_nonneg ht.2 hv))

private lemma continuousOn_Gamma_Icc_pos {a b : ℝ} (ha : 0 < a) :
    ContinuousOn Real.Gamma (Icc a b) := fun s hs ↦
  (Real.differentiableAt_Gamma fun m ↦ by
    have hs_pos : 0 < s := ha.trans_le hs.1
    linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt

/-- Linear vanishing bound `(Real.Gamma t)⁻¹ ≤ C_G * t` for `t ∈ Ioo 0 1` together with
continuity of `t ↦ (Real.Gamma t)⁻¹` on `Ioo 0 1`. -/
private lemma exists_inv_Gamma_le_mul :
    ContinuousOn (fun t : ℝ ↦ (Real.Gamma t)⁻¹) (Ioo 0 1) ∧
      ∃ C_G > 0, ∀ t ∈ Ioo (0 : ℝ) 1, (Real.Gamma t)⁻¹ ≤ C_G * t := by
  have hcont_gam : ContinuousOn Real.Gamma (Ioo 0 1) := fun t ht ↦
    (Real.differentiableAt_Gamma fun m ↦ by
      linarith [ht.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (Real.Gamma t)⁻¹) (Ioo 0 1) :=
    hcont_gam.inv₀ fun t ht ↦ (Real.Gamma_pos_of_pos ht.1).ne'
  have hadd_cont : Continuous fun t : ℝ ↦ t + 1 := by fun_prop
  have hcont12 : ContinuousOn (fun t : ℝ ↦ (Real.Gamma (t + 1))⁻¹) (Icc 0 1) := by
    refine ((continuousOn_Gamma_Icc_pos (a := 1) (b := 2) one_pos).comp hadd_cont.continuousOn
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)).inv₀ fun t ht ↦
      (Real.Gamma_pos_of_pos (by linarith [ht.1])).ne'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont12
  refine ⟨hcont_inv, max 1 M₀, lt_of_lt_of_le one_pos (le_max_left 1 M₀), fun t ht ↦ ?_⟩
  have hgam : Real.Gamma (t + 1) = t * Real.Gamma t := Real.Gamma_add_one ht.1.ne'
  have heq : (Real.Gamma t)⁻¹ = (Real.Gamma (t + 1))⁻¹ * t := by
    rw [hgam, mul_inv]; field_simp [ht.1.ne', (Real.Gamma_pos_of_pos ht.1).ne']
  have hbd := hM₀ t ⟨ht.1.le, ht.2.le⟩
  rw [Real.norm_of_nonneg (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith [ht.1]))).le] at hbd
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_right 1 M₀)) ht.1.le

/-- Continuity and linear bound `TauCeti.rieszPotentialConst d (2 * t) ≤
  M * t` on `Ioo 0 1` (`d ≥ 3`). -/
private lemma exists_rieszConst_le_mul {d : ℕ} (hd : 3 ≤ d) :
    ContinuousOn (fun t : ℝ ↦ TauCeti.rieszPotentialConst d (2 * t)) (Ioo 0 1) ∧
      ∃ M > 0, ∀ t ∈ Ioo (0 : ℝ) 1,
        0 ≤ TauCeti.rieszPotentialConst d (2 * t) ∧ TauCeti.rieszPotentialConst d (2 * t) ≤
          M * t := by
  have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  obtain ⟨hinv_cont, C_G, hCG_pos, hCG⟩ := exists_inv_Gamma_le_mul
  have hsub_cont : Continuous fun t : ℝ ↦ (d : ℝ) / 2 - t := by fun_prop
  have hgam_sub : ContinuousOn (fun t : ℝ ↦ Real.Gamma ((d : ℝ) / 2 - t)) (Icc 0 1) :=
    (continuousOn_Gamma_Icc_pos (a := (d : ℝ) / 2 - 1) (b := (d : ℝ) / 2) (by linarith)).comp
      hsub_cont.continuousOn (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hnum_cont : ContinuousOn (fun t : ℝ ↦
      Real.Gamma ((d : ℝ) / 2 - t) / (Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t))) (Icc 0 1) := by
    refine hgam_sub.div ?_ fun t _ ↦ ?_
    · exact continuousOn_const.mul ((continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ ↦ Or.inl two_ne_zero)).continuousOn)
    · exact mul_ne_zero (Real.rpow_pos_of_pos Real.pi_pos _).ne'
        (Real.rpow_pos_of_pos zero_lt_two _).ne'
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hnum_cont
  let B : ℝ := max 1 B₀
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left 1 B₀)
  have heq : EqOn (fun t : ℝ ↦ TauCeti.rieszPotentialConst d (2 * t))
      (fun t : ℝ ↦ (Real.Gamma ((d : ℝ) / 2 - t) /
        (Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t))) * (Real.Gamma t)⁻¹) (Ioo 0 1) :=
    fun t _ ↦ by
      dsimp only
      rw [TauCeti.rieszPotentialConst_def, show ((d : ℝ) - 2 * t) / 2 = (d : ℝ) / 2 - t by ring,
        show (2 * t) / 2 = t by ring]
      simp only [div_eq_mul_inv, mul_inv]; ring
  refine ⟨((hnum_cont.mono Ioo_subset_Icc_self).mul hinv_cont).congr heq,
    B * C_G, mul_pos hB_pos hCG_pos, fun t ht ↦ ?_⟩
  refine ⟨(TauCeti.rieszPotentialConst_pos (by linarith [ht.1]) (by linarith [ht.2])).le, ?_⟩
  have hpt : TauCeti.rieszPotentialConst d (2 * t) = (Real.Gamma ((d : ℝ) / 2 - t) /
      (Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t))) * (Real.Gamma t)⁻¹ := heq ht
  rw [hpt]
  have hb := hB₀ t ⟨ht.1.le, ht.2.le⟩
  have hnum_nn : 0 ≤ Real.Gamma ((d : ℝ) / 2 - t) /
      (Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t)) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith [ht.2])).le (by positivity)
  rw [Real.norm_of_nonneg hnum_nn] at hb
  calc (Real.Gamma ((d : ℝ) / 2 - t) / (Real.pi ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (2 * t))) *
          (Real.Gamma t)⁻¹
      ≤ B * (C_G * t) := mul_le_mul (hb.trans (le_max_right 1 B₀)) (hCG t ht)
          (inv_pos.mpr (Real.Gamma_pos_of_pos ht.1)).le hB_pos.le
    _ = B * C_G * t := by ring

/-- Pointwise integrability on `Ioo 0 1 ×ˢ Ioi 0` and Riesz upper bound for `chenVeronRemainder x`
at any `x ≠ 0` (`dim E ≥ 3`). -/
private lemma integrable_prod_and_le_riesz_chenVeronRemainder
    (hd : 3 ≤ Module.finrank ℝ E) {x : E} (hx : x ≠ 0) :
    let μ_t : Measure ℝ := volume.restrict (Ioo 0 1)
    let μ_v : Measure ℝ := volume.restrict (Ioi 0)
    Integrable (fun p : ℝ × ℝ ↦
      (Real.Gamma p.1)⁻¹ * (TauCeti.heatKernel p.2 x * helmholtzHeatWeight p.1 p.2))
      (μ_t.prod μ_v) ∧
    IntegrableOn (fun t : ℝ ↦
      TauCeti.rieszPotentialConst (Module.finrank ℝ E) (2 * t) *
        ‖x‖ ^ (2 * t - (Module.finrank ℝ E : ℝ))) (Ioo 0 1) volume ∧
    IntegrableOn (fun t : ℝ ↦
      (Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x * helmholtzHeatWeight t v)
      (Ioo 0 1) volume ∧
    chenVeronRemainder x ≤
      ∫ t in Ioo (0 : ℝ) 1,
        TauCeti.rieszPotentialConst (Module.finrank ℝ E) (2 * t) *
          ‖x‖ ^ (2 * t - (Module.finrank ℝ E : ℝ)) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let μ_t : Measure ℝ := volume.restrict (Ioo 0 1)
  let μ_v : Measure ℝ := volume.restrict (Ioi 0)
  obtain ⟨hinv_cont, _⟩ := exists_inv_Gamma_le_mul
  obtain ⟨hrc_cont, M_rc, hM_rc_pos, hrc_bd⟩ := exists_rieszConst_le_mul hd
  have hriesz_int : IntegrableOn
      (fun t : ℝ ↦ TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 *
        t - (d : ℝ))) (Ioo 0 1) volume := by
    let B : ℝ := M_rc * max (‖x‖ ^ (-(d : ℝ))) (‖x‖ ^ (2 : ℝ))
    refine (integrableOn_const (C := B) (by simp)).mono'
      ((hrc_cont.mul (continuousOn_const.rpow
        ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
        (fun _ _ ↦ Or.inl hx_pos.ne'))).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpow : ‖x‖ ^ (2 * t - (d : ℝ)) ≤ max (‖x‖ ^ (-(d : ℝ))) (‖x‖ ^ (2 : ℝ)) := by
      rcases le_or_gt 1 ‖x‖ with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [ht.2])).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx_pos h1.le (by linarith [ht.1])).trans
          (le_max_left _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (hrc_bd t ht).1 (Real.rpow_nonneg hx_pos.le _))]
    calc TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 * t - (d : ℝ))
        ≤ (M_rc * t) * max (‖x‖ ^ (-(d : ℝ))) (‖x‖ ^ (2 : ℝ)) :=
          mul_le_mul (hrc_bd t ht).2 hpow (Real.rpow_nonneg hx_pos.le _)
            (mul_nonneg hM_rc_pos.le ht.1.le)
      _ = t * B := by dsimp [B]; ring
      _ ≤ B := mul_le_of_le_one_left (by dsimp [B]; positivity) ht.2.le
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    (Real.Gamma p.1)⁻¹ * (TauCeti.heatKernel p.2 x * helmholtzHeatWeight p.1 p.2)
  have hΦ_meas : AEStronglyMeasurable Φ (μ_t.prod μ_v) := by
    have hg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (Real.Gamma p.1)⁻¹) (μ_t.prod μ_v) :=
      (hinv_cont.aestronglyMeasurable measurableSet_Ioo).comp_fst
    have hk : Measurable fun p : ℝ × ℝ ↦
        TauCeti.heatKernel p.2 x * helmholtzHeatWeight p.1 p.2 := by
      simp only [TauCeti.heatKernel_apply]
      exact (((measurable_const.mul measurable_snd).pow_const _).mul
        ((measurable_const.div (measurable_const.mul measurable_snd)).exp)).mul
        measurable_helmholtzHeatWeight
    exact hg.mul hk.aestronglyMeasurable
  have hv_int : ∀ t ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun v : ℝ ↦ TauCeti.heatKernel v x * helmholtzHeatWeight t v) (Ioi 0) volume ∧
      (Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x * helmholtzHeatWeight t v ≤
        TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 * t - (d : ℝ)) := fun t ht ↦ by
    have hdom := (integral_heatKernel_mul_rpow_Ioi (E := E) (β := t) (by linarith [ht.2]) hx).1
    have hint : IntegrableOn (fun v : ℝ ↦ TauCeti.heatKernel v x * helmholtzHeatWeight t v)
        (Ioi 0) volume := by
      refine hdom.mono'
        (((by simp only [TauCeti.heatKernel_apply]; fun_prop :
          Measurable fun v : ℝ ↦ TauCeti.heatKernel v x).mul
          (measurable_helmholtzHeatWeight.comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      rw [Real.norm_of_nonneg
        (mul_nonneg (TauCeti.heatKernel_pos hv x).le (helmholtzHeatWeight_nonneg ht.2 hv))]
      exact mul_le_mul_of_nonneg_left (helmholtzHeatWeight_le_rpow ht.2 hv)
        (TauCeti.heatKernel_pos hv x).le
    refine ⟨hint, ?_⟩
    rw [rieszConst_mul_norm_rpow_eq_heatKernel_integral ht.1 (by linarith [ht.2]) hx]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hint hdom measurableSet_Ioi fun v (hv : 0 < v) ↦
        mul_le_mul_of_nonneg_left (helmholtzHeatWeight_le_rpow ht.2 hv)
          (TauCeti.heatKernel_pos hv x).le)
      (inv_pos.mpr (Real.Gamma_pos_of_pos ht.1)).le
  have hΦ_int : Integrable Φ (μ_t.prod μ_v) := by
    rw [integrable_prod_iff hΦ_meas]
    refine ⟨ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦
      (hv_int t ht).1.const_mul (Real.Gamma t)⁻¹, ?_⟩
    refine hriesz_int.mono' hΦ_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : EqOn (fun v : ℝ ↦ ‖Φ (t, v)‖)
        (fun v ↦ (Real.Gamma t)⁻¹ * (TauCeti.heatKernel v x * helmholtzHeatWeight t v)) (Ioi 0) :=
      fun v (hv : 0 < v) ↦ Real.norm_of_nonneg (mul_nonneg
        (inv_pos.mpr (Real.Gamma_pos_of_pos ht.1)).le
        (mul_nonneg (TauCeti.heatKernel_pos hv x).le (helmholtzHeatWeight_nonneg ht.2 hv)))
    calc ∫ v, ‖Φ (t, v)‖ ∂μ_v
        = (Real.Gamma t)⁻¹ *
            ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x * helmholtzHeatWeight t v := by
          rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
      _ ≤ TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 * t - (d : ℝ)) := (hv_int t ht).2
  have ht_int : IntegrableOn (fun t : ℝ ↦
      (Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x * helmholtzHeatWeight t v)
      (Ioo 0 1) volume :=
    IntegrableOn.congr_fun hΦ_int.integral_prod_left
      (fun t _ ↦ integral_const_mul (Real.Gamma t)⁻¹ _) measurableSet_Ioo
  refine ⟨hΦ_int, hriesz_int, ht_int, ?_⟩
  rw [chenVeronRemainder_def, ite_eq_right_of_eq_false _ _ (eq_false hx)]
  exact setIntegral_mono_on ht_int hriesz_int measurableSet_Ioo fun t ht ↦ (hv_int t ht).2

/-- **Decomposition of the Chen–Véron Riesz integrals (`d ≥ 3`, `x ≠ 0`)**:
adding `∫_{0..1} c_{d, 2t} ‖x‖ ^ (2t - d) dt` and the `t`-integral of the improper ball Riesz
limit of `ψ_d` produces `ψ_d ‖x‖ + R_log(x)`. -/
theorem integral_riesz_add_helmholtz_eq_add_chenVeronRemainder
    (hd : 3 ≤ Module.finrank ℝ E) {x : E} (hx : x ≠ 0) :
    ((∫ t in (0 : ℝ)..1, TauCeti.rieszPotentialConst (Module.finrank ℝ E) (2 * t) *
        ‖x‖ ^ (2 * t - (Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) +
      ∫ t in (0 : ℝ)..1,
        (helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖ -
          (((Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x *
            ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s) : ℝ) : ℂ)) =
    helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖ + (chenVeronRemainder x : ℂ) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  obtain ⟨_, hriesz_int, hrem_int, _⟩ := integrable_prod_and_le_riesz_chenVeronRemainder hd hx
  let sub_t : ℝ → ℝ := fun t ↦ (Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x *
    ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s)
  have hsub_eq : EqOn sub_t
      (fun t : ℝ ↦ TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 * t - (d : ℝ)) -
        (Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), TauCeti.heatKernel v x * helmholtzHeatWeight t v)
      (Ioo 0 1) := fun t ht ↦ by
    have hv1 := (integral_heatKernel_mul_rpow_Ioi (E := E) (β := t) (by linarith [ht.2]) hx).1
    have hv_w : IntegrableOn
        (fun v : ℝ ↦ TauCeti.heatKernel v x * helmholtzHeatWeight t v) (Ioi 0) volume := by
      refine hv1.mono' (((by simp only [TauCeti.heatKernel_apply]; fun_prop :
        Measurable fun v : ℝ ↦ TauCeti.heatKernel v x).mul
        (measurable_helmholtzHeatWeight.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      rw [Real.norm_of_nonneg
        (mul_nonneg (TauCeti.heatKernel_pos hv x).le (helmholtzHeatWeight_nonneg ht.2 hv))]
      exact mul_le_mul_of_nonneg_left (helmholtzHeatWeight_le_rpow ht.2 hv)
        (TauCeti.heatKernel_pos hv x).le
    have hv_eq : EqOn
        (fun v : ℝ ↦ TauCeti.heatKernel v x *
          ∫ s in Ioi (0 : ℝ), (v + s) ^ (t - 1) * Real.exp (-s))
        (fun v ↦ TauCeti.heatKernel v x * v ^ (t - 1) -
          TauCeti.heatKernel v x * helmholtzHeatWeight t v) (Ioi 0) :=
      fun v (hv : 0 < v) ↦ by dsimp only; rw [helmholtzHeatWeight_eq_sub ht.2 hv]; ring
    dsimp only [sub_t, d]
    rw [rieszConst_mul_norm_rpow_eq_heatKernel_integral ht.1 (by linarith [ht.2]) hx,
      setIntegral_congr_fun measurableSet_Ioi hv_eq, integral_sub hv1 hv_w, mul_sub]
  have hsub_int : IntegrableOn sub_t (Ioo 0 1) volume :=
    IntegrableOn.congr_fun (Integrable.sub hriesz_int hrem_int) hsub_eq.symm measurableSet_Ioo
  have hsub_intC : IntegrableOn (fun t : ℝ ↦ (sub_t t : ℂ)) (Ioo 0 1) volume :=
    Complex.ofRealCLM.integrable_comp hsub_int
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ helmholtzRadialProfile d ‖x‖) (Ioo 0 1) volume :=
    integrableOn_const (by simp)
  have hofReal_sub : ∫ a in Ioo (0 : ℝ) 1, (sub_t a : ℂ) =
      ((∫ a in Ioo (0 : ℝ) 1, sub_t a : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hsub_int
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  change ((∫ t in Ioo (0 : ℝ) 1, TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 *
    t - (d : ℝ)) : ℝ) : ℂ) +
      ∫ t in Ioo (0 : ℝ) 1, (helmholtzRadialProfile d ‖x‖ - (sub_t t : ℂ)) = _
  rw [integral_sub hconst_int hsub_intC, setIntegral_const,
    show volume.real (Ioo (0 : ℝ) 1) = 1 by simp [Measure.real], one_smul, hofReal_sub,
    setIntegral_congr_fun measurableSet_Ioo hsub_eq, integral_sub hriesz_int hrem_int,
    chenVeronRemainder_def, ite_eq_right_of_eq_false _ _ (eq_false hx)]
  push_cast; ring

private lemma integrableOn_mul_rpow_sub_one_Ioc {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun v : ℝ ↦ t * v ^ (t - 1)) (Ioc 0 1) volume ∧
      ∫ v in Ioc (0 : ℝ) 1, t * v ^ (t - 1) = 1 := by
  have hrpow : IntegrableOn (fun v : ℝ ↦ v ^ (t - 1)) (Ioo 0 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hi : IntegrableOn (fun v : ℝ ↦ t * v ^ (t - 1)) (Ioc 0 1) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact hrpow.const_mul t
  have hii : IntervalIntegrable (fun v : ℝ ↦ t * v ^ (t - 1)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  have hF0 : Tendsto (fun v : ℝ ↦ v ^ t) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun v : ℝ ↦ v ^ t) 0 :=
      Real.continuousAt_rpow_const 0 t (Or.inr ht.le)
    simpa [Real.zero_rpow ht.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hF1 : Tendsto (fun v : ℝ ↦ v ^ t) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun v : ℝ ↦ v ^ t) 1 :=
      Real.continuousAt_rpow_const 1 t (Or.inl one_ne_zero)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun v hv ↦ Real.hasDerivAt_rpow_const (Or.inl hv.1.ne')) hii hF0 hF1
  rw [intervalIntegral.integral_of_le zero_le_one, sub_zero] at hftc
  exact ⟨hi, hftc⟩

/-- **Sharp `O(‖x‖ ^ (-(d - 1) / 2))` exterior bound** on `ψ_d ‖x‖ + R_log(x)` for `1 ≤ ‖x‖`
(`dim E ≥ 3`). -/
theorem exists_norm_helmholtz_add_chenVeronRemainder_le_rpow (hd : 3 ≤ Module.finrank ℝ E) :
    ∃ C > 0, ∀ x : E, 1 ≤ ‖x‖ →
      ‖helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖ + (chenVeronRemainder x : ℂ)‖ ≤
        C * ‖x‖ ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  obtain ⟨C₁, hC₁, hfar⟩ := exists_norm_helmholtzRadialProfile_le_atTop d
  obtain ⟨_, M_rc, hM_rc, hrc_bd⟩ := exists_rieszConst_le_mul hd
  refine ⟨C₁ + M_rc, add_pos hC₁ hM_rc, fun x hx1 ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  obtain ⟨_, hriesz_int, _, hrem_le⟩ := integrable_prod_and_le_riesz_chenVeronRemainder hd hx_ne
  have hrem_rpow : chenVeronRemainder x ≤ M_rc * ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) := by
    calc chenVeronRemainder x
        ≤ ∫ t in Ioo (0 : ℝ) 1, TauCeti.rieszPotentialConst d (2 * t) * ‖x‖ ^ (2 * t - (d : ℝ)) :=
          hrem_le
      _ ≤ ∫ _ in Ioo (0 : ℝ) 1, M_rc * ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) := by
          refine setIntegral_mono_on hriesz_int (integrableOn_const (by simp))
            measurableSet_Ioo fun t ht ↦ ?_
          have hrc_le : TauCeti.rieszPotentialConst d (2 * t) ≤ M_rc :=
            (hrc_bd t ht).2.trans (mul_le_of_le_one_right hM_rc.le ht.2.le)
          have hexp_le : 2 * t - (d : ℝ) ≤ -(((d : ℝ) - 1) / 2) := by linarith [ht.2]
          exact mul_le_mul hrc_le (Real.rpow_le_rpow_of_exponent_le hx1 hexp_le)
            (Real.rpow_nonneg hx_pos.le _) hM_rc.le
      _ = M_rc * ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) := by
          rw [setIntegral_const, show volume.real (Ioo (0 : ℝ) 1) = 1 by simp [Measure.real],
            one_smul]
  calc ‖helmholtzRadialProfile d ‖x‖ + (chenVeronRemainder x : ℂ)‖
      ≤ ‖helmholtzRadialProfile d ‖x‖‖ + ‖(chenVeronRemainder x : ℂ)‖ := norm_add_le _ _
    _ = ‖helmholtzRadialProfile d ‖x‖‖ + chenVeronRemainder x := by
        rw [Complex.norm_real, Real.norm_of_nonneg (chenVeronRemainder_nonneg x)]
    _ ≤ C₁ * ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) + M_rc * ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) :=
        add_le_add (hfar ‖x‖ hx1).1 hrem_rpow
    _ = (C₁ + M_rc) * ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) := by ring

/-- **Chen–Véron `‖x‖ ^ ((3 - d) / 2) / log ‖x‖` exterior bound** on `{x | 2 ≤ ‖x‖}` for all
`dim E ≥ 3`. -/
theorem exists_norm_helmholtz_add_chenVeronRemainder_le_div_log (hd : 3 ≤ Module.finrank ℝ E) :
    ∃ C > 0, ∀ x : E, 2 ≤ ‖x‖ →
      ‖helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖ + (chenVeronRemainder x : ℂ)‖ ≤
        C * (‖x‖ ^ (((3 : ℝ) - (Module.finrank ℝ E : ℝ)) / 2) / Real.log ‖x‖) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_helmholtz_add_chenVeronRemainder_le_rpow (E := E) hd
  refine ⟨C, hC, fun x hx2 ↦ (hbd x (by linarith)).trans ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith
  have hlog_pos : 0 < Real.log ‖x‖ := Real.log_pos (by linarith)
  have hlog_lt : Real.log ‖x‖ < ‖x‖ := by
    linarith [Real.add_one_le_exp (Real.log ‖x‖), Real.exp_log hx_pos]
  have hrpow_eq : ‖x‖ ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) =
      ‖x‖ ^ (((3 : ℝ) - (Module.finrank ℝ E : ℝ)) / 2) / ‖x‖ := by
    rw [eq_div_iff hx_pos.ne']
    conv_lhs => rw [show ‖x‖ ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) * ‖x‖ =
      ‖x‖ ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) * ‖x‖ ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  rw [hrpow_eq]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _) hlog_pos hlog_lt.le) hC.le

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Global Tonelli/Fubini theorem for `chenVeronRemainder`** (`dim E ≥ 3`): for every bounded
integrable function `w : E → ℂ`, `x ↦ R_log(x) • w(x)` is integrable on `E` and its integral swaps
cleanly with `(t, v) ∈ (0, 1) × (0, ∞)`. -/
theorem integrable_chenVeronRemainder_smul_and_integral_eq
    (hd : 3 ≤ Module.finrank ℝ E) {w : E → ℂ} (hw_int : Integrable w volume)
    {M : ℝ} (hM : ∀ x : E, ‖w x‖ ≤ M) :
    Integrable (fun x : E ↦ chenVeronRemainder x • w x) volume ∧
      ∫ x : E, chenVeronRemainder x • w x =
        ∫ t in Ioo (0 : ℝ) 1, ((Real.Gamma t)⁻¹ : ℝ) •
          ∫ v in Ioi (0 : ℝ), helmholtzHeatWeight t v •
            ∫ x : E, TauCeti.heatKernel v x • w x := by
  let d : ℕ := Module.finrank ℝ E
  have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let M₀ : ℝ := max 0 M
  have hM₀_nn : 0 ≤ M₀ := le_max_left 0 M
  have hw_bd : ∀ x : E, ‖w x‖ ≤ M₀ := fun x ↦ (hM x).trans (le_max_right 0 M)
  obtain ⟨hinv_cont, C_G, hCG_pos, hCG⟩ := exists_inv_Gamma_le_mul
  let μ_t : Measure ℝ := volume.restrict (Ioo 0 1)
  let μ_v : Measure ℝ := volume.restrict (Ioi 0)
  let μ_p : Measure (ℝ × ℝ) := μ_t.prod μ_v
  let Ψ : (ℝ × ℝ) × E → ℂ := fun q ↦
    ((Real.Gamma q.1.1)⁻¹ * TauCeti.heatKernel q.1.2 q.2 * helmholtzHeatWeight q.1.1 q.1.2) • w q.2
  have hΨ_meas : AEStronglyMeasurable Ψ (μ_p.prod volume) := by
    have hg : AEStronglyMeasurable (fun q : (ℝ × ℝ) × E ↦ (Real.Gamma q.1.1)⁻¹)
        (μ_p.prod volume) :=
      ((hinv_cont.aestronglyMeasurable measurableSet_Ioo).comp_fst).comp_fst
    have hk : Measurable fun q : (ℝ × ℝ) × E ↦
        TauCeti.heatKernel q.1.2 q.2 * helmholtzHeatWeight q.1.1 q.1.2 := by
      simp only [TauCeti.heatKernel_apply]
      have hv : Measurable fun q : (ℝ × ℝ) × E ↦ q.1.2 := measurable_snd.comp measurable_fst
      exact (((measurable_const.mul hv).pow_const _).mul
        (((continuous_snd.norm.pow 2).measurable.neg.div (measurable_const.mul hv)).exp)).mul
        (measurable_helmholtzHeatWeight.comp measurable_fst)
    exact ((hg.mul hk.aestronglyMeasurable).smul hw_int.aestronglyMeasurable.comp_snd).congr
      (.of_forall fun q ↦ by dsimp [Ψ]; rw [mul_assoc])
  have hx_int : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → 0 < p.2 →
      Integrable (fun x : E ↦ TauCeti.heatKernel p.2 x • w x) volume ∧
      ∫ x : E, ‖Ψ (p, x)‖ ≤
        (Ioc (0 : ℝ) 1).indicator (fun v ↦ C_G * M₀ * (p.1 * v ^ (p.1 - 1))) p.2 +
        (Ioi (1 : ℝ)).indicator (fun v ↦ C_G * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          (∫ x : E, ‖w x‖) * v ^ (-(3 / 2 : ℝ))) p.2 := fun ⟨t, v⟩ ht hv ↦ by
    have hKw : Integrable (fun x : E ↦ TauCeti.heatKernel v x • w x) volume := by
      refine ((TauCeti.integrable_heatKernel (E := E) hv).const_mul M₀).mono'
        ((TauCeti.contDiff_heatKernel v (k := 0)).continuous.aestronglyMeasurable.smul
          hw_int.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hv x).le, mul_comm M₀]
      exact mul_le_mul_of_nonneg_left (hw_bd x) (TauCeti.heatKernel_pos hv x).le
    refine ⟨hKw, ?_⟩
    have hnorm_eq : (∫ x : E, ‖Ψ ((t, v), x)‖) =
        (Real.Gamma t)⁻¹ * helmholtzHeatWeight t v * ∫ x : E, TauCeti.heatKernel v x * ‖w x‖ := by
      have heq : (fun x : E ↦ ‖Ψ ((t, v), x)‖) =
          fun x ↦ ((Real.Gamma t)⁻¹ * helmholtzHeatWeight t v) *
            (TauCeti.heatKernel v x * ‖w x‖) := funext fun x ↦ by
        dsimp only [Ψ]
        rw [norm_smul, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (inv_pos.mpr (Real.Gamma_pos_of_pos ht.1)).le
            (TauCeti.heatKernel_pos hv x).le) (helmholtzHeatWeight_nonneg ht.2 hv))]
        ring
      rw [heq, integral_const_mul]
    rw [hnorm_eq]
    have hKw_real : Integrable (fun x : E ↦ TauCeti.heatKernel v x * ‖w x‖) volume := by
      refine hKw.norm.congr (.of_forall fun x ↦ ?_)
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hv x).le]
    rcases le_or_gt v 1 with hv1 | hv1
    · rw [Set.indicator_of_mem (s := Ioc 0 1) ⟨hv, hv1⟩,
        Set.indicator_of_notMem (s := Ioi 1) (not_lt.mpr hv1), add_zero]
      have hint_le : ∫ x : E, TauCeti.heatKernel v x * ‖w x‖ ≤ M₀ := by
        calc ∫ x : E, TauCeti.heatKernel v x * ‖w x‖
            ≤ ∫ x : E, TauCeti.heatKernel v x * M₀ :=
              integral_mono hKw_real ((TauCeti.integrable_heatKernel hv).mul_const M₀) fun x ↦
                mul_le_mul_of_nonneg_left (hw_bd x) (TauCeti.heatKernel_pos hv x).le
          _ = M₀ := by rw [integral_mul_const, TauCeti.integral_heatKernel hv, one_mul]
      calc (Real.Gamma t)⁻¹ * helmholtzHeatWeight t v * ∫ x : E, TauCeti.heatKernel v x * ‖w x‖
          ≤ ((C_G * t) * v ^ (t - 1)) * M₀ :=
            mul_le_mul (mul_le_mul (hCG t ht) (helmholtzHeatWeight_le_rpow ht.2 hv)
              (helmholtzHeatWeight_nonneg ht.2 hv) (mul_nonneg hCG_pos.le ht.1.le))
              hint_le
              (integral_nonneg fun x ↦ mul_nonneg (TauCeti.heatKernel_pos hv x).le (norm_nonneg _))
              (mul_nonneg (mul_nonneg hCG_pos.le ht.1.le) (Real.rpow_nonneg hv.le _))
        _ = C_G * M₀ * (t * v ^ (t - 1)) := by ring
    · rw [Set.indicator_of_notMem (s := Ioc 0 1) (fun h : v ∈ Ioc 0 1 ↦ hv1.not_ge h.2),
        Set.indicator_of_mem (s := Ioi 1) hv1, zero_add]
      have hKv_le : ∀ x : E,
          TauCeti.heatKernel v x ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(3 / 2 : ℝ)) :=
        fun x ↦ (TauCeti.heatKernel_le hv x).trans (by
          rw [show (4 * Real.pi * v : ℝ) = (4 * Real.pi) * v by ring,
            Real.mul_rpow (by positivity) hv.le]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)) (by positivity))
      have hint_le : ∫ x : E, TauCeti.heatKernel v x * ‖w x‖ ≤
          (4 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(3 / 2 : ℝ)) * ∫ x : E, ‖w x‖ := by
        calc ∫ x : E, TauCeti.heatKernel v x * ‖w x‖
            ≤ ∫ x : E, ((4 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(3 / 2 : ℝ))) * ‖w x‖ :=
              integral_mono hKw_real (hw_int.norm.const_mul _) fun x ↦
                mul_le_mul_of_nonneg_right (hKv_le x) (norm_nonneg _)
          _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(3 / 2 : ℝ)) * ∫ x : E, ‖w x‖ :=
              integral_const_mul _ _
      have hcw_le : (Real.Gamma t)⁻¹ * helmholtzHeatWeight t v ≤ C_G := by
        calc (Real.Gamma t)⁻¹ * helmholtzHeatWeight t v
            ≤ (C_G * t) * v ^ (t - 1) :=
              mul_le_mul (hCG t ht) (helmholtzHeatWeight_le_rpow ht.2 hv)
                (helmholtzHeatWeight_nonneg ht.2 hv) (mul_nonneg hCG_pos.le ht.1.le)
          _ ≤ (C_G * 1) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left ht.2.le hCG_pos.le)
              (Real.rpow_le_one_of_one_le_of_nonpos hv1.le (by linarith [ht.2]))
              (Real.rpow_nonneg hv.le _) (mul_nonneg hCG_pos.le zero_le_one)
          _ = C_G := by ring
      calc (Real.Gamma t)⁻¹ * helmholtzHeatWeight t v * ∫ x : E, TauCeti.heatKernel v x * ‖w x‖
          ≤ C_G * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(3 / 2 : ℝ)) * ∫ x : E, ‖w x‖) :=
            mul_le_mul hcw_le hint_le
              (integral_nonneg fun x ↦ mul_nonneg (TauCeti.heatKernel_pos hv x).le (norm_nonneg _))
              hCG_pos.le
        _ = C_G * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (∫ x : E, ‖w x‖) * v ^ (-(3 / 2 : ℝ)) := by
            ring
  have hdom_p : Integrable (fun p : ℝ × ℝ ↦
      (Ioc (0 : ℝ) 1).indicator (fun v ↦ C_G * M₀ * (p.1 * v ^ (p.1 - 1))) p.2 +
      (Ioi (1 : ℝ)).indicator (fun v ↦ C_G * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        (∫ x : E, ‖w x‖) * v ^ (-(3 / 2 : ℝ))) p.2) μ_p := by
    let D : ℝ × ℝ → ℝ := fun p ↦
      (Ioc (0 : ℝ) 1).indicator (fun v ↦ C_G * M₀ * (p.1 * v ^ (p.1 - 1))) p.2 +
      (Ioi (1 : ℝ)).indicator (fun v ↦ C_G * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        (∫ x : E, ‖w x‖) * v ^ (-(3 / 2 : ℝ))) p.2
    have hD_meas : Measurable D := by
      have h1 : Measurable fun p : ℝ × ℝ ↦
          (Ioc (0 : ℝ) 1).indicator (fun v ↦ C_G * M₀ * (p.1 * v ^ (p.1 - 1))) p.2 := by
        have heq : (fun p : ℝ × ℝ ↦
            (Ioc (0 : ℝ) 1).indicator (fun v ↦ C_G * M₀ * (p.1 * v ^ (p.1 - 1))) p.2) =
            ((Ioc (0 : ℝ) 1).preimage Prod.snd).indicator
              fun p ↦ C_G * M₀ * (p.1 * p.2 ^ (p.1 - 1)) := by
          ext ⟨t, v⟩; by_cases hv : v ∈ Ioc (0 : ℝ) 1 <;> simp [hv]
        rw [heq]
        exact (measurable_const.mul (measurable_fst.mul
          (measurable_snd.pow (measurable_fst.sub measurable_const)))).indicator
          (measurableSet_Ioc.preimage measurable_snd)
      have h2 : Measurable fun p : ℝ × ℝ ↦
          (Ioi (1 : ℝ)).indicator (fun v ↦ C_G * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
            (∫ x : E, ‖w x‖) * v ^ (-(3 / 2 : ℝ))) p.2 :=
        ((measurable_const.mul (measurable_id.pow_const _)).indicator measurableSet_Ioi).comp
          measurable_snd
      exact h1.add h2
    rw [integrable_prod_iff (hD_meas.aestronglyMeasurable (μ := μ_p))]
    have hv_tail : IntegrableOn (fun v : ℝ ↦ v ^ (-(3 / 2 : ℝ))) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    let C_tail : ℝ := C_G * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (∫ x : E, ‖w x‖)
    have hv_slice : ∀ t ∈ Ioo (0 : ℝ) 1, Integrable (fun v : ℝ ↦ D (t, v)) μ_v ∧
        ∫ v, D (t, v) ∂μ_v = C_G * M₀ + C_tail * ∫ v in Ioi (1 : ℝ), v ^ (-(3 / 2 : ℝ)) :=
      fun t ht ↦ by
        have hi0 := integrableOn_mul_rpow_sub_one_Ioc ht.1
        have hi1 : IntegrableOn (fun v : ℝ ↦ C_G * M₀ * (t * v ^ (t - 1))) (Ioc 0 1) volume :=
          hi0.1.const_mul (C_G * M₀)
        have hi1_ind : IntegrableOn
            ((Ioc (0 : ℝ) 1).indicator fun v ↦ C_G * M₀ * (t * v ^ (t - 1))) (Ioi 0) volume := by
          rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
            Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
          exact hi1
        have hi2_ind : IntegrableOn
            ((Ioi (1 : ℝ)).indicator fun v ↦ C_tail * v ^ (-(3 / 2 : ℝ))) (Ioi 0) volume := by
          rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
            Measure.restrict_restrict measurableSet_Ioi,
            inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one)]
          exact hv_tail.const_mul C_tail
        refine ⟨hi1_ind.add hi2_ind, ?_⟩
        dsimp only [D, μ_v]
        rw [integral_add hi1_ind hi2_ind, setIntegral_indicator measurableSet_Ioc,
          inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
          setIntegral_indicator measurableSet_Ioi,
          inter_eq_self_of_subset_right (Ioi_subset_Ioi zero_le_one),
          integral_const_mul (C_G * M₀), integral_const_mul C_tail, hi0.2, mul_one]
    refine ⟨ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ (hv_slice t ht).1, ?_⟩
    refine (integrableOn_const (C := C_G * M₀ + C_tail * ∫ v in Ioi (1 : ℝ), v ^ (-(3 / 2 : ℝ)))
      (by simp)).mono' (hD_meas.aestronglyMeasurable (μ := μ_p)).norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hD_nn : ∀ v > (0 : ℝ), 0 ≤ D (t, v) := fun v _ ↦ add_nonneg
      (Set.indicator_nonneg (fun u (hu : u ∈ Ioc (0 : ℝ) 1) ↦
        mul_nonneg (mul_nonneg hCG_pos.le hM₀_nn)
          (mul_nonneg ht.1.le (Real.rpow_nonneg hu.1.le _))) v)
      (Set.indicator_nonneg (fun u (hu : u ∈ Ioi (1 : ℝ)) ↦ mul_nonneg
        (mul_nonneg (mul_nonneg hCG_pos.le (by positivity))
          (integral_nonneg fun _ ↦ norm_nonneg _))
        (Real.rpow_nonneg (zero_lt_one.trans hu).le _)) v)
    have heq : EqOn (fun v : ℝ ↦ ‖D (t, v)‖) (fun v ↦ D (t, v)) (Ioi 0) :=
      fun v hv ↦ Real.norm_of_nonneg (hD_nn v hv)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      setIntegral_congr_fun measurableSet_Ioi heq, (hv_slice t ht).2]
  have hp_ae : ∀ᵐ p ∂μ_p, p.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < p.2 := by
    have hmem : ∀ᵐ p ∂(volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)),
        p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) :=
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)
    simpa only [μ_p, μ_t, μ_v, Measure.prod_restrict, mem_prod, mem_Ioi] using hmem
  have hΨ_int : Integrable Ψ (μ_p.prod volume) := by
    rw [integrable_prod_iff hΨ_meas]
    refine ⟨hp_ae.mono fun p hp ↦ ?_, hdom_p.mono' hΨ_meas.norm.integral_prod_right' ?_⟩
    · dsimp only [Ψ]
      have heq : (fun x : E ↦
          ((Real.Gamma p.1)⁻¹ * TauCeti.heatKernel p.2 x * helmholtzHeatWeight p.1 p.2) • w x) =
          fun x ↦ ((Real.Gamma p.1)⁻¹ * helmholtzHeatWeight p.1 p.2) •
            (TauCeti.heatKernel p.2 x • w x) := funext fun x ↦ by rw [smul_smul]; ring_nf
      rw [heq]
      exact (hx_int p hp.1 hp.2).1.smul ((Real.Gamma p.1)⁻¹ * helmholtzHeatWeight p.1 p.2)
    · filter_upwards [hp_ae] with p hp
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (hx_int p hp.1 hp.2).2
  -- Identify the `p`-integral of `Ψ (p, x)` with `chenVeronRemainder x • w x` for all `x ≠ 0`.
  have hp_slice : ∀ x : E, x ≠ 0 →
      ∫ p, Ψ (p, x) ∂μ_p = chenVeronRemainder x • w x := fun x hx ↦ by
    have hprod_x := (integrable_prod_and_le_riesz_chenVeronRemainder hd hx).1
    have heq : (fun p : ℝ × ℝ ↦ Ψ (p, x)) =
        fun p ↦ ((Real.Gamma p.1)⁻¹ * (TauCeti.heatKernel p.2 x * helmholtzHeatWeight p.1 p.2)) •
          w x := funext fun p ↦ by dsimp only [Ψ]; rw [mul_assoc]
    rw [heq, integral_smul_const, integral_prod _ hprod_x, chenVeronRemainder_def,
      ite_eq_right_of_eq_false _ _ (eq_false hx)]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      dsimp only; exact integral_const_mul (Real.Gamma t)⁻¹ _
  have hne0 : ∀ᵐ x : E ∂volume, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : E))
  have hint_x : Integrable (fun x : E ↦ chenVeronRemainder x • w x) volume :=
    hΨ_int.integral_prod_right.congr (hne0.mono fun x hx ↦ hp_slice x hx)
  refine ⟨hint_x, ?_⟩
  calc ∫ x : E, chenVeronRemainder x • w x
      = ∫ x : E, ∫ p, Ψ (p, x) ∂μ_p :=
        integral_congr_ae (hne0.mono fun x hx ↦ (hp_slice x hx).symm)
    _ = ∫ p, (∫ x : E, Ψ (p, x)) ∂μ_p := (integral_integral_swap hΨ_int).symm
    _ = ∫ t in Ioo (0 : ℝ) 1, ∫ v in Ioi (0 : ℝ), ∫ x : E, Ψ ((t, v), x) :=
        integral_prod _ hΨ_int.integral_prod_left
    _ = ∫ t in Ioo (0 : ℝ) 1, ((Real.Gamma t)⁻¹ : ℝ) •
          ∫ v in Ioi (0 : ℝ), helmholtzHeatWeight t v •
            ∫ x : E, TauCeti.heatKernel v x • w x := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
        rw [← integral_smul, ← integral_smul]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only [Ψ]; rw [smul_smul, smul_smul]; ring_nf)

/-- **Local integrability of `chenVeronRemainder`** on `E` for `dim E ≥ 3`. -/
theorem locallyIntegrable_chenVeronRemainder (hd : 3 ≤ Module.finrank ℝ E) :
    LocallyIntegrable (chenVeronRemainder (E := E)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  let w : E → ℂ := K.indicator fun _ ↦ (1 : ℂ)
  have hw_int : Integrable w volume :=
    (integrableOn_const (C := (1 : ℂ)) hK.measure_lt_top.ne).integrable_indicator
      hK.isClosed.measurableSet
  have hw_bd : ∀ x : E, ‖w x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ K <;> simp [w, hx]
  have hint := (integrable_chenVeronRemainder_smul_and_integral_eq hd hw_int hw_bd).1
  have hind : Integrable (K.indicator (chenVeronRemainder (E := E))) volume := by
    refine (Complex.reCLM.integrable_comp hint).congr (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K <;> simp [w, hx]
  rwa [integrable_indicator_iff hK.isClosed.measurableSet] at hind

/-- **Local integrability of `ψ_d ‖x‖ + R_log(x)`** on `E` for `dim E ≥ 3`. -/
theorem locallyIntegrable_helmholtz_add_chenVeronRemainder (hd : 3 ≤ Module.finrank ℝ E) :
    LocallyIntegrable
      (fun x : E ↦ helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖ + (chenVeronRemainder x : ℂ))
      volume := by
  have h1 := locallyIntegrable_helmholtzRadialProfile_norm (E := E) hd
  have h2 : LocallyIntegrable (fun x : E ↦ (chenVeronRemainder x : ℂ)) volume := fun x ↦
    let ⟨s, hs_nhds, hs_int⟩ := locallyIntegrable_chenVeronRemainder hd x
    ⟨s, hs_nhds, Complex.ofRealCLM.integrable_comp hs_int⟩
  exact h1.add h2

/-- **`L_0^1(E)` membership** (`MemLogTail`) of `ψ_d ‖x‖ + R_log(x)` for all `dim E ≥ 3`
(including `dim E = 3`). -/
theorem memLogTail_helmholtz_add_chenVeronRemainder (hd : 3 ≤ Module.finrank ℝ E) :
    MemLogTail
      (fun x : E ↦ helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖ + (chenVeronRemainder x : ℂ)) :=
by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hd_real : (3 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hd
  obtain ⟨C, hC, hbd⟩ := exists_norm_helmholtz_add_chenVeronRemainder_le_rpow (E := E) hd
  exact memLogTail_of_locallyIntegrable_of_rpow_decay
    (locallyIntegrable_helmholtz_add_chenVeronRemainder hd) hC.le (by linarith)
    fun x hx2 ↦ hbd x (by linarith)

end Remainder

end Distribution

end
