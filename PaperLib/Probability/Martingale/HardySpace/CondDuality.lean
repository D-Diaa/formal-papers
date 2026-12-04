module

public import PaperLib.Probability.Martingale.HardySpace.CondSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Conditional Martingale Hardy Space Duality ($H_p^s$, $1 < p < \infty$)

This module proves the reflexive conditional square-function duality theorem on a filtered finite
measure space $(\Omega, \mathcal{F}, \mu)$ with filtration $(\mathcal{F}_n)_{n \in \mathbb{N}}$:
`MeasureTheory.HardyCondSpace.hardyCondDualEquiv` identifies
`StrongDual ℝ (HardyCondSpace p ℱ μ)` with `HardyCondSpace p' ℱ μ` for all $1 < p < \infty$
via the martingale difference pairing
`∑' k, ∫ ω, martingaleDiff f.rep (k + 1) ω * martingaleDiff g.rep (k + 1) ω ∂μ`, with
two-sided operator-norm constants `2 / max p.toReal p'.toReal` and `1`.

## Main declarations

* `MeasureTheory.extCondExp_mul_of_measurable_left`.
* `MeasureTheory.HardyCondSpace.hardyCondPairing_abs_tsum_le`,
  `MeasureTheory.HardyCondSpace.hardyCondToDual`,
  `MeasureTheory.HardyCondSpace.norm_hardyCondToDual_le`,
  `MeasureTheory.HardyCondSpace.norm_hardyCondToDual_ge`,
  `MeasureTheory.HardyCondSpace.surjective_hardyCondToDual`,
  `MeasureTheory.HardyCondSpace.hardyCondDualEquiv`.
* `MeasureTheory.exists_martingale_hardyCond_dual_rep`.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

section DualityHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Pull-out property for `extCondExp` with an `m`-measurable nonnegative multiplier. -/
theorem extCondExp_mul_of_measurable_left {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure[m0] Ω} [IsFiniteMeasure μ] {Y X : Ω → ℝ≥0∞}
    (hY : Measurable[m] Y) (hX : AEMeasurable X μ) :
    extCondExp m μ (fun ω ↦ Y ω * X ω) =ᵐ[μ] fun ω ↦ Y ω * extCondExp m μ X ω := by
  let X' : Ω → ℝ≥0∞ := hX.mk X
  have hX'_meas : Measurable[m0] X' := hX.measurable_mk
  have hXX' : X =ᵐ[μ] X' := hX.ae_eq_mk
  have hce1 : extCondExp m μ (fun ω ↦ Y ω * X ω) =ᵐ[μ]
      extCondExp m μ (fun ω ↦ Y ω * X' ω) :=
    extCondExp_congr_ae m ((hY.mono hm le_rfl).aemeasurable.mul hX)
      ((hY.mono hm le_rfl).aemeasurable.mul hX'_meas.aemeasurable)
      (hXX'.mono fun ω hω ↦ by simp [hω])
  have hce2 : (fun ω ↦ Y ω * extCondExp m μ X ω) =ᵐ[μ]
      fun ω ↦ Y ω * extCondExp m μ X' ω :=
    (extCondExp_congr_ae m hX hX'_meas.aemeasurable hXX').mono fun ω hω ↦ by simp [hω]
  refine hce1.trans (.trans ?_ hce2.symm)
  have hL : Measurable[m] (extCondExp m μ (fun ω ↦ Y ω * X' ω)) :=
    measurable_extCondExp m μ _
  have hR : Measurable[m] (fun ω ↦ Y ω * extCondExp m μ X' ω) :=
    hY.mul (measurable_extCondExp m μ X')
  refine ae_eq_of_ae_eq_trim (hm := hm) ?_
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hL hR fun s hs _ ↦ ?_
  have hYX : AEMeasurable (fun ω ↦ Y ω * X' ω) μ :=
    ((hY.mono hm le_rfl).mul hX'_meas).aemeasurable
  rw [setLIntegral_trim hm hL hs, setLIntegral_trim hm hR hs,
    setLIntegral_extCondExp hm hYX hs]
  clear hL hR hYX hce1 hce2
  revert Y
  refine @Measurable.ennreal_induction Ω m (fun Y ↦
      ∫⁻ ω in s, Y ω * X' ω ∂μ = ∫⁻ ω in s, Y ω * extCondExp m μ X' ω ∂μ)
    ?_ ?_ ?_
  · intro c t ht
    have hL1 : (fun ω ↦ t.indicator (fun _ ↦ c) ω * X' ω) =
        t.indicator (fun ω ↦ c * X' ω) := by
      ext ω; by_cases hω : ω ∈ t <;> simp [hω]
    have hR1 : (fun ω ↦ t.indicator (fun _ ↦ c) ω * extCondExp m μ X' ω) =
        t.indicator (fun ω ↦ c * extCondExp m μ X' ω) := by
      ext ω; by_cases hω : ω ∈ t <;> simp [hω]
    rw [hL1, hR1, setLIntegral_indicator (hm _ ht), setLIntegral_indicator (hm _ ht),
      lintegral_const_mul _ hX'_meas,
      lintegral_const_mul _ ((measurable_extCondExp m μ X').mono hm le_rfl),
      setLIntegral_extCondExp hm hX'_meas.aemeasurable (ht.inter hs)]
  · intro f g _ hfm hgm hf hg
    simp_rw [Pi.add_apply, add_mul]
    have hfm_L : Measurable[m0] fun ω ↦ f ω * X' ω :=
      Measurable.mul (hfm.mono hm le_rfl) hX'_meas
    have hfm_R : Measurable[m0] fun ω ↦ f ω * extCondExp m μ X' ω :=
      Measurable.mul (hfm.mono hm le_rfl) ((measurable_extCondExp m μ X').mono hm le_rfl)
    rw [lintegral_add_left hfm_L, lintegral_add_left hfm_R, hf, hg]
  · intro f hfm hf_mono hf_eq
    have heq1 : (fun ω ↦ (⨆ n, f n ω) * X' ω) = fun ω ↦ ⨆ n, f n ω * X' ω := by
      ext ω; exact ENNReal.iSup_mul (f · ω) (X' ω)
    have heq2 : (fun ω ↦ (⨆ n, f n ω) * extCondExp m μ X' ω) =
        fun ω ↦ ⨆ n, f n ω * extCondExp m μ X' ω := by
      ext ω; exact ENNReal.iSup_mul (f · ω) (extCondExp m μ X' ω)
    have hfm_L : ∀ n, Measurable[m0] fun ω ↦ f n ω * X' ω :=
      fun n ↦ Measurable.mul (hfm n |>.mono hm le_rfl) hX'_meas
    have hfm_R : ∀ n, Measurable[m0] fun ω ↦ f n ω * extCondExp m μ X' ω :=
      fun n ↦ Measurable.mul (hfm n |>.mono hm le_rfl)
        ((measurable_extCondExp m μ X').mono hm le_rfl)
    rw [heq1, heq2,
      lintegral_iSup hfm_L (fun _ _ hmn ω ↦ mul_le_mul_left (hf_mono hmn ω) _),
      lintegral_iSup hfm_R (fun _ _ hmn ω ↦ mul_le_mul_left (hf_mono hmn ω) _)]
    exact iSup_congr hf_eq

private def realSign' (x : ℝ) : ℝ := if x = 0 then 0 else if 0 < x then 1 else -1

private theorem measurable_realSign' : Measurable realSign' :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem abs_realSign'_le_one (x : ℝ) : |realSign' x| ≤ 1 := by
  dsimp [realSign']; split_ifs <;> norm_num

private theorem mul_realSign' (x : ℝ) : x * realSign' x = |x| := by
  dsimp [realSign']; split_ifs with h0 hpos
  · simp [h0]
  · simp [abs_of_pos hpos]
  · have hneg : x < 0 := lt_of_le_of_ne (not_lt.1 hpos) h0
    simp [abs_of_neg hneg]

private theorem rpow_sub_rpow_le_mul_of_one_le {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a)
    (hab : a ≤ b) : b ^ r - a ^ r ≤ r * b ^ (r - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow (zero_lt_one.trans_le hr).ne', sub_zero, sub_zero]
    calc b ^ r = 1 * b ^ r := (one_mul _).symm
      _ ≤ r * (b ^ (r - 1) * b) := mul_le_mul hr (by
          rw [← Real.rpow_add_one hlt.ne', sub_add_cancel]) (Real.rpow_nonneg hlt.le _)
          (zero_le_one.trans hr)
      _ = r * b ^ (r - 1) * b := by ring
  obtain ⟨c, hc, hdc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ r)
    (fun t ↦ r * t ^ (r - 1)) hlt
    (fun t ht ↦ (Real.continuousAt_rpow_const t r
      (Or.inl (ha_pos.trans_le ht.1).ne')).continuousWithinAt)
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans ht.1).ne'))
  rw [eq_div_iff (sub_pos.2 hlt).ne'] at hdc
  rw [← hdc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha_pos.trans hc.1).le hc.2.le
      (sub_nonneg.2 hr)) (zero_le_one.trans hr)) (sub_nonneg.2 hab)

private theorem ennreal_rpow_sub_rpow_le_mul_of_one_le {r : ℝ} (hr : 1 ≤ r) {a b : ℝ≥0∞}
    (hab : a ≤ b) (hb : b ≠ ⊤) :
    b ^ r - a ^ r ≤ ENNReal.ofReal r * b ^ (r - 1) * (b - a) := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hr1 : 0 ≤ r - 1 := sub_nonneg.2 hr
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr1,
    ← ENNReal.ofReal_sub _ (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hr0,
    ← ENNReal.ofReal_mul (mul_nonneg hr0 (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (rpow_sub_rpow_le_mul_of_one_le hr ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hb hab))

private theorem ennreal_sq_sub_sq_mul_rpow_le {q : ℝ} (hq : 2 ≤ q) {a b : ℝ≥0∞}
    (hab : a ≤ b) (hb : b ≠ ⊤) :
    b ^ (2 * q - 4) * (b ^ (2 : ℝ) - a ^ (2 : ℝ)) ≤
      b ^ (2 * q - 2) - a ^ (2 * q - 2) := by
  have h24 : 0 ≤ 2 * q - 4 := by linarith
  have hb24_ne : b ^ (2 * q - 4) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg h24 hb).ne
  rw [ENNReal.mul_sub (fun _ _ ↦ hb24_ne)]
  have hmul : ∀ x : ℝ≥0∞, x ^ (2 * q - 4) * x ^ (2 : ℝ) = x ^ (2 * q - 2) := fun x ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ h24 (by norm_num)]
    congr 1; ring
  rw [hmul b]
  exact tsub_le_tsub_left
    ((hmul a).symm.trans_le (mul_le_mul_left (ENNReal.rpow_le_rpow hab h24) _)) _

end DualityHelpers

namespace HardyCondSpace

section DualPairing

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- For `f : HardyCondSpace p ℱ μ` and `g : HardyCondSpace p' ℱ μ` with Hölder conjugates
`p, p'`, the martingale difference pairing `∑' k, ∫ ω, d_{k+1} f ω * d_{k+1} g ω ∂μ` is
absolutely summable and bounded by `‖f‖ * ‖g‖`. -/
theorem hardyCondPairing_abs_tsum_le {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p']
    (f : HardyCondSpace p ℱ μ) (g : HardyCondSpace p' ℱ μ) :
    (∀ k, Integrable (fun ω ↦ martingaleDiff f.rep (k + 1) ω *
        martingaleDiff g.rep (k + 1) ω) μ) ∧
    Summable (fun k ↦ ∫ ω, |martingaleDiff f.rep (k + 1) ω *
        martingaleDiff g.rep (k + 1) ω| ∂μ) ∧
    Summable (fun k ↦ ∫ ω, martingaleDiff f.rep (k + 1) ω *
        martingaleDiff g.rep (k + 1) ω ∂μ) ∧
    ∑' k : ℕ, ∫ ω, |martingaleDiff f.rep (k + 1) ω *
        martingaleDiff g.rep (k + 1) ω| ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hlt : ∑' k : ℕ, ∫⁻ ω, ‖martingaleDiff f.rep (k + 1) ω *
      martingaleDiff g.rep (k + 1) ω‖ₑ ∂μ ≤
      eMartingaleHardysNorm f ℱ μ p * eMartingaleHardysNorm g ℱ μ p' := by
    have hXm : ∀ k, Measurable (fun ω ↦
        ‖martingaleDiff f.rep (k + 1) ω * martingaleDiff g.rep (k + 1) ω‖ₑ) := fun k ↦
      ((((f.stronglyAdapted_rep (k + 1)).mono (ℱ.le (k + 1))).sub
          ((f.stronglyAdapted_rep k).mono (ℱ.le k))).mul
        (((g.stronglyAdapted_rep (k + 1)).mono (ℱ.le (k + 1))).sub
          ((g.stronglyAdapted_rep k).mono (ℱ.le k)))).measurable.eNorm
    have hce : ∀ k, ∫⁻ ω, ‖martingaleDiff f.rep (k + 1) ω *
        martingaleDiff g.rep (k + 1) ω‖ₑ ∂μ =
        ∫⁻ ω, extCondExp (ℱ k) μ (fun ω' ↦
          ‖martingaleDiff f.rep (k + 1) ω' * martingaleDiff g.rep (k + 1) ω'‖ₑ) ω ∂μ :=
      fun k ↦ (lintegral_extCondExp (ℱ.le k) (hXm k).aemeasurable).symm
    simp_rw [hce]
    rw [← lintegral_tsum fun k ↦ ((measurable_extCondExp (ℱ k) μ _).mono
      (ℱ.le k) le_rfl).aemeasurable]
    refine (lintegral_mono_ae (martingaleCondQuadVar_mul_bound_ae f.stronglyAdapted_rep
      g.stronglyAdapted_rep)).trans ?_
    rw [← f.eMartingaleHardysNorm_rep, ← g.eMartingaleHardysNorm_rep,
      eMartingaleHardysNorm_def, eMartingaleHardysNorm_def]
    exact lintegral_mul_le_eLpNorm_mul_eLpNorm
      (aestronglyMeasurable_martingaleCondQuadVar _ ℱ μ).aemeasurable
      (aestronglyMeasurable_martingaleCondQuadVar _ ℱ μ).aemeasurable
  have htop : ∑' k : ℕ, ∫⁻ ω, ‖martingaleDiff f.rep (k + 1) ω *
      martingaleDiff g.rep (k + 1) ω‖ₑ ∂μ < ⊤ :=
    hlt.trans_lt (ENNReal.mul_lt_top f.eMartingaleHardysNorm_lt_top'
      g.eMartingaleHardysNorm_lt_top')
  have hint : ∀ k, Integrable (fun ω ↦ martingaleDiff f.rep (k + 1) ω *
      martingaleDiff g.rep (k + 1) ω) μ := fun k ↦
    ⟨(((f.rep_aestronglyMeasurable (k + 1)).sub (f.rep_aestronglyMeasurable k)).mul
      ((g.rep_aestronglyMeasurable (k + 1)).sub (g.rep_aestronglyMeasurable k))),
      (le_tsum (fun k ↦ ∫⁻ ω, ‖martingaleDiff f.rep (k + 1) ω *
        martingaleDiff g.rep (k + 1) ω‖ₑ ∂μ) k).trans_lt htop⟩
  have hnn : ∀ k, ∫⁻ ω, ‖martingaleDiff f.rep (k + 1) ω *
      martingaleDiff g.rep (k + 1) ω‖ₑ ∂μ =
      ENNReal.ofReal (∫ ω, |martingaleDiff f.rep (k + 1) ω *
        martingaleDiff g.rep (k + 1) ω| ∂μ) := fun k ↦ by
    simp_rw [Real.eNorm_eq_ofReal_abs]
    exact (ofReal_integral_eq_lintegral_ofReal (hint k).abs
      (.of_forall fun _ ↦ abs_nonneg _)).symm
  have hsum_abs : Summable (fun k ↦ ∫ ω, |martingaleDiff f.rep (k + 1) ω *
      martingaleDiff g.rep (k + 1) ω| ∂μ) := by
    have hle_nn : ∀ k, ((∫⁻ ω, ‖martingaleDiff f.rep (k + 1) ω *
        martingaleDiff g.rep (k + 1) ω‖ₑ ∂μ).toNNReal : ℝ≥0∞) ≤
        ∫⁻ ω, ‖martingaleDiff f.rep (k + 1) ω * martingaleDiff g.rep (k + 1) ω‖ₑ ∂μ :=
      fun k ↦ ENNReal.coe_toNNReal_le_self
    have htop_nn : ∑' k : ℕ, ((∫⁻ ω, ‖martingaleDiff f.rep (k + 1) ω *
        martingaleDiff g.rep (k + 1) ω‖ₑ ∂μ).toNNReal : ℝ≥0∞) ≠ ⊤ :=
      ((tsum_le_tsum hle_nn).trans_lt htop).ne
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.1 htop_nn).congr fun k ↦ by
      change (∫⁻ ω, _ ∂μ).toReal = _
      rw [hnn k, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hsum := Summable.of_norm_bounded hsum_abs fun k ↦ by
    rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs
  have hle : ∑' k : ℕ, ∫ ω, |martingaleDiff f.rep (k + 1) ω *
      martingaleDiff g.rep (k + 1) ω| ∂μ ≤ ‖f‖ * ‖g‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) hsum_abs,
      ENNReal.ofReal_mul (norm_nonneg _), norm_def, norm_def,
      ENNReal.ofReal_toReal f.eMartingaleHardysNorm_lt_top'.ne,
      ENNReal.ofReal_toReal g.eMartingaleHardysNorm_lt_top'.ne]
    simpa only [hnn] using hlt
  exact ⟨hint, hsum_abs, hsum, hle⟩

/-- Continuous linear map `HardyCondSpace p' ℱ μ →L[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ)`
induced by the martingale difference pairing `∑' k, ∫ ω, d_{k+1} f ω * d_{k+1} g ω ∂μ`. -/
def hardyCondToDual {p p' : ℝ≥0∞} (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ] :
    HardyCondSpace p' ℱ μ →L[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        LinearMap.mkContinuous
          { toFun := fun f ↦ ∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω *
              martingaleDiff g.rep (k + 1) ω ∂μ
            map_add' := fun f₁ f₂ ↦ by
              have h1 := hardyCondPairing_abs_tsum_le f₁ g
              have h2 := hardyCondPairing_abs_tsum_le f₂ g
              rw [← h1.2.2.1.tsum_add h2.2.2.1]
              refine tsum_congr fun k ↦ ?_
              have hdiff_ae : martingaleDiff (f₁ + f₂).rep (k + 1) =ᵐ[μ]
                  martingaleDiff f₁.rep (k + 1) + martingaleDiff f₂.rep (k + 1) := by
                filter_upwards [(f₁ + f₂).coeFn_rep (k + 1), (f₁ + f₂).coeFn_rep k,
                  coeFn_add f₁ f₂ (k + 1), coeFn_add f₁ f₂ k, f₁.coeFn_rep (k + 1),
                  f₁.coeFn_rep k, f₂.coeFn_rep (k + 1), f₂.coeFn_rep k] with
                  ω h1' h2' h3' h4' h5' h6' h7' h8'
                simp only [martingaleDiff_succ, Pi.sub_apply, Pi.add_apply] at h3' h4' ⊢
                linarith
              exact (integral_congr_ae (hdiff_ae.mono fun ω hω ↦ by
                rw [hω]; simp only [Pi.add_apply]; ring)).trans
                (integral_add (h1.1 k) (h2.1 k))
            map_smul' := fun c f ↦ by
              rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
              refine tsum_congr fun k ↦ ?_
              have hdiff_ae : martingaleDiff (c • f).rep (k + 1) =ᵐ[μ]
                  c • martingaleDiff f.rep (k + 1) := by
                filter_upwards [(c • f).coeFn_rep (k + 1), (c • f).coeFn_rep k,
                  coeFn_smul c f (k + 1), coeFn_smul c f k, f.coeFn_rep (k + 1),
                  f.coeFn_rep k] with ω h1' h2' h3' h4' h5' h6'
                simp only [martingaleDiff_succ, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul] at h3' h4' ⊢
                rw [h1', h2', h3', h4', ← h5', ← h6']; ring
              exact (integral_congr_ae (hdiff_ae.mono fun ω hω ↦ by
                rw [hω]; simp only [Pi.smul_apply, smul_eq_mul]; ring)).trans
                (integral_const_mul _ _) }
          ‖g‖ fun f ↦ by
            have h := hardyCondPairing_abs_tsum_le f g
            change |∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω *
                martingaleDiff g.rep (k + 1) ω ∂μ| ≤ ‖g‖ * ‖f‖
            have hbd : ∑' k : ℕ, ‖∫ ω, martingaleDiff f.rep (k + 1) ω *
                martingaleDiff g.rep (k + 1) ω ∂μ‖ ≤ ‖f‖ * ‖g‖ :=
              (h.2.2.1.norm.tsum_le_tsum (fun k ↦ by
                rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs) h.2.1).trans h.2.2.2
            exact (norm_tsum_le_tsum_norm h.2.2.1.norm).trans (hbd.trans_eq (mul_comm _ _))
      map_add' := fun g₁ g₂ ↦ by
        ext f
        have h1 := hardyCondPairing_abs_tsum_le f g₁
        have h2 := hardyCondPairing_abs_tsum_le f g₂
        change (∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω *
            martingaleDiff (g₁ + g₂).rep (k + 1) ω ∂μ) =
          (∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω * martingaleDiff g₁.rep (k + 1) ω ∂μ) +
          (∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω * martingaleDiff g₂.rep (k + 1) ω ∂μ)
        rw [← h1.2.2.1.tsum_add h2.2.2.1]
        refine tsum_congr fun k ↦ ?_
        have hdiff_ae : martingaleDiff (g₁ + g₂).rep (k + 1) =ᵐ[μ]
            martingaleDiff g₁.rep (k + 1) + martingaleDiff g₂.rep (k + 1) := by
          filter_upwards [(g₁ + g₂).coeFn_rep (k + 1), (g₁ + g₂).coeFn_rep k,
            coeFn_add g₁ g₂ (k + 1), coeFn_add g₁ g₂ k, g₁.coeFn_rep (k + 1),
            g₁.coeFn_rep k, g₂.coeFn_rep (k + 1), g₂.coeFn_rep k] with
            ω h1' h2' h3' h4' h5' h6' h7' h8'
          simp only [martingaleDiff_succ, Pi.sub_apply, Pi.add_apply] at h3' h4' ⊢; linarith
        exact (integral_congr_ae (hdiff_ae.mono fun ω hω ↦ by
          rw [hω]; simp only [Pi.add_apply]; ring)).trans
          (integral_add (h1.1 k) (h2.1 k))
      map_smul' := fun c g ↦ by
        ext f
        change (∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω *
            martingaleDiff (c • g).rep (k + 1) ω ∂μ) =
          c * ∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω * martingaleDiff g.rep (k + 1) ω ∂μ
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        have hdiff_ae : martingaleDiff (c • g).rep (k + 1) =ᵐ[μ]
            c • martingaleDiff g.rep (k + 1) := by
          filter_upwards [(c • g).coeFn_rep (k + 1), (c • g).coeFn_rep k,
            coeFn_smul c g (k + 1), coeFn_smul c g k, g.coeFn_rep (k + 1),
            g.coeFn_rep k] with ω h1' h2' h3' h4' h5' h6'
          simp only [martingaleDiff_succ, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul] at h3' h4' ⊢
          rw [h1', h2', h3', h4', ← h5', ← h6']; ring
        exact (integral_congr_ae (hdiff_ae.mono fun ω hω ↦ by
          rw [hω]; simp only [Pi.smul_apply, smul_eq_mul]; ring)).trans
          (integral_const_mul _ _) }
    1 fun g ↦ by
      rw [one_mul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- Evaluation of `hardyCondToDual` as the martingale difference series pairing. -/
@[simp, grind =] theorem hardyCondToDual_apply {p p' : ℝ≥0∞} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (g : HardyCondSpace p' ℱ μ) (f : HardyCondSpace p ℱ μ) :
    hardyCondToDual (p := p) (p' := p') ℱ μ g f =
      ∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω * martingaleDiff g.rep (k + 1) ω ∂μ := by rfl

/-- Contractive upper bound `‖hardyCondToDual ℱ μ g‖ ≤ ‖g‖` on the conditional Hardy pairing. -/
theorem norm_hardyCondToDual_le {p p' : ℝ≥0∞} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (g : HardyCondSpace p' ℱ μ) :
    ‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun f ↦ by
    have h := hardyCondPairing_abs_tsum_le f g
    rw [hardyCondToDual_apply, Real.norm_eq_abs]
    have hbd : ∑' k : ℕ, ‖∫ ω, martingaleDiff f.rep (k + 1) ω *
        martingaleDiff g.rep (k + 1) ω ∂μ‖ ≤ ‖f‖ * ‖g‖ :=
      (h.2.2.1.norm.tsum_le_tsum (fun k ↦ by
        rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs) h.2.1).trans h.2.2.2
    exact (norm_tsum_le_tsum_norm h.2.2.1.norm).trans (hbd.trans_eq (mul_comm _ _))

/-- Symmetry of the conditional Hardy pairing between `H_p^s` and `H_{p'}^s`. -/
theorem hardyCondToDual_symm_apply {p p' : ℝ≥0∞} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p']
    [IsFiniteMeasure μ] (g : HardyCondSpace p' ℱ μ) (f : HardyCondSpace p ℱ μ) :
    hardyCondToDual (p := p) (p' := p') ℱ μ g f =
      hardyCondToDual (p := p') (p' := p) ℱ μ f g := by
  simp only [hardyCondToDual_apply]
  exact tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)

/-- Lower norm bound for `hardyCondToDual ℱ μ` when `2 ≤ p'.toReal` (`1 < p ≤ 2`). -/
private theorem norm_hardyCondToDual_ge_of_two_le {p p' : ℝ≥0∞} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hp2 : 2 ≤ p'.toReal) (g : HardyCondSpace p' ℱ μ) :
    (2 / p'.toReal) * ‖g‖ ≤ ‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖ := by
  have hp'1 : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp_top.lt_top
  have hp'_top : p' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp1).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans hp'1).ne'
  have hpq : p.toReal.HolderConjugate p'.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hp'_top
  have hp_pos : 0 < p.toReal := by
    simpa using ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < p'.toReal := by linarith
  have hq_inv : (p'.toReal - 1) * p.toReal = p'.toReal := by
    have hconj := hpq.inv_add_inv_eq_one
    field_simp at hconj ⊢; linarith
  have hlt_pow_g : ∫⁻ ω, martingaleCondQuadVar g.rep ℱ μ ω ^ p'.toReal ∂μ < ⊤ := by
    have h1 := ENNReal.rpow_lt_top_of_nonneg hq_pos.le
      (g.eMartingaleHardysNorm_rep ▸ g.eMartingaleHardysNorm_lt_top').ne
    have h2 : ∫⁻ ω, ‖martingaleCondQuadVar g.rep ℱ μ ω‖ₑ ^ p'.toReal ∂μ =
        ∫⁻ ω, martingaleCondQuadVar g.rep ℱ μ ω ^ p'.toReal ∂μ :=
      lintegral_congr fun ω ↦ by simp [eNorm_eq_self]
    rwa [eMartingaleHardysNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top
      (aestronglyMeasurable_martingaleCondQuadVar _ ℱ μ), ← ENNReal.rpow_mul,
      one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one, h2] at h1
  have hae_fin_g : ∀ᵐ ω ∂μ, martingaleCondQuadVar g.rep ℱ μ ω < ∞ :=
    (ae_lt_top ((measurable_martingaleCondQuadVar g.rep ℱ μ).pow_const p'.toReal)
      hlt_pow_g.ne).mono fun ω hω ↦ lt_top_iff_ne_top.2 fun htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos hq_pos] at hω; exact hω.false
  have hsup_bd : ∀ N : ℕ, 0 < N →
      (2 / p'.toReal) * (eLpNorm (martingaleCondQuadVarUpTo g.rep ℱ μ N) p' μ).toReal ≤
        ‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖ := by
    intro N hN
    let Φ : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ martingaleCondQuadVarUpTo g.rep ℱ μ (j + 1) ω
    have hΦ_meas : ∀ j, Measurable[ℱ j] (Φ j) := fun j ↦
      measurable_martingaleCondQuadVarUpTo_add_one g.rep ℱ μ j
    let W : ℕ → Ω → ℝ := fun j ω ↦ (Φ j ω).toReal ^ (p'.toReal - 2)
    have hW_sm : ∀ j, StronglyMeasurable[ℱ j] (W j) := fun j ↦
      ((ENNReal.measurable_toReal.comp (hΦ_meas j)).pow_const (p'.toReal - 2)).stronglyMeasurable
    have hW_int : ∀ j, Integrable (fun ω ↦ W j ω * martingaleDiff g.rep (j + 1) ω) μ := by
      intro j
      refine ⟨(((hW_sm j).mono (ℱ.le j)).mul
        (((g.stronglyAdapted_rep (j + 1)).mono (ℱ.le (j + 1))).sub
          ((g.stronglyAdapted_rep j).mono (ℱ.le j)))).aestronglyMeasurable, ?_⟩
      have hW_e : Measurable[ℱ j] (fun ω ↦ ‖W j ω‖ₑ) :=
        measurable_eNorm.comp (hW_sm j).measurable
      have hdg_m : Measurable (fun ω ↦ ‖martingaleDiff g.rep (j + 1) ω‖ₑ) :=
        (((g.stronglyAdapted_rep (j + 1)).mono (ℱ.le (j + 1))).sub
          ((g.stronglyAdapted_rep j).mono (ℱ.le j))).measurable.eNorm
      have hce_pull :=
        extCondExp_mul_of_measurable_left (μ := μ) (ℱ.le j) hW_e hdg_m.aemeasurable
      have hcs := extCondExp_mul_le_extCondExp_sq (μ := μ) (ℱ.le j) hdg_m
        (measurable_const (a := (1 : ℝ≥0∞)))
      have hce1 : extCondExp (ℱ j) μ (fun _ ↦ (1 : ℝ≥0∞) ^ 2) =ᵐ[μ] 1 := by
        filter_upwards [extCondExp_ofReal_ae_eq (ℱ.le j) (.of_forall fun _ ↦ zero_le_one)
          (integrable_const (1 : ℝ))] with ω hω
        simpa [condExp_const (ℱ.le j)] using hω
      have hW_bd : ∀ ω, ‖W j ω‖ₑ ≤ Φ j ω ^ (p'.toReal - 2) := fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith)]
        exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by linarith)
      have hS_bd : ∀ ω, extCondExp (ℱ j) μ
          (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω ≤ Φ j ω ^ (2 : ℝ) := fun ω ↦ by
        dsimp only [Φ]
        rw [martingaleCondQuadVarUpTo_sq]
        simp only [martingaleDiff_succ, Pi.sub_apply]
        exact Finset.single_le_sum
          (f := fun k ↦ extCondExp (ℱ k) μ (fun ω' ↦ ‖g.rep (k + 1) ω' - g.rep k ω'‖ₑ ^ 2) ω)
          (fun _ _ ↦ zero_le) (Finset.mem_range.2 (Nat.lt_succ_self j))
      have hlin : ∫⁻ ω, ‖W j ω * martingaleDiff g.rep (j + 1) ω‖ₑ ∂μ ≤
          ∫⁻ ω, martingaleCondQuadVar g.rep ℱ μ ω ^ (p'.toReal - 1) ∂μ := by
        rw [show (fun ω ↦ ‖W j ω * martingaleDiff g.rep (j + 1) ω‖ₑ) =
            fun ω ↦ ‖W j ω‖ₑ * ‖martingaleDiff g.rep (j + 1) ω‖ₑ by
          ext ω; exact eNorm_mul _ _]
        have hW_dg1 : Measurable (fun ω ↦ ‖W j ω‖ₑ * ‖martingaleDiff g.rep (j + 1) ω‖ₑ) :=
          Measurable.mul (hW_e.mono (ℱ.le j) le_rfl) hdg_m
        rw [← lintegral_extCondExp (ℱ.le j) hW_dg1.aemeasurable]
        refine lintegral_mono_ae ?_
        filter_upwards [hce_pull, hcs, hce1] with ω h1 h2 h3
        rw [h1]
        have hce_d : extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ) ω ≤
            Φ j ω := by
          simp only [mul_one, h3, Pi.one_apply, ENNReal.one_rpow] at h2
          refine h2.trans ?_
          refine (ENNReal.rpow_le_rpow (hS_bd ω) (by norm_num)).trans_eq ?_
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
            ENNReal.rpow_one]
        calc ‖W j ω‖ₑ * extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ) ω
            ≤ Φ j ω ^ (p'.toReal - 2) * Φ j ω := mul_le_mul' (hW_bd ω) hce_d
          _ = Φ j ω ^ (p'.toReal - 1) := by
              conv_lhs => rhs; rw [← ENNReal.rpow_one (Φ j ω)]
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
              congr 1; ring
          _ ≤ martingaleCondQuadVar g.rep ℱ μ ω ^ (p'.toReal - 1) :=
              ENNReal.rpow_le_rpow (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar _ _ _ _ ω)
                (by linarith)
      have hmeas_m : AEStronglyMeasurable
          (fun ω ↦ (martingaleCondQuadVar g.rep ℱ μ ω).toReal) μ :=
        (ENNReal.measurable_toReal.comp
          (measurable_martingaleCondQuadVar g.rep ℱ μ)).aestronglyMeasurable
      have hmem_m : MemLp (fun ω ↦ (martingaleCondQuadVar g.rep ℱ μ ω).toReal) p' μ :=
        (eLpNorm_mono_eNorm (g := martingaleCondQuadVar g.rep ℱ μ) hmeas_m fun ω ↦ by
          simpa only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg ENNReal.toReal_nonneg] using ENNReal.ofReal_toReal_le).trans_lt
          (by simpa only [← eMartingaleHardysNorm_def, g.eMartingaleHardysNorm_rep] using
            g.eMartingaleHardysNorm_lt_top')
      have hfin_pow : ∫⁻ ω, martingaleCondQuadVar g.rep ℱ μ ω ^ (p'.toReal - 1) ∂μ < ⊤ := by
        have hp'sub : (ENNReal.ofReal (p'.toReal - 1)) ≤ p' := by
          conv_rhs => rw [← ENNReal.ofReal_toReal hp'_top]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have hmem_sub := hmem_m.mono_exponent hp'sub
        have heq_sub : ∫⁻ ω, martingaleCondQuadVar g.rep ℱ μ ω ^ (p'.toReal - 1) ∂μ =
            eLpNorm (fun ω ↦ (martingaleCondQuadVar g.rep ℱ μ ω).toReal)
              (ENNReal.ofReal (p'.toReal - 1)) μ ^ (p'.toReal - 1) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (by linarith)).ne'
            ENNReal.ofReal_ne_top hmeas_m,
            ENNReal.toReal_ofReal (by linarith),
            ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : p'.toReal - 1 ≠ 0),
            ENNReal.rpow_one]
          refine lintegral_congr_ae (hae_fin_g.mono fun ω hω ↦ ?_)
          dsimp only
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hω.ne]
        rw [heq_sub]
        exact ENNReal.rpow_lt_top_of_nonneg (by linarith) hmem_sub.eLpNorm_lt_top.ne
      exact hlin.trans_lt hfin_pow
    let f : ℕ → Ω → ℝ := fun k ω ↦
      ∑ j ∈ Finset.range (min k N), W j ω * martingaleDiff g.rep (j + 1) ω
    have hf_sa : StronglyAdapted ℱ f := fun k ↦
      Finset.stronglyMeasurable_fun_sum (Finset.range (min k N)) fun j hj ↦ by
        have hjk : j + 1 ≤ k :=
          Nat.succ_le_of_lt ((Finset.mem_range.1 hj).trans_le (min_le_left _ _))
        exact ((hW_sm j).mono (ℱ.mono (Nat.le_of_lt (Nat.lt_of_succ_le hjk)))).mul
          (((g.stronglyAdapted_rep (j + 1)).mono (ℱ.mono hjk)).sub
            ((g.stronglyAdapted_rep j).mono (ℱ.mono (Nat.le_of_lt (Nat.lt_of_succ_le hjk)))))
    have hf_int : ∀ k, Integrable (f k) μ := fun k ↦
      integrable_finsetSum _ fun j _ ↦ hW_int j
    have hf_mart : Martingale f ℱ μ := ⟨hf_sa, fun i j hij ↦ by
      have hmin : min i N ≤ min j N := min_le_min hij le_rfl
      have hdecomp : f j = f i +
          ∑ k ∈ Finset.Ico (min i N) (min j N),
            fun ω ↦ W k ω * martingaleDiff g.rep (k + 1) ω := by
        ext ω; simp only [f, Pi.add_apply, Finset.sum_apply, Finset.range_eq_Ico]
        exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) hmin).symm
      rw [hdecomp]
      have hsum_int : Integrable (∑ k ∈ Finset.Ico (min i N) (min j N),
          fun ω ↦ W k ω * martingaleDiff g.rep (k + 1) ω) μ :=
        integrable_finsetSum' _ fun k _ ↦ hW_int k
      have hce_sum : μ[∑ k ∈ Finset.Ico (min i N) (min j N),
          fun ω ↦ W k ω * martingaleDiff g.rep (k + 1) ω | ℱ i] =ᵐ[μ] 0 := by
        refine (condExp_finsetSum (fun k _ ↦ hW_int k) (ℱ i)).trans ?_
        have hterm0 : ∀ k ∈ Finset.Ico (min i N) (min j N),
            μ[fun ω ↦ W k ω * martingaleDiff g.rep (k + 1) ω | ℱ i] =ᵐ[μ] 0 := by
          intro k hk
          have hik : i ≤ k := by have ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk; omega
          have hce_k : μ[fun ω ↦ W k ω * martingaleDiff g.rep (k + 1) ω | ℱ k] =ᵐ[μ] 0 := by
            have hdfg_int : Integrable (martingaleDiff g.rep (k + 1)) μ :=
              ((g.martingale_rep.integrable (k + 1)).sub (g.martingale_rep.integrable k)).congr
                (.of_forall fun ω ↦ by simp [martingaleDiff_succ])
            have hpull := condExp_mul_of_stronglyMeasurable_left (hW_sm k) (hW_int k) hdfg_int
            filter_upwards [hpull, g.martingale_rep.condExp_martingaleDiff k] with ω h1 h2
            change (μ[W k * martingaleDiff g.rep (k + 1) | ℱ k]) ω = 0
            rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
          exact (condExp_condExp_of_le (ℱ.mono hik) (ℱ.le k)).symm.trans
            ((condExp_congr_ae hce_k).trans (EventuallyEq.of_eq condExp_zero))
        filter_upwards [ae_ball_iff (Finset.countable_toSet _) |>.2 hterm0] with ω hω
        simpa using Finset.sum_eq_zero fun k hk ↦ hω k hk
      filter_upwards [condExp_add (hf_int i) hsum_int (ℱ i), hce_sum] with ω h1 h2
      rw [h1, Pi.add_apply, h2, Pi.zero_apply, add_zero]
      exact congrFun (condExp_of_stronglyMeasurable (ℱ.le i) (hf_sa i) (hf_int i)) ω⟩
    have hf0 : f 0 =ᵐ[μ] 0 := .of_forall fun ω ↦ by simp [f]
    have hdiff_f : ∀ j ω, martingaleDiff f (j + 1) ω =
        if j < N then W j ω * martingaleDiff g.rep (j + 1) ω else 0 := fun j ω ↦ by
      simp only [martingaleDiff_succ, f, Pi.sub_apply]
      split_ifs with hj
      · rw [min_eq_left (Nat.succ_le_of_lt hj), min_eq_left hj.le, Finset.sum_range_succ,
          add_sub_cancel_left]
      · have hN1 : N ≤ j := Nat.le_of_not_lt hj
        rw [min_eq_right (hN1.trans (Nat.le_succ j)), min_eq_right hN1, sub_self]
    let Ψ : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ martingaleCondQuadVarUpTo g.rep ℱ μ j ω
    have hΨ_mono : ∀ j ω, Ψ j ω ≤ Ψ (j + 1) ω := fun j ω ↦
      monotone_martingaleCondQuadVarUpTo g.rep ℱ μ ω (Nat.le_succ j)
    have hf_ce_sq : ∀ j, extCondExp (ℱ j) μ
        (fun ω' ↦ ‖martingaleDiff f (j + 1) ω'‖ₑ ^ 2) =ᵐ[μ] fun ω ↦
        if j < N then ‖W j ω‖ₑ ^ 2 *
          extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω else 0 := by
      intro j
      by_cases hj : j < N
      · have hW2 : Measurable[ℱ j] (fun ω ↦ ‖W j ω‖ₑ ^ 2) :=
          (measurable_eNorm.comp (hW_sm j).measurable).pow_const 2
        have hdg2 : Measurable (fun ω ↦ ‖martingaleDiff g.rep (j + 1) ω‖ₑ ^ 2) :=
          ((((g.stronglyAdapted_rep (j + 1)).mono (ℱ.le (j + 1))).sub
            ((g.stronglyAdapted_rep j).mono (ℱ.le j))).measurable.eNorm).pow_const 2
        have heq_fn : (fun ω' ↦ ‖martingaleDiff f (j + 1) ω'‖ₑ ^ 2) =
            fun ω' ↦ ‖W j ω'‖ₑ ^ 2 * ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2 := by
          ext ω'; simp [hdiff_f j ω', hj, eNorm_mul, mul_pow]
        rw [heq_fn]
        filter_upwards [extCondExp_mul_of_measurable_left (ℱ.le j) hW2 hdg2.aemeasurable]
          with ω hω
        simpa [hj] using hω
      · have heq0 : (fun ω' ↦ ‖martingaleDiff f (j + 1) ω'‖ₑ ^ 2) = 0 := by
          ext ω'; simp [hdiff_f j ω', hj]
        rw [heq0]
        filter_upwards with ω
        simp [hj, extCondExp_zero]
    have hs_f_ae : martingaleCondQuadVar f ℱ μ ≤ᵐ[μ] fun ω ↦ Ψ N ω ^ (p'.toReal - 1) := by
      filter_upwards [hae_fin_g, ae_all_iff.2 hf_ce_sq] with ω hω_fin hce
      have hfin_j : ∀ j, Ψ j ω ≠ ⊤ := fun j ↦
        ((martingaleCondQuadVarUpTo_le_martingaleCondQuadVar _ _ _ _ ω).trans_lt hω_fin).ne
      have hsq_eq : martingaleCondQuadVar f ℱ μ ω ^ (2 : ℝ) ≤
          (Ψ N ω ^ (p'.toReal - 1)) ^ (2 : ℝ) := by
        rw [martingaleCondQuadVar_def, ENNReal.iSup_rpow_of_nonneg (by norm_num)]
        refine iSup_le fun K ↦ ?_
        rw [martingaleCondQuadVarUpTo_sq]
        have hle_sum : ∑ j ∈ Finset.range K, extCondExp (ℱ j) μ
              (fun ω' ↦ ‖martingaleDiff f (j + 1) ω'‖ₑ ^ 2) ω ≤
            ∑ j ∈ Finset.range N, (Ψ (j + 1) ω ^ (2 * p'.toReal - 2) -
              Ψ j ω ^ (2 * p'.toReal - 2)) := by
          have hsub_term : ∀ j ∈ Finset.range N,
              extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff f (j + 1) ω'‖ₑ ^ 2) ω ≤
                Ψ (j + 1) ω ^ (2 * p'.toReal - 2) - Ψ j ω ^ (2 * p'.toReal - 2) := by
            intro j hj
            have hjN : j < N := Finset.mem_range.1 hj
            simp only [martingaleDiff_succ, Pi.sub_apply] at hce ⊢
            simp only [hce j, hjN, ↓reduceIte]
            have hS_eq : extCondExp (ℱ j) μ
                (fun ω' ↦ ‖g.rep (j + 1) ω' - g.rep j ω'‖ₑ ^ 2) ω =
                Ψ (j + 1) ω ^ (2 : ℝ) - Ψ j ω ^ (2 : ℝ) := by
              have h1 := martingaleCondQuadVarUpTo_sq g.rep ℱ μ (j + 1) ω
              have h0 := martingaleCondQuadVarUpTo_sq g.rep ℱ μ j ω
              rw [Finset.sum_range_succ, ← h0] at h1
              have hfin0 : (Ψ j ω) ^ (2 : ℝ) ≠ ⊤ :=
                (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hfin_j j)).ne
              simpa [Ψ] using (ENNReal.add_sub_cancel_left hfin0).symm.trans
                (congrArg (· - Ψ j ω ^ (2 : ℝ)) h1.symm)
            have hW_sq : ‖W j ω‖ₑ ^ 2 ≤ Ψ (j + 1) ω ^ (2 * p'.toReal - 4) := by
              have hbd : ‖W j ω‖ₑ ≤ Ψ (j + 1) ω ^ (p'.toReal - 2) := by
                rw [Real.eNorm_eq_ofReal_abs,
                  abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
                  ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith)]
                exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by linarith)
              calc ‖W j ω‖ₑ ^ 2 = ‖W j ω‖ₑ ^ (2 : ℝ) := (ENNReal.rpow_two _).symm
                _ ≤ (Ψ (j + 1) ω ^ (p'.toReal - 2)) ^ (2 : ℝ) :=
                    ENNReal.rpow_le_rpow hbd (by norm_num)
                _ = Ψ (j + 1) ω ^ (2 * p'.toReal - 4) := by
                    rw [← ENNReal.rpow_mul]; congr 1; ring
            rw [hS_eq]
            exact (mul_le_mul' hW_sq le_rfl).trans
              (ennreal_sq_sub_sq_mul_rpow_le hp2 (hΨ_mono j ω) (hfin_j (j + 1)))
          calc ∑ j ∈ Finset.range K, extCondExp (ℱ j) μ
                (fun ω' ↦ ‖f (j + 1) ω' - f j ω'‖ₑ ^ 2) ω
              ≤ ∑ j ∈ Finset.range (max K N), extCondExp (ℱ j) μ
                  (fun ω' ↦ ‖f (j + 1) ω' - f j ω'‖ₑ ^ 2) ω :=
                  Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left K N))
            _ = ∑ j ∈ Finset.range N, extCondExp (ℱ j) μ
                  (fun ω' ↦ ‖f (j + 1) ω' - f j ω'‖ₑ ^ 2) ω := by
                  rw [← Finset.sum_subset (Finset.range_mono (le_max_right K N))]
                  intro j _ hjN
                  rw [Finset.mem_range] at hjN
                  have hcej := hce j
                  simp only [martingaleDiff_succ, Pi.sub_apply] at hcej
                  simp only [hcej, hjN, ↓reduceIte]
            _ ≤ ∑ j ∈ Finset.range N, (Ψ (j + 1) ω ^ (2 * p'.toReal - 2) -
                  Ψ j ω ^ (2 * p'.toReal - 2)) :=
                  Finset.sum_le_sum fun j hj ↦ by
                    simpa [martingaleDiff_succ, Pi.sub_apply] using hsub_term j hj
        have htele : ∀ M : ℕ, ∑ j ∈ Finset.range M,
            (Ψ (j + 1) ω ^ (2 * p'.toReal - 2) - Ψ j ω ^ (2 * p'.toReal - 2)) =
            Ψ M ω ^ (2 * p'.toReal - 2) := by
          intro M; induction M with
          | zero => simp [Ψ, ENNReal.zero_rpow_of_pos (by linarith : 0 < 2 * p'.toReal - 2)]
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, add_tsub_cancel_of_le
              (ENNReal.rpow_le_rpow (hΨ_mono m ω) (by linarith))]
        refine hle_sum.trans ((htele N).le.trans_eq ?_)
        rw [← ENNReal.rpow_mul]; congr 1; ring
      calc martingaleCondQuadVar f ℱ μ ω
          = (martingaleCondQuadVar f ℱ μ ω ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
              ENNReal.rpow_one]
        _ ≤ ((Ψ N ω ^ (p'.toReal - 1)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsq_eq (by norm_num)
        _ = Ψ N ω ^ (p'.toReal - 1) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
              ENNReal.rpow_one]
    have henorm_f : eMartingaleHardysNorm f ℱ μ p ≤
        (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ) ^ (1 / p.toReal) := by
      rw [eMartingaleHardysNorm_def]
      refine (eLpNorm_mono_eNorm_ae (aestronglyMeasurable_martingaleCondQuadVar f ℱ μ)
        (g := fun ω ↦ Ψ N ω ^ (p'.toReal - 1)) (by
          filter_upwards [hs_f_ae] with ω hω
          simpa [eNorm_eq_self] using hω)).trans ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (((measurable_martingaleCondQuadVarUpTo g.rep ℱ μ N).mono (ℱ.le N) le_rfl).pow_const
          _).aestronglyMeasurable]
      refine ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ?_) (one_div_nonneg.2 hp_pos.le)
      rw [eNorm_eq_self, ← ENNReal.rpow_mul, hq_inv]
    have hf_mem : MemHardyCond f p ℱ μ := ⟨hf_mart, hf0, by
      refine henorm_f.trans_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_pos.le) ?_)
      exact ((lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
        (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar _ _ _ _ ω) hq_pos.le).trans_lt
        hlt_pow_g).ne⟩
    let F : HardyCondSpace p ℱ μ := ofMem hf_mem
    have hF_norm : ‖F‖ ≤ ((∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ) ^ (1 / p.toReal)).toReal := by
      rw [norm_ofMem]
      exact ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_pos.le)
        ((lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
          (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar _ _ _ _ ω) hq_pos.le).trans_lt
          hlt_pow_g).ne).ne henorm_f
    have hpair_ge : (2 / p'.toReal) * (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal ≤
        hardyCondToDual (p := p) (p' := p') ℱ μ g F := by
      rw [hardyCondToDual_apply]
      have hterm_eq : ∀ j : ℕ, ∫ ω, martingaleDiff F.rep (j + 1) ω *
            martingaleDiff g.rep (j + 1) ω ∂μ =
          if j < N then (∫⁻ ω, Φ j ω ^ (p'.toReal - 2) *
            extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω ∂μ).toReal
          else 0 := by
        intro j
        have hae_d : martingaleDiff F.rep (j + 1) =ᵐ[μ] martingaleDiff f (j + 1) := by
          filter_upwards [F.coeFn_rep (j + 1), F.coeFn_rep j, coeFn_ofMem hf_mem (j + 1),
            coeFn_ofMem hf_mem j] with ω h1 h2 h3 h4
          simp only [martingaleDiff_succ, Pi.sub_apply] at *; linarith
        have hint_fg : Integrable (fun ω ↦ martingaleDiff F.rep (j + 1) ω *
            martingaleDiff g.rep (j + 1) ω) μ :=
          (hardyCondPairing_abs_tsum_le F g).1 j
        rw [integral_congr_ae (hae_d.mono fun ω hω ↦ congrArg (· * _) hω)]
        by_cases hj : j < N
        · simp only [hj, ↓reduceIte]
          have hnn : ∀ ω, 0 ≤ martingaleDiff f (j + 1) ω * martingaleDiff g.rep (j + 1) ω :=
            fun ω ↦ by
            simp only [hdiff_f j ω, hj, ↓reduceIte, mul_assoc]
            exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (mul_self_nonneg _)
          have heq_of := ofReal_integral_eq_lintegral_ofReal
            (hint_fg.congr (hae_d.mono fun ω hω ↦ congrArg (· * _) hω)) (.of_forall hnn)
          have hl_eq : ∫⁻ ω, ENNReal.ofReal
                (martingaleDiff f (j + 1) ω * martingaleDiff g.rep (j + 1) ω) ∂μ =
              ∫⁻ ω, Φ j ω ^ (p'.toReal - 2) *
                extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω ∂μ := by
            have hlin1 : ∫⁻ ω, ENNReal.ofReal
                  (martingaleDiff f (j + 1) ω * martingaleDiff g.rep (j + 1) ω) ∂μ =
                ∫⁻ ω, ‖W j ω‖ₑ * ‖martingaleDiff g.rep (j + 1) ω‖ₑ ^ 2 ∂μ := by
              refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
              simp only [hdiff_f j ω, hj, ↓reduceIte, mul_assoc, ← sq]
              dsimp only [W]
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
                Real.eNorm_eq_ofReal_abs ((Φ j ω).toReal ^ (p'.toReal - 2)),
                abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
                Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
            have hdg2 : Measurable (fun ω ↦ ‖martingaleDiff g.rep (j + 1) ω‖ₑ ^ 2) :=
              ((((g.stronglyAdapted_rep (j + 1)).mono (ℱ.le (j + 1))).sub
                ((g.stronglyAdapted_rep j).mono (ℱ.le j))).measurable.eNorm).pow_const 2
            have hW_e : Measurable[ℱ j] (fun ω ↦ ‖W j ω‖ₑ) :=
              measurable_eNorm.comp (hW_sm j).measurable
            have hW_dg : Measurable fun ω ↦
                ‖W j ω‖ₑ * ‖martingaleDiff g.rep (j + 1) ω‖ₑ ^ 2 :=
              Measurable.mul (hW_e.mono (ℱ.le j) le_rfl) hdg2
            rw [hlin1, ← lintegral_extCondExp (ℱ.le j) hW_dg.aemeasurable]
            refine lintegral_congr_ae ?_
            filter_upwards [extCondExp_mul_of_measurable_left (μ := μ) (ℱ.le j) hW_e
                hdg2.aemeasurable, hae_fin_g] with ω hpull hfin
            rw [hpull]
            have hΦfin : Φ j ω ≠ ⊤ :=
              ((martingaleCondQuadVarUpTo_le_martingaleCondQuadVar _ _ _ _ ω).trans_lt hfin).ne
            have hWeq : ‖W j ω‖ₑ = Φ j ω ^ (p'.toReal - 2) := by
              rw [Real.eNorm_eq_ofReal_abs,
                abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
                ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
                ENNReal.ofReal_toReal hΦfin]
            rw [hWeq]
          rw [← ENNReal.toReal_ofReal (integral_nonneg hnn), heq_of, hl_eq]
        · simp only [hj, ↓reduceIte]
          exact integral_eq_zero_of_ae (.of_forall fun ω ↦ by
            change martingaleDiff f (j + 1) ω * martingaleDiff g.rep (j + 1) ω = 0
            simp [hdiff_f j ω, hj])
      have htsum_eq : (∑' j : ℕ, ∫ ω, martingaleDiff F.rep (j + 1) ω *
            martingaleDiff g.rep (j + 1) ω ∂μ) =
          ∑ j ∈ Finset.range N, (∫⁻ ω, Φ j ω ^ (p'.toReal - 2) *
            extCondExp (ℱ j) μ
              (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω ∂μ).toReal := by
        rw [tsum_eq_sum (s := Finset.range N) fun j hj ↦ by
          have hj' : ¬ j < N := fun h ↦ hj (Finset.mem_range.2 h)
          rw [hterm_eq j]; simp only [hj', ↓reduceIte]]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [hterm_eq j]; simp only [Finset.mem_range.1 hj, ↓reduceIte]
      rw [htsum_eq]
      have hsum_ge : ∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ ≤
          ENNReal.ofReal (p'.toReal / 2) * ∑ j ∈ Finset.range N,
            ∫⁻ ω, Φ j ω ^ (p'.toReal - 2) *
              extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω ∂μ := by
        have hsum_li := lintegral_finsetSum' (Finset.range N) (μ := μ)
          (f := fun j ω ↦ Φ j ω ^ (p'.toReal - 2) *
            extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω)
          (fun j _ ↦ (Measurable.mul ((hΦ_meas j).mono (ℱ.le j) le_rfl |>.pow_const _)
            ((measurable_extCondExp (ℱ j) μ _).mono (ℱ.le j) le_rfl)).aemeasurable)
        have hsum_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.range N, Φ j ω ^ (p'.toReal - 2) *
            extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω) :=
          Finset.measurable_sum _ fun j _ ↦
            Measurable.mul ((hΦ_meas j).mono (ℱ.le j) le_rfl |>.pow_const _)
              ((measurable_extCondExp (ℱ j) μ _).mono (ℱ.le j) le_rfl)
        rw [← hsum_li, ← lintegral_const_mul _ hsum_meas]
        refine lintegral_mono_ae (hae_fin_g.mono fun ω hfin ↦ ?_)
        have hfin_j : ∀ j, Ψ j ω ≠ ⊤ := fun j ↦
          ((martingaleCondQuadVarUpTo_le_martingaleCondQuadVar _ _ _ _ ω).trans_lt hfin).ne
        have htele_q : Ψ N ω ^ p'.toReal = ∑ j ∈ Finset.range N,
            (Ψ (j + 1) ω ^ p'.toReal - Ψ j ω ^ p'.toReal) := by
          clear * - hΨ_mono hq_pos
          induction N with
          | zero => simp [Ψ, ENNReal.zero_rpow_of_pos hq_pos]
          | succ m ihm =>
            rw [Finset.sum_range_succ, ← ihm, add_tsub_cancel_of_le
              (ENNReal.rpow_le_rpow (hΨ_mono m ω) hq_pos.le)]
        rw [htele_q, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hS_eq : extCondExp (ℱ j) μ
            (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω =
            Ψ (j + 1) ω ^ (2 : ℝ) - Ψ j ω ^ (2 : ℝ) := by
          have h1 := martingaleCondQuadVarUpTo_sq g.rep ℱ μ (j + 1) ω
          have h0 := martingaleCondQuadVarUpTo_sq g.rep ℱ μ j ω
          rw [Finset.sum_range_succ, ← h0] at h1
          have hfin0 : Ψ j ω ^ (2 : ℝ) ≠ ⊤ :=
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hfin_j j)).ne
          simpa [Ψ, martingaleDiff_succ, Pi.sub_apply] using
            (ENNReal.add_sub_cancel_left hfin0).symm.trans (congrArg (· - Ψ j ω ^ (2 : ℝ)) h1.symm)
        have hbd_step := ennreal_rpow_sub_rpow_le_mul_of_one_le (r := p'.toReal / 2)
          (by linarith) (ENNReal.rpow_le_rpow (hΨ_mono j ω) (by norm_num : (0 : ℝ) ≤ 2))
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hfin_j (j + 1))).ne
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (2 : ℝ) * (p'.toReal / 2) = p'.toReal by ring, ← ENNReal.rpow_mul,
          show (2 : ℝ) * (p'.toReal / 2 - 1) = p'.toReal - 2 by ring, ← hS_eq] at hbd_step
        simpa [Φ, Ψ, mul_assoc] using hbd_step
      have hfin_rhs : ∑ j ∈ Finset.range N, ∫⁻ ω, Φ j ω ^ (p'.toReal - 2) *
            extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω ∂μ ≠
          ⊤ := by
        refine (ENNReal.sum_lt_top.2 fun j _ ↦ ?_).ne
        have hlin_bd : ∫⁻ ω, Φ j ω ^ (p'.toReal - 2) *
              extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω ∂μ ≤
            ∫⁻ ω, martingaleCondQuadVar g.rep ℱ μ ω ^ p'.toReal ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          have hS_bd : extCondExp (ℱ j) μ
              (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω ≤ Φ j ω ^ (2 : ℝ) := by
            dsimp only [Φ]
            rw [martingaleCondQuadVarUpTo_sq]
            simp only [martingaleDiff_succ, Pi.sub_apply]
            exact Finset.single_le_sum
              (f := fun k ↦
                extCondExp (ℱ k) μ (fun ω' ↦ ‖g.rep (k + 1) ω' - g.rep k ω'‖ₑ ^ 2) ω)
              (fun _ _ ↦ zero_le) (Finset.mem_range.2 (Nat.lt_succ_self j))
          calc Φ j ω ^ (p'.toReal - 2) *
                extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω
              ≤ Φ j ω ^ (p'.toReal - 2) * Φ j ω ^ (2 : ℝ) := mul_le_mul' le_rfl hS_bd
            _ = Φ j ω ^ p'.toReal := by
                rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
                congr 1; ring
            _ ≤ martingaleCondQuadVar g.rep ℱ μ ω ^ p'.toReal :=
                ENNReal.rpow_le_rpow (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar _ _ _ _ ω)
                  hq_pos.le
        exact hlin_bd.trans_lt hlt_pow_g
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_rhs) hsum_ge
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_sum (fun j _ ↦ ?_)] at hto
      · have h2p : 0 < 2 / p'.toReal := div_pos two_pos hq_pos
        calc (2 / p'.toReal) * (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal
            ≤ (2 / p'.toReal) * ((p'.toReal / 2) * ∑ j ∈ Finset.range N, (∫⁻ ω,
                Φ j ω ^ (p'.toReal - 2) * extCondExp (ℱ j) μ
                  (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω ∂μ).toReal) :=
                mul_le_mul_of_nonneg_left hto h2p.le
          _ = ∑ j ∈ Finset.range N, (∫⁻ ω, Φ j ω ^ (p'.toReal - 2) * extCondExp (ℱ j) μ
                (fun ω' ↦ ‖martingaleDiff g.rep (j + 1) ω'‖ₑ ^ 2) ω ∂μ).toReal := by
                field_simp
      · exact (lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ zero_le) ‹_›)
          (lt_top_iff_ne_top.2 hfin_rhs)).ne
    have hI_nonneg : 0 ≤ (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hI_nonneg with h0 | hpos
    · have heN0 : eLpNorm (martingaleCondQuadVarUpTo g.rep ℱ μ N) p' μ = 0 := by
        have hI0 : ∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ = 0 := by
          have hfin_I : ∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ ≠ ⊤ :=
            ((lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
              (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar _ _ _ _ ω) hq_pos.le).trans_lt
              hlt_pow_g).ne
          exact (ENNReal.toReal_eq_zero_iff _).1 h0.symm |>.resolve_right hfin_I
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top
          ((measurable_martingaleCondQuadVarUpTo _ ℱ μ N).mono (ℱ.le N)
            le_rfl).aestronglyMeasurable]
        simp only [eNorm_eq_self]
        change (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ) ^ (1 / p'.toReal) = 0
        rw [hI0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hq_pos)]
      rw [heN0]; simp [norm_nonneg]
    · have hF_le : ‖F‖ ≤ (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal ^ (1 / p.toReal) := by
        refine hF_norm.trans_eq ?_
        rw [ENNReal.toReal_rpow]
      have hdual := (le_abs_self _).trans
        ((hardyCondToDual (p := p) (p' := p') ℱ μ g).le_opNorm F)
      have hstep := hpair_ge.trans (hdual.trans (mul_le_mul_of_nonneg_left hF_le (norm_nonneg _)))
      have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hpos (1 / p.toReal))).2
        (hstep.trans_eq (by rw [mul_comm]))
      have hpow_div : (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal /
          (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal ^ (1 / p.toReal) =
          (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal ^ (1 / p'.toReal) := by
        have h1 : (1 : ℝ) - 1 / p.toReal = 1 / p'.toReal := by
          have hconj := hpq.inv_add_inv_eq_one
          simpa [one_div] using (eq_sub_of_add_eq' hconj).symm
        conv_lhs => lhs; rw [← Real.rpow_one (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal]
        rw [← Real.rpow_sub hpos, h1]
      have heN_eq : (eLpNorm (martingaleCondQuadVarUpTo g.rep ℱ μ N) p' μ).toReal =
          (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal ^ (1 / p'.toReal) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top
          ((measurable_martingaleCondQuadVarUpTo _ ℱ μ N).mono (ℱ.le N)
            le_rfl).aestronglyMeasurable, ENNReal.toReal_rpow]
        simp only [eNorm_eq_self]; rfl
      rw [heN_eq]
      calc (2 / p'.toReal) * (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal ^ (1 / p'.toReal)
          = (2 / p'.toReal) * ((∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal /
              (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal ^ (1 / p.toReal)) := by rw [hpow_div]
        _ = (2 / p'.toReal) * (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal /
              (∫⁻ ω, Ψ N ω ^ p'.toReal ∂μ).toReal ^ (1 / p.toReal) := by ring
        _ ≤ ‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖ := hdiv
  have hsup_eq : martingaleCondQuadVar g.rep ℱ μ =
      fun ω ↦ ⨆ N : ℕ, martingaleCondQuadVarUpTo g.rep ℱ μ N ω :=
    funext fun ω ↦ martingaleCondQuadVar_def _ ℱ μ ω
  have heq_sup : eLpNorm (martingaleCondQuadVar g.rep ℱ μ) p' μ =
      ⨆ N : ℕ, eLpNorm (martingaleCondQuadVarUpTo g.rep ℱ μ N) p' μ := by
    rw [hsup_eq, eLpNorm_iSup_eq (fun N ↦ (measurable_martingaleCondQuadVarUpTo _ ℱ μ N).mono
        (ℱ.le N) le_rfl) (monotone_martingaleCondQuadVarUpTo _ ℱ μ) hp'0 hp'_top]
  rw [norm_def, ← g.eMartingaleHardysNorm_rep, eMartingaleHardysNorm_def, heq_sup]
  have hbdd : BddAbove (Set.range fun N : ℕ ↦
      eLpNorm (martingaleCondQuadVarUpTo g.rep ℱ μ N) p' μ) :=
    ⟨eMartingaleHardysNorm g.rep ℱ μ p', Set.forall_mem_range.2 fun N ↦
      eLpNorm_mono_eNorm (((measurable_martingaleCondQuadVarUpTo _ ℱ μ N).mono
        (ℱ.le N) le_rfl).aestronglyMeasurable) fun ω ↦ by
        rw [eNorm_eq_self, eNorm_eq_self]
        exact martingaleCondQuadVarUpTo_le_martingaleCondQuadVar _ _ _ _ ω⟩
  have hne_top : (⨆ N : ℕ, eLpNorm (martingaleCondQuadVarUpTo g.rep ℱ μ N) p' μ) ≠ ⊤ := by
    rw [← heq_sup, ← eMartingaleHardysNorm_def, g.eMartingaleHardysNorm_rep]
    exact g.eMartingaleHardysNorm_lt_top'.ne
  have hmono_n : Monotone (fun N ↦ eLpNorm (martingaleCondQuadVarUpTo g.rep ℱ μ N) p' μ) :=
    fun _ _ hmn ↦ eLpNorm_mono_eNorm (((measurable_martingaleCondQuadVarUpTo _ ℱ μ _).mono
      (ℱ.le _) le_rfl).aestronglyMeasurable) fun ω ↦ by
      rw [eNorm_eq_self, eNorm_eq_self]; exact monotone_martingaleCondQuadVarUpTo _ ℱ μ ω hmn
  have hlim_n : Tendsto (fun N ↦ (eLpNorm (martingaleCondQuadVarUpTo g.rep ℱ μ N) p' μ).toReal)
      atTop (𝓝 (⨆ N : ℕ, eLpNorm (martingaleCondQuadVarUpTo g.rep ℱ μ N) p' μ).toReal) :=
    (ENNReal.tendsto_toReal hne_top).comp (tendsto_atTop_ciSup hmono_n hbdd)
  exact le_of_tendsto (tendsto_const_nhds.mul hlim_n)
    (eventually_atTop.2 ⟨1, fun N hN ↦ hsup_bd N hN⟩)

/-- Point separation of `HardyCondSpace p ℱ μ` by `hardyCondToDual ℱ μ`. -/
theorem hardyCond_point_separating {p p' : ℝ≥0∞} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (f : HardyCondSpace p ℱ μ)
    (hzero : ∀ g : HardyCondSpace p' ℱ μ,
      hardyCondToDual (p := p) (p' := p') ℱ μ g f = 0) : f = 0 := by
  have hdiff_zero : ∀ k : ℕ, martingaleDiff f.rep (k + 1) =ᵐ[μ] 0 := by
    intro k
    let v : Ω → ℝ := fun ω ↦ realSign' (martingaleDiff f.rep (k + 1) ω)
    have hv_sm : StronglyMeasurable v :=
      measurable_realSign'.stronglyMeasurable.comp_measurable
        (((f.stronglyAdapted_rep (k + 1)).mono (ℱ.le (k + 1))).sub
          ((f.stronglyAdapted_rep k).mono (ℱ.le k))).measurable
    have hv_bd : ∀ ω, |v ω| ≤ 1 := fun ω ↦ abs_realSign'_le_one _
    have hv_int : Integrable v μ := Integrable.of_bound hv_sm.aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs, hv_bd ω])
    let gk : Ω → ℝ := fun ω ↦ μ[v | ℱ (k + 1)] ω - μ[v | ℱ k] ω
    have hgk_bd : ∀ᵐ ω ∂μ, |gk ω| ≤ 2 := by
      filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ (k + 1)) (.of_forall hv_bd),
        ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ k) (.of_forall hv_bd)] with ω h1 h2
      exact (abs_sub _ _).trans (by linarith)
    let g : ℕ → Ω → ℝ := fun n ω ↦ if n ≤ k then 0 else gk ω
    have hg_sa : StronglyAdapted ℱ g := fun n ↦ by
      dsimp only [g]; split_ifs with hn
      · exact stronglyMeasurable_zero
      · have hkn : k + 1 ≤ n := Nat.lt_of_not_le hn
        exact (stronglyMeasurable_condExp.mono (ℱ.mono hkn)).sub
          (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_of_lt hkn)))
    have hgk_int : Integrable gk μ :=
      (integrable_condExp (μ := μ) (m := ℱ (k + 1)) (f := v)).sub
        (integrable_condExp (μ := μ) (m := ℱ k) (f := v))
    have hgk_ce : μ[gk | ℱ k] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (integrable_condExp (μ := μ) (m := ℱ (k + 1)) (f := v))
        (integrable_condExp (μ := μ) (m := ℱ k) (f := v)) (ℱ k)
      have htow : μ[μ[v | ℱ (k + 1)] | ℱ k] =ᵐ[μ] μ[v | ℱ k] :=
        condExp_condExp_of_le (ℱ.mono (Nat.le_succ k)) (ℱ.le (k + 1))
      have hfix : μ[μ[v | ℱ k] | ℱ k] = μ[v | ℱ k] :=
        condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp
          (integrable_condExp (μ := μ) (m := ℱ k) (f := v))
      filter_upwards [hsub, htow] with ω h1 h2
      change (μ[μ[v | ℱ (k + 1)] - μ[v | ℱ k] | ℱ k]) ω = 0
      rw [h1, Pi.sub_apply, h2, hfix, sub_self]
    have hg_mart : Martingale g ℱ μ := ⟨hg_sa, fun i j hij ↦ by
      dsimp only [g]
      by_cases hj : j ≤ k
      · have hi : i ≤ k := hij.trans hj
        simp [hi, hj]
      · by_cases hi : i ≤ k
        · simp only [hi, hj, ↓reduceIte]
          exact (condExp_condExp_of_le (ℱ.mono hi) (ℱ.le k)).symm.trans
            ((condExp_congr_ae hgk_ce).trans (EventuallyEq.of_eq condExp_zero))
        · simp only [hi, hj, ↓reduceIte]
          exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le i)
            ((stronglyMeasurable_condExp.mono (ℱ.mono (Nat.lt_of_not_le hi))).sub
              (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_of_lt (Nat.lt_of_not_le hi)))))
            hgk_int)⟩
    have hg_diff : ∀ j ω, martingaleDiff g (j + 1) ω = if j = k then gk ω else 0 := fun j ω ↦ by
      simp only [martingaleDiff_succ, g, Pi.sub_apply]
      by_cases hj : j = k
      · subst hj; simp
      · rcases lt_or_gt_of_ne hj with hlt | hgt
        · have h1 : j + 1 ≤ k := Nat.succ_le_of_lt hlt
          simp [h1, hlt.le, hj]
        · have h1 : ¬ j + 1 ≤ k := not_le_of_gt (hgt.trans (Nat.lt_succ_self j))
          simp [h1, not_le_of_gt hgt, hj]
    have hg_s_bd : martingaleCondQuadVar g ℱ μ ≤ᵐ[μ] fun _ ↦ (2 : ℝ≥0∞) := by
      have hce_j : ∀ j, extCondExp (ℱ j) μ (fun ω' ↦ ‖martingaleDiff g (j + 1) ω'‖ₑ ^ 2)
          ≤ᵐ[μ] fun _ ↦ if j = k then (4 : ℝ≥0∞) else 0 := fun j ↦ by
        by_cases hj : j = k
        · subst hj
          have h4 : (fun ω' ↦ ‖martingaleDiff g (j + 1) ω'‖ₑ ^ 2) ≤ᵐ[μ] fun _ ↦ (4 : ℝ≥0∞) :=
            hgk_bd.mono fun ω hω ↦ by
              simp only [hg_diff j ω, ↓reduceIte, Real.eNorm_eq_ofReal_abs]
              calc ENNReal.ofReal |gk ω| ^ 2 ≤ ENNReal.ofReal 2 ^ 2 :=
                    pow_le_pow_left' (ENNReal.ofReal_le_ofReal hω) 2
                _ = 4 := by norm_num
          exact (extCondExp_mono_ae (ℱ j)
            ((((hg_sa (j + 1)).mono (ℱ.le (j + 1))).sub
              ((hg_sa j).mono (ℱ.le j))).eNorm.pow_const 2).aemeasurable
            aemeasurable_const h4).trans (by
              filter_upwards [extCondExp_ofReal_ae_eq (ℱ.le j) (.of_forall fun _ ↦ by norm_num)
                (integrable_const (4 : ℝ))] with ω hω
              simpa [condExp_const (ℱ.le j), ENNReal.ofReal_ofNat] using hω.le)
        · filter_upwards with ω
          have heq0 : (fun ω' ↦ ‖martingaleDiff g (j + 1) ω'‖ₑ ^ 2) = 0 := by
            ext ω'; simp [hg_diff j ω', hj]
          rw [heq0, extCondExp_zero]
          simp [hj]
      filter_upwards [ae_all_iff.2 hce_j] with ω hω
      rw [martingaleCondQuadVar_def]
      refine iSup_le fun N ↦ ?_
      rw [martingaleCondQuadVarUpTo_def]
      have hsum4 : ∑ j ∈ Finset.range N, extCondExp (ℱ j) μ
            (fun ω' ↦ ‖g (j + 1) ω' - g j ω'‖ₑ ^ 2) ω ≤ 4 := by
        calc ∑ j ∈ Finset.range N, extCondExp (ℱ j) μ
              (fun ω' ↦ ‖g (j + 1) ω' - g j ω'‖ₑ ^ 2) ω
            ≤ ∑ j ∈ Finset.range N, (if j = k then (4 : ℝ≥0∞) else 0) :=
                Finset.sum_le_sum fun j _ ↦ by simpa [martingaleDiff_succ] using hω j
          _ ≤ 4 := by
                rw [Finset.sum_ite_eq']
                split_ifs <;> norm_num
      exact (ENNReal.rpow_le_rpow hsum4 (by norm_num)).trans_eq (by
        rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul,
          mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one])
    have hg_mem : MemHardyCond g p' ℱ μ := ⟨hg_mart, .of_forall fun ω ↦ by simp [g], by
      rw [eMartingaleHardysNorm_def]
      refine (eLpNorm_mono_eNorm_ae (g := fun _ ↦ (2 : ℝ≥0∞))
        (aestronglyMeasurable_martingaleCondQuadVar g ℱ μ)
        (hg_s_bd.mono fun ω hω ↦ by simpa [eNorm_eq_self] using hω)).trans_lt ?_
      by_cases hμ0 : μ = 0
      · simp [hμ0]
      · rw [eLpNorm_const _ (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne' hμ0]
        exact ENNReal.mul_lt_top (by simp)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ))⟩
    let G : HardyCondSpace p' ℱ μ := ofMem hg_mem
    have hG_f := hzero G
    rw [hardyCondToDual_apply] at hG_f
    have hterm_eq : ∀ j : ℕ, ∫ ω, martingaleDiff f.rep (j + 1) ω *
          martingaleDiff G.rep (j + 1) ω ∂μ =
        if j = k then ∫ ω, |martingaleDiff f.rep (k + 1) ω| ∂μ else 0 := by
      intro j
      have hae_g : martingaleDiff G.rep (j + 1) =ᵐ[μ] martingaleDiff g (j + 1) := by
        filter_upwards [G.coeFn_rep (j + 1), G.coeFn_rep j, coeFn_ofMem hg_mem (j + 1),
          coeFn_ofMem hg_mem j] with ω h1 h2 h3 h4
        simp only [martingaleDiff_succ, Pi.sub_apply] at *; linarith
      have hae_fg : (fun ω ↦ martingaleDiff f.rep (j + 1) ω * martingaleDiff G.rep (j + 1) ω) =ᵐ[μ]
          fun ω ↦ martingaleDiff f.rep (j + 1) ω * martingaleDiff g (j + 1) ω :=
        hae_g.mono fun ω hω ↦ congrArg _ hω
      rw [integral_congr_ae hae_fg]
      by_cases hj : j = k
      · subst hj; simp only [↓reduceIte]
        have hdf_int : Integrable (martingaleDiff f.rep (j + 1)) μ :=
          ((f.martingale_rep.integrable (j + 1)).sub (f.martingale_rep.integrable j)).congr
            (.of_forall fun ω ↦ by simp [martingaleDiff_succ])
        have hce_v : ∫ ω, martingaleDiff f.rep (j + 1) ω * gk ω ∂μ =
            ∫ ω, martingaleDiff f.rep (j + 1) ω * v ω ∂μ := by
          have hint_fv : Integrable (fun ω ↦ martingaleDiff f.rep (j + 1) ω * v ω) μ :=
            (hdf_int.bdd_mul hv_sm.aestronglyMeasurable
              (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hv_bd ω)).congr
              (.of_forall fun ω ↦ mul_comm _ _)
          have hint_a : Integrable (fun ω ↦ martingaleDiff f.rep (j + 1) ω *
              μ[v | ℱ (j + 1)] ω) μ :=
            (hdf_int.bdd_mul
              ((stronglyMeasurable_condExp (m := ℱ (j + 1))).mono
                (ℱ.le (j + 1))).aestronglyMeasurable
              ((ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ (j + 1)) (.of_forall hv_bd)).mono
                fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)).congr
              (.of_forall fun ω ↦ mul_comm _ _)
          have hint_b : Integrable (fun ω ↦ martingaleDiff f.rep (j + 1) ω * μ[v | ℱ j] ω) μ :=
            (hdf_int.bdd_mul
              ((stronglyMeasurable_condExp (m := ℱ j)).mono (ℱ.le j)).aestronglyMeasurable
              ((ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ j) (.of_forall hv_bd)).mono
                fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)).congr
              (.of_forall fun ω ↦ mul_comm _ _)
          have hce_zero : ∫ ω, martingaleDiff f.rep (j + 1) ω * μ[v | ℱ j] ω ∂μ = 0 := by
            have hce_pull := condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
              hint_b hdf_int
            rw [← integral_condExp (ℱ.le j)]
            exact integral_eq_zero_of_ae (by
              filter_upwards [hce_pull, f.martingale_rep.condExp_martingaleDiff j] with
                ω h1 h2
              change (μ[martingaleDiff f.rep (j + 1) * μ[v | ℱ j] | ℱ j]) ω = 0
              rw [h1, Pi.mul_apply, h2, Pi.zero_apply, zero_mul])
          have hce_one : ∫ ω, martingaleDiff f.rep (j + 1) ω * μ[v | ℱ (j + 1)] ω ∂μ =
              ∫ ω, martingaleDiff f.rep (j + 1) ω * v ω ∂μ := by
            have hsm_df : StronglyMeasurable[ℱ (j + 1)] (martingaleDiff f.rep (j + 1)) :=
              (f.stronglyAdapted_rep (j + 1)).sub ((f.stronglyAdapted_rep j).mono
                (ℱ.mono (Nat.le_succ j)))
            rw [← integral_condExp (ℱ.le (j + 1)),
              ← integral_condExp (m := ℱ (j + 1))
                (f := fun ω ↦ martingaleDiff f.rep (j + 1) ω * v ω) (ℱ.le (j + 1))]
            refine integral_congr_ae ?_
            filter_upwards [condExp_mul_of_stronglyMeasurable_left hsm_df hint_a
                (integrable_condExp (μ := μ) (m := ℱ (j + 1)) (f := v)),
              condExp_mul_of_stronglyMeasurable_left hsm_df hint_fv hv_int] with ω h1 h2
            change (μ[martingaleDiff f.rep (j + 1) * μ[v | ℱ (j + 1)] | ℱ (j + 1)]) ω =
              (μ[martingaleDiff f.rep (j + 1) * v | ℱ (j + 1)]) ω
            rw [h1, h2]
            simp [condExp_of_stronglyMeasurable (ℱ.le (j + 1)) stronglyMeasurable_condExp
              (integrable_condExp (μ := μ) (m := ℱ (j + 1)) (f := v))]
          have hsplit : ∀ ω, martingaleDiff f.rep (j + 1) ω * gk ω =
              martingaleDiff f.rep (j + 1) ω * μ[v | ℱ (j + 1)] ω -
              martingaleDiff f.rep (j + 1) ω * μ[v | ℱ j] ω := fun ω ↦ by
            simp [gk, mul_sub]
          simp_rw [hsplit]
          rw [integral_sub hint_a hint_b, hce_one, hce_zero, sub_zero]
        have heq_f : (fun ω ↦ martingaleDiff f.rep (j + 1) ω * gk ω) =ᵐ[μ]
            fun ω ↦ martingaleDiff f.rep (j + 1) ω * martingaleDiff g (j + 1) ω :=
          .of_forall fun ω ↦ by simp [hg_diff j ω]
        rw [← integral_congr_ae heq_f, hce_v]
        exact integral_congr_ae (.of_forall fun ω ↦ mul_realSign' _)
      · simp only [hj, ↓reduceIte]
        exact integral_eq_zero_of_ae (.of_forall fun ω ↦ by simp [hg_diff j ω, hj])
    simp_rw [hterm_eq, tsum_ite_eq] at hG_f
    have hdf_int : Integrable (martingaleDiff f.rep (k + 1)) μ :=
      ((f.martingale_rep.integrable (k + 1)).sub (f.martingale_rep.integrable k)).congr
        (.of_forall fun ω ↦ by simp [martingaleDiff_succ])
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hdf_int.abs).1
      hG_f).mono fun ω hω ↦ abs_eq_zero.1 hω
  ext k
  have hrep_zero : f.rep k =ᵐ[μ] 0 := by
    induction k with
    | zero => exact f.rep_zero_ae
    | succ j ih =>
      filter_upwards [ih, hdiff_zero j] with ω h1 h2
      dsimp only [Pi.zero_apply] at h1
      simp only [martingaleDiff_succ, Pi.sub_apply, Pi.zero_apply] at h2
      dsimp only [Pi.zero_apply]; linarith
  filter_upwards [f.coeFn_rep k, hrep_zero, coeFn_zero (p := p) (ℱ := ℱ) (μ := μ) k] with
    ω h1 h2 h3
  rw [← h1, h2, h3]

private theorem surjective_hardyCondToDual_of_norm_ge {p p' : ℝ≥0∞} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {c : ℝ} (hc : 0 < c)
    (hnorm : ∀ g : HardyCondSpace p' ℱ μ,
      c * ‖g‖ ≤ ‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖) :
    Function.Surjective (hardyCondToDual (p := p) (p' := p') ℱ μ) := by
  have hp'1 : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp_top.lt_top
  have hp'_top : p' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp1).ne
  let _ : CompleteSpace (HardyCondSpace p' ℱ μ) := completeSpace hp'_top
  let T := hardyCondToDual (p := p) (p' := p') ℱ μ
  let S : Submodule ℝ (StrongDual ℝ (HardyCondSpace p ℱ μ)) := LinearMap.range T.toLinearMap
  have hS_closed : IsClosed (S : Set (StrongDual ℝ (HardyCondSpace p ℱ μ))) := by
    rw [isClosed_iff_clusterPt]
    intro Λ hΛ
    have hΛ_cl : Λ ∈ closure (S : Set (StrongDual ℝ (HardyCondSpace p ℱ μ))) :=
      mem_closure_iff_clusterPt.2 hΛ
    rw [Metric.mem_closure_iff] at hΛ_cl
    choose y hy_S hy_dist using fun n : ℕ ↦ hΛ_cl (1 / (n + 1 : ℝ)) (by positivity)
    choose g hg using fun n : ℕ ↦ hy_S n
    have hg' : ∀ n, T (g n) = y n := hg
    have hg_cauchy : CauchySeq g := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos (div_pos hε (by norm_num : (0 : ℝ) < 2)) hc)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdiff_n : c * ‖g m - g n‖ ≤ ‖T (g m) - T (g n)‖ := by
        rw [← map_sub]; exact hnorm _
      have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have htri : ‖T (g m) - T (g n)‖ < c * ε := by
        calc ‖T (g m) - T (g n)‖ = dist (T (g m)) (T (g n)) := (dist_eq_norm _ _).symm
          _ ≤ dist (T (g m)) Λ + dist Λ (T (g n)) := dist_triangle _ _ _
          _ = dist Λ (T (g m)) + dist Λ (T (g n)) := by rw [dist_comm (T (g m)) Λ]
          _ < 1 / (m + 1 : ℝ) + 1 / (n + 1 : ℝ) := by
              rw [hg' m, hg' n]; exact add_lt_add (hy_dist m) (hy_dist n)
          _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_le_add hm1 hn1
          _ < ε / 2 * c + ε / 2 * c := add_lt_add hN hN
          _ = c * ε := by ring
      rw [dist_eq_norm]
      exact (mul_lt_mul_iff_right₀ hc).1 (hdiff_n.trans_lt htri)
    obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hg_cauchy
    have hT_lim : Tendsto (fun n ↦ T (g n)) atTop (𝓝 (T g₀)) :=
      T.continuous.continuousAt.tendsto.comp hg₀
    have hT_lim2 : Tendsto (fun n ↦ T (g n)) atTop (𝓝 Λ) :=
      Metric.tendsto_atTop.2 fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_comm, hg' n]
        exact (hy_dist n).trans ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN)
    exact ⟨g₀, tendsto_nhds_unique hT_lim hT_lim2⟩
  intro Λ
  have hmem_cl : Λ ∈ S.topologicalClosure := by
    rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
    intro Ψ hΨ
    obtain ⟨f, rfl⟩ := HardyCondSpace.surjective_inclusionInDoubleDual hp1 hp_top Ψ
    have hf0 : f = 0 := hardyCond_point_separating f fun g ↦ hΨ (T g) ⟨g, rfl⟩
    simp [hf0]
  rwa [hS_closed.submodule_topologicalClosure_eq] at hmem_cl

/-- Two-sided lower norm bound for `hardyCondToDual ℱ μ` across all `1 < p < ∞`:
`(2 / max p.toReal p'.toReal) * ‖g‖ ≤ ‖hardyCondToDual ℱ μ g‖`. -/
theorem norm_hardyCondToDual_ge {p p' : ℝ≥0∞} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (g : HardyCondSpace p' ℱ μ) :
    (2 / max p.toReal p'.toReal) * ‖g‖ ≤ ‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖ := by
  have hp'1 : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp_top.lt_top
  have hp'_top : p' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp1).ne
  have hpq : p.toReal.HolderConjugate p'.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hp'_top
  have hp_pos : 0 < p.toReal := by
    simpa using ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hp'_pos : 0 < p'.toReal := by
    simpa using ENNReal.toReal_pos (zero_lt_one.trans hp'1).ne' hp'_top
  by_cases hle : p.toReal ≤ p'.toReal
  · have h2p' : 2 ≤ p'.toReal := by
      have hconj := hpq.inv_add_inv_eq_one
      have hinv : p'.toReal⁻¹ ≤ p.toReal⁻¹ := inv_anti₀ hp_pos hle
      have h2inv : 2 * p'.toReal⁻¹ ≤ 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right h2inv hp'_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hp'_pos.ne', mul_one, one_mul] at hmul
    rw [max_eq_right hle]
    exact norm_hardyCondToDual_ge_of_two_le hp1 hp_top h2p' g
  · have hlt : p'.toReal < p.toReal := lt_of_not_ge hle
    have h2p : 2 ≤ p.toReal := by
      have hconj := hpq.inv_add_inv_eq_one
      have hinv : p.toReal⁻¹ ≤ p'.toReal⁻¹ := inv_anti₀ hp'_pos hlt.le
      have h2inv : 2 * p.toReal⁻¹ ≤ 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right h2inv hp_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hp_pos.ne', mul_one, one_mul] at hmul
    rw [max_eq_left hlt.le]
    have hsurj_rev : Function.Surjective (hardyCondToDual (p := p') (p' := p) ℱ μ) :=
      surjective_hardyCondToDual_of_norm_ge hp'1 hp'_top (div_pos two_pos hp_pos)
        (norm_hardyCondToDual_ge_of_two_le hp'1 hp'_top h2p)
    by_cases hg0 : ‖g‖ = 0
    · rw [hg0, mul_zero]; exact norm_nonneg _
    · obtain ⟨Ψ, hΨ_norm, hΨ_g⟩ := exists_dual_vector ℝ g hg0
      obtain ⟨f, hf⟩ := hsurj_rev Ψ
      have hf_norm : (2 / p.toReal) * ‖f‖ ≤ 1 := by
        have h1 := norm_hardyCondToDual_ge_of_two_le (p := p') (p' := p) hp'1 hp'_top h2p f
        rw [hf, hΨ_norm] at h1; exact h1
      have hf_bd : ‖f‖ ≤ p.toReal / 2 := by
        calc ‖f‖ = (p.toReal / 2) * ((2 / p.toReal) * ‖f‖) := by
              have : p.toReal ≠ 0 := hp_pos.ne'
              field_simp
          _ ≤ (p.toReal / 2) * 1 := mul_le_mul_of_nonneg_left hf_norm (by positivity)
          _ = p.toReal / 2 := mul_one _
      have hg_bd : ‖g‖ ≤ ‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖ * (p.toReal / 2) := by
        calc ‖g‖ = Ψ g := hΨ_g.symm
          _ = hardyCondToDual (p := p') (p' := p) ℱ μ f g := by rw [← hf]
          _ = hardyCondToDual (p := p) (p' := p') ℱ μ g f := (hardyCondToDual_symm_apply g f).symm
          _ ≤ |hardyCondToDual (p := p) (p' := p') ℱ μ g f| := le_abs_self _
          _ ≤ ‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖ * ‖f‖ :=
              (hardyCondToDual (p := p) (p' := p') ℱ μ g).le_opNorm f
          _ ≤ ‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖ * (p.toReal / 2) :=
              mul_le_mul_of_nonneg_left hf_bd (norm_nonneg _)
      calc (2 / p.toReal) * ‖g‖
          ≤ (2 / p.toReal) * (‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖ * (p.toReal / 2)) :=
            mul_le_mul_of_nonneg_left hg_bd (by positivity)
        _ = ‖hardyCondToDual (p := p) (p' := p') ℱ μ g‖ := by
            have : p.toReal ≠ 0 := hp_pos.ne'
            field_simp

/-- Surjectivity of `hardyCondToDual ℱ μ` onto `StrongDual ℝ (HardyCondSpace p ℱ μ)` for
`1 < p < ∞`. -/
theorem surjective_hardyCondToDual {p p' : ℝ≥0∞} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (hardyCondToDual (p := p) (p' := p') ℱ μ) := by
  have hmax_pos : 0 < max p.toReal p'.toReal := by
    have : 0 < p.toReal := by simpa using ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
    exact lt_of_lt_of_le this (le_max_left _ _)
  exact surjective_hardyCondToDual_of_norm_ge hp1 hp_top (div_pos two_pos hmax_pos)
    (norm_hardyCondToDual_ge hp1 hp_top)

/-- **Conditional Hardy space duality isomorphism** ($1 < p < \infty$):
`HardyCondSpace p' ℱ μ ≃L[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ)`. -/
noncomputable def hardyCondDualEquiv {p p' : ℝ≥0∞} (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    HardyCondSpace p' ℱ μ ≃L[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ) := by
  let _ : CompleteSpace (HardyCondSpace p' ℱ μ) :=
    completeSpace ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp1).ne
  let _ : CompleteSpace (StrongDual ℝ (HardyCondSpace p ℱ μ)) := inferInstance
  have hker : LinearMap.ker
      ((hardyCondToDual (p := p) (p' := p') ℱ μ :
        HardyCondSpace p' ℱ μ →L[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ)) :
          HardyCondSpace p' ℱ μ →ₗ[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ)) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro g₁ g₂ h
    change hardyCondToDual (p := p) (p' := p') ℱ μ g₁ =
      hardyCondToDual (p := p) (p' := p') ℱ μ g₂ at h
    have hdiff : hardyCondToDual (p := p) (p' := p') ℱ μ (g₁ - g₂) = 0 := by
      rw [map_sub, h, sub_self]
    have hle := norm_hardyCondToDual_ge hp1 hp_top (g₁ - g₂)
    rw [hdiff, norm_zero] at hle
    have hpos : 0 < 2 / max p.toReal p'.toReal := by
      have hp_pos : 0 < p.toReal := by
        simpa using ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
      exact div_pos two_pos (lt_of_lt_of_le hp_pos (le_max_left _ _))
    exact sub_eq_zero.1 (norm_le_zero_iff.1
      (le_of_mul_le_mul_left (hle.trans_eq (mul_zero _).symm) hpos))
  have hrange : LinearMap.range
      ((hardyCondToDual (p := p) (p' := p') ℱ μ :
        HardyCondSpace p' ℱ μ →L[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ)) :
          HardyCondSpace p' ℱ μ →ₗ[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ)) = ⊤ :=
    LinearMap.range_eq_top.2 (surjective_hardyCondToDual hp1 hp_top)
  exact ContinuousLinearEquiv.ofBijective (hardyCondToDual (p := p) (p' := p') ℱ μ) hker hrange

/-- Coercion of `hardyCondDualEquiv` to a continuous linear map equals `hardyCondToDual`. -/
@[simp, grind =] theorem coe_hardyCondDualEquiv {p p' : ℝ≥0∞} (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    (hardyCondDualEquiv (p := p) (p' := p') ℱ μ hp1 hp_top :
      HardyCondSpace p' ℱ μ →L[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ)) =
      hardyCondToDual (p := p) (p' := p') ℱ μ :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Evaluation of `hardyCondDualEquiv` as the martingale difference series pairing. -/
@[simp, grind =] theorem hardyCondDualEquiv_apply {p p' : ℝ≥0∞} (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (g : HardyCondSpace p' ℱ μ) (f : HardyCondSpace p ℱ μ) :
    hardyCondDualEquiv (p := p) (p' := p') ℱ μ hp1 hp_top g f =
      ∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω * martingaleDiff g.rep (k + 1) ω ∂μ := by
  change (hardyCondDualEquiv (p := p) (p' := p') ℱ μ hp1 hp_top :
    HardyCondSpace p' ℱ μ →L[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ)) g f = _
  rw [coe_hardyCondDualEquiv, hardyCondToDual_apply]

end DualPairing

end HardyCondSpace

section CondDualRep

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Existence and norm equivalence of martingale dual representation on `HardyCondSpace p ℱ μ`
for `1 < p < ∞`. -/
theorem exists_martingale_hardyCond_dual_rep {p p' : ℝ≥0∞} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] [IsFiniteMeasure μ]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Λ : StrongDual ℝ (HardyCondSpace p ℱ μ)) :
    ∃ g : HardyCondSpace p' ℱ μ,
      (∀ f : HardyCondSpace p ℱ μ,
        Λ f = ∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω *
          martingaleDiff g.rep (k + 1) ω ∂μ) ∧
      (2 / max p.toReal p'.toReal) * ‖g‖ ≤ ‖Λ‖ ∧ ‖Λ‖ ≤ ‖g‖ := by
  let e := HardyCondSpace.hardyCondDualEquiv (p := p) (p' := p') ℱ μ hp1 hp_top
  refine ⟨e.symm Λ, fun f ↦ ?_, ?_, ?_⟩
  · calc Λ f = e (e.symm Λ) f := by rw [e.apply_symm_apply]
      _ = ∑' k : ℕ, ∫ ω, martingaleDiff f.rep (k + 1) ω *
            martingaleDiff (e.symm Λ).rep (k + 1) ω ∂μ :=
          HardyCondSpace.hardyCondDualEquiv_apply ℱ μ hp1 hp_top (e.symm Λ) f
  · calc (2 / max p.toReal p'.toReal) * ‖e.symm Λ‖
        ≤ ‖HardyCondSpace.hardyCondToDual (p := p) (p' := p') ℱ μ (e.symm Λ)‖ :=
          HardyCondSpace.norm_hardyCondToDual_ge hp1 hp_top (e.symm Λ)
      _ = ‖(e : HardyCondSpace p' ℱ μ →L[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ)) (e.symm Λ)‖ := by
          rw [HardyCondSpace.coe_hardyCondDualEquiv]
      _ = ‖Λ‖ := by simp
  · calc ‖Λ‖
        = ‖(e : HardyCondSpace p' ℱ μ →L[ℝ] StrongDual ℝ (HardyCondSpace p ℱ μ)) (e.symm Λ)‖ := by
          simp
      _ = ‖HardyCondSpace.hardyCondToDual (p := p) (p' := p') ℱ μ (e.symm Λ)‖ := by
          rw [HardyCondSpace.coe_hardyCondDualEquiv]
      _ ≤ ‖e.symm Λ‖ := HardyCondSpace.norm_hardyCondToDual_le (e.symm Λ)

end CondDualRep

end MeasureTheory
