module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricBalakrishnan

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Converse Parabolic Balakrishnan Carleson Bound (`α ∈ (-1, 1)`)

This module proves the converse parabolic Balakrishnan Carleson estimates on an arbitrary
nontrivial finite-dimensional real inner product space `E` for every `α ∈ (-1, 1)`
(`\label{thm:uhc-caloric-trace}`(ii)):

1. **Converse bound for `caloricBalakrishnanOp (-α)`**
   (`scaledCaloricCarlesonSeminorm_caloricBalakrishnanOp_neg_le`):
   for every caloric `v` on `E × (0, ∞)`,
   `scaledCaloricCarlesonSeminorm α (caloricBalakrishnanOp (-α) v) ≤
     C₂(E, α) * caloricCarlesonSeminorm α v`.
2. **Converse seminorm equivalence on `CB(E × (0, ∞))`**
   (`scaledCaloricCarlesonSeminorm_le_caloricBalakrishnanSeminorm`):
   for every `u ∈ CB(E × (0, ∞))`,
   `scaledCaloricCarlesonSeminorm α u ≤ C₂(E, α) * caloricBalakrishnanSeminorm α u`.

## Main declarations

* `MeasureTheory.scaledCaloricCarlesonSeminorm_caloricBalakrishnanOp_neg_le`,
  `MeasureTheory.scaledCaloricCarlesonSeminorm_le_caloricBalakrishnanSeminorm`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 0. Shared Measure-Theoretic and `ℝ≥0∞` Helpers -/

section Helpers

private lemma ennrpow_sq_half_cbc (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_half_eq_sqrt_cbc {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← Real.sqrt_eq_rpow]

private lemma add_two_sq_le_cbc (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  by_cases ha : a = ⊤
  · subst ha; simp
  by_cases hb : b = ⊤
  · subst hb; simp
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb; norm_cast
  have h : ((a + b : ℝ≥0) : ℝ) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2) : ℝ) := by
    push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast h

private lemma lintegral_mul_sq_le_cbc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * (∫⁻ a, g a ^ 2 ∂μ) := by
  have h := pow_le_pow_left'
    (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg) 2
  rw [mul_pow] at h
  have hpow (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simpa only [Pi.mul_apply, ENNReal.rpow_two, hpow] using h

private lemma measurable_indicator_of_continuousOn_isOpen_cbc {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] [Zero β] {U : Set α} (hU : IsOpen U) {f : α → β} (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have h1 : IsOpen (U ∩ f ⁻¹' V) := hf.isOpen_inter_preimage hU hV
  have heq : (U.indicator f) ⁻¹' V = (U ∩ f ⁻¹' V) ∪ (Uᶜ ∩ {x : α | (0 : β) ∈ V}) := by
    ext x; by_cases hx : x ∈ U <;> simp [hx]
  rw [heq]
  refine h1.measurableSet.union (hU.measurableSet.compl.inter ?_)
  by_cases h0 : (0 : β) ∈ V <;> simp [h0]

private lemma lintegral_Ioo_rpow_cbc {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ p) = ENNReal.ofReal (r ^ (p + 1) / (p + 1)) := by
  have hintOn : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioo 0 r) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_Ici_rpow_cbc {p r : ℝ} (hp : p < -1) (hr : 0 < r) :
    ∫⁻ s in Ici r, ENNReal.ofReal (s ^ p) = ENNReal.ofReal (r ^ (p + 1) / (-(p + 1))) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hintOn : IntegrableOn (fun s : ℝ ↦ s ^ p) (Ioi r) volume :=
    integrableOn_Ioi_rpow_of_lt hp hr
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      Real.rpow_nonneg (lt_trans hr hs).le _)]
  congr 1; rw [integral_Ioi_rpow_of_lt hp hr, neg_div, div_neg]

private lemma lintegral_Ioo_add_left_shift_cbc (t r : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo (0 : ℝ) r, g (t + s) = ∫⁻ τ in Ioo t (t + r), g τ := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have heq : (fun s : ℝ ↦ (Ioo (0 : ℝ) r).indicator (fun s ↦ g (t + s)) s) =
      fun s : ℝ ↦ (Ioo t (t + r)).indicator g (t + s) := by
    ext s; by_cases hs : s ∈ Ioo (0 : ℝ) r
    · simp [hs, show t + s ∈ Ioo t (t + r) from ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    · simp [hs, show t + s ∉ Ioo t (t + r) from fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩]
  rw [heq, lintegral_add_left_eq_self]

private lemma lintegral_Ioi_add_left_shift_cbc (t : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), g (t + s) = ∫⁻ τ in Ioi t, g τ := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have heq : (fun s : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun s ↦ g (t + s)) s) =
      fun s : ℝ ↦ (Ioi t).indicator g (t + s) := by
    ext s; by_cases hs : s ∈ Ioi (0 : ℝ)
    · simp [hs, show t + s ∈ Ioi t by simp only [mem_Ioi] at hs ⊢; linarith]
    · simp [hs, show t + s ∉ Ioi t from fun h ↦ hs (by simp only [mem_Ioi] at h ⊢; linarith)]
  rw [heq, lintegral_add_left_eq_self]

private lemma lintegral_Ioi_rpow_mul_add_rpow_cbc {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((t + s) ^ (-(a + b)) * s ^ (a - 1)) =
      ENNReal.ofReal (t ^ (-b) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by
  have hint := integrableOn_rpow_mul_add_rpow_Ioi ha hb ht
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp hs]) _)
        (Real.rpow_nonneg (mem_Ioi.mp hs).le _)),
    integral_rpow_mul_add_rpow_Ioi ha hb ht]

private lemma lintegral_Ioo_rpow_mul_sub_rpow_cbc {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hρ : 0 < ρ) :
    ∫⁻ s in Ioo (0 : ℝ) ρ, ENNReal.ofReal (s ^ (a - 1) * (ρ - s) ^ (b - 1)) =
      ENNReal.ofReal (ρ ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (a - 1) * (ρ - s) ^ (b - 1)) (Ioo 0 ρ) volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_rpow_mul_sub_rpow_Ioo ha hb hρ]
    have hbeta : 0 < Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) :=
      div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
        (Real.Gamma_pos_of_pos (by linarith))
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)),
    integral_rpow_mul_sub_rpow_Ioo ha hb hρ]

end Helpers

/-! ### 1. Converse Parabolic Balakrishnan Carleson Bound and Equivalence (`α ∈ (-1, 1)`) -/

section ConverseCarleson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurable_indicator_spatialGradNormSq_cbc {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) :
    Measurable (fun p : E × ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun σ ↦ ENNReal.ofReal (spatialGradNormSq u p.1 σ)) p.2) := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hfd : ContinuousOn (fun p : E × ℝ ↦
      (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (p.1, p.2))).comp jx) (univ ×ˢ Ioi 0) :=
    ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx).continuous.comp_continuousOn
      ((hu.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
        fun p hp ↦ show 0 < p.2 from hp.2)
  have hcont : ContinuousOn (fun p : E × ℝ ↦ ENNReal.ofReal (spatialGradNormSq u p.1 p.2))
      (univ ×ˢ Ioi (0 : ℝ)) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ((hfd.norm.pow 2).congr fun p hp ↦ ?_)
    have hd := (hu.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (p.1, p.2) ∈ _ from hp.2))).differentiableAt (by norm_num)
    have hmap : HasFDerivAt (fun z : E ↦ WithLp.toLp 2 (z, p.2)) jx p.1 := by
      have h1 := (jx.hasFDerivAt (x := p.1)).fun_add
        (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), p.2)) p.1)
      have hf : (fun z : E ↦ jx z + WithLp.toLp 2 ((0 : E), p.2)) =
          fun z ↦ WithLp.toLp 2 (z, p.2) :=
        funext fun z ↦ (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext (by simp [jx]) (by simp [jx]))
      rw [hf] at h1; simpa using h1
    have hcomp : (fun y : E ↦ u y p.2) =
        toUpperHalfSpace u ∘ (fun z : E ↦ WithLp.toLp 2 (z, p.2)) := rfl
    rw [spatialGradNormSq_def, hcomp, (hd.hasFDerivAt.comp p.1 hmap).fderiv]; rfl
  have heq : (fun p : E × ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun σ ↦ ENNReal.ofReal (spatialGradNormSq u p.1 σ)) p.2) =
      (univ ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : E × ℝ ↦ ENNReal.ofReal (spatialGradNormSq u p.1 p.2)) := by
    ext p; by_cases hp : 0 < p.2 <;> simp [hp]
  rw [heq]
  exact measurable_indicator_of_continuousOn_isOpen_cbc (isOpen_univ.prod isOpen_Ioi) hcont

private lemma scaledCaloricCarlesonSeminorm_caloricBalakrishnanOp_neg_le_of_pos [Nontrivial E]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace v →
      scaledCaloricCarlesonSeminorm α (caloricBalakrishnanOp (-α) v) ≤
        ENNReal.ofReal C * caloricCarlesonSeminorm α v := by
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C_CC, hCCC, hgrad_CC⟩ := norm_spatialGrad_le_caloricCarlesonSeminorm (E := E) α
  obtain ⟨C_bp, hCbp, hbp_le⟩ := norm_spatialGrad_caloricBalakrishnanPos_le (E := E) (β := α)
    (γ := α) (by linarith) (by linarith)
  set C : ℝ := Real.sqrt (ω / α) * (C_bp * C_CC)
  refine ⟨C, by positivity, fun {v} hv ↦ ?_⟩
  by_cases htop : caloricCarlesonSeminorm α v = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  rw [caloricBalakrishnanOp_neg (neg_lt_zero.mpr hα0), neg_neg]
  set A : ℝ := C_CC * (caloricCarlesonSeminorm α v).toReal
  have hA : 0 ≤ A := mul_nonneg hCCC.le ENNReal.toReal_nonneg
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ v z τ) y‖ ≤ A * τ ^ ((α - 1) / 2) := fun y {τ} hτ ↦ by
    have h1 := hgrad_CC hv y hτ
    rw [spatialGradNormSq_def, Real.sqrt_sq (norm_nonneg _), ← ENNReal.ofReal_toReal htop,
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans_eq (by dsimp [A]; ring)
  have hCB : caloricBlochSeminorm (caloricBalakrishnanPos α v) ≤
      ENNReal.ofReal (C_bp * C_CC) * caloricCarlesonSeminorm α v := by
    rw [caloricBlochSeminorm_le_iff]
    intro x t ht
    have hnb := hbp_le hA hv hgrad x ht
    rw [show (α - α - 1) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht.le,
      ← Real.sqrt_eq_rpow] at hnb
    rw [spatialGradNormSq_def, Real.sqrt_sq (norm_nonneg _), ← ENNReal.ofReal_toReal htop,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.sqrt t * ‖fderiv ℝ (fun y ↦ caloricBalakrishnanPos α v y t) x‖
      _ ≤ Real.sqrt t * (C_bp * A * (Real.sqrt t)⁻¹) :=
          mul_le_mul_of_nonneg_left hnb (Real.sqrt_nonneg t)
      _ = C_bp * C_CC * (caloricCarlesonSeminorm α v).toReal := by
          dsimp only [A]; field_simp [(Real.sqrt_pos.mpr ht).ne']
  exact (scaledCaloricCarlesonSeminorm_le_of_caloricBlochSeminorm hα0 _).trans
    ((mul_le_mul_right hCB _).trans_eq (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]))

private lemma scaledCaloricCarlesonSeminorm_caloricBalakrishnanOp_neg_le_of_neg [Nontrivial E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace v →
      scaledCaloricCarlesonSeminorm (-β) (caloricBalakrishnanOp (-(-β)) v) ≤
        ENNReal.ofReal C * caloricCarlesonSeminorm (-β) v := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C_CC, hCCC, hgrad_CC⟩ := norm_spatialGrad_le_caloricCarlesonSeminorm (E := E) (-β)
  have hGβ : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG1β : 0 < Real.Gamma ((1 - β) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  set K_beta : ℝ := Real.Gamma (β / 2) * Real.Gamma ((1 - β) / 2) / Real.Gamma (1 / 2)
  have hKb : 0 < K_beta := div_pos (mul_pos hGβ hG1β) hGhalf
  set C_sq : ℝ := (Real.Gamma (β / 2))⁻¹ ^ 2 * 2 *
    (K_beta ^ 2 * (Real.sqrt 2) ^ (n - 2 * β) + 4 * ω / (1 - β) * C_CC ^ 2)
  have hC_sq : 0 < C_sq := by
    have h1 : 0 < 1 - β := by linarith
    positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq, fun {v} hv ↦ ?_⟩
  by_cases htop : caloricCarlesonSeminorm (-β) v = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hC_sq)).ne']; exact le_top
  rw [neg_neg, caloricBalakrishnanOp_pos hβ0]
  suffices hsq : scaledCaloricCarlesonSeminorm (-β) (caloricBalakrishnanNeg β v) ^ 2 ≤
      ENNReal.ofReal C_sq * caloricCarlesonSeminorm (-β) v ^ 2 by
    have h := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ennrpow_sq_half_cbc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_cbc,
      ofReal_rpow_half_eq_sqrt_cbc hC_sq.le] at h
  set A : ℝ := C_CC * (caloricCarlesonSeminorm (-β) v).toReal
  have hA : 0 ≤ A := mul_nonneg hCCC.le ENNReal.toReal_nonneg
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ v z τ) y‖ ≤ A * τ ^ ((-β - 1) / 2) := fun y {τ} hτ ↦ by
    have h1 := hgrad_CC hv y hτ
    rw [spatialGradNormSq_def, Real.sqrt_sq (norm_nonneg _), ← ENNReal.ofReal_toReal htop,
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans_eq (by dsimp [A]; ring)
  set G : E → ℝ → ℝ≥0∞ := fun x τ ↦
    (Ioi (0 : ℝ)).indicator (fun σ ↦ ENNReal.ofReal (spatialGradNormSq v x σ)) τ
  have hG_meas : Measurable (Function.uncurry G) := measurable_indicator_spatialGradNormSq_cbc hv
  rw [scaledCaloricCarlesonSeminorm_sq_le_iff]
  intro x₀ r hr
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hpt_split (x : E) {t : ℝ} (ht0 : 0 < t) (htr : t < r ^ 2) :
      ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanNeg β v) x t * t ^ (-β)) ≤
        ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ ^ 2 * 2) *
          (ENNReal.ofReal K_beta *
              (∫⁻ τ in Ioo t (2 * r ^ 2),
                ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1) * τ ^ (1 / 2 : ℝ)) *
                  G x τ) +
            ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β))) := by
    have hfd := (hasFDerivAt_caloricBalakrishnanNeg_spatial (γ := -β) hβ0 (by linarith) hA hv
      hgrad x ht0).2.fderiv
    have hnorm_le : ‖fderiv ℝ (fun y ↦ caloricBalakrishnanNeg β v y t) x‖ ≤
        (Real.Gamma (β / 2))⁻¹ * ∫ s in Ioi (0 : ℝ),
          s ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖ := by
      rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGβ.le)]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
        (inv_nonneg.mpr hGβ.le)
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _)]
    have hlin_le : ENNReal.ofReal ‖fderiv ℝ (fun y ↦ caloricBalakrishnanNeg β v y t) x‖ ≤
        ENNReal.ofReal (Real.Gamma (β / 2))⁻¹ *
          ((∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (β / 2 - 1) *
              ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖)) +
            (∫⁻ s in Ici (r ^ 2), ENNReal.ofReal (s ^ (β / 2 - 1) *
              ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖))) := by
      refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hGβ.le)]
      refine mul_le_mul_right ?_ _
      have hint_to_lin : ENNReal.ofReal (∫ s in Ioi (0 : ℝ),
            s ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖) ≤
          ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (s ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖) := by
        calc _ ≤ ‖∫ s in Ioi (0 : ℝ),
                s ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖‖ₑ := by
              rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
          _ ≤ ∫⁻ s in Ioi (0 : ℝ),
                ‖s ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
          _ = _ := setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
              Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _)
                (norm_nonneg _))
      refine hint_to_lin.trans ?_
      have hcov : Ioi (0 : ℝ) ⊆ Ioo 0 (r ^ 2) ∪ Ici (r ^ 2) := fun s hs ↦ by
        rcases lt_or_ge s (r ^ 2) with hsr | hrs
        · exact Or.inl ⟨hs, hsr⟩
        · exact Or.inr hrs
      exact (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
    -- Near piece: shift `τ = t + s` and Cauchy–Schwarz with `(τ - t)^{(β/2 - 1)/2} τ^{-1/4}`
    have hnear : ENNReal.ofReal (t ^ (-β)) *
          (∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (β / 2 - 1) *
            ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖)) ^ 2 ≤
        ENNReal.ofReal K_beta * ∫⁻ τ in Ioo t (2 * r ^ 2),
          ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1) * τ ^ (1 / 2 : ℝ)) *
            G x τ := by
      have hshift : ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (β / 2 - 1) *
            ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖) ≤
          ∫⁻ τ in Ioo t (2 * r ^ 2), ENNReal.ofReal ((τ - t) ^ (β / 2 - 1) *
            ‖fderiv ℝ (fun z ↦ v z τ) x‖) := by
        have h1 := lintegral_Ioo_add_left_shift_cbc t (r ^ 2) (fun τ ↦
          ENNReal.ofReal ((τ - t) ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ v z τ) x‖))
        simp only [add_sub_cancel_left] at h1
        rw [h1]; exact lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))
      set f_cs : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal ((τ - t) ^ ((β / 2 - 1) / 2) * τ ^ (-1 / 4 : ℝ))
      set g_cs : ℝ → ℝ≥0∞ := fun τ ↦
        ENNReal.ofReal ((τ - t) ^ ((β / 2 - 1) / 2) * τ ^ (1 / 4 : ℝ)) * (G x τ) ^ (1 / 2 : ℝ)
      have hf_meas : Measurable f_cs :=
        (((measurable_id.sub_const t).pow_const _).mul (measurable_id.pow_const _)).ennreal_ofReal
      have hg_meas : Measurable g_cs :=
        ((((measurable_id.sub_const t).pow_const _).mul (measurable_id.pow_const _)).ennreal_ofReal
          ).mul ((hG_meas.comp (measurable_const.prodMk measurable_id)).pow_const _)
      have hprod : ∀ τ ∈ Ioo t (2 * r ^ 2),
          ENNReal.ofReal ((τ - t) ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ v z τ) x‖) =
            f_cs τ * g_cs τ := fun τ hτ ↦ by
        have hτ0 : 0 < τ := lt_trans ht0 hτ.1
        have hτt : 0 < τ - t := sub_pos.mpr hτ.1
        have hGτ : (G x τ) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖fderiv ℝ (fun z ↦ v z τ) x‖ := by
          dsimp only [G]
          rw [indicator_of_mem (mem_Ioi.mpr hτ0),
            ofReal_rpow_half_eq_sqrt_cbc (spatialGradNormSq_nonneg v x τ),
            spatialGradNormSq_def, Real.sqrt_sq (norm_nonneg _)]
        dsimp only [f_cs, g_cs]
        rw [hGτ, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hτt.le _)
          (Real.rpow_nonneg hτ0.le _)), ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hτt.le _)
          (Real.rpow_nonneg hτ0.le _))]
        congr 1
        have h1 : (τ - t) ^ ((β / 2 - 1) / 2) * (τ - t) ^ ((β / 2 - 1) / 2) =
            (τ - t) ^ (β / 2 - 1) := by rw [← Real.rpow_add hτt]; congr 1; ring
        have h2 : τ ^ (-1 / 4 : ℝ) * τ ^ (1 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add hτ0, show (-1 / 4 : ℝ) + 1 / 4 = 0 by ring, Real.rpow_zero]
        calc (τ - t) ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ v z τ) x‖
          _ = ((τ - t) ^ ((β / 2 - 1) / 2) * (τ - t) ^ ((β / 2 - 1) / 2)) *
                (τ ^ (-1 / 4 : ℝ) * τ ^ (1 / 4 : ℝ)) * ‖fderiv ℝ (fun z ↦ v z τ) x‖ := by
              rw [h1, h2, mul_one]
          _ = _ := by ring
      have hcs := lintegral_mul_sq_le_cbc (volume.restrict (Ioo t (2 * r ^ 2)))
        hf_meas.aemeasurable hg_meas.aemeasurable
      have hf2 : ∫⁻ τ in Ioo t (2 * r ^ 2), f_cs τ ^ 2 ≤
          ENNReal.ofReal (t ^ ((β - 1) / 2) * K_beta) := by
        calc _ ≤ ∫⁻ τ in Ioi t, f_cs τ ^ 2 := lintegral_mono_set Ioo_subset_Ioi_self
          _ = ∫⁻ s in Ioi (0 : ℝ), f_cs (t + s) ^ 2 := (lintegral_Ioi_add_left_shift_cbc t _).symm
          _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((t + s) ^ (-(β / 2 + (1 - β) / 2)) *
                s ^ (β / 2 - 1)) := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
              have hs0 : 0 < s := mem_Ioi.mp hs; have hts : 0 < t + s := by linarith
              dsimp only [f_cs]
              rw [add_sub_cancel_left, ← ENNReal.ofReal_pow (by positivity), mul_pow,
                ← Real.rpow_natCast (s ^ _), ← Real.rpow_natCast ((t + s) ^ _), Nat.cast_ofNat,
                ← Real.rpow_mul hs0.le, ← Real.rpow_mul hts.le]
              congr 1
              rw [show (β / 2 - 1) / 2 * 2 = β / 2 - 1 by ring,
                show (-1 / 4 : ℝ) * 2 = -(β / 2 + (1 - β) / 2) by ring, mul_comm]
          _ = ENNReal.ofReal (t ^ (-((1 - β) / 2)) *
                (Real.Gamma (β / 2) * Real.Gamma ((1 - β) / 2) /
                  Real.Gamma (β / 2 + (1 - β) / 2))) :=
              lintegral_Ioi_rpow_mul_add_rpow_cbc (by linarith) (by linarith) ht0
          _ = _ := by
              congr 1; rw [show β / 2 + (1 - β) / 2 = 1 / 2 by ring,
                show -((1 - β) / 2) = (β - 1) / 2 by ring]
      have hg2 : ∫⁻ τ in Ioo t (2 * r ^ 2), g_cs τ ^ 2 =
          ∫⁻ τ in Ioo t (2 * r ^ 2), ENNReal.ofReal ((τ - t) ^ (β / 2 - 1) * τ ^ (1 / 2 : ℝ)) *
            G x τ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have hτ0 : 0 < τ := lt_trans ht0 hτ.1; have hτt : 0 < τ - t := sub_pos.mpr hτ.1
        dsimp only [g_cs]
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), mul_pow,
          ← Real.rpow_natCast ((τ - t) ^ _), ← Real.rpow_natCast (τ ^ _), Nat.cast_ofNat,
          ← Real.rpow_mul hτt.le, ← Real.rpow_mul hτ0.le,
          show (β / 2 - 1) / 2 * 2 = β / 2 - 1 by ring, show (1 / 4 : ℝ) * 2 = 1 / 2 by ring,
          show ((G x τ) ^ (1 / 2 : ℝ)) ^ 2 = G x τ by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num]
      calc ENNReal.ofReal (t ^ (-β)) *
            (∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (β / 2 - 1) *
              ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖)) ^ 2
        _ ≤ ENNReal.ofReal (t ^ (-β)) * (∫⁻ τ in Ioo t (2 * r ^ 2), f_cs τ * g_cs τ) ^ 2 := by
            refine mul_le_mul_right (pow_le_pow_left' (hshift.trans_eq ?_) 2) _
            exact setLIntegral_congr_fun measurableSet_Ioo hprod
        _ ≤ ENNReal.ofReal (t ^ (-β)) *
              (ENNReal.ofReal (t ^ ((β - 1) / 2) * K_beta) *
                ∫⁻ τ in Ioo t (2 * r ^ 2),
                  ENNReal.ofReal ((τ - t) ^ (β / 2 - 1) * τ ^ (1 / 2 : ℝ)) * G x τ) := by
            refine mul_le_mul_right (hcs.trans ?_) _
            rw [hg2]; exact mul_le_mul_left hf2 _
        _ = ENNReal.ofReal K_beta * ∫⁻ τ in Ioo t (2 * r ^ 2),
              ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1) * τ ^ (1 / 2 : ℝ)) *
                G x τ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
            have ht_exp : t ^ (-β) * (t ^ ((β - 1) / 2) * K_beta) =
                K_beta * t ^ (-(β + 1) / 2) := by
              have h1 : t ^ (-β) * t ^ ((β - 1) / 2) = t ^ (-(β + 1) / 2) := by
                rw [← Real.rpow_add ht0]; congr 1; ring
              linear_combination K_beta * h1
            rw [ht_exp, ENNReal.ofReal_mul hKb.le, mul_assoc,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), mul_assoc]
    -- Far piece: `s ∈ [r², ∞)`, `s^{β/2 - 1} * A * s^{-(β+1)/2} = A * s^{-3/2}`
    have hfar : ENNReal.ofReal (t ^ (-β)) *
          (∫⁻ s in Ici (r ^ 2), ENNReal.ofReal (s ^ (β / 2 - 1) *
            ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖)) ^ 2 ≤
        ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β)) := by
      have hlin_far : ∫⁻ s in Ici (r ^ 2), ENNReal.ofReal (s ^ (β / 2 - 1) *
            ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖) ≤ ENNReal.ofReal (2 * A * r ^ (-1 : ℝ)) := by
        calc _ ≤ ∫⁻ s in Ici (r ^ 2), ENNReal.ofReal A * ENNReal.ofReal (s ^ (-3 / 2 : ℝ)) := by
              refine setLIntegral_mono' measurableSet_Ici fun s hs ↦ ?_
              have hs0 : 0 < s := lt_of_lt_of_le hr2 hs
              rw [← ENNReal.ofReal_mul hA]
              refine ENNReal.ofReal_le_ofReal ?_
              have hbd := hgrad x (show 0 < t + s by linarith)
              have hts : (t + s) ^ ((-β - 1) / 2) ≤ s ^ ((-β - 1) / 2) :=
                Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by linarith)
              have hsp : s ^ (β / 2 - 1) * s ^ ((-β - 1) / 2) = s ^ (-3 / 2 : ℝ) := by
                rw [← Real.rpow_add hs0]; congr 1; ring
              calc s ^ (β / 2 - 1) * ‖fderiv ℝ (fun z ↦ v z (t + s)) x‖
                _ ≤ s ^ (β / 2 - 1) * (A * s ^ ((-β - 1) / 2)) :=
                    mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hts hA))
                      (Real.rpow_nonneg hs0.le _)
                _ = A * (s ^ (β / 2 - 1) * s ^ ((-β - 1) / 2)) := by ring
                _ = _ := by rw [hsp]
          _ = ENNReal.ofReal A *
                ENNReal.ofReal ((r ^ 2) ^ (-3 / 2 + 1 : ℝ) / (-(-3 / 2 + 1 : ℝ))) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_Ici_rpow_cbc (by norm_num) hr2]
          _ = ENNReal.ofReal (2 * A * r ^ (-1 : ℝ)) := by
              rw [← ENNReal.ofReal_mul hA]; congr 1
              rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num,
                ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
              norm_num; ring
      refine (mul_le_mul_right (pow_le_pow_left' hlin_far 2) _).trans_eq ?_
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
      congr 1
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (r ^ (-1 : ℝ)) 2, ← Real.rpow_mul hr.le]
      norm_num; ring
    have hsq_all := pow_le_pow_left' hlin_le 2
    rw [← ENNReal.ofReal_pow (norm_nonneg _), mul_pow,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hGβ.le)] at hsq_all
    calc ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanNeg β v) x t * t ^ (-β))
      _ = ENNReal.ofReal (t ^ (-β)) *
            ENNReal.ofReal (‖fderiv ℝ (fun y ↦ caloricBalakrishnanNeg β v y t) x‖ ^ 2) := by
          rw [spatialGradNormSq_def, mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
      _ ≤ ENNReal.ofReal (t ^ (-β)) *
            (ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ ^ 2) *
              (2 * ((∫⁻ s in Ioo (0 : ℝ) (r ^ 2), _) ^ 2 + (∫⁻ s in Ici (r ^ 2), _) ^ 2))) :=
          mul_le_mul_right (hsq_all.trans (mul_le_mul_right (add_two_sq_le_cbc _ _) _)) _
      _ = ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ ^ 2 * 2) *
            (ENNReal.ofReal (t ^ (-β)) * (∫⁻ s in Ioo (0 : ℝ) (r ^ 2), _) ^ 2 +
              ENNReal.ofReal (t ^ (-β)) * (∫⁻ s in Ici (r ^ 2), _) ^ 2) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_ofNat]; ring
      _ ≤ _ := mul_le_mul_right (add_le_add hnear hfar) _
  -- Tonelli swap on `t ∈ (0, r²)` and `τ ∈ (t, 2 r²)`
  have hnear_int (x : E) :
      ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ τ in Ioo t (2 * r ^ 2),
          ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1) * τ ^ (1 / 2 : ℝ)) * G x τ ≤
        ENNReal.ofReal K_beta * ∫⁻ τ in Ioo (0 : ℝ) (2 * r ^ 2), G x τ := by
    have htτ_meas : Measurable (fun p : ℝ × ℝ ↦ (Ioo p.1 (2 * r ^ 2)).indicator
        (fun τ ↦ ENNReal.ofReal (p.1 ^ (-(β + 1) / 2) * (τ - p.1) ^ (β / 2 - 1) *
          τ ^ (1 / 2 : ℝ)) * G x τ) p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 2 * r ^ 2} :=
        (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const)
      have hrew : (fun p : ℝ × ℝ ↦ (Ioo p.1 (2 * r ^ 2)).indicator
          (fun τ ↦ ENNReal.ofReal (p.1 ^ (-(β + 1) / 2) * (τ - p.1) ^ (β / 2 - 1) *
            τ ^ (1 / 2 : ℝ)) * G x τ) p.2) =
          {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 2 * r ^ 2}.indicator
            (fun p ↦ ENNReal.ofReal (p.1 ^ (-(β + 1) / 2) * (p.2 - p.1) ^ (β / 2 - 1) *
              p.2 ^ (1 / 2 : ℝ)) * Function.uncurry G (x, p.2)) := by
        ext p; by_cases hp : p.1 < p.2 ∧ p.2 < 2 * r ^ 2 <;> simp [hp]
      rw [hrew]
      exact (((((measurable_fst.pow_const _).mul
        ((measurable_snd.sub measurable_fst).pow_const _)).mul
        (measurable_snd.pow_const _)).ennreal_ofReal).mul
        (hG_meas.comp (measurable_const.prodMk measurable_snd))).indicator hset
    have h1 : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ τ in Ioo t (2 * r ^ 2),
          ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1) * τ ^ (1 / 2 : ℝ)) * G x τ =
        ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ τ in Ioo (0 : ℝ) (2 * r ^ 2),
          (Ioo t (2 * r ^ 2)).indicator
            (fun τ ↦ ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1) *
              τ ^ (1 / 2 : ℝ)) * G x τ) τ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo ht.1.le le_rfl)]
    rw [h1, lintegral_lintegral_swap htτ_meas.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := hτ.1
    calc ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), (Ioo t (2 * r ^ 2)).indicator
            (fun σ ↦ ENNReal.ofReal (t ^ (-(β + 1) / 2) * (σ - t) ^ (β / 2 - 1) *
              σ ^ (1 / 2 : ℝ)) * G x σ) τ
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) τ,
            ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1)) *
              (ENNReal.ofReal (τ ^ (1 / 2 : ℝ)) * G x τ) := by
          rw [← lintegral_indicator measurableSet_Ioo,
            ← lintegral_indicator measurableSet_Ioo (s := Ioo 0 τ)]
          refine lintegral_mono fun t ↦ ?_
          by_cases h1' : t ∈ Ioo (0 : ℝ) (r ^ 2) ∧ τ ∈ Ioo t (2 * r ^ 2)
          · have htτ : t ∈ Ioo 0 τ := ⟨h1'.1.1, h1'.2.1⟩
            simp only [indicator_of_mem h1'.1, indicator_of_mem h1'.2, indicator_of_mem htτ]
            rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg htτ.1.le _)
              (Real.rpow_nonneg (sub_pos.mpr htτ.2).le _)), mul_assoc]
          · by_cases ht1 : t ∈ Ioo (0 : ℝ) (r ^ 2)
            · simp [ht1, show τ ∉ Ioo t (2 * r ^ 2) from fun h ↦ h1' ⟨ht1, h⟩]
            · simp [ht1]
      _ = ENNReal.ofReal K_beta * G x τ := by
          have hfm : AEMeasurable
              (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1)))
              (volume.restrict (Ioo 0 τ)) :=
            (((measurable_id.pow_const _).mul
              ((measurable_const.sub measurable_id).pow_const _)).ennreal_ofReal).aemeasurable
          rw [lintegral_mul_const'' (ENNReal.ofReal (τ ^ (1 / 2 : ℝ)) * G x τ) hfm,
            show (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1))) =
              fun t ↦ ENNReal.ofReal (t ^ ((1 - β) / 2 - 1) * (τ - t) ^ (β / 2 - 1)) from
              funext fun t ↦ by rw [show (1 - β) / 2 - 1 = -(β + 1) / 2 by ring],
            lintegral_Ioo_rpow_mul_sub_rpow_cbc (a := (1 - β) / 2) (b := β / 2) (by linarith)
              (by linarith) hτ0,
            show (1 - β) / 2 + β / 2 - 1 = -1 / 2 by ring,
            show (1 - β) / 2 + β / 2 = 1 / 2 by ring, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hτp : τ ^ (-1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) = 1 := by
            rw [← Real.rpow_add hτ0, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.rpow_zero]
          dsimp [K_beta]; linear_combination (Real.Gamma (β / 2) * Real.Gamma ((1 - β) / 2) /
            Real.Gamma (1 / 2)) * hτp
  have hfar_int : ∫⁻ _ in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β)) ≤
      ENNReal.ofReal (4 * ω / (1 - β) * C_CC ^ 2 * r ^ (n - 2 * β)) *
        caloricCarlesonSeminorm (-β) v ^ 2 := by
    have htime : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β)) =
        ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * (r ^ (2 - 2 * β) / (1 - β))) := by
      rw [show (fun t : ℝ ↦ ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β))) =
          fun t ↦ ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ)) * ENNReal.ofReal (t ^ (-β)) from
          funext fun _ ↦ ENNReal.ofReal_mul (by positivity),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow_cbc (by linarith) hr2,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [show -β + 1 = 1 - β by ring, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      congr 2; push_cast; ring
    rw [htime, setLIntegral_const, Measure.addHaar_ball_of_pos volume x₀ hr,
      ← Real.rpow_natCast r (finrank ℝ E),
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
      ← measureReal_def]
    have hA_sq : ENNReal.ofReal (A ^ 2) =
        ENNReal.ofReal (C_CC ^ 2) * caloricCarlesonSeminorm (-β) v ^ 2 := by
      dsimp only [A]
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal htop]
    refine le_of_eq ?_
    calc _ = ENNReal.ofReal (4 * ω / (1 - β) * r ^ (n - 2 * β)) * ENNReal.ofReal (A ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hrp : r ^ (-2 : ℝ) * r ^ (2 - 2 * β) * r ^ n = r ^ (n - 2 * β) := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
          linear_combination (4 * A ^ 2 * ω / (1 - β)) * hrp
      _ = _ := by
          rw [hA_sq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hsqrt2r : 0 < Real.sqrt 2 * r := by positivity
  have hbox_v : ∫⁻ x in ball x₀ r, ∫⁻ τ in Ioo (0 : ℝ) (2 * r ^ 2), G x τ ≤
      ENNReal.ofReal ((Real.sqrt 2 * r) ^ (n - 2 * β)) * caloricCarlesonSeminorm (-β) v ^ 2 := by
    have h1 : ∫⁻ x in ball x₀ r, ∫⁻ τ in Ioo (0 : ℝ) (2 * r ^ 2), G x τ ≤
        ∫⁻ x in ball x₀ (Real.sqrt 2 * r), ∫⁻ τ in Ioo (0 : ℝ) ((Real.sqrt 2 * r) ^ 2),
          ENNReal.ofReal (spatialGradNormSq v x τ) := by
      have hsq2 : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
      have hle_ball : ball x₀ r ⊆ ball x₀ (Real.sqrt 2 * r) :=
        ball_subset_ball (by
          have : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
          nlinarith)
      rw [hsq2]
      refine (lintegral_mono_set hle_ball).trans
        (setLIntegral_mono' measurableSet_ball fun x _ ↦ ?_)
      exact setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ by
        simp only [G, indicator_of_mem (mem_Ioi.mpr hτ.1), le_rfl]
    have hcarl := mul_le_mul_right (le_caloricCarlesonSeminorm_sq (α := -β) (u := v) x₀ hsqrt2r)
      (ENNReal.ofReal ((Real.sqrt 2 * r) ^ (n - 2 * β)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hsqrt2r.le _), ← Real.rpow_add hsqrt2r,
      show n - 2 * β + -(2 * -β + (finrank ℝ E : ℝ)) = 0 by dsimp [n]; ring,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hcarl
    exact h1.trans hcarl
  have hbox_sum : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanNeg β v) x t * t ^ (-β)) ≤
      ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * caloricCarlesonSeminorm (-β) v ^ 2 := by
    have hinner_x (x : E) : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanNeg β v) x t * t ^ (-β)) ≤
        ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ ^ 2 * 2) *
          (ENNReal.ofReal (K_beta ^ 2) * (∫⁻ τ in Ioo (0 : ℝ) (2 * r ^ 2), G x τ) +
            ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β))) := by
      have hm_far : Measurable (fun t : ℝ ↦
          ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β))) :=
        ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
      calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ ^ 2 * 2) *
            (ENNReal.ofReal K_beta * (∫⁻ τ in Ioo t (2 * r ^ 2),
                ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1) * τ ^ (1 / 2 : ℝ)) *
                  G x τ) +
              ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β))) :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hpt_split x ht.1 ht.2
        _ = ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ ^ 2 * 2) *
              (ENNReal.ofReal K_beta * (∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ τ in Ioo t (2 * r ^ 2),
                  ENNReal.ofReal (t ^ (-(β + 1) / 2) * (τ - t) ^ (β / 2 - 1) * τ ^ (1 / 2 : ℝ)) *
                    G x τ) +
                ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
                  ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hm_far,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            refine mul_le_mul_right (add_le_add_left ?_ _) _
            refine (mul_le_mul_right (hnear_int x) _).trans_eq ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul hKb.le, ← sq]
    calc _ ≤ ∫⁻ x in ball x₀ r, ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ ^ 2 * 2) *
          (ENNReal.ofReal (K_beta ^ 2) * (∫⁻ τ in Ioo (0 : ℝ) (2 * r ^ 2), G x τ) +
            ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β))) :=
          setLIntegral_mono' measurableSet_ball fun x _ ↦ hinner_x x
      _ = ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ ^ 2 * 2) *
            (ENNReal.ofReal (K_beta ^ 2) *
                (∫⁻ x in ball x₀ r, ∫⁻ τ in Ioo (0 : ℝ) (2 * r ^ 2), G x τ) +
              ∫⁻ _ in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
                ENNReal.ofReal (4 * A ^ 2 * r ^ (-2 : ℝ) * t ^ (-β))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ ^ 2 * 2) *
            (ENNReal.ofReal (K_beta ^ 2) *
                (ENNReal.ofReal ((Real.sqrt 2 * r) ^ (n - 2 * β)) *
                  caloricCarlesonSeminorm (-β) v ^ 2) +
              ENNReal.ofReal (4 * ω / (1 - β) * C_CC ^ 2 * r ^ (n - 2 * β)) *
                caloricCarlesonSeminorm (-β) v ^ 2) :=
          mul_le_mul_right (add_le_add (mul_le_mul_right hbox_v _) hfar_int) _
      _ = _ := by
          have h1mβ : 0 < 1 - β := by linarith
          rw [← mul_assoc (ENNReal.ofReal (K_beta ^ 2)), ← add_mul, ← mul_assoc,
            ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            Real.mul_rpow (Real.sqrt_nonneg 2) hr.le]
          congr 2; dsimp [C_sq]; ring
  calc ENNReal.ofReal (r ^ (-(2 * -β + n))) * ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanNeg β v) x t * t ^ (-β))
    _ ≤ ENNReal.ofReal (r ^ (-(2 * -β + n))) *
          (ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * caloricCarlesonSeminorm (-β) v ^ 2) :=
        mul_le_mul_right hbox_sum _
    _ = ENNReal.ofReal C_sq * caloricCarlesonSeminorm (-β) v ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        congr 2
        have hrp : r ^ (-(2 * -β + n)) * r ^ (n - 2 * β) = 1 := by
          rw [← Real.rpow_add hr, show -(2 * -β + n) + (n - 2 * β) = 0 by ring, Real.rpow_zero]
        linear_combination C_sq * hrp

/-- **Converse parabolic Balakrishnan Carleson bound for `caloricBalakrishnanOp (-α)`**
(`\label{thm:uhc-caloric-trace}`(ii)): for `α ∈ (-1, 1)`, there exists `C > 0` depending only on
`(E, α)` such that for every caloric function `v` on `E × (0, ∞)`,
`scaledCaloricCarlesonSeminorm α (caloricBalakrishnanOp (-α) v) ≤
  ENNReal.ofReal C * caloricCarlesonSeminorm α v`. -/
theorem scaledCaloricCarlesonSeminorm_caloricBalakrishnanOp_neg_le [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace v →
      scaledCaloricCarlesonSeminorm α (caloricBalakrishnanOp (-α) v) ≤
        ENNReal.ofReal C * caloricCarlesonSeminorm α v := by
  by_cases hpos : 0 < α
  · exact scaledCaloricCarlesonSeminorm_caloricBalakrishnanOp_neg_le_of_pos hpos hα_lt
  · by_cases hneg : α < 0
    · have h := scaledCaloricCarlesonSeminorm_caloricBalakrishnanOp_neg_le_of_neg
        (E := E) (β := -α) (by linarith) (by linarith)
      rwa [neg_neg] at h
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0
      exact ⟨1, one_pos, fun {v} _ ↦ by simp [scaledCaloricCarlesonSeminorm_zero_param]⟩

/-- **Converse parabolic Balakrishnan Carleson seminorm equivalence on `CB(E × (0, ∞))`**
(`\label{thm:uhc-caloric-trace}`(ii)): for `α ∈ (-1, 1)`, there exists `C > 0` depending only on
`(E, α)` such that for every `u ∈ CB(E × (0, ∞))`,
`scaledCaloricCarlesonSeminorm α u ≤ ENNReal.ofReal C * caloricBalakrishnanSeminorm α u`. -/
theorem scaledCaloricCarlesonSeminorm_le_caloricBalakrishnanSeminorm [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, MemCaloricBloch u →
      scaledCaloricCarlesonSeminorm α u ≤ ENNReal.ofReal C * caloricBalakrishnanSeminorm α u := by
  obtain ⟨C, hC, hconv⟩ := scaledCaloricCarlesonSeminorm_caloricBalakrishnanOp_neg_le
    (E := E) hα_gt hα_lt
  refine ⟨C, hC, fun {u} hu ↦ ?_⟩
  have hv_cal : IsCaloricOnUpperHalfSpace (caloricBalakrishnanOp α u) :=
    isCaloricOnUpperHalfSpace_caloricBalakrishnanOp_of_memCaloricBloch hα_gt hα_lt hu
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ (caloricBlochSeminorm u).toReal * τ ^ (((0 : ℝ) - 1) / 2) :=
    fun y {τ} hτ ↦ by
      have h1 := (ENNReal.ofReal_le_iff_le_toReal hu.2.ne).mp
        (le_caloricBlochSeminorm (u := u) y hτ)
      rw [spatialGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at h1
      have hpow : τ ^ (((0 : ℝ) - 1) / 2) = (Real.sqrt τ)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]; congr 1; ring
      rw [hpow, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.sqrt_pos.mpr hτ)).mpr (by linarith)
  have heq : scaledCaloricCarlesonSeminorm α u =
      scaledCaloricCarlesonSeminorm α (caloricBalakrishnanOp (-α) (caloricBalakrishnanOp α u)) := by
    rw [scaledCaloricCarlesonSeminorm_def, scaledCaloricCarlesonSeminorm_def]
    congr 1
    refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
    congr 1
    refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [spatialGradNormSq_def, spatialGradNormSq_def,
      fderiv_caloricBalakrishnanOp_neg_caloricBalakrishnanOp hα_gt hα_lt zero_lt_one (by linarith)
        ENNReal.toReal_nonneg hu.1 hgrad x ht.1]
  rw [heq, caloricBalakrishnanSeminorm_def]
  exact hconv hv_cal


end ConverseCarleson

end MeasureTheory
