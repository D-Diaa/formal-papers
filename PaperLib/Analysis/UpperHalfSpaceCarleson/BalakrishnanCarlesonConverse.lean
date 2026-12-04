module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.BalakrishnanCarleson

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Converse Balakrishnan Carleson Equivalence and Harmonic Inclusion Chain

This module completes Lemma `\label{lem:uhc-balakrishnan}`(ii) and proves the harmonic Carleson
inclusion chain of Proposition `\label{prop:uhc-qspace-carleson}`(ii) on an arbitrary
finite-dimensional real inner product space `E`:

1. **Converse Balakrishnan Carleson bound for all `α ∈ (-1, 1)`**:
   - `scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le`: for every harmonic `v` on
     `E × (0, ∞)`, `scaledHarmonicCarlesonSeminorm α (balakrishnanOp (-α) v) ≤
     C(E, α) * harmonicCarlesonSeminorm α v`.
   - `scaledHarmonicCarlesonSeminorm_le_balakrishnanCarlesonSeminorm`: for every
     `u ∈ HB(E × (0, ∞))`, `scaledHarmonicCarlesonSeminorm α u ≤
     C(E, α) * balakrishnanCarlesonSeminorm α u`.
   - `memScaledHarmonicCarleson_iff_memHarmonicCarleson_balakrishnanOp`: for `u ∈ HB(E × (0, ∞))`,
     `MemScaledHarmonicCarleson α u ↔ MemHarmonicCarleson α (balakrishnanOp α u)`.
2. **Nested harmonic Carleson inclusion chain** (`\label{prop:uhc-qspace-carleson}`(ii)):
   - `MemScaledHarmonicCarleson.mono`: monotonicity `ℋ^{γ, 2} ⊆ ℋ^{α, 2}` for `γ ≤ α`.
   - `memScaledHarmonicCarleson_inclusion_chain`: for `0 < β < 1`,
     `ℋ^{-1, 2} ⊆ ℋ^{-β, 2} ⊆ H^{0, 2} (HMO) ⊆ ℋ^{β, 2} = HB`.

## Main declarations

* `MeasureTheory.scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le`,
  `MeasureTheory.scaledHarmonicCarlesonSeminorm_le_balakrishnanCarlesonSeminorm`,
  `MeasureTheory.memScaledHarmonicCarleson_iff_memHarmonicCarleson_balakrishnanOp`.
* `MeasureTheory.MemScaledHarmonicCarleson.mono`,
  `MeasureTheory.memScaledHarmonicCarleson_inclusion_chain`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma ennrpow_sq_half_bcc (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_half_eq_sqrt_bcc {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← Real.sqrt_eq_rpow]

private lemma add_two_sq_le_bcc (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  by_cases ha : a = ⊤
  · subst ha; simp
  by_cases hb : b = ⊤
  · subst hb; simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  have h : ((a + b : ℝ≥0) : ℝ) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2) : ℝ) := by
    push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast h

private lemma lintegral_mul_sq_le_bcc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * (∫⁻ a, g a ^ 2 ∂μ) := by
  have h := pow_le_pow_left'
    (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg) 2
  rw [mul_pow] at h
  have hpow (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simpa only [Pi.mul_apply, ENNReal.rpow_two, hpow] using h

private lemma measurable_indicator_of_continuousOn_isOpen_bcc {α β : Type*} [TopologicalSpace α]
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

private lemma lintegral_Ioo_rpow_bcc {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ p) = ENNReal.ofReal (r ^ (p + 1) / (p + 1)) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hintOn : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioo 0 r) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hint
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_Ici_rpow_bcc {p r : ℝ} (hp : p < -1) (hr : 0 < r) :
    ∫⁻ s in Ici r, ENNReal.ofReal (s ^ p) = ENNReal.ofReal (r ^ (p + 1) / (-(p + 1))) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hintOn : IntegrableOn (fun s : ℝ ↦ s ^ p) (Ioi r) volume :=
    integrableOn_Ioi_rpow_of_lt hp hr
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      Real.rpow_nonneg (lt_trans hr hs).le _)]
  congr 1
  rw [integral_Ioi_rpow_of_lt hp hr, neg_div, div_neg]

private lemma lintegral_Ioo_add_left_shift (t r : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo (0 : ℝ) r, g (t + s) = ∫⁻ τ in Ioo t (t + r), g τ := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have heq : (fun s : ℝ ↦ (Ioo (0 : ℝ) r).indicator (fun s ↦ g (t + s)) s) =
      fun s : ℝ ↦ (Ioo t (t + r)).indicator g (t + s) := by
    ext s; by_cases hs : s ∈ Ioo (0 : ℝ) r
    · have hts : t + s ∈ Ioo t (t + r) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp [hs, hts]
    · have hts : t + s ∉ Ioo t (t + r) := fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hs, hts]
  rw [heq, lintegral_add_left_eq_self]

private lemma lintegral_Ioi_add_left_shift (t : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), g (t + s) = ∫⁻ τ in Ioi t, g τ := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have heq : (fun s : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun s ↦ g (t + s)) s) =
      fun s : ℝ ↦ (Ioi t).indicator g (t + s) := by
    ext s; by_cases hs : s ∈ Ioi (0 : ℝ)
    · have hts : t + s ∈ Ioi t := by simp only [mem_Ioi] at hs ⊢; linarith
      simp [hs, hts]
    · have hts : t + s ∉ Ioi t := fun h ↦ hs (by simp only [mem_Ioi] at h ⊢; linarith)
      simp [hs, hts]
  rw [heq, lintegral_add_left_eq_self]

private lemma lintegral_Ioi_rpow_mul_add_rpow {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((t + s) ^ (-(a + b)) * s ^ (a - 1)) =
      ENNReal.ofReal (t ^ (-b) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by
  have hint := integrableOn_rpow_mul_add_rpow_Ioi ha hb ht
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp hs]) _)
        (Real.rpow_nonneg (mem_Ioi.mp hs).le _)),
    integral_rpow_mul_add_rpow_Ioi ha hb ht]

private lemma lintegral_Ioo_rpow_mul_sub_rpow {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) :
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

/-! ### 1. Converse Balakrishnan Carleson bound for `α ∈ (-1, 1)` -/

section ConverseCarleson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma norm_fderiv_le_of_harmonicCarlesonSeminorm (α : ℝ) {v : E → ℝ → ℝ}
    (hv : IsHarmonicOnUpperHalfSpace v) (htop : harmonicCarlesonSeminorm α v ≠ ⊤)
    (y : E) {τ : ℝ} (hτ : 0 < τ) :
    ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, τ))‖ ≤
      (Real.sqrt ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 2 * α + 2) /
          volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)) *
        (harmonicCarlesonSeminorm α v).toReal) * τ ^ (α - 1) := by
  have h1 := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hv y hτ
  rw [sqrt_totalGradNormSq, ← ENNReal.ofReal_toReal htop,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hτ.le _))] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  linarith

/-- Converse Balakrishnan Carleson bound for `α ∈ (0, 1)`:
`‖(-Δ)^{α/2} v‖_{ℋ^{α, 2}} ≤ C(E, α) ‖v‖_{H^{α, 2}}`. -/
private lemma scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le_of_pos {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : E → ℝ → ℝ}, IsHarmonicOnUpperHalfSpace v →
      scaledHarmonicCarlesonSeminorm α (balakrishnanOp (-α) v) ≤
        ENNReal.ofReal C * harmonicCarlesonSeminorm α v := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set V : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C_HC : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * n + 2 * α + 2) / V)
  have hCHC : 0 < C_HC := Real.sqrt_pos.mpr (div_pos (by positivity) hV)
  set C_bp : ℝ := Real.Gamma (1 + α - α) / Real.Gamma (2 - α) *
    (2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
      max ((2 : ℝ) ^ (1 - α)) ((3 / 2 : ℝ) ^ (α - 1)))
  have hCbp : 0 < C_bp := by
    have hG1 : 0 < Real.Gamma (1 + α - α) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hmax : (0 : ℝ) < max ((2 : ℝ) ^ (1 - α)) ((3 / 2 : ℝ) ^ (α - 1)) :=
      lt_max_of_lt_left (by positivity)
    positivity
  set C : ℝ := Real.sqrt (ω / (2 * α)) * (C_bp * C_HC)
  refine ⟨C, by positivity, fun {v} hv ↦ ?_⟩
  by_cases htop : harmonicCarlesonSeminorm α v = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  rw [balakrishnanOp_neg (neg_lt_zero.mpr hα0), neg_neg]
  set A : ℝ := C_HC * (harmonicCarlesonSeminorm α v).toReal
  have hA : 0 ≤ A := mul_nonneg hCHC.le ENNReal.toReal_nonneg
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (α - 1) :=
    fun y {_} hτ ↦ norm_fderiv_le_of_harmonicCarlesonSeminorm α hv htop y hτ
  have hHB : harmonicBlochSeminorm (balakrishnanPos α v) ≤
      ENNReal.ofReal (C_bp * C_HC) * harmonicCarlesonSeminorm α v := by
    rw [harmonicBlochSeminorm_def]
    refine iSup₂_le fun x t ↦ iSup_le fun ht ↦ ?_
    have hnb := norm_fderiv_balakrishnanPos_le_of_grad_bound hα1 (by linarith) hA hv hgrad x ht
    rw [show α - α - 1 = -1 by ring, Real.rpow_neg_one] at hnb
    rw [sqrt_totalGradNormSq, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc t * ‖fderiv ℝ (toUpperHalfSpace (balakrishnanPos α v)) (WithLp.toLp 2 (x, t))‖
      _ ≤ t * (C_bp * A * t⁻¹) := mul_le_mul_of_nonneg_left hnb ht.le
      _ = C_bp * C_HC * (harmonicCarlesonSeminorm α v).toReal := by
          dsimp only [A]; field_simp [ht.ne']
  exact (scaledHarmonicCarlesonSeminorm_le_harmonicBlochSeminorm hα0 _).trans
    ((mul_le_mul_right hHB _).trans_eq (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]))

/-- Converse Balakrishnan Carleson bound for `α = -β ∈ (-1, 0)`:
`‖(-Δ)^{-β/2} v‖_{ℋ^{-β, 2}} ≤ C(E, β) ‖v‖_{H^{-β, 2}}`. -/
private lemma scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le_of_neg {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : E → ℝ → ℝ}, IsHarmonicOnUpperHalfSpace v →
      scaledHarmonicCarlesonSeminorm (-β) (balakrishnanOp (-(-β)) v) ≤
        ENNReal.ofReal C * harmonicCarlesonSeminorm (-β) v := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set V : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C_HC : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * n + 2 * (-β) + 2) / V)
  have hCHC : 0 < C_HC := Real.sqrt_pos.mpr (div_pos (by positivity) hV)
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  set K_beta : ℝ := Real.Gamma β * Real.Gamma (1 - β)
  have hKb : 0 < K_beta := mul_pos hGβ hG1β
  set C_sq : ℝ := (Real.Gamma β)⁻¹ ^ 2 * 2 *
    (K_beta ^ 2 * (2 : ℝ) ^ (n - 2 * β) + ω / (2 - 2 * β) * C_HC ^ 2)
  have hC_sq : 0 < C_sq := by
    have h1 : 0 < K_beta ^ 2 * (2 : ℝ) ^ (n - 2 * β) := by positivity
    have h2 : 0 < ω / (2 - 2 * β) * C_HC ^ 2 := by
      have : 0 < 2 - 2 * β := by linarith
      positivity
    positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq, fun {v} hv ↦ ?_⟩
  by_cases htop : harmonicCarlesonSeminorm (-β) v = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hC_sq)).ne']; exact le_top
  rw [neg_neg, balakrishnanOp_pos hβ0]
  suffices hsq : scaledHarmonicCarlesonSeminorm (-β) (balakrishnanNeg β v) ^ 2 ≤
      ENNReal.ofReal C_sq * harmonicCarlesonSeminorm (-β) v ^ 2 by
    have h := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ennrpow_sq_half_bcc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_bcc,
      ofReal_rpow_half_eq_sqrt_bcc hC_sq.le] at h
  set A : ℝ := C_HC * (harmonicCarlesonSeminorm (-β) v).toReal
  have hA : 0 ≤ A := mul_nonneg hCHC.le ENNReal.toReal_nonneg
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (-β - 1) :=
    fun y {_} hτ ↦ norm_fderiv_le_of_harmonicCarlesonSeminorm (-β) hv htop y hτ
  -- Measurability of `(Ioi 0).indicator (fun τ ↦ ENNReal.ofReal (totalGradNormSq v x τ * τ))`
  set G : E → ℝ → ℝ≥0∞ := fun x τ ↦
    (Ioi (0 : ℝ)).indicator (fun σ ↦ ENNReal.ofReal (totalGradNormSq v x σ * σ)) τ
  have hG_meas : Measurable (Function.uncurry G) := by
    have hU : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Ioi
    have hfd_c : ContinuousOn (fderiv ℝ (toUpperHalfSpace v)) (upperHalfSpaceSet E) :=
      (hv.contDiffOn : ContDiffOn ℝ 2 (toUpperHalfSpace v) (upperHalfSpaceSet E))
        |>.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)
    have hcont : ContinuousOn (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq v p.1 p.2 * p.2))
        (univ ×ˢ Ioi (0 : ℝ)) := by
      have hnorm : ContinuousOn (fun p : E × ℝ ↦
          ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (p.1, p.2))‖ ^ 2 * p.2)
          (univ ×ˢ Ioi (0 : ℝ)) :=
        (((hfd_c.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
          fun (p : E × ℝ) (hp : p ∈ univ ×ˢ Ioi (0 : ℝ)) ↦
            mem_upperHalfSpaceSet_iff.mpr hp.2).norm).pow 2).mul continuous_snd.continuousOn
      exact ENNReal.continuous_ofReal.comp_continuousOn hnorm
    have heq : Function.uncurry G =
        (univ ×ˢ Ioi (0 : ℝ)).indicator
          (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq v p.1 p.2 * p.2)) := by
      ext p; by_cases hp : 0 < p.2 <;> simp [G, hp, Function.uncurry]
    rw [heq]
    exact measurable_indicator_of_continuousOn_isOpen_bcc hU hcont
  rw [scaledHarmonicCarlesonSeminorm_sq_le_iff]
  intro x₀ r hr
  -- Pointwise split at `(x, t) ∈ B(x₀, r) × (0, r)` into `s ∈ (0, r)` and `s ∈ [r, ∞)`
  have hpt_split (x : E) {t : ℝ} (ht0 : 0 < t) (htr : t < r) :
      ENNReal.ofReal (totalGradNormSq (balakrishnanNeg β v) x t * t ^ (1 + 2 * (-β))) ≤
        ENNReal.ofReal ((Real.Gamma β)⁻¹ ^ 2 * 2) *
          (ENNReal.ofReal K_beta *
              (∫⁻ τ in Ioo t (2 * r),
                ENNReal.ofReal (t ^ (-β) * (τ - t) ^ (β - 1)) * G x τ) +
            ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β))) := by
    have hfd := (hasFDerivAt_balakrishnanNeg hβ0 (by linarith) hA hv hgrad x ht0).fderiv
    have hnorm_le : ‖fderiv ℝ (toUpperHalfSpace (balakrishnanNeg β v)) (WithLp.toLp 2 (x, t))‖ ≤
        (Real.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ),
          s ^ (β - 1) * ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖ := by
      rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGβ.le)]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
        (inv_nonneg.mpr hGβ.le)
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _)]
    have hlin_le : ENNReal.ofReal
        ‖fderiv ℝ (toUpperHalfSpace (balakrishnanNeg β v)) (WithLp.toLp 2 (x, t))‖ ≤
        ENNReal.ofReal (Real.Gamma β)⁻¹ *
          ((∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (β - 1) *
              ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖)) +
            (∫⁻ s in Ici r, ENNReal.ofReal (s ^ (β - 1) *
              ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖))) := by
      refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hGβ.le)]
      refine mul_le_mul_right ?_ _
      have hint_to_lin : ENNReal.ofReal (∫ s in Ioi (0 : ℝ),
            s ^ (β - 1) * ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖) ≤
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
            (s ^ (β - 1) * ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖) := by
        calc _ ≤ ‖∫ s in Ioi (0 : ℝ),
                s ^ (β - 1) * ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖‖ₑ := by
              rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
          _ ≤ ∫⁻ s in Ioi (0 : ℝ),
                ‖s ^ (β - 1) * ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
          _ = _ := setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
              Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _)
                (norm_nonneg _))
      refine hint_to_lin.trans ?_
      have hcov : Ioi (0 : ℝ) ⊆ Ioo 0 r ∪ Ici r := fun s hs ↦ by
        rcases lt_or_ge s r with hsr | hrs
        · exact Or.inl ⟨hs, hsr⟩
        · exact Or.inr hrs
      exact (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
    -- Near piece: shift `τ = t + s` and apply Cauchy–Schwarz with `(τ - t)^{(β-1)/2} τ^{-1/2}`
    have hnear : ENNReal.ofReal (t ^ (1 - 2 * β)) *
          (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (β - 1) *
            ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖)) ^ 2 ≤
        ENNReal.ofReal K_beta *
          ∫⁻ τ in Ioo t (2 * r), ENNReal.ofReal (t ^ (-β) * (τ - t) ^ (β - 1)) * G x τ := by
      have hshift : ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (β - 1) *
            ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖) ≤
          ∫⁻ τ in Ioo t (2 * r), ENNReal.ofReal ((τ - t) ^ (β - 1) *
            ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, τ))‖) := by
        have h1 : ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (β - 1) *
              ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖) =
            ∫⁻ τ in Ioo t (t + r), ENNReal.ofReal ((τ - t) ^ (β - 1) *
              ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, τ))‖) := by
          have heq := lintegral_Ioo_add_left_shift t r (fun τ ↦
            ENNReal.ofReal ((τ - t) ^ (β - 1) *
              ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, τ))‖))
          simpa only [add_sub_cancel_left] using heq
        rw [h1]
        exact lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))
      set f_cs : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal ((τ - t) ^ ((β - 1) / 2) * τ ^ (-1 / 2 : ℝ))
      set g_cs : ℝ → ℝ≥0∞ := fun τ ↦
        ENNReal.ofReal ((τ - t) ^ ((β - 1) / 2)) * (G x τ) ^ (1 / 2 : ℝ)
      have hf_meas : Measurable f_cs :=
        (((measurable_id.sub_const t).pow_const _).mul (measurable_id.pow_const _)).ennreal_ofReal
      have hg_meas : Measurable g_cs :=
        (((measurable_id.sub_const t).pow_const _).ennreal_ofReal).mul
          ((hG_meas.comp (measurable_const.prodMk measurable_id)).pow_const _)
      have hprod : ∀ τ ∈ Ioo t (2 * r),
          ENNReal.ofReal ((τ - t) ^ (β - 1) *
              ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, τ))‖) =
            f_cs τ * g_cs τ := fun τ hτ ↦ by
        have hτ0 : 0 < τ := lt_trans ht0 hτ.1
        have hτt : 0 < τ - t := sub_pos.mpr hτ.1
        have hGτ : (G x τ) ^ (1 / 2 : ℝ) =
            ENNReal.ofReal (‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, τ))‖ *
              τ ^ (1 / 2 : ℝ)) := by
          simp only [G, indicator_of_mem (mem_Ioi.mpr hτ0)]
          rw [ofReal_rpow_half_eq_sqrt_bcc (mul_nonneg (totalGradNormSq_nonneg v x τ) hτ0.le),
            Real.sqrt_mul (totalGradNormSq_nonneg v x τ), sqrt_totalGradNormSq, Real.sqrt_eq_rpow]
        dsimp only [f_cs, g_cs]
        rw [hGτ, ← ENNReal.ofReal_mul (Real.rpow_nonneg hτt.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hτt.le _) (Real.rpow_nonneg hτ0.le _))]
        congr 1
        have h1 : (τ - t) ^ ((β - 1) / 2) * (τ - t) ^ ((β - 1) / 2) = (τ - t) ^ (β - 1) := by
          rw [← Real.rpow_add hτt]; congr 1; ring
        have h2 : τ ^ (-1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hτ0, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.rpow_zero]
        calc (τ - t) ^ (β - 1) * ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, τ))‖
          _ = ((τ - t) ^ ((β - 1) / 2) * (τ - t) ^ ((β - 1) / 2)) *
                (τ ^ (-1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ)) *
                ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, τ))‖ := by rw [h1, h2, mul_one]
          _ = _ := by ring
      have hcs := lintegral_mul_sq_le_bcc (volume.restrict (Ioo t (2 * r)))
        hf_meas.aemeasurable hg_meas.aemeasurable
      have hf2 : ∫⁻ τ in Ioo t (2 * r), f_cs τ ^ 2 ≤
          ENNReal.ofReal (t ^ (β - 1) * K_beta) := by
        calc ∫⁻ τ in Ioo t (2 * r), f_cs τ ^ 2
          _ ≤ ∫⁻ τ in Ioi t, f_cs τ ^ 2 := lintegral_mono_set Ioo_subset_Ioi_self
          _ = ∫⁻ s in Ioi (0 : ℝ), f_cs (t + s) ^ 2 := (lintegral_Ioi_add_left_shift t _).symm
          _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((t + s) ^ (-(β + (1 - β))) * s ^ (β - 1)) := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
              have hs0 : 0 < s := mem_Ioi.mp hs
              have hts : 0 < t + s := by linarith
              dsimp only [f_cs]
              rw [add_sub_cancel_left, ← ENNReal.ofReal_pow (by positivity), mul_pow,
                ← Real.rpow_natCast (s ^ _), ← Real.rpow_natCast ((t + s) ^ _), Nat.cast_ofNat,
                ← Real.rpow_mul hs0.le, ← Real.rpow_mul hts.le]
              congr 1
              rw [show (β - 1) / 2 * 2 = β - 1 by ring,
                show (-1 / 2 : ℝ) * 2 = -(β + (1 - β)) by ring, mul_comm]
          _ = ENNReal.ofReal (t ^ (-(1 - β)) *
                (Real.Gamma β * Real.Gamma (1 - β) / Real.Gamma (β + (1 - β)))) :=
              lintegral_Ioi_rpow_mul_add_rpow hβ0 (by linarith) ht0
          _ = ENNReal.ofReal (t ^ (β - 1) * K_beta) := by
              congr 1
              rw [show β + (1 - β) = 1 by ring, Real.Gamma_one, div_one,
                show -(1 - β) = β - 1 by ring]
      have hg2 : ∫⁻ τ in Ioo t (2 * r), g_cs τ ^ 2 =
          ∫⁻ τ in Ioo t (2 * r), ENNReal.ofReal ((τ - t) ^ (β - 1)) * G x τ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have hτt : 0 < τ - t := sub_pos.mpr hτ.1
        dsimp only [g_cs]
        rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hτt.le _),
          ← Real.rpow_natCast ((τ - t) ^ _), Nat.cast_ofNat, ← Real.rpow_mul hτt.le,
          show (β - 1) / 2 * 2 = β - 1 by ring,
          show ((G x τ) ^ (1 / 2 : ℝ)) ^ 2 = G x τ by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num]
      calc ENNReal.ofReal (t ^ (1 - 2 * β)) *
            (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (β - 1) *
              ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖)) ^ 2
        _ ≤ ENNReal.ofReal (t ^ (1 - 2 * β)) *
              (∫⁻ τ in Ioo t (2 * r), f_cs τ * g_cs τ) ^ 2 := by
            refine mul_le_mul_right (pow_le_pow_left' (hshift.trans_eq ?_) 2) _
            exact setLIntegral_congr_fun measurableSet_Ioo hprod
        _ ≤ ENNReal.ofReal (t ^ (1 - 2 * β)) *
              (ENNReal.ofReal (t ^ (β - 1) * K_beta) *
                ∫⁻ τ in Ioo t (2 * r), ENNReal.ofReal ((τ - t) ^ (β - 1)) * G x τ) := by
            refine mul_le_mul_right (hcs.trans ?_) _
            rw [hg2]
            exact mul_le_mul_left hf2 _
        _ = ENNReal.ofReal K_beta *
              ∫⁻ τ in Ioo t (2 * r), ENNReal.ofReal (t ^ (-β) * (τ - t) ^ (β - 1)) * G x τ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
            have ht_exp : t ^ (1 - 2 * β) * (t ^ (β - 1) * K_beta) = K_beta * t ^ (-β) := by
              have h1 : t ^ (1 - 2 * β) * t ^ (β - 1) = t ^ (-β) := by
                rw [← Real.rpow_add ht0]; congr 1; ring
              calc t ^ (1 - 2 * β) * (t ^ (β - 1) * K_beta)
                _ = K_beta * (t ^ (1 - 2 * β) * t ^ (β - 1)) := by ring
                _ = _ := by rw [h1]
            rw [ht_exp, ENNReal.ofReal_mul hKb.le, mul_assoc,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
    -- Far piece: `s ∈ [r, ∞)` bounded by `A * s^{-2}`
    have hfar : ENNReal.ofReal (t ^ (1 - 2 * β)) *
          (∫⁻ s in Ici r, ENNReal.ofReal (s ^ (β - 1) *
            ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖)) ^ 2 ≤
        ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β)) := by
      have hlin_far : ∫⁻ s in Ici r, ENNReal.ofReal (s ^ (β - 1) *
            ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖) ≤
          ENNReal.ofReal (A * r ^ (-1 : ℝ)) := by
        calc _ ≤ ∫⁻ s in Ici r, ENNReal.ofReal A * ENNReal.ofReal (s ^ (-2 : ℝ)) := by
              refine setLIntegral_mono' measurableSet_Ici fun s hs ↦ ?_
              have hs0 : 0 < s := lt_of_lt_of_le hr hs
              rw [← ENNReal.ofReal_mul hA]
              refine ENNReal.ofReal_le_ofReal ?_
              have hbd := hgrad x (show 0 < t + s by linarith)
              have hts : (t + s) ^ (-β - 1) ≤ s ^ (-β - 1) :=
                Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by linarith)
              have hsp : s ^ (β - 1) * s ^ (-β - 1) = s ^ (-2 : ℝ) := by
                rw [← Real.rpow_add hs0]; congr 1; ring
              calc s ^ (β - 1) * ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖
                _ ≤ s ^ (β - 1) * (A * s ^ (-β - 1)) :=
                    mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hts hA))
                      (Real.rpow_nonneg hs0.le _)
                _ = A * (s ^ (β - 1) * s ^ (-β - 1)) := by ring
                _ = _ := by rw [hsp]
          _ = ENNReal.ofReal A * ENNReal.ofReal (r ^ (-2 + 1 : ℝ) / (-(-2 + 1 : ℝ))) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_Ici_rpow_bcc (by norm_num) hr]
          _ = ENNReal.ofReal (A * r ^ (-1 : ℝ)) := by
              rw [← ENNReal.ofReal_mul hA]; congr 1; norm_num
      have hsq_far := mul_le_mul_right (pow_le_pow_left' hlin_far 2)
        (ENNReal.ofReal (t ^ (1 - 2 * β)))
      rw [← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)] at hsq_far
      refine hsq_far.trans_eq ?_
      congr 1
      rw [mul_pow, ← Real.rpow_natCast (r ^ (-1 : ℝ)) 2, Nat.cast_ofNat, ← Real.rpow_mul hr.le]
      norm_num; ring
    have hsq_all := pow_le_pow_left' hlin_le 2
    rw [← ENNReal.ofReal_pow (norm_nonneg _), mul_pow,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hGβ.le)] at hsq_all
    calc ENNReal.ofReal (totalGradNormSq (balakrishnanNeg β v) x t * t ^ (1 + 2 * (-β)))
      _ = ENNReal.ofReal (t ^ (1 - 2 * β)) *
            ENNReal.ofReal (‖fderiv ℝ (toUpperHalfSpace (balakrishnanNeg β v))
              (WithLp.toLp 2 (x, t))‖ ^ 2) := by
          rw [totalGradNormSq_def, show 1 + 2 * (-β) = 1 - 2 * β by ring, mul_comm,
            ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
      _ ≤ ENNReal.ofReal (t ^ (1 - 2 * β)) *
            (ENNReal.ofReal ((Real.Gamma β)⁻¹ ^ 2) *
              (2 * ((∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (β - 1) *
                  ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖)) ^ 2 +
                (∫⁻ s in Ici r, ENNReal.ofReal (s ^ (β - 1) *
                  ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖)) ^ 2))) :=
          mul_le_mul_right (hsq_all.trans (mul_le_mul_right (add_two_sq_le_bcc _ _) _)) _
      _ = ENNReal.ofReal ((Real.Gamma β)⁻¹ ^ 2 * 2) *
            (ENNReal.ofReal (t ^ (1 - 2 * β)) *
                (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (β - 1) *
                  ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖)) ^ 2 +
              ENNReal.ofReal (t ^ (1 - 2 * β)) *
                (∫⁻ s in Ici r, ENNReal.ofReal (s ^ (β - 1) *
                  ‖fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t + s))‖)) ^ 2) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_ofNat, mul_add]
          ring
      _ ≤ _ := mul_le_mul_right (add_le_add hnear hfar) _
  -- Swap `(t, τ)` on the near integral for each fixed `x`
  have hnear_swap (x : E) :
      ∫⁻ t in Ioo (0 : ℝ) r, ∫⁻ τ in Ioo t (2 * r),
          ENNReal.ofReal (t ^ (-β) * (τ - t) ^ (β - 1)) * G x τ ≤
        ENNReal.ofReal K_beta * ∫⁻ τ in Ioo (0 : ℝ) (2 * r), G x τ := by
    set K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      {q : ℝ × ℝ | q.1 < q.2}.indicator
        (fun q ↦ ENNReal.ofReal (q.1 ^ (-β) * (q.2 - q.1) ^ (β - 1)) * G x q.2) p
    have hK_meas : Measurable K := by
      have hset : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
        measurableSet_lt measurable_fst measurable_snd
      have hf : Measurable (fun q : ℝ × ℝ ↦
          ENNReal.ofReal (q.1 ^ (-β) * (q.2 - q.1) ^ (β - 1)) * G x q.2) :=
        (((measurable_fst.pow_const _).mul
          ((measurable_snd.sub measurable_fst).pow_const _)).ennreal_ofReal).mul
          (hG_meas.comp (measurable_const.prodMk measurable_snd))
      exact hf.indicator hset
    calc ∫⁻ t in Ioo (0 : ℝ) r, ∫⁻ τ in Ioo t (2 * r),
            ENNReal.ofReal (t ^ (-β) * (τ - t) ^ (β - 1)) * G x τ
      _ = ∫⁻ t in Ioo (0 : ℝ) r, ∫⁻ τ in Ioo (0 : ℝ) (2 * r), K (t, τ) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun τ ↦ ?_
          by_cases h1 : t < τ ∧ τ < 2 * r
          · have h2 : 0 < τ ∧ τ < 2 * r := ⟨lt_trans ht.1 h1.1, h1.2⟩
            simp [K, mem_Ioo, h1, h2]
          · by_cases h2 : 0 < τ ∧ τ < 2 * r
            · have hlt : ¬ t < τ := fun h ↦ h1 ⟨h, h2.2⟩
              simp [K, mem_Ioo, h2, hlt]
            · simp [K, mem_Ioo, h1, h2]
      _ = ∫⁻ τ in Ioo (0 : ℝ) (2 * r), ∫⁻ t in Ioo (0 : ℝ) r, K (t, τ) :=
          lintegral_lintegral_swap hK_meas.aemeasurable
      _ ≤ ∫⁻ τ in Ioo (0 : ℝ) (2 * r), ENNReal.ofReal K_beta * G x τ := by
          refine setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ ?_
          have hsub : ∫⁻ t in Ioo (0 : ℝ) r, K (t, τ) ≤
              ∫⁻ t in Ioo (0 : ℝ) τ, ENNReal.ofReal (t ^ (-β) * (τ - t) ^ (β - 1)) * G x τ := by
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_mono fun t ↦ ?_
            by_cases ht : t ∈ Ioo (0 : ℝ) r
            · by_cases hlt : t < τ
              · simp [K, mem_Ioo, ht.1, ht.2, hlt]
              · simp [K, mem_Ioo, ht.1, ht.2, hlt]
            · simp [ht]
          refine hsub.trans_eq ?_
          have hm_t : Measurable (fun t : ℝ ↦
              ENNReal.ofReal (t ^ (-β) * (τ - t) ^ (β - 1))) :=
            ((measurable_id.pow_const _).mul
              ((measurable_const.sub measurable_id).pow_const _)).ennreal_ofReal
          rw [lintegral_mul_const _ hm_t]
          have hint_eq := lintegral_Ioo_rpow_mul_sub_rpow (a := 1 - β) (b := β) (ρ := τ)
            (by linarith) hβ0 hτ.1
          rw [show (1 - β) - 1 = -β by ring, show (1 - β) + β = 1 by ring, sub_self,
            Real.rpow_zero, one_mul, Real.Gamma_one, div_one, mul_comm (Real.Gamma (1 - β))]
            at hint_eq
          rw [hint_eq]
      _ = ENNReal.ofReal K_beta * ∫⁻ τ in Ioo (0 : ℝ) (2 * r), G x τ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Integrate over `x ∈ B(x₀, r)` and combine near + far terms
  have h2β : 0 < 2 - 2 * β := by linarith
  have hfar_box : ∫⁻ _ in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β)) ≤
      ENNReal.ofReal (ω / (2 - 2 * β) * C_HC ^ 2 * r ^ (n - 2 * β)) *
        harmonicCarlesonSeminorm (-β) v ^ 2 := by
    have htime : ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β)) =
        ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * (r ^ (2 - 2 * β) / (2 - 2 * β))) := by
      have hcongr : ∀ t ∈ Ioo (0 : ℝ) r,
          ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β)) =
            ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ)) * ENNReal.ofReal (t ^ (1 - 2 * β)) :=
        fun t _ ↦ ENNReal.ofReal_mul (by positivity)
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioo_rpow_bcc (by linarith) hr, show 1 - 2 * β + 1 = 2 - 2 * β by ring,
        ← ENNReal.ofReal_mul (by positivity)]
    rw [htime, setLIntegral_const, Measure.addHaar_ball_of_pos volume x₀ hr, ← Real.rpow_natCast r,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
      ← measureReal_def, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    have hrp : r ^ (-2 : ℝ) * r ^ (2 - 2 * β) * r ^ n = r ^ (n - 2 * β) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
    dsimp only [A]
    calc (C_HC * (harmonicCarlesonSeminorm (-β) v).toReal) ^ 2 * r ^ (-2 : ℝ) *
          (r ^ (2 - 2 * β) / (2 - 2 * β)) * (r ^ n * ω)
      _ = ω / (2 - 2 * β) * C_HC ^ 2 * (r ^ (-2 : ℝ) * r ^ (2 - 2 * β) * r ^ n) *
            (harmonicCarlesonSeminorm (-β) v).toReal ^ 2 := by ring
      _ = _ := by rw [hrp]
  have hnear_box : ∫⁻ x in ball x₀ r, ∫⁻ τ in Ioo (0 : ℝ) (2 * r), G x τ ≤
      ENNReal.ofReal ((2 * r) ^ (n - 2 * β)) * harmonicCarlesonSeminorm (-β) v ^ 2 := by
    have h2r : 0 < 2 * r := by positivity
    have hcarl := le_harmonicCarlesonSeminorm_sq (α := -β) (u := v) x₀ h2r
    have hsub : ∫⁻ x in ball x₀ r, ∫⁻ τ in Ioo (0 : ℝ) (2 * r), G x τ ≤
        ∫⁻ x in ball x₀ (2 * r), ∫⁻ τ in Ioo (0 : ℝ) (2 * r),
          ENNReal.ofReal (totalGradNormSq v x τ * τ) := by
      calc ∫⁻ x in ball x₀ r, ∫⁻ τ in Ioo (0 : ℝ) (2 * r), G x τ
        _ ≤ ∫⁻ x in ball x₀ (2 * r), ∫⁻ τ in Ioo (0 : ℝ) (2 * r), G x τ :=
            lintegral_mono_set (ball_subset_ball (by linarith))
        _ = _ := setLIntegral_congr_fun measurableSet_ball fun x _ ↦
            setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by simp [G, hτ.1]
    have hmul := mul_le_mul_right hcarl (ENNReal.ofReal ((2 * r) ^ (n - 2 * β)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2r.le _), ← Real.rpow_add h2r] at hmul
    have hexp : n - 2 * β + -(2 * -β + (finrank ℝ E : ℝ)) = 0 := by dsimp [n]; ring
    rw [hexp, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hmul
    exact hsub.trans hmul
  have hbox_all : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq (balakrishnanNeg β v) x t * t ^ (1 + 2 * (-β))) ≤
      ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * harmonicCarlesonSeminorm (-β) v ^ 2 := by
    have hinner_x (x : E) : ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (balakrishnanNeg β v) x t * t ^ (1 + 2 * (-β))) ≤
        ENNReal.ofReal ((Real.Gamma β)⁻¹ ^ 2 * 2) *
          (ENNReal.ofReal (K_beta ^ 2) * (∫⁻ τ in Ioo (0 : ℝ) (2 * r), G x τ) +
            ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β))) := by
      have hm_far : Measurable (fun t : ℝ ↦
          ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β))) :=
        (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal
      calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal ((Real.Gamma β)⁻¹ ^ 2 * 2) *
              (ENNReal.ofReal K_beta *
                  (∫⁻ τ in Ioo t (2 * r),
                    ENNReal.ofReal (t ^ (-β) * (τ - t) ^ (β - 1)) * G x τ) +
                ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β))) :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hpt_split x ht.1 ht.2
        _ = ENNReal.ofReal ((Real.Gamma β)⁻¹ ^ 2 * 2) *
              ((ENNReal.ofReal K_beta * ∫⁻ t in Ioo (0 : ℝ) r, ∫⁻ τ in Ioo t (2 * r),
                  ENNReal.ofReal (t ^ (-β) * (τ - t) ^ (β - 1)) * G x τ) +
                ∫⁻ t in Ioo (0 : ℝ) r,
                  ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hm_far,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            refine mul_le_mul_right (add_le_add_left ?_ _) _
            exact (mul_le_mul_right (hnear_swap x) _).trans_eq (by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hKb.le, sq])
    calc _ ≤ ∫⁻ x in ball x₀ r, ENNReal.ofReal ((Real.Gamma β)⁻¹ ^ 2 * 2) *
            (ENNReal.ofReal (K_beta ^ 2) * (∫⁻ τ in Ioo (0 : ℝ) (2 * r), G x τ) +
              ∫⁻ t in Ioo (0 : ℝ) r,
                ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β))) :=
          setLIntegral_mono' measurableSet_ball fun x _ ↦ hinner_x x
      _ = ENNReal.ofReal ((Real.Gamma β)⁻¹ ^ 2 * 2) *
            (ENNReal.ofReal (K_beta ^ 2) *
                (∫⁻ x in ball x₀ r, ∫⁻ τ in Ioo (0 : ℝ) (2 * r), G x τ) +
              ∫⁻ _ in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
                ENNReal.ofReal (A ^ 2 * r ^ (-2 : ℝ) * t ^ (1 - 2 * β))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ((Real.Gamma β)⁻¹ ^ 2 * 2) *
            (ENNReal.ofReal (K_beta ^ 2) *
                (ENNReal.ofReal ((2 * r) ^ (n - 2 * β)) * harmonicCarlesonSeminorm (-β) v ^ 2) +
              ENNReal.ofReal (ω / (2 - 2 * β) * C_HC ^ 2 * r ^ (n - 2 * β)) *
                harmonicCarlesonSeminorm (-β) v ^ 2) :=
          mul_le_mul_right (add_le_add (mul_le_mul_right hnear_box _) hfar_box) _
      _ = ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * harmonicCarlesonSeminorm (-β) v ^ 2 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hr.le]
          congr 2; dsimp only [C_sq]; ring
  calc ENNReal.ofReal (r ^ (-(2 * -β + n))) * _
    _ ≤ ENNReal.ofReal (r ^ (-(2 * -β + n))) *
          (ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * harmonicCarlesonSeminorm (-β) v ^ 2) :=
        mul_le_mul_right hbox_all _
    _ = ENNReal.ofReal C_sq * harmonicCarlesonSeminorm (-β) v ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        congr 2
        have hrp : r ^ (-(2 * -β + n)) * r ^ (n - 2 * β) = 1 := by
          rw [← Real.rpow_add hr, show -(2 * -β + n) + (n - 2 * β) = 0 by ring, Real.rpow_zero]
        calc r ^ (-(2 * -β + n)) * (C_sq * r ^ (n - 2 * β))
          _ = C_sq * (r ^ (-(2 * -β + n)) * r ^ (n - 2 * β)) := by ring
          _ = C_sq := by rw [hrp, mul_one]

/-- **Converse Balakrishnan Carleson bound** (`\label{lem:uhc-balakrishnan}`(ii)):
for every `α ∈ (-1, 1)`, there exists `C > 0` depending only on `(E, α)` such that for every
harmonic function `v` on `E × (0, ∞)`,
`scaledHarmonicCarlesonSeminorm α (balakrishnanOp (-α) v) ≤
  ENNReal.ofReal C * harmonicCarlesonSeminorm α v`. -/
theorem scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : E → ℝ → ℝ}, IsHarmonicOnUpperHalfSpace v →
      scaledHarmonicCarlesonSeminorm α (balakrishnanOp (-α) v) ≤
        ENNReal.ofReal C * harmonicCarlesonSeminorm α v := by
  by_cases hpos : 0 < α
  · exact scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le_of_pos hpos hα_lt
  · by_cases hneg : α < 0
    · have h := scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le_of_neg (E := E) (β := -α)
        (by linarith) (by linarith)
      rwa [neg_neg] at h
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0
      exact ⟨1, one_pos, fun {v} _ ↦ by simp [scaledHarmonicCarlesonSeminorm_zero_param]⟩

/-- **Two-sided converse equivalence `‖u‖_{ℋ^{α, 2}} ≤ C ‖u‖_{α, 2, ⋆}` on `HB(E × (0, ∞))`**
(`\label{lem:uhc-balakrishnan}`(ii)): for every `α ∈ (-1, 1)`, there exists `C > 0` depending only
on `(E, α)` such that for every `u ∈ HB(E × (0, ∞))`,
`scaledHarmonicCarlesonSeminorm α u ≤ ENNReal.ofReal C * balakrishnanCarlesonSeminorm α u`. -/
theorem scaledHarmonicCarlesonSeminorm_le_balakrishnanCarlesonSeminorm {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, MemHarmonicBloch u →
      scaledHarmonicCarlesonSeminorm α u ≤
        ENNReal.ofReal C * balakrishnanCarlesonSeminorm α u := by
  obtain ⟨C, hC, hbd⟩ := scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le (E := E) hα_gt hα_lt
  refine ⟨C, hC, fun {u} hu ↦ ?_⟩
  have hv : IsHarmonicOnUpperHalfSpace (balakrishnanOp α u) :=
    isHarmonicOnUpperHalfSpace_balakrishnanOp_of_memHarmonicBloch hα_gt hα_lt hu
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤
        (harmonicBlochSeminorm u).toReal * τ ^ ((0 : ℝ) - 1) := by
    intro y τ hτ
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hu.2.ne).mp (le_harmonicBlochSeminorm (u := u) y hτ)
    rw [sqrt_totalGradNormSq] at h1
    rw [show (0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (le_div_iff₀ hτ).mpr (by linarith)
  have hsame : scaledHarmonicCarlesonSeminorm α (balakrishnanOp (-α) (balakrishnanOp α u)) =
      scaledHarmonicCarlesonSeminorm α u := by
    rw [scaledHarmonicCarlesonSeminorm_def, scaledHarmonicCarlesonSeminorm_def]
    congr 1; refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
    congr 1; refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    congr 2; rw [totalGradNormSq_def, totalGradNormSq_def,
      fderiv_balakrishnanOp_neg_balakrishnanOp hα_gt hα_lt zero_lt_one (by linarith)
        ENNReal.toReal_nonneg hu.1 hgrad x ht.1]
  rw [← hsame, balakrishnanCarlesonSeminorm_def]
  exact hbd hv

/-- **Membership equivalence `u ∈ ℋ^{α, 2} ↔ (-Δ)^{-α/2} u ∈ H^{α, 2}` on `HB(E × (0, ∞))`**
(`\label{lem:uhc-balakrishnan}`(ii)): for `α ∈ (-1, 1)` and `u ∈ HB(E × (0, ∞))`,
`u ∈ ℋ^{α, 2}` iff `balakrishnanOp α u ∈ H^{α, 2}`. -/
theorem memScaledHarmonicCarleson_iff_memHarmonicCarleson_balakrishnanOp {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) {u : E → ℝ → ℝ} (hu : MemHarmonicBloch u) :
    MemScaledHarmonicCarleson α u ↔ MemHarmonicCarleson α (balakrishnanOp α u) := by
  obtain ⟨C₁, _, hfwd⟩ := balakrishnanCarlesonSeminorm_le_scaledHarmonicCarlesonSeminorm
    (E := E) hα_gt hα_lt
  obtain ⟨C₂, _, hrev⟩ := scaledHarmonicCarlesonSeminorm_le_balakrishnanCarlesonSeminorm
    (E := E) hα_gt hα_lt
  constructor
  · intro h
    refine ⟨isHarmonicOnUpperHalfSpace_balakrishnanOp_of_memHarmonicBloch hα_gt hα_lt hu, ?_⟩
    exact (hfwd h.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)
  · intro h
    refine ⟨hu.1, ?_⟩
    exact (hrev hu).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)

/-! ### 2. Nested harmonic Carleson inclusion chain -/

/-- Monotonicity of scaled harmonic Carleson spaces: `γ ≤ α → ℋ^{γ, 2} ⊆ ℋ^{α, 2}`. -/
theorem MemScaledHarmonicCarleson.mono {γ α : ℝ} (hγα : γ ≤ α) {u : E → ℝ → ℝ}
    (hu : MemScaledHarmonicCarleson γ u) : MemScaledHarmonicCarleson α u :=
  ⟨hu.1, (scaledHarmonicCarlesonSeminorm_le_of_le hγα u).trans_lt hu.2⟩

/-- **Nested harmonic Carleson inclusion chain** (`\label{prop:uhc-qspace-carleson}`(ii)):
for every `β ∈ (0, 1)` and `u : E → ℝ → ℝ`,
`ℋ^{-1, 2} ⊆ ℋ^{-β, 2} ⊆ H^{0, 2} (HMO) ⊆ ℋ^{β, 2} = HB`. -/
theorem memScaledHarmonicCarleson_inclusion_chain {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : E → ℝ → ℝ) :
    (MemScaledHarmonicCarleson (-1) u → MemScaledHarmonicCarleson (-β) u) ∧
    (MemScaledHarmonicCarleson (-β) u → MemHarmonicCarleson 0 u) ∧
    (MemHarmonicCarleson 0 u → MemScaledHarmonicCarleson β u) ∧
    (MemScaledHarmonicCarleson β u ↔ MemHarmonicBloch u) := by
  refine ⟨fun h ↦ h.mono (by linarith), fun h ↦ ?_, fun h ↦ ?_,
    memScaledHarmonicCarleson_iff_memHarmonicBloch hβ0 u⟩
  · have h0 : MemScaledHarmonicCarleson 0 u := h.mono (by linarith)
    exact ⟨h0.1, by rw [← scaledHarmonicCarlesonSeminorm_zero_param]; exact h0.2⟩
  · have h0 : MemScaledHarmonicCarleson 0 u :=
      ⟨h.1, by rw [scaledHarmonicCarlesonSeminorm_zero_param]; exact h.2⟩
    exact h0.mono hβ0.le

end ConverseCarleson

end MeasureTheory
