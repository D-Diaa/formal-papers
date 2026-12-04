module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution
public import PaperLib.Probability.VariationalSPDE.CylindricalStop

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.StochasticFactorization
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import TauCeti.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Singular-Kernel Grönwall and Stopped-Process Estimates for Spectral Mild SPDEs

Provides elementary $L^p$ singular-kernel Hölder–Fubini inequalities, integrable Grönwall bounds,
joint measurability of stopped running suprema, hitting-time estimates, and almost-sure uniform
mild-equation representations for spectral parabolic and Burgers-type mild SPDEs.

## Main results

- `isCompact_Iic_nnreal`, `integrableOn_rpow_sub_Ioo`, `integrableOn_rpow_sub_Ioo_right`,
  `rpow_add_two_le`, `norm_add_four_le`, `rpow_add_four_le`, `gronwall_integrable_Ioo`,
  `rpow_aestronglyMeasurable`, `ae_prod_fst_mem_Ioo`, `integral_rpow_kernel_holder_fubini`.
- `measurable_runningSup_prod`, `burgersWeakMildSolution_ae_forall_Icc`, `measurable_firstHitTime`,
  `norm_le_of_le_firstHitTime_ae`, `measurable_stopped_process_norm`, `singular_hs_pointwise_le`.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Elementary Integral, Hölder, Grönwall, and Measurability Utilities -/

section Helpers

lemma isCompact_Iic_nnreal (t : ℝ≥0) : IsCompact (Iic t) := by
  simpa only [show Iic t = Icc (0 : ℝ≥0) t from by ext x; simp] using isCompact_Icc

lemma integrableOn_rpow_sub_Ioo {α r : ℝ} (hα : α < 1) (hr : 0 ≤ r) :
    IntegrableOn (fun s ↦ (r - s) ^ (-α)) (Ioo 0 r) volume ∧
      (∫ s in Ioo 0 r, (r - s) ^ (-α)) = r ^ (1 - α) / (1 - α) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow (by linarith : 1 - α ≠ 0)]
  · have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
      (by linarith : -1 < -α)).comp_sub_left r).symm
    rw [sub_self, sub_zero] at h1
    refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mp h1).mono_set
      Ioo_subset_Ioc_self, ?_⟩
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_pos.le,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) r, sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -α)),
      Real.zero_rpow (by linarith : -α + 1 ≠ 0), sub_zero, show -α + 1 = 1 - α by ring]

lemma integrableOn_rpow_sub_Ioo_right {γ s t : ℝ} (hγ : 0 < γ) (hst : s ≤ t) :
    IntegrableOn (fun r ↦ (r - s) ^ (γ - 1)) (Ioo s t) volume ∧
      (∫ r in Ioo s t, (r - s) ^ (γ - 1)) = (t - s) ^ γ / γ := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hγ.ne']
  · have h2 : IntervalIntegrable (fun r ↦ (r - s) ^ (γ - 1)) volume s t := by
      simpa only [zero_add, sub_add_cancel] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := t - s) (by linarith : -1 < γ - 1)).comp_sub_right s
    refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp h2).mono_set
      Ioo_subset_Ioc_self, ?_⟩
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (γ - 1)) s, sub_self,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < γ - 1)),
      Real.zero_rpow (by linarith : γ - 1 + 1 ≠ 0), sub_zero, show γ - 1 + 1 = γ by ring]

lemma rpow_add_two_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 := Real.rpow_le_rpow (add_nonneg ha hb)
    (by linarith [le_max_left a b, le_max_right a b] : a + b ≤ 2 * max a b)
    (zero_lt_one.trans_le hp).le
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
  · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

lemma norm_add_four_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

lemma rpow_add_four_le {p a b c d : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b + c + d) ^ p ≤ 4 ^ p * (a ^ p + b ^ p + c ^ p + d ^ p) := by
  have h1 := rpow_add_two_le hp (add_nonneg ha hb) (add_nonneg hc hd)
  have h4 : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  have hstep := h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add (rpow_add_two_le hp ha hb) (rpow_add_two_le hp hc hd))
    (Real.rpow_nonneg zero_le_two p))
  calc (a + b + c + d) ^ p = ((a + b) + (c + d)) ^ p := by ring_nf
    _ ≤ 2 ^ p * (2 ^ p * (a ^ p + b ^ p) + 2 ^ p * (c ^ p + d ^ p)) := hstep
    _ = 4 ^ p * (a ^ p + b ^ p + c ^ p + d ^ p) := by rw [← h4]; ring

lemma gronwall_integrable_Ioo {φ : ℝ → ℝ} {T c K : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hφ_int : IntegrableOn φ (Ioo 0 T) volume)
    (hφ_le : ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ c + K * ∫ s in Ioo 0 t, φ s) :
    ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ c * Real.exp (K * t) := by
  let ψ : ℝ → ℝ := fun t ↦ c + K * ∫ s in (0 : ℝ)..t, φ s
  have hφ_Ioc : IntegrableOn φ (Ioc 0 T) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (μ := volume)).mpr hφ_int
  have hφ_uIcc : IntegrableOn φ (uIcc 0 T) volume := by
    rw [uIcc_of_le hT.le]; exact (integrableOn_Icc_iff_integrableOn_Ioo (μ := volume)).mpr hφ_int
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hφ_uIcc
    rw [uIcc_of_le hT.le] at hprim
    exact continuousOn_const.add (continuousOn_const.mul hprim)
  have hφ_le_ψ : ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ ψ t := fun t ht ↦ by
    dsimp [ψ]; rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact hφ_le t ht
  have hψ_ineq : ∀ t ∈ Icc (0 : ℝ) T, ψ t ≤ c + K * ∫ s in (0 : ℝ)..t, ψ s := fun t ht ↦ by
    dsimp [ψ]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hK) c
    exact intervalIntegral.integral_mono_on ht.1
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hφ_Ioc.mono_set (Ioc_subset_Ioc_right ht.2)))
      ((hψ_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      fun s hs ↦ hφ_le_ψ s ⟨hs.1, hs.2.trans ht.2⟩
  intro t ht
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont hK hψ_ineq t ht
  rw [sub_zero] at hgr; exact (hφ_le_ψ t ht).trans hgr

lemma rpow_aestronglyMeasurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (q : ℝ) :
    AEStronglyMeasurable (fun x ↦ f x ^ q) μ :=
  ((measurable_id.pow_const q).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable

lemma ae_prod_fst_mem_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : ℝ} :
    ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 t)).prod P), q.1 ∈ Ioo 0 t :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)

/-- Combined Hölder and Fubini inequality for singular power kernels: for `q > 1`, `γ > 0`,
`0 ≤ t ≤ T`, and a bounded nonnegative measurable function `f` on `(0, T)`,
`∫_0^t (∫_0^r (r - s)^(γ - 1) f(s) ds)^q dr ≤ (T^γ / γ)^q ∫_0^t f(s)^q ds`. -/
lemma integral_rpow_kernel_holder_fubini {q γ T t R : ℝ}
    (hq : 1 < q) (hγ : 0 < γ) (hT : 0 < T) (htT : t ≤ T) (hR : 0 ≤ R)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ s, 0 ≤ f s) (hf_bd : ∀ s ∈ Ioo 0 T, f s ≤ R) :
    ∫ r in Ioo 0 t, (∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * f s) ^ q ≤
      (T ^ γ / γ) ^ q * ∫ s in Ioo 0 t, (f s) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let q' : ℝ := q / (q - 1)
  have hq_conj : Real.HolderConjugate q q' :=
    Real.holderConjugate_iff.mpr ⟨hq, by dsimp [q']; field_simp [sub_ne_zero.mpr hq.ne']; ring⟩
  have hq'_pos : 0 < q' := div_pos hq0 (sub_pos.mpr hq)
  have hkern_int : ∀ r ∈ Icc (0 : ℝ) T,
      IntegrableOn (fun s ↦ (r - s) ^ (γ - 1)) (Ioo 0 r) volume ∧
        (∫ s in Ioo 0 r, (r - s) ^ (γ - 1)) = r ^ γ / γ := fun r hr ↦ by
    simpa only [show -(1 - γ) = γ - 1 by ring, show 1 - (1 - γ) = γ by ring] using
      integrableOn_rpow_sub_Ioo (α := 1 - γ) (by linarith) hr.1
  have hf_q_int : IntegrableOn (fun s ↦ (f s) ^ q) (Ioo 0 t) volume :=
    (integrableOn_const (C := R ^ q) (by simp)).mono' (hf_meas.pow_const q).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn s) q)]
        exact Real.rpow_le_rpow (hf_nn s) (hf_bd s ⟨hs.1, hs.2.trans_le htT⟩) hq0.le)
  have hholder_pt : ∀ r ∈ Ioo 0 t,
      (∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * f s) ^ q ≤
        (T ^ γ / γ) ^ (q - 1) * ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (f s) ^ q := by
    intro r hr
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans htT⟩
    let μr : Measure ℝ := volume.restrict (Ioo 0 r)
    let u : ℝ → ℝ := fun s ↦ (r - s) ^ ((γ - 1) / q) * f s
    let v : ℝ → ℝ := fun s ↦ (r - s) ^ ((γ - 1) / q')
    have hu_rpow : ∀ s ∈ Ioo 0 r, (u s) ^ q = (r - s) ^ (γ - 1) * (f s) ^ q := fun s hs ↦ by
      dsimp [u]; rw [Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (hf_nn s),
        ← Real.rpow_mul (sub_nonneg.mpr hs.2.le), div_mul_cancel₀ _ hq0.ne']
    have hv_rpow : ∀ s ∈ Ioo 0 r, (v s) ^ q' = (r - s) ^ (γ - 1) := fun s hs ↦ by
      dsimp [v]; rw [← Real.rpow_mul (sub_nonneg.mpr hs.2.le), div_mul_cancel₀ _ hq'_pos.ne']
    have hv_memLp : MemLp v (ENNReal.ofReal q') μr := by
      rw [← integrable_norm_rpow_iff (by fun_prop : Measurable v).aestronglyMeasurable
        (by simp [hq'_pos]) (by simp), ENNReal.toReal_ofReal hq'_pos.le]
      refine (hkern_int r hrT).1.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      dsimp only [v]; rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
        ← Real.rpow_mul (sub_nonneg.mpr hs.2.le), div_mul_cancel₀ _ hq'_pos.ne']
    have hu_memLp : MemLp u (ENNReal.ofReal q) μr := by
      have hu_m : Measurable u :=
        (by fun_prop : Measurable fun s ↦ (r - s) ^ ((γ - 1) / q)).mul hf_meas
      rw [← integrable_norm_rpow_iff hu_m.aestronglyMeasurable (by simp [hq0]) (by simp),
        ENNReal.toReal_ofReal hq0.le]
      refine ((hkern_int r hrT).1.mul_const (R ^ q)).mono'
        (hu_m.norm.pow_const q).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (hf_nn s)),
        hu_rpow s hs]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hf_nn s)
        (hf_bd s ⟨hs.1, (hs.2.trans hr.2).trans_le htT⟩) hq0.le)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hq_conj
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (hf_nn s))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hu_memLp hv_memLp
    have hprod : ∫ s in Ioo 0 r, u s * v s = ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * f s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp [u, v]; rw [mul_right_comm, ← Real.rpow_add (sub_pos.mpr hs.2),
          show (γ - 1) / q + (γ - 1) / q' = (γ - 1) * (q⁻¹ + q'⁻¹) by ring,
          hq_conj.inv_add_inv_eq_one, mul_one]
    change ∫ s in Ioo 0 r, u s * v s ≤
      (∫ s in Ioo 0 r, u s ^ q) ^ (1 / q) * (∫ s in Ioo 0 r, v s ^ q') ^ (1 / q') at hh
    rw [hprod, setIntegral_congr_fun measurableSet_Ioo hu_rpow,
      (setIntegral_congr_fun measurableSet_Ioo hv_rpow).trans (hkern_int r hrT).2] at hh
    have hL_nn : 0 ≤ ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * f s :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (hf_nn s)
    have hU_nn : 0 ≤ ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (f s) ^ q :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg (hf_nn s) _)
    have hV_nn : 0 ≤ r ^ γ / γ := div_nonneg (Real.rpow_nonneg hr.1.le γ) hγ.le
    have hpow := Real.rpow_le_rpow hL_nn hh hq0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hU_nn _) (Real.rpow_nonneg hV_nn _),
      ← Real.rpow_mul hU_nn, ← Real.rpow_mul hV_nn, one_div_mul_cancel hq0.ne', Real.rpow_one,
      show 1 / q' * q = q - 1 by dsimp [q']; field_simp [hq0.ne', (sub_pos.mpr hq).ne'],
      mul_comm] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hV_nn (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hr.1.le hrT.2 hγ.le) hγ.le) (sub_nonneg.mpr hq.le)) hU_nn)
  let G : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then (p.1 - p.2) ^ (γ - 1) * (f p.2) ^ q else 0
  have hG_nn : ∀ p, 0 ≤ G p := fun p ↦ by
    dsimp [G]; split_ifs with h
    · exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h.le) _) (Real.rpow_nonneg (hf_nn _) _)
    · exact le_rfl
  have hG_meas : Measurable G := Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (γ - 1)).mul
      ((hf_meas.comp measurable_snd).pow_const q)) measurable_const
  have hsub_r : ∀ r ∈ Ioo 0 t, Ioo 0 t ∩ Iio r = Ioo 0 r := fun r hr ↦ by
    ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hr.2⟩, h2⟩⟩
  have hG_slice_r : ∀ r ∈ Ioo 0 t,
      IntegrableOn (fun s ↦ (r - s) ^ (γ - 1) * (f s) ^ q) (Ioo 0 r) volume ∧
      (∫ s in Ioo 0 t, G (r, s)) = ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (f s) ^ q := by
    intro r hr
    refine ⟨((hkern_int r ⟨hr.1.le, hr.2.le.trans htT⟩).1.mul_const (R ^ q)).mono'
      ((by fun_prop : Measurable fun s ↦ (r - s) ^ (γ - 1)).mul
        (hf_meas.pow_const q)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
          (Real.rpow_nonneg (hf_nn s) q))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hf_nn s)
          (hf_bd s ⟨hs.1, (hs.2.trans hr.2).trans_le htT⟩) hq0.le)
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)), ?_⟩
    have hind : (fun s ↦ G (r, s)) = (Iio r).indicator (fun s ↦ (r - s) ^ (γ - 1) * (f s) ^ q) := by
      ext s; dsimp [G]; by_cases h : s < r <;> simp [h]
    rw [hind, setIntegral_indicator measurableSet_Iio, hsub_r r hr]
  have hG_slice_s : ∀ s ∈ Ioo 0 t,
      (∫ r in Ioo 0 t, G (r, s)) = (f s) ^ q * ((t - s) ^ γ / γ) := fun s hs ↦ by
    have hsub : Ioo 0 t ∩ Ioi s = Ioo s t := by
      ext r; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hs.1.trans h1, h2⟩, h1⟩⟩
    have hind : (fun r ↦ G (r, s)) = (Ioi s).indicator (fun r ↦ (r - s) ^ (γ - 1) * (f s) ^ q) := by
      ext r; dsimp [G]; by_cases h : s < r <;> simp [h]
    rw [hind, setIntegral_indicator measurableSet_Ioi, hsub, integral_mul_const,
      (integrableOn_rpow_sub_Ioo_right hγ hs.2.le).2, mul_comm]
  have hG_int_prod :
      Integrable G ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    refine (integrable_prod_iff hG_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hind : (fun s ↦ G (r, s)) =
          (Iio r).indicator (fun s ↦ (r - s) ^ (γ - 1) * (f s) ^ q) := by
        ext s; dsimp [G]; by_cases h : s < r <;> simp [h]
      change IntegrableOn (fun s ↦ G (r, s)) (Ioo 0 t) volume
      rw [hind, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, inter_comm, hsub_r r hr]
      exact (hG_slice_r r hr).1
    · refine (integrableOn_const (C := (T ^ γ / γ) * R ^ q) (by simp)).mono'
        hG_meas.norm.aestronglyMeasurable.integral_prod_right'
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ s in Ioo 0 t, ‖G (r, s)‖ = ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (f s) ^ q :=
            (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
              Real.norm_of_nonneg (hG_nn _)).trans (hG_slice_r r hr).2
        _ ≤ (r ^ γ / γ) * R ^ q := (setIntegral_mono_on (hG_slice_r r hr).1
            ((hkern_int r ⟨hr.1.le, hr.2.le.trans htT⟩).1.mul_const _) measurableSet_Ioo fun s hs ↦
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hf_nn s)
                (hf_bd s ⟨hs.1, (hs.2.trans hr.2).trans_le htT⟩) hq0.le)
                (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)).trans_eq
            (by rw [integral_mul_const, (hkern_int r ⟨hr.1.le, hr.2.le.trans htT⟩).2])
        _ ≤ (T ^ γ / γ) * R ^ q := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow hr.1.le (hr.2.le.trans htT) hγ.le) hγ.le) (Real.rpow_nonneg hR q)
  have hfubini : ∫ r in Ioo 0 t, (∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (f s) ^ q) ≤
      (T ^ γ / γ) * ∫ s in Ioo 0 t, (f s) ^ q := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ (hG_slice_r r hr).2.symm,
      integral_integral_swap (f := fun r s ↦ G (r, s)) hG_int_prod,
      setIntegral_congr_fun measurableSet_Ioo hG_slice_s, ← integral_const_mul]
    refine setIntegral_mono_on (hG_int_prod.swap.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Ioo).mono hG_slice_s)) (hf_q_int.const_mul _)
      measurableSet_Ioo fun s hs ↦ ?_
    rw [mul_comm (T ^ γ / γ)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le) (by linarith [hs.1, htT]) hγ.le) hγ.le)
      (Real.rpow_nonneg (hf_nn s) q)
  have hrhs_int : IntegrableOn
      (fun r ↦ (T ^ γ / γ) ^ (q - 1) * ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (f s) ^ q)
      (Ioo 0 t) volume :=
    (hG_int_prod.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      (hG_slice_r r hr).2)).const_mul _
  have hlhs_int : IntegrableOn
      (fun r ↦ (∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * f s) ^ q) (Ioo 0 t) volume := by
    let G1 : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then (p.1 - p.2) ^ (γ - 1) * f p.2 else 0
    have hG1_m : Measurable G1 := Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (γ - 1)).mul
        (hf_meas.comp measurable_snd)) measurable_const
    refine hrhs_int.mono' ((rpow_aestronglyMeasurable
      (hG1_m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo 0 t))
        |>.aestronglyMeasurable) q).congr ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
          have hind : (fun s ↦ G1 (r, s)) = (Iio r).indicator (fun s ↦ (r - s) ^ (γ - 1) * f s) :=
            by ext s; dsimp [G1]; by_cases h : s < r <;> simp [h]
          change (∫ s in Ioo 0 t, G1 (r, s)) ^ q = _
          rw [hind, setIntegral_indicator measurableSet_Iio, hsub_r r hr]))
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (hf_nn s)) q)]
        exact hholder_pt r hr)
  have hTγ_pos : 0 < T ^ γ / γ := div_pos (Real.rpow_pos_of_pos hT γ) hγ
  have hTγ_pow : (T ^ γ / γ) ^ (q - 1) * (T ^ γ / γ) = (T ^ γ / γ) ^ q := by
    calc (T ^ γ / γ) ^ (q - 1) * (T ^ γ / γ)
        = (T ^ γ / γ) ^ (q - 1) * (T ^ γ / γ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (T ^ γ / γ) ^ q := by rw [← Real.rpow_add hTγ_pos, sub_add_cancel]
  exact (((setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioo hholder_pt).trans_eq
    (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hfubini
      (Real.rpow_nonneg hTγ_pos.le _))).trans_eq (by rw [← mul_assoc, hTγ_pow])

/-- Joint measurability on `ℝ × Ω` of the running supremum `sSup_{u ≤ s} ‖Y u ω‖` for a sample-path
continuous process `Y : ℝ≥0 → Ω → E` that is `mΩ`-measurable at each time. -/
lemma measurable_runningSup_prod {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {T : ℝ} (hT : 0 < T) {Y : ℝ≥0 → Ω → E}
    (hY_meas : ∀ t : ℝ≥0, Measurable (fun ω ↦ ‖Y t ω‖))
    (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω)) :
    Measurable (fun q : ℝ × Ω ↦
      sSup ((fun u : ℝ≥0 ↦ ‖Y u q.2‖) '' Iic (min q.1.toNNReal T.toNNReal))) := by
  let Q := {r : ℚ // 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ T}
  let g : ℝ × Ω → ℝ≥0∞ := fun q ↦
    ⨆ r : Q, ENNReal.ofReal
      (if (r.1 : ℝ) ≤ min (max q.1 0) T then ‖Y (r.1 : ℝ).toNNReal q.2‖ else 0)
  have hg_meas : Measurable g := Measurable.iSup fun r ↦ ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_le measurable_const
      ((measurable_fst.max measurable_const).min measurable_const))
      ((hY_meas _).comp measurable_snd) measurable_const)
  have heq : (fun q : ℝ × Ω ↦
      sSup ((fun u : ℝ≥0 ↦ ‖Y u q.2‖) '' Iic (min q.1.toNNReal T.toNNReal))) =
      fun q ↦ (g q).toReal := by
    ext ⟨s, ω⟩
    let t : ℝ≥0 := min s.toNNReal T.toNNReal
    have ht_coe : (t : ℝ) = min (max s 0) T := by
      dsimp [t]; rw [NNReal.coe_min, Real.coe_toNNReal', Real.coe_toNNReal T hT.le]
    have hbdd : BddAbove ((fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic t) :=
      ((isCompact_Iic_nnreal t).image (hY_cont ω).norm).bddAbove
    have hsup_nn : 0 ≤ sSup ((fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic t) :=
      (norm_nonneg (Y 0 ω)).trans (le_csSup hbdd ⟨0, mem_Iic.mpr bot_le, rfl⟩)
    have hg_le : g (s, ω) ≤ ENNReal.ofReal (sSup ((fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic t)) := by
      refine iSup_le fun r' ↦ ENNReal.ofReal_le_ofReal ?_
      split_ifs with hr'
      · exact le_csSup hbdd ⟨(r'.1 : ℝ).toNNReal, mem_Iic.mpr
          (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r'.2.1, ht_coe]; exact hr'), rfl⟩
      · exact hsup_nn
    have hg_fin : g (s, ω) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg_le
    suffices h : g (s, ω) = ENNReal.ofReal (sSup ((fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic t)) by
      rw [h, ENNReal.toReal_ofReal hsup_nn]
    apply le_antisymm hg_le
    rw [ENNReal.ofReal_le_iff_le_toReal hg_fin]
    refine csSup_le ⟨‖Y 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp (((hY_cont ω).norm).continuousAt (x := u)) ε hε
    have hex : ∃ r : Q, (r.1 : ℝ) ≤ min (max s 0) T ∧ dist ((r.1 : ℝ).toNNReal) u < δ := by
      rcases eq_or_lt_of_le (zero_le (a := u)) with hu0 | hu_pos
      · exact ⟨⟨(0 : ℚ), by simp, by simp [hT.le]⟩,
          by rw [← ht_coe]; simp, by simpa [← hu0] using hδ⟩
      · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
          (max_lt (NNReal.coe_pos.mpr hu_pos) (sub_lt_self (u : ℝ) hδ))
        have hr0 : 0 ≤ (r : ℝ) := ((le_max_left _ _).trans_lt hr1).le
        have hru : (r : ℝ) ≤ (t : ℝ) := hr2.le.trans (NNReal.coe_le_coe.mpr hu)
        refine ⟨⟨r, hr0, hru.trans (by rw [ht_coe]; exact min_le_right _ _)⟩,
          hru.trans_eq ht_coe, ?_⟩
        rw [NNReal.dist_eq, Real.coe_toNNReal _ hr0, abs_of_neg (sub_neg.mpr hr2)]
        linarith [(le_max_right _ _).trans_lt hr1]
    obtain ⟨r, hr_le, hr_dist⟩ := hex
    have hclose := hball hr_dist; rw [Real.dist_eq] at hclose
    have hnorm_le : ‖Y (r.1 : ℝ).toNNReal ω‖ ≤ (g (s, ω)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hg_fin).mp (by
        simpa only [hr_le, ↓reduceIte] using le_iSup (fun r : Q ↦ ENNReal.ofReal
          (if (r.1 : ℝ) ≤ min (max s 0) T then ‖Y (r.1 : ℝ).toNNReal ω‖ else 0)) r)
    linarith [abs_lt.mp hclose]
  rw [heq]; exact hg_meas.ennreal_toReal

/-- Pointwise a.e. upgrade of a Burgers weak mild solution on `[0, T]` using sample-path continuity
of every term in the mild equation. -/
lemma burgersWeakMildSolution_ae_forall_Icc {Ω H H₀ : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {P : Measure Ω} {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ}
    {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g T p : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hT : 0 < T)
    (hp : 1 / (1 - ϑ) < p) {bDrift FDrift : ℝ → H → H}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    {x₀ : H} {X I : ℝ≥0 → Ω → H}
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hI_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ I t ω))
    (hmild : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      X t ω = b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t : ℝ) x₀ +
        (∫ s in Ioo (0 : ℝ) (t : ℝ),
          b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ((t : ℝ) - s)
            (bDrift s (X s.toNNReal ω))) +
        burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ 0
          (fun s ↦ FDrift s (X s.toNNReal ω)) (t : ℝ) + I t ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
      X t.toNNReal ω =
        b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at t x₀ +
        factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at 1 0
          (fun s ↦ bDrift s (X s.toNNReal ω)) t +
        burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ 0
          (fun s ↦ FDrift s (X s.toNNReal ω)) t + I t.toNNReal ω := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hev := hgap.nonneg_at
  have hp1 : 1 < p := ((one_lt_div (sub_pos.mpr hϑ.2)).mpr (by linarith [hϑ.1])).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let Q := {r : ℚ // 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ T}
  have hrat : ∀ᵐ ω ∂P, ∀ r : Q,
      X (r.1 : ℝ).toNNReal ω =
        b.spectralSemigroupOp ev hev (r.1 : ℝ) x₀ +
        factorizationOp b ev hev 1 0 (fun s ↦ bDrift s (X s.toNNReal ω)) (r.1 : ℝ) +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X s.toNNReal ω)) (r.1 : ℝ) +
        I (r.1 : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun r ↦ (hmild (r.1 : ℝ).toNNReal).mono fun ω hω ↦ by
      simpa only [Real.coe_toNNReal _ r.2.1, factorizationOp_one_eq, neg_zero, zero_mul,
        Real.exp_zero, one_smul] using hω
  filter_upwards [hrat] with ω hω
  let B := max (sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic T.toNNReal)) 0
  have hB : ∀ s ∈ Ioo (0 : ℝ) T, ‖X s.toNNReal ω‖ ≤ B := fun s hs ↦
    (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr
      (by rw [Real.coe_toNNReal T hT.le]; exact hs.2.le)) (hX_cont ω).continuousOn).trans
      (le_max_left _ _)
  have hpair_meas : Measurable (fun s : ℝ ↦ (s, X s.toNNReal ω)) :=
    measurable_id.prodMk ((hX_cont ω).comp continuous_real_toNNReal).measurable
  have hlp : ∀ {g : ℝ → H → H}, Measurable (Function.uncurry g) → HasLinearGrowth M_g g →
      AEStronglyMeasurable (fun s : ℝ ↦ g s (X s.toNNReal ω)) (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s : ℝ ↦ ‖g s (X s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume := fun {g} hm hg ↦ by
    have hae := (hm.comp hpair_meas).aestronglyMeasurable (μ := volume.restrict (Ioo 0 T))
    refine ⟨hae, (integrableOn_const (C := (M_g * (1 + B)) ^ p) (by simp)).mono'
      (rpow_aestronglyMeasurable hae.norm p)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact Real.rpow_le_rpow (norm_nonneg _) (((hasLinearGrowth_iff.mp hg).2 s hs.1 _).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hB s hs) 1) hM.le)) hp0.le
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦
      b.spectralSemigroupOp ev hev t x₀ +
      factorizationOp b ev hev 1 0 (fun s ↦ bDrift s (X s.toNNReal ω)) t +
      burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X s.toNNReal ω)) t +
      I t.toNNReal ω) (Icc 0 T) :=
    ((((((b.continuous_spectralSemigroupOp_apply ev hev x₀).comp
        continuous_real_toNNReal).continuousOn.congr fun t ht ↦ by
          simp [Real.coe_toNNReal t ht.1]).add
      (continuousOn_factorizationOp b hev hgap.tendsto_atTop hp1 ((div_lt_one hp0).mpr hp1)
        le_rfl hT le_rfl (hlp hb_meas hb).1 (hlp hb_meas hb).2)).add
      (continuousOn_burgersConvOp b hev hgap.tendsto_atTop hϑ hp hT le_rfl
        (hlp hF_meas hF).1 (hlp hF_meas hF).2)).add
      ((hI_cont ω).comp continuous_real_toNNReal).continuousOn)
  intro t ht
  have hex (k : ℕ) : ∃ r : Q, |(r.1 : ℝ) - t| < 1 / ((k : ℝ) + 1) := by
    have hεk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (lt_min hT (by linarith [ht.1]))
      (lt_min (by linarith [ht.2]) (by linarith : t - 1 / ((k : ℝ) + 1) < t + 1 / ((k : ℝ) + 1))))
    refine ⟨⟨r, (le_max_left _ _).trans hr1.le, hr2.le.trans (min_le_left _ _)⟩,
      abs_sub_lt_iff.mpr ⟨by linarith [hr2.trans_le (min_le_right _ _)],
        by linarith [(le_max_right _ _).trans_lt hr1]⟩⟩
  choose u hu using hex
  have hu_t : Tendsto (fun k ↦ ((u k).1 : ℝ)) atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Metric.tendsto_atTop.mpr fun ε hε ↦ (exists_nat_one_div_lt hε).imp fun N hN k hk ↦ by
        rw [Real.dist_eq]
        exact (hu k).trans ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN))
      (Eventually.of_forall fun k ↦ ⟨(u k).2.1, (u k).2.2⟩)
  exact tendsto_nhds_unique
    ((((hX_cont ω).comp continuous_real_toNNReal).continuousOn t ht).tendsto.comp hu_t)
    (((hcont_rhs t ht).tendsto.comp hu_t).congr fun k ↦ (hω (u k)).symm)

lemma measurable_firstHitTime {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (R : ℝ) {X : ℝ≥0 → Ω → E}
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) :
    Measurable (firstHitTime T R X) := by
  refine measurable_of_Iic fun t ↦ ?_
  change MeasurableSet {ω | firstHitTime T R X ω ≤ t}
  by_cases ht : t ≤ T
  · exact ℱ.le' t _ (measurableSet_firstHitTime_le ht R (fun s _ ↦ hX_adapt s)
      (fun ω ↦ (hX_cont ω).continuousOn))
  · rw [show {ω | firstHitTime T R X ω ≤ t} = univ from
      eq_univ_of_forall fun ω ↦ (firstHitTime_le T R X ω).trans (le_of_not_ge ht)]
    exact MeasurableSet.univ

lemma norm_le_of_le_firstHitTime_ae {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {T : ℝ} (hT : 0 < T) {R : ℝ} {x₀ : E}
    (hx₀ : ‖x₀‖ < R) {X : ℝ≥0 → Ω → E} (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = x₀) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ firstHitTime T.toNNReal R X ω → ‖X u ω‖ ≤ R := by
  filter_upwards [hX0] with ω hx0
  have hτ_pos : 0 < firstHitTime T.toNNReal R X ω := by
    by_contra h0
    have hτ0 : firstHitTime T.toNNReal R X ω = 0 := le_antisymm (not_lt.mp h0) bot_le
    rcases firstHitTime_mem_of_continuousOn (T := T.toNNReal) (M := R) (hX_cont ω).continuousOn
      with ⟨_, hge⟩ | hT0
    · rw [hτ0, hx0] at hge; linarith
    · have : (T.toNNReal : ℝ) = 0 := by rw [← hT0, hτ0]; simp
      rw [Real.coe_toNNReal T hT.le] at this; linarith
  exact fun u hu ↦ norm_le_of_le_firstHitTime_of_pos (hX_cont ω).continuousOn hτ_pos hu

lemma measurable_stopped_process_norm {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {X : ℝ≥0 → Ω → E} (hX_prog : IsStronglyProgressiveOn ℱ T X)
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T) (hτ_meas : Measurable τ) (u : ℝ≥0) :
    Measurable (fun ω ↦ ‖X (min u (τ ω)) ω‖) := by
  have hsmX : StronglyMeasurable[Subtype.instMeasurableSpace.prod mΩ]
      (fun q : Iic T × Ω ↦ X q.1.1 q.2) :=
    (hX_prog T le_rfl).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le' T))
  have hmap : Measurable (fun ω : Ω ↦
      ((⟨min u (τ ω), (min_le_right _ _).trans (hτ_le ω)⟩ : Iic T), ω)) :=
    ((measurable_const.min hτ_meas).subtype_mk).prodMk measurable_id
  exact (hsmX.measurable.comp hmap).norm

lemma singular_hs_pointwise_le {H H₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k} {e₀ : ℕ → H₀}
    {M₀ η r_exp γ C_hs : ℝ} (he₀_bd : ∀ k, ‖e₀ k‖ ≤ M₀) (hγ_eq : γ = 1 - 2 * η - r_exp)
    (hC_hs_pos : 0 < C_hs)
    (hexp : ∀ {u : ℝ}, 0 < u → Summable (fun k ↦ Real.exp (-2 * (ev k + 0) * u)) ∧
      M₀ ^ 2 * ∑' k, Real.exp (-2 * (ev k + 0) * u) ≤ C_hs * u ^ (-r_exp))
    {A : H₀ →L[ℝ] H} {B r s : ℝ} (hsymm : IsSymmetricOnBasis b e₀ A) (hsr : s < r)
    (hA_le : ‖A‖ ≤ B) :
    (r - s) ^ (-2 * η) * ∑' j, ‖Real.exp (-0 * (r - s)) •
      b.spectralSemigroupOp ev hev (r - s) (A (e₀ j))‖ ^ 2 ≤
      C_hs * ((r - s) ^ (γ - 1) * B ^ 2) := by
  have hrs_pos : 0 < r - s := sub_pos.mpr hsr
  have hhs := tsum_norm_sq_damped_spectralSemigroupOp_le b hev he₀_bd
    (isSymmetricOnBasis_iff.mp hsymm) hrs_pos.le (hexp hrs_pos).1
  have h1 : M₀ ^ 2 * ‖A‖ ^ 2 * ∑' k, Real.exp (-2 * (ev k + 0) * (r - s)) ≤
      (C_hs * B ^ 2) * (r - s) ^ (-r_exp) := by
    have h2 := mul_le_mul_of_nonneg_left (hexp hrs_pos).2 (sq_nonneg ‖A‖)
    have h3 : ‖A‖ ^ 2 * (C_hs * (r - s) ^ (-r_exp)) ≤ B ^ 2 * (C_hs * (r - s) ^ (-r_exp)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA_le 2)
        (mul_nonneg hC_hs_pos.le (Real.rpow_nonneg hrs_pos.le _))
    calc M₀ ^ 2 * ‖A‖ ^ 2 * ∑' k, Real.exp (-2 * (ev k + 0) * (r - s))
        = ‖A‖ ^ 2 * (M₀ ^ 2 * ∑' k, Real.exp (-2 * (ev k + 0) * (r - s))) := by ring
      _ ≤ ‖A‖ ^ 2 * (C_hs * (r - s) ^ (-r_exp)) := h2
      _ ≤ B ^ 2 * (C_hs * (r - s) ^ (-r_exp)) := h3
      _ = (C_hs * B ^ 2) * (r - s) ^ (-r_exp) := by ring
  calc (r - s) ^ (-2 * η) * ∑' j, ‖Real.exp (-0 * (r - s)) •
        b.spectralSemigroupOp ev hev (r - s) (A (e₀ j))‖ ^ 2
      ≤ (r - s) ^ (-2 * η) * ((C_hs * B ^ 2) * (r - s) ^ (-r_exp)) :=
        mul_le_mul_of_nonneg_left (hhs.2.trans h1) (Real.rpow_nonneg hrs_pos.le _)
    _ = C_hs * (((r - s) ^ (-2 * η) * (r - s) ^ (-r_exp)) * B ^ 2) := by ring
    _ = C_hs * ((r - s) ^ (γ - 1) * B ^ 2) := by
        rw [← Real.rpow_add hrs_pos, show -2 * η + -r_exp = γ - 1 by linarith [hγ_eq]]

end Helpers

end PaperLib.ProbabilityTheory
