module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.LpMollification
public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovEntropy

import PaperLib.Analysis.NonlinearKineticDecoupling.TransportRenormalization
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Distributional Renormalization Integrability Helpers

Local spacetime integrability of renormalized continuity-equation integrands and elementary
Hölder / Lipschitz bounds needed by `MollifiedTransport` and `Renormalization`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Topology

namespace MeasureTheory.ContinuityTransportProof

section RenormalizedIntegrability

lemma lintegral_enorm_mul_enorm_le {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {q q' : ℝ≥0∞} (hqq' : q.HolderConjugate q')
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → F}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂ν ≤ eLpNorm f q ν * eLpNorm g q' ν := by
  have hm1 : AEStronglyMeasurable (fun x ↦ ‖f x‖ * ‖g x‖) ν := hf.norm.mul hg.norm
  have hH : eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 1 ν ≤ eLpNorm f q ν * eLpNorm g q' ν := by
    have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b ↦ ‖a‖ * ‖b‖) 1
      (μ := ν) (p := q) (q := q') (r := 1)
      (fun _ _ ↦ hm1) hf hg (ae_of_all _ fun x ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, one_mul])
    simpa using hle
  rw [eLpNorm_one_eq_lintegral_eNorm hm1] at hH
  have h_eq : ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂ν = ∫⁻ x, ‖‖f x‖ * ‖g x‖‖ₑ ∂ν :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  exact h_eq ▸ hH

lemma lintegral_enorm_le_eLpNorm_mul_const {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {q q' : ℝ≥0∞} (hqq' : q.HolderConjugate q') {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : AEStronglyMeasurable f (volume.restrict K)) :
    ∫⁻ x in K, ‖f x‖ₑ ≤
      eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) q' (volume.restrict K) *
        eLpNorm f q (volume.restrict K) := by
  have hH := lintegral_enorm_mul_enorm_le hqq'.symm
    (aestronglyMeasurable_const (b := (1 : ℝ))) hf
  have h_eq : ∫⁻ x in K, ‖f x‖ₑ = ∫⁻ x in K, ‖(1 : ℝ)‖ₑ * ‖f x‖ₑ :=
    lintegral_congr fun x ↦ by simp
  exact h_eq ▸ hH

lemma beta_linear_bound_of_deriv_le {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    {C : ℝ} (hC : ∀ s : ℝ, |deriv β s| ≤ C) (s : ℝ) :
    |β s| ≤ |β 0| + C * |s| := by
  have hdist : ‖β s - β 0‖ ≤ C * ‖s - 0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hβ_c1.differentiable one_ne_zero x)
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using hC x) convex_univ trivial trivial
  simp only [sub_zero, Real.norm_eq_abs] at hdist
  calc |β s| = |β 0 + (β s - β 0)| := by ring_nf
    _ ≤ |β 0| + |β s - β 0| := abs_add_le _ _
    _ ≤ |β 0| + C * |s| := by linarith

lemma measurable_spatialDiv {d : ℕ}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hDb_meas : Measurable (Function.uncurry Db)) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single i 1)).continuous.measurable.comp hDb_meas)

lemma deriv_fst_smoothCompactTest_eq {d : ℕ} {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn D φ)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ φ (s, q.2)) q.1 = fderiv ℝ φ q ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) :=
  deriv_fst_eq_fderiv (hφ.contDiff.of_le (by simp)) q

lemma continuous_deriv_fst_smoothCompactTest {d : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn D φ) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ φ (s, q.2)) q.1) := by
  simp_rw [deriv_fst_smoothCompactTest_eq hφ]
  exact ((hφ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)

lemma fderiv_snd_smoothCompactTest_eq {d : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn D φ)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 =
      (fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (q.1, x))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  exact ((hφ.contDiff.differentiable (by simp) q).hasFDerivAt.comp q.2 h1).fderiv

lemma continuous_fderiv_snd_smoothCompactTest {d : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn D φ) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) q.2) := by
  simp_rw [fderiv_snd_smoothCompactTest_eq hφ]
  have hcomp : Continuous (fun L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ ↦
      L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) |>.continuous
  exact hcomp.comp (hφ.contDiff.continuous_fderiv (by simp))

lemma smoothCompactTest_derivs_zero_of_notMem_tsupport {d : ℕ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : q ∉ tsupport φ) :
    φ q = 0 ∧ deriv (fun s ↦ φ (s, q.2)) q.1 = 0 ∧ fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 = 0 := by
  have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl
  refine ⟨eq_zero_of_notMem_tsupport hq, ?_, ?_⟩
  · have hev : (fun s ↦ φ (s, q.2)) =ᶠ[𝓝 q.1] 0 := by
      have hpre : (fun s : ℝ ↦ (s, q.2)) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 q.1 :=
        (hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq
      filter_upwards [hpre] with s hs; exact eq_zero_of_notMem_tsupport hs
    simpa using hev.deriv_eq
  · have hev : (fun x ↦ φ (q.1, x)) =ᶠ[𝓝 q.2] 0 := by
      have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (q.1, x)) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 q.2 :=
        (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
      filter_upwards [hpre] with x hx; exact eq_zero_of_notMem_tsupport hx
    simpa using hev.fderiv_eq

lemma exists_bounds_smoothCompactTest {d : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn D φ) :
    ∃ Cφ Cdt Cdx : ℝ, 0 ≤ Cφ ∧ 0 ≤ Cdt ∧ 0 ≤ Cdx ∧
      (∀ q : ℝ × EuclideanSpace ℝ (Fin d), ‖φ q‖ ≤ Cφ) ∧
      (∀ q : ℝ × EuclideanSpace ℝ (Fin d), ‖deriv (fun s ↦ φ (s, q.2)) q.1‖ ≤ Cdt) ∧
      (∀ q : ℝ × EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2‖ ≤ Cdx) := by
  obtain ⟨C₀, hC₀⟩ := hφ.hasCompactSupport.exists_bound_of_continuous hφ.contDiff.continuous
  obtain ⟨C₁, hC₁⟩ := (HasCompactSupport.of_support_subset_isCompact hφ.hasCompactSupport
    fun q hq ↦ by
      by_contra h; exact hq (smoothCompactTest_derivs_zero_of_notMem_tsupport h).2.1
    ).exists_bound_of_continuous (continuous_deriv_fst_smoothCompactTest hφ)
  obtain ⟨C₂, hC₂⟩ := (HasCompactSupport.of_support_subset_isCompact hφ.hasCompactSupport
    fun q hq ↦ by
      by_contra h; exact hq (smoothCompactTest_derivs_zero_of_notMem_tsupport h).2.2
    ).exists_bound_of_continuous (continuous_fderiv_snd_smoothCompactTest hφ)
  exact ⟨max C₀ 0, max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun q ↦ (hC₀ q).trans (le_max_left _ _),
    fun q ↦ (hC₁ q).trans (le_max_left _ _),
    fun q ↦ (hC₂ q).trans (le_max_left _ _)⟩

lemma integrableOn_univ_of_compact_support {d : ℕ} {T : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hfz : ∀ q ∈ Set.Ioo 0 T ×ˢ Set.univ, q ∉ Set.Ioo 0 T ×ˢ K → f q = 0)
    (hfK : IntegrableOn f (Set.Ioo 0 T ×ˢ K) volume) :
    IntegrableOn f (Set.Ioo 0 T ×ˢ Set.univ) volume := by
  rw [IntegrableOn]
  refine Integrable.congr ((integrable_indicator_iff
    (measurableSet_Ioo.prod hK.measurableSet)).mpr (by
      rwa [IntegrableOn, Measure.restrict_restrict (measurableSet_Ioo.prod hK.measurableSet),
        inter_eq_left.mpr (prod_mono le_rfl (subset_univ K))])) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
  by_cases hqK : q ∈ Set.Ioo 0 T ×ˢ K
  · rw [indicator_of_mem hqK]
  · rw [indicator_of_notMem hqK, hfz q hq hqK]

lemma integrableOn_mul_of_continuous_bound {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α} {s : Set α}
    {f g : α → ℝ} (hf : IntegrableOn f s μ) (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    IntegrableOn (fun x ↦ f x * g x) s μ := by
  refine (hf.norm.const_mul (max C 0)).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (norm_nonneg _)

lemma integrableOn_comp_renorm {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    (hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2))
      (Set.Ioo 0 T ×ˢ K) volume := by
  obtain ⟨M, hM0, hMt⟩ := hu_bdd
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact]
  have hm_prod : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2)) :=
    hβ_c1.continuous.measurable.comp hu_meas
  refine ⟨hm_prod.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_prod.eNorm.aemeasurable]
  have hK_fin : volume K < ⊤ := hK.measure_lt_top
  by_cases htop : p' = ⊤
  · subst htop
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hβ_c1.continuous.continuousOn
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x in K, ‖β (u t x)‖ₑ ≤ ENNReal.ofReal (max B 0) * volume K := by
      filter_upwards [hMt] with t ht
      have hule : ∀ᵐ x ∂volume.restrict K, |u t x| ≤ M := by
        refine ae_mono Measure.restrict_le_self ?_
        have h1 : ∀ᵐ x ∂volume, ‖u t x‖ₑ ≤ ENNReal.ofReal M :=
          (eNorm_ae_le_eLpNormEssSup (u t) volume).mono fun _ hx ↦
            hx.trans (eLpNorm_exponent_top
              (hu_meas.comp measurable_prodMk_left).aestronglyMeasurable ▸ ht)
        exact h1.mono fun x hx ↦ by
          rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM0] at hx
      calc ∫⁻ x in K, ‖β (u t x)‖ₑ
          ≤ ∫⁻ _ in K, ENNReal.ofReal (max B 0) :=
            lintegral_mono_ae (hule.mono fun x hx ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)]
              exact (hB (u t x) (abs_le.mp hx)).trans (le_max_left _ _))
        _ = ENNReal.ofReal (max B 0) * volume K := setLIntegral_const _ _
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖β (u t x)‖ₑ
        ≤ ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal (max B 0) * volume K := lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (max B 0) * volume K * volume (Set.Ioo (0 : ℝ) T) :=
          setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_fin)
          measure_Ioo_lt_top
  · obtain ⟨C, hC0, hC⟩ := hβ_bd htop
    set C1 : ℝ≥0∞ := eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K)
    have hC1_fin : C1 < ⊤ := by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_fin⟩
      exact (memLp_const (1 : ℝ) (μ := volume.restrict K) (p := p)).eLpNorm_lt_top
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x in K, ‖β (u t x)‖ₑ ≤
          ENNReal.ofReal |β 0| * volume K + ENNReal.ofReal C * C1 * ENNReal.ofReal M := by
      filter_upwards [hMt] with t ht
      have hut_m : AEStronglyMeasurable (u t) (volume.restrict K) :=
        (hu_meas.comp measurable_prodMk_left).aestronglyMeasurable
      have h_u_L1 : ∫⁻ x in K, ‖u t x‖ₑ ≤ C1 * ENNReal.ofReal M :=
        (lintegral_enorm_le_eLpNorm_mul_const hpp'.symm hut_m).trans
          (mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ht) C1)
      have hcm : (∫⁻ x in K, ENNReal.ofReal C * ‖u t x‖ₑ) =
          ENNReal.ofReal C * ∫⁻ x in K, ‖u t x‖ₑ :=
        lintegral_const_mul _ (hu_meas.comp measurable_prodMk_left).eNorm
      calc ∫⁻ x in K, ‖β (u t x)‖ₑ
          ≤ ∫⁻ x in K, (ENNReal.ofReal |β 0| + ENNReal.ofReal C * ‖u t x‖ₑ) :=
            lintegral_mono fun x ↦ by
              rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
                ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
              exact ENNReal.ofReal_le_ofReal (beta_linear_bound_of_deriv_le hβ_c1 hC (u t x))
        _ = ENNReal.ofReal |β 0| * volume K + ENNReal.ofReal C * ∫⁻ x in K, ‖u t x‖ₑ := by
            rw [lintegral_add_left measurable_const _, setLIntegral_const, hcm]
        _ ≤ ENNReal.ofReal |β 0| * volume K + ENNReal.ofReal C * (C1 * ENNReal.ofReal M) := by
            gcongr
        _ = ENNReal.ofReal |β 0| * volume K + ENNReal.ofReal C * C1 * ENNReal.ofReal M := by ring
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖β (u t x)‖ₑ
        ≤ ∫⁻ _ in Set.Ioo 0 T,
            (ENNReal.ofReal |β 0| * volume K + ENNReal.ofReal C * C1 * ENNReal.ofReal M) :=
          lintegral_mono_ae h_ae
      _ = (ENNReal.ofReal |β 0| * volume K + ENNReal.ofReal C * C1 * ENNReal.ofReal M) *
            volume (Set.Ioo (0 : ℝ) T) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_fin,
            ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC1_fin)
              ENNReal.ofReal_lt_top⟩)
          measure_Ioo_lt_top

lemma integrableOn_b_compact {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ K) volume := by
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact]
  refine ⟨hb_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hb_meas.eNorm.aemeasurable]
  set C1 : ℝ≥0∞ := eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p' (volume.restrict K)
  have hC1_fin : C1 < ⊤ := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (memLp_const (1 : ℝ) (μ := volume.restrict K) (p := p')).eLpNorm_lt_top
  calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖b t x‖ₑ
      ≤ ∫⁻ t in Set.Ioo 0 T, C1 * eLpNorm (b t) p (volume.restrict K) :=
        lintegral_mono fun t ↦ lintegral_enorm_le_eLpNorm_mul_const hpp'
          (hb_meas.comp measurable_prodMk_left).aestronglyMeasurable
    _ = C1 * ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) :=
        lintegral_const_mul _ (measurable_eLpNorm_of_measurable p hb_meas)
    _ < ⊤ := ENNReal.mul_lt_top hC1_fin (hb_lp K hK)

lemma integrableOn_renorm_cont_integrand {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    (hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
          (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
            (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * φ q)
      (Set.Ioo 0 T ×ˢ Set.univ) volume := by
  set K : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφ.hasCompactSupport.image continuous_snd
  obtain ⟨Cφ, Cdt, Cdx, _, _, _, hCφ, hCdt, hCdx⟩ := exists_bounds_smoothCompactTest hφ
  have h1 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1) (Set.Ioo 0 T ×ˢ K) volume :=
    integrableOn_mul_of_continuous_bound
      (integrableOn_comp_renorm hpp' hu_meas hu_bdd hβ_c1 hβ_bd hK)
      (continuous_deriv_fst_smoothCompactTest hφ) hCdt
  have h2 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2))
      (Set.Ioo 0 T ×ˢ K) volume := by
    have hβb := integrableOn_comp_renorm_mul_b hpp' hb_meas hb_lp hu_meas hu_bdd hβ_c1 hβ_bd hK
    have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2))
        (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
      ((continuous_fst : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
        (continuous_snd : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
        ).comp_aestronglyMeasurable
        ((continuous_fderiv_snd_smoothCompactTest hφ).aestronglyMeasurable.prodMk
          hβb.aestronglyMeasurable)
    refine (hβb.norm.const_mul Cdx).mono' hm (ae_of_all _ fun q ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hCdx q) (norm_nonneg _))
  have h3 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
        (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * φ q)
      (Set.Ioo 0 T ×ˢ K) volume :=
    integrableOn_mul_of_continuous_bound
      (integrableOn_div_mul_defect hpp' hDb_meas hdiv_lp hu_meas hu_bdd hβ_c1 hβ_bd hK)
      hφ.contDiff.continuous hCφ
  exact integrableOn_univ_of_compact_support hK (fun q hq hqK ↦ by
    obtain ⟨h0, h0', h0''⟩ := smoothCompactTest_derivs_zero_of_notMem_tsupport
      (fun h ↦ hqK ⟨hq.1, ⟨q, h, rfl⟩⟩)
    simp [h0, h0', h0'']) ((h1.add h2).sub h3)

lemma mollifySpace_apply_eq {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε f x =
      ∫ y, f y * (mollifierBump ε hε).normed volume (x - y) := by
  rw [MeasureTheory.mollifySpace_eq_convolution, ← convolution_flip]
  simp only [convolution_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, mul_comm]

lemma measurable_mollifySpace_spacetime {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (ε : ℝ) (hε : 0 < ε) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε (u q.1) q.2) := by
  rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε (u q.1) q.2) =
      fun q ↦ ∫ y, u q.1 y * (mollifierBump ε hε).normed volume (q.2 - y)
    from funext fun q ↦ mollifySpace_apply_eq ε hε (u q.1) q.2]
  have hsm : StronglyMeasurable
      (fun r : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        u r.1.1 r.2 * (mollifierBump ε hε).normed volume (r.1.2 - r.2)) :=
    (hu_meas.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable.mul
      (((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).continuous_normed
        (μ := volume)).comp ((continuous_snd.comp continuous_fst).sub
          continuous_snd)).stronglyMeasurable
  exact hsm.integral_prod_right'.measurable

lemma integrableOn_uε_compact {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {ε : ℝ} (hε : 0 < ε) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε (u q.1) q.2)
      (Set.Ioo 0 T ×ˢ K) volume := by
  obtain ⟨M, _, hMt⟩ := ae_slice_memLp_and_eLpNorm_le hu_bdd
  have huε_meas := measurable_mollifySpace_spacetime hu_meas ε hε
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact]
  refine ⟨huε_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ huε_meas.eNorm.aemeasurable]
  set C1 : ℝ≥0∞ := eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K)
  have hC1_fin : C1 < ⊤ := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (memLp_const (1 : ℝ) (μ := volume.restrict K) (p := p)).eLpNorm_lt_top
  have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∫⁻ x in K, ‖mollifySpace volume ε hε (u t) x‖ₑ ≤ C1 * ENNReal.ofReal M := by
    filter_upwards [hMt] with t ⟨hu_mem, hu_le⟩
    have hle_u : eLpNorm (mollifySpace volume ε hε (u t)) p' (volume.restrict K) ≤
        ENNReal.ofReal M :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((mollifySpace_eLpNorm_le ε hε p' hpp'.symm.one_le hu_mem.aestronglyMeasurable).trans
          hu_le)
    exact (lintegral_enorm_le_eLpNorm_mul_const hpp'.symm (f := mollifySpace volume ε hε (u t))
      (huε_meas.comp measurable_prodMk_left).aestronglyMeasurable).trans
        (mul_le_mul_right hle_u C1)
  calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖mollifySpace volume ε hε (u t) x‖ₑ
      ≤ ∫⁻ _ in Set.Ioo 0 T, C1 * ENNReal.ofReal M := lintegral_mono_ae h_ae
    _ = C1 * ENNReal.ofReal M * volume (Set.Ioo (0 : ℝ) T) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hC1_fin ENNReal.ofReal_lt_top)
        measure_Ioo_lt_top

lemma integrableOn_mul_norm_compact {d : ℕ} {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_mem : MemLp u p' volume) (hb_loc : LocallyIntegrable b volume)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hb_lp : eLpNorm b p (volume.restrict K) < ⊤) :
    IntegrableOn (fun y ↦ ‖u y‖ * ‖b y‖) K volume := by
  have hm1 : AEStronglyMeasurable (fun y ↦ ‖u y‖ * ‖b y‖) (volume.restrict K) :=
    hu_mem.aestronglyMeasurable.restrict.norm.mul hb_loc.aestronglyMeasurable.restrict.norm
  have h_en : ∫⁻ y in K, ‖‖u y‖ * ‖b y‖‖ₑ < ⊤ := by
    have h_eq : ∫⁻ y in K, ‖‖u y‖ * ‖b y‖‖ₑ = ∫⁻ y in K, ‖u y‖ₑ * ‖b y‖ₑ :=
      lintegral_congr fun y ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    have h_holder := lintegral_enorm_mul_enorm_le (ν := volume.restrict K) hpp'.symm
      (hu_mem.aestronglyMeasurable.restrict (s := K))
      (hb_loc.aestronglyMeasurable.restrict (s := K))
    have hu_lt : eLpNorm u p' (volume.restrict K) < ⊤ :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hu_mem.eLpNorm_lt_top
    exact h_eq ▸ h_holder.trans_lt (ENNReal.mul_lt_top hu_lt hb_lp)
  exact ⟨hm1, h_en⟩

end RenormalizedIntegrability

end MeasureTheory.ContinuityTransportProof
