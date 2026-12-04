module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoySymmetry

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# 2-Rectangle Green Pairing and Boundary Limit on Real Denjoy Domains

This module establishes the 2-rectangle Green/Stokes pairing theorem
`Complex.Denjoy.denjoy_two_rect_green_limit` for real-symmetric $C^1$ functions $\Psi$ on
$\mathbb{C} \setminus \mathbb{R}$ paired against bounded holomorphic functions
$H \in H^\infty(\mathbb{C} \setminus E)$ with $O(|z|^{-2})$ decay at infinity and $L^2(\mathbb{R})$
boundary values $H_\pm$ agreeing a.e. on $E^c$, where $E \subseteq \mathbb{R}$ is compact with
$\mathrm{vol}(\partial E) = 0$.
-/

open Set Metric Filter MeasureTheory Topology
open scoped ENNReal NNReal Real Interval ComplexOrder

namespace Complex.Denjoy

/-! ### Private Wirtinger, Fubini, Decay, and $L^2$ Convergence Helpers -/

private lemma wirtinger_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    Complex.I * fderiv ℝ f z 1 - fderiv ℝ f z Complex.I = 0 := by
  have hfd : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv f z)).restrictScalars ℝ) z :=
    hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [hfd.fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul]
  ring

private lemma wirtinger_mul_holomorphic {u v : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℂ v z) :
    Complex.I * fderiv ℝ (fun w ↦ u w * v w) z 1 -
        fderiv ℝ (fun w ↦ u w * v w) z Complex.I =
      (Complex.I * fderiv ℝ u z 1 - fderiv ℝ u z Complex.I) * v z := by
  have hmul : HasFDerivAt (fun w ↦ u w * v w)
      (u z • fderiv ℝ v z + v z • fderiv ℝ u z) z :=
    hu.hasFDerivAt.mul (hv.restrictScalars ℝ).hasFDerivAt
  rw [hmul.fderiv]
  have hv0 := wirtinger_of_differentiableAt_complex hv
  simp only [add_apply, smul_apply, smul_eq_mul]
  linear_combination u z * hv0

private lemma measurableSet_reProdIm {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ×ℂ t) :=
  (hs.prod ht).preimage Complex.measurableEquivRealProd.measurable

private lemma setIntegral_Ioc_reProdIm_eq_iterated {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {Φ : ℂ → ℂ} (hΦ : IntegrableOn Φ (Set.Ioc a b ×ℂ Set.Ioc c d) volume) :
    ∫ x in a..b, ∫ y in c..d, Φ ((x : ℂ) + (y : ℂ) * Complex.I) =
      ∫ z in Set.Ioc a b ×ℂ Set.Ioc c d, Φ z := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Ioc a b ×ˢ Set.Ioc c d) =
      Set.Ioc a b ×ℂ Set.Ioc c d := rfl
  have heq_symm : ∀ p : ℝ × ℝ,
      Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p ↦ by
    apply Complex.ext <;> simp
  have hcomp : ∫ z in Set.Ioc a b ×ℂ Set.Ioc c d, Φ z =
      ∫ p in Set.Ioc a b ×ˢ Set.Ioc c d, Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∂volume := by
    have h1 := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ ↦ Φ (Complex.measurableEquivRealProd.symm p))
      (Set.Ioc a b ×ˢ Set.Ioc c d)
    simp only [hpre, MeasurableEquiv.symm_apply_apply] at h1
    rw [h1]
    exact integral_congr_ae (.of_forall fun p ↦ by dsimp only; rw [heq_symm])
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ Φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Ioc a b ×ˢ Set.Ioc c d) (volume.prod volume) := by
    have hmp := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (Set.Ioc a b ×ˢ Set.Ioc c d)
    have h2 : Integrable (fun p : ℝ × ℝ ↦ Φ (Complex.measurableEquivRealProd.symm p))
        ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioc a b ×ˢ Set.Ioc c d)) := by
      rw [← hmp.map_eq]
      refine (Complex.measurableEquivRealProd.measurableEmbedding.integrable_map_iff).mpr ?_
      have hcomp_id : (fun p : ℝ × ℝ ↦ Φ (Complex.measurableEquivRealProd.symm p)) ∘
          Complex.measurableEquivRealProd = Φ := funext fun z ↦ by
        simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
      rw [hcomp_id, hpre]
      exact hΦ
    rw [Measure.volume_eq_prod] at h2
    exact h2.congr (.of_forall fun p ↦ by dsimp only; rw [heq_symm])
  rw [hcomp, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod,
    intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ intervalIntegral.integral_of_le hcd

private lemma tendsto_setIntegral_norm_mul_of_L2 {ι : Type*} {l : Filter ι} {s : Set ℝ}
    {u : ι → ℝ → ℂ} {v : ℝ → ℂ}
    (hu_mem : ∀ᶠ i in l, MemLp (u i) 2 (volume.restrict s))
    (hv_mem : MemLp v 2 (volume.restrict s))
    (hu_lim : Tendsto (fun i ↦ ∫ x in s, ‖u i x‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x in s, ‖u i x‖ * ‖v x‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B : ℝ := ∫ x in s, ‖v x‖ ^ 2
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  set η : ℝ := ε / (2 * (B + 1))
  have hη_pos : 0 < η := by positivity
  have hsmall : ∀ᶠ i in l, ∫ x in s, ‖u i x‖ ^ 2 < ε * η :=
    ((Metric.tendsto_nhds.mp hu_lim) (ε * η) (by positivity)).mono fun i hi ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hi
  filter_upwards [hu_mem, hsmall] with i hui hlt
  have huv_int : IntegrableOn (fun x ↦ ‖u i x‖ * ‖v x‖) s volume :=
    hui.norm.integrable_mul hv_mem.norm
  have hu2_int : IntegrableOn (fun x ↦ ‖u i x‖ ^ 2) s volume :=
    (memLp_two_iff_integrable_sq_norm hui.aestronglyMeasurable).mp hui
  have hv2_int : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) s volume :=
    (memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem
  have hpt : ∀ x : ℝ, ‖u i x‖ * ‖v x‖ ≤ (1 / (2 * η)) * ‖u i x‖ ^ 2 + (η / 2) * ‖v x‖ ^ 2 :=
    fun x ↦ by
      have hmul : (‖u i x‖ * ‖v x‖) * (2 * η) ≤ ‖u i x‖ ^ 2 + η ^ 2 * ‖v x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖u i x‖ - η * ‖v x‖)]
      have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * η)).mpr hmul
      have hrhs : (‖u i x‖ ^ 2 + η ^ 2 * ‖v x‖ ^ 2) / (2 * η) =
          1 / (2 * η) * ‖u i x‖ ^ 2 + η / 2 * ‖v x‖ ^ 2 := by field_simp [hη_pos.ne']
      linarith
  have hle : ∫ x in s, ‖u i x‖ * ‖v x‖ ≤
      (1 / (2 * η)) * (∫ x in s, ‖u i x‖ ^ 2) + (η / 2) * B := by
    calc ∫ x in s, ‖u i x‖ * ‖v x‖
        ≤ ∫ x in s, ((1 / (2 * η)) * ‖u i x‖ ^ 2 + (η / 2) * ‖v x‖ ^ 2) :=
          integral_mono huv_int ((hu2_int.const_mul _).add (hv2_int.const_mul _)) hpt
      _ = (1 / (2 * η)) * (∫ x in s, ‖u i x‖ ^ 2) + (η / 2) * B := by
          rw [integral_add (hu2_int.const_mul _) (hv2_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hterm1 : (1 / (2 * η)) * (∫ x in s, ‖u i x‖ ^ 2) < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 1 / (2 * η))
    have hsimp : (1 / (2 * η)) * (ε * η) = ε / 2 := by field_simp [hη_pos.ne']
    linarith
  have hterm2 : (η / 2) * B < ε / 2 := by
    have h1 : B / (B + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h2 : (η / 2) * B = (ε / 4) * (B / (B + 1)) := by dsimp [η]; field_simp; ring
    nlinarith
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  linarith

private lemma tendsto_setIntegral_norm_of_L2_full {s : Set ℝ} [IsFiniteMeasure (volume.restrict s)]
    {u : ℝ → ℝ → ℂ}
    (hu_mem : ∀ y : ℝ, 0 < y → MemLp (u y) 2 volume)
    (hu_lim : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖u y x‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun y : ℝ ↦ ∫ x in s, ‖u y x‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hs_lim : Tendsto (fun y : ℝ ↦ ∫ x in s, ‖u y x‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hu_lim
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact setIntegral_le_integral
      ((memLp_two_iff_integrable_sq_norm (hu_mem y hy).aestronglyMeasurable).mp (hu_mem y hy))
      (.of_forall fun _ ↦ sq_nonneg _)
  simpa only [norm_one, mul_one] using tendsto_setIntegral_norm_mul_of_L2
    (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); exact (hu_mem y hy).restrict s)
    (memLp_const (p := 2) (1 : ℂ)) hs_lim

private lemma norm_le_inv_one_add_sq_of_decay {H : ℂ → ℂ} {M_H C_H R_H : ℝ}
    (hM_H : 0 ≤ M_H) (hC_H : 0 ≤ C_H) (hR_H : 1 ≤ R_H)
    (hH_bdd : ∀ z : ℂ, z.im ≠ 0 → ‖H z‖ ≤ M_H)
    (hH_dec : ∀ z : ℂ, R_H ≤ ‖z‖ → ‖H z‖ ≤ C_H / ‖z‖ ^ 2)
    {x y : ℝ} (hy : y ≠ 0) :
    ‖H ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (2 * C_H + M_H * (1 + R_H ^ 2)) * (1 + x ^ 2)⁻¹ := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hzim : z.im ≠ 0 := by simpa [z] using hy
  have hxle : |x| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have h1pos : 0 < 1 + x ^ 2 := by positivity
  by_cases hbig : R_H ≤ |x|
  · have hzR : R_H ≤ ‖z‖ := hbig.trans hxle
    have hzn_pos : 0 < ‖z‖ := lt_of_lt_of_le (by linarith) hzR
    have hx1 : 1 ≤ |x| := hR_H.trans hbig
    have hx2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x, hx1]
    have hz2 : x ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hxle 2
    have hinv : (‖z‖ ^ 2)⁻¹ ≤ 2 * (1 + x ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (sq_pos_of_pos hzn_pos) h1pos]
      nlinarith
    calc ‖H z‖ ≤ C_H / ‖z‖ ^ 2 := hH_dec z hzR
      _ = C_H * (‖z‖ ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ C_H * (2 * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hC_H
      _ = (2 * C_H) * (1 + x ^ 2)⁻¹ := by ring
      _ ≤ (2 * C_H + M_H * (1 + R_H ^ 2)) * (1 + x ^ 2)⁻¹ := by
          gcongr; nlinarith [sq_nonneg R_H]
  · push Not at hbig
    have hx2 : x ^ 2 ≤ R_H ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hbig.le 2
    have hfrac : 1 ≤ (1 + R_H ^ 2) * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div h1pos]; linarith
    calc ‖H z‖ ≤ M_H := hH_bdd z hzim
      _ = M_H * 1 := (mul_one _).symm
      _ ≤ M_H * ((1 + R_H ^ 2) * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hfrac hM_H
      _ = (M_H * (1 + R_H ^ 2)) * (1 + x ^ 2)⁻¹ := by ring
      _ ≤ (2 * C_H + M_H * (1 + R_H ^ 2)) * (1 + x ^ 2)⁻¹ := by gcongr; linarith

private lemma two_rect_green_halfPlane {f Φp Φm : ℂ → ℂ} {C_f R_H : ℝ}
    (hCf : 0 ≤ C_f) (hR_H : 1 ≤ R_H)
    (hf_uhp : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℝ f w ∧
      Complex.I * fderiv ℝ f w 1 - fderiv ℝ f w Complex.I = Φp w)
    (hf_lhp : ∀ w : ℂ, w.im < 0 → DifferentiableAt ℝ f w ∧
      Complex.I * fderiv ℝ f w 1 - fderiv ℝ f w Complex.I = Φm (starRingEnd ℂ w))
    (hf_dec : ∀ z : ℂ, z.im ≠ 0 → R_H ≤ ‖z‖ → ‖f z‖ ≤ C_f / ‖z‖ ^ 2)
    (hslice_int : ∀ y : ℝ, y ≠ 0 →
      Integrable (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I)) volume)
    (hΦp_int : IntegrableOn Φp {w : ℂ | 0 < w.im} volume)
    (hΦm_int : IntegrableOn Φm {w : ℂ | 0 < w.im} volume)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∫ x : ℝ, (f ((x : ℂ) + (y₀ : ℂ) * Complex.I) - f ((x : ℂ) - (y₀ : ℂ) * Complex.I)) =
      ∫ z in {w : ℂ | y₀ < w.im}, (Φp z + Φm z) := by
  have hconj_mp : MeasurePreserving (starRingEnd ℂ) volume volume := by
    have h1 := Complex.volume_preserving_equiv_real_prod
    have heq : (starRingEnd ℂ : ℂ → ℂ) =
        Complex.measurableEquivRealProd.symm ∘ Prod.map id Neg.neg ∘
          Complex.measurableEquivRealProd := funext fun w ↦ by apply Complex.ext <;> simp
    rw [heq]
    exact (h1.symm.comp ((MeasurePreserving.id volume).prod
      (Measure.measurePreserving_neg volume))).comp h1
  have hΦm_lhp : IntegrableOn (fun w ↦ Φm (starRingEnd ℂ w)) {w : ℂ | w.im < 0} volume := by
    have hpre : (starRingEnd ℂ) ⁻¹' {w : ℂ | 0 < w.im} = {w : ℂ | w.im < 0} := by ext w; simp
    rw [← hpre]
    exact (hconj_mp.integrableOn_comp_preimage
      Complex.conjCLE.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hΦm_int
  have hrect_eq : ∀ A : ℝ, max y₀ R_H < A →
      ((∫ x in (-A)..A, f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) -
        (∫ x in (-A)..A, f ((x : ℂ) - (y₀ : ℂ) * Complex.I))) +
      ((-(∫ x in (-A)..A, f ((x : ℂ) + (A : ℂ) * Complex.I)) +
        (∫ x in (-A)..A, f ((x : ℂ) - (A : ℂ) * Complex.I))) +
       (Complex.I * (∫ t in y₀..A, f ((A : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in y₀..A, f ((-A : ℂ) + (t : ℂ) * Complex.I))) +
       (Complex.I * (∫ t in (-A)..(-y₀), f ((A : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-A)..(-y₀), f ((-A : ℂ) + (t : ℂ) * Complex.I)))) =
      ∫ z in Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A, (Φp z + Φm z) := fun A hA ↦ by
    have hAy : y₀ < A := (le_max_left _ _).trans_lt hA
    have hIoc_sub : Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A ⊆ {w : ℂ | 0 < w.im} :=
      fun _ hw ↦ hy₀.trans hw.2.1
    set zp : ℂ := (-A : ℂ) + (y₀ : ℂ) * Complex.I
    set wp : ℂ := (A : ℂ) + (A : ℂ) * Complex.I
    have hzp_re : zp.re = -A := by simp [zp]
    have hzp_im : zp.im = y₀ := by simp [zp]
    have hwp_re : wp.re = A := by simp [wp]
    have hwp_im : wp.im = A := by simp [wp]
    have hRp_sub : ([[zp.re, wp.re]] ×ℂ [[zp.im, wp.im]]) ⊆ {w : ℂ | 0 < w.im} := fun w hw ↦ by
      have hw2 : w.im ∈ Set.Icc y₀ A := by
        simpa only [Set.mem_preimage, hzp_im, hwp_im, Set.uIcc_of_le hAy.le] using hw.2
      exact hy₀.trans_le hw2.1
    have hGp := Complex.integral_boundary_rect_of_differentiableOn_real f zp wp
      (fun w hw ↦ (hf_uhp w (hRp_sub hw)).1.differentiableWithinAt)
      ((hΦp_int.mono_set hRp_sub).congr_fun
        (fun w hw ↦ by simpa only [smul_eq_mul] using (hf_uhp w (hRp_sub hw)).2.symm)
        (isClosed_Icc.reProdIm isClosed_Icc).measurableSet)
    rw [hzp_re, hzp_im, hwp_re, hwp_im] at hGp
    have hGp_rhs : (∫ x in (-A)..A, ∫ t in y₀..A,
          Complex.I • fderiv ℝ f ((x : ℂ) + (t : ℂ) * Complex.I) 1 -
            fderiv ℝ f ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I) =
        ∫ z in Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A, Φp z := by
      have hcongr : ∀ x : ℝ, (∫ t in y₀..A,
            Complex.I • fderiv ℝ f ((x : ℂ) + (t : ℂ) * Complex.I) 1 -
              fderiv ℝ f ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I) =
          ∫ t in y₀..A, Φp ((x : ℂ) + (t : ℂ) * Complex.I) := fun x ↦
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hAy.le] at ht
          simpa only [smul_eq_mul] using (hf_uhp _ (by simp; linarith [ht.1])).2
      simp_rw [hcongr]
      exact setIntegral_Ioc_reProdIm_eq_iterated (by linarith) hAy.le (hΦp_int.mono_set hIoc_sub)
    set zm : ℂ := (-A : ℂ) + ((-A : ℝ) : ℂ) * Complex.I
    set wm : ℂ := (A : ℂ) + ((-y₀ : ℝ) : ℂ) * Complex.I
    have hzm_re : zm.re = -A := by simp [zm]
    have hzm_im : zm.im = -A := by simp [zm]
    have hwm_re : wm.re = A := by simp [wm]
    have hwm_im : wm.im = -y₀ := by simp [wm]
    have hRm_sub : ([[zm.re, wm.re]] ×ℂ [[zm.im, wm.im]]) ⊆ {w : ℂ | w.im < 0} := fun w hw ↦ by
      have hw2 : w.im ∈ Set.Icc (-A) (-y₀) := by
        simpa only [Set.mem_preimage, hzm_im, hwm_im,
          Set.uIcc_of_le (by linarith : -A ≤ -y₀)] using hw.2
      exact hw2.2.trans_lt (neg_lt_zero.mpr hy₀)
    have hGm := Complex.integral_boundary_rect_of_differentiableOn_real f zm wm
      (fun w hw ↦ (hf_lhp w (hRm_sub hw)).1.differentiableWithinAt)
      ((hΦm_lhp.mono_set hRm_sub).congr_fun
        (fun w hw ↦ by simpa only [smul_eq_mul] using (hf_lhp w (hRm_sub hw)).2.symm)
        (isClosed_Icc.reProdIm isClosed_Icc).measurableSet)
    rw [hzm_re, hzm_im, hwm_re, hwm_im] at hGm
    have hGm_rhs : (∫ x in (-A)..A, ∫ t in (-A)..(-y₀),
          Complex.I • fderiv ℝ f ((x : ℂ) + (t : ℂ) * Complex.I) 1 -
            fderiv ℝ f ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I) =
        ∫ z in Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A, Φm z := by
      have hcongr : ∀ x : ℝ, (∫ t in (-A)..(-y₀),
            Complex.I • fderiv ℝ f ((x : ℂ) + (t : ℂ) * Complex.I) 1 -
              fderiv ℝ f ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I) =
          ∫ t in y₀..A, Φm ((x : ℂ) + (t : ℂ) * Complex.I) := fun x ↦ by
        have h1 : (∫ t in (-A)..(-y₀),
              Complex.I • fderiv ℝ f ((x : ℂ) + (t : ℂ) * Complex.I) 1 -
                fderiv ℝ f ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I) =
            ∫ t in (-A)..(-y₀), Φm ((x : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith : -A ≤ -y₀)] at ht
            have him : ((x : ℂ) + (t : ℂ) * Complex.I).im < 0 := by simp; linarith [ht.2]
            have hct : starRingEnd ℂ ((x : ℂ) + (t : ℂ) * Complex.I) =
                (x : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
              simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
              ring
            simpa only [smul_eq_mul, hct] using (hf_lhp _ him).2
        rw [h1]
        simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -A) (b := -y₀)
          (f := fun u : ℝ ↦ Φm ((x : ℂ) + (u : ℂ) * Complex.I))
      simp_rw [hcongr]
      exact setIntegral_Ioc_reProdIm_eq_iterated (by linarith) hAy.le (hΦm_int.mono_set hIoc_sub)
    have hadd_rhs : (∫ z in Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A, Φp z) +
        (∫ z in Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A, Φm z) =
        ∫ z in Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A, (Φp z + Φm z) :=
      (integral_add (hΦp_int.mono_set hIoc_sub) (hΦm_int.mono_set hIoc_sub)).symm
    have hsum_G := congrArg₂ HAdd.hAdd hGp hGm
    rw [hGp_rhs, hGm_rhs, hadd_rhs] at hsum_G
    simp only [smul_eq_mul, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hsum_G
    rw [← hsum_G]; ring
  have houter : ∀ (hval : ℝ → ℂ) (C_e : ℝ), 0 ≤ C_e →
      (∀ A : ℝ, max y₀ R_H < A → ‖hval A‖ ≤ C_e / A) → Tendsto hval atTop (𝓝 0) :=
    fun hval C_e _ hbd ↦ squeeze_zero_norm'
      (Filter.eventually_atTop.mpr ⟨max y₀ R_H + 1, fun A hA ↦ hbd A (by linarith)⟩)
      (by simpa using tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun A : ℝ ↦ C_e / A) atTop (𝓝 0))
  have hhoriz_lim : ∀ (sgn : ℝ), |sgn| = 1 →
      Tendsto (fun A : ℝ ↦ ∫ x in (-A)..A, f ((x : ℂ) + ((sgn * A : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := fun sgn hsgn ↦ houter _ (2 * C_f) (by positivity) fun A hA ↦ by
    have hAR : R_H ≤ A := (le_max_right _ _).trans hA.le
    have hApos : 0 < A := lt_of_lt_of_le (by linarith) hAR
    have hsgn_ne : sgn ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hsgn; norm_num at hsgn
    calc ‖∫ x in (-A)..A, f ((x : ℂ) + ((sgn * A : ℝ) : ℂ) * Complex.I)‖
        ≤ (C_f / A ^ 2) * |A - (-A)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ by
            have hzn : A ≤ ‖(x : ℂ) + ((sgn * A : ℝ) : ℂ) * Complex.I‖ := by
              have h1 := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * A : ℝ) : ℂ) * Complex.I)
              simpa [abs_mul, hsgn, abs_of_pos hApos] using h1
            exact (hf_dec _ (by simp [hsgn_ne, hApos.ne']) (hAR.trans hzn)).trans
              (div_le_div_of_nonneg_left hCf (sq_pos_of_pos hApos)
                (pow_le_pow_left₀ hApos.le hzn 2))
      _ = 2 * C_f / A := by
          rw [show A - (-A) = 2 * A by ring, abs_of_pos (by positivity)]; field_simp [hApos.ne']
  have hvert_lim : ∀ (sgn : ℝ) (lo hi : ℝ → ℝ), |sgn| = 1 →
      (∀ A : ℝ, max y₀ R_H < A → ∀ t ∈ Set.uIoc (lo A) (hi A), t ≠ 0) →
      (∀ A : ℝ, max y₀ R_H < A → |hi A - lo A| ≤ A) →
      Tendsto (fun A : ℝ ↦ ∫ t in lo A..hi A, f (((sgn * A : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        atTop (𝓝 0) := fun sgn lo hi hsgn htne hlen ↦ houter _ C_f hCf fun A hA ↦ by
    have hAR : R_H ≤ A := (le_max_right _ _).trans hA.le
    have hApos : 0 < A := lt_of_lt_of_le (by linarith) hAR
    calc ‖∫ t in lo A..hi A, f (((sgn * A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (C_f / A ^ 2) * |hi A - lo A| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
            have hzn : A ≤ ‖((sgn * A : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by
              have h1 := Complex.abs_re_le_norm (((sgn * A : ℝ) : ℂ) + (t : ℂ) * Complex.I)
              simpa [abs_mul, hsgn, abs_of_pos hApos] using h1
            exact (hf_dec _ (by simpa using htne A hA t ht) (hAR.trans hzn)).trans
              (div_le_div_of_nonneg_left hCf (sq_pos_of_pos hApos)
                (pow_le_pow_left₀ hApos.le hzn 2))
      _ ≤ (C_f / A ^ 2) * A := mul_le_mul_of_nonneg_left (hlen A hA) (by positivity)
      _ = C_f / A := by field_simp [hApos.ne']
  have htop_lim : Tendsto (fun A : ℝ ↦ ∫ x in (-A)..A, f ((x : ℂ) + (A : ℂ) * Complex.I))
      atTop (𝓝 0) := by simpa using hhoriz_lim 1 (by norm_num)
  have hbot_lim : Tendsto (fun A : ℝ ↦ ∫ x in (-A)..A, f ((x : ℂ) - (A : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine (hhoriz_lim (-1) (by norm_num)).congr fun A ↦
      intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1; push_cast; ring
  have htne_pos : ∀ A : ℝ, max y₀ R_H < A → ∀ t ∈ Set.uIoc y₀ A, t ≠ 0 := fun A hA t ht ↦ by
    rw [Set.uIoc_of_le ((le_max_left _ _).trans_lt hA).le] at ht; linarith [ht.1]
  have htne_neg : ∀ A : ℝ, max y₀ R_H < A → ∀ t ∈ Set.uIoc (-A) (-y₀), t ≠ 0 := fun A hA t ht ↦ by
    rw [Set.uIoc_of_le (by linarith [(le_max_left _ _).trans_lt hA] : -A ≤ -y₀)] at ht
    linarith [ht.2]
  have hlen_pos : ∀ A : ℝ, max y₀ R_H < A → |A - y₀| ≤ A := fun A hA ↦ by
    have hAy : y₀ < A := (le_max_left _ _).trans_lt hA
    rw [abs_of_pos (sub_pos.mpr hAy)]; linarith
  have hlen_neg : ∀ A : ℝ, max y₀ R_H < A → |(-y₀) - (-A)| ≤ A := fun A hA ↦ by
    have hAy : y₀ < A := (le_max_left _ _).trans_lt hA
    rw [show -y₀ - (-A) = A - y₀ by ring, abs_of_pos (sub_pos.mpr hAy)]; linarith
  have hrp_lim : Tendsto (fun A : ℝ ↦ ∫ t in y₀..A, f ((A : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    simpa using hvert_lim 1 (fun _ ↦ y₀) (fun A ↦ A) (by norm_num) htne_pos hlen_pos
  have hlp_lim : Tendsto (fun A : ℝ ↦ ∫ t in y₀..A, f ((-A : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    simpa using hvert_lim (-1) (fun _ ↦ y₀) (fun A ↦ A) (by norm_num) htne_pos hlen_pos
  have hrm_lim : Tendsto (fun A : ℝ ↦ ∫ t in (-A)..(-y₀), f ((A : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    simpa using hvert_lim 1 (fun A ↦ -A) (fun _ ↦ -y₀) (by norm_num) htne_neg hlen_neg
  have hlm_lim : Tendsto (fun A : ℝ ↦ ∫ t in (-A)..(-y₀), f ((-A : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    simpa using hvert_lim (-1) (fun A ↦ -A) (fun _ ↦ -y₀) (by norm_num) htne_neg hlen_neg
  have hmain_p : Tendsto (fun A : ℝ ↦ ∫ x in (-A)..A, f ((x : ℂ) + (y₀ : ℂ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, f ((x : ℂ) + (y₀ : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (hslice_int y₀ hy₀.ne') tendsto_neg_atTop_atBot tendsto_id
  have hslice_m : Integrable (fun x : ℝ ↦ f ((x : ℂ) - (y₀ : ℂ) * Complex.I)) volume := by
    simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
      hslice_int (-y₀) (neg_ne_zero.mpr hy₀.ne')
  have hmain_m : Tendsto (fun A : ℝ ↦ ∫ x in (-A)..A, f ((x : ℂ) - (y₀ : ℂ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, f ((x : ℂ) - (y₀ : ℂ) * Complex.I))) := by
    simpa only [id_eq, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
      intervalIntegral_tendsto_integral (hslice_int (-y₀) (neg_ne_zero.mpr hy₀.ne'))
        tendsto_neg_atTop_atBot tendsto_id
  have hlhs_lim : Tendsto (fun A : ℝ ↦
      ((∫ x in (-A)..A, f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) -
        (∫ x in (-A)..A, f ((x : ℂ) - (y₀ : ℂ) * Complex.I))) +
      ((-(∫ x in (-A)..A, f ((x : ℂ) + (A : ℂ) * Complex.I)) +
        (∫ x in (-A)..A, f ((x : ℂ) - (A : ℂ) * Complex.I))) +
       (Complex.I * (∫ t in y₀..A, f ((A : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in y₀..A, f ((-A : ℂ) + (t : ℂ) * Complex.I))) +
       (Complex.I * (∫ t in (-A)..(-y₀), f ((A : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-A)..(-y₀), f ((-A : ℂ) + (t : ℂ) * Complex.I)))))
      atTop (𝓝 (∫ x : ℝ, (f ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
        f ((x : ℂ) - (y₀ : ℂ) * Complex.I)))) := by
    rw [integral_sub (hslice_int y₀ hy₀.ne') hslice_m]
    have h0 := ((htop_lim.neg.add hbot_lim).add
      ((hrp_lim.const_mul Complex.I).sub (hlp_lim.const_mul Complex.I))).add
      ((hrm_lim.const_mul Complex.I).sub (hlm_lim.const_mul Complex.I))
    simpa using (hmain_p.sub hmain_m).add h0
  have hrhs_lim : Tendsto (fun A : ℝ ↦ ∫ z in Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A, (Φp z + Φm z))
      atTop (𝓝 (∫ z in {w : ℂ | y₀ < w.im}, (Φp z + Φm z))) := by
    have hmeas_y₀ : MeasurableSet {w : ℂ | y₀ < w.im} :=
      measurableSet_lt measurable_const Complex.continuous_im.measurable
    have hsub_y₀ : {w : ℂ | y₀ < w.im} ⊆ {w : ℂ | 0 < w.im} := fun _ hw ↦ hy₀.trans hw
    have hΦsum_int : IntegrableOn (fun w ↦ Φp w + Φm w) {w : ℂ | y₀ < w.im} volume :=
      (hΦp_int.add hΦm_int).mono_set hsub_y₀
    have hind_eq : ∀ A : ℝ, ∫ z in Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A, (Φp z + Φm z) =
        ∫ z in {w : ℂ | y₀ < w.im},
          (Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A).indicator (fun w ↦ Φp w + Φm w) z := fun A ↦ by
      have hm := measurableSet_reProdIm (s := Set.Ioc (-A) A) (t := Set.Ioc y₀ A)
        measurableSet_Ioc measurableSet_Ioc
      rw [integral_indicator hm, Measure.restrict_restrict hm,
        inter_eq_left.mpr fun _ (hw : _ ∈ Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A) ↦ hw.2.1]
    simp_rw [hind_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖Φp w + Φm w‖) ?_ ?_
      hΦsum_int.norm ?_
    · exact .of_forall fun A ↦ hΦsum_int.aestronglyMeasurable.indicator
        (measurableSet_reProdIm measurableSet_Ioc measurableSet_Ioc)
    · exact .of_forall fun A ↦ .of_forall fun w ↦ by
        by_cases hw : w ∈ Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A
        · simp [Set.indicator_of_mem hw]
        · simp [Set.indicator_of_notMem hw, norm_nonneg]
    · refine (ae_restrict_iff' hmeas_y₀).mpr (.of_forall fun w (hw : y₀ < w.im) ↦ ?_)
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨max |w.re| w.im + 1,
        fun A hA ↦ ?_⟩)
      have hmem : w ∈ Set.Ioc (-A) A ×ℂ Set.Ioc y₀ A := by
        have h1 : |w.re| < A := (le_max_left _ _).trans_lt (by linarith)
        have h2 : w.im < A := (le_max_right _ _).trans_lt (by linarith)
        exact ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩, ⟨hw, h2.le⟩⟩
      exact (Set.indicator_of_mem hmem (fun z ↦ Φp z + Φm z)).symm
  exact tendsto_nhds_unique hlhs_lim
    (hrhs_lim.congr' (Filter.eventually_atTop.mpr ⟨max y₀ R_H + 1,
      fun A hA ↦ (hrect_eq A (by linarith)).symm⟩))

private lemma tendsto_diff_slice_setIntegral_of_L2 {S : Set ℝ} [IsFiniteMeasure (volume.restrict S)]
    (hS_meas : MeasurableSet S) {Ψ H : ℂ → ℂ} {H_plus H_minus a_p a_m : ℝ → ℂ}
    {M_Ψ M_H M_a : ℝ} (hMΨ : 0 ≤ M_Ψ)
    (hΨ_le : ∀ z : ℂ, ‖Ψ z‖ ≤ M_Ψ)
    (hH_le : ∀ z : ℂ, z.im ≠ 0 → ‖H z‖ ≤ M_H)
    (hΨ_cp : ∀ y : ℝ, 0 < y → Continuous (fun x : ℝ ↦ Ψ ((x : ℂ) + (y : ℂ) * Complex.I)))
    (hΨ_cm : ∀ y : ℝ, 0 < y → Continuous (fun x : ℝ ↦ Ψ ((x : ℂ) - (y : ℂ) * Complex.I)))
    (hH_cp : ∀ y : ℝ, 0 < y → Continuous (fun x : ℝ ↦ H ((x : ℂ) + (y : ℂ) * Complex.I)))
    (hH_cm : ∀ y : ℝ, 0 < y → Continuous (fun x : ℝ ↦ H ((x : ℂ) - (y : ℂ) * Complex.I)))
    (hHp_mem2 : MemLp H_plus 2 volume) (hHm_mem2 : MemLp H_minus 2 volume)
    (hHp_diff_mem2 : ∀ y : ℝ, 0 < y →
      MemLp (fun x : ℝ ↦ H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x) 2 volume)
    (hHm_diff_mem2 : ∀ y : ℝ, 0 < y →
      MemLp (fun x : ℝ ↦ H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x) 2 volume)
    (hHp_L2 : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hHm_L2 : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ha_p_sm : StronglyMeasurable a_p) (ha_m_sm : StronglyMeasurable a_m)
    (hMa : ∀ x ∈ S, ‖a_p x‖ ≤ M_a ∧ ‖a_m x‖ ≤ M_a)
    (hΨp_S : Tendsto (fun y : ℝ ↦ ∫ x in S, ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - a_p x‖ *
      ‖H_plus x‖) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hΨm_S : Tendsto (fun y : ℝ ↦ ∫ x in S, ‖Ψ ((x : ℂ) - (y : ℂ) * Complex.I) - a_m x‖ *
      ‖H_minus x‖) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun y : ℝ ↦ ∫ x in S,
        (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
         Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in S, (a_p x * H_plus x - a_m x * H_minus x))) := by
  have hH_p_L1 := tendsto_setIntegral_norm_of_L2_full (s := S) hHp_diff_mem2 hHp_L2
  have hH_m_L1 := tendsto_setIntegral_norm_of_L2_full (s := S) hHm_diff_mem2 hHm_L2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htop : Tendsto (fun y : ℝ ↦
      M_Ψ * (∫ x in S, ‖H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x‖) +
      (∫ x in S, ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - a_p x‖ * ‖H_plus x‖) +
      (M_Ψ * (∫ x in S, ‖H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x‖) +
       (∫ x in S, ‖Ψ ((x : ℂ) - (y : ℂ) * Complex.I) - a_m x‖ * ‖H_minus x‖)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((hH_p_L1.const_mul M_Ψ).add hΨp_S).add ((hH_m_L1.const_mul M_Ψ).add hΨm_S)
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ htop
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hHp_S1 : IntegrableOn H_plus S volume := (hHp_mem2.restrict S).integrable one_le_two
  have hHm_S1 : IntegrableOn H_minus S volume := (hHm_mem2.restrict S).integrable one_le_two
  have hint_lhs : IntegrableOn (fun x : ℝ ↦
      Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
      Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)) S volume :=
    ((MemLp.of_bound ((hΨ_cp y hy).mul (hH_cp y hy)).aestronglyMeasurable.restrict (M_Ψ * M_H)
      (.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; rw [norm_mul]
        exact mul_le_mul (hΨ_le _) (hH_le _ (by simpa using hy.ne'))
          (norm_nonneg _) hMΨ)).integrable one_le_two).sub
    ((MemLp.of_bound ((hΨ_cm y hy).mul (hH_cm y hy)).aestronglyMeasurable.restrict (M_Ψ * M_H)
      (.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; rw [norm_mul]
        exact mul_le_mul (hΨ_le _) (hH_le _ (by simp [hy.ne']))
          (norm_nonneg _) hMΨ)).integrable one_le_two)
  have hint_lim : IntegrableOn (fun x : ℝ ↦ a_p x * H_plus x - a_m x * H_minus x) S volume :=
    (hHp_S1.bdd_mul ha_p_sm.aestronglyMeasurable.restrict
      ((ae_restrict_iff' hS_meas).mpr (.of_forall fun x hx ↦ (hMa x hx).1))).sub
    (hHm_S1.bdd_mul ha_m_sm.aestronglyMeasurable.restrict
      ((ae_restrict_iff' hS_meas).mpr (.of_forall fun x hx ↦ (hMa x hx).2)))
  have hi1 : IntegrableOn (fun x : ℝ ↦ M_Ψ * ‖H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x‖)
      S volume := (((hHp_diff_mem2 y hy).restrict S).integrable one_le_two).norm.const_mul M_Ψ
  have hi2 : IntegrableOn (fun x : ℝ ↦ ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - a_p x‖ *
      ‖H_plus x‖) S volume :=
    hHp_S1.norm.bdd_mul
      ((hΨ_cp y hy).stronglyMeasurable.sub ha_p_sm).norm.aestronglyMeasurable.restrict
      ((ae_restrict_iff' hS_meas).mpr (.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hΨ_le _) (hMa x hx).1)))
  have hi3 : IntegrableOn (fun x : ℝ ↦ M_Ψ * ‖H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x‖)
      S volume := (((hHm_diff_mem2 y hy).restrict S).integrable one_le_two).norm.const_mul M_Ψ
  have hi4 : IntegrableOn (fun x : ℝ ↦ ‖Ψ ((x : ℂ) - (y : ℂ) * Complex.I) - a_m x‖ *
      ‖H_minus x‖) S volume :=
    hHm_S1.norm.bdd_mul
      ((hΨ_cm y hy).stronglyMeasurable.sub ha_m_sm).norm.aestronglyMeasurable.restrict
      ((ae_restrict_iff' hS_meas).mpr (.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hΨ_le _) (hMa x hx).2)))
  have hi12 : IntegrableOn (fun x : ℝ ↦
      M_Ψ * ‖H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x‖ +
      ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - a_p x‖ * ‖H_plus x‖) S volume := hi1.add hi2
  have hi34 : IntegrableOn (fun x : ℝ ↦
      M_Ψ * ‖H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x‖ +
      ‖Ψ ((x : ℂ) - (y : ℂ) * Complex.I) - a_m x‖ * ‖H_minus x‖) S volume := hi3.add hi4
  rw [← integral_sub hint_lhs hint_lim]
  calc ‖∫ x in S, ((Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)) -
        (a_p x * H_plus x - a_m x * H_minus x))‖
      ≤ ∫ x in S, ‖(Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)) -
        (a_p x * H_plus x - a_m x * H_minus x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in S, ((M_Ψ * ‖H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x‖ +
          ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - a_p x‖ * ‖H_plus x‖) +
        (M_Ψ * ‖H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x‖ +
          ‖Ψ ((x : ℂ) - (y : ℂ) * Complex.I) - a_m x‖ * ‖H_minus x‖)) := by
      refine setIntegral_mono_on (hint_lhs.sub hint_lim).norm (hi12.add hi34) hS_meas fun x _ ↦ ?_
      have hrew : (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)) -
        (a_p x * H_plus x - a_m x * H_minus x) =
        (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * (H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x) +
          (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - a_p x) * H_plus x) -
        (Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * (H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x) +
          (Ψ ((x : ℂ) - (y : ℂ) * Complex.I) - a_m x) * H_minus x) := by ring
      rw [hrew]
      have h1 := norm_sub_le
        (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * (H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x) +
          (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - a_p x) * H_plus x)
        (Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * (H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x) +
          (Ψ ((x : ℂ) - (y : ℂ) * Complex.I) - a_m x) * H_minus x)
      have h2 := norm_add_le
        (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * (H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x))
        ((Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - a_p x) * H_plus x)
      have h3 := norm_add_le
        (Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * (H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x))
        ((Ψ ((x : ℂ) - (y : ℂ) * Complex.I) - a_m x) * H_minus x)
      rw [norm_mul, norm_mul] at h2 h3
      have h4 := mul_le_mul_of_nonneg_right (hΨ_le ((x : ℂ) + (y : ℂ) * Complex.I))
        (norm_nonneg (H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x))
      have h5 := mul_le_mul_of_nonneg_right (hΨ_le ((x : ℂ) - (y : ℂ) * Complex.I))
        (norm_nonneg (H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x))
      linarith
    _ = M_Ψ * (∫ x in S, ‖H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x‖) +
        (∫ x in S, ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - a_p x‖ * ‖H_plus x‖) +
        (M_Ψ * (∫ x in S, ‖H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x‖) +
         (∫ x in S, ‖Ψ ((x : ℂ) - (y : ℂ) * Complex.I) - a_m x‖ * ‖H_minus x‖)) := by
      rw [integral_add hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4,
        integral_const_mul, integral_const_mul]

/-! ### Public 2-Rectangle Green-Limit Theorem -/

public section

/-- 2-rectangle Green-limit pairing on a real Denjoy domain $\mathbb{C} \setminus E$:
if $\Psi : \mathbb{C} \to \mathbb{C}$ is bounded, real-symmetric across $\mathbb{R}$,
$\mathbb{R}$-differentiable on $\mathbb{C} \setminus \mathbb{R}$ with integrable Wirtinger bulk
$\Phi_+, \Phi_-$ against $H \in H^\infty(\mathbb{C} \setminus E)$ ($O(|z|^{-2})$ decay and
$L^2(\mathbb{R})$ boundary values $H_\pm$ agreeing a.e. on $E^c$), agrees with a bounded
holomorphic $g_+$ near $\mathrm{int}(E)$ (whose $L^2_{\mathrm{loc}}$ boundary value is $g_b$), and
has real-valued vertical limits on $E^c$, then
$$\int_E \bigl(g_b H_+ - \overline{g_b} H_-\bigr)\,dx = \int_{\mathbb{C}_+} (\Phi_+ + \Phi_-).$$ -/
theorem denjoy_two_rect_green_limit
    {E : Set ℝ} (hE : IsCompact E) (hfr : volume (frontier E) = 0)
    {Ψ Φp Φm H g_plus : ℂ → ℂ} {H_plus H_minus g_b h0r : ℝ → ℂ} {M_Ψ C_disk C_h0 R : ℝ}
    (hMΨ : 0 < M_Ψ) (hE_sub : E ⊆ Set.Icc (-R) R)
    (hΨ_le : ∀ z : ℂ, ‖Ψ z‖ ≤ M_Ψ)
    (hΨ_conj_m : ∀ (x y : ℝ), 0 < y →
      Ψ ((x : ℂ) - (y : ℂ) * Complex.I) = starRingEnd ℂ (Ψ ((x : ℂ) + (y : ℂ) * Complex.I)))
    (hΨ_uhp : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℝ Ψ w ∧
      (Complex.I * fderiv ℝ Ψ w 1 - fderiv ℝ Ψ w Complex.I) * H w = Φp w)
    (hΨ_lhp : ∀ w : ℂ, w.im < 0 → DifferentiableAt ℝ Ψ w ∧
      (Complex.I * fderiv ℝ Ψ w 1 - fderiv ℝ Ψ w Complex.I) * H w = Φm (starRingEnd ℂ w))
    (hΦp_int : IntegrableOn Φp {w : ℂ | 0 < w.im} volume)
    (hΦm_int : IntegrableOn Φm {w : ℂ | 0 < w.im} volume)
    (hH_bh : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H)
    (hH_dec : ∃ C_H R_H : ℝ, ∀ z : ℂ, R_H ≤ ‖z‖ → ‖H z‖ ≤ C_H / ‖z‖ ^ 2)
    (hHp_mem2 : MemLp H_plus 2 volume) (hHm_mem2 : MemLp H_minus 2 volume)
    (hH_ae_Ec : H_plus =ᵐ[volume.restrict Eᶜ] H_minus)
    (hHp_L2 : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hHm_L2 : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hgp_hol : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g_plus)
    (hgp_le : ∀ z : ℂ, 0 < z.im → ‖g_plus z‖ ≤ C_disk)
    (hgb_sm : StronglyMeasurable g_b) (hgb_le : ∀ x : ℝ, ‖g_b x‖ ≤ C_disk)
    (hgb_L2 : Tendsto (fun y : ℝ ↦ ∫ x in Set.Icc (-R) R,
      ‖g_plus ((x : ℂ) + (y : ℂ) * Complex.I) - g_b x‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hΨ_eq_gp : ∀ x ∈ interior E, ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      Ψ ((x : ℂ) + (y : ℂ) * Complex.I) = g_plus ((x : ℂ) + (y : ℂ) * Complex.I))
    (hh0r_sm : StronglyMeasurable h0r)
    (hh0r_le : ∀ x ∈ Set.Icc (-R) R \ E, ‖h0r x‖ ≤ C_h0)
    (hh0r_sym : ∀ x ∈ Set.Icc (-R) R \ E, h0r x = starRingEnd ℂ (h0r x))
    (hΨ_h0_lim : ∀ x ∈ Set.Icc (-R) R \ E,
      Tendsto (fun y : ℝ ↦ Ψ ((x : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (h0r x)))
    (hΨ_tail_lim : ∀ x ∈ (Set.Icc (-R) R)ᶜ, ∃ c : ℂ, starRingEnd ℂ c = c ∧
      Tendsto (fun y : ℝ ↦ Ψ ((x : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    ∫ x in E, (g_b x * H_plus x - starRingEnd ℂ (g_b x) * H_minus x) =
      ∫ z in {w : ℂ | 0 < w.im}, (Φp z + Φm z) := by
  set Ω : Set ℂ := (Complex.ofReal '' E)ᶜ
  set UHP : Set ℂ := {w : ℂ | 0 < w.im}
  set K : Set ℝ := Set.Icc (-R) R
  have hΩ_open : IsOpen Ω := (hE.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hUHP_open : IsOpen UHP := isOpen_lt continuous_const Complex.continuous_im
  have hUHP_sub : UHP ⊆ Ω := fun z (hz : 0 < z.im) ⟨x, _, hxz⟩ ↦ by
    have := congrArg Complex.im hxz; simp at this; linarith
  have hLHP_sub : {z : ℂ | z.im < 0} ⊆ Ω := fun z (hz : z.im < 0) ⟨x, _, hxz⟩ ↦ by
    have := congrArg Complex.im hxz; simp at this; linarith
  obtain ⟨M_H, hM_H0, hH_bdd_Ω⟩ := hH_bh.exists_norm_le
  rcases hH_dec with ⟨C_H0, R_H0, hH_dec0⟩
  set R_H : ℝ := max R_H0 1
  have hR_H1 : 1 ≤ R_H := le_max_right _ _
  have hC_H0 : 0 ≤ C_H0 := by
    have h1 := hH_dec0 (R_H : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact le_max_left _ _)
    have hden : 0 < ‖(R_H : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; positivity
    by_contra hlt
    push Not at hlt
    have : C_H0 / ‖(R_H : ℂ)‖ ^ 2 < 0 := div_neg_of_neg_of_pos hlt hden
    linarith [norm_nonneg (H (R_H : ℂ))]
  have hH_dec' : ∀ z : ℂ, R_H ≤ ‖z‖ → ‖H z‖ ≤ C_H0 / ‖z‖ ^ 2 := fun z hz ↦
    hH_dec0 z ((le_max_left _ _).trans hz)
  have hH_bdd_ne0 : ∀ z : ℂ, z.im ≠ 0 → ‖H z‖ ≤ M_H := fun z hz ↦
    hH_bdd_Ω z fun ⟨t, _, htz⟩ ↦ hz (by simpa using (congrArg Complex.im htz).symm)
  have hΨ_cp : ∀ y : ℝ, 0 < y → Continuous (fun x : ℝ ↦ Ψ ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    fun y hy ↦ continuous_iff_continuousAt.mpr fun x ↦
      (hΨ_uhp _ (by simpa using hy)).1.continuousAt.comp
        (Complex.continuous_ofReal.add continuous_const).continuousAt
  have hΨ_cm : ∀ y : ℝ, 0 < y → Continuous (fun x : ℝ ↦ Ψ ((x : ℂ) - (y : ℂ) * Complex.I)) :=
    fun y hy ↦ continuous_iff_continuousAt.mpr fun x ↦
      (hΨ_lhp _ (by simpa using hy)).1.continuousAt.comp
        (Complex.continuous_ofReal.sub continuous_const).continuousAt
  have hH_cp : ∀ y : ℝ, 0 < y → Continuous (fun x : ℝ ↦ H ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    fun y hy ↦ hH_bh.differentiableOn.continuousOn.comp_continuous
      (Complex.continuous_ofReal.add continuous_const) fun x ↦
        hUHP_sub (show 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im by simpa using hy)
  have hH_cm : ∀ y : ℝ, 0 < y → Continuous (fun x : ℝ ↦ H ((x : ℂ) - (y : ℂ) * Complex.I)) :=
    fun y hy ↦ hH_bh.differentiableOn.continuousOn.comp_continuous
      (Complex.continuous_ofReal.sub continuous_const) fun _ ↦ hLHP_sub (by simp [hy])
  have hslice_int : ∀ y : ℝ, y ≠ 0 →
      Integrable (fun x : ℝ ↦ Ψ ((x : ℂ) + (y : ℂ) * Complex.I) *
        H ((x : ℂ) + (y : ℂ) * Complex.I)) volume := fun y hy ↦ by
    have hcont : Continuous (fun x : ℝ ↦ Ψ ((x : ℂ) + (y : ℂ) * Complex.I) *
        H ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have hmul := (hΨ_cm (-y) (neg_pos.mpr hlt)).mul (hH_cm (-y) (neg_pos.mpr hlt))
        exact hmul.congr fun x ↦ by
          simp only [Pi.mul_apply, Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
      · exact (hΨ_cp y hgt).mul (hH_cp y hgt)
    refine (integrable_inv_one_add_sq.const_mul
        (M_Ψ * (2 * C_H0 + M_H * (1 + R_H ^ 2)))).mono' hcont.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact (mul_le_mul (hΨ_le _)
      (norm_le_inv_one_add_sq_of_decay hM_H0 hC_H0 hR_H1 hH_bdd_ne0 hH_dec' hy)
      (norm_nonneg _) hMΨ.le).trans_eq (by ring)
  -- Step A: 2-half-plane Green identity for every y₀ > 0
  have hgreen_y : ∀ y₀ : ℝ, 0 < y₀ →
      ∫ x : ℝ, (Ψ ((x : ℂ) + (y₀ : ℂ) * Complex.I) * H ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y₀ : ℂ) * Complex.I) * H ((x : ℂ) - (y₀ : ℂ) * Complex.I)) =
        ∫ z in {w : ℂ | y₀ < w.im}, (Φp z + Φm z) := fun y₀ hy₀ ↦
    two_rect_green_halfPlane (f := fun w ↦ Ψ w * H w) (by positivity : 0 ≤ M_Ψ * C_H0) hR_H1
      (fun w hw ↦ by
        obtain ⟨hΨd, hΨw⟩ := hΨ_uhp w hw
        have hHd := (hH_bh.differentiableOn w (hUHP_sub hw)).differentiableAt
          (hΩ_open.mem_nhds (hUHP_sub hw))
        exact ⟨hΨd.mul (hHd.restrictScalars ℝ), by rw [wirtinger_mul_holomorphic hΨd hHd, hΨw]⟩)
      (fun w hw ↦ by
        obtain ⟨hΨd, hΨw⟩ := hΨ_lhp w hw
        have hHd := (hH_bh.differentiableOn w (hLHP_sub hw)).differentiableAt
          (hΩ_open.mem_nhds (hLHP_sub hw))
        exact ⟨hΨd.mul (hHd.restrictScalars ℝ), by rw [wirtinger_mul_holomorphic hΨd hHd, hΨw]⟩)
      (fun z _ hzR ↦ by
        rw [norm_mul, mul_div_assoc]
        exact mul_le_mul (hΨ_le z) (hH_dec' z hzR) (norm_nonneg _) hMΨ.le)
      hslice_int hΦp_int hΦm_int hy₀
  -- Step B: RHS limit as y₀ → 0⁺
  have hrhs_lim0 : Tendsto (fun y₀ : ℝ ↦ ∫ z in {w : ℂ | y₀ < w.im}, (Φp z + Φm z))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z in UHP, (Φp z + Φm z))) := by
    have hind_eq : ∀ y₀ : ℝ, 0 < y₀ → ∫ z in {w : ℂ | y₀ < w.im}, (Φp z + Φm z) =
        ∫ z in UHP, ({w : ℂ | y₀ < w.im}).indicator (fun w ↦ Φp w + Φm w) z := fun y₀ hy₀ ↦ by
      have hmeas : MeasurableSet {w : ℂ | y₀ < w.im} :=
        measurableSet_lt measurable_const Complex.continuous_im.measurable
      have hsub_y₀ : {w : ℂ | y₀ < w.im} ⊆ UHP := fun _ hw ↦ hy₀.trans hw
      rw [integral_indicator hmeas, Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub_y₀]
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun y₀ w ↦ ({z : ℂ | y₀ < z.im}).indicator (fun z ↦ Φp z + Φm z) w)
      (fun w ↦ ‖Φp w + Φm w‖) ?_ ?_ (hΦp_int.add hΦm_int).norm ?_).congr' ?_
    · exact .of_forall fun y₀ ↦ (hΦp_int.add hΦm_int).aestronglyMeasurable.indicator
        (measurableSet_lt measurable_const Complex.continuous_im.measurable)
    · exact .of_forall fun y₀ ↦ .of_forall fun w ↦ by
        by_cases hw : w ∈ {w : ℂ | y₀ < w.im}
        · simp [Set.indicator_of_mem hw]
        · simp [Set.indicator_of_notMem hw, norm_nonneg]
    · refine (ae_restrict_iff' hUHP_open.measurableSet).mpr (.of_forall fun w (hw : 0 < w.im) ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hw] with y₀ hy₀
      exact (Set.indicator_of_mem hy₀.2 (fun z ↦ Φp z + Φm z)).symm
    · filter_upwards [self_mem_nhdsWithin] with y₀ (hy₀ : 0 < y₀)
      exact (hind_eq y₀ hy₀).symm
  -- Step C: LHS limit as y₀ → 0⁺ via Kᶜ, interior E, and K \ E
  have hfinK : volume K ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hintE_fin : IsFiniteMeasure (volume.restrict (interior E)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (interior_subset.trans hE_sub)) hfinK.lt_top⟩
  have hKE_fin : IsFiniteMeasure (volume.restrict (K \ E)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono Set.sdiff_subset) hfinK.lt_top⟩
  have hH_slice_mem2 : ∀ y : ℝ, y ≠ 0 →
      MemLp (fun x : ℝ ↦ H ((x : ℂ) + (y : ℂ) * Complex.I)) 2 volume := fun y hy ↦ by
    have hHc : Continuous (fun x : ℝ ↦ H ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · exact (hH_cm (-y) (neg_pos.mpr hlt)).congr fun x ↦ by
          simp only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
      · exact hH_cp y hgt
    refine (memLp_two_iff_integrable_sq_norm hHc.aestronglyMeasurable).mpr ?_
    refine (integrable_inv_one_add_sq.const_mul
        (M_H * (2 * C_H0 + M_H * (1 + R_H ^ 2)))).mono'
      (hHc.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact (mul_le_mul (hH_bdd_ne0 _ (by simpa using hy))
      (norm_le_inv_one_add_sq_of_decay hM_H0 hC_H0 hR_H1 hH_bdd_ne0 hH_dec' hy)
      (norm_nonneg _) hM_H0).trans_eq (by ring)
  have hH_plus_mem2 : ∀ y : ℝ, 0 < y →
      MemLp (fun x : ℝ ↦ H ((x : ℂ) + (y : ℂ) * Complex.I) - H_plus x) 2 volume := fun y hy ↦
    (hH_slice_mem2 y hy.ne').sub hHp_mem2
  have hH_minus_mem2 : ∀ y : ℝ, 0 < y →
      MemLp (fun x : ℝ ↦ H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x) 2 volume := fun y hy ↦ by
    have h1 : (fun x : ℝ ↦ H ((x : ℂ) - (y : ℂ) * Complex.I) - H_minus x) =
        fun x : ℝ ↦ H ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) - H_minus x := funext fun x ↦ by
      simp [sub_eq_add_neg]
    rw [h1]; exact (hH_slice_mem2 (-y) (neg_ne_zero.mpr hy.ne')).sub hHm_mem2
  -- Tail on Kᶜ → 0
  have htail_lim : Tendsto (fun y : ℝ ↦ ∫ x in Kᶜ,
      (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
       Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun y : ℝ ↦ ∫ x in Kᶜ,
        (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
         Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _x in Kᶜ, (0 : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x : ℝ ↦ 2 * (M_Ψ * (2 * C_H0 + M_H * (1 + R_H ^ 2))) * (1 + x ^ 2)⁻¹)
        ?_ ?_ ((integrable_inv_one_add_sq.const_mul _).integrableOn) ?_
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        exact (((hΨ_cp y hy).mul (hH_cp y hy)).sub
          ((hΨ_cm y hy).mul (hH_cm y hy))).aestronglyMeasurable.restrict
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        refine .of_forall fun x ↦ ?_
        have hbp := norm_le_inv_one_add_sq_of_decay (x := x) hM_H0 hC_H0 hR_H1 hH_bdd_ne0 hH_dec'
          hy.ne'
        have hbm : ‖H ((x : ℂ) - (y : ℂ) * Complex.I)‖ ≤
            (2 * C_H0 + M_H * (1 + R_H ^ 2)) * (1 + x ^ 2)⁻¹ := by
          simpa [sub_eq_add_neg] using norm_le_inv_one_add_sq_of_decay hM_H0 hC_H0 hR_H1
            hH_bdd_ne0 hH_dec' (neg_ne_zero.mpr hy.ne')
        have h1 : ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            M_Ψ * ((2 * C_H0 + M_H * (1 + R_H ^ 2)) * (1 + x ^ 2)⁻¹) := by
          rw [norm_mul]; exact mul_le_mul (hΨ_le _) hbp (norm_nonneg _) hMΨ.le
        have h2 : ‖Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)‖ ≤
            M_Ψ * ((2 * C_H0 + M_H * (1 + R_H ^ 2)) * (1 + x ^ 2)⁻¹) := by
          rw [norm_mul]; exact mul_le_mul (hΨ_le _) hbm (norm_nonneg _) hMΨ.le
        linarith [norm_sub_le
          (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I))
          (Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I))]
      · refine (ae_restrict_iff' measurableSet_Icc.compl).mpr (.of_forall fun x hx ↦ ?_)
        have hxEc : x ∈ Eᶜ := fun hxE ↦ hx (hE_sub hxE)
        have hxΩ : (x : ℂ) ∈ Ω := fun ⟨t, ht, htx⟩ ↦ hxEc (Complex.ofReal_injective htx ▸ ht)
        obtain ⟨c, hc_sym, hΨp_lim⟩ := hΨ_tail_lim x hx
        have hΨm_lim : Tendsto (fun y : ℝ ↦ Ψ ((x : ℂ) - (y : ℂ) * Complex.I))
            (𝓝[>] (0 : ℝ)) (𝓝 c) := by
          have hconj := Complex.continuous_conj.continuousAt.tendsto.comp hΨp_lim
          rw [hc_sym] at hconj
          refine hconj.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          exact (hΨ_conj_m x y hy).symm
        have harg_p : Tendsto (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I)
            (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
          simpa using (tendsto_const_nhds (x := (x : ℂ))).add
            (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds).mul_const Complex.I)
        have harg_m : Tendsto (fun y : ℝ ↦ (x : ℂ) - (y : ℂ) * Complex.I)
            (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
          simpa using (tendsto_const_nhds (x := (x : ℂ))).sub
            (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds).mul_const Complex.I)
        have hHp_c := (hH_bh.differentiableOn.continuousOn.continuousAt
          (hΩ_open.mem_nhds hxΩ)).tendsto.comp harg_p
        have hHm_c := (hH_bh.differentiableOn.continuousOn.continuousAt
          (hΩ_open.mem_nhds hxΩ)).tendsto.comp harg_m
        simpa only [Function.comp_apply, sub_self] using (hΨp_lim.mul hHp_c).sub (hΨm_lim.mul hHm_c)
    simpa only [integral_zero] using hlim
  -- Interior E → ∫_{int E} (g_b * H_plus - conj g_b * H_minus)
  have hintE_lim : Tendsto (fun y : ℝ ↦ ∫ x in interior E,
      (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
       Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in interior E, (g_b x * H_plus x - starRingEnd ℂ (g_b x) * H_minus x))) := by
    have hgp_c : ∀ y : ℝ, 0 < y → Continuous (fun x : ℝ ↦ g_plus ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      fun y hy ↦ hgp_hol.differentiableOn.continuousOn.comp_continuous
        (Complex.continuous_ofReal.add continuous_const) fun _ ↦ by change 0 < _; simpa using hy
    have hΨ_sub_gp_lim : ∀ (v : ℝ → ℂ), MemLp v 2 volume →
        Tendsto (fun y : ℝ ↦ ∫ x in interior E,
          ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - g_plus ((x : ℂ) + (y : ℂ) * Complex.I)‖ * ‖v x‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := fun v hv ↦ by
      have hlim : Tendsto (fun y : ℝ ↦ ∫ x in interior E,
          ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - g_plus ((x : ℂ) + (y : ℂ) * Complex.I)‖ * ‖v x‖)
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ _x in interior E, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x : ℝ ↦ (M_Ψ + C_disk) * ‖v x‖) ?_ ?_
          (((hv.restrict (interior E)).integrable one_le_two).norm.const_mul _) ?_
        · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          exact (((hΨ_cp y hy).sub (hgp_c y hy)).norm.aestronglyMeasurable.restrict).mul
            hv.norm.aestronglyMeasurable.restrict
        · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          refine .of_forall fun x ↦ ?_
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (add_le_add (hΨ_le _) (hgp_le _ (by simpa using hy))))
            (norm_nonneg _)
        · refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hΨ_eq_gp x hx] with y hy_eq
          simp [hy_eq]
      simpa only [integral_zero] using hlim
    have hgp_gb_lim : ∀ (v : ℝ → ℂ), MemLp v 2 volume →
        Tendsto (fun y : ℝ ↦ ∫ x in interior E,
          ‖g_plus ((x : ℂ) + (y : ℂ) * Complex.I) - g_b x‖ * ‖v x‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      fun v hv ↦ by
        refine tendsto_setIntegral_norm_mul_of_L2 ?_ (hv.restrict (interior E)) ?_
        · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          exact (MemLp.of_bound (hgp_c y hy).aestronglyMeasurable.restrict C_disk
            (.of_forall fun _ ↦ hgp_le _ (by simpa using hy))).sub
            (MemLp.of_bound hgb_sm.aestronglyMeasurable.restrict C_disk (.of_forall hgb_le))
        · refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hgb_L2
          filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          have hintK : IntegrableOn (fun x : ℝ ↦
              ‖g_plus ((x : ℂ) + (y : ℂ) * Complex.I) - g_b x‖ ^ 2) K volume :=
            (integrableOn_const (C := (2 * C_disk) ^ 2) hfinK).mono'
              (((hgp_c y hy).stronglyMeasurable.sub hgb_sm).norm.pow
                2).aestronglyMeasurable.restrict
              (.of_forall fun x ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                exact (pow_le_pow_left₀ (norm_nonneg _)
                  ((norm_sub_le _ _).trans (add_le_add (hgp_le _ (by simpa using hy)) (hgb_le x)))
                  2).trans_eq (by ring))
          exact setIntegral_mono_set hintK (.of_forall fun _ ↦ sq_nonneg _)
            (.of_forall (interior_subset.trans hE_sub))
    have hΨ_gb_comb : ∀ (v : ℝ → ℂ), MemLp v 2 volume →
        Tendsto (fun y : ℝ ↦ ∫ x in interior E,
          ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - g_b x‖ * ‖v x‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      fun v hv ↦ by
        refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
          (by simpa using (hΨ_sub_gp_lim v hv).add (hgp_gb_lim v hv))
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        have hv1 : IntegrableOn (fun x : ℝ ↦ ‖v x‖) (interior E) volume :=
          ((hv.restrict (interior E)).integrable one_le_two).norm
        have hiL : IntegrableOn (fun x : ℝ ↦ ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - g_b x‖ *
            ‖v x‖) (interior E) volume :=
          hv1.bdd_mul
            ((hΨ_cp y hy).stronglyMeasurable.sub hgb_sm).norm.aestronglyMeasurable.restrict
            (.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact (norm_sub_le _ _).trans (add_le_add (hΨ_le _) (hgb_le x)))
        have hiR1 : IntegrableOn (fun x : ℝ ↦ ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) -
            g_plus ((x : ℂ) + (y : ℂ) * Complex.I)‖ * ‖v x‖) (interior E) volume :=
          hv1.bdd_mul ((hΨ_cp y hy).sub (hgp_c y hy)).norm.aestronglyMeasurable.restrict
            (.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact (norm_sub_le _ _).trans (add_le_add (hΨ_le _) (hgp_le _ (by simpa using hy))))
        have hiR2 : IntegrableOn (fun x : ℝ ↦ ‖g_plus ((x : ℂ) + (y : ℂ) * Complex.I) - g_b x‖ *
            ‖v x‖) (interior E) volume :=
          hv1.bdd_mul
            ((hgp_c y hy).stronglyMeasurable.sub hgb_sm).norm.aestronglyMeasurable.restrict
            (.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact (norm_sub_le _ _).trans (add_le_add (hgp_le _ (by simpa using hy)) (hgb_le x)))
        rw [← integral_add hiR1 hiR2]
        refine integral_mono hiL (hiR1.add hiR2) fun x ↦ ?_
        have htri := norm_sub_le_norm_sub_add_norm_sub (Ψ ((x : ℂ) + (y : ℂ) * Complex.I))
          (g_plus ((x : ℂ) + (y : ℂ) * Complex.I)) (g_b x)
        have hmul := mul_le_mul_of_nonneg_right htri (norm_nonneg (v x))
        linarith
    refine tendsto_diff_slice_setIntegral_of_L2 isOpen_interior.measurableSet hMΨ.le hΨ_le
      hH_bdd_ne0 hΨ_cp hΨ_cm hH_cp hH_cm hHp_mem2 hHm_mem2 hH_plus_mem2 hH_minus_mem2 hHp_L2
      hHm_L2 hgb_sm (Complex.continuous_conj.comp_stronglyMeasurable hgb_sm)
      (fun x _ ↦ ⟨hgb_le x, by rw [RCLike.norm_conj]; exact hgb_le x⟩)
      (hΨ_gb_comb H_plus hHp_mem2) ?_
    refine (hΨ_gb_comb H_minus hHm_mem2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun x _ ↦ ?_
    rw [hΨ_conj_m x y hy, ← map_sub, RCLike.norm_conj]
  -- K \ E → 0
  have hKE_lim : Tendsto (fun y : ℝ ↦ ∫ x in K \ E,
      (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
       Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hΨ_h0_L1 : ∀ (v : ℝ → ℂ), MemLp v 2 volume →
        Tendsto (fun y : ℝ ↦ ∫ x in K \ E,
          ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - h0r x‖ * ‖v x‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      fun v hv ↦ by
        have hlim : Tendsto (fun y : ℝ ↦ ∫ x in K \ E,
            ‖Ψ ((x : ℂ) + (y : ℂ) * Complex.I) - h0r x‖ * ‖v x‖)
            (𝓝[>] (0 : ℝ)) (𝓝 (∫ _x in K \ E, (0 : ℝ))) := by
          refine tendsto_integral_filter_of_dominated_convergence
            (fun x : ℝ ↦ (M_Ψ + C_h0) * ‖v x‖) ?_ ?_
            (((hv.restrict (K \ E)).integrable one_le_two).norm.const_mul _) ?_
          · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
            exact (((hΨ_cp y hy).stronglyMeasurable.sub
              hh0r_sm).norm.aestronglyMeasurable.restrict).mul hv.norm.aestronglyMeasurable.restrict
          · filter_upwards [self_mem_nhdsWithin] with y _
            refine (ae_restrict_iff' (measurableSet_Icc.diff hE.measurableSet)).mpr
              (.of_forall fun x hx ↦ ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right
              ((norm_sub_le _ _).trans (add_le_add (hΨ_le _) (hh0r_le x hx))) (norm_nonneg _)
          · refine (ae_restrict_iff' (measurableSet_Icc.diff hE.measurableSet)).mpr
              (.of_forall fun x hx ↦ ?_)
            simpa using (((hΨ_h0_lim x hx).sub (tendsto_const_nhds (x := h0r x))).norm).mul_const
              ‖v x‖
        simpa only [integral_zero] using hlim
    have hKE_eq0 : ∫ x in K \ E, (h0r x * H_plus x - h0r x * H_minus x) = 0 := by
      have hae0 : ∀ᵐ x ∂(volume.restrict (K \ E)), h0r x * H_plus x - h0r x * H_minus x = 0 :=
        (ae_restrict_of_ae_restrict_of_subset (Set.sdiff_subset_compl K E) hH_ae_Ec).mono
          fun x hx ↦ by rw [hx, sub_self]
      rw [integral_congr_ae hae0, integral_zero]
    rw [← hKE_eq0]
    refine tendsto_diff_slice_setIntegral_of_L2 (measurableSet_Icc.diff hE.measurableSet)
      hMΨ.le hΨ_le hH_bdd_ne0 hΨ_cp hΨ_cm hH_cp hH_cm hHp_mem2 hHm_mem2 hH_plus_mem2
      hH_minus_mem2 hHp_L2 hHm_L2 hh0r_sm hh0r_sm (fun x hx ↦ ⟨hh0r_le x hx, hh0r_le x hx⟩)
      (hΨ_h0_L1 H_plus hHp_mem2) ?_
    refine (hΨ_h0_L1 H_minus hHm_mem2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    refine setIntegral_congr_fun (measurableSet_Icc.diff hE.measurableSet) fun x hx ↦ ?_
    rw [hΨ_conj_m x y hy, hh0r_sym x hx, ← map_sub, RCLike.norm_conj, ← hh0r_sym x hx]
  -- Combine interior E, K \ E, and Kᶜ, then equate the two y₀ → 0⁺ limits
  have hE_eq_intE : volume.restrict E = volume.restrict (interior E) := by
    have hdiff : E \ interior E = frontier E := by rw [frontier, hE.isClosed.closure_eq]
    exact Measure.restrict_congr_set (ae_eq_set.mpr ⟨by rw [hdiff]; exact hfr,
      by rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]⟩)
  have hK_split : ∀ y : ℝ, 0 < y →
      ∫ x : ℝ, (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)) =
        (∫ x in interior E, (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) *
            H ((x : ℂ) + (y : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I))) +
        (∫ x in K \ E, (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I))) +
        (∫ x in Kᶜ, (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I))) := fun y hy ↦ by
    have hg_int : Integrable (fun x : ℝ ↦
        Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
        Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)) volume := by
      have hm : Integrable (fun x : ℝ ↦ Ψ ((x : ℂ) - (y : ℂ) * Complex.I) *
          H ((x : ℂ) - (y : ℂ) * Complex.I)) volume := by
        simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
          hslice_int (-y) (neg_ne_zero.mpr hy.ne')
      exact (hslice_int y hy.ne').sub hm
    have hK_meas : MeasurableSet K := measurableSet_Icc
    have h1 := (integral_add_compl hK_meas hg_int).symm
    have h2 : ∫ x in K, (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)) =
        (∫ x in E, (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I))) +
        (∫ x in K \ E, (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
          Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I))) := by
      rw [← setIntegral_union disjoint_sdiff_self_right (hK_meas.diff hE.measurableSet)
        hg_int.integrableOn hg_int.integrableOn, Set.union_sdiff_cancel hE_sub]
    rw [h1, h2, hE_eq_intE]
  have hlhs_lim0 : Tendsto (fun y : ℝ ↦ ∫ x : ℝ,
      (Ψ ((x : ℂ) + (y : ℂ) * Complex.I) * H ((x : ℂ) + (y : ℂ) * Complex.I) -
       Ψ ((x : ℂ) - (y : ℂ) * Complex.I) * H ((x : ℂ) - (y : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in E, (g_b x * H_plus x - starRingEnd ℂ (g_b x) * H_minus x))) := by
    rw [hE_eq_intE]
    have hsum := (hintE_lim.add hKE_lim).add htail_lim
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); exact (hK_split y hy).symm
  exact tendsto_nhds_unique hlhs_lim0
    (hrhs_lim0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); exact (hgreen_y y hy).symm))

end

end Complex.Denjoy
