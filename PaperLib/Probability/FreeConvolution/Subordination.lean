module

public import PaperLib.Probability.FreeConvolution.VoiculescuTransform
public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

import PaperLib.Analysis.Complex.AngularDerivative
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Poincare.SchwarzPick
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Belinschi–Bercovici Global Subordination and Free Additive Convolution

This module constructs the Belinschi–Bercovici global subordination functions
`freeSubordLeft`, `freeSubordRight` and the analytic free additive convolution
`freeAddConv` on Borel probability measures on `ℝ`, proving the subordination
equations and Voiculescu transform linearization `φ_{μ ⊞ ν} = φ_μ + φ_ν`.

## Main declarations

* `ProbabilityTheory.freeSubordLeft`, `ProbabilityTheory.freeSubordRight`,
  `ProbabilityTheory.freeAddConv`, `ProbabilityTheory.isProbabilityMeasure_freeAddConv`:
  global subordination maps and `μ ⊞ ν`.
* `ProbabilityTheory.differentiableOn_freeSubordLeft`,
  `ProbabilityTheory.differentiableOn_freeSubordRight`,
  `ProbabilityTheory.im_freeSubordLeft_ge`, `ProbabilityTheory.im_freeSubordRight_ge`,
  `ProbabilityTheory.tendsto_freeSubordLeft_div_mul_I`,
  `ProbabilityTheory.tendsto_freeSubordRight_div_mul_I`,
  `ProbabilityTheory.eq_freeSubord_of_props`.
* `ProbabilityTheory.recipCauchyTransform_freeAddConv_eq_add_sub`,
  `ProbabilityTheory.recipCauchyTransform_freeAddConv_eq_left`,
  `ProbabilityTheory.recipCauchyTransform_freeAddConv_eq_right`.
* `ProbabilityTheory.voiculescuTransform_freeAddConv`,
  `ProbabilityTheory.eq_freeAddConv_of_voiculescuTransform_eq`,
  `ProbabilityTheory.freeAddConv_dirac_zero_left`,
  `ProbabilityTheory.freeAddConv_dirac_zero_right`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Set PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

/-! ### Belinschi–Bercovici subordination and free additive convolution -/

private def uhpCayley (v : ℂ) : ℂ := (v - I) / (v + I)

private def discCayley (ζ : ℂ) : ℂ := I * (1 + ζ) / (1 - ζ)

private lemma diffOn_uhpCayley : DifferentiableOn ℂ uhpCayley UpperHalfPlane.upperHalfPlaneSet :=
  TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hv : 0 < (_ : ℂ).im) ↦ hv.le

private lemma diffOn_discCayley : DifferentiableOn ℂ discCayley (Metric.ball 0 1) :=
  fun _ hζ ↦ (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
    (fun h ↦ by simp [h] at hζ)).differentiableAt.differentiableWithinAt

private lemma discCayley_uhpCayley {v : ℂ} (hv : 0 ≤ v.im) : discCayley (uhpCayley v) = v :=
  TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub (TauCeti.add_I_ne_zero_of_im_nonneg hv)

private lemma poincare_strict_contraction_fixedPt {φ : ℂ → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hmaps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ ζ ∈ Metric.closedBall (0 : ℂ) r) :
    ∃ w₀ ∈ Metric.closedBall (0 : ℂ) r, φ w₀ = w₀ ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1, Tendsto (fun n ↦ φ^[n] ζ) atTop (𝓝 w₀) := by
  have hball : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := fun ζ hζ ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hmaps ζ hζ)).trans_lt hr1)
  have hnot : ¬ Complex.IsEllipticAut φ := by
    intro h
    let q : ℂ := ((r + 1) / 2 : ℝ)
    have hq_norm : ‖q‖ = (r + 1) / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    obtain ⟨ζ, hζ, hζq⟩ := (Complex.isEllipticAut_iff.mp h).2.1.surjOn
      (mem_ball_zero_iff.mpr (by linarith : ‖q‖ < 1))
    linarith [mem_closedBall_zero_iff.mp (hζq ▸ hmaps ζ hζ)]
  obtain ⟨w₀, ⟨_, hconv, hfix, _⟩, _⟩ := Complex.denjoy_wolff hdiff hball hnot
  have hw₀_r : w₀ ∈ Metric.closedBall (0 : ℂ) r := isClosed_closedBall.mem_of_tendsto
    (hconv.tendsto_at (mem_ball_self one_pos)) (eventually_atTop.mpr ⟨1, fun n (hn : 1 ≤ n) ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      rw [Function.iterate_succ_apply']
      exact hmaps _ (hball.iterate m (mem_ball_self one_pos))⟩)
  exact ⟨w₀, hw₀_r, (hfix (mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hw₀_r).trans_lt hr1))).1, fun ζ hζ ↦ hconv.tendsto_at hζ⟩

private lemma norm_selfEnergy_le_of_ae_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hsupp : ∀ᵐ x ∂μ, |x| ≤ M)
    {w : ℂ} (hw : δ ≤ w.im) : ‖selfEnergy μ w‖ ≤ 4 * M + 25 * M ^ 2 / δ := by
  have hw_pos : 0 < w.im := hδ.trans_le hw
  have hzx_ne (x : ℝ) : w - (x : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hint_res : Integrable (fun x : ℝ ↦ (w - (x : ℂ))⁻¹) μ :=
    (integrable_resolvent_of_im_ne_zero (μ := μ) hw_pos.ne').neg.congr
      (ae_of_all _ fun x ↦ by simp [resolvent, ← inv_neg, neg_sub])
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hμ0 : μ = Measure.dirac 0 := Measure.ext_of_cauchyTransform fun z _ ↦ by
      rw [cauchyTransform_eq_integral, cauchyTransform_dirac, integral_congr_ae
        (g := fun _ ↦ (z - (0 : ℝ))⁻¹) (hsupp.mono fun x hx ↦ by simp [abs_nonpos_iff.mp hx]),
        integral_const, probReal_univ, one_smul]
    rw [hμ0, selfEnergy_dirac]; norm_num
  · by_cases hbig : 4 * M ≤ ‖w‖
    · have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
      have hG0 := cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero μ) hw_pos
      have heq : w * cauchyTransform μ w - 1 = ∫ x, (x : ℂ) / (w - (x : ℂ)) ∂μ := by
        rw [cauchyTransform_eq_integral, ← integral_const_mul,
          show (1 : ℂ) = ∫ _x : ℝ, (1 : ℂ) ∂μ by simp,
          ← integral_sub (hint_res.const_mul w) (integrable_const (1 : ℂ))]
        congr 1; ext x; field_simp [hzx_ne x]; ring
      have hint_lhs : Integrable (fun x : ℝ ↦ (x : ℂ) / (w - (x : ℂ))) μ :=
        ((hint_res.const_mul w).sub (integrable_const 1)).congr (ae_of_all _ fun x ↦ by
          simp only [Pi.sub_apply]; field_simp [hzx_ne x]; ring)
      have hbd1 : ‖w * cauchyTransform μ w - 1‖ ≤ 4 * M / (3 * ‖w‖) := by
        rw [heq]
        refine (norm_integral_le_integral_norm _).trans <|
          (integral_mono_ae hint_lhs.norm (integrable_const (4 * M / (3 * ‖w‖)))
            (hsupp.mono fun x hx ↦ ?_)).trans_eq (by simp)
        have hden : 3 / 4 * ‖w‖ ≤ ‖w - (x : ℂ)‖ := by
          have := norm_sub_norm_le w (x : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith
        dsimp only; rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact (div_le_div₀ hM_pos.le hx (by positivity) hden).trans_eq (by ring)
      have hbd13 : ‖w * cauchyTransform μ w - 1‖ ≤ 1 / 3 :=
        hbd1.trans ((div_le_iff₀ (by positivity)).2 (by linarith))
      have hnorm_wG : 2 / 3 ≤ ‖w * cauchyTransform μ w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (w * cauchyTransform μ w)
        rw [norm_one, norm_sub_rev] at this; linarith
      have hK_le : ‖selfEnergy μ w‖ ≤ 2 * M := by
        rw [show selfEnergy μ w = w * (w * cauchyTransform μ w - 1) / (w * cauchyTransform μ w) by
          rw [selfEnergy_def, recipCauchyTransform_def]; field_simp [hw0, hG0], norm_div, norm_mul]
        exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hbd1 (norm_nonneg w))
          (by norm_num) hnorm_wG).trans_eq
          (by have := norm_ne_zero_iff.mpr hw0; field_simp; ring)
      exact hK_le.trans (by linarith [show 0 ≤ 25 * M ^ 2 / δ by positivity])
    · push Not at hbig
      have hG_im : w.im / (5 * M) ^ 2 ≤ -(cauchyTransform μ w).im := by
        have hint_im : Integrable (fun x : ℝ ↦ w.im / ((x - w.re) ^ 2 + w.im ^ 2)) μ :=
          (integrable_const (w.im / w.im ^ 2)).mono'
            (by fun_prop : Measurable _).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact div_le_div_of_nonneg_left hw_pos.le (by positivity)
                (by nlinarith [sq_nonneg (x - w.re)]))
        rw [im_cauchyTransform, neg_neg, show w.im / (5 * M) ^ 2 =
          ∫ _x : ℝ, w.im / (5 * M) ^ 2 ∂μ by simp]
        refine integral_mono_ae (integrable_const _) hint_im (hsupp.mono fun x hx ↦ ?_)
        have hden : ‖w - (x : ℂ)‖ ≤ 5 * M := by
          have := norm_sub_le w (x : ℂ); rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith
        have hns : (x - w.re) ^ 2 + w.im ^ 2 = ‖w - (x : ℂ)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
        exact div_le_div_of_nonneg_left hw_pos.le (by positivity)
          (hns ▸ pow_le_pow_left₀ (norm_nonneg _) hden 2)
      have hG_norm : w.im / (5 * M) ^ 2 ≤ ‖cauchyTransform μ w‖ :=
        hG_im.trans (by simpa [neg_le] using (abs_le.mp (Complex.abs_im_le_norm _)).1)
      have hF_le : ‖recipCauchyTransform μ w‖ ≤ 25 * M ^ 2 / δ := by
        rw [recipCauchyTransform_def, norm_inv]
        exact ((inv_anti₀ (by positivity) hG_norm).trans_eq (by field_simp; ring)).trans
          (div_le_div_of_nonneg_left (by positivity) hδ hw)
      rw [selfEnergy_def]; exact (norm_sub_le _ _).trans (add_le_add hbig.le hF_le)

private lemma norm_uhpCayley_le {v : ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : δ + 1 ≤ R)
    (hvim : δ ≤ v.im) (hvR : ‖v + I‖ ≤ R) :
    ‖uhpCayley v‖ ≤ Real.sqrt (1 - 4 * δ / R ^ 2) := by
  have hvne := TauCeti.add_I_ne_zero_of_im_nonneg (hδ.trans_le hvim).le
  have hnorm_pos : 0 < ‖v + I‖ := norm_pos_iff.mpr hvne
  have hid : ‖v - I‖ ^ 2 = ‖v + I‖ ^ 2 - 4 * v.im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]; simp; ring
  have hsq : ‖uhpCayley v‖ ^ 2 = 1 - 4 * v.im / ‖v + I‖ ^ 2 := by
    rw [uhpCayley, norm_div, div_pow, hid, sub_div, div_self (sq_pos_of_pos hnorm_pos).ne']
  rw [Real.le_sqrt (norm_nonneg _) (by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos (by linarith))]; nlinarith [sq_nonneg (δ - 1)]), hsq]
  linarith [div_le_div₀ (by linarith : 0 ≤ 4 * v.im) (by linarith : 4 * δ ≤ 4 * v.im)
    (sq_pos_of_pos hnorm_pos) (pow_le_pow_left₀ hnorm_pos.le hvR 2)]

private lemma exists_subord_pt_of_bounded (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : ℝ} (hM : 0 ≤ M)
    (hν : ∀ᵐ x ∂ν, |x| ≤ M) {z : ℂ} (hz : 0 < z.im) :
    let Φ : ℂ → ℂ := fun w ↦ z - selfEnergy ν (z - selfEnergy μ w)
    ∃ w₁ : ℂ, z.im ≤ w₁.im ∧ Φ w₁ = w₁ ∧ Tendsto (fun n ↦ Φ^[n] z) atTop (𝓝 w₁) := by
  let Φ : ℂ → ℂ := fun w ↦ z - selfEnergy ν (z - selfEnergy μ w)
  have hΦ_im : ∀ w : ℂ, 0 < w.im → z.im ≤ (Φ w).im ∧ z.im ≤ (z - selfEnergy μ w).im := fun w hw ↦ by
    have hζ : z.im ≤ (z - selfEnergy μ w).im := by
      rw [Complex.sub_im]; linarith [im_selfEnergy_le_zero (μ := μ) hw]
    exact ⟨by rw [Complex.sub_im]; linarith [im_selfEnergy_le_zero (μ := ν) (hz.trans_le hζ)], hζ⟩
  let s : ℂ := ((z.im / 2 : ℝ) : ℂ) * I
  have hs_im : s.im = z.im / 2 := by simp [s]
  let B : ℝ := 4 * M + 25 * M ^ 2 / (z.im / 2)
  let Ψ : ℂ → ℂ := fun u ↦ Φ (u + s) - s
  have hΨ_bd : ∀ u : ℂ, 0 < u.im → z.im / 2 ≤ (Ψ u).im ∧ ‖Ψ u - (z - s)‖ ≤ B := fun u hu ↦ by
    have hu_pos : 0 < (u + s).im := by simp [hs_im]; linarith
    have ⟨hΦim, hζim⟩ := hΦ_im (u + s) hu_pos
    exact ⟨by change z.im / 2 ≤ (Φ (u + s) - s).im; rw [Complex.sub_im, hs_im]; linarith, by
      simpa [Ψ, Φ] using norm_selfEnergy_le_of_ae_abs_le hM (half_pos hz) hν (by linarith)⟩
  let R : ℝ := ‖z - s‖ + B + z.im / 2 + 1
  have hR_ge : z.im / 2 + 1 ≤ R := by
    dsimp [R]; linarith [norm_nonneg (z - s), half_pos hz, show 0 ≤ B by positivity]
  let r : ℝ := Real.sqrt (1 - 4 * (z.im / 2) / R ^ 2)
  have hr1 : r < 1 := (Real.sqrt_lt' (by norm_num)).2
    (by linarith [div_pos (by linarith : 0 < 4 * (z.im / 2)) (sq_pos_of_pos (by linarith : 0 < R))])
  let φ : ℂ → ℂ := fun ζ ↦ uhpCayley (Ψ (discCayley ζ))
  have hK_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, discCayley ζ ∈ UpperHalfPlane.upperHalfPlaneSet :=
    fun ζ hζ ↦ TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hζ
  have hφ_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ ζ ∈ Metric.closedBall (0 : ℂ) r := fun ζ hζ ↦ by
    have ⟨hΨim, hΨnorm⟩ := hΨ_bd (discCayley ζ) (hK_maps ζ hζ)
    have hR_bd : ‖Ψ (discCayley ζ) + I‖ ≤ R := by
      calc ‖Ψ (discCayley ζ) + I‖ = ‖(Ψ (discCayley ζ) - (z - s)) + (z - s) + I‖ := by ring_nf
        _ ≤ ‖Ψ (discCayley ζ) - (z - s)‖ + ‖z - s‖ + ‖I‖ := by
            linarith [norm_add_le (Ψ (discCayley ζ) - (z - s) + (z - s)) I,
              norm_add_le (Ψ (discCayley ζ) - (z - s)) (z - s)]
        _ ≤ R := by rw [Complex.norm_I]; dsimp [R]; linarith [half_pos hz]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_uhpCayley_le (half_pos hz) hR_ge hΨim hR_bd
  have hΨ_diff : DifferentiableOn ℂ Ψ UpperHalfPlane.upperHalfPlaneSet := fun u hu ↦ by
    have hus : u + s ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (u + s).im; simp [hs_im]; linarith [show 0 < u.im from hu]
    have hd1 := (differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero μ)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hus)
    have hd2 := (differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero ν)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hz.trans_le (hΦ_im (u + s) hus).2))
    exact ((differentiableAt_const z).sub (hd2.comp u ((differentiableAt_const z).sub
      (hd1.comp u ((differentiableAt_id).add_const s)))) |>.sub
      (differentiableAt_const s)).differentiableWithinAt
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    diffOn_uhpCayley.comp (hΨ_diff.comp diffOn_discCayley fun ζ hζ ↦ hK_maps ζ hζ)
      fun ζ hζ ↦ lt_of_lt_of_le (half_pos hz) (hΨ_bd _ (hK_maps ζ hζ)).1
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_fix, hζ₀_lim⟩ :=
    poincare_strict_contraction_fixedPt (Real.sqrt_nonneg _) hr1 hφ_diff hφ_maps
  have hζ₀_ball : ζ₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr <|
    lt_of_le_of_lt ((dist_zero_right _).symm.trans_le (Metric.mem_closedBall.mp hζ₀_mem)) hr1
  let u₀ := discCayley ζ₀
  have hΨ_fix : Ψ u₀ = u₀ := by
    have h1 := congrArg discCayley hζ₀_fix; dsimp only [φ] at h1
    rwa [discCayley_uhpCayley (le_of_lt (lt_of_lt_of_le (half_pos hz)
      (hΨ_bd u₀ (hK_maps ζ₀ hζ₀_ball)).1))] at h1
  let w₁ := u₀ + s
  have hΦ_fix : Φ w₁ = w₁ := by
    have : Φ (u₀ + s) - s = u₀ := hΨ_fix
    dsimp [w₁]; linear_combination this
  refine ⟨w₁, hΦ_fix ▸ (hΦ_im w₁ (by
    dsimp [w₁]; simp [hs_im]; linarith [show 0 < u₀.im from hK_maps ζ₀ hζ₀_ball])).1, hΦ_fix, ?_⟩
  have hz_s : z - s ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (z - s).im; simp [hs_im]; linarith
  let ζ_z := uhpCayley (z - s)
  have hζ_z_ball : ζ_z ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz_s
  have hball_iter : ∀ n, φ^[n] ζ_z ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ by
    induction n with
    | zero => exact hζ_z_ball
    | succ n ihn =>
        rw [Function.iterate_succ_apply']
        exact mem_ball_zero_iff.mpr <| lt_of_le_of_lt
          ((dist_zero_right _).symm.trans_le (Metric.mem_closedBall.mp (hφ_maps _ ihn))) hr1
  have hiter : ∀ n, discCayley (φ^[n] ζ_z) + s = Φ^[n] z := fun n ↦ by
    induction n with
    | zero => simpa [ζ_z] using congrArg (· + s) (discCayley_uhpCayley (le_of_lt hz_s))
    | succ n ih =>
        have hΨ_uhp := lt_of_lt_of_le (half_pos hz) (hΨ_bd _ (hK_maps _ (hball_iter n))).1
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        dsimp only [φ]; rw [discCayley_uhpCayley (le_of_lt hΨ_uhp)]; dsimp [Ψ]; rw [← ih]; ring
  have hK_cont := (diffOn_discCayley.differentiableAt (isOpen_ball.mem_nhds hζ₀_ball)).continuousAt
  simpa only [Function.comp_def, hiter, u₀, w₁] using
    (hK_cont.tendsto.comp (hζ₀_lim ζ_z hζ_z_ball)).add (tendsto_const_nhds (x := s))

private lemma exists_freeSubord_of_bounded (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : ℝ} (hM : 0 ≤ M)
    (hν : ∀ᵐ x ∂ν, |x| ≤ M) :
    ∃ ω₁ ω₂ : ℂ → ℂ,
      DifferentiableOn ℂ ω₁ UpperHalfPlane.upperHalfPlaneSet ∧
      DifferentiableOn ℂ ω₂ UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z : ℂ, 0 < z.im →
        z.im ≤ (ω₁ z).im ∧ z.im ≤ (ω₂ z).im ∧
        recipCauchyTransform μ (ω₁ z) = ω₁ z + ω₂ z - z ∧
        recipCauchyTransform ν (ω₂ z) = ω₁ z + ω₂ z - z) ∧
      Tendsto (fun y : ℝ ↦ ω₁ ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1) := by
  let Φ : ℂ → ℂ → ℂ := fun z w ↦ z - selfEnergy ν (z - selfEnergy μ w)
  have hΦ_prop : ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      z.im ≤ (Φ z w).im ∧ z.im ≤ (z - selfEnergy μ w).im := fun z w hz hw ↦ by
    have hζ : z.im ≤ (z - selfEnergy μ w).im := by
      rw [Complex.sub_im]; linarith [im_selfEnergy_le_zero (μ := μ) hw]
    exact ⟨by rw [Complex.sub_im]; linarith [im_selfEnergy_le_zero (μ := ν) (hz.trans_le hζ)], hζ⟩
  choose ω₁ hω₁_im hω₁_fix hω₁_lim using fun (z : ℂ) (hz : 0 < z.im) ↦
    exists_subord_pt_of_bounded μ ν hM hν hz
  let ω₁_ext : ℂ → ℂ := fun z ↦ if hz : 0 < z.im then ω₁ z hz else z
  let ω₂_ext : ℂ → ℂ := fun z ↦ z - selfEnergy μ (ω₁_ext z)
  let g : ℕ → ℂ → ℂ := fun n z ↦ (Φ z)^[n] z
  have hg_diff : ∀ n, DifferentiableOn ℂ (g n) UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, z.im ≤ (g n z).im := fun n ↦ by
    induction n with
    | zero => exact ⟨differentiableOn_id, fun _ _ ↦ le_rfl⟩
    | succ n ih =>
        rw [show g (n + 1) = fun z ↦ z - selfEnergy ν (z - selfEnergy μ (g n z)) from
          funext fun z ↦ Function.iterate_succ_apply' (Φ z) n z]
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ (hΦ_prop z (g n z) hz (lt_of_lt_of_le hz (ih.2 z hz))).1⟩
        have hζ_uhp : z - selfEnergy μ (g n z) ∈ UpperHalfPlane.upperHalfPlaneSet :=
          hz.trans_le (hΦ_prop z (g n z) hz (lt_of_lt_of_le hz (ih.2 z hz))).2
        have hdμ := (differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero μ)).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (lt_of_lt_of_le hz (ih.2 z hz)))
        have hdν := (differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero ν)).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hζ_uhp)
        exact differentiableWithinAt_id.sub (hdν.comp_differentiableWithinAt z
          (differentiableWithinAt_id.sub (hdμ.comp_differentiableWithinAt z (ih.1 z hz))))
  have hloc : TauCeti.IsLocallyBoundedOn (fun n ↦ g (n + 1)) UpperHalfPlane.upperHalfPlaneSet := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K hK_sub hK_cpt
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · exact ⟨0, fun _ _ h ↦ h.elim⟩
    · obtain ⟨z_min, hz_min, hmin⟩ := hK_cpt.exists_isMinOn hK_ne Complex.continuous_im.continuousOn
      obtain ⟨z_max, _, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne continuous_norm.continuousOn
      have hδ : 0 < z_min.im := hK_sub hz_min
      refine ⟨‖z_max‖ + (4 * M + 25 * M ^ 2 / z_min.im), fun n z hz ↦ ?_⟩
      have hζ_im : z_min.im ≤ (z - selfEnergy μ (g n z)).im := (hmin hz).trans
        (hΦ_prop z (g n z) (hK_sub hz) (hδ.trans_le ((hmin hz).trans ((hg_diff n).2 z
          (hK_sub hz))))).2
      rw [show g (n + 1) z = z - selfEnergy ν (z - selfEnergy μ (g n z)) from
        Function.iterate_succ_apply' (Φ z) n z]
      exact (norm_sub_le _ _).trans (add_le_add (hmax hz)
        (norm_selfEnergy_le_of_ae_abs_le hM hδ hν hζ_im))
  have hω₁_diff : DifferentiableOn ℂ ω₁_ext UpperHalfPlane.upperHalfPlaneSet := by
    obtain ⟨q, hq_diff, hq_conv⟩ :=
      TauCeti.exists_differentiableOn_tendstoLocallyUniformlyOn_of_isLocallyBoundedOn
        UpperHalfPlane.isOpen_upperHalfPlaneSet (fun n ↦ (hg_diff (n + 1)).1) hloc fun z hz ↦
        ⟨ω₁ z hz, (hω₁_lim z hz).comp (tendsto_add_atTop_nat 1)⟩
    refine hq_diff.congr fun z hz ↦ ?_
    have hz' : 0 < z.im := hz
    rw [show ω₁_ext z = ω₁ z hz' from dite_eq_left hz']
    exact (tendsto_nhds_unique (hq_conv.tendsto_at hz)
      ((hω₁_lim z hz').comp (tendsto_add_atTop_nat 1))).symm
  have hω₁_props : ∀ z : ℂ, 0 < z.im → z.im ≤ (ω₁_ext z).im ∧ z.im ≤ (ω₂_ext z).im ∧
      recipCauchyTransform μ (ω₁_ext z) = ω₁_ext z + ω₂_ext z - z ∧
      recipCauchyTransform ν (ω₂_ext z) = ω₁_ext z + ω₂_ext z - z := fun z hz ↦ by
    have h1 : ω₁_ext z = ω₁ z hz := dite_eq_left hz
    have him1 : z.im ≤ (ω₁_ext z).im := h1 ▸ hω₁_im z hz
    have him2 : z.im ≤ (ω₂_ext z).im := by
      change z.im ≤ (z - selfEnergy μ (ω₁_ext z)).im; rw [Complex.sub_im]
      linarith [im_selfEnergy_le_zero (μ := μ) (hz.trans_le him1)]
    have hF1 : recipCauchyTransform μ (ω₁_ext z) = ω₁_ext z + ω₂_ext z - z := by
      rw [recipCauchyTransform_eq_sub_selfEnergy]; dsimp [ω₂_ext]; ring
    have hF2 : recipCauchyTransform ν (ω₂_ext z) = ω₁_ext z + ω₂_ext z - z := by
      have hfix : z - selfEnergy ν (ω₂_ext z) = ω₁_ext z := by
        dsimp [ω₂_ext]; rw [h1]; exact hω₁_fix z hz
      rw [recipCauchyTransform_eq_sub_selfEnergy]; linear_combination hfix
    exact ⟨him1, him2, hF1, hF2⟩
  have hω₂_diff : DifferentiableOn ℂ ω₂_ext UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦
    differentiableWithinAt_id.sub
      (((differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero μ)).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
          (lt_of_lt_of_le hz (hω₁_props z hz).1))).comp_differentiableWithinAt z (hω₁_diff z hz))
  refine ⟨ω₁_ext, ω₂_ext, hω₁_diff, hω₂_diff, hω₁_props, ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_gt_atTop (max (1 : ℝ) ((4 * M + 25 * M ^ 2 + 1) / ε))] with y hy
  have hy0 : 0 < y := by linarith [le_max_left (1 : ℝ) ((4 * M + 25 * M ^ 2 + 1) / ε)]
  have hyI_im : 0 < ((y : ℂ) * I).im := by simp [hy0]
  have ⟨_, him2, _, _⟩ := hω₁_props ((y : ℂ) * I) hyI_im
  have hdiff_eq : ω₁_ext ((y : ℂ) * I) - (y : ℂ) * I = -selfEnergy ν (ω₂_ext ((y : ℂ) * I)) := by
    have hfix := hω₁_fix ((y : ℂ) * I) hyI_im
    rw [← show ω₁_ext ((y : ℂ) * I) = ω₁ ((y : ℂ) * I) hyI_im from dite_eq_left hyI_im] at hfix
    change (y : ℂ) * I - selfEnergy ν (ω₂_ext ((y : ℂ) * I)) = ω₁_ext ((y : ℂ) * I) at hfix
    linear_combination -hfix
  have hKν : ‖selfEnergy ν (ω₂_ext ((y : ℂ) * I))‖ ≤ 4 * M + 25 * M ^ 2 := by
    have hy1 : 1 ≤ y := (le_max_left (1 : ℝ) ((4 * M + 25 * M ^ 2 + 1) / ε)).trans hy.le
    simpa only [div_one] using
      norm_selfEnergy_le_of_ae_abs_le hM one_pos hν (by simp at him2 ⊢; linarith)
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy0.ne') I_ne_zero
  rw [dist_eq_norm, show ω₁_ext ((y : ℂ) * I) / ((y : ℂ) * I) - 1 =
      (ω₁_ext ((y : ℂ) * I) - (y : ℂ) * I) / ((y : ℂ) * I) by rw [sub_div, div_self hyI],
    norm_div, hdiff_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0,
    Complex.norm_I, mul_one, div_lt_iff₀ hy0]
  linarith [(div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_right _ _) hy)]

private lemma isLocallyBoundedOn_uhp_of_mem_closedBall {ι : Type*} (h : ι → ℂ → ℂ)
    (hdiff : ∀ i, DifferentiableOn ℂ (h i) UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : ∀ i, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      h i z ∈ UpperHalfPlane.upperHalfPlaneSet)
    {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hball : ∀ i, h i z₀ ∈ Metric.closedBall z₀ (z₀.im / 4)) :
    TauCeti.IsLocallyBoundedOn h UpperHalfPlane.upperHalfPlaneSet := by
  have hz₀_pos : 0 < z₀.im := hz₀
  let δ₀ : ℝ := 3 / 4 * z₀.im; let R₀ : ℝ := ‖z₀‖ + z₀.im / 4 + δ₀ + 1
  let r₀ : ℝ := Real.sqrt (1 - 4 * δ₀ / R₀ ^ 2)
  have hr₀_lt : r₀ < 1 := (Real.sqrt_lt' (by norm_num)).2
    (by linarith [div_pos (by positivity : 0 < 4 * δ₀) (sq_pos_of_pos (by positivity : 0 < R₀))])
  have hr₀_bd : ∀ i, ‖uhpCayley (h i z₀)‖ ≤ r₀ := fun i ↦ by
    have hbi := Metric.mem_closedBall.mp (hball i); rw [dist_eq_norm] at hbi
    have him : δ₀ ≤ (h i z₀).im := by
      have := (abs_le.mp ((Complex.abs_im_le_norm (h i z₀ - z₀)).trans hbi)).1
      simp only [Complex.sub_im] at this; dsimp [δ₀]; linarith
    have hnorm : ‖h i z₀ + I‖ ≤ R₀ := by
      have h1 : ‖h i z₀ + I‖ = ‖(h i z₀ - z₀) + z₀ + I‖ := by ring_nf
      rw [h1]
      linarith [norm_add_le (h i z₀ - z₀ + z₀) I, norm_add_le (h i z₀ - z₀) z₀, Complex.norm_I,
        show R₀ = ‖z₀‖ + z₀.im / 4 + δ₀ + 1 from rfl, show δ₀ = 3 / 4 * z₀.im from rfl]
    exact norm_uhpCayley_le (by positivity) (by dsimp [R₀]; linarith [norm_nonneg z₀, hz₀_pos])
      him hnorm
  let p₀ : TauCeti.PoincareDisc := Complex.UnitDisc.toPoincare
    (Complex.UnitDisc.mk (uhpCayley z₀) (mem_ball_zero_iff.mp
      (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz₀)))
  rw [TauCeti.isLocallyBoundedOn_def]; intro K hK_sub hK_cpt
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ _ h ↦ h.elim⟩
  · have hC_cont :
        ContinuousOn (fun z : ℂ ↦ TauCeti.hyperbolicDist (uhpCayley z) (uhpCayley z₀)) K :=
      TauCeti.continuousOn_hyperbolicDist.comp
        (diffOn_uhpCayley.continuousOn.mono hK_sub |>.prodMk continuousOn_const)
        fun z hz ↦ ⟨TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (hK_sub hz),
          TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz₀⟩
    obtain ⟨z_max, _, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne hC_cont
    let R_K : ℝ := TauCeti.hyperbolicDist (uhpCayley z_max) (uhpCayley z₀) + Real.artanh r₀
    let r_K : ℝ := Real.tanh R_K
    have hr_K_lt : r_K < 1 := Real.tanh_lt_one R_K
    refine ⟨2 / (1 - r_K), fun i z hz ↦ ?_⟩
    let φ : ℂ → ℂ := fun ζ ↦ uhpCayley (h i (discCayley ζ))
    let F : TauCeti.PoincareDisc → TauCeti.PoincareDisc := fun p ↦
      Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk (φ (TauCeti.PoincareDisc.toUnitDisc p : ℂ))
        (mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
          (hmaps i _ (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
            (TauCeti.PoincareDisc.coe_mem_ball p))))))
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
      diffOn_uhpCayley.comp ((hdiff i).comp diffOn_discCayley fun ζ hζ ↦
        TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hζ)
        fun ζ hζ ↦ hmaps i _ (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hζ)
    have hrep : ∀ p, (TauCeti.PoincareDisc.toUnitDisc (F p) : ℂ) =
        φ (TauCeti.PoincareDisc.toUnitDisc p : ℂ) :=
      fun p ↦ by simp [F, TauCeti.PoincareDisc.toUnitDisc_toPoincare]
    let p_z : TauCeti.PoincareDisc := Complex.UnitDisc.toPoincare
      (Complex.UnitDisc.mk (uhpCayley z) (mem_ball_zero_iff.mp
        (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (hK_sub hz))))
    have hFpz : (TauCeti.PoincareDisc.toUnitDisc (F p_z) : ℂ) = uhpCayley (h i z) := by
      rw [hrep p_z]; simp [φ, p_z, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
        discCayley_uhpCayley (le_of_lt (show 0 < z.im from hK_sub hz))]
    have hFp₀ : (TauCeti.PoincareDisc.toUnitDisc (F p₀) : ℂ) = uhpCayley (h i z₀) := by
      rw [hrep p₀]; simp [φ, p₀, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
        discCayley_uhpCayley (le_of_lt hz₀_pos)]
    have hzero_le : TauCeti.hyperbolicDist (uhpCayley (h i z₀)) 0 ≤ Real.artanh r₀ :=
      (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
        (mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
          (hmaps i z₀ hz₀))) (Real.artanh r₀)).2
        (by rw [Real.tanh_artanh ⟨by linarith [Real.sqrt_nonneg (1 - 4 * δ₀ / R₀ ^ 2)], hr₀_lt⟩]
            exact hr₀_bd i)
    have htri : TauCeti.hyperbolicDist (uhpCayley (h i z)) 0 ≤ R_K := by
      have h1 : dist (F p_z) (F p₀) ≤ TauCeti.hyperbolicDist (uhpCayley z_max) (uhpCayley z₀) :=
        (TauCeti.PoincareDisc.dist_map_le hφ_diff hrep p_z p₀).trans (by
          simpa [TauCeti.PoincareDisc.dist_eq, p_z, p₀, TauCeti.PoincareDisc.toUnitDisc_toPoincare]
            using hmax hz)
      have h2 := dist_triangle (F p_z) (F p₀) (Complex.UnitDisc.toPoincare 0)
      rw [TauCeti.PoincareDisc.dist_eq, hFpz, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
        Complex.UnitDisc.coe_zero] at h2
      have h3 : dist (F p₀) (Complex.UnitDisc.toPoincare 0) =
          TauCeti.hyperbolicDist (uhpCayley (h i z₀)) 0 := by
        rw [TauCeti.PoincareDisc.dist_eq, hFp₀, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
          Complex.UnitDisc.coe_zero]
      linarith
    have hC_norm : ‖uhpCayley (h i z)‖ ≤ r_K :=
      (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
        (mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
          (hmaps i z (hK_sub hz)))) R_K).1 htri
    rw [← discCayley_uhpCayley (le_of_lt (show 0 < (h i z).im from hmaps i z (hK_sub hz))),
      discCayley, norm_div]
    have hnum : ‖I * (1 + uhpCayley (h i z))‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      linarith [norm_add_le (1 : ℂ) (uhpCayley (h i z)), norm_one (α := ℂ)]
    have hden : 1 - r_K ≤ ‖1 - uhpCayley (h i z)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (uhpCayley (h i z)); rw [norm_one] at this; linarith
    exact div_le_div₀ (by positivity) hnum (by linarith) hden

private lemma closedBall_half_im_subset_uhpTruncCone {α β : ℝ} (hα : 0 < α)
    {z : ℂ} (hz : z ∈ uhpTruncCone α β) :
    Metric.closedBall z (z.im / 2) ⊆ uhpTruncCone (2 * α + 1) (β / 2) := by
  intro w hw
  rw [mem_uhpTruncCone_iff] at hz ⊢; rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have him := (abs_le.mp ((Complex.abs_im_le_norm (w - z)).trans hw)).1
  have hre := (Complex.abs_re_le_norm (w - z)).trans hw
  rw [Complex.sub_im] at him; rw [Complex.sub_re] at hre
  have hwre : |w.re| ≤ |z.re| + z.im / 2 := by
    have h1 : |w.re| = |z.re + (w.re - z.re)| := by ring_nf
    linarith [h1 ▸ abs_add_le z.re (w.re - z.re)]
  exact ⟨by linarith [hz.1], by nlinarith [hz.2]⟩

private lemma norm_le_add_two_mul_im {α β : ℝ} (hβ : 0 ≤ β) {z w : ℂ}
    (hz : z ∈ uhpTruncCone α β) (hwz : w ∈ Metric.closedBall z (z.im / 4)) :
    ‖w‖ ≤ (α + 2) * z.im := by
  have h1 : ‖w - z‖ ≤ z.im / 4 := (dist_eq_norm w z).symm.trans_le (Metric.mem_closedBall.mp hwz)
  have h2 : ‖w‖ = ‖(w - z) + z‖ := by ring_nf
  linarith [h2 ▸ norm_add_le (w - z) z, norm_lt_of_mem_uhpTruncCone hβ hz,
    hβ.trans_lt (mem_uhpTruncCone_iff.mp hz).1]

private lemma norm_selfEnergy_le_of_div_le {μ : Measure ℝ} {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hc : 0 ≤ c) {z w : ℂ} (hz : z ∈ uhpTruncCone α β)
    (hw : w ∈ Metric.closedBall z (z.im / 4)) (hw_im : 0 < w.im)
    (hK : ‖selfEnergy μ w / w‖ ≤ c / (α + 2)) :
    ‖selfEnergy μ w‖ ≤ c * z.im := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hw0)] at hK
  have hα2 : α + 2 ≠ 0 := by linarith
  calc ‖selfEnergy μ w‖ ≤ (c / (α + 2)) * ((α + 2) * z.im) :=
        hK.trans (mul_le_mul_of_nonneg_left (norm_le_add_two_mul_im hβ hz hw) (by positivity))
    _ = c * z.im := by field_simp

private lemma norm_sub_mul_I_lt {w : ℂ} {y δ : ℝ} (hy : 0 < y)
    (h : dist (w / ((y : ℂ) * I)) 1 < δ) : ‖w - (y : ℂ) * I‖ < δ * y := by
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
  rwa [dist_eq_norm, show w / ((y : ℂ) * I) - 1 = (w - (y : ℂ) * I) / ((y : ℂ) * I) by
    rw [sub_div, div_self hyI], norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hy, Complex.norm_I, mul_one, div_lt_iff₀ hy] at h

private lemma frequently_nhdsNE_mul_I {α β Y : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hY : β ≤ Y) :
    ∃ᶠ z in 𝓝[≠] (((Y + 1 : ℝ) : ℂ) * I),
      ∃ y : ℝ, Y < y ∧ z = (y : ℂ) * I ∧ z ∈ uhpTruncCone α β := by
  rw [Filter.frequently_iff]; intro U hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let t := min (δ / 2) 1; have ht : 0 < t := lt_min (half_pos hδ) one_pos
  refine ⟨((Y + 1 + t : ℝ) : ℂ) * I, hball ⟨?_, ?_⟩, Y + 1 + t, by linarith, rfl,
    mul_I_mem_uhpTruncCone hα (by linarith) (by linarith)⟩
  · rw [Metric.mem_ball, dist_eq_norm, show ((Y + 1 + t : ℝ) : ℂ) * I -
      ((Y + 1 : ℝ) : ℂ) * I = (t : ℂ) * I by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht, Complex.norm_I, mul_one]
    linarith [min_le_left (δ / 2) 1]
  · intro h
    have h0 := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at h0
    linarith

private lemma isPreconnected_upperHalfPlaneSet :
    IsPreconnected UpperHalfPlane.upperHalfPlaneSet := by
  refine Convex.isPreconnected fun z hz w hw a b ha hb hab ↦ ?_
  have hz' : 0 < z.im := hz; have hw' : 0 < w.im := hw
  change 0 < (a • z + b • w).im
  simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; simp [hab, hw']
  · nlinarith

private lemma tight_const (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ν.real {x | R < |x|} ≤ δ := by
  intro δ hδ
  have ht := isTightMeasureSet_singleton (μ := ν)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht
  obtain ⟨K, hKc, hK⟩ := ht (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R₀ 1, by positivity, ?_⟩
  have hsub : {x : ℝ | max R₀ 1 < |x|} ⊆ Kᶜ := fun x hx hKx ↦ by
    have h1 := mem_closedBall_zero_iff.mp (hR₀ hKx)
    rw [Real.norm_eq_abs] at h1
    linarith [le_max_left R₀ 1, show max R₀ 1 < |x| from hx]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le ((measure_mono hsub).trans (hK ν rfl))

private lemma isTightMeasureSet_option_elim {μs : ℕ → Measure ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (ht : IsTightMeasureSet (Set.range μs)) :
    IsTightMeasureSet (Set.range (Option.elim' μ μs)) :=
  ((isTightMeasureSet_singleton (μ := μ)).union ht).subset fun _ ⟨k, hk⟩ ↦ by
    cases k with
    | none => exact Or.inl hk.symm
    | some n => exact Or.inr ⟨n, hk⟩

private lemma exists_cone_recipCauchyInv_setup (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ β > 0,
      (∀ w ∈ uhpTruncCone (2 * α + 1) (β / 2), ‖selfEnergy ν w / w‖ ≤ ε) ∧
      (∀ w ∈ uhpTruncCone (2 * α + 1) (β / 2), ‖deriv (selfEnergy ν) w‖ ≤ 1 / 2) ∧
      ∀ z ∈ uhpTruncCone α β,
        (∃! w, w ∈ Metric.closedBall z (z.im / 4) ∧ recipCauchyTransform ν w = z) ∧
        recipCauchyInv ν z ∈ Metric.closedBall z (z.im / 4) ∧
        recipCauchyInv ν z ∈ uhpTruncCone (2 * α + 1) (β / 2) ∧
        recipCauchyTransform ν (recipCauchyInv ν z) = z := by
  obtain ⟨β, hβ, hK, hd, hspec⟩ := exists_cone_recipCauchyInv_of_isTightMeasureSet
    (fun _ : Unit ↦ ν) (by simpa [Set.range_const] using (isTightMeasureSet_singleton (μ := ν)))
    hα hε
  exact ⟨β, hβ, hK (), hd (), hspec ()⟩

private def truncMeas (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  μ.restrict (Set.Icc (-(n : ℝ)) n) + μ (Set.Icc (-(n : ℝ)) n)ᶜ • Measure.dirac 0

private lemma isProbabilityMeasure_truncMeas (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (truncMeas μ n) := ⟨by
  rw [truncMeas, add_apply, Measure.restrict_apply .univ, Set.univ_inter, smul_apply,
    Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
    measure_add_measure_compl measurableSet_Icc, measure_univ]⟩

private lemma ae_abs_le_truncMeas (μ : Measure ℝ) (n : ℕ) :
    ∀ᵐ x ∂(truncMeas μ n), |x| ≤ (n : ℝ) := by
  rw [truncMeas, ae_add_measure_iff]
  refine ⟨(ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun _ hx ↦ abs_le.mpr hx), ?_⟩
  simp [ae_iff, smul_apply, Measure.dirac_apply]

private lemma compl_Icc_neg_eq_gt_abs (R : ℝ) : (Set.Icc (-R) R)ᶜ = {x : ℝ | R < |x|} := by
  ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, not_and_or, lt_abs,
    not_le, lt_neg]; exact or_comm

private lemma isTightMeasureSet_range_truncMeas (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsTightMeasureSet (Set.range (truncMeas μ)) := by
  have : ∀ n, IsProbabilityMeasure (truncMeas μ n) := isProbabilityMeasure_truncMeas μ
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  · obtain ⟨R, hR, hRbd⟩ :=
      tight_const μ (ε.toReal / 2) (half_pos (ENNReal.toReal_pos hε.ne' hε_top))
    refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hm : MeasurableSet {x : ℝ | R < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have h0 : (0 : ℝ) ∉ {x : ℝ | R < |x|} := by simpa using hR.le
    have hle : (truncMeas μ n).real {x | R < |x|} ≤ μ.real {x | R < |x|} := by
      rw [Measure.real_def, Measure.real_def, truncMeas, add_apply, Measure.restrict_apply hm,
        smul_apply, Measure.dirac_apply' _ hm, Set.indicator_of_notMem h0, smul_zero, add_zero]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    rw [compl_Icc_neg_eq_gt_abs, ← ENNReal.ofReal_toReal (measure_ne_top (truncMeas μ n) _)]
    exact (ENNReal.ofReal_le_ofReal (hle.trans hRbd)).trans
      ((ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans
        ENNReal.ofReal_toReal_le)

private lemma tendsto_cauchyTransform_truncMeas (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun n ↦ cauchyTransform (truncMeas μ n) z) atTop (𝓝 (cauchyTransform μ z)) := by
  have hint_res : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ :=
    (integrable_resolvent_of_im_ne_zero (μ := μ) hz.ne').neg.congr
      (ae_of_all _ fun x ↦ by simp [resolvent, ← inv_neg, neg_sub])
  have hbd_res (x : ℝ) : ‖(z - (x : ℂ))⁻¹‖ ≤ z.im⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ hz (by
      simpa [abs_of_pos hz] using Complex.abs_im_le_norm (z - (x : ℂ)))
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨R, _, hRbd⟩ := tight_const μ (ε / (4 * (z.im⁻¹ + 1))) (by positivity)
  filter_upwards [eventually_ge_atTop (Nat.ceil R)] with n hn
  let S := Set.Icc (-(n : ℝ)) n
  have hc_eq : cauchyTransform (truncMeas μ n) z =
      (∫ x in S, (z - (x : ℂ))⁻¹ ∂μ) + (μ.real Sᶜ : ℂ) * z⁻¹ := by
    rw [cauchyTransform_eq_integral, truncMeas, integral_add_measure hint_res.restrict
      ((integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)),
      integral_smul_measure, integral_dirac, Complex.ofReal_zero, sub_zero,
      Complex.real_smul, Measure.real_def]
  have hμ_eq : cauchyTransform μ z =
      (∫ x in S, (z - (x : ℂ))⁻¹ ∂μ) + ∫ x in Sᶜ, (z - (x : ℂ))⁻¹ ∂μ := by
    rw [cauchyTransform_eq_integral, ← integral_add_compl measurableSet_Icc hint_res]
  have hSc_le : μ.real Sᶜ ≤ ε / (4 * (z.im⁻¹ + 1)) := by
    rw [compl_Icc_neg_eq_gt_abs]; exact (measureReal_mono fun x hx ↦
      ((Nat.le_ceil R).trans (Nat.cast_le.mpr hn)).trans_lt hx).trans hRbd
  have hint_bd : ‖∫ x in Sᶜ, (z - (x : ℂ))⁻¹ ∂μ‖ ≤ z.im⁻¹ * μ.real Sᶜ :=
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const z.im⁻¹).integrableOn (ae_of_all _ hbd_res)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm])
  rw [dist_eq_norm, show cauchyTransform (truncMeas μ n) z - cauchyTransform μ z =
      (μ.real Sᶜ : ℂ) * z⁻¹ - ∫ x in Sᶜ, (z - (x : ℂ))⁻¹ ∂μ by rw [hc_eq, hμ_eq]; ring]
  calc ‖(μ.real Sᶜ : ℂ) * z⁻¹ - ∫ x in Sᶜ, (z - (x : ℂ))⁻¹ ∂μ‖
      ≤ ‖(μ.real Sᶜ : ℂ) * z⁻¹‖ + ‖∫ x in Sᶜ, (z - (x : ℂ))⁻¹ ∂μ‖ := norm_sub_le _ _
    _ ≤ μ.real Sᶜ * z.im⁻¹ + z.im⁻¹ * μ.real Sᶜ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact add_le_add (mul_le_mul_of_nonneg_left (by simpa using hbd_res 0) measureReal_nonneg)
          hint_bd
    _ ≤ 2 * (z.im⁻¹ + 1) * (ε / (4 * (z.im⁻¹ + 1))) := by
        nlinarith [measureReal_nonneg (μ := μ) (s := Sᶜ), inv_pos.mpr hz]
    _ = ε / 2 := by field_simp [show z.im⁻¹ + 1 ≠ 0 by positivity]; ring
    _ < ε := half_lt_self hε

/-- Composition stability of pointwise `ℂ⁺` convergence for Cauchy transforms along convergent
sequences `ws n → w` inside `ℂ⁺`. -/
theorem tendsto_cauchyTransform_comp {μs : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μs n)]
    {μ : Measure ℝ}
    (hconv : ∀ w : ℂ, 0 < w.im →
      Tendsto (fun n ↦ cauchyTransform (μs n) w) atTop (𝓝 (cauchyTransform μ w)))
    {ws : ℕ → ℂ} {w : ℂ} (hw : 0 < w.im) (hws : Tendsto ws atTop (𝓝 w))
    (hws_im : ∀ n, 0 < (ws n).im) :
    Tendsto (fun n ↦ cauchyTransform (μs n) (ws n)) atTop (𝓝 (cauchyTransform μ w)) := by
  have h1 : Tendsto (fun n ↦ cauchyTransform (μs n) (ws n) - cauchyTransform (μs n) w)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ n in atTop, ‖cauchyTransform (μs n) (ws n) - cauchyTransform (μs n) w‖ ≤
        ‖ws n - w‖ / ((w.im / 2) * w.im) := by
      filter_upwards [hws.eventually
        ((Complex.continuous_im.tendsto w).eventually (lt_mem_nhds (half_lt_self hw)))] with n hn
      rw [cauchyTransform_def, cauchyTransform_def, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev]
      have hsub := norm_resolventTransform_sub_le (μ := μs n) (hws_im n).ne' hw.ne'
      simp only [abs_of_pos (hws_im n), abs_of_pos hw, probReal_univ, mul_one] at hsub
      exact hsub.trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right hn.le hw.le))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((hws.sub (tendsto_const_nhds (x := w))).norm).div_const ((w.im / 2) * w.im))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
  simpa using h1.add (hconv w hw)

private lemma tendsto_selfEnergy_comp {μs : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μs n)]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hconv : ∀ w : ℂ, 0 < w.im →
      Tendsto (fun n ↦ cauchyTransform (μs n) w) atTop (𝓝 (cauchyTransform μ w)))
    {ws : ℕ → ℂ} {w : ℂ} (hw : 0 < w.im) (hws : Tendsto ws atTop (𝓝 w))
    (hws_im : ∀ n, 0 < (ws n).im) :
    Tendsto (fun n ↦ selfEnergy (μs n) (ws n)) atTop (𝓝 (selfEnergy μ w)) := by
  simpa only [selfEnergy_def, recipCauchyTransform_def] using hws.sub
    ((tendsto_cauchyTransform_comp hconv hw hws hws_im).inv₀
      (cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero μ) hw))

private lemma exists_subord_cone_fixedPt
    (μs νs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)] [∀ n, IsProbabilityMeasure (νs n)]
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (htight_μ : IsTightMeasureSet (Set.range μs))
    (htight_ν : IsTightMeasureSet (Set.range νs))
    {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) :
    let μ_all := Option.elim' μ μs
    let ν_all := Option.elim' ν νs
    let Φ := fun (k : Option ℕ) (z w : ℂ) ↦ z - selfEnergy (ν_all k) (z - selfEnergy (μ_all k) w)
    ∃ β > 0, ∃ w_fix : Option ℕ → ℂ → ℂ,
      (∀ z ∈ uhpTruncCone α β, Metric.closedBall z (z.im / 4) ⊆ UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ (k : Option ℕ) {z w : ℂ}, z ∈ uhpTruncCone α β → w ∈ Metric.closedBall z (z.im / 4) →
        z - selfEnergy (μ_all k) w ∈ Metric.closedBall z (δ * z.im)) ∧
      (∀ (k : Option ℕ) {z : ℂ}, z ∈ uhpTruncCone α β →
        w_fix k z ∈ Metric.closedBall z (δ * z.im) ∧ Φ k z (w_fix k z) = w_fix k z ∧
        (∀ w' ∈ Metric.closedBall z (δ * z.im), Φ k z w' = w' → w' = w_fix k z) ∧
        (∀ u ∈ Metric.closedBall z (δ * z.im),
          ‖Φ k z u - Φ k z (w_fix k z)‖ ≤ 1 / 4 * ‖u - w_fix k z‖)) ∧
      (∀ k, DifferentiableOn ℂ (w_fix k) (uhpTruncCone α β)) := by
  classical
  let μ_all := Option.elim' μ μs; let ν_all := Option.elim' ν νs
  have : ∀ k, IsProbabilityMeasure (μ_all k) := fun k ↦ by
    cases k <;> dsimp [μ_all] <;> infer_instance
  have : ∀ k, IsProbabilityMeasure (ν_all k) := fun k ↦ by
    cases k <;> dsimp [ν_all] <;> infer_instance
  obtain ⟨β₁, hβ₁, hKμ, hdμ, _⟩ := exists_cone_recipCauchyInv_of_isTightMeasureSet μ_all
    (isTightMeasureSet_option_elim htight_μ) hα (by positivity : 0 < δ / (α + 2))
  obtain ⟨β₂, hβ₂, hKν, hdν, _⟩ := exists_cone_recipCauchyInv_of_isTightMeasureSet ν_all
    (isTightMeasureSet_option_elim htight_ν) hα (by positivity : 0 < δ / (α + 2))
  let β := max β₁ β₂
  have hβ : 0 < β := lt_max_of_lt_left hβ₁
  have hsub_cone : ∀ {z : ℂ}, z ∈ uhpTruncCone α β →
      Metric.closedBall z (z.im / 4) ⊆ uhpTruncCone (2 * α + 1) (β / 2) := fun hz ↦
    (Metric.closedBall_subset_closedBall
      (by linarith [hβ.trans (mem_uhpTruncCone_iff.mp hz).1])).trans
      (closedBall_half_im_subset_uhpTruncCone hα hz)
  have hsub_uhp : ∀ {z : ℂ}, z ∈ uhpTruncCone α β →
      Metric.closedBall z (z.im / 4) ⊆ UpperHalfPlane.upperHalfPlaneSet := fun hz ↦
    (hsub_cone hz).trans (uhpTruncCone_subset_upperHalfPlaneSet (by positivity))
  have hβle : β₁ / 2 ≤ β / 2 ∧ β₂ / 2 ≤ β / 2 :=
    ⟨div_le_div_of_nonneg_right (le_max_left β₁ β₂) (by norm_num),
      div_le_div_of_nonneg_right (le_max_right β₁ β₂) (by norm_num)⟩
  let Φ : Option ℕ → ℂ → ℂ → ℂ := fun k z w ↦ z - selfEnergy (ν_all k) (z - selfEnergy (μ_all k) w)
  have hK_ball : ∀ (k : Option ℕ) {z w : ℂ}, z ∈ uhpTruncCone α β →
      w ∈ Metric.closedBall z (z.im / 4) →
      z - selfEnergy (μ_all k) w ∈ Metric.closedBall z (δ * z.im) := fun k z w hz hw ↦ by
    have hbd := norm_selfEnergy_le_of_div_le hα hβ.le hδ0.le hz hw (hsub_uhp hz hw)
      (hKμ k w (uhpTruncCone_mono le_rfl hβle.1 (by positivity) (hsub_cone hz hw)))
    rwa [Metric.mem_closedBall, dist_eq_norm,
      show z - selfEnergy (μ_all k) w - z = -selfEnergy (μ_all k) w by ring, norm_neg]
  have hΦ_maps : ∀ (k : Option ℕ) {z : ℂ}, z ∈ uhpTruncCone α β →
      MapsTo (Φ k z) (Metric.closedBall z (δ * z.im)) (Metric.closedBall z (δ * z.im)) :=
    fun k z hz w hw ↦ by
      have him : 0 < z.im := hβ.trans (mem_uhpTruncCone_iff.mp hz).1
      have hδz : δ * z.im ≤ z.im / 4 := by nlinarith
      have hw4 : w ∈ Metric.closedBall z (z.im / 4) := Metric.closedBall_subset_closedBall hδz hw
      have hζ : z - selfEnergy (μ_all k) w ∈ Metric.closedBall z (z.im / 4) :=
        Metric.closedBall_subset_closedBall hδz (hK_ball k hz hw4)
      have hbd := norm_selfEnergy_le_of_div_le hα hβ.le hδ0.le hz hζ (hsub_uhp hz hζ)
        (hKν k _ (uhpTruncCone_mono le_rfl hβle.2 (by positivity) (hsub_cone hz hζ)))
      rwa [Metric.mem_closedBall, dist_eq_norm,
        show Φ k z w - z = -selfEnergy (ν_all k) (z - selfEnergy (μ_all k) w) by dsimp [Φ]; ring,
        norm_neg]
  have hΦ_contr : ∀ (k : Option ℕ) {z : ℂ} (hz : z ∈ uhpTruncCone α β),
      ContractingWith (1 / 4 : ℝ≥0) ((hΦ_maps k hz).restrict (Φ k z)
        (Metric.closedBall z (δ * z.im)) (Metric.closedBall z (δ * z.im))) := fun k z hz ↦ by
    have hδz : δ * z.im ≤ z.im / 4 := by nlinarith [hβ.trans (mem_uhpTruncCone_iff.mp hz).1]
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ?_⟩
    have hdiff_Φ : ∀ w ∈ Metric.closedBall z (δ * z.im),
        DifferentiableAt ℂ (Φ k z) w ∧ ‖deriv (Φ k z) w‖ ≤ 1 / 4 := fun w hw ↦ by
      have hw4 : w ∈ Metric.closedBall z (z.im / 4) := Metric.closedBall_subset_closedBall hδz hw
      have hζ4 : z - selfEnergy (μ_all k) w ∈ Metric.closedBall z (z.im / 4) :=
        Metric.closedBall_subset_closedBall hδz (hK_ball k hz hw4)
      have hd1 := ((differentiableOn_selfEnergy
        (IsProbabilityMeasure.ne_zero (μ_all k))).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hsub_uhp hz hw4))).hasDerivAt.const_sub z
      have hd2 := ((differentiableOn_selfEnergy
        (IsProbabilityMeasure.ne_zero (ν_all k))).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hsub_uhp hz hζ4))).hasDerivAt
      have hcomp : HasDerivAt (Φ k z)
          (-(deriv (selfEnergy (ν_all k)) (z - selfEnergy (μ_all k) w) *
            -deriv (selfEnergy (μ_all k)) w)) w := (hd2.comp w hd1).const_sub z
      refine ⟨hcomp.differentiableAt, ?_⟩
      rw [hcomp.deriv, norm_neg, norm_mul, norm_neg]
      have h1 := hdν k _ (uhpTruncCone_mono le_rfl hβle.2 (by positivity) (hsub_cone hz hζ4))
      have h2 := hdμ k w (uhpTruncCone_mono le_rfl hβle.1 (by positivity) (hsub_cone hz hw4))
      nlinarith [norm_nonneg (deriv (selfEnergy (ν_all k)) (z - selfEnergy (μ_all k) w)),
        norm_nonneg (deriv (selfEnergy (μ_all k)) w)]
    simpa only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat] using (convex_closedBall z
      (δ * z.im)).norm_image_sub_le_of_norm_deriv_le (fun u hu ↦ (hdiff_Φ u hu).1)
      (fun u hu ↦ (hdiff_Φ u hu).2) hw₂ hw₁
  have hfix_ex : ∀ (k : Option ℕ) (z : ℂ), z ∈ uhpTruncCone α β →
      ∃ w, w ∈ Metric.closedBall z (δ * z.im) ∧ Φ k z w = w ∧
        (∀ w' ∈ Metric.closedBall z (δ * z.im), Φ k z w' = w' → w' = w) ∧
        Tendsto (fun m ↦ (Φ k z)^[m] z) atTop (𝓝 w) := fun k z hz ↦ by
    obtain ⟨w, hw_mem, hw_fix, hw_lim, _⟩ := (hΦ_contr k hz).exists_fixedPoint'
      isClosed_closedBall.isComplete (hΦ_maps k hz) (Metric.mem_closedBall_self (mul_nonneg hδ0.le
        (hβ.trans (mem_uhpTruncCone_iff.mp hz).1).le)) (edist_ne_top _ _)
    refine ⟨w, hw_mem, hw_fix.eq, fun w' hw' hw'_fix ↦ ?_, hw_lim⟩
    have hlip := (hΦ_contr k hz).2.dist_le_mul ⟨w', hw'⟩ ⟨w, hw_mem⟩
    simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, hw'_fix, hw_fix.eq,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hlip
    exact dist_le_zero.mp (by linarith)
  let w_fix : Option ℕ → ℂ → ℂ := fun k z ↦
    if hz : z ∈ uhpTruncCone α β then Classical.choose (hfix_ex k z hz) else z
  have hw_spec : ∀ k {z : ℂ} (hz : z ∈ uhpTruncCone α β),
      w_fix k z ∈ Metric.closedBall z (δ * z.im) ∧ Φ k z (w_fix k z) = w_fix k z ∧
      (∀ w' ∈ Metric.closedBall z (δ * z.im), Φ k z w' = w' → w' = w_fix k z) ∧
      Tendsto (fun m ↦ (Φ k z)^[m] z) atTop (𝓝 (w_fix k z)) := fun k z hz ↦ by
    rw [show w_fix k z = Classical.choose (hfix_ex k z hz) from dite_eq_left hz]
    exact Classical.choose_spec (hfix_ex k z hz)
  have hw_diff : ∀ k, DifferentiableOn ℂ (w_fix k) (uhpTruncCone α β) := fun k ↦ by
    let g : ℕ → ℂ → ℂ := fun m z ↦ (Φ k z)^[m] z
    have hg_prop : ∀ m, DifferentiableOn ℂ (g m) (uhpTruncCone α β) ∧
        ∀ z ∈ uhpTruncCone α β, g m z ∈ Metric.closedBall z (δ * z.im) := fun m ↦ by
      induction m with
      | zero => exact ⟨differentiableOn_id, fun z hz ↦
          Metric.mem_closedBall_self (mul_nonneg hδ0.le
            (hβ.trans (mem_uhpTruncCone_iff.mp hz).1).le)⟩
      | succ m ih =>
          rw [show g (m + 1) = fun z ↦ Φ k z (g m z) from
            funext fun z ↦ Function.iterate_succ_apply' (Φ k z) m z]
          refine ⟨fun z hz ↦ ?_, fun z hz ↦ hΦ_maps k hz (ih.2 z hz)⟩
          have hδz : δ * z.im ≤ z.im / 4 := by nlinarith [hβ.trans (mem_uhpTruncCone_iff.mp hz).1]
          have hm4 : g m z ∈ Metric.closedBall z (z.im / 4) :=
            Metric.closedBall_subset_closedBall hδz (ih.2 z hz)
          have hζ4 : z - selfEnergy (μ_all k) (g m z) ∈ Metric.closedBall z (z.im / 4) :=
            Metric.closedBall_subset_closedBall hδz (hK_ball k hz hm4)
          have hdμ := (differentiableOn_selfEnergy
            (IsProbabilityMeasure.ne_zero (μ_all k))).differentiableAt
            (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hsub_uhp hz hm4))
          have hdν := (differentiableOn_selfEnergy
            (IsProbabilityMeasure.ne_zero (ν_all k))).differentiableAt
            (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hsub_uhp hz hζ4))
          exact differentiableWithinAt_id.sub (hdν.comp_differentiableWithinAt z
            (differentiableWithinAt_id.sub (hdμ.comp_differentiableWithinAt z (ih.1 z hz))))
    have hloc : TauCeti.IsLocallyBoundedOn g (uhpTruncCone α β) := by
      rw [TauCeti.isLocallyBoundedOn_def]; intro K hK_sub hK_cpt
      rcases K.eq_empty_or_nonempty with rfl | hK_ne
      · exact ⟨0, fun _ _ h ↦ h.elim⟩
      · obtain ⟨z_max, _, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne continuous_norm.continuousOn
        refine ⟨(1 + δ) * ‖z_max‖, fun m z hz ↦ ?_⟩
        have h1 : ‖g m z - z‖ ≤ δ * z.im := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ((hg_prop m).2 z (hK_sub hz))
        have hzim : z.im ≤ ‖z‖ := by
          simpa [abs_of_pos (hβ.trans (mem_uhpTruncCone_iff.mp (hK_sub hz)).1)] using
            Complex.abs_im_le_norm z
        have htri : ‖g m z‖ ≤ ‖g m z - z‖ + ‖z‖ := by simpa using norm_add_le (g m z - z) z
        nlinarith [show ‖z‖ ≤ ‖z_max‖ from hmax hz]
    obtain ⟨q, hq_diff, hq_conv⟩ :=
      TauCeti.exists_differentiableOn_tendstoLocallyUniformlyOn_of_isLocallyBoundedOn
        (isOpen_uhpTruncCone α β) (fun m ↦ (hg_prop m).1) hloc fun z hz ↦
        ⟨w_fix k z, (hw_spec k hz).2.2.2⟩
    exact hq_diff.congr fun z hz ↦
      (tendsto_nhds_unique (hq_conv.tendsto_at hz) (hw_spec k hz).2.2.2).symm
  refine ⟨β, hβ, w_fix, fun _ hz ↦ hsub_uhp hz, hK_ball, fun k z hz ↦ ⟨(hw_spec k hz).1,
    (hw_spec k hz).2.1, (hw_spec k hz).2.2.1, fun u hu ↦ ?_⟩, hw_diff⟩
  simpa only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] using
    (hΦ_contr k hz).2.dist_le_mul ⟨u, hu⟩ ⟨w_fix k z, (hw_spec k hz).1⟩

private lemma exists_subord_cone_contraction
    (μs νs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)] [∀ n, IsProbabilityMeasure (νs n)]
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (htight_μ : IsTightMeasureSet (Set.range μs))
    (htight_ν : IsTightMeasureSet (Set.range νs))
    (hconv_μ : ∀ w : ℂ, 0 < w.im →
      Tendsto (fun n ↦ cauchyTransform (μs n) w) atTop (𝓝 (cauchyTransform μ w)))
    (hconv_ν : ∀ w : ℂ, 0 < w.im →
      Tendsto (fun n ↦ cauchyTransform (νs n) w) atTop (𝓝 (cauchyTransform ν w)))
    (ω₁s ω₂s : ℕ → ℂ → ℂ)
    (hω_diff : ∀ n, DifferentiableOn ℂ (ω₁s n) UpperHalfPlane.upperHalfPlaneSet)
    (hω_prop : ∀ n, ∀ z : ℂ, 0 < z.im →
      z.im ≤ (ω₁s n z).im ∧ z.im ≤ (ω₂s n z).im ∧
      recipCauchyTransform (μs n) (ω₁s n z) = ω₁s n z + ω₂s n z - z ∧
      recipCauchyTransform (νs n) (ω₂s n z) = ω₁s n z + ω₂s n z - z)
    (hω_lim : ∀ n, Tendsto (fun y : ℝ ↦ ω₁s n ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1))
    {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) :
    ∃ β > 0, ∃ ω₁_lim : ℂ → ℂ,
      (∀ z ∈ uhpTruncCone α β, ω₁_lim z ∈ Metric.closedBall z (δ * z.im) ∧
        z - selfEnergy ν (z - selfEnergy μ (ω₁_lim z)) = ω₁_lim z) ∧
      (∀ n, ∀ z ∈ uhpTruncCone α β, ω₁s n z ∈ Metric.closedBall z (δ * z.im)) ∧
      (∀ z ∈ uhpTruncCone α β, Tendsto (fun n ↦ ω₁s n z) atTop (𝓝 (ω₁_lim z))) := by
  obtain ⟨β, hβ, w_fix, hsub_uhp, hK_ball, hspec, hdiff⟩ :=
    exists_subord_cone_fixedPt μs νs μ ν htight_μ htight_ν hα hδ0 hδ14
  let μ_all := Option.elim' μ μs; let ν_all := Option.elim' ν νs
  let Φ : Option ℕ → ℂ → ℂ → ℂ := fun k z w ↦ z - selfEnergy (ν_all k) (z - selfEnergy (μ_all k) w)
  have hω_eq_fix : ∀ n, ∀ z ∈ uhpTruncCone α β, ω₁s n z = w_fix (some n) z := fun n ↦ by
    obtain ⟨Y, hY⟩ := eventually_atTop.mp <|
      ((Metric.tendsto_nhds.mp (hω_lim n) δ hδ0).and (eventually_gt_atTop (0 : ℝ))).mono
        fun y ⟨hd, hy⟩ ↦ (norm_sub_mul_I_lt hy hd).le
    let Y' := max Y β
    have hfreq : ∃ᶠ z in 𝓝[≠] (((Y' + 1 : ℝ) : ℂ) * I), ω₁s n z = w_fix (some n) z := by
      refine (frequently_nhdsNE_mul_I (α := α) (β := β) (Y := Y') hα hβ.le
        (le_max_right _ _)).mono ?_
      rintro z ⟨y, hy, rfl, hz_mem⟩
      have hy0 : 0 < y := lt_of_le_of_lt (hβ.le.trans (le_max_right Y β)) hy
      have hball : ω₁s n ((y : ℂ) * I) ∈ Metric.closedBall ((y : ℂ) * I)
          (δ * ((y : ℂ) * I).im) := by
        rw [Metric.mem_closedBall, dist_eq_norm]; simpa using hY y ((le_max_left Y β).trans hy.le)
      have hΦ_eq : Φ (some n) ((y : ℂ) * I) (ω₁s n ((y : ℂ) * I)) = ω₁s n ((y : ℂ) * I) := by
        have ⟨_, _, hF1, hF2⟩ := hω_prop n ((y : ℂ) * I) (by simpa using hy0)
        rw [recipCauchyTransform_eq_sub_selfEnergy] at hF1 hF2
        have hζ_eq : (y : ℂ) * I - selfEnergy (μs n) (ω₁s n ((y : ℂ) * I)) =
            ω₂s n ((y : ℂ) * I) := by linear_combination hF1
        dsimp [Φ, μ_all, ν_all]; rw [hζ_eq]; linear_combination hF2
      exact (hspec (some n) hz_mem).2.2.1 _ hball hΦ_eq
    exact ((hω_diff n).mono (uhpTruncCone_subset_upperHalfPlaneSet hβ.le)).analyticOnNhd
      (isOpen_uhpTruncCone α β) |>.eqOn_of_preconnected_of_frequently_eq
      ((hdiff (some n)).analyticOnNhd (isOpen_uhpTruncCone α β))
      (convex_uhpTruncCone α β).isPreconnected
      (mul_I_mem_uhpTruncCone hα (by positivity : 0 < Y' + 1)
        (lt_of_le_of_lt (le_max_right Y β) (lt_add_one Y'))) hfreq
  refine ⟨β, hβ, w_fix none, fun z hz ↦ ⟨(hspec none hz).1, (hspec none hz).2.1⟩,
    fun n z hz ↦ hω_eq_fix n z hz ▸ (hspec (some n) hz).1, fun z hz ↦ ?_⟩
  rw [show (fun n ↦ ω₁s n z) = fun n ↦ w_fix (some n) z from funext fun n ↦ hω_eq_fix n z hz]
  let w₀ := w_fix none z; have him : 0 < z.im := hβ.trans (mem_uhpTruncCone_iff.mp hz).1
  have hδz : δ * z.im ≤ z.im / 4 := by nlinarith
  have hw₀4 : w₀ ∈ Metric.closedBall z (z.im / 4) :=
    Metric.closedBall_subset_closedBall hδz (hspec none hz).1
  have hw₀_im : 0 < w₀.im := hsub_uhp z hz hw₀4
  have hζ₀_im : 0 < (z - selfEnergy μ w₀).im := hsub_uhp z hz
    (Metric.closedBall_subset_closedBall hδz (hK_ball none hz hw₀4))
  have hΦ_lim : Tendsto (fun n ↦ Φ (some n) z w₀) atTop (𝓝 (Φ none z w₀)) :=
    tendsto_const_nhds.sub (tendsto_selfEnergy_comp hconv_ν hζ₀_im
      (tendsto_const_nhds.sub (tendsto_selfEnergy_comp hconv_μ hw₀_im tendsto_const_nhds
        fun _ ↦ hw₀_im)) fun n ↦ hsub_uhp z hz
          (Metric.closedBall_subset_closedBall hδz (hK_ball (some n) hz hw₀4)))
  have hΦ_bd : ∀ n, ‖w_fix (some n) z - w₀‖ ≤ 4 / 3 * ‖Φ (some n) z w₀ - Φ none z w₀‖ := fun n ↦ by
    have hlip : ‖Φ (some n) z w₀ - Φ (some n) z (w_fix (some n) z)‖ ≤
        1 / 4 * ‖w₀ - w_fix (some n) z‖ := (hspec (some n) hz).2.2.2 w₀ (hspec none hz).1
    have hfixn : Φ (some n) z (w_fix (some n) z) = w_fix (some n) z := (hspec (some n) hz).2.1
    have hfix0 : Φ none z w₀ = w₀ := (hspec none hz).2.1
    rw [hfixn, norm_sub_rev (Φ (some n) z w₀), norm_sub_rev w₀] at hlip
    have htri := norm_sub_le_norm_sub_add_norm_sub (w_fix (some n) z) (Φ (some n) z w₀) w₀
    rw [hfix0]; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      simpa [sub_self] using
        (((hΦ_lim.sub (tendsto_const_nhds (x := Φ none z w₀))).norm).const_mul (4 / 3 : ℝ)))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hΦ_bd)

/-- Subsequential/Vitali limit of Belinschi–Bercovici subordination functions along tight,
Cauchy-transform-convergent sequences of probability measures. -/
theorem exists_freeSubord_limit_of_tendsto_cauchyTransform
    (μs νs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)] [∀ n, IsProbabilityMeasure (νs n)]
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (htight_μ : IsTightMeasureSet (Set.range μs))
    (htight_ν : IsTightMeasureSet (Set.range νs))
    (hconv_μ : ∀ w : ℂ, 0 < w.im →
      Tendsto (fun n ↦ cauchyTransform (μs n) w) atTop (𝓝 (cauchyTransform μ w)))
    (hconv_ν : ∀ w : ℂ, 0 < w.im →
      Tendsto (fun n ↦ cauchyTransform (νs n) w) atTop (𝓝 (cauchyTransform ν w)))
    (ω₁s ω₂s : ℕ → ℂ → ℂ)
    (hω_diff : ∀ n, DifferentiableOn ℂ (ω₁s n) UpperHalfPlane.upperHalfPlaneSet)
    (hω_prop : ∀ n, ∀ z : ℂ, 0 < z.im →
      z.im ≤ (ω₁s n z).im ∧ z.im ≤ (ω₂s n z).im ∧
      recipCauchyTransform (μs n) (ω₁s n z) = ω₁s n z + ω₂s n z - z ∧
      recipCauchyTransform (νs n) (ω₂s n z) = ω₁s n z + ω₂s n z - z)
    (hω_lim : ∀ n, Tendsto (fun y : ℝ ↦ ω₁s n ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1)) :
    ∃ ω₁ ω₂ : ℂ → ℂ,
      DifferentiableOn ℂ ω₁ UpperHalfPlane.upperHalfPlaneSet ∧
      DifferentiableOn ℂ ω₂ UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z : ℂ, 0 < z.im →
        z.im ≤ (ω₁ z).im ∧ z.im ≤ (ω₂ z).im ∧
        recipCauchyTransform μ (ω₁ z) = ω₁ z + ω₂ z - z ∧
        recipCauchyTransform ν (ω₂ z) = ω₁ z + ω₂ z - z) ∧
      Tendsto (fun y : ℝ ↦ ω₁ ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1) ∧
      (∀ z : ℂ, 0 < z.im → Tendsto (fun n ↦ ω₁s n z) atTop (𝓝 (ω₁ z))) := by
  obtain ⟨β, hβ, ω₁_lim, _, hball_n, hpoint_n⟩ := exists_subord_cone_contraction μs νs μ ν
    htight_μ htight_ν hconv_μ hconv_ν ω₁s ω₂s hω_diff hω_prop hω_lim one_pos (by norm_num) le_rfl
  let z₀ : ℂ := ((β + 1 : ℝ) : ℂ) * I
  have hz₀_uhp : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet := by
    have : 0 < β + 1 := by linarith
    simp [z₀, this]
  have hloc := isLocallyBoundedOn_uhp_of_mem_closedBall ω₁s hω_diff
    (fun n z hz ↦ hz.trans_le (hω_prop n z hz).1) hz₀_uhp fun n ↦ by
      simpa [z₀, div_eq_inv_mul] using
        hball_n n z₀ (mul_I_mem_uhpTruncCone one_pos (by positivity) (lt_add_one β))
  have hacc : AccPt z₀ (𝓟 (uhpTruncCone 1 β)) := by
    rw [accPt_iff_frequently]
    have hf := frequently_nhdsWithin_iff.mp ((frequently_nhdsNE_mul_I (α := 1) (β := β) (Y := β)
      one_pos hβ.le le_rfl).mono fun _ ⟨_, _, _, h⟩ ↦ h)
    exact hf.mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  obtain ⟨ω₁, hω₁_diff, _, hω₁_conv⟩ := TauCeti.vitali_of_tendsto
    UpperHalfPlane.isOpen_upperHalfPlaneSet isPreconnected_upperHalfPlaneSet hω_diff hloc
    (uhpTruncCone_subset_upperHalfPlaneSet hβ.le) hz₀_uhp hacc hpoint_n
  let ω₂ : ℂ → ℂ := fun z ↦ z - selfEnergy μ (ω₁ z)
  have hω₁_im : ∀ z : ℂ, 0 < z.im → z.im ≤ (ω₁ z).im := fun z hz ↦
    ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (hω₁_conv.tendsto_at hz))
      (Eventually.of_forall fun n ↦ (hω_prop n z hz).1)
  have hω₂_diff : DifferentiableOn ℂ ω₂ UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦
    differentiableWithinAt_id.sub (((differentiableOn_selfEnergy
      (IsProbabilityMeasure.ne_zero μ)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (lt_of_lt_of_le hz (hω₁_im z hz)))).comp_differentiableWithinAt z (hω₁_diff z hz))
  have hω_props : ∀ z : ℂ, 0 < z.im → z.im ≤ (ω₁ z).im ∧ z.im ≤ (ω₂ z).im ∧
      recipCauchyTransform μ (ω₁ z) = ω₁ z + ω₂ z - z ∧
      recipCauchyTransform ν (ω₂ z) = ω₁ z + ω₂ z - z := fun z hz ↦ by
    have him1 := hω₁_im z hz
    have him2 : z.im ≤ (ω₂ z).im := by
      change z.im ≤ (z - selfEnergy μ (ω₁ z)).im; rw [Complex.sub_im]
      linarith [im_selfEnergy_le_zero (μ := μ) (hz.trans_le him1)]
    have hF1 : recipCauchyTransform μ (ω₁ z) = ω₁ z + ω₂ z - z := by
      rw [recipCauchyTransform_eq_sub_selfEnergy]; dsimp [ω₂]; ring
    have hω₂_conv : Tendsto (fun n ↦ ω₂s n z) atTop (𝓝 (ω₂ z)) := by
      rw [show (fun n ↦ ω₂s n z) = fun n ↦ z - selfEnergy (μs n) (ω₁s n z) from funext fun n ↦ by
        have := (hω_prop n z hz).2.2.1; rw [recipCauchyTransform_eq_sub_selfEnergy] at this
        linear_combination -this]
      exact tendsto_const_nhds.sub (tendsto_selfEnergy_comp hconv_μ (hz.trans_le him1)
        (hω₁_conv.tendsto_at hz) fun n ↦ hz.trans_le (hω_prop n z hz).1)
    have hG2_conv := (tendsto_cauchyTransform_comp hconv_ν (hz.trans_le him2) hω₂_conv
      fun n ↦ hz.trans_le (hω_prop n z hz).2.1).inv₀
      (cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero ν) (hz.trans_le him2))
    simp only [← recipCauchyTransform_def] at hG2_conv
    rw [show (fun n ↦ recipCauchyTransform (νs n) (ω₂s n z)) = fun n ↦ ω₁s n z + ω₂s n z - z from
      funext fun n ↦ (hω_prop n z hz).2.2.2] at hG2_conv
    exact ⟨him1, him2, hF1, tendsto_nhds_unique hG2_conv
      (((hω₁_conv.tendsto_at hz).add hω₂_conv).sub tendsto_const_nhds)⟩
  have hω₁_lim : Tendsto (fun y : ℝ ↦ ω₁ ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨β', hβ', ω₁_lim', hspec', _, hpoint'⟩ := exists_subord_cone_contraction μs νs μ ν
      htight_μ htight_ν hconv_μ hconv_ν ω₁s ω₂s hω_diff hω_prop hω_lim one_pos
      (lt_min (half_pos hε) (by norm_num)) (min_le_right _ _)
    filter_upwards [eventually_gt_atTop β'] with y hy
    have hy0 : 0 < y := hβ'.trans hy
    have hz2 := mul_I_mem_uhpTruncCone one_pos hy0 hy
    have hball := (hspec' ((y : ℂ) * I) hz2).1
    rw [← tendsto_nhds_unique (hω₁_conv.tendsto_at (by simp [hy0]))
      (hpoint' ((y : ℂ) * I) hz2), Metric.mem_closedBall, dist_eq_norm] at hball
    have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy0.ne') I_ne_zero
    rw [dist_eq_norm, show ω₁ ((y : ℂ) * I) / ((y : ℂ) * I) - 1 =
        (ω₁ ((y : ℂ) * I) - (y : ℂ) * I) / ((y : ℂ) * I) by rw [sub_div, div_self hyI],
      norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, Complex.norm_I,
      mul_one, div_lt_iff₀ hy0]
    calc ‖ω₁ ((y : ℂ) * I) - (y : ℂ) * I‖ ≤ min (ε / 2) (1 / 4) * ((y : ℂ) * I).im := hball
      _ ≤ (ε / 2) * y := by simpa using mul_le_mul_of_nonneg_right (min_le_left _ _) hy0.le
      _ < ε * y := mul_lt_mul_of_pos_right (half_lt_self hε) hy0
  exact ⟨ω₁, ω₂, hω₁_diff, hω₂_diff, hω_props, hω₁_lim, fun z hz ↦ hω₁_conv.tendsto_at hz⟩

private lemma tendsto_subordRight_div_mul_I_of (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ω₁ ω₂ : ℂ → ℂ} (h1 : ∀ z : ℂ, 0 < z.im → z.im ≤ (ω₁ z).im)
    (h2 : ∀ z : ℂ, 0 < z.im → recipCauchyTransform μ (ω₁ z) = ω₁ z + ω₂ z - z)
    (hlim : Tendsto (fun y : ℝ ↦ ω₁ ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1)) :
    Tendsto (fun y : ℝ ↦ ω₂ ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1) := by
  have hdiv0 : Tendsto (fun y : ℝ ↦ selfEnergy μ (ω₁ ((y : ℂ) * I)) / ω₁ ((y : ℂ) * I))
      atTop (𝓝 0) := by
    refine (tendsto_selfEnergy_div_uhpTruncCone (ν := μ) one_pos).comp ?_
    rw [Filter.tendsto_inf, Filter.tendsto_comap_iff, Filter.tendsto_principal]
    refine ⟨tendsto_atTop_mono' _ ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by
      simpa using h1 ((y : ℂ) * I) (by simp [hy])) tendsto_id, ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num)).and
      (eventually_gt_atTop (0 : ℝ))] with y ⟨hd, hy⟩
    have him : y ≤ (ω₁ ((y : ℂ) * I)).im := by simpa using h1 ((y : ℂ) * I) (by simp [hy])
    have hre := (Complex.abs_re_le_norm _).trans_lt (norm_sub_mul_I_lt hy hd)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero] at hre
    exact mem_uhpTruncCone_iff.mpr ⟨lt_of_lt_of_le hy him, by rw [one_mul]; linarith⟩
  have hK_lim : Tendsto (fun y : ℝ ↦ selfEnergy μ (ω₁ ((y : ℂ) * I)) / ((y : ℂ) * I))
      atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ (by simpa using hdiv0.mul hlim)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hne : ω₁ ((y : ℂ) * I) ≠ 0 := fun h ↦ by
      have := h1 ((y : ℂ) * I) (by simp [hy]); simp [h] at this; linarith
    field_simp [hne]
  refine Tendsto.congr' ?_ (by simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hK_lim)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
  have heq : ω₂ ((y : ℂ) * I) = (y : ℂ) * I - selfEnergy μ (ω₁ ((y : ℂ) * I)) := by
    have := h2 ((y : ℂ) * I) (by simp [hy]); rw [recipCauchyTransform_eq_sub_selfEnergy] at this
    linear_combination -this
  rw [heq, sub_div, div_self hyI]

private lemma exists_freeSubord_and_freeAddConv (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ ω₁ ω₂ : ℂ → ℂ, ∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧
      DifferentiableOn ℂ ω₁ UpperHalfPlane.upperHalfPlaneSet ∧
      DifferentiableOn ℂ ω₂ UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z : ℂ, 0 < z.im → z.im ≤ (ω₁ z).im ∧ z.im ≤ (ω₂ z).im ∧
        recipCauchyTransform μ (ω₁ z) = ω₁ z + ω₂ z - z ∧
        recipCauchyTransform ν (ω₂ z) = ω₁ z + ω₂ z - z ∧
        recipCauchyTransform τ z = ω₁ z + ω₂ z - z) ∧
      Tendsto (fun y : ℝ ↦ ω₁ ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1) := by
  let μs := truncMeas μ; let νs := truncMeas ν
  have : ∀ n, IsProbabilityMeasure (μs n) := isProbabilityMeasure_truncMeas μ
  have : ∀ n, IsProbabilityMeasure (νs n) := isProbabilityMeasure_truncMeas ν
  choose ω₁s ω₂s hω₁s_diff _ hωs_prop hωs_lim using fun n ↦
    exists_freeSubord_of_bounded (μs n) (νs n) (Nat.cast_nonneg n) (ae_abs_le_truncMeas ν n)
  obtain ⟨ω₁, ω₂, hω₁_diff, hω₂_diff, hω_props, hω₁_lim, _⟩ :=
    exists_freeSubord_limit_of_tendsto_cauchyTransform μs νs μ ν
      (isTightMeasureSet_range_truncMeas μ) (isTightMeasureSet_range_truncMeas ν)
      (fun _ hw ↦ tendsto_cauchyTransform_truncMeas μ hw)
      (fun _ hw ↦ tendsto_cauchyTransform_truncMeas ν hw) ω₁s ω₂s hω₁s_diff hωs_prop hωs_lim
  have hω₂_lim := tendsto_subordRight_div_mul_I_of μ (fun z hz ↦ (hω_props z hz).1)
    (fun z hz ↦ (hω_props z hz).2.2.1) hω₁_lim
  have hF_lim : Tendsto (fun y : ℝ ↦ (ω₁ ((y : ℂ) * I) + ω₂ ((y : ℂ) * I) - (y : ℂ) * I) /
      ((y : ℂ) * I)) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_
      (by simpa using (hω₁_lim.add hω₂_lim).sub (tendsto_const_nhds (x := (1 : ℂ))))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
    rw [sub_div, add_div, div_self hyI]
  obtain ⟨τ, ⟨hτ_prob, hτ_F⟩, _⟩ := existsUnique_isProbabilityMeasure_recipCauchyTransform_eq
    ((hω₁_diff.add hω₂_diff).sub differentiableOn_id) (fun z hz ↦ by
      have ⟨him1, _, hF1, _⟩ := hω_props z hz
      change z.im ≤ (ω₁ z + ω₂ z - z).im; rw [← hF1]
      exact him1.trans (im_recipCauchyTransform_ge (hz.trans_le him1))) hF_lim
  exact ⟨ω₁, ω₂, τ, hτ_prob, hω₁_diff, hω₂_diff, fun z hz ↦ ⟨(hω_props z hz).1,
    (hω_props z hz).2.1, (hω_props z hz).2.2.1, (hω_props z hz).2.2.2, hτ_F z hz⟩, hω₁_lim⟩

/-- Uniqueness of the Belinschi–Bercovici subordination functions `(ω₁, ω₂)` on `ℂ⁺` from the
subordination identities, half-plane bounds, and vertical asymptotic `ω₁(i y) / (i y) → 1`. -/
theorem eq_freeSubord_of_props (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ω₁ ω₂ ω₁' ω₂' : ℂ → ℂ}
    (hd1 : DifferentiableOn ℂ ω₁ UpperHalfPlane.upperHalfPlaneSet)
    (hp1 : ∀ z : ℂ, 0 < z.im → z.im ≤ (ω₁ z).im ∧ z.im ≤ (ω₂ z).im ∧
      recipCauchyTransform μ (ω₁ z) = ω₁ z + ω₂ z - z ∧
      recipCauchyTransform ν (ω₂ z) = ω₁ z + ω₂ z - z)
    (hl1 : Tendsto (fun y : ℝ ↦ ω₁ ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1))
    (hd2 : DifferentiableOn ℂ ω₁' UpperHalfPlane.upperHalfPlaneSet)
    (hp2 : ∀ z : ℂ, 0 < z.im → z.im ≤ (ω₁' z).im ∧ z.im ≤ (ω₂' z).im ∧
      recipCauchyTransform μ (ω₁' z) = ω₁' z + ω₂' z - z ∧
      recipCauchyTransform ν (ω₂' z) = ω₁' z + ω₂' z - z)
    (hl2 : Tendsto (fun y : ℝ ↦ ω₁' ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1)) :
    Set.EqOn ω₁ ω₁' UpperHalfPlane.upperHalfPlaneSet ∧
    Set.EqOn ω₂ ω₂' UpperHalfPlane.upperHalfPlaneSet := by
  let ω₁s : ℕ → ℂ → ℂ := fun n ↦ if Even n then ω₁ else ω₁'
  let ω₂s : ℕ → ℂ → ℂ := fun n ↦ if Even n then ω₂ else ω₂'
  obtain ⟨β, hβ, _, _, _, hpt⟩ := exists_subord_cone_contraction
    (fun _ ↦ μ) (fun _ ↦ ν) μ ν
    (by simpa [Set.range_const] using (isTightMeasureSet_singleton (μ := μ)))
    (by simpa [Set.range_const] using (isTightMeasureSet_singleton (μ := ν)))
    (fun _ _ ↦ tendsto_const_nhds) (fun _ _ ↦ tendsto_const_nhds)
    ω₁s ω₂s (fun n ↦ by dsimp [ω₁s]; split_ifs <;> assumption)
    (fun n z hz ↦ by dsimp [ω₁s, ω₂s]; split_ifs <;> [exact hp1 z hz; exact hp2 z hz])
    (fun n ↦ by dsimp [ω₁s]; split_ifs <;> assumption) one_pos (by norm_num) le_rfl
  have heq_uhp : Set.EqOn ω₁ ω₁' UpperHalfPlane.upperHalfPlaneSet := by
    refine (hd1.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet)
      |>.eqOn_of_preconnected_of_frequently_eq
        (hd2.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet) isPreconnected_upperHalfPlaneSet
        (show (((β + 1 : ℝ) : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet by
          change 0 < ((((β + 1 : ℝ) : ℂ) * I).im); simp; linarith) ?_
    refine (frequently_nhdsNE_mul_I (α := 1) (β := β) (Y := β) one_pos hβ.le le_rfl).mono ?_
    rintro z ⟨y, hy, rfl, hz⟩
    have h1 : Tendsto (fun _ : ℕ ↦ ω₁ ((y : ℂ) * I)) atTop (𝓝 _) :=
      ((hpt _ hz).comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun k hk ↦ by omega⟩ : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop)).congr
        fun k ↦ by simp [ω₁s]
    have h2 : Tendsto (fun _ : ℕ ↦ ω₁' ((y : ℂ) * I)) atTop (𝓝 _) :=
      ((hpt _ hz).comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun k hk ↦ by omega⟩ : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop)).congr
        fun k ↦ by simp [ω₁s]
    exact (tendsto_nhds_unique tendsto_const_nhds h1).trans
      (tendsto_nhds_unique tendsto_const_nhds h2).symm
  refine ⟨heq_uhp, fun z hz ↦ ?_⟩
  have h1 := (hp1 z hz).2.2.1; rw [heq_uhp hz] at h1
  linear_combination h1.symm.trans (hp2 z hz).2.2.1

private noncomputable def freeSubordWitness (μ ν : Measure ℝ) :
    (ℂ → ℂ) × (ℂ → ℂ) × Measure ℝ := by
  classical
  exact if h : IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν then
    let ⟨_hμ, _hν⟩ := h
    let hEx := exists_freeSubord_and_freeAddConv μ ν
    (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx),
      Classical.choose (Classical.choose_spec (Classical.choose_spec hEx)))
  else (id, id, Measure.dirac 0)

/-- The left Belinschi–Bercovici subordination function `ω₁ : ℂ⁺ → ℂ⁺` for `μ ⊞ ν`.
Returns `id` when either `μ` or `ν` is not a probability measure. -/
def freeSubordLeft (μ ν : Measure ℝ) : ℂ → ℂ := (freeSubordWitness μ ν).1

/-- The right Belinschi–Bercovici subordination function `ω₂ : ℂ⁺ → ℂ⁺` for `μ ⊞ ν`.
Returns `id` when either `μ` or `ν` is not a probability measure. -/
def freeSubordRight (μ ν : Measure ℝ) : ℂ → ℂ := (freeSubordWitness μ ν).2.1

/-- Free additive convolution `μ ⊞ ν` of Borel probability measures on `ℝ`.
Returns `Measure.dirac 0` when either `μ` or `ν` is not a probability measure. -/
def freeAddConv (μ ν : Measure ℝ) : Measure ℝ := (freeSubordWitness μ ν).2.2

private lemma freeSubordWitness_spec (μ ν : Measure ℝ) [hμ : IsProbabilityMeasure μ]
    [hν : IsProbabilityMeasure ν] :
    IsProbabilityMeasure (freeAddConv μ ν) ∧
    DifferentiableOn ℂ (freeSubordLeft μ ν) UpperHalfPlane.upperHalfPlaneSet ∧
    DifferentiableOn ℂ (freeSubordRight μ ν) UpperHalfPlane.upperHalfPlaneSet ∧
    (∀ z : ℂ, 0 < z.im →
      z.im ≤ (freeSubordLeft μ ν z).im ∧ z.im ≤ (freeSubordRight μ ν z).im ∧
      recipCauchyTransform μ (freeSubordLeft μ ν z) =
        freeSubordLeft μ ν z + freeSubordRight μ ν z - z ∧
      recipCauchyTransform ν (freeSubordRight μ ν z) =
        freeSubordLeft μ ν z + freeSubordRight μ ν z - z ∧
      recipCauchyTransform (freeAddConv μ ν) z =
        freeSubordLeft μ ν z + freeSubordRight μ ν z - z) ∧
    Tendsto (fun y : ℝ ↦ freeSubordLeft μ ν ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1) := by
  classical
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_freeSubord_and_freeAddConv μ ν)))
  simpa only [freeSubordLeft, freeSubordRight, freeAddConv, freeSubordWitness,
    dite_eq_left (⟨hμ, hν⟩ : IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν)] using hspec

/-- Free additive convolution of two probability measures is a probability measure. -/
instance isProbabilityMeasure_freeAddConv (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (freeAddConv μ ν) := (freeSubordWitness_spec μ ν).1

private lemma freeSubordWitness_of_not_prob {μ ν : Measure ℝ}
    (h : ¬ (IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν)) :
    freeSubordLeft μ ν = id ∧ freeSubordRight μ ν = id ∧ freeAddConv μ ν = Measure.dirac 0 := by
  classical
  simp [freeSubordLeft, freeSubordRight, freeAddConv, freeSubordWitness, h]

private lemma not_isProbabilityMeasure_zero : ¬ IsProbabilityMeasure (0 : Measure ℝ) :=
  fun h ↦ @IsProbabilityMeasure.ne_zero _ _ (0 : Measure ℝ) h rfl

/-- For the zero measure on the left, `freeSubordLeft 0 ν z = z`. -/
@[simp, grind =]
theorem freeSubordLeft_zero_left (ν : Measure ℝ) (z : ℂ) : freeSubordLeft 0 ν z = z := by
  rw [(freeSubordWitness_of_not_prob fun ⟨h, _⟩ ↦ not_isProbabilityMeasure_zero h).1]; rfl

/-- For the zero measure on the right, `freeSubordLeft μ 0 z = z`. -/
@[simp, grind =]
theorem freeSubordLeft_zero_right (μ : Measure ℝ) (z : ℂ) : freeSubordLeft μ 0 z = z := by
  rw [(freeSubordWitness_of_not_prob fun ⟨_, h⟩ ↦ not_isProbabilityMeasure_zero h).1]; rfl

/-- For the zero measure on the left, `freeSubordRight 0 ν z = z`. -/
@[simp, grind =]
theorem freeSubordRight_zero_left (ν : Measure ℝ) (z : ℂ) : freeSubordRight 0 ν z = z := by
  rw [(freeSubordWitness_of_not_prob fun ⟨h, _⟩ ↦ not_isProbabilityMeasure_zero h).2.1]; rfl

/-- For the zero measure on the right, `freeSubordRight μ 0 z = z`. -/
@[simp, grind =]
theorem freeSubordRight_zero_right (μ : Measure ℝ) (z : ℂ) : freeSubordRight μ 0 z = z := by
  rw [(freeSubordWitness_of_not_prob fun ⟨_, h⟩ ↦ not_isProbabilityMeasure_zero h).2.1]; rfl

/-- For the zero measure on the left, `freeAddConv 0 ν = Measure.dirac 0`. -/
@[simp, grind =]
theorem freeAddConv_zero_left (ν : Measure ℝ) : freeAddConv 0 ν = Measure.dirac 0 :=
  (freeSubordWitness_of_not_prob fun ⟨h, _⟩ ↦ not_isProbabilityMeasure_zero h).2.2

/-- For the zero measure on the right, `freeAddConv μ 0 = Measure.dirac 0`. -/
@[simp, grind =]
theorem freeAddConv_zero_right (μ : Measure ℝ) : freeAddConv μ 0 = Measure.dirac 0 :=
  (freeSubordWitness_of_not_prob fun ⟨_, h⟩ ↦ not_isProbabilityMeasure_zero h).2.2

/-- The left subordination function `freeSubordLeft μ ν` is holomorphic on `ℂ⁺`. -/
theorem differentiableOn_freeSubordLeft (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    DifferentiableOn ℂ (freeSubordLeft μ ν) UpperHalfPlane.upperHalfPlaneSet :=
  (freeSubordWitness_spec μ ν).2.1

/-- The right subordination function `freeSubordRight μ ν` is holomorphic on `ℂ⁺`. -/
theorem differentiableOn_freeSubordRight (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    DifferentiableOn ℂ (freeSubordRight μ ν) UpperHalfPlane.upperHalfPlaneSet :=
  (freeSubordWitness_spec μ ν).2.2.1

/-- `Im z ≤ Im (ω₁(z))` on the upper half-plane. -/
theorem im_freeSubordLeft_ge {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ (freeSubordLeft μ ν z).im := ((freeSubordWitness_spec μ ν).2.2.2.1 z hz).1

/-- `Im z ≤ Im (ω₂(z))` on the upper half-plane. -/
theorem im_freeSubordRight_ge {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ (freeSubordRight μ ν z).im := ((freeSubordWitness_spec μ ν).2.2.2.1 z hz).2.1

/-- Subordination identity `F_{μ ⊞ ν}(z) = ω₁(z) + ω₂(z) - z` on `ℂ⁺`. -/
theorem recipCauchyTransform_freeAddConv_eq_add_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : ℂ} (hz : 0 < z.im) :
    recipCauchyTransform (freeAddConv μ ν) z =
      freeSubordLeft μ ν z + freeSubordRight μ ν z - z :=
  ((freeSubordWitness_spec μ ν).2.2.2.1 z hz).2.2.2.2

/-- Left subordination identity `F_{μ ⊞ ν}(z) = F_μ(ω₁(z))` on `ℂ⁺`. -/
theorem recipCauchyTransform_freeAddConv_eq_left (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : ℂ} (hz : 0 < z.im) :
    recipCauchyTransform (freeAddConv μ ν) z =
      recipCauchyTransform μ (freeSubordLeft μ ν z) := by
  rw [recipCauchyTransform_freeAddConv_eq_add_sub μ ν hz]
  exact ((freeSubordWitness_spec μ ν).2.2.2.1 z hz).2.2.1.symm

/-- Right subordination identity `F_{μ ⊞ ν}(z) = F_ν(ω₂(z))` on `ℂ⁺`. -/
theorem recipCauchyTransform_freeAddConv_eq_right (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : ℂ} (hz : 0 < z.im) :
    recipCauchyTransform (freeAddConv μ ν) z =
      recipCauchyTransform ν (freeSubordRight μ ν z) := by
  rw [recipCauchyTransform_freeAddConv_eq_add_sub μ ν hz]
  exact ((freeSubordWitness_spec μ ν).2.2.2.1 z hz).2.2.2.1.symm

/-- Vertical asymptotic `ω₁(i y) / (i y) → 1` as `y → +∞`. -/
theorem tendsto_freeSubordLeft_div_mul_I (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Tendsto (fun y : ℝ ↦ freeSubordLeft μ ν ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1) :=
  (freeSubordWitness_spec μ ν).2.2.2.2

/-- Vertical asymptotic `ω₂(i y) / (i y) → 1` as `y → +∞`. -/
theorem tendsto_freeSubordRight_div_mul_I (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Tendsto (fun y : ℝ ↦ freeSubordRight μ ν ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1) :=
  tendsto_subordRight_div_mul_I_of μ (fun _ hz ↦ im_freeSubordLeft_ge hz)
    (fun _ hz ↦ ((freeSubordWitness_spec μ ν).2.2.2.1 _ hz).2.2.1)
    (tendsto_freeSubordLeft_div_mul_I μ ν)

private lemma freeSubord_props (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ (freeSubordLeft μ ν z).im ∧ z.im ≤ (freeSubordRight μ ν z).im ∧
      recipCauchyTransform μ (freeSubordLeft μ ν z) =
        freeSubordLeft μ ν z + freeSubordRight μ ν z - z ∧
      recipCauchyTransform ν (freeSubordRight μ ν z) =
        freeSubordLeft μ ν z + freeSubordRight μ ν z - z :=
  let h := (freeSubordWitness_spec μ ν).2.2.2.1 z hz
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Left subordination with `Measure.dirac 0` on the right is the identity on `ℂ⁺`. -/
@[simp, grind =]
theorem freeSubordLeft_dirac_zero_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : 0 < z.im) :
    freeSubordLeft μ (Measure.dirac 0) z = z :=
  (eq_freeSubord_of_props μ (Measure.dirac 0) (ω₁' := id) (ω₂' := recipCauchyTransform μ)
    (differentiableOn_freeSubordLeft μ _) (fun _ hw ↦ freeSubord_props μ _ hw)
    (tendsto_freeSubordLeft_div_mul_I μ _) differentiableOn_id
    (fun _ hw ↦ ⟨le_rfl, im_recipCauchyTransform_ge hw, by simp, by simp⟩)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact (div_self (mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero)).symm))).1 hz

/-- Right subordination with `Measure.dirac 0` on the left is the identity on `ℂ⁺`. -/
@[simp, grind =]
theorem freeSubordRight_dirac_zero_left (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {z : ℂ} (hz : 0 < z.im) :
    freeSubordRight (Measure.dirac 0) ν z = z :=
  (eq_freeSubord_of_props (Measure.dirac 0) ν (ω₁' := recipCauchyTransform ν) (ω₂' := id)
    (differentiableOn_freeSubordLeft _ ν) (fun _ hw ↦ freeSubord_props _ ν hw)
    (tendsto_freeSubordLeft_div_mul_I _ ν)
    (differentiableOn_recipCauchyTransform (IsProbabilityMeasure.ne_zero ν))
    (fun _ hw ↦ ⟨im_recipCauchyTransform_ge hw, le_rfl, by simp, by simp⟩)
    (tendsto_recipCauchyTransform_div_mul_I (μ := ν))).2 hz

private lemma exists_subord_close_cone (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ w ∈ uhpTruncCone (2 * α + 1) β,
      ‖freeSubordLeft μ ν w - w‖ ≤ w.im / 16 ∧
      ‖freeSubordRight μ ν w - w‖ ≤ w.im / 16 := by
  have htm : IsTightMeasureSet (Set.range fun _ : ℕ ↦ μ) := by
    simpa [Set.range_const] using (isTightMeasureSet_singleton (μ := μ))
  have htn : IsTightMeasureSet (Set.range fun _ : ℕ ↦ ν) := by
    simpa [Set.range_const] using (isTightMeasureSet_singleton (μ := ν))
  obtain ⟨β₁, hβ₁, _, _, hb₁, _⟩ := exists_subord_cone_contraction
    (fun _ ↦ μ) (fun _ ↦ ν) μ ν htm htn (fun _ _ ↦ tendsto_const_nhds)
    (fun _ _ ↦ tendsto_const_nhds) (fun _ ↦ freeSubordLeft μ ν) (fun _ ↦ freeSubordRight μ ν)
    (fun _ ↦ differentiableOn_freeSubordLeft μ ν) (fun _ _ hz ↦ freeSubord_props μ ν hz)
    (fun _ ↦ tendsto_freeSubordLeft_div_mul_I μ ν) (α := 2 * α + 1) (by positivity)
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num)
  obtain ⟨β₂, hβ₂, _, _, hb₂, _⟩ := exists_subord_cone_contraction
    (fun _ ↦ ν) (fun _ ↦ μ) ν μ htn htm (fun _ _ ↦ tendsto_const_nhds)
    (fun _ _ ↦ tendsto_const_nhds) (fun _ ↦ freeSubordRight μ ν) (fun _ ↦ freeSubordLeft μ ν)
    (fun _ ↦ differentiableOn_freeSubordRight μ ν)
    (fun _ _ hz ↦ let h := freeSubord_props μ ν hz
      ⟨h.2.1, h.1, h.2.2.2.trans (by ring), h.2.2.1.trans (by ring)⟩)
    (fun _ ↦ tendsto_freeSubordRight_div_mul_I μ ν) (α := 2 * α + 1) (by positivity)
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num)
  refine ⟨max β₁ β₂, lt_max_of_lt_left hβ₁, fun w hw ↦ ⟨?_, ?_⟩⟩
  · simpa [dist_eq_norm, div_eq_inv_mul] using Metric.mem_closedBall.mp
      (hb₁ 0 w (uhpTruncCone_mono le_rfl (le_max_left _ _) (lt_max_of_lt_left hβ₁).le hw))
  · simpa [dist_eq_norm, div_eq_inv_mul] using Metric.mem_closedBall.mp
      (hb₂ 0 w (uhpTruncCone_mono le_rfl (le_max_right _ _) (lt_max_of_lt_left hβ₁).le hw))

/-- **Voiculescu's linearization theorem:** `φ_{μ ⊞ ν}(z) = φ_μ(z) + φ_ν(z)` on truncated Stolz
cones. -/
theorem voiculescuTransform_freeAddConv (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform (freeAddConv μ ν) z =
        voiculescuTransform μ z + voiculescuTransform ν z := by
  let τ := freeAddConv μ ν
  obtain ⟨β₁, hβ₁, hKτ, _, hspecτ⟩ :=
    exists_cone_recipCauchyInv_setup τ hα (by positivity : 0 < 1 / (8 * (α + 2)))
  obtain ⟨β₂, _, _, _, hspecμ⟩ := exists_cone_recipCauchyInv_setup μ hα one_pos
  obtain ⟨β₃, _, _, _, hspecν⟩ := exists_cone_recipCauchyInv_setup ν hα one_pos
  obtain ⟨β₄, hβ₄, hclose⟩ := exists_subord_close_cone μ ν hα
  let β := max (max β₁ (max β₂ β₃)) (2 * β₄)
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  have hz1 := uhpTruncCone_mono le_rfl (le_trans (le_max_left _ _) (le_max_left _ _)) hβ.le hz
  have hz2 := uhpTruncCone_mono le_rfl
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβ.le hz
  have hz3 := uhpTruncCone_mono le_rfl
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβ.le hz
  obtain ⟨_, hw_ball, hw_big, hw_eq⟩ := hspecτ z hz1
  let w := recipCauchyInv τ z
  have him : 0 < z.im := hβ.trans (mem_uhpTruncCone_iff.mp hz).1
  have hwz_le : ‖w - z‖ ≤ z.im / 8 := by
    have h1 : w - z = selfEnergy τ w := by
      rw [recipCauchyTransform_eq_sub_selfEnergy] at hw_eq; linear_combination hw_eq
    have hα2 : α + 2 ≠ 0 := by linarith
    simpa [h1, div_eq_inv_mul] using norm_selfEnergy_le_of_div_le hα hβ₁.le (by norm_num) hz1
      hw_ball (lt_trans (half_pos hβ₁) (mem_uhpTruncCone_iff.mp hw_big).1)
      ((hKτ w hw_big).trans_eq (by field_simp))
  have hwim : 7 / 8 * z.im ≤ w.im ∧ w.im ≤ 2 * z.im := by
    have := abs_le.mp ((Complex.abs_im_le_norm (w - z)).trans hwz_le)
    rw [Complex.sub_im] at this; exact ⟨by linarith, by linarith⟩
  have hw4 : w ∈ uhpTruncCone (2 * α + 1) β₄ := mem_uhpTruncCone_iff.mpr
    ⟨by linarith [le_max_right (max β₁ (max β₂ β₃)) (2 * β₄),
        (mem_uhpTruncCone_iff.mp hz).1, hwim.1], (mem_uhpTruncCone_iff.mp hw_big).2⟩
  have ⟨hw1, hw2⟩ := hclose w hw4
  have hball : ∀ u : ℂ, ‖u - w‖ ≤ w.im / 16 → u ∈ Metric.closedBall z (z.im / 4) := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub u w z, hwim.2]
  have hw_im : 0 < w.im := hβ₄.trans (mem_uhpTruncCone_iff.mp hw4).1
  have hinv1 := (recipCauchyInv_eq_of_mem_closedBall him (hspecμ z hz2).1 (hball _ hw1)
    (by rw [← recipCauchyTransform_freeAddConv_eq_left μ ν hw_im]; exact hw_eq)).symm
  have hinv2 := (recipCauchyInv_eq_of_mem_closedBall him (hspecν z hz3).1 (hball _ hw2)
    (by rw [← recipCauchyTransform_freeAddConv_eq_right μ ν hw_im]; exact hw_eq)).symm
  have hadd := recipCauchyTransform_freeAddConv_eq_add_sub μ ν hw_im
  rw [hw_eq] at hadd
  rw [voiculescuTransform_def, voiculescuTransform_def, voiculescuTransform_def, ← hinv1, ← hinv2]
  change w - z = (freeSubordLeft μ ν w - z) + (freeSubordRight μ ν w - z)
  linear_combination hadd

/-- Uniqueness of `freeAddConv μ ν` via Voiculescu transform additivity along `{i y | β < y}`. -/
theorem eq_freeAddConv_of_voiculescuTransform_eq {μ ν τ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] {β : ℝ}
    (h : ∀ y : ℝ, β < y → voiculescuTransform τ ((y : ℂ) * I) =
      voiculescuTransform μ ((y : ℂ) * I) + voiculescuTransform ν ((y : ℂ) * I)) :
    τ = freeAddConv μ ν := by
  obtain ⟨β₀, _, hlin⟩ := voiculescuTransform_freeAddConv μ ν one_pos
  refine Measure.ext_of_voiculescuTransform_imag (β := max β (max β₀ 0)) fun y hy ↦ ?_
  rw [h y (lt_of_le_of_lt (le_max_left _ _) hy),
    hlin _ (mul_I_mem_uhpTruncCone one_pos
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hy)
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hy))]

/-- `Measure.dirac 0` is a left identity for free additive convolution. -/
@[grind =]
theorem freeAddConv_dirac_zero_left (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    freeAddConv (Measure.dirac 0) ν = ν := by
  refine (eq_freeAddConv_of_voiculescuTransform_eq (β := 0) fun y hy ↦ ?_).symm
  rw [voiculescuTransform_dirac 0 (by simp [hy]) (by simp [hy.le]), Complex.ofReal_zero, zero_add]

/-- `Measure.dirac 0` is a right identity for free additive convolution. -/
@[grind =]
theorem freeAddConv_dirac_zero_right (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    freeAddConv μ (Measure.dirac 0) = μ := by
  refine (eq_freeAddConv_of_voiculescuTransform_eq (β := 0) fun y hy ↦ ?_).symm
  rw [voiculescuTransform_dirac 0 (by simp [hy]) (by simp [hy.le]), Complex.ofReal_zero, add_zero]

end ProbabilityTheory
