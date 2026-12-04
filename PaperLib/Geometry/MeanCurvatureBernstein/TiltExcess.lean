module

public import PaperLib.Geometry.MeanCurvatureBernstein.MinimalGraphCalibration
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace

/-!
# Tilt-Excess, Height Bound, and Caccioppoli Inequality for Perimeter Minimizers

This module develops the De Giorgi tilt-excess machinery for global perimeter minimizers
in `ℝ^{n+1}` (`n ≥ 1`):

1. **Smooth radial cutoff primitive (`smoothStepDown`)**: a `C^∞` antitone transition from `1`
   to `0` on `[a, b]` with explicit derivative bound `O((b - a)⁻¹)`.
2. **Dilation equivariance of the reduced boundary and outer normal**:
   `mem_reducedBoundary_preimage_smul` and `outerNormal_preimage_smul` for positive dilations.
3. **Tilt-excess (`tiltExcess`)**: definition, nonnegativity, a.e. invariance, ball monotonicity,
   translation / isometry / complement / scaling equivariance, and vanishing along sequences
   converging in `L¹_loc` to a half-space (`tendsto_tiltExcess_zero_of_tendsto_halfSpace`).
-/

public section

open Filter MeasureTheory Metric Module Set Topology TopologicalSpace TestFunction
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Distributions symmDiff
open scoped Convolution Pointwise

namespace TauCeti

section SmoothStepDown

private noncomputable def unitBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private lemma continuous_unitBump1D : Continuous (unitBump1D.normed (volume : Measure ℝ)) :=
  (unitBump1D.contDiff_normed (n := (⊤ : ℕ∞))).continuous

/-- Explicit upper bound constant for `|deriv (smoothStepDown a b)| * (b - a)`. -/
noncomputable def smoothStepDownBound : ℝ :=
  max ((unitBump1D.hasCompactSupport_normed
    (μ := (volume : Measure ℝ))).exists_bound_of_continuous continuous_unitBump1D |>.choose) 1

theorem smoothStepDownBound_pos : 0 < smoothStepDownBound :=
  lt_of_lt_of_le one_pos (le_max_right _ _)

private lemma unitBump1D_le_bound (t : ℝ) :
    unitBump1D.normed (volume : Measure ℝ) t ≤ smoothStepDownBound := by
  have h := (unitBump1D.hasCompactSupport_normed
    (μ := (volume : Measure ℝ))).exists_bound_of_continuous continuous_unitBump1D |>.choose_spec t
  rw [Real.norm_eq_abs, abs_of_nonneg (unitBump1D.nonneg_normed t)] at h
  exact h.trans (le_max_left _ _)

/-- Smooth nonnegative kernel supported in `(a, b)` with unit integral (for `a < b`). -/
noncomputable def smoothBumpIoo (a b t : ℝ) : ℝ :=
  (b - a)⁻¹ * unitBump1D.normed (volume : Measure ℝ) ((b - a)⁻¹ * (t - (a + b) / 2))

theorem contDiff_smoothBumpIoo (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothBumpIoo a b) := by
  unfold smoothBumpIoo
  exact contDiff_const.mul ((unitBump1D.contDiff_normed (n := (⊤ : ℕ∞))).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem smoothBumpIoo_nonneg {a b : ℝ} (hab : a < b) (t : ℝ) : 0 ≤ smoothBumpIoo a b t :=
  mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab.le)) (unitBump1D.nonneg_normed _)

theorem smoothBumpIoo_eq_zero_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    smoothBumpIoo a b t = 0 := by
  unfold smoothBumpIoo
  have hL : 0 < b - a := sub_pos.mpr hab
  have hnot : (b - a)⁻¹ * (t - (a + b) / 2) ∉
      tsupport (unitBump1D.normed (volume : Measure ℝ)) := by
    rw [unitBump1D.tsupport_normed_eq, mem_closedBall_zero_iff, Real.norm_eq_abs]
    have h1 : (b - a)⁻¹ * ((a + b) / 2 - t) ≥ 1 / 2 := by
      rw [ge_iff_le, le_inv_mul_iff₀ hL]; linarith
    have h2 : |(b - a)⁻¹ * (t - (a + b) / 2)| = (b - a)⁻¹ * ((a + b) / 2 - t) := by
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hL.le) (by linarith))]
      ring
    rw [h2]; change ¬(_ ≤ (1 / 4 : ℝ)); linarith
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

theorem smoothBumpIoo_eq_zero_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    smoothBumpIoo a b t = 0 := by
  unfold smoothBumpIoo
  have hL : 0 < b - a := sub_pos.mpr hab
  have hnot : (b - a)⁻¹ * (t - (a + b) / 2) ∉
      tsupport (unitBump1D.normed (volume : Measure ℝ)) := by
    rw [unitBump1D.tsupport_normed_eq, mem_closedBall_zero_iff, Real.norm_eq_abs]
    have h1 : (b - a)⁻¹ * (t - (a + b) / 2) ≥ 1 / 2 := by
      rw [ge_iff_le, le_inv_mul_iff₀ hL]; linarith
    rw [abs_of_nonneg (by linarith)]; change ¬(_ ≤ (1 / 4 : ℝ)); linarith
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

theorem tsupport_smoothBumpIoo_subset {a b : ℝ} (hab : a < b) :
    tsupport (smoothBumpIoo a b) ⊆ Ioo a b := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hcl : tsupport (smoothBumpIoo a b) ⊆ Icc (a + (b - a) / 4) (b - (b - a) / 4) := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    have hne : unitBump1D.normed (volume : Measure ℝ) ((b - a)⁻¹ * (t - (a + b) / 2)) ≠ 0 := by
      intro h0; exact ht (by simp [smoothBumpIoo, h0])
    have hmem : (b - a)⁻¹ * (t - (a + b) / 2) ∈
        tsupport (unitBump1D.normed (volume : Measure ℝ)) := subset_closure hne
    rw [unitBump1D.tsupport_normed_eq, mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
    change |(b - a)⁻¹ * (t - (a + b) / 2)| ≤ 1 / 4 at hmem
    rw [abs_mul, abs_of_pos (inv_pos.mpr hL), inv_mul_le_iff₀ hL, abs_le] at hmem
    constructor <;> linarith
  exact hcl.trans (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)

theorem integral_smoothBumpIoo {a b : ℝ} (hab : a < b) :
    ∫ t, smoothBumpIoo a b t = 1 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  unfold smoothBumpIoo
  have h1 : (∫ t, unitBump1D.normed (volume : Measure ℝ) ((b - a)⁻¹ * (t - (a + b) / 2))) =
      (b - a) * ∫ s, unitBump1D.normed (volume : Measure ℝ) s := by
    have hsub := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u ↦ unitBump1D.normed (volume : Measure ℝ) ((b - a)⁻¹ * u)) (-((a + b) / 2))
    simp only [← sub_eq_add_neg] at hsub
    rw [hsub, Measure.integral_comp_mul_left
      (g := fun s ↦ unitBump1D.normed (volume : Measure ℝ) s),
      inv_inv, abs_of_pos hL, smul_eq_mul]
  rw [integral_const_mul, h1, unitBump1D.integral_normed, mul_one, inv_mul_cancel₀ hL.ne']

theorem intervalIntegral_smoothBumpIoo {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, smoothBumpIoo a b t = 1 := by
  rw [intervalIntegral.integral_of_le hab.le]
  have hsub : tsupport (smoothBumpIoo a b) ⊆ Ioc a b :=
    (tsupport_smoothBumpIoo_subset hab).trans Ioo_subset_Ioc_self
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hsub h))),
    integral_smoothBumpIoo hab]

/-- Smooth antitone step function equal to `1` on `(-∞, a]` and `0` on `[b, ∞)` for `a < b`. -/
noncomputable def smoothStepDown (a b u : ℝ) : ℝ :=
  1 - ∫ t in a..u, smoothBumpIoo a b t

theorem hasDerivAt_smoothStepDown (a b u : ℝ) :
    HasDerivAt (smoothStepDown a b) (-smoothBumpIoo a b u) u := by
  have hcont : Continuous (smoothBumpIoo a b) := (contDiff_smoothBumpIoo a b).continuous
  have h1 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a u)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt
  have h2 : HasDerivAt (fun x ↦ 1 - ∫ t in a..x, smoothBumpIoo a b t)
      (0 - smoothBumpIoo a b u) u := (hasDerivAt_const u (1 : ℝ)).sub h1
  change HasDerivAt (fun x ↦ 1 - ∫ t in a..x, smoothBumpIoo a b t) (-smoothBumpIoo a b u) u
  simpa only [zero_sub] using h2

theorem contDiff_smoothStepDown (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothStepDown a b) := by
  rw [show (⊤ : ℕ∞) = (∞ : ℕ∞ω) from rfl, contDiff_infty_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_smoothStepDown a b u).differentiableAt, ?_⟩
  have hderiv : deriv (smoothStepDown a b) = fun u ↦ -smoothBumpIoo a b u :=
    funext fun u ↦ (hasDerivAt_smoothStepDown a b u).deriv
  rw [hderiv]
  exact (contDiff_smoothBumpIoo a b).neg

theorem smoothStepDown_eq_one {a b u : ℝ} (hab : a < b) (hu : u ≤ a) :
    smoothStepDown a b u = 1 := by
  unfold smoothStepDown
  have h0 : ∫ t in a..u, smoothBumpIoo a b t = 0 := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hu,
      setIntegral_eq_zero_of_forall_eq_zero (μ := (volume : Measure ℝ))
        (fun t (ht : t ∈ Ioc u a) ↦ smoothBumpIoo_eq_zero_of_le hab ht.2),
      neg_zero]
  rw [h0, sub_zero]

theorem smoothStepDown_eq_zero {a b u : ℝ} (hab : a < b) (hu : b ≤ u) :
    smoothStepDown a b u = 0 := by
  unfold smoothStepDown
  have hcont : Continuous (smoothBumpIoo a b) := (contDiff_smoothBumpIoo a b).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) a b) (hcont.intervalIntegrable (μ := volume) b u)
  have htail : ∫ t in b..u, smoothBumpIoo a b t = 0 := by
    rw [intervalIntegral.integral_of_le hu]
    exact setIntegral_eq_zero_of_forall_eq_zero (μ := (volume : Measure ℝ))
      (fun t (ht : t ∈ Ioc b u) ↦ smoothBumpIoo_eq_zero_of_ge hab ht.1.le)
  rw [← hsplit, intervalIntegral_smoothBumpIoo hab, htail, add_zero, sub_self]

theorem smoothStepDown_nonneg {a b : ℝ} (hab : a < b) (u : ℝ) : 0 ≤ smoothStepDown a b u := by
  rcases le_or_gt u a with hu | hu
  · rw [smoothStepDown_eq_one hab hu]; exact zero_le_one
  · rcases le_or_gt b u with hu' | hu'
    · rw [smoothStepDown_eq_zero hab hu']
    · unfold smoothStepDown
      rw [sub_nonneg, ← intervalIntegral_smoothBumpIoo hab,
        intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_of_le hab.le]
      have hcont : Continuous (smoothBumpIoo a b) := (contDiff_smoothBumpIoo a b).continuous
      exact setIntegral_mono_set (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun t ↦ smoothBumpIoo_nonneg hab t)
        (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans hu'.le⟩)

theorem smoothStepDown_le_one {a b : ℝ} (hab : a < b) (u : ℝ) : smoothStepDown a b u ≤ 1 := by
  rcases le_or_gt u a with hu | hu
  · rw [smoothStepDown_eq_one hab hu]
  · unfold smoothStepDown
    have hnn : 0 ≤ ∫ t in a..u, smoothBumpIoo a b t :=
      intervalIntegral.integral_nonneg hu.le (fun t _ ↦ smoothBumpIoo_nonneg hab t)
    linarith

theorem deriv_smoothStepDown_nonpos {a b : ℝ} (hab : a < b) (u : ℝ) :
    deriv (smoothStepDown a b) u ≤ 0 := by
  rw [(hasDerivAt_smoothStepDown a b u).deriv]
  linarith [smoothBumpIoo_nonneg hab u]

theorem abs_deriv_smoothStepDown_le {a b : ℝ} (hab : a < b) (u : ℝ) :
    |deriv (smoothStepDown a b) u| ≤ (b - a)⁻¹ * smoothStepDownBound := by
  rw [(hasDerivAt_smoothStepDown a b u).deriv, abs_neg,
    abs_of_nonneg (smoothBumpIoo_nonneg hab u)]
  exact mul_le_mul_of_nonneg_left (unitBump1D_le_bound _)
    (inv_nonneg.mpr (sub_nonneg.mpr hab.le))

theorem tsupport_smoothStepDown_norm_sq_subset {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    tsupport (fun x : E ↦ smoothStepDown (a ^ 2) (b ^ 2) (‖x‖ ^ 2)) ⊆ ball 0 b := by
  have hab2 : a ^ 2 < b ^ 2 := by nlinarith
  have hcl : tsupport (fun x : E ↦ smoothStepDown (a ^ 2) (b ^ 2) (‖x‖ ^ 2)) ⊆
      closedBall 0 (Real.sqrt (b ^ 2 - (b ^ 2 - a ^ 2) / 4)) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    push Not at hgt
    have hsq : b ^ 2 - (b ^ 2 - a ^ 2) / 4 < ‖x‖ ^ 2 := by
      have hnn : 0 ≤ b ^ 2 - (b ^ 2 - a ^ 2) / 4 := by nlinarith
      calc b ^ 2 - (b ^ 2 - a ^ 2) / 4 = Real.sqrt (b ^ 2 - (b ^ 2 - a ^ 2) / 4) ^ 2 :=
            (Real.sq_sqrt hnn).symm
        _ < ‖x‖ ^ 2 := by nlinarith [Real.sqrt_nonneg (b ^ 2 - (b ^ 2 - a ^ 2) / 4)]
    have h0 : smoothStepDown (a ^ 2) (b ^ 2) (‖x‖ ^ 2) = 0 := by
      unfold smoothStepDown
      have hle : a ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
      rw [intervalIntegral.integral_of_le hle, ← intervalIntegral_smoothBumpIoo hab2,
        intervalIntegral.integral_of_le hab2.le]
      have heq : ∫ t in Ioc (a ^ 2) (‖x‖ ^ 2), smoothBumpIoo (a ^ 2) (b ^ 2) t =
          ∫ t in Ioc (a ^ 2) (b ^ 2), smoothBumpIoo (a ^ 2) (b ^ 2) t := by
        have hsub : tsupport (smoothBumpIoo (a ^ 2) (b ^ 2)) ⊆
            Icc (a ^ 2 + (b ^ 2 - a ^ 2) / 4) (b ^ 2 - (b ^ 2 - a ^ 2) / 4) := by
          refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
          have hne : unitBump1D.normed (volume : Measure ℝ)
              ((b ^ 2 - a ^ 2)⁻¹ * (t - (a ^ 2 + b ^ 2) / 2)) ≠ 0 := by
            intro h; exact ht (by simp [smoothBumpIoo, h])
          have hmem : (b ^ 2 - a ^ 2)⁻¹ * (t - (a ^ 2 + b ^ 2) / 2) ∈
              tsupport (unitBump1D.normed (volume : Measure ℝ)) := subset_closure hne
          rw [unitBump1D.tsupport_normed_eq, mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
          change |(b ^ 2 - a ^ 2)⁻¹ * (t - (a ^ 2 + b ^ 2) / 2)| ≤ 1 / 4 at hmem
          have hL : 0 < b ^ 2 - a ^ 2 := sub_pos.mpr hab2
          rw [abs_mul, abs_of_pos (inv_pos.mpr hL), inv_mul_le_iff₀ hL, abs_le] at hmem
          constructor <;> linarith
        have h1 : ∫ t in Ioc (a ^ 2) (‖x‖ ^ 2), smoothBumpIoo (a ^ 2) (b ^ 2) t =
            ∫ t, smoothBumpIoo (a ^ 2) (b ^ 2) t :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
            image_eq_zero_of_notMem_tsupport fun hmem ↦ ht ⟨by linarith [(hsub hmem).1],
              by linarith [(hsub hmem).2]⟩
        have h2 : ∫ t in Ioc (a ^ 2) (b ^ 2), smoothBumpIoo (a ^ 2) (b ^ 2) t =
            ∫ t, smoothBumpIoo (a ^ 2) (b ^ 2) t :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
            image_eq_zero_of_notMem_tsupport fun hmem ↦ ht ⟨by linarith [(hsub hmem).1],
              by linarith [(hsub hmem).2]⟩
        rw [h1, h2]
      rw [heq, sub_self]
    exact hx h0
  refine hcl.trans fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_ball_zero_iff]
  have hlt : Real.sqrt (b ^ 2 - (b ^ 2 - a ^ 2) / 4) < b := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  exact hx.trans_lt hlt

end SmoothStepDown

section DilationEquivariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def smulTopHomeo {r : ℝ} (hr : 0 < r) :
    (⊤ : Opens E) ≃ₜ (⊤ : Opens E) where
  toFun x := ⟨r • (x : E), trivial⟩
  invFun y := ⟨r⁻¹ • (y : E), trivial⟩
  left_inv x := Subtype.ext (inv_smul_smul₀ hr.ne' (x : E))
  right_inv y := Subtype.ext (smul_inv_smul₀ hr.ne' (y : E))
  continuous_toFun := (continuous_const.smul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.smul continuous_subtype_val).subtype_mk _

private noncomputable def smulHomeo {r : ℝ} (hr : r ≠ 0) : E ≃ₜ E where
  toFun z := r • z
  invFun z := r⁻¹ • z
  left_inv z := inv_smul_smul₀ hr z
  right_inv z := smul_inv_smul₀ hr z
  continuous_toFun := continuous_const_smul r
  continuous_invFun := continuous_const_smul r⁻¹

private lemma locallyIntegrable_comp_smul {r : ℝ} (hr : r ≠ 0) {u : E → ℝ}
    (hu : LocallyIntegrable u volume) : LocallyIntegrable (fun x ↦ u (r • x)) volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  have h1 : IntegrableOn u ((r • ·) '' K) volume :=
    hu.integrableOn_isCompact (hK.image (by fun_prop))
  have hpre : (r • · : E → E) ⁻¹' ((r • ·) '' K) = K :=
    preimage_image_eq K (smul_right_injective E hr)
  have hmap : Measure.map (r • · : E → E) volume =
      ENNReal.ofReal (|r| ^ finrank ℝ E)⁻¹ • (volume : Measure E) := by
    ext A hA
    rw [Measure.map_apply (continuous_const_smul r).measurable hA, smul_apply, smul_eq_mul,
      Measure.addHaar_preimage_smul volume hr, abs_inv, abs_pow]
  have h2 := (integrableOn_map_equiv (f := u) (s := (r • ·) '' K) (μ := (volume : Measure E))
    (smulHomeo (E := E) hr).toMeasurableEquiv).mp ?_
  · change IntegrableOn (fun x ↦ u (r • x)) ((r • ·) ⁻¹' ((r • ·) '' K)) volume at h2
    rw [hpre] at h2
    exact h2
  · change IntegrableOn u ((r • ·) '' K) (Measure.map (r • · : E → E) volume)
    rw [hmap, IntegrableOn, Measure.restrict_smul]
    exact h1.smul_measure ENNReal.ofReal_ne_top

private lemma locallyIntegrableOn_comp_smul_top_iff {r : ℝ} (hr : 0 < r) (u : E → ℝ) :
    LocallyIntegrableOn (fun x ↦ u (r • x)) (⊤ : Opens E) volume ↔
      LocallyIntegrableOn u (⊤ : Opens E) volume := by
  simp only [Opens.coe_top, locallyIntegrableOn_univ]
  constructor
  · intro h
    simpa only [smul_inv_smul₀ hr.ne'] using locallyIntegrable_comp_smul (inv_pos.mpr hr).ne' h
  · intro h
    exact locallyIntegrable_comp_smul hr.ne' h

private lemma variationMeasure_comp_smul_top {r : ℝ} (hr : 0 < r) (u : E → ℝ) :
    variationMeasure (volume : Measure E) (⊤ : Opens E) (fun x ↦ u (r • x)) =
      ENNReal.ofReal (r / r ^ finrank ℝ E) •
        Measure.map (smulTopHomeo hr).symm
          (variationMeasure (volume : Measure E) (⊤ : Opens E) u) := by
  let hhomeo := smulTopHomeo (E := E) hr
  have hc_pos : 0 < r / r ^ finrank ℝ E := by positivity
  have hc_ne0 : ENNReal.ofReal (r / r ^ finrank ℝ E) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_top : ENNReal.ofReal (r / r ^ finrank ℝ E) ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hfin_iff : (∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧
          totalVariationOn volume U (fun x ↦ u (r • x)) ≠ (∞ : ℝ≥0∞)) ↔
      (∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U u ≠ (∞ : ℝ≥0∞)) := by
    constructor
    · intro h K hK _
      obtain ⟨U, hKU, hU⟩ := h ((r⁻¹ • ·) '' K) (hK.image (by fun_prop)) (subset_univ _)
      let U' : Opens E := Opens.comap ⟨(r⁻¹ • ·), by fun_prop⟩ U
      refine ⟨U', fun y hy ↦ Opens.mem_comap.mpr (hKU (mem_image_of_mem _ hy)), ?_⟩
      have htv := totalVariationOn_comp_smul (μ := volume) (r := r) (V := U) (Ω := U') (u := u)
        (fun x hx ↦ Opens.mem_comap.mpr (by simpa [inv_smul_smul₀ hr.ne'] using hx))
        (fun y hy ↦ Opens.mem_comap.mp hy)
      rw [abs_of_pos hr] at htv
      intro htop
      rw [htop, ENNReal.mul_top hc_ne0] at htv
      exact hU htv
    · intro h K hK _
      obtain ⟨U, hKU, hU⟩ := h ((r • ·) '' K) (hK.image (by fun_prop)) (subset_univ _)
      let U' : Opens E := Opens.comap ⟨(r • ·), by fun_prop⟩ U
      refine ⟨U', fun x hx ↦ Opens.mem_comap.mpr (hKU (mem_image_of_mem _ hx)), ?_⟩
      rw [totalVariationOn_comap_smul, abs_of_pos hr]
      exact ENNReal.mul_ne_top hc_top hU
  have hiff := and_congr (locallyIntegrableOn_comp_smul_top_iff hr u) hfin_iff
  by_cases hp : LocallyIntegrableOn u (⊤ : Opens E) volume ∧
      ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U u ≠ (∞ : ℝ≥0∞)
  · have hp' := hiff.mpr hp
    have := (⊤ : Opens E).isOpen.locallyCompactSpace
    have := Measure.OuterRegular.map hhomeo.symm (variationMeasure (volume : Measure E) ⊤ u)
    have := Measure.OuterRegular.smul
      (Measure.map hhomeo.symm (variationMeasure (volume : Measure E) ⊤ u)) hc_top
    refine (eq_variationMeasure hp'.1 hp'.2 fun U _ ↦ ?_).symm
    let U' : Opens E := Opens.comap ⟨(r⁻¹ • ·), by fun_prop⟩ U
    have hpre : hhomeo.symm ⁻¹' (((↑) : (⊤ : Opens E) → E) ⁻¹' (U : Set E)) =
        ((↑) : (⊤ : Opens E) → E) ⁻¹' (U' : Set E) := by
      ext y; rfl
    rw [smul_apply, Measure.map_apply hhomeo.symm.continuous.measurable
      (U.isOpen.preimage continuous_subtype_val).measurableSet, hpre,
      variationMeasure_preimage_coe hp.1 hp.2 (fun _ _ ↦ trivial),
      smul_eq_mul, totalVariationOn_comp_smul (r := r) (V := U) (Ω := U')
        (fun x hx ↦ Opens.mem_comap.mpr (by simpa [inv_smul_smul₀ hr.ne'] using hx))
        (fun y hy ↦ Opens.mem_comap.mp hy),
      abs_of_pos hr]
  · rw [variationMeasure_eq_zero_of_not (mt hiff.mp hp), variationMeasure_eq_zero_of_not hp,
      Measure.map_zero, smul_zero]

private lemma polarDensity_comp_smul_top_ae {r : ℝ} (hr : 0 < r) (u : E → ℝ) :
    polarDensity (volume : Measure E) (⊤ : Opens E) (fun x ↦ u (r • x)) =ᵐ[
      variationMeasure (volume : Measure E) (⊤ : Opens E) (fun x ↦ u (r • x))]
      fun x ↦ polarDensity (volume : Measure E) (⊤ : Opens E) u (smulTopHomeo hr x) := by
  let hhomeo := smulTopHomeo (E := E) hr
  have hlam := variationMeasure_comp_smul_top hr u
  have hc_pos : 0 < r / r ^ finrank ℝ E := by positivity
  by_cases hp : LocallyIntegrableOn u (⊤ : Opens E) volume ∧
      ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U u ≠ (∞ : ℝ≥0∞)
  · have hp' : LocallyIntegrableOn (fun x ↦ u (r • x)) (⊤ : Opens E) volume ∧
        ∀ K, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
          ∃ U : Opens E, K ⊆ (U : Set E) ∧
            totalVariationOn volume U (fun x ↦ u (r • x)) ≠ (∞ : ℝ≥0∞) := by
      refine ⟨(locallyIntegrableOn_comp_smul_top_iff hr u).mpr hp.1, fun K hK _ ↦ ?_⟩
      obtain ⟨U, hKU, hU⟩ := hp.2 ((r • ·) '' K) (hK.image (by fun_prop)) (subset_univ _)
      refine ⟨Opens.comap ⟨(r • ·), by fun_prop⟩ U,
        fun x hx ↦ Opens.mem_comap.mpr (hKU (mem_image_of_mem _ hx)), ?_⟩
      rw [totalVariationOn_comap_smul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU
    have := (⊤ : Opens E).isOpen.locallyCompactSpace
    have hσ_loc : LocallyIntegrable (fun x : (⊤ : Opens E) ↦
        polarDensity volume (⊤ : Opens E) u (hhomeo x))
        (variationMeasure volume (⊤ : Opens E) (fun x ↦ u (r • x))) := by
      refine locallyIntegrable_iff.mpr fun K hK ↦ Measure.integrableOn_of_bounded
        hK.measure_lt_top.ne
        (measurable_polarDensity.comp hhomeo.continuous.measurable).aestronglyMeasurable
        (M := 1) ?_
      have hae1 : ∀ᵐ x : (⊤ : Opens E) ∂variationMeasure volume (⊤ : Opens E)
          (fun x ↦ u (r • x)), ‖polarDensity volume (⊤ : Opens E) u (hhomeo x)‖ = 1 := by
        rw [hlam]
        refine Measure.ae_smul_measure ?_ _
        refine (ae_map_iff hhomeo.symm.continuous.aemeasurable
          (measurableSet_eq_fun
            (measurable_polarDensity.comp hhomeo.continuous.measurable).norm
            measurable_const)).mpr ?_
        filter_upwards [ae_norm_polarDensity_eq_one hp.1 hp.2] with y hy
        simpa [hhomeo.apply_symm_apply y] using hy
      exact (ae_restrict_of_ae hae1).mono fun _ hx ↦ hx.le
    refine (ae_eq_polarDensity hp'.1 hp'.2 hσ_loc fun φ ↦ ?_).symm
    let ψ : 𝓓((⊤ : Opens E), E) := dilateTestFunction hr.ne' (mapsTo_univ _ _) φ
    have hpair : (∫ x, divergenceCLM φ x * u (r • x)) =
        (r / r ^ finrank ℝ E) * ∫ y, divergenceCLM ψ y * u y := by
      have h1 : (∫ y, divergenceCLM ψ y * u y) =
          (r ^ finrank ℝ E / r) * ∫ x, divergenceCLM φ x * u (r • x) := by
        calc (∫ y, divergenceCLM ψ y * u y)
            = r⁻¹ * ∫ y, divergenceCLM φ (r⁻¹ • y) * u y := by
              simp only [ψ, divergenceCLM_dilateTestFunction, IsSMulApply.smul_apply,
                dilateTestFunction_apply, smul_eq_mul, mul_assoc, integral_const_mul]
          _ = r⁻¹ * (r ^ finrank ℝ E * ∫ x, divergenceCLM φ x * u (r • x)) := by
              congr 1
              simpa only [smul_inv_smul₀ hr.ne', smul_eq_mul] using
                (volume : Measure E).integral_comp_inv_smul_of_nonneg
                  (fun x ↦ divergenceCLM φ x * u (r • x)) hr.le
          _ = _ := by ring
      rw [h1]; field_simp
    rw [hpair, integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hp.1 hp.2 ψ,
      mul_neg, neg_inj, hlam, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le,
      smul_eq_mul, hhomeo.symm.measurableEmbedding.integral_map]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hhomeo.apply_symm_apply y, dilateTestFunction_apply]
    rfl
  · rw [hlam, variationMeasure_eq_zero_of_not hp, Measure.map_zero, smul_zero]
    simp [EventuallyEq]

private lemma setAverage_polarDensity_preimage_smul_top {r : ℝ} (hr : 0 < r) (s : Set E)
    (x : E) (ρ : ℝ) :
    (⨍ y in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall x ρ,
      polarDensity (volume : Measure E) (⊤ : Opens E) (((r • ·) ⁻¹' s).indicator 1) y
        ∂variationMeasure (volume : Measure E) (⊤ : Opens E) (((r • ·) ⁻¹' s).indicator 1)) =
    (⨍ z in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall (r • x) (r * ρ),
      polarDensity (volume : Measure E) (⊤ : Opens E) (s.indicator 1) z
        ∂variationMeasure (volume : Measure E) (⊤ : Opens E) (s.indicator 1)) := by
  let hhomeo := smulTopHomeo (E := E) hr
  have hc_pos : 0 < r / r ^ finrank ℝ E := by positivity
  have hind : ((r • ·) ⁻¹' s).indicator (1 : E → ℝ) = fun y ↦ s.indicator 1 (r • y) :=
    funext fun _ ↦ Set.indicator_comp_right (s := s) (g := fun _ ↦ (1 : ℝ)) (r • ·)
  have hlam := variationMeasure_comp_smul_top hr (s.indicator 1)
  have hσ := polarDensity_comp_smul_top_ae hr (s.indicator 1)
  have hpre : hhomeo.symm ⁻¹' (((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall x ρ) =
      ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall (r • x) (r * ρ) := by
    ext z
    simp only [mem_preimage, mem_closedBall, dist_eq_norm, hhomeo, smulTopHomeo]
    change ‖r⁻¹ • (z : E) - x‖ ≤ ρ ↔ ‖(z : E) - r • x‖ ≤ r * ρ
    rw [show r⁻¹ • (z : E) - x = r⁻¹ • ((z : E) - r • x) by rw [smul_sub, inv_smul_smul₀ hr.ne'],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
  have hmeas : MeasurableSet (((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall x ρ) :=
    (isClosed_closedBall.preimage continuous_subtype_val).measurableSet
  rw [hind, average_congr (ae_restrict_of_ae hσ), hlam, setAverage_eq, setAverage_eq,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le,
    measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc_pos.le, Measure.map_apply hhomeo.symm.continuous.measurable hmeas,
    hpre, ← measureReal_def, mul_inv, smul_smul]
  have hcancel : (r / r ^ finrank ℝ E)⁻¹ *
      ((variationMeasure volume (⊤ : Opens E) (s.indicator 1)).real
        (((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall (r • x) (r * ρ)))⁻¹ *
      (r / r ^ finrank ℝ E) =
      ((variationMeasure volume (⊤ : Opens E) (s.indicator 1)).real
        (((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall (r • x) (r * ρ)))⁻¹ := by
    field_simp [hc_pos.ne']
  rw [hcancel]
  congr 1
  rw [Measure.restrict_map hhomeo.symm.continuous.measurable hmeas,
    hhomeo.symm.measurableEmbedding.integral_map, hpre]
  refine setIntegral_congr_fun
    (isClosed_closedBall.preimage continuous_subtype_val).measurableSet fun z _ ↦ ?_
  exact congrArg (polarDensity volume (⊤ : Opens E) (s.indicator 1)) (hhomeo.apply_symm_apply z)

/-- Positive dilation pullback equivariance of membership in `TauCeti.reducedBoundary` on `⊤`. -/
theorem mem_reducedBoundary_preimage_smul {r : ℝ} (hr : 0 < r) {s : Set E} {x : E} :
    x ∈ reducedBoundary volume (⊤ : Opens E) ((r • ·) ⁻¹' s) ↔
      r • x ∈ reducedBoundary volume (⊤ : Opens E) s := by
  have hmul : Tendsto (fun ρ : ℝ ↦ r * ρ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.mul continuous_id).tendsto' 0 0
      (mul_zero r)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ρ (hρ : 0 < ρ) ↦ mul_pos hr hρ⟩
  have hdiv : Tendsto (fun ρ : ℝ ↦ r⁻¹ * ρ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.mul continuous_id).tendsto' 0 0
      (mul_zero r⁻¹)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ρ (hρ : 0 < ρ) ↦ mul_pos (inv_pos.mpr hr) hρ⟩
  simp only [mem_reducedBoundary, Opens.mem_top, true_and,
    setAverage_polarDensity_preimage_smul_top hr s x]
  refine exists_congr fun ν ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.comp hmul⟩
  have h' := h.comp hdiv
  exact h'.congr fun ρ ↦ by simp [mul_inv_cancel_left₀ hr.ne']

/-- Positive dilation pullback equivariance of `TauCeti.outerNormal` on `⊤`. -/
theorem outerNormal_preimage_smul {r : ℝ} (hr : 0 < r) {s : Set E} {x : E}
    (hx : r • x ∈ reducedBoundary volume (⊤ : Opens E) s) :
    outerNormal volume (⊤ : Opens E) ((r • ·) ⁻¹' s) x =
      outerNormal volume (⊤ : Opens E) s (r • x) := by
  have hmul : Tendsto (fun ρ : ℝ ↦ r * ρ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.mul continuous_id).tendsto' 0 0
      (mul_zero r)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ρ (hρ : 0 < ρ) ↦ mul_pos hr hρ⟩
  have ht := (tendsto_setAverage_polarDensity hx).comp hmul
  have ht' : Tendsto (fun ρ : ℝ ↦ ⨍ y in ((↑) : (⊤ : Opens E) → E) ⁻¹' closedBall x ρ,
      polarDensity volume (⊤ : Opens E) (((r • ·) ⁻¹' s).indicator 1) y
        ∂variationMeasure volume (⊤ : Opens E) (((r • ·) ⁻¹' s).indicator 1))
      (𝓝[>] 0) (𝓝 (-outerNormal volume (⊤ : Opens E) s (r • x))) :=
    ht.congr fun ρ ↦ (setAverage_polarDensity_preimage_smul_top hr s x ρ).symm
  simpa using outerNormal_eq_of_tendsto ht'

end DilationEquivariance

section TiltExcessDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **De Giorgi tilt-excess** of a set `s ⊆ E` in `ball x r` relative to a unit vector `ν`:
`E(s, x, r, ν) = r^{-(d - 1)} ∫_{∂*s ∩ ball x r} (1 - ⟪ν_s(z), ν⟫) dH^{d - 1}`
where `d = finrank ℝ E`. For unit vectors, `1 - ⟪ν_s, ν⟫ = ½ ‖ν_s - ν‖²`. -/
noncomputable def tiltExcess (s : Set E) (x : E) (r : ℝ) (ν : E) : ℝ :=
  (r ^ (finrank ℝ E - 1))⁻¹ *
    ∫ z in reducedBoundary volume (⊤ : Opens E) s ∩ ball x r,
      (1 - ⟪outerNormal volume (⊤ : Opens E) s z, ν⟫) ∂μHE[finrank ℝ E - 1]

theorem tiltExcess_eq (s : Set E) (x : E) (r : ℝ) (ν : E) :
    tiltExcess s x r ν = (r ^ (finrank ℝ E - 1))⁻¹ *
      ∫ z in reducedBoundary volume (⊤ : Opens E) s ∩ ball x r,
        (1 - ⟪outerNormal volume (⊤ : Opens E) s z, ν⟫) ∂μHE[finrank ℝ E - 1] := by
  unfold tiltExcess; rfl

theorem integrableOn_one_sub_inner_outerNormal (s : Set E) (ν : E) {A : Set E}
    (hA : MeasurableSet A)
    (hfin : μHE[finrank ℝ E - 1] (reducedBoundary volume ⊤ s ∩ A) < (∞ : ℝ≥0∞)) :
    IntegrableOn (fun z ↦ 1 - ⟪outerNormal volume ⊤ s z, ν⟫)
      (reducedBoundary volume ⊤ s ∩ A) μHE[finrank ℝ E - 1] := by
  have hmeas : AEStronglyMeasurable (fun z ↦ 1 - ⟪outerNormalBorel volume ⊤ s z, ν⟫)
      μHE[finrank ℝ E - 1] :=
    (measurable_const.sub (continuous_inner.measurable.comp
      (measurable_outerNormalBorel.prodMk measurable_const))).aestronglyMeasurable
  have hbd : IntegrableOn (fun z ↦ 1 - ⟪outerNormalBorel volume ⊤ s z, ν⟫)
      (reducedBoundary volume ⊤ s ∩ A) μHE[finrank ℝ E - 1] := by
    refine Measure.integrableOn_of_bounded hfin.ne hmeas (M := 1 + ‖ν‖) ?_
    refine (ae_restrict_iff' (measurableSet_reducedBoundary_measurability.inter hA)).mpr
      (Eventually.of_forall fun z hz ↦ ?_)
    rw [outerNormalBorel_of_mem hz.1, Real.norm_eq_abs]
    have h1 : |⟪outerNormal volume ⊤ s z, ν⟫| ≤ ‖ν‖ := by
      simpa [norm_outerNormal hz.1] using abs_real_inner_le_norm (outerNormal volume ⊤ s z) ν
    linarith [abs_sub (1 : ℝ) ⟪outerNormal volume ⊤ s z, ν⟫, abs_of_pos (one_pos : (0 : ℝ) < 1)]
  refine hbd.congr_fun (fun z hz ↦ ?_) (measurableSet_reducedBoundary_measurability.inter hA)
  change 1 - ⟪outerNormalBorel volume ⊤ s z, ν⟫ = _
  rw [outerNormalBorel_of_mem hz.1]

theorem one_sub_inner_outerNormal_nonneg {s : Set E} {z ν : E}
    (hz : z ∈ reducedBoundary volume ⊤ s) (hν : ‖ν‖ = 1) :
    0 ≤ 1 - ⟪outerNormal volume ⊤ s z, ν⟫ := by
  have h := real_inner_le_norm (outerNormal volume ⊤ s z) ν
  rw [norm_outerNormal hz, hν, mul_one] at h
  linarith

theorem tiltExcess_nonneg (s : Set E) (x : E) {r : ℝ} (hr : 0 ≤ r) {ν : E} (hν : ‖ν‖ = 1) :
    0 ≤ tiltExcess s x r ν := by
  unfold tiltExcess
  refine mul_nonneg (inv_nonneg.mpr (pow_nonneg hr _)) ?_
  exact setIntegral_nonneg (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
    fun z hz ↦ one_sub_inner_outerNormal_nonneg hz.1 hν

theorem tiltExcess_congr_ae {s t : Set E} (hst : s =ᵐ[volume] t) (x : E) (r : ℝ) (ν : E) :
    tiltExcess s x r ν = tiltExcess t x r ν := by
  have hst' : s =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] t := by simpa using hst
  unfold tiltExcess
  congr 1
  rw [reducedBoundary_congr_ae hst']
  exact setIntegral_congr_fun (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
    fun z hz ↦ by rw [outerNormal_congr_ae hst']

theorem tiltExcess_mono_ball (s : Set E) {x₁ x₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hsub : ball x₁ r₁ ⊆ ball x₂ r₂) {ν : E} (hν : ‖ν‖ = 1) :
    tiltExcess s x₁ r₁ ν ≤ (r₂ / r₁) ^ (finrank ℝ E - 1) * tiltExcess s x₂ r₂ ν := by
  have hr₂ : 0 < r₂ := by
    by_contra h; push Not at h
    have hx : x₁ ∈ ball x₂ r₂ := hsub (mem_ball_self hr₁)
    rw [ball_eq_empty.mpr h] at hx; exact hx
  unfold tiltExcess
  have hint : IntegrableOn (fun z ↦ 1 - ⟪outerNormal volume ⊤ s z, ν⟫)
      (reducedBoundary volume ⊤ s ∩ ball x₂ r₂) μHE[finrank ℝ E - 1] :=
    integrableOn_one_sub_inner_outerNormal s ν measurableSet_ball
      ((measure_mono (inter_subset_inter_right _ ball_subset_closedBall)).trans_lt
        (euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s
          (isCompact_closedBall x₂ r₂) (subset_univ _)))
  have hle : ∫ z in reducedBoundary volume ⊤ s ∩ ball x₁ r₁,
      (1 - ⟪outerNormal volume ⊤ s z, ν⟫) ∂μHE[finrank ℝ E - 1] ≤
      ∫ z in reducedBoundary volume ⊤ s ∩ ball x₂ r₂,
        (1 - ⟪outerNormal volume ⊤ s z, ν⟫) ∂μHE[finrank ℝ E - 1] :=
    setIntegral_mono_set hint
      ((ae_restrict_iff' (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)).mpr
        (Eventually.of_forall fun z hz ↦ one_sub_inner_outerNormal_nonneg hz.1 hν))
      (Eventually.of_forall (inter_subset_inter_right _ hsub))
  have hcoeff : (r₂ / r₁) ^ (finrank ℝ E - 1) * (r₂ ^ (finrank ℝ E - 1))⁻¹ =
      (r₁ ^ (finrank ℝ E - 1))⁻¹ := by
    rw [div_pow, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (pow_pos hr₂ _).ne', one_mul]
  rw [← mul_assoc, hcoeff]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (pow_nonneg hr₁.le _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurePreserving_euclideanHausdorffMeasure_isometry {E' : Type*}
    [NormedAddCommGroup E'] [MeasurableSpace E'] [BorelSpace E']
    (k : ℕ) {f : E → E'} (hf : Isometry f) (hsurj : Function.Surjective f) :
    MeasurePreserving f μHE[k] μHE[k] := by
  refine ⟨hf.continuous.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hf.continuous.measurable hA]
  have himg : f '' (f ⁻¹' A) = A := image_preimage_eq A hsurj
  rw [← himg, hf.euclideanHausdorffMeasure_image, himg]

@[simp]
theorem tiltExcess_preimage_addRight (s : Set E) (h x : E) (r : ℝ) (ν : E) :
    tiltExcess ((· + h) ⁻¹' s) x r ν = tiltExcess s (x + h) r ν := by
  unfold tiltExcess
  congr 1
  have hmp : MeasurePreserving (· + h) μHE[finrank ℝ E - 1] μHE[finrank ℝ E - 1] :=
    measurePreserving_euclideanHausdorffMeasure_isometry (finrank ℝ E - 1)
      (isometry_add_right h) (add_right_surjective h)
  have hemb : MeasurableEmbedding (· + h : E → E) :=
    (Homeomorph.addRight h).measurableEmbedding
  have hpre : (· + h) ⁻¹' (reducedBoundary volume ⊤ s ∩ ball (x + h) r) =
      reducedBoundary volume ⊤ ((· + h) ⁻¹' s) ∩ ball x r := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm,
      add_sub_add_right_eq_sub]
    have hmem := mem_reducedBoundary_preimage_addRight (μ := volume) h (Ω := (⊤ : Opens E))
      (s := s) (x := z)
    rw [show Opens.comap (ContinuousMap.addRight h) (⊤ : Opens E) = ⊤ from rfl] at hmem
    exact hmem.symm.and Iff.rfl
  rw [← hmp.setIntegral_preimage_emb hemb _ (reducedBoundary volume ⊤ s ∩ ball (x + h) r), hpre]
  refine setIntegral_congr_fun
    (measurableSet_reducedBoundary_measurability.inter measurableSet_ball) fun z hz ↦ ?_
  have hz' : z + h ∈ reducedBoundary volume ⊤ s := by
    have hmem := mem_reducedBoundary_preimage_addRight (μ := volume) h (Ω := (⊤ : Opens E))
      (s := s) (x := z)
    rw [show Opens.comap (ContinuousMap.addRight h) (⊤ : Opens E) = ⊤ from rfl] at hmem
    exact hmem.mp hz.1
  have hon := outerNormal_preimage_addRight (μ := volume) h (Ω := (⊤ : Opens E)) hz'
  rw [show Opens.comap (ContinuousMap.addRight h) (⊤ : Opens E) = ⊤ from rfl] at hon
  rw [hon]

theorem tiltExcess_preimage_lie {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗᵢ[ℝ] E') (s : Set E') (x : E) (r : ℝ) (ν : E') :
    tiltExcess (e ⁻¹' s) x r (e.symm ν) = tiltExcess s (e x) r ν := by
  have hdim : finrank ℝ E = finrank ℝ E' := e.toLinearEquiv.finrank_eq
  unfold tiltExcess
  rw [hdim]
  congr 1
  have hmp : MeasurePreserving e μHE[finrank ℝ E' - 1] μHE[finrank ℝ E' - 1] :=
    measurePreserving_euclideanHausdorffMeasure_isometry (finrank ℝ E' - 1)
      e.isometry e.surjective
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hpre : e ⁻¹' (reducedBoundary volume ⊤ s ∩ ball (e x) r) =
      reducedBoundary volume ⊤ (e ⁻¹' s) ∩ ball x r := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, ← map_sub, e.norm_map]
    have hmem := mem_reducedBoundary_preimage_lie e e.measurePreserving (Ω := (⊤ : Opens E'))
      (s := s) (x := z)
    rw [show Opens.comap (e : C(E, E')) (⊤ : Opens E') = ⊤ from rfl] at hmem
    exact hmem.symm.and Iff.rfl
  rw [← hmp.setIntegral_preimage_emb hemb _ (reducedBoundary volume ⊤ s ∩ ball (e x) r), hpre]
  refine setIntegral_congr_fun
    (measurableSet_reducedBoundary_measurability.inter measurableSet_ball) fun z hz ↦ ?_
  have hz' : e z ∈ reducedBoundary volume ⊤ s := by
    have hmem := mem_reducedBoundary_preimage_lie e e.measurePreserving (Ω := (⊤ : Opens E'))
      (s := s) (x := z)
    rw [show Opens.comap (e : C(E, E')) (⊤ : Opens E') = ⊤ from rfl] at hmem
    exact hmem.mp hz.1
  have hon := outerNormal_preimage_lie e e.measurePreserving (Ω := (⊤ : Opens E')) hz'
  rw [show Opens.comap (e : C(E, E')) (⊤ : Opens E') = ⊤ from rfl] at hon
  rw [hon, e.symm.inner_map_map]

@[simp]
theorem tiltExcess_compl (s : Set E) (x : E) (r : ℝ) (ν : E) :
    tiltExcess sᶜ x r (-ν) = tiltExcess s x r ν := by
  unfold tiltExcess
  congr 1
  rw [reducedBoundary_compl]
  refine setIntegral_congr_fun
    (measurableSet_reducedBoundary_measurability.inter measurableSet_ball) fun z hz ↦ ?_
  rw [outerNormal_compl hz.1, inner_neg_left, inner_neg_right, neg_neg]

theorem tiltExcess_preimage_smul (s : Set E) {ρ : ℝ} (hρ : 0 < ρ) (x : E) (r : ℝ) (ν : E) :
    tiltExcess ((ρ • ·) ⁻¹' s) x r ν = tiltExcess s (ρ • x) (ρ * r) ν := by
  unfold tiltExcess
  set k := finrank ℝ E - 1
  have hmap : Measure.map (ρ • · : E → E) μHE[k] = ENNReal.ofReal (ρ ^ k)⁻¹ • μHE[k] := by
    ext A hA
    rw [Measure.map_apply (continuous_const_smul ρ).measurable hA, smul_apply, smul_eq_mul]
    have himg : (ρ • ·) '' ((ρ • ·) ⁻¹' A) = A :=
      image_preimage_eq A (fun y ↦ ⟨ρ⁻¹ • y, smul_inv_smul₀ hρ.ne' y⟩)
    have hsm : μHE[k] ((ρ • ·) '' ((ρ • ·) ⁻¹' A)) =
        ENNReal.ofReal (ρ ^ k) * μHE[k] ((ρ • ·) ⁻¹' A) := by
      have h := Measure.euclideanHausdorffMeasure_smul₀ (E := E) k hρ.ne' ((ρ • ·) ⁻¹' A)
      rw [← Set.image_smul] at h
      rw [h, ENNReal.smul_def, smul_eq_mul, ← Real.toNNReal_eq_nnNorm_of_nonneg hρ.le,
        ← Real.toNNReal_pow hρ.le, ENNReal.ofReal]
    rw [himg] at hsm
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hρ k), hsm, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hρ k)).ne' ENNReal.ofReal_ne_top,
      one_mul]
  have hpre : (ρ • ·) ⁻¹' (reducedBoundary volume ⊤ s ∩ ball (ρ • x) (ρ * r)) =
      reducedBoundary volume ⊤ ((ρ • ·) ⁻¹' s) ∩ ball x r := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hρ.le, mul_lt_mul_iff_right₀ hρ,
      mem_reducedBoundary_preimage_smul hρ]
  have hint_eq : ∫ z in reducedBoundary volume ⊤ s ∩ ball (ρ • x) (ρ * r),
      (1 - ⟪outerNormal volume ⊤ s z, ν⟫) ∂μHE[k] =
      ρ ^ k * ∫ w in reducedBoundary volume ⊤ ((ρ • ·) ⁻¹' s) ∩ ball x r,
        (1 - ⟪outerNormal volume ⊤ ((ρ • ·) ⁻¹' s) w, ν⟫) ∂μHE[k] := by
    have h1 := setIntegral_map_equiv (smulHomeo (E := E) hρ.ne').toMeasurableEquiv
      (f := fun z ↦ 1 - ⟪outerNormal volume ⊤ s z, ν⟫)
      (s := reducedBoundary volume ⊤ s ∩ ball (ρ • x) (ρ * r)) (μ := μHE[k])
    change ∫ y in reducedBoundary volume ⊤ s ∩ ball (ρ • x) (ρ * r),
        (1 - ⟪outerNormal volume ⊤ s y, ν⟫) ∂Measure.map (ρ • · : E → E) μHE[k] =
      ∫ w in (ρ • ·) ⁻¹' (reducedBoundary volume ⊤ s ∩ ball (ρ • x) (ρ * r)),
        (1 - ⟪outerNormal volume ⊤ s (ρ • w), ν⟫) ∂μHE[k] at h1
    rw [hmap, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hρ.le k)), smul_eq_mul, hpre] at h1
    have h2 : ∫ w in reducedBoundary volume ⊤ ((ρ • ·) ⁻¹' s) ∩ ball x r,
        (1 - ⟪outerNormal volume ⊤ s (ρ • w), ν⟫) ∂μHE[k] =
        ∫ w in reducedBoundary volume ⊤ ((ρ • ·) ⁻¹' s) ∩ ball x r,
          (1 - ⟪outerNormal volume ⊤ ((ρ • ·) ⁻¹' s) w, ν⟫) ∂μHE[k] :=
      setIntegral_congr_fun
        (measurableSet_reducedBoundary_measurability.inter measurableSet_ball) fun w hw ↦ by
        rw [outerNormal_preimage_smul hρ ((mem_reducedBoundary_preimage_smul hρ).mp hw.1)]
    rw [h2] at h1
    have hρk : ρ ^ k ≠ 0 := (pow_pos hρ k).ne'
    calc ∫ z in reducedBoundary volume ⊤ s ∩ ball (ρ • x) (ρ * r),
            (1 - ⟪outerNormal volume ⊤ s z, ν⟫) ∂μHE[k]
        = ρ ^ k * ((ρ ^ k)⁻¹ * ∫ z in reducedBoundary volume ⊤ s ∩ ball (ρ • x) (ρ * r),
            (1 - ⟪outerNormal volume ⊤ s z, ν⟫) ∂μHE[k]) := by field_simp
      _ = _ := by rw [h1]
  rw [hint_eq, mul_pow, mul_inv]
  have hρk : ρ ^ k ≠ 0 := (pow_pos hρ k).ne'
  field_simp

/-- If a sequence of global perimeter minimizers converges in `L¹_loc` to the half-space
`{z | ⟪z, ν⟫ < 0}`, then its tilt-excess relative to `ν` vanishes in every ball `ball 0 r`. -/
theorem tendsto_tiltExcess_zero_of_tendsto_halfSpace (hdim : 2 ≤ finrank ℝ E)
    {Eseq : ℕ → Set E} (hmin : ∀ k, IsPerimeterMinimizerOn (⊤ : Opens E) (Eseq k))
    {ν : E} (hν : ‖ν‖ = 1)
    (hconv : ∀ R > 0, Tendsto (fun k ↦ volume ((Eseq k ∆ {z : E | ⟪z, ν⟫ < 0}) ∩ ball 0 R))
      atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k ↦ tiltExcess (Eseq k) 0 r ν) atTop (𝓝 0) := by
  have hdim1 : 1 ≤ finrank ℝ E := le_trans (by norm_num) hdim
  set H : Set E := {z : E | ⟪z, ν⟫ < 0}
  set d := finrank ℝ E - 1
  have hH_min : IsPerimeterMinimizerOn (⊤ : Opens E) H := isPerimeterMinimizerOn_setOf_inner_lt hν 0
  have hH_per : ∀ ρ > 0, perimeter volume ⟨ball 0 ρ, isOpen_ball⟩ H =
      ENNReal.ofReal (ρ ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := fun ρ hρ ↦ by
    have hvr := varifoldVolumeRatio_setOf_inner_lt hdim1 hν (0 : E) hρ
    simp only [inner_zero_left] at hvr
    have hpb := perimeter_ball_div_eq_varifoldVolumeRatio hdim1 hH_min.1 (x₀ := 0) (r := 1)
      one_pos hρ (subset_univ _)
    simp only [one_smul, add_zero, preimage_id', one_mul] at hpb
    rw [hvr, mul_comm (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1))] at hpb
    have hvol_ne0 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      (measure_ball_pos volume _ one_pos).ne'
    have hden_ne0 : ENNReal.ofReal (ρ ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hρ d)).ne' hvol_ne0
    have hden_top : ENNReal.ofReal (ρ ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠
        (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    calc perimeter volume ⟨ball 0 ρ, isOpen_ball⟩ H
        = (perimeter volume ⟨ball 0 ρ, isOpen_ball⟩ H /
            (ENNReal.ofReal (ρ ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
            (ENNReal.ofReal (ρ ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
          (ENNReal.div_mul_cancel hden_ne0 hden_top).symm
      _ = 1 * (ENNReal.ofReal (ρ ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
          rw [hpb]
      _ = _ := one_mul _
  set vball : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)
  have hvball_pos : 0 < vball :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_pow : ContinuousAt (fun R : ℝ ↦ (r ^ d)⁻¹ * (vball * (R ^ d - r ^ d))) r := by
    fun_prop
  have hval_r : (r ^ d)⁻¹ * (vball * (r ^ d - r ^ d)) = 0 := by simp
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hcont_pow.tendsto (ε / 3) (by positivity)
  set R : ℝ := r + δ / 2
  have hR_gt : r < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := hr.trans hR_gt
  have hR_small : (r ^ d)⁻¹ * (vball * (R ^ d - r ^ d)) < ε / 3 := by
    have hdist : dist R r < δ := by
      rw [Real.dist_eq, show R - r = δ / 2 by ring, abs_of_pos (by positivity)]; linarith
    have h := hδ_lt hdist
    rw [hval_r, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg] at h
    · exact h
    · exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le d))
        (mul_nonneg hvball_pos.le (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hR_gt.le d)))
  set η : E → ℝ := fun z ↦ smoothStepDown (r ^ 2) (R ^ 2) (‖z‖ ^ 2)
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    (contDiff_smoothStepDown _ _).comp (contDiff_norm_sq ℝ)
  have hη_tsupp : tsupport η ⊆ ball 0 R := tsupport_smoothStepDown_norm_sq_subset hr hR_gt
  have hη_hc : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (subset_tsupport η |>.trans (hη_tsupp.trans ball_subset_closedBall))
  have hη_01 (z : E) : 0 ≤ η z ∧ η z ≤ 1 :=
    ⟨smoothStepDown_nonneg (by nlinarith) _, smoothStepDown_le_one (by nlinarith) _⟩
  have hη_one (z : E) (hz : z ∈ ball 0 r) : η z = 1 :=
    smoothStepDown_eq_one (by nlinarith)
      (by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z])
  set φ : E → E := fun z ↦ η z • ν
  have hφ_cd : ContDiff ℝ 1 φ := (hη_cd.smul contDiff_const).of_le (by simp)
  have hφ_hc : HasCompactSupport φ := hη_hc.smul_right
  have hdiv_cont : Continuous (fun z : E ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) := by
    let b := stdOrthonormalBasis ℝ E
    have htr : ∀ z : E, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) =
        ∑ i, ⟪b i, fderiv ℝ φ z (b i)⟫ := fun z ↦ by
      rw [LinearMap.trace_eq_sum_inner _ b]
      rfl
    simp_rw [htr]
    have hfd : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv one_ne_zero
    fun_prop
  have hdiv_hc : HasCompactSupport (fun z : E ↦
      LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_hc.isCompact fun z hz ↦ ?_
    by_contra hnot
    have h0 : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hz (by simp [h0.fderiv_eq])
  obtain ⟨M, hM⟩ := hdiv_hc.exists_bound_of_continuous hdiv_cont
  set M' := max M 1
  have hcont_H : ContinuousAt (fun ρ : ℝ ↦ perimeter volume ⟨ball 0 ρ, isOpen_ball⟩ H) R := by
    refine ContinuousAt.congr (f := fun ρ ↦ ENNReal.ofReal (ρ ^ d) *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ?_ ?_
    · exact ENNReal.Tendsto.mul_const
        (ENNReal.continuous_ofReal.comp (continuous_pow d)).continuousAt
        (Or.inr measure_ball_lt_top.ne)
    · filter_upwards [Ioi_mem_nhds hR_pos] with ρ (hρ : 0 < ρ)
      exact (hH_per ρ hρ).symm
  have hH_nmeas : NullMeasurableSet H volume :=
    (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet
  have hper_lim := tendsto_perimeter_ball_of_continuousAt (Ω := (⊤ : Opens E))
    hH_nmeas hmin
    (fun K hK _ ↦ by
      obtain ⟨R', hR'⟩ := hK.isBounded.subset_ball 0
      set R₀ := max R' 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hconv R₀ (lt_max_of_lt_right one_pos)) (fun _ ↦ bot_le)
        (fun k ↦ measure_mono (inter_subset_inter_right _
          (hR'.trans (ball_subset_ball (le_max_left _ _))))))
    (x₀ := 0) (r := R) hR_pos (subset_univ _) hcont_H
  have hper_real : Tendsto (fun k ↦ (perimeter volume ⟨ball 0 R, isOpen_ball⟩ (Eseq k)).toReal)
      atTop (𝓝 (vball * R ^ d)) := by
    have htop : perimeter volume ⟨ball 0 R, isOpen_ball⟩ H ≠ (∞ : ℝ≥0∞) := by
      rw [hH_per R hR_pos]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    have hlim := (ENNReal.tendsto_toReal htop).comp hper_lim
    rw [hH_per R hR_pos, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR_pos.le d),
      mul_comm] at hlim
    exact hlim
  have hflux_lim : Tendsto (fun k ↦ ∫ z in Eseq k, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E))
      atTop (𝓝 (∫ z in H, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E))) := by
    have hΔ_real : Tendsto (fun k ↦ M' * (volume ((Eseq k ∆ H) ∩ ball 0 R)).toReal)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hconv R hR_pos))
    refine Metric.tendsto_nhds.mpr fun η' hη' ↦ ?_
    filter_upwards [hΔ_real.eventually (Iio_mem_nhds hη')] with k hk
    have hdiv_int : Integrable (fun z : E ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) :=
      hdiv_cont.integrable_of_hasCompactSupport hdiv_hc
    have hEq_ind (s : Set E) (hs : NullMeasurableSet s volume) :
        ∫ z in s, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) =
          ∫ z, s.indicator (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) z :=
      (integral_indicator₀ hs).symm
    have hE_meas : NullMeasurableSet (Eseq k) volume := by
      simpa using (hmin k).1.nullMeasurableSet_inter
    have hH_meas : NullMeasurableSet H volume :=
      (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet
    rw [dist_eq_norm, hEq_ind (Eseq k) hE_meas, hEq_ind H hH_meas,
      ← integral_sub (hdiv_int.indicator₀ hE_meas) (hdiv_int.indicator₀ hH_meas)]
    have hD_fin : volume ((Eseq k ∆ H) ∩ ball 0 R) ≠ (∞ : ℝ≥0∞) :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have hle : ‖∫ z, (Eseq k).indicator
        (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) z -
        H.indicator (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) z‖ₑ ≤
        ENNReal.ofReal M' * volume ((Eseq k ∆ H) ∩ ball 0 R) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans
        ((lintegral_mono (g := ((Eseq k ∆ H) ∩ ball 0 R).indicator
          (fun _ ↦ ENNReal.ofReal M')) fun z ↦ ?_).trans (lintegral_indicator_const_le _ _))
      by_cases hzR : z ∈ ball 0 R
      · by_cases hzΔ : z ∈ Eseq k ∆ H
        · rw [indicator_of_mem (s := (Eseq k ∆ H) ∩ ball 0 R) ⟨hzΔ, hzR⟩]
          have hnorm_le : ‖(Eseq k).indicator
              (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) z -
              H.indicator (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) z‖ ≤ M' := by
            rcases hzΔ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [indicator_of_mem h1, indicator_of_notMem h2, sub_zero]
              exact (hM z).trans (le_max_left _ _)
            · rw [indicator_of_notMem h2, indicator_of_mem h1, zero_sub, norm_neg]
              exact (hM z).trans (le_max_left _ _)
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm_le
        · have heq : (Eseq k).indicator
              (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) z =
              H.indicator (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) z := by
            by_cases h1 : z ∈ Eseq k
            · rw [indicator_of_mem h1,
                indicator_of_mem (of_not_not fun h2 ↦ hzΔ (Or.inl ⟨h1, h2⟩))]
            · rw [indicator_of_notMem h1,
                indicator_of_notMem fun h2 ↦ hzΔ (Or.inr ⟨h2, h1⟩)]
          simp [heq]
      · have h0 : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦
          hzR (hη_tsupp (tsupport_smul_subset_left η _ h))
        have hd0 : LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) = 0 := by simp [h0.fderiv_eq]
        have h1 : (Eseq k).indicator
            (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) z = 0 := by
          by_cases hm : z ∈ Eseq k
          · rw [indicator_of_mem hm, hd0]
          · rw [indicator_of_notMem hm]
        have h2 : H.indicator
            (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) z = 0 := by
          by_cases hm : z ∈ H
          · rw [indicator_of_mem hm, hd0]
          · rw [indicator_of_notMem hm]
        rw [h1, h2, sub_self, eNorm_zero]; exact bot_le
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hD_fin,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ M'),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) ENNReal.toReal_nonneg)] at hle
    exact hle.trans_lt hk
  have hH_flux_ge : vball * r ^ d ≤ ∫ z in H, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) := by
    have hι : Continuous (fun y : (ℝ ∙ ν)ᗮ ↦ (0 : ℝ) • ν + (y : E)) := by fun_prop
    have hφν_cont : Continuous (fun x : E ↦ ⟪φ x, ν⟫) :=
      hφ_cd.continuous.inner continuous_const
    rw [setIntegral_setOf_inner_lt_trace_fderiv hν 0 hφ_cd hφ_hc,
      euclideanHausdorffMeasure_restrict_setOf_inner_eq hν,
      integral_map hι.aemeasurable hφν_cont.aestronglyMeasurable]
    have hpt : (fun y : (ℝ ∙ ν)ᗮ ↦ ⟪φ ((0 : ℝ) • ν + (y : E)), ν⟫) =
        fun y : (ℝ ∙ ν)ᗮ ↦ η (y : E) := funext fun y ↦ by
      simp [φ, real_inner_smul_left, hν]
    rw [hpt]
    have hη_int : Integrable (fun y : (ℝ ∙ ν)ᗮ ↦ η (y : E)) volume := by
      refine (hη_cd.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : (ℝ ∙ ν)ᗮ) R) ?_
      intro y hy
      have hmem := (subset_tsupport η |>.trans (hη_tsupp.trans ball_subset_closedBall)) hy
      simpa [mem_closedBall_zero_iff] using hmem
    have hfin_orth : finrank ℝ (ℝ ∙ ν)ᗮ = d := by
      have hne : ν ≠ 0 := fun h0 ↦ by simp [h0] at hν
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
      rw [finrank_span_singleton hne] at hsum
      omega
    let eOrth : (ℝ ∙ ν)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      ((stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ).reindex (finCongr hfin_orth)).repr
    have hball_vol : (volume : Measure (ℝ ∙ ν)ᗮ).real (ball 0 r) = vball * r ^ d := by
      have hpre : eOrth ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) r = ball (0 : (ℝ ∙ ν)ᗮ) r := by
        ext y; simp [mem_ball, dist_eq_norm]
      rw [measureReal_def, ← hpre, eOrth.measurePreserving.measure_preimage
        measurableSet_ball.nullMeasurableSet,
        Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hr,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_euclideanSpace_fin,
        mul_comm, ← measureReal_def]
    calc vball * r ^ d = ∫ y : (ℝ ∙ ν)ᗮ, (ball (0 : (ℝ ∙ ν)ᗮ) r).indicator 1 y := by
          rw [integral_indicator_one measurableSet_ball, hball_vol]
      _ ≤ ∫ y : (ℝ ∙ ν)ᗮ, η (y : E) := by
          refine integral_mono ((integrable_indicator_iff measurableSet_ball).2
            (integrableOn_const measure_ball_lt_top.ne)) hη_int fun y ↦ ?_
          by_cases hy : y ∈ ball (0 : (ℝ ∙ ν)ᗮ) r
          · rw [indicator_of_mem hy, Pi.one_apply, hη_one (y : E) (by simpa using hy)]
          · rw [indicator_of_notMem hy]; exact (hη_01 _).1
  have hdiff_lim : Tendsto (fun k ↦ (r ^ d)⁻¹ *
      ((perimeter volume ⟨ball 0 R, isOpen_ball⟩ (Eseq k)).toReal -
        ∫ z in Eseq k, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)))
      atTop (𝓝 ((r ^ d)⁻¹ * (vball * R ^ d -
        ∫ z in H, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)))) :=
    tendsto_const_nhds.mul (hper_real.sub hflux_lim)
  have hlim_lt : (r ^ d)⁻¹ * (vball * R ^ d -
      ∫ z in H, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E)) < ε / 3 := by
    have hsub : vball * R ^ d - ∫ z in H, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) ≤
        vball * (R ^ d - r ^ d) := by linarith
    exact (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (pow_nonneg hr.le d))).trans_lt hR_small
  filter_upwards [hdiff_lim.eventually (Iio_mem_nhds (hlim_lt.trans (by linarith : ε / 3 < ε)))]
    with k hk
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (tiltExcess_nonneg _ _ hr.le hν)]
  have hk_per : perimeter volume ⟨ball 0 R, isOpen_ball⟩ (Eseq k) =
      μHE[d] (reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R) := by
    have hmap := congrArg (fun μ' : Measure E ↦ μ' (ball 0 R))
      (map_variationMeasure_eq_restrict_reducedBoundary (⊤ : Opens E) (Eseq k))
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball,
      Measure.restrict_apply measurableSet_ball, inter_comm] at hmap
    rw [perimeter_def,
      ← variationMeasure_preimage_coe (hmin k).1.locallyIntegrableOn
        (fun _ hL hLΩ ↦ (hmin k).1.exists_opens_totalVariationOn_ne_top hL hLΩ)
        (show ⟨ball 0 R, isOpen_ball⟩ ≤ (⊤ : Opens E) from le_top)]
    exact hmap
  have hfin_k : μHE[d] (reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R) < (∞ : ℝ≥0∞) :=
    (measure_mono (inter_subset_inter_right _ ball_subset_closedBall)).trans_lt
      (euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Eseq k)
        (isCompact_closedBall 0 R) (subset_univ _))
  have hgg_k : ∫ z in Eseq k, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) =
      ∫ z in reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R,
        η z * ⟪outerNormal volume ⊤ (Eseq k) z, ν⟫ ∂μHE[d] := by
    rw [(hmin k).1.integral_trace_fderiv_eq_integral_inner_outerNormal hφ_cd hφ_hc (subset_univ _)]
    have hpt : ∀ z ∈ reducedBoundary volume ⊤ (Eseq k),
        ⟪φ z, outerNormal volume ⊤ (Eseq k) z⟫ =
          η z * ⟪outerNormal volume ⊤ (Eseq k) z, ν⟫ := fun z _ ↦ by
      simp [φ, real_inner_smul_left, real_inner_comm]
    rw [setIntegral_congr_fun measurableSet_reducedBoundary_measurability hpt,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (μ := μHE[d].restrict (reducedBoundary volume ⊤ (Eseq k)))
        (s := ball 0 R) fun z hz ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hη_tsupp h), zero_mul],
      Measure.restrict_restrict measurableSet_ball, inter_comm]
  have hint_one : IntegrableOn (fun _ : E ↦ (1 : ℝ))
      (reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R) μHE[d] := integrableOn_const hfin_k.ne
  have hint_η : IntegrableOn (fun z ↦ η z * (1 - ⟪outerNormal volume ⊤ (Eseq k) z, ν⟫))
      (reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R) μHE[d] := by
    have hint0 := integrableOn_one_sub_inner_outerNormal (Eseq k) ν measurableSet_ball hfin_k
    exact hint0.bdd_mul hη_cd.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hη_01 z).1]; exact (hη_01 z).2)
  have hint_η1 : IntegrableOn η (reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R) μHE[d] :=
    Measure.integrableOn_of_bounded hfin_k.ne hη_cd.continuous.aestronglyMeasurable (M := 1)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hη_01 z).1]; exact (hη_01 z).2)
  have hint_ηn : IntegrableOn (fun z ↦ η z * ⟪outerNormal volume ⊤ (Eseq k) z, ν⟫)
      (reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R) μHE[d] := by
    have hsub := hint_η1.sub hint_η
    exact hsub.congr (Eventually.of_forall fun z ↦ by dsimp only [Pi.sub_apply]; ring)
  have hbound_k : ∫ z in reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 r,
      (1 - ⟪outerNormal volume ⊤ (Eseq k) z, ν⟫) ∂μHE[d] ≤
      (perimeter volume ⟨ball 0 R, isOpen_ball⟩ (Eseq k)).toReal -
        ∫ z in Eseq k, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) := by
    calc ∫ z in reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 r,
            (1 - ⟪outerNormal volume ⊤ (Eseq k) z, ν⟫) ∂μHE[d]
        = ∫ z in reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 r,
            η z * (1 - ⟪outerNormal volume ⊤ (Eseq k) z, ν⟫) ∂μHE[d] :=
          setIntegral_congr_fun
            (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
            fun z hz ↦ by rw [hη_one z hz.2, one_mul]
      _ ≤ ∫ z in reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R,
            η z * (1 - ⟪outerNormal volume ⊤ (Eseq k) z, ν⟫) ∂μHE[d] :=
          setIntegral_mono_set hint_η
            ((ae_restrict_iff'
              (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)).mpr
              (Eventually.of_forall fun z hz ↦
                mul_nonneg (hη_01 z).1 (one_sub_inner_outerNormal_nonneg hz.1 hν)))
            (Eventually.of_forall (inter_subset_inter_right _ (ball_subset_ball hR_gt.le)))
      _ = (∫ z in reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R, η z ∂μHE[d]) -
            ∫ z in reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R,
              η z * ⟪outerNormal volume ⊤ (Eseq k) z, ν⟫ ∂μHE[d] := by
          rw [← integral_sub hint_η1 hint_ηn]
          exact setIntegral_congr_fun
            (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
            fun z _ ↦ by ring
      _ ≤ (∫ z in reducedBoundary volume ⊤ (Eseq k) ∩ ball 0 R, (1 : ℝ) ∂μHE[d]) -
            ∫ z in Eseq k, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) := by
          rw [hgg_k]
          linarith [setIntegral_mono_on hint_η1 hint_one
            (measurableSet_reducedBoundary_measurability.inter measurableSet_ball)
            fun z _ ↦ (hη_01 z).2]
      _ = (perimeter volume ⟨ball 0 R, isOpen_ball⟩ (Eseq k)).toReal -
            ∫ z in Eseq k, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) := by
          rw [hk_per, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  exact (mul_le_mul_of_nonneg_left hbound_k (inv_nonneg.mpr (pow_nonneg hr.le d))).trans_lt hk

end TiltExcessDef

end TauCeti
