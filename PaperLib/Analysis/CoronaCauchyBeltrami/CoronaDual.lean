module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DiskEnergy
public import PaperLib.Analysis.CoronaCauchyBeltrami.DiskCarleson
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Complex Green Identity, $L^1 \to L^\infty$ Duality, and Cauchy–Poisson Annulus Splitting

This module supplies the analytic duality and Cauchy–Poisson layer for Treil's stable-rank proof:

1. **Complex $\bar{\partial}$-operator and Green's theorem** (`dbar`, `dbar_of_differentiableAt`,
   `dbar_mul_of_differentiableAt`, `dbar_ofReal_mul`, `unitAddCircle_integral_eq_dbar_ball`,
   `unitAddCircle_integral_mul_pow_eq_dbar_ball`).
2. **Hahn–Banach + positive-measure Radon–Nikodym duality on `UnitAddCircle`**
   (`exists_linfty_rep_of_poly_bound`): any sequence of moments `b (k + 1)` satisfying a polynomial
   $H^1(\mathbb{T})$ bound `‖∑ c_k b_{k+1}‖ ≤ M * ‖p‖_{L^1(\mathbb{T})}` is represented by a
   strongly measurable boundary function `h₁` with `‖h₁ s‖ ≤ 2 * M` everywhere.
3. **Cauchy–Poisson annulus splitting** (`exists_holomorphic_correction_of_annulus`): matching the
   negative Laurent moments of a function `Q` holomorphic on `{r_out < ‖z‖ < 1}` by `h₁` yields a
   holomorphic `F` on `ball 0 1` with `‖Q w - F w‖ ≤ M + C_tail * (1 - ‖w‖ ^ 2)` for `r₁ ≤ ‖w‖ < 1`.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate NNReal ENNReal Real

namespace Complex

/-! ### Section 1: The $\bar{\partial}$ Operator and Disk Green Identity -/

/-- Wirtinger $\bar{\partial}$-derivative `∂̄f(z) = (1/2) (∂_x f(z) + i ∂_y f(z))`. -/
@[expose] public def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

public lemma dbar_def (f : ℂ → ℂ) (z : ℂ) :
    dbar f z = (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) := rfl

@[simp] public lemma dbar_const (c z : ℂ) : dbar (fun _ ↦ c) z = 0 := by simp [dbar]

private lemma green_curl_eq (P Q : ℂ → ℝ) (z : ℂ) :
    TauCeti.Green.curl P Q z = fderiv ℝ Q z (1 : ℂ) - fderiv ℝ P z Complex.I := rfl

public lemma dbar_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbar f z = 0 := by
  have h1 : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) z :=
    hf.hasFDerivAt.restrictScalars ℝ
  have hfd : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ := h1.fderiv
  unfold dbar
  rw [hfd]
  have hI : ((fderiv ℂ f z).restrictScalars ℝ) I = I * ((fderiv ℂ f z).restrictScalars ℝ) 1 := by
    change (fderiv ℂ f z) I = I * (fderiv ℂ f z) 1
    calc (fderiv ℂ f z) I = (fderiv ℂ f z) (I • (1 : ℂ)) := by simp
      _ = I * (fderiv ℂ f z) 1 := by rw [map_smul, smul_eq_mul]
  rw [hI, ← mul_assoc, I_mul_I]
  ring

public lemma dbar_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w + g w) z = dbar f z + dbar g z := by
  unfold dbar
  change (1 / 2 : ℂ) * (fderiv ℝ (f + g) z 1 + I * fderiv ℝ (f + g) z I) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

public lemma dbar_sub {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w - g w) z = dbar f z - dbar g z := by
  unfold dbar
  change (1 / 2 : ℂ) * (fderiv ℝ (f - g) z 1 + I * fderiv ℝ (f - g) z I) = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

public lemma dbar_mul_of_differentiableAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g z) :
    dbar (fun w ↦ f w * g w) z = dbar f z * g z := by
  have hgR : DifferentiableAt ℝ g z := hg.restrictScalars ℝ
  have hfd : fderiv ℝ (f * g) z = (f z • fderiv ℝ g z) + (g z • fderiv ℝ f z) :=
    (hf.hasFDerivAt.mul hgR.hasFDerivAt).fderiv
  have hg0 : fderiv ℝ g z 1 + I * fderiv ℝ g z I = 0 := by
    have := dbar_of_differentiableAt hg
    unfold dbar at this
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  unfold dbar
  change (1 / 2 : ℂ) * (fderiv ℝ (f * g) z 1 + I * fderiv ℝ (f * g) z I) = _
  rw [hfd]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (1 / 2 : ℂ) * (f z * fderiv ℝ g z 1 + g z * fderiv ℝ f z 1 +
          I * (f z * fderiv ℝ g z I + g z * fderiv ℝ f z I))
      = (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) * g z +
        (1 / 2 : ℂ) * f z * (fderiv ℝ g z 1 + I * fderiv ℝ g z I) := by ring
    _ = (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) * g z := by rw [hg0]; ring

public lemma dbar_div_of_differentiableAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g z) (hgz : g z ≠ 0) :
    dbar (fun w ↦ f w / g w) z = dbar f z / g z := by
  have hinv : DifferentiableAt ℂ (fun w ↦ (g w)⁻¹) z := hg.inv hgz
  simpa only [div_eq_mul_inv] using dbar_mul_of_differentiableAt hf hinv

public lemma dbar_ofReal_mul {φ : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hg : DifferentiableAt ℂ g z) :
    dbar (fun w ↦ (φ w : ℂ) * g w) z =
      (1 / 2 : ℂ) * (((fderiv ℝ φ z 1 : ℝ) : ℂ) + I * ((fderiv ℝ φ z I : ℝ) : ℂ)) * g z := by
  have hφC : DifferentiableAt ℝ (fun w ↦ (φ w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hφ
  rw [dbar_mul_of_differentiableAt hφC hg]
  have hfd : fderiv ℝ (fun w ↦ (φ w : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ φ z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  unfold dbar
  rw [hfd]
  rfl

public lemma norm_dbar_ofReal_mul_le {φ : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hg : DifferentiableAt ℂ g z) :
    ‖dbar (fun w ↦ (φ w : ℂ) * g w) z‖ ≤ ‖fderiv ℝ φ z‖ * ‖g z‖ := by
  rw [dbar_ofReal_mul hφ hg, norm_mul, norm_mul]
  have h1 : ‖((fderiv ℝ φ z 1 : ℝ) : ℂ) + I * ((fderiv ℝ φ z I : ℝ) : ℂ)‖ ≤
      2 * ‖fderiv ℝ φ z‖ := by
    calc ‖((fderiv ℝ φ z 1 : ℝ) : ℂ) + I * ((fderiv ℝ φ z I : ℝ) : ℂ)‖
        ≤ ‖((fderiv ℝ φ z 1 : ℝ) : ℂ)‖ + ‖I * ((fderiv ℝ φ z I : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |fderiv ℝ φ z 1| + |fderiv ℝ φ z I| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ φ z‖ * ‖(1 : ℂ)‖ + ‖fderiv ℝ φ z‖ * ‖(I : ℂ)‖ :=
          add_le_add ((fderiv ℝ φ z).le_opNorm 1) ((fderiv ℝ φ z).le_opNorm I)
      _ = 2 * ‖fderiv ℝ φ z‖ := by rw [norm_one, Complex.norm_I]; ring
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have h2 : (1 / 2 : ℝ) * ‖((fderiv ℝ φ z 1 : ℝ) : ℂ) + I * ((fderiv ℝ φ z I : ℝ) : ℂ)‖ ≤
      ‖fderiv ℝ φ z‖ := by linarith
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- Complex Green's theorem on `ball 0 r` (`0 < r < R`) for `C¹` complex functions on `ball 0 R`:
`r * ∫ t : UnitAddCircle, h (r * ζ t) * ζ t = π⁻¹ * ∫ z in ball 0 r, dbar h z`. -/
public theorem unitAddCircle_integral_eq_dbar_ball {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {h : ℂ → ℂ} (hh : ContDiffOn ℝ 1 h (ball (0 : ℂ) R)) :
    (r : ℂ) * ∫ t : UnitAddCircle,
        h ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) =
      ((Real.pi : ℂ)⁻¹) * ∫ z in ball (0 : ℂ) r, dbar h z := by
  let u : ℂ → ℝ := fun z ↦ (h z).re
  let v : ℂ → ℝ := fun z ↦ (h z).im
  have hu : ContDiffOn ℝ 1 u (ball (0 : ℂ) R) := Complex.reCLM.contDiff.comp_contDiffOn hh
  have hv : ContDiffOn ℝ 1 v (ball (0 : ℂ) R) := Complex.imCLM.contDiff.comp_contDiffOn hh
  have hneg_u : ContDiffOn ℝ 1 (fun z ↦ -u z) (ball (0 : ℂ) R) := hu.neg
  have hre_curl : ∀ z ∈ ball (0 : ℂ) r,
      (2 * dbar h z).re = TauCeti.Green.curl v u z := fun z hz ↦ by
    have hzd : DifferentiableAt ℝ h z :=
      (hh.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hrR.le hz))).differentiableAt
        one_ne_zero
    have hfu : fderiv ℝ u z = Complex.reCLM.comp (fderiv ℝ h z) :=
      (Complex.reCLM.hasFDerivAt.comp z hzd.hasFDerivAt).fderiv
    have hfv : fderiv ℝ v z = Complex.imCLM.comp (fderiv ℝ h z) :=
      (Complex.imCLM.hasFDerivAt.comp z hzd.hasFDerivAt).fderiv
    simp only [dbar, green_curl_eq]
    rw [hfu, hfv]
    have hmul : (2 : ℂ) * ((1 / 2 : ℂ) * (fderiv ℝ h z 1 + I * fderiv ℝ h z I)) =
        fderiv ℝ h z 1 + I * fderiv ℝ h z I := by ring
    rw [hmul]
    simp [Complex.add_re, Complex.mul_re, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  have him_curl : ∀ z ∈ ball (0 : ℂ) r,
      (2 * dbar h z).im = TauCeti.Green.curl (fun z ↦ -u z) v z := fun z hz ↦ by
    have hzd : DifferentiableAt ℝ h z :=
      (hh.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hrR.le hz))).differentiableAt
        one_ne_zero
    have hfu : fderiv ℝ (fun w ↦ -u w) z = -(Complex.reCLM.comp (fderiv ℝ h z)) := by
      have h1 := (Complex.reCLM.hasFDerivAt.comp z hzd.hasFDerivAt).neg
      exact h1.fderiv
    have hfv : fderiv ℝ v z = Complex.imCLM.comp (fderiv ℝ h z) :=
      (Complex.imCLM.hasFDerivAt.comp z hzd.hasFDerivAt).fderiv
    simp only [dbar, green_curl_eq]
    rw [hfu, hfv]
    have hmul : (2 : ℂ) * ((1 / 2 : ℂ) * (fderiv ℝ h z 1 + I * fderiv ℝ h z I)) =
        fderiv ℝ h z 1 + I * fderiv ℝ h z I := by ring
    rw [hmul]
    simp [Complex.add_im, Complex.mul_im, Complex.reCLM_apply, Complex.imCLM_apply,
      sub_neg_eq_add]
  have hdbar_cont : ContinuousOn (dbar h) (closedBall (0 : ℂ) r) := by
    have hfd_cont : ContinuousOn (fderiv ℝ h) (ball (0 : ℂ) R) :=
      hh.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) R := closedBall_subset_ball hrR
    unfold dbar
    refine continuousOn_const.mul ?_
    refine (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn
        (hfd_cont.mono hsub)).add ?_)
    exact continuousOn_const.mul
      ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn (hfd_cont.mono hsub))
  have hdbar_int : IntegrableOn (dbar h) (ball (0 : ℂ) r) volume :=
    (hdbar_cont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hbdry_cont : Continuous (fun t : UnitAddCircle ↦
      h ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ)) := by
    have hmaps : ∀ t : UnitAddCircle, (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) R := by
      intro t
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Circle.norm_coe, mul_one]
      exact hrR
    have hcont1 : Continuous (fun t : UnitAddCircle ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
      continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)
    exact (hh.continuousOn.comp_continuous hcont1 hmaps).mul
      (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  have hbdry_int : Integrable (fun t : UnitAddCircle ↦
      h ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ)) :=
    hbdry_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG1 := green_ball_of_contDiffOn hr hrR hv hu
  have hG2 := green_ball_of_contDiffOn hr hrR hneg_u hv
  have h2eq : (∫ z in ball (0 : ℂ) r, (2 : ℂ) * dbar h z) =
      (2 * Real.pi * r : ℂ) * ∫ t : UnitAddCircle,
        h ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) := by
    apply Complex.ext
    · have hl : (∫ z in ball (0 : ℂ) r, (2 : ℂ) * dbar h z).re =
          ∫ z in ball (0 : ℂ) r, TauCeti.Green.curl v u z := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hdbar_int.const_mul 2)]
        exact setIntegral_congr_fun measurableSet_ball fun z hz ↦ hre_curl z hz
      have hr' : ((2 * Real.pi * r : ℂ) * ∫ t : UnitAddCircle,
            h ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ)).re =
          2 * Real.pi * r * ∫ t : UnitAddCircle,
            (-v ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ).im +
              u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ).re) := by
        have hcast : (2 * Real.pi * r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm hbdry_int]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [Complex.reCLM_apply, Complex.mul_re, u, v]; ring
      rw [hl, hr', hG1]
    · have hl : (∫ z in ball (0 : ℂ) r, (2 : ℂ) * dbar h z).im =
          ∫ z in ball (0 : ℂ) r, TauCeti.Green.curl (fun z ↦ -u z) v z := by
        rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hdbar_int.const_mul 2)]
        exact setIntegral_congr_fun measurableSet_ball fun z hz ↦ him_curl z hz
      have hr' : ((2 * Real.pi * r : ℂ) * ∫ t : UnitAddCircle,
            h ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ)).im =
          2 * Real.pi * r * ∫ t : UnitAddCircle,
            (-(-u ((r : ℂ) * (AddCircle.toCircle t : ℂ))) * (AddCircle.toCircle t : ℂ).im +
              v ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ).re) := by
        have hcast : (2 * Real.pi * r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.im_ofReal_mul, ← Complex.imCLM_apply,
          ← Complex.imCLM.integral_comp_comm hbdry_int]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [Complex.imCLM_apply, Complex.mul_im, u, v]; ring
      rw [hl, hr', hG2]
  rw [integral_const_mul] at h2eq
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc (r : ℂ) * ∫ t : UnitAddCircle,
          h ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ)
      = ((2 * Real.pi : ℂ)⁻¹) * ((2 * Real.pi * r : ℂ) * ∫ t : UnitAddCircle,
          h ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ)) := by
        field_simp [h2pi]
    _ = ((2 * Real.pi : ℂ)⁻¹) * ((2 : ℂ) * ∫ z in ball (0 : ℂ) r, dbar h z) := by rw [← h2eq]
    _ = ((Real.pi : ℂ)⁻¹) * ∫ z in ball (0 : ℂ) r, dbar h z := by field_simp [hpi]

/-- Laurent moment identity from complex Green's theorem: for `Q` of class `C¹` on `ball 0 R` and
`0 < r < R`, `r^(k+1) * ∫ t, Q (r * ζ t) * (ζ t)^(k+1) = π⁻¹ * ∫_{ball 0 r} dbar Q z * z^k`. -/
public theorem unitAddCircle_integral_mul_pow_eq_dbar_ball {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {Q : ℂ → ℂ} (hQ : ContDiffOn ℝ 1 Q (ball (0 : ℂ) R)) (k : ℕ) :
    (r : ℂ) ^ (k + 1) * ∫ t : UnitAddCircle,
        Q ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ (k + 1) =
      ((Real.pi : ℂ)⁻¹) * ∫ z in ball (0 : ℂ) r, dbar Q z * z ^ k := by
  have hpow : ContDiff ℝ 1 (fun z : ℂ ↦ z ^ k) :=
    (contDiff_id.pow k).of_le le_top
  have hmul : ContDiffOn ℝ 1 (fun z ↦ Q z * z ^ k) (ball (0 : ℂ) R) :=
    hQ.mul hpow.contDiffOn
  have hG := unitAddCircle_integral_eq_dbar_ball hr hrR hmul
  have hlhs : (r : ℂ) * ∫ t : UnitAddCircle,
        Q ((r : ℂ) * (AddCircle.toCircle t : ℂ)) *
          ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ^ k * (AddCircle.toCircle t : ℂ) =
      (r : ℂ) ^ (k + 1) * ∫ t : UnitAddCircle,
        Q ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ (k + 1) := by
    have hrew : (fun t : UnitAddCircle ↦
          Q ((r : ℂ) * (AddCircle.toCircle t : ℂ)) *
            ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ^ k * (AddCircle.toCircle t : ℂ)) =
        fun t ↦ (r : ℂ) ^ k *
          (Q ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ (k + 1)) := by
      ext t; rw [mul_pow, pow_succ]; ring
    rw [hrew, integral_const_mul, ← mul_assoc, pow_succ']
  have hrhs : (∫ z in ball (0 : ℂ) r, dbar (fun w ↦ Q w * w ^ k) z) =
      ∫ z in ball (0 : ℂ) r, dbar Q z * z ^ k := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have hQd : DifferentiableAt ℝ Q z :=
      (hQ.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hrR.le hz))).differentiableAt
        one_ne_zero
    exact dbar_mul_of_differentiableAt hQd (differentiableAt_id.pow k)
  rw [← hlhs, hG, hrhs]

/-! ### Section 2: Hahn–Banach and Radon–Nikodym Duality on `UnitAddCircle` -/

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma norm_Lp_one_eq_integral_norm (f : Lp ℂ 1 (volume : Measure UnitAddCircle)) :
    ‖f‖ = ∫ s : UnitAddCircle, ‖f s‖ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
  have h1 := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun s ↦ norm_nonneg (f s))
    (Lp.aestronglyMeasurable f).norm
  rw [h1]
  congr 1
  refine lintegral_congr fun s ↦ (ofReal_norm (f s)).symm

private lemma rnDeriv_ae_le_const {μ ν : Measure UnitAddCircle} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℝ} (hC : 0 ≤ C) (hle : μ ≤ ENNReal.ofReal C • ν) :
    ∀ᵐ s ∂ν, μ.rnDeriv ν s ≤ ENNReal.ofReal C := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  have hstep : ∀ n : ℕ, ν {s | ENNReal.ofReal (C + 1 / ((n : ℝ) + 1)) ≤ μ.rnDeriv ν s} = 0 := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set A : Set UnitAddCircle := {s | ENNReal.ofReal (C + ε) ≤ μ.rnDeriv ν s}
    have hA : MeasurableSet A :=
      measurableSet_le measurable_const (Measure.measurable_rnDeriv μ ν)
    have hlo : ENNReal.ofReal (C + ε) * ν A ≤ μ A := by
      calc ENNReal.ofReal (C + ε) * ν A
          = ∫⁻ _s in A, ENNReal.ofReal (C + ε) ∂ν := by rw [setLIntegral_const]
        _ ≤ ∫⁻ s in A, μ.rnDeriv ν s ∂ν := setLIntegral_mono_ae' hA
            (Filter.Eventually.of_forall fun s hs ↦ hs)
        _ = (ν.withDensity (μ.rnDeriv ν)) A := (withDensity_apply _ hA).symm
        _ = μ A := by rw [Measure.withDensity_rnDeriv_eq μ ν hac]
    have hhi : μ A ≤ ENNReal.ofReal C * ν A := by
      simpa [smul_eq_mul] using hle A
    have hboth : (C + ε) * (ν A).toReal ≤ C * (ν A).toReal := by
      have h1 : ENNReal.ofReal (C + ε) * ν A ≤ ENNReal.ofReal C * ν A := hlo.trans hhi
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν A))
        h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal hC] at h2
      exact h2
    have hzero : (ν A).toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := ν A)]
    exact (ENNReal.toReal_eq_zero_iff (ν A)).mp hzero |>.resolve_right (measure_ne_top ν A)
  have hunion : ν (⋃ n : ℕ, {s | ENNReal.ofReal (C + 1 / ((n : ℝ) + 1)) ≤ μ.rnDeriv ν s}) = 0 :=
    measure_iUnion_null hstep
  rw [ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) hunion
  simp only [not_le] at hs
  by_cases htop : μ.rnDeriv ν s = ⊤
  · exact Set.mem_iUnion.mpr ⟨0, by simp [htop]⟩
  · have hlt : C < (μ.rnDeriv ν s).toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hs
      rwa [ENNReal.toReal_ofReal hC] at this
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    change ENNReal.ofReal (C + 1 / ((n : ℝ) + 1)) ≤ μ.rnDeriv ν s
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Construct a real-valued `L^∞` density for the real (or imaginary) part of a bounded linear
functional on `Lp ℂ 1 volume` over `UnitAddCircle`. -/
private lemma exists_real_density_of_strongDual
    (T : StrongDual ℂ (Lp ℂ 1 (volume : Measure UnitAddCircle)))
    {M : ℝ} (hM : 0 ≤ M) (hT : ‖T‖ ≤ M) (proj : ℂ →L[ℝ] ℝ) (hproj : ∀ z, |proj z| ≤ ‖z‖) :
    ∃ g : UnitAddCircle → ℝ, Measurable g ∧ (∀ s, |g s| ≤ M) ∧
      ∀ (A : Set UnitAddCircle) (hA : MeasurableSet A),
        ∫ s in A, g s = proj (T (indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℂ))) := by
  let χ : ∀ (A : Set UnitAddCircle), MeasurableSet A →
      Lp ℂ 1 (volume : Measure UnitAddCircle) :=
    fun A hA ↦ indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℂ)
  have hχ_norm : ∀ A (hA : MeasurableSet A), ‖χ A hA‖ ≤ (volume A).toReal := fun A hA ↦ by
    have h := norm_indicatorConstLp_le (μ := (volume : Measure UnitAddCircle)) (p := (1 : ℝ≥0∞))
      (hs := hA) (hμs := measure_ne_top (volume : Measure UnitAddCircle) A) (c := (1 : ℂ))
    simpa [χ, measureReal_def] using h
  have hproj_bd : ∀ A (hA : MeasurableSet A),
      |proj (T (χ A hA))| ≤ M * (volume A).toReal := fun A hA ↦ by
    calc |proj (T (χ A hA))|
        ≤ ‖T (χ A hA)‖ := hproj _
      _ ≤ ‖T‖ * ‖χ A hA‖ := T.le_opNorm _
      _ ≤ M * (volume A).toReal := mul_le_mul hT (hχ_norm A hA) (norm_nonneg _) hM
  let m : ∀ A : Set UnitAddCircle, MeasurableSet A → ℝ≥0∞ :=
    fun A hA ↦ ENNReal.ofReal (proj (T (χ A hA)) + M * (volume A).toReal)
  have hm0 : m ∅ MeasurableSet.empty = 0 := by
    simp [m, χ, indicatorConstLp_empty]
  have hmU : ∀ ⦃f : ℕ → Set UnitAddCircle⦄ (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (Function.onFun Disjoint f) →
      m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    intro f hf hdisj
    set U : Set UnitAddCircle := ⋃ i, f i
    have hU : MeasurableSet U := MeasurableSet.iUnion hf
    let S : ℕ → Set UnitAddCircle := fun N ↦ ⋃ i ∈ Finset.range N, f i
    have hS_meas : ∀ N, MeasurableSet (S N) := fun N ↦
      Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hS_sum : ∀ N, χ (S N) (hS_meas N) = ∑ i ∈ Finset.range N, χ (f i) (hf i) := by
      intro N
      induction N with
      | zero => simp [S, χ, indicatorConstLp_empty]
      | succ N ih =>
        have hS_eq : S (N + 1) = S N ∪ f N := by
          ext x; simp [S, Finset.mem_range, le_iff_lt_or_eq, or_comm]
        have hdisjN : Disjoint (S N) (f N) := by
          rw [Set.disjoint_left]
          intro x hxS hxN
          rcases Set.mem_iUnion₂.mp hxS with ⟨i, hi, hxi⟩
          exact Set.disjoint_left.mp (hdisj (Finset.mem_range.mp hi).ne) hxi hxN
        have h1 : χ (S (N + 1)) (hS_meas (N + 1)) =
            indicatorConstLp 1 ((hS_meas N).union (hf N)) (measure_ne_top _ _) (1 : ℂ) := by
          simp only [χ, hS_eq]
        rw [h1, indicatorConstLp_disjoint_union (hS_meas N) (hf N) (measure_ne_top _ _)
          (measure_ne_top _ _) hdisjN (1 : ℂ)]
        change χ (S N) (hS_meas N) + χ (f N) (hf N) = _
        rw [ih, Finset.sum_range_succ]
    have hS_tendsto_vol : Tendsto (fun N ↦ volume (symmDiff (S N) U)) atTop (𝓝 0) := by
      have hsub : ∀ N, S N ⊆ U := fun N ↦ Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i
      have hsymm : ∀ N, symmDiff (S N) U = U \ S N := fun N ↦ by
        rw [symmDiff_comm, symmDiff_of_ge (hsub N)]
      have hvol_eq : ∀ N, volume (symmDiff (S N) U) = volume U - volume (S N) := fun N ↦ by
        rw [hsymm N, measure_sdiff (hsub N) (hS_meas N).nullMeasurableSet (measure_ne_top _ _)]
      have hmono : Monotone S := fun m n hmn ↦
        Set.biUnion_subset_biUnion_left (Finset.range_mono hmn)
      have hunion_S : (⋃ N, S N) = U := by
        ext x; simp only [S, U, Set.mem_iUnion, Finset.mem_range]
        exact ⟨fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hi⟩⟩
      have hlim : Tendsto (fun N ↦ volume (S N)) atTop (𝓝 (volume U)) := by
        rw [← hunion_S]; exact tendsto_measure_iUnion_atTop hmono
      have hsub_lim : Tendsto (fun N ↦ volume U - volume (S N)) atTop
          (𝓝 (volume U - volume U)) :=
        ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl (measure_ne_top _ _))
      simpa [hvol_eq, tsub_self] using hsub_lim
    have hχ_tendsto : Tendsto (fun N ↦ χ (S N) (hS_meas N)) atTop (𝓝 (χ U hU)) :=
      tendsto_indicatorConstLp_set (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hS_tendsto_vol
    have hT_lim : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, proj (T (χ (f i) (hf i)))) atTop
        (𝓝 (proj (T (χ U hU)))) := by
      have h1 := ((proj.continuous.comp T.continuous).continuousAt.tendsto).comp hχ_tendsto
      refine h1.congr fun N ↦ ?_
      simp only [Function.comp_apply, hS_sum N, map_sum]
    have hvol_sum : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, (volume (f i)).toReal) atTop
        (𝓝 (volume U).toReal) := by
      have hvol_tsum : volume U = ∑' i, volume (f i) := measure_iUnion hdisj hf
      have h1 : HasSum (fun i ↦ volume (f i)) (volume U) := by
        rw [hvol_tsum]; exact CompleteLattice.summable.hasSum
      have h2 := h1.tendsto_sum_nat
      have h3 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2
      refine h3.congr fun N ↦ ?_
      simp only [Function.comp_apply, ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
    have hreal_lim : Tendsto (fun N ↦ ∑ i ∈ Finset.range N,
          (proj (T (χ (f i) (hf i))) + M * (volume (f i)).toReal)) atTop
        (𝓝 (proj (T (χ U hU)) + M * (volume U).toReal)) := by
      simpa [Finset.sum_add_distrib, Finset.mul_sum] using hT_lim.add (hvol_sum.const_mul M)
    have hnn : ∀ i, 0 ≤ proj (T (χ (f i) (hf i))) + M * (volume (f i)).toReal := fun i ↦ by
      linarith [(abs_le.mp (hproj_bd (f i) (hf i))).1]
    have henn_lim : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, m (f i) (hf i)) atTop (𝓝 (m U hU)) := by
      have h1 := (ENNReal.continuous_ofReal.tendsto _).comp hreal_lim
      refine h1.congr fun N ↦ ?_
      simp only [Function.comp_apply, m]
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i]
    exact tendsto_nhds_unique henn_lim CompleteLattice.summable.hasSum.tendsto_sum_nat
  let μ : Measure UnitAddCircle := Measure.ofMeasurable m hm0 hmU
  have hμ_apply : ∀ A (hA : MeasurableSet A), μ A = m A hA :=
    fun A hA ↦ Measure.ofMeasurable_apply A hA
  have hμ_le : μ ≤ ENNReal.ofReal (2 * M) • (volume : Measure UnitAddCircle) := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [hμ_apply A hA, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hbd := (abs_le.mp (hproj_bd A hA)).2
    calc ENNReal.ofReal (proj (T (χ A hA)) + M * (volume A).toReal)
        ≤ ENNReal.ofReal ((2 * M) * (volume A).toReal) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (2 * M) * ENNReal.ofReal (volume A).toReal :=
          ENNReal.ofReal_mul (by linarith)
      _ = ENNReal.ofReal (2 * M) * volume A := by
          rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    calc μ Set.univ ≤ ENNReal.ofReal (2 * M) * volume (Set.univ : Set UnitAddCircle) :=
          by simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using hμ_le Set.univ
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hac : μ ≪ volume := Measure.absolutelyContinuous_of_le_smul hμ_le
  have hrn_le : ∀ᵐ s ∂volume, μ.rnDeriv volume s ≤ ENNReal.ofReal (2 * M) :=
    rnDeriv_ae_le_const (by linarith) hμ_le
  let g : UnitAddCircle → ℝ := fun s ↦ min (μ.rnDeriv volume s).toReal (2 * M) - M
  have hg_meas : Measurable g :=
    (((Measure.measurable_rnDeriv μ volume).ennreal_toReal).min measurable_const).sub
      measurable_const
  have hg_bd : ∀ s, |g s| ≤ M := fun s ↦ by
    dsimp only [g]
    have h1 : 0 ≤ min (μ.rnDeriv volume s).toReal (2 * M) :=
      le_min ENNReal.toReal_nonneg (by linarith)
    have h2 : min (μ.rnDeriv volume s).toReal (2 * M) ≤ 2 * M := min_le_right _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨g, hg_meas, hg_bd, fun A hA ↦ ?_⟩
  have hpos_ae : ∀ᵐ s ∂volume, ENNReal.ofReal (g s + M) = μ.rnDeriv volume s := by
    filter_upwards [hrn_le] with s hs
    have hne : μ.rnDeriv volume s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
    have hleR : (μ.rnDeriv volume s).toReal ≤ 2 * M := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    dsimp only [g]
    rw [sub_add_cancel, min_eq_left hleR, ENNReal.ofReal_toReal hne]
  have hint_pos : ∫ s in A, (g s + M) = (μ A).toReal := by
    have hnn : ∀ s, 0 ≤ g s + M := fun s ↦ by linarith [(abs_le.mp (hg_bd s)).1]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
      (hg_meas.add measurable_const).aestronglyMeasurable]
    congr 1
    calc ∫⁻ s in A, ENNReal.ofReal (g s + M)
        = ∫⁻ s in A, μ.rnDeriv volume s :=
          setLIntegral_congr_fun_ae hA (hpos_ae.mono fun s hs _ ↦ hs)
      _ = (volume.withDensity (μ.rnDeriv volume)) A := (withDensity_apply _ hA).symm
      _ = μ A := by rw [Measure.withDensity_rnDeriv_eq μ volume hac]
  have hg_int : IntegrableOn g A volume :=
    Integrable.integrableOn (Integrable.of_bound hg_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hg_bd s))
  have hadd : (∫ s in A, (g s + M)) = (∫ s in A, g s) + M * (volume A).toReal := by
    rw [integral_add hg_int (integrableOn_const (measure_ne_top _ _))]
    simp [measureReal_def, mul_comm]
  have hμA_toReal : (μ A).toReal = proj (T (χ A hA)) + M * (volume A).toReal := by
    rw [hμ_apply A hA]
    exact ENNReal.toReal_ofReal (by linarith [(abs_le.mp (hproj_bd A hA)).1])
  linarith

/-- **Hahn–Banach + Radon–Nikodym $H^1(\mathbb{T})^* \to L^\infty(\mathbb{T})$ representation**:
if a moment sequence `b : ℕ → ℂ` satisfies
`‖∑ k ∈ p.support, p.coeff k * b (k + 1)‖ ≤ M * ‖p‖_{L^1}`
for every complex polynomial `p`, then there exists a strongly measurable `h₁ : UnitAddCircle → ℂ`
with `‖h₁ s‖ ≤ 2 * M` everywhere and `∫ s, (toCircle s)^(k+1) * h₁ s = b (k + 1)` for all `k`. -/
public theorem exists_linfty_rep_of_poly_bound {M : ℝ} (hM : 0 ≤ M) (b : ℕ → ℂ)
    (hbound : ∀ p : Polynomial ℂ,
      ‖∑ k ∈ p.support, p.coeff k * b (k + 1)‖ ≤
        M * ∫ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖) :
    ∃ h₁ : UnitAddCircle → ℂ, StronglyMeasurable h₁ ∧ (∀ s : UnitAddCircle, ‖h₁ s‖ ≤ 2 * M) ∧
      ∀ k : ℕ, ∫ s : UnitAddCircle, (AddCircle.toCircle s : ℂ) ^ (k + 1) * h₁ s = b (k + 1) := by
  let evalCircle : Polynomial ℂ → UnitAddCircle → ℂ :=
    fun p s ↦ p.eval (AddCircle.toCircle s : ℂ)
  have heval_cont : ∀ p : Polynomial ℂ, Continuous (evalCircle p) := fun p ↦
    p.continuous.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  have heval_memLp : ∀ p : Polynomial ℂ, MemLp (evalCircle p) 1 (volume : Measure UnitAddCircle) :=
    fun p ↦ (heval_cont p).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let ι : Polynomial ℂ →ₗ[ℂ] Lp ℂ 1 (volume : Measure UnitAddCircle) :=
    { toFun := fun p ↦ (heval_memLp p).toLp (evalCircle p)
      map_add' := fun p q ↦ by
        apply Lp.ext
        filter_upwards [(heval_memLp (p + q)).coeFn_toLp,
          Lp.coeFn_add ((heval_memLp p).toLp (evalCircle p))
            ((heval_memLp q).toLp (evalCircle q)),
          (heval_memLp p).coeFn_toLp, (heval_memLp q).coeFn_toLp] with s h1 h2 h3 h4
        change ((heval_memLp (p + q)).toLp (evalCircle (p + q))) s =
          (((heval_memLp p).toLp (evalCircle p)) + ((heval_memLp q).toLp (evalCircle q))) s
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp [evalCircle]
      map_smul' := fun c p ↦ by
        apply Lp.ext
        filter_upwards [(heval_memLp (c • p)).coeFn_toLp,
          Lp.coeFn_smul c ((heval_memLp p).toLp (evalCircle p)),
          (heval_memLp p).coeFn_toLp] with s h1 h2 h3
        change ((heval_memLp (c • p)).toLp (evalCircle (c • p))) s =
          (c • ((heval_memLp p).toLp (evalCircle p))) s
        rw [h1, h2, Pi.smul_apply, h3]
        simp [evalCircle] }
  have hι_norm : ∀ p : Polynomial ℂ, ‖ι p‖ = ∫ s : UnitAddCircle, ‖evalCircle p s‖ := fun p ↦ by
    rw [norm_Lp_one_eq_integral_norm]
    refine integral_congr_ae ((heval_memLp p).coeFn_toLp.mono fun s hs ↦ ?_)
    dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hs]
  let L_poly : Polynomial ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun p ↦ ∑ k ∈ p.support, p.coeff k * b (k + 1)
      map_add' := fun p q ↦ by
        have h1 : ∑ k ∈ (p + q).support, (p + q).coeff k * b (k + 1) =
            ∑ k ∈ p.support ∪ q.support, (p + q).coeff k * b (k + 1) :=
          Finset.sum_subset Polynomial.support_add fun k _ hk ↦ by
            rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
        have h2 : ∑ k ∈ p.support, p.coeff k * b (k + 1) =
            ∑ k ∈ p.support ∪ q.support, p.coeff k * b (k + 1) :=
          Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ by
            rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
        have h3 : ∑ k ∈ q.support, q.coeff k * b (k + 1) =
            ∑ k ∈ p.support ∪ q.support, q.coeff k * b (k + 1) :=
          Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by
            rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
        rw [h1, h2, h3, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeff_add, add_mul]
      map_smul' := fun c p ↦ by
        have hsub : (c • p).support ⊆ p.support := Polynomial.support_smul (r := c) (p := p)
        rw [Finset.sum_subset hsub (fun k _ hk ↦ by
            rw [Polynomial.notMem_support_iff.mp hk, zero_mul]),
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, mul_assoc] }
  have hL_bd : ∀ p : Polynomial ℂ, ‖L_poly p‖ ≤ M * ‖ι p‖ := fun p ↦ by
    rw [hι_norm p]; exact hbound p
  have hL_wd : ∀ p q : Polynomial ℂ, ι p = ι q → L_poly p = L_poly q := fun p q hpq ↦ by
    have h0 : ‖L_poly (p - q)‖ ≤ 0 := by
      have := hL_bd (p - q)
      rw [map_sub ι, hpq, sub_self, norm_zero, mul_zero] at this
      exact this
    have hsub0 : L_poly p - L_poly q = 0 := by
      rw [← map_sub]; exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    exact sub_eq_zero.mp hsub0
  let P : Submodule ℂ (Lp ℂ 1 (volume : Measure UnitAddCircle)) := LinearMap.range ι
  let Λ₀_lin : P →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ L_poly (Classical.choose x.2)
      map_add' := fun x y ↦ by
        have hx := Classical.choose_spec x.2
        have hy := Classical.choose_spec y.2
        have hxy := Classical.choose_spec (x + y).2
        have heq : ι (Classical.choose (x + y).2) =
            ι (Classical.choose x.2 + Classical.choose y.2) := by
          rw [map_add, hx, hy, hxy]; rfl
        rw [hL_wd _ _ heq, map_add]
      map_smul' := fun c x ↦ by
        have hx := Classical.choose_spec x.2
        have hcx := Classical.choose_spec (c • x).2
        have heq : ι (Classical.choose (c • x).2) = ι (c • Classical.choose x.2) := by
          rw [map_smul, hx, hcx]; rfl
        rw [hL_wd _ _ heq, map_smul, RingHom.id_apply] }
  have hΛ₀_bd : ∀ x : P, ‖Λ₀_lin x‖ ≤ M * ‖x‖ := fun x ↦ by
    have hx := Classical.choose_spec x.2
    calc ‖Λ₀_lin x‖ = ‖L_poly (Classical.choose x.2)‖ := rfl
      _ ≤ M * ‖ι (Classical.choose x.2)‖ := hL_bd _
      _ = M * ‖x‖ := by rw [hx]; rfl
  let Λ₀ : StrongDual ℂ P := Λ₀_lin.mkContinuous M hΛ₀_bd
  have hΛ₀_norm : ‖Λ₀‖ ≤ M := LinearMap.mkContinuous_norm_le _ hM _
  obtain ⟨T, hT_ext, hT_norm⟩ := exists_extension_norm_eq P Λ₀
  have hT_le : ‖T‖ ≤ M := hT_norm.le.trans hΛ₀_norm
  obtain ⟨g_re, hgre_meas, hgre_bd, hgre_int⟩ :=
    exists_real_density_of_strongDual T hM hT_le Complex.reCLM (fun z ↦ Complex.abs_re_le_norm z)
  obtain ⟨g_im, hgim_meas, hgim_bd, hgim_int⟩ :=
    exists_real_density_of_strongDual T hM hT_le Complex.imCLM (fun z ↦ Complex.abs_im_le_norm z)
  let h_g : UnitAddCircle → ℂ := fun s ↦ (g_re s : ℂ) + (g_im s : ℂ) * I
  have hhg_meas : Measurable h_g :=
    (Complex.continuous_ofReal.measurable.comp hgre_meas).add
      ((Complex.continuous_ofReal.measurable.comp hgim_meas).mul measurable_const)
  have hhg_bd : ∀ s, ‖h_g s‖ ≤ 2 * M := fun s ↦ by
    have hre : (h_g s).re = g_re s := by simp [h_g]
    have him : (h_g s).im = g_im s := by simp [h_g]
    calc ‖h_g s‖ ≤ |(h_g s).re| + |(h_g s).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |g_re s| + |g_im s| := by rw [hre, him]
      _ ≤ M + M := add_le_add (hgre_bd s) (hgim_bd s)
      _ = 2 * M := by ring
  have hf_int : ∀ f : Lp ℂ 1 (volume : Measure UnitAddCircle), Integrable f volume := fun f ↦
    memLp_one_iff_integrable.mp (Lp.memLp f)
  have hmul_int : ∀ f : Lp ℂ 1 (volume : Measure UnitAddCircle),
      Integrable (fun s ↦ f s * h_g s) := fun f ↦ by
    have h1 : Integrable (fun s ↦ ‖f s‖) := (hf_int f).norm
    refine Integrable.mono' (h1.const_mul (2 * M))
      ((Lp.aestronglyMeasurable f).mul hhg_meas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [norm_mul, mul_comm (2 * M)]
    exact mul_le_mul_of_nonneg_left (hhg_bd s) (norm_nonneg _)
  let S_lin : Lp ℂ 1 (volume : Measure UnitAddCircle) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ s : UnitAddCircle, f s * h_g s
      map_add' := fun f g ↦ by
        rw [← integral_add (hmul_int f) (hmul_int g)]
        refine integral_congr_ae ((Lp.coeFn_add f g).mono fun s hs ↦ ?_)
        change (f + g) s * h_g s = f s * h_g s + g s * h_g s
        rw [hs, Pi.add_apply, add_mul]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ((Lp.coeFn_smul c f).mono fun s hs ↦ ?_)
        change (c • f) s * h_g s = c * (f s * h_g s)
        rw [hs, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have hS_bd : ∀ f : Lp ℂ 1 (volume : Measure UnitAddCircle),
      ‖S_lin f‖ ≤ (2 * M) * ‖f‖ := fun f ↦ by
    calc ‖∫ s : UnitAddCircle, f s * h_g s‖
        ≤ ∫ s : UnitAddCircle, ‖f s * h_g s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s : UnitAddCircle, (2 * M) * ‖f s‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hf_int f).norm.const_mul (2 * M)) (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [norm_mul, mul_comm (2 * M)]
          exact mul_le_mul_of_nonneg_left (hhg_bd s) (norm_nonneg _)
      _ = (2 * M) * ∫ s : UnitAddCircle, ‖f s‖ := integral_const_mul _ _
      _ = (2 * M) * ‖f‖ := by rw [norm_Lp_one_eq_integral_norm]
  let S : StrongDual ℂ (Lp ℂ 1 (volume : Measure UnitAddCircle)) := S_lin.mkContinuous (2 * M) hS_bd
  have hST_simple : ∀ f : Lp.simpleFunc ℂ 1 (volume : Measure UnitAddCircle),
      S (f : Lp ℂ 1 volume) = T (f : Lp ℂ 1 volume) := by
    intro f
    refine Lp.simpleFunc.induction (by norm_num) (by norm_num) ?_ ?_ f
    · intro c A hA hμA
      have hcoe : ((Lp.simpleFunc.indicatorConst 1 hA hμA.ne c :
          Lp.simpleFunc ℂ 1 volume) : Lp ℂ 1 volume) =
          c • indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℂ) := by
        rw [Lp.simpleFunc.coe_indicatorConst]
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hμA.ne) (c := c),
          Lp.coeFn_smul c (indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℂ)),
          indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := measure_ne_top _ _) (c := (1 : ℂ))]
          with s h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hsA : s ∈ A <;> simp [hsA]
      rw [hcoe, map_smul, map_smul]
      congr 1
      have hS_ind : S (indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℂ)) = ∫ s in A, h_g s := by
        change (∫ s : UnitAddCircle,
          (indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℂ)) s * h_g s) = ∫ s in A, h_g s
        rw [← integral_indicator hA]
        refine integral_congr_ae
          ((indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := measure_ne_top _ _)
            (c := (1 : ℂ))).mono fun s hs ↦ ?_)
        dsimp only
        rw [hs]
        by_cases hsA : s ∈ A <;> simp [hsA]
      rw [hS_ind]
      have hhg_intA : IntegrableOn h_g A volume :=
        (Integrable.of_bound hhg_meas.aestronglyMeasurable (2 * M)
          (Filter.Eventually.of_forall hhg_bd)).integrableOn
      apply Complex.ext
      · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hhg_intA]
        simpa [h_g] using hgre_int A hA
      · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hhg_intA]
        simpa [h_g] using hgim_int A hA
    · intro f₁ f₂ hf₁ hf₂ _ h1 h2
      rw [AddSubgroup.coe_add, map_add, map_add, h1, h2]
  have hST : ∀ f : Lp ℂ 1 (volume : Measure UnitAddCircle), S f = T f := by
    have hfun : (S : Lp ℂ 1 volume → ℂ) = T :=
      (Lp.simpleFunc.denseRange (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).equalizer
        S.continuous T.continuous (funext hST_simple)
    exact fun f ↦ congrFun hfun f
  let h₁ : UnitAddCircle → ℂ := fun s ↦ (AddCircle.toCircle s : ℂ)⁻¹ * h_g s
  have hh₁_meas : StronglyMeasurable h₁ :=
    ((continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable.inv.mul
      hhg_meas).stronglyMeasurable
  have hh₁_bd : ∀ s : UnitAddCircle, ‖h₁ s‖ ≤ 2 * M := fun s ↦ by
    dsimp only [h₁]
    rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
    exact hhg_bd s
  refine ⟨h₁, hh₁_meas, hh₁_bd, fun k ↦ ?_⟩
  let pk : Polynomial ℂ := Polynomial.X ^ k
  have hT_pk : T (ι pk) = b (k + 1) := by
    have h1 : T (ι pk) = Λ₀ ⟨ι pk, ⟨pk, rfl⟩⟩ := hT_ext ⟨ι pk, ⟨pk, rfl⟩⟩
    rw [h1]
    have h2 : Λ₀ ⟨ι pk, ⟨pk, rfl⟩⟩ = L_poly pk :=
      hL_wd _ pk (Classical.choose_spec (⟨pk, rfl⟩ : ι pk ∈ P))
    rw [h2]
    dsimp [L_poly, pk]
    have hsupp : (Polynomial.X ^ k : Polynomial ℂ).support = {k} := by
      ext j
      simp
    rw [hsupp, Finset.sum_singleton, Polynomial.coeff_X_pow_self, one_mul]
  have hS_pk : S (ι pk) = ∫ s : UnitAddCircle, (AddCircle.toCircle s : ℂ) ^ (k + 1) * h₁ s := by
    change (∫ s : UnitAddCircle, ((heval_memLp pk).toLp (evalCircle pk)) s * h_g s) = _
    refine integral_congr_ae ((heval_memLp pk).coeFn_toLp.mono fun s hs ↦ ?_)
    dsimp only
    rw [hs]
    dsimp only [evalCircle, pk, h₁]
    have hne : (AddCircle.toCircle s : ℂ) ≠ 0 := Circle.coe_ne_zero _
    rw [Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
    field_simp [hne]
  rw [← hS_pk, hST (ι pk), hT_pk]

/-! ### Section 3: Cauchy–Poisson Annulus Splitting -/

/-- Holomorphic Cauchy integral on the unit disk `C_+[h](w) = ∫ s, h s * (ζ s / (ζ s - w))`. -/
@[expose] public def cauchyPos (h : UnitAddCircle → ℂ) (w : ℂ) : ℂ :=
  ∫ s : UnitAddCircle, h s * ((AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w))

/-- Poisson integral on the unit disk `P[h](w) = ∫ s, h s * poissonKernel 0 w (ζ s)`. -/
@[expose] public def poissonInt (h : UnitAddCircle → ℂ) (w : ℂ) : ℂ :=
  ∫ s : UnitAddCircle, h s * (_root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℂ)

private lemma norm_toCircle_sub_ge (w : ℂ) (s : UnitAddCircle) :
    1 - ‖w‖ ≤ ‖(AddCircle.toCircle s : ℂ) - w‖ := by
  have h1 := norm_sub_norm_le (AddCircle.toCircle s : ℂ) w
  rw [Circle.norm_coe] at h1
  linarith

public lemma differentiableOn_cauchyPos {h : UnitAddCircle → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hh : StronglyMeasurable h) (hbd : ∀ s : UnitAddCircle, ‖h s‖ ≤ M) :
    DifferentiableOn ℂ (cauchyPos h) (ball (0 : ℂ) 1) := by
  intro w₀ hw₀
  have hw₀' : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  set ε : ℝ := (1 - ‖w₀‖) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let F : ℂ → UnitAddCircle → ℂ :=
    fun w s ↦ h s * ((AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w))
  let F' : ℂ → UnitAddCircle → ℂ :=
    fun w s ↦ h s * ((AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w) ^ 2)
  have hdist_ge : ∀ w ∈ ball w₀ ε, ∀ s : UnitAddCircle,
      ε ≤ ‖(AddCircle.toCircle s : ℂ) - w‖ := fun w hw s ↦ by
    have h2 : ‖w - w₀‖ < ε := mem_ball_iff_norm.mp hw
    have h3 := norm_sub_norm_le w w₀
    have h4 := norm_toCircle_sub_ge w s
    dsimp [ε] at h2 ⊢
    linarith
  have hne : ∀ w ∈ ball w₀ ε, ∀ s : UnitAddCircle, (AddCircle.toCircle s : ℂ) - w ≠ 0 :=
    fun w hw s ↦ norm_pos_iff.mp (hε.trans_le (hdist_ge w hw s))
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) volume := by
    filter_upwards [ball_mem_nhds w₀ hε] with w hw
    have hcont : Continuous (fun s : UnitAddCircle ↦
        (AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w)) :=
      (continuous_subtype_val.comp AddCircle.continuous_toCircle).div
        ((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub continuous_const)
        (hne w hw)
    exact hh.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hF_int : Integrable (F w₀) volume := by
    have hcont : Continuous (fun s : UnitAddCircle ↦
        (AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w₀)) :=
      (continuous_subtype_val.comp AddCircle.continuous_toCircle).div
        ((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub continuous_const)
        (hne w₀ (mem_ball_self hε))
    refine Integrable.of_bound (hh.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (M / ε)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [F]
    rw [norm_mul, norm_div, Circle.norm_coe]
    calc ‖h s‖ * (1 / ‖(AddCircle.toCircle s : ℂ) - w₀‖)
        ≤ M * (1 / ε) := mul_le_mul (hbd s)
          (one_div_le_one_div_of_le hε (hdist_ge w₀ (mem_ball_self hε) s)) (by positivity) hM
      _ = M / ε := by ring
  have hF'_meas : AEStronglyMeasurable (F' w₀) volume := by
    have hcont : Continuous (fun s : UnitAddCircle ↦
        (AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w₀) ^ 2) :=
      (continuous_subtype_val.comp AddCircle.continuous_toCircle).div
        (((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub continuous_const).pow 2)
        (fun s ↦ pow_ne_zero 2 (hne w₀ (mem_ball_self hε) s))
    exact hh.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂volume, ∀ w ∈ ball w₀ ε, ‖F' w s‖ ≤ M / ε ^ 2 :=
    Filter.Eventually.of_forall fun s w hw ↦ by
      dsimp only [F']
      rw [norm_mul, norm_div, Circle.norm_coe, norm_pow]
      have hsq : ε ^ 2 ≤ ‖(AddCircle.toCircle s : ℂ) - w‖ ^ 2 :=
        pow_le_pow_left₀ hε.le (hdist_ge w hw s) 2
      calc ‖h s‖ * (1 / ‖(AddCircle.toCircle s : ℂ) - w‖ ^ 2)
          ≤ M * (1 / ε ^ 2) := mul_le_mul (hbd s)
            (one_div_le_one_div_of_le (sq_pos_of_pos hε) hsq) (by positivity) hM
        _ = M / ε ^ 2 := by ring
  have h_diff : ∀ᵐ s ∂volume, ∀ w ∈ ball w₀ ε, HasDerivAt (F · s) (F' w s) w :=
    Filter.Eventually.of_forall fun s w hw ↦ by
      have hsub : HasDerivAt (fun u : ℂ ↦ (AddCircle.toCircle s : ℂ) - u) (-1) w :=
        (hasDerivAt_id' w).const_sub (AddCircle.toCircle s : ℂ)
      have hinv : HasDerivAt (fun u : ℂ ↦ ((AddCircle.toCircle s : ℂ) - u)⁻¹)
          (-(-1) / ((AddCircle.toCircle s : ℂ) - w) ^ 2) w :=
        hsub.inv (hne w hw s)
      have hdiv : HasDerivAt (fun u : ℂ ↦
            (AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - u))
          ((AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w) ^ 2) w := by
        have h1 := hinv.const_mul (AddCircle.toCircle s : ℂ)
        have heq : (AddCircle.toCircle s : ℂ) *
              (-(-1) / ((AddCircle.toCircle s : ℂ) - w) ^ 2) =
            (AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w) ^ 2 := by ring
        rw [heq] at h1
        simpa [div_eq_mul_inv] using h1
      exact hdiv.const_mul (h s)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hε)
    hF_meas hF_int hF'_meas h_bound (integrable_const (M / ε ^ 2)) h_diff).2
  exact hd.differentiableAt.differentiableWithinAt

private lemma integral_poissonKernel_eq_one {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ s : UnitAddCircle, _root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) = 1 := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have havg : Real.circleAverage (_root_.poissonKernel 0 w • (fun _ : ℂ ↦ (1 : ℂ))) 0 1 = 1 :=
    DiffContOnCl.circleAverage_poissonKernel_smul (E := ℂ)
      (f := fun _ : ℂ ↦ (1 : ℂ)) (c := 0) (R := 1) diffContOnCl_const hw
  have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
    (fun z : ℂ ↦ (_root_.poissonKernel 0 w z : ℂ)) 0 1
  rw [← volume_unitAddCircle_eq_haar] at hhaar
  have hhaar' : (∫ s : UnitAddCircle,
      (_root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℂ)) =
      Real.circleAverage (fun z : ℂ ↦ (_root_.poissonKernel 0 w z : ℂ)) 0 1 := by
    simpa only [Complex.ofReal_one, one_mul, add_zero] using hhaar
  have hfun : (fun z : ℂ ↦ (_root_.poissonKernel 0 w z : ℂ)) =
      _root_.poissonKernel 0 w • (fun _ : ℂ ↦ (1 : ℂ)) := by
    ext z; simp [Complex.real_smul]
  have hC : (∫ s : UnitAddCircle,
      (_root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℂ)) = 1 := by
    rw [hhaar', hfun, havg]
  have hden : ∀ s : UnitAddCircle, ‖(AddCircle.toCircle s : ℂ) - w‖ ^ 2 ≠ 0 := fun s ↦
    pow_ne_zero 2 (lt_of_lt_of_le (by linarith) (norm_toCircle_sub_ge w s)).ne'
  have hcont : Continuous (fun s : UnitAddCircle ↦
      (_root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℂ)) :=
    Complex.continuous_ofReal.comp <| by
      simp only [_root_.poissonKernel_def, sub_zero, Circle.norm_coe]
      exact (continuous_const.sub continuous_const).div
        (((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub
          continuous_const).norm.pow 2) hden
  have hint : Integrable (fun s : UnitAddCircle ↦
      (_root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℂ)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre := congrArg Complex.re hC
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hre
  simpa [Complex.reCLM_apply] using hre

public lemma norm_poissonInt_le {h : UnitAddCircle → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (_hh : StronglyMeasurable h) (hbd : ∀ s : UnitAddCircle, ‖h s‖ ≤ M)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖poissonInt h w‖ ≤ M := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpk_nn : ∀ s : UnitAddCircle,
      0 ≤ _root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) := by
    intro s
    rw [_root_.poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe]
    exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
  have hpk_cont : Continuous (fun s : UnitAddCircle ↦
      _root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ)) := by
    have hden : ∀ s : UnitAddCircle, ‖(AddCircle.toCircle s : ℂ) - w‖ ^ 2 ≠ 0 := fun s ↦
      pow_ne_zero 2 (lt_of_lt_of_le (by linarith) (norm_toCircle_sub_ge w s)).ne'
    simp only [_root_.poissonKernel_def, sub_zero, Circle.norm_coe]
    exact (continuous_const.sub continuous_const).div
      (((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub
        continuous_const).norm.pow 2) hden
  have hpk_int : Integrable (fun s : UnitAddCircle ↦
      _root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ)) :=
    hpk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ‖poissonInt h w‖
      ≤ ∫ s : UnitAddCircle,
          ‖h s * (_root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s : UnitAddCircle, M * _root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hpk_int.const_mul M) (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpk_nn s)]
        exact mul_le_mul_of_nonneg_right (hbd s) (hpk_nn s)
    _ = M * ∫ s : UnitAddCircle, _root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) :=
        integral_const_mul _ _
    _ = M := by rw [integral_poissonKernel_eq_one hw, mul_one]

/-- Exact algebraic splitting of the Poisson kernel on the unit circle:
`(poissonKernel 0 w ζ : ℂ) - ζ / (ζ - w) = (conj w * ζ) / (1 - conj w * ζ)`. -/
private lemma poissonKernel_sub_cauchyKernel {w ζ : ℂ} (hζ : ‖ζ‖ = 1) (hw : ‖w‖ < 1) :
    (_root_.poissonKernel 0 w ζ : ℂ) - ζ / (ζ - w) =
      (conj w * ζ) / (1 - conj w * ζ) := by
  have hζ_mul : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
  have hzw : ζ - w ≠ 0 := by
    intro h0; have : ζ = w := sub_eq_zero.mp h0
    rw [this] at hζ; linarith
  have hpk : (_root_.poissonKernel 0 w ζ : ℂ) =
      (1 - w * conj w) / ((ζ - w) * conj (ζ - w)) := by
    rw [_root_.poissonKernel_def, sub_zero, sub_zero, hζ, one_pow]
    push_cast
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hfac : 1 - conj w * ζ = ζ * conj (ζ - w) := by
    rw [map_sub, mul_sub, hζ_mul]; ring
  rw [hpk, hfac]
  have hconj_ne : conj (ζ - w) ≠ 0 := by
    rw [ne_eq, map_eq_zero]; exact hzw
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnum : (1 - w * conj w) * ζ - ζ * (ζ * conj (ζ - w)) = (conj w * ζ) * (ζ - w) := by
    rw [map_sub]; linear_combination -ζ * hζ_mul
  calc (1 - w * conj w) / ((ζ - w) * conj (ζ - w)) - ζ / (ζ - w)
      = ((1 - w * conj w) * ζ - ζ * (ζ * conj (ζ - w))) /
          (ζ * (ζ - w) * conj (ζ - w)) := by
        field_simp [hzw, hconj_ne, hζ_ne]
    _ = ((conj w * ζ) * (ζ - w)) / (ζ * (ζ - w) * conj (ζ - w)) := by rw [hnum]
    _ = (conj w * ζ) / (ζ * conj (ζ - w)) := by
        field_simp [hzw, hconj_ne, hζ_ne]

public lemma poissonInt_sub_cauchyPos_eq_tsum {h : UnitAddCircle → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hh : StronglyMeasurable h) (hbd : ∀ s : UnitAddCircle, ‖h s‖ ≤ M)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    poissonInt h w - cauchyPos h w =
      ∑' k : ℕ, (conj w) ^ (k + 1) *
        ∫ s : UnitAddCircle, (AddCircle.toCircle s : ℂ) ^ (k + 1) * h s := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpk_int : Integrable (fun s : UnitAddCircle ↦
      h s * (_root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℂ)) := by
    have hden : ∀ s : UnitAddCircle, ‖(AddCircle.toCircle s : ℂ) - w‖ ^ 2 ≠ 0 := fun s ↦
      pow_ne_zero 2 (lt_of_lt_of_le (by linarith) (norm_toCircle_sub_ge w s)).ne'
    have hcont : Continuous (fun s : UnitAddCircle ↦
        (_root_.poissonKernel 0 w (AddCircle.toCircle s : ℂ) : ℂ)) :=
      Complex.continuous_ofReal.comp <| by
        simp only [_root_.poissonKernel_def, sub_zero, Circle.norm_coe]
        exact (continuous_const.sub continuous_const).div
          (((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub
            continuous_const).norm.pow 2) hden
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound (hh.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (M * max C 0)
      (Filter.Eventually.of_forall fun s ↦ by
        rw [norm_mul]
        exact mul_le_mul (hbd s) ((hC s (Set.mem_univ s)).trans (le_max_left _ _))
          (norm_nonneg _) hM)
  have hcauchy_int : Integrable (fun s : UnitAddCircle ↦
      h s * ((AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w))) := by
    have hne : ∀ s : UnitAddCircle, (AddCircle.toCircle s : ℂ) - w ≠ 0 := fun s ↦
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (norm_toCircle_sub_ge w s))
    have hcont : Continuous (fun s : UnitAddCircle ↦
        (AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w)) :=
      (continuous_subtype_val.comp AddCircle.continuous_toCircle).div
        ((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub continuous_const) hne
    exact Integrable.of_bound (hh.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (M / (1 - ‖w‖)) (Filter.Eventually.of_forall fun s ↦ by
        rw [norm_mul, norm_div, Circle.norm_coe]
        calc ‖h s‖ * (1 / ‖(AddCircle.toCircle s : ℂ) - w‖)
            ≤ M * (1 / (1 - ‖w‖)) := mul_le_mul (hbd s)
              (one_div_le_one_div_of_le (by linarith) (norm_toCircle_sub_ge w s))
              (by positivity) hM
          _ = M / (1 - ‖w‖) := by ring)
  have hsub_eq : poissonInt h w - cauchyPos h w =
      ∫ s : UnitAddCircle, h s * ((conj w * (AddCircle.toCircle s : ℂ)) /
        (1 - conj w * (AddCircle.toCircle s : ℂ))) := by
    unfold poissonInt cauchyPos
    rw [← integral_sub hpk_int hcauchy_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [← mul_sub, poissonKernel_sub_cauchyKernel (Circle.norm_coe _) hw']
  let term : ℕ → UnitAddCircle → ℂ :=
    fun k s ↦ (conj w) ^ (k + 1) * ((AddCircle.toCircle s : ℂ) ^ (k + 1) * h s)
  have hsum_pt : ∀ s : UnitAddCircle,
      HasSum (fun k ↦ term k s)
        (h s * ((conj w * (AddCircle.toCircle s : ℂ)) /
          (1 - conj w * (AddCircle.toCircle s : ℂ)))) := fun s ↦ by
    set q : ℂ := conj w * (AddCircle.toCircle s : ℂ)
    have hq : ‖q‖ < 1 := by
      dsimp only [q]; rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]; exact hw'
    have hg := ((hasSum_geometric_of_norm_lt_one hq).mul_left q).mul_left (h s)
    refine hg.congr_fun fun k ↦ ?_
    dsimp only [term, q]
    rw [pow_succ', mul_pow]
    ring
  have hterm_int : ∀ k : ℕ, Integrable (term k) volume := fun k ↦ by
    have hcont : Continuous (fun s : UnitAddCircle ↦ (AddCircle.toCircle s : ℂ) ^ (k + 1)) :=
      (continuous_subtype_val.comp AddCircle.continuous_toCircle).pow (k + 1)
    refine Integrable.of_bound
      ((continuous_const.aestronglyMeasurable).mul
        (hcont.aestronglyMeasurable.mul hh.aestronglyMeasurable))
      (‖w‖ ^ (k + 1) * M) (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, norm_pow, Circle.norm_coe, one_pow,
      one_mul]
    exact mul_le_mul_of_nonneg_left (hbd s) (by positivity)
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ s : UnitAddCircle, ‖term k s‖) := by
    have hdom : Summable (fun k : ℕ ↦ ‖w‖ ^ (k + 1) * M) := by
      simpa [pow_succ'] using
        ((summable_geometric_of_lt_one (norm_nonneg w) hw').mul_left ‖w‖).mul_right M
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hdom
    have hle : (∫ s : UnitAddCircle, ‖term k s‖) ≤ ∫ _s : UnitAddCircle, ‖w‖ ^ (k + 1) * M := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [term]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, norm_pow, Circle.norm_coe, one_pow,
        one_mul]
      exact mul_le_mul_of_nonneg_left (hbd s) (by positivity)
    have hvol1 : (volume (Set.univ : Set UnitAddCircle)).toReal = 1 := by
      rw [volume_unitAddCircle_eq_haar]; simp
    simpa [integral_const, measureReal_def, hvol1] using hle
  have htsum_eq := (hasSum_integral_of_summable_integral_norm hterm_int hsum_norm).tsum_eq
  rw [hsub_eq]
  calc (∫ s : UnitAddCircle, h s * ((conj w * (AddCircle.toCircle s : ℂ)) /
          (1 - conj w * (AddCircle.toCircle s : ℂ))))
      = ∫ s : UnitAddCircle, ∑' k : ℕ, term k s := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ (hsum_pt s).tsum_eq.symm)
    _ = ∑' k : ℕ, ∫ s : UnitAddCircle, term k s := htsum_eq.symm
    _ = ∑' k : ℕ, (conj w) ^ (k + 1) *
          ∫ s : UnitAddCircle, (AddCircle.toCircle s : ℂ) ^ (k + 1) * h s := by
        refine tsum_congr fun k ↦ integral_const_mul _ _

/-- Relation between `(2πi)⁻¹ ∮_{|z|=r} g(z) dz` and the `UnitAddCircle` Haar integral
`∫ t, (r * ζ t) * g (r * ζ t)`. -/
private lemma two_pi_I_inv_circleIntegral_eq_unitAddCircle {r : ℝ} (g : ℂ → ℂ) :
    ((2 * Real.pi * I : ℂ)⁻¹) * (∮ z in C(0, r), g z) =
      ∫ t : UnitAddCircle, ((r : ℂ) * (AddCircle.toCircle t : ℂ)) *
        g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := by
  have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
    (fun z : ℂ ↦ z * g z) 0 r
  rw [← volume_unitAddCircle_eq_haar] at hhaar
  simp only [add_zero] at hhaar
  rw [hhaar, Real.circleAverage_def, circleIntegral]
  simp only [deriv_circleMap, smul_eq_mul]
  have hrew : (fun θ : ℝ ↦ circleMap 0 r θ * I * g (circleMap 0 r θ)) =
      fun θ ↦ I * (circleMap 0 r θ * g (circleMap 0 r θ)) := by
    ext θ; ring
  rw [hrew, intervalIntegral.integral_const_mul, Complex.real_smul]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [h2pi, Complex.I_ne_zero]

/-- Laurent expansion of the outer Cauchy integral
`Q_neg w = -((2πi)⁻¹ ∮_{|z|=r₀'} (z - w)⁻¹ Q(z) dz)` for `r₀' < ‖w‖`. -/
private lemma qNeg_eq_tsum {r₀' B_Q : ℝ} (hr₀' : 0 < r₀') {Q : ℂ → ℂ}
    (hQ_cont : ContinuousOn Q (sphere (0 : ℂ) r₀'))
    (hQ_bd : ∀ t : UnitAddCircle, ‖Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ))‖ ≤ B_Q)
    {w : ℂ} (hw0 : r₀' < ‖w‖) :
    -((2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(0, r₀'), (z - w)⁻¹ • Q z) =
      ∑' k : ℕ, w⁻¹ ^ (k + 1) * ((r₀' : ℂ) ^ (k + 1) * ∫ t : UnitAddCircle,
        Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ (k + 1)) := by
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (hr₀'.trans hw0)
  have hQ_sph_mem : ∀ t : UnitAddCircle,
      (r₀' : ℂ) * (AddCircle.toCircle t : ℂ) ∈ sphere (0 : ℂ) r₀' := fun t ↦ by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀'.le,
      Circle.norm_coe, mul_one]
  have hQ_cont_t : Continuous (fun t : UnitAddCircle ↦
      Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ))) :=
    hQ_cont.comp_continuous
      (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)) hQ_sph_mem
  have hQneg_int : -((2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(0, r₀'), (z - w)⁻¹ • Q z) =
      ∫ t : UnitAddCircle, Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) *
        (((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) /
          (w - (r₀' : ℂ) * (AddCircle.toCircle t : ℂ))) := by
    rw [two_pi_I_inv_circleIntegral_eq_unitAddCircle (fun z ↦ (z - w)⁻¹ • Q z), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    set ζ : ℂ := (r₀' : ℂ) * (AddCircle.toCircle t : ℂ)
    have hneg : ζ - w = -(w - ζ) := by ring
    rw [smul_eq_mul, hneg, inv_neg]
    ring
  let term_neg : ℕ → UnitAddCircle → ℂ := fun k t ↦
    w⁻¹ ^ (k + 1) * ((r₀' : ℂ) ^ (k + 1) *
      (Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ (k + 1)))
  have hsum_pt : ∀ t : UnitAddCircle, HasSum (fun k ↦ term_neg k t)
      (Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) *
        (((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) /
          (w - (r₀' : ℂ) * (AddCircle.toCircle t : ℂ)))) := fun t ↦ by
    set q : ℂ := (r₀' : ℂ) * (AddCircle.toCircle t : ℂ) * w⁻¹
    have hq_lt : ‖q‖ < 1 := by
      dsimp only [q]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀'.le,
        Circle.norm_coe, mul_one, norm_inv, ← div_eq_mul_inv, div_lt_one (hr₀'.trans hw0)]
      exact hw0
    have hden_ne : w - (r₀' : ℂ) * (AddCircle.toCircle t : ℂ) ≠ 0 := fun h0 ↦ by
      have h1 : w = (r₀' : ℂ) * (AddCircle.toCircle t : ℂ) := sub_eq_zero.mp h0
      have h2 : ‖w‖ = r₀' := by
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀'.le,
          Circle.norm_coe, mul_one]
      linarith
    have h1mq_ne : 1 - q ≠ 0 := fun h0 ↦ by
      have : ‖q‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    have hlim_eq : Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) * (q * (1 - q)⁻¹) =
        Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) *
          (((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) /
            (w - (r₀' : ℂ) * (AddCircle.toCircle t : ℂ))) := by
      congr 1
      dsimp only [q]
      field_simp [hw_ne, hden_ne, h1mq_ne]
    have hg := ((hasSum_geometric_of_norm_lt_one hq_lt).mul_left q).mul_left
      (Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)))
    rw [hlim_eq] at hg
    refine hg.congr_fun fun k ↦ ?_
    dsimp only [term_neg, q]
    rw [pow_succ', mul_pow, mul_pow]
    ring
  have hterm_int : ∀ k : ℕ, Integrable (term_neg k) volume := fun k ↦ by
    have hcont : Continuous (term_neg k) :=
      continuous_const.mul (continuous_const.mul
        (hQ_cont_t.mul ((continuous_subtype_val.comp AddCircle.continuous_toCircle).pow (k + 1))))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ t : UnitAddCircle, ‖term_neg k t‖) := by
    have hrw_lt : r₀' / ‖w‖ < 1 := (div_lt_one (hr₀'.trans hw0)).mpr hw0
    have hdom : Summable (fun k : ℕ ↦ (r₀' / ‖w‖) ^ (k + 1) * B_Q) := by
      simpa [pow_succ'] using
        ((summable_geometric_of_lt_one (by positivity) hrw_lt).mul_left (r₀' / ‖w‖)).mul_right B_Q
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hdom
    have hle : (∫ t : UnitAddCircle, ‖term_neg k t‖) ≤
        ∫ _t : UnitAddCircle, (r₀' / ‖w‖) ^ (k + 1) * B_Q := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [term_neg]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr₀'.le, norm_pow, Circle.norm_coe, one_pow, mul_one,
        div_pow, inv_pow, ← div_eq_inv_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (hQ_bd t) (by positivity)
    have hvol1 : (volume (Set.univ : Set UnitAddCircle)).toReal = 1 := by
      rw [volume_unitAddCircle_eq_haar]; simp
    simpa [integral_const, measureReal_def, hvol1] using hle
  have htsum_eq := (hasSum_integral_of_summable_integral_norm hterm_int hsum_norm).tsum_eq
  rw [hQneg_int]
  calc (∫ t : UnitAddCircle, Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) *
          (((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) /
            (w - (r₀' : ℂ) * (AddCircle.toCircle t : ℂ))))
      = ∫ t : UnitAddCircle, ∑' k : ℕ, term_neg k t :=
        integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (hsum_pt t).tsum_eq.symm)
    _ = ∑' k : ℕ, ∫ t : UnitAddCircle, term_neg k t := htsum_eq.symm
    _ = ∑' k : ℕ, w⁻¹ ^ (k + 1) * ((r₀' : ℂ) ^ (k + 1) * ∫ t : UnitAddCircle,
          Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ (k + 1)) := by
        refine tsum_congr fun k ↦ ?_
        dsimp only [term_neg]
        rw [integral_const_mul, integral_const_mul]

/-- Holomorphic outer-annulus splitting `F_plus` matching `Q - Q_neg` on `{r₀' < ‖w‖ < 1}`. -/
private lemma exists_fplus_of_annulus {r_out r₀' r₁ : ℝ}
    (hrout : 0 < r_out) (h01 : r_out < r₀') (h12 : r₀' < r₁) (h21 : r₁ < 1)
    {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r_out)) :
    ∃ F_plus : ℂ → ℂ, DifferentiableOn ℂ F_plus (ball (0 : ℂ) 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, r₁ ≤ ‖w‖ →
        F_plus w = Q w + (2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(0, r₀'), (z - w)⁻¹ • Q z := by
  have hr₀' : 0 < r₀' := hrout.trans h01
  have hr₁ : 0 < r₁ := hr₀'.trans h12
  let A : Set ℂ := ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r_out
  have hA_open : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hQ_cont_A : ContinuousOn Q A := hQ.continuousOn
  have hsph_r₀'_sub : sphere (0 : ℂ) r₀' ⊆ A := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_ball_zero_iff.mpr (by linarith), fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
  have hsph_r₁_sub : sphere (0 : ℂ) r₁ ⊆ A := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_ball_zero_iff.mpr (by linarith), fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
  have hQ_ci_r₀' : CircleIntegrable Q 0 r₀' :=
    (hQ_cont_A.mono hsph_r₀'_sub).circleIntegrable hr₀'.le
  have hQ_ci_r₁ : CircleIntegrable Q 0 r₁ :=
    (hQ_cont_A.mono hsph_r₁_sub).circleIntegrable hr₁.le
  let Q_neg : ℂ → ℂ := fun w ↦ -((2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(0, r₀'), (z - w)⁻¹ • Q z)
  let F_in : ℂ → ℂ := fun w ↦ (2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(0, r₁), (z - w)⁻¹ • Q z
  let F_plus : ℂ → ℂ := fun w ↦ if ‖w‖ < r₁ then F_in w else Q w - Q_neg w
  have hannulus : ∀ w : ℂ, r₀' < ‖w‖ → ‖w‖ < r₁ → F_in w = Q w - Q_neg w := by
    intro w hw0 hw1
    have hwA : w ∈ A := ⟨mem_ball_zero_iff.mpr (hw1.trans h21),
      fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
    have hcl_sub : closedBall (0 : ℂ) r₁ \ ball (0 : ℂ) r₀' ⊆ A := fun z hz ↦ by
      have h1 : ‖z‖ ≤ r₁ := mem_closedBall_zero_iff.mp hz.1
      have h2 : r₀' ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2)
      exact ⟨mem_ball_zero_iff.mpr (h1.trans_lt h21),
        fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
    have hds_cont : ContinuousOn (dslope Q w) (closedBall (0 : ℂ) r₁ \ ball (0 : ℂ) r₀') := by
      have hopen : IsOpen (ball (0 : ℂ) r₁ \ closedBall (0 : ℂ) r₀') :=
        isOpen_ball.sdiff isClosed_closedBall
      have hw_nhds : closedBall (0 : ℂ) r₁ \ ball (0 : ℂ) r₀' ∈ 𝓝 w := by
        refine Filter.mem_of_superset (hopen.mem_nhds
          ⟨mem_ball_zero_iff.mpr hw1, fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩) ?_
        intro z hz
        exact ⟨ball_subset_closedBall hz.1, fun hb ↦ hz.2 (ball_subset_closedBall hb)⟩
      exact (continuousOn_dslope hw_nhds).mpr
        ⟨hQ_cont_A.mono hcl_sub, hQ.differentiableAt (hA_open.mem_nhds hwA)⟩
    have hint_eq := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      hr₀' h12.le (Set.countable_singleton w) hds_cont (fun z hz ↦ by
        have hzw : z ≠ w := hz.2
        have hzA : z ∈ A := hcl_sub ⟨ball_subset_closedBall hz.1.1,
          fun hb ↦ hz.1.2 (ball_subset_closedBall hb)⟩
        exact (differentiableAt_dslope_of_ne hzw).mpr (hQ.differentiableAt (hA_open.mem_nhds hzA)))
    have hds_sph : ∀ r : ℝ, 0 < r → ‖w‖ ≠ r → sphere (0 : ℂ) r ⊆ A →
        (∮ z in C(0, r), dslope Q w z) =
          (∮ z in C(0, r), (z - w)⁻¹ • Q z) - (∮ z in C(0, r), (z - w)⁻¹ • Q w) := by
      intro r hr hwr hsph
      have hne_sph : ∀ z ∈ sphere (0 : ℂ) r, z ≠ w := fun z hz hzw ↦ by
        rw [mem_sphere_zero_iff_norm, hzw] at hz; exact hwr hz
      have hFeq : Set.EqOn (dslope Q w) (fun z ↦ (z - w)⁻¹ • Q z - (z - w)⁻¹ • Q w)
          (sphere 0 r) := fun z hz ↦ by
        dsimp only
        rw [dslope_of_ne Q (hne_sph z hz), slope_def_module, smul_sub]
      have hc' : ContinuousOn (fun z : ℂ ↦ (z - w)⁻¹) (sphere 0 r) :=
        (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ sub_ne_zero.mpr (hne_sph z hz)
      have hci1 : CircleIntegrable (fun z : ℂ ↦ (z - w)⁻¹ • Q z) 0 r :=
        (hc'.smul (hQ_cont_A.mono hsph)).circleIntegrable hr.le
      have hci2 : CircleIntegrable (fun z : ℂ ↦ (z - w)⁻¹ • Q w) 0 r :=
        (hc'.smul continuousOn_const).circleIntegrable hr.le
      rw [circleIntegral.integral_congr hr.le hFeq, circleIntegral.integral_sub hci1 hci2]
    have hconst_r₁ : (∮ z in C(0, r₁), (z - w)⁻¹ • Q w) = (2 * Real.pi * I : ℂ) * Q w := by
      rw [circleIntegral.integral_smul_const,
        circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr hw1), smul_eq_mul]
    have hconst_r₀' : (∮ z in C(0, r₀'), (z - w)⁻¹ • Q w) = 0 := by
      have hne_cb : ∀ z ∈ closedBall (0 : ℂ) r₀', z - w ≠ 0 := fun z hz h0 ↦ by
        have h1 : ‖z‖ ≤ r₀' := mem_closedBall_zero_iff.mp hz
        have h2 : z = w := sub_eq_zero.mp h0
        rw [h2] at h1; linarith
      refine DiffContOnCl.circleIntegral_eq_zero hr₀'.le ⟨?_, ?_⟩
      · exact ((differentiableOn_id.sub (differentiableOn_const w)).inv
          fun z hz ↦ hne_cb z (ball_subset_closedBall hz)).smul (differentiableOn_const (Q w))
      · rw [closure_ball 0 hr₀'.ne']
        exact ((continuousOn_id.sub continuousOn_const).inv₀ hne_cb).smul continuousOn_const
    rw [hds_sph r₁ hr₁ hw1.ne hsph_r₁_sub, hds_sph r₀' hr₀' hw0.ne' hsph_r₀'_sub,
      hconst_r₁, hconst_r₀', sub_zero] at hint_eq
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul := congrArg ((2 * Real.pi * I : ℂ)⁻¹ * ·) hint_eq
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul] at hmul
    dsimp only [F_in, Q_neg]
    linear_combination hmul
  have hFin_diff : ∀ w : ℂ, ‖w‖ < r₁ → DifferentiableAt ℂ F_in w := fun w hw ↦ by
    have hw' : w ∉ sphere (0 : ℂ) |r₁| := fun h ↦ by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr₁] at h; linarith
    exact ((Complex.hasDerivAt_circleIntegral_sub_inv_smul hQ_ci_r₁ hw').const_mul
      ((2 * Real.pi * I : ℂ)⁻¹)).differentiableAt
  have hQneg_diff : ∀ w : ℂ, r₀' < ‖w‖ → DifferentiableAt ℂ Q_neg w := fun w hw ↦ by
    have hw' : w ∉ sphere (0 : ℂ) |r₀'| := fun h ↦ by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr₀'] at h; linarith
    exact (((Complex.hasDerivAt_circleIntegral_sub_inv_smul hQ_ci_r₀' hw').const_mul
      ((2 * Real.pi * I : ℂ)⁻¹)).neg).differentiableAt
  refine ⟨F_plus, ?_, fun w _ hwr₁ ↦ by
    dsimp only [F_plus, Q_neg]; simp only [not_lt.mpr hwr₁, ↓reduceIte]; ring⟩
  intro w hw
  by_cases hwr : ‖w‖ < r₁
  · have hev : F_plus =ᶠ[𝓝 w] F_in := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hwr)] with u hu
      have hu' : ‖u‖ < r₁ := mem_ball_zero_iff.mp hu
      dsimp only [F_plus]; simp [hu']
    exact ((hFin_diff w hwr).congr_of_eventuallyEq hev).differentiableWithinAt
  · push Not at hwr
    have hw0 : r₀' < ‖w‖ := h12.trans_le hwr
    let U : Set ℂ := ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r₀'
    have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
    have hwU : w ∈ U := ⟨hw, fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
    have hev : F_plus =ᶠ[𝓝 w] fun u ↦ Q u - Q_neg u := by
      filter_upwards [hU_open.mem_nhds hwU] with u hu
      have hu0 : r₀' < ‖u‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hu.2)
      dsimp only [F_plus]
      by_cases hu1 : ‖u‖ < r₁
      · simp only [hu1, ↓reduceIte]; exact hannulus u hu0 hu1
      · simp only [hu1, ↓reduceIte]
    have hwA : w ∈ A := ⟨hw, fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
    have hsub_diff : DifferentiableAt ℂ (fun u ↦ Q u - Q_neg u) w :=
      (hQ.differentiableAt (hA_open.mem_nhds hwA)).sub (hQneg_diff w hw0)
    exact (hsub_diff.congr_of_eventuallyEq hev).differentiableWithinAt

/-- **Cauchy–Poisson Annulus Splitting Theorem**: given `Q` holomorphic on the outer annulus
`{r_out < ‖z‖ < 1}` (`0 < r_out < r₀' < r₁ < 1`) and a bounded measurable boundary function `h₁`
matching the negative Laurent moments of `Q` on `|z| = r₀'`, there exists `F` holomorphic on
`ball 0 1` and `C_tail ≥ 0` such that `‖Q w - F w‖ ≤ M + C_tail * (1 - ‖w‖ ^ 2)` for all
`w ∈ ball 0 1` with `r₁ ≤ ‖w‖`. -/
public theorem exists_holomorphic_correction_of_annulus {r_out r₀' r₁ M : ℝ}
    (hrout : 0 < r_out) (h01 : r_out < r₀') (h12 : r₀' < r₁) (h21 : r₁ < 1) (hM : 0 ≤ M)
    {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r_out))
    {h₁ : UnitAddCircle → ℂ} (hh₁ : StronglyMeasurable h₁) (hh₁_bd : ∀ s, ‖h₁ s‖ ≤ M)
    (hmom : ∀ k : ℕ, ∫ s : UnitAddCircle, (AddCircle.toCircle s : ℂ) ^ (k + 1) * h₁ s =
      (r₀' : ℂ) ^ (k + 1) * ∫ t : UnitAddCircle,
        Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ (k + 1)) :
    ∃ (F : ℂ → ℂ) (C_tail : ℝ), 0 ≤ C_tail ∧
      DifferentiableOn ℂ F (ball (0 : ℂ) 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, r₁ ≤ ‖w‖ → ‖Q w - F w‖ ≤ M + C_tail * (1 - ‖w‖ ^ 2) := by
  have hr₀' : 0 < r₀' := hrout.trans h01
  have hr₁ : 0 < r₁ := hr₀'.trans h12
  let A : Set ℂ := ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r_out
  have hQ_cont_A : ContinuousOn Q A := hQ.continuousOn
  have hsph_r₀'_sub : sphere (0 : ℂ) r₀' ⊆ A := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_ball_zero_iff.mpr (by linarith), fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
  let Q_neg : ℂ → ℂ := fun w ↦ -((2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(0, r₀'), (z - w)⁻¹ • Q z)
  obtain ⟨F_plus, hFplus_diff, hFplus_out⟩ := exists_fplus_of_annulus hrout h01 h12 h21 hQ
  obtain ⟨B₀, hB₀⟩ :=
    (isCompact_sphere (0 : ℂ) r₀').exists_bound_of_continuousOn (hQ_cont_A.mono hsph_r₀'_sub)
  let B_Q : ℝ := max B₀ 0
  have hBQ_nn : 0 ≤ B_Q := le_max_right _ _
  have hQ_sph_mem : ∀ t : UnitAddCircle,
      (r₀' : ℂ) * (AddCircle.toCircle t : ℂ) ∈ sphere (0 : ℂ) r₀' := fun t ↦ by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀'.le,
      Circle.norm_coe, mul_one]
  have hQ_bd : ∀ t : UnitAddCircle, ‖Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ))‖ ≤ B_Q :=
    fun t ↦ (hB₀ _ (hQ_sph_mem t)).trans (le_max_left _ _)
  let b : ℕ → ℂ := fun k ↦ (r₀' : ℂ) ^ k * ∫ t : UnitAddCircle,
    Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ k
  have hb_bd : ∀ k : ℕ, ‖b k‖ ≤ B_Q * r₀' ^ k := fun k ↦ by
    dsimp only [b]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀'.le, mul_comm B_Q]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr₀'.le k)
    calc ‖∫ t : UnitAddCircle, Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) *
            (AddCircle.toCircle t : ℂ) ^ k‖
        ≤ ∫ t : UnitAddCircle, ‖Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) *
            (AddCircle.toCircle t : ℂ) ^ k‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _t : UnitAddCircle, B_Q := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]; exact hQ_bd t
      _ = B_Q := by simp [integral_const, measureReal_def]
  let F : ℂ → ℂ := fun w ↦ F_plus w - cauchyPos h₁ w
  have hq₀_nn : 0 ≤ r₀' / r₁ := by positivity
  have hq₀_lt1 : r₀' / r₁ < 1 := (div_lt_one hr₁).mpr h12
  have hsum_tail : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) * (r₀' / r₁) ^ (k + 1))) := by
    have hnorm_lt : ‖r₀' / r₁‖ < 1 := by rw [Real.norm_of_nonneg hq₀_nn]; exact hq₀_lt1
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * (r₀' / r₁) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_lt
    refine (h1.comp_injective Nat.succ_injective).congr fun k ↦ ?_
    simp [Nat.cast_add]
  let C_tail : ℝ := B_Q * ∑' k : ℕ, ((k + 1 : ℝ) * (r₀' / r₁) ^ (k + 1))
  have hCtail_nn : 0 ≤ C_tail := mul_nonneg hBQ_nn (tsum_nonneg fun k ↦ by positivity)
  refine ⟨F, C_tail, hCtail_nn, hFplus_diff.sub (differentiableOn_cauchyPos hM hh₁ hh₁_bd), ?_⟩
  intro w hw hwr₁
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw0 : r₀' < ‖w‖ := h12.trans_le hwr₁
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (hr₁.trans_le hwr₁)
  have hFp_eq : F_plus w = Q w - Q_neg w := by
    rw [hFplus_out w hw hwr₁]; dsimp only [Q_neg]; ring
  have hQF_eq : Q w - F w = poissonInt h₁ w + (Q_neg w - (poissonInt h₁ w - cauchyPos h₁ w)) := by
    dsimp only [F]; rw [hFp_eq]; ring
  have hpc_eq : poissonInt h₁ w - cauchyPos h₁ w = ∑' k : ℕ, (conj w) ^ (k + 1) * b (k + 1) := by
    rw [poissonInt_sub_cauchyPos_eq_tsum hM hh₁ hh₁_bd hw]
    exact tsum_congr fun k ↦ by rw [hmom k]
  have hsum_pos_w : Summable (fun k : ℕ ↦ w⁻¹ ^ (k + 1) * b (k + 1)) := by
    have hdom : Summable (fun k : ℕ ↦ B_Q * (r₀' / r₁) ^ (k + 1)) := by
      simpa [pow_succ'] using
        ((summable_geometric_of_lt_one hq₀_nn hq₀_lt1).mul_left (r₀' / r₁)).mul_left B_Q
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    rw [norm_mul, norm_pow, norm_inv]
    have hinv : ‖w‖⁻¹ ≤ r₁⁻¹ := inv_anti₀ hr₁ hwr₁
    calc ‖w‖⁻¹ ^ (k + 1) * ‖b (k + 1)‖
        ≤ r₁⁻¹ ^ (k + 1) * (B_Q * r₀' ^ (k + 1)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hinv _) (hb_bd (k + 1))
            (norm_nonneg _) (by positivity)
      _ = B_Q * (r₀' / r₁) ^ (k + 1) := by rw [div_pow, inv_pow]; ring
  have hsum_conj_w : Summable (fun k : ℕ ↦ (conj w) ^ (k + 1) * b (k + 1)) := by
    have hr₀'_lt1 : r₀' < 1 := h12.trans h21
    have hdom : Summable (fun k : ℕ ↦ B_Q * r₀' ^ (k + 1)) := by
      simpa [pow_succ'] using
        ((summable_geometric_of_lt_one hr₀'.le hr₀'_lt1).mul_left r₀').mul_left B_Q
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_conj]
    calc ‖w‖ ^ (k + 1) * ‖b (k + 1)‖
        ≤ 1 * (B_Q * r₀' ^ (k + 1)) :=
          mul_le_mul (pow_le_one₀ (norm_nonneg w) hw1.le) (hb_bd (k + 1))
            (norm_nonneg _) zero_le_one
      _ = B_Q * r₀' ^ (k + 1) := one_mul _
  have hQneg_eq : Q_neg w = ∑' k : ℕ, w⁻¹ ^ (k + 1) * b (k + 1) :=
    qNeg_eq_tsum hr₀' (hQ_cont_A.mono hsph_r₀'_sub) hQ_bd hw0
  have hdiff_tsum : Q_neg w - (poissonInt h₁ w - cauchyPos h₁ w) =
      ∑' k : ℕ, (w⁻¹ ^ (k + 1) - (conj w) ^ (k + 1)) * b (k + 1) := by
    rw [hQneg_eq, hpc_eq, ← hsum_pos_w.tsum_sub hsum_conj_w]
    exact tsum_congr fun k ↦ (sub_mul _ _ _).symm
  have h1_sub_pow : ∀ k : ℕ, 1 - (‖w‖ ^ 2) ^ (k + 1) ≤ (k + 1 : ℝ) * (1 - ‖w‖ ^ 2) := fun k ↦ by
    have hx0 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
    have hx1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow_le : (‖w‖ ^ 2) ^ (k + 1) ≤ 1 := pow_le_one₀ hx0 hx1
      have hstep : 1 - (‖w‖ ^ 2) ^ (k + 1 + 1) =
          (1 - (‖w‖ ^ 2) ^ (k + 1)) + (‖w‖ ^ 2) ^ (k + 1) * (1 - ‖w‖ ^ 2) := by
        rw [pow_succ]; ring
      rw [hstep]
      have hmul : (‖w‖ ^ 2) ^ (k + 1) * (1 - ‖w‖ ^ 2) ≤ 1 * (1 - ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hpow_le (by linarith)
      push_cast; linarith
  have hterm_bd : ∀ k : ℕ, ‖(w⁻¹ ^ (k + 1) - (conj w) ^ (k + 1)) * b (k + 1)‖ ≤
      (B_Q * ((k + 1 : ℝ) * (r₀' / r₁) ^ (k + 1))) * (1 - ‖w‖ ^ 2) := fun k ↦ by
    have hwc : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hconj_eq : conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) * w⁻¹ := by
      field_simp [hw_ne]; linear_combination hwc
    have hsub_eq : w⁻¹ ^ (k + 1) - (conj w) ^ (k + 1) =
        ((1 - (‖w‖ ^ 2) ^ (k + 1) : ℝ) : ℂ) * w⁻¹ ^ (k + 1) := by
      rw [hconj_eq, mul_pow]
      push_cast
      ring
    have hnn_sub : 0 ≤ 1 - (‖w‖ ^ 2) ^ (k + 1) := by
      have : (‖w‖ ^ 2) ^ (k + 1) ≤ 1 := pow_le_one₀ (sq_nonneg _) (by nlinarith [norm_nonneg w])
      linarith
    have hinv : ‖w‖⁻¹ ≤ r₁⁻¹ := inv_anti₀ hr₁ hwr₁
    rw [hsub_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn_sub,
      norm_pow, norm_inv]
    have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    calc (1 - (‖w‖ ^ 2) ^ (k + 1)) * ‖w‖⁻¹ ^ (k + 1) * ‖b (k + 1)‖
        ≤ ((k + 1 : ℝ) * (1 - ‖w‖ ^ 2)) * r₁⁻¹ ^ (k + 1) * (B_Q * r₀' ^ (k + 1)) := by
          refine mul_le_mul (mul_le_mul (h1_sub_pow k)
            (pow_le_pow_left₀ (by positivity) hinv _) (by positivity)
            (mul_nonneg (by positivity) h1w))
            (hb_bd (k + 1)) (norm_nonneg _) (by positivity)
      _ = (B_Q * ((k + 1 : ℝ) * (r₀' / r₁) ^ (k + 1))) * (1 - ‖w‖ ^ 2) := by
          rw [div_pow, inv_pow]; ring
  have hsum_rhs : Summable (fun k : ℕ ↦
      (B_Q * ((k + 1 : ℝ) * (r₀' / r₁) ^ (k + 1))) * (1 - ‖w‖ ^ 2)) :=
    (hsum_tail.mul_left B_Q).mul_right (1 - ‖w‖ ^ 2)
  have hsum_diff_norm : Summable (fun k : ℕ ↦
      ‖(w⁻¹ ^ (k + 1) - (conj w) ^ (k + 1)) * b (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hsum_rhs
  have htail_bd : ‖Q_neg w - (poissonInt h₁ w - cauchyPos h₁ w)‖ ≤ C_tail * (1 - ‖w‖ ^ 2) := by
    rw [hdiff_tsum]
    calc ‖∑' k : ℕ, (w⁻¹ ^ (k + 1) - (conj w) ^ (k + 1)) * b (k + 1)‖
        ≤ ∑' k : ℕ, ‖(w⁻¹ ^ (k + 1) - (conj w) ^ (k + 1)) * b (k + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_diff_norm
      _ ≤ ∑' k : ℕ, (B_Q * ((k + 1 : ℝ) * (r₀' / r₁) ^ (k + 1))) * (1 - ‖w‖ ^ 2) :=
          hsum_diff_norm.tsum_le_tsum hterm_bd hsum_rhs
      _ = (B_Q * ∑' k : ℕ, ((k + 1 : ℝ) * (r₀' / r₁) ^ (k + 1))) * (1 - ‖w‖ ^ 2) := by
          rw [tsum_mul_right, tsum_mul_left]
      _ = C_tail * (1 - ‖w‖ ^ 2) := rfl
  rw [hQF_eq]
  exact (norm_add_le _ _).trans (add_le_add (norm_poissonInt_le hM hh₁ hh₁_bd hw) htail_bd)

end Complex
