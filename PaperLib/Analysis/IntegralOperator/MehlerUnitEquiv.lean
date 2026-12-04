module

public import PaperLib.Analysis.IntegralOperator.MehlerUnitTransform

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Surjectivity and Unitary Equivalence of the Unit-Interval Mehler–Fock $u$-Transform

This module builds on `PaperLib.Analysis.IntegralOperator.MehlerUnitTransform` to prove the
surjectivity of `MeasureTheory.uTransformIsometry` and package the unitary Mehler–Fock
$u$-transform equivalence on $L^2(0, 1)$ under standard Lean axioms:
1. **Hyperbolic Euler Beta identity**: for $0 \le r < s$,
   $\int_r^s \sinh t / (\sqrt{\cosh t - \cosh r}\,\sqrt{\cosh s - \cosh t})\,dt = \pi$.
2. **Dual Abel–Mehler preimage construction**: for every smooth compactly supported spectral
   profile $\psi \in C_c^\infty((0, \infty))$, the hyperbolic Abel inverse of the Fourier cosine
   transform $\Psi(s) = 2 \int_0^\infty \psi(\mu) \cos(\mu s)\,d\mu$ pushes forward to a function
   $f_\psi \in L^2(0, 1)$ satisfying `uTransformIsometry (toLp fψ) =ᵐ[mehlerMeasure] ψ`.
3. **Unitary equivalence and resolvent kernel transform** (`MeasureTheory.uTransformEquiv`,
   `MeasureTheory.uTransformEquiv_toLp_ae_eq`, `MeasureTheory.uTransformFun_one_div_add`):
   testing orthogonality against $C_c^\infty((0, \infty))$ proves that the closed range of
   `uTransformIsometry` has trivial orthogonal complement, yielding
   `uTransformEquiv : Lp ℝ 2 (volume.restrict (Ioo 0 1)) ≃ₗᵢ[ℝ] Lp ℝ 2 mehlerMeasure`, together
   with the explicit transform of $y \mapsto (x + y)^{-1}$ for $x \in (0, 1)$.

The companion module `PaperLib.Analysis.IntegralOperator.CarlemanDiagonalization` applies
`uTransformEquiv` to diagonalize the bounded finite Carleman operator on $L^2(0, 1)$.

## Main declarations

- `MeasureTheory.uTransformEquiv`, `MeasureTheory.norm_uTransformEquiv`,
  `MeasureTheory.inner_uTransformEquiv`, `MeasureTheory.uTransformEquiv_toLp_ae_eq`
- `MeasureTheory.uTransformFun_one_div_add`, `MeasureTheory.uTransformEquiv_one_div_add_ae_eq`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal FourierTransform
  InnerProductSpace NNReal RealInnerProductSpace SchwartzMap Topology

namespace MeasureTheory

private lemma integral_univ_even_real {f : ℝ → ℝ} (hf_even : ∀ x, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have heq : (fun x : ℝ ↦ f |x|) = f := funext fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, hf_even]
  simpa [heq] using (integral_comp_abs (f := f))

/-- Hyperbolic Euler Beta kernel identity: for `0 ≤ r < s`,
`∫ t in Ioo r s, sinh t / (√(cosh t - cosh r) * √(cosh s - cosh t)) = π`, proved by the
trigonometric substitution `cosh t = cosh r + (cosh s - cosh r) sin² θ` on `(0, π / 2)`. -/
private lemma integral_Ioo_sinh_div_sqrt_cosh_sub_mul {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    ∫ t in Ioo r s, sinh t / (√(cosh t - cosh r) * √(cosh s - cosh t)) = π := by
  set d : ℝ := cosh s - cosh r
  have hd : 0 < d := sub_pos.mpr
    (cosh_lt_cosh.mpr (by rw [abs_of_nonneg hr, abs_of_pos (hr.trans_lt hrs)]; exact hrs))
  let y : ℝ → ℝ := fun θ ↦ cosh r + d * sin θ ^ 2
  let ψ : ℝ → ℝ := fun θ ↦ arcosh (y θ)
  have hy_gt1 : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), 1 < y θ := fun θ hθ ↦ by
    have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [pi_pos, hθ.2])
    dsimp only [y]; linarith [one_le_cosh r, mul_pos hd (sq_pos_of_pos hsin)]
  have hψ_maps : MapsTo ψ (Ioo 0 (π / 2)) (Ioo r s) := fun θ hθ ↦ by
    have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [pi_pos, hθ.2])
    have hsin_lt : sin θ < 1 := by
      rw [← sin_pi_div_two]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos, hθ.1]) le_rfl hθ.2
    have hy_gt_r : cosh r < y θ := by
      dsimp only [y]; linarith [mul_pos hd (sq_pos_of_pos hsin_pos)]
    have hy_lt_s : y θ < cosh s := by
      have hsq_lt : sin θ ^ 2 < 1 := by nlinarith
      dsimp only [y, d]; nlinarith
    refine ⟨?_, ?_⟩
    · have h1 := (arcosh_lt_arcosh (cosh_pos r) (lt_trans zero_lt_one (hy_gt1 θ hθ))).mpr hy_gt_r
      rwa [arcosh_cosh hr] at h1
    · have h2 := (arcosh_lt_arcosh (lt_trans zero_lt_one (hy_gt1 θ hθ)) (cosh_pos s)).mpr hy_lt_s
      rwa [arcosh_cosh (hr.trans hrs.le)] at h2
  have hψ_inj : InjOn ψ (Ioo 0 (π / 2)) := fun θ₁ hθ₁ θ₂ hθ₂ h ↦ by
    have hy_eq : y θ₁ = y θ₂ := by
      rw [← cosh_arcosh (hy_gt1 θ₁ hθ₁).le, ← cosh_arcosh (hy_gt1 θ₂ hθ₂).le]; exact congrArg cosh h
    have hsq_eq : sin θ₁ ^ 2 = sin θ₂ ^ 2 := by dsimp only [y] at hy_eq; nlinarith
    have hs1 : 0 < sin θ₁ := sin_pos_of_pos_of_lt_pi hθ₁.1 (by linarith [pi_pos, hθ₁.2])
    have hs2 : 0 < sin θ₂ := sin_pos_of_pos_of_lt_pi hθ₂.1 (by linarith [pi_pos, hθ₂.2])
    have hsin_eq : sin θ₁ = sin θ₂ := by nlinarith
    exact StrictMonoOn.injOn strictMonoOn_sin
      ⟨by linarith [pi_pos, hθ₁.1], hθ₁.2.le⟩ ⟨by linarith [pi_pos, hθ₂.1], hθ₂.2.le⟩ hsin_eq
  have hψ_surj : SurjOn ψ (Ioo 0 (π / 2)) (Ioo r s) := fun t ⟨hrt, hts⟩ ↦ by
    set u : ℝ := √((cosh t - cosh r) / d)
    have hct_gt_r : 0 < cosh t - cosh r := sub_pos.mpr
      (cosh_lt_cosh.mpr (by rw [abs_of_nonneg hr, abs_of_pos (hr.trans_lt hrt)]; exact hrt))
    have hct_lt_s : cosh t < cosh s := cosh_lt_cosh.mpr
      (by rw [abs_of_pos (hr.trans_lt hrt), abs_of_pos (hr.trans_lt hrs)]; exact hts)
    have hu_pos : 0 < u := sqrt_pos.mpr (div_pos hct_gt_r hd)
    have hu_lt1 : u < 1 := by
      rw [← sqrt_one]
      exact sqrt_lt_sqrt (div_nonneg hct_gt_r.le hd.le)
        ((div_lt_one hd).mpr (by dsimp only [d]; linarith))
    refine ⟨arcsin u, ⟨arcsin_pos.mpr hu_pos, arcsin_lt_pi_div_two.mpr hu_lt1⟩, ?_⟩
    dsimp only [ψ, y, u]
    rw [sin_arcsin (by linarith) hu_lt1.le, sq_sqrt (div_nonneg hct_gt_r.le hd.le),
      mul_div_cancel₀ _ hd.ne', add_sub_cancel, arcosh_cosh (hr.trans hrt.le)]
  have hψ_bij : BijOn ψ (Ioo 0 (π / 2)) (Ioo r s) := ⟨hψ_maps, hψ_inj, hψ_surj⟩
  let ψ' : ℝ → ℝ := fun θ ↦ 2 * d * sin θ * cos θ / sinh (ψ θ)
  have hψ_deriv : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), HasDerivWithinAt ψ (ψ' θ) (Ioo 0 (π / 2)) θ :=
    fun θ hθ ↦ by
      have hy_deriv : HasDerivAt y (d * (2 * sin θ ^ (2 - 1) * cos θ)) θ := by
        simpa [y] using (((hasDerivAt_sin θ).pow 2).const_mul d).const_add (cosh r)
      have harc : HasDerivAt arcosh (√(y θ ^ 2 - 1))⁻¹ (y θ) := hasDerivAt_arcosh (hy_gt1 θ hθ)
      have hden_eq : √(y θ ^ 2 - 1) = sinh (ψ θ) := by
        have hψ_pos : 0 < ψ θ := arcosh_pos (hy_gt1 θ hθ)
        have hch : cosh (ψ θ) = y θ := cosh_arcosh (hy_gt1 θ hθ).le
        rw [← hch,
          show cosh (ψ θ) ^ 2 - 1 = sinh (ψ θ) ^ 2 by linarith [cosh_sq_sub_sinh_sq (ψ θ)],
          sqrt_sq (sinh_pos_iff.mpr hψ_pos).le]
      refine ((harc.comp θ hy_deriv).congr_deriv ?_).hasDerivWithinAt
      rw [hden_eq]; dsimp only [ψ']; ring
  rw [← hψ_bij.image_eq,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj]
  have hconst : EqOn (fun θ ↦ |ψ' θ| •
      (sinh (ψ θ) / (√(cosh (ψ θ) - cosh r) * √(cosh s - cosh (ψ θ)))))
      (fun _ ↦ (2 : ℝ)) (Ioo 0 (π / 2)) := fun θ hθ ↦ by
    dsimp only
    have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [pi_pos, hθ.2])
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
    have hψ_pos : 0 < ψ θ := arcosh_pos (hy_gt1 θ hθ)
    have hsh : 0 < sinh (ψ θ) := sinh_pos_iff.mpr hψ_pos
    have hch : cosh (ψ θ) = y θ := cosh_arcosh (hy_gt1 θ hθ).le
    have h1 : √(cosh (ψ θ) - cosh r) = √d * sin θ := by
      rw [hch, show y θ - cosh r = d * sin θ ^ 2 by dsimp only [y]; ring,
        sqrt_mul hd.le, sqrt_sq hsin.le]
    have h2 : √(cosh s - cosh (ψ θ)) = √d * cos θ := by
      have hy_sub : cosh s - y θ = d * cos θ ^ 2 := by
        dsimp only [y, d]
        have hsc := sin_sq_add_cos_sq θ
        nlinarith
      rw [hch, hy_sub, sqrt_mul hd.le, sqrt_sq hcos.le]
    have hψ'_pos : 0 < ψ' θ := by dsimp only [ψ']; positivity
    rw [smul_eq_mul, abs_of_pos hψ'_pos, h1, h2]
    dsimp only [ψ']
    have hsqd : √d * √d = d := mul_self_sqrt hd.le
    have hden_ne : √d * sin θ * (√d * cos θ) ≠ 0 := by positivity
    field_simp [hsh.ne', hden_ne]
    nlinarith [hsqd]
  rw [setIntegral_congr_fun measurableSet_Ioo hconst, MeasureTheory.setIntegral_const,
    Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  ring

private lemma rpow_one_add_integrableOn_Ioi {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ p) (Ioi 0) := by
  have h1 := integrableOn_Ioi_rpow_of_lt hp zero_lt_one
  have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ))
    measurableSet_Ioi (f := fun t : ℝ ↦ 1 + t) (f' := fun _ ↦ (1 : ℝ))
    (fun t _ ↦ ((hasDerivAt_id t).const_add 1).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ add_left_cancel h) (g := fun s : ℝ ↦ s ^ p)).mp
  have himg : (fun t : ℝ ↦ 1 + t) '' Ioi 0 = Ioi (1 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨t, ht, hts⟩ ↦ by linarith, fun hs ↦ ⟨s - 1, by linarith, by ring⟩⟩
  rw [himg] at hcov
  simpa using hcov h1

private lemma integrableOn_shift_Ioi_iff {f : ℝ → ℝ} (t : ℝ) :
    IntegrableOn f (Ioi t) ↔ IntegrableOn (fun u ↦ f (t + u)) (Ioi 0) := by
  have hcov := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ))
    measurableSet_Ioi (f := fun u : ℝ ↦ t + u) (f' := fun _ ↦ (1 : ℝ))
    (fun u _ ↦ ((hasDerivAt_id u).const_add t).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ add_left_cancel h) (g := f)
  have himg : (fun u : ℝ ↦ t + u) '' Ioi (0 : ℝ) = Ioi t := by
    ext s; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hus⟩ ↦ by linarith, fun hs ↦ ⟨s - t, by linarith, by ring⟩⟩
  rw [himg] at hcov
  simpa using hcov

/-- **Dual Abel–Mehler construction for smooth compactly supported spectral profiles**: for every
`ψ ∈ C_c^\infty((0, ∞))`, the hyperbolic Abel inverse of the Fourier cosine transform
`Ψ(s) = 2 ∫_0^\infty ψ(μ) cos(μ s) dμ` defines a function `fψ ∈ L²(0, 1)` whose isometric
$u$-transform `uTransformIsometry (hfψ.toLp fψ)` equals `ψ` `mehlerMeasure`-almost everywhere. -/
private lemma exists_uTransformIsometry_ae_eq_of_contDiff_support {ψ : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) (hψ_pos : tsupport ψ ⊆ Ioi 0) :
    ∃ (fψ : ℝ → ℝ) (hfψ : MemLp fψ 2 (volume.restrict (Ioo 0 1))),
      ⇑(uTransformIsometry (hfψ.toLp fψ)) =ᵐ[mehlerMeasure] ψ := by
  let ψe : ℝ → ℝ := fun μ ↦ ψ μ + ψ (-μ)
  have hψe_even : ∀ μ, ψe (-μ) = ψe μ := fun μ ↦ by dsimp only [ψe]; rw [neg_neg, add_comm]
  have hψe_pos : ∀ μ > (0 : ℝ), ψe μ = ψ μ := fun μ hμ ↦ by
    have h0 : ψ (-μ) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hpos : 0 < -μ := hψ_pos hm
      linarith
    dsimp only [ψe]; rw [h0, add_zero]
  have hψe_smooth : ContDiff ℝ ∞ ψe := hψ_smooth.add (hψ_smooth.comp contDiff_neg)
  have hψe_supp : HasCompactSupport ψe :=
    hψ_supp.add (hψ_supp.comp_homeomorph (Homeomorph.neg ℝ))
  let ψc : ℝ → ℂ := fun ξ ↦ ((2 * π * ψe (2 * π * ξ) : ℝ) : ℂ)
  have hψc_smooth : ContDiff ℝ ∞ ψc :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hψe_smooth.comp (contDiff_const.mul contDiff_id)))
  have h2pi_pos : 0 < 2 * π := by positivity
  have hψe_scale_supp : HasCompactSupport (fun ξ : ℝ ↦ ψe (2 * π * ξ)) := by
    obtain ⟨K, hK_comp, hK_sub⟩ := exists_compact_iff_hasCompactSupport.mpr hψe_supp
    refine HasCompactSupport.intro (K := (fun x : ℝ ↦ (2 * π)⁻¹ * x) '' K)
      (hK_comp.image (continuous_const.mul continuous_id)) fun ξ hξ ↦ ?_
    exact hK_sub (2 * π * ξ) fun hm ↦ hξ ⟨2 * π * ξ, hm, by field_simp [pi_ne_zero]⟩
  have hψc_supp : HasCompactSupport ψc :=
    (hψe_scale_supp.mul_left).comp_left Complex.ofReal_zero
  let S : 𝓢(ℝ, ℂ) := hψc_supp.toSchwartzMap hψc_smooth
  let FS : 𝓢(ℝ, ℂ) := 𝓕 S
  let Ψ : ℝ → ℝ := fun s ↦ Complex.re (FS s)
  have hFS_real : ∀ s : ℝ, (FS : ℝ → ℂ) s = ((Ψ s : ℝ) : ℂ) ∧
      Ψ s = 2 * ∫ μ in Ioi (0 : ℝ), ψ μ * cos (μ * s) := fun s ↦ by
    have hS_fourier : (FS : ℝ → ℂ) s = ((∫ μ : ℝ, ψe μ * cos (μ * s) : ℝ) : ℂ) := by
      change (𝓕 (S : ℝ → ℂ)) s = _
      rw [Real.fourier_eq']
      have heq : (fun ξ : ℝ ↦ Complex.exp (↑(-2 * π * ⟪ξ, s⟫_ℝ) * Complex.I) • (S : ℝ → ℂ) ξ) =
          fun ξ : ℝ ↦ ((2 * π * ψe (2 * π * ξ) * cos (2 * π * ξ * s) : ℝ) : ℂ) +
            ((-(2 * π * ψe (2 * π * ξ) * sin (2 * π * ξ * s)) : ℝ) : ℂ) * Complex.I := by
        ext ξ
        change Complex.exp (↑(-2 * π * ⟪ξ, s⟫_ℝ) * Complex.I) • ψc ξ = _
        rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
          smul_eq_mul]
        have harg : (↑(-2 * π * (s * ξ)) : ℂ) = (↑(-(2 * π * ξ * s)) : ℂ) := by push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        dsimp only [ψc]; push_cast; ring
      rw [heq]
      have h_re_int : Integrable (fun ξ : ℝ ↦ 2 * π * ψe (2 * π * ξ) * cos (2 * π * ξ * s)) :=
        (((continuous_const.mul (hψe_smooth.continuous.comp
          (continuous_const.mul continuous_id))).mul
          (continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)))
          |>.integrable_of_hasCompactSupport (hψe_scale_supp.mul_left.mul_right))
      have h_im_int : Integrable (fun ξ : ℝ ↦ -(2 * π * ψe (2 * π * ξ) * sin (2 * π * ξ * s))) :=
        ((((continuous_const.mul (hψe_smooth.continuous.comp
          (continuous_const.mul continuous_id))).mul
          (continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)))
          |>.integrable_of_hasCompactSupport (hψe_scale_supp.mul_left.mul_right)).neg)
      have h_odd : ∫ ξ : ℝ, -(2 * π * ψe (2 * π * ξ) * sin (2 * π * ξ * s)) = 0 := by
        have hneg := integral_neg_eq_self
          (fun ξ : ℝ ↦ -(2 * π * ψe (2 * π * ξ) * sin (2 * π * ξ * s))) volume
        have hsimp : (fun ξ : ℝ ↦ -(2 * π * ψe (2 * π * (-ξ)) * sin (2 * π * (-ξ) * s))) =
            fun ξ : ℝ ↦ -(-(2 * π * ψe (2 * π * ξ) * sin (2 * π * ξ * s))) := by
          ext ξ
          have h1 : 2 * π * (-ξ) * s = -(2 * π * ξ * s) := by ring
          rw [h1, sin_neg, mul_neg (2 * π), hψe_even]; ring
        rw [hsimp, integral_neg] at hneg; linarith
      have h_re_c :
          Integrable (fun ξ : ℝ ↦ ((2 * π * ψe (2 * π * ξ) * cos (2 * π * ξ * s) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.integrable_comp h_re_int
      have h_im_c : Integrable
          (fun ξ : ℝ ↦ ((-(2 * π * ψe (2 * π * ξ) * sin (2 * π * ξ * s)) : ℝ) : ℂ) * Complex.I) :=
        (Complex.ofRealCLM.integrable_comp h_im_int).mul_const Complex.I
      rw [integral_add h_re_c h_im_c, integral_mul_const, integral_complex_ofReal,
        integral_complex_ofReal, h_odd, Complex.ofReal_zero, zero_mul, add_zero]
      congr 1
      have hchg := Measure.integral_comp_mul_left (fun μ : ℝ ↦ ψe μ * cos (μ * s)) (a := 2 * π)
      rw [abs_inv, abs_of_pos h2pi_pos, smul_eq_mul] at hchg
      have hpull : (∫ ξ : ℝ, 2 * π * ψe (2 * π * ξ) * cos (2 * π * ξ * s)) =
          (2 * π) * ∫ ξ : ℝ, ψe (2 * π * ξ) * cos (2 * π * ξ * s) := by
        rw [← integral_const_mul]; congr 1; ext ξ; ring
      rw [hpull, hchg, ← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul]
    have hΨ_val : Ψ s = ∫ μ : ℝ, ψe μ * cos (μ * s) := by
      dsimp only [Ψ]; rw [hS_fourier, Complex.ofReal_re]
    refine ⟨by rw [hS_fourier, hΨ_val], ?_⟩
    rw [hΨ_val, integral_univ_even_real (fun μ ↦ by rw [hψe_even, neg_mul, cos_neg])]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun μ (hμ : 0 < μ) ↦ by rw [hψe_pos μ hμ]
  have hΨ_even : ∀ s : ℝ, Ψ (-s) = Ψ s := fun s ↦ by
    rw [(hFS_real (-s)).2, (hFS_real s).2]; simp_rw [mul_neg, cos_neg]
  have hΨ_smooth : ContDiff ℝ ∞ Ψ := Complex.reCLM.contDiff.comp (FS.smooth ⊤)
  have hΨ_inv : ∀ μ > (0 : ℝ), ψ μ = (1 / π) * ∫ s in Ioi (0 : ℝ), cos (μ * s) * Ψ s :=
    fun μ hμ ↦ by
      have hinv_fn := S.continuous.fourierInv_fourier_eq S.integrable FS.integrable
      have hinv : Complex.re (𝓕⁻ (FS : ℝ → ℂ) ((2 * π)⁻¹ * μ)) =
          Complex.re ((S : ℝ → ℂ) ((2 * π)⁻¹ * μ)) :=
        congrArg (fun f : ℝ → ℂ ↦ Complex.re (f ((2 * π)⁻¹ * μ))) hinv_fn
      have hrhs_val : Complex.re ((S : ℝ → ℂ) ((2 * π)⁻¹ * μ)) = 2 * π * ψ μ := by
        change Complex.re (ψc ((2 * π)⁻¹ * μ)) = _
        dsimp only [ψc]
        rw [Complex.ofReal_re, show 2 * π * ((2 * π)⁻¹ * μ) = μ by field_simp [pi_ne_zero],
          hψe_pos μ hμ]
      rw [hrhs_val, Real.fourierInv_eq'] at hinv
      have hint_exp : Integrable (fun s : ℝ ↦
          Complex.exp (↑(2 * π * ⟪s, (2 * π)⁻¹ * μ⟫_ℝ) * Complex.I) • (FS : ℝ → ℂ) s) := by
        refine (FS.integrable (μ := volume)).norm.mono'
          (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul
            continuous_const)).smul FS.continuous).aestronglyMeasurable)
          (ae_of_all _ fun s ↦ by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
      have hlhs_re : Complex.re (∫ s : ℝ,
          Complex.exp (↑(2 * π * ⟪s, (2 * π)⁻¹ * μ⟫_ℝ) * Complex.I) • (FS : ℝ → ℂ) s) =
          ∫ s : ℝ, cos (μ * s) * Ψ s := by
        change (Complex.reCLM (∫ s : ℝ, _)) = _
        rw [← Complex.reCLM.integral_comp_comm hint_exp]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [(hFS_real s).1, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
          RCLike.re_to_real, smul_eq_mul, Complex.reCLM_apply]
        have harg : (↑(2 * π * ((2 * π)⁻¹ * μ * s)) : ℂ) = (↑(μ * s) : ℂ) := by
          push_cast; field_simp [pi_ne_zero]
        have hprod : (Complex.exp (↑(μ * s) * Complex.I) * (↑(Ψ s) : ℂ)) =
            ((cos (μ * s) * Ψ s : ℝ) : ℂ) + ((sin (μ * s) * Ψ s : ℝ) : ℂ) * Complex.I := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          push_cast; ring
        rw [harg, hprod, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      rw [hlhs_re, integral_univ_even_real (fun s ↦ by rw [hΨ_even s, mul_neg, cos_neg])] at hinv
      have hpi : π ≠ 0 := pi_ne_zero
      field_simp [hpi] at hinv ⊢
      linarith
  let dFS : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ FS
  have hΨ'_eq : ∀ s : ℝ, deriv Ψ s = Complex.re (dFS s) := fun s ↦ by
    have hd : HasDerivAt Ψ (Complex.re (deriv (FS : ℝ → ℂ) s)) s :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (FS.hasDerivAt s)).congr_deriv (by simp)
    rw [hd.deriv]; dsimp only [dFS]; rw [SchwartzMap.derivCLM_apply]
  set B_dFS : ℝ := 2 ^ 6 * (Finset.Iic (6, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) dFS
  set C₀ : ℝ := max B_dFS 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right _ _
  have hΨ'_decay6 : ∀ s : ℝ, |deriv Ψ s| ≤ C₀ / (1 + |s|) ^ 6 := fun s ↦ by
    have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (6, 0)) (k := 6) (n := 0)
      le_rfl le_rfl dFS s
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hsem
    rw [le_div_iff₀ (by positivity), hΨ'_eq s, mul_comm]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans
      (hsem.trans (le_max_left _ _))
  set B_FS : ℝ := 2 ^ 4 * (Finset.Iic (4, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) FS
  set CΨ : ℝ := max B_FS 0
  have hΨ_decay4 : ∀ s : ℝ, |Ψ s| ≤ CΨ / (1 + |s|) ^ 4 := fun s ↦ by
    have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (4, 0)) (k := 4) (n := 0)
      le_rfl le_rfl FS s
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hsem
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans
      (hsem.trans (le_max_left _ _))
  have hΨ_tendsto : Tendsto Ψ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun s : ℝ ↦ CΨ / (1 + |s|) ^ 4)
      (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) ?_
    · rw [Real.norm_eq_abs]; exact hΨ_decay4 s
    · have hpow : Tendsto (fun s : ℝ ↦ (1 + |s|) ^ 4) atTop atTop :=
        tendsto_atTop_mono (fun s ↦ by
          dsimp only [id]
          have h1 : 1 + |s| ≤ (1 + |s|) ^ 4 := by
            have ha : 0 ≤ |s| := abs_nonneg s
            have hsq : 1 + |s| ≤ (1 + |s|) ^ 2 := by nlinarith
            nlinarith [sq_nonneg ((1 + |s|) ^ 2 - (1 + |s|))]
          linarith [le_abs_self s]) tendsto_id
      simpa using tendsto_const_nhds.div_atTop hpow
  have hpow6_split : ∀ {t u : ℝ}, 0 ≤ t → 0 ≤ u →
      (1 + t) ^ 4 * (1 + u) ^ 2 ≤ (1 + |t + u|) ^ 6 := fun {t u} ht hu ↦ by
    rw [abs_of_nonneg (add_nonneg ht hu)]
    calc (1 + t) ^ 4 * (1 + u) ^ 2
        ≤ (1 + (t + u)) ^ 4 * (1 + (t + u)) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 4)
            (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity)
      _ = (1 + (t + u)) ^ 6 := by ring
  have hcosh_diff_lb : ∀ {t u : ℝ}, 0 < t → 0 < u → sinh t * u ≤ cosh (t + u) - cosh t :=
    fun {t u} ht hu ↦ by
      have hprod : cosh (t + u) - cosh t = 2 * sinh (u / 2) * sinh (t + u / 2) := by
        have ha := cosh_add (t + u / 2) (u / 2)
        have hb := cosh_sub (t + u / 2) (u / 2)
        rw [show t + u / 2 + u / 2 = t + u by ring] at ha
        rw [show t + u / 2 - u / 2 = t by ring] at hb
        linarith
      have hsh1 : u / 2 ≤ sinh (u / 2) := by
        simpa using monotoneOn_of_deriv_nonneg (convex_Icc 0 (u / 2))
          (continuous_sinh.sub continuous_id).continuousOn
          (differentiable_sinh.sub differentiable_id).differentiableOn
          (fun x _ ↦ by
            rw [deriv_sub differentiable_sinh.differentiableAt differentiable_id.differentiableAt,
              Real.deriv_sinh, deriv_id]; linarith [one_le_cosh x])
          (left_mem_Icc.mpr (by positivity)) (right_mem_Icc.mpr (by positivity)) (by positivity)
      have hsh2 : sinh t ≤ sinh (t + u / 2) := sinh_le_sinh.mpr (by linarith)
      rw [hprod]; nlinarith [sinh_pos_iff.mpr (half_pos hu), sinh_pos_iff.mpr ht]
  let gψ : ℝ → ℝ := fun t ↦
    if 0 < t then -(1 / (√2 * π)) * ∫ s in Ioi t, deriv Ψ s / √(cosh s - cosh t) else 0
  have hshift_fn : ∀ (r : ℝ) (f : ℝ → ℝ), ∫ s in Ioi r, f s = ∫ u in Ioi (0 : ℝ), f (r + u) :=
    fun r f ↦ by
      have h := integral_add_left_eq_self (μ := volume) (fun s : ℝ ↦ (Ioi r).indicator f s) r
      simp only [← integral_indicator measurableSet_Ioi] at h ⊢
      rw [← h]; congr 1; ext u
      by_cases hu : 0 < u
      · rw [indicator_of_mem (show r < r + u by linarith), indicator_of_mem hu]
      · rw [indicator_of_notMem (fun hh : r < r + u ↦ hu (by linarith)), indicator_of_notMem hu]
  let Du0 : ℝ → ℝ := fun u ↦ if u < 1 then u ^ (-(1 / 2 : ℝ)) else u ^ (-2 : ℝ)
  have hDu0_int : IntegrableOn Du0 (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ici 1) := by
      rw [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
      exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    rw [show Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 by
      ext u; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun hu ↦ lt_or_ge u 1 |>.imp_left (⟨hu, ·⟩),
        fun h ↦ h.elim (·.1) (zero_lt_one.trans_le ·)⟩]
    exact IntegrableOn.union
      (h1.congr_fun (fun u hu ↦ by dsimp only [Du0]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h])
        measurableSet_Ioo)
      (h2.congr_fun (fun u (hu : 1 ≤ u) ↦ by
        dsimp only [Du0]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)])
        measurableSet_Ici)
  have hDu0_bound : ∀ u > (0 : ℝ), 1 / (√u * (1 + u) ^ 2) ≤ Du0 u := fun u hu ↦ by
    dsimp only [Du0]
    split_ifs with hlt
    · calc 1 / (√u * (1 + u) ^ 2)
          ≤ 1 / √u := one_div_le_one_div_of_le (sqrt_pos.mpr hu)
              (by nlinarith [sqrt_pos.mpr hu, sq_nonneg u])
        _ = u ^ (-(1 / 2 : ℝ)) := by rw [one_div, sqrt_eq_rpow, rpow_neg hu.le]
    · have hu1 : 1 ≤ u := not_lt.mp hlt
      have hsq1 : 1 ≤ √u := by rw [← sqrt_one]; exact sqrt_le_sqrt hu1
      calc 1 / (√u * (1 + u) ^ 2)
          ≤ 1 / u ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg u])
        _ = u ^ (-2 : ℝ) := by
            rw [one_div, rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hgψ_cont : ContinuousOn gψ (Ioi 0) := by
    intro t₀ (ht₀ : 0 < t₀)
    have hδ_lt : t₀ / 2 < t₀ := half_lt_self ht₀
    have hδ : 0 < t₀ / 2 := half_pos ht₀
    let Ksh : ℝ → ℝ → ℝ := fun t u ↦ deriv Ψ (t + u) / √(cosh (t + u) - cosh t)
    have hcont_at :
        ContinuousAt (fun t : ℝ ↦ -(1 / (√2 * π)) * ∫ u in Ioi (0 : ℝ), Ksh t u) t₀ := by
      refine continuousAt_const.mul ?_
      refine continuousAt_of_dominated (bound := fun u ↦ (C₀ / √(sinh (t₀ / 2))) * Du0 u)
        (Filter.eventually_of_mem (Ioi_mem_nhds hδ_lt) fun t (ht : t₀ / 2 < t) ↦ ?_)
        (Filter.eventually_of_mem (Ioi_mem_nhds hδ_lt) fun t (ht : t₀ / 2 < t) ↦ ?_)
        (hDu0_int.const_mul _) ?_
      · have hpos_t : 0 < t := hδ.trans ht
        refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
        have hcpos : 0 < cosh (t + u) - cosh t := lt_of_lt_of_le
          (mul_pos (sinh_pos_iff.mpr hpos_t) hu) (hcosh_diff_lb hpos_t hu)
        exact (((hΨ_smooth.continuous_deriv (by simp)).comp
          (continuous_const.add continuous_id)).continuousAt.div
          (Continuous.sqrt ((continuous_cosh.comp (continuous_const.add continuous_id)).sub
            continuous_const)).continuousAt (sqrt_pos.mpr hcpos).ne').continuousWithinAt
      · have hpos_t : 0 < t := hδ.trans ht
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        dsimp only [Ksh]
        have hsh_lt : sinh (t₀ / 2) ≤ sinh t := sinh_le_sinh.mpr ht.le
        have hsh0 : 0 < sinh (t₀ / 2) := sinh_pos_iff.mpr hδ
        have hden_lb : √(sinh (t₀ / 2)) * √u ≤ √(cosh (t + u) - cosh t) := by
          rw [← sqrt_mul hsh0.le]
          exact sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hsh_lt hu.le).trans
            (hcosh_diff_lb hpos_t hu))
        have hcpos : 0 < cosh (t + u) - cosh t := lt_of_lt_of_le
          (mul_pos (sinh_pos_iff.mpr hpos_t) hu) (hcosh_diff_lb hpos_t hu)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_pos.mpr hcpos)]
        have hnum : |deriv Ψ (t + u)| ≤ C₀ / (1 + u) ^ 2 := by
          have hpow2 : (1 + u) ^ 2 ≤ (1 + |t + u|) ^ 6 := by
            have h1 := hpow6_split hpos_t.le hu.le
            have h2 : 1 ≤ (1 + t) ^ 4 := one_le_pow₀ (by linarith)
            nlinarith [sq_nonneg (1 + u)]
          exact (hΨ'_decay6 (t + u)).trans
            (div_le_div_of_nonneg_left hC₀_nonneg (by positivity) hpow2)
        calc |deriv Ψ (t + u)| / √(cosh (t + u) - cosh t)
            ≤ (C₀ / (1 + u) ^ 2) / (√(sinh (t₀ / 2)) * √u) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden_lb
          _ = (C₀ / √(sinh (t₀ / 2))) * (1 / (√u * (1 + u) ^ 2)) := by
              field_simp [(sqrt_pos.mpr hsh0).ne', (sqrt_pos.mpr hu).ne']
          _ ≤ (C₀ / √(sinh (t₀ / 2))) * Du0 u :=
              mul_le_mul_of_nonneg_left (hDu0_bound u hu) (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        have hcpos : 0 < cosh (t₀ + u) - cosh t₀ := lt_of_lt_of_le
          (mul_pos (sinh_pos_iff.mpr ht₀) hu) (hcosh_diff_lb ht₀ hu)
        exact (((hΨ_smooth.continuous_deriv (by simp)).comp
          (continuous_id.add continuous_const)).continuousAt.div
          (Continuous.sqrt ((continuous_cosh.comp (continuous_id.add continuous_const)).sub
            continuous_cosh)).continuousAt (sqrt_pos.mpr hcpos).ne')
    refine (hcont_at.congr (Filter.eventually_of_mem (Ioi_mem_nhds ht₀) fun t (ht : 0 < t) ↦ ?_)
      |>.continuousWithinAt)
    dsimp only [gψ, Ksh]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      hshift_fn t (fun s ↦ deriv Ψ s / √(cosh s - cosh t))]
  set I_Du0 : ℝ := ∫ u in Ioi (0 : ℝ), Du0 u
  have hI_Du0_nonneg : 0 ≤ I_Du0 := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
    le_trans (by positivity) (hDu0_bound u hu)
  set C₁ : ℝ := (1 / (√2 * π)) * C₀ * I_Du0
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  have hgψ_global_bound : ∀ t > (0 : ℝ),
      IntegrableOn (fun s ↦ deriv Ψ s / √(cosh s - cosh t)) (Ioi t) ∧
        |gψ t| ≤ C₁ / ((1 + t) ^ 4 * √(sinh t)) := fun t ht ↦ by
    have hsh : 0 < sinh t := sinh_pos_iff.mpr ht
    have hpoint_bd : ∀ u > (0 : ℝ), ‖deriv Ψ (t + u) / √(cosh (t + u) - cosh t)‖ ≤
        (C₀ / ((1 + t) ^ 4 * √(sinh t))) * Du0 u := fun u hu ↦ by
      have hcpos : 0 < cosh (t + u) - cosh t := lt_of_lt_of_le (mul_pos hsh hu)
        (hcosh_diff_lb ht hu)
      have hden : √(sinh t) * √u ≤ √(cosh (t + u) - cosh t) := by
        rw [← sqrt_mul hsh.le]; exact sqrt_le_sqrt (hcosh_diff_lb ht hu)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_pos.mpr hcpos)]
      have hnum : |deriv Ψ (t + u)| ≤ C₀ / ((1 + t) ^ 4 * (1 + u) ^ 2) :=
        (hΨ'_decay6 (t + u)).trans
          (div_le_div_of_nonneg_left hC₀_nonneg (by positivity) (hpow6_split ht.le hu.le))
      calc |deriv Ψ (t + u)| / √(cosh (t + u) - cosh t)
          ≤ (C₀ / ((1 + t) ^ 4 * (1 + u) ^ 2)) / (√(sinh t) * √u) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (C₀ / ((1 + t) ^ 4 * √(sinh t))) * (1 / (√u * (1 + u) ^ 2)) := by
            field_simp [(sqrt_pos.mpr hsh).ne', (sqrt_pos.mpr hu).ne']
        _ ≤ (C₀ / ((1 + t) ^ 4 * √(sinh t))) * Du0 u :=
            mul_le_mul_of_nonneg_left (hDu0_bound u hu) (by positivity)
    have hint_u : IntegrableOn (fun u ↦ deriv Ψ (t + u) / √(cosh (t + u) - cosh t)) (Ioi 0) := by
      refine (hDu0_int.const_mul (C₀ / ((1 + t) ^ 4 * √(sinh t)))).mono' ?_
        ((ae_restrict_mem measurableSet_Ioi).mono hpoint_bd)
      refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      have hcpos : 0 < cosh (t + u) - cosh t := lt_of_lt_of_le (mul_pos hsh hu)
        (hcosh_diff_lb ht hu)
      exact (((hΨ_smooth.continuous_deriv (by simp)).comp
        (continuous_const.add continuous_id)).continuousAt.div
        (Continuous.sqrt ((continuous_cosh.comp (continuous_const.add continuous_id)).sub
          continuous_const)).continuousAt (sqrt_pos.mpr hcpos).ne').continuousWithinAt
    refine ⟨(integrableOn_shift_Ioi_iff t).mpr hint_u, ?_⟩
    dsimp only [gψ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      hshift_fn t (fun s ↦ deriv Ψ s / √(cosh s - cosh t)),
      abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hnorm_le : ‖∫ u in Ioi (0 : ℝ), deriv Ψ (t + u) / √(cosh (t + u) - cosh t)‖ ≤
        (C₀ / ((1 + t) ^ 4 * √(sinh t))) * I_Du0 := by
      calc ‖∫ u in Ioi (0 : ℝ), deriv Ψ (t + u) / √(cosh (t + u) - cosh t)‖
          ≤ ∫ u in Ioi (0 : ℝ), ‖deriv Ψ (t + u) / √(cosh (t + u) - cosh t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioi (0 : ℝ), (C₀ / ((1 + t) ^ 4 * √(sinh t))) * Du0 u :=
            integral_mono_ae hint_u.norm (hDu0_int.const_mul _)
              ((ae_restrict_mem measurableSet_Ioi).mono hpoint_bd)
        _ = (C₀ / ((1 + t) ^ 4 * √(sinh t))) * I_Du0 := integral_const_mul _ _
    rw [Real.norm_eq_abs] at hnorm_le
    calc 1 / (√2 * π) * |∫ u in Ioi (0 : ℝ), deriv Ψ (t + u) / √(cosh (t + u) - cosh t)|
        ≤ 1 / (√2 * π) * ((C₀ / ((1 + t) ^ 4 * √(sinh t))) * I_Du0) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = C₁ / ((1 + t) ^ 4 * √(sinh t)) := by dsimp only [C₁]; ring
  have hgψ_meas : AEStronglyMeasurable gψ (volume.restrict (Ioi 0)) :=
    hgψ_cont.aestronglyMeasurable measurableSet_Ioi
  have hgψ_L2_sinh : IntegrableOn (fun t : ℝ ↦ gψ t ^ 2 * sinh t) (Ioi 0) := by
    refine ((rpow_one_add_integrableOn_Ioi (by norm_num : (-8 : ℝ) < -1)).const_mul (C₁ ^ 2)).mono'
      ((hgψ_meas.pow 2).mul (continuous_sinh.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hsh : 0 < sinh t := sinh_pos_iff.mpr ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hsh.le)]
    have hsq : gψ t ^ 2 * sinh t ≤ (C₁ / ((1 + t) ^ 4 * √(sinh t))) ^ 2 * sinh t := by
      rw [← sq_abs (gψ t)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hgψ_global_bound t ht).2 2) hsh.le
    have hsimp_alg : (C₁ / ((1 + t) ^ 4 * √(sinh t))) ^ 2 * sinh t = C₁ ^ 2 / (1 + t) ^ 8 := by
      have hsr : √(sinh t) ^ 2 = sinh t := sq_sqrt hsh.le
      have hsr_ne : √(sinh t) ≠ 0 := (sqrt_pos.mpr hsh).ne'
      have hp_ne : (1 + t) ^ 4 ≠ 0 := by positivity
      field_simp [hsr_ne, hp_ne]
      nlinarith [hsr]
    calc gψ t ^ 2 * sinh t
        ≤ (C₁ / ((1 + t) ^ 4 * √(sinh t))) ^ 2 * sinh t := hsq
      _ = C₁ ^ 2 / (1 + t) ^ 8 := hsimp_alg
      _ = C₁ ^ 2 * (1 + t) ^ (-8 : ℝ) := by
          rw [div_eq_mul_inv, rpow_neg (by positivity),
            show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hgψ_abel : ∀ s > (0 : ℝ),
      IntegrableOn (fun t ↦ gψ t * sinh t / √(cosh t - cosh s)) (Ioi s) ∧
        √2 * ∫ t in Ioi s, gψ t * sinh t / √(cosh t - cosh s) = Ψ s := fun s hs ↦ by
    let μs : Measure ℝ := volume.restrict (Ioi s)
    let K : ℝ × ℝ → ℝ := fun p ↦
      if p.1 < p.2 then
        deriv Ψ p.2 * sinh p.1 / (√(cosh p.1 - cosh s) * √(cosh p.2 - cosh p.1))
      else 0
    have hopen : IsOpen {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd
    have hSs : MeasurableSet (Ioi s ×ˢ Ioi s) := measurableSet_Ioi.prod measurableSet_Ioi
    have hK_meas : AEStronglyMeasurable K (μs.prod μs) := by
      let Kf : ℝ × ℝ → ℝ := fun p ↦
        deriv Ψ p.2 * sinh p.1 / (√(cosh p.1 - cosh s) * √(cosh p.2 - cosh p.1))
      have hcont : ContinuousOn Kf ((Ioi s ×ˢ Ioi s) ∩ {p : ℝ × ℝ | p.1 < p.2}) := by
        intro p ⟨⟨(hp1 : s < p.1), _⟩, (hlt : p.1 < p.2)⟩
        have hc1 : 0 < cosh p.1 - cosh s := sub_pos.mpr
          (cosh_lt_cosh.mpr (by rw [abs_of_pos hs, abs_of_pos (hs.trans hp1)]; exact hp1))
        have hc2 : 0 < cosh p.2 - cosh p.1 := sub_pos.mpr (cosh_lt_cosh.mpr
          (by rw [abs_of_pos (hs.trans hp1), abs_of_pos ((hs.trans hp1).trans hlt)]; exact hlt))
        exact (((((hΨ_smooth.continuous_deriv (by simp)).comp continuous_snd).mul
          (continuous_sinh.comp continuous_fst)).continuousAt).div
          ((Continuous.sqrt ((continuous_cosh.comp continuous_fst).sub continuous_const)).mul
            (Continuous.sqrt ((continuous_cosh.comp continuous_snd).sub
              (continuous_cosh.comp continuous_fst)))).continuousAt
          (mul_pos (sqrt_pos.mpr hc1) (sqrt_pos.mpr hc2)).ne').continuousWithinAt
      have h0 : AEStronglyMeasurable Kf
          ((volume.restrict (Ioi s ×ˢ Ioi s)).restrict {p : ℝ × ℝ | p.1 < p.2}) := by
        rw [Measure.restrict_restrict hopen.measurableSet, inter_comm]
        exact hcont.aestronglyMeasurable (hSs.inter hopen.measurableSet)
      rw [Measure.prod_restrict]
      exact ((aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr h0).congr
        ((ae_restrict_mem hSs).mono fun p _ ↦ by by_cases h : p.1 < p.2 <;> simp [K, Kf, h])
    have hK_slice_r : ∀ r ∈ Ioi s, Integrable (fun t ↦ K (t, r)) μs ∧
        ∫ t, ‖K (t, r)‖ ∂μs = π * |deriv Ψ r| ∧ ∫ t, K (t, r) ∂μs = π * deriv Ψ r :=
      fun r (hr : s < r) ↦ by
        let β : ℝ → ℝ := fun t ↦ sinh t / (√(cosh t - cosh s) * √(cosh r - cosh t))
        have hβ_nn : ∀ t ∈ Ioo s r, 0 ≤ β t := fun t ⟨hst, _⟩ ↦ by
          have := sinh_pos_iff.mpr (hs.trans hst); dsimp only [β]; positivity
        have hβ_val : ∫ t in Ioo s r, β t = π := integral_Ioo_sinh_div_sqrt_cosh_sub_mul hs.le hr
        have hβ_int : IntegrableOn β (Ioo s r) := by
          by_contra hnot
          have hz := integral_undef hnot
          rw [hβ_val] at hz; exact pi_ne_zero hz
        have heq : EqOn (fun t ↦ K (t, r)) ((Ioo s r).indicator fun t ↦ deriv Ψ r * β t) (Ioi s) :=
          fun t (ht : s < t) ↦ by
            by_cases htr : t < r
            · have hm : t ∈ Ioo s r := ⟨ht, htr⟩
              dsimp only [K, β]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd htr h, indicator_of_mem hm]; ring
            · simp [K, htr, show t ∉ Ioo s r from fun hh ↦ htr hh.2]
        have hint_ind : IntegrableOn ((Ioo s r).indicator fun t ↦ deriv Ψ r * β t) (Ioi s) :=
          (integrable_indicator_iff measurableSet_Ioo).mpr (hβ_int.const_mul _) |>.integrableOn
        refine ⟨hint_ind.congr_fun heq.symm measurableSet_Ioi, ?_, ?_⟩
        · have heq_norm : EqOn (fun t ↦ ‖K (t, r)‖)
              ((Ioo s r).indicator fun t ↦ |deriv Ψ r| * β t) (Ioi s) := fun t ht ↦ by
            dsimp only
            rw [Real.norm_eq_abs, show K (t, r) = ((Ioo s r).indicator fun t ↦ deriv Ψ r * β t) t
              from heq ht]
            by_cases hm : t ∈ Ioo s r
            · rw [indicator_of_mem hm, indicator_of_mem hm, abs_mul, abs_of_nonneg (hβ_nn t hm)]
            · simp [hm]
          change ∫ t in Ioi s, ‖K (t, r)‖ = π * |deriv Ψ r|
          rw [setIntegral_congr_fun measurableSet_Ioi heq_norm,
            setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
            integral_const_mul, hβ_val, mul_comm]
        · change ∫ t in Ioi s, K (t, r) = π * deriv Ψ r
          rw [setIntegral_congr_fun measurableSet_Ioi heq,
            setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
            integral_const_mul, hβ_val, mul_comm]
    have hdΨ_int : IntegrableOn (fun r : ℝ ↦ |deriv Ψ r|) (Ioi s) := by
      have hdom : IntegrableOn (fun r : ℝ ↦ C₀ * r ^ (-6 : ℝ)) (Ioi s) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1) hs).const_mul C₀
      refine hdom.mono'
        ((hΨ_smooth.continuous_deriv (by simp)).abs.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : s < r)
      have hr_pos : 0 < r := hs.trans hr
      rw [Real.norm_eq_abs, abs_abs]
      have hpow : r ^ 6 ≤ (1 + |r|) ^ 6 :=
        pow_le_pow_left₀ hr_pos.le (by rw [abs_of_pos hr_pos]; linarith) 6
      calc |deriv Ψ r| ≤ C₀ / (1 + |r|) ^ 6 := hΨ'_decay6 r
        _ ≤ C₀ / r ^ 6 := div_le_div_of_nonneg_left hC₀_nonneg (by positivity) hpow
        _ = C₀ * r ^ (-6 : ℝ) := by
            rw [div_eq_mul_inv, rpow_neg hr_pos.le,
              show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, rpow_natCast]
    have hK_int : Integrable K (μs.prod μs) :=
      (integrable_prod_iff' hK_meas).mpr
        ⟨(ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ (hK_slice_r r hr).1,
          IntegrableOn.congr_fun (hdΨ_int.const_mul π)
            (fun r hr ↦ ((hK_slice_r r hr).2.1).symm) measurableSet_Ioi⟩
    have hslice_t_eq : ∀ t ∈ Ioi s, ∫ r, K (t, r) ∂μs =
        -(√2 * π) * (gψ t * sinh t / √(cosh t - cosh s)) := fun t (ht : s < t) ↦ by
      have ht0 : 0 < t := hs.trans ht
      have heq : EqOn (fun r ↦ K (t, r)) ((Ioi t).indicator fun r ↦
          (sinh t / √(cosh t - cosh s)) * (deriv Ψ r / √(cosh r - cosh t))) (Ioi s) :=
        fun r _ ↦ by
          by_cases htr : t < r
          · dsimp only [K]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd htr h, indicator_of_mem htr]; ring
          · simp [K, htr]
      change ∫ r in Ioi s, K (t, r) = _
      rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi ht.le), integral_const_mul]
      dsimp only [gψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
      have hpi : π ≠ 0 := pi_ne_zero
      have hsq2 : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hpi, hsq2]
    have hint_goal : IntegrableOn (fun t ↦ gψ t * sinh t / √(cosh t - cosh s)) (Ioi s) := by
      have hsc : IntegrableOn (fun t ↦ -(1 / (√2 * π)) * ∫ r, K (t, r) ∂μs) (Ioi s) :=
        hK_int.integral_prod_left.const_mul (-(1 / (√2 * π)))
      refine IntegrableOn.congr_fun hsc (fun t (ht : s < t) ↦ ?_) measurableSet_Ioi
      rw [hslice_t_eq t ht]
      have hpi : π ≠ 0 := pi_ne_zero
      have hsq2 : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hpi, hsq2]
    refine ⟨hint_goal, ?_⟩
    have hlhs : ∫ t, (∫ r, K (t, r) ∂μs) ∂μs =
        -(√2 * π) * ∫ t in Ioi s, gψ t * sinh t / √(cosh t - cosh s) := by
      change ∫ t in Ioi s, (∫ r, K (t, r) ∂μs) = _
      rw [setIntegral_congr_fun measurableSet_Ioi hslice_t_eq, integral_const_mul]
    have hftc : ∫ r in Ioi s, deriv Ψ r = 0 - Ψ s :=
      integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun r _ ↦ (hΨ_smooth.differentiable (by simp) r).hasDerivAt)
        (hdΨ_int.mono' ((hΨ_smooth.continuous_deriv (by simp)).aestronglyMeasurable)
          (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]))
        hΨ_tendsto
    have hrhs : ∫ r, (∫ t, K (t, r) ∂μs) ∂μs = -π * Ψ s := by
      change ∫ r in Ioi s, (∫ t, K (t, r) ∂μs) = _
      rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ (hK_slice_r r hr).2.2,
        integral_const_mul, hftc]; ring
    have hfub := (integral_prod K hK_int).symm.trans ((integral_prod_symm K hK_int).trans hrhs)
    rw [hlhs] at hfub
    have hpi : π ≠ 0 := pi_ne_zero
    have hcalc : √2 * ∫ t in Ioi s, gψ t * sinh t / √(cosh t - cosh s) =
        (-(1 / π)) * (-(√2 * π) * ∫ t in Ioi s, gψ t * sinh t / √(cosh t - cosh s)) := by
      field_simp [hpi]
    rw [hcalc, hfub]; field_simp [hpi]
  have hleg0_pos : ∀ t > (0 : ℝ), 0 < conicalLegendre 0 t := fun t _ ↦ by
    rw [conicalLegendre_zero_left, intervalIntegral.integral_of_le (by positivity),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hm : 0 < (2 / π) * ∫ _ in Ioo (0 : ℝ) (π / 2), 1 / √(1 + sinh (t / 2) ^ 2) := by
      rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      positivity
    refine lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine setIntegral_mono_on
      (integrableOn_const (C := 1 / √(1 + sinh (t / 2) ^ 2)) (hs := measure_Ioo_lt_top.ne)) ?_
      measurableSet_Ioo fun φ _ ↦ ?_
    · have hcont : Continuous (fun φ : ℝ ↦ (√(1 + sinh (t / 2) ^ 2 * sin φ ^ 2))⁻¹) :=
        Continuous.inv₀
          (Continuous.sqrt (continuous_const.add
            (continuous_const.mul (continuous_sin.pow 2))))
          fun φ ↦ (sqrt_pos.mpr (by nlinarith [sq_nonneg (sinh (t / 2) * sin φ)])).ne'
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · simpa [one_div] using one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity))
        (sqrt_le_sqrt (by nlinarith [sin_sq_le_one φ, sq_nonneg (sinh (t / 2))]))
  let Dt : ℝ → ℝ := fun t ↦
    if t < 1 then C₁ * √(sinh 1) else 4 * C₁ * (1 + t) ^ (-3 : ℝ)
  have hDt_int : IntegrableOn Dt (Ioi 0) := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ C₁ * √(sinh 1)) (Ioo 0 1) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have h20 : IntegrableOn (fun t : ℝ ↦ 4 * C₁ * (1 + t) ^ (-3 : ℝ)) (Ioi 0) :=
      (rpow_one_add_integrableOn_Ioi (by norm_num : (-3 : ℝ) < -1)).const_mul (4 * C₁)
    have h2 : IntegrableOn (fun t : ℝ ↦ 4 * C₁ * (1 + t) ^ (-3 : ℝ)) (Ici 1) :=
      h20.mono_set fun _ (ht : 1 ≤ _) ↦ zero_lt_one.trans_le ht
    rw [show Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun ht ↦ lt_or_ge t 1 |>.imp_left (⟨ht, ·⟩),
        fun h ↦ h.elim (·.1) (zero_lt_one.trans_le ·)⟩]
    exact IntegrableOn.union
      (h1.congr_fun (fun t ht ↦ by dsimp only [Dt]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h])
        measurableSet_Ioo)
      (h2.congr_fun (fun t (ht : 1 ≤ t) ↦ by
        dsimp only [Dt]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)])
        measurableSet_Ici)
  have hDt_bd : ∀ (μ : ℝ) {t : ℝ}, 0 < t →
      ‖gψ t * conicalLegendre μ t * sinh t‖ ≤ Dt t := fun μ {t} ht ↦ by
    have hsh : 0 < sinh t := sinh_pos_iff.mpr ht
    have hgbd := (hgψ_global_bound t ht).2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hsh]
    dsimp only [Dt]
    split_ifs with hlt
    · have hsh_le : √(sinh t) ≤ √(sinh 1) := sqrt_le_sqrt (sinh_le_sinh.mpr hlt.le)
      have hpow_ge1 : 1 ≤ (1 + t) ^ 4 := one_le_pow₀ (by linarith)
      have h1 : |gψ t| * sinh t ≤ C₁ * √(sinh t) := by
        have halg : (C₁ / ((1 + t) ^ 4 * √(sinh t))) * sinh t =
            (C₁ / (1 + t) ^ 4) * √(sinh t) := by
          have hsr : √(sinh t) ^ 2 = sinh t := sq_sqrt hsh.le
          have hsr_ne : √(sinh t) ≠ 0 := (sqrt_pos.mpr hsh).ne'
          have hp_ne : (1 + t) ^ 4 ≠ 0 := by positivity
          field_simp [hsr_ne, hp_ne]
          nlinarith [hsr]
        calc |gψ t| * sinh t ≤ (C₁ / ((1 + t) ^ 4 * √(sinh t))) * sinh t :=
              mul_le_mul_of_nonneg_right hgbd hsh.le
          _ = (C₁ / (1 + t) ^ 4) * √(sinh t) := halg
          _ ≤ C₁ * √(sinh t) :=
              mul_le_mul_of_nonneg_right (div_le_self hC₁_nonneg hpow_ge1) (sqrt_nonneg _)
      calc |gψ t| * |conicalLegendre μ t| * sinh t
          ≤ |gψ t| * 1 * sinh t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_conicalLegendre_le_one μ t) (abs_nonneg _)) hsh.le
        _ = |gψ t| * sinh t := by ring
        _ ≤ C₁ * √(sinh t) := h1
        _ ≤ C₁ * √(sinh 1) := mul_le_mul_of_nonneg_left hsh_le hC₁_nonneg
    · have ht1 : 1 ≤ t := not_lt.mp hlt
      have hsh2 : 0 < sinh (t / 2) := sinh_pos_iff.mpr (half_pos ht)
      have hlog_le : log (1 + sinh (t / 2)) ≤ 1 + t := by
        rw [log_le_iff_le_exp (by positivity)]
        have hsh_le_exp : sinh (t / 2) ≤ exp (t / 2) / 2 := by
          rw [sinh_eq]; linarith [exp_pos (-(t / 2))]
        have he1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
        have hexp_ge : 1 + exp (t / 2) / 2 ≤ exp (1 + t) := by
          rw [exp_add]
          have h1 : exp (t / 2) ≤ exp t := exp_le_exp.mpr (by linarith)
          have h2 : (1 : ℝ) ≤ exp t := one_le_exp ht.le
          nlinarith
        linarith
      have hsh_ub : √(sinh t) ≤ exp (t / 2) / √2 := by
        have h1 : sinh t ≤ (exp (t / 2) / √2) ^ 2 := by
          rw [div_pow, sq_sqrt zero_lt_two.le, ← exp_nat_mul,
            show (2 : ℕ) * (t / 2) = t by ring, sinh_eq]
          linarith [exp_pos (-t)]
        rw [← sqrt_sq (by positivity : 0 ≤ exp (t / 2) / √2)]
        exact sqrt_le_sqrt h1
      have hratio : √2 * √(sinh t) / sinh (t / 2) ≤ 4 := by
        calc √2 * √(sinh t) / sinh (t / 2)
            ≤ √2 * (exp (t / 2) / √2) / (exp (t / 2) / 4) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hsh_ub (sqrt_nonneg 2))
                (by positivity) (exp_half_div_four_le_sinh_half ht1)
          _ = 4 := by
              have hs2 : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
              field_simp [hs2, (exp_pos (t / 2)).ne']
      have halg2 : (C₁ / ((1 + t) ^ 4 * √(sinh t))) *
          (√2 * log (1 + sinh (t / 2)) / sinh (t / 2)) * sinh t =
          C₁ * (√2 * √(sinh t) / sinh (t / 2)) *
            (log (1 + sinh (t / 2)) / (1 + t) ^ 4) := by
        have hsr : √(sinh t) ^ 2 = sinh t := sq_sqrt hsh.le
        have hsr_ne : √(sinh t) ≠ 0 := (sqrt_pos.mpr hsh).ne'
        have hsh2_ne : sinh (t / 2) ≠ 0 := hsh2.ne'
        have hp4_ne : (1 + t) ^ 4 ≠ 0 := by positivity
        field_simp [hsr_ne, hsh2_ne, hp4_ne]
        rw [hsr]; ring
      calc |gψ t| * |conicalLegendre μ t| * sinh t
          ≤ (C₁ / ((1 + t) ^ 4 * √(sinh t))) *
              (√2 * log (1 + sinh (t / 2)) / sinh (t / 2)) * sinh t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hgbd (abs_conicalLegendre_le_log_div μ ht)
                (abs_nonneg _) (by positivity)) hsh.le
        _ = C₁ * (√2 * √(sinh t) / sinh (t / 2)) *
              (log (1 + sinh (t / 2)) / (1 + t) ^ 4) := halg2
        _ ≤ C₁ * 4 * ((1 + t) / (1 + t) ^ 4) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hratio hC₁_nonneg)
              (div_le_div_of_nonneg_right hlog_le (by positivity)) ?_ (by positivity)
            exact div_nonneg (log_nonneg (by linarith)) (by positivity)
        _ = 4 * C₁ * (1 + t) ^ (-3 : ℝ) := by
            have hp : 1 + t > 0 := by linarith
            rw [rpow_neg hp.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
            field_simp [hp.ne']
  have hgψ_mehler : ∀ μ > (0 : ℝ), mehlerTransform gψ μ = ψ μ := fun μ hμ ↦ by
    let μIoi : Measure ℝ := volume.restrict (Ioi 0)
    let K : ℝ × ℝ → ℝ := fun p ↦
      if p.2 < p.1 then
        (√2 / π) * gψ p.1 * sinh p.1 * cos (μ * p.2) / √(cosh p.1 - cosh p.2)
      else 0
    let D : ℝ × ℝ → ℝ := fun p ↦
      if p.2 < p.1 then
        (√2 / π) * |gψ p.1| * sinh p.1 / √(cosh p.1 - cosh p.2)
      else 0
    have hopen : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
    have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      measurableSet_Ioi.prod measurableSet_Ioi
    let domKD : Set (ℝ × ℝ) := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ {p : ℝ × ℝ | p.2 < p.1}
    have hfst_maps : MapsTo Prod.fst domKD (Ioi 0) := fun _ hq ↦ hq.1.1
    have hK_meas : AEStronglyMeasurable K (μIoi.prod μIoi) := by
      let Kf : ℝ × ℝ → ℝ := fun p ↦
        (√2 / π) * gψ p.1 * sinh p.1 * cos (μ * p.2) / √(cosh p.1 - cosh p.2)
      have hcont : ContinuousOn Kf domKD := by
        intro p hp
        have hp1 : 0 < p.1 := hp.1.1
        have hp2 : 0 < p.2 := hp.1.2
        have hlt : p.2 < p.1 := hp.2
        have hpos : 0 < cosh p.1 - cosh p.2 :=
          sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hp2, abs_of_pos hp1]; exact hlt))
        have hg1 : ContinuousWithinAt (fun q : ℝ × ℝ ↦ gψ q.1) domKD p :=
          (hgψ_cont.comp continuousOn_fst hfst_maps) p hp
        exact ((((continuousWithinAt_const.mul hg1).mul
          (continuous_sinh.comp continuous_fst).continuousWithinAt).mul
          (continuous_cos.comp (continuous_const.mul continuous_snd)).continuousWithinAt).div
          (Continuous.sqrt ((continuous_cosh.comp continuous_fst).sub
            (continuous_cosh.comp continuous_snd))).continuousWithinAt
          (sqrt_pos.mpr hpos).ne')
      have h0 : AEStronglyMeasurable Kf
          ((volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).restrict {p : ℝ × ℝ | p.2 < p.1}) := by
        rw [Measure.restrict_restrict hopen.measurableSet, inter_comm]
        exact hcont.aestronglyMeasurable (hS.inter hopen.measurableSet)
      rw [Measure.prod_restrict]
      exact ((aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr h0).congr
        ((ae_restrict_mem hS).mono fun p _ ↦ by by_cases h : p.2 < p.1 <;> simp [K, Kf, h])
    have hD_meas : AEStronglyMeasurable D (μIoi.prod μIoi) := by
      let Df : ℝ × ℝ → ℝ := fun p ↦
        (√2 / π) * |gψ p.1| * sinh p.1 / √(cosh p.1 - cosh p.2)
      have hcont : ContinuousOn Df domKD := by
        intro p hp
        have hp1 : 0 < p.1 := hp.1.1
        have hp2 : 0 < p.2 := hp.1.2
        have hlt : p.2 < p.1 := hp.2
        have hpos : 0 < cosh p.1 - cosh p.2 :=
          sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hp2, abs_of_pos hp1]; exact hlt))
        have hg1 : ContinuousWithinAt (fun q : ℝ × ℝ ↦ |gψ q.1|) domKD p :=
          ((continuous_abs.comp_continuousOn hgψ_cont).comp continuousOn_fst hfst_maps) p hp
        exact (((continuousWithinAt_const.mul hg1).mul
          (continuous_sinh.comp continuous_fst).continuousWithinAt).div
          (Continuous.sqrt ((continuous_cosh.comp continuous_fst).sub
            (continuous_cosh.comp continuous_snd))).continuousWithinAt
          (sqrt_pos.mpr hpos).ne')
      have h0 : AEStronglyMeasurable Df
          ((volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).restrict {p : ℝ × ℝ | p.2 < p.1}) := by
        rw [Measure.restrict_restrict hopen.measurableSet, inter_comm]
        exact hcont.aestronglyMeasurable (hS.inter hopen.measurableSet)
      rw [Measure.prod_restrict]
      exact ((aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr h0).congr
        ((ae_restrict_mem hS).mono fun p _ ↦ by by_cases h : p.2 < p.1 <;> simp [D, Df, h])
    have hD_slice_t : ∀ t ∈ Ioi (0 : ℝ), Integrable (fun s ↦ D (t, s)) μIoi ∧
        ∫ s, ‖D (t, s)‖ ∂μIoi = |gψ t| * conicalLegendre 0 t * sinh t := fun t (ht : 0 < t) ↦ by
      have hleg0 := conicalLegendre_eq_integral_Ioo 0 ht
      simp only [zero_mul, cos_zero] at hleg0
      have h1_int : IntegrableOn (fun s ↦ 1 / √(cosh t - cosh s)) (Ioo 0 t) := by
        by_contra hnot
        have hz := integral_undef hnot
        have hpos : 0 < conicalLegendre 0 t := hleg0_pos t ht
        rw [hleg0, hz, mul_zero] at hpos; exact lt_irrefl 0 hpos
      have heq : EqOn (fun s ↦ D (t, s)) ((Ioo 0 t).indicator fun s ↦
          ((√2 / π) * |gψ t| * sinh t) * (1 / √(cosh t - cosh s))) (Ioi 0) :=
        fun s (hs : 0 < s) ↦ by
          by_cases h : s < t
          · have hm : s ∈ Ioo 0 t := ⟨hs, h⟩
            dsimp only [D]
            rw [ite_eq_left_iff.mpr fun hh ↦ absurd h hh, indicator_of_mem hm]; ring
          · simp [D, h, show s ∉ Ioo 0 t from fun hh ↦ h hh.2]
      have hint_ind : IntegrableOn ((Ioo 0 t).indicator fun s ↦
          ((√2 / π) * |gψ t| * sinh t) * (1 / √(cosh t - cosh s))) (Ioi 0) :=
        (integrable_indicator_iff measurableSet_Ioo).mpr (h1_int.const_mul _) |>.integrableOn
      refine ⟨hint_ind.congr_fun heq.symm measurableSet_Ioi, ?_⟩
      have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ D (t, s) := fun s _ ↦ by
        dsimp only [D]; split_ifs with h
        · have := sinh_pos_iff.mpr ht; positivity
        · exact le_rfl
      change ∫ s in Ioi 0, ‖D (t, s)‖ = |gψ t| * conicalLegendre 0 t * sinh t
      rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ Real.norm_of_nonneg (hnn s hs),
        setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Ioi_self, integral_const_mul]
      have h1 : ((√2 / π) * |gψ t| * sinh t) * ∫ s in Ioo 0 t, 1 / √(cosh t - cosh s) =
          (|gψ t| * sinh t) * ((√2 / π) * ∫ s in Ioo 0 t, 1 / √(cosh t - cosh s)) := by ring
      rw [h1, ← hleg0]; ring
    have hD_int : Integrable D (μIoi.prod μIoi) := by
      refine (integrable_prod_iff hD_meas).mpr
        ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hD_slice_t t ht).1, ?_⟩
      have hmeas_rhs : AEStronglyMeasurable
          (fun t : ℝ ↦ |gψ t| * conicalLegendre 0 t * sinh t) (volume.restrict (Ioi 0)) :=
        (((continuous_abs.comp_aestronglyMeasurable hgψ_meas).mul
          (continuous_conicalLegendre.comp (continuous_const.prodMk continuous_id)
            |>.aestronglyMeasurable)).mul continuous_sinh.aestronglyMeasurable)
      have hrhs_int : IntegrableOn (fun t : ℝ ↦ |gψ t| * conicalLegendre 0 t * sinh t) (Ioi 0) := by
        refine hDt_int.mono' hmeas_rhs ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hleg_nn : 0 ≤ conicalLegendre 0 t := (hleg0_pos t ht).le
        have hsh : 0 < sinh t := sinh_pos_iff.mpr ht
        have heq_n : ‖|gψ t| * conicalLegendre 0 t * sinh t‖ =
            ‖gψ t * conicalLegendre 0 t * sinh t‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_abs]
        rw [heq_n]
        exact hDt_bd 0 ht
      exact IntegrableOn.congr_fun hrhs_int
        (fun t ht ↦ ((hD_slice_t t ht).2).symm) measurableSet_Ioi
    have hK_int : Integrable K (μIoi.prod μIoi) := by
      refine hD_int.mono' hK_meas ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem hS] with ⟨t, s⟩ ⟨(ht : 0 < t), (hs : 0 < s)⟩
      dsimp only [K, D]
      split_ifs with hlt
      · have hpos : 0 < cosh t - cosh s :=
          sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hs, abs_of_pos ht]; exact hlt))
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
          abs_of_pos (sinh_pos_iff.mpr ht), abs_of_pos (sqrt_pos.mpr hpos)]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)) (sqrt_nonneg _)
      · simp
    have hlhs : ∫ t, (∫ s, K (t, s) ∂μIoi) ∂μIoi = mehlerTransform gψ μ := by
      rw [mehlerTransform_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have heq : EqOn (fun s ↦ K (t, s)) ((Ioo 0 t).indicator fun s ↦
          (gψ t * sinh t) * ((√2 / π) * (cos (μ * s) / √(cosh t - cosh s)))) (Ioi 0) :=
        fun s (hs : 0 < s) ↦ by
          by_cases h : s < t
          · have hm : s ∈ Ioo 0 t := ⟨hs, h⟩
            dsimp only [K]
            rw [ite_eq_left_iff.mpr fun hh ↦ absurd h hh, indicator_of_mem hm]; ring
          · simp [K, h, show s ∉ Ioo 0 t from fun hh ↦ h hh.2]
      change ∫ s in Ioi 0, K (t, s) = gψ t * conicalLegendre μ t * sinh t
      rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Ioi_self, integral_const_mul, integral_const_mul,
        ← conicalLegendre_eq_integral_Ioo μ ht]; ring
    have hrhs : ∫ s, (∫ t, K (t, s) ∂μIoi) ∂μIoi = ψ μ := by
      have hinner : EqOn (fun s ↦ ∫ t, K (t, s) ∂μIoi)
          (fun s ↦ (1 / π) * (cos (μ * s) * Ψ s)) (Ioi 0) := fun s (hs : 0 < s) ↦ by
        have heq : EqOn (fun t ↦ K (t, s)) ((Ioi s).indicator fun t ↦
            ((1 / π) * cos (μ * s) * √2) * (gψ t * sinh t / √(cosh t - cosh s))) (Ioi 0) :=
          fun t _ ↦ by
            by_cases h : s < t
            · dsimp only [K]; rw [ite_eq_left_iff.mpr fun hh ↦ absurd h hh,
                indicator_of_mem h]; ring
            · simp [K, h]
        change ∫ t in Ioi 0, K (t, s) = (1 / π) * (cos (μ * s) * Ψ s)
        rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
          inter_eq_right.mpr (Ioi_subset_Ioi hs.le), integral_const_mul, ← (hgψ_abel s hs).2]
        ring
      change ∫ s in Ioi 0, (∫ t, K (t, s) ∂μIoi) = ψ μ
      rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, ← hΨ_inv μ hμ]
    have h1 := integral_prod K hK_int
    rw [hlhs] at h1
    rw [← h1, integral_prod_symm K hK_int, hrhs]
  let fψ : ℝ → ℝ := fun x ↦ if x ∈ Ioo (0 : ℝ) 1 then x⁻¹ * gψ (arcosh x⁻¹) else 0
  obtain ⟨hψ_bij, hψ_deriv⟩ := bijOn_inv_cosh
  have hfψ_cont : ContinuousOn fψ (Ioo 0 1) := by
    have hinv_c : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) :=
      continuousOn_id.inv₀ fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne'
    have harc_c : ContinuousOn (fun x : ℝ ↦ arcosh x⁻¹) (Ioo 0 1) :=
      continuousOn_arcosh.comp hinv_c fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦
        (one_le_inv₀ hx.1).mpr hx.2.le
    have h1 : ContinuousOn (fun x : ℝ ↦ x⁻¹ * gψ (arcosh x⁻¹)) (Ioo 0 1) :=
      hinv_c.mul (hgψ_cont.comp harc_c fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦
        arcosh_pos ((one_lt_inv₀ hx.1).mpr hx.2))
    exact h1.congr fun x hx ↦ by dsimp only [fψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  have hfψ_meas : AEStronglyMeasurable fψ (volume.restrict (Ioo 0 1)) :=
    hfψ_cont.aestronglyMeasurable measurableSet_Ioo
  have hfψ_sq_int : IntegrableOn (fun x ↦ ‖fψ x‖ ^ 2) (Ioo 0 1) := by
    rw [← hψ_bij.image_eq,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_bij.injOn]
    refine hgψ_L2_sinh.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    have hx := hψ_bij.mapsTo ht
    have hch : 0 < cosh t := cosh_pos t
    rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos (sinh_pos_iff.mpr ht), abs_pow, abs_of_pos hch,
      Real.norm_eq_abs, sq_abs]
    dsimp only [fψ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, inv_inv, arcosh_cosh ht.le]
    field_simp [hch.ne']
  have hfψ_mem : MemLp fψ 2 (volume.restrict (Ioo 0 1)) :=
    (memLp_two_iff_integrable_sq_norm hfψ_meas).mpr hfψ_sq_int
  refine ⟨fψ, hfψ_mem, ?_⟩
  let a : ℕ → ℝ := fun n ↦ 1 / (n + 3 : ℝ)
  have ha0 : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have ha_lt_half : ∀ n, a n < 1 / 2 := fun n ↦ by
    dsimp only [a]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2) |>.congr fun n ↦ by
      dsimp only [Function.comp_apply, a]; push_cast; ring
  let Kn : ℕ → Set ℝ := fun n ↦ Icc (a n) (1 - a n)
  have hKn_sub : ∀ n, Kn n ⊆ Ioo 0 1 := fun n x hx ↦
    ⟨lt_of_lt_of_le (ha0 n) hx.1, lt_of_le_of_lt hx.2 (by linarith [ha0 n])⟩
  let fn : ℕ → ℝ → ℝ := fun n ↦ (Kn n).indicator fψ
  have hfn_bdd_ex : ∀ n, ∃ B ≥ 0, ∀ x ∈ Ioo (0 : ℝ) 1, |fn n x| ≤ B := fun n ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfψ_cont.mono (hKn_sub n))
    refine ⟨max B 0, le_max_right _ _, fun x _ ↦ ?_⟩
    dsimp only [fn]
    by_cases hxK : x ∈ Kn n
    · rw [indicator_of_mem hxK, ← Real.norm_eq_abs]; exact (hB x hxK).trans (le_max_left _ _)
    · rw [indicator_of_notMem hxK, abs_zero]; exact le_max_right _ _
  have hfn_meas : ∀ n, AEStronglyMeasurable (fn n) (volume.restrict (Ioo 0 1)) :=
    fun n ↦ hfψ_meas.indicator measurableSet_Icc
  have hfn_mem : ∀ n, MemLp (fn n) 2 (volume.restrict (Ioo 0 1)) := fun n ↦ by
    obtain ⟨B, _, hB⟩ := hfn_bdd_ex n
    exact MemLp.of_bound (hfn_meas n) B
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hB x hx)
  have hfn_L2 : Tendsto (fun n ↦ (hfn_mem n).toLp (fn n)) atTop (𝓝 (hfψ_mem.toLp fψ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_eq : ∀ n, ‖(hfn_mem n).toLp (fn n) - hfψ_mem.toLp fψ‖ ^ 2 =
        ∫ x in Ioo (0 : ℝ) 1, (Kn n)ᶜ.indicator (fun x ↦ ‖fψ x‖ ^ 2) x := fun n ↦ by
      have hm := (hfn_mem n).sub hfψ_mem
      rw [show (hfn_mem n).toLp (fn n) - hfψ_mem.toLp fψ = hm.toLp (fn n - fψ) from
        (MemLp.toLp_sub (hfn_mem n) hfψ_mem).symm, MemLp.norm_toLp_sq]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      dsimp only [fn, Pi.sub_apply]
      by_cases hxK : x ∈ Kn n
      · simp [indicator_of_mem hxK, show x ∉ (Kn n)ᶜ from not_not.mpr hxK]
      · simp [hxK]
    have hsq_tendsto : Tendsto (fun n ↦ ‖(hfn_mem n).toLp (fn n) - hfψ_mem.toLp fψ‖ ^ 2)
        atTop (𝓝 0) := by
      simp_rw [hsq_eq]
      have hdom_lim : Tendsto
          (fun n ↦ ∫ x in Ioo (0 : ℝ) 1, (Kn n)ᶜ.indicator (fun x ↦ ‖fψ x‖ ^ 2) x)
          atTop (𝓝 (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖fψ x‖ ^ 2)
          (fun _ ↦ hfψ_sq_int.aestronglyMeasurable.indicator measurableSet_Icc.compl)
          hfψ_sq_int (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
        · rw [Real.norm_eq_abs]
          by_cases hxK : x ∈ (Kn n)ᶜ
          · rw [indicator_of_mem hxK, abs_of_nonneg (sq_nonneg _)]
          · rw [indicator_of_notMem hxK, abs_zero]; exact sq_nonneg _
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x ⟨hx0, hx1⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [(tendsto_order.mp ha_tendsto).2 x hx0,
            (tendsto_order.mp ha_tendsto).2 (1 - x) (sub_pos.mpr hx1)] with n hn1 hn2
          have hxK : x ∈ Kn n := ⟨hn1.le, by linarith⟩
          rw [indicator_of_notMem (not_not.mpr hxK)]
      rwa [integral_zero] at hdom_lim
    have hsqrt := Continuous.tendsto continuous_sqrt 0
    rw [sqrt_zero] at hsqrt
    exact (hsqrt.comp hsq_tendsto).congr fun _ ↦ sqrt_sq (norm_nonneg _)
  have hU_L2 : Tendsto (fun n ↦ uTransformIsometry ((hfn_mem n).toLp (fn n)))
      atTop (𝓝 (uTransformIsometry (hfψ_mem.toLp fψ))) :=
    uTransformIsometry.continuous.continuousAt.tendsto.comp hfn_L2
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hU_L2).exists_seq_tendsto_ae
  have hpoint_μ : ∀ μ > (0 : ℝ), Tendsto (fun n ↦ uTransformFun (fn n) μ) atTop (𝓝 (ψ μ)) :=
    fun μ hμ ↦ by
      rw [← hgψ_mehler μ hμ, mehlerTransform_def]
      have hu_pull : ∀ n, uTransformFun (fn n) μ =
          ∫ t in Ioi (0 : ℝ),
            (Icc (arcosh (1 - a n)⁻¹) (arcosh (a n)⁻¹)).indicator
              (fun t ↦ gψ t * conicalLegendre μ t * sinh t) t := fun n ↦ by
        rw [uTransformFun_def, ← hψ_bij.image_eq,
          MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
            hψ_deriv hψ_bij.injOn]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hx := hψ_bij.mapsTo ht
        have hch : 0 < cosh t := cosh_pos t
        have ha_pos : 0 < a n := ha0 n
        have h1a_pos : 0 < 1 - a n := by linarith [ha_lt_half n]
        have ha_inv_gt : 1 < (a n)⁻¹ := (one_lt_inv₀ ha_pos).mpr (by linarith [ha_lt_half n])
        have h1a_inv_gt : 1 < (1 - a n)⁻¹ := (one_lt_inv₀ h1a_pos).mpr (by linarith)
        have hmem_iff : (cosh t)⁻¹ ∈ Kn n ↔
            t ∈ Icc (arcosh (1 - a n)⁻¹) (arcosh (a n)⁻¹) := by
          simp only [Kn, mem_Icc]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · have hc : (1 - a n)⁻¹ ≤ cosh t := (inv_le_comm₀ h1a_pos hch).mpr h2
              have hm := (arcosh_le_arcosh (inv_pos.mpr h1a_pos) hch).mpr hc
              rwa [arcosh_cosh ht.le] at hm
            · have hc : cosh t ≤ (a n)⁻¹ := (le_inv_comm₀ ha_pos hch).mp h1
              have hm := (arcosh_le_arcosh hch (inv_pos.mpr ha_pos)).mpr hc
              rwa [arcosh_cosh ht.le] at hm
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · apply (le_inv_comm₀ ha_pos hch).mpr
              rw [← cosh_arcosh ha_inv_gt.le]
              exact cosh_le_cosh.mpr
                (by rw [abs_of_pos ht, abs_of_pos (arcosh_pos ha_inv_gt)]; exact h2)
            · apply (inv_le_comm₀ h1a_pos hch).mp
              rw [← cosh_arcosh h1a_inv_gt.le]
              exact cosh_le_cosh.mpr
                (by rw [abs_of_pos (arcosh_pos h1a_inv_gt), abs_of_pos ht]; exact h1)
        rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos (sinh_pos_iff.mpr ht), abs_pow,
          abs_of_pos hch]
        dsimp only [fn]
        by_cases hm : (cosh t)⁻¹ ∈ Kn n
        · rw [indicator_of_mem hm, indicator_of_mem (hmem_iff.mp hm),
            carlemanUnitEigenfun_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2.le⟩ h]
          dsimp only [fψ]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, inv_inv, arcosh_cosh ht.le]
          field_simp [hch.ne']
        · rw [indicator_of_notMem hm, indicator_of_notMem (mt hmem_iff.mpr hm), zero_mul, mul_zero]
      simp_rw [hu_pull]
      have hbase_meas : AEStronglyMeasurable
          (fun t : ℝ ↦ gψ t * conicalLegendre μ t * sinh t) (volume.restrict (Ioi 0)) :=
        ((hgψ_meas.mul (continuous_conicalLegendre.comp (continuous_const.prodMk continuous_id)
          |>.aestronglyMeasurable)).mul continuous_sinh.aestronglyMeasurable)
      refine tendsto_integral_of_dominated_convergence Dt
        (fun _ ↦ hbase_meas.indicator measurableSet_Icc) hDt_int
        (fun n ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_) ?_
      · by_cases hm : t ∈ Icc (arcosh (1 - a n)⁻¹) (arcosh (a n)⁻¹)
        · rw [indicator_of_mem hm]; exact hDt_bd μ ht
        · rw [indicator_of_notMem hm, norm_zero]
          exact le_trans (norm_nonneg _) (hDt_bd μ ht)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        refine tendsto_const_nhds.congr' ?_
        have hch_gt1 : 1 < cosh t := (one_lt_cosh).mpr ht.ne'
        have h1_sub_pos : 0 < 1 - (cosh t)⁻¹ :=
          sub_pos.mpr (inv_lt_one_of_one_lt₀ hch_gt1)
        filter_upwards [(tendsto_order.mp ha_tendsto).2 (cosh t)⁻¹ (inv_pos.mpr (cosh_pos t)),
          (tendsto_order.mp ha_tendsto).2 (1 - (cosh t)⁻¹) h1_sub_pos] with n hn1 hn2
        have h1a_pos : 0 < 1 - a n := by linarith [ha_lt_half n]
        have hm1 : arcosh (1 - a n)⁻¹ ≤ t := by
          have hc : (1 - a n)⁻¹ ≤ cosh t := (inv_le_comm₀ h1a_pos (cosh_pos t)).mpr (by linarith)
          have hm := (arcosh_le_arcosh (inv_pos.mpr h1a_pos) (cosh_pos t)).mpr hc
          rwa [arcosh_cosh ht.le] at hm
        have hm2 : t ≤ arcosh (a n)⁻¹ := by
          have hc : cosh t ≤ (a n)⁻¹ := (le_inv_comm₀ (ha0 n) (cosh_pos t)).mp hn1.le
          have hm := (arcosh_le_arcosh (cosh_pos t) (inv_pos.mpr (ha0 n))).mpr hc
          rwa [arcosh_cosh ht.le] at hm
        have ht_mem : t ∈ Icc (arcosh (1 - a n)⁻¹) (arcosh (a n)⁻¹) := ⟨hm1, hm2⟩
        rw [indicator_of_mem ht_mem]
  have hae_all : ∀ᵐ μ ∂mehlerMeasure,
      ∀ k : ℕ, (uTransformIsometry ((hfn_mem (ns k)).toLp (fn (ns k)))) μ =
        uTransformFun (fn (ns k)) μ :=
    ae_all_iff.mpr fun k ↦ by
      obtain ⟨B, hB0, hB⟩ := hfn_bdd_ex (ns k)
      have heq_lp : (hfn_mem (ns k)).toLp (fn (ns k)) =
          (MemLp.of_bound (hfn_meas (ns k)) B
            ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
              rw [Real.norm_eq_abs]; exact hB x hx)).toLp (fn (ns k)) :=
        MemLp.toLp_congr _ _ Filter.EventuallyEq.rfl
      rw [heq_lp]
      exact uTransformIsometry_toLp_ae_eq_of_bdd (hfn_meas (ns k)) hB0 hB
  have hae_pos : ∀ᵐ μ ∂mehlerMeasure, 0 < μ := by
    rw [mehlerMeasure_def, ae_withDensity_iff measurable_mehlerWeight]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ _
    exact hμ
  filter_upwards [hns_ae, hae_all, hae_pos] with μ hμ_lim hμ_eq hμ_pos
  refine tendsto_nhds_unique hμ_lim ?_
  simp_rw [hμ_eq]
  exact (hpoint_μ μ hμ_pos).comp hns_mono.tendsto_atTop

/-- Surjectivity of `uTransformIsometry`: its range is closed (by completeness of `L²(0, 1)`) and
contains every `ψ ∈ C_c^\infty((0, ∞))`, so any orthogonal vector vanishes almost everywhere on
`(0, ∞)` by `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`. -/
private lemma uTransformIsometry_surjective :
    Function.Surjective uTransformIsometry := by
  let K : Submodule ℝ (Lp ℝ 2 mehlerMeasure) := LinearMap.range uTransformIsometry.toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 mehlerMeasure)) := by
    change IsClosed (Set.range uTransformIsometry)
    exact uTransformIsometry.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_top : K = ⊤ := by
    rw [← K.orthogonal_orthogonal, Submodule.eq_top_iff']
    intro v w hw_orth
    suffices hw0 : w = 0 by rw [hw0, inner_zero_left]
    have hw_lt_top : ∀ᵐ μ ∂volume.restrict (Ioi 0), mehlerWeight μ < (⊤ : ℝ≥0∞) :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have hw_nonneg : ∀ μ ∈ Ioi (0 : ℝ), 0 ≤ μ * tanh (π * μ) := fun μ (hμ : 0 < μ) ↦ by
      rw [tanh_eq_sinh_div_cosh]
      exact mul_nonneg hμ.le (div_nonneg (sinh_pos_iff.mpr (mul_pos pi_pos hμ)).le (cosh_pos _).le)
    let wf : ℝ → ℝ := ⇑w
    let h : ℝ → ℝ := fun μ ↦ (mehlerWeight μ).toReal * wf μ
    have hh_loc : LocallyIntegrableOn h (Ioi 0) volume := by
      have hw_loc : LocallyIntegrable wf mehlerMeasure :=
        (Lp.memLp w).locallyIntegrable (by norm_num)
      intro x hx
      obtain ⟨U, hU_nhds, hU_int⟩ := hw_loc x
      obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hU_nhds
      have hw_intV :
          Integrable wf (((volume.restrict (Ioi 0)).withDensity mehlerWeight).restrict V) :=
        hU_int.mono_set hV_sub
      rw [restrict_withDensity hV_open.measurableSet,
        integrable_withDensity_iff_integrable_smul₀' measurable_mehlerWeight.aemeasurable
          (ae_restrict_of_ae hw_lt_top), Measure.restrict_comm hV_open.measurableSet] at hw_intV
      refine ⟨V ∩ Ioi 0, inter_mem (nhdsWithin_le_nhds (hV_open.mem_nhds hxV))
        self_mem_nhdsWithin, ?_⟩
      rw [IntegrableOn, inter_comm, ← Measure.restrict_restrict measurableSet_Ioi]
      exact hw_intV
    have hh_zero : ∀ᵐ μ ∂volume, μ ∈ Ioi (0 : ℝ) → h μ = 0 := by
      refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_loc
        fun ψ hψ_smooth hψ_supp hψ_pos ↦ ?_
      obtain ⟨fψ, hfψ, hU_ae⟩ :=
        exists_uTransformIsometry_ae_eq_of_contDiff_support hψ_smooth hψ_supp hψ_pos
      have horth : ⟪uTransformIsometry (hfψ.toLp fψ), w⟫_ℝ = 0 :=
        (K.mem_orthogonal w).mp hw_orth _ ⟨hfψ.toLp fψ, rfl⟩
      rw [L2.inner_def] at horth
      have horth' : ∫ μ in Ioi (0 : ℝ),
          (mehlerWeight μ).toReal • ⟪(uTransformIsometry (hfψ.toLp fψ)) μ, wf μ⟫_ℝ = 0 := by
        rwa [← integral_withDensity_eq_integral_toReal_smul measurable_mehlerWeight hw_lt_top]
      have hsupp_out : ∀ μ ∉ Ioi (0 : ℝ), ψ μ • h μ = 0 := fun μ hμ ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hμ (hψ_pos hm)), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_out]
      refine Eq.trans ?_ horth'
      refine integral_congr_ae ?_
      have hU_vol : ⇑(uTransformIsometry (hfψ.toLp fψ)) =ᵐ[volume.restrict (Ioi 0)] ψ := by
        have hU_ae' : ∀ᵐ μ ∂(volume.restrict (Ioi 0)).withDensity mehlerWeight,
            (uTransformIsometry (hfψ.toLp fψ)) μ = ψ μ := hU_ae
        rw [ae_withDensity_iff measurable_mehlerWeight] at hU_ae'
        filter_upwards [hU_ae', ae_restrict_mem measurableSet_Ioi] with μ hμ_imp (hμ : 0 < μ)
        have hpos : mehlerWeight μ ≠ 0 := by
          rw [mehlerWeight_def, ne_eq, ENNReal.ofReal_eq_zero, not_le, tanh_eq_sinh_div_cosh]
          exact mul_pos hμ (div_pos (sinh_pos_iff.mpr (mul_pos pi_pos hμ)) (cosh_pos _))
        exact hμ_imp hpos
      filter_upwards [hU_vol] with μ hμ_eq
      dsimp only [h]
      rw [smul_eq_mul, smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real, hμ_eq]
      ring
    apply Lp.ext
    have hz_ae : ∀ᵐ μ ∂(volume.restrict (Ioi 0)).withDensity mehlerWeight,
        (0 : Lp ℝ 2 mehlerMeasure) μ = 0 := Lp.coeFn_zero ℝ 2 mehlerMeasure
    rw [Filter.EventuallyEq]
    change ∀ᵐ μ ∂(volume.restrict (Ioi 0)).withDensity mehlerWeight,
      wf μ = (0 : Lp ℝ 2 mehlerMeasure) μ
    rw [ae_withDensity_iff measurable_mehlerWeight] at hz_ae ⊢
    have hh_res : ∀ᵐ μ ∂volume.restrict (Ioi 0), h μ = 0 :=
      (ae_restrict_iff' measurableSet_Ioi).mpr hh_zero
    filter_upwards [hz_ae, hh_res, ae_restrict_mem measurableSet_Ioi]
      with μ hz0 hh0 (hμ : 0 < μ) hne
    rw [hz0 hne]
    dsimp only [h] at hh0
    have hw_pos : 0 < (mehlerWeight μ).toReal := by
      rw [mehlerWeight_def, ENNReal.toReal_ofReal (hw_nonneg μ hμ), tanh_eq_sinh_div_cosh]
      exact mul_pos hμ (div_pos (sinh_pos_iff.mpr (mul_pos pi_pos hμ)) (cosh_pos _))
    exact (mul_eq_zero.mp hh0).resolve_left hw_pos.ne'
  intro y
  exact Submodule.eq_top_iff'.mp hK_top y

/-- **Unitary unit-interval Mehler–Fock $u$-transform equivalence**
`Lp ℝ 2 (volume.restrict (Ioo 0 1)) ≃ₗᵢ[ℝ] Lp ℝ 2 mehlerMeasure`. -/
def uTransformEquiv :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≃ₗᵢ[ℝ] Lp ℝ 2 mehlerMeasure :=
  LinearIsometryEquiv.ofSurjective uTransformIsometry uTransformIsometry_surjective

/-- Norm preservation under `uTransformEquiv`. -/
theorem norm_uTransformEquiv (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖uTransformEquiv u‖ = ‖u‖ :=
  uTransformEquiv.norm_map u

/-- Inner-product (Parseval) preservation under `uTransformEquiv`. -/
theorem inner_uTransformEquiv (u v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪uTransformEquiv u, uTransformEquiv v⟫_ℝ = ⟪u, v⟫_ℝ :=
  uTransformEquiv.inner_map_map u v

/-- For every measurable function `f` bounded on `(0, 1)`, `uTransformEquiv` applied to its
`L²(0, 1)` class agrees `mehlerMeasure`-almost everywhere with `uTransformFun f`. -/
theorem uTransformEquiv_toLp_ae_eq {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 1))) {B : ℝ} (hB : 0 ≤ B)
    (hf_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ B) :
    have hf : MemLp f 2 (volume.restrict (Ioo 0 1)) :=
      MemLp.of_bound hf_meas B
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hf_bdd x hx)
    ⇑(uTransformEquiv (hf.toLp f)) =ᵐ[mehlerMeasure] uTransformFun f := by
  intro hf
  exact uTransformIsometry_toLp_ae_eq_of_bdd hf_meas hB hf_bdd

/-- Pointwise $u$-transform of the Carleman kernel section `y ↦ (x + y)⁻¹` for `x ∈ (0, 1]`:
`uTransformFun (fun y ↦ 1 / (x + y)) μ = (π / cosh (π * μ)) * carlemanUnitEigenfun x μ`. -/
theorem uTransformFun_one_div_add {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (μ : ℝ) :
    uTransformFun (fun y : ℝ ↦ 1 / (x + y)) μ =
      (π / cosh (π * μ)) * carlemanUnitEigenfun x μ := by
  rw [uTransformFun_def, ← integral_Ioo_carlemanUnitEigenfun_div_add hx0 hx1 μ]
  exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by ring

/-- Spectral `L²(mehlerMeasure)` image of the Carleman kernel section `y ↦ (x + y)⁻¹` for
`x ∈ (0, 1]`: `uTransformEquiv (toLp (fun y ↦ 1 / (x + y)))` agrees almost everywhere with
`μ ↦ (π / cosh (π * μ)) * carlemanUnitEigenfun x μ`. -/
theorem uTransformEquiv_one_div_add_ae_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    have hf_meas : AEStronglyMeasurable (fun y : ℝ ↦ 1 / (x + y))
        (volume.restrict (Ioo 0 1)) :=
      (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun _ (hy : _ ∈ Ioo (0 : ℝ) 1) ↦ (add_pos hx0 hy.1).ne').aestronglyMeasurable
        measurableSet_Ioo
    have hf : MemLp (fun y : ℝ ↦ 1 / (x + y)) 2 (volume.restrict (Ioo 0 1)) :=
      MemLp.of_bound hf_meas x⁻¹ ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (add_pos hx0 hy.1)), one_div]
        exact inv_anti₀ hx0 (by linarith [hy.1]))
    ⇑(uTransformEquiv (hf.toLp fun y : ℝ ↦ 1 / (x + y))) =ᵐ[mehlerMeasure]
      fun μ ↦ (π / cosh (π * μ)) * carlemanUnitEigenfun x μ := by
  intro hf_meas hf
  filter_upwards [uTransformEquiv_toLp_ae_eq hf_meas (inv_nonneg.mpr hx0.le)
    (fun y hy ↦ by
      rw [abs_of_pos (one_div_pos.mpr (add_pos hx0 hy.1)), one_div]
      exact inv_anti₀ hx0 (by linarith [hy.1]))] with μ hμ
  exact hμ.trans (uTransformFun_one_div_add hx0 hx1 μ)

end MeasureTheory
