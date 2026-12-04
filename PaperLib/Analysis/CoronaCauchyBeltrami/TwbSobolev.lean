module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback
public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Sobolev Regularity, Weighted Area Inequalities, and Smooth Approximation for Quasiconformal Maps

This module establishes the first-order Sobolev and area-distortion infrastructure used in the
pure-proof under standard Lean axioms of the Teichmüller–Wittich–Belinskii bi-Lipschitz chord-arc
theorem:

- Pointwise identification of the real Fréchet Jacobian determinant with `Complex.complexJacobian`,
  the operator-norm bound `‖Df‖ ≤ ‖∂_z f‖ + ‖∂_{\bar z} f‖`, and the sharp pointwise dilatation
  inequalities `‖Df‖^2 ≤ K * J_f` and `‖Df‖^2 ≤ ((1 + ‖μ‖) / (1 - ‖μ‖)) * J_f`.
- A weighted area inequality (`Complex.lintegral_complexJacobian_mul_le`) bounding planar
  Lebesgue integrals weighted by the complex Jacobian `J_f` against integrals over `f '' U`.
- Identification of `fderiv ℝ f` and `planarWirtingerDerivBar f` as distributional (weak)
  derivatives on `ℂ` for every global analytic `K`-quasiconformal homeomorphism
  (`Complex.IsQuasiconformalHomeomorphOn.hasWeakFDerivOn`,
  `Complex.IsQuasiconformalHomeomorphOn.hasWeakConjWirtingerDerivOn`).
- A public smooth approximation lemma (`Complex.exists_smooth_approx_of_isCompact_closure`)
  providing uniform and `L¹`-gradient mollifier approximants on relatively compact open subsets.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate Convolution Distributions ENNReal NNReal Topology

section LinearAlgebraAndArea

/-- The real determinant of the Fréchet differential `fderiv ℝ f z : ℂ →L[ℝ] ℂ` equals the complex
Jacobian `complexJacobian f z = ‖∂_z f(z)‖^2 - ‖∂_{\bar z} f(z)‖^2`. -/
theorem fderiv_det_eq_complexJacobian (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = complexJacobian f z := by
  let L : ℂ →L[ℝ] ℂ := fderiv ℝ f z
  have hdet : L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [hdet, complexJacobian_apply, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDerivBar_eq_fderiv]
  change (L 1).re * (L I).im - (L I).re * (L 1).im =
    ‖(2 : ℂ)⁻¹ * (L 1 - I * L I)‖ ^ 2 - ‖(2 : ℂ)⁻¹ * (L 1 + I * L I)‖ ^ 2
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, mul_re, mul_im, sub_re, sub_im, add_re, add_im,
    inv_re, inv_im, re_ofNat, im_ofNat, I_re, I_im]
  ring

/-- The real operator norm of `fderiv ℝ f z` is bounded above by the sum of the moduli of its
holomorphic and antiholomorphic Wirtinger derivatives. -/
theorem norm_fderiv_le_norm_wirtinger_add (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ≤ ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
  calc ‖planarWirtingerDeriv f z * v + planarWirtingerDerivBar f z * conj v‖
      ≤ ‖planarWirtingerDeriv f z * v‖ + ‖planarWirtingerDerivBar f z * conj v‖ :=
        norm_add_le _ _
    _ = ‖planarWirtingerDeriv f z‖ * ‖v‖ + ‖planarWirtingerDerivBar f z‖ * ‖v‖ := by
        rw [norm_mul, norm_mul, RCLike.norm_conj]
    _ = (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) * ‖v‖ := by ring

/-- Pointwise algebraic dilatation inequality: if `0 ≤ c < 1` and `0 ≤ b ≤ c * a`, then
`(a + b)^2 ≤ ((1 + c) / (1 - c)) * (a^2 - b^2)`. -/
theorem add_sq_le_dilatation_mul_sq_sub_sq {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc1 : c < 1) (hbc : b ≤ c * a) :
    (a + b) ^ 2 ≤ ((1 + c) / (1 - c)) * (a ^ 2 - b ^ 2) := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  rw [div_mul_eq_mul_div, le_div_iff₀ h1mc]
  have hdiff : (1 + c) * (a ^ 2 - b ^ 2) - (a + b) ^ 2 * (1 - c) =
      2 * (a + b) * (c * a - b) := by ring
  nlinarith

/-- Pointwise quasiconformal gradient-to-Jacobian distortion with eccentricity `c < 1`. -/
theorem sq_norm_fderiv_le_dilatation_mul_complexJacobian {c : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hc1 : c < 1) (hbel : ‖planarWirtingerDerivBar f z‖ ≤ c * ‖planarWirtingerDeriv f z‖) :
    ‖fderiv ℝ f z‖ ^ 2 ≤ ((1 + c) / (1 - c)) * complexJacobian f z := by
  have h1 : ‖fderiv ℝ f z‖ ^ 2 ≤
      (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_norm_wirtinger_add f z) 2
  exact h1.trans (add_sq_le_dilatation_mul_sq_sub_sq (norm_nonneg _) (norm_nonneg _) hc1 hbel)

/-- Pointwise quasiconformal gradient-to-Jacobian bound `‖Df(z)‖^2 ≤ K * J_f(z)` under the
dilatation bound `‖∂_{\bar z} f(z)‖ ≤ beltramiEccentricity K * ‖∂_z f(z)‖` for `1 ≤ K`. -/
theorem sq_norm_fderiv_le_mul_complexJacobian {K : ℝ} {f : ℂ → ℂ} {z : ℂ} (hK : 1 ≤ K)
    (hbel : ‖planarWirtingerDerivBar f z‖ ≤
      beltramiEccentricity K * ‖planarWirtingerDeriv f z‖) :
    ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z := by
  have hlt : beltramiEccentricity K < 1 := by
    rw [beltramiEccentricity_def, div_lt_one (by linarith)]
    linarith
  have hKeq : (1 + beltramiEccentricity K) / (1 - beltramiEccentricity K) = K := by
    rw [beltramiEccentricity_def]
    field_simp [show K + 1 ≠ 0 by linarith]
    ring
  simpa only [hKeq] using sq_norm_fderiv_le_dilatation_mul_complexJacobian hlt hbel

/-- Weighted planar area inequality: for an injective map `f` on a measurable set `U ⊆ ℂ` that is
`ℝ`-differentiable a.e. on `U` with `complexJacobian f z ≥ 0` a.e. on `U`, and any nonnegative
weight `g : ℂ → ℝ≥0∞`, the Jacobian-weighted pullback integral over `U` is at most the integral
of `g` over `f '' U`. -/
theorem lintegral_complexJacobian_mul_le {f : ℂ → ℂ} {U : Set ℂ} (hU : MeasurableSet U)
    (hinj : Set.InjOn f U)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict U, DifferentiableAt ℝ f z)
    (hJ : ∀ᵐ z : ℂ ∂volume.restrict U, 0 ≤ complexJacobian f z)
    (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in U, ENNReal.ofReal (complexJacobian f z) * g (f z) ∂volume ≤
      ∫⁻ w in f '' U, g w ∂volume := by
  let B : Set ℂ := {z ∈ U | DifferentiableAt ℝ f z ∧ 0 ≤ complexJacobian f z}
  have hBU_sub : B ⊆ U := fun _ hz ↦ hz.1
  have hBU_ae : (B : Set ℂ) =ᵐ[volume] U := by
    have hdiff_mem : ∀ᵐ z : ℂ ∂volume, z ∈ U → DifferentiableAt ℝ f z :=
      (ae_restrict_iff' hU).mp hdiff
    have hJ_mem : ∀ᵐ z : ℂ ∂volume, z ∈ U → 0 ≤ complexJacobian f z :=
      (ae_restrict_iff' hU).mp hJ
    filter_upwards [hdiff_mem, hJ_mem] with z hdz hJz
    exact ⟨fun hz ↦ hz.1, fun hzU ↦ ⟨hzU, hdz hzU, hJz hzU⟩⟩
  have hB_null : NullMeasurableSet B volume := hU.nullMeasurableSet.congr hBU_ae.symm
  obtain ⟨S, hSB, hS_meas, hSB_ae⟩ := hB_null.exists_measurable_subset_ae_eq
  have hSU_sub : S ⊆ U := hSB.trans hBU_sub
  have hSU_ae : (S : Set ℂ) =ᵐ[volume] U := hSB_ae.trans hBU_ae
  have hderiv : ∀ z ∈ S, HasFDerivWithinAt f (fderiv ℝ f z) S z := fun z hz ↦
    (hSB hz).2.1.hasFDerivAt.hasFDerivWithinAt
  have hdet_eq : ∀ z ∈ S, ENNReal.ofReal (complexJacobian f z) * g (f z) =
      ENNReal.ofReal |(fderiv ℝ f z).det| * g (f z) := fun z hz ↦ by
    rw [fderiv_det_eq_complexJacobian, abs_of_nonneg (hSB hz).2.2]
  calc ∫⁻ z in U, ENNReal.ofReal (complexJacobian f z) * g (f z) ∂volume
      = ∫⁻ z in S, ENNReal.ofReal (complexJacobian f z) * g (f z) ∂volume :=
        setLIntegral_congr hSU_ae.symm
    _ = ∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ f z).det| * g (f z) ∂volume :=
        setLIntegral_congr_fun hS_meas hdet_eq
    _ = ∫⁻ w in f '' S, g w ∂volume :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas hderiv
          (hinj.mono hSU_sub) g).symm
    _ ≤ ∫⁻ w in f '' U, g w ∂volume :=
        lintegral_mono_set (Set.image_mono hSU_sub)

/-- Unweighted area inequality: `∫⁻ z in U, ofReal (complexJacobian f z) ≤ volume (f '' U)`. -/
theorem lintegral_complexJacobian_le_volume_image {f : ℂ → ℂ} {U : Set ℂ} (hU : MeasurableSet U)
    (hinj : Set.InjOn f U)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict U, DifferentiableAt ℝ f z)
    (hJ : ∀ᵐ z : ℂ ∂volume.restrict U, 0 ≤ complexJacobian f z) :
    ∫⁻ z in U, ENNReal.ofReal (complexJacobian f z) ∂volume ≤ volume (f '' U) := by
  simpa using lintegral_complexJacobian_mul_le hU hinj hdiff hJ (fun _ ↦ 1)

end LinearAlgebraAndArea

section WeakDerivativesOfQuasiconformal

private lemma locallyIntegrable_fderiv_of_sq {f : ℂ → ℂ}
    (hsq : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Set.univ volume) :
    LocallyIntegrableOn (fderiv ℝ f) Set.univ volume := by
  rw [locallyIntegrableOn_univ] at hsq ⊢
  intro x
  refine ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hsqB : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) (closedBall x 1) volume :=
    hsq.integrableOn_isCompact (isCompact_closedBall x 1)
  have h1B : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) (closedBall x 1) volume :=
    integrableOn_const (hs := measure_closedBall_lt_top.ne)
  refine (hsqB.add h1B).mono' (measurable_fderiv ℝ f).aestronglyMeasurable.restrict ?_
  refine Eventually.of_forall fun z ↦ ?_
  have hnonneg : 0 ≤ (‖fderiv ℝ f z‖ - 1) ^ 2 := sq_nonneg _
  dsimp only [Pi.add_apply]
  nlinarith

private lemma tsupport_slice_x_subset {φ : 𝓓((⊤ : Opens ℂ), ℝ)} {R : ℝ}
    (hsub : tsupport (φ : ℂ → ℝ) ⊆ Metric.ball 0 R) (y : ℝ) :
    tsupport (fun x : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)) ⊆ Ioo (-R) R := by
  have hsub_closed : tsupport (fun x : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)) ⊆
      (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * I)) ⁻¹' tsupport (φ : ℂ → ℝ) := by
    have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) := by fun_prop
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage hcont)
    intro x hx
    exact subset_closure hx
  intro x hx
  have hball : ‖(x : ℂ) + (y : ℂ) * I‖ < R := by
    simpa [Metric.mem_ball] using hsub (hsub_closed hx)
  have hre : |x| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
    simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * I)
  exact abs_lt.mp (hre.trans_lt hball)

private lemma tsupport_slice_y_subset {φ : 𝓓((⊤ : Opens ℂ), ℝ)} {R : ℝ}
    (hsub : tsupport (φ : ℂ → ℝ) ⊆ Metric.ball 0 R) (x : ℝ) :
    tsupport (fun y : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)) ⊆ Ioo (-R) R := by
  have hsub_closed : tsupport (fun y : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)) ⊆
      (fun y : ℝ ↦ ((x : ℂ) + (y : ℂ) * I)) ⁻¹' tsupport (φ : ℂ → ℝ) := by
    have hcont : Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) := by fun_prop
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage hcont)
    intro y hy
    exact subset_closure hy
  intro y hy
  have hball : ‖(x : ℂ) + (y : ℂ) * I‖ < R := by
    simpa [Metric.mem_ball] using hsub (hsub_closed hy)
  have him : |y| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
    simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
  exact abs_lt.mp (him.trans_lt hball)

private lemma lineDeriv_slice_x (φ : ℂ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x y : ℝ) :
    lineDeriv ℝ (fun s : ℝ ↦ φ ((s : ℂ) + (y : ℂ) * I)) x 1 =
      lineDeriv ℝ φ ((x : ℂ) + (y : ℂ) * I) 1 := by
  have hd : HasDerivAt (fun s : ℝ ↦ φ ((s : ℂ) + (y : ℂ) * I))
      (fderiv ℝ φ ((x : ℂ) + (y : ℂ) * I) 1) x := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) :=
      (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * I) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
    exact h1.comp_hasDerivAt x h2
  have h1d : HasLineDerivAt ℝ (fun s : ℝ ↦ φ ((s : ℂ) + (y : ℂ) * I))
      (fderiv ℝ φ ((x : ℂ) + (y : ℂ) * I) 1) x 1 := by
    simpa using hd.hasFDerivAt.hasLineDerivAt 1
  have h2d : HasLineDerivAt ℝ φ (fderiv ℝ φ ((x : ℂ) + (y : ℂ) * I) 1)
      ((x : ℂ) + (y : ℂ) * I) 1 :=
    (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt 1
  rw [h1d.lineDeriv, h2d.lineDeriv]

private lemma lineDeriv_slice_y (φ : ℂ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x y : ℝ) :
    lineDeriv ℝ (fun s : ℝ ↦ φ ((x : ℂ) + (s : ℂ) * I)) y 1 =
      lineDeriv ℝ φ ((x : ℂ) + (y : ℂ) * I) I := by
  have hd : HasDerivAt (fun s : ℝ ↦ φ ((x : ℂ) + (s : ℂ) * I))
      (fderiv ℝ φ ((x : ℂ) + (y : ℂ) * I) I) y := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) :=
      (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I y := by
      have hm : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) (1 * I) y :=
        (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      simpa using hm.const_add (x : ℂ)
    exact h1.comp_hasDerivAt y h2
  have h1d : HasLineDerivAt ℝ (fun s : ℝ ↦ φ ((x : ℂ) + (s : ℂ) * I))
      (fderiv ℝ φ ((x : ℂ) + (y : ℂ) * I) I) y 1 := by
    simpa using hd.hasFDerivAt.hasLineDerivAt 1
  have h2d : HasLineDerivAt ℝ φ (fderiv ℝ φ ((x : ℂ) + (y : ℂ) * I) I)
      ((x : ℂ) + (y : ℂ) * I) I :=
    (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt I
  rw [h1d.lineDeriv, h2d.lineDeriv]

private lemma hasWeakLineDerivOn_one_of_isQC {K : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Set.univ Set.univ) :
    TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℂ) f (fun z ↦ fderiv ℝ f z 1) 1 := by
  have hcont : Continuous f := continuousOn_univ.mp hf.isKQuasiregularOn.2.1
  have hDloc : LocallyIntegrableOn (fderiv ℝ f) Set.univ volume :=
    locallyIntegrable_fderiv_of_sq hf.locallyIntegrableOn
  have hD1loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ f z 1) Set.univ volume :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).locallyIntegrableOn_comp hDloc
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, hcont.locallyIntegrable.locallyIntegrableOn _, hD1loc, fun φ ↦ ?_⟩
  obtain ⟨R, hRsub⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  set R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : tsupport (φ : ℂ → ℝ) ⊆ Metric.ball 0 R' :=
    hRsub.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hsymm (p : ℝ × ℝ) : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  have hint1 : Integrable (fun z : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • f z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hcont.locallyIntegrable.locallyIntegrableOn _) φ 1
  have hint2 : Integrable (fun z : ℂ ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z 1) volume :=
    φ.integrable_smul hD1loc
  have hint1_prod : Integrable
      (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 •
        f ((p.1 : ℂ) + (p.2 : ℂ) * I)) (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hint1
    simpa only [Function.comp_def, hsymm, Measure.volume_eq_prod] using h
  have hint2_prod : Integrable
      (fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
        fderiv ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) 1) (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hint2
    simpa only [Function.comp_def, hsymm, Measure.volume_eq_prod] using h
  have hL : ∫ z : ℂ, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • f z ∂volume =
      ∫ y : ℝ, ∫ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
        f ((x : ℂ) + (y : ℂ) * I) ∂volume ∂volume := by
    rw [← hmp.integral_comp' (g := fun z : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • f z)]
    simpa only [hsymm, Measure.volume_eq_prod] using integral_prod_symm _ hint1_prod
  have hRint : ∫ z : ℂ, (φ : ℂ → ℝ) z • fderiv ℝ f z 1 ∂volume =
      ∫ y : ℝ, ∫ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
        fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1 ∂volume ∂volume := by
    rw [← hmp.integral_comp' (g := fun z : ℂ ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z 1)]
    simpa only [hsymm, Measure.volume_eq_prod] using integral_prod_symm _ hint2_prod
  rw [hL, hRint, ← integral_neg]
  refine integral_congr_ae ?_
  have hacl := (hf.isACLOn (-R') R' (-R') R' (by linarith) (by linarith) (subset_univ _)).1
  have hae_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ f z := by
    simpa only [Measure.restrict_univ] using hf.ae_differentiableAt
  have hae_diff_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      DifferentiableAt ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    have h := hmp.quasiMeasurePreserving.ae hae_diff
    simpa only [hsymm, Measure.volume_eq_prod] using h
  have hae_diff_swap : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      DifferentiableAt ℝ f ((p.2 : ℂ) + (p.1 : ℂ) * I) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_diff_prod
  have hae_diff_y : ∀ᵐ y : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume,
      DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) :=
    Measure.ae_ae_of_ae_prod hae_diff_swap
  rw [ae_restrict_iff' measurableSet_Icc] at hacl
  filter_upwards [hacl, hae_diff_y] with y hy_acl hy_diff
  by_cases hyI : y ∈ Icc (-R') R'
  · let ψfun : ℝ → ℝ := fun x ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)
    have hψ_sub : tsupport ψfun ⊆ Ioo (-R') R' := tsupport_slice_x_subset hsub y
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψfun :=
      φ.contDiff.comp ((Complex.ofRealCLM.contDiff).add contDiff_const)
    have hψ_supp : HasCompactSupport ψfun :=
      IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
        (hψ_sub.trans Ioo_subset_Icc_self)
    let ψ : 𝓓(⟨Ioo (-R') R', isOpen_Ioo⟩, ℝ) := ⟨ψfun, hψ_smooth, hψ_supp, hψ_sub⟩
    have hweak := (hy_acl hyI).hasWeakLineDerivOn
    have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have h_lhs : ∫ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
        f ((x : ℂ) + (y : ℂ) * I) ∂volume =
        ∫ x : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • f ((x : ℂ) + (y : ℂ) * I) ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [ψ, ψfun]
      rw [← lineDeriv_slice_x _ φ.contDiff x y]
      rfl
    have h_rhs : ∫ x : ℝ, (ψ : ℝ → ℝ) x •
        deriv (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) x ∂volume =
        ∫ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
          fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hy_diff] with x hdx
      have hd : HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) + (y : ℂ) * I))
          (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1) x := by
        have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * I) 1 x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
        exact hdx.hasFDerivAt.comp_hasDerivAt x h2
      rw [hd.deriv]
      rfl
    rw [h_lhs, hibp, h_rhs]
  · have hnot : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) ∉ tsupport (φ : ℂ → ℝ) := by
      intro x hmem
      have hlt : ‖(x : ℂ) + (y : ℂ) * I‖ < R' := by simpa [Metric.mem_ball] using hsub hmem
      have him : |y| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
      have habs : |y| < R' := him.trans_lt hlt
      exact hyI ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
    have h1 : ∀ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 = 0 := fun x ↦ by
      have h0 : (φ : ℂ → ℝ) =ᶠ[𝓝 ((x : ℂ) + (y : ℂ) * I)] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp (hnot x)
      have hc : HasLineDerivAt ℝ (fun _ : ℂ ↦ (0 : ℝ)) 0 ((x : ℂ) + (y : ℂ) * I) 1 := by
        simpa using (hasFDerivAt_const (0 : ℝ) ((x : ℂ) + (y : ℂ) * I)).hasLineDerivAt 1
      rw [h0.lineDeriv_eq, hc.lineDeriv]
    have h2 : ∀ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport (hnot x)
    simp [h1, h2]

private lemma hasWeakLineDerivOn_I_of_isQC {K : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Set.univ Set.univ) :
    TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℂ) f (fun z ↦ fderiv ℝ f z I) I := by
  have hcont : Continuous f := continuousOn_univ.mp hf.isKQuasiregularOn.2.1
  have hDloc : LocallyIntegrableOn (fderiv ℝ f) Set.univ volume :=
    locallyIntegrable_fderiv_of_sq hf.locallyIntegrableOn
  have hDIloc : LocallyIntegrableOn (fun z ↦ fderiv ℝ f z I) Set.univ volume :=
    (ContinuousLinearMap.apply ℝ ℂ (I : ℂ)).locallyIntegrableOn_comp hDloc
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, hcont.locallyIntegrable.locallyIntegrableOn _, hDIloc, fun φ ↦ ?_⟩
  obtain ⟨R, hRsub⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  set R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : tsupport (φ : ℂ → ℝ) ⊆ Metric.ball 0 R' :=
    hRsub.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hsymm (p : ℝ × ℝ) : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  have hint1 : Integrable (fun z : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • f z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hcont.locallyIntegrable.locallyIntegrableOn _) φ I
  have hint2 : Integrable (fun z : ℂ ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z I) volume :=
    φ.integrable_smul hDIloc
  have hint1_prod : Integrable
      (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) I •
        f ((p.1 : ℂ) + (p.2 : ℂ) * I)) (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hint1
    simpa only [Function.comp_def, hsymm, Measure.volume_eq_prod] using h
  have hint2_prod : Integrable
      (fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
        fderiv ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) I) (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hint2
    simpa only [Function.comp_def, hsymm, Measure.volume_eq_prod] using h
  have hL : ∫ z : ℂ, lineDeriv ℝ (φ : ℂ → ℝ) z I • f z ∂volume =
      ∫ x : ℝ, ∫ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
        f ((x : ℂ) + (y : ℂ) * I) ∂volume ∂volume := by
    rw [← hmp.integral_comp' (g := fun z : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • f z)]
    simpa only [hsymm, Measure.volume_eq_prod] using integral_prod _ hint1_prod
  have hRint : ∫ z : ℂ, (φ : ℂ → ℝ) z • fderiv ℝ f z I ∂volume =
      ∫ x : ℝ, ∫ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
        fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I ∂volume ∂volume := by
    rw [← hmp.integral_comp' (g := fun z : ℂ ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z I)]
    simpa only [hsymm, Measure.volume_eq_prod] using integral_prod _ hint2_prod
  rw [hL, hRint, ← integral_neg]
  refine integral_congr_ae ?_
  have hacl := (hf.isACLOn (-R') R' (-R') R' (by linarith) (by linarith) (subset_univ _)).2
  have hae_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ f z := by
    simpa only [Measure.restrict_univ] using hf.ae_differentiableAt
  have hae_diff_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      DifferentiableAt ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    have h := hmp.quasiMeasurePreserving.ae hae_diff
    simpa only [hsymm, Measure.volume_eq_prod] using h
  have hae_diff_x : ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume,
      DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) :=
    Measure.ae_ae_of_ae_prod hae_diff_prod
  rw [ae_restrict_iff' measurableSet_Icc] at hacl
  filter_upwards [hacl, hae_diff_x] with x hx_acl hx_diff
  by_cases hxI : x ∈ Icc (-R') R'
  · let ψfun : ℝ → ℝ := fun y ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)
    have hψ_sub : tsupport ψfun ⊆ Ioo (-R') R' := tsupport_slice_y_subset hsub x
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψfun :=
      φ.contDiff.comp (contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const))
    have hψ_supp : HasCompactSupport ψfun :=
      IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
        (hψ_sub.trans Ioo_subset_Icc_self)
    let ψ : 𝓓(⟨Ioo (-R') R', isOpen_Ioo⟩, ℝ) := ⟨ψfun, hψ_smooth, hψ_supp, hψ_sub⟩
    have hweak := (hx_acl hxI).hasWeakLineDerivOn
    have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have h_lhs : ∫ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
        f ((x : ℂ) + (y : ℂ) * I) ∂volume =
        ∫ y : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) y 1 • f ((x : ℂ) + (y : ℂ) * I) ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [ψ, ψfun]
      rw [← lineDeriv_slice_y _ φ.contDiff x y]
      rfl
    have h_rhs : ∫ y : ℝ, (ψ : ℝ → ℝ) y •
        deriv (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) y ∂volume =
        ∫ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
          fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hx_diff] with y hdy
      have hd : HasDerivAt (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * I))
          (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I) y := by
        have hm : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) (1 * I) y :=
          (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
        have h2 : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I y := by
          simpa using hm.const_add (x : ℂ)
        exact hdy.hasFDerivAt.comp_hasDerivAt y h2
      rw [hd.deriv]
      rfl
    rw [h_lhs, hibp, h_rhs]
  · have hnot : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) ∉ tsupport (φ : ℂ → ℝ) := by
      intro y hmem
      have hlt : ‖(x : ℂ) + (y : ℂ) * I‖ < R' := by simpa [Metric.mem_ball] using hsub hmem
      have hre : |x| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * I)
      have habs : |x| < R' := hre.trans_lt hlt
      exact hxI ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
    have h1 : ∀ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I = 0 := fun y ↦ by
      have h0 : (φ : ℂ → ℝ) =ᶠ[𝓝 ((x : ℂ) + (y : ℂ) * I)] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp (hnot y)
      have hc : HasLineDerivAt ℝ (fun _ : ℂ ↦ (0 : ℝ)) 0 ((x : ℂ) + (y : ℂ) * I) I := by
        simpa using (hasFDerivAt_const (0 : ℝ) ((x : ℂ) + (y : ℂ) * I)).hasLineDerivAt I
      rw [h0.lineDeriv_eq, hc.lineDeriv]
    have h2 : ∀ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 := fun y ↦
      image_eq_zero_of_notMem_tsupport (hnot y)
    simp [h1, h2]

/-- Every global analytic `K`-quasiconformal homeomorphism `f` on `ℂ` has its classical a.e.
Fréchet derivative `fderiv ℝ f` as its distributional weak Fréchet derivative on `ℂ`. -/
theorem IsQuasiconformalHomeomorphOn.hasWeakFDerivOn {K : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Set.univ Set.univ) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℂ) f (fderiv ℝ f) := by
  have hcont : Continuous f := continuousOn_univ.mp hf.isKQuasiregularOn.2.1
  refine Complex.basisOneI.hasWeakFDerivOn_of_forall
    (hcont.locallyIntegrable.locallyIntegrableOn _) fun i ↦ ?_
  fin_cases i
  · simpa [Complex.basisOneI] using hasWeakLineDerivOn_one_of_isQC hf
  · simpa [Complex.basisOneI] using hasWeakLineDerivOn_I_of_isQC hf

/-- Every global analytic `K`-quasiconformal homeomorphism `f` on `ℂ` has
`planarWirtingerDerivBar f` as its distributional weak conjugate Wirtinger derivative on `ℂ`. -/
theorem IsQuasiconformalHomeomorphOn.hasWeakConjWirtingerDerivOn {K : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Set.univ Set.univ) :
    TauCeti.HasWeakConjWirtingerDerivOn volume (⊤ : Opens ℂ) f (planarWirtingerDerivBar f) := by
  have h := hf.hasWeakFDerivOn.hasWeakConjWirtingerDerivOn
  refine h.congr_ae_deriv (Eventually.of_forall fun z ↦ ?_)
  rw [planarWirtingerDerivBar_eq_fderiv]
  simp [smul_eq_mul]

end WeakDerivativesOfQuasiconformal

section SmoothApproximation

/-- **Smooth approximation on a relatively compact open subset.** Given a continuous function `u`
with weak Fréchet derivative `Du` on an open set `Ω ⊆ ℂ` and an open set `V` with compact
`closure V ⊆ Ω`, there exist continuous maps `un : ℕ → ℂ → F` and `Dn : ℕ → ℂ → ℂ →L[ℝ] F` such
that `HasFDerivAt (un n) (Dn n z) z` for all `z ∈ V`, `un n → u` uniformly on `closure V`, and
`∫⁻ z in V, ‖Dn n z - Du z‖ₑ → 0`. -/
theorem exists_smooth_approx_of_isCompact_closure
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens ℂ} {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F}
    (hu : TauCeti.HasWeakFDerivOn volume Ω u Du) (huc : ContinuousOn u Ω)
    (V : Opens ℂ) (hVc : IsCompact (closure (V : Set ℂ))) (hVΩ : closure (V : Set ℂ) ⊆ Ω) :
    ∃ (un : ℕ → ℂ → F) (Dn : ℕ → ℂ → ℂ →L[ℝ] F), (∀ n, Continuous (un n)) ∧
      (∀ n, Continuous (Dn n)) ∧ (∀ n, ∀ z ∈ (V : Set ℂ), HasFDerivAt (un n) (Dn n z) z) ∧
      TendstoUniformlyOn un u atTop (closure (V : Set ℂ)) ∧
      Tendsto (fun n ↦ ∫⁻ z in V, ‖Dn n z - Du z‖ₑ ∂volume) atTop (𝓝 0) := by
  have : CompleteSpace F := hu.completeSpace
  set S : Set ℂ := closure (V : Set ℂ)
  obtain ⟨δ, hδ, hδΩ⟩ := hVc.exists_cthickening_subset_open Ω.isOpen hVΩ
  have hK : IsCompact (cthickening δ S) := hVc.cthickening
  let Ω' : Opens ℂ := ⟨thickening δ S, isOpen_thickening⟩
  have hΩ'K : (Ω' : Set ℂ) ⊆ cthickening δ S := thickening_subset_cthickening δ S
  have hSΩ' : S ⊆ Ω' := self_subset_thickening hδ S
  have huK : IntegrableOn u (cthickening δ S) volume :=
    hu.locallyIntegrableOn.integrableOn_compact_subset hδΩ hK
  have hDuK : IntegrableOn Du (cthickening δ S) volume :=
    hu.locallyIntegrableOn_deriv.integrableOn_compact_subset hδΩ hK
  let φ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking (half_pos hδ)
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (half_pos hδ)
  have hball (n : ℕ) (x : ℂ) (hx : x ∈ S) : closedBall x (φ n).rOut ⊆ Ω' := fun y hy ↦ by
    have hr : (φ n).rOut < δ := by
      simp only [φ, ContDiffBump.rOut_shrinking]
      exact (div_le_self (half_pos hδ).le (by linarith [n.cast_nonneg' (α := ℝ)])).trans_lt
        (half_lt_self hδ)
    exact mem_thickening_iff.2 ⟨x, hx, (mem_closedBall.1 hy).trans_lt hr⟩
  set uext := (Ω' : Set ℂ).indicator u
  set Dext := (Ω' : Set ℂ).indicator Du
  have huext : Integrable uext volume :=
    (huK.mono_set hΩ'K).integrable_indicator Ω'.isOpen.measurableSet
  have hDext : Integrable Dext volume :=
    (hDuK.mono_set hΩ'K).integrable_indicator Ω'.isOpen.measurableSet
  refine ⟨fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uext,
    fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dext,
    fun n ↦ (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
      huext.locallyIntegrable,
    fun n ↦ (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
      hDext.locallyIntegrable, fun n x hx ↦ ?_, ?_, ?_⟩
  · have h := (hu.mono (hΩ'K.trans hδΩ)).hasFDerivAt_indicator_convolution_normed (p := 1)
      (q := 1) (memLp_one_iff_integrable.2 (huK.mono_set hΩ'K))
      (memLp_one_iff_integrable.2 (hDuK.mono_set hΩ'K)) le_rfl le_rfl (φ n) x
      (hball n x (subset_closure hx))
    simpa only [convolution_flip] using h
  · have hUC : UniformContinuousOn uext Ω' := by
      refine Metric.uniformContinuousOn_iff.2 fun ε hε ↦
        (Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous
          (huc.mono hδΩ)) ε hε).imp fun η ⟨hη, h⟩ ↦ ⟨hη, fun x hx y hy hxy ↦ ?_⟩
      simpa only [uext, indicator_of_mem hx, indicator_of_mem hy] using
        h x (hΩ'K hx) y (hΩ'K hy) hxy
    refine (ContDiffBump.tendstoUniformlyOn_normed_convolution
      hφ hδ hUC huext.aestronglyMeasurable).congr_right fun x hx ↦ ?_
    simp only [uext, indicator_of_mem (hSΩ' hx)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ
        hDext.locallyIntegrable hVc) (fun _ ↦ zero_le) fun n ↦ ?_
    calc ∫⁻ x in V, ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dext) x -
            Du x‖ₑ ∂volume
        = ∫⁻ x in V, ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dext) x -
            Dext x‖ₑ ∂volume :=
          setLIntegral_congr_fun V.isOpen.measurableSet fun x hx ↦ by
            simp only [Dext, indicator_of_mem (hSΩ' (subset_closure hx))]
      _ ≤ _ := lintegral_mono_set subset_closure

end SmoothApproximation

end Complex
