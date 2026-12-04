module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryTraces
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Global Fourier Helmholtz-Regular Decomposition for $\mathbf{H}_0(\mathrm{curl}, \Omega)$

For any bounded open set $\Omega \subset \mathbb{R}^3$ and any $(u, w) \in
\mathbf{H}_0(\mathrm{curl}, \Omega)$, the zero-extensions $\tilde{u} = \mathbf{1}_\Omega u$ and
$\tilde{w} = \mathbf{1}_\Omega w$ belong to $L^1(\mathbb{R}^3; \mathbb{C}^3) \cap
L^2(\mathbb{R}^3; \mathbb{C}^3)$ and satisfy the global Fourier-side curl identity

$$2\pi i (\xi \times \widehat{\tilde{u}}(\xi)) = \widehat{\tilde{w}}(\xi).$$

Using the algebraic vector triple product identity on $\mathbb{R}^3$,
$$\widehat{\tilde{u}}(\xi) = \frac{\widehat{\tilde{u}}(\xi) + i (2\pi\xi) \times
\widehat{\tilde{w}}(\xi)}{1 + 4\pi^2 \|\xi\|^2} + (2\pi i \xi) \cdot
\frac{-i \langle 2\pi\xi, \widehat{\tilde{u}}(\xi)\rangle}{1 + 4\pi^2 \|\xi\|^2},$$
we split $\tilde{u} = z + \nabla \Phi$ almost everywhere on $\mathbb{R}^3$ with real and
imaginary parts $z_{\mathrm{re}}, z_{\mathrm{im}} : \mathrm{Fin}\,3 \to W^{1,2}(\mathbb{R}^3)$
and $\Phi_{\mathrm{re}}, \Phi_{\mathrm{im}} \in W^{1,2}(\mathbb{R}^3)$.

## Main declarations

* `MeasureTheory.exists_fourier_helmholtz_decomp`: global $H^1(\mathbb{R}^3)$ Helmholtz-regular
  splitting of the real and imaginary components of $\mathbf{1}_\Omega u$ for
  $(u, w) \in \mathbf{H}_0(\mathrm{curl}, \Omega)$ on a bounded open set
  $\Omega \subset \mathbb{R}^3$.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ContDiff ENNReal FourierTransform InnerProductSpace RealInnerProductSpace
  Real SchwartzMap Distributions LineDeriv

section FourierCurlIdentity

/-- Plane-wave vector field $x \mapsto e^{2\pi i \langle x, \xi \rangle} e_k$. -/
private def planeWaveVec (ξ : Euclid3) (k : Fin 3) (x : Euclid3) : Vec3C :=
  Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) • EuclideanSpace.single k (1 : ℂ)

private lemma inner_eq_innerSL (ξ : Euclid3) :
    (fun x : Euclid3 ↦ ⟪x, ξ⟫_ℝ) = ⇑(innerSL ℝ ξ) := by
  ext x
  exact real_inner_comm ξ x

private lemma contDiff_planeWaveScalar (ξ : Euclid3) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦ Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))) := by
  have h1 : ContDiff ℝ ∞ (fun x : Euclid3 ↦ ⟪x, ξ⟫_ℝ) := by
    rw [inner_eq_innerSL]
    exact (innerSL ℝ ξ).contDiff
  have h2 : ContDiff ℝ ∞ (fun x : Euclid3 ↦ (⟪x, ξ⟫_ℝ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h1
  have hexp : ContDiff ℝ ∞ Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ
  exact hexp.comp (contDiff_const.mul h2)

private lemma contDiff_planeWaveVec (ξ : Euclid3) (k : Fin 3) :
    ContDiff ℝ ∞ (planeWaveVec ξ k) :=
  (contDiff_planeWaveScalar ξ).smul contDiff_const

private lemma hasFDerivAt_planeWaveScalar (ξ x : Euclid3) :
    HasFDerivAt (fun y : Euclid3 ↦ Complex.exp ((2 * π * Complex.I) * (⟪y, ξ⟫_ℝ : ℂ)))
      (((2 * π * Complex.I) * Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))) •
        (Complex.ofRealCLM.comp (innerSL ℝ ξ))) x := by
  have h0 : HasFDerivAt (fun y : Euclid3 ↦ ⟪y, ξ⟫_ℝ) (innerSL ℝ ξ) x := by
    rw [inner_eq_innerSL]
    exact (innerSL ℝ ξ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Euclid3 ↦ (⟪y, ξ⟫_ℝ : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ ξ)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h0
  have h2 : HasFDerivAt (fun y : Euclid3 ↦ (2 * π * Complex.I) * (⟪y, ξ⟫_ℝ : ℂ))
      ((2 * π * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))) x :=
    h1.const_mul (2 * π * Complex.I)
  have hexp : HasDerivAt Complex.exp (Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)))
      ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) :=
    Complex.hasDerivAt_exp _
  have h3 := (hexp.hasFDerivAt.restrictScalars ℝ).comp x h2
  refine h3.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
  ring

private lemma fderiv_planeWaveScalar_single (ξ : Euclid3) (j : Fin 3) (x : Euclid3) :
    fderiv ℝ (fun y : Euclid3 ↦ Complex.exp ((2 * π * Complex.I) * (⟪y, ξ⟫_ℝ : ℂ))) x
        (EuclideanSpace.single j 1) =
      (2 * π * Complex.I) * (ξ j : ℂ) *
        Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) := by
  rw [(hasFDerivAt_planeWaveScalar ξ x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, EuclideanSpace.inner_single_right, starRingEnd_apply,
    star_trivial, one_mul, smul_eq_mul]
  ring

private lemma fderiv_planeWaveVec_coord (ξ : Euclid3) (k j m : Fin 3) (x : Euclid3) :
    fderiv ℝ (fun y : Euclid3 ↦ planeWaveVec ξ k y m) x (EuclideanSpace.single j 1) =
      if m = k then
        (2 * π * Complex.I) * (ξ j : ℂ) *
          Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))
      else 0 := by
  by_cases hmk : m = k
  · subst hmk
    have hfun : (fun y : Euclid3 ↦ planeWaveVec ξ m y m) =
        fun y : Euclid3 ↦ Complex.exp ((2 * π * Complex.I) * (⟪y, ξ⟫_ℝ : ℂ)) := by
      ext y
      simp [planeWaveVec]
    simp only [↓reduceIte, hfun]
    exact fderiv_planeWaveScalar_single ξ j x
  · have hfun : (fun y : Euclid3 ↦ planeWaveVec ξ k y m) = fun _ ↦ (0 : ℂ) := by
      ext y
      simp [planeWaveVec, hmk]
    simp only [hmk, ↓reduceIte, hfun, fderiv_const_apply, zero_apply]

private lemma classicalCurlVec3C_planeWaveVec (ξ : Euclid3) (k : Fin 3) (x : Euclid3) :
    classicalCurlVec3C (planeWaveVec ξ k) x =
      ((2 * π * Complex.I) * Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))) •
        crossVec3C (realToVec3C ξ) (EuclideanSpace.single k (1 : ℂ)) := by
  ext m
  fin_cases k <;> fin_cases m <;>
    simp [classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two, fderiv_planeWaveVec_coord,
      crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two] <;> ring

private lemma fourierChar_neg_inner_eq (x ξ : Euclid3) :
    (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) =
      star (Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))) := by
  rw [Real.fourierChar_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, mul_neg, neg_mul]
  push_cast
  ring

private lemma fourierIntegral_indicator_coord {Ω : Set Euclid3} (hmeas : MeasurableSet Ω)
    {f : Euclid3 → Vec3C} (hf : Integrable (Ω.indicator f) volume) (ξ : Euclid3) (j : Fin 3) :
    (𝓕 (Ω.indicator f) ξ) j =
      star (∫ x in Ω, Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) * star (f x j)) := by
  have hcoord : (𝓕 (Ω.indicator f) ξ) j =
      ∫ x, (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) * (Ω.indicator f x j) := by
    change (∫ x, Real.fourierChar (-⟪x, ξ⟫_ℝ) • Ω.indicator f x) j = _
    have hint : Integrable (fun x : Euclid3 ↦
        Real.fourierChar (-⟪x, ξ⟫_ℝ) • Ω.indicator f x) volume :=
      (Real.fourierIntegral_convergent_iff ξ).2 hf
    have hproj := (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).integral_comp_comm hint
    simpa [Circle.smul_def, smul_eq_mul] using hproj.symm
  rw [hcoord]
  have hint_on : Integrable (fun x : Euclid3 ↦
      Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) * star (f x j)) (volume.restrict Ω) := by
    have hf_on : Integrable f (volume.restrict Ω) := (integrable_indicator_iff hmeas).mp hf
    have hbase : Integrable (fun x ↦ star (f x j)) (volume.restrict Ω) := by
      have h1 := (Complex.conjCLE.toContinuousLinearMap.comp
        ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ)).integrable_comp hf_on
      exact h1
    refine hbase.norm.mono'
      ((contDiff_planeWaveScalar ξ).continuous.aestronglyMeasurable.mul
        hbase.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have harg : (2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ) =
        ((2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hstar : star (∫ x in Ω, Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) * star (f x j)) =
      ∫ x in Ω, star (Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) * star (f x j)) := by
    have h := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_on).symm
    simpa [Complex.star_def, Complex.conjCLE_apply] using h
  rw [hstar, ← integral_indicator hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · simp [Set.indicator_of_mem hx, fourierChar_neg_inner_eq, mul_comm]
  · simp [Set.indicator_of_notMem hx]

/-- Global Fourier-side curl identity for $(u, w) \in \mathbf{H}_0(\mathrm{curl}, \Omega)$ on a
bounded open set $\Omega \subset \mathbb{R}^3$. -/
private lemma fourier_curl_identity {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) (hopen : IsOpen Ω)
    {u w : Euclid3 → Vec3C} (hcurl : MemH0CurlOn Ω u w) (ξ : Euclid3) :
    (2 * π * Complex.I) • crossVec3C (realToVec3C ξ) (𝓕 (Ω.indicator u) ξ) =
      𝓕 (Ω.indicator w) ξ := by
  have hmeas : MeasurableSet Ω := hopen.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict_of_isBounded hbdd
  have hu_int : Integrable (Ω.indicator u) volume :=
    (integrable_indicator_iff hmeas).mpr (hcurl.1.integrable one_le_two)
  have hw_int : Integrable (Ω.indicator w) volume :=
    (integrable_indicator_iff hmeas).mpr (hcurl.2.1.integrable one_le_two)
  have hu_coord_int : ∀ j : Fin 3,
      IntegrableOn (fun x ↦ Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) * star (u x j))
        Ω volume := fun j ↦ by
    have hnorm : ∀ x, ‖Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))‖ = 1 := fun x ↦ by
      have harg : (2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ) =
          ((2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hbase : Integrable (fun x ↦ star (u x j)) (volume.restrict Ω) := by
      have hu1 : Integrable u (volume.restrict Ω) := hcurl.1.integrable one_le_two
      exact (Complex.conjCLE.toContinuousLinearMap.comp
        ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ)).integrable_comp hu1
    refine hbase.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact ((contDiff_planeWaveScalar ξ).continuous.aestronglyMeasurable.mul
        hbase.aestronglyMeasurable)
    · rw [norm_mul, hnorm, one_mul]
  ext k
  have htest := hcurl.2.2 (planeWaveVec ξ k) (contDiff_planeWaveVec ξ k)
  -- Rewrite the RHS of `htest`.
  have hrhs : ∫ x in Ω, ⟪w x, planeWaveVec ξ k x⟫_ℂ =
      ∫ x in Ω, Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) * star (w x k) := by
    refine setIntegral_congr_fun hmeas fun x _ ↦ ?_
    simp [planeWaveVec, inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
  -- Rewrite the LHS of `htest`.
  have hlhs : ∫ x in Ω, ⟪u x, classicalCurlVec3C (planeWaveVec ξ k) x⟫_ℂ =
      (2 * π * Complex.I) * ∑ j : Fin 3,
        (crossVec3C (realToVec3C ξ) (EuclideanSpace.single k (1 : ℂ)) j) *
          ∫ x in Ω, Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) * star (u x j) := by
    have hpt : ∀ x ∈ Ω, ⟪u x, classicalCurlVec3C (planeWaveVec ξ k) x⟫_ℂ =
        (2 * π * Complex.I) * ∑ j : Fin 3,
          (crossVec3C (realToVec3C ξ) (EuclideanSpace.single k (1 : ℂ)) j) *
            (Complex.exp ((2 * π * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) * star (u x j)) := by
      intro x _
      have hinner : ⟪u x, crossVec3C (realToVec3C ξ) (EuclideanSpace.single k (1 : ℂ))⟫_ℂ =
          ∑ j : Fin 3,
            (crossVec3C (realToVec3C ξ) (EuclideanSpace.single k (1 : ℂ)) j) * star (u x j) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.inner_apply, ← RCLike.star_def]
      rw [classicalCurlVec3C_planeWaveVec, inner_smul_right, hinner, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [setIntegral_congr_fun hmeas hpt, integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact integral_const_mul _ _
    · intro j _
      exact (hu_coord_int j).const_mul _
  rw [hlhs, hrhs] at htest
  have hconj := congrArg star htest
  rw [← fourierIntegral_indicator_coord hmeas hw_int ξ k] at hconj
  rw [← hconj]
  simp only [PiLp.smul_apply, smul_eq_mul, star_mul', star_sum]
  have hstar_coef : ∀ j : Fin 3,
      star (crossVec3C (realToVec3C ξ) (EuclideanSpace.single k (1 : ℂ)) j) =
        crossVec3C (realToVec3C ξ) (EuclideanSpace.single k (1 : ℂ)) j := fun j ↦ by
    fin_cases k <;> fin_cases j <;> simp
  simp_rw [hstar_coef, ← fourierIntegral_indicator_coord hmeas hu_int ξ]
  have hstar_2pi : star (2 : ℂ) * star (π : ℂ) * star Complex.I = -(2 * π * Complex.I) := by
    simp
  rw [hstar_2pi]
  fin_cases k <;>
    simp [Fin.sum_univ_three, crossVec3C_apply_zero, crossVec3C_apply_one,
      crossVec3C_apply_two] <;> ring

end FourierCurlIdentity

section WeakDerivFromFourier

/-- If `f, g ∈ L²(ℝ³, ℂ)` satisfy `𝓕 g(ξ) = (2πi ⟪ξ, v⟫) 𝓕 f(ξ)` almost everywhere, then `g` is
the weak directional derivative of `f` along `v` on `ℝ³`. -/
private lemma hasWeakLineDerivOn_of_fourier_eq_mul {f g : Lp ℂ 2 (volume : Measure Euclid3)}
    (v : Euclid3)
    (hfg : (𝓕 g : Lp ℂ 2 (volume : Measure Euclid3)) =ᵐ[volume]
      fun ξ ↦ ((2 * π * Complex.I) * (⟪ξ, v⟫_ℝ : ℂ)) *
        (𝓕 f : Lp ℂ 2 (volume : Measure Euclid3)) ξ) :
    TauCeti.HasWeakLineDerivOn (volume : Measure Euclid3) ⊤
      (f : Euclid3 → ℂ) (g : Euclid3 → ℂ) v := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, (Lp.memLp f).locallyIntegrable one_le_two |>.locallyIntegrableOn _,
    (Lp.memLp g).locallyIntegrable one_le_two |>.locallyIntegrableOn _, fun φ ↦ ?_⟩
  let φC : Euclid3 → ℂ := fun x ↦ ((φ : Euclid3 → ℝ) x : ℂ)
  have hφC_smooth : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hφC_supp : HasCompactSupport φC := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  let ψ : 𝓢(Euclid3, ℂ) := hφC_supp.toSchwartzMap hφC_smooth
  have hψ_apply : ∀ x, ψ x = ((φ : Euclid3 → ℝ) x : ℂ) := fun _ ↦ rfl
  have hdψ_apply : ∀ x, (∂_{v} ψ) x = ((lineDeriv ℝ (φ : Euclid3 → ℝ) x v : ℝ) : ℂ) := fun x ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hdiff : DifferentiableAt ℝ (φ : Euclid3 → ℝ) x :=
      φ.contDiff.differentiable (by simp) x
    have hfderiv : fderiv ℝ (ψ : Euclid3 → ℂ) x =
        Complex.ofRealCLM.comp (fderiv ℝ (φ : Euclid3 → ℝ) x) :=
      (Complex.ofRealCLM.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    rw [hfderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      hdiff.lineDeriv_eq_fderiv]
  have hlhs_inner : ∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x v • f x =
      ⟪(∂_{v} ψ).toLp 2 (volume : Measure Euclid3), f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(∂_{v} ψ).coeFn_toLp 2 (volume : Measure Euclid3)] with x hx
    rw [hx, hdψ_apply, RCLike.inner_apply, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.real_smul, mul_comm]
  have hrhs_inner : ∫ x, (φ : Euclid3 → ℝ) x • g x =
      ⟪ψ.toLp 2 (volume : Measure Euclid3), g⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2 (volume : Measure Euclid3)] with x hx
    rw [hx, hψ_apply, RCLike.inner_apply, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.real_smul, mul_comm]
  rw [hlhs_inner, hrhs_inner, ← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq (ψ.toLp 2 volume) g,
    SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, L2.inner_def, L2.inner_def,
    ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 (∂_{v} ψ)).coeFn_toLp 2 (volume : Measure Euclid3),
    (𝓕 ψ).coeFn_toLp 2 (volume : Measure Euclid3), hfg] with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul,
    RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply]
  simp only [Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Build a real `W^{1,2}(ℝ³)` function from complex `L²` Fourier-side derivatives. -/
private lemma exists_w1p_re_im_of_fourier_derivs
    (f : Lp ℂ 2 (volume : Measure Euclid3))
    (df : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3))
    (hdf : ∀ j : Fin 3,
      (𝓕 (df j) : Lp ℂ 2 (volume : Measure Euclid3)) =ᵐ[volume]
        fun ξ ↦ ((2 * π * Complex.I) * (ξ j : ℂ)) *
          (𝓕 f : Lp ℂ 2 (volume : Measure Euclid3)) ξ) :
    ∃ (f_re f_im : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2),
      (TauCeti.W1p.value f_re : Euclid3 → ℝ) =ᵐ[volume] (fun x ↦ (f x).re) ∧
      (TauCeti.W1p.value f_im : Euclid3 → ℝ) =ᵐ[volume] (fun x ↦ (f x).im) ∧
      (∀ j : Fin 3, (fun x ↦ TauCeti.W1p.gradient f_re x j) =ᵐ[volume] (fun x ↦ (df j x).re)) ∧
      (∀ j : Fin 3, (fun x ↦ TauCeti.W1p.gradient f_im x j) =ᵐ[volume] (fun x ↦ (df j x).im)) := by
  have hweakC : ∀ j : Fin 3,
      TauCeti.HasWeakLineDerivOn (volume : Measure Euclid3) ⊤
        (f : Euclid3 → ℂ) (df j : Euclid3 → ℂ) (EuclideanSpace.single j 1) := fun j ↦ by
    refine hasWeakLineDerivOn_of_fourier_eq_mul (EuclideanSpace.single j 1) ?_
    filter_upwards [hdf j] with ξ hξ
    simpa [EuclideanSpace.inner_single_right] using hξ
  -- Assemble real part into `W1p volume ⊤ 2`.
  have hre_mem :
      MemLp (fun x ↦ (f x).re) 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact Complex.reCLM.comp_memLp f
  have hg_re_mem : MemLp (fun x : Euclid3 ↦ (WithLp.toLp 2 fun j : Fin 3 ↦ (df j x).re : Euclid3))
      2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    have hsum : (fun x : Euclid3 ↦ (WithLp.toLp 2 fun j : Fin 3 ↦ (df j x).re : Euclid3)) =
        ∑ j : Fin 3, fun x ↦ (df j x).re • EuclideanSpace.single j (1 : ℝ) := by
      ext x k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine memLp_finsetSum' Finset.univ fun j _ ↦ ?_
    exact (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))).comp_memLp'
      (Complex.reCLM.comp_memLp (df j))
  have hre_fderiv : TauCeti.HasWeakFDerivOn (volume : Measure Euclid3) ⊤
      (hre_mem.toLp (fun x ↦ (f x).re))
      (fun x ↦ innerSL ℝ (hg_re_mem.toLp (fun x ↦ WithLp.toLp 2 fun j ↦ (df j x).re) x)) := by
    refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (Lp.locallyIntegrableOn _ one_le_two) fun j ↦ ?_
    have hj := (hweakC j).clm_comp Complex.reCLM
    have hval :
        (fun x ↦ Complex.reCLM (f x)) =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
          (hre_mem.toLp (fun x ↦ (f x).re)) := hre_mem.coeFn_toLp.symm
    have hder :
        (fun x ↦ Complex.reCLM (df j x)) =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
          (fun x ↦ innerSL ℝ (hg_re_mem.toLp (fun x ↦ WithLp.toLp 2 fun j ↦ (df j x).re) x)
            ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j)) := by
      filter_upwards [hg_re_mem.coeFn_toLp] with x hx
      rw [hx, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul]
      rfl
    simpa [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using
      (hj.congr_ae hval).congr_ae_deriv hder
  let f_re : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
    TauCeti.W1p.mk (hre_mem.toLp _) (hg_re_mem.toLp _) hre_fderiv
  -- Assemble imaginary part into `W1p volume ⊤ 2`.
  have him_mem :
      MemLp (fun x ↦ (f x).im) 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact Complex.imCLM.comp_memLp f
  have hg_im_mem : MemLp (fun x : Euclid3 ↦ (WithLp.toLp 2 fun j : Fin 3 ↦ (df j x).im : Euclid3))
      2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    have hsum : (fun x : Euclid3 ↦ (WithLp.toLp 2 fun j : Fin 3 ↦ (df j x).im : Euclid3)) =
        ∑ j : Fin 3, fun x ↦ (df j x).im • EuclideanSpace.single j (1 : ℝ) := by
      ext x k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine memLp_finsetSum' Finset.univ fun j _ ↦ ?_
    exact (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))).comp_memLp'
      (Complex.imCLM.comp_memLp (df j))
  have him_fderiv : TauCeti.HasWeakFDerivOn (volume : Measure Euclid3) ⊤
      (him_mem.toLp (fun x ↦ (f x).im))
      (fun x ↦ innerSL ℝ (hg_im_mem.toLp (fun x ↦ WithLp.toLp 2 fun j ↦ (df j x).im) x)) := by
    refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (Lp.locallyIntegrableOn _ one_le_two) fun j ↦ ?_
    have hj := (hweakC j).clm_comp Complex.imCLM
    have hval :
        (fun x ↦ Complex.imCLM (f x)) =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
          (him_mem.toLp (fun x ↦ (f x).im)) := him_mem.coeFn_toLp.symm
    have hder :
        (fun x ↦ Complex.imCLM (df j x)) =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
          (fun x ↦ innerSL ℝ (hg_im_mem.toLp (fun x ↦ WithLp.toLp 2 fun j ↦ (df j x).im) x)
            ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j)) := by
      filter_upwards [hg_im_mem.coeFn_toLp] with x hx
      rw [hx, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul]
      rfl
    simpa [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using
      (hj.congr_ae hval).congr_ae_deriv hder
  let f_im : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
    TauCeti.W1p.mk (him_mem.toLp _) (hg_im_mem.toLp _) him_fderiv
  refine ⟨f_re, f_im, ?_, ?_, ?_, ?_⟩
  · simpa [f_re, Opens.coe_top, Measure.restrict_univ] using hre_mem.coeFn_toLp
  · simpa [f_im, Opens.coe_top, Measure.restrict_univ] using him_mem.coeFn_toLp
  · intro j
    have hg : (TauCeti.W1p.gradient f_re : Euclid3 → Euclid3) =ᵐ[volume]
        fun x ↦ WithLp.toLp 2 fun k ↦ (df k x).re := by
      simpa [f_re, Opens.coe_top, Measure.restrict_univ] using hg_re_mem.coeFn_toLp
    filter_upwards [hg] with x hx
    rw [hx]
  · intro j
    have hg : (TauCeti.W1p.gradient f_im : Euclid3 → Euclid3) =ᵐ[volume]
        fun x ↦ WithLp.toLp 2 fun k ↦ (df k x).im := by
      simpa [f_im, Opens.coe_top, Measure.restrict_univ] using hg_im_mem.coeFn_toLp
    filter_upwards [hg] with x hx
    rw [hx]

end WeakDerivFromFourier

section HelmholtzDecomposition

private lemma norm_inv_one_add_sq_le_one (r : ℝ) :
    ‖(((1 + r ^ 2 : ℝ) : ℂ)⁻¹)‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg r])

private lemma abs_mul_inv_one_add_sq_le_one (a r : ℝ) (ha : |a| ≤ r) :
    |a| / (1 + r ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (r - 1), abs_nonneg a]

private lemma mul_sq_inv_one_add_sq_le_one (a b r : ℝ) (ha : |a| ≤ r) (hb : |b| ≤ r) :
    |a| * |b| / (1 + r ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have h1 : |a| * |b| ≤ r * r := mul_le_mul ha hb (abs_nonneg b) (le_trans (abs_nonneg a) ha)
  nlinarith

/-- **Global Fourier Helmholtz-regular decomposition** for $(u, w) \in \mathbf{H}_0(\mathrm{curl},
\Omega)$ on a bounded open set $\Omega \subset \mathbb{R}^3$: the zero-extension
$\mathbf{1}_\Omega u$ splits almost everywhere on $\mathbb{R}^3$ as $z + \nabla \Phi$ with real
and imaginary parts $z_{\mathrm{re}}, z_{\mathrm{im}} : \mathrm{Fin}\,3 \to W^{1,2}(\mathbb{R}^3)$
and $\Phi_{\mathrm{re}}, \Phi_{\mathrm{im}} \in W^{1,2}(\mathbb{R}^3)$. -/
theorem exists_fourier_helmholtz_decomp {Ω : Set Euclid3}
    (hbdd : Bornology.IsBounded Ω) (hopen : IsOpen Ω)
    {u w : Euclid3 → Vec3C} (hcurl : MemH0CurlOn Ω u w) :
    ∃ (z_re z_im : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
      (Φ_re Φ_im : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2),
      (∀ j : Fin 3,
        Ω.indicator (fun x ↦ (u x j).re) =ᵐ[volume]
          fun x ↦ TauCeti.W1p.value (z_re j) x + TauCeti.W1p.gradient Φ_re x j) ∧
      (∀ j : Fin 3,
        Ω.indicator (fun x ↦ (u x j).im) =ᵐ[volume]
          fun x ↦ TauCeti.W1p.value (z_im j) x + TauCeti.W1p.gradient Φ_im x j) := by
  have hmeas : MeasurableSet Ω := hopen.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict_of_isBounded hbdd
  have hu₂ : MemLp (Ω.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mpr hcurl.1
  have hw₂ : MemLp (Ω.indicator w) 2 volume :=
    (memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mpr hcurl.2.1
  have hu₁ : Integrable (Ω.indicator u) volume :=
    (integrable_indicator_iff hmeas).mpr (hcurl.1.integrable one_le_two)
  have hw₁ : Integrable (Ω.indicator w) volume :=
    (integrable_indicator_iff hmeas).mpr (hcurl.2.1.integrable one_le_two)
  let U_lp : Lp Vec3C 2 (volume : Measure Euclid3) := hu₂.toLp (Ω.indicator u)
  let W_lp : Lp Vec3C 2 (volume : Measure Euclid3) := hw₂.toLp (Ω.indicator w)
  let Uhat : Lp Vec3C 2 (volume : Measure Euclid3) := 𝓕 U_lp
  let What : Lp Vec3C 2 (volume : Measure Euclid3) := 𝓕 W_lp
  have hcurl_hat : ∀ᵐ ξ ∂(volume : Measure Euclid3),
      (2 * π * Complex.I) • crossVec3C (realToVec3C ξ) (Uhat ξ) = What ξ := by
    filter_upwards [hu₁.coeFn_fourier_toLp hu₂, hw₁.coeFn_fourier_toLp hw₂] with ξ hU hW
    rw [show Uhat ξ = 𝓕 (Ω.indicator u) ξ from hU, show What ξ = 𝓕 (Ω.indicator w) ξ from hW]
    exact fourier_curl_identity hbdd hopen hcurl ξ
  -- Fourier-side frequency multiplier helpers.
  let denom : Euclid3 → ℝ := fun ξ ↦ 1 + (2 * π * ‖ξ‖) ^ 2
  have hdenom_pos : ∀ ξ, 0 < denom ξ := fun ξ ↦ by dsimp [denom]; positivity
  let zHatFun : Fin 3 → Euclid3 → ℂ := fun j ξ ↦
    ((denom ξ : ℂ)⁻¹) *
      (Uhat ξ j + Complex.I * crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j)
  let dzHatFun : Fin 3 → Fin 3 → Euclid3 → ℂ := fun j m ξ ↦
    ((2 * π * Complex.I) * (ξ m : ℂ)) * zHatFun j ξ
  let phiHatFun : Euclid3 → ℂ := fun ξ ↦
    (-Complex.I * ((denom ξ : ℂ)⁻¹)) * ∑ k : Fin 3, ((2 * π * ξ k : ℝ) : ℂ) * Uhat ξ k
  let dphiHatFun : Fin 3 → Euclid3 → ℂ := fun m ξ ↦
    ((2 * π * Complex.I) * (ξ m : ℂ)) * phiHatFun ξ
  have hUhat_meas : AEStronglyMeasurable (Uhat : Euclid3 → Vec3C) volume :=
    Lp.aestronglyMeasurable Uhat
  have hWhat_meas : AEStronglyMeasurable (What : Euclid3 → Vec3C) volume :=
    Lp.aestronglyMeasurable What
  have hcoord_le : ∀ (ξ : Euclid3) (k : Fin 3), |2 * π * ξ k| ≤ 2 * π * ‖ξ‖ := fun ξ k ↦ by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ k)
      (by positivity)
  have hnorm_sum_U : MemLp (fun ξ : Euclid3 ↦ ‖Uhat ξ‖ + ‖What ξ‖) 2 volume :=
    (Lp.memLp Uhat).norm.add (Lp.memLp What).norm
  have hzHat_meas : ∀ j : Fin 3, AEStronglyMeasurable (zHatFun j) volume := fun j ↦ by
    have hdenom_cont : Continuous (fun ξ : Euclid3 ↦ ((denom ξ : ℂ)⁻¹)) :=
      (Complex.continuous_ofReal.comp (by unfold denom; fun_prop)).inv₀ fun ξ ↦
        Complex.ofReal_ne_zero.mpr (hdenom_pos ξ).ne'
    have hU_j : AEStronglyMeasurable (fun ξ : Euclid3 ↦ Uhat ξ j) volume :=
      (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hUhat_meas
    have hcross_j : AEStronglyMeasurable
        (fun ξ : Euclid3 ↦ crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j) volume := by
      have hW_c : ∀ k : Fin 3, AEStronglyMeasurable (fun ξ : Euclid3 ↦ What ξ k) volume := fun k ↦
        (EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hWhat_meas
      have hξ_c : ∀ k : Fin 3,
          AEStronglyMeasurable (fun ξ : Euclid3 ↦ ((2 * π * ξ k : ℝ) : ℂ)) volume := fun k ↦
        (Complex.continuous_ofReal.comp
          (continuous_const.mul
            (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).continuous)).aestronglyMeasurable
      fin_cases j
      · convert ((hξ_c 1).mul (hW_c 2)).sub ((hξ_c 2).mul (hW_c 1)) using 1
        ext ξ
        simp [crossVec3C_apply_zero, realToVec3C_apply, PiLp.smul_apply, smul_eq_mul]
      · convert ((hξ_c 2).mul (hW_c 0)).sub ((hξ_c 0).mul (hW_c 2)) using 1
        ext ξ
        simp [crossVec3C_apply_one, realToVec3C_apply, PiLp.smul_apply, smul_eq_mul]
      · convert ((hξ_c 0).mul (hW_c 1)).sub ((hξ_c 1).mul (hW_c 0)) using 1
        ext ξ
        simp [crossVec3C_apply_two, realToVec3C_apply, PiLp.smul_apply, smul_eq_mul]
    exact hdenom_cont.aestronglyMeasurable.mul
      (hU_j.add (aestronglyMeasurable_const.mul hcross_j))
  have hphiHat_meas : AEStronglyMeasurable phiHatFun volume := by
    have hdenom_cont : Continuous (fun ξ : Euclid3 ↦ -Complex.I * ((denom ξ : ℂ)⁻¹)) :=
      continuous_const.mul ((Complex.continuous_ofReal.comp (by unfold denom; fun_prop)).inv₀
        fun ξ ↦ Complex.ofReal_ne_zero.mpr (hdenom_pos ξ).ne')
    refine hdenom_cont.aestronglyMeasurable.mul
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_)
    have hξk : Continuous (fun ξ : Euclid3 ↦ ((2 * π * ξ k : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).continuous)
    exact hξk.aestronglyMeasurable.mul
      ((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hUhat_meas)
  have hzHat_norm : ∀ (j : Fin 3) (ξ : Euclid3), ‖zHatFun j ξ‖ ≤ ‖Uhat ξ‖ + ‖What ξ‖ := fun j ξ ↦ by
    dsimp [zHatFun]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hdenom_pos ξ)]
    have h1 : ‖Uhat ξ j‖ ≤ ‖Uhat ξ‖ := PiLp.norm_apply_le (Uhat ξ) j
    have h2 : ‖Complex.I * crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j‖ ≤
        (2 * π * ‖ξ‖) * ‖What ξ‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j‖
          ≤ ‖crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ)‖ := PiLp.norm_apply_le _ j
        _ ≤ ‖realToVec3C ((2 * π) • ξ)‖ * ‖What ξ‖ := norm_crossVec3C_le _ _
        _ = (2 * π * ‖ξ‖) * ‖What ξ‖ := by
            rw [norm_realToVec3C, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hinv_le1 : (denom ξ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by dsimp [denom]; nlinarith [sq_nonneg (2 * π * ‖ξ‖)])
    have hmul_le1 : (denom ξ)⁻¹ * (2 * π * ‖ξ‖) ≤ 1 := by
      rw [inv_mul_eq_div, div_le_one (hdenom_pos ξ)]
      dsimp [denom]
      nlinarith [sq_nonneg (2 * π * ‖ξ‖ - 1)]
    calc (denom ξ)⁻¹ * ‖Uhat ξ j + Complex.I * crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j‖
        ≤ (denom ξ)⁻¹ * (‖Uhat ξ‖ + (2 * π * ‖ξ‖) * ‖What ξ‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (hdenom_pos ξ).le)
      _ = (denom ξ)⁻¹ * ‖Uhat ξ‖ + ((denom ξ)⁻¹ * (2 * π * ‖ξ‖)) * ‖What ξ‖ := by ring
      _ ≤ 1 * ‖Uhat ξ‖ + 1 * ‖What ξ‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hinv_le1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hmul_le1 (norm_nonneg _))
      _ = ‖Uhat ξ‖ + ‖What ξ‖ := by ring
  have hdzHat_norm : ∀ (j m : Fin 3) (ξ : Euclid3),
      ‖dzHatFun j m ξ‖ ≤ ‖Uhat ξ‖ + ‖What ξ‖ := fun j m ξ ↦ by
    dsimp [dzHatFun, zHatFun]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Complex.norm_ofNat, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos (hdenom_pos ξ)]
    have h1 : ‖Uhat ξ j‖ ≤ ‖Uhat ξ‖ := PiLp.norm_apply_le (Uhat ξ) j
    have h2 : ‖Complex.I * crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j‖ ≤
        (2 * π * ‖ξ‖) * ‖What ξ‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j‖
          ≤ ‖crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ)‖ := PiLp.norm_apply_le _ j
        _ ≤ ‖realToVec3C ((2 * π) • ξ)‖ * ‖What ξ‖ := norm_crossVec3C_le _ _
        _ = (2 * π * ‖ξ‖) * ‖What ξ‖ := by
            rw [norm_realToVec3C, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hξm : 2 * π * |ξ m| ≤ 2 * π * ‖ξ‖ := by
      have := hcoord_le ξ m
      rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
    have hc1 : 2 * π * |ξ m| * (denom ξ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (hdenom_pos ξ)]
      dsimp [denom]
      nlinarith [sq_nonneg (2 * π * ‖ξ‖ - 1)]
    have hc2 : 2 * π * |ξ m| * (denom ξ)⁻¹ * (2 * π * ‖ξ‖) ≤ 1 := by
      have hnonneg : 0 ≤ 2 * π * ‖ξ‖ := by positivity
      have hprod : (2 * π * |ξ m|) * (2 * π * ‖ξ‖) ≤ (2 * π * ‖ξ‖) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hξm hnonneg
      calc 2 * π * |ξ m| * (denom ξ)⁻¹ * (2 * π * ‖ξ‖)
          = (2 * π * |ξ m| * (2 * π * ‖ξ‖)) / denom ξ := by rw [div_eq_mul_inv]; ring
        _ ≤ 1 := by
            rw [div_le_one (hdenom_pos ξ)]
            dsimp [denom]
            linarith
    calc 2 * π * |ξ m| * ((denom ξ)⁻¹ *
          ‖Uhat ξ j + Complex.I * crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j‖)
        ≤ 2 * π * |ξ m| * ((denom ξ)⁻¹ * (‖Uhat ξ‖ + (2 * π * ‖ξ‖) * ‖What ξ‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (hdenom_pos ξ).le))
            (by positivity)
      _ = (2 * π * |ξ m| * (denom ξ)⁻¹) * ‖Uhat ξ‖ +
            (2 * π * |ξ m| * (denom ξ)⁻¹ * (2 * π * ‖ξ‖)) * ‖What ξ‖ := by ring
      _ ≤ 1 * ‖Uhat ξ‖ + 1 * ‖What ξ‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
      _ = ‖Uhat ξ‖ + ‖What ξ‖ := by ring
  have hphi_sum_bound : ∀ ξ : Euclid3,
      ‖∑ k : Fin 3, ((2 * π * ξ k : ℝ) : ℂ) * Uhat ξ k‖ ≤ 3 * (2 * π * ‖ξ‖) * ‖Uhat ξ‖ := fun ξ ↦ by
    calc ‖∑ k : Fin 3, ((2 * π * ξ k : ℝ) : ℂ) * Uhat ξ k‖
        ≤ ∑ k : Fin 3, ‖((2 * π * ξ k : ℝ) : ℂ) * Uhat ξ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 3, (2 * π * ‖ξ‖) * ‖Uhat ξ‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hcoord_le ξ k) (PiLp.norm_apply_le (Uhat ξ) k)
            (norm_nonneg _) (by positivity)
      _ = 3 * (2 * π * ‖ξ‖) * ‖Uhat ξ‖ := by simp [mul_assoc]
  have hphiHat_norm : ∀ ξ : Euclid3, ‖phiHatFun ξ‖ ≤ 3 * ‖Uhat ξ‖ := fun ξ ↦ by
    dsimp [phiHatFun]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hdenom_pos ξ)]
    have hc : (denom ξ)⁻¹ * (2 * π * ‖ξ‖) ≤ 1 := by
      rw [inv_mul_eq_div, div_le_one (hdenom_pos ξ)]
      dsimp [denom]
      nlinarith [sq_nonneg (2 * π * ‖ξ‖ - 1)]
    calc (denom ξ)⁻¹ * ‖∑ k : Fin 3, ((2 * π * ξ k : ℝ) : ℂ) * Uhat ξ k‖
        ≤ (denom ξ)⁻¹ * (3 * (2 * π * ‖ξ‖) * ‖Uhat ξ‖) :=
          mul_le_mul_of_nonneg_left (hphi_sum_bound ξ) (inv_nonneg.mpr (hdenom_pos ξ).le)
      _ = 3 * ((denom ξ)⁻¹ * (2 * π * ‖ξ‖)) * ‖Uhat ξ‖ := by ring
      _ ≤ 3 * 1 * ‖Uhat ξ‖ := by gcongr
      _ = 3 * ‖Uhat ξ‖ := by ring
  have hdphiHat_norm : ∀ (m : Fin 3) (ξ : Euclid3),
      ‖dphiHatFun m ξ‖ ≤ 3 * ‖Uhat ξ‖ := fun m ξ ↦ by
    dsimp [dphiHatFun, phiHatFun]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_ofNat, norm_inv, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (hdenom_pos ξ)]
    have hξm : 2 * π * |ξ m| ≤ 2 * π * ‖ξ‖ := by
      have := hcoord_le ξ m
      rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
    have hc : 2 * π * |ξ m| * (denom ξ)⁻¹ * (2 * π * ‖ξ‖) ≤ 1 := by
      have hprod : (2 * π * |ξ m|) * (2 * π * ‖ξ‖) ≤ (2 * π * ‖ξ‖) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hξm (by positivity)
      calc 2 * π * |ξ m| * (denom ξ)⁻¹ * (2 * π * ‖ξ‖)
          = (2 * π * |ξ m| * (2 * π * ‖ξ‖)) / denom ξ := by rw [div_eq_mul_inv]; ring
        _ ≤ 1 := by rw [div_le_one (hdenom_pos ξ)]; dsimp [denom]; linarith
    calc 2 * π * |ξ m| * ((denom ξ)⁻¹ * ‖∑ k : Fin 3, ((2 * π * ξ k : ℝ) : ℂ) * Uhat ξ k‖)
        ≤ 2 * π * |ξ m| * ((denom ξ)⁻¹ * (3 * (2 * π * ‖ξ‖) * ‖Uhat ξ‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hphi_sum_bound ξ) (inv_nonneg.mpr (hdenom_pos ξ).le))
            (by positivity)
      _ = 3 * (2 * π * |ξ m| * (denom ξ)⁻¹ * (2 * π * ‖ξ‖)) * ‖Uhat ξ‖ := by ring
      _ ≤ 3 * 1 * ‖Uhat ξ‖ := by gcongr
      _ = 3 * ‖Uhat ξ‖ := by ring
  -- Package `zHat`, `dzHat`, `phiHat`, `dphiHat` in `L²(ℝ³; ℂ)` and invert Fourier transform.
  have hzHat_mem : ∀ j : Fin 3, MemLp (zHatFun j) 2 volume := fun j ↦
    hnorm_sum_U.mono' (hzHat_meas j) (Filter.Eventually.of_forall (hzHat_norm j))
  have hdzHat_mem : ∀ j m : Fin 3, MemLp (dzHatFun j m) 2 volume := fun j m ↦ by
    have hcont : Continuous (fun ξ : Euclid3 ↦ (2 * π * Complex.I) * (ξ m : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (EuclideanSpace.proj m : Euclid3 →L[ℝ] ℝ).continuous)
    exact hnorm_sum_U.mono' (hcont.aestronglyMeasurable.mul (hzHat_meas j))
      (Filter.Eventually.of_forall (hdzHat_norm j m))
  have hphiHat_mem : MemLp phiHatFun 2 volume :=
    ((Lp.memLp Uhat).norm.const_mul 3).mono' hphiHat_meas (Filter.Eventually.of_forall hphiHat_norm)
  have hdphiHat_mem : ∀ m : Fin 3, MemLp (dphiHatFun m) 2 volume := fun m ↦ by
    have hcont : Continuous (fun ξ : Euclid3 ↦ (2 * π * Complex.I) * (ξ m : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (EuclideanSpace.proj m : Euclid3 →L[ℝ] ℝ).continuous)
    exact ((Lp.memLp Uhat).norm.const_mul 3).mono'
      (hcont.aestronglyMeasurable.mul hphiHat_meas) (Filter.Eventually.of_forall (hdphiHat_norm m))
  let Z : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3) := fun j ↦ 𝓕⁻ ((hzHat_mem j).toLp (zHatFun j))
  let dZ : Fin 3 → Fin 3 → Lp ℂ 2 (volume : Measure Euclid3) :=
    fun j m ↦ 𝓕⁻ ((hdzHat_mem j m).toLp (dzHatFun j m))
  let Phi : Lp ℂ 2 (volume : Measure Euclid3) := 𝓕⁻ (hphiHat_mem.toLp phiHatFun)
  let dPhi : Fin 3 → Lp ℂ 2 (volume : Measure Euclid3) :=
    fun m ↦ 𝓕⁻ ((hdphiHat_mem m).toLp (dphiHatFun m))
  have hZ_deriv : ∀ j m : Fin 3,
      (𝓕 (dZ j m) : Lp ℂ 2 (volume : Measure Euclid3)) =ᵐ[volume]
        fun ξ ↦ ((2 * π * Complex.I) * (ξ m : ℂ)) *
          (𝓕 (Z j) : Lp ℂ 2 (volume : Measure Euclid3)) ξ := fun j m ↦ by
    simp only [Z, dZ, fourier_fourierInv_eq]
    filter_upwards [(hdzHat_mem j m).coeFn_toLp, (hzHat_mem j).coeFn_toLp] with ξ h1 h2
    rw [h1, h2]
  have hPhi_deriv : ∀ m : Fin 3,
      (𝓕 (dPhi m) : Lp ℂ 2 (volume : Measure Euclid3)) =ᵐ[volume]
        fun ξ ↦ ((2 * π * Complex.I) * (ξ m : ℂ)) *
          (𝓕 Phi : Lp ℂ 2 (volume : Measure Euclid3)) ξ := fun m ↦ by
    simp only [Phi, dPhi, fourier_fourierInv_eq]
    filter_upwards [(hdphiHat_mem m).coeFn_toLp, hphiHat_mem.coeFn_toLp] with ξ h1 h2
    rw [h1, h2]
  -- Verify `U_lp_j = Z j + dPhi j` in `L²(ℝ³; ℂ)` by checking equality on the Fourier side.
  have hdecomp_Lp : ∀ j : Fin 3,
      (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).compLp U_lp = Z j + dPhi j := fun j ↦ by
    apply (Lp.fourierTransformₗᵢ Euclid3 ℂ).injective
    change 𝓕 ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).compLp U_lp) = 𝓕 (Z j + dPhi j)
    rw [FourierAdd.fourier_add]
    have hproj_fourier : 𝓕 ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).compLp U_lp) =
        (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).compLp Uhat := by
      have hcoord_mem : MemLp (fun x ↦ Ω.indicator u x j) 2 volume :=
        (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hu₂
      have hcoord_int : Integrable (fun x ↦ Ω.indicator u x j) volume :=
        (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).integrable_comp hu₁
      have hcomp_eq : (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).compLp U_lp =
          hcoord_mem.toLp (fun x ↦ Ω.indicator u x j) := by
        apply Lp.ext
        filter_upwards [(EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).coeFn_compLp U_lp,
          hu₂.coeFn_toLp, hcoord_mem.coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, h3]; rfl
      rw [hcomp_eq]
      apply Lp.ext
      filter_upwards [hcoord_int.coeFn_fourier_toLp hcoord_mem,
        (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).coeFn_compLp Uhat,
        hu₁.coeFn_fourier_toLp hu₂] with ξ h1 h2 h3
      rw [h1, h2, show Uhat ξ = 𝓕 (Ω.indicator u) ξ from h3]
      change ∫ x, Real.fourierChar (-⟪x, ξ⟫_ℝ) •
          (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ) (Ω.indicator u x) =
        (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ)
          (∫ x, Real.fourierChar (-⟪x, ξ⟫_ℝ) • Ω.indicator u x)
      have hint : Integrable (fun x : Euclid3 ↦
          Real.fourierChar (-⟪x, ξ⟫_ℝ) • Ω.indicator u x) volume :=
        (Real.fourierIntegral_convergent_iff ξ).2 hu₁
      simpa [Circle.smul_def, map_smul] using
        (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).integral_comp_comm hint
    rw [hproj_fourier]
    simp only [Z, dPhi, fourier_fourierInv_eq]
    apply Lp.ext
    filter_upwards [(EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).coeFn_compLp Uhat,
      Lp.coeFn_add ((hzHat_mem j).toLp (zHatFun j)) ((hdphiHat_mem j).toLp (dphiHatFun j)),
      (hzHat_mem j).coeFn_toLp, (hdphiHat_mem j).coeFn_toLp, hcurl_hat] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    change Uhat ξ j = zHatFun j ξ + dphiHatFun j ξ
    -- Algebraic BAC-CAB vector triple product identity in `ℂ`.
    have hW0 : What ξ 0 = (2 * π * Complex.I) * ((ξ 1 : ℂ) * Uhat ξ 2 - (ξ 2 : ℂ) * Uhat ξ 1) := by
      have := congrArg (fun v : Vec3C ↦ v 0) h5
      simpa [crossVec3C_apply_zero, smul_eq_mul] using this.symm
    have hW1 : What ξ 1 = (2 * π * Complex.I) * ((ξ 2 : ℂ) * Uhat ξ 0 - (ξ 0 : ℂ) * Uhat ξ 2) := by
      have := congrArg (fun v : Vec3C ↦ v 1) h5
      simpa [crossVec3C_apply_one, smul_eq_mul] using this.symm
    have hW2 : What ξ 2 = (2 * π * Complex.I) * ((ξ 0 : ℂ) * Uhat ξ 1 - (ξ 1 : ℂ) * Uhat ξ 0) := by
      have := congrArg (fun v : Vec3C ↦ v 2) h5
      simpa [crossVec3C_apply_two, smul_eq_mul] using this.symm
    have hdenom_eq : (denom ξ : ℂ) = 1 + (2 * π : ℂ) ^ 2 *
        ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2) := by
      dsimp [denom]
      rw [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      push_cast
      ring
    have hdenom_ne : (denom ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hdenom_pos ξ).ne'
    dsimp [zHatFun, dphiHatFun, phiHatFun]
    rw [Fin.sum_univ_three]
    have hgoal : (denom ξ : ℂ) * Uhat ξ j =
        (Uhat ξ j + Complex.I * crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j) +
        (2 * π * Complex.I * (ξ j : ℂ)) * (-Complex.I *
          ((2 * π * ξ 0 : ℝ) * Uhat ξ 0 + (2 * π * ξ 1 : ℝ) * Uhat ξ 1 +
            (2 * π * ξ 2 : ℝ) * Uhat ξ 2)) := by
      rw [hdenom_eq]
      fin_cases j
      · simp only [Fin.zero_eta, crossVec3C_apply_zero, realToVec3C_apply, PiLp.smul_apply,
          smul_eq_mul, hW1, hW2]
        push_cast
        ring_nf
        simp only [Complex.I_sq]
        ring
      · simp only [Fin.mk_one, crossVec3C_apply_one, realToVec3C_apply, PiLp.smul_apply,
          smul_eq_mul, hW0, hW2]
        push_cast
        ring_nf
        simp only [Complex.I_sq]
        ring
      · simp only [Fin.reduceFinMk, crossVec3C_apply_two, realToVec3C_apply, PiLp.smul_apply,
          smul_eq_mul, hW0, hW1]
        push_cast
        ring_nf
        simp only [Complex.I_sq]
        ring
    apply mul_left_cancel₀ hdenom_ne
    calc (denom ξ : ℂ) * Uhat ξ j
        = (Uhat ξ j + Complex.I * crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j) +
            (2 * π * Complex.I * (ξ j : ℂ)) * (-Complex.I *
              ((2 * π * ξ 0 : ℝ) * Uhat ξ 0 + (2 * π * ξ 1 : ℝ) * Uhat ξ 1 +
                (2 * π * ξ 2 : ℝ) * Uhat ξ 2)) := hgoal
      _ = (denom ξ : ℂ) * (((denom ξ : ℂ)⁻¹) *
            (Uhat ξ j + Complex.I * crossVec3C (realToVec3C ((2 * π) • ξ)) (What ξ) j) +
            (2 * π * Complex.I * (ξ j : ℂ)) * (-Complex.I * ((denom ξ : ℂ)⁻¹) *
              ((2 * π * ξ 0 : ℝ) * Uhat ξ 0 + (2 * π * ξ 1 : ℝ) * Uhat ξ 1 +
                (2 * π * ξ 2 : ℝ) * Uhat ξ 2))) := by
          field_simp [hdenom_ne]
  -- Convert complex `Z j` and `Phi` to real/imaginary `W1p volume ⊤ 2` functions.
  have hzW : ∀ j : Fin 3, ∃ (z_re z_im : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2),
      (TauCeti.W1p.value z_re : Euclid3 → ℝ) =ᵐ[volume] (fun x ↦ (Z j x).re) ∧
      (TauCeti.W1p.value z_im : Euclid3 → ℝ) =ᵐ[volume] (fun x ↦ (Z j x).im) := fun j ↦ by
    obtain ⟨zr, zi, hzr, hzi, _, _⟩ := exists_w1p_re_im_of_fourier_derivs (Z j) (dZ j) (hZ_deriv j)
    exact ⟨zr, zi, hzr, hzi⟩
  choose z_re z_im hz_re hz_im using hzW
  obtain ⟨Φ_re, Φ_im, _, _, hg_re, hg_im⟩ :=
    exists_w1p_re_im_of_fourier_derivs Phi dPhi hPhi_deriv
  refine ⟨z_re, z_im, Φ_re, Φ_im, ?_, ?_⟩
  · intro j
    have hae : (fun x ↦ Ω.indicator u x j) =ᵐ[volume] fun x ↦ Z j x + dPhi j x := by
      filter_upwards [(EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).coeFn_compLp U_lp,
        hu₂.coeFn_toLp, Lp.coeFn_add (Z j) (dPhi j)] with x h1 h2 h3
      have h1' : ((Z j + dPhi j : Lp ℂ 2 (volume : Measure Euclid3)) : Euclid3 → ℂ) x =
          (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ) (U_lp x) := by
        rw [← hdecomp_Lp j]; exact h1
      calc Ω.indicator u x j
          = (U_lp x) j := by rw [← h2]
        _ = ((Z j + dPhi j : Lp ℂ 2 (volume : Measure Euclid3)) : Euclid3 → ℂ) x := h1'.symm
        _ = Z j x + dPhi j x := h3
    filter_upwards [hae, hz_re j, hg_re j] with x hx hzr hgr
    have hre := congrArg Complex.re hx
    rw [Complex.add_re] at hre
    have hind : Ω.indicator (fun y ↦ (u y j).re) x = (Ω.indicator u x j).re := by
      by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
    rw [hind, hre, hzr, hgr]
  · intro j
    have hae : (fun x ↦ Ω.indicator u x j) =ᵐ[volume] fun x ↦ Z j x + dPhi j x := by
      filter_upwards [(EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).coeFn_compLp U_lp,
        hu₂.coeFn_toLp, Lp.coeFn_add (Z j) (dPhi j)] with x h1 h2 h3
      have h1' : ((Z j + dPhi j : Lp ℂ 2 (volume : Measure Euclid3)) : Euclid3 → ℂ) x =
          (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ) (U_lp x) := by
        rw [← hdecomp_Lp j]; exact h1
      calc Ω.indicator u x j
          = (U_lp x) j := by rw [← h2]
        _ = ((Z j + dPhi j : Lp ℂ 2 (volume : Measure Euclid3)) : Euclid3 → ℂ) x := h1'.symm
        _ = Z j x + dPhi j x := h3
    filter_upwards [hae, hz_im j, hg_im j] with x hx hzi hgi
    have him := congrArg Complex.im hx
    rw [Complex.add_im] at him
    have hind : Ω.indicator (fun y ↦ (u y j).im) x = (Ω.indicator u x j).im := by
      by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
    rw [hind, him, hzi, hgi]

end HelmholtzDecomposition

end MeasureTheory
