module

public import PaperLib.Analysis.PDE.StokesOseenExterior.TorusWindowLimit

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.Fourier.GaussianWindow
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# De Leeuw--Edwards--Gaudry Transference on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$

This module extends the sharp (constant $1$) trigonometric-Schwartz multiplier estimate from
`TorusWindowLimit` to all smooth $\mathcal{T}$-periodic spatially compactly supported test
functions (`IsComplexPeriodicSpaceTimeTest`), proving the De Leeuw--Edwards--Gaudry transference
theorems on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ for every $q \in (1, \infty)$:

* `isTorusSpaceLpMultiplier_of_isEuclideanLpMultiplier_div`: transference for the period-scaled
  symbol $(k, \xi) \mapsto M(k / \mathcal{T}, \xi)$ with sharp constant $C_M$.
* `isTorusSpaceLpMultiplier_of_isEuclideanLpMultiplier`: transference for the unscaled symbol
  $(k, \xi) \mapsto M(k, \xi)$ with sharp constant $C_M$, via time-dilation invariance.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set PaperLib.Analysis.StokesOseenExterior
open scoped ComplexConjugate ContDiff ENNReal FourierTransform Laplacian LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

/-! ### Smooth Periodic Test Functions via Fourier Truncation and Fatou -/

section SmoothPeriodicTestExtension

private lemma contDiff_haarAddCircle_avg_real (T : ℝ) [Fact (0 < T)] {φ : ℝ × Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hper : ∀ t x, φ (t + T, x) = φ (t, x)) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦
      ∫ s : AddCircle T,
        liftPeriodicSpaceTime T φ hper (s, x) ∂(@AddCircle.haarAddCircle T _)) := by
  have hslice : ∀ {ψ : ℝ × Euclid3 → ℝ}, ContDiff ℝ ∞ ψ → ∀ t x,
      HasFDerivAt (fun y : Euclid3 ↦ ψ (t, y))
        (∑ j : Fin 3, spaceMultiPartialSpaceTime (unitMultiIndex j) ψ (t, x) •
          (EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
    intro ψ hψ t x
    have hd : DifferentiableAt ℝ (fun y : Euclid3 ↦ ψ (t, y)) x :=
      (hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    convert hd.hasFDerivAt using 1
    ext v
    have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j 1 := by
      ext k; fin_cases k <;> simp [Fin.sum_univ_three]
    conv_rhs => rw [hv, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, map_smul, spaceMultiPartialSpaceTime_apply,
      multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply, mul_comm]
  have hfderiv : ∀ {ψ : ℝ × Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
      (hp : ∀ t x, ψ (t + T, x) = ψ (t, x)) (x₀ : Euclid3),
      HasFDerivAt (fun x : Euclid3 ↦ ∫ s : AddCircle T,
          liftPeriodicSpaceTime T ψ hp (s, x) ∂(@AddCircle.haarAddCircle T _))
        (∑ j : Fin 3, (∫ s : AddCircle T,
          liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex j) ψ)
            (spaceMultiPartialSpaceTime_periodic (unitMultiIndex j) hp) (s, x₀)
            ∂(@AddCircle.haarAddCircle T _)) • (EuclideanSpace.proj (𝕜 := ℝ) j)) x₀ := by
    intro ψ hψ hp x₀
    let μ := @AddCircle.haarAddCircle T _
    let F : Euclid3 → AddCircle T → ℝ := fun x s ↦ liftPeriodicSpaceTime T ψ hp (s, x)
    let F' : Euclid3 → AddCircle T → Euclid3 →L[ℝ] ℝ := fun x s ↦
      ∑ j : Fin 3, liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex j) ψ)
        (spaceMultiPartialSpaceTime_periodic (unitMultiIndex j) hp) (s, x) •
        (EuclideanSpace.proj (𝕜 := ℝ) j)
    have hF_c : Continuous (fun p : AddCircle T × Euclid3 ↦ F p.2 p.1) :=
      continuous_liftPeriodicSpaceTime T hψ.continuous hp
    have hF'_c : Continuous (fun p : AddCircle T × Euclid3 ↦ F' p.2 p.1) :=
      continuous_finsetSum _ fun j _ ↦ (continuous_liftPeriodicSpaceTime T
        (contDiff_spaceMultiPartialSpaceTime _ hψ).continuous _).smul continuous_const
    obtain ⟨M, hM⟩ := (isCompact_univ.prod (isCompact_closedBall x₀ 1)).bddAbove_image
      hF'_c.norm.continuousOn
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ)
      (F := F) (F' := F')
      (Metric.closedBall_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (hF_c.comp (.prodMk_left x)).aestronglyMeasurable)
      ((hF_c.comp (.prodMk_left x₀)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hF'_c.comp (.prodMk_left x₀)).aestronglyMeasurable
      (Eventually.of_forall fun s x hx ↦ hM ⟨(s, x), ⟨Set.mem_univ s, hx⟩, rfl⟩)
      (integrable_const M)
      (Eventually.of_forall fun s x _ ↦ by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s; exact hslice hψ t x)
    have hsum_eq : ∫ a, F' x₀ a ∂μ = ∑ j : Fin 3, (∫ s : AddCircle T,
        liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex j) ψ)
          (spaceMultiPartialSpaceTime_periodic (unitMultiIndex j) hp) (s, x₀) ∂μ) •
        (EuclideanSpace.proj (𝕜 := ℝ) j) := by
      have hint_j (j : Fin 3) : Integrable (fun a : AddCircle T ↦
          liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex j) ψ)
            (spaceMultiPartialSpaceTime_periodic (unitMultiIndex j) hp) (a, x₀) •
            (EuclideanSpace.proj (𝕜 := ℝ) j)) μ :=
        (((continuous_liftPeriodicSpaceTime T
          (contDiff_spaceMultiPartialSpaceTime _ hψ).continuous _).comp
          (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).smul_const _
      exact (integral_finsetSum Finset.univ fun j _ ↦ hint_j j).trans
        (Finset.sum_congr rfl fun j _ ↦ integral_smul_const _ _)
    rwa [hsum_eq] at hd
  have hnat : ∀ (n : ℕ) {ψ : ℝ × Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
      (hp : ∀ t x, ψ (t + T, x) = ψ (t, x)),
      ContDiff ℝ n (fun x : Euclid3 ↦
        ∫ s : AddCircle T,
          liftPeriodicSpaceTime T ψ hp (s, x) ∂(@AddCircle.haarAddCircle T _)) := by
    intro n; induction n with
    | zero =>
      intro ψ hψ hp; rw [Nat.cast_zero, contDiff_zero]
      simpa using continuous_parametric_integral_of_continuous
        (f := fun x (s : AddCircle T) ↦ liftPeriodicSpaceTime T ψ hp (s, x))
        (μ := @AddCircle.haarAddCircle T _)
        ((continuous_liftPeriodicSpaceTime T hψ.continuous hp).comp continuous_swap) isCompact_univ
    | succ n ih =>
      intro ψ hψ hp; rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hfderiv hψ hp x).differentiableAt, by simp, ?_⟩
      have hfeq : fderiv ℝ (fun x : Euclid3 ↦ ∫ s : AddCircle T,
          liftPeriodicSpaceTime T ψ hp (s, x) ∂(@AddCircle.haarAddCircle T _)) =
          fun x ↦ ∑ j : Fin 3, (∫ s : AddCircle T,
            liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex j) ψ)
              (spaceMultiPartialSpaceTime_periodic (unitMultiIndex j) hp) (s, x)
              ∂(@AddCircle.haarAddCircle T _)) • (EuclideanSpace.proj (𝕜 := ℝ) j) :=
        funext fun x ↦ (hfderiv hψ hp x).fderiv
      rw [hfeq]
      exact ContDiff.sum fun j _ ↦
        (ih (contDiff_spaceMultiPartialSpaceTime _ hψ) _).smul contDiff_const
  exact contDiff_infty.mpr fun n ↦ hnat n hφ hper

private lemma isComplexPeriodicSpaceTimeTest_add {T : ℝ} {g₁ g₂ : ℝ × Euclid3 → ℂ}
    (hg₁ : IsComplexPeriodicSpaceTimeTest T g₁)
    (hg₂ : IsComplexPeriodicSpaceTimeTest T g₂) :
    IsComplexPeriodicSpaceTimeTest T (fun p ↦ g₁ p + g₂ p) := by
  have hreal {φ₁ φ₂ : ℝ × Euclid3 → ℝ} (h₁ : IsPeriodicSpaceTimeTest T φ₁)
      (h₂ : IsPeriodicSpaceTimeTest T φ₂) :
      IsPeriodicSpaceTimeTest T (fun p ↦ φ₁ p + φ₂ p) := by
    obtain ⟨R₁, hR₁pos, hR₁⟩ := h₁.2.2
    obtain ⟨R₂, _, hR₂⟩ := h₂.2.2
    refine ⟨h₁.1.add h₂.1, fun t x ↦ by dsimp only; rw [h₁.2.1, h₂.2.1], max R₁ R₂,
      lt_max_of_lt_left hR₁pos, fun t x hx ↦ ?_⟩
    dsimp only
    rw [hR₁ t x ((le_max_left _ _).trans hx), hR₂ t x ((le_max_right _ _).trans hx), add_zero]
  exact ⟨by simpa [Complex.add_re] using hreal hg₁.1 hg₂.1,
    by simpa [Complex.add_im] using hreal hg₁.2 hg₂.2⟩

private lemma isComplexPeriodicSpaceTimeTest_smul_real {T : ℝ} (c : ℝ)
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g) :
    IsComplexPeriodicSpaceTimeTest T (fun p ↦ (c : ℂ) * g p) := by
  have hreal {φ : ℝ × Euclid3 → ℝ} (h : IsPeriodicSpaceTimeTest T φ) :
      IsPeriodicSpaceTimeTest T (fun p ↦ c * φ p) := by
    obtain ⟨R, hRpos, hR⟩ := h.2.2
    exact ⟨contDiff_const.mul h.1, fun t x ↦ by dsimp only; rw [h.2.1], R, hRpos,
      fun t x hx ↦ by dsimp only; rw [hR t x hx, mul_zero]⟩
  exact ⟨by simpa using hreal hg.1, by simpa using hreal hg.2⟩

private lemma isComplexPeriodicSpaceTimeTest_sub {T : ℝ} {g₁ g₂ : ℝ × Euclid3 → ℂ}
    (hg₁ : IsComplexPeriodicSpaceTimeTest T g₁)
    (hg₂ : IsComplexPeriodicSpaceTimeTest T g₂) :
    IsComplexPeriodicSpaceTimeTest T (fun p ↦ g₁ p - g₂ p) := by
  have h : (fun p ↦ g₁ p - g₂ p) = fun p ↦ g₁ p + ((-1 : ℝ) : ℂ) * g₂ p := by
    ext p; simp [sub_eq_add_neg]
  rw [h]
  exact isComplexPeriodicSpaceTimeTest_add hg₁
    (isComplexPeriodicSpaceTimeTest_smul_real (-1) hg₂)

private lemma isComplexPeriodicSpaceTimeTest_fourier_mul {T : ℝ} (k : ℤ)
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g) :
    IsComplexPeriodicSpaceTimeTest T (fun p : ℝ × Euclid3 ↦
      (fourier k (p.1 : AddCircle T) : ℂ) * g p) := by
  have hcont_exp :
      ContDiff ℝ ∞ (fun p : ℝ × Euclid3 ↦ (fourier k (p.1 : AddCircle T) : ℂ)) := by
    have heq : (fun p : ℝ × Euclid3 ↦ (fourier k (p.1 : AddCircle T) : ℂ)) =
        fun p ↦
          Complex.exp (((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * Complex.I * (p.1 : ℂ)) := by
      ext ⟨t, x⟩; rw [fourier_coe_apply]; congr 1; push_cast; ring
    rw [heq]
    exact Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hcont_g : ContDiff ℝ ∞ g := by
    have heq : g = fun p ↦ ((g p).re : ℂ) + Complex.I * ((g p).im : ℂ) := by
      ext p; simp [mul_comm Complex.I, Complex.re_add_im]
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp hg.1.1).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg.2.1))
  have hprod_smooth : ContDiff ℝ ∞ (fun p : ℝ × Euclid3 ↦
      (fourier k (p.1 : AddCircle T) : ℂ) * g p) := hcont_exp.mul hcont_g
  obtain ⟨R₁, hR₁pos, hR₁⟩ := hg.1.2.2
  obtain ⟨R₂, _, hR₂⟩ := hg.2.2.2
  refine ⟨⟨Complex.reCLM.contDiff.comp hprod_smooth, fun t x ↦ ?_,
      max R₁ R₂, lt_max_of_lt_left hR₁pos, fun t x hx ↦ ?_⟩,
    ⟨Complex.imCLM.contDiff.comp hprod_smooth, fun t x ↦ ?_,
      max R₁ R₂, lt_max_of_lt_left hR₁pos, fun t x hx ↦ ?_⟩⟩
  · simp [hg.periodic t x]
  · have hg0 : g (t, x) = 0 := Complex.ext (hR₁ t x ((le_max_left _ _).trans hx))
      (hR₂ t x ((le_max_right _ _).trans hx))
    simp [hg0]
  · simp [hg.periodic t x]
  · have hg0 : g (t, x) = 0 := Complex.ext (hR₁ t x ((le_max_left _ _).trans hx))
      (hR₂ t x ((le_max_right _ _).trans hx))
    simp [hg0]

private def timeMode (T : ℝ) [Fact (0 < T)] {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (k : ℤ) : 𝓢(Euclid3, ℂ) :=
  let G := liftComplexPeriodicSpaceTime T hg
  let f : Euclid3 → ℂ := fun x ↦
    ∫ s : AddCircle T, (fourier (-k) s : ℂ) * G (s, x) ∂(@AddCircle.haarAddCircle T _)
  let fRe : ℝ × Euclid3 → ℝ := fun q ↦ ((fourier (-k) (q.1 : AddCircle T) : ℂ) * g q).re
  let fIm : ℝ × Euclid3 → ℝ := fun q ↦ ((fourier (-k) (q.1 : AddCircle T) : ℂ) * g q).im
  have hgk := isComplexPeriodicSpaceTimeTest_fourier_mul (-k) hg
  have hf_eq : f = fun x ↦
      ((∫ s : AddCircle T, liftPeriodicSpaceTime T fRe hgk.1.2.1 (s, x)
          ∂(@AddCircle.haarAddCircle T _) : ℝ) : ℂ) +
      Complex.I * ((∫ s : AddCircle T, liftPeriodicSpaceTime T fIm hgk.2.2.1 (s, x)
          ∂(@AddCircle.haarAddCircle T _) : ℝ) : ℂ) := by
    ext x
    have hre_c := continuous_liftPeriodicSpaceTime T hgk.1.1.continuous hgk.1.2.1
    have him_c := continuous_liftPeriodicSpaceTime T hgk.2.1.continuous hgk.2.2.1
    have hi1 : Integrable (fun s : AddCircle T ↦
        (liftPeriodicSpaceTime T fRe hgk.1.2.1 (s, x) : ℂ)) (@AddCircle.haarAddCircle T _) :=
      (Complex.continuous_ofReal.comp (hre_c.comp (.prodMk_left x))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun s : AddCircle T ↦
        (liftPeriodicSpaceTime T fIm hgk.2.2.1 (s, x) : ℂ)) (@AddCircle.haarAddCircle T _) :=
      (Complex.continuous_ofReal.comp (him_c.comp (.prodMk_left x))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt (s : AddCircle T) : (fourier (-k) s : ℂ) * G (s, x) =
        (liftPeriodicSpaceTime T fRe hgk.1.2.1 (s, x) : ℂ) +
          Complex.I * (liftPeriodicSpaceTime T fIm hgk.2.2.1 (s, x) : ℂ) := by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
      dsimp only [G]
      rw [liftComplexPeriodicSpaceTime_coe, liftPeriodicSpaceTime_coe, liftPeriodicSpaceTime_coe]
      dsimp only [fRe, fIm]
      rw [mul_comm Complex.I, Complex.re_add_im]
    dsimp only [f]
    simp_rw [hpt]
    rw [integral_add hi1 (hi2.const_mul _), integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal]
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_eq]
    exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_haarAddCircle_avg_real T hgk.1.1 hgk.1.2.1)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_haarAddCircle_avg_real T hgk.2.1 hgk.2.2.1)))
  have hf_supp : HasCompactSupport f := by
    obtain ⟨R₁, _, hR₁⟩ := hg.1.2.2
    obtain ⟨R₂, _, hR₂⟩ := hg.2.2.2
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Euclid3) (max R₁ R₂)) fun x hx ↦
      Metric.mem_closedBall.mpr <| by
      rw [dist_zero_right]
      by_contra hlt
      have h0 : ∀ s : AddCircle T, (fourier (-k) s : ℂ) * G (s, x) = 0 := by
        intro s; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
        have hgt : g (t, x) = 0 := Complex.ext
          (hR₁ t x ((le_max_left _ _).trans (not_le.mp hlt).le))
          (hR₂ t x ((le_max_right _ _).trans (not_le.mp hlt).le))
        simp [G, hgt]
      apply hx
      dsimp only [f]
      simp_rw [h0]
      exact integral_zero _ _
  hf_supp.toSchwartzMap hf_smooth

private lemma timeMode_apply (T : ℝ) [Fact (0 < T)] {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (k : ℤ) (x : Euclid3) :
    timeMode T hg k x =
      ∫ s : AddCircle T, (fourier (-k) s : ℂ) * liftComplexPeriodicSpaceTime T hg (s, x)
        ∂(@AddCircle.haarAddCircle T _) := rfl

private lemma timeMode_eq_fourierCoeff (T : ℝ) [Fact (0 < T)] {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (k : ℤ) (x : Euclid3) :
    timeMode T hg k x =
      fourierCoeff (fun s : AddCircle T ↦ liftComplexPeriodicSpaceTime T hg (s, x)) k := rfl

private lemma torusSpaceFourier_eq_fourier_timeMode (T : ℝ) [Fact (0 < T)] {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (k : ℤ) (ξ : Euclid3) :
    torusSpaceFourier T (liftComplexPeriodicSpaceTime T hg) k ξ = 𝓕 (timeMode T hg k) ξ := by
  let G := liftComplexPeriodicSpaceTime T hg
  have hG_int : Integrable G (torusSpaceMeasure T) :=
    (continuous_liftComplexPeriodicSpaceTime T hg).integrable_of_hasCompactSupport
      (hasCompactSupport_liftComplexPeriodicSpaceTime T hg)
  have hf_int : Integrable (fun q : AddCircle T × Euclid3 ↦
      (fourier (-k) q.1 : ℂ) * (Real.fourierChar (-inner ℝ q.2 ξ) : ℂ) * G q)
      ((@AddCircle.haarAddCircle T _).prod volume) := by
    have hc : Continuous (fun q : AddCircle T × Euclid3 ↦
        (fourier (-k) q.1 : ℂ) * (Real.fourierChar (-inner ℝ q.2 ξ) : ℂ)) :=
      ((fourier (-k)).continuous.comp continuous_fst).mul (by fun_prop)
    refine hG_int.norm.mono' (hc.aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    simp [fourier_apply, Circle.norm_coe]
  rw [torusSpaceFourier_def, torusSpaceMeasure_def, integral_prod_symm _ hf_int,
    SchwartzMap.fourier_coe, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  simp only [Circle.smul_def, smul_eq_mul, timeMode_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ by ring)

private def sliceSchwartz (T : ℝ) {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (s : AddCircle T) : 𝓢(Euclid3, ℂ) :=
  let G := liftComplexPeriodicSpaceTime T hg
  have hsmooth : ContDiff ℝ ∞ (fun x : Euclid3 ↦ G (s, x)) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    have heq : (fun x : Euclid3 ↦ G ((t : AddCircle T), x)) =
        fun x ↦ ((g (t, x)).re : ℂ) + Complex.I * ((g (t, x)).im : ℂ) := by
      ext x; simp [G, mul_comm Complex.I, Complex.re_add_im]
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp (hg.1.1.comp (contDiff_const.prodMk contDiff_id))).add
      (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (hg.2.1.comp (contDiff_const.prodMk contDiff_id))))
  have hsupp : HasCompactSupport (fun x : Euclid3 ↦ G (s, x)) := by
    obtain ⟨R₁, _, hR₁⟩ := hg.1.2.2
    obtain ⟨R₂, _, hR₂⟩ := hg.2.2.2
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Euclid3) (max R₁ R₂)) fun x hx ↦
      Metric.mem_closedBall.mpr <| by
      rw [dist_zero_right]
      by_contra hlt
      exact hx (by
        simp [G, Complex.ext_iff, hR₁ t x ((le_max_left _ _).trans (not_le.mp hlt).le),
          hR₂ t x ((le_max_right _ _).trans (not_le.mp hlt).le)])
  hsupp.toSchwartzMap hsmooth

private lemma sliceSchwartz_apply (T : ℝ) {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (s : AddCircle T) (x : Euclid3) :
    sliceSchwartz T hg s x = liftComplexPeriodicSpaceTime T hg (s, x) := rfl

private lemma fourier_timeMode_eq_integral_slice (T : ℝ) [Fact (0 < T)] {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (k : ℤ) (ξ : Euclid3) :
    𝓕 (timeMode T hg k) ξ =
      ∫ s : AddCircle T, (fourier (-k) s : ℂ) * 𝓕 (sliceSchwartz T hg s) ξ
        ∂(@AddCircle.haarAddCircle T _) := by
  let G := liftComplexPeriodicSpaceTime T hg
  have hG_int : Integrable G (torusSpaceMeasure T) :=
    (continuous_liftComplexPeriodicSpaceTime T hg).integrable_of_hasCompactSupport
      (hasCompactSupport_liftComplexPeriodicSpaceTime T hg)
  have hf_int : Integrable (fun q : AddCircle T × Euclid3 ↦
      (fourier (-k) q.1 : ℂ) * (Real.fourierChar (-inner ℝ q.2 ξ) : ℂ) * G q)
      ((@AddCircle.haarAddCircle T _).prod volume) := by
    have hc : Continuous (fun q : AddCircle T × Euclid3 ↦
        (fourier (-k) q.1 : ℂ) * (Real.fourierChar (-inner ℝ q.2 ξ) : ℂ)) :=
      ((fourier (-k)).continuous.comp continuous_fst).mul (by fun_prop)
    refine hG_int.norm.mono' (hc.aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    simp [fourier_apply, Circle.norm_coe]
  rw [← torusSpaceFourier_eq_fourier_timeMode, torusSpaceFourier_def, torusSpaceMeasure_def,
    integral_prod _ hf_int]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  simp only [Circle.smul_def, smul_eq_mul, sliceSchwartz_apply]
  ring

private def complexTimePartial (g : ℝ × Euclid3 → ℂ) : ℝ × Euclid3 → ℂ :=
  fun p ↦ (timePartialSpaceTime (fun q ↦ (g q).re) p : ℂ) +
    Complex.I * (timePartialSpaceTime (fun q ↦ (g q).im) p : ℂ)

private lemma isComplexPeriodicSpaceTimeTest_complexTimePartial {T : ℝ}
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g) :
    IsComplexPeriodicSpaceTimeTest T (complexTimePartial g) := by
  have hre : (fun p ↦ (complexTimePartial g p).re) =
      timePartialSpaceTime (fun q ↦ (g q).re) := by
    ext p; simp [complexTimePartial]
  have him : (fun p ↦ (complexTimePartial g p).im) =
      timePartialSpaceTime (fun q ↦ (g q).im) := by
    ext p; simp [complexTimePartial]
  exact ⟨hre ▸ hg.1.timePartial, him ▸ hg.2.timePartial⟩

private lemma complexTimePartial_eq_deriv {T : ℝ} {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (t : ℝ) (x : Euclid3) :
    complexTimePartial g (t, x) = deriv (fun τ : ℝ ↦ g (τ, x)) t := by
  have hd1 : HasDerivAt (fun τ : ℝ ↦ (g (τ, x)).re)
      (timePartialSpaceTime (fun q ↦ (g q).re) (t, x)) t :=
    ((hg.1.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt
  have hd2 : HasDerivAt (fun τ : ℝ ↦ (g (τ, x)).im)
      (timePartialSpaceTime (fun q ↦ (g q).im) (t, x)) t :=
    ((hg.2.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt
  have h1 : HasDerivAt (fun τ : ℝ ↦ ((g (τ, x)).re : ℂ))
      ((timePartialSpaceTime (fun q ↦ (g q).re) (t, x) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd1
  have h2 : HasDerivAt (fun τ : ℝ ↦ ((g (τ, x)).im : ℂ))
      ((timePartialSpaceTime (fun q ↦ (g q).im) (t, x) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd2
  have hd : HasDerivAt
      (fun τ : ℝ ↦ ((g (τ, x)).re : ℂ) + Complex.I * ((g (τ, x)).im : ℂ))
      (complexTimePartial g (t, x)) t := h1.add (h2.const_mul Complex.I)
  have heq : (fun τ : ℝ ↦ ((g (τ, x)).re : ℂ) + Complex.I * ((g (τ, x)).im : ℂ)) =
      fun τ ↦ g (τ, x) := by
    ext τ; simp [mul_comm Complex.I, Complex.re_add_im]
  rw [heq] at hd
  exact hd.deriv.symm

private def complexSpatialDeriv (i : Fin 3) (g : ℝ × Euclid3 → ℂ) : ℝ × Euclid3 → ℂ :=
  fun p ↦ (spaceMultiPartialSpaceTime (unitMultiIndex i) (fun q ↦ (g q).re) p : ℂ) +
    Complex.I * (spaceMultiPartialSpaceTime (unitMultiIndex i) (fun q ↦ (g q).im) p : ℂ)

private lemma isComplexPeriodicSpaceTimeTest_complexSpatialDeriv {T : ℝ} (i : Fin 3)
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g) :
    IsComplexPeriodicSpaceTimeTest T (complexSpatialDeriv i g) := by
  have hre : (fun p ↦ (complexSpatialDeriv i g p).re) =
      spaceMultiPartialSpaceTime (unitMultiIndex i) (fun q ↦ (g q).re) := by
    ext p; simp [complexSpatialDeriv]
  have him : (fun p ↦ (complexSpatialDeriv i g p).im) =
      spaceMultiPartialSpaceTime (unitMultiIndex i) (fun q ↦ (g q).im) := by
    ext p; simp [complexSpatialDeriv]
  exact ⟨hre ▸ hg.1.spaceMultiPartial (unitMultiIndex i),
    him ▸ hg.2.spaceMultiPartial (unitMultiIndex i)⟩

private lemma lineDerivOp_sliceSchwartz (T : ℝ) {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (i : Fin 3) (s : AddCircle T) :
    ∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (sliceSchwartz T hg s) =
      sliceSchwartz T (isComplexPeriodicSpaceTimeTest_complexSpatialDeriv i hg) s := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, sliceSchwartz_apply,
    liftComplexPeriodicSpaceTime_coe]
  have hfun : (sliceSchwartz T hg (t : AddCircle T) : Euclid3 → ℂ) =
      fun y ↦ ((g (t, y)).re : ℂ) + Complex.I * ((g (t, y)).im : ℂ) := by
    ext y; simp [sliceSchwartz_apply, mul_comm Complex.I, Complex.re_add_im]
  rw [hfun]
  have hd1 : DifferentiableAt ℝ (fun y : Euclid3 ↦ (g (t, y)).re) x :=
    (hg.1.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (fun y : Euclid3 ↦ (g (t, y)).im) x :=
    (hg.2.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  have hfd : HasFDerivAt
      (fun y : Euclid3 ↦ ((g (t, y)).re : ℂ) + Complex.I * ((g (t, y)).im : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (g (t, y)).re) x) +
        Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (g (t, y)).im) x))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hd1.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x hd2.hasFDerivAt).const_smul Complex.I)
  rw [hfd.fderiv]
  have hb : EuclideanSpace.basisFun (Fin 3) ℝ i = EuclideanSpace.single i (1 : ℝ) := by
    ext j; fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, hb, complexSpatialDeriv, spaceMultiPartialSpaceTime_apply,
    multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply]

private def complexSpatialLaplacian (g : ℝ × Euclid3 → ℂ) : ℝ × Euclid3 → ℂ :=
  fun p ↦ ∑ i : Fin 3, complexSpatialDeriv i (complexSpatialDeriv i g) p

private lemma isComplexPeriodicSpaceTimeTest_complexSpatialLaplacian {T : ℝ}
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g) :
    IsComplexPeriodicSpaceTimeTest T (complexSpatialLaplacian g) := by
  have hsum : ∀ (S : Finset (Fin 3)),
      IsComplexPeriodicSpaceTimeTest T
        (fun p ↦ ∑ i ∈ S, complexSpatialDeriv i (complexSpatialDeriv i g) p) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using isComplexPeriodicSpaceTimeTest_zero T
    | insert a s ha ih =>
      have heq : (fun p ↦
            ∑ i ∈ insert a s, complexSpatialDeriv i (complexSpatialDeriv i g) p) =
          fun p ↦ complexSpatialDeriv a (complexSpatialDeriv a g) p +
            ∑ i ∈ s, complexSpatialDeriv i (complexSpatialDeriv i g) p := by
        ext p; exact Finset.sum_insert ha
      rw [heq]
      exact isComplexPeriodicSpaceTimeTest_add
        (isComplexPeriodicSpaceTimeTest_complexSpatialDeriv a
          (isComplexPeriodicSpaceTimeTest_complexSpatialDeriv a hg)) ih
  exact hsum Finset.univ

private lemma laplacian_sliceSchwartz (T : ℝ) {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) (s : AddCircle T) :
    Δ (sliceSchwartz T hg s) =
      sliceSchwartz T (isComplexPeriodicSpaceTimeTest_complexSpatialLaplacian hg) s := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
  rw [sum_apply, sliceSchwartz_apply, liftComplexPeriodicSpaceTime_coe]
  dsimp only [complexSpatialLaplacian]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lineDerivOp_sliceSchwartz T hg i, lineDerivOp_sliceSchwartz T _ i,
    sliceSchwartz_apply, liftComplexPeriodicSpaceTime_coe]

private lemma summable_inv_one_add_sq_freq (T : ℝ) [hT : Fact (0 < T)] :
    Summable (fun k : ℤ ↦ (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)⁻¹) := by
  let c : ℝ := 2 * Real.pi / T
  have hc : 0 < c := div_pos (mul_pos two_pos Real.pi_pos) hT.out
  have hnat_sq : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr one_lt_two
  have hnat : Summable (fun n : ℕ ↦ (1 + (2 * Real.pi * (n : ℝ) / T) ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((hnat_sq.comp_injective (add_left_injective 1)).mul_left (c ^ 2)⁻¹)
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h1 : c ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤
        1 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / T) ^ 2 := by
      have heq : (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / T) ^ 2 =
          c ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp only [c]; ring
      linarith
    calc (1 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / T) ^ 2)⁻¹
        ≤ (c ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
      _ = (c ^ 2)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := mul_inv _ _
  refine Summable.of_nat_of_neg (by simpa using hnat) ?_
  refine hnat.congr fun n ↦ ?_
  congr 2
  push_cast
  ring

private lemma timeMode_time_decay_identity (T : ℝ) [hT : Fact (0 < T)]
    {g : ℝ × Euclid3 → ℂ} (hg : IsComplexPeriodicSpaceTimeTest T g) :
    let h_time : ℝ × Euclid3 → ℂ :=
      fun p ↦ g p - complexTimePartial (complexTimePartial g) p
    let hh_time : IsComplexPeriodicSpaceTimeTest T h_time :=
      isComplexPeriodicSpaceTimeTest_sub hg
        (isComplexPeriodicSpaceTimeTest_complexTimePartial
          (isComplexPeriodicSpaceTimeTest_complexTimePartial hg))
    ∀ (k : ℤ) (x : Euclid3),
      ((1 + (2 * Real.pi * (k : ℝ) / T) ^ 2 : ℝ) : ℂ) * timeMode T hg k x =
        timeMode T hh_time k x := by
  intro h_time hh_time k x
  rw [timeMode_eq_fourierCoeff, timeMode_eq_fourierCoeff,
    TauCeti.fourierCoeff_eq_fourierCoeffOn 0, TauCeti.fourierCoeff_eq_fourierCoeffOn 0]
  have h1 : (fun t : ℝ ↦ liftComplexPeriodicSpaceTime T hg ((t : AddCircle T), x)) =
      fun t : ℝ ↦ g (t, x) := funext fun t ↦ liftComplexPeriodicSpaceTime_coe T hg t x
  have h2 : (fun t : ℝ ↦ liftComplexPeriodicSpaceTime T hh_time ((t : AddCircle T), x)) =
      fun t : ℝ ↦ g (t, x) - iteratedDeriv 2 (fun τ : ℝ ↦ g (τ, x)) t := by
    ext t
    rw [liftComplexPeriodicSpaceTime_coe]
    dsimp only [h_time]
    congr 1
    rw [complexTimePartial_eq_deriv (isComplexPeriodicSpaceTimeTest_complexTimePartial hg) t x]
    have hderiv1 : (fun τ : ℝ ↦ complexTimePartial g (τ, x)) =
        deriv (fun τ : ℝ ↦ g (τ, x)) :=
      funext fun τ ↦ complexTimePartial_eq_deriv hg τ x
    rw [hderiv1, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h1, h2]
  have hsmooth : ContDiff ℝ (2 : ℕ) (fun t : ℝ ↦ g (t, x)) := by
    have heq : (fun t : ℝ ↦ g (t, x)) =
        fun t ↦ ((g (t, x)).re : ℂ) + Complex.I * ((g (t, x)).im : ℂ) := by
      ext t; simp [mul_comm Complex.I, Complex.re_add_im]
    rw [heq]
    have hinf : ContDiff ℝ ∞ (fun t : ℝ ↦
        ((g (t, x)).re : ℂ) + Complex.I * ((g (t, x)).im : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (hg.1.1.comp (contDiff_id.prodMk contDiff_const))).add
        (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (hg.2.1.comp (contDiff_id.prodMk contDiff_const))))
    exact hinf.of_le (by simp)
  have hper : Function.Periodic (fun t : ℝ ↦ g (t, x)) T := fun t ↦ hg.periodic t x
  have hsub := TauCeti.fourierCoeffOn_sub (lt_add_of_pos_right (0 : ℝ) hT.out)
    (hsmooth.continuous.intervalIntegrable 0 (0 + T))
    ((hsmooth.continuous_iteratedDeriv 2 le_rfl).intervalIntegrable 0 (0 + T)) k
  have hder := TauCeti.fourierCoeffOn_iteratedDeriv hsmooth hper 0 k (j := 2) le_rfl
  rw [hsub, hder]
  have hsq : (2 * Real.pi * Complex.I * (k : ℂ) / (T : ℂ)) ^ 2 =
      -(((2 * Real.pi * (k : ℝ) / T) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * (k : ℂ) / (T : ℂ)) ^ 2 * Complex.I_sq
  rw [hsq]; push_cast; ring

private lemma exists_joint_fourier_decay (T : ℝ) [hT : Fact (0 < T)] {g : ℝ × Euclid3 → ℂ}
    (hg : IsComplexPeriodicSpaceTimeTest T g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℤ) (ξ : Euclid3),
      ‖torusSpaceFourier T (liftComplexPeriodicSpaceTime T hg) k ξ‖ ≤
        C / ((1 + (2 * Real.pi * (k : ℝ) / T) ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 2) := by
  let h_time : ℝ × Euclid3 → ℂ := fun p ↦ g p - complexTimePartial (complexTimePartial g) p
  have hh_time : IsComplexPeriodicSpaceTimeTest T h_time :=
    isComplexPeriodicSpaceTimeTest_sub hg
      (isComplexPeriodicSpaceTimeTest_complexTimePartial
        (isComplexPeriodicSpaceTimeTest_complexTimePartial hg))
  let cLap : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let h1 : ℝ × Euclid3 → ℂ :=
    fun p ↦ h_time p - (cLap : ℂ) * complexSpatialLaplacian h_time p
  have hh1 : IsComplexPeriodicSpaceTimeTest T h1 :=
    isComplexPeriodicSpaceTimeTest_sub hh_time
      (isComplexPeriodicSpaceTimeTest_smul_real cLap
        (isComplexPeriodicSpaceTimeTest_complexSpatialLaplacian hh_time))
  let h2 : ℝ × Euclid3 → ℂ := fun p ↦ h1 p - (cLap : ℂ) * complexSpatialLaplacian h1 p
  have hh2 : IsComplexPeriodicSpaceTimeTest T h2 :=
    isComplexPeriodicSpaceTimeTest_sub hh1
      (isComplexPeriodicSpaceTimeTest_smul_real cLap
        (isComplexPeriodicSpaceTimeTest_complexSpatialLaplacian hh1))
  let H2 := liftComplexPeriodicSpaceTime T hh2
  obtain ⟨R₁, _, hR₁⟩ := hh2.1.2.2
  obtain ⟨R₂, _, hR₂⟩ := hh2.2.2.2
  let R : ℝ := max R₁ R₂
  have hH2_zero : ∀ s : AddCircle T, ∀ x : Euclid3, R ≤ ‖x‖ → H2 (s, x) = 0 := by
    intro s x hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    simp [H2, Complex.ext_iff, hR₁ t x ((le_max_left _ _).trans hx),
      hR₂ t x ((le_max_right _ _).trans hx)]
  obtain ⟨M, hM⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : Euclid3) R)).bddAbove_image
    (continuous_liftComplexPeriodicSpaceTime T hh2).norm.continuousOn
  let M0 : ℝ := max M 0
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  have hH2_le (s : AddCircle T) (x : Euclid3) : ‖H2 (s, x)‖ ≤ M0 := by
    by_cases hx : ‖x‖ ≤ R
    · exact (hM ⟨(s, x), ⟨Set.mem_univ s,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩, rfl⟩).trans
        (le_max_left _ _)
    · rw [hH2_zero s x (le_of_not_ge hx), norm_zero]; exact hM0_nn
  let C : ℝ := M0 * (volume (Metric.closedBall (0 : Euclid3) R)).toReal
  refine ⟨C, mul_nonneg hM0_nn ENNReal.toReal_nonneg, fun k ξ ↦ ?_⟩
  have h1_time : ((1 + (2 * Real.pi * (k : ℝ) / T) ^ 2 : ℝ) : ℂ) • timeMode T hg k =
      timeMode T hh_time k := by
    ext x
    rw [smul_apply, smul_eq_mul]
    exact timeMode_time_decay_identity T hg k x
  have hF_time : ((1 + (2 * Real.pi * (k : ℝ) / T) ^ 2 : ℝ) : ℂ) *
      torusSpaceFourier T (liftComplexPeriodicSpaceTime T hg) k ξ =
      𝓕 (timeMode T hh_time k) ξ := by
    rw [torusSpaceFourier_eq_fourier_timeMode, ← h1_time, FourierTransform.fourier_smul,
      smul_apply, smul_eq_mul]
  have hslice_op (s : AddCircle T) :
      ((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) • 𝓕 (sliceSchwartz T hh_time s) ξ =
        𝓕 (sliceSchwartz T hh2 s) ξ := by
    have hstep {f : ℝ × Euclid3 → ℂ} (hf : IsComplexPeriodicSpaceTimeTest T f) :
        let f' : ℝ × Euclid3 → ℂ :=
          fun p ↦ f p - (cLap : ℂ) * complexSpatialLaplacian f p
        let hf' : IsComplexPeriodicSpaceTimeTest T f' :=
          isComplexPeriodicSpaceTimeTest_sub hf
            (isComplexPeriodicSpaceTimeTest_smul_real cLap
              (isComplexPeriodicSpaceTimeTest_complexSpatialLaplacian hf))
        sliceSchwartz T hf' s =
          sliceSchwartz T hf s - (cLap : ℂ) • Δ (sliceSchwartz T hf s) := by
      intro f' hf'
      ext x
      rw [sub_apply, smul_apply, laplacian_sliceSchwartz T hf s,
        sliceSchwartz_apply, sliceSchwartz_apply, sliceSchwartz_apply]
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
      simp [f']
    have hFstep {f : ℝ × Euclid3 → ℂ} (hf : IsComplexPeriodicSpaceTimeTest T f) :
        let f' : ℝ × Euclid3 → ℂ :=
          fun p ↦ f p - (cLap : ℂ) * complexSpatialLaplacian f p
        let hf' : IsComplexPeriodicSpaceTimeTest T f' :=
          isComplexPeriodicSpaceTimeTest_sub hf
            (isComplexPeriodicSpaceTimeTest_smul_real cLap
              (isComplexPeriodicSpaceTimeTest_complexSpatialLaplacian hf))
        𝓕 (sliceSchwartz T hf' s) ξ =
          (1 + ‖ξ‖ ^ 2 : ℝ) • 𝓕 (sliceSchwartz T hf s) ξ := by
      intro f' hf'
      rw [hstep hf]
      change (FourierTransform.fourierCLM ℂ 𝓢(Euclid3, ℂ)
        (sliceSchwartz T hf s - (cLap : ℂ) • Δ (sliceSchwartz T hf s))) ξ = _
      rw [map_sub, map_smul, FourierTransform.fourierCLM_apply, FourierTransform.fourierCLM_apply,
        sub_apply, smul_apply, SchwartzMap.fourier_laplacian_apply]
      simp only [Complex.real_smul, smul_eq_mul]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
      dsimp only [cLap]
      push_cast
      field_simp [h2pi]
      ring
    rw [hFstep hh1, hFstep hh_time, smul_smul, sq]
  have hslice_bound (s : AddCircle T) :
      ‖𝓕 (sliceSchwartz T hh_time s) ξ‖ ≤ C / (1 + ‖ξ‖ ^ 2) ^ 2 := by
    have hpos : 0 < (1 + ‖ξ‖ ^ 2) ^ 2 := by positivity
    rw [le_div_iff₀ hpos, mul_comm]
    have hnorm_eq : (1 + ‖ξ‖ ^ 2) ^ 2 * ‖𝓕 (sliceSchwartz T hh_time s) ξ‖ =
        ‖𝓕 (sliceSchwartz T hh2 s) ξ‖ := by
      rw [← hslice_op s, norm_smul, Real.norm_of_nonneg hpos.le]
    rw [hnorm_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
    have hint_ball : Integrable (fun x : Euclid3 ↦
        (Metric.closedBall (0 : Euclid3) R).indicator (fun _ ↦ M0) x) volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    calc ‖∫ x : Euclid3, Real.fourierChar (-inner ℝ x ξ) • sliceSchwartz T hh2 s x‖
        ≤ ∫ x : Euclid3, ‖Real.fourierChar (-inner ℝ x ξ) • sliceSchwartz T hh2 s x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : Euclid3, (Metric.closedBall (0 : Euclid3) R).indicator (fun _ ↦ M0) x := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_ball
            (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, sliceSchwartz_apply]
          by_cases hx : x ∈ Metric.closedBall (0 : Euclid3) R
          · rw [Set.indicator_of_mem hx]; exact hH2_le s x
          · rw [Set.indicator_of_notMem hx]
            have hge : R ≤ ‖x‖ := by
              rw [Metric.mem_closedBall, dist_zero_right] at hx
              exact le_of_not_ge hx
            change ‖H2 (s, x)‖ ≤ 0
            rw [hH2_zero s x hge, norm_zero]
      _ = C := by
          rw [integral_indicator Metric.isClosed_closedBall.measurableSet,
            setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  have hmode_bound : ‖𝓕 (timeMode T hh_time k) ξ‖ ≤ C / (1 + ‖ξ‖ ^ 2) ^ 2 := by
    rw [fourier_timeMode_eq_integral_slice]
    calc ‖∫ s : AddCircle T, (fourier (-k) s : ℂ) * 𝓕 (sliceSchwartz T hh_time s) ξ
            ∂(@AddCircle.haarAddCircle T _)‖
        ≤ ∫ s : AddCircle T, ‖(fourier (-k) s : ℂ) * 𝓕 (sliceSchwartz T hh_time s) ξ‖
            ∂(@AddCircle.haarAddCircle T _) := norm_integral_le_integral_norm _
      _ ≤ ∫ _s : AddCircle T, C / (1 + ‖ξ‖ ^ 2) ^ 2 ∂(@AddCircle.haarAddCircle T _) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
          exact hslice_bound s
      _ = C / (1 + ‖ξ‖ ^ 2) ^ 2 := by
          rw [integral_const, smul_eq_mul, Measure.real_def,
            measure_univ, ENNReal.toReal_one, one_mul]
  have hpos_k : 0 < 1 + (2 * Real.pi * (k : ℝ) / T) ^ 2 := by positivity
  have hpos_ξ : 0 < (1 + ‖ξ‖ ^ 2) ^ 2 := by positivity
  rw [le_div_iff₀ (mul_pos hpos_k hpos_ξ)]
  have hmul_eq : ‖torusSpaceFourier T (liftComplexPeriodicSpaceTime T hg) k ξ‖ *
      ((1 + (2 * Real.pi * (k : ℝ) / T) ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 2) =
      ‖𝓕 (timeMode T hh_time k) ξ‖ * (1 + ‖ξ‖ ^ 2) ^ 2 := by
    have hnorm := congrArg norm hF_time
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos_k.le] at hnorm
    calc ‖torusSpaceFourier T (liftComplexPeriodicSpaceTime T hg) k ξ‖ *
          ((1 + (2 * Real.pi * (k : ℝ) / T) ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 2)
        = ((1 + (2 * Real.pi * (k : ℝ) / T) ^ 2) *
            ‖torusSpaceFourier T (liftComplexPeriodicSpaceTime T hg) k ξ‖) *
            (1 + ‖ξ‖ ^ 2) ^ 2 :=
          by ring
      _ = ‖𝓕 (timeMode T hh_time k) ξ‖ * (1 + ‖ξ‖ ^ 2) ^ 2 := by rw [hnorm]
  rw [hmul_eq]
  exact (le_div_iff₀ hpos_ξ).mp hmode_bound

private lemma tendsto_sum_Icc_tsum {E : Type*} [NormedAddCommGroup E]
    {a : ℤ → E} (ha : Summable a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k) atTop
      (𝓝 (∑' k : ℤ, a k)) := by
  have hcof : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun N hN k hk ↦ ?_⟩
    have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    rw [Finset.mem_Icc]
    omega
  exact ha.hasSum.comp hcof

/-- Sharp (constant $1$) De Leeuw--Edwards--Gaudry transference for the frequency-rescaled symbol
$(k, \xi) \mapsto M(k / \mathcal{T}, \xi)$ on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$. -/
theorem isTorusSpaceLpMultiplier_of_isEuclideanLpMultiplier_div (T : ℝ) [hT : Fact (0 < T)]
    {q C_M : ℝ} (hq : 1 < q) {M : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hM_cont : Continuous M) (hM_mul : IsEuclideanLpMultiplier 4 q q C_M M) :
    IsTorusSpaceLpMultiplier T q C_M
      (fun k ξ ↦ M (spaceTimeToEuclid4 ((k : ℝ) / T) ξ)) := by
  have hM_unfold := isEuclideanLpMultiplier_iff.mp hM_mul
  refine ⟨hM_unfold.1, fun g hg ↦ ?_⟩
  let μ := torusSpaceMeasure T
  let G := liftComplexPeriodicSpaceTime T hg
  let m : ℤ → Euclid3 → ℂ := fun k ξ ↦ M (spaceTimeToEuclid4 ((k : ℝ) / T) ξ)
  let φ : ℤ → 𝓢(Euclid3, ℂ) := timeMode T hg
  let G_N : ℕ → AddCircle T × Euclid3 → ℂ := fun N ↦
    torusTrigPoly T (Finset.Icc (-(N : ℤ)) (N : ℤ)) φ
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hqt : ENNReal.ofReal q ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hM_bdd : ∀ ζ, ‖M ζ‖ ≤ C_M :=
    PaperLib.Analysis.Fourier.norm_le_of_isEuclideanLpMultiplier hq_pos hM_cont hM_mul
  have hm_meas : ∀ k, AEStronglyMeasurable (m k) volume := fun k ↦
    (hM_cont.comp (continuous_spaceTimeToEuclid4.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ C_M := fun k ξ ↦ hM_bdd _
  -- Step 1: Uniform time-Fourier decay & convergence `G_N N → G` in `L^q`.
  let h_time : ℝ × Euclid3 → ℂ := fun p ↦ g p - complexTimePartial (complexTimePartial g) p
  have hh_time : IsComplexPeriodicSpaceTimeTest T h_time :=
    isComplexPeriodicSpaceTimeTest_sub hg
      (isComplexPeriodicSpaceTimeTest_complexTimePartial
        (isComplexPeriodicSpaceTimeTest_complexTimePartial hg))
  obtain ⟨R₁, _, hR₁⟩ := hg.1.2.2
  obtain ⟨R₂, _, hR₂⟩ := hg.2.2.2
  let R : ℝ := max R₁ R₂
  have hG_zero : ∀ s : AddCircle T, ∀ x : Euclid3, R ≤ ‖x‖ → G (s, x) = 0 := by
    intro s x hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    simp [G, Complex.ext_iff, hR₁ t x ((le_max_left _ _).trans hx),
      hR₂ t x ((le_max_right _ _).trans hx)]
  have hφ_zero : ∀ k : ℤ, ∀ x : Euclid3, R ≤ ‖x‖ → φ k x = 0 := by
    intro k x hx
    dsimp only [φ]
    rw [timeMode_apply]
    have h0 : ∀ s : AddCircle T,
        (fourier (-k) s : ℂ) * liftComplexPeriodicSpaceTime T hg (s, x) = 0 :=
      fun s ↦ by rw [show liftComplexPeriodicSpaceTime T hg (s, x) = 0 from hG_zero s x hx,
        mul_zero]
    simp_rw [h0]
    exact integral_zero _ _
  obtain ⟨Rt₁, _, hRt₁⟩ := hh_time.1.2.2
  obtain ⟨Rt₂, _, hRt₂⟩ := hh_time.2.2.2
  let Rt : ℝ := max Rt₁ Rt₂
  obtain ⟨M1, hM1⟩ :=
    (isCompact_univ.prod (isCompact_closedBall (0 : Euclid3) Rt)).bddAbove_image
      (continuous_liftComplexPeriodicSpaceTime T hh_time).norm.continuousOn
  let C1 : ℝ := max M1 0
  have hC1_nn : 0 ≤ C1 := le_max_right _ _
  have hφ_bound (k : ℤ) (x : Euclid3) :
      ‖φ k x‖ ≤ C1 / (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2) := by
    have hpos : 0 < 1 + (2 * Real.pi * (k : ℝ) / T) ^ 2 := by positivity
    rw [le_div_iff₀ hpos, mul_comm]
    have hnorm := congrArg norm (timeMode_time_decay_identity T hg k x)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hnorm
    rw [hnorm, timeMode_apply]
    calc ‖∫ s : AddCircle T,
            (fourier (-k) s : ℂ) * liftComplexPeriodicSpaceTime T hh_time (s, x)
            ∂(@AddCircle.haarAddCircle T _)‖
        ≤ ∫ s : AddCircle T,
            ‖(fourier (-k) s : ℂ) * liftComplexPeriodicSpaceTime T hh_time (s, x)‖
            ∂(@AddCircle.haarAddCircle T _) := norm_integral_le_integral_norm _
      _ ≤ ∫ _s : AddCircle T, C1 ∂(@AddCircle.haarAddCircle T _) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
          by_cases hx : ‖x‖ ≤ Rt
          · exact (hM1 ⟨(s, x), ⟨Set.mem_univ s,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩, rfl⟩).trans
              (le_max_left _ _)
          · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
            have h0 : liftComplexPeriodicSpaceTime T hh_time ((t : AddCircle T), x) = 0 := by
              simp [Complex.ext_iff, hRt₁ t x ((le_max_left _ _).trans (le_of_not_ge hx)),
                hRt₂ t x ((le_max_right _ _).trans (le_of_not_ge hx))]
            rw [h0, norm_zero]; exact hC1_nn
      _ = C1 := by
          rw [integral_const, smul_eq_mul, Measure.real_def,
            measure_univ, ENNReal.toReal_one, one_mul]
  have hsum_freq := summable_inv_one_add_sq_freq T
  have hG_N_tendsto (p : AddCircle T × Euclid3) :
      Tendsto (fun N : ℕ ↦ G_N N p) atTop (𝓝 (G p)) := by
    let fp : C(AddCircle T, ℂ) :=
      ⟨fun s ↦ G (s, p.2), (continuous_liftComplexPeriodicSpaceTime T hg).comp
        (continuous_id.prodMk continuous_const)⟩
    have hcoeff_eq : fourierCoeff fp = fun k ↦ φ k p.2 := funext fun k ↦ rfl
    have hcoeff_sum : Summable (fourierCoeff fp) := by
      rw [hcoeff_eq]
      refine Summable.of_norm_bounded (g := fun k : ℤ ↦
          C1 * (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)⁻¹)
        (hsum_freq.mul_left C1) fun k ↦ by
        simpa [div_eq_mul_inv] using hφ_bound k p.2
    have hpt := has_pointwise_sum_fourier_series_of_summable hcoeff_sum p.1
    have hterm_eq : (fun k : ℤ ↦ fourierCoeff fp k • fourier k p.1) =
        fun k : ℤ ↦ (fourier k p.1 : ℂ) * φ k p.2 := by
      ext k; simp [hcoeff_eq, smul_eq_mul, mul_comm]
    rw [hterm_eq] at hpt
    have htsum : ∑' k : ℤ, (fourier k p.1 : ℂ) * φ k p.2 = G p := hpt.tsum_eq
    rw [← htsum]
    exact tendsto_sum_Icc_tsum hpt.summable
  let S1 : ℝ := C1 * ∑' k : ℤ, (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)⁻¹
  have hS1_nn : 0 ≤ S1 := mul_nonneg hC1_nn (tsum_nonneg fun _ ↦ by positivity)
  have hG_N_bound (N : ℕ) (p : AddCircle T × Euclid3) :
      ‖G_N N p‖ ≤
        (Set.univ ×ˢ Metric.closedBall (0 : Euclid3) R).indicator (fun _ ↦ S1) p := by
    by_cases hp : p ∈ Set.univ ×ˢ Metric.closedBall (0 : Euclid3) R
    · rw [Set.indicator_of_mem hp]
      dsimp only [G_N]; rw [torusTrigPoly_apply]
      calc ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (fourier k p.1 : ℂ) * φ k p.2‖
          ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖(fourier k p.1 : ℂ) * φ k p.2‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              C1 * (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)⁻¹ :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, ← div_eq_mul_inv]
              exact hφ_bound k p.2
        _ ≤ ∑' k : ℤ, C1 * (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)⁻¹ :=
            (hsum_freq.mul_left C1).sum_le_tsum _ fun _ _ ↦ by positivity
        _ = S1 := (hsum_freq.tsum_mul_left C1)
    · rw [Set.indicator_of_notMem hp]
      have hge : R ≤ ‖p.2‖ := by
        simp only [Set.mem_prod, Set.mem_univ, true_and, Metric.mem_closedBall,
          dist_zero_right] at hp
        exact le_of_not_ge hp
      dsimp only [G_N]; rw [torusTrigPoly_apply]
      simp [hφ_zero _ p.2 hge]
  have hG_mem : MemLp G (ENNReal.ofReal q) μ :=
    (continuous_liftComplexPeriodicSpaceTime T hg).memLp_of_hasCompactSupport
      (hasCompactSupport_liftComplexPeriodicSpaceTime T hg)
  have hG_N_eLp_tendsto :
      Tendsto (fun N : ℕ ↦ eLpNorm (G_N N) (ENNReal.ofReal q) μ) atTop
        (𝓝 (eLpNorm G (ENNReal.ofReal q) μ)) := by
    have hK_meas :
        MeasurableSet ((Set.univ : Set (AddCircle T)) ×ˢ Metric.closedBall (0 : Euclid3) R) :=
      MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
    have hK_fin : μ (Set.univ ×ˢ Metric.closedBall (0 : Euclid3) R) ≠ (∞ : ℝ≥0∞) := by
      rw [torusSpaceMeasure_prod, measure_univ, one_mul]
      exact measure_closedBall_lt_top.ne
    have hdom_int : Integrable (fun p : AddCircle T × Euclid3 ↦
        (Set.univ ×ˢ Metric.closedBall (0 : Euclid3) R).indicator (fun _ ↦ S1 ^ q) p) μ :=
      (integrable_indicator_iff hK_meas).mpr (integrableOn_const (hs := hK_fin))
    have hlint_tendsto : Tendsto (fun N : ℕ ↦ ∫⁻ p, ‖G_N N p‖ₑ ^ q ∂μ) atTop
        (𝓝 (∫⁻ p, ‖G p‖ₑ ^ q ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence
        (fun p ↦ ENNReal.ofReal
          ((Set.univ ×ˢ Metric.closedBall (0 : Euclid3) R).indicator (fun _ ↦ S1 ^ q) p))
        (fun N ↦ (ENNReal.continuous_rpow_const.comp
          (continuous_torusTrigPoly T _ φ).eNorm).measurable)
        (fun N ↦ Eventually.of_forall fun p ↦ ?_)
        (by
          have hfin := hdom_int.hasFiniteIntegral
          rw [hasFiniteIntegral_iff_eNorm] at hfin
          refine (hfin.trans_eq' (lintegral_congr fun p ↦ ?_)).ne
          have hnn : 0 ≤ (Set.univ ×ˢ Metric.closedBall (0 : Euclid3) R).indicator
              (fun _ ↦ S1 ^ q) p := Set.indicator_nonneg (fun _ _ ↦ by positivity) p
          rw [← ofReal_norm, Real.norm_of_nonneg hnn])
        (Eventually.of_forall fun p ↦
          ((ENNReal.continuous_rpow_const.tendsto _).comp
            (continuous_eNorm.tendsto _ |>.comp (hG_N_tendsto p))))
      dsimp only
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hp : p ∈ Set.univ ×ˢ Metric.closedBall (0 : Euclid3) R
      · rw [Set.indicator_of_mem hp]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (by simpa [Set.indicator_of_mem hp] using hG_N_bound N p) hq_pos.le
      · rw [Set.indicator_of_notMem hp]
        have h0 : ‖G_N N p‖ = 0 := le_antisymm
          (by simpa [Set.indicator_of_notMem hp] using hG_N_bound N p) (norm_nonneg _)
        rw [h0, Real.zero_rpow hq_pos.ne']
    have heq_N (N : ℕ) : eLpNorm (G_N N) (ENNReal.ofReal q) μ =
        (∫⁻ p, ‖G_N N p‖ₑ ^ q ∂μ) ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
        (continuous_torusTrigPoly T _ φ).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le]
    have heq_G :
        eLpNorm G (ENNReal.ofReal q) μ = (∫⁻ p, ‖G p‖ₑ ^ q ∂μ) ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
        (continuous_liftComplexPeriodicSpaceTime T hg).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le]
    simp_rw [heq_N, heq_G]
    exact (ENNReal.continuous_rpow_const.tendsto _).comp hlint_tendsto
  -- Step 2: Joint Fourier decay → continuity of `T_m G` and pointwise `T_m (G_N N) → T_m G`.
  obtain ⟨C2, hC2_nn, hdecay⟩ := exists_joint_fourier_decay T hg
  have hbra_int : Integrable (fun ξ : Euclid3 ↦ ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹) volume := by
    have h4 : (Module.finrank ℝ Euclid3 : ℝ) < (4 : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_num
    refine (integrable_rpow_neg_one_add_norm_sq (μ := volume) h4).congr
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have heq : (-(4 : ℝ) / 2 : ℝ) = -(2 : ℝ) := by norm_num
    rw [heq, Real.rpow_neg (by positivity), Real.rpow_two]
  let a : ℤ → AddCircle T × Euclid3 → ℂ := fun k p ↦
    (fourier k p.1 : ℂ) * ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
      (m k ξ * torusSpaceFourier T G k ξ)
  have ha_cont (k : ℤ) : Continuous (a k) := by
    refine ((fourier k).continuous.comp continuous_fst).mul ?_
    have hint_k : Integrable (fun ξ : Euclid3 ↦
        (C_M * C2 / (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)) *
          ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹) volume :=
      hbra_int.const_mul _
    have hcont_x : Continuous (fun x : Euclid3 ↦
        ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ x ξ) : ℂ) *
          (m k ξ * torusSpaceFourier T G k ξ)) := by
      refine continuous_of_dominated
        (bound := fun ξ : Euclid3 ↦
          (C_M * C2 / (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)) * ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹)
        (fun x ↦ ?_) (fun x ↦ Eventually.of_forall fun ξ ↦ ?_) hint_k
        (Eventually.of_forall fun ξ ↦ ?_)
      · have hchar :
            Continuous (fun ξ : Euclid3 ↦ (Real.fourierChar (inner ℝ x ξ) : ℂ)) := by
          fun_prop
        have hFcont : Continuous (fun ξ : Euclid3 ↦ torusSpaceFourier T G k ξ) :=
          (𝓕 (φ k) : 𝓢(Euclid3, ℂ)).continuous.congr
            fun ξ ↦ (torusSpaceFourier_eq_fourier_timeMode T hg k ξ).symm
        exact (hchar.mul
          ((hM_cont.comp (continuous_spaceTimeToEuclid4.comp
            (continuous_const.prodMk continuous_id))).mul hFcont)).aestronglyMeasurable
      · simp only [norm_mul, Circle.norm_coe, one_mul]
        calc ‖m k ξ‖ * ‖torusSpaceFourier T G k ξ‖
            ≤ C_M * (C2 / ((1 + (2 * Real.pi * (k : ℝ) / T) ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 2)) :=
              mul_le_mul (hm_bdd k ξ) (hdecay k ξ) (norm_nonneg _) hM_unfold.1
          _ = (C_M * C2 / (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)) *
                ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹ := by
              rw [div_eq_mul_inv, mul_inv]; ring
      · have hchar :
            Continuous (fun x : Euclid3 ↦ (Real.fourierChar (inner ℝ x ξ) : ℂ)) := by
          fun_prop
        exact hchar.mul continuous_const
    exact hcont_x.comp continuous_snd
  let Ibra : ℝ := ∫ ξ : Euclid3, ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹
  have hIbra_nn : 0 ≤ Ibra := integral_nonneg fun _ ↦ by positivity
  have ha_bound (k : ℤ) (p : AddCircle T × Euclid3) :
      ‖a k p‖ ≤ (C_M * C2 * Ibra) * (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)⁻¹ := by
    dsimp only [a]
    rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    calc ‖∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
            (m k ξ * torusSpaceFourier T G k ξ)‖
        ≤ ∫ ξ : Euclid3, ‖(Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
            (m k ξ * torusSpaceFourier T G k ξ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : Euclid3,
            (C_M * C2 / (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)) *
              ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hbra_int.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          simp only [norm_mul, Circle.norm_coe, one_mul]
          calc ‖m k ξ‖ * ‖torusSpaceFourier T G k ξ‖
              ≤ C_M * (C2 / ((1 + (2 * Real.pi * (k : ℝ) / T) ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 2)) :=
                mul_le_mul (hm_bdd k ξ) (hdecay k ξ) (norm_nonneg _) hM_unfold.1
            _ = (C_M * C2 / (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)) *
                  ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹ := by
                rw [div_eq_mul_inv, mul_inv]; ring
      _ = (C_M * C2 * Ibra) * (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2)⁻¹ := by
          rw [integral_const_mul]; dsimp only [Ibra]; ring
  have hTG_cont : Continuous (torusSpaceMultiplierOp T m G) := by
    have heq : torusSpaceMultiplierOp T m G = fun p ↦ ∑' k : ℤ, a k p := rfl
    rw [heq]
    exact continuous_tsum ha_cont (hsum_freq.mul_left (C_M * C2 * Ibra)) ha_bound
  have hTG_N_eq (N : ℕ) (p : AddCircle T × Euclid3) :
      torusSpaceMultiplierOp T m (G_N N) p =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k p := by
    dsimp only [G_N]
    rw [torusSpaceMultiplierOp_torusTrigPoly]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [G, φ]
    congr 2
    exact (torusSpaceFourier_eq_fourier_timeMode T hg k ξ).symm
  have hTG_N_tendsto (p : AddCircle T × Euclid3) :
      Tendsto (fun N : ℕ ↦ torusSpaceMultiplierOp T m (G_N N) p) atTop
        (𝓝 (torusSpaceMultiplierOp T m G p)) := by
    have hsum_p : Summable (fun k : ℤ ↦ a k p) :=
      Summable.of_norm_bounded (hsum_freq.mul_left (C_M * C2 * Ibra)) (fun k ↦ ha_bound k p)
    simp_rw [hTG_N_eq]
    exact tendsto_sum_Icc_tsum hsum_p
  -- Step 3: Fatou's lemma yields the sharp `eLpNorm` bound, hence both `MemLp` and `lpNorm ≤`.
  have heLp_le : eLpNorm (torusSpaceMultiplierOp T m G) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal C_M * eLpNorm G (ENNReal.ofReal q) μ := by
    have hpow_le : ∫⁻ p, ‖torusSpaceMultiplierOp T m G p‖ₑ ^ q ∂μ ≤
        (ENNReal.ofReal C_M * eLpNorm G (ENNReal.ofReal q) μ) ^ q := by
      have hliminf_pt (p : AddCircle T × Euclid3) :
          ‖torusSpaceMultiplierOp T m G p‖ₑ ^ q =
            liminf (fun N : ℕ ↦ ‖torusSpaceMultiplierOp T m (G_N N) p‖ₑ ^ q) atTop :=
        (((ENNReal.continuous_rpow_const.tendsto _).comp
          (continuous_eNorm.tendsto _ |>.comp (hTG_N_tendsto p))).liminf_eq).symm
      have hfatou : ∫⁻ p, ‖torusSpaceMultiplierOp T m G p‖ₑ ^ q ∂μ ≤
          liminf (fun N : ℕ ↦
            ∫⁻ p, ‖torusSpaceMultiplierOp T m (G_N N) p‖ₑ ^ q ∂μ) atTop := by
        simp_rw [hliminf_pt]
        exact lintegral_liminf_le fun N ↦
          (ENNReal.continuous_rpow_const.comp
            (continuous_torusSpaceMultiplierOp_torusTrigPoly T hm_meas hm_bdd _ φ).eNorm
          ).measurable
      have hN_le (N : ℕ) : ∫⁻ p, ‖torusSpaceMultiplierOp T m (G_N N) p‖ₑ ^ q ∂μ ≤
          (ENNReal.ofReal C_M * eLpNorm (G_N N) (ENNReal.ofReal q) μ) ^ q := by
        have h1 := PaperLib.Analysis.eLpNorm_torusSpaceMultiplierOp_torusTrigPoly_le
          T hq hM_cont hM_mul (Finset.Icc (-(N : ℤ)) (N : ℤ)) φ
        have h2 := ENNReal.rpow_le_rpow h1 hq_pos.le
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
            (continuous_torusSpaceMultiplierOp_torusTrigPoly T hm_meas hm_bdd _ φ
              ).aestronglyMeasurable,
          ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h2
        exact h2
      have hrhs_tendsto : Tendsto (fun N : ℕ ↦
          (ENNReal.ofReal C_M * eLpNorm (G_N N) (ENNReal.ofReal q) μ) ^ q) atTop
          (𝓝 ((ENNReal.ofReal C_M * eLpNorm G (ENNReal.ofReal q) μ) ^ q)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp
          (ENNReal.Tendsto.const_mul hG_N_eLp_tendsto (Or.inr ENNReal.ofReal_ne_top))
      calc ∫⁻ p, ‖torusSpaceMultiplierOp T m G p‖ₑ ^ q ∂μ
          ≤ liminf (fun N : ℕ ↦
              ∫⁻ p, ‖torusSpaceMultiplierOp T m (G_N N) p‖ₑ ^ q ∂μ) atTop :=
            hfatou
        _ ≤ liminf (fun N : ℕ ↦
              (ENNReal.ofReal C_M * eLpNorm (G_N N) (ENNReal.ofReal q) μ) ^ q) atTop :=
            liminf_le_liminf (Eventually.of_forall hN_le)
        _ = (ENNReal.ofReal C_M * eLpNorm G (ENNReal.ofReal q) μ) ^ q :=
            hrhs_tendsto.liminf_eq
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hTG_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq_pos.le]
    calc (∫⁻ p, ‖torusSpaceMultiplierOp T m G p‖ₑ ^ q ∂μ) ^ (1 / q)
        ≤ ((ENNReal.ofReal C_M * eLpNorm G (ENNReal.ofReal q) μ) ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hpow_le (by positivity)
      _ = ENNReal.ofReal C_M * eLpNorm G (ENNReal.ofReal q) μ := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  have hrhs_lt_top : ENNReal.ofReal C_M * eLpNorm G (ENNReal.ofReal q) μ < (∞ : ℝ≥0∞) :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_mem.eLpNorm_lt_top
  refine ⟨heLp_le.trans_lt hrhs_lt_top, ?_⟩
  have htoReal := ENNReal.toReal_mono hrhs_lt_top.ne heLp_le
  simpa [toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_unfold.1] using htoReal

/-- Sharp (constant $1$) De Leeuw--Edwards--Gaudry transference for the unscaled discrete-continuous
symbol $(k, \xi) \mapsto M(k, \xi)$ on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$, obtained
by applying `isTorusSpaceLpMultiplier_of_isEuclideanLpMultiplier_div` to the time-dilated
Euclidean multiplier $\zeta \mapsto M(T\zeta_0, \zeta_1, \zeta_2, \zeta_3)$. -/
theorem isTorusSpaceLpMultiplier_of_isEuclideanLpMultiplier (T : ℝ) [hT : Fact (0 < T)]
    {q C_M : ℝ} (hq : 1 < q) {M : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hM_cont : Continuous M) (hM_mul : IsEuclideanLpMultiplier 4 q q C_M M) :
    IsTorusSpaceLpMultiplier T q C_M
      (fun k ξ ↦ M (spaceTimeToEuclid4 (k : ℝ) ξ)) := by
  let MT : EuclideanSpace ℝ (Fin 4) → ℂ :=
    fun ζ ↦ M (PaperLib.Analysis.Fourier.coordDilateEquiv (0 : Fin 4) hT.out.ne' ζ)
  have hMT_cont : Continuous MT :=
    hM_cont.comp (PaperLib.Analysis.Fourier.coordDilateEquiv (0 : Fin 4) hT.out.ne').continuous
  have hMT_mul : IsEuclideanLpMultiplier 4 q q C_M MT :=
    PaperLib.Analysis.Fourier.isEuclideanLpMultiplier_coordDilate_self
      (0 : Fin 4) hT.out.ne' (zero_lt_one.trans hq) hM_mul
  have hres := isTorusSpaceLpMultiplier_of_isEuclideanLpMultiplier_div T hq hMT_cont hMT_mul
  have heq : (fun (k : ℤ) (ξ : Euclid3) ↦ MT (spaceTimeToEuclid4 ((k : ℝ) / T) ξ)) =
      fun (k : ℤ) (ξ : Euclid3) ↦ M (spaceTimeToEuclid4 (k : ℝ) ξ) := by
    ext k ξ
    dsimp only [MT]
    congr 1
    ext i
    rw [PaperLib.Analysis.Fourier.coordDilateEquiv_apply]
    fin_cases i <;> simp [mul_div_cancel₀ _ hT.out.ne']
  rwa [heq] at hres

end SmoothPeriodicTestExtension

end TauCeti.PDE
