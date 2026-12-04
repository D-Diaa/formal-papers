module

public import PaperLib.Analysis.FractionalSobolev.Embedding

/-!
# Fractional Half-Laplacian and Gagliardo--Nirenberg Interpolation

For a finite-dimensional real inner product space `E` and `s ≥ 0`, this module constructs the
homogeneous fractional half-Laplacian `(-Δ)^{s/2} : RealFracSobolev E s →L[ℝ] Lp ℝ 2 volume` via
`𝓕⁻ ((2π‖ξ‖)^s • 𝓕 u)` and proves the fractional Gagliardo--Nirenberg interpolation inequality.

## Main declarations

* `PaperLib.RealFracSobolev.fourierLp_neg_ae`, `PaperLib.RealFracSobolev.weightedFourier_neg_ae`,
  `PaperLib.RealFracSobolev.im_fourierInv_weightedFourier_ae`:
  Hermitian symmetry and almost-everywhere reality of `𝓕⁻ u.weightedFourier`.
* `PaperLib.RealFracSobolev.fracLaplacianHalf`, `PaperLib.RealFracSobolev.fracLaplacianHalf_apply`,
  `PaperLib.RealFracSobolev.ofReal_compLp_fracLaplacianHalf`,
  `PaperLib.RealFracSobolev.fourier_fracLaplacianHalf`,
  `PaperLib.RealFracSobolev.norm_fracLaplacianHalf_eq`,
  `PaperLib.RealFracSobolev.norm_fracLaplacianHalf_sq`,
  `PaperLib.RealFracSobolev.norm_sq_eq_fracLaplacianHalf_add_toLp`,
  `PaperLib.RealFracSobolev.fracLaplacianHalf_eq_zero_imp_eq_zero`:
  operator `(-Δ)^{s/2}`, Fourier identities, norm equivalence, and injectivity (`s ≥ 0`).
* `PaperLib.RealFracSobolev.gagliardoTheta`, `PaperLib.RealFracSobolev.gagliardoTheta_def`,
  `PaperLib.RealFracSobolev.gagliardoTheta_two`,
  `PaperLib.RealFracSobolev.gagliardoTheta_mem_Icc_iff`:
  interpolation exponent `θ(σ, q) = (dim E / σ) * (1 / 2 - 1 / q)` and admissibility bounds.
* `PaperLib.RealFracSobolev.memLp_of_gagliardoTheta_mem_Icc`,
  `PaperLib.RealFracSobolev.exists_eLpNorm_le_fracLaplacianHalf_rpow`:
  fractional Gagliardo--Nirenberg inequality
  `‖u‖_{L^q} ≤ C ‖(-Δ)^{σ/2} u‖_{L²}^θ ‖u‖_{L²}^{1 - θ}`.
* `PaperLib.RealFracSobolev.exists_bump_witness_real_one_four`,
  `PaperLib.RealFracSobolev.gagliardoTheta_neg_of_lt_two`:
  smooth compactly supported witness on `ℝ` (`σ = 1`, `q = 4`) and sharpness below `q = 2`.
-/

public section

noncomputable section

namespace PaperLib.RealFracSobolev

open Filter MeasureTheory Metric Set
open TauCeti
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap

section FracLaplacianHalf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem negMeasPres :
    MeasurePreserving (LinearIsometryEquiv.neg ℝ (E := E))
      (volume : Measure E) (volume : Measure E) :=
  (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving

private def negLp (g : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  Lp.compMeasurePreserving (LinearIsometryEquiv.neg ℝ (E := E)) negMeasPres g

private def conjLp (g : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp g

private theorem coeFn_negLp (g : Lp ℂ 2 (volume : Measure E)) :
    (negLp g : E → ℂ) =ᵐ[volume] fun ξ ↦ g (-ξ) :=
  Lp.coeFn_compMeasurePreserving g negMeasPres

private theorem coeFn_conjLp (g : Lp ℂ 2 (volume : Measure E)) :
    (conjLp g : E → ℂ) =ᵐ[volume] fun ξ ↦ star (g ξ) := by
  filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp g] with ξ hξ
  simpa [conjLp, Complex.conjCLE_apply] using hξ

private theorem conjLp_conjLp (g : Lp ℂ 2 (volume : Measure E)) : conjLp (conjLp g) = g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (conjLp g), coeFn_conjLp g] with ξ h1 h2
  rw [h1, h2, star_star]

private theorem norm_ofReal_compLp (f : Lp ℝ 2 (volume : Measure E)) :
    ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx; simp [hx]

private theorem negLp_fourier_ofReal (v : Lp ℝ 2 (volume : Measure E)) :
    negLp (𝓕 (Complex.ofRealCLM.compLp v)) = conjLp (𝓕 (Complex.ofRealCLM.compLp v)) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hofReal : Continuous (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) :=
    (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).continuous
  refine congrFun (hdense.equalizer
    ((Lp.isometry_compMeasurePreserving (p := 2) negMeasPres).continuous.comp
      ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp hofReal))
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)).continuous.comp
      ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp hofReal))
    (funext fun φ ↦ ?_)) v
  change negLp (𝓕 (Complex.ofRealCLM.compLp (φ.toLp 2))) =
    conjLp (𝓕 (Complex.ofRealCLM.compLp (φ.toLp 2)))
  let φℂ : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  have hcomp : Complex.ofRealCLM.compLp (φ.toLp 2) = φℂ.toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (φ.toLp 2), φ.coeFn_toLp 2 volume,
      φℂ.coeFn_toLp 2 volume] with x h1 h2 h3; simp [φℂ, h1, h2, h3]
  rw [hcomp, SchwartzMap.toLp_fourier_eq]
  have hpt : ∀ ξ : E, (𝓕 φℂ) (-ξ) = star ((𝓕 φℂ) ξ) := fun ξ ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    have hint : Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • φℂ x) volume :=
      (Real.fourierIntegral_convergent_iff ξ).mpr φℂ.integrable
    change _ = (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ x : E, 𝐞 (-⟪x, ξ⟫_ℝ) • φℂ x)
    rw [← (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Circle.smul_def, smul_eq_mul,
      map_mul, ← Complex.star_def, Circle.star_addChar, inner_neg_right, neg_neg]
    have hreal : star (φℂ x) = φℂ x := by simp [φℂ]
    rw [hreal]
  refine Lp.ext ?_
  filter_upwards [coeFn_negLp ((𝓕 φℂ).toLp 2), coeFn_conjLp ((𝓕 φℂ).toLp 2),
    negMeasPres.quasiMeasurePreserving.ae_eq_comp ((𝓕 φℂ).coeFn_toLp 2 volume),
    (𝓕 φℂ).coeFn_toLp 2 volume] with ξ h1 h2 h3 h4
  have h3' : ((𝓕 φℂ).toLp 2) (-ξ) = (𝓕 φℂ) (-ξ) := h3
  rw [h1, h2, h3', h4, hpt]

private theorem conjLp_fourierInv (g : Lp ℂ 2 (volume : Measure E)) :
    conjLp (𝓕⁻ g) = 𝓕⁻ (conjLp (negLp g)) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hconj : Continuous (conjLp (E := E)) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)).continuous
  refine congrFun (hdense.equalizer (hconj.comp (Lp.fourierTransformₗᵢ E ℂ).symm.continuous)
    ((Lp.fourierTransformₗᵢ E ℂ).symm.continuous.comp
      (hconj.comp (Lp.isometry_compMeasurePreserving (p := 2) negMeasPres).continuous))
    (funext fun φ ↦ ?_)) g
  change conjLp (𝓕⁻ (φ.toLp 2)) = 𝓕⁻ (conjLp (negLp (φ.toLp 2)))
  let ψ : 𝓢(E, ℂ) :=
    (φ.compCLMOfContinuousLinearEquiv ℝ
      (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv).postcompCLM
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hψ_lp : conjLp (negLp (φ.toLp 2)) = ψ.toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_conjLp (negLp (φ.toLp 2)), coeFn_negLp (φ.toLp 2),
      negMeasPres.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume),
      ψ.coeFn_toLp 2 volume] with ξ h1 h2 h3 h4
    have h3' : (φ.toLp 2) (-ξ) = φ (-ξ) := h3
    rw [h1, h2, h3', h4]; simp [ψ]
  have hpt : ∀ x : E, star ((𝓕⁻ φ) x) = (𝓕⁻ ψ) x := fun x ↦ by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq]
    have hint : Integrable (fun ξ : E ↦ 𝐞 ⟪ξ, x⟫_ℝ • φ ξ) volume := by
      simpa only [inner_neg_right, neg_neg] using
        (Real.fourierIntegral_convergent_iff (-x)).mpr φ.integrable
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ ξ : E, 𝐞 ⟪ξ, x⟫_ℝ • φ ξ) = _
    rw [← (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint,
      ← negMeasPres.integral_comp (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hneg : (LinearIsometryEquiv.neg ℝ (E := E)) ξ = -ξ := rfl
    simp only [hneg, ψ, SchwartzMap.postcompCLM_apply, Function.comp_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, neg_neg, Complex.conjCLE_apply,
      Circle.smul_def, smul_eq_mul, map_mul, ← Complex.star_def, Circle.star_addChar,
      inner_neg_left]
  rw [hψ_lp, SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq]
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp ((𝓕⁻ φ).toLp 2), (𝓕⁻ φ).coeFn_toLp 2 volume,
    (𝓕⁻ ψ).coeFn_toLp 2 volume] with x h1 h2 h3; rw [h1, h2, h3, hpt]

/-- Hermitian symmetry of the `L²` Fourier transform of a real `H^s` function:
`u.fourierLp (-ξ) = star (u.fourierLp ξ)` almost everywhere. -/
theorem fourierLp_neg_ae {s : ℝ} (u : RealFracSobolev E s) :
    ∀ᵐ ξ ∂(volume : Measure E), u.fourierLp (-ξ) = star (u.fourierLp ξ) := by
  have heq : negLp u.fourierLp = conjLp u.fourierLp :=
    fourierLp_def u ▸ negLp_fourier_ofReal u.toLp
  filter_upwards [coeFn_negLp u.fourierLp, coeFn_conjLp u.fourierLp, Lp.ext_iff.mp heq]
    with ξ h1 h2 h3; rw [← h1, h3, h2]

/-- Hermitian symmetry of the weighted Fourier transform `u.weightedFourier`:
`u.weightedFourier (-ξ) = star (u.weightedFourier ξ)` almost everywhere. -/
theorem weightedFourier_neg_ae {s : ℝ} (u : RealFracSobolev E s) :
    ∀ᵐ ξ ∂(volume : Measure E), u.weightedFourier (-ξ) = star (u.weightedFourier ξ) := by
  by_cases hs : 0 ≤ s
  · filter_upwards [negMeasPres.quasiMeasurePreserving.ae_eq_comp (weightedFourier_ae hs u),
      weightedFourier_ae hs u, fourierLp_neg_ae u] with ξ h1 h2 h3
    have h1' : u.weightedFourier (-ξ) = ((2 * π * ‖-ξ‖) ^ s : ℝ) • u.fourierLp (-ξ) := h1
    rw [h1', h2, norm_neg, h3]
    simp only [Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal]
  · filter_upwards [negMeasPres.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_zero ℂ 2 (volume : Measure E)),
      Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h1 h2
    rw [weightedFourier_of_neg (lt_of_not_ge hs)]
    have h1' : (0 : Lp ℂ 2 (volume : Measure E)) (-ξ) = 0 := h1
    rw [h1', h2, Pi.zero_apply, star_zero]

/-- The inverse Fourier transform `𝓕⁻ u.weightedFourier` is real-valued almost everywhere. -/
theorem im_fourierInv_weightedFourier_ae {s : ℝ} (u : RealFracSobolev E s) :
    ∀ᵐ x ∂(volume : Measure E),
      ((𝓕⁻ u.weightedFourier : Lp ℂ 2 (volume : Measure E)) x).im = 0 := by
  have hsym : negLp u.weightedFourier = conjLp u.weightedFourier := by
    refine Lp.ext ?_
    filter_upwards [coeFn_negLp u.weightedFourier, coeFn_conjLp u.weightedFourier,
      weightedFourier_neg_ae u] with ξ h1 h2 h3; rw [h1, h2, h3]
  have hinv : conjLp (𝓕⁻ u.weightedFourier) = 𝓕⁻ u.weightedFourier := by
    rw [conjLp_fourierInv, hsym, conjLp_conjLp]
  filter_upwards [coeFn_conjLp (𝓕⁻ u.weightedFourier), Lp.ext_iff.mp hinv] with x h1 h2
  have him := congrArg Complex.im (by rw [← h1, h2] :
    star ((𝓕⁻ u.weightedFourier : Lp ℂ 2 (volume : Measure E)) x) = _)
  rw [Complex.star_def, Complex.conj_im] at him; linarith

private theorem weightedFourier_eq_toLp {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    (memLp_weightedFourier hs u).toLp _ = u.weightedFourier :=
  Lp.ext ((memLp_weightedFourier hs u).coeFn_toLp.trans (weightedFourier_ae hs u).symm)

/-- The homogeneous fractional half-Laplacian `(-Δ)^{s/2} : RealFracSobolev E s →L[ℝ] Lp ℝ 2`
for `s ≥ 0`, defined as the real part of `𝓕⁻ ((2π‖ξ‖)^s • 𝓕 u)`. -/
def fracLaplacianHalf {s : ℝ} (hs : 0 ≤ s) :
    RealFracSobolev E s →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (Complex.reCLM.compLpL 2 (volume : Measure E))
        (𝓕⁻ ((memLp_weightedFourier hs u).toLp _))
      map_add' := fun u v ↦ by
        rw [weightedFourier_eq_toLp hs, weightedFourier_eq_toLp hs, weightedFourier_eq_toLp hs,
          weightedFourier_add, FourierTransform.fourierInv_add, map_add]
      map_smul' := fun c u ↦ by
        rw [weightedFourier_eq_toLp hs, weightedFourier_eq_toLp hs, weightedFourier_smul,
          FourierTransform.fourierInv_smul, Complex.coe_smul, map_smul]; rfl }
    1
    (fun u ↦ by
      rw [one_mul]
      change ‖Complex.reCLM.compLp (𝓕⁻ ((memLp_weightedFourier hs u).toLp _))‖ ≤ ‖u‖
      rw [weightedFourier_eq_toLp hs]
      have hre : ‖Complex.reCLM.compLp (𝓕⁻ u.weightedFourier)‖ ≤ ‖𝓕⁻ u.weightedFourier‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
          (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
        filter_upwards [Complex.reCLM.coeFn_compLp (𝓕⁻ u.weightedFourier)] with x hx
        rw [hx, Complex.reCLM_apply]; exact Complex.abs_re_le_norm _
      exact hre.trans (((Lp.fourierTransformₗᵢ E ℂ).symm.norm_map u.weightedFourier).le.trans
        (norm_weightedFourier_le u)))

/-- Pointwise `L²` evaluation of `fracLaplacianHalf hs u`. -/
theorem fracLaplacianHalf_apply {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    fracLaplacianHalf hs u = Complex.reCLM.compLp (𝓕⁻ u.weightedFourier) := by
  change Complex.reCLM.compLp (𝓕⁻ ((memLp_weightedFourier hs u).toLp _)) = _
  rw [weightedFourier_eq_toLp hs]

/-- Embedding `fracLaplacianHalf hs u` into `Lp ℂ 2` recovers `𝓕⁻ u.weightedFourier`. -/
@[simp]
theorem ofReal_compLp_fracLaplacianHalf {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    Complex.ofRealCLM.compLp (fracLaplacianHalf hs u) = 𝓕⁻ u.weightedFourier := by
  rw [fracLaplacianHalf_apply]
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp (𝓕⁻ u.weightedFourier)),
    Complex.reCLM.coeFn_compLp (𝓕⁻ u.weightedFourier), im_fourierInv_weightedFourier_ae u]
    with x h1 h2 h3
  rw [h1, Complex.ofRealCLM_apply, h2, Complex.reCLM_apply]; exact Complex.ext rfl h3.symm

/-- Taking the `L²` Fourier transform of `(-Δ)^{s/2} u` yields `u.weightedFourier`. -/
theorem fourier_fracLaplacianHalf {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    𝓕 (Complex.ofRealCLM.compLp (fracLaplacianHalf hs u)) = u.weightedFourier := by
  rw [ofReal_compLp_fracLaplacianHalf, FourierTransform.fourier_fourierInv_eq]

/-- The `L²` norm of `(-Δ)^{s/2} u` equals `‖u.weightedFourier‖`. -/
theorem norm_fracLaplacianHalf_eq {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    ‖fracLaplacianHalf hs u‖ = ‖u.weightedFourier‖ := by
  rw [← norm_ofReal_compLp, ofReal_compLp_fracLaplacianHalf]
  exact (Lp.fourierTransformₗᵢ E ℂ).symm.norm_map u.weightedFourier

/-- The `L²` norm squared of `(-Δ)^{s/2} u` equals `u.fracSeminormSq`. -/
theorem norm_fracLaplacianHalf_sq {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    ‖fracLaplacianHalf hs u‖ ^ 2 = u.fracSeminormSq := by
  rw [norm_fracLaplacianHalf_eq hs u, fracSeminormSq_eq_norm_sq]

/-- Splitting of the `H^s` norm squared into `‖(-Δ)^{s/2} u‖² + ‖u‖_{L²}²`. -/
theorem norm_sq_eq_fracLaplacianHalf_add_toLp {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    ‖u‖ ^ 2 = ‖fracLaplacianHalf hs u‖ ^ 2 + ‖u.toLp‖ ^ 2 := by
  rw [norm_sq_eq, norm_fracLaplacianHalf_sq hs u]

/-- On a nontrivial space with `0 ≤ s`, `(-Δ)^{s/2}` is injective:
`fracLaplacianHalf hs u = 0 → u = 0`. -/
theorem fracLaplacianHalf_eq_zero_imp_eq_zero [Nontrivial E] {s : ℝ} (hs : 0 ≤ s)
    {u : RealFracSobolev E s} (hu : fracLaplacianHalf hs u = 0) :
    u = 0 := by
  have hwf : u.weightedFourier = 0 := by
    rw [← norm_eq_zero, ← norm_fracLaplacianHalf_eq hs u, hu, norm_zero]
  have hne_zero : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp [measure_singleton (0 : E)]
  have hfour_zero : u.fourierLp = 0 := by
    refine Lp.ext ?_
    filter_upwards [weightedFourier_ae hs u, Lp.coeFn_zero ℂ 2 (volume : Measure E),
      hne_zero] with ξ h1 h2 hξ
    rw [hwf, h2, Pi.zero_apply] at h1
    have hwt : (2 * π * ‖ξ‖) ^ s ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr hξ)) s).ne'
    have hsmul : ((2 * π * ‖ξ‖) ^ s : ℝ) • u.fourierLp ξ = 0 := h1.symm
    rw [Complex.real_smul, mul_eq_zero, Complex.ofReal_eq_zero] at hsmul
    rw [h2, Pi.zero_apply]; exact hsmul.resolve_left hwt
  exact toLp_injective ((by rw [← norm_eq_zero, ← norm_fourierLp u, hfour_zero, norm_zero] :
    u.toLp = 0).trans toLp_zero.symm)

end FracLaplacianHalf

/-! ### Fractional Gagliardo--Nirenberg Exponent -/

section GagliardoExponent

/-- The fractional Gagliardo--Nirenberg interpolation exponent
`θ(E, σ, q) = (dim E / σ) * (1 / 2 - 1 / q)`. -/
def gagliardoTheta (E : Type*) [AddCommGroup E] [Module ℝ E] (σ q : ℝ) : ℝ :=
  ((Module.finrank ℝ E : ℝ) / σ) * (1 / 2 - 1 / q)

/-- Definitional formula for `gagliardoTheta`. -/
theorem gagliardoTheta_def (E : Type*) [AddCommGroup E] [Module ℝ E] (σ q : ℝ) :
    gagliardoTheta E σ q = ((Module.finrank ℝ E : ℝ) / σ) * (1 / 2 - 1 / q) := by rfl

/-- At `q = 2`, the Gagliardo--Nirenberg exponent vanishes. -/
@[simp]
theorem gagliardoTheta_two (E : Type*) [AddCommGroup E] [Module ℝ E] (σ : ℝ) :
    gagliardoTheta E σ 2 = 0 := by simp [gagliardoTheta]

/-- Characterization of `gagliardoTheta E σ q = 0` for `σ ≠ 0` on a nontrivial finite-dimensional
space. -/
theorem gagliardoTheta_eq_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {σ q : ℝ} (hσ : σ ≠ 0) :
    gagliardoTheta E σ q = 0 ↔ q = 2 := by
  have hN : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ))
  rw [gagliardoTheta_def, mul_eq_zero, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact (h.elim hN.ne' hσ).elim
    · exact inv_injective (by linarith [one_div q, one_div (2 : ℝ)])
  · rintro rfl; right; norm_num

/-- Characterization of `gagliardoTheta E σ q = 1` for `0 < σ` and `0 < q` on a nontrivial
finite-dimensional space. -/
theorem gagliardoTheta_eq_one_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    gagliardoTheta E σ q = 1 ↔
      2 * σ < Module.finrank ℝ E ∧
        q = 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2 * σ) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  rw [gagliardoTheta_def]
  constructor
  · intro h1
    have hq_inv : 1 / q = (N - 2 * σ) / (2 * N) := by
      have hsub : 1 / 2 - 1 / q = σ / N := by
        calc 1 / 2 - 1 / q = (σ / N) * ((N / σ) * (1 / 2 - 1 / q)) := by field_simp [hN.ne', hσ.ne']
          _ = σ / N := by rw [h1, mul_one]
      field_simp [hN.ne'] at hsub ⊢; linarith
    have hnum_pos : 0 < N - 2 * σ :=
      (div_pos_iff_of_pos_right (by positivity)).mp (hq_inv ▸ one_div_pos.mpr hq)
    exact ⟨by linarith, by simpa [one_div, inv_div] using congrArg Inv.inv hq_inv⟩
  · rintro ⟨h2σ, hq_eq⟩
    have hne : N - 2 * σ ≠ 0 := (sub_pos.mpr h2σ).ne'
    rw [hq_eq]; field_simp [hN.ne', hσ.ne', hne]; ring

/-- Characterization of admissibility `gagliardoTheta E σ q ∈ Set.Icc 0 1` when `0 < σ` and
`0 < q` on a nontrivial finite-dimensional space. -/
theorem gagliardoTheta_mem_Icc_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    gagliardoTheta E σ q ∈ Set.Icc 0 1 ↔
      2 ≤ q ∧ (2 * σ < Module.finrank ℝ E →
        q ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2 * σ)) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hNσ : 0 < N / σ := div_pos hN hσ
  rw [Set.mem_Icc, gagliardoTheta_def]
  have hlow : 0 ≤ (N / σ) * (1 / 2 - 1 / q) ↔ 2 ≤ q := by
    rw [mul_nonneg_iff_of_pos_left hNσ, sub_nonneg, one_div, one_div, inv_le_inv₀ hq zero_lt_two]
  have hhigh : (N / σ) * (1 / 2 - 1 / q) ≤ 1 ↔ (2 * σ < N → q ≤ 2 * N / (N - 2 * σ)) := by
    have hstep1 : (N / σ) * (1 / 2 - 1 / q) ≤ 1 ↔ (N - 2 * σ) / (2 * N) ≤ 1 / q := by
      have heq : (N / σ) * (1 / 2 - 1 / q) ≤ 1 ↔ 1 / 2 - 1 / q ≤ σ / N := by
        rw [← one_div_div N σ]; exact (le_div_iff₀' hNσ).symm
      rw [heq, show (N - 2 * σ) / (2 * N) = 1 / 2 - σ / N by field_simp [hN.ne']]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hstep1]
    by_cases h2σ : 2 * σ < N
    · have hmul : (N - 2 * σ) / (2 * N) ≤ 1 / q ↔ q ≤ 2 * N / (N - 2 * σ) := by
        rw [le_div_iff₀ hq, div_mul_eq_mul_div, div_le_one (by positivity),
          le_div_iff₀' (sub_pos.mpr h2σ)]
      exact ⟨fun h _ ↦ hmul.mp h, fun h ↦ hmul.mpr (h h2σ)⟩
    · exact ⟨fun _ hlt ↦ absurd hlt h2σ, fun _ ↦ (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (not_lt.mp h2σ)) (by positivity)).trans (one_div_pos.mpr hq).le⟩
  exact and_congr hlow hhigh

/-- Normed-space version of `gagliardoTheta_mem_Icc_iff` expressed via `critExp E σ`. -/
theorem gagliardoTheta_mem_Icc_iff_critExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    gagliardoTheta E σ q ∈ Set.Icc 0 1 ↔
      2 ≤ q ∧ (2 * σ < Module.finrank ℝ E → q ≤ critExp E σ) :=
  (critExp_def E σ ▸ gagliardoTheta_mem_Icc_iff hσ hq)

end GagliardoExponent

/-! ### Fractional Gagliardo--Nirenberg Inequality -/

section GagliardoNirenberg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every `u : RealFracSobolev E σ` (`0 < σ`) lies in `L^q(E)` whenever `1 < q` and
`gagliardoTheta E σ q ∈ Set.Icc 0 1`. -/
theorem memLp_of_gagliardoTheta_mem_Icc [Nontrivial E] {σ q : ℝ} (hσ : 0 < σ) (hq : 1 < q)
    (hθ : gagliardoTheta E σ q ∈ Set.Icc 0 1) (u : RealFracSobolev E σ) :
    MemLp u.toLp (ENNReal.ofReal q) (volume : Measure E) := by
  obtain ⟨hq2, hq_crit⟩ := (gagliardoTheta_mem_Icc_iff hσ (zero_lt_one.trans hq)).mp hθ
  by_cases h2σ : 2 * σ < Module.finrank ℝ E
  · exact memLp_of_le_critExp hσ h2σ hq2 (by rw [critExp_def]; exact hq_crit h2σ) u
  · exact memLp_of_finrank_le (not_lt.mp h2σ) hq2 u

/-- **Fractional Gagliardo--Nirenberg inequality**: for `[Nontrivial E]`, `0 < σ`, `1 < q`, and
`gagliardoTheta E σ q ∈ Set.Icc 0 1`, there exists `C > 0` such that every `u : RealFracSobolev E σ`
lies in `L^q(E)` and satisfies
`‖u‖_{L^q} ≤ C * ‖(-Δ)^{σ/2} u‖_{L²}^θ * ‖u‖_{L²}^{1 - θ}`. -/
theorem exists_eLpNorm_le_fracLaplacianHalf_rpow [Nontrivial E] {σ q : ℝ} (hσ : 0 < σ)
    (hq : 1 < q) (hθ : gagliardoTheta E σ q ∈ Set.Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : RealFracSobolev E σ,
      MemLp u.toLp (ENNReal.ofReal q) (volume : Measure E) ∧
        (eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
          C * ‖fracLaplacianHalf hσ.le u‖ ^ gagliardoTheta E σ q *
            ‖u.toLp‖ ^ (1 - gagliardoTheta E σ q) := by
  set θ : ℝ := gagliardoTheta E σ q
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨hq2, hq_crit⟩ := (gagliardoTheta_mem_Icc_iff hσ hq0).mp hθ
  have hmem : ∀ u : RealFracSobolev E σ, MemLp u.toLp (ENNReal.ofReal q) (volume : Measure E) :=
    memLp_of_gagliardoTheta_mem_Icc hσ hq hθ
  by_cases hθ_zero : θ = 0
  · refine ⟨1, one_pos, fun u ↦ ⟨hmem u, ?_⟩⟩
    rw [(gagliardoTheta_eq_zero_iff hσ.ne').mp hθ_zero, hθ_zero, ENNReal.ofReal_ofNat,
      ← Lp.norm_def, Real.rpow_zero, sub_zero, Real.rpow_one, one_mul, one_mul]
  · by_cases hθ_one : θ = 1
    · obtain ⟨h2σ, hq_eq⟩ := (gagliardoTheta_eq_one_iff hσ hq0).mp hθ_one
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_critExp_le_fracSeminormSq (E := E) hσ h2σ
      refine ⟨Real.sqrt C₁, Real.sqrt_pos.mpr hC₁_pos, fun u ↦ ⟨hmem u, ?_⟩⟩
      have hsq : (eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ^ 2 ≤
          (Real.sqrt C₁ * ‖fracLaplacianHalf hσ.le u‖) ^ 2 := by
        rw [hq_eq, ← critExp_def, ← critExpENN_def, mul_pow, Real.sq_sqrt hC₁_pos.le,
          norm_fracLaplacianHalf_sq hσ.le u]; exact hC₁ u
      simpa only [hθ_one, Real.rpow_one, sub_self, Real.rpow_zero, mul_one] using
        le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    · obtain ⟨C₀, hC₀_pos, hC₀_enn⟩ :
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ v : RealFracSobolev E σ,
            eLpNorm v.toLp (ENNReal.ofReal q) (volume : Measure E) ≤
              ENNReal.ofReal C₀ * ENNReal.ofReal ‖v‖ := by
        by_cases h2σ : 2 * σ < Module.finrank ℝ E
        · exact exists_eLpNorm_le_mul_norm hσ h2σ hq2 (by rw [critExp_def]; exact hq_crit h2σ)
        · exact exists_eLpNorm_le_mul_norm_of_finrank_le (not_lt.mp h2σ) hq2
      have hC₀ : ∀ v : RealFracSobolev E σ,
          (eLpNorm v.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤ C₀ * ‖v‖ := fun v ↦ by
        have h := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hC₀_enn v)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀_pos.le,
          ENNReal.toReal_ofReal (norm_nonneg v)] at h
      refine ⟨C₀ * Real.sqrt 2, by positivity, fun u ↦ ⟨hmem u, ?_⟩⟩
      set A : ℝ := ‖fracLaplacianHalf hσ.le u‖
      set B : ℝ := ‖u.toLp‖
      by_cases hAB : A = 0 ∨ B = 0
      · have hu0 : u = 0 := hAB.elim
          (fun hA ↦ fracLaplacianHalf_eq_zero_imp_eq_zero hσ.le (norm_eq_zero.mp hA))
          (fun hB ↦ toLp_injective ((norm_eq_zero.mp hB).trans toLp_zero.symm))
        rw [hu0, toLp_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 (volume : Measure E)),
          eLpNorm_zero, ENNReal.toReal_zero]; positivity
      · push Not at hAB
        have hA_pos : 0 < A := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAB.1)
        have hB_pos : 0 < B := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAB.2)
        set N : ℝ := (Module.finrank ℝ E : ℝ)
        set r : ℝ := (B / A) ^ (1 / σ)
        have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
        set v : RealFracSobolev E σ := dilate hσ.le hr_pos u
        have hr2σ : r ^ (2 * σ) = B ^ 2 / A ^ 2 := by
          rw [← Real.rpow_mul (div_pos hB_pos hA_pos).le,
            show (1 / σ) * (2 * σ) = (2 : ℝ) by field_simp [hσ.ne'], Real.rpow_two, div_pow]
        have hv_sq : ‖v‖ ^ 2 = (Real.sqrt 2 * r ^ (-N / 2) * B) ^ 2 := by
          rw [norm_sq_eq_fracLaplacianHalf_add_toLp hσ.le v, norm_fracLaplacianHalf_sq hσ.le v,
            fracSeminormSq_dilate hσ.le hr_pos u, ← norm_fracLaplacianHalf_sq hσ.le u,
            norm_toLp_dilate_sq hσ.le hr_pos u]
          change r ^ (2 * σ - N) * A ^ 2 + r ^ (-N) * B ^ 2 = _
          have hterm1 : r ^ (2 * σ - N) * A ^ 2 = r ^ (-N) * B ^ 2 := by
            rw [show 2 * σ - N = -N + 2 * σ by ring, Real.rpow_add hr_pos, hr2σ]
            field_simp [hA_pos.ne']
          have hpow2 : (r ^ (-N / 2)) ^ 2 = r ^ (-N) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 1; push_cast; ring
          rw [hterm1, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hpow2]; ring
        have hv_norm : ‖v‖ = Real.sqrt 2 * r ^ (-N / 2) * B :=
          le_antisymm (le_of_sq_le_sq hv_sq.le (by positivity))
            (le_of_sq_le_sq hv_sq.symm.le (norm_nonneg _))
        have hv_Lq : (eLpNorm v.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal =
            r ^ (-N / q) * (eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal := by
          rw [eLpNorm_dilate hσ.le hr_pos (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top u,
            ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (Real.rpow_nonneg hr_pos.le _)]
        have h1 := mul_le_mul_of_nonneg_left
          (by rw [← hv_Lq, ← hv_norm]; exact hC₀ v : r ^ (-N / q) *
            (eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
            C₀ * (Real.sqrt 2 * r ^ (-N / 2) * B))
          (Real.rpow_pos_of_pos hr_pos (N / q)).le
        have hr_theta : r ^ (N / q - N / 2) = A ^ θ * B ^ (-θ) := by
          have hexp : N / q - N / 2 = -(σ * θ) := by
            dsimp only [θ]; rw [gagliardoTheta_def]
            change N / q - N / 2 = -(σ * ((N / σ) * (1 / 2 - 1 / q)))
            field_simp [hσ.ne', hq0.ne']; ring
          rw [hexp, ← Real.rpow_mul (div_pos hB_pos hA_pos).le,
            show (1 / σ) * -(σ * θ) = -θ by field_simp [hσ.ne'],
            Real.div_rpow hB_pos.le hA_pos.le, Real.rpow_neg hA_pos.le, div_inv_eq_mul, mul_comm]
        have hB_pow : B ^ (-θ) * B = B ^ (1 - θ) := by
          conv_lhs => rhs; rw [← Real.rpow_one B]
          rw [← Real.rpow_add hB_pos, neg_add_eq_sub]
        calc (eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal
            = r ^ (N / q) * (r ^ (-N / q) *
                (eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal) := by
              rw [← mul_assoc, ← Real.rpow_add hr_pos, neg_div, add_neg_cancel, Real.rpow_zero,
                one_mul]
          _ ≤ r ^ (N / q) * (C₀ * (Real.sqrt 2 * r ^ (-N / 2) * B)) := h1
          _ = (C₀ * Real.sqrt 2) * ((r ^ (N / q) * r ^ (-N / 2)) * B) := by ring
          _ = (C₀ * Real.sqrt 2) * (A ^ θ * (B ^ (-θ) * B)) := by
              rw [← Real.rpow_add hr_pos, neg_div, ← sub_eq_add_neg, hr_theta]; ring
          _ = C₀ * Real.sqrt 2 * A ^ θ * B ^ (1 - θ) := by rw [hB_pow]; ring

end GagliardoNirenberg

/-! ### Positive Witness and Sharpness Check -/

section Witnesses

/-- Positive witness on `ℝ` (`σ = 1`, `q = 4`): `gagliardoTheta ℝ 1 4 = 1 / 4 ∈ [0, 1]`, and a
smooth compactly supported bump function provides a nonzero element `u : RealFracSobolev ℝ 1` with
strictly positive `L⁴`, `(-Δ)^{1/2}`, and `L²` norms satisfying the Gagliardo--Nirenberg bound. -/
theorem exists_bump_witness_real_one_four :
    gagliardoTheta ℝ 1 4 = 1 / 4 ∧ gagliardoTheta ℝ 1 4 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ C : ℝ, 0 < C ∧ ∃ u : RealFracSobolev ℝ 1,
        u ≠ 0 ∧
        0 < ‖fracLaplacianHalf (E := ℝ) (s := 1) zero_le_one u‖ ∧
        0 < ‖u.toLp‖ ∧
        MemLp u.toLp (ENNReal.ofReal 4) (volume : Measure ℝ) ∧
        0 < (eLpNorm u.toLp (ENNReal.ofReal 4) (volume : Measure ℝ)).toReal ∧
        (eLpNorm u.toLp (ENNReal.ofReal 4) (volume : Measure ℝ)).toReal ≤
          C * ‖fracLaplacianHalf (E := ℝ) (s := 1) zero_le_one u‖ ^ gagliardoTheta ℝ 1 4 *
            ‖u.toLp‖ ^ (1 - gagliardoTheta ℝ 1 4) := by
  have hθ_val : gagliardoTheta ℝ 1 4 = 1 / 4 := by
    rw [gagliardoTheta_def, Module.finrank_self]; norm_num
  have hθ_mem : gagliardoTheta ℝ 1 4 ∈ Set.Icc (0 : ℝ) 1 := by rw [hθ_val]; norm_num
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_le_fracLaplacianHalf_rpow (E := ℝ) (σ := 1) (q := 4)
    zero_lt_one (by norm_num) hθ_mem
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  let u : RealFracSobolev ℝ 1 := ofCompactSupport b.contDiff b.hasCompactSupport
  have hu_ne : u ≠ 0 := by
    intro h0
    have hae0 : (b : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
      refine (ofCompactSupport_toLp_ae (s := 1) b.contDiff b.hasCompactSupport).symm.trans ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
      change u.toLp x = 0; rw [h0, toLp_zero]; exact hx
    have hsub : ball (0 : ℝ) 1 ⊆ {x : ℝ | b x ≠ 0} := fun x hx ↦ by
      change b x ≠ 0
      rw [b.one_of_mem_closedBall (ball_subset_closedBall hx)]; exact one_ne_zero
    exact (measure_ball_pos (volume : Measure ℝ) (0 : ℝ) zero_lt_one).ne'
      (measure_mono_null hsub (ae_iff.mp hae0))
  have hhalf_pos : 0 < ‖fracLaplacianHalf (E := ℝ) (s := 1) zero_le_one u‖ :=
    norm_pos_iff.mpr fun h0 ↦ hu_ne (fracLaplacianHalf_eq_zero_imp_eq_zero zero_le_one h0)
  have htoLp_pos : 0 < ‖u.toLp‖ :=
    norm_pos_iff.mpr fun h0 ↦ hu_ne (toLp_injective (h0.trans toLp_zero.symm))
  obtain ⟨hmem4, hineq4⟩ := hC u
  have hL4_pos : 0 < (eLpNorm u.toLp (ENNReal.ofReal 4) (volume : Measure ℝ)).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ hu_ne (toLp_injective ((Lp.ext ?_).trans toLp_zero.symm)))
      hmem4.eLpNorm_ne_top
    filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).mp h0,
      Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x h1 h2; rw [h1, h2]
  exact ⟨hθ_val, hθ_mem, C, hC_pos, u, hu_ne, hhalf_pos, htoLp_pos, hmem4, hL4_pos, hineq4⟩

/-- Sharpness check: when `0 < σ` and `0 < q < 2` (in particular for `1 < q < 2`), the
Gagliardo--Nirenberg exponent `gagliardoTheta E σ q` is strictly negative, so
`gagliardoTheta E σ q ∉ Set.Icc 0 1`. -/
theorem gagliardoTheta_neg_of_lt_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {σ q : ℝ} (hσ : 0 < σ) (hq0 : 0 < q) (hq2 : q < 2) :
    gagliardoTheta E σ q < 0 ∧ gagliardoTheta E σ q ∉ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hneg : gagliardoTheta E σ q < 0 := by
    rw [gagliardoTheta_def]
    exact mul_neg_of_pos_of_neg (div_pos hN hσ)
      (sub_neg.mpr (by rw [one_div, one_div]; exact inv_strictAnti₀ hq0 hq2))
  exact ⟨hneg, fun hmem ↦ (not_le_of_gt hneg) hmem.1⟩

end Witnesses

end PaperLib.RealFracSobolev
