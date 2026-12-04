module

public import PaperLib.Analysis.InnerProductSpace.KernelMeanEmbedding.GaussianReal
public import PaperLib.Analysis.PositiveDefinite.CharacteristicKernel

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Translation-Invariant Kernels and Arbitrary-Subset RKHS Restrictions

Multivariate Bochner spectral-support $c_0$-universality for continuous positive-semidefinite
translation-invariant kernels on finite-dimensional real inner-product spaces, together with
arbitrary-subset and closed-subset restriction theory for `RKHS.RestrictSpace`:

1. **Bochner spectral-support $c_0$-universality:** Any continuous positive-semidefinite
   translation-invariant kernel $k(x, y) = \psi(x - y)$ on a finite-dimensional real inner-product
   space whose Bochner spectral measure has full support (in particular, whenever $\psi \in L^1$
   has strictly positive inverse Fourier transform $\mathrm{Re}(\mathcal{F}^{-1}\psi) > 0$) is
   $c_0$-universal (`IsC0UniversalKernel`).
2. **Equivalence of $c_0$-universality, $C_0$-universality, and $L^2(\rho)$-density:** General
   bridges from `IsC0UniversalKernel` and `PaperLib.RKHS.IsC0Kernel` to
   `PaperLib.RKHS.IsC0Universal`, universal $L^2(\rho)$-density,
   `PaperLib.RKHS.IsCharacteristic`, and infinite-dimensionality on infinite spaces.
3. **Restriction theory on arbitrary and closed subsets (`RKHS.RestrictSpace`):** Preservation of
   separability, continuity and strong measurability of the feature map, $L^2(\rho)$-membership and
   density, characteristicness, infinite-dimensionality, and (for closed subsets) $C_0$-kernel and
   $C_0$-universality.

## References

* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004, https://doi.org/10.1007/978-1-4419-9096-9.
* C. A. Micchelli, *Interpolation of scattered data: Distance matrices and conditionally positive
  definite functions*, Constructive Approximation (1986), https://doi.org/10.1007/bf01893414.
* B. K. Sriperumbudur, K. Fukumizu, and G. R. G. Lanckriet, *Universality, Characteristic Kernels
  and RKHS Embedding of Measures*, Journal of Machine Learning Research (2011),
  https://doi.org/10.5555/1953048.2021077.
-/

public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Submodule
  TopologicalSpace
open scoped ComplexOrder ENNReal FourierTransform InnerProductSpace NNReal Topology ZeroAtInfty

/-! ### Part 1: Bochner spectral-support $c_0$-universality -/

namespace PaperLib.MeasureTheory.SignedMeasure

open _root_.MeasureTheory _root_.MeasureTheory.SignedMeasure

private lemma posSemidef_ofReal.{u_W} {W : Type u_W} [AddCommGroup W] {ψ : W → ℝ}
    (hpd : Matrix.PosSemidef fun x y : W ↦ ψ (x - y)) :
    Matrix.PosSemidef fun a b : W ↦ (ψ (a - b) : ℂ) := by
  have hsymm (a b : W) : ψ (a - b) = ψ (b - a) := by
    simpa only [star_trivial] using hpd.isHermitian.apply b a
  refine (TauCeti.posSemidef_iff_finite_sum.{0, u_W, 0} (R := ℂ)).mpr ⟨fun a b ↦ ?_, ?_⟩
  · simpa only [RCLike.star_def, Complex.conj_ofReal] using congrArg Complex.ofReal (hsymm a b)
  · intro ι _ v x
    have hreal (y : ι → ℝ) : 0 ≤ ∑ i, ∑ j, y i * ψ (v i - v j) * y j := by
      simpa only [dotProduct, Matrix.mulVec, Matrix.submatrix, Matrix.of_apply, Pi.star_apply,
        star_trivial, Finset.mul_sum, mul_assoc] using
        (hpd.submatrix v).dotProduct_mulVec_nonneg y
    have hre (i j : ι) : (star (x i) * (ψ (v i - v j) : ℂ) * x j).re =
        (x i).re * ψ (v i - v j) * (x j).re + (x i).im * ψ (v i - v j) * (x j).im := by simp
    have him (i j : ι) : (star (x i) * (ψ (v i - v j) : ℂ) * x j).im =
        (x i).re * ψ (v i - v j) * (x j).im - (x i).im * ψ (v i - v j) * (x j).re := by
      simp; ring
    rw [Complex.nonneg_iff]
    refine ⟨by simp_rw [Complex.re_sum, hre, Finset.sum_add_distrib]
               exact add_nonneg (hreal fun i ↦ (x i).re) (hreal fun i ↦ (x i).im), ?_⟩
    simp_rw [Complex.im_sum, him, Finset.sum_sub_distrib, eq_comm (a := (0 : ℝ)), sub_eq_zero]
    rw [Finset.sum_comm (f := fun i j ↦ (x i).im * ψ (v i - v j) * (x j).re)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hsymm (v j) (v i)]; ring

private lemma signedMeasure_eq_zero_of_jordan {X : Type*} [MeasurableSpace X]
    {s : SignedMeasure X}
    (hj : s.toJordanDecomposition.posPart = s.toJordanDecomposition.negPart) : s = 0 := by
  rw [← s.toSignedMeasure_toJordanDecomposition]
  change s.toJordanDecomposition.posPart.toSignedMeasure -
    s.toJordanDecomposition.negPart.toSignedMeasure = 0
  rw [sub_eq_zero]; ext A hA; simp [Measure.toSignedMeasure_apply, hA, hj]

section TranslationInvariantBochner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] in
private lemma continuous_signedFourierTransform (s : SignedMeasure V) :
    Continuous (signedFourierTransform s) := by
  let j := s.toJordanDecomposition
  rw [show signedFourierTransform s = fun q ↦ (∫ x, TauCeti.fourierAtom q x ∂j.posPart) -
      ∫ x, TauCeti.fourierAtom q x ∂j.negPart from funext (signedFourierTransform_def s)]
  exact (TauCeti.continuous_fourierConventionCharFun (W := V) (ν := j.posPart)).sub
    (TauCeti.continuous_fourierConventionCharFun (W := V) (ν := j.negPart))

omit [FiniteDimensional ℝ V] in
private lemma integrable_norm_sq_signedFourierTransform (s : SignedMeasure V) (Λ : Measure V)
    [IsFiniteMeasure Λ] : Integrable (fun q : V ↦ ‖signedFourierTransform s q‖ ^ 2) Λ := by
  let j := s.toJordanDecomposition
  let B : ℝ := j.posPart.real Set.univ + j.negPart.real Set.univ
  refine Integrable.of_bound
    ((continuous_norm.comp (continuous_signedFourierTransform s)).pow 2).aestronglyMeasurable
    (B ^ 2) (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), signedFourierTransform_def]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans <|
    (add_le_add (norm_integral_le_integral_norm _)
      (norm_integral_le_integral_norm _)).trans_eq ?_) 2
  simp_rw [TauCeti.norm_fourierAtom]
  simp [B, j]

private lemma ext_of_signedFourierTransform_eq_zero {s : SignedMeasure V}
    (hft : ∀ q : V, signedFourierTransform s q = 0) : s = 0 :=
  signedMeasure_eq_zero_of_jordan <| TauCeti.Measure.ext_of_forall_integral_fourierAtom_eq
    fun q ↦ sub_eq_zero.mp (by simpa only [signedFourierTransform_def] using hft q)

/-- **Full spectral-support criterion for $c_0$-universality.** -/
theorem isC0UniversalKernel_translationInvariant_of_support_eq_univ {ψ : V → ℝ}
    (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hsupp : (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).support = Set.univ) :
    IsC0UniversalKernel (fun x y ↦ ψ (x - y)) := by
  rw [isC0UniversalKernel_def]; intro s hsne
  set Λ := TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)
  refine lt_of_le_of_ne (by
    rw [kernelQuadForm_translationInvariant_eq hcont hpd s]
    exact integral_nonneg fun _ ↦ sq_nonneg _) fun heq ↦
    hsne (ext_of_signedFourierTransform_eq_zero fun q ↦ by_contra fun hne ↦ ?_)
  have hae : (fun q ↦ ‖signedFourierTransform s q‖ ^ 2) =ᵐ[Λ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_norm_sq_signedFourierTransform s Λ)).mp
      (by rw [← kernelQuadForm_translationInvariant_eq hcont hpd s, ← heq])
  have hu_pos : 0 < Λ {q' : V | signedFourierTransform s q' ≠ 0} :=
    (_root_.MeasureTheory.Measure.mem_support_iff_forall q).mp (hsupp ▸ Set.mem_univ q) _
      ((isOpen_ne_fun (continuous_signedFourierTransform s) continuous_const).mem_nhds hne)
  exact hu_pos.ne' (measure_mono_null (fun q' hq' ↦ by
    simpa only [Set.mem_ofPred_eq, Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] using hq')
    (ae_iff.mp hae))

/-- **$L^1$ Bochner spectral density formula.** -/
theorem bochnerMeasure_eq_withDensity_fourierInv {ψ : V → ℝ}
    (hcont : Continuous ψ) (hint : Integrable ψ)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y)) :
    TauCeti.bochnerMeasure (fun z : V ↦ (ψ z : ℂ)) =
      volume.withDensity fun ξ : V ↦ ENNReal.ofReal (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ).re := by
  have hcontC : Continuous fun z : V ↦ (ψ z : ℂ) := Complex.continuous_ofReal.comp hcont
  have hintC : Integrable fun z : V ↦ (ψ z : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hint
  have hpdC : Matrix.PosSemidef fun a b : V ↦ (ψ (a - b) : ℂ) := posSemidef_ofReal hpd
  have : IsFiniteMeasure
      (volume.withDensity fun ξ : V ↦ ENNReal.ofReal (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ).re) :=
    isFiniteMeasure_withDensity_ofReal
      (TauCeti.integrable_fourierInv_of_posSemidef _ hpdC hintC hcontC).re.2
  exact (TauCeti.eq_bochnerMeasure _ fun v ↦
    (TauCeti.integral_fourierAtom_withDensity_re_fourierInv _ hpdC hintC hcontC v).symm).symm

/-- **Full spectral support from strictly positive inverse Fourier transform.** -/
theorem support_bochnerMeasure_eq_univ_of_pos_fourierInv {ψ : V → ℝ}
    (hcont : Continuous ψ) (hint : Integrable ψ)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hpos : ∀ ξ : V, 0 < (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ).re) :
    (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).support = Set.univ := by
  have hintC : Integrable fun z : V ↦ (ψ z : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hint
  rw [bochnerMeasure_eq_withDensity_fourierInv hcont hint hpd,
    _root_.MeasureTheory.Measure.support_withDensity_ofReal
      (show Continuous fun ξ : V ↦ (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ).re from
        Complex.continuous_re.comp hintC.continuous_fourierInv)
      (fun ξ ↦ (hpos ξ).le), tsupport,
    show Function.support (fun ξ : V ↦ (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ).re) = Set.univ from by
      ext ξ; simp [(hpos ξ).ne'], closure_univ]

/-- **Fourier-positivity criterion for $c_0$-universality.** -/
theorem isC0UniversalKernel_translationInvariant_of_pos_fourierInv {ψ : V → ℝ}
    (hcont : Continuous ψ) (hint : Integrable ψ)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hpos : ∀ ξ : V, 0 < (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ).re) :
    IsC0UniversalKernel (fun x y ↦ ψ (x - y)) :=
  isC0UniversalKernel_translationInvariant_of_support_eq_univ hcont hpd
    (support_bochnerMeasure_eq_univ_of_pos_fourierInv hcont hint hpd hpos)

end TranslationInvariantBochner

end PaperLib.MeasureTheory.SignedMeasure

/-! ### Part 2: General translation-invariant and restriction RKHS theory -/

namespace PaperLib.RKHS

open _root_.RKHS
open _root_.MeasureTheory.SignedMeasure
open PaperLib.MeasureTheory.SignedMeasure

section UniversalKernelToRKHS

private lemma isC0UniversalKernel_iff_isFIspdKernel {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} : IsC0UniversalKernel k ↔ IsFIspdKernel k Set.univ := by
  rw [isC0UniversalKernel_def, isFIspdKernel_def]
  exact ⟨fun h s _ hs ↦ h s hs, fun h s hs ↦ h s (Set.mem_univ _) hs⟩

private lemma toSignedMeasure_eq_iff_meas {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.toSignedMeasure = ν.toSignedMeasure ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  ext s hs
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp <| by
    simpa only [Measure.toSignedMeasure_apply, hs, ↓reduceIte, measureReal_def] using
      congrArg (· s) h

private lemma integrable_scalarFeatureMap_of_bdd {ℋ E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    {C : ℝ} (hbdd : ∀ x y : E, |scalarKernel ℋ x y| ≤ C)
    (μ : Measure E) [IsFiniteMeasure μ] : Integrable (scalarFeatureMap ℋ) μ :=
  Integrable.of_bound hsm.aestronglyMeasurable (Real.sqrt (max C 0)) (Eventually.of_forall fun x ↦
    by rw [norm_scalarFeatureMap]
       exact Real.sqrt_le_sqrt ((le_abs_self _).trans ((hbdd x x).trans (le_max_left _ _))))

private lemma rkhsMeanEmbed_toSignedMeasure_sub {ℋ E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    {C : ℝ} (hbdd : ∀ x y : E, |scalarKernel ℋ x y| ≤ C)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    rkhsMeanEmbed ℋ (μ.toSignedMeasure - ν.toSignedMeasure) =
      kernelMeanEmbedding ℋ μ - kernelMeanEmbedding ℋ ν := by
  set j := (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition
  have hmeas : j.posPart + ν = j.negPart + μ := toSignedMeasure_eq_iff_meas.mp <| by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      add_comm j.negPart.toSignedMeasure]
    exact sub_eq_sub_iff_add_eq_add.mp
      (μ.toSignedMeasure - ν.toSignedMeasure).toSignedMeasure_toJordanDecomposition
  have hint (α : Measure E) [IsFiniteMeasure α] := integrable_scalarFeatureMap_of_bdd hsm hbdd α
  have hsum : (∫ x, scalarFeatureMap ℋ x ∂j.posPart) + ∫ x, scalarFeatureMap ℋ x ∂ν =
      (∫ x, scalarFeatureMap ℋ x ∂μ) + ∫ x, scalarFeatureMap ℋ x ∂j.negPart := by
    rw [← integral_add_measure (hint _) (hint _), hmeas,
      integral_add_measure (hint _) (hint _), add_comm]
  rw [rkhsMeanEmbed_def, kernelMeanEmbedding_def, kernelMeanEmbedding_def]
  simp_rw [← scalarFeatureMap_def]; exact sub_eq_sub_iff_add_eq_add.mpr hsum

private lemma bdd_scalarKernel_of_isC0Kernel {ℋ E : Type*} [TopologicalSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hC0 : IsC0Kernel ℋ) : ∃ C : ℝ, ∀ x y : E, |scalarKernel ℋ x y| ≤ C := by
  obtain ⟨C, _, hC⟩ := exists_norm_scalarFeatureMap_le_of_isC0Kernel hC0
  refine ⟨C * C, fun x y ↦ ?_⟩
  rw [← inner_scalarFeatureMap_scalarFeatureMap (ℋ := ℋ)]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hC x) (hC y) (norm_nonneg _) ((norm_nonneg _).trans (hC x)))

private lemma pos_sub_neg_part_eq (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), sub_zero]
  · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_sub, neg_neg]

private lemma integrable_pos_part_smul {ℋ E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    {C : ℝ} (hbdd : ∀ x y : E, |scalarKernel ℋ x y| ≤ C)
    {ρ : Measure E} {w : E → ℝ} (hwm : Measurable w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w ρ) : Integrable (fun x ↦ w x • scalarFeatureMap ℋ x) ρ := by
  refine (hw_int.const_mul (Real.sqrt (max C 0))).mono'
    (hwm.aestronglyMeasurable.smul hsm.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw_nn x), norm_scalarFeatureMap, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ((le_abs_self _).trans ((hbdd x x).trans (le_max_left _ _)))) (hw_nn x)

private lemma stronglyMeasurable_kerFun_one {ℋ E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ)) :
    StronglyMeasurable fun x : E ↦ _root_.RKHS.kerFun ℋ x 1 :=
  (funext (scalarFeatureMap_def ℋ) :
    scalarFeatureMap ℋ = fun x ↦ _root_.RKHS.kerFun ℋ x 1) ▸ hsm

private lemma rkhsMeanEmbed_eq_zero_of_isC0U {ℋ E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    {C : ℝ} (hbdd : ∀ x y : E, |scalarKernel ℋ x y| ≤ C)
    (hU : IsC0UniversalKernel (scalarKernel ℋ)) {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hemb : rkhsMeanEmbed ℋ (μ.toSignedMeasure - ν.toSignedMeasure) = 0) : μ = ν :=
  toSignedMeasure_eq_iff_meas.mp <| sub_eq_zero.mp <|
    ((isFIspdKernel_iff_rkhsMeanEmbed_injective (fun x y ↦ (scalarKernel_def ℋ x y).symm)
      (stronglyMeasurable_kerFun_one hsm) hbdd Set.univ).mp
      (isC0UniversalKernel_iff_isFIspdKernel.mp hU)) _ (Set.mem_univ _) hemb

/-- **Universal $L^2(\rho)$-density from $c_0$-universality.** -/
theorem denseRange_toL2CLM_of_isC0UniversalKernel {ℋ E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    {C : ℝ} (hbdd : ∀ x y : E, |scalarKernel ℋ x y| ≤ C)
    (hU : IsC0UniversalKernel (scalarKernel ℋ))
    {ρ : Measure E} [IsFiniteMeasure ρ] (hφ : MemLp (scalarFeatureMap ℋ) 2 ρ) :
    DenseRange (toL2CLM hφ) := by
  rw [denseRange_toL2CLM_iff_injective_adjoint, injective_iff_map_eq_zero]; intro g hg
  let g₀ : E → ℝ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_m : Measurable g₀ := (Lp.aestronglyMeasurable g).measurable_mk
  have hg₀_ae : g =ᵐ[ρ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hg₀_int : Integrable g₀ ρ := ((Lp.memLp g).integrable one_le_two).congr hg₀_ae
  have hint_p {f : E → ℝ} (hf : Integrable f ρ) (hm : Measurable f) :
      Integrable (fun x ↦ max (f x) 0) ρ := hf.norm.mono'
    (hm.max measurable_const).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))
  have hwp_m : Measurable fun x ↦ max (g₀ x) 0 := hg₀_m.max measurable_const
  have hwm_m : Measurable fun x ↦ max (-g₀ x) 0 := hg₀_m.neg.max measurable_const
  let μp := ρ.withDensity fun x ↦ ENNReal.ofReal (max (g₀ x) 0)
  let μm := ρ.withDensity fun x ↦ ENNReal.ofReal (max (-g₀ x) 0)
  have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal (hint_p hg₀_int hg₀_m).2
  have : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal (hint_p hg₀_int.neg hg₀_m.neg).2
  have hμ_eq := rkhsMeanEmbed_eq_zero_of_isC0U hsm hbdd hU (μ := μp) (ν := μm) <| by
    rw [rkhsMeanEmbed_toSignedMeasure_sub hsm hbdd, kernelMeanEmbedding_def,
      kernelMeanEmbedding_def, integral_withDensity_eq_integral_toReal_smul hwp_m.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hwm_m.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (le_max_right _ _)]
    rw [← integral_sub
      (integrable_pos_part_smul hsm hbdd hwp_m (fun _ ↦ le_max_right _ _) (hint_p hg₀_int hg₀_m))
      (integrable_pos_part_smul hsm hbdd hwm_m (fun _ ↦ le_max_right _ _)
        (hint_p hg₀_int.neg hg₀_m.neg)),
      show (∫ x, (max (g₀ x) 0 • scalarFeatureMap ℋ x -
          max (-g₀ x) 0 • scalarFeatureMap ℋ x) ∂ρ) =
          ∫ x, g x • scalarFeatureMap ℋ x ∂ρ from
        integral_congr_ae (hg₀_ae.mono fun x hx ↦ by
          dsimp only; rw [← sub_smul, pos_sub_neg_part_eq, hx]),
      ← toL2CLM_adjoint_eq_integral hφ g, hg]
  have hae := (withDensity_eq_iff hwp_m.ennreal_ofReal.aemeasurable
    hwm_m.ennreal_ofReal.aemeasurable <| by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
      exact (measure_lt_top μp Set.univ).ne).mp hμ_eq
  rw [Lp.ext_iff]; filter_upwards [hg₀_ae, hae, Lp.coeFn_zero ℝ 2 ρ] with x hgx hwx hz
  have hwp_eq := (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hwx
  rw [hgx, hz, Pi.zero_apply, ← pos_sub_neg_part_eq (g₀ x), hwp_eq, sub_self]

/-- **Characteristicness from $c_0$-universality.** -/
theorem isCharacteristic_of_isC0UniversalKernel {ℋ E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    {C : ℝ} (hbdd : ∀ x y : E, |scalarKernel ℋ x y| ≤ C)
    (hU : IsC0UniversalKernel (scalarKernel ℋ)) : IsCharacteristic ℋ := by
  rw [isCharacteristic_iff]; intro μ ν _ _ _ _ hme
  exact rkhsMeanEmbed_eq_zero_of_isC0U hsm hbdd hU
    (by rw [rkhsMeanEmbed_toSignedMeasure_sub hsm hbdd, hme, sub_self])

/-- **$C_0(E)$-universality from $c_0$-universality of the scalar kernel.** -/
theorem isC0Universal_of_isC0Kernel_of_isC0UniversalKernel {ℋ E : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hC0 : IsC0Kernel ℋ) (hU : IsC0UniversalKernel (scalarKernel ℋ)) : IsC0Universal ℋ :=
  have := separableSpace_of_isC0Kernel hC0
  let ⟨_, hbdd⟩ := bdd_scalarKernel_of_isC0Kernel hC0
  (isC0Universal_iff_forall_prob_denseRange_toL2CLM hC0).mpr fun ρ _ ↦
    denseRange_toL2CLM_of_isC0UniversalKernel
      (stronglyMeasurable_scalarFeatureMap_of_isC0Kernel hC0)
      hbdd hU (memLp_two_scalarFeatureMap_of_isC0Kernel hC0 ρ)

/-- Converse on second-countable LCH Borel spaces: `PaperLib.RKHS.IsC0Universal ℋ` implies
`IsC0UniversalKernel (scalarKernel ℋ)`. -/
theorem isC0UniversalKernel_of_isC0Universal {ℋ E : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hU : IsC0Universal ℋ) : IsC0UniversalKernel (scalarKernel ℋ) := by
  have := separableSpace_of_isC0Kernel hU.isC0Kernel
  obtain ⟨_, hbdd⟩ := bdd_scalarKernel_of_isC0Kernel hU.isC0Kernel
  refine isC0UniversalKernel_iff_isFIspdKernel.mpr <|
    (isFIspdKernel_iff_rkhsMeanEmbed_injective (fun x y ↦ (scalarKernel_def ℋ x y).symm)
      (stronglyMeasurable_kerFun_one
        (stronglyMeasurable_scalarFeatureMap_of_isC0Kernel hU.isC0Kernel)) hbdd Set.univ).mpr ?_
  intro s _ hs_emb; let j := s.toJordanDecomposition
  have hint_c0 (μ : Measure E) [IsFiniteMeasure μ] (f : C₀(E, ℝ)) : Integrable f μ :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm f x)
  have hcont_int (μ : Measure E) [IsFiniteMeasure μ] :
      Continuous fun g : C₀(E, ℝ) ↦ ∫ x, g x ∂μ :=
    ((LinearMap.mkContinuous
      { toFun := fun g : C₀(E, ℝ) ↦ ∫ x, g x ∂μ
        map_add' := fun f g ↦ integral_add (hint_c0 μ f) (hint_c0 μ g)
        map_smul' := fun c f ↦ by rw [RingHom.id_apply]; exact integral_smul c f }
      (μ.real Set.univ) fun g ↦ by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm (μ.real Set.univ)] using
          norm_integral_le_of_norm_le_const
            (Eventually.of_forall fun x ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm g x) :
        C₀(E, ℝ) →L[ℝ] ℝ)).continuous
  refine signedMeasure_eq_zero_of_jordan
    (Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ sub_eq_zero.mp <|
      closure_minimal (by
        rintro _ ⟨f, rfl⟩
        change (∫ x, toC0CLM hU.isC0Kernel f x ∂j.posPart) -
          (∫ x, toC0CLM hU.isC0Kernel f x ∂j.negPart) = 0
        simp_rw [toC0CLM_apply, toC0Map_apply,
          ← inner_kernelMeanEmbedding (integrable_scalarFeatureMap_of_isC0Kernel hU.isC0Kernel _) f,
          ← inner_sub_right, kernelMeanEmbedding_def]
        simp_rw [scalarFeatureMap_def]; rw [← rkhsMeanEmbed_def, hs_emb, inner_zero_right])
      (isClosed_eq ((hcont_int j.posPart).sub (hcont_int j.negPart)) continuous_const)
      (hU.denseRange_toC0CLM (φ : C₀(E, ℝ))))

/-- **Translation-invariant $C_0$-kernel criterion.** -/
theorem isC0Kernel_of_translationInvariant {ℋ V : Type*}
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ V ℝ]
    {ψ : V → ℝ} (hker : ∀ x y : V, scalarKernel ℋ x y = ψ (x - y))
    (hcont : Continuous ψ) (hc0 : Tendsto ψ (cocompact V) (𝓝 0)) : IsC0Kernel ℋ := by
  refine isC0Kernel_of_bdd_diag_of_c0_sections (M := ψ 0)
    (fun x ↦ by rw [hker x x, sub_self]) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [show scalarKernel ℋ x = fun y ↦ ψ (x - y) from funext (hker x)]
    exact hcont.comp (continuous_const.sub continuous_id)
  · rw [show scalarKernel ℋ x = fun y ↦ ψ (x - y) from funext (hker x), Filter.tendsto_def]
    intro s hs; obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp (hc0 hs)
    exact mem_cocompact.mpr ⟨(x - ·) '' K, hK.image (continuous_const.sub continuous_id),
      fun y hy ↦ hKs fun hxy ↦ hy ⟨x - y, hxy, sub_sub_cancel x y⟩⟩

section TranslationInvariantUniv

variable {ℋ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ V ℝ]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma posSemidef_of_translationInvariant {ψ : V → ℝ}
    (hker : ∀ x y : V, scalarKernel ℋ x y = ψ (x - y)) :
    Matrix.PosSemidef fun x y : V ↦ ψ (x - y) := by
  rw [show (fun x y : V ↦ ψ (x - y)) = Matrix.of (scalarKernel ℋ) from
    funext₂ fun x y ↦ (hker x y).symm]
  exact posSemidef_scalarKernel

/-- Translation-invariant RKHS with full-support Bochner measure is $C_0$-universal. -/
theorem isC0Universal_of_translationInvariant_support_eq_univ {ψ : V → ℝ}
    (hker : ∀ x y : V, scalarKernel ℋ x y = ψ (x - y))
    (hcont : Continuous ψ) (hc0 : Tendsto ψ (cocompact V) (𝓝 0))
    (hsupp : (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).support = Set.univ) :
    IsC0Universal ℋ :=
  isC0Universal_of_isC0Kernel_of_isC0UniversalKernel
    (isC0Kernel_of_translationInvariant hker hcont hc0) (by
      rw [show scalarKernel ℋ = fun x y ↦ ψ (x - y) from funext₂ hker]
      exact isC0UniversalKernel_translationInvariant_of_support_eq_univ
        hcont (posSemidef_of_translationInvariant hker) hsupp)

/-- Universal $L^2(\rho)$-density for a translation-invariant RKHS with full Bochner support. -/
theorem denseRange_toL2CLM_of_translationInvariant_support_eq_univ {ψ : V → ℝ}
    (hker : ∀ x y : V, scalarKernel ℋ x y = ψ (x - y))
    (hcont : Continuous ψ) (hc0 : Tendsto ψ (cocompact V) (𝓝 0))
    (hsupp : (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).support = Set.univ)
    (ρ : Measure V) [IsFiniteMeasure ρ] :
    have : TopologicalSpace.SeparableSpace ℋ :=
      separableSpace_of_isC0Kernel (isC0Kernel_of_translationInvariant hker hcont hc0)
    DenseRange (toL2CLM (memLp_two_scalarFeatureMap_of_isC0Kernel
      (isC0Kernel_of_translationInvariant hker hcont hc0) ρ)) :=
  let _ := separableSpace_of_isC0Kernel (isC0Kernel_of_translationInvariant hker hcont hc0)
  (isC0Universal_of_translationInvariant_support_eq_univ hker hcont hc0 hsupp).denseRange_toL2CLM ρ

/-- Characteristicness for a translation-invariant RKHS with full Bochner support. -/
theorem isCharacteristic_of_translationInvariant_support_eq_univ {ψ : V → ℝ}
    (hker : ∀ x y : V, scalarKernel ℋ x y = ψ (x - y))
    (hcont : Continuous ψ) (hc0 : Tendsto ψ (cocompact V) (𝓝 0))
    (hsupp : (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).support = Set.univ) :
    IsCharacteristic ℋ :=
  (isC0Universal_of_translationInvariant_support_eq_univ hker hcont hc0 hsupp).isCharacteristic

/-- Translation-invariant RKHS with $\mathrm{Re}(\mathcal{F}^{-1}\psi) > 0$ is
$C_0$-universal. -/
theorem isC0Universal_of_translationInvariant_pos_fourierInv {ψ : V → ℝ}
    (hker : ∀ x y : V, scalarKernel ℋ x y = ψ (x - y))
    (hcont : Continuous ψ) (hint : Integrable ψ) (hc0 : Tendsto ψ (cocompact V) (𝓝 0))
    (hpos : ∀ ξ : V, 0 < (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ).re) : IsC0Universal ℋ :=
  isC0Universal_of_translationInvariant_support_eq_univ hker hcont hc0
    (support_bochnerMeasure_eq_univ_of_pos_fourierInv hcont hint
      (posSemidef_of_translationInvariant hker) hpos)

/-- Universal $L^2(\rho)$-density for a translation-invariant RKHS with
$\mathrm{Re}(\mathcal{F}^{-1}\psi) > 0$. -/
theorem denseRange_toL2CLM_of_translationInvariant_pos_fourierInv {ψ : V → ℝ}
    (hker : ∀ x y : V, scalarKernel ℋ x y = ψ (x - y))
    (hcont : Continuous ψ) (hint : Integrable ψ) (hc0 : Tendsto ψ (cocompact V) (𝓝 0))
    (hpos : ∀ ξ : V, 0 < (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ).re)
    (ρ : Measure V) [IsFiniteMeasure ρ] :
    have : TopologicalSpace.SeparableSpace ℋ :=
      separableSpace_of_isC0Kernel (isC0Kernel_of_translationInvariant hker hcont hc0)
    DenseRange (toL2CLM (memLp_two_scalarFeatureMap_of_isC0Kernel
      (isC0Kernel_of_translationInvariant hker hcont hc0) ρ)) :=
  denseRange_toL2CLM_of_translationInvariant_support_eq_univ hker hcont hc0
    (support_bochnerMeasure_eq_univ_of_pos_fourierInv hcont hint
      (posSemidef_of_translationInvariant hker) hpos) ρ

/-- Characteristicness for a translation-invariant RKHS with
$\mathrm{Re}(\mathcal{F}^{-1}\psi) > 0$. -/
theorem isCharacteristic_of_translationInvariant_pos_fourierInv {ψ : V → ℝ}
    (hker : ∀ x y : V, scalarKernel ℋ x y = ψ (x - y))
    (hcont : Continuous ψ) (hint : Integrable ψ) (hc0 : Tendsto ψ (cocompact V) (𝓝 0))
    (hpos : ∀ ξ : V, 0 < (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) ξ).re) : IsCharacteristic ℋ :=
  (isC0Universal_of_translationInvariant_pos_fourierInv hker hcont hint hc0 hpos).isCharacteristic

end TranslationInvariantUniv

/-- **Infinite-dimensionality of $C_0$-universal RKHSs.** -/
theorem not_finiteDimensional_of_isC0Universal {ℋ E : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E] [Infinite E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hU : IsC0Universal ℋ) : ¬ FiniteDimensional ℝ ℋ := by
  classical
  intro hfin
  let m := Module.finrank ℝ ℋ + 1
  let x : Fin m → E := fun i ↦ Infinite.natEmbedding E i
  have hx_inj : Function.Injective x := (Infinite.natEmbedding E).injective.comp Fin.val_injective
  let ev : C₀(E, ℝ) →L[ℝ] (Fin m → ℝ) := LinearMap.mkContinuous
    { toFun := fun g i ↦ g (x i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun g ↦ (one_mul ‖g‖).symm ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg g)).mpr
      fun i ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm g (x i)
  let Φ : ℋ →ₗ[ℝ] (Fin m → ℝ) := (ev.comp (toC0CLM hU.isC0Kernel)).toLinearMap
  have hsingle (i : Fin m) : Pi.single i (1 : ℝ) ∈ LinearMap.range Φ := by
    let S : Finset E := (Finset.univ.erase i).image x
    have hdisj : Disjoint ({x i} : Set E) (S : Set E) := Set.disjoint_singleton_left.mpr fun h ↦
      let ⟨j, hj, hji⟩ := Finset.mem_image.mp h; (Finset.mem_erase.mp hj).1 (hx_inj hji)
    obtain ⟨χ, hχ1, hχ0, hχ_supp, _⟩ := exists_continuous_one_zero_of_isCompact
      isCompact_singleton S.finite_toSet.isClosed hdisj
    have hevG : ev ⟨χ, hχ_supp.is_zero_at_infty⟩ = Pi.single i (1 : ℝ) := by
      ext j; change χ (x j) = (Pi.single i (1 : ℝ) : Fin m → ℝ) j
      by_cases hij : j = i
      · subst hij; simp [hχ1 (Set.mem_singleton _)]
      · simpa [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hij] using hχ0 (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem x (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)))
    rw [← hevG]
    exact (Submodule.isClosed_of_finiteDimensional (LinearMap.range Φ)).closure_subset_iff.mpr
      (by rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨f, rfl⟩)
      (mem_closure_image ev.continuous.continuousAt
        (hU.denseRange_toC0CLM ⟨χ, hχ_supp.is_zero_at_infty⟩))
  have htop : LinearMap.range Φ = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [← Finset.univ_sum_single v]
    exact Submodule.sum_mem _ fun i _ ↦
      (show Pi.single i (v i) = v i • Pi.single i (1 : ℝ) by
        ext j; by_cases h : j = i <;> simp [h]) ▸
        Submodule.smul_mem _ (v i) (hsingle i)
  have hle := Φ.finrank_range_le; rw [htop, finrank_top, Module.finrank_fin_fun] at hle; omega

/-- **Infinite-dimensionality from $c_0$-universality of the kernel.** -/
theorem not_finiteDimensional_of_isC0UniversalKernel {ℋ E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Infinite E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    {C : ℝ} (hbdd : ∀ x y : E, |scalarKernel ℋ x y| ≤ C)
    (hU : IsC0UniversalKernel (scalarKernel ℋ)) : ¬ FiniteDimensional ℝ ℋ := by
  classical
  intro hfin
  let m := Module.finrank ℝ ℋ + 1
  let x : Fin m → E := fun i ↦ Infinite.natEmbedding E i
  have hx_inj : Function.Injective x := (Infinite.natEmbedding E).injective.comp Fin.val_injective
  have hli : LinearIndependent ℝ (fun i : Fin m ↦ scalarFeatureMap ℋ (x i)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let μ (w : Fin m → ℝ) : Measure E :=
      Measure.sum fun i : Fin m ↦ ENNReal.ofReal (max (w i) 0) • Measure.dirac (x i)
    have hfin_μ (w : Fin m → ℝ) : IsFiniteMeasure (μ w) := ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩
    have hint_sum (w : Fin m → ℝ) : ∫ y, scalarFeatureMap ℋ y ∂(μ w) =
        ∑ i : Fin m, max (w i) 0 • scalarFeatureMap ℋ (x i) := by
      rw [integral_sum_measure (integrable_scalarFeatureMap_of_bdd hsm hbdd _), tsum_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (le_max_right _ _), integral_dirac]
    have hμ_eq := rkhsMeanEmbed_eq_zero_of_isC0U hsm hbdd hU (μ := μ c) (ν := μ (-c)) <| by
      rw [rkhsMeanEmbed_toSignedMeasure_sub hsm hbdd, kernelMeanEmbedding_def,
        kernelMeanEmbedding_def, hint_sum c, hint_sum (-c), ← Finset.sum_sub_distrib,
        show (∑ i : Fin m, (max (c i) 0 • scalarFeatureMap ℋ (x i) -
            max ((-c) i) 0 • scalarFeatureMap ℋ (x i))) =
            ∑ i : Fin m, c i • scalarFeatureMap ℋ (x i) from
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← sub_smul]; simp only [Pi.neg_apply, pos_sub_neg_part_eq],
        hc]
    intro i
    have hsum_eval (w : Fin m → ℝ) : μ w {x i} = ENNReal.ofReal (max (w i) 0) := by
      simp only [μ, Measure.sum_apply _ (MeasurableSet.singleton _), tsum_fintype, smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.indicator_singleton]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        have hne : x i ≠ x j := fun h ↦ hji (hx_inj h.symm); simp [hne])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
    have hreal := (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp
      (by simpa only [hsum_eval] using congrArg (fun ν : Measure E ↦ ν {x i}) hμ_eq)
    dsimp only [Pi.neg_apply] at hreal; linarith [pos_sub_neg_part_eq (c i)]
  have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega

end UniversalKernelToRKHS

section RestrictionTheory

variable {ℋ V : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [_root_.RKHS ℝ ℋ V ℝ]

/-- The scalar reproducing kernel of `RKHS.RestrictSpace ℋ E` restricts `scalarKernel ℋ` to
`E`. -/
@[simp]
theorem scalarKernel_restrictSpace (E : Set V) (x y : E) :
    scalarKernel (RestrictSpace ℋ E) x y = scalarKernel ℋ x.1 y.1 := by
  simp [scalarKernel_def, kernel_pullbackSpace]

omit [CompleteSpace ℋ] in
/-- **Separability of restriction RKHSs.** -/
theorem separableSpace_restrictSpace [TopologicalSpace.SeparableSpace ℋ] (E : Set V) :
    TopologicalSpace.SeparableSpace (RestrictSpace ℋ E) :=
  (Submodule.Quotient.mk_surjective
    (pullbackKer ℋ (Subtype.val : E → V))).denseRange.separableSpace
    (pullbackKer ℋ (Subtype.val : E → V)).mkQL.continuous

/-- Continuity of the canonical feature map is preserved under arbitrary subset restriction. -/
theorem continuous_scalarFeatureMap_restrictSpace [TopologicalSpace V]
    (hcont : Continuous (scalarFeatureMap ℋ)) (E : Set V) :
    Continuous (scalarFeatureMap (RestrictSpace ℋ E)) := by
  rw [continuous_scalarFeatureMap_iff_continuous_scalarKernel,
    show Function.uncurry (scalarKernel (RestrictSpace ℋ E)) =
      fun p : E × E ↦ Function.uncurry (scalarKernel ℋ) (p.1.1, p.2.1) from
      funext fun ⟨x, y⟩ ↦ scalarKernel_restrictSpace E x y]
  exact ((continuous_scalarFeatureMap_iff_continuous_scalarKernel (ℋ := ℋ)).mp hcont).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- Strong measurability of `scalarFeatureMap (RestrictSpace ℋ E)` from continuity. -/
theorem stronglyMeasurable_scalarFeatureMap_restrictSpace [TopologicalSpace V]
    [TopologicalSpace.SeparableSpace ℋ] (hcont : Continuous (scalarFeatureMap ℋ))
    (E : Set V) [MeasurableSpace E] [OpensMeasurableSpace E] :
    StronglyMeasurable (scalarFeatureMap (RestrictSpace ℋ E)) :=
  have := separableSpace_restrictSpace (ℋ := ℋ) E
  (continuous_scalarFeatureMap_restrictSpace hcont E).stronglyMeasurable

/-- Strong measurability of `scalarFeatureMap (RestrictSpace ℋ E)` from ambient strong
measurability. -/
theorem stronglyMeasurable_scalarFeatureMap_restrictSpace_of_stronglyMeasurable
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    (E : Set V) [MeasurableSpace E] [OpensMeasurableSpace E] :
    StronglyMeasurable (scalarFeatureMap (RestrictSpace ℋ E)) := by
  rw [show scalarFeatureMap (RestrictSpace ℋ E) =
      fun y : E ↦ (pullbackKer ℋ (Subtype.val : E → V)).mkQL (scalarFeatureMap ℋ y.1) from
    funext fun y ↦ by
      rw [scalarFeatureMap_def, scalarFeatureMap_def]
      exact kerFun_pullbackSpace_apply_eq_mk ℋ (Subtype.val : E → V) y 1]
  exact ((pullbackKer ℋ (Subtype.val : E → V)).mkQL.continuous.comp_stronglyMeasurable
    hsm).comp_measurable continuous_subtype_val.measurable

/-- Square-integrability of `scalarFeatureMap (RestrictSpace ℋ E)` under bounded diagonal. -/
theorem memLp_two_scalarFeatureMap_restrictSpace_of_bdd_diag {E : Set V} [MeasurableSpace E]
    (hsm : StronglyMeasurable (scalarFeatureMap (RestrictSpace ℋ E)))
    {C : ℝ} (hbdd : ∀ x : V, scalarKernel ℋ x x ≤ C) (ρ : Measure E) [IsFiniteMeasure ρ] :
    MemLp (scalarFeatureMap (RestrictSpace ℋ E)) 2 ρ :=
  MemLp.of_bound hsm.aestronglyMeasurable (Real.sqrt (max C 0)) (Eventually.of_forall fun x ↦ by
    rw [norm_scalarFeatureMap, scalarKernel_restrictSpace]
    exact Real.sqrt_le_sqrt ((hbdd x.1).trans (le_max_left _ _)))

/-- Bochner integrability of `scalarFeatureMap (RestrictSpace ℋ E)` under bounded diagonal. -/
theorem integrable_scalarFeatureMap_restrictSpace_of_bdd_diag {E : Set V} [MeasurableSpace E]
    (hsm : StronglyMeasurable (scalarFeatureMap (RestrictSpace ℋ E)))
    {C : ℝ} (hbdd : ∀ x : V, scalarKernel ℋ x x ≤ C) (ρ : Measure E) [IsFiniteMeasure ρ] :
    Integrable (scalarFeatureMap (RestrictSpace ℋ E)) ρ :=
  (memLp_two_scalarFeatureMap_restrictSpace_of_bdd_diag hsm hbdd ρ).integrable one_le_two

private lemma measure_ext_of_map_subtypeVal [TopologicalSpace V] [MeasurableSpace V]
    [BorelSpace V] {E : Set V} [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmap : μ.map Subtype.val = ν.map Subtype.val) : μ = ν := by
  refine _root_.MeasureTheory.ext_of_generate_finite {s : Set E | IsOpen s}
    ‹BorelSpace E›.measurable_eq isPiSystem_isOpen (fun s hs ↦ ?_) ?_
  · obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hs
    simpa only [Measure.map_apply continuous_subtype_val.measurable hU_open.measurableSet] using
      congrArg (fun m : Measure V ↦ m U) hmap
  · simpa only [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
      Set.preimage_univ] using congrArg (fun m : Measure V ↦ m Set.univ) hmap

/-- **Arbitrary-subset restriction preserves $c_0$-universality of the kernel.** -/
theorem isC0UniversalKernel_restrictSpace [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    {C : ℝ} (hbdd : ∀ x y : V, |scalarKernel ℋ x y| ≤ C)
    (hU : IsC0UniversalKernel (scalarKernel ℋ))
    (E : Set V) [MeasurableSpace E] [BorelSpace E] :
    IsC0UniversalKernel (scalarKernel (RestrictSpace ℋ E)) := by
  rw [isC0UniversalKernel_def]; intro s hsne
  let j := s.toJordanDecomposition
  let μp := j.posPart.map (Subtype.val : E → V); let μm := j.negPart.map (Subtype.val : E → V)
  have : IsFiniteMeasure μp := Measure.isFiniteMeasure_map j.posPart Subtype.val
  have : IsFiniteMeasure μm := Measure.isFiniteMeasure_map j.negPart Subtype.val
  let sV : SignedMeasure V := μp.toSignedMeasure - μm.toSignedMeasure
  have hsV_ne : sV ≠ 0 := fun hs0 ↦ hsne <| signedMeasure_eq_zero_of_jordan
    (measure_ext_of_map_subtypeVal (toSignedMeasure_eq_iff_meas.mp (sub_eq_zero.mp hs0)))
  have hmeas_k := measurable_uncurry_scalarKernel_of_stronglyMeasurable hsm
  have hm_prod : Measurable (Prod.map (Subtype.val : E → V) (Subtype.val : E → V)) :=
    continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable
  have hquad_term (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      (∫ x, ∫ y, scalarKernel ℋ x y ∂(β.map Subtype.val) ∂(α.map Subtype.val)) =
        ∫ x, ∫ y, scalarKernel (RestrictSpace ℋ E) x y ∂β ∂α := by
    have hint_V : Integrable (Function.uncurry (scalarKernel ℋ))
        ((α.map Subtype.val).prod (β.map Subtype.val)) :=
      Integrable.of_bound hmeas_k.aestronglyMeasurable C (Eventually.of_forall fun p ↦ hbdd p.1 p.2)
    have hcomp : Function.uncurry (scalarKernel (RestrictSpace ℋ E)) =
        Function.uncurry (scalarKernel ℋ) ∘ Prod.map Subtype.val Subtype.val :=
      funext fun p ↦ scalarKernel_restrictSpace E p.1 p.2
    have hint_E : Integrable (Function.uncurry (scalarKernel (RestrictSpace ℋ E))) (α.prod β) :=
      Integrable.of_bound (hcomp ▸ (hmeas_k.comp hm_prod).aestronglyMeasurable) C
        (Eventually.of_forall fun p ↦ by
          dsimp only [Function.uncurry]; rw [scalarKernel_restrictSpace]; exact hbdd p.1.1 p.2.1)
    have hV : (∫ x, ∫ y, scalarKernel ℋ x y ∂(β.map Subtype.val) ∂(α.map Subtype.val)) =
        ∫ p, Function.uncurry (scalarKernel ℋ) p
          ∂((α.map Subtype.val).prod (β.map Subtype.val)) := (integral_prod _ hint_V).symm
    have hE : (∫ x, ∫ y, scalarKernel (RestrictSpace ℋ E) x y ∂β ∂α) =
        ∫ p, Function.uncurry (scalarKernel (RestrictSpace ℋ E)) p ∂(α.prod β) :=
      (integral_prod _ hint_E).symm
    rw [hV, hE, Measure.map_prod_map α β continuous_subtype_val.measurable
      continuous_subtype_val.measurable, integral_map hm_prod.aemeasurable
      hmeas_k.aestronglyMeasurable]
    exact integral_congr_ae
      (Eventually.of_forall fun p ↦ (scalarKernel_restrictSpace E p.1 p.2).symm)
  rw [show kernelQuadForm (scalarKernel (RestrictSpace ℋ E)) s =
      kernelQuadForm (scalarKernel ℋ) sV from by
    rw [kernelQuadForm_toSignedMeasure_sub hmeas_k hbdd μp μm, kernelQuadForm_def]
    dsimp only; rw [hquad_term, hquad_term, hquad_term, hquad_term]]
  exact ((isC0UniversalKernel_def (scalarKernel ℋ)).mp hU) sV hsV_ne

/-- **Universal $L^2(\rho)$-density on arbitrary subsets.** -/
theorem denseRange_toL2CLM_restrictSpace [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    {C : ℝ} (hbdd : ∀ x y : V, |scalarKernel ℋ x y| ≤ C)
    (hU : IsC0UniversalKernel (scalarKernel ℋ))
    (E : Set V) [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [IsFiniteMeasure ρ]
    (hφ : MemLp (scalarFeatureMap (RestrictSpace ℋ E)) 2 ρ) : DenseRange (toL2CLM hφ) :=
  denseRange_toL2CLM_of_isC0UniversalKernel
    (stronglyMeasurable_scalarFeatureMap_restrictSpace_of_stronglyMeasurable hsm E)
    (fun x y ↦ by rw [scalarKernel_restrictSpace]; exact hbdd x.1 y.1)
    (isC0UniversalKernel_restrictSpace hsm hbdd hU E) hφ

/-- **Universal $L^2(\rho)$-density on arbitrary subsets from $C_0$-universality.** -/
theorem denseRange_toL2CLM_restrictSpace_of_isC0Universal [TopologicalSpace V]
    [LocallyCompactSpace V] [T2Space V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] (hU : IsC0Universal ℋ)
    (E : Set V) [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [IsFiniteMeasure ρ]
    (hφ : MemLp (scalarFeatureMap (RestrictSpace ℋ E)) 2 ρ) : DenseRange (toL2CLM hφ) :=
  have := separableSpace_of_isC0Kernel hU.isC0Kernel
  let ⟨_, hbdd⟩ := bdd_scalarKernel_of_isC0Kernel hU.isC0Kernel
  denseRange_toL2CLM_restrictSpace
    (stronglyMeasurable_scalarFeatureMap_of_isC0Kernel hU.isC0Kernel)
    hbdd (isC0UniversalKernel_of_isC0Universal hU) E hφ

private noncomputable def restrictSpaceLiftCLM (E : Set V) : RestrictSpace ℋ E →L[ℝ] ℋ :=
  (pullbackKer ℋ (Subtype.val : E → V))ᗮ.subtypeL.comp
    (pullbackKer ℋ
      (Subtype.val : E → V)).quotientEquivOrthogonal.toLinearIsometry.toContinuousLinearMap

private lemma restrictSpaceLiftCLM_scalarFeatureMap (E : Set V) (y : E) :
    restrictSpaceLiftCLM (ℋ := ℋ) (V := V) E (scalarFeatureMap (RestrictSpace ℋ E) y) =
      scalarFeatureMap ℋ y.1 := by
  have hmem : scalarFeatureMap ℋ y.1 ∈ (pullbackKer ℋ (Subtype.val : E → V))ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun g hg ↦ by
      rw [inner_scalarFeatureMap_right]; exact mem_pullbackKer_iff.mp hg y
  have hmk : scalarFeatureMap (RestrictSpace ℋ E) y =
      Submodule.Quotient.mk (scalarFeatureMap ℋ y.1) := by
    rw [scalarFeatureMap_def, scalarFeatureMap_def]
    exact kerFun_pullbackSpace_apply_eq_mk ℋ (Subtype.val : E → V) y 1
  dsimp only [restrictSpaceLiftCLM, ContinuousLinearMap.comp_apply]; rw [hmk]
  exact congrArg Subtype.val
    ((pullbackKer ℋ (Subtype.val : E → V)).quotientEquivOrthogonal_mk _ hmem)

/-- **Characteristicness on arbitrary subsets.** -/
theorem isCharacteristic_restrictSpace [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    (hchar : IsCharacteristic ℋ) (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    (E : Set V) [MeasurableSpace E] [BorelSpace E] : IsCharacteristic (RestrictSpace ℋ E) := by
  rw [isCharacteristic_iff]; intro μ ν _ _ hμ hν hme
  let L := restrictSpaceLiftCLM (ℋ := ℋ) (V := V) E
  have hm : Measurable (Subtype.val : E → V) := continuous_subtype_val.measurable
  have hcomp : scalarFeatureMap ℋ ∘ (Subtype.val : E → V) =
      fun y ↦ L (scalarFeatureMap (RestrictSpace ℋ E) y) :=
    funext fun y ↦ (restrictSpaceLiftCLM_scalarFeatureMap (ℋ := ℋ) (V := V) E y).symm
  have hmap_int (π : Measure E) (hπ : Integrable (scalarFeatureMap (RestrictSpace ℋ E)) π) :
      Integrable (scalarFeatureMap ℋ) (π.map Subtype.val) :=
    (integrable_map_measure hsm.aestronglyMeasurable hm.aemeasurable).mpr <|
      hcomp ▸ L.integrable_comp hπ
  have hmap_emb (π : Measure E) (hπ : Integrable (scalarFeatureMap (RestrictSpace ℋ E)) π) :
      kernelMeanEmbedding ℋ (π.map Subtype.val) =
        L (kernelMeanEmbedding (RestrictSpace ℋ E) π) := by
    rw [kernelMeanEmbedding_def, integral_map hm.aemeasurable hsm.aestronglyMeasurable,
      kernelMeanEmbedding_def, ← L.integral_comp_comm hπ]
    exact integral_congr_ae (Eventually.of_forall fun y ↦
      (restrictSpaceLiftCLM_scalarFeatureMap (ℋ := ℋ) (V := V) E y).symm)
  exact measure_ext_of_map_subtypeVal <| (isCharacteristic_iff.mp hchar)
    ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr ‹_›)
    ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr ‹_›)
    (hmap_int μ hμ) (hmap_int ν hν) (by rw [hmap_emb μ hμ, hmap_emb ν hν, hme])

/-- **Closed-subset restriction preserves $C_0$-kernel membership.** -/
theorem isC0Kernel_restrictSpace [TopologicalSpace V] {E : Set V} (hE : IsClosed E)
    (hC0 : IsC0Kernel ℋ) : IsC0Kernel (RestrictSpace ℋ E) := by
  rw [isC0Kernel_iff]; intro F
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (pullbackKer ℋ (Subtype.val : E → V)) F
  rw [show (⇑(Submodule.Quotient.mk f : RestrictSpace ℋ E) : E → ℝ) = f ∘ Subtype.val from
    funext fun y ↦ pullbackSpace_mk_apply (Subtype.val : E → V) f y]
  exact ⟨(hC0.continuous f).comp continuous_subtype_val,
    (hC0.tendsto_cocompact f).comp hE.isClosedEmbedding_subtypeVal.tendsto_cocompact⟩

/-- **Closed-subset restriction preserves $C_0$-universality.** -/
theorem isC0Universal_restrictSpace [TopologicalSpace V] [LocallyCompactSpace V] [T2Space V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {E : Set V} [MeasurableSpace E] [BorelSpace E] (hE : IsClosed E) (hU : IsC0Universal ℋ) :
    IsC0Universal (RestrictSpace ℋ E) :=
  have := hE.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := separableSpace_of_isC0Kernel hU.isC0Kernel
  let ⟨_, hbdd⟩ := bdd_scalarKernel_of_isC0Kernel hU.isC0Kernel
  isC0Universal_of_isC0Kernel_of_isC0UniversalKernel (isC0Kernel_restrictSpace hE hU.isC0Kernel)
    (isC0UniversalKernel_restrictSpace
      (stronglyMeasurable_scalarFeatureMap_of_isC0Kernel hU.isC0Kernel) hbdd
      (isC0UniversalKernel_of_isC0Universal hU) E)

/-- **Infinite-dimensionality of restriction RKHSs on arbitrary infinite subsets.** -/
theorem not_finiteDimensional_restrictSpace [TopologicalSpace V] [T2Space V]
    [MeasurableSpace V] [BorelSpace V]
    (hsm : StronglyMeasurable (scalarFeatureMap ℋ))
    {C : ℝ} (hbdd : ∀ x y : V, |scalarKernel ℋ x y| ≤ C)
    (hU : IsC0UniversalKernel (scalarKernel ℋ))
    (E : Set V) [MeasurableSpace E] [BorelSpace E] [Infinite E] :
    ¬ FiniteDimensional ℝ (RestrictSpace ℋ E) :=
  not_finiteDimensional_of_isC0UniversalKernel
    (stronglyMeasurable_scalarFeatureMap_restrictSpace_of_stronglyMeasurable hsm E)
    (fun x y ↦ by rw [scalarKernel_restrictSpace]; exact hbdd x.1 y.1)
    (isC0UniversalKernel_restrictSpace hsm hbdd hU E)

/-- **Infinite-dimensionality of restriction RKHSs on arbitrary infinite subsets from
$C_0$-universality.** -/
theorem not_finiteDimensional_restrictSpace_of_isC0Universal [TopologicalSpace V]
    [LocallyCompactSpace V] [T2Space V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] (hU : IsC0Universal ℋ)
    (E : Set V) [MeasurableSpace E] [BorelSpace E] [Infinite E] :
    ¬ FiniteDimensional ℝ (RestrictSpace ℋ E) :=
  have := separableSpace_of_isC0Kernel hU.isC0Kernel
  let ⟨_, hbdd⟩ := bdd_scalarKernel_of_isC0Kernel hU.isC0Kernel
  not_finiteDimensional_restrictSpace
    (stronglyMeasurable_scalarFeatureMap_of_isC0Kernel hU.isC0Kernel) hbdd
    (isC0UniversalKernel_of_isC0Universal hU) E

end RestrictionTheory

end PaperLib.RKHS
