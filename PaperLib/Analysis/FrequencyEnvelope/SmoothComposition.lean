module

public import PaperLib.Analysis.FrequencyEnvelope.SobolevComposition

import PaperLib.Analysis.FractionalSobolev.Gagliardo
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Smooth Real-Differentiable Composition on `H^{s}(ℝ)`

Building on `PaperLib.Analysis.FrequencyEnvelope.SobolevComposition` and the Fourier–Gagliardo
equivalence `TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fourier`, this module develops:

1. **Real-linear conjugation and real/imaginary part operators** `complexConjRCLM`, `realPartRCLM`,
   `imagPartRCLM` (`H^{s}(E) →L[ℝ] H^{s}(E)`) and the **1D derivative norm lifting lemmas**
   `exists_bessel_of_hasWeakLineDerivOn` and `exists_bessel_of_hasDerivAt` (`H^{s}(ℝ)` from `L²`
   and weak/classical `∂_x` in `H^{s - 1}(ℝ)`).
2. **Global smooth real-differentiable composition `compSmooth`** (`u ↦ F ∘ u`) on `H^{s}(ℝ)` for
   `s > 1/2` and any smooth (`ContDiff ℝ ∞`) map `F : ℂ → ℂ` with `F 0 = 0`, proved via:
   - Fourier–Gagliardo Lipschitz contraction in the base range `0 < s < 1`,
   - step-`1/4` strong induction on `s ≥ 1` using the weak chain rule
     `∂_x (F ∘ u) = ∂_1 F(u) (Re u)_x + ∂_2 F(u) (Im u)_x` and `mulOfAbsLtCLM`,
   - uniform `H^{s}(ℝ)` ball bounds `exists_norm_compSmooth_le`, compatibility with Sobolev
     inclusions `inclusion_compSmooth`, and preservation of real-valuedness
     `IsRealValued.compSmooth`.

Local Lipschitz estimates, tame higher-regularity bounds, chain rules, and the reciprocal/Cole–Hopf
inverse operators `invOneAddSubOne` and `twoLogNormOneAdd` are developed in the companion module
`PaperLib.Analysis.FrequencyEnvelope.ColeHopfInverse`.

## Main declarations

* `BesselPotentialSpace.complexConjRCLM`, `BesselPotentialSpace.realPartRCLM`,
  `BesselPotentialSpace.imagPartRCLM`: continuous `ℝ`-linear conjugation, real-part, and
  imaginary-part operators on `H^{s}(E)`.
* `BesselPotentialSpace.complexConjRCLM_eq_self_iff_isRealValued`,
  `BesselPotentialSpace.isClosed_isRealValued`: fixed-point characterization and closedness of
  `IsRealValued` in `H^{s}(E)`.
* `BesselPotentialSpace.exists_bessel_of_hasWeakLineDerivOn`,
  `BesselPotentialSpace.exists_bessel_of_hasDerivAt`: `H^{s}(ℝ)` norm lifting from `L²` and
  `∂_x ∈ H^{s - 1}(ℝ)`.
* `BesselPotentialSpace.compSmooth`: smooth real-differentiable composition `F ∘ u` on `H^{s}(ℝ)`
  (`s > 1/2`).
* `BesselPotentialSpace.toZeroAtInftyCLM_compSmooth`: pointwise evaluation `(F ∘ u)(x) = F(u(x))`.
* `BesselPotentialSpace.exists_norm_compSmooth_le`: uniform `H^{s}` bound on balls `‖u‖ ≤ M`.
* `BesselPotentialSpace.IsRealValued.compSmooth`: preservation of real-valuedness.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology ContinuousLinearMap Metric
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexInnerProductSpace ZeroAtInfty
  LineDeriv RealInnerProductSpace Real ContDiff

namespace BesselPotentialSpace

/-! ### 1. Complex Conjugation, Real/Imaginary Parts, and 1D Derivative Norm Lifting -/

section RealImagAndDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem ext_fourier_toLp_vol {s : ℝ} {u v : H^{s}(E)} (h : 𝓕 u.toLp = 𝓕 v.toLp) : u = v :=
  injective_toLp E ℂ s 2 ((Lp.fourierTransformₗᵢ E ℂ).injective h)

private theorem ae_comp_neg_vol {α : Type*} {f g : E → α} (h : f =ᵐ[volume] g) :
    ∀ᵐ ξ ∂(volume : Measure E), f (-ξ) = g (-ξ) :=
  (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp h

private theorem continuous_star_L2_vol :
    Continuous (star : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) :=
  (Isometry.of_dist_eq fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (star f) (star g), Lp.coeFn_star f, Lp.coeFn_star g,
      Lp.coeFn_sub f g] with x h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.sub_apply, Pi.sub_apply, h₂, h₃, Pi.star_apply, Pi.star_apply, ← star_sub,
      norm_star]).continuous

private theorem fourier_star_ae_eq_star_neg_vol (g : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (star g) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ star ((𝓕 g : Lp ℂ 2 (volume : Measure E)) (-ξ)) := by
  let negL2 := Lp.compMeasurePreservingₗᵢ (p := (2 : ℝ≥0∞)) (E := ℂ) ℂ
    (fun x : E ↦ -x) (Measure.measurePreserving_neg volume)
  have hneg : ∀ h : Lp ℂ 2 (volume : Measure E), (negL2 h : E → ℂ) =ᵐ[volume] fun ξ ↦ h (-ξ) :=
    fun h ↦ Lp.coeFn_compMeasurePreserving h (Measure.measurePreserving_neg volume)
  have heq : 𝓕 (star g) = star (negL2 (𝓕 g)) := by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) g
      (isClosed_eq ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp continuous_star_L2_vol)
        (continuous_star_L2_vol.comp
          (negL2.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)))
      fun ψ ↦ ?_
    have hstar_sch : star ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) ψ) =
        (ψ.postcompCLM Complex.conjCLE.toContinuousLinearMap).toLp 2 (volume : Measure E) :=
      Lp.ext <| by
        filter_upwards [Lp.coeFn_star (ψ.toLp 2 volume), ψ.coeFn_toLp 2 volume,
          (ψ.postcompCLM Complex.conjCLE.toContinuousLinearMap).coeFn_toLp 2 volume] with x h₁ h₂ h₃
        rw [SchwartzMap.toLpCLM_apply, h₁, Pi.star_apply, h₂, h₃]; rfl
    rw [hstar_sch, SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [(𝓕 (ψ.postcompCLM Complex.conjCLE.toContinuousLinearMap)).coeFn_toLp 2 volume,
      Lp.coeFn_star (negL2 ((𝓕 ψ).toLp 2 volume)), hneg ((𝓕 ψ).toLp 2 volume),
      ae_comp_neg_vol ((𝓕 ψ).coeFn_toLp 2 volume)] with ξ h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.star_apply, h₃, h₄, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_eq', Real.fourier_eq', Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.postcompCLM_apply, smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, inner_neg_right, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  rw [heq]
  filter_upwards [Lp.coeFn_star (negL2 (𝓕 g)), hneg (𝓕 g)] with ξ h₁ h₂
  rw [h₁, Pi.star_apply, h₂]

private def conjReflectL2 (g : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  star ((Lp.compMeasurePreservingₗᵢ (p := (2 : ℝ≥0∞)) (E := ℂ) ℂ
    (fun ξ : E ↦ -ξ) (Measure.measurePreserving_neg volume)) g)

private theorem coeFn_conjReflectL2 (g : Lp ℂ 2 (volume : Measure E)) :
    (conjReflectL2 g : E → ℂ) =ᵐ[volume] fun ξ ↦ star ((g : E → ℂ) (-ξ)) := by
  dsimp only [conjReflectL2]
  set ng : Lp ℂ 2 (volume : Measure E) :=
    (Lp.compMeasurePreservingₗᵢ (p := (2 : ℝ≥0∞)) (E := ℂ) ℂ
      (fun ξ : E ↦ -ξ) (Measure.measurePreserving_neg volume)) g
  have hng : (ng : E → ℂ) =ᵐ[volume] fun ξ ↦ g (-ξ) :=
    Lp.coeFn_compMeasurePreserving g (Measure.measurePreserving_neg volume)
  filter_upwards [Lp.coeFn_star ng, hng] with ξ h₁ h₂
  rw [h₁, Pi.star_apply, h₂]

private theorem norm_conjReflectL2 (g : Lp ℂ 2 (volume : Measure E)) :
    ‖conjReflectL2 g‖ = ‖g‖ := by
  dsimp only [conjReflectL2]
  set ng : Lp ℂ 2 (volume : Measure E) :=
    (Lp.compMeasurePreservingₗᵢ (p := (2 : ℝ≥0∞)) (E := ℂ) ℂ
      (fun ξ : E ↦ -ξ) (Measure.measurePreserving_neg volume)) g
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  have h0 : ‖ng‖ = ‖g‖ :=
    (Lp.compMeasurePreservingₗᵢ (p := (2 : ℝ≥0∞)) (E := ℂ) ℂ
      (fun ξ : E ↦ -ξ) (Measure.measurePreserving_neg volume)).norm_map g
  rw [Lp.norm_def, Lp.norm_def] at h0
  have heq : eLpNorm ng 2 volume = eLpNorm g 2 volume :=
    (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp h0
  rw [← heq]
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (star ng)) (Lp.aestronglyMeasurable ng)
    ((Lp.coeFn_star ng).mono fun ξ hξ ↦ by
      rw [hξ, Pi.star_apply]; exact norm_star (ng ξ))

/-- Pointwise complex conjugation on `H^{s}(E)` as a continuous `ℝ`-linear operator. -/
def complexConjRCLM (s : ℝ) : H^{s}(E) →L[ℝ] H^{s}(E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofFourierL2CLM s (conjReflectL2 (𝓕 u.toLp))
      map_add' := fun u v ↦ by
        apply ext_fourier_toLp_vol
        rw [toLp_add, toLp_add, FourierTransform.fourier_add, FourierTransform.fourier_add,
          fourier_toLp_ofFourierL2CLM, fourier_toLp_ofFourierL2CLM, fourier_toLp_ofFourierL2CLM]
        refine Lp.ext ?_
        filter_upwards [coeFn_conjReflectL2 (𝓕 u.toLp + 𝓕 v.toLp),
          Lp.coeFn_add (conjReflectL2 (𝓕 u.toLp)) (conjReflectL2 (𝓕 v.toLp)),
          coeFn_conjReflectL2 (𝓕 u.toLp), coeFn_conjReflectL2 (𝓕 v.toLp),
          ae_comp_neg_vol (Lp.coeFn_add (𝓕 u.toLp) (𝓕 v.toLp))] with ξ h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, star_add]
      map_smul' := fun c u ↦ by
        apply ext_fourier_toLp_vol
        simp only [RingHom.id_apply]
        rw [← Complex.coe_smul c u, ← Complex.coe_smul c (ofFourierL2CLM s _), toLp_smul,
          toLp_smul, FourierTransform.fourier_smul, FourierTransform.fourier_smul,
          fourier_toLp_ofFourierL2CLM, fourier_toLp_ofFourierL2CLM]
        refine Lp.ext ?_
        filter_upwards [coeFn_conjReflectL2 ((c : ℂ) • 𝓕 u.toLp),
          Lp.coeFn_smul (c : ℂ) (conjReflectL2 (𝓕 u.toLp)),
          coeFn_conjReflectL2 (𝓕 u.toLp),
          ae_comp_neg_vol (Lp.coeFn_smul (c : ℂ) (𝓕 u.toLp))] with ξ h₁ h₂ h₃ h₄
        rw [h₁, h₂, Pi.smul_apply, h₃, h₄, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm] }
    1 fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_ofFourierL2CLM_apply,
        norm_conjReflectL2, norm_fourier_toLp_eq]
      exact le_rfl

@[simp]
theorem norm_complexConjRCLM_apply (s : ℝ) (u : H^{s}(E)) :
    ‖complexConjRCLM s u‖ = ‖u‖ := by
  change ‖ofFourierL2CLM s (conjReflectL2 (𝓕 u.toLp))‖ = ‖u‖
  rw [norm_ofFourierL2CLM_apply, norm_conjReflectL2, norm_fourier_toLp_eq]

theorem fourier_toLp_complexConjRCLM (s : ℝ) (u : H^{s}(E)) :
    (𝓕 (complexConjRCLM s u).toLp : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ star ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) (-ξ)) := by
  have heq : (𝓕 (complexConjRCLM s u).toLp : Lp ℂ 2 (volume : Measure E)) =
      conjReflectL2 (𝓕 u.toLp) := by
    change 𝓕 (ofFourierL2CLM s (conjReflectL2 (𝓕 u.toLp))).toLp = _
    rw [fourier_toLp_ofFourierL2CLM]
  rw [heq]
  exact coeFn_conjReflectL2 (𝓕 u.toLp)

theorem inclusion_complexConjRCLM {r s : ℝ} (hrs : r ≤ s) (u : H^{s}(E)) :
    inclusion hrs (complexConjRCLM s u) = complexConjRCLM r (inclusion hrs u) := by
  apply ext_fourier_toLp_vol
  refine Lp.ext ?_
  filter_upwards [fourier_toLp_inclusion hrs (complexConjRCLM s u),
    fourier_toLp_complexConjRCLM r (inclusion hrs u),
    fourier_toLp_complexConjRCLM s u,
    ae_comp_neg_vol (fourier_toLp_inclusion hrs u)] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_eq_mul, smul_eq_mul, norm_neg, star_mul', Complex.star_def,
    Complex.conj_ofReal, mul_comm]

theorem toLp_inclusion_complexConjRCLM {s : ℝ} (hs0 : 0 ≤ s) (u : H^{s}(E)) :
    (inclusion hs0 (complexConjRCLM s u)).toLp = star ((inclusion hs0 u).toLp) := by
  rw [inclusion_complexConjRCLM hs0 u]
  refine (Lp.fourierTransformₗᵢ E ℂ).injective (Lp.ext ?_)
  filter_upwards [fourier_toLp_complexConjRCLM 0 (inclusion hs0 u),
    fourier_star_ae_eq_star_neg_vol (inclusion hs0 u).toLp] with ξ h₁ h₂
  exact h₁.trans h₂.symm

@[simp]
theorem toZeroAtInftyCLM_complexConjRCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : H^{s}(E)) (x : E) :
    toZeroAtInftyCLM hs (complexConjRCLM s u) x = star (toZeroAtInftyCLM hs u x) := by
  have hs0 : (0 : ℝ) ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hae : (fun y ↦ toZeroAtInftyCLM hs (complexConjRCLM s u) y) =ᵐ[volume]
      fun y ↦ star (toZeroAtInftyCLM hs u y) := by
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 (complexConjRCLM s u),
      toLp_inclusion_complexConjRCLM hs0 u ▸ Lp.coeFn_star (inclusion hs0 u).toLp,
      inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 u] with y h₁ h₂ h₃
    rw [← h₁, h₂, Pi.star_apply, h₃]
  exact congrFun ((Continuous.ae_eq_iff_eq volume (toZeroAtInftyCLM hs _).continuous
    (continuous_star.comp (toZeroAtInftyCLM hs u).continuous)).1 hae) x

/-- `u ∈ H^{s}(E)` is `IsRealValued` if and only if `complexConjRCLM s u = u`. -/
@[simp]
theorem complexConjRCLM_eq_self_iff_isRealValued {s : ℝ} (u : H^{s}(E)) :
    complexConjRCLM s u = u ↔ u.IsRealValued := by
  rw [isRealValued_iff]
  refine ⟨fun h ↦ ?_, fun hu ↦ ext_fourier_toLp_vol (Lp.ext ?_)⟩
  · filter_upwards [ae_comp_neg_vol (fourier_toLp_complexConjRCLM s u)] with ξ hξ
    rw [h, neg_neg] at hξ
    exact hξ.symm
  · filter_upwards [fourier_toLp_complexConjRCLM s u, hu] with ξ h1 h2
    rw [h1, ← h2, star_star]

/-- The set of real-valued elements of `H^{s}(E)` is closed in `H^{s}(E)`. -/
theorem isClosed_isRealValued (s : ℝ) : IsClosed {u : H^{s}(E) | u.IsRealValued} := by
  simpa only [← complexConjRCLM_eq_self_iff_isRealValued, id_eq] using
    isClosed_eq (complexConjRCLM s).continuous continuous_id

/-- Continuous `ℝ`-linear real-part projection `u ↦ (u + conj u) / 2` on `H^{s}(E)`. -/
def realPartRCLM (s : ℝ) : H^{s}(E) →L[ℝ] H^{s}(E) :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ H^{s}(E) + complexConjRCLM s)

/-- Continuous `ℝ`-linear imaginary-part projection `u ↦ (-i/2)(u - conj u)` on `H^{s}(E)`. -/
def imagPartRCLM (s : ℝ) : H^{s}(E) →L[ℝ] H^{s}(E) :=
  ((-(2⁻¹ : ℝ)) • ((Complex.I • ContinuousLinearMap.id ℂ H^{s}(E)).restrictScalars ℝ)) ∘L
    (ContinuousLinearMap.id ℝ H^{s}(E) - complexConjRCLM s)

private theorem realPartRCLM_apply_eq (s : ℝ) (u : H^{s}(E)) :
    realPartRCLM s u = ((2⁻¹ : ℝ) : ℂ) • (u + complexConjRCLM s u) :=
  (Complex.coe_smul (2⁻¹ : ℝ) (u + complexConjRCLM s u)).symm

private theorem imagPartRCLM_apply_eq (s : ℝ) (u : H^{s}(E)) :
    imagPartRCLM s u = ((-(2⁻¹ : ℝ) : ℝ) : ℂ) • (Complex.I • (u - complexConjRCLM s u)) :=
  (Complex.coe_smul (-(2⁻¹ : ℝ)) (Complex.I • (u - complexConjRCLM s u))).symm

theorem norm_realPartRCLM_apply_le (s : ℝ) (u : H^{s}(E)) :
    ‖realPartRCLM s u‖ ≤ ‖u‖ := by
  rw [realPartRCLM_apply_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [norm_add_le u (complexConjRCLM s u), norm_complexConjRCLM_apply s u]

theorem norm_imagPartRCLM_apply_le (s : ℝ) (u : H^{s}(E)) :
    ‖imagPartRCLM s u‖ ≤ ‖u‖ := by
  rw [imagPartRCLM_apply_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity), norm_smul, Complex.norm_I, one_mul]
  linarith [norm_sub_le u (complexConjRCLM s u), norm_complexConjRCLM_apply s u]

@[simp]
theorem toZeroAtInftyCLM_realPartRCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : H^{s}(E)) (x : E) :
    toZeroAtInftyCLM hs (realPartRCLM s u) x = ((toZeroAtInftyCLM hs u x).re : ℂ) := by
  rw [realPartRCLM_apply_eq, map_smul, map_add, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add,
    Pi.add_apply, toZeroAtInftyCLM_complexConjRCLM, smul_eq_mul, Complex.star_def]
  set z := toZeroAtInftyCLM hs u x
  apply Complex.ext
  · simp; ring
  · simp

@[simp]
theorem toZeroAtInftyCLM_imagPartRCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : H^{s}(E)) (x : E) :
    toZeroAtInftyCLM hs (imagPartRCLM s u) x = ((toZeroAtInftyCLM hs u x).im : ℂ) := by
  rw [imagPartRCLM_apply_eq, map_smul, map_smul, map_sub, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
    toZeroAtInftyCLM_complexConjRCLM, smul_eq_mul, smul_eq_mul, Complex.star_def]
  set z := toZeroAtInftyCLM hs u x
  apply Complex.ext
  · simp; ring
  · simp

private theorem fourier_lp_sub (f g : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (f - g) : Lp ℂ 2 (volume : Measure E)) = 𝓕 f - 𝓕 g :=
  (Lp.fourierTransformₗᵢ E ℂ).map_sub f g

theorem realPartRCLM_add_I_smul_imagPartRCLM (s : ℝ) (u : H^{s}(E)) :
    realPartRCLM s u + Complex.I • imagPartRCLM s u = u := by
  apply ext_fourier_toLp_vol
  refine Lp.ext ?_
  rw [realPartRCLM_apply_eq, imagPartRCLM_apply_eq]
  simp only [toLp_add, toLp_smul, toLp_sub, FourierTransform.fourier_add,
    FourierTransform.fourier_smul, fourier_lp_sub]
  set A : Lp ℂ 2 (volume : Measure E) := 𝓕 u.toLp
  set B : Lp ℂ 2 (volume : Measure E) := 𝓕 (complexConjRCLM s u).toLp
  filter_upwards [Lp.coeFn_add (((2⁻¹ : ℝ) : ℂ) • (A + B))
      (Complex.I • (((-(2⁻¹ : ℝ) : ℝ) : ℂ) • (Complex.I • (A - B)))),
    Lp.coeFn_smul ((2⁻¹ : ℝ) : ℂ) (A + B), Lp.coeFn_add A B,
    Lp.coeFn_smul Complex.I (((-(2⁻¹ : ℝ) : ℝ) : ℂ) • (Complex.I • (A - B))),
    Lp.coeFn_smul ((-(2⁻¹ : ℝ) : ℝ) : ℂ) (Complex.I • (A - B)),
    Lp.coeFn_smul Complex.I (A - B), Lp.coeFn_sub A B] with ξ h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, Pi.smul_apply,
    h6, Pi.smul_apply, h7, Pi.sub_apply]
  simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hI : Complex.I * (-2⁻¹ * (Complex.I * (A ξ - B ξ))) = 2⁻¹ * (A ξ - B ξ) := by
    calc Complex.I * (-2⁻¹ * (Complex.I * (A ξ - B ξ)))
        = -(Complex.I * Complex.I) * 2⁻¹ * (A ξ - B ξ) := by ring
      _ = 2⁻¹ * (A ξ - B ξ) := by rw [Complex.I_mul_I]; ring
  rw [hI]; ring

theorem IsRealValued.realPartRCLM {s : ℝ} (u : H^{s}(E)) : (realPartRCLM s u).IsRealValued := by
  rw [isRealValued_iff, realPartRCLM_apply_eq, toLp_smul, toLp_add,
    FourierTransform.fourier_smul, FourierTransform.fourier_add]
  set A : Lp ℂ 2 (volume : Measure E) := 𝓕 u.toLp
  set B : Lp ℂ 2 (volume : Measure E) := 𝓕 (complexConjRCLM s u).toLp
  filter_upwards [Lp.coeFn_smul ((2⁻¹ : ℝ) : ℂ) (A + B), Lp.coeFn_add A B,
    ae_comp_neg_vol (Lp.coeFn_smul ((2⁻¹ : ℝ) : ℂ) (A + B)),
    ae_comp_neg_vol (Lp.coeFn_add A B),
    fourier_toLp_complexConjRCLM s u,
    ae_comp_neg_vol (fourier_toLp_complexConjRCLM s u)] with ξ h1 h2 h3 h4 hB1 hB2
  rw [h1, h3, Pi.smul_apply, Pi.smul_apply, h2, h4, Pi.add_apply, Pi.add_apply,
    smul_eq_mul, smul_eq_mul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal]
  change ((2⁻¹ : ℝ) : ℂ) * (star (A ξ) + star (B ξ)) = ((2⁻¹ : ℝ) : ℂ) * (A (-ξ) + B (-ξ))
  rw [hB1, hB2, neg_neg, star_star]; ring

theorem IsRealValued.imagPartRCLM {s : ℝ} (u : H^{s}(E)) : (imagPartRCLM s u).IsRealValued := by
  rw [isRealValued_iff, imagPartRCLM_apply_eq, toLp_smul, toLp_smul, toLp_sub,
    FourierTransform.fourier_smul, FourierTransform.fourier_smul, fourier_lp_sub]
  set A : Lp ℂ 2 (volume : Measure E) := 𝓕 u.toLp
  set B : Lp ℂ 2 (volume : Measure E) := 𝓕 (complexConjRCLM s u).toLp
  filter_upwards [Lp.coeFn_smul ((-(2⁻¹ : ℝ) : ℝ) : ℂ) (Complex.I • (A - B)),
    Lp.coeFn_smul Complex.I (A - B), Lp.coeFn_sub A B,
    ae_comp_neg_vol (Lp.coeFn_smul ((-(2⁻¹ : ℝ) : ℝ) : ℂ) (Complex.I • (A - B))),
    ae_comp_neg_vol (Lp.coeFn_smul Complex.I (A - B)),
    ae_comp_neg_vol (Lp.coeFn_sub A B),
    fourier_toLp_complexConjRCLM s u,
    ae_comp_neg_vol (fourier_toLp_complexConjRCLM s u)] with ξ h1 h2 h3 h4 h5 h6 hB1 hB2
  rw [h1, h4, Pi.smul_apply, Pi.smul_apply, h2, h5, Pi.smul_apply, Pi.smul_apply,
    h3, h6, Pi.sub_apply, Pi.sub_apply]
  simp only [smul_eq_mul, star_mul', star_sub, Complex.star_def, Complex.conj_I,
    Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
  change (-((2⁻¹ : ℝ) : ℂ)) * (-Complex.I * (star (A ξ) - star (B ξ))) =
    (-((2⁻¹ : ℝ) : ℂ)) * (Complex.I * (A (-ξ) - B (-ξ)))
  rw [hB1, hB2, neg_neg, star_star]; ring

theorem derivCLM_complexConjRCLM (s : ℝ) (u : H^{s}(ℝ)) :
    derivCLM s (complexConjRCLM s u) = complexConjRCLM (s - 1) (derivCLM s u) := by
  apply ext_fourier_toLp_vol
  refine Lp.ext ?_
  filter_upwards [fourier_toLp_derivCLM s (complexConjRCLM s u),
    fourier_toLp_complexConjRCLM (s - 1) (derivCLM s u),
    fourier_toLp_complexConjRCLM s u,
    ae_comp_neg_vol (fourier_toLp_derivCLM s u)] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_eq_mul, smul_eq_mul]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
  have hsq : (-ξ) ^ 2 = ξ ^ 2 := by ring
  rw [hsq, neg_mul, Complex.ofReal_neg]; ring

theorem derivCLM_realPartRCLM (s : ℝ) (u : H^{s}(ℝ)) :
    derivCLM s (realPartRCLM s u) = realPartRCLM (s - 1) (derivCLM s u) := by
  rw [realPartRCLM_apply_eq, realPartRCLM_apply_eq, map_smul, map_add, derivCLM_complexConjRCLM]

theorem derivCLM_imagPartRCLM (s : ℝ) (u : H^{s}(ℝ)) :
    derivCLM s (imagPartRCLM s u) = imagPartRCLM (s - 1) (derivCLM s u) := by
  rw [imagPartRCLM_apply_eq, imagPartRCLM_apply_eq, map_smul, map_smul, map_sub,
    derivCLM_complexConjRCLM]

/-- **1D Sobolev weak-derivative lifting**: if `f ∈ L²(ℝ; ℂ)` has weak line derivative
`TauCeti.HasWeakLineDerivOn volume ⊤ f (inclusion _ w).toLp 1` for `w ∈ H^{s - 1}(ℝ)` (`s ≥ 1`),
then `f` defines an element `v ∈ H^{s}(ℝ)` with `v.toDistr = f`, `derivCLM s v = w`, and
`‖v‖ ≤ 2 ^ (s / 2) * (‖f‖ + ‖w‖)`. -/
theorem exists_bessel_of_hasWeakLineDerivOn {s : ℝ} (hs1 : 1 ≤ s)
    {f : Lp ℂ 2 (volume : Measure ℝ)} {w : H^{s - 1}(ℝ)}
    (hweak_f : TauCeti.HasWeakLineDerivOn volume ⊤ f
      (inclusion (by linarith : (0 : ℝ) ≤ s - 1) w).toLp (1 : ℝ)) :
    ∃ v : H^{s}(ℝ), v.toDistr = (f : 𝓢'(ℝ, ℂ)) ∧ derivCLM s v = w ∧
      ‖v‖ ≤ 2 ^ (s / 2) * (‖f‖ + ‖w‖) := by
  have hs10 : (0 : ℝ) ≤ s - 1 := by linarith
  have hline : ∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ)) = w.toDistr := by
    rw [hweak_f.lineDerivOp_toTemperedDistribution_eq, toDistr_toLp_inclusion hs10 w]
  set Ff : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f
  set Fw0 : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (inclusion hs10 w).toLp
  have hfour_deriv : (fun ξ : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * Ff ξ) =ᵐ[volume]
      (Fw0 : ℝ → ℂ) := by
    set m : ℝ → ℂ := fun ξ ↦ 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)
    have hm : m.HasTemperateGrowth := by fun_prop
    have hinn_eq : ∀ ξ : ℝ, inner ℝ ξ (1 : ℝ) = ξ := fun ξ ↦ by simp
    have hm_inner : (fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
      simp_rw [hinn_eq]; fun_prop
    have hloc : LocallyIntegrable (fun ξ : ℝ ↦ m ξ • Ff ξ) volume :=
      ((Lp.memLp Ff).locallyIntegrable one_le_two).continuous_smul hm.1.continuous
    have hae := Lp.ae_eq_of_toTemperedDistribution_apply_eq Fw0 hloc fun ψ ↦ by
      have hd : ((Fw0 : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) =
          TemperedDistribution.smulLeftCLM ℂ m (Ff : 𝓢'(ℝ, ℂ)) := by
        rw [← Lp.fourier_toTemperedDistribution_eq, toDistr_toLp_inclusion hs10 w, ← hline,
          TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq]
        ext φ
        rw [smul_apply, Lp.smulLeftCLM_toTemperedDistribution_apply hm_inner,
          Lp.smulLeftCLM_toTemperedDistribution_apply hm, ← integral_smul]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        change (2 * (Real.pi : ℂ) * Complex.I) • (φ ξ • (((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ) • Ff ξ)) =
          φ ξ • (m ξ • Ff ξ)
        rw [hinn_eq ξ]
        simp only [smul_eq_mul, m]
        ring
      rw [hd, Lp.smulLeftCLM_toTemperedDistribution_apply hm Ff ψ]
    exact hae.symm.trans (.of_forall fun _ ↦ rfl)
  set wt : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hwt : wt.HasTemperateGrowth := by fun_prop
  have hpt : ∀ᵐ ξ : ℝ ∂volume, ‖wt ξ • Ff ξ‖ ≤
      2 ^ (s / 2) * (‖Ff ξ‖ + ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖) := by
    filter_upwards [hfour_deriv, fourier_toLp_inclusion hs10 w] with ξ h₁ h₂
    dsimp only [wt]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hFw : ‖Fw0 ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (-((s - 1) / 2)) * ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖ := by
      rw [h₂, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      congr 2; ring
    have hξF : 2 * Real.pi * ‖ξ‖ * ‖Ff ξ‖ = ‖Fw0 ξ‖ := by
      rw [← h₁, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    by_cases hξ1 : ‖ξ‖ ≤ 1
    · have hjb : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) := by
        gcongr
        nlinarith [norm_nonneg ξ]
      calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖Ff ξ‖
          ≤ 2 ^ (s / 2) * ‖Ff ξ‖ := by gcongr
        _ ≤ 2 ^ (s / 2) * (‖Ff ξ‖ + ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖) := by
            gcongr; exact le_add_of_nonneg_right (norm_nonneg _)
    · push Not at hξ1
      have hjb : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤
          2 ^ (s / 2) * ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) := by
        have h1 : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by nlinarith
        have h2 : (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ 2 ^ ((1 : ℝ) / 2) * ‖ξ‖ := by
          calc (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ (2 * ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
            _ = 2 ^ ((1 : ℝ) / 2) * (‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) :=
                Real.mul_rpow zero_le_two (sq_nonneg _)
            _ = 2 ^ ((1 : ℝ) / 2) * ‖ξ‖ := by
                rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
                norm_num
        have h2le : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 ^ (s / 2) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
            = (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) := by
              rw [← Real.rpow_add (by positivity)]; congr 1; ring
          _ ≤ (2 ^ (s / 2) * ‖ξ‖) * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) := by
              gcongr; exact h2.trans (mul_le_mul_of_nonneg_right h2le (norm_nonneg ξ))
      have hprod : ‖ξ‖ * ‖Ff ξ‖ ≤
          (1 + ‖ξ‖ ^ 2) ^ (-((s - 1) / 2)) * ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖ := by
        have h1 : 1 * (‖ξ‖ * ‖Ff ξ‖) ≤ (2 * Real.pi) * (‖ξ‖ * ‖Ff ξ‖) :=
          mul_le_mul_of_nonneg_right hpi (by positivity)
        calc ‖ξ‖ * ‖Ff ξ‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖Ff ξ‖ := by linarith
          _ = (1 + ‖ξ‖ ^ 2) ^ (-((s - 1) / 2)) * ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖ :=
              hξF.trans hFw
      calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖Ff ξ‖
          ≤ (2 ^ (s / 2) * ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2)) * ‖Ff ξ‖ := by gcongr
        _ = 2 ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) * (‖ξ‖ * ‖Ff ξ‖) := by ring
        _ ≤ 2 ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) *
              ((1 + ‖ξ‖ ^ 2) ^ (-((s - 1) / 2)) * ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖) := by gcongr
        _ = 2 ^ (s / 2) * ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖ := by
            rw [mul_assoc (2 ^ (s / 2)), ← mul_assoc ((1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2)),
              ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ 2 ^ (s / 2) * (‖Ff ξ‖ + ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖) := by
            gcongr; exact le_add_of_nonneg_left (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ wt ξ • Ff ξ) volume :=
    hwt.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable Ff)
  have hmem : MemLp (fun ξ : ℝ ↦ wt ξ • Ff ξ) 2 volume :=
    (((Lp.memLp Ff).norm.add (Lp.memLp (𝓕 w.toLp)).norm).const_mul (2 ^ (s / 2))).mono hmeas
      (hpt.mono fun ξ hξ ↦ by
        have hnn : 0 ≤ 2 ^ (s / 2) * (‖Ff ξ‖ + ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖) := by positivity
        simpa [Real.norm_of_nonneg hnn] using hξ)
  have hsob : MemSobolev s 2 (f : 𝓢'(ℝ, ℂ)) := by
    refine memSobolev_iff_exists_smulLeftCLM_fourier.2 ⟨hmem.toLp _, ?_⟩
    ext ψ
    rw [Lp.fourier_toTemperedDistribution_eq, Lp.smulLeftCLM_toTemperedDistribution_apply hwt,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ congrArg (ψ ξ • ·) hξ.symm)
  set v : H^{s}(ℝ) := hsob.toBesselPotentialSpace
  have hv_d : v.toDistr = (f : 𝓢'(ℝ, ℂ)) := hsob.toBesselPotentialSpace_toDistr
  have hv_four : (𝓕 v.toLp : Lp ℂ 2 volume) = hmem.toLp _ := by
    apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 2))
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [← Lp.fourier_toTemperedDistribution_eq, ← v.bessel_toDistr_eq_toLp,
      TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply, hv_d,
      Lp.fourier_toTemperedDistribution_eq]
    ext ψ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hwt, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ congrArg (ψ ξ • ·) hξ.symm)
  refine ⟨v, hv_d, BesselPotentialSpace.ext (by rw [toDistr_derivCLM, hv_d, hline]), ?_⟩
  rw [← norm_fourier_toLp_eq, hv_four]
  calc ‖hmem.toLp _‖
      ≤ 2 ^ (s / 2) * (‖Ff‖ + ‖𝓕 w.toLp‖) := by
        rw [Lp.norm_toLp]
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        calc eLpNorm (fun ξ ↦ wt ξ • Ff ξ) 2 volume
            ≤ eLpNorm ((2 ^ (s / 2) : ℝ) • fun ξ : ℝ ↦
                ‖Ff ξ‖ + ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖) 2 volume :=
              eLpNorm_mono_eNorm_ae hmeas
                (hpt.mono fun ξ hξ ↦ by
                  rw [Pi.smul_apply, smul_eq_mul, ← ofReal_norm, ← ofReal_norm,
                    Real.norm_of_nonneg (by positivity)]
                  exact ENNReal.ofReal_le_ofReal hξ)
          _ = ENNReal.ofReal (2 ^ (s / 2)) *
                eLpNorm (fun ξ : ℝ ↦ ‖Ff ξ‖ + ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖) 2 volume := by
              have hc := eLpNorm_const_smul (2 ^ (s / 2) : ℝ)
                (fun ξ : ℝ ↦ ‖Ff ξ‖ + ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖)
                (p := 2) (μ := (volume : Measure ℝ))
              rw [hc, Real.eNorm_eq_ofReal (by positivity)]
          _ ≤ ENNReal.ofReal (2 ^ (s / 2)) *
                (eLpNorm (fun ξ : ℝ ↦ ‖Ff ξ‖) 2 volume +
                  eLpNorm (fun ξ : ℝ ↦ ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖) 2 volume) := by
              gcongr
              exact eLpNorm_add_le (f := fun ξ : ℝ ↦ ‖Ff ξ‖)
                (g := fun ξ : ℝ ↦ ‖(𝓕 w.toLp : Lp ℂ 2 volume) ξ‖) one_le_two
          _ = ENNReal.ofReal (2 ^ (s / 2) * (‖Ff‖ + ‖𝓕 w.toLp‖)) := by
              rw [eLpNorm_norm _ (Lp.aestronglyMeasurable Ff),
                eLpNorm_norm _ (Lp.aestronglyMeasurable (𝓕 w.toLp)),
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (norm_nonneg _)
                  (norm_nonneg _), ofReal_norm, ofReal_norm, ← Lp.eNorm_def, ← Lp.eNorm_def]
    _ = 2 ^ (s / 2) * (‖f‖ + ‖w‖) := by
        rw [Lp.norm_fourier_eq f, norm_fourier_toLp_eq]

/-- **1D Sobolev derivative lifting**: if `f ∈ L²(ℝ; ℂ)` agrees a.e. with a `C¹` function `g`
(`HasDerivAt g (g' x) x` everywhere) whose derivative `g'` agrees a.e. with `w ∈ H^{s - 1}(ℝ)`
(`s ≥ 1`), then `f` defines an element `v ∈ H^{s}(ℝ)` with `v.toDistr = f`, `derivCLM s v = w`,
and `‖v‖ ≤ 2 ^ (s / 2) * (‖f‖ + ‖w‖)`. -/
theorem exists_bessel_of_hasDerivAt {s : ℝ} (hs1 : 1 ≤ s)
    {f : Lp ℂ 2 (volume : Measure ℝ)} {g : ℝ → ℂ} {g' : ℝ → ℂ}
    (hg_ae : (f : ℝ → ℂ) =ᵐ[volume] g) (hgd : ∀ x : ℝ, HasDerivAt g (g' x) x)
    {w : H^{s - 1}(ℝ)}
    (hw_ae : ((inclusion (by linarith : (0 : ℝ) ≤ s - 1) w).toLp : ℝ → ℂ) =ᵐ[volume] g') :
    ∃ v : H^{s}(ℝ), v.toDistr = (f : 𝓢'(ℝ, ℂ)) ∧ derivCLM s v = w ∧
      ‖v‖ ≤ 2 ^ (s / 2) * (‖f‖ + ‖w‖) := by
  have hs10 : (0 : ℝ) ≤ s - 1 := by linarith
  have hg_loc : LocallyIntegrableOn g (⊤ : TopologicalSpace.Opens ℝ) volume :=
    (((Lp.memLp f).locallyIntegrable one_le_two).congr hg_ae).locallyIntegrableOn _
  have hg'_loc : LocallyIntegrableOn g' (⊤ : TopologicalSpace.Opens ℝ) volume :=
    (((Lp.memLp (inclusion hs10 w).toLp).locallyIntegrable one_le_two).congr
      hw_ae).locallyIntegrableOn _
  have hweak_g : TauCeti.HasWeakLineDerivOn volume ⊤ g g' (1 : ℝ) :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hg_loc hg'_loc fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ x + t • (1 : ℝ)) 1 0 := by
        simpa [smul_eq_mul, mul_one] using (hasDerivAt_id (0 : ℝ)).const_add x
      have hgx : HasDerivAt g (g' x) (x + (0 : ℝ) • (1 : ℝ)) := by
        simpa [zero_smul, add_zero] using hgd x
      have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t • (1 : ℝ))) ((1 : ℝ) • g' x) 0 :=
        hgx.scomp (0 : ℝ) hlin
      simpa [HasLineDerivAt, one_smul] using hcomp
  refine exists_bessel_of_hasWeakLineDerivOn hs1 ?_
  exact (hweak_g.congr_ae
    (by rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]; exact hg_ae.symm)
    ).congr_ae_deriv
    (by rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]; exact hw_ae.symm)

/-- For `s ≥ 1`, the continuous representative `toZeroAtInftyCLM hs u` has weak Fréchet derivative
`x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight ((inclusion _ (derivCLM s u)).toLp x)` on `ℝ`. -/
private theorem hasWeakFDerivOn_toZeroAtInftyCLM {s : ℝ} (hs1 : 1 ≤ s) (u : H^{s}(ℝ)) :
    TauCeti.HasWeakFDerivOn volume ⊤
      (toZeroAtInftyCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith) u)
      fun x : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
        ((inclusion (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM s u)).toLp x) := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs10 : (0 : ℝ) ≤ s - 1 := by linarith
  have hline : ∂_{(1 : ℝ)} ((inclusion hs0 u).toLp : 𝓢'(ℝ, ℂ)) =
      ((inclusion hs10 (derivCLM s u)).toLp : 𝓢'(ℝ, ℂ)) := by
    rw [toDistr_toLp_inclusion hs0 u, toDistr_toLp_inclusion hs10 (derivCLM s u), toDistr_derivCLM]
  have hw1 : TauCeti.HasWeakLineDerivOn volume ⊤ (inclusion hs0 u).toLp
      (inclusion hs10 (derivCLM s u)).toLp (1 : ℝ) :=
    TauCeti.hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq hline
  have hw1' : TauCeti.HasWeakLineDerivOn volume ⊤ (toZeroAtInftyCLM hs' u)
      (inclusion hs10 (derivCLM s u)).toLp (1 : ℝ) :=
    hw1.congr_ae (by
      rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      exact inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 u)
  refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hv := hw1'.smul_direction v
  convert hv using 1
  · funext x; simp [ContinuousLinearMap.smulRight_apply]
  · simp

end RealImagAndDeriv

/-! ### 2. Smooth Real-Differentiable Composition `compSmooth` on `H^{s}(ℝ)` -/

section SmoothComposition

private theorem ennreal_le_of_mul_le_mul_left' {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul] at h1

private theorem realFracSobolev_of_isRealValued {s : ℝ} (hs0 : 0 ≤ s) {u : H^{s}(ℝ)}
    (hu : u.IsRealValued) :
    ∃ ur : PaperLib.RealFracSobolev ℝ s, ur.toBessel = u ∧
      (ur.toLp : ℝ → ℝ) =ᵐ[volume] fun x ↦ (inclusion hs0 u).toLp x |>.re := by
  set u_re : Lp ℝ 2 (volume : Measure ℝ) := Complex.reCLM.compLp (inclusion hs0 u).toLp
  have him := (isRealValued_iff_im_inclusion_ae_eq_zero hs0 u).1 hu
  have hEq : Complex.ofRealCLM.compLp u_re = (inclusion hs0 u).toLp := Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp u_re,
      Complex.reCLM.coeFn_compLp (inclusion hs0 u).toLp, him] with x h₁ h₂ h₃
    rw [h₁, h₂, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    exact Complex.ext rfl (by rw [Complex.ofReal_im, h₃])
  have hdist : (Complex.ofRealCLM.compLp u_re : 𝓢'(ℝ, ℂ)) = u.toDistr := by
    rw [hEq, toDistr_toLp_inclusion hs0 u]
  have hsob : MemSobolev s 2 (Complex.ofRealCLM.compLp u_re : 𝓢'(ℝ, ℂ)) := by
    rw [hdist]; exact ⟨u.toLp, u.bessel_toDistr_eq_toLp⟩
  refine ⟨⟨u_re, hsob⟩, BesselPotentialSpace.ext
    (by simp [PaperLib.RealFracSobolev.toDistr_toBessel,
    hdist]), Complex.reCLM.coeFn_compLp (inclusion hs0 u).toLp⟩

/-- **Fourier–Gagliardo Lipschitz composition on `H^{s}(ℝ)` (`0 < s < 1`)**: if `F : ℂ → ℂ`
satisfies `F 0 = 0` and `‖F z - F w‖ ≤ L * ‖z - w‖` for all `z, w`, then for every `u ∈ H^{s}(ℝ)`,
`F ∘ u` belongs to `H^{s}(ℝ)` with `‖F ∘ u‖_{H^s} ≤ 8 * √(1 + (2π)^{2s}) * L * ‖u‖_{H^s}`. -/
private theorem exists_bessel_comp_lipschitz {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {F : ℂ → ℂ} {L : ℝ} (hL0 : 0 ≤ L) (hF0 : F 0 = 0)
    (hLip : ∀ z w : ℂ, ‖F z - F w‖ ≤ L * ‖z - w‖) (u : H^{s}(ℝ)) :
    ∃ v : H^{s}(ℝ),
      (∀ (hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s), ∀ x : ℝ,
        toZeroAtInftyCLM hs' v x = F (toZeroAtInftyCLM hs' u x)) ∧
      ((inclusion hs0.le v).toLp : ℝ → ℂ) =ᵐ[volume] (fun x ↦ F ((inclusion hs0.le u).toLp x)) ∧
      ‖v‖ ≤ 8 * Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * L * ‖u‖ := by
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro z ε hε
    refine ⟨ε / (L + 1), by positivity, fun w hw ↦ ?_⟩
    rw [dist_eq_norm] at hw ⊢
    calc ‖F w - F z‖ ≤ L * ‖w - z‖ := hLip w z
      _ ≤ (L + 1) * ‖w - z‖ := by gcongr; linarith
      _ < (L + 1) * (ε / (L + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hF_norm : ∀ z : ℂ, ‖F z‖ ≤ L * ‖z‖ := fun z ↦ by
    simpa [hF0] using hLip z 0
  obtain ⟨ur, hur_b, hur_ae⟩ := realFracSobolev_of_isRealValued hs0.le
    (IsRealValued.realPartRCLM (s := s) u)
  obtain ⟨ui, hui_b, hui_ae⟩ := realFracSobolev_of_isRealValued hs0.le
    (IsRealValued.imagPartRCLM (s := s) u)
  set u0 : Lp ℂ 2 (volume : Measure ℝ) := (inclusion hs0.le u).toLp
  have hu0_decomp : ∀ᵐ x : ℝ ∂volume, (u0 x).re = ur.toLp x ∧ (u0 x).im = ui.toLp x := by
    have hsum : u0 = (inclusion hs0.le (realPartRCLM s u)).toLp +
        Complex.I • (inclusion hs0.le (imagPartRCLM s u)).toLp := by
      rw [← toLp_smul, ← toLp_add, ← map_smul, ← map_add, realPartRCLM_add_I_smul_imagPartRCLM]
    filter_upwards [hur_ae, hui_ae,
      hsum ▸ Lp.coeFn_add (inclusion hs0.le (realPartRCLM s u)).toLp
        (Complex.I • (inclusion hs0.le (imagPartRCLM s u)).toLp),
      Lp.coeFn_smul Complex.I (inclusion hs0.le (imagPartRCLM s u)).toLp,
      (isRealValued_iff_im_inclusion_ae_eq_zero hs0.le _).1 (IsRealValued.realPartRCLM u),
      (isRealValued_iff_im_inclusion_ae_eq_zero hs0.le _).1 (IsRealValued.imagPartRCLM u)] with
      x h1 h2 h3 h4 h5 h6
    have h3' : u0 x = (inclusion hs0.le (realPartRCLM s u)).toLp x +
        (Complex.I • (inclusion hs0.le (imagPartRCLM s u)).toLp) x := h3
    rw [h3', h4, Pi.smul_apply, smul_eq_mul]
    constructor
    · rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, h6, ← h1]; ring
    · rw [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, h5, ← h2]; ring
  have hcomp_real : ∀ (G : ℂ → ℝ), G 0 = 0 → Continuous G →
      (∀ z w : ℂ, |G z - G w| ≤ L * ‖z - w‖) →
      ∃ vr : PaperLib.RealFracSobolev ℝ s,
        (vr.toLp : ℝ → ℝ) =ᵐ[volume] (fun x ↦ G (u0 x)) ∧
        ‖vr.toBessel‖ ≤ 4 * Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * L * ‖u‖ := by
    intro G hG0 hGc hGLip
    have hG_meas : AEStronglyMeasurable (fun x : ℝ ↦ G (u0 x)) volume :=
      hGc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u0)
    have hG_memLp : MemLp (fun x : ℝ ↦ G (u0 x)) 2 volume := by
      refine ((Lp.memLp u0).norm.const_mul L).mono hG_meas (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      simpa [hG0] using hGLip (u0 x) 0
    set fG : Lp ℝ 2 (volume : Measure ℝ) := hG_memLp.toLp _
    have hfG_norm : ‖fG‖ ≤ L * ‖u0‖ := by
      rw [Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      calc eLpNorm (fun x ↦ G (u0 x)) 2 volume
          ≤ eLpNorm (fun x : ℝ ↦ L * ‖u0 x‖) 2 volume :=
            eLpNorm_mono_eNorm_ae hG_meas (.of_forall fun x ↦ by
              rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs,
                Real.norm_of_nonneg (by positivity)]
              exact ENNReal.ofReal_le_ofReal (by simpa [hG0] using hGLip (u0 x) 0))
        _ = ENNReal.ofReal L * eLpNorm (fun x : ℝ ↦ ‖u0 x‖) 2 volume := by
            have hc := eLpNorm_const_smul L (fun x : ℝ ↦ ‖u0 x‖) (p := 2)
              (μ := (volume : Measure ℝ))
            simpa [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal hL0] using hc
        _ = ENNReal.ofReal (L * ‖u0‖) := by
            rw [eLpNorm_norm _ (Lp.aestronglyMeasurable u0), ENNReal.ofReal_mul hL0,
              ofReal_norm, ← Lp.eNorm_def]
    have hgag_le : TauCeti.RealFracSobolev.gagliardoLIntegral s fG ≤
        ENNReal.ofReal (L ^ 2) *
          (TauCeti.RealFracSobolev.gagliardoLIntegral s ur.toLp +
            TauCeti.RealFracSobolev.gagliardoLIntegral s ui.toLp) := by
      rw [TauCeti.RealFracSobolev.gagliardoLIntegral_def,
        TauCeti.RealFracSobolev.gagliardoLIntegral_def,
        TauCeti.RealFracSobolev.gagliardoLIntegral_def, ← lintegral_add_left'
          (by fun_prop : Measurable _).aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun h ↦ ?_
      have hm_ur : AEMeasurable (fun x : ℝ ↦ ‖ur.toLp (x + h) - ur.toLp x‖ₑ ^ 2) volume := by
        have hcomp_m : AEStronglyMeasurable (fun x : ℝ ↦ ur.toLp (x + h)) volume :=
          (Lp.aestronglyMeasurable ur.toLp).comp_quasiMeasurePreserving
            (measurePreserving_add_right volume h).quasiMeasurePreserving
        exact (hcomp_m.sub (Lp.aestronglyMeasurable ur.toLp)).eNorm.pow_const 2
      have hsub : (∫⁻ x : ℝ, ‖fG (x + h) - fG x‖ₑ ^ 2) ≤
          ENNReal.ofReal (L ^ 2) *
            ((∫⁻ x : ℝ, ‖ur.toLp (x + h) - ur.toLp x‖ₑ ^ 2) +
              (∫⁻ x : ℝ, ‖ui.toLp (x + h) - ui.toLp x‖ₑ ^ 2)) := by
        rw [← lintegral_add_left' hm_ur, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [hG_memLp.coeFn_toLp,
          (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
            hG_memLp.coeFn_toLp,
          hu0_decomp,
          (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
            hu0_decomp] with x hx1 hx2 ⟨hr1, hi1⟩ ⟨hr2, hi2⟩
        simp only [Function.comp_apply] at hx2
        rw [hx1, hx2]
        have hsq_z : ‖u0 (x + h) - u0 x‖ ^ 2 =
            (ur.toLp (x + h) - ur.toLp x) ^ 2 + (ui.toLp (x + h) - ui.toLp x) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            hr1, hr2, hi1, hi2]; ring
        have hsq_G : |G (u0 (x + h)) - G (u0 x)| ^ 2 ≤
            L ^ 2 * ((ur.toLp (x + h) - ur.toLp x) ^ 2 + (ui.toLp (x + h) - ui.toLp x) ^ 2) := by
          calc |G (u0 (x + h)) - G (u0 x)| ^ 2
              ≤ (L * ‖u0 (x + h) - u0 x‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hGLip (u0 (x + h)) (u0 x)) 2
            _ = L ^ 2 * ‖u0 (x + h) - u0 x‖ ^ 2 := by ring
            _ = L ^ 2 * ((ur.toLp (x + h) - ur.toLp x) ^ 2 +
                  (ui.toLp (x + h) - ui.toLp x) ^ 2) := by rw [hsq_z]
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
          ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
          ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs, sq_abs, sq_abs, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by simpa [sq_abs] using hsq_G)
      set wh : ℝ≥0∞ := ‖h‖ₑ ^ (-((Module.finrank ℝ ℝ : ℝ) + 2 * s))
      set Ir : ℝ≥0∞ := ∫⁻ x : ℝ, ‖ur.toLp (x + h) - ur.toLp x‖ₑ ^ 2
      set Ii : ℝ≥0∞ := ∫⁻ x : ℝ, ‖ui.toLp (x + h) - ui.toLp x‖ₑ ^ 2
      calc wh * ∫⁻ x : ℝ, ‖fG (x + h) - fG x‖ₑ ^ 2
          ≤ wh * (ENNReal.ofReal (L ^ 2) * (Ir + Ii)) := by gcongr
        _ = ENNReal.ofReal (L ^ 2) * (wh * Ir + wh * Ii) := by ring
    rw [TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fourier hs0 hs1 fG,
      TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs0 hs1 ur,
      TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs0 hs1 ui] at hgag_le
    have hgag_eq : ENNReal.ofReal (L ^ 2) *
        (TauCeti.RealFracSobolev.gagliardoConst ℝ s * ENNReal.ofReal ur.fracSeminormSq +
          TauCeti.RealFracSobolev.gagliardoConst ℝ s * ENNReal.ofReal ui.fracSeminormSq) =
        TauCeti.RealFracSobolev.gagliardoConst ℝ s *
          ENNReal.ofReal (L ^ 2 * (ur.fracSeminormSq + ui.fracSeminormSq)) := by
      rw [← mul_add, ← mul_assoc, mul_comm (ENNReal.ofReal (L ^ 2)), mul_assoc,
        ← ENNReal.ofReal_add ur.fracSeminormSq_nonneg ui.fracSeminormSq_nonneg,
        ← ENNReal.ofReal_mul (sq_nonneg L)]
    rw [hgag_eq] at hgag_le
    have hfour_le := ennreal_le_of_mul_le_mul_left'
      (TauCeti.RealFracSobolev.gagliardoConst_pos (E := ℝ) s).ne'
      (TauCeti.RealFracSobolev.gagliardoConst_ne_top hs0 hs1) hgag_le
    set FG : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (Complex.ofRealCLM.compLp fG)
    have hFG_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ ((2 * Real.pi * ‖ξ‖) ^ s : ℝ) • FG ξ)
        volume :=
      ((continuous_const.mul continuous_norm).rpow_const
        (fun _ ↦ Or.inr hs0.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable FG)
    have hpt_FG : ∀ ξ : ℝ, ‖((2 * Real.pi * ‖ξ‖) ^ s : ℝ) • FG ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * s)) * ‖FG ξ‖ₑ ^ 2 := fun ξ ↦ by
      rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
    have hsobG : MemSobolev s 2 (Complex.ofRealCLM.compLp fG : 𝓢'(ℝ, ℂ)) := by
      rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_rpow_smul_fourier hs0.le]
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hFG_meas]
      simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two, hpt_FG]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (hfour_le.trans_lt ENNReal.ofReal_lt_top).ne
    set vr : PaperLib.RealFracSobolev ℝ s := ⟨fG, hsobG⟩
    have hvr_semi : vr.fracSeminormSq ≤ L ^ 2 * (ur.fracSeminormSq + ui.fracSeminormSq) := by
      have hg1 := TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs0 hs1 vr
      rw [show vr.toLp = fG from rfl,
        TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fourier hs0 hs1 fG] at hg1
      have heq_f := ennreal_le_of_mul_le_mul_left'
        (TauCeti.RealFracSobolev.gagliardoConst_pos (E := ℝ) s).ne'
        (TauCeti.RealFracSobolev.gagliardoConst_ne_top hs0 hs1) hg1.symm.le
      have hle_ofR := heq_f.trans hfour_le
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (sq_nonneg L) (add_nonneg ur.fracSeminormSq_nonneg
          ui.fracSeminormSq_nonneg))).1 hle_ofR
    have hur_norm : ‖ur‖ ≤ Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ := by
      calc ‖ur‖ ≤ Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖ur.toBessel‖ :=
            ur.norm_le_norm_toBessel hs0.le
        _ = Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖realPartRCLM s u‖ := by rw [hur_b]
        _ ≤ Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ := by
            gcongr; exact norm_realPartRCLM_apply_le s u
    have hui_norm : ‖ui‖ ≤ Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ := by
      calc ‖ui‖ ≤ Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖ui.toBessel‖ :=
            ui.norm_le_norm_toBessel hs0.le
        _ = Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖imagPartRCLM s u‖ := by rw [hui_b]
        _ ≤ Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ := by
            gcongr; exact norm_imagPartRCLM_apply_le s u
    have hu0_le : ‖u0‖ ≤ ‖u‖ := by
      dsimp only [u0]
      rw [norm_toLp_eq]
      exact norm_inclusion_apply_le hs0.le u
    have hvr_sq : ‖vr‖ ^ 2 ≤
        4 * (1 + (2 * Real.pi) ^ (2 * s)) * L ^ 2 * ‖u‖ ^ 2 := by
      have h1 : ur.fracSeminormSq ≤ (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ ^ 2 := by
        calc ur.fracSeminormSq ≤ ‖ur‖ ^ 2 := ur.fracSeminormSq_le_norm_sq
          _ ≤ (Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hur_norm 2
          _ = (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h2 : ui.fracSeminormSq ≤ (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ ^ 2 := by
        calc ui.fracSeminormSq ≤ ‖ui‖ ^ 2 := ui.fracSeminormSq_le_norm_sq
          _ ≤ (Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hui_norm 2
          _ = (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h12 : L ^ 2 * (ur.fracSeminormSq + ui.fracSeminormSq) ≤
          2 * (1 + (2 * Real.pi) ^ (2 * s)) * L ^ 2 * ‖u‖ ^ 2 := by
        have hsum_le : ur.fracSeminormSq + ui.fracSeminormSq ≤
            2 * (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ ^ 2 := by linarith
        calc L ^ 2 * (ur.fracSeminormSq + ui.fracSeminormSq)
            ≤ L ^ 2 * (2 * (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (sq_nonneg L)
          _ = 2 * (1 + (2 * Real.pi) ^ (2 * s)) * L ^ 2 * ‖u‖ ^ 2 := by ring
      have h3 : ‖vr.toLp‖ ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 := by
        have hfG_u : ‖fG‖ ≤ L * ‖u‖ := hfG_norm.trans (by gcongr)
        calc ‖vr.toLp‖ ^ 2 = ‖fG‖ ^ 2 := rfl
          _ ≤ (L * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfG_u 2
          _ = L ^ 2 * ‖u‖ ^ 2 := by ring
      have hpos_pi : 0 ≤ (2 * Real.pi) ^ (2 * s) * L ^ 2 * ‖u‖ ^ 2 := by positivity
      have hpos_L : 0 ≤ L ^ 2 * ‖u‖ ^ 2 := by positivity
      rw [vr.norm_sq_eq]
      linarith
    have hvr_norm : ‖vr‖ ≤ 2 * Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * L * ‖u‖ := by
      have htarget_nn : 0 ≤ 2 * Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * L * ‖u‖ := by
        positivity
      refine le_of_sq_le_sq ?_ htarget_nn
      calc ‖vr‖ ^ 2 ≤ 4 * (1 + (2 * Real.pi) ^ (2 * s)) * L ^ 2 * ‖u‖ ^ 2 := hvr_sq
        _ = (2 * Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * L * ‖u‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hbessel_le : ‖vr.toBessel‖ ≤ 2 * ‖vr‖ := by
      have h := vr.norm_toBessel_le hs0.le
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ (s / 2))
      rw [← mul_assoc, ← Real.rpow_add two_pos, show s / 2 + -s / 2 = 0 by ring,
        Real.rpow_zero, one_mul] at hmul
      have h2le : (2 : ℝ) ^ (s / 2) ≤ 2 := by
        calc (2 : ℝ) ^ (s / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 2 := Real.rpow_one 2
      exact hmul.trans (mul_le_mul_of_nonneg_right h2le (norm_nonneg vr))
    refine ⟨vr, hG_memLp.coeFn_toLp, ?_⟩
    calc ‖vr.toBessel‖ ≤ 2 * ‖vr‖ := hbessel_le
      _ ≤ 2 * (2 * Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * L * ‖u‖) := by gcongr
      _ = 4 * Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * L * ‖u‖ := by ring
  obtain ⟨v_re, hv_re_ae, hv_re_n⟩ := hcomp_real (fun z ↦ (F z).re) (by simp [hF0])
    (Complex.continuous_re.comp hF_cont) (fun z w ↦ by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hLip z w))
  obtain ⟨v_im, hv_im_ae, hv_im_n⟩ := hcomp_real (fun z ↦ (F z).im) (by simp [hF0])
    (Complex.continuous_im.comp hF_cont) (fun z w ↦ by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hLip z w))
  set v : H^{s}(ℝ) := v_re.toBessel + Complex.I • v_im.toBessel
  have hv_lp_eq : (inclusion hs0.le v).toLp =
      Complex.ofRealCLM.compLp v_re.toLp + Complex.I • Complex.ofRealCLM.compLp v_im.toLp := by
    apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 2))
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, map_add,
      Lp.toTemperedDistribution_smul]
    rw [toDistr_toLp_inclusion hs0.le v, toDistr_add, toDistr_smul,
      PaperLib.RealFracSobolev.toDistr_toBessel, PaperLib.RealFracSobolev.toDistr_toBessel]
  have hv_ae : ((inclusion hs0.le v).toLp : ℝ → ℂ) =ᵐ[volume] fun x ↦ F (u0 x) := by
    rw [hv_lp_eq]
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp v_re.toLp)
        (Complex.I • Complex.ofRealCLM.compLp v_im.toLp),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp v_im.toLp),
      Complex.ofRealCLM.coeFn_compLp v_re.toLp,
      Complex.ofRealCLM.coeFn_compLp v_im.toLp, hv_re_ae, hv_im_ae] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, h5, h6, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
  refine ⟨v, fun hs' x ↦ ?_, hv_ae, ?_⟩
  · have hae_c : (fun y ↦ toZeroAtInftyCLM hs' v y) =ᵐ[volume]
        fun y ↦ F (toZeroAtInftyCLM hs' u y) := by
      filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0.le v, hv_ae,
        inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0.le u] with y h1 h2 h3
      rw [← h1, h2, h3]
    exact congrFun ((Continuous.ae_eq_iff_eq volume (toZeroAtInftyCLM hs' v).continuous
      (hF_cont.comp (toZeroAtInftyCLM hs' u).continuous)).1 hae_c) x
  · calc ‖v‖ ≤ ‖v_re.toBessel‖ + ‖Complex.I • v_im.toBessel‖ := norm_add_le _ _
      _ = ‖v_re.toBessel‖ + ‖v_im.toBessel‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ 8 * Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * L * ‖u‖ := by linarith

/-- When `r ≥ 0` and `1 + 2|r| < 2s` on `ℝ`, the `L²` representative of `mulOfAbsLtCLM h u v`
agrees almost everywhere with `(x ↦ toZeroAtInftyCLM hs u x * (inclusion hr0 v).toLp x)`. -/
private theorem inclusion_mulOfAbsLtCLM_toLp_ae {s r : ℝ}
    (h : (Module.finrank ℝ ℝ : ℝ) + 2 * |r| < 2 * s) (hr0 : 0 ≤ r) (u : H^{s}(ℝ)) (v : H^{r}(ℝ)) :
    ((inclusion hr0 (mulOfAbsLtCLM h u v)).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ toZeroAtInftyCLM (by linarith [abs_nonneg r]) u x *
        (inclusion hr0 v).toLp x := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by linarith [abs_nonneg r]
  have hrs : r ≤ s := by
    rw [Module.finrank_self, Nat.cast_one, abs_of_nonneg hr0] at h; linarith
  have htoLp_cont : Continuous (fun w : H^{0}(ℝ) ↦ w.toLp) := by
    have heq : (fun w : H^{0}(ℝ) ↦ w.toLp) = ⇑(toLpₗᵢ ℝ ℂ 0 2) :=
      funext fun w ↦ (toLpₗᵢ_apply w).symm
    rw [heq]; exact (toLpₗᵢ ℝ ℂ 0 2).continuous
  have hL_cont : Continuous (fun w : H^{r}(ℝ) ↦ (inclusion hr0 (mulOfAbsLtCLM h u w)).toLp) :=
    (htoLp_cont.comp (inclusion hr0).continuous).comp (mulOfAbsLtCLM h u).continuous
  set u_inf : Lp ℂ ∞ (volume : Measure ℝ) := toLinftyCLM hs' u
  let R_map : H^{r}(ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun w ↦
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 u_inf (inclusion hr0 w).toLp
  have hR_cont : Continuous R_map :=
    ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 u_inf).continuous.comp
      (htoLp_cont.comp (inclusion hr0).continuous)
  have heq : (inclusion hr0 (mulOfAbsLtCLM h u v)).toLp = R_map v := by
    refine congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) (p := 2) r
      ENNReal.ofNat_ne_top).equalizer hL_cont hR_cont (funext fun ψ ↦ ?_)) v
    set ws : H^{s}(ℝ) := SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ
    have hinc : SchwartzMap.toBesselPotentialSpaceCLM r 2 ψ = inclusion hrs ws :=
      (inclusion_toBesselPotentialSpaceCLM hrs ψ).symm
    change (inclusion hr0 (mulOfAbsLtCLM h u (SchwartzMap.toBesselPotentialSpaceCLM r 2 ψ))).toLp =
      R_map (SchwartzMap.toBesselPotentialSpaceCLM r 2 ψ)
    rw [hinc, mulOfAbsLtCLM_inclusion h hrs u ws, inclusion_inclusion]
    refine Lp.ext ?_
    have hws_ae : ((inclusion hr0 (inclusion hrs ws)).toLp : ℝ → ℂ) =ᵐ[volume]
        (toZeroAtInftyCLM hs' ws : ℝ → ℂ) := by
      rw [inclusion_inclusion]
      exact inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' (by linarith : (0 : ℝ) ≤ s) ws
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' (by linarith : (0 : ℝ) ≤ s)
        (mulCLM hs' u ws),
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2) u_inf
        (inclusion hr0 (inclusion hrs ws)).toLp,
      coeFn_toLinftyCLM hs' u, hws_ae] with x h1 h2 h3 h4
    simp only [mul_apply'] at h2
    rw [h1, toZeroAtInftyCLM_mulCLM]
    change _ = ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 u_inf
      (inclusion hr0 (inclusion hrs ws)).toLp : ℝ → ℂ) x
    rw [holderL_apply_apply, h2, h3, h4]
  rw [heq]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2) u_inf
      (inclusion hr0 v).toLp, coeFn_toLinftyCLM hs' u] with x h1 h2
  simp only [mul_apply'] at h1
  change ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 u_inf (inclusion hr0 v).toLp : ℝ → ℂ)
    x = _
  rw [holderL_apply_apply, h1, h2]

/-- Smooth compactly-supported truncation of `F : ℂ → ℂ` equal to `F` on `closedBall 0 (R + 1)`
and supported in `ball 0 (R + 2)`. -/
private def smoothCutoffComp (F : ℂ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  let r₀ : ℝ := max R 0
  let χ : ContDiffBump (0 : ℂ) := ⟨r₀ + 1, r₀ + 2, by positivity, by linarith⟩
  (χ z : ℂ) * F z

private theorem smoothCutoffComp_eq_of_norm_le (F : ℂ → ℂ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R + 1) :
    smoothCutoffComp F R z = F z := by
  dsimp only [smoothCutoffComp]
  set r₀ : ℝ := max R 0
  set χ : ContDiffBump (0 : ℂ) := ⟨r₀ + 1, r₀ + 2, by positivity, by linarith⟩
  have hz' : z ∈ closedBall (0 : ℂ) χ.rIn := by
    rw [mem_closedBall_zero_iff]
    exact hz.trans (by dsimp [χ, r₀]; linarith [le_max_left R 0])
  rw [χ.one_of_mem_closedBall hz', Complex.ofReal_one, one_mul]

private theorem smoothCutoffComp_zero (F : ℂ → ℂ) (hF0 : F 0 = 0) (R : ℝ) :
    smoothCutoffComp F R 0 = 0 := by
  simp [smoothCutoffComp, hF0]

private theorem contDiff_smoothCutoffComp {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (R : ℝ) :
    ContDiff ℝ ∞ (smoothCutoffComp F R) := by
  unfold smoothCutoffComp
  set r₀ : ℝ := max R 0
  set χ : ContDiffBump (0 : ℂ) := ⟨r₀ + 1, r₀ + 2, by positivity, by linarith⟩
  exact (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hF

private theorem exists_lipschitz_smoothCutoffComp {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ z w : ℂ, ‖smoothCutoffComp F R z - smoothCutoffComp F R w‖ ≤ L * ‖z - w‖ := by
  set FR := smoothCutoffComp F R
  have hFR : ContDiff ℝ ∞ FR := contDiff_smoothCutoffComp hF R
  set r₀ : ℝ := max R 0
  have hsupp : ∀ z : ℂ, r₀ + 2 ≤ ‖z‖ → FR z = 0 := fun z hz ↦ by
    dsimp only [FR, smoothCutoffComp]
    set χ : ContDiffBump (0 : ℂ) := ⟨r₀ + 1, r₀ + 2, by positivity, by linarith⟩
    have h0 : χ z = 0 := χ.zero_of_le_dist (by simpa [χ] using hz)
    simp [h0]
  have hfderiv_cont : Continuous (fun z : ℂ ↦ fderiv ℝ FR z) :=
    (hFR.fderiv_right (m := 0) (by simp)).continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r₀ + 3)).exists_bound_of_continuousOn
    hfderiv_cont.continuousOn
  set L : ℝ := max B 0
  have hL0 : 0 ≤ L := le_max_right B 0
  have hbd : ∀ z : ℂ, ‖fderiv ℝ FR z‖ ≤ L := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) (r₀ + 3)
    · exact (hB z hz).trans (le_max_left B 0)
    · rw [mem_closedBall_zero_iff, not_le] at hz
      have hzero_ev : FR =ᶠ[𝓝 z] (fun _ : ℂ ↦ (0 : ℂ)) := by
        have hball : (closedBall (0 : ℂ) (r₀ + 2))ᶜ ∈ 𝓝 z :=
          isClosed_closedBall.isOpen_compl.mem_nhds (by
            rw [Set.mem_compl_iff, mem_closedBall_zero_iff]; linarith)
        filter_upwards [hball] with w hw
        rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
        exact hsupp w hw.le
      have hfd0 : fderiv ℝ FR z = 0 := by
        rw [hzero_ev.fderiv_eq, fderiv_const_apply]
      rw [hfd0, norm_zero]; exact hL0
  refine ⟨L, hL0, fun z w ↦ ?_⟩
  simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hFR.differentiable (by simp)) y) (fun y _ ↦ hbd y) (Set.mem_univ w)
    (Set.mem_univ z)

/-- Step-`1/4` induction proving existence and uniform `H^{s}(ℝ)` ball bounds for smooth
composition `F ∘ u` whenever `1/2 < s ≤ 1/2 + (n + 1)/4`. -/
private theorem exists_bessel_comp_smooth_aux :
    ∀ (n : ℕ) {s : ℝ}, 1 < 2 * s → s ≤ 1 / 2 + ((n : ℝ) + 1) / 4 →
      ∀ {F : ℂ → ℂ}, ContDiff ℝ ∞ F → F 0 = 0 → ∀ M : ℝ, 0 ≤ M →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H^{s}(ℝ)), ‖u‖ ≤ M →
        ∃ v : H^{s}(ℝ),
          (∀ (hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s), ∀ x : ℝ,
            toZeroAtInftyCLM hs' v x = F (toZeroAtInftyCLM hs' u x)) ∧
          ‖v‖ ≤ C * ‖u‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs hsn F hF hF0 M hM
    have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
      rw [Module.finrank_self, Nat.cast_one]; exact hs
    have hs0_pos : 0 < s := by linarith
    by_cases hs1 : s < 1
    · set R : ℝ := ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs'‖ * M
      obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_smoothCutoffComp hF R
      set C : ℝ := 8 * Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * L
      refine ⟨C, by positivity, fun u huM ↦ ?_⟩
      obtain ⟨v, hv_eval, _, hv_norm⟩ :=
        exists_bessel_comp_lipschitz hs0_pos hs1 hL0 (smoothCutoffComp_zero F hF0 R) hLip u
      refine ⟨v, fun hs'' x ↦ ?_, hv_norm⟩
      have hpt_norm : ‖toZeroAtInftyCLM hs'' u x‖ ≤ R + 1 := by
        have h1 : ‖toZeroAtInftyCLM hs'' u x‖ ≤ ‖toZeroAtInftyCLM hs'' u‖ := by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs'' u).toBCF x
        have h2 : ‖toZeroAtInftyCLM hs'' u‖ ≤ R := by
          calc ‖toZeroAtInftyCLM hs'' u‖
              ≤ ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs'‖ * ‖u‖ :=
                (toZeroAtInftyCLM hs').le_opNorm u
            _ ≤ ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs'‖ * M := by gcongr
        linarith
      rw [hv_eval hs'' x, smoothCutoffComp_eq_of_norm_le F hpt_norm]
    · push Not at hs1
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
        subst hn0
        norm_num at hsn
        linarith
      let m : ℕ := n - 1
      have hm_lt : m < n := Nat.sub_lt hn_pos zero_lt_one
      let r : ℝ := s - 1 / 4
      have hr : 1 < 2 * r := by dsimp only [r]; linarith
      have hr' : (Module.finrank ℝ ℝ : ℝ) < 2 * r := by
        rw [Module.finrank_self, Nat.cast_one]; exact hr
      have hrs : r ≤ s := by dsimp only [r]; linarith
      have hr_bound : r ≤ 1 / 2 + ((m : ℝ) + 1) / 4 := by
        have hmn : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn_pos
        dsimp only [r]; rw [hmn]; linarith
      have hmul_cond : (Module.finrank ℝ ℝ : ℝ) + 2 * |s - 1| < 2 * r := by
        rw [Module.finrank_self, Nat.cast_one, abs_of_nonneg (by linarith : 0 ≤ s - 1)]
        dsimp only [r]; linarith
      set R : ℝ := ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs'‖ * M
      let FR : ℂ → ℂ := smoothCutoffComp F R
      have hFR : ContDiff ℝ ∞ FR := contDiff_smoothCutoffComp hF R
      have hFR0 : FR 0 = 0 := smoothCutoffComp_zero F hF0 R
      obtain ⟨L₀, hL₀0, hFR_Lip⟩ := exists_lipschitz_smoothCutoffComp hF R
      have hFR_norm : ∀ z : ℂ, ‖FR z‖ ≤ L₀ * ‖z‖ := fun z ↦ by
        simpa [FR, hFR0] using hFR_Lip z 0
      let G₁ : ℂ → ℂ := fun z ↦ fderiv ℝ FR z 1 - fderiv ℝ FR 0 1
      let G₂ : ℂ → ℂ := fun z ↦ fderiv ℝ FR z Complex.I - fderiv ℝ FR 0 Complex.I
      have hG₁_smooth : ContDiff ℝ ∞ G₁ :=
        ((hFR.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
      have hG₂_smooth : ContDiff ℝ ∞ G₂ :=
        ((hFR.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub contDiff_const
      have hG₁0 : G₁ 0 = 0 := sub_self _
      have hG₂0 : G₂ 0 = 0 := sub_self _
      obtain ⟨C₁, hC₁0, hIH₁⟩ := ih m hm_lt hr hr_bound hG₁_smooth hG₁0 M hM
      obtain ⟨C₂, hC₂0, hIH₂⟩ := ih m hm_lt hr hr_bound hG₂_smooth hG₂0 M hM
      set Kmul : ℝ := ‖mulOfAbsLtCLM hmul_cond‖
      set c₁₀ : ℂ := fderiv ℝ FR 0 1
      set c₂₀ : ℂ := fderiv ℝ FR 0 Complex.I
      set C_deriv : ℝ := ‖c₁₀‖ + ‖c₂₀‖ + Kmul * (C₁ + C₂) * M
      set C_tot : ℝ := 2 ^ (s / 2) * (L₀ + C_deriv * ‖derivCLM (F := ℂ) s‖)
      refine ⟨C_tot, by positivity, fun u huM ↦ ?_⟩
      have hurM : ‖inclusion hrs u‖ ≤ M := (norm_inclusion_apply_le hrs u).trans huM
      obtain ⟨g₁, hg₁_eval, hg₁_norm⟩ := hIH₁ (inclusion hrs u) hurM
      obtain ⟨g₂, hg₂_eval, hg₂_norm⟩ := hIH₂ (inclusion hrs u) hurM
      set ux_re : H^{s - 1}(ℝ) := realPartRCLM (s - 1) (derivCLM s u)
      set ux_im : H^{s - 1}(ℝ) := imagPartRCLM (s - 1) (derivCLM s u)
      set w : H^{s - 1}(ℝ) :=
        c₁₀ • ux_re + mulOfAbsLtCLM hmul_cond g₁ ux_re +
        c₂₀ • ux_im + mulOfAbsLtCLM hmul_cond g₂ ux_im
      have hux_re_le : ‖ux_re‖ ≤ ‖derivCLM s u‖ := norm_realPartRCLM_apply_le _ _
      have hux_im_le : ‖ux_im‖ ≤ ‖derivCLM s u‖ := norm_imagPartRCLM_apply_le _ _
      have hg₁_M : ‖g₁‖ ≤ C₁ * M :=
        hg₁_norm.trans (mul_le_mul_of_nonneg_left hurM hC₁0)
      have hg₂_M : ‖g₂‖ ≤ C₂ * M :=
        hg₂_norm.trans (mul_le_mul_of_nonneg_left hurM hC₂0)
      have hw_norm : ‖w‖ ≤ C_deriv * ‖derivCLM s u‖ := by
        have h_t1 : ‖c₁₀ • ux_re‖ ≤ ‖c₁₀‖ * ‖derivCLM s u‖ := by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left hux_re_le (norm_nonneg _)
        have h_t2 : ‖mulOfAbsLtCLM hmul_cond g₁ ux_re‖ ≤ Kmul * (C₁ * M) * ‖derivCLM s u‖ := by
          calc ‖mulOfAbsLtCLM hmul_cond g₁ ux_re‖
              ≤ Kmul * ‖g₁‖ * ‖ux_re‖ := (mulOfAbsLtCLM hmul_cond).le_opNorm₂ g₁ ux_re
            _ ≤ Kmul * (C₁ * M) * ‖derivCLM s u‖ := by gcongr
        have h_t3 : ‖c₂₀ • ux_im‖ ≤ ‖c₂₀‖ * ‖derivCLM s u‖ := by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left hux_im_le (norm_nonneg _)
        have h_t4 : ‖mulOfAbsLtCLM hmul_cond g₂ ux_im‖ ≤ Kmul * (C₂ * M) * ‖derivCLM s u‖ := by
          calc ‖mulOfAbsLtCLM hmul_cond g₂ ux_im‖
              ≤ Kmul * ‖g₂‖ * ‖ux_im‖ := (mulOfAbsLtCLM hmul_cond).le_opNorm₂ g₂ ux_im
            _ ≤ Kmul * (C₂ * M) * ‖derivCLM s u‖ := by gcongr
        have htri : ‖w‖ ≤ ‖c₁₀ • ux_re‖ + ‖mulOfAbsLtCLM hmul_cond g₁ ux_re‖ +
            ‖c₂₀ • ux_im‖ + ‖mulOfAbsLtCLM hmul_cond g₂ ux_im‖ := by
          calc ‖w‖ ≤ ‖c₁₀ • ux_re + mulOfAbsLtCLM hmul_cond g₁ ux_re + c₂₀ • ux_im‖ +
                ‖mulOfAbsLtCLM hmul_cond g₂ ux_im‖ := norm_add_le _ _
            _ ≤ ‖c₁₀ • ux_re + mulOfAbsLtCLM hmul_cond g₁ ux_re‖ + ‖c₂₀ • ux_im‖ +
                ‖mulOfAbsLtCLM hmul_cond g₂ ux_im‖ := by gcongr; exact norm_add_le _ _
            _ ≤ ‖c₁₀ • ux_re‖ + ‖mulOfAbsLtCLM hmul_cond g₁ ux_re‖ + ‖c₂₀ • ux_im‖ +
                ‖mulOfAbsLtCLM hmul_cond g₂ ux_im‖ := by gcongr; exact norm_add_le _ _
        calc ‖w‖ ≤ ‖c₁₀‖ * ‖derivCLM s u‖ + Kmul * (C₁ * M) * ‖derivCLM s u‖ +
              ‖c₂₀‖ * ‖derivCLM s u‖ + Kmul * (C₂ * M) * ‖derivCLM s u‖ := by linarith
          _ = C_deriv * ‖derivCLM s u‖ := by dsimp [C_deriv]; ring
      have hs0 : (0 : ℝ) ≤ s := by linarith
      have hs10 : (0 : ℝ) ≤ s - 1 := by linarith
      let u_c : ℝ → ℂ := ⇑(toZeroAtInftyCLM hs' u)
      have hu_c_cont : Continuous u_c := (toZeroAtInftyCLM hs' u).continuous
      have hFR_meas : AEStronglyMeasurable (fun x : ℝ ↦ FR (u_c x)) volume :=
        (hFR.continuous.comp hu_c_cont).aestronglyMeasurable
      have hFR_memLp : MemLp (fun x : ℝ ↦ FR (u_c x)) 2 volume := by
        refine ((Lp.memLp (inclusion hs0 u).toLp).norm.const_mul L₀).mono hFR_meas ?_
        filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 u] with x hx
        rw [Real.norm_of_nonneg (by positivity), hx]
        exact hFR_norm (u_c x)
      set f : Lp ℂ 2 (volume : Measure ℝ) := hFR_memLp.toLp _
      have hf_norm : ‖f‖ ≤ L₀ * ‖u‖ := by
        have hf_u0 : ‖f‖ ≤ L₀ * ‖(inclusion hs0 u).toLp‖ := by
          rw [Lp.norm_toLp]
          refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
          calc eLpNorm (fun x ↦ FR (u_c x)) 2 volume
              ≤ eLpNorm (fun x : ℝ ↦ L₀ * ‖(inclusion hs0 u).toLp x‖) 2 volume :=
                eLpNorm_mono_eNorm_ae hFR_meas
                  ((inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 u).mono fun x hx ↦ by
                    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity), hx]
                    exact ENNReal.ofReal_le_ofReal (hFR_norm (u_c x)))
            _ = ENNReal.ofReal L₀ *
                  eLpNorm (fun x : ℝ ↦ ‖(inclusion hs0 u).toLp x‖) 2 volume := by
                have hc := eLpNorm_const_smul L₀ (fun x : ℝ ↦ ‖(inclusion hs0 u).toLp x‖)
                  (p := 2) (μ := (volume : Measure ℝ))
                simpa [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal hL₀0] using hc
            _ = ENNReal.ofReal (L₀ * ‖(inclusion hs0 u).toLp‖) := by
                rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _), ENNReal.ofReal_mul hL₀0,
                  ofReal_norm, ← Lp.eNorm_def]
        exact hf_u0.trans (mul_le_mul_of_nonneg_left
          (by rw [norm_toLp_eq]; exact norm_inclusion_apply_le hs0 u) hL₀0)
      have hw_uc := (hasWeakFDerivOn_toZeroAtInftyCLM hs1 u).contDiff_comp
        hu_c_cont.continuousOn (hFR.of_le (by simp))
      have hw_line1 := hw_uc.hasWeakLineDerivOn (1 : ℝ)
      have hre_ux_ae : ((inclusion hs10 ux_re).toLp : ℝ → ℂ) =ᵐ[volume]
          fun x ↦ (((inclusion hs10 (derivCLM s u)).toLp x).re : ℂ) := by
        dsimp only [ux_re]
        rw [realPartRCLM_apply_eq, map_smul, map_add, toLp_smul, toLp_add,
          toLp_inclusion_complexConjRCLM hs10]
        set d0 := (inclusion hs10 (derivCLM s u)).toLp
        filter_upwards [Lp.coeFn_smul ((2⁻¹ : ℝ) : ℂ) (d0 + star d0),
          Lp.coeFn_add d0 (star d0), Lp.coeFn_star d0] with x h1 h2 h3
        rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.star_apply, smul_eq_mul, Complex.star_def]
        apply Complex.ext <;> simp; ring
      have him_ux_ae : ((inclusion hs10 ux_im).toLp : ℝ → ℂ) =ᵐ[volume]
          fun x ↦ (((inclusion hs10 (derivCLM s u)).toLp x).im : ℂ) := by
        dsimp only [ux_im]
        rw [imagPartRCLM_apply_eq, map_smul, map_smul, map_sub, toLp_smul, toLp_smul, toLp_sub,
          toLp_inclusion_complexConjRCLM hs10]
        set d0 := (inclusion hs10 (derivCLM s u)).toLp
        filter_upwards [Lp.coeFn_smul ((-(2⁻¹ : ℝ) : ℝ) : ℂ) (Complex.I • (d0 - star d0)),
          Lp.coeFn_smul Complex.I (d0 - star d0),
          Lp.coeFn_sub d0 (star d0), Lp.coeFn_star d0] with x h1 h2 h3 h4
        rw [h1, Pi.smul_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, Pi.star_apply,
          smul_eq_mul, smul_eq_mul, Complex.star_def]
        apply Complex.ext <;> simp; ring
      have hw_ae_eq : (fun x : ℝ ↦
          ((fderiv ℝ FR (u_c x)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight
            ((inclusion hs10 (derivCLM s u)).toLp x))) 1) =ᵐ[volume]
          ((inclusion hs10 w).toLp : ℝ → ℂ) := by
        have h_w_lp : (inclusion hs10 w).toLp =
            c₁₀ • (inclusion hs10 ux_re).toLp +
              (inclusion hs10 (mulOfAbsLtCLM hmul_cond g₁ ux_re)).toLp +
              c₂₀ • (inclusion hs10 ux_im).toLp +
              (inclusion hs10 (mulOfAbsLtCLM hmul_cond g₂ ux_im)).toLp := by
          dsimp only [w]; simp only [map_add, map_smul, toLp_add, toLp_smul]
        rw [h_w_lp]
        set A1 := c₁₀ • (inclusion hs10 ux_re).toLp
        set A2 := (inclusion hs10 (mulOfAbsLtCLM hmul_cond g₁ ux_re)).toLp
        set A3 := c₂₀ • (inclusion hs10 ux_im).toLp
        set A4 := (inclusion hs10 (mulOfAbsLtCLM hmul_cond g₂ ux_im)).toLp
        filter_upwards [Lp.coeFn_add (A1 + A2 + A3) A4, Lp.coeFn_add (A1 + A2) A3,
          Lp.coeFn_add A1 A2, Lp.coeFn_smul c₁₀ (inclusion hs10 ux_re).toLp,
          Lp.coeFn_smul c₂₀ (inclusion hs10 ux_im).toLp,
          inclusion_mulOfAbsLtCLM_toLp_ae hmul_cond hs10 g₁ ux_re,
          inclusion_mulOfAbsLtCLM_toLp_ae hmul_cond hs10 g₂ ux_im,
          hre_ux_ae, him_ux_ae] with x ha1 ha2 ha3 hs_1 hs_2 hm1 hm2 hre him
        rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hs_1, Pi.smul_apply,
          hs_2, Pi.smul_apply, hm1, hm2, hre, him, smul_eq_mul, smul_eq_mul]
        have hg₁_x : toZeroAtInftyCLM hr' g₁ x = G₁ (u_c x) := by
          rw [hg₁_eval hr' x, toZeroAtInftyCLM_inclusion hr' hrs u]
        have hg₂_x : toZeroAtInftyCLM hr' g₂ x = G₂ (u_c x) := by
          rw [hg₂_eval hr' x, toZeroAtInftyCLM_inclusion hr' hrs u]
        rw [hg₁_x, hg₂_x]
        set dz : ℂ := (inclusion hs10 (derivCLM s u)).toLp x
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, one_smul]
        have hdz_decomp : dz = dz.re • (1 : ℂ) + dz.im • Complex.I := by
          simp [Complex.real_smul]
        conv_lhs => rw [hdz_decomp]
        rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
        dsimp only [G₁, G₂, c₁₀, c₂₀]
        ring
      have hweak_f : TauCeti.HasWeakLineDerivOn volume ⊤ f (inclusion hs10 w).toLp (1 : ℝ) :=
        (hw_line1.congr_ae (by
          rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
          exact hFR_memLp.coeFn_toLp.symm)).congr_ae_deriv
          (by rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]; exact hw_ae_eq)
      obtain ⟨v, hv_d, _, hv_n⟩ := exists_bessel_of_hasWeakLineDerivOn hs1 hweak_f
      refine ⟨v, fun hs'' x ↦ ?_, ?_⟩
      · have hpt_norm : ‖toZeroAtInftyCLM hs'' u x‖ ≤ R + 1 := by
          have h1 : ‖toZeroAtInftyCLM hs'' u x‖ ≤ ‖toZeroAtInftyCLM hs'' u‖ := by
            rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs'' u).toBCF x
          have h2 : ‖toZeroAtInftyCLM hs'' u‖ ≤ R := by
            calc ‖toZeroAtInftyCLM hs'' u‖
                ≤ ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs'‖ * ‖u‖ :=
                  (toZeroAtInftyCLM hs').le_opNorm u
              _ ≤ ‖toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs'‖ * M := by gcongr
          linarith
        have hv_lp : (inclusion hs0 v).toLp = f := by
          apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
            (μ := (volume : Measure ℝ)) (p := 2))
          simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
          rw [toDistr_toLp_inclusion hs0 v, hv_d]
        have hf_ae : ((inclusion hs0 v).toLp : ℝ → ℂ) =ᵐ[volume] fun y ↦ FR (u_c y) := by
          rw [hv_lp]; exact hFR_memLp.coeFn_toLp
        have hae_c : (fun y ↦ toZeroAtInftyCLM hs'' v y) =ᵐ[volume]
            fun y ↦ FR (toZeroAtInftyCLM hs'' u y) := by
          filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs'' hs0 v, hf_ae] with y h1 h2
          rw [← h1, h2]
        have hv_FR : toZeroAtInftyCLM hs'' v x = FR (toZeroAtInftyCLM hs'' u x) :=
          congrFun ((Continuous.ae_eq_iff_eq volume (toZeroAtInftyCLM hs'' v).continuous
            (hFR.continuous.comp (toZeroAtInftyCLM hs'' u).continuous)).1 hae_c) x
        rw [hv_FR]
        exact smoothCutoffComp_eq_of_norm_le F hpt_norm
      · have hd_le : ‖derivCLM s u‖ ≤ ‖derivCLM (F := ℂ) s‖ * ‖u‖ :=
          (derivCLM (F := ℂ) s).le_opNorm u
        have hC_deriv0 : 0 ≤ C_deriv := by
          dsimp only [C_deriv]; positivity
        calc ‖v‖ ≤ 2 ^ (s / 2) * (‖f‖ + ‖w‖) := hv_n
          _ ≤ 2 ^ (s / 2) * (L₀ * ‖u‖ + C_deriv * ‖derivCLM s u‖) := by gcongr
          _ ≤ 2 ^ (s / 2) * (L₀ * ‖u‖ + C_deriv * (‖derivCLM (F := ℂ) s‖ * ‖u‖)) := by gcongr
          _ = C_tot * ‖u‖ := by dsimp only [C_tot]; ring

/-- Existence and uniform `H^{s}(ℝ)` ball bound for smooth composition `F ∘ u` (`s > 1/2`). -/
private theorem exists_bessel_comp_smooth {s : ℝ} (hs : 1 < 2 * s)
    {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H^{s}(ℝ)), ‖u‖ ≤ M →
      ∃ v : H^{s}(ℝ),
        (∀ (hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s), ∀ x : ℝ,
          toZeroAtInftyCLM hs' v x = F (toZeroAtInftyCLM hs' u x)) ∧
        ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (4 * s)
  refine exists_bessel_comp_smooth_aux n hs ?_ hF hF0 M hM
  linarith

/-- **Smooth real-differentiable composition `F ∘ u` on `H^{s}(ℝ)`** (`s > 1/2`):
for any `C^∞` map `F : ℂ → ℂ` (`ContDiff ℝ ∞ F`) with `F 0 = 0` and any `u ∈ H^{s}(ℝ)`,
`compSmooth hs F hF hF0 u` is the unique element of `H^{s}(ℝ)` whose continuous representative
equals `x ↦ F (toZeroAtInftyCLM _ u x)`. -/
def compSmooth {s : ℝ} (hs : 1 < 2 * s) (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (u : H^{s}(ℝ)) : H^{s}(ℝ) :=
  (exists_bessel_comp_smooth hs hF hF0 ‖u‖ (norm_nonneg u) |>.choose_spec.2 u le_rfl).choose

/-- Pointwise evaluation of `compSmooth`: `toZeroAtInftyCLM` of `compSmooth` is `F ∘ u`. -/
@[simp]
theorem toZeroAtInftyCLM_compSmooth {s : ℝ} (hs : 1 < 2 * s)
    (hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s) (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hF0 : F 0 = 0) (u : H^{s}(ℝ)) (x : ℝ) :
    toZeroAtInftyCLM hs' (compSmooth hs F hF hF0 u) x = F (toZeroAtInftyCLM hs' u x) :=
  (exists_bessel_comp_smooth hs hF hF0 ‖u‖ (norm_nonneg u) |>.choose_spec.2 u
    le_rfl).choose_spec.1 hs' x

@[simp]
theorem compSmooth_zero {s : ℝ} (hs : 1 < 2 * s) (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hF0 : F 0 = 0) : compSmooth hs F hF hF0 0 = 0 := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  apply toZeroAtInftyCLM_injective hs'
  ext x
  simp [toZeroAtInftyCLM_compSmooth, hF0]

/-- Compatibility of `compSmooth` with Sobolev `inclusion`. -/
theorem inclusion_compSmooth {r s : ℝ} (hr : 1 < 2 * r) (hrs : r ≤ s)
    (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (u : H^{s}(ℝ)) :
    inclusion hrs (compSmooth (by linarith) F hF hF0 u) =
      compSmooth hr F hF hF0 (inclusion hrs u) := by
  have hr' : (Module.finrank ℝ ℝ : ℝ) < 2 * r := by rw [Module.finrank_self, Nat.cast_one]; exact hr
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by linarith
  apply toZeroAtInftyCLM_injective hr'
  ext x
  rw [toZeroAtInftyCLM_inclusion hr' hrs, toZeroAtInftyCLM_compSmooth, toZeroAtInftyCLM_compSmooth,
    toZeroAtInftyCLM_inclusion hr' hrs]

/-- **Uniform `H^{s}(ℝ)` bound for `compSmooth` on bounded balls**: for every `M ≥ 0`, there exists
`C ≥ 0` such that `‖compSmooth hs F hF hF0 u‖ ≤ C * ‖u‖` whenever `‖u‖ ≤ M`. -/
theorem exists_norm_compSmooth_le {s : ℝ} (hs : 1 < 2 * s) (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hF0 : F 0 = 0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{s}(ℝ), ‖u‖ ≤ M → ‖compSmooth hs F hF hF0 u‖ ≤ C * ‖u‖ := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  obtain ⟨C, hC0, hC⟩ := exists_bessel_comp_smooth hs hF hF0 M hM
  refine ⟨C, hC0, fun u huM ↦ ?_⟩
  obtain ⟨v, hv_eval, hv_norm⟩ := hC u huM
  have heq : compSmooth hs F hF hF0 u = v := by
    apply toZeroAtInftyCLM_injective hs'
    ext x
    rw [toZeroAtInftyCLM_compSmooth, hv_eval hs' x]
  rwa [heq]

/-- Preservation of real-valuedness under `compSmooth` when `F` maps real inputs to real outputs. -/
theorem IsRealValued.compSmooth {s : ℝ} (hs : 1 < 2 * s) {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hF0 : F 0 = 0) (hF_real : ∀ x : ℝ, (F x).im = 0) {u : H^{s}(ℝ)} (hu : u.IsRealValued) :
    (BesselPotentialSpace.compSmooth hs F hF hF0 u).IsRealValued := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; exact hs
  rw [isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs'] at hu ⊢
  intro x
  rw [toZeroAtInftyCLM_compSmooth]
  have hz : toZeroAtInftyCLM hs' u x = ((toZeroAtInftyCLM hs' u x).re : ℂ) :=
    Complex.ext rfl (by simp [hu x])
  rw [hz]
  exact hF_real _

end SmoothComposition

end BesselPotentialSpace
