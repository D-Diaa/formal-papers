module

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis

import PaperLib.Analysis.Gabor.FractionalFourier
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The π-Normalized Bargmann Transform and Phase-Space Symmetries

This module develops phase-space properties of the `π`-normalized Bargmann–Segal–Fock space
`_root_.Complex.BargmannFockSpace Real.pi` and the unitary `π`-Bargmann transform
`Gabor.bargmannTransformPi` on `L²(ℝ, ℂ)` following Gröchenig's isotropic time-frequency
normalization (`α = π`), with all results proved under standard Lean axioms:
1. **Planar Gaussian measure and Fock space at `α = π`**: specializes the Bargmann–Fock norm,
   inner product, Cauchy–Schwarz integral estimate, reproducing growth bounds, and orthonormal
   monomials to the unweighted Gaussian density `exp (-π ‖z‖²)` on `ℂ`.
2. **`2π`-scaled Hermite basis and Weyl covariance of `Gabor.bargmannTransformPi`**: builds on
   `Gabor.bargmannTransformPi_twoPiHermiteFunctionLp` and
   `Gabor.bargmannTransformPi_timeFreqShiftLp` (`PaperLib.Analysis.Gabor.FractionalFourier`)
   to show that `Gabor.bargmannTransformPi` maps `TauCeti.twoPiHermiteHilbertBasis ℂ k` onto
   `Complex.fockMonomial Real.pi k` and intertwines translations `Gabor.translateLp` and
   modulations `Gabor.modulateLp` with Weyl translations `Complex.weylTranslation Real.pi`.
3. **Unitary phase rotations, Fourier 90° rotation, reflection, and Weyl intertwining**:
   constructs unitary phase rotations `PaperLib.Complex.fockRotatePi u hu` on
   `_root_.Complex.BargmannFockSpace Real.pi`, proves that the unitary Fourier transform
   `Lp.fourierTransformₗᵢ ℝ ℂ` intertwines with `-90°` rotation `z ↦ -i z` (and its inverse with
   `z ↦ i z`, reflection with `z ↦ -z`), and computes the exact Fourier action on
   Weyl-translated Fock monomials.
4. **Half-line Cauchy–Schwarz Gaussian tail bounds**: proves sharp Gaussian tail bounds on
   `exp (-π ‖z‖²) ‖Gabor.bargmannTransformPi g z‖²` for functions `g ∈ L²(ℝ, ℂ)` supported on
   right rays `[a, ∞)` or left rays `(-∞, a]`.

## Main definitions

- `PaperLib.Complex.fockRotatePi`

## Main results

- `PaperLib.Complex.gaussianPlanarDensity_pi_apply`,
  `PaperLib.Complex.integrable_gaussianPlanarMeasure_pi_iff`,
  `PaperLib.Complex.integral_gaussianPlanarMeasure_pi`,
  `PaperLib.Complex.BargmannFockSpace.integrable_norm_sq_mul_exp_pi`,
  `PaperLib.Complex.BargmannFockSpace.norm_sq_pi`,
  `PaperLib.Complex.BargmannFockSpace.integrable_conj_mul_exp_pi`,
  `PaperLib.Complex.BargmannFockSpace.integrable_norm_mul_norm_mul_exp_pi`,
  `PaperLib.Complex.BargmannFockSpace.inner_pi`,
  `PaperLib.Complex.BargmannFockSpace.norm_inner_le_integral_pi`,
  `PaperLib.Complex.BargmannFockSpace.norm_apply_le_pi`,
  `PaperLib.Complex.BargmannFockSpace.norm_apply_mul_exp_le`,
  `PaperLib.Complex.BargmannFockSpace.norm_apply_mul_exp_le_pi`,
  `PaperLib.Complex.fockMonomial_pi_apply`
- `PaperLib.Gabor.bargmannTransformPi_twoPiHermiteHilbertBasis`,
  `PaperLib.Gabor.bargmannTransformPi_symm_fockMonomial`,
  `PaperLib.Gabor.bargmannTransformPi_translateLp`,
  `PaperLib.Gabor.bargmannTransformPi_modulateLp`
- `PaperLib.Complex.fockRotatePi_def`, `PaperLib.Complex.fockRotatePi_apply`,
  `PaperLib.Complex.fockRotatePi_symm`, `PaperLib.Complex.fockRotatePi_symm_apply`,
  `PaperLib.Complex.fockRotatePi_one`, `PaperLib.Complex.fockRotatePi_trans`,
  `PaperLib.Complex.fockRotatePi_fockMonomial`,
  `PaperLib.Complex.fockRotatePi_weylTranslation`,
  `PaperLib.Complex.fockRotatePi_neg_I_weylTranslation_fockMonomial`,
  `PaperLib.Complex.fockRotatePi_I_weylTranslation_fockMonomial`,
  `PaperLib.Gabor.bargmannTransformPi_fourier_eq_fockRotatePi`,
  `PaperLib.Gabor.bargmannTransformPi_fourier`,
  `PaperLib.Gabor.bargmannTransformPi_fourier_symm_eq_fockRotatePi`,
  `PaperLib.Gabor.bargmannTransformPi_fourier_symm`,
  `PaperLib.Gabor.bargmannTransformPi_reflection_eq_fockRotatePi`,
  `PaperLib.Gabor.bargmannTransformPi_reflection`,
  `PaperLib.Gabor.fourier_bargmannTransformPi_symm_weylTranslation_fockMonomial`,
  `PaperLib.Gabor.fourier_symm_bargmannTransformPi_symm_weylTranslation_fockMonomial`
- `PaperLib.Complex.integrable_exp_neg_two_pi_sq`,
  `PaperLib.Gabor.exp_mul_norm_bargmannTransformPi_sq_le_of_ae_zero_lt`,
  `PaperLib.Gabor.exp_mul_norm_bargmannTransformPi_sq_le_of_ae_zero_gt`

## References

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001.
  DOI: 10.1007/978-1-4612-0003-1.
- G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton University Press, 1989.
  DOI: 10.1515/9781400882427.
- A. J. E. M. Janssen, *Bargmann transform, Zak transform, and coherent states*,
  J. Math. Phys. 23 (1982), no. 5, 720–731. DOI: 10.1063/1.525426.
- I. Daubechies, *Time-frequency localization operators: a geometric phase space approach*,
  IEEE Trans. Inform. Theory 34 (1988), no. 4, 605–612. DOI: 10.1109/18.9761.
-/

public noncomputable section

open MeasureTheory Filter Metric Set Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate FourierTransform

namespace PaperLib.Complex

open _root_.Complex _root_.Complex.BargmannFockSpace

/-! ### 1. Planar Gaussian Measure and Fock Space at `α = Real.pi` -/

/-- At `α = π`, the planar Gaussian Radon–Nikodym density simplifies to `exp (-π * ‖z‖ ^ 2)`. -/
theorem gaussianPlanarDensity_pi_apply (z : ℂ) :
    gaussianPlanarDensity Real.pi z = ENNReal.ofReal (Real.exp (-Real.pi * ‖z‖ ^ 2)) := by
  rw [gaussianPlanarDensity_apply, div_self Real.pi_ne_zero, one_mul]

/-- Integrability against `gaussianPlanarMeasure Real.pi` in terms of planar Lebesgue `volume`. -/
theorem integrable_gaussianPlanarMeasure_pi_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E} :
    Integrable f (gaussianPlanarMeasure Real.pi) ↔
      Integrable (fun z : ℂ ↦ Real.exp (-Real.pi * ‖z‖ ^ 2) • f z) (volume : Measure ℂ) := by
  rw [integrable_gaussianPlanarMeasure_iff Real.pi_pos.le]
  simp_rw [div_self Real.pi_ne_zero, one_mul]

/-- Bochner integral against `gaussianPlanarMeasure Real.pi` with respect to planar `volume`. -/
theorem integral_gaussianPlanarMeasure_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) :
    (∫ z, f z ∂gaussianPlanarMeasure Real.pi) =
      ∫ z : ℂ, Real.exp (-Real.pi * ‖z‖ ^ 2) • f z := by
  rw [integral_gaussianPlanarMeasure Real.pi_pos.le]
  simp_rw [div_self Real.pi_ne_zero, one_mul]

namespace BargmannFockSpace

/-- Planar Lebesgue integrability of `z ↦ ‖F z‖ ^ 2 * exp (-π * ‖z‖ ^ 2)` for
`F : _root_.Complex.BargmannFockSpace Real.pi`. -/
theorem integrable_norm_sq_mul_exp_pi (F : _root_.Complex.BargmannFockSpace Real.pi) :
    Integrable (fun z : ℂ ↦ ‖F z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)) (volume : Measure ℂ) :=
  ((integrable_gaussianPlanarMeasure_pi_iff).mp F.integrable_norm_sq).congr
    (.of_forall fun _ ↦ mul_comm _ _)

/-- Exact unweighted-exponential planar integral formula for the squared norm on
`_root_.Complex.BargmannFockSpace Real.pi`. -/
theorem norm_sq_pi (F : _root_.Complex.BargmannFockSpace Real.pi) :
    ‖F‖ ^ 2 = ∫ z : ℂ, ‖F z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) := by
  rw [F.norm_sq_eq_integral, integral_gaussianPlanarMeasure_pi]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

/-- Planar Lebesgue integrability of `z ↦ conj (F z) * G z * exp (-π * ‖z‖ ^ 2)` for
`F, G : _root_.Complex.BargmannFockSpace Real.pi`. -/
theorem integrable_conj_mul_exp_pi (F G : _root_.Complex.BargmannFockSpace Real.pi) :
    Integrable (fun z : ℂ ↦ conj (F z) * G z * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ))
      (volume : Measure ℂ) := by
  refine ((integrable_gaussianPlanarMeasure_pi_iff).mp (F.integrable_conj_mul G)).congr
    (.of_forall fun z ↦ ?_)
  dsimp only; rw [_root_.Complex.real_smul, mul_comm]

/-- Planar Lebesgue integrability of `z ↦ ‖F z‖ * ‖G z‖ * exp (-π * ‖z‖ ^ 2)` for
`F, G : _root_.Complex.BargmannFockSpace Real.pi`. -/
theorem integrable_norm_mul_norm_mul_exp_pi (F G : _root_.Complex.BargmannFockSpace Real.pi) :
    Integrable (fun z : ℂ ↦ ‖F z‖ * ‖G z‖ * Real.exp (-Real.pi * ‖z‖ ^ 2))
      (volume : Measure ℂ) := by
  refine (integrable_conj_mul_exp_pi F G).norm.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_mul, norm_mul, RCLike.norm_conj, _root_.Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Exact unweighted-exponential planar integral formula for the inner product on
`_root_.Complex.BargmannFockSpace Real.pi`. -/
theorem inner_pi (F G : _root_.Complex.BargmannFockSpace Real.pi) :
    ⟪F, G⟫_ℂ = ∫ z : ℂ, conj (F z) * G z * (Real.exp (-Real.pi * ‖z‖ ^ 2) : ℂ) := by
  rw [F.inner_eq_integral G, integral_gaussianPlanarMeasure_pi]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; rw [_root_.Complex.real_smul, mul_comm]

/-- Modulus bound for the inner product on `_root_.Complex.BargmannFockSpace Real.pi` against the
planar Gaussian weight `exp (-π * ‖z‖ ^ 2)`. -/
theorem norm_inner_le_integral_pi (F G : _root_.Complex.BargmannFockSpace Real.pi) :
    ‖⟪F, G⟫_ℂ‖ ≤ ∫ z : ℂ, ‖F z‖ * ‖G z‖ * Real.exp (-Real.pi * ‖z‖ ^ 2) := by
  rw [inner_pi F G]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun z ↦ ?_))
  dsimp only
  rw [norm_mul, norm_mul, RCLike.norm_conj, _root_.Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Pointwise reproducing growth bound `‖F z‖ ≤ exp (π / 2 * ‖z‖ ^ 2) * ‖F‖` on
`_root_.Complex.BargmannFockSpace Real.pi`. -/
theorem norm_apply_le_pi (F : _root_.Complex.BargmannFockSpace Real.pi) (z : ℂ) :
    ‖F z‖ ≤ Real.exp (Real.pi / 2 * ‖z‖ ^ 2) * ‖F‖ := F.norm_apply_le z

/-- Weighted pointwise reproducing bound `‖F z‖ * exp (-(α / 2) * ‖z‖ ^ 2) ≤ ‖F‖` on
`_root_.Complex.BargmannFockSpace α` (`α > 0`). -/
theorem norm_apply_mul_exp_le {α : ℝ} [Fact (0 < α)]
    (F : _root_.Complex.BargmannFockSpace α) (z : ℂ) :
    ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤ ‖F‖ :=
  calc ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)
      = ‖(F z : ℂ) * Real.exp (-(α / 2) * ‖z‖ ^ 2)‖ := by
        rw [norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ = ‖⟪fockNormKernel α z, F⟫_ℂ‖ := by rw [inner_fockNormKernel_left]
    _ ≤ ‖fockNormKernel α z‖ * ‖F‖ := norm_inner_le_norm _ _
    _ = ‖F‖ := by rw [norm_fockNormKernel, one_mul]

/-- Weighted pointwise reproducing bound `‖F z‖ * exp (-(π / 2) * ‖z‖ ^ 2) ≤ ‖F‖` on
`_root_.Complex.BargmannFockSpace Real.pi`. -/
theorem norm_apply_mul_exp_le_pi (F : _root_.Complex.BargmannFockSpace Real.pi) (z : ℂ) :
    ‖F z‖ * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) ≤ ‖F‖ := norm_apply_mul_exp_le F z

end BargmannFockSpace

/-- Pointwise evaluation of the orthonormal monomials `fockMonomial Real.pi k` on
`_root_.Complex.BargmannFockSpace Real.pi`. -/
theorem fockMonomial_pi_apply (k : ℕ) (z : ℂ) :
    fockMonomial Real.pi k z = ((Real.sqrt (Real.pi ^ k / Nat.factorial k) : ℝ) : ℂ) * z ^ k :=
  fockMonomial_apply k z

end PaperLib.Complex

/-! ### 2. `2π`-Scaled Hermite Basis and Weyl Covariance of `Gabor.bargmannTransformPi` -/

namespace PaperLib.Gabor

open _root_.Gabor

/-- `Gabor.bargmannTransformPi` maps the `k`-th `2π`-scaled Hermite basis vector
`TauCeti.twoPiHermiteHilbertBasis ℂ k` to `_root_.Complex.fockMonomial Real.pi k`. -/
theorem bargmannTransformPi_twoPiHermiteHilbertBasis (k : ℕ) :
    bargmannTransformPi (TauCeti.twoPiHermiteHilbertBasis ℂ k) =
      _root_.Complex.fockMonomial Real.pi k := by
  simp [bargmannTransformPi_twoPiHermiteFunctionLp]

/-- `Gabor.bargmannTransformPi.symm` maps `_root_.Complex.fockMonomial Real.pi k` to
`TauCeti.twoPiHermiteHilbertBasis ℂ k`. -/
@[simp] theorem bargmannTransformPi_symm_fockMonomial (k : ℕ) :
    bargmannTransformPi.symm (_root_.Complex.fockMonomial Real.pi k) =
      TauCeti.twoPiHermiteHilbertBasis ℂ k := by
  apply bargmannTransformPi.injective
  rw [LinearIsometryEquiv.apply_symm_apply, bargmannTransformPi_twoPiHermiteHilbertBasis]

/-- Isotropic intertwining of `Gabor.bargmannTransformPi` with `L²` translation `T_a`:
`B_π (T_a f) = W_{π, a} (B_π f)`. -/
theorem bargmannTransformPi_translateLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransformPi (translateLp a f) =
      _root_.Complex.weylTranslation Real.pi (a : ℂ) (bargmannTransformPi f) := by
  simpa [timeFreqShiftLp_apply] using bargmannTransformPi_timeFreqShiftLp a 0 f

/-- Isotropic intertwining of `Gabor.bargmannTransformPi` with `L²` modulation `M_b`:
`B_π (M_b f) = W_{π, -i b} (B_π f)`. -/
theorem bargmannTransformPi_modulateLp (b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransformPi (modulateLp b f) =
      _root_.Complex.weylTranslation Real.pi (-(b : ℂ) * _root_.Complex.I)
        (bargmannTransformPi f) := by
  simpa [timeFreqShiftLp_apply, mul_comm] using bargmannTransformPi_timeFreqShiftLp 0 b f

end PaperLib.Gabor

/-! ### 3. Unitary Phase Rotations, Fourier 90° Rotation, Reflection, and Weyl Intertwining -/

namespace PaperLib.Complex

open _root_.Complex _root_.Complex.BargmannFockSpace

private lemma map_mulLeft_volume_complex {c : ℂ} (hc : c ≠ 0) :
    Measure.map (c * ·) (volume : Measure ℂ) = ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) • volume := by
  let L : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ c).restrictScalars ℝ
  have hdet : LinearMap.det L = ‖c‖ ^ 2 := by
    rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_mulLeft,
      _root_.Complex.normSq_eq_norm_sq]
  have hdet_ne : LinearMap.det L ≠ 0 := by rw [hdet]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) (f := L) hdet_ne
  have hcoe : (L : ℂ → ℂ) = (c * ·) := rfl
  rwa [hcoe, hdet, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hc)))] at h

private lemma integrable_comp_mul_left_complex_iff {E : Type*} [NormedAddCommGroup E] {c : ℂ}
    (hc : c ≠ 0) {F : ℂ → E} :
    Integrable (fun z : ℂ ↦ F (c * z)) (volume : Measure ℂ) ↔ Integrable F volume := by
  have he : MeasurableEmbedding (c * ·) := (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  have hne : ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hc)))
  rw [← Function.comp_def, ← he.integrable_map_iff, map_mulLeft_volume_complex hc,
    integrable_smul_measure hne ENNReal.ofReal_ne_top]

private lemma integral_comp_mul_left_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℂ} (hc : c ≠ 0) (F : ℂ → E) :
    ∫ ζ : ℂ, F ζ = ‖c‖ ^ 2 • ∫ z : ℂ, F (c * z) := by
  have he : MeasurableEmbedding (c * ·) := (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  have hpos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  rw [← he.integral_map, map_mulLeft_volume_complex hc, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_inv_smul₀ hpos.ne']

private lemma differentiable_rotatePi (u : ℂ) (F : _root_.Complex.BargmannFockSpace Real.pi) :
    Differentiable ℂ (fun z : ℂ ↦ (F : ℂ → ℂ) (u * z)) := by
  have hF := F.differentiable; fun_prop

private lemma memLp_rotatePi {u : ℂ} (hu : ‖u‖ = 1)
    (F : _root_.Complex.BargmannFockSpace Real.pi) :
    MemLp (fun z : ℂ ↦ (F : ℂ → ℂ) (u * z)) 2 (gaussianPlanarMeasure Real.pi) := by
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero
  rw [memLp_two_iff_integrable_sq_norm
      (differentiable_rotatePi u F).continuous.aestronglyMeasurable,
    integrable_gaussianPlanarMeasure_pi_iff]
  refine ((integrable_comp_mul_left_complex_iff hu0).mpr
    ((integrable_gaussianPlanarMeasure_pi_iff).mp F.integrable_norm_sq)).congr
    (.of_forall fun z ↦ ?_)
  dsimp only [smul_eq_mul]; rw [norm_mul, hu, one_mul]

/-- Unitary phase rotation
`R_u : _root_.Complex.BargmannFockSpace Real.pi ≃ₗᵢ[ℂ] _root_.Complex.BargmannFockSpace Real.pi`
for `‖u‖ = 1`, acting on entire representatives by `(R_u F) z = F (u * z)`. -/
def fockRotatePi (u : ℂ) (hu : ‖u‖ = 1) :
    _root_.Complex.BargmannFockSpace Real.pi ≃ₗᵢ[ℂ] _root_.Complex.BargmannFockSpace Real.pi where
  toFun F :=
    _root_.Complex.BargmannFockSpace.ofEntire (differentiable_rotatePi u F) (memLp_rotatePi hu F)
  invFun G :=
    _root_.Complex.BargmannFockSpace.ofEntire (differentiable_rotatePi (conj u) G)
      (memLp_rotatePi (by simpa using hu) G)
  map_add' _ _ := RKHS.ext fun _ ↦ by simp
  map_smul' _ _ := RKHS.ext fun _ ↦ by simp
  left_inv F := RKHS.ext fun z ↦ by
    simp only [_root_.Complex.BargmannFockSpace.ofEntire_apply]
    rw [← mul_assoc, mul_comm u (conj u), _root_.Complex.conj_mul', hu, _root_.Complex.ofReal_one,
      one_pow, one_mul]
  right_inv G := RKHS.ext fun z ↦ by
    simp only [_root_.Complex.BargmannFockSpace.ofEntire_apply]
    rw [← mul_assoc, _root_.Complex.conj_mul', hu, _root_.Complex.ofReal_one, one_pow, one_mul]
  norm_map' F := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [BargmannFockSpace.norm_sq_pi, BargmannFockSpace.norm_sq_pi]
    conv_rhs => rw [integral_comp_mul_left_complex hu0]
    rw [hu, one_pow, one_smul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [_root_.Complex.BargmannFockSpace.ofEntire_apply (differentiable_rotatePi u F)
      (memLp_rotatePi hu F) z, norm_mul, hu, one_mul]

/-- Function-level characterization of `PaperLib.Complex.fockRotatePi`. -/
theorem fockRotatePi_def (u : ℂ) (hu : ‖u‖ = 1) (F : _root_.Complex.BargmannFockSpace Real.pi) :
    (fockRotatePi u hu F : ℂ → ℂ) = fun z ↦ F (u * z) :=
  funext fun z ↦
    _root_.Complex.BargmannFockSpace.ofEntire_apply (differentiable_rotatePi u F)
      (memLp_rotatePi hu F) z

/-- Pointwise evaluation of `PaperLib.Complex.fockRotatePi`: `fockRotatePi u hu F z = F (u * z)`. -/
@[simp, grind =] theorem fockRotatePi_apply (u : ℂ) (hu : ‖u‖ = 1)
    (F : _root_.Complex.BargmannFockSpace Real.pi) (z : ℂ) :
    fockRotatePi u hu F z = F (u * z) :=
  _root_.Complex.BargmannFockSpace.ofEntire_apply (differentiable_rotatePi u F)
    (memLp_rotatePi hu F) z

/-- Inverse law `(fockRotatePi u hu).symm = fockRotatePi (conj u) _`. -/
@[simp] theorem fockRotatePi_symm (u : ℂ) (hu : ‖u‖ = 1) :
    (fockRotatePi u hu).symm = fockRotatePi (conj u) (by simpa using hu) := by
  ext F z
  have h := fockRotatePi_apply u hu ((fockRotatePi u hu).symm F) (conj u * z)
  have huu : u * conj u = 1 := by
    rw [mul_comm, _root_.Complex.conj_mul', hu, _root_.Complex.ofReal_one, one_pow]
  rw [LinearIsometryEquiv.apply_symm_apply, ← mul_assoc, huu, one_mul] at h
  rw [← h, fockRotatePi_apply]

/-- Pointwise evaluation of `(PaperLib.Complex.fockRotatePi u hu).symm`. -/
@[grind =] theorem fockRotatePi_symm_apply (u : ℂ) (hu : ‖u‖ = 1)
    (F : _root_.Complex.BargmannFockSpace Real.pi) (z : ℂ) :
    (fockRotatePi u hu).symm F z = F (conj u * z) := by
  rw [fockRotatePi_symm, fockRotatePi_apply]

/-- Rotation by `1` is the identity on `_root_.Complex.BargmannFockSpace Real.pi`. -/
@[simp] theorem fockRotatePi_one :
    fockRotatePi 1 norm_one =
      LinearIsometryEquiv.refl ℂ (_root_.Complex.BargmannFockSpace Real.pi) := by
  ext F z; simp

/-- Composition law for unitary rotations on `_root_.Complex.BargmannFockSpace Real.pi`. -/
theorem fockRotatePi_trans (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (fockRotatePi u hu).trans (fockRotatePi v hv) =
      fockRotatePi (u * v) (by rw [norm_mul, hu, hv, mul_one]) := by
  ext F z; simp [mul_assoc]

/-- `fockRotatePi u hu` acts on `fockMonomial Real.pi k` with eigenvalue `u ^ k`. -/
@[simp] theorem fockRotatePi_fockMonomial (u : ℂ) (hu : ‖u‖ = 1) (k : ℕ) :
    fockRotatePi u hu (fockMonomial Real.pi k) = u ^ k • fockMonomial Real.pi k := by
  ext z
  rw [fockRotatePi_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, fockMonomial_apply,
    fockMonomial_apply, mul_pow]; ring

/-- Exact covariance between unitary phase rotations `fockRotatePi u hu` and Weyl translations on
`_root_.Complex.BargmannFockSpace Real.pi`: `R_u (W_{π, w} F) = W_{π, conj u * w} (R_u F)`. -/
theorem fockRotatePi_weylTranslation (u : ℂ) (hu : ‖u‖ = 1) (w : ℂ)
    (F : _root_.Complex.BargmannFockSpace Real.pi) :
    fockRotatePi u hu (weylTranslation Real.pi w F) =
      weylTranslation Real.pi (conj u * w) (fockRotatePi u hu F) := by
  have huu : u * conj u = 1 := by
    rw [mul_comm, _root_.Complex.conj_mul', hu, _root_.Complex.ofReal_one, one_pow]
  have harg : ∀ z : ℂ, u * (z - conj u * w) = u * z - w := fun z ↦ by
    rw [mul_sub, ← mul_assoc, huu, one_mul]
  ext z
  rw [fockRotatePi_apply, weylTranslation_apply, weylTranslation_apply, fockRotatePi_apply, harg z]
  congr 1
  rw [map_mul, RCLike.conj_conj, norm_mul, RCLike.norm_conj, hu, one_mul]
  congr 1; ring

/-- Action of the `-90°` Fock rotation `fockRotatePi (-I)` on Weyl-shifted Fock monomials. -/
theorem fockRotatePi_neg_I_weylTranslation_fockMonomial (w : ℂ) (k : ℕ) :
    fockRotatePi (-_root_.Complex.I) ((norm_neg _root_.Complex.I).trans _root_.Complex.norm_I)
        (weylTranslation Real.pi w (fockMonomial Real.pi k)) =
      (-_root_.Complex.I) ^ k •
        weylTranslation Real.pi (_root_.Complex.I * w) (fockMonomial Real.pi k) := by
  rw [fockRotatePi_weylTranslation, fockRotatePi_fockMonomial, map_smul]; simp

/-- Action of the `+90°` Fock rotation `fockRotatePi I` on Weyl-shifted Fock monomials. -/
theorem fockRotatePi_I_weylTranslation_fockMonomial (w : ℂ) (k : ℕ) :
    fockRotatePi _root_.Complex.I _root_.Complex.norm_I
        (weylTranslation Real.pi w (fockMonomial Real.pi k)) =
      _root_.Complex.I ^ k •
        weylTranslation Real.pi (-_root_.Complex.I * w) (fockMonomial Real.pi k) := by
  rw [fockRotatePi_weylTranslation, fockRotatePi_fockMonomial, map_smul]; simp

end PaperLib.Complex

namespace PaperLib.Gabor

open _root_.Gabor

private lemma eq_of_twoPiHermiteHilbertBasis_eq
    (U₁ U₂ : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] _root_.Complex.BargmannFockSpace Real.pi)
    (h : ∀ k : ℕ, U₁ (TauCeti.twoPiHermiteHilbertBasis ℂ k) =
      U₂ (TauCeti.twoPiHermiteHilbertBasis ℂ k))
    (f : Lp ℂ 2 (volume : Measure ℝ)) : U₁ f = U₂ f := by
  let L₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _root_.Complex.BargmannFockSpace Real.pi :=
    U₁.toContinuousLinearEquiv
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _root_.Complex.BargmannFockSpace Real.pi :=
    U₂.toContinuousLinearEquiv
  have h1 := L₁.hasSum ((TauCeti.twoPiHermiteHilbertBasis ℂ).hasSum_repr f)
  have h2 := L₂.hasSum ((TauCeti.twoPiHermiteHilbertBasis ℂ).hasSum_repr f)
  have hfun :
      (fun k : ℕ ↦
        L₁ ((TauCeti.twoPiHermiteHilbertBasis ℂ).repr f k •
          TauCeti.twoPiHermiteHilbertBasis ℂ k)) =
      fun k : ℕ ↦
        L₂ ((TauCeti.twoPiHermiteHilbertBasis ℂ).repr f k •
          TauCeti.twoPiHermiteHilbertBasis ℂ k) := by
    funext k
    simp only [L₁, L₂, map_smul, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, h k]
  rw [hfun] at h1; exact h1.unique h2

/-- Operator intertwining of the unitary Fourier transform `Lp.fourierTransformₗᵢ ℝ ℂ` with
`-90°` Fock rotation `PaperLib.Complex.fockRotatePi (-I)` under `Gabor.bargmannTransformPi`. -/
theorem bargmannTransformPi_fourier_eq_fockRotatePi (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransformPi (Lp.fourierTransformₗᵢ ℝ ℂ f) =
      PaperLib.Complex.fockRotatePi (-_root_.Complex.I)
        ((norm_neg _root_.Complex.I).trans _root_.Complex.norm_I)
        (bargmannTransformPi f) :=
  eq_of_twoPiHermiteHilbertBasis_eq
    ((Lp.fourierTransformₗᵢ ℝ ℂ).trans bargmannTransformPi)
    (bargmannTransformPi.trans
      (PaperLib.Complex.fockRotatePi (-_root_.Complex.I)
        ((norm_neg _root_.Complex.I).trans _root_.Complex.norm_I)))
    (fun k ↦ by
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
        bargmannTransformPi_twoPiHermiteHilbertBasis, PaperLib.Complex.fockRotatePi_fockMonomial,
        TauCeti.coe_twoPiHermiteHilbertBasis]
      change bargmannTransformPi (𝓕 (TauCeti.twoPiHermiteFunctionLp ℂ k)) = _
      rw [TauCeti.fourier_twoPiHermiteFunctionLp, map_smul,
        bargmannTransformPi_twoPiHermiteFunctionLp]) f

/-- Pointwise Fourier-rotation identity for `Gabor.bargmannTransformPi`:
`bargmannTransformPi (𝓕 f) z = bargmannTransformPi f (-I * z)`. -/
theorem bargmannTransformPi_fourier (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransformPi (Lp.fourierTransformₗᵢ ℝ ℂ f) z =
      bargmannTransformPi f (-_root_.Complex.I * z) := by
  rw [bargmannTransformPi_fourier_eq_fockRotatePi, PaperLib.Complex.fockRotatePi_apply]

/-- Operator intertwining of the inverse Fourier transform `(Lp.fourierTransformₗᵢ ℝ ℂ).symm` with
`+90°` Fock rotation `PaperLib.Complex.fockRotatePi I` under `Gabor.bargmannTransformPi`. -/
theorem bargmannTransformPi_fourier_symm_eq_fockRotatePi (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransformPi ((Lp.fourierTransformₗᵢ ℝ ℂ).symm f) =
      PaperLib.Complex.fockRotatePi _root_.Complex.I _root_.Complex.norm_I
        (bargmannTransformPi f) :=
  eq_of_twoPiHermiteHilbertBasis_eq
    ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.trans bargmannTransformPi)
    (bargmannTransformPi.trans
      (PaperLib.Complex.fockRotatePi _root_.Complex.I _root_.Complex.norm_I))
    (fun k ↦ by
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
        bargmannTransformPi_twoPiHermiteHilbertBasis, PaperLib.Complex.fockRotatePi_fockMonomial,
        TauCeti.coe_twoPiHermiteHilbertBasis]
      change bargmannTransformPi (𝓕⁻ (TauCeti.twoPiHermiteFunctionLp ℂ k)) = _
      rw [TauCeti.fourierInv_twoPiHermiteFunctionLp, map_smul,
        bargmannTransformPi_twoPiHermiteFunctionLp]) f

/-- Pointwise inverse-Fourier rotation identity for `Gabor.bargmannTransformPi`:
`bargmannTransformPi (𝓕⁻¹ f) z = bargmannTransformPi f (I * z)`. -/
theorem bargmannTransformPi_fourier_symm (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransformPi ((Lp.fourierTransformₗᵢ ℝ ℂ).symm f) z =
      bargmannTransformPi f (_root_.Complex.I * z) := by
  rw [bargmannTransformPi_fourier_symm_eq_fockRotatePi, PaperLib.Complex.fockRotatePi_apply]

private lemma dilate_neg_one_twoPiHermiteHilbertBasis (k : ℕ) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (neg_ne_zero.mpr one_ne_zero)
        (TauCeti.twoPiHermiteHilbertBasis ℂ k) =
      (-1 : ℂ) ^ k • TauCeti.twoPiHermiteHilbertBasis ℂ k := by
  rw [TauCeti.coe_twoPiHermiteHilbertBasis]
  apply Lp.ext
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (neg_ne_zero.mpr one_ne_zero)
      (TauCeti.twoPiHermiteFunctionLp ℂ k),
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (neg_ne_zero.mpr one_ne_zero)).ae_eq_comp
      (TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) k),
    Lp.coeFn_smul ((-1 : ℂ) ^ k) (TauCeti.twoPiHermiteFunctionLp ℂ k),
    TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) k] with x h1 h2 h3 h4
  simp only [Function.comp_apply, hfin, abs_neg, abs_one, Real.one_rpow, one_smul,
    Pi.smul_apply, smul_eq_mul, neg_one_mul, RCLike.algebraMap_eq_ofReal,
    RCLike.ofReal_eq_complex_ofReal] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, TauCeti.twoPiHermiteFunction_def, TauCeti.twoPiHermiteFunction_def,
    mul_neg, TauCeti.hermiteFunction_neg]
  push_cast; ring

/-- Operator intertwining of `L²` coordinate reflection `D_{-1}` with `-1` Fock rotation under
`Gabor.bargmannTransformPi`. -/
theorem bargmannTransformPi_reflection_eq_fockRotatePi (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransformPi
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (neg_ne_zero.mpr one_ne_zero) f) =
      PaperLib.Complex.fockRotatePi (-1) ((norm_neg (1 : ℂ)).trans norm_one)
        (bargmannTransformPi f) := by
  rw [← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.trans_apply]
  exact eq_of_twoPiHermiteHilbertBasis_eq _ _
    (fun k ↦ by
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
        dilate_neg_one_twoPiHermiteHilbertBasis, map_smul,
        bargmannTransformPi_twoPiHermiteHilbertBasis,
        PaperLib.Complex.fockRotatePi_fockMonomial]) f

/-- Pointwise coordinate-reflection identity for `Gabor.bargmannTransformPi`:
`bargmannTransformPi (D_{-1} f) z = bargmannTransformPi f (-z)`. -/
theorem bargmannTransformPi_reflection (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransformPi
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (neg_ne_zero.mpr one_ne_zero) f) z =
      bargmannTransformPi f (-z) := by
  rw [bargmannTransformPi_reflection_eq_fockRotatePi, PaperLib.Complex.fockRotatePi_apply,
    neg_one_mul]

/-- Exact action of `Lp.fourierTransformₗᵢ ℝ ℂ` on `L²` preimages of Weyl-shifted Fock monomials
under `Gabor.bargmannTransformPi`. -/
theorem fourier_bargmannTransformPi_symm_weylTranslation_fockMonomial (w : ℂ) (k : ℕ) :
    Lp.fourierTransformₗᵢ ℝ ℂ
        (bargmannTransformPi.symm
          (_root_.Complex.weylTranslation Real.pi w (_root_.Complex.fockMonomial Real.pi k))) =
      (-_root_.Complex.I) ^ k •
        bargmannTransformPi.symm
          (_root_.Complex.weylTranslation Real.pi (_root_.Complex.I * w)
            (_root_.Complex.fockMonomial Real.pi k)) := by
  apply bargmannTransformPi.injective
  rw [bargmannTransformPi_fourier_eq_fockRotatePi, LinearIsometryEquiv.apply_symm_apply,
    PaperLib.Complex.fockRotatePi_neg_I_weylTranslation_fockMonomial, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

/-- Exact action of `(Lp.fourierTransformₗᵢ ℝ ℂ).symm` on `L²` preimages of Weyl-shifted Fock
monomials under `Gabor.bargmannTransformPi`. -/
theorem fourier_symm_bargmannTransformPi_symm_weylTranslation_fockMonomial (w : ℂ) (k : ℕ) :
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm
        (bargmannTransformPi.symm
          (_root_.Complex.weylTranslation Real.pi w (_root_.Complex.fockMonomial Real.pi k))) =
      _root_.Complex.I ^ k •
        bargmannTransformPi.symm
          (_root_.Complex.weylTranslation Real.pi (-_root_.Complex.I * w)
            (_root_.Complex.fockMonomial Real.pi k)) := by
  apply bargmannTransformPi.injective
  rw [bargmannTransformPi_fourier_symm_eq_fockRotatePi, LinearIsometryEquiv.apply_symm_apply,
    PaperLib.Complex.fockRotatePi_I_weylTranslation_fockMonomial, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

end PaperLib.Gabor

/-! ### 4. Half-Line Cauchy–Schwarz Gaussian Tail Bounds -/

namespace PaperLib.Complex

/-- Lebesgue integrability of the `2π`-Gaussian kernel `t ↦ exp (-2 * π * t ^ 2)` on `ℝ`. -/
theorem integrable_exp_neg_two_pi_sq :
    Integrable (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t ^ 2)) (volume : Measure ℝ) := by
  simpa only [neg_mul] using integrable_exp_neg_mul_sq (mul_pos zero_lt_two Real.pi_pos)

end PaperLib.Complex

namespace PaperLib.Gabor

open _root_.Gabor

private def bargmannPiKernel (z : ℂ) (t : ℝ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    _root_.Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
      (Real.pi / 2 : ℂ) * z ^ 2)

private lemma norm_bargmannPiKernel (z : ℂ) (t : ℝ) :
    ‖bargmannPiKernel z t‖ =
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (Real.pi / 2 * ‖z‖ ^ 2) *
        Real.exp (-Real.pi * (t - z.re) ^ 2) := by
  rw [bargmannPiKernel, norm_mul, _root_.Complex.norm_real,
    Real.norm_of_nonneg (by positivity), _root_.Complex.norm_exp,
    mul_assoc ((2 : ℝ) ^ (1 / 4 : ℝ)), ← Real.exp_add]
  congr 2
  have hre : (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
      (Real.pi / 2 : ℂ) * z ^ 2).re =
      2 * Real.pi * t * z.re - Real.pi * t ^ 2 - (Real.pi / 2) * (z.re ^ 2 - z.im ^ 2) := by
    simp only [_root_.Complex.sub_re, _root_.Complex.mul_re, _root_.Complex.mul_im,
      _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, _root_.Complex.div_ofNat_re,
      _root_.Complex.div_ofNat_im, _root_.Complex.re_ofNat, _root_.Complex.im_ofNat, sq]; ring
  rw [hre, _root_.Complex.sq_norm, _root_.Complex.normSq_apply]; ring

private lemma norm_bargmannPiKernel_sq (z : ℂ) (t : ℝ) :
    ‖bargmannPiKernel z t‖ ^ 2 =
      (Real.sqrt 2 * Real.exp (Real.pi * ‖z‖ ^ 2)) * Real.exp (-2 * Real.pi * (t - z.re) ^ 2) := by
  rw [norm_bargmannPiKernel, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    Nat.cast_ofNat, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 2,
    ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
    show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    show 2 * (Real.pi / 2 * ‖z‖ ^ 2) = Real.pi * ‖z‖ ^ 2 by ring,
    show 2 * (-Real.pi * (t - z.re) ^ 2) = -2 * Real.pi * (t - z.re) ^ 2 by ring]

private lemma memLp_two_conj_bargmannPiKernel (z : ℂ) :
    MemLp (fun t : ℝ ↦ conj (bargmannPiKernel z t)) 2 (volume : Measure ℝ) := by
  have hc : Continuous fun t : ℝ ↦ conj (bargmannPiKernel z t) := by
    unfold bargmannPiKernel; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hfun : (fun t : ℝ ↦ ‖conj (bargmannPiKernel z t)‖ ^ 2) =
      fun t : ℝ ↦ (Real.sqrt 2 * Real.exp (Real.pi * ‖z‖ ^ 2)) *
        Real.exp (-2 * Real.pi * (t - z.re) ^ 2) := by
    ext t; rw [RCLike.norm_conj, norm_bargmannPiKernel_sq]
  rw [hfun]
  exact (PaperLib.Complex.integrable_exp_neg_two_pi_sq.comp_sub_right z.re).const_mul _

/-- Right-ray Cauchy–Schwarz Gaussian tail bound for `Gabor.bargmannTransformPi`: if
`g ∈ L²(ℝ, ℂ)` vanishes almost everywhere on `(-∞, a)`, then for every `z : ℂ`,
`exp (-π * ‖z‖ ^ 2) * ‖Gabor.bargmannTransformPi g z‖ ^ 2 ≤
  √2 * ‖g‖ ^ 2 * ∫ t in Set.Ici (a - z.re), exp (-2 * π * t ^ 2)`. -/
theorem exp_mul_norm_bargmannTransformPi_sq_le_of_ae_zero_lt
    (g : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ)
    (hg : ∀ᵐ t ∂(volume : Measure ℝ), t < a → (g : ℝ → ℂ) t = 0) (z : ℂ) :
    Real.exp (-Real.pi * ‖z‖ ^ 2) * ‖bargmannTransformPi g z‖ ^ 2 ≤
      Real.sqrt 2 * ‖g‖ ^ 2 * ∫ t in Set.Ici (a - z.re), Real.exp (-2 * Real.pi * t ^ 2) := by
  let ψ : ℝ → ℂ := (Set.Ici a).indicator (fun t ↦ conj (bargmannPiKernel z t))
  have hψ : MemLp ψ 2 (volume : Measure ℝ) :=
    MemLp.indicator measurableSet_Ici.nullMeasurableSet (memLp_two_conj_bargmannPiKernel z)
  have hinner : ⟪hψ.toLp ψ, g⟫_ℂ = bargmannTransformPi g z := by
    rw [L2.inner_def, bargmannTransformPi_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp, hg] with t ht hgt
    rw [ht, RCLike.inner_apply]
    by_cases hta : a ≤ t
    · simp [ψ, Set.mem_Ici.mpr hta, bargmannPiKernel]; ring
    · simp [ψ, hta, hgt (not_le.mp hta)]
  have hcs_sq : ‖bargmannTransformPi g z‖ ^ 2 ≤ ‖hψ.toLp ψ‖ ^ 2 * ‖g‖ ^ 2 := by
    rw [← hinner, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (hψ.toLp ψ) g) 2
  have hψ_norm_sq : ‖hψ.toLp ψ‖ ^ 2 =
      Real.sqrt 2 * Real.exp (Real.pi * ‖z‖ ^ 2) *
        ∫ t in Set.Ici (a - z.re), Real.exp (-2 * Real.pi * t ^ 2) := by
    have hnorm_l2 : ‖hψ.toLp ψ‖ ^ 2 = ∫ t : ℝ, ‖ψ t‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
        ← integral_re (L2.integrable_inner (hψ.toLp ψ) (hψ.toLp ψ))]
      refine integral_congr_ae (hψ.coeFn_toLp.mono fun t ht ↦ ?_)
      dsimp only; rw [ht, inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hind_eq : (fun t : ℝ ↦ ‖ψ t‖ ^ 2) =
        (Set.Ici a).indicator (fun t : ℝ ↦ ‖bargmannPiKernel z t‖ ^ 2) := by
      ext t; by_cases hta : t ∈ Set.Ici a <;> simp [ψ, hta]
    have hpre : (fun t : ℝ ↦ t - z.re) ⁻¹' Set.Ici (a - z.re) = Set.Ici a := by ext t; simp
    have hshift : ∫ t in Set.Ici a, Real.exp (-2 * Real.pi * (t - z.re) ^ 2) =
        ∫ u in Set.Ici (a - z.re), Real.exp (-2 * Real.pi * u ^ 2) := by
      rw [← hpre]
      exact (measurePreserving_sub_right (volume : Measure ℝ) z.re).setIntegral_preimage_emb
        (measurableEmbedding_subRight z.re) (fun u : ℝ ↦ Real.exp (-2 * Real.pi * u ^ 2))
        (Set.Ici (a - z.re))
    rw [hnorm_l2, hind_eq, integral_indicator measurableSet_Ici]
    simp_rw [norm_bargmannPiKernel_sq]
    rw [integral_const_mul, hshift, mul_assoc]
  calc Real.exp (-Real.pi * ‖z‖ ^ 2) * ‖bargmannTransformPi g z‖ ^ 2
      ≤ Real.exp (-Real.pi * ‖z‖ ^ 2) * (‖hψ.toLp ψ‖ ^ 2 * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_sq (Real.exp_pos _).le
    _ = Real.sqrt 2 * ‖g‖ ^ 2 *
          (Real.exp (-Real.pi * ‖z‖ ^ 2) * Real.exp (Real.pi * ‖z‖ ^ 2)) *
          ∫ t in Set.Ici (a - z.re), Real.exp (-2 * Real.pi * t ^ 2) := by
        rw [hψ_norm_sq]; ring
    _ = Real.sqrt 2 * ‖g‖ ^ 2 * ∫ t in Set.Ici (a - z.re), Real.exp (-2 * Real.pi * t ^ 2) := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- Left-ray Cauchy–Schwarz Gaussian tail bound for `Gabor.bargmannTransformPi`: if
`g ∈ L²(ℝ, ℂ)` vanishes almost everywhere on `(a, ∞)`, then for every `z : ℂ`,
`exp (-π * ‖z‖ ^ 2) * ‖Gabor.bargmannTransformPi g z‖ ^ 2 ≤
  √2 * ‖g‖ ^ 2 * ∫ t in Set.Ici (z.re - a), exp (-2 * π * t ^ 2)`. -/
theorem exp_mul_norm_bargmannTransformPi_sq_le_of_ae_zero_gt
    (g : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ)
    (hg : ∀ᵐ t ∂(volume : Measure ℝ), a < t → (g : ℝ → ℂ) t = 0) (z : ℂ) :
    Real.exp (-Real.pi * ‖z‖ ^ 2) * ‖bargmannTransformPi g z‖ ^ 2 ≤
      Real.sqrt 2 * ‖g‖ ^ 2 * ∫ t in Set.Ici (z.re - a), Real.exp (-2 * Real.pi * t ^ 2) := by
  let g' : Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (neg_ne_zero.mpr one_ne_zero) g
  have hg' : ∀ᵐ t ∂(volume : Measure ℝ), t < -a → (g' : ℝ → ℂ) t = 0 := by
    have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
    have hneg_hg :
        ∀ᵐ t ∂(volume : Measure ℝ), a < (-1 : ℝ) • t → (g : ℝ → ℂ) ((-1 : ℝ) • t) = 0 :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (neg_ne_zero.mpr one_ne_zero)).ae (p := fun u ↦ a < u → (g : ℝ → ℂ) u = 0) hg
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (neg_ne_zero.mpr one_ne_zero) g,
      hneg_hg] with t ht hgt
    intro hlt
    simp only [hfin, abs_neg, abs_one, Real.one_rpow, one_smul] at ht
    rw [ht]; exact hgt (by simp only [neg_one_smul]; linarith)
  have hbound := exp_mul_norm_bargmannTransformPi_sq_le_of_ae_zero_lt g' (-a) hg' (-z)
  have hnorm_z : ‖-z‖ = ‖z‖ := norm_neg z
  have hrefl : bargmannTransformPi g' (-z) = bargmannTransformPi g z := by
    rw [bargmannTransformPi_reflection, neg_neg]
  have hnorm_g' : ‖g'‖ = ‖g‖ :=
    (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (neg_ne_zero.mpr one_ne_zero)).norm_map g
  have hsub : -a - (-z).re = z.re - a := by simp [sub_eq_add_neg, add_comm]
  rwa [hnorm_z, hrefl, hnorm_g', hsub] at hbound

end PaperLib.Gabor
