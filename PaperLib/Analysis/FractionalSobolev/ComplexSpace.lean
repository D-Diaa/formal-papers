module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.FractionalSobolev.CosineGagliardo
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Complex Fractional Sobolev Spaces and the Angular Bochner--Gagliardo Identity

For a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E`
and `s : ℝ` with `0 ≤ s`, this module develops the complex Bessel-potential Hilbert space
`H^{s}(E) = BesselPotentialSpace E ℂ s 2` via its continuous embedding into `L²(E; ℂ)` and the
unitary angular-frequency Bochner--Plancherel equivalence `MeasureTheory.Lp.bochnerPlancherelEquiv`:

1. **Zero-order inclusion `toLp0CLM` and Fourier characterizations**:
   `toLp0CLM hs : H^{s}(E) →L[ℂ] Lp ℂ 2 volume` has dense range, is injective, satisfies
   `‖toLp0CLM hs u‖ ≤ ‖u‖`, and intertwines `u.toLp` with `toLp0CLM hs u` via `(1 + ‖ξ‖²)^{s/2}`
   under `𝓕` and `(1 + (2π)⁻² ‖k‖²)^{s/2}` under `bochnerPlancherelEquiv` (with two-sided
   equivalence to `(1 + ‖k‖²)^{s/2}` and `‖k‖ ^ s`).
2. **Dirichlet form and seminorm**:
   `angularWeightedFourierCLM hs` multiplies `bochnerPlancherelEquiv (toLp0CLM hs u)` by
   `‖k‖ ^ s`, inducing the continuous sesquilinear form `complexFracDirichletForm hs` and
   squared seminorm `complexFracSeminormSq hs u = (complexFracDirichletForm hs u u).re`, with
   Hermitian symmetry, Cauchy--Schwarz, and two-sided norm equivalence against `‖u‖²`.
3. **Exact cosine Bochner--Gagliardo identity (`0 < s < 1`, `[Nontrivial E]`)**:
   splitting `toLp0CLM hs u` into real and imaginary `PaperLib.RealFracSobolev E s` parts and
   polarizing yields both diagonal and sesquilinear angular Bochner--Gagliardo identities with
   constant `TauCeti.RealFracSobolev.cosineGagliardoConst E s`.
4. **Non-vacuity witnesses**:
   explicit complex Gaussian witnesses on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `MeasureTheory.Lp.coeFn_bochnerPlancherelEquiv`: dilation formula linking
  `bochnerPlancherelEquiv` and `𝓕`.
* `BesselPotentialSpace.toLp0CLM`, `toLp0CLM_injective`, `denseRange_toLp0CLM`, `norm_toLp0CLM_le`,
  `fourier_toLp_ae_toLp0CLM`, `bochnerPlancherelEquiv_toLp0CLM`,
  `bochnerPlancherelEquiv_toLp0CLM_ae`, `bochnerPlancherelEquiv_toLp_ae_toLp0CLM`,
  `norm_sq_eq_integral_bochnerPlancherelEquiv_toLp0CLM`,
  `memSobolev_iff_memLp_norm_rpow_smul_bochnerPlancherelEquiv`.
* `BesselPotentialSpace.angularWeightedFourierCLM`, `complexFracDirichletForm`,
  `complexFracSeminormSq`, `two_rpow_neg_mul_norm_sq_le_complexFracSeminormSq_add`,
  `complexFracSeminormSq_add_le_mul_norm_sq`.
* `BesselPotentialSpace.complexFracSeminormSq_eq_cosineGagliardoConst_mul_integral`,
  `complexFracDirichletForm_eq_cosineGagliardoConst_mul_integral`,
  `half_integral_norm_sq_div_eq_inv_cosineGagliardoConst`,
  `half_integral_conj_mul_div_eq_inv_cosineGagliardoConst`.
* `BesselPotentialSpace.exists_nonzero_complexFracSeminormSq_euclideanOne`,
  `exists_complex_gaussian_cosineGagliardo_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TemperedDistribution
open scoped BesselPotentialSpace ComplexConjugate ENNReal FourierTransform InnerProductSpace
  Real SchwartzMap

namespace MeasureTheory.Lp

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Almost-everywhere dilation formula relating `bochnerPlancherelEquiv` and `𝓕` on `L²(E; H)`. -/
theorem coeFn_bochnerPlancherelEquiv (f : Lp (α := E) H 2 volume) :
    (⇑(bochnerPlancherelEquiv E H f) : E → H) =ᵐ[volume]
      fun k : E ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (𝓕 f : Lp (α := E) H 2 volume) ((2 * Real.pi)⁻¹ • k) := by
  have hdef : bochnerPlancherelEquiv E H f =
      dilateLinearIsometryEquiv E H (2 * Real.pi)⁻¹ (by positivity) (𝓕 f) := by
    rw [bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]; rfl
  rw [hdef]
  filter_upwards [coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ (by positivity) (𝓕 f)]
    with k hk
  rw [hk]; congr 1
  have hpos : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_div]

end MeasureTheory.Lp

namespace BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Helpers

private theorem norm_rpow_smul_sq {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (z : ℂ) :
    ‖(r ^ s : ℝ) • z‖ ^ 2 = r ^ (2 * s) * ‖z‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr s), mul_pow,
    ← Real.rpow_natCast (r ^ s) 2, ← Real.rpow_mul hr, Nat.cast_ofNat, mul_comm s 2]

private theorem norm_ofReal_rpow_smul_sq {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (z : ℂ) :
    ‖((r ^ s : ℝ) : ℂ) • z‖ ^ 2 = r ^ (2 * s) * ‖z‖ ^ 2 := by
  rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr s),
    mul_pow, ← Real.rpow_natCast (r ^ s) 2, ← Real.rpow_mul hr, Nat.cast_ofNat, mul_comm s 2]

private theorem inv_two_pi_sq_le_one : (2 * Real.pi) ^ (-2 : ℝ) ≤ 1 := by
  rw [Real.rpow_neg (by positivity), Real.rpow_two]
  exact inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi])

private theorem two_pi_rpow_neg_mul_jb_le_inv_two_pi_jb {s r : ℝ} (hs : 0 ≤ s) :
    (2 * Real.pi) ^ (-2 * s) * (1 + r ^ 2) ^ s ≤
      (1 + (2 * Real.pi) ^ (-2 : ℝ) * r ^ 2) ^ s := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hinv := inv_two_pi_sq_le_one
  rw [show (2 * Real.pi) ^ (-2 * s) = ((2 * Real.pi) ^ (-2 : ℝ)) ^ s by
      rw [← Real.rpow_mul h2pi_pos.le], ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hs

private theorem inv_two_pi_jb_le_jb {s r : ℝ} (hs : 0 ≤ s) :
    (1 + (2 * Real.pi) ^ (-2 : ℝ) * r ^ 2) ^ s ≤ (1 + r ^ 2) ^ s :=
  Real.rpow_le_rpow (by positivity) (by nlinarith [inv_two_pi_sq_le_one, sq_nonneg r]) hs

private theorem rpow_two_mul_le_two_pi_rpow_mul_inv_two_pi_jb {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) :
    r ^ (2 * s) ≤ (2 * Real.pi) ^ (2 * s) * (1 + (2 * Real.pi) ^ (-2 : ℝ) * r ^ 2) ^ s := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2 : ((2 * Real.pi) ^ (-2 : ℝ) * r ^ 2) ^ s ≤
      (1 + (2 * Real.pi) ^ (-2 : ℝ) * r ^ 2) ^ s :=
    Real.rpow_le_rpow (by positivity) (by linarith) hs
  have hr2 : (r ^ 2) ^ s = r ^ (2 * s) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr, Nat.cast_ofNat, mul_comm 2 s]
  rw [Real.mul_rpow (by positivity) (sq_nonneg r), ← Real.rpow_mul h2pi_pos.le, hr2] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h2pi_pos.le (2 * s))
  rwa [← mul_assoc, ← Real.rpow_add h2pi_pos, show 2 * s + -2 * s = 0 by ring, Real.rpow_zero,
    one_mul] at h3

private theorem rpow_le_two_pi_rpow_mul_inv_two_pi_jb_half {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    r ^ s ≤ (2 * Real.pi) ^ s * (1 + (2 * Real.pi) ^ (-2 : ℝ) * r ^ 2) ^ (s / 2) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← Real.rpow_natCast (r ^ s) 2, ← Real.rpow_mul hr,
    ← Real.rpow_natCast ((2 * Real.pi) ^ s) 2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (_ ^ (s / 2)) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
    mul_comm s 2, mul_comm (s / 2) 2, show 2 * (s / 2) = s by ring]
  exact rpow_two_mul_le_two_pi_rpow_mul_inv_two_pi_jb hs hr

private theorem inv_two_pi_jb_le_two_rpow_mul_rpow_add_one {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (1 + (2 * Real.pi) ^ (-2 : ℝ) * r ^ 2) ^ s ≤ 2 ^ s * (r ^ (2 * s) + 1) := by
  refine (inv_two_pi_jb_le_jb hs).trans ?_
  by_cases hr1 : r ≤ 1
  · have hpow := Real.rpow_le_rpow (by positivity) (show 1 + r ^ 2 ≤ 2 by nlinarith) hs
    calc (1 + r ^ 2) ^ s ≤ 2 ^ s * 1 := by simpa using hpow
      _ ≤ 2 ^ s * (r ^ (2 * s) + 1) := by gcongr; linarith [Real.rpow_nonneg hr (2 * s)]
  · push Not at hr1
    have hpow := Real.rpow_le_rpow (by positivity) (show 1 + r ^ 2 ≤ 2 * r ^ 2 by nlinarith) hs
    have hrr : (r ^ 2) ^ s = r ^ (2 * s) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr, Nat.cast_ofNat, mul_comm 2 s]
    rw [Real.mul_rpow zero_le_two (sq_nonneg r), hrr] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem inv_two_pi_jb_half_le_two_rpow_half_mul_rpow_add_one {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) :
    (1 + (2 * Real.pi) ^ (-2 : ℝ) * r ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) * (r ^ s + 1) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← Real.rpow_natCast (_ ^ (s / 2)) 2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (2 ^ (s / 2)) 2, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
    mul_comm (s / 2) 2, show 2 * (s / 2) = s by ring]
  have hsq_eq : (r ^ s) ^ 2 = r ^ (2 * s) := by
    rw [← Real.rpow_natCast (r ^ s) 2, ← Real.rpow_mul hr, Nat.cast_ofNat, mul_comm s 2]
  exact (inv_two_pi_jb_le_two_rpow_mul_rpow_add_one hs hr).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [Real.rpow_nonneg hr s]) (by positivity))

private theorem lp_complex_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x : E, ⟪g x, g x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.reCLM_apply, ← Complex.ofReal_pow])

end Helpers

section InclusionAndFourier

/-- The continuous complex-linear inclusion `H^{s}(E) →L[ℂ] Lp ℂ 2 volume` for `0 ≤ s`,
defined via `H^{s}(E) ⊆ H^{0}(E)` and the identification `H^{0}(E) ≃ₗᵢ[ℂ] L²(E)`. -/
@[expose]
def toLp0CLM {s : ℝ} (hs : 0 ≤ s) : H^{s}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    BesselPotentialSpace.inclusion hs

/-- Definitional formula for `BesselPotentialSpace.toLp0CLM`. -/
theorem toLp0CLM_def {s : ℝ} (hs : 0 ≤ s) :
    toLp0CLM (E := E) hs =
      (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        BesselPotentialSpace.inclusion hs := rfl

/-- Evaluation formula for `BesselPotentialSpace.toLp0CLM`. -/
theorem toLp0CLM_apply {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    toLp0CLM hs u = (BesselPotentialSpace.inclusion hs u).toLp := by
  rw [toLp0CLM_def, ContinuousLinearMap.comp_apply]
  exact BesselPotentialSpace.toLpₗᵢ_apply (BesselPotentialSpace.inclusion hs u)

/-- The tempered distribution associated to `toLp0CLM hs u` equals `u.toDistr`. -/
@[simp]
theorem toDistr_toLp0CLM {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    ((toLp0CLM hs u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = u.toDistr := by
  rw [toLp0CLM_apply]
  have hb := (inclusion hs u).bessel_toDistr_eq_toLp
  rw [besselPotential_zero, ContinuousLinearMap.id_apply, toDistr_inclusion] at hb
  exact hb.symm

/-- `BesselPotentialSpace.toLp0CLM` is injective for every `0 ≤ s`. -/
theorem toLp0CLM_injective {s : ℝ} (hs : 0 ≤ s) : Function.Injective (toLp0CLM (E := E) hs) :=
  fun _ _ huv ↦ BesselPotentialSpace.ext (by rw [← toDistr_toLp0CLM hs, ← toDistr_toLp0CLM hs, huv])

/-- Compatibility of `toLp0CLM` with `inclusion` for `0 ≤ r ≤ s`. -/
@[simp]
theorem toLp0CLM_inclusion {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (u : H^{s}(E)) :
    toLp0CLM hr (inclusion hrs u) = toLp0CLM (hr.trans hrs) u := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  change Lp.toTemperedDistribution (toLp0CLM hr (inclusion hrs u)) =
    Lp.toTemperedDistribution (toLp0CLM (hr.trans hrs) u)
  rw [toDistr_toLp0CLM, toDistr_inclusion, toDistr_toLp0CLM]

/-- On Schwartz functions `φ : 𝓢(E, ℂ)`, `toLp0CLM hs` returns `φ.toLp 2`. -/
@[simp]
theorem toLp0CLM_toBesselPotentialSpaceCLM {s : ℝ} (hs : 0 ≤ s) (φ : 𝓢(E, ℂ)) :
    toLp0CLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) = φ.toLp 2 := by
  rw [toLp0CLM_apply, inclusion_toBesselPotentialSpaceCLM]
  exact SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero φ

/-- The inclusion `toLp0CLM hs : H^{s}(E) →L[ℂ] Lp ℂ 2 volume` has dense range. -/
theorem denseRange_toLp0CLM {s : ℝ} (hs : 0 ≤ s) : DenseRange (toLp0CLM (E := E) hs) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨SchwartzMap.toBesselPotentialSpaceCLM s 2 φ, toLp0CLM_toBesselPotentialSpaceCLM hs φ⟩

/-- Pointwise norm bound `‖toLp0CLM hs u‖ ≤ ‖u‖` for `0 ≤ s`. -/
theorem norm_toLp0CLM_apply_le {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) : ‖toLp0CLM hs u‖ ≤ ‖u‖ := by
  rw [toLp0CLM_apply, norm_toLp_eq]; exact norm_inclusion_apply_le hs u

/-- Operator norm bound `‖toLp0CLM hs‖ ≤ 1` for `0 ≤ s`. -/
theorem norm_toLp0CLM_le {s : ℝ} (hs : 0 ≤ s) : ‖toLp0CLM (E := E) hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_toLp0CLM_apply_le hs u

/-- Almost-everywhere `2π`-Fourier identity relating `𝓕 u.toLp` and `𝓕 (toLp0CLM hs u)`:
`(𝓕 u.toLp) ξ = (1 + ‖ξ‖²)^{s/2} • (𝓕 (toLp0CLM hs u)) ξ`. -/
theorem fourier_toLp_ae_toLp0CLM {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) ξ := by
  set w : E → ℂ := fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hloc : LocallyIntegrable (fun ξ : E ↦ w ξ • (𝓕 (toLp0CLM hs u)) ξ) volume :=
    ((Lp.memLp _).locallyIntegrable one_le_two).continuous_smul hw.1.continuous
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 u.toLp) hloc fun φ ↦ ?_
  have hdist : ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ w
        ((𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, ← u.bessel_toDistr_eq_toLp,
      TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      ← toDistr_toLp0CLM hs u, Lp.fourier_toTemperedDistribution_eq]
  rw [hdist, Lp.smulLeftCLM_toTemperedDistribution_apply hw (𝓕 (toLp0CLM hs u)) φ]

/-- Almost-everywhere `2π`-Fourier identity:
`(𝓕 (toLp0CLM hs u)) ξ = (1 + ‖ξ‖²)^{-s/2} • (𝓕 u.toLp) ξ`. -/
theorem fourier_toLp0CLM_ae_toLp {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    (𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) •
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
  filter_upwards [fourier_toLp_ae_toLp0CLM hs u] with ξ hξ
  rw [hξ, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2),
    show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul]

/-- Exact `H^{s}` norm identity in terms of Mathlib's `𝓕 (toLp0CLM hs u)` and `(1 + ‖ξ‖²) ^ s`. -/
theorem norm_sq_eq_integral_fourier_toLp0CLM {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    ‖u‖ ^ 2 = ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s *
      ‖(𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
  rw [← norm_fourier_toLp_eq u, lp_complex_norm_sq_eq_integral]
  refine integral_congr_ae ((fourier_toLp_ae_toLp0CLM hs u).mono fun ξ hξ ↦ ?_)
  dsimp only; rw [hξ, norm_ofReal_rpow_smul_sq (by positivity), show 2 * (s / 2) = s by ring]

/-- Dilation identity relating `bochnerPlancherelEquiv E ℂ (toLp0CLM hs u)` and
`𝓕 (toLp0CLM hs u)`. -/
theorem bochnerPlancherelEquiv_toLp0CLM {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) =
      Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ (by positivity) (𝓕 (toLp0CLM hs u)) := by
  rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]; rfl

/-- Almost-everywhere dilation relation between `bochnerPlancherelEquiv E ℂ (toLp0CLM hs u)`
and `𝓕 (toLp0CLM hs u)`. -/
theorem bochnerPlancherelEquiv_toLp0CLM_ae {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u)) : E → ℂ) =ᵐ[volume]
      fun k : E ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) ((2 * Real.pi)⁻¹ • k) :=
  Lp.coeFn_bochnerPlancherelEquiv (toLp0CLM hs u)

/-- Unitary angular-frequency identity relating `bochnerPlancherelEquiv E ℂ u.toLp` and
`bochnerPlancherelEquiv E ℂ (toLp0CLM hs u)` with weight `(1 + (2π)⁻² ‖k‖²) ^ (s / 2)`. -/
theorem bochnerPlancherelEquiv_toLp_ae_toLp0CLM {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ u.toLp) : E → ℂ) =ᵐ[volume]
      fun k : E ↦ (((1 + (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (⇑(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u)) : E → ℂ) k := by
  have hqmp : QuasiMeasurePreserving (fun k : E ↦ (2 * Real.pi)⁻¹ • k) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by positivity)
  filter_upwards [Lp.coeFn_bochnerPlancherelEquiv u.toLp, bochnerPlancherelEquiv_toLp0CLM_ae hs u,
    hqmp.ae_eq_comp (fourier_toLp_ae_toLp0CLM hs u)] with k hk1 hk2 hk3
  dsimp only [Function.comp_apply] at hk3
  have hnorm : ‖(2 * Real.pi)⁻¹ • k‖ ^ 2 = (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le), mul_pow,
      Real.rpow_neg h2pi.le, Real.rpow_two, inv_pow]
  rw [hk1, hk3, hk2, smul_comm, hnorm]

private theorem integrable_dilated_jb_mul_bochnerPlancherelEquiv {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(E)) :
    Integrable (fun k : E ↦ (1 + (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2) ^ s *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) k‖ ^ 2) volume := by
  refine ((Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ u.toLp)).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top).congr ?_
  filter_upwards [bochnerPlancherelEquiv_toLp_ae_toLp0CLM hs u] with k hk
  rw [ENNReal.toReal_ofNat, Real.rpow_two, hk, norm_ofReal_rpow_smul_sq (by positivity),
    show 2 * (s / 2) = s by ring]

/-- Exact `H^{s}` norm identity in angular Bochner--Plancherel coordinates:
`‖u‖² = ∫ k, (1 + (2π)⁻² ‖k‖²) ^ s * ‖bochnerPlancherelEquiv (toLp0CLM hs u) k‖²`. -/
theorem norm_sq_eq_integral_bochnerPlancherelEquiv_toLp0CLM {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(E)) :
    ‖u‖ ^ 2 = ∫ k : E, (1 + (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2) ^ s *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) k‖ ^ 2 := by
  rw [← norm_toLp_eq u, ← Lp.norm_bochnerPlancherelEquiv u.toLp, lp_complex_norm_sq_eq_integral]
  refine integral_congr_ae ((bochnerPlancherelEquiv_toLp_ae_toLp0CLM hs u).mono fun k hk ↦ ?_)
  dsimp only; rw [hk, norm_ofReal_rpow_smul_sq (by positivity), show 2 * (s / 2) = s by ring]

/-- Square-integrability of the Japanese-bracket weighted angular Fourier transform of
`toLp0CLM hs u`. -/
theorem memLp_japaneseBracket_smul_bochnerPlancherelEquiv_toLp0CLM {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(E)) :
    MemLp (fun k : E ↦ (((1 + ‖k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) k) 2 volume := by
  set û := Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u)
  have hmeas : AEStronglyMeasurable
      (fun k : E ↦ (((1 + ‖k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • û k) volume :=
    (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun x ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')).aestronglyMeasurable
      |>.smul (Lp.aestronglyMeasurable û)
  have hmem_dil : MemLp (fun k : E ↦ (((1 + (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2) ^ (s / 2) : ℝ) :
      ℂ) • û k) 2 volume :=
    (Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ u.toLp)).ae_eq
      (bochnerPlancherelEquiv_toLp_ae_toLp0CLM hs u)
  refine (hmem_dil.const_smul ((2 * Real.pi) ^ s : ℝ)).mono hmeas (.of_forall fun k ↦ ?_)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hpow := mul_le_mul_of_nonneg_left
    (two_pi_rpow_neg_mul_jb_le_inv_two_pi_jb (s := s / 2) (r := ‖k‖) (by positivity))
    (Real.rpow_nonneg h2pi_pos.le s)
  rw [← mul_assoc, ← Real.rpow_add h2pi_pos, show s + -2 * (s / 2) = 0 by ring, Real.rpow_zero,
    one_mul] at hpow
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

/-- Integrability of `(1 + ‖k‖²) ^ s * ‖bochnerPlancherelEquiv (toLp0CLM hs u) k‖²`. -/
theorem integrable_japaneseBracket_rpow_mul_bochnerPlancherelEquiv_toLp0CLM {s : ℝ}
    (hs : 0 ≤ s) (u : H^{s}(E)) :
    Integrable (fun k : E ↦ (1 + ‖k‖ ^ 2) ^ s *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) k‖ ^ 2) volume := by
  refine ((memLp_japaneseBracket_smul_bochnerPlancherelEquiv_toLp0CLM hs u).integrable_norm_rpow
    two_ne_zero ENNReal.ofNat_ne_top).congr (.of_forall fun k ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_ofReal_rpow_smul_sq (by positivity),
    show 2 * (s / 2) = s by ring]

/-- Lower norm comparison between `‖u‖²` and the unweighted Japanese-bracket angular integral. -/
theorem norm_sq_le_integral_japaneseBracket_bochnerPlancherelEquiv {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(E)) :
    ‖u‖ ^ 2 ≤ ∫ k : E, (1 + ‖k‖ ^ 2) ^ s *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) k‖ ^ 2 := by
  rw [norm_sq_eq_integral_bochnerPlancherelEquiv_toLp0CLM hs u]
  exact integral_mono (integrable_dilated_jb_mul_bochnerPlancherelEquiv hs u)
    (integrable_japaneseBracket_rpow_mul_bochnerPlancherelEquiv_toLp0CLM hs u) fun _ ↦
    mul_le_mul_of_nonneg_right (inv_two_pi_jb_le_jb hs) (sq_nonneg _)

/-- Upper norm comparison between the unweighted Japanese-bracket angular integral and
`(2π)^{2s} ‖u‖²`. -/
theorem integral_japaneseBracket_bochnerPlancherelEquiv_le_norm_sq {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(E)) :
    (∫ k : E, (1 + ‖k‖ ^ 2) ^ s *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) k‖ ^ 2) ≤
      (2 * Real.pi) ^ (2 * s) * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_integral_bochnerPlancherelEquiv_toLp0CLM hs u, ← integral_const_mul]
  refine integral_mono (integrable_japaneseBracket_rpow_mul_bochnerPlancherelEquiv_toLp0CLM hs u)
    ((integrable_dilated_jb_mul_bochnerPlancherelEquiv hs u).const_mul _) fun k ↦ ?_
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hpow := mul_le_mul_of_nonneg_left
    (two_pi_rpow_neg_mul_jb_le_inv_two_pi_jb (s := s) (r := ‖k‖) hs)
    (Real.rpow_nonneg h2pi_pos.le (2 * s))
  rw [← mul_assoc, ← Real.rpow_add h2pi_pos, show 2 * s + -2 * s = 0 by ring, Real.rpow_zero,
    one_mul] at hpow
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-- Square-integrability of `k ↦ ‖k‖ ^ s • bochnerPlancherelEquiv (toLp0CLM hs u) k`. -/
theorem memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(E)) :
    MemLp (fun k : E ↦ (‖k‖ ^ s : ℝ) •
      (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) k) 2 volume := by
  set û := Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u)
  have hmeas : AEStronglyMeasurable (fun k : E ↦ (‖k‖ ^ s : ℝ) • û k) volume :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hs).aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable û)
  have hmem_dil : MemLp (fun k : E ↦ (((1 + (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2) ^ (s / 2) : ℝ) :
      ℂ) • û k) 2 volume :=
    (Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ u.toLp)).ae_eq
      (bochnerPlancherelEquiv_toLp_ae_toLp0CLM hs u)
  refine (hmem_dil.const_smul ((2 * Real.pi) ^ s : ℝ)).mono hmeas (.of_forall fun k ↦ ?_)
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_two_pi_rpow_mul_inv_two_pi_jb_half hs (norm_nonneg k)) (norm_nonneg _)

/-- Complex Bessel-potential characterization in terms of `bochnerPlancherelEquiv` and the
homogeneous angular frequency weight `‖k‖ ^ s` (`0 ≤ s`). -/
theorem memSobolev_iff_memLp_norm_rpow_smul_bochnerPlancherelEquiv {s : ℝ} (hs : 0 ≤ s)
    (f : Lp ℂ 2 (volume : Measure E)) :
    TemperedDistribution.MemSobolev s 2 (f : 𝓢'(E, ℂ)) ↔
      MemLp (fun k : E ↦ (‖k‖ ^ s : ℝ) •
        (Lp.bochnerPlancherelEquiv E ℂ f : E → ℂ) k) 2 volume := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set fHat := Lp.bochnerPlancherelEquiv E ℂ f
  constructor
  · intro hf
    have h0 : toLp0CLM hs hf.toBesselPotentialSpace = f := by
      refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure E)) (p := 2)) ?_
      change Lp.toTemperedDistribution (toLp0CLM hs hf.toBesselPotentialSpace) =
        Lp.toTemperedDistribution f
      rw [toDistr_toLp0CLM, MemSobolev.toBesselPotentialSpace_toDistr]
    simpa only [h0] using
      memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs hf.toBesselPotentialSpace
  · intro hhom
    have hmem_dil : MemLp (fun k : E ↦ (((1 + (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2) ^ (s / 2) :
        ℝ) : ℂ) • fHat k) 2 volume := by
      have hmeas : AEStronglyMeasurable (fun k : E ↦
          (((1 + (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • fHat k) volume :=
        (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_const.mul
          (continuous_norm.pow 2))).rpow_const fun x ↦
          Or.inl (add_pos_of_pos_of_nonneg one_pos
            (by positivity : 0 ≤ (2 * Real.pi) ^ (-2 : ℝ) * ‖x‖ ^ 2)).ne')).aestronglyMeasurable
          |>.smul (Lp.aestronglyMeasurable fHat)
      refine ((hhom.norm.add (Lp.memLp fHat).norm).const_mul (2 ^ (s / 2))).mono hmeas
        (.of_forall fun k ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (by positivity), norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) (s / 2)), norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg k) s),
        show ‖k‖ ^ s * ‖fHat k‖ + ‖fHat k‖ = (‖k‖ ^ s + 1) * ‖fHat k‖ by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (inv_two_pi_jb_half_le_two_rpow_half_mul_rpow_add_one hs (norm_nonneg k)) (norm_nonneg _)
    set g_ang : Lp ℂ 2 (volume : Measure E) := hmem_dil.toLp _
    set g_four := Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi) h2pi_pos.ne' g_ang
    refine ⟨𝓕⁻ g_four, ?_⟩
    have hfour : 𝓕 (besselPotential E ℂ s (f : 𝓢'(E, ℂ))) = (g_four : 𝓢'(E, ℂ)) := by
      set w : E → ℂ := fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
      have hw : w.HasTemperateGrowth := by fun_prop
      have hg_ae : (g_four : E → ℂ) =ᵐ[volume]
          fun ξ : E ↦ w ξ • (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ := by
        have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E) h2pi_pos.ne'
        filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi) h2pi_pos.ne' g_ang,
          hqmp.ae_eq_comp hmem_dil.coeFn_toLp,
          hqmp.ae_eq_comp (Lp.coeFn_bochnerPlancherelEquiv f)] with ξ h1 h2 h3
        dsimp only [Function.comp_apply] at h2 h3
        have hnorm : (2 * Real.pi) ^ (-2 : ℝ) * ‖(2 * Real.pi) • ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le, mul_pow, Real.rpow_neg h2pi_pos.le,
            Real.rpow_two, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 h2pi_pos.ne'), one_mul]
        have hcoeff : |2 * Real.pi| ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
          rw [abs_of_pos h2pi_pos, ← Real.rpow_add h2pi_pos, neg_div, add_neg_cancel,
            Real.rpow_zero]
        rw [h1, h2, h3, smul_smul, inv_mul_cancel₀ h2pi_pos.ne', one_smul, hnorm,
          smul_comm (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ), smul_smul, hcoeff, one_smul]
      ext φ
      rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        Lp.fourier_toTemperedDistribution_eq, Lp.smulLeftCLM_toTemperedDistribution_apply hw,
        Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (hg_ae.mono fun ξ hξ ↦ by simp only [hξ, w])
    have hinv := congrArg (fun T : 𝓢'(E, ℂ) ↦ 𝓕⁻ T) hfour
    rwa [FourierTransform.fourierInv_fourier_eq, Lp.fourierInv_toTemperedDistribution_eq] at hinv

end InclusionAndFourier

section DirichletForm

/-- The angular-frequency weighted Fourier map
`u ↦ (ξ ↦ ‖ξ‖ ^ s • bochnerPlancherelEquiv (toLp0CLM hs u) ξ)` as a bounded complex-linear
operator `H^{s}(E) →L[ℂ] Lp ℂ 2 volume` for `0 ≤ s`. -/
@[expose]
def angularWeightedFourierCLM {s : ℝ} (hs : 0 ≤ s) :
    H^{s}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs u).toLp _
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards
          [(memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs (u + v)).coeFn_toLp,
          (memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs u).coeFn_toLp,
          (memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs v).coeFn_toLp,
          Lp.coeFn_add ((memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs u).toLp _)
            ((memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs v).toLp _),
          Lp.coeFn_add (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u))
            (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs v))] with ξ h1 h2 h3 h4 h5
        rw [h1, map_add, map_add, h5, Pi.add_apply, h4, Pi.add_apply, h2, h3, smul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards
          [(memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs (c • u)).coeFn_toLp,
          (memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs u).toLp _),
          Lp.coeFn_smul c (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u))] with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, h1, map_smul, map_smul, h4, Pi.smul_apply, h3, Pi.smul_apply, h2,
          smul_comm] }
    ((2 * Real.pi) ^ s)
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [lp_complex_norm_sq_eq_integral, mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ s) 2,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2,
        norm_sq_eq_integral_bochnerPlancherelEquiv_toLp0CLM hs u, ← integral_const_mul]
      have hint1 : Integrable (fun ξ : E ↦
          ‖((memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs u).toLp _) ξ‖ ^ 2)
          volume := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (Lp.memLp ((memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs u).toLp
            _)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      refine integral_mono_ae hint1
        ((integrable_dilated_jb_mul_bochnerPlancherelEquiv hs u).const_mul _) ?_
      filter_upwards [(memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs u).coeFn_toLp]
        with k hk
      rw [hk, norm_rpow_smul_sq (norm_nonneg k)]
      calc ‖k‖ ^ (2 * s) * ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) k‖ ^ 2
          ≤ (2 * Real.pi) ^ (2 * s) * (1 + (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2) ^ s *
              ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) k‖ ^ 2 := by
              gcongr; exact rpow_two_mul_le_two_pi_rpow_mul_inv_two_pi_jb hs (norm_nonneg k)
        _ = (2 * Real.pi) ^ (2 * s) * ((1 + (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2) ^ s *
              ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) k‖ ^ 2) := by ring)

/-- Almost-everywhere evaluation formula for `angularWeightedFourierCLM`. -/
theorem angularWeightedFourierCLM_ae {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    (angularWeightedFourierCLM hs u : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (‖ξ‖ ^ s : ℝ) •
        (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) ξ :=
  (memLp_norm_rpow_smul_bochnerPlancherelEquiv_toLp0CLM hs u).coeFn_toLp

private theorem integrable_norm_rpow_mul_bochnerPlancherelEquiv {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(E)) :
    Integrable (fun ξ : E ↦ ‖ξ‖ ^ (2 * s) *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) ξ‖ ^ 2) volume := by
  refine ((Lp.memLp (angularWeightedFourierCLM hs u)).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top).congr ?_
  filter_upwards [angularWeightedFourierCLM_ae hs u] with ξ hξ
  rw [ENNReal.toReal_ofNat, Real.rpow_two, hξ, norm_rpow_smul_sq (norm_nonneg ξ)]

/-- Operator-norm bound `‖angularWeightedFourierCLM hs‖ ≤ (2π) ^ s`. -/
theorem norm_angularWeightedFourierCLM_le {s : ℝ} (hs : 0 ≤ s) :
    ‖angularWeightedFourierCLM (E := E) hs‖ ≤ (2 * Real.pi) ^ s :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Pointwise norm bound `‖angularWeightedFourierCLM hs u‖ ≤ (2π) ^ s * ‖u‖`. -/
theorem norm_angularWeightedFourierCLM_apply_le {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    ‖angularWeightedFourierCLM hs u‖ ≤ (2 * Real.pi) ^ s * ‖u‖ :=
  (angularWeightedFourierCLM hs).le_of_opNorm_le (norm_angularWeightedFourierCLM_le hs) u

/-- At order `s = 0`, `angularWeightedFourierCLM` coincides with `bochnerPlancherelEquiv`. -/
@[simp]
theorem angularWeightedFourierCLM_zero (u : H^{0}(E)) :
    angularWeightedFourierCLM (le_rfl : (0 : ℝ) ≤ 0) u =
      Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM le_rfl u) := by
  refine Lp.ext ?_
  filter_upwards [angularWeightedFourierCLM_ae le_rfl u] with ξ hξ; simpa using hξ

/-- The continuous sesquilinear fractional Dirichlet form on `H^{s}(E)` (`0 ≤ s`),
conjugate-linear in the first argument and complex-linear in the second argument:
`complexFracDirichletForm hs u v =
  ⟪angularWeightedFourierCLM hs u, angularWeightedFourierCLM hs v⟫_ℂ`. -/
@[expose]
def complexFracDirichletForm {s : ℝ} (hs : 0 ≤ s) : H^{s}(E) →L⋆[ℂ] H^{s}(E) →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪angularWeightedFourierCLM hs u, angularWeightedFourierCLM hs v⟫_ℂ
          map_add' := fun _ _ ↦ by simp [inner_add_right]
          map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
      map_add' := fun _ _ ↦ by ext v; simp [inner_add_left]
      map_smul' := fun _ _ ↦ by ext v; simp [inner_smul_left] }
    ((2 * Real.pi) ^ (2 * s))
    (fun u v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hcs := @norm_inner_le_norm ℂ _ _ _ _ (angularWeightedFourierCLM hs u)
        (angularWeightedFourierCLM hs v)
      have hu := norm_angularWeightedFourierCLM_apply_le hs u
      have hv := norm_angularWeightedFourierCLM_apply_le hs v
      calc ‖⟪angularWeightedFourierCLM hs u, angularWeightedFourierCLM hs v⟫_ℂ‖
          ≤ ‖angularWeightedFourierCLM hs u‖ * ‖angularWeightedFourierCLM hs v‖ := hcs
        _ ≤ ((2 * Real.pi) ^ s * ‖u‖) * ((2 * Real.pi) ^ s * ‖v‖) := by gcongr
        _ = (2 * Real.pi) ^ (2 * s) * ‖u‖ * ‖v‖ := by
            rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
              show s + s = 2 * s by ring]; ring)

/-- Definitional formula for `complexFracDirichletForm`. -/
theorem complexFracDirichletForm_def {s : ℝ} (hs : 0 ≤ s) (u v : H^{s}(E)) :
    complexFracDirichletForm hs u v =
      ⟪angularWeightedFourierCLM hs u, angularWeightedFourierCLM hs v⟫_ℂ := rfl

private theorem complexFracDirichletForm_integrand_ae {s : ℝ} (hs : 0 ≤ s) (u v : H^{s}(E)) :
    (fun ξ : E ↦ ⟪(angularWeightedFourierCLM hs u) ξ, (angularWeightedFourierCLM hs v) ξ⟫_ℂ)
      =ᵐ[volume] fun ξ : E ↦ ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) *
        conj ((Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) ξ) *
        (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs v) : E → ℂ) ξ := by
  filter_upwards [angularWeightedFourierCLM_ae hs u, angularWeightedFourierCLM_ae hs v]
    with ξ hu hv
  rw [hu, hv, RCLike.inner_apply, Complex.real_smul, Complex.real_smul, map_mul,
    Complex.conj_ofReal]
  have hpow : ‖ξ‖ ^ s * ‖ξ‖ ^ s = ‖ξ‖ ^ (2 * s) := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat, mul_comm s 2]
  have hcast : (((‖ξ‖ ^ s : ℝ) : ℂ) * ((‖ξ‖ ^ s : ℝ) : ℂ)) = ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hpow]
  rw [show ((‖ξ‖ ^ s : ℝ) : ℂ) * (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs v) : E → ℂ) ξ *
      (((‖ξ‖ ^ s : ℝ) : ℂ) *
        starRingEnd ℂ ((Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) ξ)) =
      (((‖ξ‖ ^ s : ℝ) : ℂ) * ((‖ξ‖ ^ s : ℝ) : ℂ)) *
        conj ((Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) ξ) *
        (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs v) : E → ℂ) ξ by ring, hcast]

/-- Integrability of the frequency-space integrand of `complexFracDirichletForm`. -/
theorem integrable_complexFracDirichletForm_integrand {s : ℝ} (hs : 0 ≤ s) (u v : H^{s}(E)) :
    Integrable (fun ξ : E ↦
      ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) *
        conj ((Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) ξ) *
        (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs v) : E → ℂ) ξ) volume :=
  (L2.integrable_inner (angularWeightedFourierCLM hs u)
    (angularWeightedFourierCLM hs v)).congr (complexFracDirichletForm_integrand_ae hs u v)

/-- Exact angular-frequency Bochner--Plancherel integral formula for
`complexFracDirichletForm`. -/
theorem complexFracDirichletForm_eq_integral {s : ℝ} (hs : 0 ≤ s) (u v : H^{s}(E)) :
    complexFracDirichletForm hs u v = ∫ ξ : E, ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) *
      conj ((Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) ξ) *
      (Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs v) : E → ℂ) ξ := by
  rw [complexFracDirichletForm_def, L2.inner_def]
  exact integral_congr_ae (complexFracDirichletForm_integrand_ae hs u v)

/-- Hermitian symmetry of `complexFracDirichletForm`. -/
theorem complexFracDirichletForm_conj_symm {s : ℝ} (hs : 0 ≤ s) (u v : H^{s}(E)) :
    conj (complexFracDirichletForm hs u v) = complexFracDirichletForm hs v u := by
  rw [complexFracDirichletForm_def, complexFracDirichletForm_def, inner_conj_symm]

/-- Operator-norm bound `‖complexFracDirichletForm hs‖ ≤ (2π) ^ (2s)`. -/
theorem norm_complexFracDirichletForm_le {s : ℝ} (hs : 0 ≤ s) :
    ‖complexFracDirichletForm (E := E) hs‖ ≤ (2 * Real.pi) ^ (2 * s) :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- At order `s = 0`, `complexFracDirichletForm` reduces to the `L²` inner product. -/
@[simp]
theorem complexFracDirichletForm_zero_order (u v : H^{0}(E)) :
    complexFracDirichletForm (le_rfl : (0 : ℝ) ≤ 0) u v =
      ⟪toLp0CLM le_rfl u, toLp0CLM le_rfl v⟫_ℂ := by
  rw [complexFracDirichletForm_def, angularWeightedFourierCLM_zero, angularWeightedFourierCLM_zero,
    Lp.inner_bochnerPlancherelEquiv]

/-- The squared homogeneous complex fractional Sobolev seminorm on `H^{s}(E)` (`0 ≤ s`). -/
@[expose]
def complexFracSeminormSq {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) : ℝ :=
  (complexFracDirichletForm hs u u).re

/-- Definitional formula for `complexFracSeminormSq`. -/
theorem complexFracSeminormSq_def {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    complexFracSeminormSq hs u = (complexFracDirichletForm hs u u).re := rfl

/-- `complexFracSeminormSq hs u` equals `‖angularWeightedFourierCLM hs u‖ ^ 2`. -/
theorem complexFracSeminormSq_eq_norm_sq {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    complexFracSeminormSq hs u = ‖angularWeightedFourierCLM hs u‖ ^ 2 := by
  simp [complexFracSeminormSq_def, complexFracDirichletForm_def, inner_self_eq_norm_sq_to_K, sq]

/-- `complexFracDirichletForm hs u u` is purely real and equals `(complexFracSeminormSq hs u : ℂ)`.
-/
theorem complexFracDirichletForm_self_eq {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    complexFracDirichletForm hs u u = (complexFracSeminormSq hs u : ℂ) := by
  rw [complexFracDirichletForm_def, inner_self_eq_norm_sq_to_K, complexFracSeminormSq_eq_norm_sq]
  norm_cast

/-- Nonnegativity of `complexFracSeminormSq hs u`. -/
theorem complexFracSeminormSq_nonneg {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    0 ≤ complexFracSeminormSq hs u := by
  rw [complexFracSeminormSq_eq_norm_sq]; exact sq_nonneg _

@[simp]
theorem complexFracSeminormSq_zero {s : ℝ} (hs : 0 ≤ s) :
    complexFracSeminormSq hs (0 : H^{s}(E)) = 0 := by simp [complexFracSeminormSq_def]

@[simp]
theorem complexFracSeminormSq_neg {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    complexFracSeminormSq hs (-u) = complexFracSeminormSq hs u := by
  simp [complexFracSeminormSq_def]

theorem complexFracSeminormSq_smul {s : ℝ} (hs : 0 ≤ s) (c : ℂ) (u : H^{s}(E)) :
    complexFracSeminormSq hs (c • u) = ‖c‖ ^ 2 * complexFracSeminormSq hs u := by
  rw [complexFracSeminormSq_eq_norm_sq, map_smul, norm_smul, mul_pow,
    complexFracSeminormSq_eq_norm_sq]

/-- Cauchy--Schwarz inequality for `complexFracDirichletForm`:
`‖complexFracDirichletForm hs u v‖ ≤ √(complexFracSeminormSq hs u) * √(complexFracSeminormSq hs v)`.
-/
theorem norm_complexFracDirichletForm_le_mul {s : ℝ} (hs : 0 ≤ s) (u v : H^{s}(E)) :
    ‖complexFracDirichletForm hs u v‖ ≤
      Real.sqrt (complexFracSeminormSq hs u) * Real.sqrt (complexFracSeminormSq hs v) := by
  rw [complexFracDirichletForm_def, complexFracSeminormSq_eq_norm_sq,
    complexFracSeminormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact @norm_inner_le_norm ℂ _ _ _ _ _ _

/-- Exact angular-frequency Bochner--Plancherel integral representation of
`complexFracSeminormSq`:
`complexFracSeminormSq hs u = ∫ ξ, ‖ξ‖ ^ (2s) * ‖bochnerPlancherelEquiv (toLp0CLM hs u) ξ‖²`. -/
theorem complexFracSeminormSq_eq_integral {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    complexFracSeminormSq hs u = ∫ ξ : E, ‖ξ‖ ^ (2 * s) *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u) : E → ℂ) ξ‖ ^ 2 := by
  rw [complexFracSeminormSq_eq_norm_sq, lp_complex_norm_sq_eq_integral]
  refine integral_congr_ae ((angularWeightedFourierCLM_ae hs u).mono fun ξ hξ ↦ ?_)
  dsimp only; rw [hξ, norm_rpow_smul_sq (norm_nonneg ξ)]

private theorem memLp_two_pi_norm_rpow_smul_fourier {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    MemLp (fun ξ : E ↦ ((2 * Real.pi * ‖ξ‖) ^ s : ℝ) •
      (𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E) h2pi_pos.ne'
  have heq : (fun ξ : E ↦ ((2 * Real.pi * ‖ξ‖) ^ s : ℝ) •
      (𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) ξ) =ᵐ[volume]
      fun ξ : E ↦ (|2 * Real.pi| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (angularWeightedFourierCLM hs u : E → ℂ) ((2 * Real.pi) • ξ) := by
    filter_upwards [hqmp.ae_eq_comp (angularWeightedFourierCLM_ae hs u),
      hqmp.ae_eq_comp (bochnerPlancherelEquiv_toLp0CLM_ae hs u)] with ξ h1 h2
    dsimp only [Function.comp_apply] at h1 h2
    have hinv : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ) = ξ := by
      rw [smul_smul, inv_mul_cancel₀ h2pi_pos.ne', one_smul]
    have hcoeff : |2 * Real.pi| ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
      rw [abs_of_pos h2pi_pos, ← Real.rpow_add h2pi_pos, neg_div, add_neg_cancel, Real.rpow_zero]
    rw [h1, h2, hinv, norm_smul, Real.norm_of_nonneg h2pi_pos.le,
      smul_comm ((2 * Real.pi * ‖ξ‖) ^ s : ℝ), smul_smul, hcoeff, one_smul]
  exact ((Lp.memLp (angularWeightedFourierCLM hs u)).unitaryDilate h2pi_pos.ne').ae_eq heq.symm

/-- Exact `2π`-frequency integral representation of `complexFracSeminormSq`:
`complexFracSeminormSq hs u = ∫ ξ, (2π ‖ξ‖) ^ (2s) * ‖(𝓕 (toLp0CLM hs u)) ξ‖²`. -/
theorem complexFracSeminormSq_eq_integral_fourier {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    complexFracSeminormSq hs u = ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
      ‖(𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hmem_four := memLp_two_pi_norm_rpow_smul_fourier hs u
  have hdil : Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc (hmem_four.toLp _) =
      angularWeightedFourierCLM hs u := by
    refine Lp.ext ?_
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E) hc
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc (hmem_four.toLp _),
      hqmp.ae_eq_comp hmem_four.coeFn_toLp,
      angularWeightedFourierCLM_ae hs u, bochnerPlancherelEquiv_toLp0CLM_ae hs u]
      with k h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2
    have hnorm : 2 * Real.pi * ‖(2 * Real.pi)⁻¹ • k‖ = ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le), ← mul_assoc,
        mul_inv_cancel₀ h2pi_pos.ne', one_mul]
    have habs : |(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) =
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      rw [abs_of_pos (inv_pos.mpr h2pi_pos), Real.inv_rpow h2pi_pos.le,
        ← Real.rpow_neg h2pi_pos.le, neg_div]
    rw [h1, h2, hnorm, habs, h3, h4, smul_comm]
  rw [complexFracSeminormSq_eq_norm_sq, ← hdil, LinearIsometryEquiv.norm_map,
    lp_complex_norm_sq_eq_integral]
  refine integral_congr_ae (hmem_four.coeFn_toLp.mono fun ξ hξ ↦ ?_)
  dsimp only; rw [hξ, norm_rpow_smul_sq (by positivity)]

/-- Two-sided norm equivalence (lower bound):
`2 ^ (-s) * ‖u‖ ^ 2 ≤ complexFracSeminormSq hs u + ‖toLp0CLM hs u‖ ^ 2` for `0 ≤ s`. -/
theorem two_rpow_neg_mul_norm_sq_le_complexFracSeminormSq_add {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(E)) :
    2 ^ (-s) * ‖u‖ ^ 2 ≤ complexFracSeminormSq hs u + ‖toLp0CLM hs u‖ ^ 2 := by
  set û := Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs u)
  have hint_lp : Integrable (fun k : E ↦ ‖û k‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp û).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hsq : ‖u‖ ^ 2 ≤ 2 ^ s * (complexFracSeminormSq hs u + ‖toLp0CLM hs u‖ ^ 2) := by
    rw [norm_sq_eq_integral_bochnerPlancherelEquiv_toLp0CLM hs u, complexFracSeminormSq_eq_integral,
      ← Lp.norm_bochnerPlancherelEquiv (toLp0CLM hs u), lp_complex_norm_sq_eq_integral,
      ← integral_add (integrable_norm_rpow_mul_bochnerPlancherelEquiv hs u) hint_lp,
      ← integral_const_mul]
    refine integral_mono (integrable_dilated_jb_mul_bochnerPlancherelEquiv hs u)
      (((integrable_norm_rpow_mul_bochnerPlancherelEquiv hs u).add hint_lp).const_mul _)
      fun k ↦ ?_
    calc (1 + (2 * Real.pi) ^ (-2 : ℝ) * ‖k‖ ^ 2) ^ s * ‖û k‖ ^ 2
        ≤ (2 ^ s * (‖k‖ ^ (2 * s) + 1)) * ‖û k‖ ^ 2 := by
          gcongr; exact inv_two_pi_jb_le_two_rpow_mul_rpow_add_one hs (norm_nonneg k)
      _ = 2 ^ s * (‖k‖ ^ (2 * s) * ‖û k‖ ^ 2 + ‖û k‖ ^ 2) := by ring
  have hpow : (2 : ℝ) ^ (-s) * 2 ^ s = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  calc 2 ^ (-s) * ‖u‖ ^ 2
      ≤ 2 ^ (-s) * (2 ^ s * (complexFracSeminormSq hs u + ‖toLp0CLM hs u‖ ^ 2)) := by gcongr
    _ = complexFracSeminormSq hs u + ‖toLp0CLM hs u‖ ^ 2 := by
        rw [← mul_assoc, hpow, one_mul]

/-- Two-sided norm equivalence (upper bound):
`complexFracSeminormSq hs u + ‖toLp0CLM hs u‖ ^ 2 ≤ (1 + (2π) ^ (2s)) * ‖u‖ ^ 2` for `0 ≤ s`. -/
theorem complexFracSeminormSq_add_le_mul_norm_sq {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    complexFracSeminormSq hs u + ‖toLp0CLM hs u‖ ^ 2 ≤
      (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ ^ 2 := by
  have h1 : complexFracSeminormSq hs u ≤ (2 * Real.pi) ^ (2 * s) * ‖u‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_angularWeightedFourierCLM_apply_le hs u) 2
    rwa [← complexFracSeminormSq_eq_norm_sq, mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ s) 2,
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2] at hsq
  have h2 : ‖toLp0CLM hs u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_toLp0CLM_apply_le hs u) 2
  linarith

/-- Square-root two-sided norm equivalence between
`√(complexFracSeminormSq hs u + ‖toLp0CLM hs u‖²)` and `‖u‖` for `0 ≤ s`. -/
theorem norm_equiv_complexFracSeminormSq {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    2 ^ (-s / 2) * ‖u‖ ≤ Real.sqrt (complexFracSeminormSq hs u + ‖toLp0CLM hs u‖ ^ 2) ∧
      Real.sqrt (complexFracSeminormSq hs u + ‖toLp0CLM hs u‖ ^ 2) ≤
        Real.sqrt (1 + (2 * Real.pi) ^ (2 * s)) * ‖u‖ := ⟨by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 ^ (-s / 2) * ‖u‖), mul_pow,
    ← Real.rpow_natCast (2 ^ (-s / 2)) 2, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
    show -s / 2 * 2 = -s by ring]
  exact Real.sqrt_le_sqrt (two_rpow_neg_mul_norm_sq_le_complexFracSeminormSq_add hs u), by
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (complexFracSeminormSq_add_le_mul_norm_sq hs u)⟩

/-- For `0 < s` and `[Nontrivial E]`, `complexFracSeminormSq hs u = 0 ↔ u = 0`. -/
theorem complexFracSeminormSq_eq_zero_iff [Nontrivial E] {s : ℝ} (hs : 0 < s) (u : H^{s}(E)) :
    complexFracSeminormSq hs.le u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact complexFracSeminormSq_zero hs.le⟩
  rw [complexFracSeminormSq_eq_integral] at h0
  have hae : (fun ξ : E ↦ ‖ξ‖ ^ (2 * s) *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs.le u) : E → ℂ) ξ‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
      (integrable_norm_rpow_mul_bochnerPlancherelEquiv hs.le u)).mp h0
  have hzero_ae : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
  have hhat0 : Lp.bochnerPlancherelEquiv E ℂ (toLp0CLM hs.le u) = 0 := Lp.ext (by
    filter_upwards [hae, hzero_ae, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h1 hne h3
    dsimp only [Pi.zero_apply] at h1 h3
    have hpos : 0 < ‖ξ‖ ^ (2 * s) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _
    rw [h3]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hpos.ne')))
  exact toLp0CLM_injective hs.le ((Lp.bochnerPlancherelEquiv E ℂ).injective (by simpa using hhat0))

end DirichletForm

section CosineGagliardoIdentity

private theorem coeFn_conjLp (f : Lp ℂ 2 (volume : Measure E)) :
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f : E → ℂ) =ᵐ[volume] fun x ↦ conj (f x) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp f

/-- Complex conjugation on `L²(E; ℂ)` intertwines `𝓕` with coordinate reflection and
conjugation: `(𝓕 (conj f)) ξ = conj ((𝓕 f) (-ξ))` almost everywhere. -/
theorem fourier_conjLp (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f) =
      Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (𝓕 f)) := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hcont1 : Continuous (fun g : Lp ℂ 2 (volume : Measure E) ↦ 𝓕 (C.compLp g)) :=
    (Lp.fourierTransformₗᵢ E ℂ).continuous.comp (C.compLpL 2 (volume : Measure E)).continuous
  have hcont2 : Continuous (fun g : Lp ℂ 2 (volume : Measure E) ↦
      Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) (C.compLp (𝓕 g))) :=
    (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)).continuous.comp
      ((C.compLpL 2 (volume : Measure E)).continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)
  refine DenseRange.induction_on (p := fun g ↦
      𝓕 (C.compLp g) = Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) (C.compLp (𝓕 g)))
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    f (isClosed_eq hcont1 hcont2) fun φ ↦ ?_
  change 𝓕 (C.compLp (φ.toLp 2)) =
    Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) (C.compLp (𝓕 (φ.toLp 2)))
  let g : E → ℂ := fun x ↦ conj (φ x)
  have hg_int : Integrable g volume := C.integrable_comp (φ.integrable (μ := volume))
  have hg_mem : MemLp g 2 volume := C.comp_memLp' (φ.memLp 2 volume)
  have hconj_toLp : C.compLp (φ.toLp 2) = hg_mem.toLp g := Lp.ext (by
    filter_upwards [coeFn_conjLp (φ.toLp 2), φ.coeFn_toLp 2 volume, hg_mem.coeFn_toLp]
      with x h1 h2 h3; rw [h1, h2, h3])
  have hfour_pt : ∀ ξ : E, 𝓕 g ξ = conj (𝓕 (φ : E → ℂ) (-ξ)) := fun ξ ↦ by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 2; rw [inner_neg_right]; push_cast; ring
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E) (by norm_num : (-1 : ℝ) ≠ 0)
  refine Lp.ext ?_
  filter_upwards [hconj_toLp ▸ hg_int.coeFn_fourier_toLp hg_mem,
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (C.compLp (𝓕 (φ.toLp 2))),
    hqmp.ae_eq_comp (coeFn_conjLp (𝓕 (φ.toLp 2))),
    hqmp.ae_eq_comp (SchwartzMap.toLp_fourier_eq φ ▸ (𝓕 φ).coeFn_toLp 2 volume)]
    with ξ h1 h2 h3 h4
  dsimp only [Function.comp_apply] at h3 h4
  rw [h1, hfour_pt, h2, h3, h4, abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul,
    SchwartzMap.fourier_coe]

private theorem ae_fourier_conjLp (f : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ conj ((𝓕 f : Lp ℂ 2 (volume : Measure E)) (-ξ)) := by
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E) (by norm_num : (-1 : ℝ) ≠ 0)
  filter_upwards [fourier_conjLp f ▸ Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (𝓕 f)),
    hqmp.ae_eq_comp (coeFn_conjLp (𝓕 f))] with ξ h1 h2
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul]

private theorem ofReal_compLp_re_eq (f : Lp ℂ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp f) =
      (2⁻¹ : ℂ) • (f + (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f) := Lp.ext (by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp f),
    Complex.reCLM.coeFn_compLp f,
    Lp.coeFn_smul (2⁻¹ : ℂ) (f + (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f),
    Lp.coeFn_add f ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f), coeFn_conjLp f]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, Pi.add_apply, h5]
  simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply, smul_eq_mul]
  apply Complex.ext <;> simp; ring)

private theorem ofReal_compLp_im_eq (f : Lp ℂ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (Complex.imCLM.compLp f) =
      (-(2⁻¹ : ℂ) * Complex.I) • (f - (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f) := Lp.ext (by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.imCLM.compLp f),
    Complex.imCLM.coeFn_compLp f,
    Lp.coeFn_smul (-(2⁻¹ : ℂ) * Complex.I) (f - (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f),
    Lp.coeFn_sub f ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f), coeFn_conjLp f]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, Pi.sub_apply, h5]
  simp only [Complex.ofRealCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  apply Complex.ext <;> simp; ring)

private theorem fourier_ofReal_re_compLp (u₀ : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u₀)) =
      (2⁻¹ : ℂ) • (𝓕 u₀ + 𝓕 ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp u₀)) := by
  rw [ofReal_compLp_re_eq u₀]; change Lp.fourierTransformₗᵢ E ℂ _ = _; rw [map_smul, map_add]; rfl

private theorem fourier_ofReal_im_compLp (u₀ : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (Complex.ofRealCLM.compLp (Complex.imCLM.compLp u₀)) =
      (-(2⁻¹ : ℂ) * Complex.I) • (𝓕 u₀ - 𝓕 ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp u₀)) := by
  rw [ofReal_compLp_im_eq u₀]; change Lp.fourierTransformₗᵢ E ℂ _ = _; rw [map_smul, map_sub]; rfl

private theorem memLp_jb_smul_fourier_conj {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      conj ((𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) (-ξ))) 2 volume := by
  have h1 : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      (𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume :=
    (Lp.memLp (𝓕 u.toLp)).ae_eq (fourier_toLp_ae_toLp0CLM hs u)
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp'
    (h1.comp_measurePreserving (Measure.measurePreserving_neg volume))).ae_eq
    (.of_forall fun ξ ↦ by simp [norm_neg])

private theorem memSobolev_real_lincomb {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E))
    (g : Lp ℝ 2 (volume : Measure E)) (c : ℂ) (sign : ℝ)
    (hfour : 𝓕 (Complex.ofRealCLM.compLp g) = c • (𝓕 (toLp0CLM hs u) +
      (sign : ℂ) • 𝓕 ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (toLp0CLM hs u)))) :
    TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution
      (Complex.ofRealCLM.compLp g)) := by
  rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier]
  set u₀ := toLp0CLM hs u
  have hF1 : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      (𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume :=
    (Lp.memLp (𝓕 u.toLp)).ae_eq (fourier_toLp_ae_toLp0CLM hs u)
  have hae : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ) =ᵐ[volume]
      fun ξ : E ↦ c • ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) ξ + (sign : ℂ) •
        ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
          conj ((𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) (-ξ)))) := by
    filter_upwards [hfour ▸ Lp.coeFn_smul c
        (𝓕 u₀ + (sign : ℂ) • 𝓕 ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp u₀)),
      Lp.coeFn_add (𝓕 u₀) ((sign : ℂ) • 𝓕 ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp u₀)),
      Lp.coeFn_smul (sign : ℂ) (𝓕 ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp u₀)),
      ae_fourier_conjLp u₀] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4]
    simp only [smul_eq_mul]; ring
  exact ((hF1.add ((memLp_jb_smul_fourier_conj hs u).const_smul (sign : ℂ))).const_smul c).ae_eq
    hae.symm

/-- Real part of `u ∈ H^{s}(E)` (`0 ≤ s`) lies in `PaperLib.RealFracSobolev E s`. -/
theorem realPart_memSobolev {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution
      (Complex.ofRealCLM.compLp (Complex.reCLM.compLp (toLp0CLM hs u)))) :=
  memSobolev_real_lincomb hs u _ (2⁻¹ : ℂ) 1 (by
    rw [fourier_ofReal_re_compLp, Complex.ofReal_one, one_smul])

/-- Imaginary part of `u ∈ H^{s}(E)` (`0 ≤ s`) lies in `PaperLib.RealFracSobolev E s`. -/
theorem imagPart_memSobolev {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution
      (Complex.ofRealCLM.compLp (Complex.imCLM.compLp (toLp0CLM hs u)))) :=
  memSobolev_real_lincomb hs u _ (-(2⁻¹ : ℂ) * Complex.I) (-1) (by
    rw [fourier_ofReal_im_compLp, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
      sub_eq_add_neg])

private def realPartFrac {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) : PaperLib.RealFracSobolev E s :=
  ⟨Complex.reCLM.compLp (toLp0CLM hs u), realPart_memSobolev hs u⟩

private def imagPartFrac {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) : PaperLib.RealFracSobolev E s :=
  ⟨Complex.imCLM.compLp (toLp0CLM hs u), imagPart_memSobolev hs u⟩

private theorem realPartFrac_toLp {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    (realPartFrac hs u).toLp = Complex.reCLM.compLp (toLp0CLM hs u) := rfl

private theorem imagPartFrac_toLp {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    (imagPartFrac hs u).toLp = Complex.imCLM.compLp (toLp0CLM hs u) := rfl

private theorem integrable_two_pi_norm_rpow_mul_realFrac_fourier_sq {s : ℝ} (hs : 0 ≤ s)
    (w : PaperLib.RealFracSobolev E s) :
    Integrable (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖w.fourierLp ξ‖ ^ 2) volume := by
  refine ((w.memLp_weightedFourier hs).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top).congr (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_rpow_smul_sq (by positivity)]

private theorem integrable_two_pi_norm_rpow_mul_fourier_sq {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    Integrable (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
      ‖(𝓕 (toLp0CLM hs u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume := by
  refine ((memLp_two_pi_norm_rpow_smul_fourier hs u).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top).congr (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_rpow_smul_sq (by positivity)]

private theorem realPart_add_imagPart_fracSeminormSq {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    (realPartFrac hs u).fracSeminormSq + (imagPartFrac hs u).fracSeminormSq =
      complexFracSeminormSq hs u := by
  set u₀ := toLp0CLM hs u
  have hint_pos := integrable_two_pi_norm_rpow_mul_fourier_sq hs u
  have hint_neg : Integrable (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
      ‖(𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) (-ξ)‖ ^ 2) volume := by
    simpa only [norm_neg] using hint_pos.comp_neg
  have hf1 : (realPartFrac hs u).fourierLp =
      (2⁻¹ : ℂ) • (𝓕 u₀ + 𝓕 ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp u₀)) := by
    rw [PaperLib.RealFracSobolev.fourierLp_def]; exact fourier_ofReal_re_compLp u₀
  have hf2 : (imagPartFrac hs u).fourierLp =
      (-(2⁻¹ : ℂ) * Complex.I) • (𝓕 u₀ - 𝓕 ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp u₀)) := by
    rw [PaperLib.RealFracSobolev.fourierLp_def]; exact fourier_ofReal_im_compLp u₀
  have hae_sum : (fun ξ : E ↦
      (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(realPartFrac hs u).fourierLp ξ‖ ^ 2 +
      (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(imagPartFrac hs u).fourierLp ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : E ↦ (2⁻¹ : ℝ) * ((2 * Real.pi * ‖ξ‖) ^ (2 * s) *
        ‖(𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 +
        (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
          ‖(𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) (-ξ)‖ ^ 2) := by
    filter_upwards [hf1 ▸ Lp.coeFn_smul (2⁻¹ : ℂ) _, Lp.coeFn_add (𝓕 u₀) _,
      hf2 ▸ Lp.coeFn_smul (-(2⁻¹ : ℂ) * Complex.I) _, Lp.coeFn_sub (𝓕 u₀) _,
      ae_fourier_conjLp u₀] with ξ h1 h2 h3 h4 hconj
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Pi.sub_apply, hconj]
    set a : ℂ := (𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) ξ
    set b : ℂ := conj ((𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) (-ξ))
    have hnorm_half : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
    have hnorm_i : ‖(-(2⁻¹ : ℂ) * Complex.I)‖ = 2⁻¹ := by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one]; norm_num
    have hpar := parallelogram_law_with_norm ℂ a b
    rw [Complex.norm_conj] at hpar
    have hq : (2⁻¹ : ℝ) ^ 2 = 4⁻¹ := by norm_num
    calc (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(2⁻¹ : ℂ) • (a + b)‖ ^ 2 +
          (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(-(2⁻¹ : ℂ) * Complex.I) • (a - b)‖ ^ 2
        = (2 * Real.pi * ‖ξ‖) ^ (2 * s) * 4⁻¹ * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) := by
            rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, hnorm_half, hnorm_i, mul_pow,
              mul_pow, hq]; ring
      _ = (2 * Real.pi * ‖ξ‖) ^ (2 * s) * 4⁻¹ *
            (2 * (‖a‖ ^ 2 + ‖(𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) (-ξ)‖ ^ 2)) := by rw [hpar]
      _ = _ := by ring
  have hneg_eq : (∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
      ‖(𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) (-ξ)‖ ^ 2) =
      ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
        ‖(𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    simpa only [norm_neg] using integral_neg_eq_self (μ := (volume : Measure E))
      (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
        ‖(𝓕 u₀ : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2)
  rw [(realPartFrac hs u).fracSeminormSq_eq_integral hs,
    (imagPartFrac hs u).fracSeminormSq_eq_integral hs,
    ← integral_add (integrable_two_pi_norm_rpow_mul_realFrac_fourier_sq hs (realPartFrac hs u))
      (integrable_two_pi_norm_rpow_mul_realFrac_fourier_sq hs (imagPartFrac hs u)),
    integral_congr_ae hae_sum, integral_const_mul, integral_add hint_pos hint_neg, hneg_eq,
    complexFracSeminormSq_eq_integral_fourier hs u]
  ring

private theorem gagliardo_sq_split_ae {s : ℝ} (hs₀ : 0 < s) (u : H^{s}(E)) :
    (fun p : E × E ↦
      ((realPartFrac hs₀.le u).toLp p.1 - (realPartFrac hs₀.le u).toLp p.2) ^ 2 /
        ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) +
      ((imagPartFrac hs₀.le u).toLp p.1 - (imagPartFrac hs₀.le u).toLp p.2) ^ 2 /
        ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =ᵐ[
      (volume : Measure E).prod volume]
      fun p : E × E ↦
        ‖(toLp0CLM hs₀.le u : E → ℂ) p.1 - (toLp0CLM hs₀.le u : E → ℂ) p.2‖ ^ 2 /
          ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  have hae_re := Complex.reCLM.coeFn_compLp (toLp0CLM hs₀.le u)
  have hae_im := Complex.imCLM.coeFn_compLp (toLp0CLM hs₀.le u)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_re,
    Measure.quasiMeasurePreserving_snd.ae hae_re,
    Measure.quasiMeasurePreserving_fst.ae hae_im,
    Measure.quasiMeasurePreserving_snd.ae hae_im] with p hr1 hr2 hi1 hi2
  dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hr1 hr2 hi1 hi2
  rw [realPartFrac_toLp, imagPartFrac_toLp, hr1, hr2, hi1, hi2, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, ← add_div]
  simp only [Complex.sub_re, Complex.sub_im]; ring_nf

/-- For `[Nontrivial E]`, `0 < s < 1`, and `u : H^{s}(E)`, the complex Gagliardo quadratic
energy integrand `‖u₀ x - u₀ y‖² / ‖x - y‖^{dim E + 2s}` is integrable on `E × E`. -/
theorem integrable_complexGagliardo_sq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : H^{s}(E)) :
    Integrable (fun p : E × E ↦
      ‖(toLp0CLM hs₀.le u : E → ℂ) p.1 - (toLp0CLM hs₀.le u : E → ℂ) p.2‖ ^ 2 /
        ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) ((volume : Measure E).prod volume) :=
  ((PaperLib.FractionalSobolev.integrable_gagliardo_sq hs₀ hs₁ (realPartFrac hs₀.le u)).add
    (PaperLib.FractionalSobolev.integrable_gagliardo_sq hs₀ hs₁ (imagPartFrac hs₀.le u))).congr
    (gagliardo_sq_split_ae hs₀ u)

/-- For `[Nontrivial E]`, `0 < s < 1`, and `u v : H^{s}(E)`, the sesquilinear complex Gagliardo
integrand `conj (u₀ x - u₀ y) * (v₀ x - v₀ y) / ‖x - y‖^{dim E + 2s}` is integrable on `E × E`.
-/
theorem integrable_complexGagliardo_sesq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u v : H^{s}(E)) :
    Integrable (fun p : E × E ↦
      conj ((toLp0CLM hs₀.le u : E → ℂ) p.1 - (toLp0CLM hs₀.le u : E → ℂ) p.2) *
        ((toLp0CLM hs₀.le v : E → ℂ) p.1 - (toLp0CLM hs₀.le v : E → ℂ) p.2) /
        ((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ))
      ((volume : Measure E).prod volume) := by
  set u₀ := toLp0CLM hs₀.le u; set v₀ := toLp0CLM hs₀.le v
  have hmeas_num : AEStronglyMeasurable (fun p : E × E ↦
      conj (u₀ p.1 - u₀ p.2) * (v₀ p.1 - v₀ p.2)) ((volume : Measure E).prod volume) :=
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable u₀).comp_fst.sub (Lp.aestronglyMeasurable u₀).comp_snd)).mul
      ((Lp.aestronglyMeasurable v₀).comp_fst.sub (Lp.aestronglyMeasurable v₀).comp_snd)
  have hmeas_den : Measurable (fun p : E × E ↦
      ((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)
  have hdom := ((integrable_complexGagliardo_sq hs₀ hs₁ u).add
    (integrable_complexGagliardo_sq hs₀ hs₁ v)).const_mul (2⁻¹ : ℝ)
  refine hdom.mono' (hmeas_num.aemeasurable.div hmeas_den.aemeasurable).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  set d : ℝ := ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
  have hd_nn : 0 ≤ d := Real.rpow_nonneg (norm_nonneg _) _
  rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hd_nn]
  have hnum : ‖u₀ p.1 - u₀ p.2‖ * ‖v₀ p.1 - v₀ p.2‖ ≤
      (2⁻¹ : ℝ) * (‖u₀ p.1 - u₀ p.2‖ ^ 2 + ‖v₀ p.1 - v₀ p.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u₀ p.1 - u₀ p.2‖ - ‖v₀ p.1 - v₀ p.2‖)]
  calc ‖u₀ p.1 - u₀ p.2‖ * ‖v₀ p.1 - v₀ p.2‖ / d
      ≤ (2⁻¹ : ℝ) * (‖u₀ p.1 - u₀ p.2‖ ^ 2 + ‖v₀ p.1 - v₀ p.2‖ ^ 2) / d :=
          div_le_div_of_nonneg_right hnum hd_nn
    _ = 2⁻¹ * (‖u₀ p.1 - u₀ p.2‖ ^ 2 / d + ‖v₀ p.1 - v₀ p.2‖ ^ 2 / d) := by ring

/-- **Diagonal angular Bochner--Gagliardo identity (`cosineGagliardoConst` form)**:
for `[Nontrivial E]`, `0 < s < 1`, and `u : H^{s}(E)`, `complexFracSeminormSq hs₀.le u`
equals `(cosineGagliardoConst E s / 2) * ∫∫ ‖u₀ x - u₀ y‖² / ‖x - y‖^{dim E + 2s}`. -/
theorem complexFracSeminormSq_eq_cosineGagliardoConst_mul_integral [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : H^{s}(E)) :
    complexFracSeminormSq hs₀.le u =
      (TauCeti.RealFracSobolev.cosineGagliardoConst E s / 2) *
        ∫ p : E × E,
          ‖(toLp0CLM hs₀.le u : E → ℂ) p.1 - (toLp0CLM hs₀.le u : E → ℂ) p.2‖ ^ 2 /
            ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
          ∂((volume : Measure E).prod volume) := by
  set uRe := realPartFrac hs₀.le u; set uIm := imagPartFrac hs₀.le u
  rw [← realPart_add_imagPart_fracSeminormSq hs₀.le u,
    TauCeti.RealFracSobolev.fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ uRe,
    TauCeti.RealFracSobolev.fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ uIm,
    ← mul_add, ← integral_add (PaperLib.FractionalSobolev.integrable_gagliardo_sq hs₀ hs₁ uRe)
      (PaperLib.FractionalSobolev.integrable_gagliardo_sq hs₀ hs₁ uIm),
    integral_congr_ae (gagliardo_sq_split_ae hs₀ u)]

/-- **Diagonal angular Bochner--Gagliardo identity (`c₀ = (cosineGagliardoConst E s)⁻¹` form)**:
for `[Nontrivial E]`, `0 < s < 1`, and `u : H^{s}(E)`,
`(1 / 2) * ∫∫ ‖u₀ x - u₀ y‖² / ‖x - y‖^{dim E + 2s}` equals
`(cosineGagliardoConst E s)⁻¹ * complexFracSeminormSq hs₀.le u`. -/
theorem half_integral_norm_sq_div_eq_inv_cosineGagliardoConst [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : H^{s}(E)) :
    (1 / 2 : ℝ) *
        ∫ p : E × E,
          ‖(toLp0CLM hs₀.le u : E → ℂ) p.1 - (toLp0CLM hs₀.le u : E → ℂ) p.2‖ ^ 2 /
            ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
          ∂((volume : Measure E).prod volume) =
      (TauCeti.RealFracSobolev.cosineGagliardoConst E s)⁻¹ * complexFracSeminormSq hs₀.le u := by
  have hc_pos := TauCeti.RealFracSobolev.cosineGagliardoConst_pos (E := E) hs₀ hs₁
  rw [complexFracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ u]
  field_simp [hc_pos.ne']

private theorem complex_polar_conj_mul (a b : ℂ) :
    (4 : ℂ) * (conj a * b) =
      ((‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖Complex.I * a + b‖ ^ 2 - ‖Complex.I * a - b‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring

private theorem complexFracDirichletForm_polar {s : ℝ} (hs : 0 ≤ s) (u v : H^{s}(E)) :
    (4 : ℂ) * complexFracDirichletForm hs u v =
      (((complexFracSeminormSq hs (u + v) - complexFracSeminormSq hs (u - v) : ℝ) : ℂ)) +
        Complex.I * (((complexFracSeminormSq hs (Complex.I • u + v) -
          complexFracSeminormSq hs (Complex.I • u - v) : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sub, Complex.ofReal_sub, ← complexFracDirichletForm_self_eq hs (u + v),
    ← complexFracDirichletForm_self_eq hs (u - v),
    ← complexFracDirichletForm_self_eq hs (Complex.I • u + v),
    ← complexFracDirichletForm_self_eq hs (Complex.I • u - v)]
  simp only [map_add, map_sub, map_smul, map_smulₛₗ, add_apply, sub_apply, smul_apply,
    neg_smul, neg_apply, smul_eq_mul, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

/-- **Polarized angular Bochner--Gagliardo identity (`cosineGagliardoConst` form)**:
for `[Nontrivial E]`, `0 < s < 1`, and `u v : H^{s}(E)`, `complexFracDirichletForm hs₀.le u v`
equals `(cosineGagliardoConst E s / 2) * ∫∫ conj(u₀ x - u₀ y) * (v₀ x - v₀ y) / ‖x - y‖^{d+2s}`.
-/
theorem complexFracDirichletForm_eq_cosineGagliardoConst_mul_integral [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u v : H^{s}(E)) :
    complexFracDirichletForm hs₀.le u v =
      ((TauCeti.RealFracSobolev.cosineGagliardoConst E s / 2 : ℝ) : ℂ) *
        ∫ p : E × E,
          conj ((toLp0CLM hs₀.le u : E → ℂ) p.1 - (toLp0CLM hs₀.le u : E → ℂ) p.2) *
            ((toLp0CLM hs₀.le v : E → ℂ) p.1 - (toLp0CLM hs₀.le v : E → ℂ) p.2) /
            ((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)
          ∂((volume : Measure E).prod volume) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set μ := (volume : Measure E).prod (volume : Measure E)
  set u₀ := toLp0CLM hs₀.le u; set v₀ := toLp0CLM hs₀.le v
  let g : H^{s}(E) → E × E → ℝ := fun w p ↦
    ‖(toLp0CLM hs₀.le w : E → ℂ) p.1 - (toLp0CLM hs₀.le w : E → ℂ) p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α
  let G : H^{s}(E) → ℝ := fun w ↦ ∫ p : E × E, g w p ∂μ
  let C : ℂ := ((TauCeti.RealFracSobolev.cosineGagliardoConst E s / 2 : ℝ) : ℂ)
  have hdiag : ∀ w : H^{s}(E), ((complexFracSeminormSq hs₀.le w : ℝ) : ℂ) = C * (G w : ℂ) :=
    fun w ↦ by
      dsimp only [C, G]
      exact_mod_cast complexFracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ w
  have hint1 : Integrable (fun p : E × E ↦ ((g (u + v) p - g (u - v) p : ℝ) : ℂ)) μ :=
    ((integrable_complexGagliardo_sq hs₀ hs₁ (u + v)).sub
      (integrable_complexGagliardo_sq hs₀ hs₁ (u - v))).ofReal
  have hint2 : Integrable (fun p : E × E ↦
      Complex.I * ((g (Complex.I • u + v) p - g (Complex.I • u - v) p : ℝ) : ℂ)) μ :=
    (((integrable_complexGagliardo_sq hs₀ hs₁ (Complex.I • u + v)).sub
      (integrable_complexGagliardo_sq hs₀ hs₁ (Complex.I • u - v))).ofReal).const_mul Complex.I
  have hpolar_int : (4 : ℂ) * ∫ p : E × E,
      conj (u₀ p.1 - u₀ p.2) * (v₀ p.1 - v₀ p.2) / ((‖p.1 - p.2‖ ^ α : ℝ) : ℂ) ∂μ =
      (((G (u + v) - G (u - v) : ℝ) : ℂ)) +
        Complex.I * (((G (Complex.I • u + v) - G (Complex.I • u - v) : ℝ) : ℂ)) := by
    rw [← integral_const_mul,
      ← integral_sub (integrable_complexGagliardo_sq hs₀ hs₁ (u + v))
        (integrable_complexGagliardo_sq hs₀ hs₁ (u - v)),
      ← integral_sub (integrable_complexGagliardo_sq hs₀ hs₁ (Complex.I • u + v))
        (integrable_complexGagliardo_sq hs₀ hs₁ (Complex.I • u - v)),
      ← integral_complex_ofReal (μ := μ) (f := fun p ↦ g (u + v) p - g (u - v) p),
      ← integral_complex_ofReal (μ := μ)
        (f := fun p ↦ g (Complex.I • u + v) p - g (Complex.I • u - v) p),
      ← integral_const_mul, ← integral_add hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u₀ v₀),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add u₀ v₀),
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub u₀ v₀),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub u₀ v₀),
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul Complex.I u₀),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul Complex.I u₀),
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add (Complex.I • u₀) v₀),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add (Complex.I • u₀) v₀),
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub (Complex.I • u₀) v₀),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub (Complex.I • u₀) v₀)]
      with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    dsimp only [g]
    rw [map_add (toLp0CLM hs₀.le) u v, map_sub (toLp0CLM hs₀.le) u v,
      show toLp0CLM hs₀.le (Complex.I • u + v) = Complex.I • u₀ + v₀ by rw [map_add, map_smul],
      show toLp0CLM hs₀.le (Complex.I • u - v) = Complex.I • u₀ - v₀ by rw [map_sub, map_smul],
      h1, h2, h3, h4, h7, h8, h9, h10]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [h5, h6]; simp only [Pi.smul_apply, smul_eq_mul]
    set a : ℂ := u₀ p.1 - u₀ p.2; set b : ℂ := v₀ p.1 - v₀ p.2
    rw [show (u₀ p.1 + v₀ p.1) - (u₀ p.2 + v₀ p.2) = a + b by dsimp [a, b]; ring,
      show (u₀ p.1 - v₀ p.1) - (u₀ p.2 - v₀ p.2) = a - b by dsimp [a, b]; ring,
      show (Complex.I * u₀ p.1 + v₀ p.1) - (Complex.I * u₀ p.2 + v₀ p.2) =
        Complex.I * a + b by dsimp [a, b]; ring,
      show (Complex.I * u₀ p.1 - v₀ p.1) - (Complex.I * u₀ p.2 - v₀ p.2) =
        Complex.I * a - b by dsimp [a, b]; ring]
    have hsub1 : ((‖a + b‖ ^ 2 / ‖p.1 - p.2‖ ^ α - ‖a - b‖ ^ 2 / ‖p.1 - p.2‖ ^ α : ℝ) : ℂ) =
        ((‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 : ℝ) : ℂ) / ((‖p.1 - p.2‖ ^ α : ℝ) : ℂ) := by
      push_cast; ring
    have hsub2 : ((‖Complex.I * a + b‖ ^ 2 / ‖p.1 - p.2‖ ^ α -
          ‖Complex.I * a - b‖ ^ 2 / ‖p.1 - p.2‖ ^ α : ℝ) : ℂ) =
        ((‖Complex.I * a + b‖ ^ 2 - ‖Complex.I * a - b‖ ^ 2 : ℝ) : ℂ) /
          ((‖p.1 - p.2‖ ^ α : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub1, hsub2, mul_div_assoc', complex_polar_conj_mul a b]; ring
  have hmul4 : (4 : ℂ) * complexFracDirichletForm hs₀.le u v = (4 : ℂ) * (C *
      ∫ p : E × E, conj (u₀ p.1 - u₀ p.2) * (v₀ p.1 - v₀ p.2) /
        ((‖p.1 - p.2‖ ^ α : ℝ) : ℂ) ∂μ) := by
    rw [complexFracDirichletForm_polar hs₀.le u v, Complex.ofReal_sub, Complex.ofReal_sub,
      hdiag (u + v), hdiag (u - v), hdiag (Complex.I • u + v), hdiag (Complex.I • u - v)]
    calc C * G (u + v) - C * G (u - v) + Complex.I * (C * G (Complex.I • u + v) -
          C * G (Complex.I • u - v))
        = C * (((G (u + v) - G (u - v) : ℝ) : ℂ) +
            Complex.I * ((G (Complex.I • u + v) - G (Complex.I • u - v) : ℝ) : ℂ)) := by
            rw [Complex.ofReal_sub, Complex.ofReal_sub]; ring
      _ = C * ((4 : ℂ) * ∫ p : E × E, conj (u₀ p.1 - u₀ p.2) * (v₀ p.1 - v₀ p.2) /
            ((‖p.1 - p.2‖ ^ α : ℝ) : ℂ) ∂μ) := by rw [← hpolar_int]
      _ = _ := by ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hmul4

/-- **Polarized angular Bochner--Gagliardo identity (`c₀ = (cosineGagliardoConst E s)⁻¹` form)**:
for `[Nontrivial E]`, `0 < s < 1`, and `u v : H^{s}(E)`,
`(1 / 2) * ∫∫ conj(u₀ x - u₀ y) * (v₀ x - v₀ y) / ‖x - y‖^{dim E + 2s}` equals
`(cosineGagliardoConst E s)⁻¹ * complexFracDirichletForm hs₀.le u v`. -/
theorem half_integral_conj_mul_div_eq_inv_cosineGagliardoConst [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u v : H^{s}(E)) :
    (1 / 2 : ℂ) *
        ∫ p : E × E,
          conj ((toLp0CLM hs₀.le u : E → ℂ) p.1 - (toLp0CLM hs₀.le u : E → ℂ) p.2) *
            ((toLp0CLM hs₀.le v : E → ℂ) p.1 - (toLp0CLM hs₀.le v : E → ℂ) p.2) /
            ((‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)
          ∂((volume : Measure E).prod volume) =
      ((TauCeti.RealFracSobolev.cosineGagliardoConst E s)⁻¹ : ℂ) *
        complexFracDirichletForm hs₀.le u v := by
  have hc_pos := TauCeti.RealFracSobolev.cosineGagliardoConst_pos (E := E) hs₀ hs₁
  have hc_ne : (TauCeti.RealFracSobolev.cosineGagliardoConst E s : ℂ) ≠ 0 := by
    exact_mod_cast hc_pos.ne'
  rw [complexFracDirichletForm_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ u v]
  push_cast; field_simp [hc_ne]

end CosineGagliardoIdentity

section GaussianWitness

private theorem bochnerFourier_gaussian_half_e1 (ξ : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.bochnerFourier
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2)) ξ =
      Complex.exp (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  rw [MeasureTheory.bochnerFourier_eq_smul_fourier, hfin]
  have hfg : 𝓕 (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2)) ((2 * Real.pi)⁻¹ • ξ) =
      (Real.pi / (1 / 2 : ℂ)) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) / 2 : ℂ) *
        Complex.exp (-Real.pi ^ 2 * (‖(2 * Real.pi)⁻¹ • ξ‖ : ℂ) ^ 2 / (1 / 2 : ℂ)) := by
    simpa [← Complex.ofReal_pow] using fourier_gaussian_innerProductSpace
      (V := EuclideanSpace ℝ (Fin 1)) (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) ((2 * Real.pi)⁻¹ • ξ)
  have hpow : (Real.pi / (1 / 2 : ℂ)) ^ ((1 : ℕ) / 2 : ℂ) =
      (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (Real.pi / (1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show ((1 : ℕ) / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h2pi_pos.le]
  have hexp : Complex.exp (-Real.pi ^ 2 * (‖(2 * Real.pi)⁻¹ • ξ‖ : ℂ) ^ 2 / (1 / 2 : ℂ)) =
      Complex.exp (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
    congr 1; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le)]
    push_cast; field_simp [Real.pi_ne_zero]
  have hcancel : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add h2pi_pos, show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero]
  rw [hfg, hfin, hpow, hexp, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  norm_cast at hcancel ⊢; rw [hcancel, Complex.ofReal_one, one_mul]

private theorem bochnerPlancherelEquiv_gaussian_half_e1 :
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ
        ((SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (1 / 2 : ℂ))
          (by norm_num)).toLp 2 volume) =
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (1 / 2 : ℂ))
        (by norm_num)).toLp 2 volume := by
  let φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (1 / 2 : ℂ)) (by norm_num)
  have hmem := φ.memLp 2 volume
  rw [Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans hmem.coeFn_toLp.symm)]
  refine Lp.ext ?_
  filter_upwards [(φ.integrable (μ := volume)).coeFn_bochnerPlancherelEquiv_toLp hmem,
    hmem.coeFn_toLp] with ξ h1 h2
  rw [h1, h2]; simpa [φ, SchwartzMap.gaussian_apply] using bochnerFourier_gaussian_half_e1 ξ

private theorem integral_ball_pos_lower {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : Integrable g volume) (hnn : ∀ x, 0 ≤ g x)
    (q : EuclideanSpace ℝ (Fin 1)) {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hlow : ∀ x ∈ ball q r, m ≤ g x) : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), g x := by
  have hball : 0 < (volume (ball q r)).toReal :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨q, mem_ball_self hr⟩).ne'
      measure_ball_lt_top.ne
  calc (0 : ℝ) < (volume (ball q r)).toReal * m := mul_pos hball hm
    _ = ∫ _ in ball q r, m := by simp [Measure.real]
    _ ≤ ∫ x in ball q r, g x := setIntegral_mono_on
        (integrableOn_const (C := m) measure_ball_lt_top.ne) hg.integrableOn
        isOpen_ball.measurableSet hlow
    _ ≤ ∫ x : EuclideanSpace ℝ (Fin 1), g x := setIntegral_le_integral hg (.of_forall hnn)

/-- Non-vacuity witness for `s ≥ 0`: on `EuclideanSpace ℝ (Fin 1)`, the Gaussian Schwartz element
has nonzero `toLp0CLM` image and strictly positive `complexFracSeminormSq`. -/
theorem exists_nonzero_complexFracSeminormSq_euclideanOne {s : ℝ} (hs : 0 ≤ s) :
    ∃ u : H^{s}(EuclideanSpace ℝ (Fin 1)),
      toLp0CLM hs u ≠ 0 ∧ 0 < complexFracSeminormSq hs u := by
  let φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (1 / 2 : ℂ)) (by norm_num)
  let u : H^{s}(EuclideanSpace ℝ (Fin 1)) := SchwartzMap.toBesselPotentialSpaceCLM s 2 φ
  have hhat : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (toLp0CLM hs u) =
      φ.toLp 2 volume := by
    rw [toLp0CLM_toBesselPotentialSpaceCLM hs φ]; exact bochnerPlancherelEquiv_gaussian_half_e1
  have hnorm_φ : ∀ x : EuclideanSpace ℝ (Fin 1), ‖φ x‖ ^ 2 = Real.exp (-(‖x‖ ^ 2)) := fun x ↦ by
    dsimp only [φ]; rw [SchwartzMap.gaussian_apply, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1; simp [← Complex.ofReal_pow]
  have hpos_semi : 0 < complexFracSeminormSq hs u := by
    rw [complexFracSeminormSq_eq_integral]
    have hint' : Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        ‖ξ‖ ^ (2 * s) * ‖φ ξ‖ ^ 2) volume :=
      (integrable_norm_rpow_mul_bochnerPlancherelEquiv hs u).congr
        ((hhat ▸ φ.coeFn_toLp 2 volume).mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    have heq_int : (∫ ξ : EuclideanSpace ℝ (Fin 1), ‖ξ‖ ^ (2 * s) *
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ
          (toLp0CLM hs u) : EuclideanSpace ℝ (Fin 1) → ℂ) ξ‖ ^ 2) =
        ∫ ξ : EuclideanSpace ℝ (Fin 1), ‖ξ‖ ^ (2 * s) * ‖φ ξ‖ ^ 2 :=
      integral_congr_ae ((hhat ▸ φ.coeFn_toLp 2 volume).mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [heq_int]
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    refine integral_ball_pos_lower hint' (fun _ ↦ by positivity) e (r := 1 / 2)
      (m := (1 / 2 : ℝ) ^ (2 * s) * Real.exp (-((3 / 2 : ℝ) ^ 2))) (by norm_num)
      (by positivity) fun ξ hξ ↦ ?_
    have hd : ‖ξ - e‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hξ
    have hlow_norm : 1 / 2 ≤ ‖ξ‖ := by
      linarith [(congrArg norm (show e = ξ - (ξ - e) by abel)).trans_le (norm_sub_le _ _), he]
    have hup_norm : ‖ξ‖ ≤ 3 / 2 := by linarith [norm_le_norm_sub_add ξ e, he]
    refine mul_le_mul (Real.rpow_le_rpow (by norm_num) hlow_norm (mul_nonneg zero_le_two hs)) ?_
      (by positivity) (by positivity)
    rw [hnorm_φ]
    exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (norm_nonneg ξ) hup_norm 2))
  have hne : toLp0CLM hs u ≠ 0 := fun h0 ↦ by
    have hhat0 : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 1)) ℂ (toLp0CLM hs u) = 0 := by
      rw [h0, map_zero]
    have hzero : complexFracSeminormSq hs u = 0 := by
      rw [complexFracSeminormSq_eq_integral]
      exact integral_eq_zero_of_ae ((hhat0 ▸ Lp.coeFn_zero ℂ 2 volume).mono fun _ h ↦ by simp [h])
    linarith
  exact ⟨u, hne, hpos_semi⟩

/-- Complex non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` for `0 < s < 1`:
produces `u, v : H^{s}(EuclideanSpace ℝ (Fin 1))` with `toLp0CLM hs₀.le u ≠ 0`,
`0 < complexFracSeminormSq hs₀.le u`, strictly positive imaginary part
`0 < (complexFracDirichletForm hs₀.le u v).im`, and explicit satisfaction of the polarized
angular Bochner--Gagliardo identity. -/
theorem exists_complex_gaussian_cosineGagliardo_witness {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ u v : H^{s}(EuclideanSpace ℝ (Fin 1)),
      toLp0CLM hs₀.le u ≠ 0 ∧ 0 < complexFracSeminormSq hs₀.le u ∧
      0 < (complexFracDirichletForm hs₀.le u v).im ∧
      (1 / 2 : ℂ) * ∫ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          conj ((toLp0CLM hs₀.le u : EuclideanSpace ℝ (Fin 1) → ℂ) p.1 -
              (toLp0CLM hs₀.le u : EuclideanSpace ℝ (Fin 1) → ℂ) p.2) *
            ((toLp0CLM hs₀.le v : EuclideanSpace ℝ (Fin 1) → ℂ) p.1 -
              (toLp0CLM hs₀.le v : EuclideanSpace ℝ (Fin 1) → ℂ) p.2) /
            ((‖p.1 - p.2‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) + 2 * s) : ℝ) : ℂ)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 1))).prod volume) =
        ((TauCeti.RealFracSobolev.cosineGagliardoConst (EuclideanSpace ℝ (Fin 1)) s)⁻¹ : ℂ) *
          complexFracDirichletForm hs₀.le u v := by
  obtain ⟨u, hu_ne, hu_pos⟩ := exists_nonzero_complexFracSeminormSq_euclideanOne hs₀.le
  refine ⟨u, Complex.I • u, hu_ne, hu_pos, ?_,
    half_integral_conj_mul_div_eq_inv_cosineGagliardoConst hs₀ hs₁ u (Complex.I • u)⟩
  rw [map_smul, complexFracDirichletForm_self_eq]; simp [hu_pos]

end GaussianWitness

end BesselPotentialSpace
