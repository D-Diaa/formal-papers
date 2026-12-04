module

public import PaperLib.Analysis.PDE.DispersiveDivergence.PointwiseConvergence
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Physical-to-Frequency Bessel-Potential Equivalence and Pointwise Dispersive Divergence Sets

Continuous linear equivalence between Mathlib's distributional physical-space Bessel-potential
Sobolev space `H^{s}(EuclideanSpace ℝ (Fin n))` and the frequency-side weighted Sobolev Hilbert
space `PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`, together with physical-space
Gaussian-regularized dispersive propagators, canonical pointwise limits, divergence sets, maximal
Hausdorff dimensions, Schwartz Fourier-inversion benchmarks, and unconditional
ambient/supercritical/Bourgain bounds under standard Lean axioms.

## Main declarations

* `PaperLib.DispersiveDivergence.physFourierCLE`: continuous $\mathbb{C}$-linear equivalence
  `H^{s}(EuclideanSpace ℝ (Fin n)) ≃L[ℂ] PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`.
* `PaperLib.DispersiveDivergence.smoothDispersiveOp`,
  `PaperLib.DispersiveDivergence.HasDispersiveCanonicalSol`,
  `PaperLib.DispersiveDivergence.dispersiveCanonicalSol`,
  `PaperLib.DispersiveDivergence.dispersiveTimeDomain`,
  `PaperLib.DispersiveDivergence.dispersiveDivergenceSet`,
  `PaperLib.DispersiveDivergence.dispersiveDivergenceDim`.
* `PaperLib.DispersiveDivergence.dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim`: exact
  equality between physical-space and frequency-side maximal divergence-set Hausdorff dimensions.
* `PaperLib.DispersiveDivergence.physFourierCLE_toBesselPotentialSpaceCLM_ae`: on Schwartz
  functions, `physFourierCLE` agrees Lebesgue-almost everywhere with the physics Fourier integral
  $\xi \mapsto \int_{\mathbb{R}^n} e^{-i \langle y, \xi \rangle} \varphi(y)\, dy$.
* `PaperLib.DispersiveDivergence.dispersiveCanonicalSol_toBesselPotentialSpaceCLM_zero` and
  `PaperLib.DispersiveDivergence.dispersiveDivergenceSet_toBesselPotentialSpaceCLM`: exact $t = 0$
  reconstruction $U_{\psi, \iota_s \varphi}(x, 0) = \varphi(x)$ and empty divergence set on
  Schwartz test functions.
* `PaperLib.DispersiveDivergence.dispersiveDivergenceDim_le_finrank`,
  `PaperLib.DispersiveDivergence.dispersiveDivergenceSet_zero`,
  `PaperLib.DispersiveDivergence.dispersiveDivergenceDim_eq_zero_of_lt`, and
`PaperLib.DispersiveDivergence.dispersiveDivergenceDim_le_schrodingerCarlesonUpper_bourgainEndpoint`
  (ambient, zero-datum, supercritical, and Bourgain-endpoint bounds).

## References

* L. Carleson, *Some analytic problems related to statistical mechanics*, Lecture Notes in Math.
  **779**, Springer, 1980, pp. 5–45, DOI `10.1007/bfb0087666`.
* P. Sjölin, *Regularity of solutions to the Schrödinger equation*, Duke Math. J. **55** (1987),
  no. 3, 699–715, DOI `10.1215/s0012-7094-87-05535-9`.
* L. Vega, *Schrödinger equations: pointwise convergence to the initial data*, Proc. Amer. Math.
  Soc. **102** (1988), no. 4, 874–878, DOI `10.1090/s0002-9939-1988-0934859-0`.
* J. A. Barceló, J. Bennett, A. Carbery, and K. M. Rogers, *On the dimension of divergence sets
  of dispersive equations*, Math. Ann. **349** (2011), no. 3, 599–622,
  DOI `10.1007/s00208-010-0529-z`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace
open scoped SchwartzMap BesselPotentialSpace

namespace PaperLib.DispersiveDivergence

open BesselPotentialSpace

/-! ### Section 1: Weight Equivalence and Frequency-Space Helpers -/

private lemma two_pi_gt_one : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma continuous_sobolevWeightReal (n : ℕ) (s : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ s) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
    Or.inl (show (1 : ℝ) + ‖ξ‖ ^ 2 ≠ 0 by positivity)

private lemma sobolevDensityReal_pos (n : ℕ) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 < (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n :=
  div_pos (Real.rpow_pos_of_pos (by positivity) s) (pow_pos two_pi_pos n)

private lemma measurable_dispersiveSobolevDensity (n : ℕ) (s : ℝ) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n) :=
  ((continuous_sobolevWeightReal n s).measurable.div_const _).ennreal_ofReal

private lemma dispersiveSobolevWeightMeasure_ae_eq_iff {n : ℕ} {s : ℝ} {α : Type*}
    {f g : EuclideanSpace ℝ (Fin n) → α} :
    f =ᵐ[dispersiveSobolevWeightMeasure n s] g ↔ f =ᵐ[volume] g := by
  simp only [Filter.EventuallyEq, dispersiveSobolevWeightMeasure_def,
    ae_withDensity_iff (measurable_dispersiveSobolevDensity n s)]
  exact ⟨fun h ↦ h.mono fun ξ hξ ↦ hξ (ENNReal.ofReal_pos.mpr (sobolevDensityReal_pos n s ξ)).ne',
    fun h ↦ h.mono fun _ hξ _ ↦ hξ⟩

private lemma memLp_dispersiveSobolevWeightMeasure_iff {n : ℕ} {s : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} :
    MemLp f 2 (dispersiveSobolevWeightMeasure n s) ↔
      AEStronglyMeasurable f volume ∧
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖f ξ‖ ^ 2) volume := by
  have hae : ∀ {h : EuclideanSpace ℝ (Fin n) → ℂ},
      AEStronglyMeasurable h (dispersiveSobolevWeightMeasure n s) ↔
        AEStronglyMeasurable h volume := fun {h} ↦
    ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, dispersiveSobolevWeightMeasure_ae_eq_iff.mp hfg⟩,
     fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, dispersiveSobolevWeightMeasure_ae_eq_iff.mpr hfg⟩⟩
  constructor
  · intro hf
    have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    rw [dispersiveSobolevWeightMeasure_def, integrable_withDensity_iff
      (measurable_dispersiveSobolevDensity n s) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
    refine ⟨hae.mp hf.aestronglyMeasurable, hsq.congr (ae_of_all _ fun ξ ↦ ?_)⟩
    dsimp only; rw [ENNReal.toReal_ofReal (sobolevDensityReal_pos n s ξ).le, mul_comm]
  · rintro ⟨hmeas, hint⟩
    refine (memLp_two_iff_integrable_sq_norm (hae.mpr hmeas)).mpr ?_
    rw [dispersiveSobolevWeightMeasure_def, integrable_withDensity_iff
      (measurable_dispersiveSobolevDensity n s) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (sobolevDensityReal_pos n s ξ).le, mul_comm]

private lemma norm_l2_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

private lemma norm_dispersiveSobolevSpace_sq {n : ℕ} {s : ℝ}
    (f : DispersiveSobolevSpace n s) :
    ‖f‖ ^ 2 = ∫ ξ : EuclideanSpace ℝ (Fin n),
      (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖f ξ‖ ^ 2 := by
  rw [norm_l2_sq_eq_integral f]
  let g : EuclideanSpace ℝ (Fin n) → ℂ := f
  change ∫ x, ‖g x‖ ^ 2 ∂(dispersiveSobolevWeightMeasure n s) =
    ∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖g ξ‖ ^ 2
  rw [dispersiveSobolevWeightMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_dispersiveSobolevDensity n s) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (sobolevDensityReal_pos n s ξ).le]

/-- Two-sided equivalence between the physics-scaled Japanese bracket squared
$1 + \|(2\pi)^{-1}\xi\|^2$ and $1 + \|\xi\|^2$. -/
theorem scaled_sobolev_weight_bounds {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    (2 * Real.pi) ^ (-2 : ℝ) * (1 + ‖ξ‖ ^ 2) ≤ 1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 ∧
      1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
  have hpi : 1 ≤ 2 * Real.pi := two_pi_gt_one.le
  have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hinv_pos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr two_pi_pos
  have hnorm : ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 = ((2 * Real.pi)⁻¹) ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hinv_pos.le, mul_pow]
  have hrpow : (2 * Real.pi) ^ (-2 : ℝ) = ((2 * Real.pi)⁻¹) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pi_pos.le,
      Real.rpow_natCast, inv_pow]
  have hsq_le : ((2 * Real.pi)⁻¹) ^ 2 ≤ 1 := by nlinarith
  rw [hnorm, hrpow]
  exact ⟨by nlinarith [sq_nonneg ‖ξ‖], by nlinarith [sq_nonneg ‖ξ‖]⟩

/-- Uniform Sobolev weight-equivalence constant $\max(1, (2\pi)^{2|s|})$. -/
@[expose]
def weightBoundConst (s : ℝ) : ℝ :=
  max 1 ((2 * Real.pi) ^ (2 * |s|))

private lemma weightBoundConst_pos (s : ℝ) : 0 < weightBoundConst s :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma weight_ratio_fwd_le {n : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖ξ‖ ^ 2) ^ s * ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2)) ^ 2 ≤
      weightBoundConst s := by
  have hb := scaled_sobolev_weight_bounds ξ
  have h1 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have h2 : 0 < 1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by positivity
  have hsq : ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2)) ^ 2 =
      (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2.le]; congr 1; push_cast; ring
  rw [hsq]
  rcases le_or_gt 0 s with hs | hs
  · have hle : (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s) ≤
        ((2 * Real.pi) ^ (-2 : ℝ) * (1 + ‖ξ‖ ^ 2)) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb.1 (neg_nonpos.mpr hs)
    calc (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s)
        ≤ (1 + ‖ξ‖ ^ 2) ^ s * ((2 * Real.pi) ^ (-2 : ℝ) * (1 + ‖ξ‖ ^ 2)) ^ (-s) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg h1.le s)
      _ = (2 * Real.pi) ^ (2 * s) := by
          rw [Real.mul_rpow (by positivity) h1.le, ← Real.rpow_mul two_pi_pos.le,
            show (-2 : ℝ) * -s = 2 * s by ring, mul_left_comm, ← Real.rpow_add h1,
            add_neg_cancel, Real.rpow_zero, mul_one]
      _ = (2 * Real.pi) ^ (2 * |s|) := by rw [abs_of_nonneg hs]
      _ ≤ weightBoundConst s := le_max_right _ _
  · have hle : (1 + ‖ξ‖ ^ 2) ^ s ≤ (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s :=
      Real.rpow_le_rpow_of_nonpos h2 hb.2 hs.le
    calc (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s)
        ≤ (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg h2.le _)
      _ = 1 := by rw [← Real.rpow_add h2, add_neg_cancel, Real.rpow_zero]
      _ ≤ weightBoundConst s := le_max_left _ _

private lemma weight_ratio_inv_le {n : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (s / 2)) ^ 2 ≤
      weightBoundConst s * (1 + ‖ξ‖ ^ 2) ^ s := by
  have hb := scaled_sobolev_weight_bounds ξ
  have h1 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have h2 : 0 < 1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 := by positivity
  have hsq : ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (s / 2)) ^ 2 =
      (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2.le]; congr 1; push_cast; ring
  rw [hsq]
  rcases le_or_gt 0 s with hs | hs
  · calc (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s
        ≤ (1 + ‖ξ‖ ^ 2) ^ s := Real.rpow_le_rpow h2.le hb.2 hs
      _ = 1 * (1 + ‖ξ‖ ^ 2) ^ s := (one_mul _).symm
      _ ≤ weightBoundConst s * (1 + ‖ξ‖ ^ 2) ^ s :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1.le s)
  · calc (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s
        ≤ ((2 * Real.pi) ^ (-2 : ℝ) * (1 + ‖ξ‖ ^ 2)) ^ s :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hb.1 hs.le
      _ = (2 * Real.pi) ^ (-2 * s) * (1 + ‖ξ‖ ^ 2) ^ s := by
          rw [Real.mul_rpow (by positivity) h1.le, ← Real.rpow_mul two_pi_pos.le]
      _ = (2 * Real.pi) ^ (2 * |s|) * (1 + ‖ξ‖ ^ 2) ^ s := by
          rw [abs_of_neg hs]; congr 2; ring
      _ ≤ weightBoundConst s * (1 + ‖ξ‖ ^ 2) ^ s :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1.le s)

/-! ### Section 2: Continuous Linear Equivalence `physFourierCLE` -/

private lemma quasiMeasurePreserving_smul_euc {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume hc

/-- Pointwise representative of the forward physics-normalized Sobolev Fourier transform on
`v ∈ L²(ℝⁿ; ℂ)`. -/
@[expose]
def physFourierFwdRaw {n : ℕ} (s : ℝ)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
    (𝓕 v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ((2 * Real.pi)⁻¹ • ξ)

/-- `L²` membership and squared-norm estimate for `physFourierFwdRaw`. -/
lemma memLp_physFourierFwdRaw {n : ℕ} (s : ℝ)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (physFourierFwdRaw s v) 2 (dispersiveSobolevWeightMeasure n s) ∧
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖physFourierFwdRaw s v ξ‖ ^ 2 ≤
          weightBoundConst s * ‖v‖ ^ 2 := by
  let fv : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := 𝓕 v
  have hfv_meas : AEStronglyMeasurable (fv : EuclideanSpace ℝ (Fin n) → ℂ) volume :=
    Lp.aestronglyMeasurable fv
  have hcomp_meas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ fv ((2 * Real.pi)⁻¹ • ξ)) volume :=
    hfv_meas.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_smul_euc (inv_ne_zero two_pi_pos.ne'))
  have hw_meas : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp <|
      (continuous_const.add ((continuous_const_smul (2 * Real.pi)⁻¹).norm.pow 2)).rpow_const
        fun ξ ↦ Or.inl (show (1 : ℝ) + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 ≠ 0 by positivity)
  have hraw_meas : AEStronglyMeasurable (physFourierFwdRaw s v) volume :=
    hw_meas.aestronglyMeasurable.mul hcomp_meas
  have hfv_comp_sq : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((2 * Real.pi) ^ n)⁻¹ * ‖fv ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2)
      volume := by
    have hlt : eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦ fv ((2 * Real.pi)⁻¹ • ξ)) 2 volume <
        ⊤ := by
      rw [Measure.eLpNorm_comp_inv_smul volume _ two_pi_pos.ne' 2]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp fv).eLpNorm_lt_top
    have hmem : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ fv ((2 * Real.pi)⁻¹ • ξ)) 2 volume :=
      memLp_iff.mpr hlt
    exact ((memLp_two_iff_integrable_sq_norm hcomp_meas).mp hmem).const_mul _
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖physFourierFwdRaw s v ξ‖ ^ 2 ≤
        weightBoundConst s * (((2 * Real.pi) ^ n)⁻¹ * ‖fv ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) := fun ξ ↦ by
    change (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n *
        ‖(((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * fv ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 ≤ _
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hring : (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n *
          ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) * ‖fv ((2 * Real.pi)⁻¹ • ξ)‖) ^ 2 =
        ((1 + ‖ξ‖ ^ 2) ^ s * ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2)) ^ 2) *
          (((2 * Real.pi) ^ n)⁻¹ * ‖fv ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) := by
      rw [div_eq_mul_inv]; ring
    rw [hring]
    exact mul_le_mul_of_nonneg_right (weight_ratio_fwd_le s ξ) (by positivity)
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖physFourierFwdRaw s v ξ‖ ^ 2) volume := by
    refine (hfv_comp_sq.const_mul (weightBoundConst s)).mono'
      (((continuous_sobolevWeightReal n s).div_const _).aestronglyMeasurable.mul
        (hraw_meas.norm.pow 2)) (ae_of_all _ fun ξ ↦ ?_)
    have hnn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖physFourierFwdRaw s v ξ‖ ^ 2 :=
      mul_nonneg (sobolevDensityReal_pos n s ξ).le (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact hpt ξ
  refine ⟨memLp_dispersiveSobolevWeightMeasure_iff.mpr ⟨hraw_meas, hint⟩, ?_⟩
  refine (integral_mono hint (hfv_comp_sq.const_mul _) hpt).trans_eq ?_
  rw [integral_const_mul, integral_const_mul]
  have hcov := Measure.integral_comp_inv_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun η : EuclideanSpace ℝ (Fin n) ↦ ‖fv η‖ ^ 2) (R := 2 * Real.pi)
  rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos two_pi_pos n)] at hcov
  rw [hcov, smul_eq_mul, ← mul_assoc ((2 * Real.pi) ^ n)⁻¹,
    inv_mul_cancel₀ (pow_pos two_pi_pos n).ne', one_mul, ← norm_l2_sq_eq_integral fv,
    Lp.norm_fourier_eq]

/-- Pointwise representative of the inverse physics-normalized Sobolev Fourier transform on
`f ∈ PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`. -/
@[expose]
def physFourierInvRaw {n : ℕ} (s : ℝ) (f : DispersiveSobolevSpace n s)
    (η : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * f ((2 * Real.pi) • η)

/-- `L²` membership and squared-norm estimate for `physFourierInvRaw`. -/
lemma memLp_physFourierInvRaw {n : ℕ} (s : ℝ) (f : DispersiveSobolevSpace n s) :
    MemLp (physFourierInvRaw s f) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
      ∫ η : EuclideanSpace ℝ (Fin n), ‖physFourierInvRaw s f η‖ ^ 2 ≤
        weightBoundConst s * ‖f‖ ^ 2 := by
  have hf_meas : AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume :=
    (memLp_dispersiveSobolevWeightMeasure_iff.mp (Lp.memLp f)).1
  have hf_sq : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖f ξ‖ ^ 2) volume :=
    (memLp_dispersiveSobolevWeightMeasure_iff.mp (Lp.memLp f)).2
  have hcomp_meas : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin n) ↦ f ((2 * Real.pi) • η)) volume :=
    hf_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_euc two_pi_pos.ne')
  have hw_cont : Continuous (fun η : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_sobolevWeightReal n (s / 2))
  have hraw_meas : AEStronglyMeasurable (physFourierInvRaw s f) volume :=
    hw_cont.aestronglyMeasurable.mul hcomp_meas
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    weightBoundConst s * (1 + ‖ξ‖ ^ 2) ^ s * ‖f ξ‖ ^ 2
  have hG_int : Integrable G volume := by
    refine (hf_sq.const_mul (weightBoundConst s * (2 * Real.pi) ^ n)).congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [G]
    field_simp [(pow_pos two_pi_pos n).ne']
  have hG_comp : Integrable (fun η : EuclideanSpace ℝ (Fin n) ↦ G ((2 * Real.pi) • η)) volume := by
    have hemb : MeasurableEmbedding (fun η : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi) • η) :=
      (Homeomorph.smulOfNeZero (2 * Real.pi) two_pi_pos.ne').measurableEmbedding
    have hmap : Measure.map (fun η : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi) • η) volume =
        ENNReal.ofReal (|(2 * Real.pi) ^ n|⁻¹) • volume := by
      simpa [finrank_euclideanSpace_fin] using
        Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          two_pi_pos.ne'
    rw [show (fun η : EuclideanSpace ℝ (Fin n) ↦ G ((2 * Real.pi) • η)) =
        G ∘ (fun η ↦ (2 * Real.pi) • η) from rfl, ← hemb.integrable_map_iff, hmap]
    exact hG_int.smul_measure ENNReal.ofReal_ne_top
  have hpt : ∀ η : EuclideanSpace ℝ (Fin n),
      ‖physFourierInvRaw s f η‖ ^ 2 ≤ G ((2 * Real.pi) • η) := fun η ↦ by
    dsimp only [physFourierInvRaw, G]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      mul_pow]
    have hη_eq : η = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • η) := by
      rw [inv_smul_smul₀ two_pi_pos.ne']
    have hw_le : ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 ≤
        weightBoundConst s * (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s := by
      conv_lhs => rw [hη_eq]
      exact weight_ratio_inv_le s ((2 * Real.pi) • η)
    exact mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
  have hint_sq : Integrable (fun η : EuclideanSpace ℝ (Fin n) ↦ ‖physFourierInvRaw s f η‖ ^ 2)
      volume :=
    hG_comp.mono' (hraw_meas.norm.pow 2)
      (ae_of_all _ fun η ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt η)
  refine ⟨(memLp_two_iff_integrable_sq_norm hraw_meas).mpr hint_sq, ?_⟩
  refine (integral_mono hint_sq hG_comp hpt).trans_eq ?_
  have hcov := Measure.integral_comp_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) G (R := 2 * Real.pi)
  rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos two_pi_pos n)] at hcov
  rw [hcov, smul_eq_mul, norm_dispersiveSobolevSpace_sq, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [G]; rw [div_eq_mul_inv]; ring

/-- Forward continuous $\mathbb{C}$-linear map from `H^{s}(EuclideanSpace ℝ (Fin n))` to
`PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`. -/
@[expose]
def physFourierFwdCLM (n : ℕ) (s : ℝ) :
    H^{s}(EuclideanSpace ℝ (Fin n)) →L[ℂ] DispersiveSobolevSpace n s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_physFourierFwdRaw s u.toLp).1.toLp (physFourierFwdRaw s u.toLp)
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        refine dispersiveSobolevWeightMeasure_ae_eq_iff.mpr ?_
        have hadd_f : (𝓕 (u₁ + u₂).toLp : Lp ℂ 2 volume) = 𝓕 u₁.toLp + 𝓕 u₂.toLp := by
          rw [toLp_add, FourierAdd.fourier_add]
        have hcoe_add : ((𝓕 (u₁ + u₂).toLp : Lp ℂ 2 volume) :
            EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
            (𝓕 u₁.toLp : Lp ℂ 2 volume) + (𝓕 u₂.toLp : Lp ℂ 2 volume) := by
          rw [hadd_f]; exact Lp.coeFn_add (𝓕 u₁.toLp) (𝓕 u₂.toLp)
        have hae_add := (quasiMeasurePreserving_smul_euc (n := n)
          (inv_ne_zero two_pi_pos.ne')).ae_eq_comp hcoe_add
        have h1 := dispersiveSobolevWeightMeasure_ae_eq_iff.mp
          ((memLp_physFourierFwdRaw s (u₁ + u₂).toLp).1.coeFn_toLp)
        have h2 := dispersiveSobolevWeightMeasure_ae_eq_iff.mp
          ((memLp_physFourierFwdRaw s u₁.toLp).1.coeFn_toLp)
        have h3 := dispersiveSobolevWeightMeasure_ae_eq_iff.mp
          ((memLp_physFourierFwdRaw s u₂.toLp).1.coeFn_toLp)
        have h4 := dispersiveSobolevWeightMeasure_ae_eq_iff.mp
          (Lp.coeFn_add
            ((memLp_physFourierFwdRaw s u₁.toLp).1.toLp (physFourierFwdRaw s u₁.toLp))
            ((memLp_physFourierFwdRaw s u₂.toLp).1.toLp (physFourierFwdRaw s u₂.toLp)))
        filter_upwards [h1, h2, h3, h4, hae_add] with ξ e1 e2 e3 e4 ea
        rw [e1, e4, Pi.add_apply, e2, e3]
        dsimp only [physFourierFwdRaw, Function.comp_apply] at ea ⊢
        rw [ea, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        refine dispersiveSobolevWeightMeasure_ae_eq_iff.mpr ?_
        have hsmul_f : (𝓕 (c • u).toLp : Lp ℂ 2 volume) = c • 𝓕 u.toLp := by
          rw [toLp_smul, FourierSMul.fourier_smul]
        have hcoe_smul : ((𝓕 (c • u).toLp : Lp ℂ 2 volume) :
            EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
            c • ((𝓕 u.toLp : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) := by
          rw [hsmul_f]; exact Lp.coeFn_smul c (𝓕 u.toLp)
        have hae_smul := (quasiMeasurePreserving_smul_euc (n := n)
          (inv_ne_zero two_pi_pos.ne')).ae_eq_comp hcoe_smul
        have h1 := dispersiveSobolevWeightMeasure_ae_eq_iff.mp
          ((memLp_physFourierFwdRaw s (c • u).toLp).1.coeFn_toLp)
        have h2 := dispersiveSobolevWeightMeasure_ae_eq_iff.mp
          ((memLp_physFourierFwdRaw s u.toLp).1.coeFn_toLp)
        have h3 := dispersiveSobolevWeightMeasure_ae_eq_iff.mp
          (Lp.coeFn_smul c ((memLp_physFourierFwdRaw s u.toLp).1.toLp (physFourierFwdRaw s u.toLp)))
        filter_upwards [h1, h2, h3, hae_smul] with ξ e1 e2 e3 es
        rw [RingHom.id_apply, e1, e3, Pi.smul_apply, e2]
        dsimp only [physFourierFwdRaw, Function.comp_apply] at es ⊢
        rw [es, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (Real.sqrt (weightBoundConst s))
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let fLp := (memLp_physFourierFwdRaw s u.toLp).1.toLp (physFourierFwdRaw s u.toLp)
      have hsq : ‖fLp‖ ^ 2 ≤ (Real.sqrt (weightBoundConst s) * ‖u‖) ^ 2 := by
        rw [norm_dispersiveSobolevSpace_sq fLp,
          mul_pow (Real.sqrt (weightBoundConst s)) ‖u‖ 2,
          Real.sq_sqrt (weightBoundConst_pos s).le, ← norm_toLp_eq]
        have hcongr : (∫ ξ : EuclideanSpace ℝ (Fin n),
            (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖fLp ξ‖ ^ 2) =
            ∫ ξ : EuclideanSpace ℝ (Fin n),
              (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖physFourierFwdRaw s u.toLp ξ‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [dispersiveSobolevWeightMeasure_ae_eq_iff.mp
            (memLp_physFourierFwdRaw s u.toLp).1.coeFn_toLp] with ξ hξ
          rw [hξ]
        rw [hcongr]
        exact (memLp_physFourierFwdRaw s u.toLp).2
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      exact hsq)

/-- Inverse continuous $\mathbb{C}$-linear map from
`PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s` to
`H^{s}(EuclideanSpace ℝ (Fin n))`. -/
@[expose]
def physFourierInvCLM (n : ℕ) (s : ℝ) :
    DispersiveSobolevSpace n s →L[ℂ] H^{s}(EuclideanSpace ℝ (Fin n)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofLp s (𝓕⁻ ((memLp_physFourierInvRaw s f).1.toLp (physFourierInvRaw s f)))
      map_add' := fun f₁ f₂ ↦ by
        apply injective_toLp _ _ _ _
        simp only [toLp_ofLp, toLp_add, ← FourierInvAdd.fourierInv_add]
        congr 1
        apply Lp.ext
        have hae_add := (quasiMeasurePreserving_smul_euc (n := n) two_pi_pos.ne').ae_eq_comp
          (dispersiveSobolevWeightMeasure_ae_eq_iff.mp (Lp.coeFn_add f₁ f₂))
        filter_upwards [(memLp_physFourierInvRaw s (f₁ + f₂)).1.coeFn_toLp,
          (memLp_physFourierInvRaw s f₁).1.coeFn_toLp,
          (memLp_physFourierInvRaw s f₂).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_physFourierInvRaw s f₁).1.toLp (physFourierInvRaw s f₁))
            ((memLp_physFourierInvRaw s f₂).1.toLp (physFourierInvRaw s f₂)),
          hae_add] with η e1 e2 e3 e4 ea
        rw [e1, e4, Pi.add_apply, e2, e3]
        dsimp only [physFourierInvRaw, Function.comp_apply] at ea ⊢
        rw [ea, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply injective_toLp _ _ _ _
        simp only [RingHom.id_apply, toLp_ofLp, toLp_smul, ← FourierInvSMul.fourierInv_smul]
        congr 1
        apply Lp.ext
        have hae_smul := (quasiMeasurePreserving_smul_euc (n := n) two_pi_pos.ne').ae_eq_comp
          (dispersiveSobolevWeightMeasure_ae_eq_iff.mp (Lp.coeFn_smul c f))
        filter_upwards [(memLp_physFourierInvRaw s (c • f)).1.coeFn_toLp,
          (memLp_physFourierInvRaw s f).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_physFourierInvRaw s f).1.toLp (physFourierInvRaw s f)),
          hae_smul] with η e1 e2 e3 es
        rw [e1, e3, Pi.smul_apply, e2]
        dsimp only [physFourierInvRaw, Function.comp_apply] at es ⊢
        rw [es, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (Real.sqrt (weightBoundConst s))
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let hLp := (memLp_physFourierInvRaw s f).1.toLp (physFourierInvRaw s f)
      have hnorm_eq : ‖ofLp s (𝓕⁻ hLp)‖ = ‖hLp‖ := by
        rw [← norm_toLp_eq, toLp_ofLp, ← Lp.norm_fourier_eq (𝓕⁻ hLp),
          FourierInvPair.fourier_fourierInv_eq]
      rw [hnorm_eq]
      have hsq : ‖hLp‖ ^ 2 ≤ (Real.sqrt (weightBoundConst s) * ‖f‖) ^ 2 := by
        rw [norm_l2_sq_eq_integral hLp,
          mul_pow (Real.sqrt (weightBoundConst s)) ‖f‖ 2,
          Real.sq_sqrt (weightBoundConst_pos s).le]
        have hcongr : (∫ η : EuclideanSpace ℝ (Fin n), ‖hLp η‖ ^ 2) =
            ∫ η : EuclideanSpace ℝ (Fin n), ‖physFourierInvRaw s f η‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_physFourierInvRaw s f).1.coeFn_toLp] with η hη
          rw [hη]
        rw [hcongr]
        exact (memLp_physFourierInvRaw s f).2
      have hnn : 0 ≤ Real.sqrt (weightBoundConst s) * ‖f‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      simpa [abs_of_nonneg (norm_nonneg hLp), abs_of_nonneg hnn] using sq_le_sq.mp hsq)

/-- Continuous $\mathbb{C}$-linear equivalence between the physical-space Bessel-potential Sobolev
space `H^{s}(EuclideanSpace ℝ (Fin n))` and the frequency-side weighted Sobolev Hilbert space
`PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`. -/
@[expose]
def physFourierCLE (n : ℕ) (s : ℝ) :
    H^{s}(EuclideanSpace ℝ (Fin n)) ≃L[ℂ] DispersiveSobolevSpace n s :=
  ContinuousLinearEquiv.equivOfInverse (physFourierFwdCLM n s) (physFourierInvCLM n s)
    (fun u ↦ by
      apply injective_toLp _ _ _ _
      dsimp only [physFourierFwdCLM, physFourierInvCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [toLp_ofLp]
      let gLp := (memLp_physFourierInvRaw s
        ((memLp_physFourierFwdRaw s u.toLp).1.toLp (physFourierFwdRaw s u.toLp))).1.toLp
        (physFourierInvRaw s
          ((memLp_physFourierFwdRaw s u.toLp).1.toLp (physFourierFwdRaw s u.toLp)))
      have hg : gLp = 𝓕 u.toLp := by
        apply Lp.ext
        have hae_fwd := (quasiMeasurePreserving_smul_euc (n := n) two_pi_pos.ne').ae_eq_comp
          (dispersiveSobolevWeightMeasure_ae_eq_iff.mp
            ((memLp_physFourierFwdRaw s u.toLp).1.coeFn_toLp))
        filter_upwards [(memLp_physFourierInvRaw s
            ((memLp_physFourierFwdRaw s u.toLp).1.toLp
              (physFourierFwdRaw s u.toLp))).1.coeFn_toLp,
          hae_fwd] with η e1 e2
        rw [e1]
        dsimp only [physFourierInvRaw, physFourierFwdRaw, Function.comp_apply] at e2 ⊢
        rw [e2, inv_smul_smul₀ two_pi_pos.ne', ← mul_assoc, ← Complex.ofReal_mul,
          ← Real.rpow_add (by positivity), show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero,
          Complex.ofReal_one, one_mul]
      exact (congrArg FourierTransformInv.fourierInv hg).trans
        (FourierPair.fourierInv_fourier_eq u.toLp))
    (fun f ↦ by
      apply Lp.ext
      refine dispersiveSobolevWeightMeasure_ae_eq_iff.mpr ?_
      dsimp only [physFourierFwdCLM, physFourierInvCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      let hLp := (memLp_physFourierInvRaw s f).1.toLp (physFourierInvRaw s f)
      have hff : (𝓕 (ofLp s (𝓕⁻ hLp)).toLp : Lp ℂ 2 volume) = hLp := by
        rw [toLp_ofLp, FourierInvPair.fourier_fourierInv_eq]
      have hcoe : ((𝓕 (ofLp s (𝓕⁻ hLp)).toLp : Lp ℂ 2 volume) :
          EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] physFourierInvRaw s f := by
        rw [hff]; exact (memLp_physFourierInvRaw s f).1.coeFn_toLp
      have hae_inv := (quasiMeasurePreserving_smul_euc (n := n)
        (inv_ne_zero two_pi_pos.ne')).ae_eq_comp hcoe
      filter_upwards [dispersiveSobolevWeightMeasure_ae_eq_iff.mp
        ((memLp_physFourierFwdRaw s (ofLp s (𝓕⁻ hLp)).toLp).1.coeFn_toLp), hae_inv] with ξ e1 e2
      rw [e1]
      dsimp only [physFourierFwdRaw, physFourierInvRaw, Function.comp_apply] at e2 ⊢
      rw [e2, smul_inv_smul₀ two_pi_pos.ne', ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity), show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero,
        Complex.ofReal_one, one_mul])

theorem physFourierCLE_apply_ae {n : ℕ} {s : ℝ} (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    (physFourierCLE n s u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        (𝓕 u.toLp : Lp ℂ 2 volume) ((2 * Real.pi)⁻¹ • ξ) := by
  have heq : physFourierCLE n s u =
      (memLp_physFourierFwdRaw s u.toLp).1.toLp (physFourierFwdRaw s u.toLp) := rfl
  rw [heq]
  exact dispersiveSobolevWeightMeasure_ae_eq_iff.mp
    (memLp_physFourierFwdRaw s u.toLp).1.coeFn_toLp

/-! ### Section 3: Physical-Space Dispersive Evolution and Divergence Dimension -/

/-- Gaussian-regularized radial-phase dispersive propagator on physical-space Sobolev data
`u ∈ H^{s}(EuclideanSpace ℝ (Fin n))`. -/
@[expose]
def smoothDispersiveOp {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  smoothRadialDispersiveOp ψ N t (physFourierCLE n s u) x

theorem smoothDispersiveOp_def {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    smoothDispersiveOp ψ N t u x =
      smoothRadialDispersiveOp ψ N t (physFourierCLE n s u) x := rfl

@[grind =]
theorem smoothDispersiveOp_apply {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    smoothDispersiveOp ψ N t u x =
      smoothRadialDispersiveOp ψ N t (physFourierCLE n s u) x := rfl

/-- Convergence of the Gaussian-regularized dispersive evolution
$\mathcal{S}^{N + 1}_{\psi, t} u(x)$ to `v` as $N \to \infty$ for physical-space Sobolev data
`u ∈ H^{s}(EuclideanSpace ℝ (Fin n))`. -/
@[expose]
def HasDispersiveCanonicalSol {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (v : ℂ) : Prop :=
  Tendsto (fun N : ℕ ↦ smoothDispersiveOp ψ (N + 1) t u x) atTop (𝓝 v)

theorem hasDispersiveCanonicalSol_def {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (v : ℂ) :
    HasDispersiveCanonicalSol ψ u t x v =
      Tendsto (fun N : ℕ ↦ smoothDispersiveOp ψ (N + 1) t u x) atTop (𝓝 v) := rfl

@[simp, grind =]
theorem hasDispersiveCanonicalSol_iff {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    {u : H^{s}(EuclideanSpace ℝ (Fin n))} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} {v : ℂ} :
    HasDispersiveCanonicalSol ψ u t x v ↔
      HasRadialDispersiveCanonicalSol ψ (physFourierCLE n s u) t x v := Iff.rfl

/-- Canonical pointwise limit $\lim_{N \to \infty} \mathcal{S}^{N + 1}_{\psi, t} u(x)$ for
`u ∈ H^{s}(EuclideanSpace ℝ (Fin n))`. -/
@[expose]
def dispersiveCanonicalSol {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  limUnder atTop (fun N : ℕ ↦ smoothDispersiveOp ψ (N + 1) t u x)

theorem dispersiveCanonicalSol_def {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dispersiveCanonicalSol ψ u t x =
      limUnder atTop (fun N : ℕ ↦ smoothDispersiveOp ψ (N + 1) t u x) := rfl

@[simp, grind =]
theorem dispersiveCanonicalSol_eq_radial {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dispersiveCanonicalSol ψ u t x =
      radialDispersiveCanonicalSol ψ (physFourierCLE n s u) t x := rfl

/-- Time domain $\mathcal{T}^{\mathrm{phys}}_\psi(u, x) \subseteq \mathbb{R}$ on which
`dispersiveCanonicalSol ψ u t x` exists. -/
@[expose]
def dispersiveTimeDomain {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {t : ℝ | ∃ v : ℂ, HasDispersiveCanonicalSol ψ u t x v}

theorem dispersiveTimeDomain_def {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    dispersiveTimeDomain ψ u x = {t : ℝ | ∃ v : ℂ, HasDispersiveCanonicalSol ψ u t x v} := rfl

@[simp, grind =]
theorem dispersiveTimeDomain_eq_radial {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    dispersiveTimeDomain ψ u x =
      radialDispersiveTimeDomain ψ (physFourierCLE n s u) x := rfl

/-- Physical-space divergence set $\mathcal{D}^{\mathrm{phys}}_\psi(u) \subseteq \mathbb{R}^n$
where pointwise convergence as $t \to 0$ fails. -/
@[expose]
def dispersiveDivergenceSet {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ¬ (∃ v : ℂ, HasDispersiveCanonicalSol ψ u 0 x v ∧
    (𝓝 (0 : ℝ) ⊓ 𝓟 (dispersiveTimeDomain ψ u x \ {0})).NeBot ∧
    Tendsto (fun t ↦ dispersiveCanonicalSol ψ u t x)
      (𝓝 0 ⊓ 𝓟 (dispersiveTimeDomain ψ u x)) (𝓝 v))}

theorem dispersiveDivergenceSet_def {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    dispersiveDivergenceSet ψ u =
      {x | ¬ (∃ v : ℂ, HasDispersiveCanonicalSol ψ u 0 x v ∧
        (𝓝 (0 : ℝ) ⊓ 𝓟 (dispersiveTimeDomain ψ u x \ {0})).NeBot ∧
        Tendsto (fun t ↦ dispersiveCanonicalSol ψ u t x)
          (𝓝 0 ⊓ 𝓟 (dispersiveTimeDomain ψ u x)) (𝓝 v))} := rfl

@[simp, grind =]
theorem dispersiveDivergenceSet_eq_radial {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    dispersiveDivergenceSet ψ u =
      radialDispersiveDivergenceSet ψ (physFourierCLE n s u) := rfl

/-- Maximal Hausdorff dimension $\mathfrak{d}^{\mathrm{phys}}_{\psi, n}(s)$ of divergence sets over
physical-space Sobolev initial data `u ∈ H^{s}(EuclideanSpace ℝ (Fin n))`. -/
@[expose]
def dispersiveDivergenceDim (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ u : H^{s}(EuclideanSpace ℝ (Fin n)), dimH (dispersiveDivergenceSet ψ u)

theorem dispersiveDivergenceDim_def (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    dispersiveDivergenceDim ψ n s =
      ⨆ u : H^{s}(EuclideanSpace ℝ (Fin n)), dimH (dispersiveDivergenceSet ψ u) := rfl

/-- Exact equality between physical-space and frequency-side maximal divergence-set Hausdorff
dimensions for every radial symbol $\psi$, dimension $n \in \mathbb{N}$, and regularity
$s \in \mathbb{R}$. -/
theorem dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim
    (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    dispersiveDivergenceDim ψ n s = radialDispersiveDivergenceDim ψ n s := by
  rw [dispersiveDivergenceDim_def, radialDispersiveDivergenceDim_def]
  exact (physFourierCLE n s).toEquiv.iSup_congr fun _ ↦ rfl

/-! ### Section 4: Schwartz Fourier-Inversion Benchmarks and Unconditional Bounds -/

/-- On Schwartz functions $\varphi \in \mathcal{S}(\mathbb{R}^n; \mathbb{C})$, `physFourierCLE`
agrees Lebesgue-almost everywhere with the classical physics Fourier integral
$\xi \mapsto \int_{\mathbb{R}^n} e^{-i \langle y, \xi \rangle} \varphi(y)\, dy$. -/
theorem physFourierCLE_toBesselPotentialSpaceCLM_ae {n : ℕ} (s : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (physFourierCLE n s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        Complex.exp (-(Complex.I * ⟪y, ξ⟫_ℝ)) • φ y := by
  have hw : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  let gSch : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 φ)
  have hf_lp : (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ).toLp : Lp ℂ 2 volume) =
      gSch.toLp 2 := by
    rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM, SchwartzMap.fourierMultiplierCLM_apply,
      ← SchwartzMap.toLp_fourierInv_eq, FourierInvPair.fourier_fourierInv_eq]
  have hg_ae := (quasiMeasurePreserving_smul_euc (n := n)
    (inv_ne_zero two_pi_pos.ne')).ae_eq_comp (hf_lp ▸ SchwartzMap.coeFn_toLp gSch 2 volume)
  filter_upwards [physFourierCLE_apply_ae (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ),
    hg_ae] with ξ e1 e2
  rw [e1]
  dsimp only [Function.comp_apply] at e2
  rw [e2]
  have hg_val : gSch ((2 * Real.pi)⁻¹ • ξ) =
      (((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (𝓕 φ) ((2 * Real.pi)⁻¹ • ξ) := by
    simpa [gSch, smul_eq_mul] using
      SchwartzMap.smulLeftCLM_apply_apply hw (𝓕 φ) ((2 * Real.pi)⁻¹ • ξ)
  rw [hg_val, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
    show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul,
    SchwartzMap.fourier_coe, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hchar : (𝐞 (-⟪y, (2 * Real.pi)⁻¹ • ξ⟫_ℝ) : ℂ) =
      Complex.exp (-(Complex.I * ⟪y, ξ⟫_ℝ)) := by
    rw [Real.fourierChar_apply, inner_smul_right]
    congr 1; push_cast; field_simp [Real.pi_ne_zero]
  rw [Circle.smul_def, hchar]

private lemma physFourierCLE_schwartz_ae_fourier {n : ℕ} (s : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (physFourierCLE n s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
  filter_upwards [physFourierCLE_toBesselPotentialSpaceCLM_ae s φ] with ξ hξ
  rw [hξ, SchwartzMap.fourier_coe, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hchar : Complex.exp (-(Complex.I * ⟪y, ξ⟫_ℝ)) =
      (𝐞 (-⟪y, (2 * Real.pi)⁻¹ • ξ⟫_ℝ) : ℂ) := by
    rw [Real.fourierChar_apply, inner_smul_right]
    congr 1; push_cast; field_simp [Real.pi_ne_zero]
  rw [hchar, Circle.smul_def, smul_eq_mul]

private lemma integrable_schwartz_fourier_scaled {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((2 * Real.pi)⁻¹ • ξ)) volume := by
  let ψSch : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕 φ
  have h1 : Integrable (ψSch : EuclideanSpace ℝ (Fin n) → ℂ) volume := ψSch.integrable
  have hemb : MeasurableEmbedding (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • ξ) :=
    (Homeomorph.smulOfNeZero (2 * Real.pi)⁻¹ (inv_ne_zero two_pi_pos.ne')).measurableEmbedding
  have hmap : Measure.map (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • ξ) volume =
      ENNReal.ofReal (|((2 * Real.pi)⁻¹) ^ n|⁻¹) • volume := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (inv_ne_zero two_pi_pos.ne')
  rw [show (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ψSch ((2 * Real.pi)⁻¹ • ξ)) =
      (ψSch : EuclideanSpace ℝ (Fin n) → ℂ) ∘ (fun ξ ↦ (2 * Real.pi)⁻¹ • ξ) from rfl,
    ← hemb.integrable_map_iff, hmap]
  exact h1.smul_measure ENNReal.ofReal_ne_top

private lemma tendsto_dispersiveGaussianCutoff_one {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun N : ℕ ↦ (dispersiveGaussianCutoff (N + 1) ξ : ℂ))
      atTop (𝓝 ((1 : ℝ) : ℂ)) := by
  have h0 : Tendsto (fun N : ℕ ↦ -(‖ξ‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2))) atTop (𝓝 0) := by
    refine (((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (‖ξ‖ ^ 2)).neg.congr
      fun N ↦ ?_).trans (by simp)
    push_cast; rw [one_div, inv_pow, div_eq_mul_inv]
  exact (Complex.continuous_ofReal.tendsto 1).comp <| by
    simpa only [Function.comp_def, dispersiveGaussianCutoff_apply, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp h0

private lemma dispersiveGaussianCutoff_le_one {n : ℕ} (N : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dispersiveGaussianCutoff (N + 1) ξ ≤ 1 := by
  rw [dispersiveGaussianCutoff_apply, Real.exp_le_one_iff]
  linarith [show (0 : ℝ) ≤ ‖ξ‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2) by positivity]

private lemma measurable_schwartz_oscillatory {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (ψSch : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
        ψSch ((2 * Real.pi)⁻¹ • ξ)) := by
  have h1 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖) :=
    (continuous_const.inner continuous_id).measurable.add
      (measurable_const.mul (hψ.comp continuous_norm.measurable))
  have h2 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h1))
  have h3 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ψSch ((2 * Real.pi)⁻¹ • ξ)) :=
    (ψSch.continuous.comp (continuous_const_smul (2 * Real.pi)⁻¹)).measurable
  exact h2.mul h3

/-- **Exact $t = 0$ reconstruction on Schwartz test functions**: for every radial symbol
$\psi : \mathbb{R} \to \mathbb{R}$ (with no regularity assumptions on $\psi$), regularity
$s \in \mathbb{R}$, Schwartz function $\varphi \in \mathcal{S}(\mathbb{R}^n; \mathbb{C})$, and point
$x \in \mathbb{R}^n$, the Gaussian-regularized propagator at $t = 0$ converges to $\varphi(x)$, and
`dispersiveCanonicalSol ψ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) 0 x = φ x`. -/
theorem dispersiveCanonicalSol_toBesselPotentialSpaceCLM_zero {n : ℕ} (s : ℝ) (ψ : ℝ → ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    HasDispersiveCanonicalSol ψ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) 0 x (φ x) ∧
      dispersiveCanonicalSol ψ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) 0 x = φ x := by
  let ψSch : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕 φ
  have hf_ae := physFourierCLE_schwartz_ae_fourier s φ
  have hg_int := integrable_schwartz_fourier_scaled φ
  have hinv_eq : (((2 * Real.pi) ^ n : ℝ)⁻¹ •
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + 0 * ψ ‖ξ‖ : ℝ) : ℂ)) *
          ψSch ((2 * Real.pi)⁻¹ • ξ)) = φ x := by
    let F_η : EuclideanSpace ℝ (Fin n) → ℂ := fun η ↦
      Complex.exp (Complex.I * ((2 * Real.pi) * ⟪x, η⟫_ℝ)) * ψSch η
    have h1 : (∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + 0 * ψ ‖ξ‖ : ℝ) : ℂ)) *
          ψSch ((2 * Real.pi)⁻¹ • ξ)) =
        ∫ ξ : EuclideanSpace ℝ (Fin n), F_η ((2 * Real.pi)⁻¹ • ξ) := by
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [F_η]
      simp only [zero_mul, add_zero, inner_smul_right]
      congr 2; push_cast; field_simp [Real.pi_ne_zero]
    have hcov := Measure.integral_comp_inv_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) F_η (R := 2 * Real.pi)
    rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos two_pi_pos n)] at hcov
    rw [h1, hcov, smul_smul, inv_mul_cancel₀ (pow_pos two_pi_pos n).ne', one_smul]
    have hfour : (∫ η : EuclideanSpace ℝ (Fin n), F_η η) =
        (𝓕⁻ ψSch : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      dsimp only [F_η]
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_comm η x]
      congr 2; push_cast; ring
    rw [hfour]
    exact congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ g x)
      (FourierPair.fourierInv_fourier_eq φ)
  have hhas : HasDispersiveCanonicalSol ψ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) 0 x
      (φ x) := by
    rw [← hinv_eq, hasDispersiveCanonicalSol_def]
    simp_rw [smoothDispersiveOp_apply, smoothRadialDispersiveOp_apply]
    have hcongr : ∀ N : ℕ,
        (∫ ξ : EuclideanSpace ℝ (Fin n),
          (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
            Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + 0 * ψ ‖ξ‖ : ℝ) : ℂ)) *
            (physFourierCLE n s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)) ξ) =
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
            Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + 0 * ψ ‖ξ‖ : ℝ) : ℂ)) *
            ψSch ((2 * Real.pi)⁻¹ • ξ) := fun N ↦ by
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with ξ hξ; rw [hξ]
    simp_rw [hcongr]
    refine tendsto_const_nhds.smul <| tendsto_integral_of_dominated_convergence
      (fun ξ ↦ ‖ψSch ((2 * Real.pi)⁻¹ • ξ)‖)
      (fun N ↦ by
        have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
            (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
              Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + 0 * ψ ‖ξ‖ : ℝ) : ℂ)) *
              ψSch ((2 * Real.pi)⁻¹ • ξ) := by
          simp_rw [zero_mul, add_zero, dispersiveGaussianCutoff_apply]
          have hc1 : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
              ((Real.exp (-(‖ξ‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2))) : ℝ) : ℂ) :=
            Complex.continuous_ofReal.comp
              (Real.continuous_exp.comp (((continuous_norm.pow 2).div_const _).neg))
          have hc2 : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
              Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) :=
            Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
          have hc3 : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
              ψSch ((2 * Real.pi)⁻¹ • ξ) :=
            ψSch.continuous.comp (continuous_const_smul (2 * Real.pi)⁻¹)
          exact (hc1.mul hc2).mul hc3
        exact hc.aestronglyMeasurable)
      hg_int.norm
      (fun N ↦ ae_of_all _ fun ξ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by rw [dispersiveGaussianCutoff_apply]; positivity),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_of_le_one_left (norm_nonneg _) (dispersiveGaussianCutoff_le_one N ξ))
      (ae_of_all _ fun ξ ↦ by
        simpa only [Complex.ofReal_one, one_mul] using
          ((tendsto_dispersiveGaussianCutoff_one ξ).mul_const
            (Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + 0 * ψ ‖ξ‖ : ℝ) : ℂ)))).mul_const
            (ψSch ((2 * Real.pi)⁻¹ • ξ)))
  exact ⟨hhas, hhas.limUnder_eq⟩

/-- **Empty divergence set on Schwartz test functions**: for every measurable radial phase $\psi$,
regularity $s \in \mathbb{R}$, and Schwartz function
$\varphi \in \mathcal{S}(\mathbb{R}^n; \mathbb{C})$,
`dispersiveDivergenceSet ψ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) = ∅`. -/
theorem dispersiveDivergenceSet_toBesselPotentialSpaceCLM {n : ℕ} (s : ℝ) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    dispersiveDivergenceSet ψ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) = ∅ := by
  let ψSch : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕 φ
  have hf_ae := physFourierCLE_schwartz_ae_fourier s φ
  have hg_int := integrable_schwartz_fourier_scaled φ
  let g_int : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun t x ↦
    ∫ ξ : EuclideanSpace ℝ (Fin n),
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
        ψSch ((2 * Real.pi)⁻¹ • ξ)
  have hint_exp : ∀ t x, Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
        ψSch ((2 * Real.pi)⁻¹ • ξ)) volume := fun t x ↦
    hg_int.norm.mono' (measurable_schwartz_oscillatory hψ ψSch t x).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hhas : ∀ t x,
      HasDispersiveCanonicalSol ψ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) t x
        (((2 * Real.pi) ^ n : ℝ)⁻¹ • g_int t x) := fun t x ↦ by
    rw [hasDispersiveCanonicalSol_def]
    simp_rw [smoothDispersiveOp_apply, smoothRadialDispersiveOp_apply]
    have hcongr : ∀ N : ℕ,
        (∫ ξ : EuclideanSpace ℝ (Fin n),
          (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
            Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
            (physFourierCLE n s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)) ξ) =
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
            Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
            ψSch ((2 * Real.pi)⁻¹ • ξ) := fun N ↦ by
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with ξ hξ; rw [hξ]
    simp_rw [hcongr]
    refine tendsto_const_nhds.smul <| tendsto_integral_of_dominated_convergence
      (fun ξ ↦ ‖ψSch ((2 * Real.pi)⁻¹ • ξ)‖)
      (fun N ↦ by
        have hcut : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
            (dispersiveGaussianCutoff (N + 1) ξ : ℂ) := by
          simp_rw [dispersiveGaussianCutoff_apply]
          exact Complex.continuous_ofReal.measurable.comp
            (Real.continuous_exp.measurable.comp
              (((continuous_norm.pow 2).div_const _).neg.measurable))
        exact (hcut.mul (measurable_schwartz_oscillatory hψ ψSch t x)).aestronglyMeasurable.congr
          (ae_of_all _ fun ξ ↦ by dsimp only [Pi.mul_apply]; rw [← mul_assoc]))
      hg_int.norm
      (fun N ↦ ae_of_all _ fun ξ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by rw [dispersiveGaussianCutoff_apply]; positivity),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_of_le_one_left (norm_nonneg _) (dispersiveGaussianCutoff_le_one N ξ))
      (ae_of_all _ fun ξ ↦ by
        simpa only [Complex.ofReal_one, one_mul] using
          ((tendsto_dispersiveGaussianCutoff_one ξ).mul_const
            (Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)))).mul_const
            (ψSch ((2 * Real.pi)⁻¹ • ξ)))
  have hcont : ∀ x : EuclideanSpace ℝ (Fin n),
      Continuous (fun t : ℝ ↦ ((2 * Real.pi) ^ n : ℝ)⁻¹ • g_int t x) := fun x ↦ by
    dsimp only [g_int]
    refine Continuous.const_smul (M := ℝ) ?_ _
    refine continuous_of_dominated (bound := fun ξ ↦ ‖ψSch ((2 * Real.pi)⁻¹ • ξ)‖)
      (fun t ↦ (hint_exp t x).aestronglyMeasurable)
      (fun t ↦ ae_of_all _ fun ξ ↦ by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
      hg_int.norm ?_
    filter_upwards with ξ
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_id.mul continuous_const))))).mul continuous_const
  ext x
  simp only [dispersiveDivergenceSet_def, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
  have hdom : dispersiveTimeDomain ψ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) x = univ :=
    eq_univ_iff_forall.mpr fun t ↦ ⟨_, hhas t x⟩
  have hcan : ∀ t, dispersiveCanonicalSol ψ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) t x =
      ((2 * Real.pi) ^ n : ℝ)⁻¹ • g_int t x :=
    fun t ↦ (hhas t x).limUnder_eq
  refine ⟨_, hhas 0 x, ?_, ?_⟩
  · rw [hdom, ← compl_eq_univ_sdiff]; exact mem_closure_iff_nhdsWithin_neBot.mp (by simp)
  · simp_rw [hdom, principal_univ, inf_top_eq, hcan]; exact (hcont x).tendsto 0

/-- Universal ambient-dimension upper bound on `dispersiveDivergenceDim`. -/
theorem dispersiveDivergenceDim_le_finrank (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    dispersiveDivergenceDim ψ n s ≤ (n : ℝ≥0∞) := by
  rw [dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
  exact radialDispersiveDivergenceDim_le_finrank ψ n s

/-- Zero physical-space Sobolev data have empty divergence set. -/
theorem dispersiveDivergenceSet_zero (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    dispersiveDivergenceSet ψ (0 : H^{s}(EuclideanSpace ℝ (Fin n))) = ∅ := by
  rw [dispersiveDivergenceSet_eq_radial, map_zero]
  exact radialDispersiveDivergenceSet_zero ψ n s

/-- **Supercritical Sobolev embedding on `H^{s}(EuclideanSpace ℝ (Fin n))`**: for every measurable
symbol $\psi$ and regularity $s > n / 2$, `dispersiveDivergenceDim ψ n s = 0`. -/
theorem dispersiveDivergenceDim_eq_zero_of_lt (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s) :
    dispersiveDivergenceDim ψ n s = 0 := by
  rw [dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
  exact radialDispersiveDivergenceDim_eq_zero_of_lt ψ hψ hs

/-- Unconditional Bourgain endpoint $s = \frac{n}{2(n + 1)}$ for `dispersiveDivergenceDim`. -/
theorem dispersiveDivergenceDim_le_schrodingerCarlesonUpper_bourgainEndpoint
    (ψ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    dispersiveDivergenceDim ψ n ((n : ℝ) / (2 * ((n : ℝ) + 1))) ≤
      ENNReal.ofReal (schrodingerCarlesonUpper n ((n : ℝ) / (2 * ((n : ℝ) + 1)))) := by
  rw [dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
  exact radialDispersiveDivergenceDim_le_schrodingerCarlesonUpper_bourgainEndpoint ψ hn

end PaperLib.DispersiveDivergence

end
