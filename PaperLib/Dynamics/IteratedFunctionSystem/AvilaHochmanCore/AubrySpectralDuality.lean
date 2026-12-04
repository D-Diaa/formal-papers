module

public import PaperLib.Analysis.Spectral.TransferCocycle.Defs
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger
public import PaperLib.Dynamics.IteratedFunctionSystem.AvilaHochmanCore.AubryDuality

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Aubry–André Spectral, IDS, and Bloch-Wave Duality

Foundations (under standard Lean axioms) for spectral duality, Integrated Density of States (IDS)
duality, and exponentially localized Bloch-wave cocycle duality of the Almost Mathieu family,
building on `PaperLib.Dynamics.IteratedFunctionSystem.AvilaHochmanCore.AubryDuality`.

## Main definitions

* `PaperLib.Dynamics.AvilaHochmanCore.blochWave`:
  analytic Bloch wave $f(z) = \sum_{n \in \mathbb{Z}} \psi_n e^{2\pi i n z}$.
* `PaperLib.Dynamics.AvilaHochmanCore.blochVector`:
  $1$-periodic $\mathbb{C}^2$-valued Bloch vector associated to a dual sequence.

## Main results

* `PaperLib.Dynamics.AvilaHochmanCore.spectrum_directIntegralAMO_eq_iUnion`,
  `PaperLib.Dynamics.AvilaHochmanCore.spectrum_directIntegralAMO_eq_almostMathieuSpectrum`:
  direct-integral spectrum equals the union of fiber spectra and coincides with
  $\Sigma_{\lambda,\alpha}$ for irrational $\alpha$.
* `PaperLib.Dynamics.AvilaHochmanCore.iUnion_spectrum_almostMathieuOperator_dual`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieuSpectrum_dual_scaling`,
  `PaperLib.Dynamics.AvilaHochmanCore.almostMathieuSpectrum_eq_image_inv`:
  Aubry–André spectral duality $\Sigma_{\lambda,\alpha} = \lambda \Sigma_{\lambda^{-1},\alpha}$.
* `PaperLib.Dynamics.AvilaHochmanCore.integral_almostMathieuIDSMeasure_dual`,
  `PaperLib.Dynamics.AvilaHochmanCore.map_almostMathieuIDSMeasure_dual`,
  `PaperLib.Dynamics.AvilaHochmanCore.idsCDF_almostMathieu_dual`:
  Aubry–André duality for the IDS measure and cumulative distribution function.
* `PaperLib.Dynamics.AvilaHochmanCore.blochVector_cocycle_eq`,
  `PaperLib.Dynamics.AvilaHochmanCore.exists_blochVector_of_isExponentiallyDecayingEigenvec`:
  holomorphic Bloch-wave cocycle duality for exponentially decaying eigenvectors.

## References

* S. Aubry and G. André, *Analyticity breaking and Anderson localization in incommensurate
lattices*, Ann. Israel Phys. Soc. **3** (1980), 133–164.
* J. Avron and B. Simon, *Almost periodic Schrödinger operators. II. The integrated density of
states*, Duke Math. J. **50** (1983), 369–391.
* S. Ya. Jitomirskaya, *Metal-insulator transition for the almost Mathieu operator*, Ann. of Math.
**150** (1999), 1159–1175.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace PaperLib.Dynamics.AvilaHochmanCore

private local instance instFactZeroLtOneAubrySpec : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma conjStarAlgEquiv_apply_eq_spec {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) (x : H₂) :
    e.conjStarAlgEquiv A x = e (A (e.symm x)) := rfl

private lemma exp_two_pi_I_mul_add_spec (a b : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * a) * Complex.exp (2 * Real.pi * Complex.I * b) =
      Complex.exp (2 * Real.pi * Complex.I * (a + b)) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma two_mul_cos_two_pi_eq_spec (lam r : ℝ) :
    ((2 * lam * Real.cos (2 * Real.pi * r) : ℝ) : ℂ) =
      (lam : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * r) +
        Complex.exp (2 * Real.pi * Complex.I * (-r : ℝ))) := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * (r : ℂ) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (2 : ℂ) * Real.pi * Complex.I * ((-r : ℝ) : ℂ) =
      -((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast; ring

private lemma nontrivial_seqL2 : Nontrivial SeqL2 :=
  ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, fun h ↦ by
    have h0 := congrArg (fun u : SeqL2 ↦ u 0) h
    simp at h0⟩⟩

/-! ### 1. Aubry Duality for Spectrum and Integrated Density of States (IDS) -/

private lemma exists_approx_eigenvector_of_mem_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {E : ℝ} (hE : E ∈ spectrum ℝ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : H, v ≠ 0 ∧ ‖(algebraMap ℝ (H →L[ℂ] H) E - T) v‖ ≤ ε * ‖v‖ := by
  let ψ : ℝ → ℝ := fun t ↦ max 0 (1 - 2 * |t - E| / ε)
  let χ : ℝ → ℝ := fun t ↦ max 0 (min 1 (2 - 2 * |t - E| / ε))
  have hψ_cont : Continuous ψ := by fun_prop
  have hχ_cont : Continuous χ := by fun_prop
  have hnorm_pos : 0 < ‖cfc ψ T‖ := by
    have h1 : (1 : ℝ) ≤ ‖cfc ψ T‖ := by
      simpa [ψ] using norm_apply_le_norm_cfc ψ T hE hψ_cont.continuousOn hT
    linarith
  have hne0 : cfc ψ T ≠ 0 := norm_pos_iff.mp hnorm_pos
  obtain ⟨w, hw⟩ : ∃ w : H, cfc ψ T w ≠ 0 := by
    by_contra hall; push Not at hall; exact hne0 (ContinuousLinearMap.ext hall)
  refine ⟨cfc ψ T w, hw, ?_⟩
  have hmul_fn : (fun t : ℝ ↦ χ t * ψ t) = ψ := funext fun t ↦ by
    dsimp [χ, ψ]
    rcases le_or_gt 1 (2 * |t - E| / ε) with h | h
    · simp [max_eq_left (by linarith : 1 - 2 * |t - E| / ε ≤ 0)]
    · rw [min_eq_left (by linarith : 1 ≤ 2 - 2 * |t - E| / ε), max_eq_right zero_le_one, one_mul]
  have hfix : cfc χ T (cfc ψ T w) = cfc ψ T w := by
    rw [← mul_apply_eq_comp, ← cfc_mul χ ψ T hχ_cont.continuousOn hψ_cont.continuousOn, hmul_fn]
  have hsub_op : algebraMap ℝ (H →L[ℂ] H) E - T = cfc (fun t : ℝ ↦ E - t) T := by
    rw [← cfc_const E T]
    nth_rw 2 [← cfc_id ℝ T]
    rw [← cfc_sub ..]
    rfl
  have hsub : (algebraMap ℝ (H →L[ℂ] H) E - T) (cfc ψ T w) =
      cfc (fun t : ℝ ↦ (E - t) * χ t) T (cfc ψ T w) := by
    nth_rw 1 [← hfix]
    rw [hsub_op, ← mul_apply_eq_comp, ← cfc_mul ..]
  rw [hsub]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_cfc_le hε.le fun t _ ↦ ?_) (norm_nonneg _))
  rw [Real.norm_eq_abs, abs_mul]
  dsimp [χ]
  rcases le_or_gt ε |t - E| with h | h
  · have h2 : 2 ≤ 2 * |t - E| / ε := (le_div_iff₀ hε).mpr (by linarith)
    rw [max_eq_left ((min_le_right _ _).trans (by linarith : 2 - 2 * |t - E| / ε ≤ 0)),
      abs_zero, mul_zero]
    exact hε.le
  · have hnonneg : 0 ≤ min 1 (2 - 2 * |t - E| / ε) :=
      le_min zero_le_one (sub_nonneg.mpr ((div_le_iff₀ hε).mpr (by linarith)))
    rw [abs_of_nonneg (le_max_left (0 : ℝ) _), max_eq_right hnonneg, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)).trans
      (by rw [mul_one]; exact h.le)

/-- Spectrum of the direct-integral Almost Mathieu operator equals the union of the fiber spectra
over all phases $\theta \in \mathbb{R}$. -/
theorem spectrum_directIntegralAMO_eq_iUnion (lam α x₀ : ℝ) :
    spectrum ℝ (directIntegralAMO lam α x₀) =
      ⋃ θ : ℝ, spectrum ℝ (PaperLib.Dynamics.almostMathieuOperator lam α (x₀ + θ)) := by
  ext E
  simp only [mem_iUnion]
  constructor
  · intro hE
    by_contra hnot
    push Not at hnot
    have hunit : ∀ z : AddCircle (1 : ℝ),
        IsUnit (algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E - almostMathieuCircleFamily lam α x₀ z) := by
      intro z
      induction z using QuotientAddGroup.induction_on with
      | H t => simpa [spectrum.mem_iff] using hnot t
    let B : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2) :=
      { toFun := fun z ↦
          algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E - almostMathieuCircleFamily lam α x₀ z
        continuous_toFun := continuous_const.sub (almostMathieuCircleFamily lam α x₀).continuous }
    let R : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2) :=
      { toFun := fun z ↦ Ring.inverse (B z)
        continuous_toFun :=
          continuous_iff_continuousAt.mpr fun z ↦ by
            have hu : ((hunit z).unit : SeqL2 →L[ℂ] SeqL2) = B z := (hunit z).unit_spec
            have hc := NormedRing.inverse_continuousAt (hunit z).unit
            rw [hu] at hc
            exact hc.comp B.continuous.continuousAt }
    have hinv1 : fiberwiseOp B * fiberwiseOp R = 1 := by
      ext1 Ψ; rw [mul_apply_eq_comp, one_apply_eq_self]
      refine fiberwiseOp_eq_of_ae ?_
      filter_upwards [fiberwiseOp_coeFn R Ψ] with z hz
      have hu : ((hunit z).unit : SeqL2 →L[ℂ] SeqL2) = B z := (hunit z).unit_spec
      rw [hz]; change B z (Ring.inverse (B z) (Ψ z)) = Ψ z
      rw [← hu, Ring.inverse_unit]
      change ((((hunit z).unit : SeqL2 →L[ℂ] SeqL2) * ((hunit z).unit)⁻¹) (Ψ z)) = Ψ z
      rw [Units.mul_inv, one_apply_eq_self]
    have hinv2 : fiberwiseOp R * fiberwiseOp B = 1 := by
      ext1 Ψ; rw [mul_apply_eq_comp, one_apply_eq_self]
      refine fiberwiseOp_eq_of_ae ?_
      filter_upwards [fiberwiseOp_coeFn B Ψ] with z hz
      have hu : ((hunit z).unit : SeqL2 →L[ℂ] SeqL2) = B z := (hunit z).unit_spec
      rw [hz]; change Ring.inverse (B z) (B z (Ψ z)) = Ψ z
      rw [← hu, Ring.inverse_unit]
      change ((((((hunit z).unit)⁻¹ : (SeqL2 →L[ℂ] SeqL2)ˣ) : SeqL2 →L[ℂ] SeqL2) *
        (hunit z).unit) (Ψ z)) = Ψ z
      rw [Units.inv_mul, one_apply_eq_self]
    have hB_eq : fiberwiseOp B =
        algebraMap ℝ (FiberSpace →L[ℂ] FiberSpace) E - directIntegralAMO lam α x₀ := by
      ext1 Ψ
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        directIntegralAMO_def]
      refine fiberwiseOp_eq_of_ae ?_
      filter_upwards [Lp.coeFn_sub ((E : ℝ) • Ψ)
          (fiberwiseOp (almostMathieuCircleFamily lam α x₀) Ψ),
        Lp.coeFn_smul E Ψ, fiberwiseOp_coeFn (almostMathieuCircleFamily lam α x₀) Ψ]
        with z hsub hsm hfib
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hfib]
      simp [B, Algebra.algebraMap_eq_smul_one]
    exact hE ⟨⟨fiberwiseOp B, fiberwiseOp R, hinv1, hinv2⟩, hB_eq⟩
  · rintro ⟨θ, hEθ⟩
    by_contra hnot
    obtain ⟨u, hu⟩ := not_not.mp hnot
    let Tinv : FiberSpace →L[ℂ] FiberSpace := u.inv
    let ε : ℝ := (4 * (‖Tinv‖ + 1))⁻¹
    have hε : 0 < ε := by positivity
    have hsaθ : IsSelfAdjoint (PaperLib.Dynamics.almostMathieuOperator lam α (x₀ + θ)) := by
      rw [PaperLib.Dynamics.almostMathieuOperator_def]
      exact PaperLib.Dynamics.isSelfAdjoint_qpSchrodingerOp α _ _
    obtain ⟨v, hv0, hv_bound⟩ := exists_approx_eigenvector_of_mem_spectrum hsaθ hEθ hε
    let W : Set (AddCircle (1 : ℝ)) :=
      {z | ‖almostMathieuCircleFamily lam α x₀ z -
        almostMathieuCircleFamily lam α x₀ (θ : AddCircle (1 : ℝ))‖ < ε}
    have hW_open : IsOpen W := isOpen_lt
      (continuous_norm.comp ((almostMathieuCircleFamily lam α x₀).continuous.sub continuous_const))
      continuous_const
    have hW_pos : 0 < unitCircleHaar W :=
      hW_open.measure_pos unitCircleHaar ⟨(θ : AddCircle (1 : ℝ)), by simp [W, hε]⟩
    have hW_meas : MeasurableSet W := hW_open.measurableSet
    let Ψ : FiberSpace := indicatorConstLp 2 hW_meas (measure_ne_top unitCircleHaar W) v
    have hΨ_pos : 0 < ‖Ψ‖ := by
      have hmeas_pos : 0 < (unitCircleHaar W).toReal :=
        ENNReal.toReal_pos hW_pos.ne' (measure_ne_top unitCircleHaar W)
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
      exact mul_pos (norm_pos_iff.mpr hv0) (Real.rpow_pos_of_pos hmeas_pos _)
    have hlb : ‖Ψ‖ ≤ ‖Tinv‖ * ‖(algebraMap ℝ (FiberSpace →L[ℂ] FiberSpace) E -
        directIntegralAMO lam α x₀) Ψ‖ := by
      have hback : Tinv ((u : FiberSpace →L[ℂ] FiberSpace) Ψ) = Ψ :=
        congrArg (fun f : FiberSpace →L[ℂ] FiberSpace ↦ f Ψ) u.inv_val
      calc ‖Ψ‖ = ‖Tinv ((u : FiberSpace →L[ℂ] FiberSpace) Ψ)‖ := by rw [hback]
        _ ≤ ‖Tinv‖ * ‖(u : FiberSpace →L[ℂ] FiberSpace) Ψ‖ := Tinv.le_opNorm _
        _ = ‖Tinv‖ * ‖(algebraMap ℝ (FiberSpace →L[ℂ] FiberSpace) E -
              directIntegralAMO lam α x₀) Ψ‖ := by rw [hu]
    have hub : ‖(algebraMap ℝ (FiberSpace →L[ℂ] FiberSpace) E -
        directIntegralAMO lam α x₀) Ψ‖ ≤ (2 * ε) * ‖Ψ‖ := by
      let c : ℝ≥0 := ⟨2 * ε, by positivity⟩
      have he : eLpNorm ((algebraMap ℝ (FiberSpace →L[ℂ] FiberSpace) E -
          directIntegralAMO lam α x₀) Ψ : AddCircle (1 : ℝ) → SeqL2) 2 unitCircleHaar ≤
          (c : ℝ≥0∞) * eLpNorm (Ψ : AddCircle (1 : ℝ) → SeqL2) 2 unitCircleHaar := by
        refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := c)
          (Lp.aestronglyMeasurable _) ?_ 2
        filter_upwards [Lp.coeFn_sub ((E : ℝ) • Ψ) (directIntegralAMO lam α x₀ Ψ),
          Lp.coeFn_smul E Ψ,
          fiberwiseOp_coeFn (almostMathieuCircleFamily lam α x₀) Ψ,
          (indicatorConstLp_coeFn (μ := unitCircleHaar) (p := 2) (s := W)
            (hs := hW_meas) (hμs := measure_ne_top unitCircleHaar W) (c := v))]
          with z hsub hsm hfib hind
        have hact : ((algebraMap ℝ (FiberSpace →L[ℂ] FiberSpace) E -
            directIntegralAMO lam α x₀) Ψ) z =
            (E : ℝ) • Ψ z - almostMathieuCircleFamily lam α x₀ z (Ψ z) := by
          change ((E : ℝ) • Ψ - directIntegralAMO lam α x₀ Ψ) z = _
          rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, directIntegralAMO_def, hfib]
        rw [hact, hind]
        change ‖_‖ ≤ (2 * ε) * ‖_‖
        by_cases hz : z ∈ W
        · simp only [indicator_of_mem hz]
          have hdiff :
              (E : ℝ) • v - almostMathieuCircleFamily lam α x₀ z v =
                (algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E -
                  PaperLib.Dynamics.almostMathieuOperator lam α (x₀ + θ)) v +
                (almostMathieuCircleFamily lam α x₀ (θ : AddCircle (1 : ℝ)) -
                  almostMathieuCircleFamily lam α x₀ z) v := by
            simp only [Algebra.algebraMap_eq_smul_one, smul_apply,
              one_apply_eq_self, sub_apply, almostMathieuCircleFamily_coe]
            abel
          rw [hdiff]
          refine (norm_add_le _ _).trans ?_
          have h1 : ‖(algebraMap ℝ (SeqL2 →L[ℂ] SeqL2) E -
              PaperLib.Dynamics.almostMathieuOperator lam α (x₀ + θ)) v‖ ≤ ε * ‖v‖ := hv_bound
          have h2 : ‖(almostMathieuCircleFamily lam α x₀ (θ : AddCircle (1 : ℝ)) -
              almostMathieuCircleFamily lam α x₀ z) v‖ ≤ ε * ‖v‖ := by
            refine (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            rw [norm_sub_rev]; exact (hz : ‖_‖ < ε).le
          exact (add_le_add h1 h2).trans_eq (by ring)
        · simp [indicator_of_notMem hz]
      rw [Lp.norm_def, Lp.norm_def]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (Lp.memLp Ψ).eLpNorm_ne_top) he).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl)
    have hstrict : ‖Tinv‖ * (2 * ε) < 1 := by
      dsimp [ε]
      rw [show ‖Tinv‖ * (2 * (4 * (‖Tinv‖ + 1))⁻¹) =
          (2 * ‖Tinv‖) / (4 * (‖Tinv‖ + 1)) by ring,
        div_lt_one (by positivity)]
      linarith [norm_nonneg Tinv]
    nlinarith [hlb.trans (mul_le_mul_of_nonneg_left hub (norm_nonneg _)),
      mul_lt_mul_of_pos_right hstrict hΨ_pos]

/-- For irrational frequency $\alpha$, the spectrum of `directIntegralAMO lam α x₀` equals the
deterministic Almost Mathieu spectrum `almostMathieuSpectrum lam α`. -/
theorem spectrum_directIntegralAMO_eq_almostMathieuSpectrum (lam : ℝ) {α : ℝ}
    (hα : Irrational α) (x₀ : ℝ) :
    spectrum ℝ (directIntegralAMO lam α x₀) = PaperLib.Dynamics.almostMathieuSpectrum lam α := by
  rw [spectrum_directIntegralAMO_eq_iUnion, PaperLib.Dynamics.almostMathieuSpectrum_def]
  ext E
  simp only [mem_iUnion]
  constructor
  · rintro ⟨θ, hE⟩
    rwa [PaperLib.Dynamics.almostMathieuOperator_def,
      PaperLib.Dynamics.spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum
        (PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) hα] at hE
  · intro hE
    refine ⟨0, ?_⟩
    rw [PaperLib.Dynamics.almostMathieuOperator_def,
      PaperLib.Dynamics.spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum
        (PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) hα]
    exact hE

private lemma mem_spectrum_real_smul_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {lam : ℝ} (hlam : lam ≠ 0) (T : H →L[ℂ] H) (E : ℝ) :
    E ∈ spectrum ℝ ((lam : ℂ) • T) ↔ lam⁻¹ * E ∈ spectrum ℝ T := by
  simp only [spectrum.mem_iff, not_iff_not]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hfac : algebraMap ℝ (H →L[ℂ] H) E - (lam : ℂ) • T =
      (lam : ℂ) • (algebraMap ℝ (H →L[ℂ] H) (lam⁻¹ * E) - T) := by
    ext1 v
    simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    have hmul : (lam : ℂ) • ((lam⁻¹ * E : ℝ) • v) = E • v := by
      have hlam_one : (lam : ℂ) = lam • (1 : ℂ) := Complex.ext (by simp) (by simp)
      rw [hlam_one, smul_assoc, one_smul, smul_smul, mul_inv_cancel_left₀ hlam]
    rw [smul_sub, hmul]
  rw [hfac]
  let A : H →L[ℂ] H := algebraMap ℝ (H →L[ℂ] H) (lam⁻¹ * E) - T
  change IsUnit ((lam : ℂ) • A) ↔ IsUnit A
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨(lam : ℂ)⁻¹ • (w : H →L[ℂ] H), (lam : ℂ) • (w.inv : H →L[ℂ] H), ?_, ?_⟩, ?_⟩
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hlamC, one_smul, Units.val_inv]
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hlamC, one_smul, Units.inv_val]
    · simp only [hw, smul_smul, inv_mul_cancel₀ hlamC, one_smul]
  · rintro ⟨w, hw⟩
    refine ⟨⟨(lam : ℂ) • (w : H →L[ℂ] H), (lam : ℂ)⁻¹ • (w.inv : H →L[ℂ] H), ?_, ?_⟩, ?_⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hlamC, one_smul, Units.val_inv]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hlamC, one_smul, Units.inv_val]
    · simp only [hw]

/-- General union-of-spectra Aubry duality (valid for all frequencies $\alpha \in \mathbb{R}$,
rational and irrational, and all $\lambda \ne 0$):
$\bigcup_{x \in \mathbb{R}} \mathrm{spec}(H_{\lambda, \alpha, x}) =
\lambda \bigcup_{\theta \in \mathbb{R}} \mathrm{spec}(H_{\lambda^{-1}, \alpha, \theta})$. -/
theorem iUnion_spectrum_almostMathieuOperator_dual {lam : ℝ} (hlam : lam ≠ 0) (α E : ℝ) :
    (∃ x : ℝ, E ∈ spectrum ℝ (PaperLib.Dynamics.almostMathieuOperator lam α x)) ↔
      (∃ θ : ℝ, lam⁻¹ * E ∈ spectrum ℝ (PaperLib.Dynamics.almostMathieuOperator lam⁻¹ α θ)) := by
  have h1 : (∃ x : ℝ, E ∈ spectrum ℝ (PaperLib.Dynamics.almostMathieuOperator lam α x)) ↔
      E ∈ spectrum ℝ (directIntegralAMO lam α 0) := by
    rw [spectrum_directIntegralAMO_eq_iUnion]; simp
  have h2 :
      (∃ θ : ℝ, lam⁻¹ * E ∈ spectrum ℝ (PaperLib.Dynamics.almostMathieuOperator lam⁻¹ α θ)) ↔
      lam⁻¹ * E ∈ spectrum ℝ (directIntegralAMO lam⁻¹ α 0) := by
    rw [spectrum_directIntegralAMO_eq_iUnion]; simp
  rw [h1, h2]
  let φ : (FiberSpace →L[ℂ] FiberSpace) ≃ₐ[ℝ] (FiberSpace →L[ℂ] FiberSpace) :=
    { (aubryUnitaryIntertwiner α 0 0).conjStarAlgEquiv with
      commutes' := fun r ↦ by
        change (aubryUnitaryIntertwiner α 0 0).conjStarAlgEquiv
          (algebraMap ℝ (FiberSpace →L[ℂ] FiberSpace) r) =
          algebraMap ℝ (FiberSpace →L[ℂ] FiberSpace) r
        rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ),
          map_smul, map_one] }
  have hspec : spectrum ℝ (directIntegralAMO lam α 0) =
      spectrum ℝ ((lam : ℂ) • directIntegralAMO lam⁻¹ α 0) := by
    rw [← aubryDuality_operator_intertwine hlam α 0 0]
    exact (AlgEquiv.spectrum_eq φ (directIntegralAMO lam α 0)).symm
  rw [hspec]
  exact mem_spectrum_real_smul_iff hlam (directIntegralAMO lam⁻¹ α 0) E

/-- Aubry–André duality for the deterministic Almost Mathieu spectrum at irrational frequency:
for $\lambda \ne 0$ and irrational $\alpha$,
$E \in \Sigma_{\lambda, \alpha} \iff \lambda^{-1} E \in \Sigma_{\lambda^{-1}, \alpha}$. -/
theorem almostMathieuSpectrum_dual_scaling {lam : ℝ} (hlam : lam ≠ 0) {α : ℝ}
    (hα : Irrational α) (E : ℝ) :
    E ∈ PaperLib.Dynamics.almostMathieuSpectrum lam α ↔
      lam⁻¹ * E ∈ PaperLib.Dynamics.almostMathieuSpectrum lam⁻¹ α := by
  have hv1 := PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
  have hv2 := PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam⁻¹
  have hspec1 : E ∈ PaperLib.Dynamics.almostMathieuSpectrum lam α ↔
      ∃ x : ℝ, E ∈ spectrum ℝ (PaperLib.Dynamics.almostMathieuOperator lam α x) := by
    simp only [PaperLib.Dynamics.almostMathieuSpectrum_def,
      PaperLib.Dynamics.almostMathieuOperator_def,
      PaperLib.Dynamics.spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum hv1 hα, exists_const]
  have hspec2 : lam⁻¹ * E ∈ PaperLib.Dynamics.almostMathieuSpectrum lam⁻¹ α ↔
      ∃ θ : ℝ, lam⁻¹ * E ∈ spectrum ℝ (PaperLib.Dynamics.almostMathieuOperator lam⁻¹ α θ) := by
    simp only [PaperLib.Dynamics.almostMathieuSpectrum_def,
      PaperLib.Dynamics.almostMathieuOperator_def,
      PaperLib.Dynamics.spectrum_qpSchrodingerOp_eq_qpSchrodingerSpectrum hv2 hα, exists_const]
  rw [hspec1, hspec2]
  exact iUnion_spectrum_almostMathieuOperator_dual hlam α E

/-- Set-scaling form of Aubry–André spectral duality for irrational $\alpha$ and $\lambda \ne 0$:
$\Sigma_{\lambda, \alpha} = \lambda \Sigma_{\lambda^{-1}, \alpha}$. -/
theorem almostMathieuSpectrum_eq_image_inv {lam : ℝ} (hlam : lam ≠ 0) {α : ℝ}
    (hα : Irrational α) :
    PaperLib.Dynamics.almostMathieuSpectrum lam α =
      (fun t : ℝ ↦ lam * t) '' PaperLib.Dynamics.almostMathieuSpectrum lam⁻¹ α := by
  ext E
  rw [almostMathieuSpectrum_dual_scaling hlam hα E]
  constructor
  · intro h; exact ⟨lam⁻¹ * E, h, mul_inv_cancel_left₀ hlam E⟩
  · rintro ⟨t, ht, rfl⟩; simpa [inv_mul_cancel_left₀ hlam] using ht

private lemma spectrum_norm_le_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℂ] E} (_hT : IsSelfAdjoint T) {t : ℝ} (ht : t ∈ spectrum ℝ T) :
    ‖t‖ ≤ ‖T‖ := by
  let := InnerProductSpace.rclikeToReal ℂ E
  have hspec : t ∈ spectrum ℝ (T.restrictScalars ℝ) := by
    rwa [ContinuousLinearMap.spectrum_restrictScalars T]
  simpa [ContinuousLinearMap.norm_restrictScalars] using spectrum.norm_le_norm_of_mem hspec

private lemma continuous_cfc_clm {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : Set ℝ} (hs : IsCompact s) (f : ℝ → ℝ) {A : X → (E →L[ℂ] E)}
    (hA : Continuous A) (hspec : ∀ x, spectrum ℝ (A x) ⊆ s) (hf : ContinuousOn f s)
    (hsa : ∀ x, IsSelfAdjoint (A x)) :
    Continuous (fun x ↦ cfc f (A x)) := by
  let := InnerProductSpace.rclikeToReal ℂ E
  have hB_cont : Continuous (fun x ↦ (A x).restrictScalars ℝ) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).continuous.comp hA
  have hB_sa : ∀ x, IsSelfAdjoint ((A x).restrictScalars ℝ) :=
    fun x ↦ ContinuousLinearMap.isSelfAdjoint_restrictScalars_iff.mpr (hsa x)
  have hB_spec : ∀ x, spectrum ℝ ((A x).restrictScalars ℝ) ⊆ s := fun x ↦ by
    rw [ContinuousLinearMap.spectrum_restrictScalars (A x)]; exact hspec x
  have hc_real : Continuous (fun x ↦ cfc f ((A x).restrictScalars ℝ)) :=
    Continuous.cfc' hs f hB_cont hB_spec hf hB_sa
  have heq : (fun x ↦ ContinuousLinearMap.restrictScalarsStarAlgHom ℂ E (cfc f (A x))) =
      fun x ↦ cfc f ((A x).restrictScalars ℝ) := funext fun x ↦ by
    rw [ContinuousLinearMap.restrictScalarsStarAlgHom_apply,
      ContinuousLinearMap.restrictScalars_cfc f (A x)]
  rw [← heq] at hc_real
  exact (ContinuousLinearMap.isClosedEmbedding_restrictScalarsStarAlgHom ℂ E).continuous_iff.mpr
    hc_real

private lemma norm_fiberwiseOp_le (A : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)) :
    ‖fiberwiseOp A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun Φ ↦ ?_
  have he : eLpNorm (fiberwiseOp A Φ : AddCircle (1 : ℝ) → SeqL2) 2 unitCircleHaar ≤
      (‖A‖₊ : ℝ≥0∞) * eLpNorm (Φ : AddCircle (1 : ℝ) → SeqL2) 2 unitCircleHaar := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ‖A‖₊)
      (Lp.aestronglyMeasurable _) ?_ 2
    filter_upwards [fiberwiseOp_coeFn A Φ] with z hz
    rw [hz]
    exact ((A z).le_opNorm (Φ z)).trans
      (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm z) (norm_nonneg _))
  rw [Lp.norm_def, Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp Φ).eLpNorm_ne_top)
    he).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm])

private lemma cfc_fiberwiseOp {A : C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2)}
    (hsa : ∀ z, IsSelfAdjoint (A z)) {φ : ℝ → ℝ} (hφ : Continuous φ) (Ψ : FiberSpace) :
    cfc φ (fiberwiseOp A) Ψ =ᵐ[unitCircleHaar] fun z ↦ cfc φ (A z) (Ψ z) := by
  have : Nontrivial SeqL2 := nontrivial_seqL2
  have : Nontrivial FiberSpace := ⟨⟨fiberFourierBasis (0, 0), 0, fun h ↦ by
    have hnorm := congrArg norm h
    simp [fiberFourierBasis.orthonormal.norm_eq_one] at hnorm⟩⟩
  let R : ℝ := ‖A‖ + 1
  have hR : 0 ≤ R := by positivity
  let s : Set ℝ := Set.Icc (-R) R
  have hs_comp : IsCompact s := isCompact_Icc
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs_comp
  let proj : ℝ → s := fun x ↦
    ⟨max (-R) (min R x), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hproj_cont : Continuous proj :=
    Continuous.subtype_mk ((continuous_const).max (continuous_const.min continuous_id)) _
  have hproj_mem : ∀ x ∈ s, (proj x : ℝ) = x := fun x hx ↦ by
    dsimp [proj]; rw [min_eq_right hx.2, max_eq_right hx.1]
  have hsa_fiber : IsSelfAdjoint (fiberwiseOp A) := isSelfAdjoint_fiberwiseOp hsa
  have hspec_fiber : spectrum ℝ (fiberwiseOp A) ⊆ s := by
    have hnorm : ‖fiberwiseOp A‖ ≤ R := (norm_fiberwiseOp_le A).trans (by linarith)
    intro t ht
    have hle := (spectrum_norm_le_clm hsa_fiber ht).trans hnorm
    rw [Real.norm_eq_abs, abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  have hspec_z : ∀ z, spectrum ℝ (A z) ⊆ s := fun z t ht ↦ by
    have hle := ((spectrum_norm_le_clm (hsa z) ht).trans (A.norm_coe_le_norm z)).trans
      (by linarith : ‖A‖ ≤ R)
    rw [Real.norm_eq_abs, abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  let extFn : C(s, ℝ) → ℝ → ℝ := fun f x ↦ f (proj x)
  have hext_cont : ∀ f : C(s, ℝ), Continuous (extFn f) := fun f ↦ f.continuous.comp hproj_cont
  let alg1 : C(s, ℝ) →ₐ[ℝ] (FiberSpace →L[ℂ] FiberSpace) :=
    { toFun := fun f ↦ cfc (extFn f) (fiberwiseOp A)
      map_one' := by
        have h1 : Set.EqOn (extFn 1) (1 : ℝ → ℝ) (spectrum ℝ (fiberwiseOp A)) := fun _ _ ↦ rfl
        rw [cfc_congr h1, cfc_one ..]
      map_mul' := fun f g ↦ cfc_mul ..
      map_zero' := by
        have h0 : Set.EqOn (extFn 0) (0 : ℝ → ℝ) (spectrum ℝ (fiberwiseOp A)) := fun _ _ ↦ rfl
        rw [cfc_congr h0, cfc_zero ..]
      map_add' := fun f g ↦ cfc_add ..
      commutes' := fun r ↦ by
        have hr : Set.EqOn (extFn (algebraMap ℝ C(s, ℝ) r)) (fun _ : ℝ ↦ r)
            (spectrum ℝ (fiberwiseOp A)) := fun _ _ ↦ rfl
        rw [cfc_congr hr, cfc_const ..] }
  let fam : C(s, ℝ) → C(AddCircle (1 : ℝ), SeqL2 →L[ℂ] SeqL2) := fun f ↦
    { toFun := fun z ↦ cfc (extFn f) (A z)
      continuous_toFun :=
        continuous_cfc_clm hs_comp (extFn f) A.continuous hspec_z (hext_cont f).continuousOn hsa }
  let alg2 : C(s, ℝ) →ₐ[ℝ] (FiberSpace →L[ℂ] FiberSpace) :=
    { toFun := fun f ↦ fiberwiseOp (fam f)
      map_one' := by
        have hfam : fam 1 = 1 := by
          ext1 z
          change cfc (extFn 1) (A z) = 1
          have h1 : Set.EqOn (extFn 1) (1 : ℝ → ℝ) (spectrum ℝ (A z)) := fun _ _ ↦ rfl
          rw [cfc_congr h1, cfc_one ..]
        rw [hfam, fiberwiseOp_one]
      map_mul' := fun f g ↦ by
        have hfam : fam (f * g) = fam f * fam g := by
          ext1 z
          change cfc (extFn (f * g)) (A z) = cfc (extFn f) (A z) * cfc (extFn g) (A z)
          exact cfc_mul ..
        rw [hfam, fiberwiseOp_mul]
      map_zero' := by
        have hfam : fam 0 = 0 := by
          ext1 z
          change cfc (extFn 0) (A z) = 0
          have h0 : Set.EqOn (extFn 0) (0 : ℝ → ℝ) (spectrum ℝ (A z)) := fun _ _ ↦ rfl
          rw [cfc_congr h0, cfc_zero ..]
        rw [hfam, fiberwiseOp_zero]
      map_add' := fun f g ↦ by
        have hfam : fam (f + g) = fam f + fam g := by
          ext1 z
          change cfc (extFn (f + g)) (A z) = cfc (extFn f) (A z) + cfc (extFn g) (A z)
          exact cfc_add ..
        rw [hfam, fiberwiseOp_add]
      commutes' := fun r ↦ by
        have hfam : fam (algebraMap ℝ C(s, ℝ) r) = (r : ℂ) • 1 := by
          ext1 z
          change cfc (extFn (algebraMap ℝ C(s, ℝ) r)) (A z) = (r : ℂ) • (1 : SeqL2 →L[ℂ] SeqL2)
          have hr : Set.EqOn (extFn (algebraMap ℝ C(s, ℝ) r)) (fun _ : ℝ ↦ r)
              (spectrum ℝ (A z)) := fun _ _ ↦ rfl
          rw [cfc_congr hr, cfc_const ..]
          ext1 v
          rw [smul_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
          exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r v).symm
        change fiberwiseOp (fam (algebraMap ℝ C(s, ℝ) r)) =
          algebraMap ℝ (FiberSpace →L[ℂ] FiberSpace) r
        rw [hfam, fiberwiseOp_smul, fiberwiseOp_one]
        ext1 Φ
        rw [smul_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
        exact RCLike.real_smul_eq_coe_smul (K := ℂ) r Φ }
  have halg1_cont : Continuous alg1 := by
    refine AddMonoidHomClass.continuous_of_bound alg1.toAddMonoidHom 1 fun f ↦ ?_
    rw [one_mul]
    exact norm_cfc_le (norm_nonneg f) fun x _ ↦ f.norm_coe_le_norm (proj x)
  have halg2_cont : Continuous alg2 := by
    refine AddMonoidHomClass.continuous_of_bound alg2.toAddMonoidHom 1 fun f ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun Φ ↦ ?_
    change ‖fiberwiseOp (fam f) Φ‖ ≤ ‖f‖ * ‖Φ‖
    have hnorm_fam : ‖fam f‖ ≤ ‖f‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro z
      exact norm_cfc_le (norm_nonneg f) fun x _ ↦ f.norm_coe_le_norm (proj x)
    exact ((fiberwiseOp (fam f)).le_opNorm Φ).trans
      (mul_le_mul_of_nonneg_right ((norm_fiberwiseOp_le (fam f)).trans hnorm_fam) (norm_nonneg Φ))
  have hX_poly : alg1 (Polynomial.toContinuousMapOnAlgHom s Polynomial.X) =
      alg2 (Polynomial.toContinuousMapOnAlgHom s Polynomial.X) := by
    have hpoly_eq : Polynomial.toContinuousMapOnAlgHom s Polynomial.X =
        ContinuousMap.restrict s (.id ℝ) := by
      ext x; simp
    rw [hpoly_eq]
    have h1 : Set.EqOn (extFn (.restrict s (.id ℝ))) id (spectrum ℝ (fiberwiseOp A)) :=
      fun x hx ↦ hproj_mem x (hspec_fiber hx)
    have h2 : fam (.restrict s (.id ℝ)) = A := by
      ext1 z
      change cfc (extFn (.restrict s (.id ℝ))) (A z) = A z
      have hz : Set.EqOn (extFn (.restrict s (.id ℝ))) id (spectrum ℝ (A z)) :=
        fun x hx ↦ hproj_mem x (hspec_z z hx)
      rw [cfc_congr hz, cfc_id ℝ (A z)]
    change cfc (extFn (.restrict s (.id ℝ))) (fiberwiseOp A) =
      fiberwiseOp (fam (.restrict s (.id ℝ)))
    rw [cfc_congr h1, cfc_id ℝ (fiberwiseOp A), h2]
  have heq_alg := ContinuousMap.algHom_ext_map_X halg1_cont halg2_cont hX_poly
  let f₀ : C(s, ℝ) := ContinuousMap.restrict s ⟨φ, hφ⟩
  have hcongr1 : Set.EqOn φ (extFn f₀) (spectrum ℝ (fiberwiseOp A)) := fun x hx ↦ by
    dsimp [extFn, f₀]; rw [hproj_mem x (hspec_fiber hx)]
  have hcongr2 : ∀ z, Set.EqOn φ (extFn f₀) (spectrum ℝ (A z)) := fun z x hx ↦ by
    dsimp [extFn, f₀]; rw [hproj_mem x (hspec_z z hx)]
  have hfun : alg1 f₀ = alg2 f₀ := DFunLike.congr_fun heq_alg f₀
  rw [cfc_congr hcongr1]
  change alg1 f₀ Ψ =ᵐ[unitCircleHaar] _
  rw [hfun]
  have halg2_f₀ : alg2 f₀ = fiberwiseOp (fam f₀) := rfl
  rw [halg2_f₀]
  filter_upwards [fiberwiseOp_coeFn (fam f₀) Ψ] with z hz
  rw [hz]
  change cfc (extFn f₀) (A z) (Ψ z) = cfc φ (A z) (Ψ z)
  rw [cfc_congr (hcongr2 z)]

private lemma inner_cfc_directIntegralAMO_origin (lam α : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (⟪fiberFourierBasis (0, 0),
      cfc φ (directIntegralAMO lam α 0) (fiberFourierBasis (0, 0))⟫_ℂ).re =
      ∫ t, φ t ∂(PaperLib.Dynamics.almostMathieuIDSMeasure lam α) := by
  have : Nontrivial SeqL2 := nontrivial_seqL2
  have hsa : ∀ z : AddCircle (1 : ℝ), IsSelfAdjoint (almostMathieuCircleFamily lam α 0 z) := by
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H t =>
      rw [almostMathieuCircleFamily_coe, PaperLib.Dynamics.almostMathieuOperator_def]
      exact PaperLib.Dynamics.isSelfAdjoint_qpSchrodingerOp α _ _
  have hfib := cfc_fiberwiseOp hsa hφ (fiberFourierBasis (0, 0))
  have h00 : fiberFourierBasis (0, 0) =ᵐ[unitCircleHaar]
      fun _ : AddCircle (1 : ℝ) ↦ (lp.single 2 (0 : ℤ) (1 : ℂ) : SeqL2) := by
    filter_upwards [fiberFourierBasis_coeFn (0, 0)] with z hz
    simpa using hz
  have hint :
      ⟪fiberFourierBasis (0, 0),
        cfc φ (directIntegralAMO lam α 0) (fiberFourierBasis (0, 0))⟫_ℂ =
      ∫ z : AddCircle (1 : ℝ),
        ⟪(lp.single 2 (0 : ℤ) (1 : ℂ) : SeqL2),
          cfc φ (almostMathieuCircleFamily lam α 0 z)
            (lp.single 2 (0 : ℤ) (1 : ℂ) : SeqL2)⟫_ℂ
        ∂unitCircleHaar := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h00, hfib] with z hz0 hzf
    rw [directIntegralAMO_def, hzf, hz0]
  rw [hint]
  have hre :
      (∫ z : AddCircle (1 : ℝ),
        ⟪(lp.single 2 (0 : ℤ) (1 : ℂ) : SeqL2),
          cfc φ (almostMathieuCircleFamily lam α 0 z)
            (lp.single 2 (0 : ℤ) (1 : ℂ) : SeqL2)⟫_ℂ
        ∂unitCircleHaar).re =
      ∫ z : AddCircle (1 : ℝ),
        (⟪(lp.single 2 (0 : ℤ) (1 : ℂ) : SeqL2),
          cfc φ (almostMathieuCircleFamily lam α 0 z)
            (lp.single 2 (0 : ℤ) (1 : ℂ) : SeqL2)⟫_ℂ).re
        ∂unitCircleHaar := by
    refine (Complex.reCLM.integral_comp_comm ?_).symm
    let R : ℝ := ‖almostMathieuCircleFamily lam α 0‖ + 1
    have hspec : ∀ z : AddCircle (1 : ℝ),
        spectrum ℝ (almostMathieuCircleFamily lam α 0 z) ⊆ Set.Icc (-R) R := fun z t ht ↦ by
      have hle := ((spectrum_norm_le_clm (hsa z) ht).trans
        ((almostMathieuCircleFamily lam α 0).norm_coe_le_norm z)).trans
        (by linarith : _ ≤ R)
      rw [Real.norm_eq_abs, abs_le] at hle
      exact ⟨by linarith, by linarith⟩
    exact Continuous.integrable_of_hasCompactSupport
      ((continuous_const (y := (lp.single 2 (0 : ℤ) (1 : ℂ) : SeqL2))).inner
        ((ContinuousLinearMap.apply ℂ _ (lp.single 2 (0 : ℤ) (1 : ℂ) : SeqL2)).continuous.comp
          (continuous_cfc_clm isCompact_Icc φ (almostMathieuCircleFamily lam α 0).continuous
            hspec hφ.continuousOn hsa)))
      (HasCompactSupport.of_compactSpace _)
  rw [hre, show unitCircleHaar = volume by
      simpa using (@AddCircle.volume_eq_smul_haarAddCircle (1 : ℝ) ⟨zero_lt_one⟩).symm,
    ← AddCircle.integral_preimage (T := (1 : ℝ)) 0, zero_add,
    ← integral_Icc_eq_integral_Ioc, PaperLib.Dynamics.almostMathieuIDSMeasure_def,
    PaperLib.Dynamics.integral_idsMeasure_of_continuous
      (PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) α hφ]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [almostMathieuCircleFamily_coe, zero_add, PaperLib.Dynamics.almostMathieuOperator_def]

/-- Aubry–André duality for Integrated Density of States (IDS) integrals (valid for all
$\alpha \in \mathbb{R}$ and all $\lambda \ne 0$):
$\int \varphi(t)\, dN_{\lambda, \alpha}(t) =
\int \varphi(\lambda t)\, dN_{\lambda^{-1}, \alpha}(t)$. -/
theorem integral_almostMathieuIDSMeasure_dual {lam : ℝ} (hlam : lam ≠ 0) (α : ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ t, φ t ∂(PaperLib.Dynamics.almostMathieuIDSMeasure lam α) =
      ∫ t, φ (lam * t) ∂(PaperLib.Dynamics.almostMathieuIDSMeasure lam⁻¹ α) := by
  have h1 := inner_cfc_directIntegralAMO_origin lam α hφ
  have h2 := inner_cfc_directIntegralAMO_origin lam⁻¹ α (φ := fun t : ℝ ↦ φ (lam * t))
    (hφ.comp (continuous_const.mul continuous_id))
  rw [← h1, ← h2]
  let U := aubryUnitaryIntertwiner α 0 0
  have hsa1 : IsSelfAdjoint (directIntegralAMO lam α 0) := isSelfAdjoint_directIntegralAMO lam α 0
  have hsa2 : IsSelfAdjoint (directIntegralAMO lam⁻¹ α 0) :=
    isSelfAdjoint_directIntegralAMO lam⁻¹ α 0
  have hmap : U.conjStarAlgEquiv (cfc φ (directIntegralAMO lam α 0)) =
      cfc φ (U.conjStarAlgEquiv (directIntegralAMO lam α 0)) :=
    StarAlgHom.map_cfc U.conjStarAlgEquiv.toStarAlgHom φ (directIntegralAMO lam α 0)
      hφ.continuousOn U.continuous_conjStarAlgEquiv hsa1
      (hsa1.map U.conjStarAlgEquiv.toStarAlgHom)
  have hcomp : cfc (fun t : ℝ ↦ φ (lam * t)) (directIntegralAMO lam⁻¹ α 0) =
      cfc φ ((lam : ℂ) • directIntegralAMO lam⁻¹ α 0) := by
    rw [show (lam : ℂ) • directIntegralAMO lam⁻¹ α 0 =
        lam • directIntegralAMO lam⁻¹ α 0 from
          (RCLike.real_smul_eq_coe_smul (K := ℂ) lam (directIntegralAMO lam⁻¹ α 0)).symm,
      ← cfc_const_mul_id lam (directIntegralAMO lam⁻¹ α 0)]
    exact cfc_comp' φ (lam * ·) (directIntegralAMO lam⁻¹ α 0)
      hφ.continuousOn (continuous_const.mul continuous_id).continuousOn
  have hvec : cfc φ (directIntegralAMO lam α 0) (fiberFourierBasis (0, 0)) =
      U.symm (cfc (fun t : ℝ ↦ φ (lam * t)) (directIntegralAMO lam⁻¹ α 0)
        (fiberFourierBasis (0, 0))) := by
    apply U.injective
    rw [U.apply_symm_apply, hcomp, ← aubryDuality_operator_intertwine hlam α 0 0, ← hmap,
      conjStarAlgEquiv_apply_eq_spec]
    have hu0 : U (fiberFourierBasis (0, 0)) = fiberFourierBasis (0, 0) :=
      aubryUnitaryIntertwiner_origin α 0 0
    nth_rw 2 [← hu0]
    rw [U.symm_apply_apply]
  rw [hvec, ← U.inner_map_map, aubryUnitaryIntertwiner_origin, U.apply_symm_apply]

/-- Pushforward measure identity for the Almost Mathieu IDS under Aubry–André duality:
for every $\lambda \ne 0$ and $\alpha \in \mathbb{R}$,
$(\lambda \cdot)_* dN_{\lambda^{-1}, \alpha} = dN_{\lambda, \alpha}$. -/
theorem map_almostMathieuIDSMeasure_dual {lam : ℝ} (hlam : lam ≠ 0) (α : ℝ) :
    Measure.map (fun t : ℝ ↦ lam * t) (PaperLib.Dynamics.almostMathieuIDSMeasure lam⁻¹ α) =
      PaperLib.Dynamics.almostMathieuIDSMeasure lam α := by
  have : IsProbabilityMeasure (PaperLib.Dynamics.almostMathieuIDSMeasure lam⁻¹ α) := by
    rw [PaperLib.Dynamics.almostMathieuIDSMeasure_def]
    exact PaperLib.Dynamics.isProbabilityMeasure_idsMeasure
      (PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam⁻¹) α
  have : IsProbabilityMeasure (PaperLib.Dynamics.almostMathieuIDSMeasure lam α) := by
    rw [PaperLib.Dynamics.almostMathieuIDSMeasure_def]
    exact PaperLib.Dynamics.isProbabilityMeasure_idsMeasure
      (PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam) α
  let μ₁ : Measure ℝ :=
    Measure.map (fun t : ℝ ↦ lam * t) (PaperLib.Dynamics.almostMathieuIDSMeasure lam⁻¹ α)
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable fun t : ℝ ↦ lam * t).aemeasurable).mpr inferInstance
  let μ₂ : Measure ℝ := PaperLib.Dynamics.almostMathieuIDSMeasure lam α
  change μ₁ = μ₂
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  dsimp only [μ₁, μ₂]
  have hf : AEStronglyMeasurable (fun x : ℝ ↦ f x)
      (Measure.map (fun t : ℝ ↦ lam * t) (PaperLib.Dynamics.almostMathieuIDSMeasure lam⁻¹ α)) :=
    f.continuous.aestronglyMeasurable
  rw [integral_map (by fun_prop : Measurable fun t : ℝ ↦ lam * t).aemeasurable hf]
  exact (integral_almostMathieuIDSMeasure_dual hlam α f.continuous).symm

/-- Aubry–André duality for the Integrated Density of States cumulative distribution function:
for $\lambda > 0$, $\alpha \in \mathbb{R}$, and $E \in \mathbb{R}$,
$N_{\lambda, \alpha}(E) = N_{\lambda^{-1}, \alpha}(\lambda^{-1} E)$. -/
theorem idsCDF_almostMathieu_dual {lam : ℝ} (hlam : 0 < lam) (α E : ℝ) :
    PaperLib.Dynamics.idsCDF α (PaperLib.Dynamics.almostMathieuPotentialFun lam) E =
      PaperLib.Dynamics.idsCDF α
        (PaperLib.Dynamics.almostMathieuPotentialFun lam⁻¹) (lam⁻¹ * E) := by
  rw [PaperLib.Dynamics.idsCDF_def, PaperLib.Dynamics.idsCDF_def,
    ← PaperLib.Dynamics.almostMathieuIDSMeasure_def,
    ← PaperLib.Dynamics.almostMathieuIDSMeasure_def,
    ← map_almostMathieuIDSMeasure_dual hlam.ne' α,
    Measure.real_def, Measure.real_def,
    Measure.map_apply (by fun_prop : Measurable fun t : ℝ ↦ lam * t) measurableSet_Iic]
  congr 2
  ext t
  simp only [mem_preimage, mem_Iic]
  exact (le_div_iff₀' hlam).symm.trans (by rw [div_eq_inv_mul])

/-! ### 2. Aubry–André Bloch-Wave / Eigenfunction-to-Cocycle Duality -/

/-- Analytic Bloch wave $f(z) = \sum_{n \in \mathbb{Z}} \psi_n e^{2\pi i n z}$ associated to a
sequence $\psi : \mathbb{Z} \to \mathbb{C}$. -/
noncomputable def blochWave (ψ : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, ψ n * Complex.exp (2 * Real.pi * Complex.I * n * z)

lemma blochWave_def (ψ : ℤ → ℂ) :
    blochWave ψ = fun z : ℂ ↦ ∑' n : ℤ, ψ n * Complex.exp (2 * Real.pi * Complex.I * n * z) := by
  rfl

lemma blochWave_apply (ψ : ℤ → ℂ) (z : ℂ) :
    blochWave ψ z = ∑' n : ℤ, ψ n * Complex.exp (2 * Real.pi * Complex.I * n * z) := by rfl

/-- $1$-periodicity of the Bloch wave $f(z + 1) = f(z)$. -/
theorem blochWave_add_one (ψ : ℤ → ℂ) (z : ℂ) : blochWave ψ (z + 1) = blochWave ψ z := by
  simp only [blochWave_apply]
  congr 1; ext n
  rw [show (2 : ℂ) * Real.pi * Complex.I * n * (z + 1) =
      2 * Real.pi * Complex.I * n * z + n * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_exp_two_pi_I_int_mul (n : ℤ) (w : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * n * w)‖ = Real.exp (-2 * Real.pi * n * w.im) := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * n * w =
      ((-2 * Real.pi * (n : ℝ) * w.im : ℝ) : ℂ) +
        ((2 * Real.pi * (n : ℝ) * w.re : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp,
    Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp,
    Complex.ofReal_re]

private lemma norm_blochTerm_le {η : ℝ} (ψ : ℤ → ℂ) (n : ℤ) {w : ℂ}
    (hw : w ∈ TransferCocycle.horizontalStrip η) :
    ‖ψ n * Complex.exp (2 * Real.pi * Complex.I * n * w)‖ ≤
      ‖ψ n‖ * Real.exp (2 * Real.pi * η * |(n : ℝ)|) := by
  rw [norm_mul, norm_exp_two_pi_I_int_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have h1 : -2 * Real.pi * (n : ℝ) * w.im ≤ 2 * Real.pi * |(n : ℝ)| * |w.im| := by
    calc -2 * Real.pi * (n : ℝ) * w.im
        ≤ |-2 * Real.pi * (n : ℝ) * w.im| := le_abs_self _
      _ = 2 * Real.pi * |(n : ℝ)| * |w.im| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
  have h2 : 2 * Real.pi * |(n : ℝ)| * |w.im| ≤ 2 * Real.pi * η * |(n : ℝ)| := by
    have him : |w.im| ≤ η := (TransferCocycle.mem_horizontalStrip.mp hw).le
    calc 2 * Real.pi * |(n : ℝ)| * |w.im|
        ≤ 2 * Real.pi * |(n : ℝ)| * η :=
          mul_le_mul_of_nonneg_left him (by positivity)
      _ = 2 * Real.pi * η * |(n : ℝ)| := by ring
  exact h1.trans h2

private lemma summable_blochTerm {ψ : ℤ → ℂ} {η : ℝ}
    (hsum : Summable (fun n : ℤ ↦ ‖ψ n‖ * Real.exp (2 * Real.pi * η * |(n : ℝ)|)))
    {w : ℂ} (hw : w ∈ TransferCocycle.horizontalStrip η) :
    Summable (fun n : ℤ ↦ ψ n * Complex.exp (2 * Real.pi * Complex.I * n * w)) :=
  Summable.of_norm_bounded hsum fun n ↦ norm_blochTerm_le ψ n hw

/-- Holomorphicity of the Bloch wave `blochWave ψ` on the horizontal strip
$|\mathrm{Im}\,z| < \eta$. -/
theorem differentiableOn_blochWave {ψ : ℤ → ℂ} {η : ℝ}
    (hsum : Summable (fun n : ℤ ↦ ‖ψ n‖ * Real.exp (2 * Real.pi * η * |(n : ℝ)|))) :
    DifferentiableOn ℂ (blochWave ψ) (TransferCocycle.horizontalStrip η) := by
  rw [blochWave_def]
  refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun n ↦ ?_)
    (TransferCocycle.isOpen_horizontalStrip η) (fun n w hw ↦ norm_blochTerm_le ψ n hw)
  exact ((differentiable_const _).mul
    (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id))).differentiableOn

/-- Analytic Bloch-wave vector
$u(z) = \begin{pmatrix} e^{2\pi i \theta} f(z) \\ f(z - \alpha) \end{pmatrix}$ in $\mathbb{C}^2$. -/
noncomputable def blochVector (ψ : ℤ → ℂ) (α θ : ℝ) (z : ℂ) : Fin 2 → ℂ :=
  ![Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ z, blochWave ψ (z - α)]

lemma blochVector_def (ψ : ℤ → ℂ) (α θ : ℝ) :
    blochVector ψ α θ = fun z : ℂ ↦
      ![Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ z, blochWave ψ (z - α)] := by rfl

lemma blochVector_apply (ψ : ℤ → ℂ) (α θ : ℝ) (z : ℂ) :
    blochVector ψ α θ z =
      ![Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ z, blochWave ψ (z - α)] := by rfl

/-- $1$-periodicity of the Bloch vector $u(z + 1) = u(z)$. -/
theorem blochVector_add_one (ψ : ℤ → ℂ) (α θ : ℝ) (z : ℂ) :
    blochVector ψ α θ (z + 1) = blochVector ψ α θ z := by
  simp only [blochVector_apply, blochWave_add_one, show z + 1 - (α : ℂ) = (z - α) + 1 by ring]

/-- Holomorphicity of `blochVector ψ α θ` on `TransferCocycle.horizontalStrip η`. -/
theorem differentiableOn_blochVector {ψ : ℤ → ℂ} {η : ℝ} (α θ : ℝ)
    (hsum : Summable (fun n : ℤ ↦ ‖ψ n‖ * Real.exp (2 * Real.pi * η * |(n : ℝ)|))) :
    DifferentiableOn ℂ (blochVector ψ α θ) (TransferCocycle.horizontalStrip η) := by
  rw [differentiableOn_pi]
  intro i
  fin_cases i
  · exact (differentiableOn_const _).mul (differentiableOn_blochWave hsum)
  · refine (differentiableOn_blochWave hsum).comp
      (differentiable_id.sub (differentiable_const _)).differentiableOn fun z hz ↦ ?_
    simpa [TransferCocycle.mem_horizontalStrip] using hz

private lemma blochTerm_cocycle_identity {lam : ℝ} (hlam : lam ≠ 0) {α θ E : ℝ} {ψ : SeqL2}
    (heig : PaperLib.Dynamics.almostMathieuOperator lam⁻¹ α θ ψ = ((lam⁻¹ * E : ℝ) : ℂ) • ψ)
    (z : ℂ) (n : ℤ) :
    (E : ℂ) * (ψ n * Complex.exp (2 * Real.pi * Complex.I * n * z)) =
      (((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * z)) *
        (ψ (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z)) +
      ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)) *
        (ψ (n - 1) * Complex.exp (2 * Real.pi * Complex.I * (n - 1) * z))) +
      (Complex.exp (2 * Real.pi * Complex.I * θ) *
        (ψ n * Complex.exp (2 * Real.pi * Complex.I * n * (z + α))) +
      Complex.exp (-2 * Real.pi * Complex.I * θ) *
        (ψ n * Complex.exp (2 * Real.pi * Complex.I * n * (z - α)))) := by
  have hn := congrArg (fun u : SeqL2 ↦ u n) heig
  simp only [PaperLib.Dynamics.almostMathieuOperator_def, PaperLib.Dynamics.qpSchrodingerOp_def,
    JacobiOperator.discreteSchrodinger_apply,
    PaperLib.Dynamics.qpPotential_apply
      (PaperLib.Dynamics.isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam⁻¹),
    PaperLib.Dynamics.almostMathieuPotentialFun_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at hn
  have hcos_re : ((2 * ((lam⁻¹ : ℝ) : ℂ) *
      Complex.cos (2 * Real.pi * ((θ + (n : ℝ) * α : ℝ) : ℂ))).re : ℂ) =
      ((lam⁻¹ : ℝ) : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (θ + (n : ℝ) * α)) +
        Complex.exp (2 * Real.pi * Complex.I * (-(θ + (n : ℝ) * α) : ℝ))) := by
    rw [show (2 : ℂ) * ((lam⁻¹ : ℝ) : ℂ) *
        Complex.cos (2 * Real.pi * ((θ + (n : ℝ) * α : ℝ) : ℂ)) =
        ((2 * lam⁻¹ * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) : ℝ) : ℂ) by
        rw [show (2 : ℂ) * Real.pi * ((θ + (n : ℝ) * α : ℝ) : ℂ) =
            ((2 * Real.pi * (θ + (n : ℝ) * α) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos]
        push_cast; ring,
      Complex.ofReal_re, two_mul_cos_two_pi_eq_spec lam⁻¹ (θ + (n : ℝ) * α)]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
  have hlamC : (lam : ℂ) * ((lam⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hlam, Complex.ofReal_one]
  have hmul := congrArg (fun c : ℂ ↦ (lam : ℂ) * c) hn
  rw [hcos_re] at hmul
  have hE_eq : (E : ℂ) * ψ n =
      (lam : ℂ) * ψ (n + 1) + (lam : ℂ) * ψ (n - 1) +
        (Complex.exp (2 * Real.pi * Complex.I * (θ + (n : ℝ) * α)) +
          Complex.exp (2 * Real.pi * Complex.I * (-(θ + (n : ℝ) * α) : ℝ))) * ψ n := by
    have hL : (lam : ℂ) * (((lam⁻¹ * E : ℝ) : ℂ) * ψ n) = (E : ℂ) * ψ n := by
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel_left₀ hlam]
    have hcos_mul : (lam : ℂ) * (((lam⁻¹ : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * (θ + (n : ℝ) * α)) +
          Complex.exp (2 * Real.pi * Complex.I * (-(θ + (n : ℝ) * α) : ℝ))) * ψ n) =
        (Complex.exp (2 * Real.pi * Complex.I * (θ + (n : ℝ) * α)) +
          Complex.exp (2 * Real.pi * Complex.I * (-(θ + (n : ℝ) * α) : ℝ))) * ψ n := by
      rw [← mul_assoc, ← mul_assoc, hlamC, one_mul]
    rw [hL, mul_add, mul_add, hcos_mul] at hmul
    rw [← hmul]
    ring
  have e1 : Complex.exp (-2 * Real.pi * Complex.I * z) *
      Complex.exp (2 * Real.pi * Complex.I * (n + 1 : ℤ) * z) =
      Complex.exp (2 * Real.pi * Complex.I * n * z) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (2 * Real.pi * Complex.I * z) *
      Complex.exp (2 * Real.pi * Complex.I * (n - 1 : ℤ) * z) =
      Complex.exp (2 * Real.pi * Complex.I * n * z) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : Complex.exp (2 * Real.pi * Complex.I * θ) *
      Complex.exp (2 * Real.pi * Complex.I * n * (z + α)) =
      Complex.exp (2 * Real.pi * Complex.I * (θ + (n : ℝ) * α)) *
        Complex.exp (2 * Real.pi * Complex.I * n * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have e4 : Complex.exp (-2 * Real.pi * Complex.I * θ) *
      Complex.exp (2 * Real.pi * Complex.I * n * (z - α)) =
      Complex.exp (2 * Real.pi * Complex.I * (-(θ + (n : ℝ) * α) : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * n * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have t1 : ((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * z)) *
      (ψ (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z)) =
      (lam : ℂ) * ψ (n + 1) * Complex.exp (2 * Real.pi * Complex.I * n * z) := by
    calc ((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * z)) *
          (ψ (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z))
        = (lam : ℂ) * ψ (n + 1) * (Complex.exp (-2 * Real.pi * Complex.I * z) *
            Complex.exp (2 * Real.pi * Complex.I * (n + 1 : ℤ) * z)) := by push_cast; ring
      _ = (lam : ℂ) * ψ (n + 1) * Complex.exp (2 * Real.pi * Complex.I * n * z) := by rw [e1]
  have t2 : ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)) *
      (ψ (n - 1) * Complex.exp (2 * Real.pi * Complex.I * (n - 1) * z)) =
      (lam : ℂ) * ψ (n - 1) * Complex.exp (2 * Real.pi * Complex.I * n * z) := by
    calc ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)) *
          (ψ (n - 1) * Complex.exp (2 * Real.pi * Complex.I * (n - 1) * z))
        = (lam : ℂ) * ψ (n - 1) * (Complex.exp (2 * Real.pi * Complex.I * z) *
            Complex.exp (2 * Real.pi * Complex.I * (n - 1 : ℤ) * z)) := by push_cast; ring
      _ = (lam : ℂ) * ψ (n - 1) * Complex.exp (2 * Real.pi * Complex.I * n * z) := by rw [e2]
  have t3 : Complex.exp (2 * Real.pi * Complex.I * θ) *
      (ψ n * Complex.exp (2 * Real.pi * Complex.I * n * (z + α))) =
      Complex.exp (2 * Real.pi * Complex.I * (θ + (n : ℝ) * α)) * ψ n *
        Complex.exp (2 * Real.pi * Complex.I * n * z) := by
    calc Complex.exp (2 * Real.pi * Complex.I * θ) *
          (ψ n * Complex.exp (2 * Real.pi * Complex.I * n * (z + α)))
        = ψ n * (Complex.exp (2 * Real.pi * Complex.I * θ) *
            Complex.exp (2 * Real.pi * Complex.I * n * (z + α))) := by ring
      _ = ψ n * (Complex.exp (2 * Real.pi * Complex.I * (θ + (n : ℝ) * α)) *
            Complex.exp (2 * Real.pi * Complex.I * n * z)) := by rw [e3]
      _ = _ := by ring
  have t4 : Complex.exp (-2 * Real.pi * Complex.I * θ) *
      (ψ n * Complex.exp (2 * Real.pi * Complex.I * n * (z - α))) =
      Complex.exp (2 * Real.pi * Complex.I * (-(θ + (n : ℝ) * α) : ℝ)) * ψ n *
        Complex.exp (2 * Real.pi * Complex.I * n * z) := by
    calc Complex.exp (-2 * Real.pi * Complex.I * θ) *
          (ψ n * Complex.exp (2 * Real.pi * Complex.I * n * (z - α)))
        = ψ n * (Complex.exp (-2 * Real.pi * Complex.I * θ) *
            Complex.exp (2 * Real.pi * Complex.I * n * (z - α))) := by ring
      _ = ψ n * (Complex.exp (2 * Real.pi * Complex.I * (-(θ + (n : ℝ) * α) : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * n * z)) := by rw [e4]
      _ = _ := by ring
  rw [t1, t2, t3, t4, ← mul_assoc (E : ℂ), hE_eq]
  ring

private lemma blochWave_eigen_eq {lam : ℝ} (hlam : lam ≠ 0) {α θ E η : ℝ} {ψ : SeqL2}
    (hsum : Summable (fun n : ℤ ↦ ‖ψ n‖ * Real.exp (2 * Real.pi * η * |(n : ℝ)|)))
    (heig : PaperLib.Dynamics.almostMathieuOperator lam⁻¹ α θ ψ = ((lam⁻¹ * E : ℝ) : ℂ) • ψ)
    {z : ℂ} (hz : z ∈ TransferCocycle.horizontalStrip η) :
    (E : ℂ) * blochWave ψ z =
      PaperLib.Dynamics.almostMathieuPotentialFun lam z * blochWave ψ z +
        (Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ (z + α) +
          Complex.exp (-2 * Real.pi * Complex.I * θ) * blochWave ψ (z - α)) := by
  have hz_sub : z - (α : ℂ) ∈ TransferCocycle.horizontalStrip η := by
    simpa [TransferCocycle.mem_horizontalStrip] using hz
  have hz_add : z + (α : ℂ) ∈ TransferCocycle.horizontalStrip η := by
    simpa [TransferCocycle.mem_horizontalStrip] using hz
  have h0 : HasSum (fun n : ℤ ↦ ψ n * Complex.exp (2 * Real.pi * Complex.I * n * z))
      (blochWave ψ z) := by
    rw [blochWave_apply]; exact (summable_blochTerm hsum hz).hasSum
  have hplus : HasSum (fun n : ℤ ↦ ψ n * Complex.exp (2 * Real.pi * Complex.I * n * (z + α)))
      (blochWave ψ (z + α)) := by
    rw [blochWave_apply]; exact (summable_blochTerm hsum hz_add).hasSum
  have hminus : HasSum (fun n : ℤ ↦ ψ n * Complex.exp (2 * Real.pi * Complex.I * n * (z - α)))
      (blochWave ψ (z - α)) := by
    rw [blochWave_apply]; exact (summable_blochTerm hsum hz_sub).hasSum
  have hcast_p :
      ((fun n : ℤ ↦ ψ n * Complex.exp (2 * Real.pi * Complex.I * n * z)) ∘
        ⇑(Equiv.addRight (1 : ℤ))) =
      fun n : ℤ ↦ ψ (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z) := by
    ext n
    have h1 : (Equiv.addRight (1 : ℤ)) n = n + 1 := rfl
    simp only [Function.comp_apply, h1, Int.cast_add, Int.cast_one]
  have hcast_m :
      ((fun n : ℤ ↦ ψ n * Complex.exp (2 * Real.pi * Complex.I * n * z)) ∘
        ⇑(Equiv.subRight (1 : ℤ))) =
      fun n : ℤ ↦ ψ (n - 1) * Complex.exp (2 * Real.pi * Complex.I * (n - 1) * z) := by
    ext n
    have h1 : (Equiv.subRight (1 : ℤ)) n = n - 1 := rfl
    simp only [Function.comp_apply, h1, Int.cast_sub, Int.cast_one]
  have hp : HasSum
      (fun n : ℤ ↦ ψ (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z))
      (blochWave ψ z) := hcast_p ▸ ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h0)
  have hm : HasSum
      (fun n : ℤ ↦ ψ (n - 1) * Complex.exp (2 * Real.pi * Complex.I * (n - 1) * z))
      (blochWave ψ z) := hcast_m ▸ ((Equiv.subRight (1 : ℤ)).hasSum_iff.mpr h0)
  have hmul_smul : ∀ (c : ℂ) {g : ℤ → ℂ} {l : ℂ},
      HasSum g l → HasSum (fun n ↦ c * g n) (c * l) := fun c g l h ↦ by
    simpa only [smul_eq_mul] using h.const_smul c
  have h_id :
      (fun n : ℤ ↦ (E : ℂ) * (ψ n * Complex.exp (2 * Real.pi * Complex.I * n * z))) =
      fun n : ℤ ↦
        (((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * z)) *
          (ψ (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * z)) +
        ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)) *
          (ψ (n - 1) * Complex.exp (2 * Real.pi * Complex.I * (n - 1) * z))) +
        (Complex.exp (2 * Real.pi * Complex.I * θ) *
          (ψ n * Complex.exp (2 * Real.pi * Complex.I * n * (z + α))) +
        Complex.exp (-2 * Real.pi * Complex.I * θ) *
          (ψ n * Complex.exp (2 * Real.pi * Complex.I * n * (z - α)))) :=
    funext (blochTerm_cocycle_identity hlam heig z)
  have hL := h_id ▸ hmul_smul (E : ℂ) h0
  have hR := ((hmul_smul ((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * z)) hp).add
      (hmul_smul ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)) hm)).add
    ((hmul_smul (Complex.exp (2 * Real.pi * Complex.I * θ)) hplus).add
      (hmul_smul (Complex.exp (-2 * Real.pi * Complex.I * θ)) hminus))
  have hpot : ((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * z)) * blochWave ψ z +
      ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)) * blochWave ψ z =
      PaperLib.Dynamics.almostMathieuPotentialFun lam z * blochWave ψ z := by
    rw [PaperLib.Dynamics.almostMathieuPotentialFun_apply, Complex.cos]
    have e_pos : Complex.exp (2 * Real.pi * z * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * z) := by congr 1; ring
    have e_neg : Complex.exp (-(2 * Real.pi * z) * Complex.I) =
        Complex.exp (-2 * Real.pi * Complex.I * z) := by congr 1; ring
    simp only [e_pos, e_neg]
    ring
  rw [hL.unique hR, hpot]

/-- Aubry–André Bloch-wave cocycle theorem: if $\lambda \ne 0$ and $\psi \in \ell^2(\mathbb{Z})$
satisfies $\sum_{n \in \mathbb{Z}} e^{2\pi \eta |n|} |\psi_n| < \infty$ and
$H_{\lambda^{-1}, \alpha, \theta} \psi = \lambda^{-1} E \psi$, then the analytic Bloch vector
$u(z) = \begin{pmatrix} e^{2\pi i \theta} f(z) \\ f(z - \alpha) \end{pmatrix}$ satisfies the
transfer cocycle equation $A_{\lambda, E}(z) u(z) = e^{2\pi i \theta} u(z + \alpha)$ for all
$z$ in the strip $|\mathrm{Im}\,z| < \eta$. -/
theorem blochVector_cocycle_eq {lam : ℝ} (hlam : lam ≠ 0) {α θ E η : ℝ} {ψ : SeqL2}
    (hsum : Summable (fun n : ℤ ↦ ‖ψ n‖ * Real.exp (2 * Real.pi * η * |(n : ℝ)|)))
    (heig : PaperLib.Dynamics.almostMathieuOperator lam⁻¹ α θ ψ = ((lam⁻¹ * E : ℝ) : ℂ) • ψ)
    {z : ℂ} (hz : z ∈ TransferCocycle.horizontalStrip η) :
    (PaperLib.Dynamics.almostMathieuCocycle lam E z : Matrix (Fin 2) (Fin 2) ℂ).mulVec
        (blochVector ψ α θ z) =
      Complex.exp (2 * Real.pi * Complex.I * θ) • blochVector ψ α θ (z + α) := by
  have hsum_eq := blochWave_eigen_eq hlam hsum heig hz
  have hmat : (PaperLib.Dynamics.almostMathieuCocycle lam E z : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(E : ℂ) - PaperLib.Dynamics.almostMathieuPotentialFun lam z, -1], ![1, 0]] :=
    by rw [PaperLib.Dynamics.almostMathieuCocycle_def, PaperLib.Dynamics.coe_qpSchrodingerCocycle]
  rw [hmat]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      blochVector_apply, Pi.smul_apply, smul_eq_mul]
    have hexp_th : Complex.exp (2 * Real.pi * Complex.I * θ) *
        Complex.exp (-2 * Real.pi * Complex.I * θ) = 1 := by
      rw [← Complex.exp_add,
        show (2 : ℂ) * Real.pi * Complex.I * θ + (-2 * Real.pi * Complex.I * θ) = 0 by ring,
        Complex.exp_zero]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * θ) * ((E : ℂ) * blochWave ψ z) =
        PaperLib.Dynamics.almostMathieuPotentialFun lam z *
          (Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ z) +
        Complex.exp (2 * Real.pi * Complex.I * θ) *
          (Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ (z + α)) +
        blochWave ψ (z - α) := by
      calc Complex.exp (2 * Real.pi * Complex.I * θ) * ((E : ℂ) * blochWave ψ z)
          = Complex.exp (2 * Real.pi * Complex.I * θ) *
              (PaperLib.Dynamics.almostMathieuPotentialFun lam z * blochWave ψ z +
                (Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ (z + α) +
                  Complex.exp (-2 * Real.pi * Complex.I * θ) * blochWave ψ (z - α))) := by
              rw [hsum_eq]
        _ = PaperLib.Dynamics.almostMathieuPotentialFun lam z *
              (Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ z) +
            Complex.exp (2 * Real.pi * Complex.I * θ) *
              (Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ (z + α)) +
            (Complex.exp (2 * Real.pi * Complex.I * θ) *
              Complex.exp (-2 * Real.pi * Complex.I * θ)) * blochWave ψ (z - α) := by ring
        _ = _ := by rw [hexp_th, one_mul]
    calc ((E : ℂ) - PaperLib.Dynamics.almostMathieuPotentialFun lam z) *
          (Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ z) +
        (-1) * blochWave ψ (z - α)
        = Complex.exp (2 * Real.pi * Complex.I * θ) * ((E : ℂ) * blochWave ψ z) -
          PaperLib.Dynamics.almostMathieuPotentialFun lam z *
            (Complex.exp (2 * Real.pi * Complex.I * θ) * blochWave ψ z) -
          blochWave ψ (z - α) := by ring
      _ = _ := by rw [h1]; ring
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      blochVector_apply, Pi.smul_apply, smul_eq_mul,
      show (z + (α : ℂ)) - (α : ℂ) = z by ring]
    ring

private lemma blochWave_eq_zero_imp {ψ : ℤ → ℂ}
    (hsum : Summable (fun n : ℤ ↦ ‖ψ n‖))
    (hzero : ∀ x : ℝ, blochWave ψ x = 0) : ψ = 0 := by
  let termC : ℤ → C(AddCircle (1 : ℝ), ℂ) := fun n ↦ ψ n • fourier (T := (1 : ℝ)) n
  have hsumC : Summable termC := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum)
    rw [norm_smul, fourier_norm, mul_one]
  let G : C(AddCircle (1 : ℝ), ℂ) := ∑' n : ℤ, termC n
  have hG_zero : G = 0 := by
    ext z
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      have hev := (hsumC.hasSum.map (ContinuousMap.evalCLM ℂ (x : AddCircle (1 : ℝ)))
        (ContinuousMap.evalCLM ℂ (x : AddCircle (1 : ℝ))).continuous).tsum_eq
      simp only [Function.comp_apply] at hev
      dsimp only [G]
      change ContinuousMap.evalCLM ℂ (x : AddCircle (1 : ℝ)) (∑' n : ℤ, termC n) = 0
      rw [← hev]
      have hterm_eq : ∀ n : ℤ,
          ContinuousMap.evalCLM ℂ (x : AddCircle (1 : ℝ)) (termC n) =
            ψ n * Complex.exp (2 * Real.pi * Complex.I * n * x) := fun n ↦ by
        simp [termC]
      simp_rw [hterm_eq]
      exact hzero x
  have hL2 : HasSum (fun n : ℤ ↦ ψ n • @fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n)
      (0 : UnitCircleL2) := by
    have hmap := hsumC.hasSum.map (ContinuousMap.toLp 2 unitCircleHaar ℂ)
      (ContinuousMap.toLp 2 unitCircleHaar ℂ).continuous
    rw [show (∑' n : ℤ, termC n) = G from rfl, hG_zero, map_zero] at hmap
    have hterm_lp : (fun n : ℤ ↦ ContinuousMap.toLp 2 unitCircleHaar ℂ (termC n)) =
        fun n : ℤ ↦ ψ n • @fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n := funext fun n ↦ by
      dsimp [termC]
      rw [map_smul]
      congr 1
      refine Lp.ext_iff.mpr ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := unitCircleHaar) (𝕜 := ℂ)
          (fourier (T := (1 : ℝ)) n),
        coeFn_fourierLp (T := (1 : ℝ)) 2 n] with z h1 h2
      rw [h1, coe_fourierBasis, h2]
    rwa [← hterm_lp]
  ext k
  let evalCoord : SeqL2 →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ u k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun u ↦ (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u k).trans
        (one_mul _).symm.le
  let reprCLM :=
    (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩).repr.toLinearIsometry.toContinuousLinearMap
  have hk := ((hL2.map reprCLM reprCLM.continuous).map evalCoord evalCoord.continuous).tsum_eq
  have hsingle : ∀ n : ℤ,
      evalCoord (reprCLM (ψ n • @fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n)) =
      if n = k then ψ k else 0 := fun n ↦ by
    change ((@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩).repr
      (ψ n • @fourierBasis (1 : ℝ) ⟨zero_lt_one⟩ n)) k = _
    rw [map_smul, HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply, Pi.single_apply]
    by_cases h : n = k
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [Function.comp_apply, map_zero] at hk
  simp_rw [hsingle, tsum_ite_eq] at hk
  simpa using hk

/-- Exponentially localized eigenfunction duality: if $\lambda \ne 0$ and
$\psi \in \ell^2(\mathbb{Z})$ is an exponentially decaying eigenvector of
$H_{\lambda^{-1}, \alpha, \theta}$ at energy $\lambda^{-1} E$, then there exists $\eta > 0$ such
that the Bloch vector `blochVector ψ α θ` is holomorphic and $1$-periodic on `horizontalStrip η`,
non-identically-zero on $\mathbb{R}$, and satisfies
$A_{\lambda, E}(z) u(z) = e^{2\pi i \theta} u(z + \alpha)$ on `horizontalStrip η`. -/
theorem exists_blochVector_of_isExponentiallyDecayingEigenvec {lam : ℝ} (hlam : lam ≠ 0)
    {α θ E : ℝ} {ψ : SeqL2}
    (heig : PaperLib.Dynamics.IsExponentiallyDecayingEigenvec
      (PaperLib.Dynamics.almostMathieuOperator lam⁻¹ α θ) (lam⁻¹ * E) ψ) :
    ∃ η > 0,
      DifferentiableOn ℂ (blochVector ψ α θ) (TransferCocycle.horizontalStrip η) ∧
      (∀ z ∈ TransferCocycle.horizontalStrip η,
        blochVector ψ α θ (z + 1) = blochVector ψ α θ z) ∧
      (∃ x : ℝ, blochVector ψ α θ x ≠ 0) ∧
      ∀ z ∈ TransferCocycle.horizontalStrip η,
        (PaperLib.Dynamics.almostMathieuCocycle lam E z : Matrix (Fin 2) (Fin 2) ℂ).mulVec
            (blochVector ψ α θ z) =
          Complex.exp (2 * Real.pi * Complex.I * θ) • blochVector ψ α θ (z + α) := by
  rcases (PaperLib.Dynamics.isExponentiallyDecayingEigenvec_iff.mp heig) with
    ⟨hψ_ne, heig_eq, C, hC, γ, hγ, hdecay⟩
  let η : ℝ := γ / (4 * Real.pi)
  have hη : 0 < η := div_pos hγ (by positivity)
  have hsum : Summable (fun n : ℤ ↦ ‖ψ n‖ * Real.exp (2 * Real.pi * η * |(n : ℝ)|)) := by
    have hgeom : Summable (fun n : ℤ ↦ C * (Real.exp (-(γ / 2))) ^ n.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hg : Summable (fun n : ℕ ↦ (Real.exp (-(γ / 2))) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith))
      exact ⟨hg.const_smul C, by simpa using hg.const_smul C⟩
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
    have hη_eq : -γ + 2 * Real.pi * η = -(γ / 2) := by
      dsimp [η]; field_simp; ring
    have habs_eq : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    calc ‖ψ n‖ * Real.exp (2 * Real.pi * η * |(n : ℝ)|)
        ≤ (C * Real.exp (-γ * |(n : ℝ)|)) * Real.exp (2 * Real.pi * η * |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_right (hdecay n) (Real.exp_pos _).le
      _ = C * Real.exp ((-γ + 2 * Real.pi * η) * |(n : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ = C * Real.exp (-(γ / 2) * (n.natAbs : ℝ)) := by rw [hη_eq, habs_eq]
      _ = C * (Real.exp (-(γ / 2))) ^ n.natAbs := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hsum_plain : Summable (fun n : ℤ ↦ ‖ψ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))) hsum
  refine ⟨η, hη, differentiableOn_blochVector α θ hsum,
    fun z _ ↦ blochVector_add_one ψ α θ z, ?_,
    fun z hz ↦ blochVector_cocycle_eq hlam hsum heig_eq hz⟩
  by_contra hzero
  push Not at hzero
  have hwave_zero : ∀ x : ℝ, blochWave ψ x = 0 := fun x ↦ by
    have h := congrArg (fun v : Fin 2 → ℂ ↦ v 1) (hzero (x + α))
    simpa [blochVector_apply] using h
  exact hψ_ne (lp.ext (funext (congrFun (blochWave_eq_zero_imp hsum_plain hwave_zero))))

end PaperLib.Dynamics.AvilaHochmanCore
