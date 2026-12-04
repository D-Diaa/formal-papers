module

public import PaperLib.Analysis.HeisenbergHeat.Group
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Frequency-Localized Gaussian Twisted Kernels on the Heisenberg Group

This module constructs frequency-localized Gaussian twisted kernels on the 3-dimensional real
Heisenberg group `HeisenbergGroupN 1` and establishes their integrability, involution symmetry,
and central Fourier slice inversion under standard Lean axioms.

## Main declarations

- `PaperLib.HeisenbergGroupN.measurableEquivRealTriple`,
  `PaperLib.HeisenbergGroupN.integral_heisenbergOne_eq_prod`
- `PaperLib.HeisenbergGroupN.norm_integral_mul_cexp_le_ibp`,
  `PaperLib.HeisenbergGroupN.fourier_inversion_angular`
- `PaperLib.HeisenbergGroupN.IsCompactAwayFromZero`,
  `PaperLib.HeisenbergGroupN.gaussianTwistedKernel`,
  `PaperLib.HeisenbergGroupN.gaussianTwistedKernel_def`
- `PaperLib.HeisenbergGroupN.continuous_gaussianTwistedKernel`,
  `PaperLib.HeisenbergGroupN.exists_bound_norm_gaussianTwistedKernel`,
  `PaperLib.HeisenbergGroupN.integrable_gaussianTwistedKernel`,
  `PaperLib.HeisenbergGroupN.integral_gaussianTwistedKernel_mul_cexp`
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

namespace PaperLib.HeisenbergGroupN

open _root_.HeisenbergGroupN

/-! ### 1. Coordinate Equivalence and Fourier Integration by Parts -/

/-- Measure-preserving measurable equivalence `HeisenbergGroupN 1 ≃ᵐ ℝ × ℝ × ℝ` sending
`(x, y, τ)` to `(x 0, y 0, τ)`. -/
noncomputable def measurableEquivRealTriple : HeisenbergGroupN 1 ≃ᵐ ℝ × ℝ × ℝ :=
  measurableEquivProd.trans <|
    ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)).prodCongr
      (((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)).prodCongr (MeasurableEquiv.refl ℝ))

/-- Evaluation of `measurableEquivRealTriple` on a group element `(x, y, τ)`. -/
theorem measurableEquivRealTriple_apply (η : HeisenbergGroupN 1) :
    measurableEquivRealTriple η = (η.x 0, η.y 0, η.τ) := (rfl)

/-- Evaluation of `measurableEquivRealTriple.symm` on a coordinate triple `(x, y, τ)`. -/
theorem measurableEquivRealTriple_symm_apply (p : ℝ × ℝ × ℝ) :
    measurableEquivRealTriple.symm p =
      ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ := by
  ext i
  · fin_cases i
    exact (PiLp.single_eq_same (p := 2) (β := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) p.1).symm
  · fin_cases i
    exact (PiLp.single_eq_same (p := 2) (β := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) p.2.1).symm
  · rfl

private theorem measurePreserving_eucOne :
    MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ))
      volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- The coordinate equivalence `measurableEquivRealTriple` preserves Lebesgue Haar measure. -/
theorem measurePreserving_measurableEquivRealTriple :
    MeasurePreserving measurableEquivRealTriple
      (volume : Measure (HeisenbergGroupN 1)) volume := by
  have hprod : MeasurePreserving (measurableEquivProd (n := 1)) volume volume := by
    refine ⟨measurableEquivProd.measurable, ?_⟩
    rw [volume_def, Measure.map_map measurableEquivProd.measurable
      measurableEquivProd.symm.measurable]
    simp
  exact (measurePreserving_eucOne.prod
    (measurePreserving_eucOne.prod (MeasurePreserving.id volume))).comp hprod

/-- The Lebesgue Haar measure on `HeisenbergGroupN 1` is `σ`-finite. -/
theorem sigmaFinite_volume_heisenbergOne :
    SigmaFinite (volume : Measure (HeisenbergGroupN 1)) := by
  have h := measurePreserving_measurableEquivRealTriple.symm
  rw [← h.map_eq]
  exact MeasurableEquiv.sigmaFinite_map measurableEquivRealTriple.symm

/-- Rewrites Bochner integrals over `HeisenbergGroupN 1` as integrals over `ℝ × ℝ × ℝ`. -/
theorem integral_heisenbergOne_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : HeisenbergGroupN 1 → E) :
    ∫ η : HeisenbergGroupN 1, f η =
      ∫ p : ℝ × ℝ × ℝ,
        f ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ := by
  have h1 : ∫ η : HeisenbergGroupN 1, f η =
      ∫ p : ℝ × ℝ × ℝ, f (measurableEquivRealTriple.symm p) := by
    rw [← measurePreserving_measurableEquivRealTriple.integral_comp'
      (fun p : ℝ × ℝ × ℝ ↦ f (measurableEquivRealTriple.symm p))]
    simp
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [measurableEquivRealTriple_symm_apply]

private lemma hasCompactSupport_of_deriv {f f' : ℝ → ℂ} (hf : HasCompactSupport f)
    (hd : ∀ x, HasDerivAt f (f' x) x) : HasCompactSupport f' := by
  refine hf.of_isClosed_subset (isClosed_tsupport f') (closure_minimal ?_ (isClosed_tsupport f))
  intro x hx
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hd0 : HasDerivAt f 0 x := (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hzero
  exact hx ((hd x).unique hd0)

/-- Second-order integration-by-parts decay bound for the angular Fourier transform of a compactly
supported $C^2$ function `h : ℝ → ℂ`. -/
theorem norm_integral_mul_cexp_le_ibp
    {h h' h'' : ℝ → ℂ} (hh : HasCompactSupport h)
    (hd1 : ∀ x, HasDerivAt h (h' x) x) (hd2 : ∀ x, HasDerivAt h' (h'' x) x)
    (hc : Continuous h) (hc' : Continuous h') (hc'' : Continuous h'') (τ : ℝ) :
    ‖∫ lam : ℝ, h lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)‖ ≤
      (1 + τ ^ 2)⁻¹ * ((∫ lam : ℝ, ‖h lam‖) + ∫ lam : ℝ, ‖h'' lam‖) := by
  have hts_h' : HasCompactSupport h' := hasCompactSupport_of_deriv hh hd1
  have hts_h'' : HasCompactSupport h'' := hasCompactSupport_of_deriv hts_h' hd2
  let e : ℝ → ℂ := fun lam ↦ Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)
  have hde : ∀ lam : ℝ, HasDerivAt e ((-(τ : ℂ) * Complex.I) * e lam) lam := by
    intro lam
    have h1 : HasDerivAt (fun x : ℝ ↦ -((x * τ : ℝ) : ℂ) * Complex.I)
        (-(τ : ℂ) * Complex.I) lam := by
      have hmul : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 lam := Complex.ofRealCLM.hasDerivAt
      convert (hmul.mul_const (-(τ : ℂ) * Complex.I)) using 1
      · ext x; push_cast; ring
      · ring
    simpa [e, mul_comm] using h1.cexp
  have he_cont : Continuous e := by fun_prop
  have he_norm : ∀ lam : ℝ, ‖e lam‖ = 1 := fun lam ↦ by
    simpa [e, mul_comm] using Complex.norm_exp_ofReal_mul_I (-(lam * τ))
  have hint_h : Integrable (fun lam ↦ h lam * e lam) :=
    (hc.mul he_cont).integrable_of_hasCompactSupport hh.mul_right
  have hint_h' : Integrable (fun lam ↦ h' lam * e lam) :=
    (hc'.mul he_cont).integrable_of_hasCompactSupport hts_h'.mul_right
  have hint_h'' : Integrable (fun lam ↦ h'' lam * e lam) :=
    (hc''.mul he_cont).integrable_of_hasCompactSupport hts_h''.mul_right
  have hibp1 : (-(τ : ℂ) * Complex.I) * (∫ lam : ℝ, h lam * e lam) =
      -∫ lam : ℝ, h' lam * e lam := by
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := h) (v := e) (u' := h') (v' := fun lam ↦ (-(τ : ℂ) * Complex.I) * e lam)
      (fun x _ ↦ hd1 x) (fun x _ ↦ hde x)
      (by simpa [Pi.mul_def, mul_left_comm] using hint_h.const_mul (-(τ : ℂ) * Complex.I))
      (by simpa [Pi.mul_def] using hint_h')
      (by simpa [Pi.mul_def] using hint_h)
    have hlhs : ∫ lam : ℝ, h lam * ((-(τ : ℂ) * Complex.I) * e lam) =
        (-(τ : ℂ) * Complex.I) * ∫ lam : ℝ, h lam * e lam := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun lam ↦ by dsimp only; ring)
    rw [← hlhs]
    exact hibp
  have hibp2 : (-(τ : ℂ) * Complex.I) * (∫ lam : ℝ, h' lam * e lam) =
      -∫ lam : ℝ, h'' lam * e lam := by
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := h') (v := e) (u' := h'') (v' := fun lam ↦ (-(τ : ℂ) * Complex.I) * e lam)
      (fun x _ ↦ hd2 x) (fun x _ ↦ hde x)
      (by simpa [Pi.mul_def, mul_left_comm] using hint_h'.const_mul (-(τ : ℂ) * Complex.I))
      (by simpa [Pi.mul_def] using hint_h'')
      (by simpa [Pi.mul_def] using hint_h')
    have hlhs : ∫ lam : ℝ, h' lam * ((-(τ : ℂ) * Complex.I) * e lam) =
        (-(τ : ℂ) * Complex.I) * ∫ lam : ℝ, h' lam * e lam := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun lam ↦ by dsimp only; ring)
    rw [← hlhs]
    exact hibp
  have hsq : (-((τ ^ 2 : ℝ) : ℂ)) * (∫ lam : ℝ, h lam * e lam) =
      ∫ lam : ℝ, h'' lam * e lam := by
    have h1 := congrArg (fun z ↦ (-(τ : ℂ) * Complex.I) * z) hibp1
    rw [mul_neg, hibp2, neg_neg, ← mul_assoc] at h1
    have hcoef : (-(τ : ℂ) * Complex.I) * (-(τ : ℂ) * Complex.I) = -((τ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    rwa [hcoef] at h1
  have hb0 : ‖∫ lam : ℝ, h lam * e lam‖ ≤ ∫ lam : ℝ, ‖h lam‖ := by
    calc ‖∫ lam : ℝ, h lam * e lam‖
        ≤ ∫ lam : ℝ, ‖h lam * e lam‖ := norm_integral_le_integral_norm _
      _ = ∫ lam : ℝ, ‖h lam‖ := by
          refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
          dsimp only; rw [norm_mul, he_norm, mul_one]
  have hb2 : τ ^ 2 * ‖∫ lam : ℝ, h lam * e lam‖ ≤ ∫ lam : ℝ, ‖h'' lam‖ := by
    have hnorm := congrArg norm hsq
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg τ)] at hnorm
    calc τ ^ 2 * ‖∫ lam : ℝ, h lam * e lam‖
        = ‖∫ lam : ℝ, h'' lam * e lam‖ := hnorm
      _ ≤ ∫ lam : ℝ, ‖h'' lam * e lam‖ := norm_integral_le_integral_norm _
      _ = ∫ lam : ℝ, ‖h'' lam‖ := by
          refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
          dsimp only; rw [norm_mul, he_norm, mul_one]
  have hpos : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀' hpos]
  linarith

/-- Angular-frequency Fourier inversion on $\mathbb{R}$ for compactly supported $C^\infty$
functions. -/
theorem fourier_inversion_angular {f : ℝ → ℂ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) (lam : ℝ) :
    ∫ τ : ℝ, (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ μ : ℝ, f μ * Complex.exp (-((μ * τ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((lam * τ : ℝ) : ℂ) * Complex.I) = f lam := by
  have hf_cont : Continuous f := hf_cd.continuous
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hf1_cd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf_cd).2
  have hf2_cd : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hf1_cd).2
  have hd1 : ∀ x, HasDerivAt f (deriv f x) x := fun x ↦
    ((contDiff_infty_iff_deriv.mp hf_cd).1 x).hasDerivAt
  have hd2 : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x ↦
    ((contDiff_infty_iff_deriv.mp hf1_cd).1 x).hasDerivAt
  have hF_eq : ∀ w : ℝ, FourierTransform.fourier f w =
      ∫ μ : ℝ, f μ * Complex.exp (-((μ * (2 * Real.pi * w) : ℝ) : ℂ) * Complex.I) := fun w ↦ by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 1; congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  have hF_cont : Continuous (FourierTransform.fourier f) := by
    have h1 : (FourierTransform.fourier f) = fun w : ℝ ↦
        ∫ μ : ℝ, f μ * Complex.exp (-((μ * (2 * Real.pi * w) : ℝ) : ℂ) * Complex.I) :=
      funext hF_eq
    rw [h1]
    refine continuous_of_dominated (bound := fun μ : ℝ ↦ ‖f μ‖) ?_ ?_ hf_int.norm ?_
    · intro w; exact (hf_cont.mul (by fun_prop)).aestronglyMeasurable
    · intro w; refine Eventually.of_forall fun μ ↦ ?_
      rw [norm_mul, show ‖Complex.exp (-((μ * (2 * Real.pi * w) : ℝ) : ℂ) * Complex.I)‖ = 1 by
        simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (-(μ * (2 * Real.pi * w))), mul_one]
    · exact Eventually.of_forall fun μ ↦ by fun_prop
  have hF_int : Integrable (FourierTransform.fourier f) volume := by
    let C : ℝ := (∫ μ : ℝ, ‖f μ‖) + ∫ μ : ℝ, ‖deriv (deriv f) μ‖
    have hdom : Integrable (fun w : ℝ ↦ C * (1 + (2 * Real.pi * w) ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul C
    refine hdom.mono' hF_cont.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
    rw [hF_eq w, mul_comm C]
    exact norm_integral_mul_cexp_le_ibp hf_supp hd1 hd2 hf_cont hf1_cd.continuous hf2_cd.continuous
      (2 * Real.pi * w)
  have hinv := congrArg (fun g : ℝ → ℂ ↦ g lam) (hf_cont.fourierInv_fourier_eq hf_int hF_int)
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hch := Measure.integral_comp_div (fun w : ℝ ↦
    FourierTransform.fourier f w * Complex.exp (((2 * Real.pi * (w * lam) : ℝ) : ℂ) * Complex.I))
    (2 * Real.pi)
  rw [abs_of_pos h2pi_pos, Complex.real_smul] at hch
  have hinv_eq : (∫ w : ℝ, Complex.exp (((2 * Real.pi * inner ℝ w lam : ℝ) : ℂ) * Complex.I) •
      FourierTransform.fourier f w) =
      ∫ w : ℝ, FourierTransform.fourier f w *
        Complex.exp (((2 * Real.pi * (w * lam) : ℝ) : ℂ) * Complex.I) := by
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 1; congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [hinv_eq]
  have hmul_eq := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * z) hch
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h2pi_pos.ne'), one_mul] at hmul_eq
  rw [← hmul_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [hF_eq (τ / (2 * Real.pi))]
  have hcancel : 2 * Real.pi * (τ / (2 * Real.pi)) = τ := mul_div_cancel₀ τ h2pi_pos.ne'
  have hcancel2 : 2 * Real.pi * (τ / (2 * Real.pi) * lam) = lam * τ := by
    rw [← mul_assoc, hcancel, mul_comm]
  rw [hcancel, hcancel2]
  ring

/-! ### 2. Frequency Profiles Supported Away from Zero -/

/-- A frequency profile `φ : ℝ → ℂ` is **compactly supported away from zero** if it is $C^\infty$,
has compact support, and satisfies `0 ∉ tsupport φ`. -/
def IsCompactAwayFromZero (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (0 : ℝ) ∉ tsupport φ

/-- Definitional characterization of `PaperLib.HeisenbergGroupN.IsCompactAwayFromZero`. -/
theorem isCompactAwayFromZero_def (φ : ℝ → ℂ) :
    IsCompactAwayFromZero φ = (ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (0 : ℝ) ∉ tsupport φ) :=
  (rfl)

/-- Equivalence characterization of `PaperLib.HeisenbergGroupN.IsCompactAwayFromZero`. -/
theorem isCompactAwayFromZero_iff (φ : ℝ → ℂ) :
    IsCompactAwayFromZero φ ↔ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (0 : ℝ) ∉ tsupport φ :=
  Iff.rfl

/-- A profile satisfying `IsCompactAwayFromZero` has support contained in a symmetric closed
annulus `a ≤ |λ| ≤ b` with `0 < a ≤ b`. -/
theorem IsCompactAwayFromZero.exists_annulus {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ lam : ℝ, lam ∈ tsupport φ → a ≤ |lam| ∧ |lam| ≤ b := by
  have h0 : (0 : ℝ) ∈ (tsupport φ)ᶜ := hφ.2.2
  have hopen : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport φ)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0
  obtain ⟨R, hR⟩ := hφ.2.1.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨r, max r R, hr_pos, le_max_left _ _, fun lam hlam ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    have hmem : lam ∈ Metric.ball (0 : ℝ) r := by
      simpa [Metric.mem_ball, Real.dist_eq] using hlt
    exact hr_sub hmem hlam
  · have hmem : lam ∈ Metric.closedBall (0 : ℝ) R := hR hlam
    have hle : |lam| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hmem
    exact hle.trans (le_max_right _ _)

/-- Closure of `IsCompactAwayFromZero` under scalar multiplication. -/
theorem IsCompactAwayFromZero.smul {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) (c : ℂ) :
    IsCompactAwayFromZero (fun lam ↦ c * φ lam) :=
  ⟨contDiff_const.mul hφ.1, hφ.2.1.mul_left, fun h0 ↦ hφ.2.2 (tsupport_mul_subset_right h0)⟩

/-- Closure of `IsCompactAwayFromZero` under pointwise addition. -/
theorem IsCompactAwayFromZero.add {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IsCompactAwayFromZero φ₁) (h₂ : IsCompactAwayFromZero φ₂) :
    IsCompactAwayFromZero (fun lam ↦ φ₁ lam + φ₂ lam) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun h0 ↦ ?_⟩
  rcases tsupport_add (f := φ₁) (g := φ₂) h0 with h | h
  · exact h₁.2.2 h
  · exact h₂.2.2 h

/-- Closure of `IsCompactAwayFromZero` under pointwise subtraction. -/
theorem IsCompactAwayFromZero.sub {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IsCompactAwayFromZero φ₁) (h₂ : IsCompactAwayFromZero φ₂) :
    IsCompactAwayFromZero (fun lam ↦ φ₁ lam - φ₂ lam) := by
  have hneg : IsCompactAwayFromZero (fun lam ↦ (-1 : ℂ) * φ₂ lam) := h₂.smul (-1)
  simpa [sub_eq_add_neg] using h₁.add hneg

/-- Closure of `IsCompactAwayFromZero` under pointwise multiplication. -/
theorem IsCompactAwayFromZero.mul {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IsCompactAwayFromZero φ₁) (h₂ : IsCompactAwayFromZero φ₂) :
    IsCompactAwayFromZero (fun lam ↦ φ₁ lam * φ₂ lam) :=
  ⟨h₁.1.mul h₂.1, h₁.2.1.mul_right, fun h0 ↦ h₁.2.2 (tsupport_mul_subset_left h0)⟩

/-- Closure of `IsCompactAwayFromZero` under pointwise complex conjugation. -/
theorem IsCompactAwayFromZero.star_comp {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    IsCompactAwayFromZero (fun lam ↦ star (φ lam)) := by
  have hsupp : Function.support (fun lam ↦ star (φ lam)) = Function.support φ := by
    ext lam; simp
  refine ⟨Complex.conjCLE.contDiff.comp hφ.1, ?_, ?_⟩
  · change IsCompact (closure (Function.support (fun lam ↦ star (φ lam))))
    rw [hsupp]; exact hφ.2.1
  · change (0 : ℝ) ∉ closure (Function.support (fun lam ↦ star (φ lam)))
    rw [hsupp]; exact hφ.2.2

/-- Closure of `IsCompactAwayFromZero` under taking the real part. -/
theorem IsCompactAwayFromZero.re_ofReal {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    IsCompactAwayFromZero (fun lam ↦ ((φ lam).re : ℂ)) := by
  have h1 : (fun lam ↦ ((φ lam).re : ℂ)) = fun lam ↦ ((2 : ℂ)⁻¹) * (φ lam + star (φ lam)) := by
    ext lam
    rw [RCLike.star_def, Complex.add_conj]
    push_cast; ring
  rw [h1]
  exact (hφ.add hφ.star_comp).smul _

/-- Closure of `IsCompactAwayFromZero` under taking the imaginary part. -/
theorem IsCompactAwayFromZero.im_ofReal {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    IsCompactAwayFromZero (fun lam ↦ ((φ lam).im : ℂ)) := by
  have h1 : (fun lam ↦ ((φ lam).im : ℂ)) =
      fun lam ↦ (-(Complex.I / 2)) * (φ lam - star (φ lam)) := by
    ext lam
    rw [RCLike.star_def, Complex.sub_conj]
    push_cast; ring_nf; simp [Complex.I_sq]
  rw [h1]
  exact (hφ.sub hφ.star_comp).smul _

private theorem contDiffAt_abs_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ |t|) lam := by
  rcases lt_or_gt_of_ne hlam with hlt | hgt
  · exact contDiffAt_id.neg.congr_of_eventuallyEq
      ((isOpen_Iio.eventually_mem hlt).mono fun t ht ↦ abs_of_neg ht)
  · exact contDiffAt_id.congr_of_eventuallyEq
      ((isOpen_Ioi.eventually_mem hgt).mono fun t ht ↦ abs_of_pos ht)

/-- Multiplying an `IsCompactAwayFromZero` profile by any function that is smooth on `ℝ \ {0}`
preserves `IsCompactAwayFromZero`. -/
theorem IsCompactAwayFromZero.mul_smooth_away_from_zero {φ g : ℝ → ℂ}
    (hφ : IsCompactAwayFromZero φ) (hg : ∀ lam : ℝ, lam ≠ 0 → ContDiffAt ℝ ∞ g lam) :
    IsCompactAwayFromZero (fun lam ↦ φ lam * g lam) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun lam ↦ ?_, hφ.2.1.mul_right,
    fun h0 ↦ hφ.2.2 (tsupport_mul_subset_left h0)⟩
  by_cases hlam : lam = 0
  · subst hlam
    have hzero : φ =ᶠ[𝓝 (0 : ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp hφ.2.2
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (hzero.mono fun t ht ↦ by
        have ht' : φ t = 0 := ht
        simp [ht'])
  · exact (hφ.1.contDiffAt).mul (hg lam hlam)

/-- Multiplying an `IsCompactAwayFromZero` profile by `λ ↦ exp(-|λ| r)` preserves
`IsCompactAwayFromZero`. -/
theorem IsCompactAwayFromZero.mul_real_exp_abs {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ)
    (r : ℝ) : IsCompactAwayFromZero (fun lam ↦ φ lam * ((Real.exp (-|lam| * r) : ℝ) : ℂ)) := by
  refine hφ.mul_smooth_away_from_zero fun lam hlam ↦ ?_
  have habs : ContDiffAt ℝ ∞ (fun t : ℝ ↦ |t|) lam := contDiffAt_abs_of_ne_zero hlam
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp lam
    (Real.contDiff_exp.contDiffAt.comp lam (habs.neg.mul contDiffAt_const))

/-- Multiplying an `IsCompactAwayFromZero` profile by a linear phase `λ ↦ exp(i λ τ₀)` preserves
`IsCompactAwayFromZero`. -/
theorem IsCompactAwayFromZero.mul_cexp_linear {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ)
    (τ₀ : ℝ) :
    IsCompactAwayFromZero (fun lam ↦ φ lam * Complex.exp (((lam * τ₀ : ℝ) : ℂ) * Complex.I)) := by
  refine hφ.mul_smooth_away_from_zero fun lam _ ↦ ?_
  have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ ((t * τ₀ : ℝ) : ℂ) * Complex.I) := by
    have : (fun t : ℝ ↦ ((t * τ₀ : ℝ) : ℂ) * Complex.I) =
        fun t : ℝ ↦ Complex.ofRealCLM t * ((τ₀ : ℂ) * Complex.I) := by
      ext t; simp [Complex.ofRealCLM_apply]; ring
    rw [this]
    exact Complex.ofRealCLM.contDiff.mul contDiff_const
  exact hlin.cexp.contDiffAt

/-- Multiplying an `IsCompactAwayFromZero` profile by `λ ↦ |λ|` preserves `IsCompactAwayFromZero`.
-/
theorem IsCompactAwayFromZero.mul_abs {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    IsCompactAwayFromZero (fun lam ↦ φ lam * ((|lam| : ℝ) : ℂ)) :=
  hφ.mul_smooth_away_from_zero fun lam hlam ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp lam (contDiffAt_abs_of_ne_zero hlam)

/-! ### 3. Frequency-Localized Gaussian Twisted Kernel -/

/-- The **frequency-localized Gaussian twisted kernel** associated to a frequency profile
`φ : ℝ → ℂ` on `HeisenbergGroupN 1`:
$$K_\varphi(x, y, \tau) = \frac{1}{2\pi} \int_{\mathbb{R}} \varphi(\lambda)\,
  \frac{2|\lambda|}{\pi} e^{-|\lambda|(x^2 + y^2)} e^{-i\lambda\tau}\,d\lambda.$$ -/
noncomputable def gaussianTwistedKernel (φ : ℝ → ℂ) (η : HeisenbergGroupN 1) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ lam : ℝ,
      φ lam *
        ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) : ℝ) : ℂ)) *
        Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I)

/-- Definitional formula for `PaperLib.HeisenbergGroupN.gaussianTwistedKernel`. -/
theorem gaussianTwistedKernel_def (φ : ℝ → ℂ) (η : HeisenbergGroupN 1) :
    gaussianTwistedKernel φ η =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ lam : ℝ,
          φ lam *
            ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) : ℝ) : ℂ)) *
            Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I) := (rfl)

private theorem gaussianTwistedProfile_isCompactAwayFromZero {φ : ℝ → ℂ}
    (hφ : IsCompactAwayFromZero φ) (r : ℝ) :
    IsCompactAwayFromZero (fun lam : ℝ ↦
      φ lam * ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * r) : ℝ) : ℂ))) := by
  have h1 : (fun lam : ℝ ↦ φ lam * ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * r) : ℝ) : ℂ))) =
      fun lam : ℝ ↦ (((2 / Real.pi : ℝ) : ℂ) * (φ lam * ((|lam| : ℝ) : ℂ))) *
        ((Real.exp (-|lam| * r) : ℝ) : ℂ) := by
    ext lam; push_cast; ring
  rw [h1]
  exact ((hφ.mul_abs).smul _).mul_real_exp_abs r

/-- Homogeneity of `gaussianTwistedKernel` under scalar multiplication of the profile. -/
@[simp]
theorem gaussianTwistedKernel_smul (c : ℂ) (φ : ℝ → ℂ) (η : HeisenbergGroupN 1) :
    gaussianTwistedKernel (fun lam ↦ c * φ lam) η = c * gaussianTwistedKernel φ η := by
  rw [gaussianTwistedKernel_def, gaussianTwistedKernel_def]
  have h : ∫ lam : ℝ, (c * φ lam) *
      ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) : ℝ) : ℂ)) *
      Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I) =
      c * ∫ lam : ℝ, φ lam *
        ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) : ℝ) : ℂ)) *
        Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun lam ↦ by dsimp only; ring)
  rw [h]; ring

/-- Additivity of `gaussianTwistedKernel` on profiles satisfying `IsCompactAwayFromZero`. -/
theorem gaussianTwistedKernel_add {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IsCompactAwayFromZero φ₁) (h₂ : IsCompactAwayFromZero φ₂)
    (η : HeisenbergGroupN 1) :
    gaussianTwistedKernel (fun lam ↦ φ₁ lam + φ₂ lam) η =
      gaussianTwistedKernel φ₁ η + gaussianTwistedKernel φ₂ η := by
  rw [gaussianTwistedKernel_def, gaussianTwistedKernel_def, gaussianTwistedKernel_def, ← mul_add]
  congr 1
  have hp₁ := gaussianTwistedProfile_isCompactAwayFromZero h₁ (η.x 0 ^ 2 + η.y 0 ^ 2)
  have hp₂ := gaussianTwistedProfile_isCompactAwayFromZero h₂ (η.x 0 ^ 2 + η.y 0 ^ 2)
  have hint₁ : Integrable (fun lam : ℝ ↦
      φ₁ lam * ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) : ℝ) : ℂ)) *
      Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I)) :=
    (hp₁.1.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hp₁.2.1.mul_right
  have hint₂ : Integrable (fun lam : ℝ ↦
      φ₂ lam * ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) : ℝ) : ℂ)) *
      Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I)) :=
    (hp₂.1.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hp₂.2.1.mul_right
  rw [← integral_add hint₁ hint₂]
  exact integral_congr_ae (Eventually.of_forall fun lam ↦ by dsimp only; ring)

/-- Involution symmetry `K_{conj ∘ φ}(η⁻¹) = conj(K_φ(η))` of the Gaussian twisted kernel. -/
theorem gaussianTwistedKernel_star_inv (φ : ℝ → ℂ) (η : HeisenbergGroupN 1) :
    gaussianTwistedKernel (fun lam ↦ star (φ lam)) η⁻¹ = star (gaussianTwistedKernel φ η) := by
  rw [gaussianTwistedKernel_def, gaussianTwistedKernel_def]
  have hinv_xy : η⁻¹.x 0 ^ 2 + η⁻¹.y 0 ^ 2 = η.x 0 ^ 2 + η.y 0 ^ 2 := by
    simp [inv_x, inv_y]
  have hinv_τ : η⁻¹.τ = -η.τ := rfl
  rw [hinv_xy, hinv_τ, star_mul', RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj (f := fun lam : ℝ ↦
    φ lam * ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) : ℝ) : ℂ)) *
      Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I))]
  refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
  dsimp only
  rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  congr 1; congr 1; push_cast; ring

/-- Continuity of `gaussianTwistedKernel φ` on `HeisenbergGroupN 1` for
`IsCompactAwayFromZero φ`. -/
theorem continuous_gaussianTwistedKernel {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    Continuous (gaussianTwistedKernel φ) := by
  have hfun : gaussianTwistedKernel φ = fun η : HeisenbergGroupN 1 ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ lam : ℝ,
          φ lam *
            ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) : ℝ) : ℂ)) *
            Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I) :=
    funext fun η ↦ gaussianTwistedKernel_def φ η
  rw [hfun]
  let bound : ℝ → ℝ := fun lam ↦ ‖φ lam‖ * (2 * |lam| / Real.pi)
  have hbound_int : Integrable bound :=
    (hφ.1.continuous.norm.mul (by fun_prop)).integrable_of_hasCompactSupport
      (hφ.2.1.comp_left norm_zero).mul_right
  refine continuous_const.mul (continuous_of_dominated
    (F := fun (η : HeisenbergGroupN 1) (lam : ℝ) ↦ φ lam *
      ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) : ℝ) : ℂ)) *
      Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I))
    (bound := bound) ?_ ?_ hbound_int ?_)
  · intro η
    have hprof := gaussianTwistedProfile_isCompactAwayFromZero hφ (η.x 0 ^ 2 + η.y 0 ^ 2)
    exact (hprof.1.continuous.mul (by fun_prop)).aestronglyMeasurable
  · intro η
    refine Eventually.of_forall fun lam ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have he : ‖Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (-(lam * η.τ))
    rw [he, mul_one]
    have hexp : Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [abs_nonneg lam, sq_nonneg (η.x 0), sq_nonneg (η.y 0)]
    have h2 : 0 ≤ 2 * |lam| / Real.pi := by positivity
    calc ‖φ lam‖ * ((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)))
        ≤ ‖φ lam‖ * ((2 * |lam| / Real.pi) * 1) := by gcongr
      _ = bound lam := by simp [bound]
  · refine Eventually.of_forall fun lam ↦ ?_
    have hx : Continuous (fun η : HeisenbergGroupN 1 ↦ η.x 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_fst.comp homeomorphProd.continuous)
    have hy : Continuous (fun η : HeisenbergGroupN 1 ↦ η.y 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_fst.comp (continuous_snd.comp homeomorphProd.continuous))
    have hτ : Continuous (fun η : HeisenbergGroupN 1 ↦ η.τ) :=
      continuous_snd.comp (continuous_snd.comp homeomorphProd.continuous)
    have h1 : Continuous (fun η : HeisenbergGroupN 1 ↦
        (((2 * |lam| / Real.pi) * Real.exp (-|lam| * (η.x 0 ^ 2 + η.y 0 ^ 2)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul ((hx.pow 2).add (hy.pow 2)))))
    have h2 : Continuous (fun η : HeisenbergGroupN 1 ↦
        Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul hτ)).neg).mul continuous_const)
    exact (continuous_const.mul h1).mul h2

/-- Pointwise decay bound on `gaussianTwistedKernel φ`: quadratic decay in the central coordinate
`τ` and Gaussian decay in the horizontal coordinates `(x, y)`. -/
theorem exists_bound_norm_gaussianTwistedKernel {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    ∃ (C a : ℝ), 0 ≤ C ∧ 0 < a ∧ ∀ η : HeisenbergGroupN 1,
      ‖gaussianTwistedKernel φ η‖ ≤
        C * (1 + η.τ ^ 2)⁻¹ * (1 + η.x 0 ^ 2 + η.y 0 ^ 2) ^ 2 *
          Real.exp (-a * (η.x 0 ^ 2 + η.y 0 ^ 2)) := by
  obtain ⟨a, _, ha_pos, _, hab⟩ := hφ.exists_annulus
  let g : ℝ → ℂ := fun lam ↦ φ lam * (((2 * |lam| / Real.pi : ℝ) : ℂ))
  have hg : IsCompactAwayFromZero g := by
    have : g = fun lam ↦ ((2 / Real.pi : ℝ) : ℂ) * (φ lam * ((|lam| : ℝ) : ℂ)) := by
      ext lam; dsimp [g]; push_cast; ring
    rw [this]; exact hφ.mul_abs.smul _
  have hts_g : tsupport g ⊆ tsupport φ := tsupport_mul_subset_left
  let g' : ℝ → ℂ := deriv g
  let g'' : ℝ → ℂ := deriv g'
  have hg1_cd : ContDiff ℝ ∞ g' := (contDiff_infty_iff_deriv.mp hg.1).2
  have hg2_cd : ContDiff ℝ ∞ g'' := (contDiff_infty_iff_deriv.mp hg1_cd).2
  have hts_g' : tsupport g' ⊆ tsupport g := tsupport_deriv_subset
  have hts_g'' : tsupport g'' ⊆ tsupport g' := tsupport_deriv_subset
  have hsupp_g' : HasCompactSupport g' :=
    hasCompactSupport_of_deriv hg.2.1 fun x ↦ ((contDiff_infty_iff_deriv.mp hg.1).1 x).hasDerivAt
  have hsupp_g'' : HasCompactSupport g'' :=
    hasCompactSupport_of_deriv hsupp_g'
      fun x ↦ ((contDiff_infty_iff_deriv.mp hg1_cd).1 x).hasDerivAt
  have hint_g : Integrable (fun lam ↦ ‖g lam‖) :=
    hg.1.continuous.norm.integrable_of_hasCompactSupport (hg.2.1.comp_left norm_zero)
  have hint_g' : Integrable (fun lam ↦ ‖g' lam‖) :=
    hg1_cd.continuous.norm.integrable_of_hasCompactSupport (hsupp_g'.comp_left norm_zero)
  have hint_g'' : Integrable (fun lam ↦ ‖g'' lam‖) :=
    hg2_cd.continuous.norm.integrable_of_hasCompactSupport (hsupp_g''.comp_left norm_zero)
  let M : ℝ := (∫ lam, ‖g lam‖) + 2 * (∫ lam, ‖g' lam‖) + (∫ lam, ‖g'' lam‖)
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ ∫ lam, ‖g lam‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have h1 : 0 ≤ ∫ lam, ‖g' lam‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∫ lam, ‖g'' lam‖ := integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  refine ⟨(2 * Real.pi)⁻¹ * M, a, by positivity, ha_pos, fun η ↦ ?_⟩
  let r : ℝ := η.x 0 ^ 2 + η.y 0 ^ 2
  have hr : 0 ≤ r := by positivity
  let e_r : ℝ → ℂ := fun lam ↦ ((Real.exp (-|lam| * r) : ℝ) : ℂ)
  let h : ℝ → ℂ := fun lam ↦ g lam * e_r lam
  let sgn : ℝ → ℂ := fun lam ↦ if 0 < lam then (1 : ℂ) else (-1 : ℂ)
  let h' : ℝ → ℂ := fun lam ↦ (g' lam - ((r : ℂ) * sgn lam) * g lam) * e_r lam
  let h'' : ℝ → ℂ := fun lam ↦
    (g'' lam - 2 * ((r : ℂ) * sgn lam) * g' lam + ((r ^ 2 : ℝ) : ℂ) * g lam) * e_r lam
  have hzero_g : g =ᶠ[𝓝 (0 : ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp hg.2.2
  have hzero_g' : g' =ᶠ[𝓝 (0 : ℝ)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hg.2.2 (hts_g' hm)
  have hzero_g'' : g'' =ᶠ[𝓝 (0 : ℝ)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hg.2.2 (hts_g' (hts_g'' hm))
  have hsgn_sq : ∀ lam : ℝ, sgn lam ^ 2 = 1 := fun lam ↦ by dsimp [sgn]; split_ifs <;> ring
  have hsgn_norm : ∀ lam : ℝ, ‖sgn lam‖ = 1 := fun lam ↦ by dsimp [sgn]; split_ifs <;> simp
  have hde_r : ∀ {lam : ℝ}, lam ≠ 0 → HasDerivAt e_r (-(r : ℂ) * sgn lam * e_r lam) lam := by
    intro lam hlam
    have habs : HasDerivAt (fun t : ℝ ↦ |t|) (if 0 < lam then 1 else -1) lam := by
      rcases lt_or_gt_of_ne hlam with hlt | hgt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h.le)]
        exact (hasDerivAt_id lam).neg.congr_of_eventuallyEq
          ((isOpen_Iio.eventually_mem hlt).mono fun t ht ↦ abs_of_neg ht)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
        exact (hasDerivAt_id lam).congr_of_eventuallyEq
          ((isOpen_Ioi.eventually_mem hgt).mono fun t ht ↦ abs_of_pos ht)
    have hreal : HasDerivAt (fun t : ℝ ↦ Real.exp (-|t| * r))
        (-(r * (if 0 < lam then (1 : ℝ) else -1)) * Real.exp (-|lam| * r)) lam := by
      have h1 := (habs.neg.mul_const r).exp
      convert h1 using 1
      simp only [Pi.neg_apply]; ring
    have hc := hreal.ofReal_comp
    convert hc using 1
    dsimp [e_r, sgn]
    split_ifs <;> push_cast <;> ring
  have hd1 : ∀ lam : ℝ, HasDerivAt h (h' lam) lam := by
    intro lam
    by_cases hlam : lam = 0
    · subst hlam
      have hh'0 : h' 0 = 0 := by
        have h0 : g 0 = 0 := hzero_g.eq_of_nhds
        have h0' : g' 0 = 0 := hzero_g'.eq_of_nhds
        simp [h', h0, h0']
      rw [hh'0]
      exact (hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq
        (hzero_g.mono fun t ht ↦ by have ht' : g t = 0 := ht; simp [h, ht'])
    · have hdg : HasDerivAt g (g' lam) lam := ((contDiff_infty_iff_deriv.mp hg.1).1 lam).hasDerivAt
      convert hdg.mul (hde_r hlam) using 1
      dsimp [h']; ring
  have hd2 : ∀ lam : ℝ, HasDerivAt h' (h'' lam) lam := by
    intro lam
    by_cases hlam : lam = 0
    · subst hlam
      have hh''0 : h'' 0 = 0 := by
        have h0 : g 0 = 0 := hzero_g.eq_of_nhds
        have h0' : g' 0 = 0 := hzero_g'.eq_of_nhds
        have h0'' : g'' 0 = 0 := hzero_g''.eq_of_nhds
        simp [h'', h0, h0', h0'']
      rw [hh''0]
      exact (hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq
        ((hzero_g.and hzero_g').mono fun t ⟨h1, h2⟩ ↦ by
          have h1' : g t = 0 := h1; have h2' : g' t = 0 := h2; simp [h', h1', h2'])
    · have hdg : HasDerivAt g (g' lam) lam := ((contDiff_infty_iff_deriv.mp hg.1).1 lam).hasDerivAt
      have hdg' : HasDerivAt g' (g'' lam) lam :=
        ((contDiff_infty_iff_deriv.mp hg1_cd).1 lam).hasDerivAt
      have hsgn_const : sgn =ᶠ[𝓝 lam] fun _ ↦ sgn lam := by
        rcases lt_or_gt_of_ne hlam with hlt | hgt
        · exact (isOpen_Iio.eventually_mem hlt).mono fun t ht ↦ by
            have ht' : t < 0 := ht
            simp [sgn, not_lt.mpr ht'.le, not_lt.mpr hlt.le]
        · exact (isOpen_Ioi.eventually_mem hgt).mono fun t ht ↦ by
            have ht' : 0 < t := ht
            simp only [sgn, ht', hgt, ↓reduceIte]
      have hdsgn : HasDerivAt sgn 0 lam :=
        (hasDerivAt_const lam (sgn lam)).congr_of_eventuallyEq hsgn_const
      have hleft : HasDerivAt (fun t ↦ g' t - ((r : ℂ) * sgn t) * g t)
          (g'' lam - ((r : ℂ) * sgn lam) * g' lam) lam := by
        have h1 := ((hasDerivAt_const lam (r : ℂ)).mul hdsgn).mul hdg
        convert hdg'.sub h1 using 1
        simp only [Pi.mul_apply]; ring
      convert hleft.mul (hde_r hlam) using 1
      dsimp [h'']
      have hcalc : (g'' lam - (r : ℂ) * sgn lam * g' lam) * e_r lam +
          (g' lam - (r : ℂ) * sgn lam * g lam) * (-(r : ℂ) * sgn lam * e_r lam) =
          (g'' lam - 2 * ((r : ℂ) * sgn lam) * g' lam +
            ((r : ℂ) ^ 2 * sgn lam ^ 2) * g lam) * e_r lam := by ring
      rw [hcalc, hsgn_sq lam, mul_one]; push_cast; ring
  have hh_supp : HasCompactSupport h := hg.2.1.mul_right
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun lam ↦ (hd1 lam).continuousAt
  have hh'_cont : Continuous h' := continuous_iff_continuousAt.mpr fun lam ↦ (hd2 lam).continuousAt
  have hh''_cont : Continuous h'' := by
    refine continuous_iff_continuousAt.mpr fun lam ↦ ?_
    by_cases hlam : lam = 0
    · subst hlam
      have hzh'' : h'' =ᶠ[𝓝 (0 : ℝ)] 0 :=
        (hzero_g.and (hzero_g'.and hzero_g'')).mono fun t ⟨h1, h2, h3⟩ ↦ by
          have h1' : g t = 0 := h1; have h2' : g' t = 0 := h2; have h3' : g'' t = 0 := h3
          simp [h'', h1', h2', h3']
      exact (continuousAt_const (y := (0 : ℂ))).congr hzh''.symm
    · have hsgn_cont : ContinuousAt sgn lam := by
        rcases lt_or_gt_of_ne hlam with hlt | hgt
        · exact (continuousAt_const (y := (-1 : ℂ))).congr
            ((isOpen_Iio.eventually_mem hlt).mono fun t ht ↦ by
              have ht' : t < 0 := ht; simp [sgn, not_lt.mpr ht'.le])
        · exact (continuousAt_const (y := (1 : ℂ))).congr
            ((isOpen_Ioi.eventually_mem hgt).mono fun t ht ↦ by
              have ht' : 0 < t := ht; simp [sgn, ht'])
      have he_cont : Continuous e_r := by fun_prop
      have hterm1 : ContinuousAt (fun t ↦ 2 * ((r : ℂ) * sgn t) * g' t) lam :=
        (continuousAt_const.mul (continuousAt_const.mul hsgn_cont)).mul
          hg1_cd.continuous.continuousAt
      have hterm2 : ContinuousAt (fun t ↦ ((r ^ 2 : ℝ) : ℂ) * g t) lam :=
        continuousAt_const.mul hg.1.continuous.continuousAt
      exact ((hg2_cd.continuous.continuousAt.sub hterm1).add hterm2).mul he_cont.continuousAt
  have hibp := norm_integral_mul_cexp_le_ibp hh_supp hd1 hd2 hh_cont hh'_cont hh''_cont η.τ
  have hexp_bound : ∀ lam : ℝ, lam ∈ tsupport φ → ‖e_r lam‖ ≤ Real.exp (-a * r) := fun lam hlam ↦ by
    have hnorm_e : ‖e_r lam‖ = Real.exp (-|lam| * r) := by
      dsimp [e_r]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [hnorm_e]
    exact Real.exp_le_exp.mpr (by nlinarith [(hab lam hlam).1, hr])
  have hnorm_h : ∀ lam : ℝ, ‖h lam‖ ≤ ‖g lam‖ * Real.exp (-a * r) := fun lam ↦ by
    by_cases hg0 : g lam = 0
    · simp [h, hg0]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hexp_bound lam (hts_g (subset_tsupport _ hg0)))
        (norm_nonneg _)
  have hnorm_h'' : ∀ lam : ℝ, ‖h'' lam‖ ≤
      (‖g'' lam‖ + 2 * r * ‖g' lam‖ + r ^ 2 * ‖g lam‖) * Real.exp (-a * r) := fun lam ↦ by
    by_cases hall : g lam = 0 ∧ g' lam = 0 ∧ g'' lam = 0
    · rcases hall with ⟨h1, h2, h3⟩; simp [h'', h1, h2, h3]
    · have hmem : lam ∈ tsupport φ := by
        by_contra hnot
        exact hall ⟨by by_contra h0; exact hnot (hts_g (subset_tsupport _ h0)),
          by by_contra h0; exact hnot (hts_g (hts_g' (subset_tsupport _ h0))),
          by by_contra h0; exact hnot (hts_g (hts_g' (hts_g'' (subset_tsupport _ h0))))⟩
      rw [norm_mul]
      have htri : ‖g'' lam - 2 * ((r : ℂ) * sgn lam) * g' lam + ((r ^ 2 : ℝ) : ℂ) * g lam‖ ≤
          ‖g'' lam‖ + 2 * r * ‖g' lam‖ + r ^ 2 * ‖g lam‖ := by
        have h1 : ‖2 * ((r : ℂ) * sgn lam) * g' lam‖ = 2 * r * ‖g' lam‖ := by
          rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
            Complex.norm_real, Real.norm_of_nonneg hr, hsgn_norm, mul_one]
        have h2 : ‖((r ^ 2 : ℝ) : ℂ) * g lam‖ = r ^ 2 * ‖g lam‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
        calc ‖g'' lam - 2 * ((r : ℂ) * sgn lam) * g' lam + ((r ^ 2 : ℝ) : ℂ) * g lam‖
            ≤ ‖g'' lam - 2 * ((r : ℂ) * sgn lam) * g' lam‖ + ‖((r ^ 2 : ℝ) : ℂ) * g lam‖ :=
              norm_add_le _ _
          _ ≤ (‖g'' lam‖ + ‖2 * ((r : ℂ) * sgn lam) * g' lam‖) +
              ‖((r ^ 2 : ℝ) : ℂ) * g lam‖ := by gcongr; exact norm_sub_le _ _
          _ = ‖g'' lam‖ + 2 * r * ‖g' lam‖ + r ^ 2 * ‖g lam‖ := by rw [h1, h2]
      exact mul_le_mul htri (hexp_bound lam hmem) (norm_nonneg _) (by positivity)
  have hsupp_h'' : HasCompactSupport h'' := by
    refine hφ.2.1.of_isClosed_subset (isClosed_tsupport h'')
      (closure_minimal ?_ (isClosed_tsupport φ))
    intro lam hne; by_contra hnot
    have hg0 : g lam = 0 := by by_contra h0; exact hnot (hts_g (subset_tsupport _ h0))
    have hg'0 : g' lam = 0 := by by_contra h0; exact hnot (hts_g (hts_g' (subset_tsupport _ h0)))
    have hg''0 : g'' lam = 0 := by
      by_contra h0; exact hnot (hts_g (hts_g' (hts_g'' (subset_tsupport _ h0))))
    exact hne (by simp [h'', hg0, hg'0, hg''0])
  have hint_h_norm : Integrable (fun lam ↦ ‖h lam‖) :=
    hh_cont.norm.integrable_of_hasCompactSupport (hh_supp.comp_left norm_zero)
  have hint_h''_norm : Integrable (fun lam ↦ ‖h'' lam‖) :=
    hh''_cont.norm.integrable_of_hasCompactSupport (hsupp_h''.comp_left norm_zero)
  have hI0 : ∫ lam, ‖h lam‖ ≤ (∫ lam, ‖g lam‖) * Real.exp (-a * r) := by
    rw [← integral_mul_const]; exact integral_mono hint_h_norm (hint_g.mul_const _) hnorm_h
  have hI2 : ∫ lam, ‖h'' lam‖ ≤
      ((∫ lam, ‖g'' lam‖) + 2 * r * (∫ lam, ‖g' lam‖) + r ^ 2 * (∫ lam, ‖g lam‖)) *
        Real.exp (-a * r) := by
    have hsum1 : Integrable (fun lam ↦ ‖g'' lam‖ + 2 * r * ‖g' lam‖) :=
      hint_g''.add (hint_g'.const_mul (2 * r))
    have hsum2 : Integrable (fun lam ↦ (‖g'' lam‖ + 2 * r * ‖g' lam‖) + r ^ 2 * ‖g lam‖) :=
      hsum1.add (hint_g.const_mul (r ^ 2))
    calc ∫ lam, ‖h'' lam‖
        ≤ ∫ lam, ((‖g'' lam‖ + 2 * r * ‖g' lam‖) + r ^ 2 * ‖g lam‖) * Real.exp (-a * r) :=
          integral_mono hint_h''_norm (hsum2.mul_const _) hnorm_h''
      _ = (∫ lam, ((‖g'' lam‖ + 2 * r * ‖g' lam‖) + r ^ 2 * ‖g lam‖)) * Real.exp (-a * r) :=
          integral_mul_const _ _
      _ = ((∫ lam, ‖g'' lam‖) + 2 * r * (∫ lam, ‖g' lam‖) + r ^ 2 * (∫ lam, ‖g lam‖)) *
            Real.exp (-a * r) := by
          rw [integral_add hsum1 (hint_g.const_mul _),
            integral_add hint_g'' (hint_g'.const_mul _), integral_const_mul, integral_const_mul]
  have hker_eq : gaussianTwistedKernel φ η =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ lam : ℝ, h lam * Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I) := by
    rw [gaussianTwistedKernel_def]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
    dsimp [h, g, e_r, r]; push_cast; ring
  rw [hker_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_le : (∫ lam, ‖h lam‖) + (∫ lam, ‖h'' lam‖) ≤
      M * (1 + r) ^ 2 * Real.exp (-a * r) := by
    have h0 : 0 ≤ ∫ lam, ‖g lam‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have h1 : 0 ≤ ∫ lam, ‖g' lam‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∫ lam, ‖g'' lam‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have hpoly : (∫ lam, ‖g lam‖) +
        ((∫ lam, ‖g'' lam‖) + 2 * r * (∫ lam, ‖g' lam‖) + r ^ 2 * (∫ lam, ‖g lam‖)) ≤
        M * (1 + r) ^ 2 := by dsimp [M]; nlinarith
    calc (∫ lam, ‖h lam‖) + ∫ lam, ‖h'' lam‖
        ≤ ((∫ lam, ‖g lam‖) + ((∫ lam, ‖g'' lam‖) + 2 * r * (∫ lam, ‖g' lam‖) +
            r ^ 2 * (∫ lam, ‖g lam‖))) * Real.exp (-a * r) := by linarith [hI0, hI2]
      _ ≤ M * (1 + r) ^ 2 * Real.exp (-a * r) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
  have hstep := hibp.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  have hfinal := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  calc (2 * Real.pi)⁻¹ * ‖∫ lam : ℝ, h lam * Complex.exp (-((lam * η.τ : ℝ) : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ((1 + η.τ ^ 2)⁻¹ * (M * (1 + r) ^ 2 * Real.exp (-a * r))) := hfinal
    _ = (2 * Real.pi)⁻¹ * M * (1 + η.τ ^ 2)⁻¹ * (1 + η.x 0 ^ 2 + η.y 0 ^ 2) ^ 2 *
          Real.exp (-a * (η.x 0 ^ 2 + η.y 0 ^ 2)) := by dsimp [r]; ring

private theorem integrable_even_pow_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * m) * Real.exp (-a * x ^ 2)) := by
  have hm : (-1 : ℝ) < ((2 * m : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)]
  have h := integrable_rpow_mul_exp_neg_mul_sq ha hm
  refine h.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_pow, Real.norm_eq_abs,
    Real.rpow_natCast, pow_mul, pow_mul, sq_abs]

/-- Global `L¹` integrability of `gaussianTwistedKernel φ` with respect to Lebesgue Haar measure
on `HeisenbergGroupN 1` whenever `IsCompactAwayFromZero φ`. -/
theorem integrable_gaussianTwistedKernel {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    Integrable (gaussianTwistedKernel φ) (volume : Measure (HeisenbergGroupN 1)) := by
  obtain ⟨C, a, _, ha, hbound⟩ := exists_bound_norm_gaussianTwistedKernel hφ
  have hdom_triple : Integrable (fun p : ℝ × ℝ × ℝ ↦
      C * (1 + p.2.2 ^ 2)⁻¹ * (1 + p.1 ^ 2 + p.2.1 ^ 2) ^ 2 *
        Real.exp (-a * (p.1 ^ 2 + p.2.1 ^ 2))) volume := by
    have hterm : ∀ i j : ℕ, Integrable (fun p : ℝ × ℝ × ℝ ↦
        (p.1 ^ (2 * i) * Real.exp (-a * p.1 ^ 2)) *
          ((p.2.1 ^ (2 * j) * Real.exp (-a * p.2.1 ^ 2)) * (1 + p.2.2 ^ 2)⁻¹)) volume :=
      fun i j ↦ (integrable_even_pow_mul_exp_neg_sq ha i).mul_prod
        ((integrable_even_pow_mul_exp_neg_sq ha j).mul_prod integrable_inv_one_add_sq)
    have hsum := ((((((hterm 0 0).add ((hterm 1 0).const_mul 2)).add
      ((hterm 0 1).const_mul 2)).add (hterm 2 0)).add ((hterm 1 1).const_mul 2)).add
      (hterm 0 2)).const_mul C
    refine hsum.congr (Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply, mul_zero, pow_zero, one_mul, mul_one]
    have hexp : Real.exp (-a * (p.1 ^ 2 + p.2.1 ^ 2)) =
        Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2.1 ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hdom : Integrable (fun η : HeisenbergGroupN 1 ↦
      C * (1 + η.τ ^ 2)⁻¹ * (1 + η.x 0 ^ 2 + η.y 0 ^ 2) ^ 2 *
        Real.exp (-a * (η.x 0 ^ 2 + η.y 0 ^ 2))) (volume : Measure (HeisenbergGroupN 1)) :=
    (measurePreserving_measurableEquivRealTriple.integrable_comp_of_integrable hdom_triple).congr
      (Eventually.of_forall fun _ ↦ rfl)
  exact hdom.mono' (continuous_gaussianTwistedKernel hφ).aestronglyMeasurable
    (Eventually.of_forall hbound)

/-! ### 4. Central Fourier Inversion and Twisted Convolution -/

/-- **Central Fourier inversion** for `gaussianTwistedKernel φ`: integrating against `e^{i λ τ}`
in the central coordinate `τ` recovers `φ(λ) (2|λ|/π) exp(-|λ|(x² + y²))`. -/
theorem integral_gaussianTwistedKernel_mul_cexp {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ)
    (x y lam : ℝ) :
    ∫ τ : ℝ, gaussianTwistedKernel φ
        ⟨EuclideanSpace.single 0 x, EuclideanSpace.single 0 y, τ⟩ *
        Complex.exp (((lam * τ : ℝ) : ℂ) * Complex.I) =
      φ lam * ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)) := by
  let prof : ℝ → ℂ := fun μ ↦
    φ μ * ((((2 * |μ| / Real.pi) * Real.exp (-|μ| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ))
  have hprof : IsCompactAwayFromZero prof :=
    gaussianTwistedProfile_isCompactAwayFromZero hφ (x ^ 2 + y ^ 2)
  have hker : ∀ τ : ℝ, gaussianTwistedKernel φ
      ⟨EuclideanSpace.single 0 x, EuclideanSpace.single 0 y, τ⟩ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ μ : ℝ, prof μ * Complex.exp (-((μ * τ : ℝ) : ℂ) * Complex.I) := fun τ ↦ by
    rw [gaussianTwistedKernel_def]
    simp [prof]
  simp_rw [hker]
  exact fourier_inversion_angular hprof.1 hprof.2.1 lam

end PaperLib.HeisenbergGroupN
