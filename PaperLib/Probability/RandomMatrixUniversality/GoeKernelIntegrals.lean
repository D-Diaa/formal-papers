/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GoeCramerRao

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# GOE Bulk Kernel Integrals

Exact `L²` evaluations and Fourier-Plancherel bounds for the Cauchy--Poisson, slope, and Hessian
kernels arising in the spectral Cramér--Rao separation between GOE (`β = 1`) and GUE (`β = 2`)
bulk correlations.

## Main declarations

* `ProbabilityTheory.integral_goeSlopeKernel_sq`
* `ProbabilityTheory.integral_goeHessKernel_sq_prod`
* `ProbabilityTheory.pairRepulsion_cauchy_lorentz_le`
* `ProbabilityTheory.integral_goeHessKernel_diag_sq_le`
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators FourierTransform Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Exact Cauchy, slope, and Hessian kernel integrals -/

/-- Continuity of `x ↦ 1 / (x² + η²) ^ k` for `η > 0`. -/
theorem continuous_inv_sq_add_sq_pow {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Continuous (fun x : ℝ ↦ 1 / (x ^ 2 + η ^ 2) ^ k) :=
  continuous_const.div (((continuous_pow 2).add continuous_const).pow k) fun x ↦ by positivity

/-- Continuity of the Cauchy--Lorentz kernel `x ↦ η / (x² + η²)` for `η > 0`. -/
theorem continuous_cauchy_lorentz {η : ℝ} (hη : 0 < η) :
    Continuous (fun x : ℝ ↦ η / (x ^ 2 + η ^ 2)) :=
  continuous_const.div ((continuous_pow 2).add continuous_const) fun x ↦ by positivity

/-- Continuity of the GOE bulk slope kernel `goeSlopeKernel η` for `η > 0`. -/
theorem continuous_goeSlopeKernel {η : ℝ} (hη : 0 < η) :
    Continuous (goeSlopeKernel η) := by
  have heq : goeSlopeKernel η = fun x : ℝ ↦ 2 * η * x / (x ^ 2 + η ^ 2) ^ 2 :=
    funext fun x ↦ goeSlopeKernel_def η x
  rw [heq]
  exact (continuous_const.mul continuous_id).div
    (((continuous_pow 2).add continuous_const).pow 2) fun x ↦ by positivity

/-- Integrability of the Cauchy--Lorentz kernel `x ↦ η / (x² + η²)` on `ℝ`. -/
theorem integrable_cauchy_lorentz {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ η / (x ^ 2 + η ^ 2)) volume := by
  set γ : ℝ≥0 := ⟨η, hη.le⟩
  have hγr : (γ : ℝ) = η := rfl
  have h := ProbabilityTheory.integrable_cauchyPDFReal (0 : ℝ) (γ := γ)
  refine (h.const_mul Real.pi).congr (.of_forall fun x ↦ ?_)
  change Real.pi * ProbabilityTheory.cauchyPDFReal 0 γ x = η / (x ^ 2 + η ^ 2)
  rw [ProbabilityTheory.cauchyPDFReal_def, sub_zero, hγr]
  field_simp [Real.pi_ne_zero]

/-- `L²(ℝ)` membership of the Cauchy--Lorentz kernel `x ↦ η / (x² + η²)`. -/
theorem memLp_cauchy_lorentz {η : ℝ} (hη : 0 < η) :
    MemLp (fun x : ℝ ↦ η / (x ^ 2 + η ^ 2)) 2 volume := by
  refine (memLp_two_iff_integrable_sq (continuous_cauchy_lorentz hη).aestronglyMeasurable).mpr ?_
  refine ((integrable_cauchy_lorentz hη).const_mul η⁻¹).mono'
    ((continuous_cauchy_lorentz hη).pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [inv_mul_cancel₀ hη.ne', sq_nonneg x]

/-- Integrability of `x ↦ 1 / (x² + η²) ^ k` on `ℝ` for `k ≥ 1` and `η > 0`. -/
theorem integrable_inv_sq_add_sq_pow {η : ℝ} (hη : 0 < η) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun x : ℝ ↦ 1 / (x ^ 2 + η ^ 2) ^ k) volume := by
  refine ((integrable_cauchy_lorentz hη).const_mul (η⁻¹ * (η ^ 2)⁻¹ ^ (k - 1))).mono'
    (continuous_inv_sq_add_sq_pow hη k).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (η ^ 2) ^ (k - 1) * (x ^ 2 + η ^ 2) ≤ (x ^ 2 + η ^ 2) ^ k := by
    have hle : (η ^ 2) ^ (k - 1) ≤ (x ^ 2 + η ^ 2) ^ (k - 1) :=
      pow_le_pow_left₀ (sq_nonneg η) (by nlinarith [sq_nonneg x]) (k - 1)
    calc (η ^ 2) ^ (k - 1) * (x ^ 2 + η ^ 2)
        ≤ (x ^ 2 + η ^ 2) ^ (k - 1) * (x ^ 2 + η ^ 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (x ^ 2 + η ^ 2) ^ (k - 1 + 1) := (pow_succ _ _).symm
      _ = (x ^ 2 + η ^ 2) ^ k := by congr 1; omega
  have h2 : η⁻¹ * (η ^ 2)⁻¹ ^ (k - 1) * (η / (x ^ 2 + η ^ 2)) =
      1 / ((η ^ 2) ^ (k - 1) * (x ^ 2 + η ^ 2)) := by
    rw [inv_pow]; field_simp [hη.ne']
  rw [h2]; exact one_div_le_one_div_of_le (by positivity) h1

/-- Exact evaluation `∫ x : ℝ, 1 / (x² + η²) = π / η` for `η > 0`. -/
theorem integral_inv_sq_add_sq {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) = Real.pi / η := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.arctan (t / η) / η)
      (1 / (x ^ 2 + η ^ 2)) x := fun x ↦ by
    have hden : x ^ 2 + η ^ 2 ≠ 0 := by positivity
    refine (((Real.hasDerivAt_arctan (x / η)).comp x
      ((hasDerivAt_id x).div_const η)).div_const η).congr_deriv ?_
    field_simp [hη.ne', hden]; ring
  have hbot : Tendsto (fun t : ℝ ↦ Real.arctan (t / η) / η)
      atBot (𝓝 (-(Real.pi / 2) / η)) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (Filter.Tendsto.atBot_div_const hη tendsto_id)).div_const η
  have htop : Tendsto (fun t : ℝ ↦ Real.arctan (t / η) / η)
      atTop (𝓝 ((Real.pi / 2) / η)) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Filter.Tendsto.atTop_div_const hη tendsto_id)).div_const η
  rw [integral_of_hasDerivAt_of_tendsto h1
    (by simpa only [pow_one] using integrable_inv_sq_add_sq_pow hη 1 le_rfl) hbot htop]
  ring

private lemma integral_inv_sq_add_sq_pow_succ {η : ℝ} (hη : 0 < η) (k : ℕ) (hk : 1 ≤ k) :
    ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ (k + 1) =
      ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) * η ^ 2)) * ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ k := by
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t / (t ^ 2 + η ^ 2) ^ k)
      ((1 - 2 * (k : ℝ)) / (x ^ 2 + η ^ 2) ^ k +
        (2 * (k : ℝ) * η ^ 2) / (x ^ 2 + η ^ 2) ^ (k + 1)) x := fun x ↦ by
    have hden : x ^ 2 + η ^ 2 ≠ 0 := by positivity
    have hd : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + η ^ 2) ^ k)
        ((k : ℝ) * (x ^ 2 + η ^ 2) ^ (k - 1) * (2 * x)) x :=
      (hasDerivAt_pow k (x ^ 2 + η ^ 2)).comp x
        (by simpa using (hasDerivAt_pow 2 x).add_const (η ^ 2))
    refine ((hasDerivAt_id x).div hd (pow_ne_zero k hden)).congr_deriv ?_
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hsplit : (x ^ 2 + η ^ 2) ^ k = (x ^ 2 + η ^ 2) ^ (k - 1) * (x ^ 2 + η ^ 2) := by
      conv_lhs => rw [hk1, pow_succ]
    have hsplit2 : (x ^ 2 + η ^ 2) ^ (k + 1) =
        (x ^ 2 + η ^ 2) ^ (k - 1) * (x ^ 2 + η ^ 2) ^ 2 := by
      rw [pow_succ, hsplit]; ring
    rw [hsplit2, hsplit]; dsimp only [id_eq]; field_simp [hden]; ring
  have hlim : ∀ l : Filter ℝ, Tendsto (fun t : ℝ ↦ |t|) l atTop →
      Tendsto (fun t : ℝ ↦ t / (t ^ 2 + η ^ 2) ^ k) l (𝓝 0) := fun l hl ↦ by
    refine squeeze_zero_norm (a := fun t ↦ ((η ^ 2) ^ (k - 1))⁻¹ * |t|⁻¹) ?_ ?_
    · intro t
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (t ^ 2 + η ^ 2) ^ k)]
      by_cases ht : t = 0
      · simp [ht]
      · have htpos : 0 < |t| := abs_pos.mpr ht
        have h1 : (η ^ 2) ^ (k - 1) * t ^ 2 ≤ (t ^ 2 + η ^ 2) ^ k := by
          have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
          calc (η ^ 2) ^ (k - 1) * t ^ 2
              ≤ (t ^ 2 + η ^ 2) ^ (k - 1) * (t ^ 2 + η ^ 2) :=
                mul_le_mul (pow_le_pow_left₀ (sq_nonneg η) (by nlinarith [sq_nonneg t]) _)
                  (by nlinarith [sq_nonneg η]) (sq_nonneg t) (by positivity)
            _ = (t ^ 2 + η ^ 2) ^ k := by rw [← pow_succ, ← hk1]
        rw [← mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : |t| * ((η ^ 2) ^ (k - 1) * |t|) = (η ^ 2) ^ (k - 1) * t ^ 2 := by
          calc |t| * ((η ^ 2) ^ (k - 1) * |t|) = (η ^ 2) ^ (k - 1) * |t| ^ 2 := by ring
            _ = (η ^ 2) ^ (k - 1) * t ^ 2 := by rw [sq_abs]
        linarith
    · simpa using (tendsto_inv_atTop_zero.comp hl).const_mul ((η ^ 2) ^ (k - 1))⁻¹
  have hint1 : Integrable (fun x : ℝ ↦ (1 - 2 * (k : ℝ)) / (x ^ 2 + η ^ 2) ^ k) volume :=
    ((integrable_inv_sq_add_sq_pow hη k hk).const_mul (1 - 2 * (k : ℝ))).congr
      (.of_forall fun _ ↦ by ring)
  have hint2 : Integrable (fun x : ℝ ↦
      (2 * (k : ℝ) * η ^ 2) / (x ^ 2 + η ^ 2) ^ (k + 1)) volume :=
    ((integrable_inv_sq_add_sq_pow hη (k + 1) (by omega)).const_mul
      (2 * (k : ℝ) * η ^ 2)).congr (.of_forall fun _ ↦ by ring)
  have hzero := integral_of_hasDerivAt_of_tendsto hder (hint1.add hint2)
    (hlim atBot tendsto_abs_atBot_atTop) (hlim atTop tendsto_abs_atTop_atTop)
  rw [sub_self, integral_add hint1 hint2] at hzero
  have h1 : ∫ x : ℝ, (1 - 2 * (k : ℝ)) / (x ^ 2 + η ^ 2) ^ k =
      (1 - 2 * (k : ℝ)) * ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ k := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have h2 : ∫ x : ℝ, (2 * (k : ℝ) * η ^ 2) / (x ^ 2 + η ^ 2) ^ (k + 1) =
      (2 * (k : ℝ) * η ^ 2) * ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ (k + 1) := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [h1, h2] at hzero
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 2 * (k : ℝ) * η ^ 2 ≠ 0 := by positivity
  calc ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ (k + 1)
      = ((2 * (k : ℝ) - 1) * ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ k) / (2 * (k : ℝ) * η ^ 2) :=
        eq_div_of_mul_eq hc (by linarith)
    _ = ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) * η ^ 2)) *
          ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ k := by ring

/-- Exact evaluation `∫ x : ℝ, 1 / (x² + η²)² = π / (2 η³)` for `η > 0`. -/
theorem integral_inv_sq_add_sq_pow_two {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ 2 = Real.pi / (2 * η ^ 3) := by
  have h := integral_inv_sq_add_sq_pow_succ hη 1 le_rfl
  rw [show (1 + 1 : ℕ) = 2 from rfl] at h
  simp only [pow_one, Nat.cast_one, integral_inv_sq_add_sq hη] at h
  rw [h]; field_simp [hη.ne']; ring

/-- Exact evaluation `∫ x : ℝ, 1 / (x² + η²)³ = 3 π / (8 η⁵)` for `η > 0`. -/
theorem integral_inv_sq_add_sq_pow_three {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ 3 = 3 * Real.pi / (8 * η ^ 5) := by
  have h := integral_inv_sq_add_sq_pow_succ hη 2 (by omega)
  rw [show (2 + 1 : ℕ) = 3 from rfl, integral_inv_sq_add_sq_pow_two hη] at h
  rw [h]; field_simp [hη.ne']; ring

/-- Exact evaluation `∫ x : ℝ, 1 / (x² + η²)⁴ = 5 π / (16 η⁷)` for `η > 0`. -/
theorem integral_inv_sq_add_sq_pow_four {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ 4 = 5 * Real.pi / (16 * η ^ 7) := by
  have h := integral_inv_sq_add_sq_pow_succ hη 3 (by omega)
  rw [show (3 + 1 : ℕ) = 4 from rfl, integral_inv_sq_add_sq_pow_three hη] at h
  rw [h]; field_simp [hη.ne']; ring

/-- Exact `L²(ℝ)` norm squared of the GOE bulk slope kernel `goeSlopeKernel η`. -/
theorem integral_goeSlopeKernel_sq {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, goeSlopeKernel η x ^ 2 = Real.pi / (4 * η ^ 3) := by
  have hpt : ∀ x : ℝ, goeSlopeKernel η x ^ 2 =
      4 * η ^ 2 * (1 / (x ^ 2 + η ^ 2) ^ 3) -
        4 * η ^ 4 * (1 / (x ^ 2 + η ^ 2) ^ 4) := fun x ↦ by
    have hden : x ^ 2 + η ^ 2 ≠ 0 := by positivity
    rw [goeSlopeKernel_def]; field_simp [hden]; ring
  simp_rw [hpt]
  rw [integral_sub ((integrable_inv_sq_add_sq_pow hη 3 (by omega)).const_mul _)
      ((integrable_inv_sq_add_sq_pow hη 4 (by omega)).const_mul _),
    integral_const_mul, integral_const_mul, integral_inv_sq_add_sq_pow_three hη,
    integral_inv_sq_add_sq_pow_four hη]
  field_simp [hη.ne']; ring

/-- Pointwise quadratic upper bound on the GOE bulk Hessian kernel `goeHessKernel η`. -/
theorem goeHessKernel_sq_le (η x w : ℝ) :
    goeHessKernel η x w ^ 2 ≤
      2 * (1 / (x ^ 2 + η ^ 2)) * (1 / (w ^ 2 + η ^ 2) ^ 2) +
        2 * (1 / (x ^ 2 + η ^ 2) ^ 2) * (1 / (w ^ 2 + η ^ 2)) := by
  have hn : ∀ t : ℝ, ‖((t : ℂ) - Complex.I * η)⁻¹‖ ^ 2 =
      1 / (t ^ 2 + η ^ 2) := fun t ↦ by
    rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, one_div]; ring
  set a : ℝ := ‖((x : ℂ) - Complex.I * η)⁻¹‖
  set b : ℝ := ‖((w : ℂ) - Complex.I * η)⁻¹‖
  have hab : |goeHessKernel η x w| ≤ a * b ^ 2 + a ^ 2 * b := by
    rw [goeHessKernel_def]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [sub_eq_add_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow]
  have hsq : goeHessKernel η x w ^ 2 ≤ 2 * (a * b ^ 2) ^ 2 + 2 * (a ^ 2 * b) ^ 2 := by
    have h1 : goeHessKernel η x w ^ 2 ≤ (a * b ^ 2 + a ^ 2 * b) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    nlinarith [sq_nonneg (a * b ^ 2 - a ^ 2 * b)]
  have ha2 : a ^ 2 = 1 / (x ^ 2 + η ^ 2) := hn x
  have hb2 : b ^ 2 = 1 / (w ^ 2 + η ^ 2) := hn w
  calc goeHessKernel η x w ^ 2
      ≤ 2 * (a ^ 2 * (b ^ 2) ^ 2) + 2 * ((a ^ 2) ^ 2 * b ^ 2) := by linarith
    _ = 2 * (1 / (x ^ 2 + η ^ 2)) * (1 / (w ^ 2 + η ^ 2) ^ 2) +
          2 * (1 / (x ^ 2 + η ^ 2) ^ 2) * (1 / (w ^ 2 + η ^ 2)) := by
        rw [ha2, hb2, one_div_pow, one_div_pow]; ring

/-- Diagonal quadratic upper bound on `goeHessKernel η x x`. -/
theorem goeHessKernel_diag_sq_le {η : ℝ} (hη : 0 < η) (x : ℝ) :
    goeHessKernel η x x ^ 2 ≤ 4 * (1 / (x ^ 2 + η ^ 2) ^ 3) := by
  have h := goeHessKernel_sq_le η x x
  have hden : x ^ 2 + η ^ 2 ≠ 0 := by positivity
  calc goeHessKernel η x x ^ 2
      ≤ 2 * (1 / (x ^ 2 + η ^ 2)) * (1 / (x ^ 2 + η ^ 2) ^ 2) +
          2 * (1 / (x ^ 2 + η ^ 2) ^ 2) * (1 / (x ^ 2 + η ^ 2)) := h
    _ = 4 * (1 / (x ^ 2 + η ^ 2) ^ 3) := by field_simp [hden]; ring

/-- Continuity of the GOE bulk Hessian kernel `goeHessKernel η` on `ℝ × ℝ`. -/
theorem continuous_goeHessKernel {η : ℝ} (hη : 0 < η) :
    Continuous (fun p : ℝ × ℝ ↦ goeHessKernel η p.1 p.2) := by
  have hinv : Continuous (fun t : ℝ ↦ ((t : ℂ) - Complex.I * η)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h ↦ by
      have := congrArg Complex.im h; simp [hη.ne'] at this
  have heq : (fun p : ℝ × ℝ ↦ goeHessKernel η p.1 p.2) = fun p : ℝ × ℝ ↦
      (-(((p.1 : ℂ) - Complex.I * η)⁻¹ * ((p.2 : ℂ) - Complex.I * η)⁻¹ ^ 2) -
        ((p.1 : ℂ) - Complex.I * η)⁻¹ ^ 2 * ((p.2 : ℂ) - Complex.I * η)⁻¹).im :=
    funext fun p ↦ goeHessKernel_def η p.1 p.2
  rw [heq]
  exact Complex.continuous_im.comp
    ((((hinv.comp continuous_fst).mul ((hinv.comp continuous_snd).pow 2)).neg).sub
      (((hinv.comp continuous_fst).pow 2).mul (hinv.comp continuous_snd)))

/-- Integrability of the diagonal squared Hessian kernel `x ↦ goeHessKernel η x x ^ 2`. -/
theorem integrable_goeHessKernel_diag_sq {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ goeHessKernel η x x ^ 2) volume := by
  refine ((integrable_inv_sq_add_sq_pow hη 3 (by omega)).const_mul 4).mono'
    (((continuous_goeHessKernel hη).comp (continuous_id.prodMk continuous_id)).pow
      2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact goeHessKernel_diag_sq_le hη x

/-- Upper bound `∫ x, goeHessKernel η x x ^ 2 ≤ 3 π / (2 η⁵)` on the diagonal Hessian norm. -/
theorem integral_goeHessKernel_diag_sq_le {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, goeHessKernel η x x ^ 2 ≤ 3 * Real.pi / (2 * η ^ 5) := by
  calc ∫ x : ℝ, goeHessKernel η x x ^ 2
      ≤ ∫ x : ℝ, 4 * (1 / (x ^ 2 + η ^ 2) ^ 3) :=
        integral_mono (integrable_goeHessKernel_diag_sq hη)
          ((integrable_inv_sq_add_sq_pow hη 3 (by omega)).const_mul 4)
          (goeHessKernel_diag_sq_le hη)
    _ = 4 * ∫ x : ℝ, 1 / (x ^ 2 + η ^ 2) ^ 3 := integral_const_mul _ _
    _ = 3 * Real.pi / (2 * η ^ 5) := by
        rw [integral_inv_sq_add_sq_pow_three hη]; field_simp [hη.ne']; ring

/-- Integrability of `goeHessKernel η ^ 2` on `ℝ × ℝ`. -/
theorem integrable_goeHessKernel_sq_prod {η : ℝ} (hη : 0 < η) :
    Integrable (fun p : ℝ × ℝ ↦ goeHessKernel η p.1 p.2 ^ 2) (volume.prod volume) := by
  have h1 := integrable_inv_sq_add_sq_pow hη 1 le_rfl
  have h2 := integrable_inv_sq_add_sq_pow hη 2 (by omega)
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      2 * (1 / (p.1 ^ 2 + η ^ 2) ^ 1 * (1 / (p.2 ^ 2 + η ^ 2) ^ 2)) +
      2 * (1 / (p.1 ^ 2 + η ^ 2) ^ 2 * (1 / (p.2 ^ 2 + η ^ 2) ^ 1))) (volume.prod volume) :=
    ((h1.mul_prod h2).const_mul 2).add ((h2.mul_prod h1).const_mul 2)
  refine hdom.mono' ((continuous_goeHessKernel hη).pow 2).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [pow_one, mul_assoc] using goeHessKernel_sq_le η p.1 p.2

/-- Exact `L²(ℝ × ℝ)` norm squared of the GOE bulk Hessian kernel `goeHessKernel η`. -/
theorem integral_goeHessKernel_sq_prod {η : ℝ} (hη : 0 < η) :
    ∫ p : ℝ × ℝ, goeHessKernel η p.1 p.2 ^ 2 ∂(volume.prod volume) =
      3 * Real.pi ^ 2 / (4 * η ^ 4) := by
  let a : ℝ → ℝ := fun t ↦ t / (t ^ 2 + η ^ 2)
  let b : ℝ → ℝ := fun t ↦ η / (t ^ 2 + η ^ 2)
  let c : ℝ → ℝ := fun t ↦ (t ^ 2 - η ^ 2) / (t ^ 2 + η ^ 2) ^ 2
  let d : ℝ → ℝ := fun t ↦ 2 * η * t / (t ^ 2 + η ^ 2) ^ 2
  have hr_re : ∀ t : ℝ, (((t : ℂ) - Complex.I * η)⁻¹).re = a t := fun t ↦ by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp only [a, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hr_im : ∀ t : ℝ, (((t : ℂ) - Complex.I * η)⁻¹).im = b t := fun t ↦ by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [b, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hr2_re : ∀ t : ℝ, (((t : ℂ) - Complex.I * η)⁻¹ ^ 2).re = c t := fun t ↦ by
    rw [sq, Complex.mul_re, hr_re, hr_im]
    dsimp only [a, b, c]
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← sq]; ring
  have hr2_im : ∀ t : ℝ, (((t : ℂ) - Complex.I * η)⁻¹ ^ 2).im = d t := fun t ↦ by
    rw [sq, Complex.mul_im, hr_re, hr_im]
    dsimp only [a, b, d]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, ← sq]; ring
  have hK_eq : ∀ x w : ℝ, goeHessKernel η x w =
      -(a x * d w + d x * a w) - (b x * c w + c x * b w) := fun x w ↦ by
    rw [goeHessKernel_def, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.mul_im,
      hr_re x, hr_im x, hr2_re x, hr2_im x, hr_re w, hr_im w, hr2_re w, hr2_im w]
    ring
  have hp1 := integrable_inv_sq_add_sq_pow hη 1 le_rfl
  have hp2 := integrable_inv_sq_add_sq_pow hη 2 (by omega)
  have hp3 := integrable_inv_sq_add_sq_pow hη 3 (by omega)
  have hp4 := integrable_inv_sq_add_sq_pow hη 4 (by omega)
  have hp1' : Integrable (fun t : ℝ ↦ 1 / (t ^ 2 + η ^ 2)) volume := by
    simpa only [pow_one] using hp1
  have hpt_A : ∀ t : ℝ, a t ^ 2 =
      1 / (t ^ 2 + η ^ 2) - η ^ 2 * (1 / (t ^ 2 + η ^ 2) ^ 2) := fun t ↦ by
    dsimp only [a]; have hden : t ^ 2 + η ^ 2 ≠ 0 := by positivity
    rw [div_pow]; field_simp [hden]; ring
  have hpt_B : ∀ t : ℝ, b t ^ 2 = η ^ 2 * (1 / (t ^ 2 + η ^ 2) ^ 2) := fun t ↦ by
    dsimp only [b]; rw [div_pow]; ring
  have hpt_C : ∀ t : ℝ, c t ^ 2 =
      (1 / (t ^ 2 + η ^ 2) ^ 2 - 4 * η ^ 2 * (1 / (t ^ 2 + η ^ 2) ^ 3)) +
        4 * η ^ 4 * (1 / (t ^ 2 + η ^ 2) ^ 4) := fun t ↦ by
    dsimp only [c]; have hden : t ^ 2 + η ^ 2 ≠ 0 := by positivity
    rw [div_pow, ← pow_mul]; field_simp [hden]; ring
  have hpt_D : ∀ t : ℝ, d t ^ 2 = goeSlopeKernel η t ^ 2 := fun t ↦ by
    dsimp only [d]; rw [goeSlopeKernel_def]
  have hpt_AD : ∀ t : ℝ, a t * d t =
      2 * η * (1 / (t ^ 2 + η ^ 2) ^ 2) - 2 * η ^ 3 * (1 / (t ^ 2 + η ^ 2) ^ 3) := fun t ↦ by
    dsimp only [a, d]; have hden : t ^ 2 + η ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hpt_BC : ∀ t : ℝ, b t * c t =
      η * (1 / (t ^ 2 + η ^ 2) ^ 2) - 2 * η ^ 3 * (1 / (t ^ 2 + η ^ 2) ^ 3) := fun t ↦ by
    dsimp only [b, c]; have hden : t ^ 2 + η ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hA_int : Integrable (fun t : ℝ ↦ a t ^ 2) volume :=
    (hp1'.sub (hp2.const_mul _)).congr (.of_forall fun t ↦ (hpt_A t).symm)
  have hB_int : Integrable (fun t : ℝ ↦ b t ^ 2) volume :=
    (hp2.const_mul _).congr (.of_forall fun t ↦ (hpt_B t).symm)
  have hC_int : Integrable (fun t : ℝ ↦ c t ^ 2) volume :=
    ((hp2.sub (hp3.const_mul _)).add (hp4.const_mul _)).congr
      (.of_forall fun t ↦ (hpt_C t).symm)
  have hD_int : Integrable (fun t : ℝ ↦ d t ^ 2) volume := by
    have hpt : ∀ t : ℝ, d t ^ 2 =
        4 * η ^ 2 * (1 / (t ^ 2 + η ^ 2) ^ 3) -
          4 * η ^ 4 * (1 / (t ^ 2 + η ^ 2) ^ 4) := fun t ↦ by
      dsimp only [d]; have hden : t ^ 2 + η ^ 2 ≠ 0 := by positivity
      rw [div_pow, ← pow_mul]; field_simp [hden]; ring
    exact ((hp3.const_mul _).sub (hp4.const_mul _)).congr (.of_forall fun t ↦ (hpt t).symm)
  have hAD_int : Integrable (fun t : ℝ ↦ a t * d t) volume :=
    ((hp2.const_mul _).sub (hp3.const_mul _)).congr (.of_forall fun t ↦ (hpt_AD t).symm)
  have hBC_int : Integrable (fun t : ℝ ↦ b t * c t) volume :=
    ((hp2.const_mul _).sub (hp3.const_mul _)).congr (.of_forall fun t ↦ (hpt_BC t).symm)
  have hca : Continuous a :=
    continuous_id.div ((continuous_pow 2).add continuous_const) fun t ↦ by positivity
  have hcb : Continuous b := continuous_cauchy_lorentz hη
  have hcc : Continuous c :=
    ((continuous_pow 2).sub continuous_const).div
      (((continuous_pow 2).add continuous_const).pow 2) fun t ↦ by positivity
  have hcd : Continuous d :=
    (continuous_const.mul continuous_id).div
      (((continuous_pow 2).add continuous_const).pow 2) fun t ↦ by positivity
  have hprod_int : ∀ {u v : ℝ → ℝ}, Continuous u → Continuous v →
      Integrable (fun t ↦ u t ^ 2) volume → Integrable (fun t ↦ v t ^ 2) volume →
      Integrable (fun t ↦ u t * v t) volume := fun {u v} hu hv hu2 hv2 ↦
    (hu2.add hv2).mono' (hu.mul hv).aestronglyMeasurable (.of_forall fun t ↦ by
      change ‖u t * v t‖ ≤ u t ^ 2 + v t ^ 2
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|u t| - |v t|), abs_mul (u t) (v t), sq_abs (u t), sq_abs (v t)])
  have hAB_int := hprod_int hca hcb hA_int hB_int
  have hAC_int := hprod_int hca hcc hA_int hC_int
  have hBD_int := hprod_int hcb hcd hB_int hD_int
  have hCD_int := hprod_int hcc hcd hC_int hD_int
  have hodd_zero : ∀ f : ℝ → ℝ, (∀ t, f (-t) = -f t) → ∫ t : ℝ, f t = 0 := fun f hf ↦ by
    have h1 := integral_neg_eq_self f volume
    have h2 : (fun t : ℝ ↦ f (-t)) = fun t ↦ -f t := funext hf
    rw [h2, integral_neg] at h1; linarith
  have hi_A : ∫ t : ℝ, a t ^ 2 = Real.pi / (2 * η) := by
    rw [integral_congr_ae (.of_forall hpt_A), integral_sub hp1' (hp2.const_mul _),
      integral_const_mul, integral_inv_sq_add_sq hη, integral_inv_sq_add_sq_pow_two hη]
    field_simp [hη.ne']; ring
  have hi_B : ∫ t : ℝ, b t ^ 2 = Real.pi / (2 * η) := by
    rw [integral_congr_ae (.of_forall hpt_B), integral_const_mul,
      integral_inv_sq_add_sq_pow_two hη]
    field_simp [hη.ne']
  have hi_C : ∫ t : ℝ, c t ^ 2 = Real.pi / (4 * η ^ 3) := by
    have hsub_int : Integrable (fun t : ℝ ↦
        1 / (t ^ 2 + η ^ 2) ^ 2 - 4 * η ^ 2 * (1 / (t ^ 2 + η ^ 2) ^ 3)) volume :=
      hp2.sub (hp3.const_mul _)
    rw [integral_congr_ae (.of_forall hpt_C),
      integral_add hsub_int (hp4.const_mul _),
      integral_sub hp2 (hp3.const_mul _), integral_const_mul, integral_const_mul,
      integral_inv_sq_add_sq_pow_two hη, integral_inv_sq_add_sq_pow_three hη,
      integral_inv_sq_add_sq_pow_four hη]
    field_simp [hη.ne']; ring
  have hi_D : ∫ t : ℝ, d t ^ 2 = Real.pi / (4 * η ^ 3) := by
    rw [integral_congr_ae (.of_forall hpt_D), integral_goeSlopeKernel_sq hη]
  have hi_AD : ∫ t : ℝ, a t * d t = Real.pi / (4 * η ^ 2) := by
    rw [integral_congr_ae (.of_forall hpt_AD),
      integral_sub (hp2.const_mul _) (hp3.const_mul _), integral_const_mul,
      integral_const_mul, integral_inv_sq_add_sq_pow_two hη,
      integral_inv_sq_add_sq_pow_three hη]
    field_simp [hη.ne']; ring
  have hi_BC : ∫ t : ℝ, b t * c t = -(Real.pi / (4 * η ^ 2)) := by
    rw [integral_congr_ae (.of_forall hpt_BC),
      integral_sub (hp2.const_mul _) (hp3.const_mul _), integral_const_mul,
      integral_const_mul, integral_inv_sq_add_sq_pow_two hη,
      integral_inv_sq_add_sq_pow_three hη]
    field_simp [hη.ne']; ring
  rw [integral_prod _ (integrable_goeHessKernel_sq_prod hη)]
  let U : ℝ → ℝ → ℝ := fun x w ↦ a x * d w + d x * a w
  let V : ℝ → ℝ → ℝ := fun x w ↦ b x * c w + c x * b w
  have hinner : ∀ x : ℝ, ∫ w : ℝ, goeHessKernel η x w ^ 2 =
      (a x ^ 2 * (Real.pi / (4 * η ^ 3)) + d x ^ 2 * (Real.pi / (2 * η)) +
        2 * (a x * d x) * (Real.pi / (4 * η ^ 2))) +
      (b x ^ 2 * (Real.pi / (4 * η ^ 3)) + c x ^ 2 * (Real.pi / (2 * η)) +
        2 * (b x * c x) * -(Real.pi / (4 * η ^ 2))) := fun x ↦ by
    have hpt_w : ∀ w : ℝ, goeHessKernel η x w ^ 2 =
        (U x w ^ 2 + V x w ^ 2) + 2 * (U x w * V x w) := fun w ↦ by
      rw [hK_eq x w]; dsimp only [U, V]; ring
    have hU2_int : Integrable (fun w : ℝ ↦ U x w ^ 2) volume := by
      have heq : (fun w : ℝ ↦ U x w ^ 2) = fun w ↦
          (a x ^ 2 * d w ^ 2 + d x ^ 2 * a w ^ 2) + 2 * (a x * d x) * (a w * d w) :=
        funext fun w ↦ by dsimp only [U]; ring
      rw [heq]
      exact ((hD_int.const_mul _).add (hA_int.const_mul _)).add (hAD_int.const_mul _)
    have hV2_int : Integrable (fun w : ℝ ↦ V x w ^ 2) volume := by
      have heq : (fun w : ℝ ↦ V x w ^ 2) = fun w ↦
          (b x ^ 2 * c w ^ 2 + c x ^ 2 * b w ^ 2) + 2 * (b x * c x) * (b w * c w) :=
        funext fun w ↦ by dsimp only [V]; ring
      rw [heq]
      exact ((hC_int.const_mul _).add (hB_int.const_mul _)).add (hBC_int.const_mul _)
    have hUV_int : Integrable (fun w : ℝ ↦ 2 * (U x w * V x w)) volume := by
      have heq : (fun w : ℝ ↦ 2 * (U x w * V x w)) = fun w ↦
          ((2 * (a x * b x) * (c w * d w) + 2 * (a x * c x) * (b w * d w)) +
            2 * (d x * b x) * (a w * c w)) + 2 * (d x * c x) * (a w * b w) :=
        funext fun w ↦ by dsimp only [U, V]; ring
      rw [heq]
      exact (((hCD_int.const_mul _).add (hBD_int.const_mul _)).add
        (hAC_int.const_mul _)).add (hAB_int.const_mul _)
    have hUV_zero : ∫ w : ℝ, 2 * (U x w * V x w) = 0 :=
      hodd_zero _ fun w ↦ by dsimp only [U, V, a, b, c, d]; ring
    have hU2_val : ∫ w : ℝ, U x w ^ 2 =
        a x ^ 2 * (Real.pi / (4 * η ^ 3)) + d x ^ 2 * (Real.pi / (2 * η)) +
          2 * (a x * d x) * (Real.pi / (4 * η ^ 2)) := by
      have heq : (fun w : ℝ ↦ U x w ^ 2) = fun w ↦
          (a x ^ 2 * d w ^ 2 + d x ^ 2 * a w ^ 2) + 2 * (a x * d x) * (a w * d w) :=
        funext fun w ↦ by dsimp only [U]; ring
      have h12 : Integrable (fun w : ℝ ↦ a x ^ 2 * d w ^ 2 + d x ^ 2 * a w ^ 2) volume :=
        (hD_int.const_mul _).add (hA_int.const_mul _)
      rw [heq, integral_add h12 (hAD_int.const_mul _),
        integral_add (hD_int.const_mul _) (hA_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hi_D, hi_A, hi_AD]
    have hV2_val : ∫ w : ℝ, V x w ^ 2 =
        b x ^ 2 * (Real.pi / (4 * η ^ 3)) + c x ^ 2 * (Real.pi / (2 * η)) +
          2 * (b x * c x) * -(Real.pi / (4 * η ^ 2)) := by
      have heq : (fun w : ℝ ↦ V x w ^ 2) = fun w ↦
          (b x ^ 2 * c w ^ 2 + c x ^ 2 * b w ^ 2) + 2 * (b x * c x) * (b w * c w) :=
        funext fun w ↦ by dsimp only [V]; ring
      have h12 : Integrable (fun w : ℝ ↦ b x ^ 2 * c w ^ 2 + c x ^ 2 * b w ^ 2) volume :=
        (hC_int.const_mul _).add (hB_int.const_mul _)
      rw [heq, integral_add h12 (hBC_int.const_mul _),
        integral_add (hC_int.const_mul _) (hB_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hi_C, hi_B, hi_BC]
    have hU2V2_int : Integrable (fun w : ℝ ↦ U x w ^ 2 + V x w ^ 2) volume := hU2_int.add hV2_int
    rw [integral_congr_ae (.of_forall hpt_w), integral_add hU2V2_int hUV_int,
      integral_add hU2_int hV2_int, hUV_zero, add_zero, hU2_val, hV2_val]
  rw [integral_congr_ae (.of_forall hinner)]
  have h1 := hA_int.mul_const (Real.pi / (4 * η ^ 3))
  have h2 := hD_int.mul_const (Real.pi / (2 * η))
  have h3 : Integrable (fun x : ℝ ↦ 2 * (a x * d x) * (Real.pi / (4 * η ^ 2))) volume :=
    (hAD_int.const_mul 2).mul_const _
  have h4 := hB_int.mul_const (Real.pi / (4 * η ^ 3))
  have h5 := hC_int.mul_const (Real.pi / (2 * η))
  have h6 : Integrable (fun x : ℝ ↦ 2 * (b x * c x) * -(Real.pi / (4 * η ^ 2))) volume :=
    (hBC_int.const_mul 2).mul_const _
  have h12 : Integrable (fun x : ℝ ↦
      a x ^ 2 * (Real.pi / (4 * η ^ 3)) + d x ^ 2 * (Real.pi / (2 * η))) volume := h1.add h2
  have h123 : Integrable (fun x : ℝ ↦
      a x ^ 2 * (Real.pi / (4 * η ^ 3)) + d x ^ 2 * (Real.pi / (2 * η)) +
        2 * (a x * d x) * (Real.pi / (4 * η ^ 2))) volume := h12.add h3
  have h45 : Integrable (fun x : ℝ ↦
      b x ^ 2 * (Real.pi / (4 * η ^ 3)) + c x ^ 2 * (Real.pi / (2 * η))) volume := h4.add h5
  have h456 : Integrable (fun x : ℝ ↦
      b x ^ 2 * (Real.pi / (4 * η ^ 3)) + c x ^ 2 * (Real.pi / (2 * η)) +
        2 * (b x * c x) * -(Real.pi / (4 * η ^ 2))) volume := h45.add h6
  rw [integral_add h123 h456, integral_add h12 h3, integral_add h1 h2,
    integral_add h45 h6, integral_add h4 h5]
  simp only [integral_mul_const, integral_const_mul, hi_A, hi_B, hi_C, hi_D, hi_AD, hi_BC]
  field_simp [hη.ne']; ring

private lemma fourier_cauchy_lorentz {η : ℝ} (hη : 0 < η) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((η / (x ^ 2 + η ^ 2) : ℝ) : ℂ)) ξ =
      ((Real.pi * Real.exp (-(2 * Real.pi * η * |ξ|)) : ℝ) : ℂ) := by
  set γ : ℝ≥0 := ⟨η, hη.le⟩
  have hγ : γ ≠ 0 := by intro h; exact hη.ne' (congrArg NNReal.toReal h)
  have hγr : (γ : ℝ) = η := rfl
  have hosc := TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ
    (-(2 * Real.pi * ξ))
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
        ((η / (x ^ 2 + η ^ 2) : ℝ) : ℂ)) =
      fun x : ℝ ↦ (Real.pi : ℂ) *
        (Complex.exp (↑(-(2 * Real.pi * ξ)) * x * Complex.I) *
          (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)) := by
    ext x
    have hreal : η / (x ^ 2 + η ^ 2) = Real.pi * ProbabilityTheory.cauchyPDFReal 0 γ x := by
      rw [ProbabilityTheory.cauchyPDFReal_def, sub_zero, hγr]
      field_simp [Real.pi_ne_zero]
    rw [smul_eq_mul, hreal]
    have harg : (↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I =
        ↑(-(2 * Real.pi * ξ)) * (x : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.ofReal_mul]; ring
  rw [hpt, integral_const_mul, hosc]
  rw [hγr, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    ← Complex.ofReal_mul]
  congr 1; congr 1; congr 1; ring

/-- `H^{1/2}` Plancherel upper bound for the `β = 2` sine-kernel pair-repulsion energy of the
Cauchy--Lorentz kernel `x ↦ η / (x² + η²)`. -/
theorem pairRepulsion_cauchy_lorentz_le {η : ℝ} (hη : 0 < η) :
    (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ,
        (η / (x ^ 2 + η ^ 2) - η / (y ^ 2 + η ^ 2)) ^ 2 * sineKernel x y ^ 2 ≤
      1 / (8 * η ^ 2) := by
  rw [pairRepulsion_eq_plancherel (integrable_cauchy_lorentz hη) (memLp_cauchy_lorentz hη)]
  have hnorm : ∀ ξ : ℝ,
      ‖𝓕 (fun x : ℝ ↦ ((η / (x ^ 2 + η ^ 2) : ℝ) : ℂ)) ξ‖ ^ 2 =
        Real.pi ^ 2 * Real.exp (-(4 * Real.pi * η * |ξ|)) := fun ξ ↦ by
    rw [fourier_cauchy_lorentz hη ξ, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  simp_rw [hnorm]
  set a : ℝ := 4 * Real.pi * η
  have ha : 0 < a := by positivity
  have hpos : IntegrableOn (fun ξ : ℝ ↦ ξ * Real.exp (-(a * ξ))) (Ioi 0) volume := by
    have hcont : Continuous (fun ξ : ℝ ↦ ξ * Real.exp (-(a * ξ))) := by fun_prop
    have hdom0 : IntegrableOn (fun ξ : ℝ ↦ (2 / a) * Real.exp (-(a / 2) * ξ))
        (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul (2 / a)
    have hdom : IntegrableOn (fun ξ : ℝ ↦ (2 / a) * Real.exp (-(a / 2 * ξ)))
        (Ioi 0) volume :=
      hdom0.congr_fun (fun ξ _ ↦ by ring_nf) measurableSet_Ioi
    refine hdom.mono' hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦ ?_)
    have hξ0 : 0 < ξ := mem_Ioi.mp hξ
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : a / 2 * ξ ≤ Real.exp (a / 2 * ξ) := by
      linarith [Real.add_one_le_exp (a / 2 * ξ)]
    have hmul : ξ ≤ (2 / a) * Real.exp (a / 2 * ξ) := by
      have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 / a)
      have hl : (2 / a) * (a / 2 * ξ) = ξ := by field_simp [ha.ne']
      linarith
    calc ξ * Real.exp (-(a * ξ))
        ≤ ((2 / a) * Real.exp (a / 2 * ξ)) * Real.exp (-(a * ξ)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (2 / a) * Real.exp (-(a / 2 * ξ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have heven : Integrable (fun ξ : ℝ ↦ |ξ| * Real.exp (-(a * |ξ|))) volume := by
    have hneg : IntegrableOn (fun ξ : ℝ ↦ |ξ| * Real.exp (-(a * |ξ|))) (Iic 0) volume := by
      have hcomp :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi 0)
          (f := fun ξ ↦ ξ * Real.exp (-(a * ξ)))
      rw [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext x; simp] at hcomp
      exact ((hcomp.mpr hpos).congr_fun (fun ξ hξ ↦ by
        simp only [Function.comp_def, abs_of_neg (mem_Iio.mp hξ)])
        measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
    have hpos' : IntegrableOn (fun ξ : ℝ ↦ |ξ| * Real.exp (-(a * |ξ|))) (Ioi 0) volume :=
      hpos.congr_fun (fun ξ hξ ↦ by rw [abs_of_pos (mem_Ioi.mp hξ)]) measurableSet_Ioi
    have hunion := hneg.union hpos'
    rwa [Iic_union_Ioi, integrableOn_univ] at hunion
  have hint_ub : Integrable
      (fun ξ : ℝ ↦ |ξ| * (Real.pi ^ 2 * Real.exp (-(a * |ξ|)))) volume :=
    (heven.const_mul (Real.pi ^ 2)).congr (.of_forall fun ξ ↦ by ring)
  have hint_lhs : Integrable (fun ξ : ℝ ↦
      min |ξ| 1 * (Real.pi ^ 2 * Real.exp (-(a * |ξ|)))) volume :=
    hint_ub.mono' (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hle : ∫ ξ : ℝ, min |ξ| 1 * (Real.pi ^ 2 * Real.exp (-(a * |ξ|))) ≤
      ∫ ξ : ℝ, |ξ| * (Real.pi ^ 2 * Real.exp (-(a * |ξ|))) :=
    integral_mono hint_lhs hint_ub fun ξ ↦
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have heval : ∫ ξ : ℝ, |ξ| * (Real.pi ^ 2 * Real.exp (-(a * |ξ|))) = 1 / (8 * η ^ 2) := by
    have hiic : ∫ ξ in Iic (0 : ℝ), |ξ| * Real.exp (-(a * |ξ|)) =
        ∫ ξ in Ioi (0 : ℝ), ξ * Real.exp (-(a * ξ)) := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
      have hmp :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding
          (fun ξ : ℝ ↦ ξ * Real.exp (-(a * ξ))) (Ioi 0)
      rw [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext x; simp] at hmp
      rw [← hmp]
      refine setIntegral_congr_fun measurableSet_Iio fun ξ hξ ↦ ?_
      rw [abs_of_neg (mem_Iio.mp hξ)]
    have hioi : ∫ ξ in Ioi (0 : ℝ), |ξ| * Real.exp (-(a * |ξ|)) =
        ∫ ξ in Ioi (0 : ℝ), ξ * Real.exp (-(a * ξ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ by rw [abs_of_pos (mem_Ioi.mp hξ)]
    have hsplit : ∫ ξ : ℝ, |ξ| * Real.exp (-(a * |ξ|)) =
        2 * ∫ ξ in Ioi (0 : ℝ), ξ * Real.exp (-(a * ξ)) := by
      have hadd := intervalIntegral.integral_Iic_add_Ioi
        (b := (0 : ℝ)) heven.integrableOn heven.integrableOn
      linarith
    have hpow := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 ha
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpow
    have hpull : ∫ ξ : ℝ, |ξ| * (Real.pi ^ 2 * Real.exp (-(a * |ξ|))) =
        Real.pi ^ 2 * ∫ ξ : ℝ, |ξ| * Real.exp (-(a * |ξ|)) := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [hpull, hsplit, hpow]
    dsimp only [a]; field_simp [Real.pi_ne_zero, hη.ne']; ring
  linarith

end ProbabilityTheory

end
