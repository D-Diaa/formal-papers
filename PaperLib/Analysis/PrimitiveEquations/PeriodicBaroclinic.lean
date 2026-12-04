module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicSynth

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Composite Periodic Fourier Norms and Baroclinic Vertical Velocity

Establishes Fourier-series characterizations for the composite Sobolev norms
(`scalarGradHkNormSq`, `horizHkNormSq`, `horizGradHkNormSq`), proves that
`weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh` has weak vertical derivative
`-weakHorizDiv (periodicBox L₁ L₂ h) uh`, characterizes the Fourier coefficients of baroclinic
vertical velocities, proves the exact `(4 * h ^ 2 + 1)` baroclinic `H¹` and `H²` bounds, and
synthesizes periodic odd baroclinic vertical velocities from barotropic divergence-free Fourier
data.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

/-! ### 1. Composite periodic Fourier norm equivalences -/

section CompositeFourierNorms

/-- Squared Euclidean norm of the `k`-th Fourier mode of a horizontal velocity field `uh`. -/
def horizModeNormSq (L₁ L₂ h : ℝ)
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) (k : Mode3) : ℝ :=
  ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k‖ ^ 2 +
    ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k‖ ^ 2

theorem horizModeNormSq_def (L₁ L₂ h : ℝ)
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) (k : Mode3) :
    horizModeNormSq L₁ L₂ h uh k =
      ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k‖ ^ 2 +
        ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k‖ ^ 2 := rfl

theorem horizModeNormSq_nonneg (L₁ L₂ h : ℝ)
    (uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) (k : Mode3) :
    0 ≤ horizModeNormSq L₁ L₂ h uh k := by
  rw [horizModeNormSq_def]; positivity

@[simp] theorem horizModeNormSq_zero (L₁ L₂ h : ℝ) (k : Mode3) :
    horizModeNormSq L₁ L₂ h 0 k = 0 := by
  rw [horizModeNormSq_def]
  change ‖perFourierCoeff L₁ L₂ h 0 k‖ ^ 2 + ‖perFourierCoeff L₁ L₂ h 0 k‖ ^ 2 = 0
  simp [perFourierCoeff_zero]

private lemma weakPartialDeriv_ext_props {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {s : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h (s + 1) u)
    (hper : IsBoxPeriodicAE L₁ L₂ h u) (j : Fin 3) :
    MemPeriodicDomainHk L₁ L₂ h s (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u) ∧
    IsBoxPeriodicAE L₁ L₂ h (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u) ∧
    domainHkNormSq (periodicBox L₁ L₂ h) s (weakPartialDeriv (periodicBox L₁ L₂ h) j u) =
      domainHkNormSq (periodicBox L₁ L₂ h) s (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u) ∧
    ∀ k : Mode3,
      ‖perFourierCoeff L₁ L₂ h (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u) k‖ ^ 2 =
        modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 := by
  have hae := weakPartialDeriv_extPeriodicBox_ae_eq_periodicBox (hu.2.mono (by omega)) j
  have hmem : MemPeriodicDomainHk L₁ L₂ h s (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u) :=
    ⟨(hu.1.weakPartialDeriv_mem j).congr_ae hae.symm, hu.2.weakPartialDeriv_mem j⟩
  have hper_d := hper.weakPartialDeriv_ext (hu.2.mono (by omega)) j
  refine ⟨hmem, hper_d, domainHkNormSq_congr_ae hae.symm, fun k ↦ ?_⟩
  rw [perFourierCoeff_congr_ae hae, perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh
    (hu.2.mono (by omega)) hper j k, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem summable_modeFreqSq_mul_modeWeight {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {s : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h (s + 1) u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    Summable (fun k : Mode3 ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) := by
  have hs := summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hu hper
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos s k).le) (sq_nonneg _))
    (fun k ↦ ?_) hs
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [modeWeight_def, modeWeight_def, pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith)
    (pow_nonneg (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]) s)

theorem scalarGradHkNormSq_zero_eq_tsum {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h 1 u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    scalarGradHkNormSq (periodicBox L₁ L₂ h) 0 u =
      boxVolume L₁ L₂ h * ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 := by
  have hsum_j : ∀ j : Fin 3,
      Summable (fun k : Mode3 ↦
        modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) := fun j ↦ by
    obtain ⟨hmem, hper_d, _, hfc⟩ := weakPartialDeriv_ext_props hL₁ hL₂ hh (s := 0) hu hper j
    simpa only [modeWeight_def, pow_zero, one_mul, hfc] using
      summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hmem hper_d
  have hterm : ∀ j : Fin 3,
      domainHkNormSq (periodicBox L₁ L₂ h) 0 (weakPartialDeriv (periodicBox L₁ L₂ h) j u) =
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 := fun j ↦ by
    obtain ⟨hmem, _, hnorm, hfc⟩ := weakPartialDeriv_ext_props hL₁ hL₂ hh (s := 0) hu hper j
    rw [hnorm, domainHkNormSq_zero_eq_fourierHkSq hL₁ hL₂ hh hmem.1, fourierHkSq_def]
    congr 1; exact tsum_congr fun k ↦ by simp only [modeWeight_def, pow_zero, one_mul, hfc]
  rw [scalarGradHkNormSq_apply, hterm 0, hterm 1, hterm 2, ← mul_add, ← mul_add,
    ← (hsum_j 0).tsum_add (hsum_j 1), ← ((hsum_j 0).add (hsum_j 1)).tsum_add (hsum_j 2)]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [modeFreqSq_def, Fin.sum_univ_three]; ring

theorem scalarGradHkNormSq_one_eq_tsum {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h 2 u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    scalarGradHkNormSq (periodicBox L₁ L₂ h) 1 u =
      boxVolume L₁ L₂ h * ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * (1 + modeFreqSq L₁ L₂ h k) *
          ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 := by
  have hsum_j : ∀ j : Fin 3,
      Summable (fun k : Mode3 ↦
        (1 + modeFreqSq L₁ L₂ h k) *
          (modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2)) := fun j ↦ by
    obtain ⟨hmem, hper_d, _, hfc⟩ := weakPartialDeriv_ext_props hL₁ hL₂ hh (s := 1) hu hper j
    simpa only [modeWeight_def, pow_one, hfc] using
      summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hmem hper_d
  have hterm : ∀ j : Fin 3,
      domainHkNormSq (periodicBox L₁ L₂ h) 1 (weakPartialDeriv (periodicBox L₁ L₂ h) j u) =
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          (1 + modeFreqSq L₁ L₂ h k) *
            (modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) := fun j ↦ by
    obtain ⟨hmem, hper_d, hnorm, hfc⟩ := weakPartialDeriv_ext_props hL₁ hL₂ hh (s := 1) hu hper j
    rw [hnorm, domainHkNormSq_one_eq_fourierHkSq hL₁ hL₂ hh hmem hper_d, fourierHkSq_def]
    congr 1; exact tsum_congr fun k ↦ by simp only [modeWeight_def, pow_one, hfc]
  rw [scalarGradHkNormSq_apply, hterm 0, hterm 1, hterm 2, ← mul_add, ← mul_add,
    ← (hsum_j 0).tsum_add (hsum_j 1), ← ((hsum_j 0).add (hsum_j 1)).tsum_add (hsum_j 2)]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [modeFreqSq_def, Fin.sum_univ_three]; ring

theorem scalarGradHkNormSq_two_bounds_tsum {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h 3 u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 u ≤
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k *
            (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
            ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 ∧
      boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k *
            (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
            ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 ≤
        scalarGradHkNormSq (periodicBox L₁ L₂ h) 2 u := by
  have hsum_j : ∀ j : Fin 3,
      Summable (fun k : Mode3 ↦
        modeWeight L₁ L₂ h 2 k *
          (modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2)) := fun j ↦ by
    obtain ⟨hmem, hper_d, _, hfc⟩ := weakPartialDeriv_ext_props hL₁ hL₂ hh (s := 2) hu hper j
    simpa only [hfc] using summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hmem hper_d
  have hsum_up_j : ∀ j : Fin 3,
      Summable (fun k : Mode3 ↦
        (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
          (modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2)) := fun j ↦
    Summable.of_nonneg_of_le
      (fun k ↦ by positivity [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
      (fun k ↦ mul_le_mul_of_nonneg_right (by
        rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
        (by positivity))
      (hsum_j j)
  have hsum_lo_j : ∀ j : Fin 3,
      Summable (fun k : Mode3 ↦
        (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
          (modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2)) := fun j ↦
    Summable.of_nonneg_of_le
      (fun k ↦ by positivity [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
      (fun k ↦ mul_le_mul_of_nonneg_right (by
        nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]) (by positivity))
      (hsum_up_j j)
  have hbd : ∀ j : Fin 3,
      domainHkNormSq (periodicBox L₁ L₂ h) 2 (weakPartialDeriv (periodicBox L₁ L₂ h) j u) ≤
          boxVolume L₁ L₂ h * ∑' k : Mode3,
            (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
              (modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) ∧
        boxVolume L₁ L₂ h * ∑' k : Mode3,
            (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
              (modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) ≤
          domainHkNormSq (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) j u) := fun j ↦ by
    obtain ⟨hmem, hper_d, hnorm, hfc⟩ := weakPartialDeriv_ext_props hL₁ hL₂ hh (s := 2) hu hper j
    rw [hnorm]
    simpa only [hfc] using domainHkNormSq_two_bounds_tsum hL₁ hL₂ hh hmem hper_d
  have hup_eq :
      boxVolume L₁ L₂ h * ∑' k : Mode3,
          (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
            (modeFreq L₁ L₂ h k 0 ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) +
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
            (modeFreq L₁ L₂ h k 1 ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) +
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
            (modeFreq L₁ L₂ h k 2 ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) =
      boxVolume L₁ L₂ h * ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k *
          (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
          ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 := by
    rw [← mul_add, ← mul_add, ← (hsum_up_j 0).tsum_add (hsum_up_j 1),
      ← ((hsum_up_j 0).add (hsum_up_j 1)).tsum_add (hsum_up_j 2)]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [modeFreqSq_def, Fin.sum_univ_three]; ring
  have hlo_eq :
      boxVolume L₁ L₂ h * ∑' k : Mode3,
          (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
            (modeFreq L₁ L₂ h k 0 ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) +
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
            (modeFreq L₁ L₂ h k 1 ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) +
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
            (modeFreq L₁ L₂ h k 2 ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) =
      boxVolume L₁ L₂ h * ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k *
          (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
          ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 := by
    rw [← mul_add, ← mul_add, ← (hsum_lo_j 0).tsum_add (hsum_lo_j 1),
      ← ((hsum_lo_j 0).add (hsum_lo_j 1)).tsum_add (hsum_lo_j 2)]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [modeFreqSq_def, Fin.sum_univ_three]; ring
  rw [scalarGradHkNormSq_apply]
  exact ⟨by linarith [(hbd 0).1, (hbd 1).1, (hbd 2).1, hup_eq],
    by linarith [(hbd 0).2, (hbd 1).2, (hbd 2).2, hlo_eq]⟩

theorem scalarGradHkNormSq_fourier_bounds {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {s : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h (s + 1) u) (hper : IsBoxPeriodicAE L₁ L₂ h u) :
    scalarGradHkNormSq (periodicBox L₁ L₂ h) s u ≤
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k *
            ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 ∧
      boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k *
            ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 ≤
        (6 : ℝ) ^ s * scalarGradHkNormSq (periodicBox L₁ L₂ h) s u := by
  have hsum_j : ∀ j : Fin 3,
      Summable (fun k : Mode3 ↦
        modeWeight L₁ L₂ h s k *
          (modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2)) := fun j ↦ by
    obtain ⟨hmem, hper_d, _, hfc⟩ := weakPartialDeriv_ext_props hL₁ hL₂ hh (s := s) hu hper j
    simpa only [hfc] using summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hmem hper_d
  have hbd : ∀ j : Fin 3,
      domainHkNormSq (periodicBox L₁ L₂ h) s (weakPartialDeriv (periodicBox L₁ L₂ h) j u) ≤
          boxVolume L₁ L₂ h * ∑' k : Mode3,
            modeWeight L₁ L₂ h s k *
              (modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) ∧
        boxVolume L₁ L₂ h * ∑' k : Mode3,
            modeWeight L₁ L₂ h s k *
              (modeFreq L₁ L₂ h k j ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) ≤
          (6 : ℝ) ^ s * domainHkNormSq (periodicBox L₁ L₂ h) s
            (weakPartialDeriv (periodicBox L₁ L₂ h) j u) := fun j ↦ by
    obtain ⟨hmem, hper_d, hnorm, hfc⟩ := weakPartialDeriv_ext_props hL₁ hL₂ hh (s := s) hu hper j
    rw [hnorm]
    have h1 := domainHkNormSq_le_fourierHkSq hL₁ hL₂ hh hmem hper_d
    have h2 := fourierHkSq_le_mul_domainHkNormSq hL₁ hL₂ hh hmem hper_d
    rw [fourierHkSq_def] at h1 h2
    simp only [hfc] at h1 h2
    exact ⟨h1, h2⟩
  have htot :
      boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeWeight L₁ L₂ h s k *
            (modeFreq L₁ L₂ h k 0 ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) +
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeWeight L₁ L₂ h s k *
            (modeFreq L₁ L₂ h k 1 ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) +
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeWeight L₁ L₂ h s k *
            (modeFreq L₁ L₂ h k 2 ^ 2 * ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2) =
      boxVolume L₁ L₂ h * ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k *
          ‖perFourierCoeff L₁ L₂ h u k‖ ^ 2 := by
    rw [← mul_add, ← mul_add, ← (hsum_j 0).tsum_add (hsum_j 1),
      ← ((hsum_j 0).add (hsum_j 1)).tsum_add (hsum_j 2)]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [modeFreqSq_def, Fin.sum_univ_three]; ring
  rw [scalarGradHkNormSq_apply]
  exact ⟨by linarith [(hbd 0).1, (hbd 1).1, (hbd 2).1, htot],
    by linarith [(hbd 0).2, (hbd 1).2, (hbd 2).2, htot]⟩

theorem horizHkNormSq_fourier_bounds {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {s : ℕ}
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (huh : MemPeriodicHorizHk L₁ L₂ h s uh)
    (hper : ∀ i : Fin 2, IsBoxPeriodicAE L₁ L₂ h (fun x ↦ uh x i)) :
    horizHkNormSq (periodicBox L₁ L₂ h) s uh ≤
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeWeight L₁ L₂ h s k * horizModeNormSq L₁ L₂ h uh k ∧
      boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeWeight L₁ L₂ h s k * horizModeNormSq L₁ L₂ h uh k ≤
        (6 : ℝ) ^ s * horizHkNormSq (periodicBox L₁ L₂ h) s uh := by
  have hm : ∀ i : Fin 2, MemPeriodicDomainHk L₁ L₂ h s (fun x ↦ uh x i) :=
    fun i ↦ ⟨huh.1 i, huh.2 i⟩
  have hs0 := summable_modeWeight_perFourierCoeff hL₁ hL₂ hh (hm 0) (hper 0)
  have hs1 := summable_modeWeight_perFourierCoeff hL₁ hL₂ hh (hm 1) (hper 1)
  have h0u := domainHkNormSq_le_fourierHkSq hL₁ hL₂ hh (hm 0) (hper 0)
  have h1u := domainHkNormSq_le_fourierHkSq hL₁ hL₂ hh (hm 1) (hper 1)
  have h0l := fourierHkSq_le_mul_domainHkNormSq hL₁ hL₂ hh (hm 0) (hper 0)
  have h1l := fourierHkSq_le_mul_domainHkNormSq hL₁ hL₂ hh (hm 1) (hper 1)
  have hsum_eq :
      fourierHkSq L₁ L₂ h s (perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0)) +
        fourierHkSq L₁ L₂ h s (perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1)) =
      boxVolume L₁ L₂ h * ∑' k : Mode3,
        modeWeight L₁ L₂ h s k * horizModeNormSq L₁ L₂ h uh k := by
    rw [fourierHkSq_def, fourierHkSq_def, ← mul_add, ← hs0.tsum_add hs1]
    congr 1; exact tsum_congr fun k ↦ by rw [horizModeNormSq_def]; ring
  rw [horizHkNormSq_apply]
  exact ⟨by linarith, by linarith⟩

theorem horizGradHkNormSq_one_eq_tsum {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh)
    (hper : ∀ i : Fin 2, IsBoxPeriodicAE L₁ L₂ h (fun x ↦ uh x i)) :
    horizGradHkNormSq (periodicBox L₁ L₂ h) 1 uh =
      boxVolume L₁ L₂ h * ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * (1 + modeFreqSq L₁ L₂ h k) *
          horizModeNormSq L₁ L₂ h uh k := by
  have hm : ∀ i : Fin 2, MemPeriodicDomainHk L₁ L₂ h 2 (fun x ↦ uh x i) :=
    fun i ↦ ⟨huh.1 i, huh.2 i⟩
  have hs : ∀ i : Fin 2,
      Summable (fun k : Mode3 ↦
        modeFreqSq L₁ L₂ h k * (1 + modeFreqSq L₁ L₂ h k) *
          ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k‖ ^ 2) := fun i ↦ by
    simpa only [modeWeight_def, pow_one] using
      summable_modeFreqSq_mul_modeWeight hL₁ hL₂ hh (s := 1) (hm i) (hper i)
  rw [horizGradHkNormSq_apply, scalarGradHkNormSq_one_eq_tsum hL₁ hL₂ hh (hm 0) (hper 0),
    scalarGradHkNormSq_one_eq_tsum hL₁ hL₂ hh (hm 1) (hper 1), ← mul_add,
    ← (hs 0).tsum_add (hs 1)]
  congr 1; exact tsum_congr fun k ↦ by rw [horizModeNormSq_def]; ring

theorem horizGradHkNormSq_two_lower_tsum {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (huh : MemPeriodicHorizHk L₁ L₂ h 3 uh)
    (hper : ∀ i : Fin 2, IsBoxPeriodicAE L₁ L₂ h (fun x ↦ uh x i)) :
    boxVolume L₁ L₂ h * ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k *
          (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
          horizModeNormSq L₁ L₂ h uh k ≤
      horizGradHkNormSq (periodicBox L₁ L₂ h) 2 uh := by
  have hm : ∀ i : Fin 2, MemPeriodicDomainHk L₁ L₂ h 3 (fun x ↦ uh x i) :=
    fun i ↦ ⟨huh.1 i, huh.2 i⟩
  have hs : ∀ i : Fin 2,
      Summable (fun k : Mode3 ↦
        modeFreqSq L₁ L₂ h k *
          (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
          ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k‖ ^ 2) := fun i ↦
    Summable.of_nonneg_of_le
      (fun k ↦ by positivity [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
      (fun k ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by
          rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
          (modeFreqSq_nonneg k))
        (sq_nonneg _))
      (summable_modeFreqSq_mul_modeWeight hL₁ hL₂ hh (s := 2) (hm i) (hper i))
  have h0 := (scalarGradHkNormSq_two_bounds_tsum hL₁ hL₂ hh (hm 0) (hper 0)).2
  have h1 := (scalarGradHkNormSq_two_bounds_tsum hL₁ hL₂ hh (hm 1) (hper 1)).2
  have heq :
      boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k *
            (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
            ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k‖ ^ 2 +
        boxVolume L₁ L₂ h * ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k *
            (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
            ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k‖ ^ 2 =
      boxVolume L₁ L₂ h * ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k *
          (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
          horizModeNormSq L₁ L₂ h uh k := by
    rw [← mul_add, ← (hs 0).tsum_add (hs 1)]
    congr 1; exact tsum_congr fun k ↦ by rw [horizModeNormSq_def]; ring
  rw [horizGradHkNormSq_apply]; linarith

end CompositeFourierNorms

/-! ### 2. Weak vertical derivative of `weakBaroclinicVertVel` -/

section BaroclinicWeakDeriv

/-- Vertical antiderivative `-∫_{z₀}^{x₂} g(x₀, x₁, ξ) dξ`. -/
def verticalAntideriv (z₀ : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  - ∫ ξ in z₀..slabVert x, g (slabJoin (slabHoriz x) ξ)

theorem verticalAntideriv_def (z₀ : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    verticalAntideriv z₀ g x = - ∫ ξ in z₀..slabVert x, g (slabJoin (slabHoriz x) ξ) := rfl

private lemma sq_setIntegral_Ioc_le_len_mul {a z : ℝ} (haz : a < z) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a z) volume)
    (hf2 : IntegrableOn (fun ξ ↦ f ξ ^ 2) (Ioc a z) volume) :
    (∫ ξ in Ioc a z, f ξ) ^ 2 ≤ (z - a) * ∫ ξ in Ioc a z, f ξ ^ 2 := by
  have hp : 0 < z - a := sub_pos.mpr haz
  let I := ∫ ξ in Ioc a z, f ξ
  let c := I / (z - a)
  have h1 : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Ioc a z) volume := by simp [Real.volume_Ioc]
  have h12 : IntegrableOn (fun ξ ↦ f ξ ^ 2 - (2 * c) * f ξ) (Ioc a z) volume :=
    hf2.sub (hf.const_mul (2 * c))
  have hnn : 0 ≤ ∫ ξ in Ioc a z, (f ξ - c) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  simp_rw [show ∀ ξ, (f ξ - c) ^ 2 = (f ξ ^ 2 - (2 * c) * f ξ) + c ^ 2 from fun _ ↦ by ring] at hnn
  rw [integral_add h12 h1, integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul,
    setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hp.le,
    smul_eq_mul] at hnn
  have halg : (z - a) * ((∫ ξ in Ioc a z, f ξ ^ 2) - 2 * c * I + (z - a) * c ^ 2) =
      (z - a) * (∫ ξ in Ioc a z, f ξ ^ 2) - I ^ 2 := by
    dsimp [c]; field_simp [hp.ne']; ring
  linarith [mul_nonneg hp.le hnn]

private lemma quasiMeasurePreserving_dropMid {L₁ L₂ h : ℝ} :
    QuasiMeasurePreserving
      (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ ↦ (q.1.1, q.2))
      (((volume.restrict (periodicRect L₁ L₂)).prod (volume.restrict (Ioo (-h) h))).prod
        (volume.restrict (Ioo (-h) h)))
      ((volume.restrict (periodicRect L₁ L₂)).prod (volume.restrict (Ioo (-h) h))) := by
  let μy : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (periodicRect L₁ L₂)
  let μz : Measure ℝ := volume.restrict (Ioo (-h) h)
  have hmeas : Measurable (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ ↦ (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  have hpre : MeasurableSet
      ((fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ ↦ (q.1.1, q.2)) ⁻¹' s) := hs.preimage hmeas
  rw [Measure.prod_apply hpre]
  change ∫⁻ p, μz (Prod.mk p.1 ⁻¹' s) ∂(μy.prod μz) = 0
  have hprod0 : ∫⁻ y, μz (Prod.mk y ⁻¹' s) ∂μy = 0 := by
    rwa [Measure.prod_apply hs] at hzero
  have hlint : ∫⁻ p, μz (Prod.mk p.1 ⁻¹' s) ∂(μy.prod μz) =
      μz Set.univ * ∫⁻ y, μz (Prod.mk y ⁻¹' s) ∂μy := by
    rw [MeasureTheory.lintegral_prod
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ μz (Prod.mk p.1 ⁻¹' s))
      ((measurable_measure_prodMk_left hs).comp measurable_fst).aemeasurable]
    simp_rw [lintegral_const, mul_comm _ (μz Set.univ)]
    exact lintegral_const_mul _ (measurable_measure_prodMk_left hs)
  rw [hlint, hprod0, mul_zero]

private lemma measurePreserving_slabMeasurableEquiv_periodicBox (L₁ L₂ h : ℝ) :
    MeasurePreserving slabMeasurableEquiv
      ((volume.restrict (periodicRect L₁ L₂)).prod (volume.restrict (Ioo (-h) h)))
      (volume.restrict (periodicBox L₁ L₂ h)) := by
  rw [Measure.prod_restrict, ← preimage_slabMeasurableEquiv_cylSlab]
  exact measurePreserving_slabMeasurableEquiv.restrict_preimage_emb
    slabMeasurableEquiv.measurableEmbedding _

private lemma aestronglyMeasurable_verticalAntideriv {L₁ L₂ h : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    AEStronglyMeasurable (verticalAntideriv (-h) g)
      (volume.restrict (periodicBox L₁ L₂ h)) := by
  let μy : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (periodicRect L₁ L₂)
  let μz : Measure ℝ := volume.restrict (Ioo (-h) h)
  have hmp := measurePreserving_slabMeasurableEquiv_periodicBox L₁ L₂ h
  have hg_prod : AEStronglyMeasurable (g ∘ slabMeasurableEquiv) (μy.prod μz) :=
    hg.aestronglyMeasurable.comp_measurePreserving hmp
  let T : Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ) := {q | q.2 ≤ q.1.2}
  have hT_meas : MeasurableSet T :=
    (isClosed_le continuous_snd (continuous_snd.comp continuous_fst)).measurableSet
  have hF_meas : AEStronglyMeasurable
      (T.indicator fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ ↦ g (slabJoin q.1.1 q.2))
      ((μy.prod μz).prod μz) :=
    (hg_prod.comp_quasiMeasurePreserving quasiMeasurePreserving_dropMid).indicator hT_meas
  have hint_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        - ∫ ξ, T.indicator (fun q ↦ g (slabJoin q.1.1 q.2)) (p, ξ) ∂μz) (μy.prod μz) :=
    hF_meas.integral_prod_right'.neg
  have hae_eq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        - ∫ ξ, T.indicator (fun q ↦ g (slabJoin q.1.1 q.2)) (p, ξ) ∂μz)
      =ᵐ[μy.prod μz] verticalAntideriv (-h) g ∘ slabMeasurableEquiv := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μy) (ν := μz)).ae
      (ae_restrict_mem measurableSet_Ioo)] with p hpz
    simp only [Function.comp_apply, slabMeasurableEquiv_apply, verticalAntideriv_def,
      slabHoriz_slabJoin, slabVert_slabJoin]
    congr 1
    have hind : (fun ξ ↦ T.indicator (fun q ↦ g (slabJoin q.1.1 q.2)) (p, ξ)) =
        (Iic p.2).indicator (fun ξ ↦ g (slabJoin p.1 ξ)) := by
      ext ξ; by_cases hle : ξ ≤ p.2 <;> simp [T, hle]
    rw [hind, setIntegral_indicator measurableSet_Iic,
      show Ioo (-h) h ∩ Iic p.2 = Ioc (-h) p.2 from by
        ext ξ; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hpz.2⟩, h2⟩⟩,
      intervalIntegral.integral_of_le hpz.1.le]
  have hcomp_meas : AEStronglyMeasurable (verticalAntideriv (-h) g ∘ slabMeasurableEquiv)
      (μy.prod μz) := hint_meas.congr hae_eq
  have hsymm := hcomp_meas.comp_measurePreserving (hmp.symm slabMeasurableEquiv)
  exact hsymm.congr (ae_of_all _ fun x ↦ by simp)

private lemma memLp_two_integrableOn_periodicBox {L₁ L₂ h : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    IntegrableOn f (periodicBox L₁ L₂ h) volume := by
  have _ : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by simpa using volume_periodicBox_lt_top L₁ L₂ h⟩
  exact hf.integrable one_le_two

theorem memLp_verticalAntideriv_periodicBox {L₁ L₂ h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    MemLp (verticalAntideriv (-h) g) 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
  have hmeas := aestronglyMeasurable_verticalAntideriv hg
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  let μy : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (periodicRect L₁ L₂)
  let μz : Measure ℝ := volume.restrict (Ioo (-h) h)
  have hmp := measurePreserving_slabMeasurableEquiv_periodicBox L₁ L₂ h
  have hg_int : IntegrableOn g (periodicBox L₁ L₂ h) volume :=
    memLp_two_integrableOn_periodicBox hg
  have hg_prod1 := integrable_prod_restrict_of_integrableOn_cylSlab hg_int
  have hg_sq := hg.integrable_sq
  have hg_prod := integrable_prod_restrict_of_integrableOn_cylSlab hg_sq
  have hg_slice : Integrable (fun y ↦ ∫ ξ in Ioo (-h) h, g (slabJoin y ξ) ^ 2) μy :=
    hg_prod.integral_prod_left
  let dom : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun p ↦ (2 * h) * ∫ ξ in Ioo (-h) h, g (slabJoin p.1 ξ) ^ 2
  have hdom_int : Integrable dom (μy.prod μz) := by
    have h1 : Integrable (fun y ↦ (2 * h) * ∫ ξ in Ioo (-h) h, g (slabJoin y ξ) ^ 2) μy :=
      hg_slice.const_mul (2 * h)
    have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μz :=
      integrableOn_const (hs := by simp [Real.volume_Ioo])
    simpa only [dom, mul_one] using h1.mul_prod h2
  have hbound : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      verticalAntideriv (-h) g (slabMeasurableEquiv p) ^ 2) (μy.prod μz) := by
    refine hdom_int.mono' ((hmeas.pow 2).comp_measurePreserving hmp) ?_
    filter_upwards [
      (Measure.quasiMeasurePreserving_fst (μ := μy) (ν := μz)).ae hg_prod.prod_right_ae,
      (Measure.quasiMeasurePreserving_fst (μ := μy) (ν := μz)).ae hg_prod1.prod_right_ae,
      (Measure.quasiMeasurePreserving_snd (μ := μy) (ν := μz)).ae
        (ae_restrict_mem measurableSet_Ioo)] with p hy_sq hy_int hpz
    rw [Real.norm_of_nonneg (sq_nonneg _), slabMeasurableEquiv_apply, verticalAntideriv_def,
      slabHoriz_slabJoin, slabVert_slabJoin, neg_sq, intervalIntegral.integral_of_le hpz.1.le]
    have hsub : Ioc (-h) p.2 ⊆ Ioo (-h) h := fun _ hξ ↦ ⟨hξ.1, hξ.2.trans_lt hpz.2⟩
    calc (∫ ξ in Ioc (-h) p.2, g (slabJoin p.1 ξ)) ^ 2
        ≤ (p.2 - (-h)) * ∫ ξ in Ioc (-h) p.2, g (slabJoin p.1 ξ) ^ 2 :=
          sq_setIntegral_Ioc_le_len_mul hpz.1
            (IntegrableOn.mono_set hy_int hsub) (IntegrableOn.mono_set hy_sq hsub)
      _ ≤ (2 * h) * ∫ ξ in Ioo (-h) h, g (slabJoin p.1 ξ) ^ 2 :=
          mul_le_mul (by linarith [hpz.2])
            (setIntegral_mono_set hy_sq (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset)
            (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith)
  exact (hmp.integrable_comp_emb slabMeasurableEquiv.measurableEmbedding).mp hbound

private lemma hasDerivAt_slabJoin_vert (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ slabJoin y t) (EuclideanSpace.single 2 (1 : ℝ)) z := by
  have hlin : (fun t : ℝ ↦ slabJoin y t) =
      fun t ↦ slabJoin y 0 + t • EuclideanSpace.single 2 (1 : ℝ) := by
    ext t j; fin_cases j <;> simp
  rw [hlin]
  simpa using ((hasDerivAt_id z).smul_const (EuclideanSpace.single 2 (1 : ℝ))).const_add
    (slabJoin y 0)

private lemma continuous_slabJoin_vert (y : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun t : ℝ ↦ slabJoin y t) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_slabJoin_vert y t).continuousAt

private lemma verticalAntideriv_ibp_slice {L₁ L₂ h : ℝ}
    {φ : 𝓓(periodicBoxOpens L₁ L₂ h, ℝ)} {y : EuclideanSpace ℝ (Fin 2)}
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (-h) h) volume) :
    ∫ z in Ioo (-h) h,
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (slabJoin y z) (EuclideanSpace.single 2 1) *
          (- ∫ ξ in (-h)..z, f ξ) =
      ∫ ξ in Ioo (-h) h, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (slabJoin y ξ) * f ξ := by
  let ψ : ℝ → ℝ := fun z ↦ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (slabJoin y z)
  let dψ : ℝ → ℝ := fun z ↦
    fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (slabJoin y z) (EuclideanSpace.single 2 1)
  have hdψ_deriv : ∀ z : ℝ, HasDerivAt ψ (dψ z) z := fun z ↦
    ((φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt z
      (hasDerivAt_slabJoin_vert y z)
  have hdψ_cont : Continuous dψ := by
    have hfd : Continuous (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
      φ.contDiff.continuous_fderiv (by simp)
    exact ((hfd.comp (continuous_slabJoin_vert y)).clm_apply continuous_const)
  have hψ_top : ψ h = 0 := by
    have hnot : slabJoin y h ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := fun hm ↦ by
      have hmem := φ.tsupport_subset hm
      rw [coe_periodicBoxOpens, mem_periodicBox] at hmem
      have h2 : (slabJoin y h) 2 = h := by simp
      linarith [hmem.2.2]
    dsimp only [ψ]
    exact image_eq_zero_of_notMem_tsupport hnot
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdψ_cont.continuousOn (s := Icc (-h) h))
  let μz : Measure ℝ := volume.restrict (Ioo (-h) h)
  let T : Set (ℝ × ℝ) := {q | q.2 ≤ q.1}
  have hT_meas : MeasurableSet T := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hF_int : Integrable
      (T.indicator fun q : ℝ × ℝ ↦ dψ q.1 * f q.2) (μz.prod μz) := by
    have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ dψ q.1 * f q.2) (μz.prod μz) :=
      (hdψ_cont.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hdom : Integrable (fun q : ℝ × ℝ ↦ max M 0 * ‖f q.2‖) (μz.prod μz) := by
      have h1 : Integrable (fun _ : ℝ ↦ max M 0) μz :=
        integrableOn_const (hs := by simp [Real.volume_Ioo])
      exact h1.mul_prod hf.norm
    refine hdom.mono' (hmeas.indicator hT_meas) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μz) (ν := μz)).ae
      (ae_restrict_mem measurableSet_Ioo)] with q hq1
    by_cases hqT : q ∈ T
    · rw [Set.indicator_of_mem hqT, norm_mul]
      have hle : ‖dψ q.1‖ ≤ max M 0 :=
        (hM q.1 (Ioo_subset_Icc_self hq1)).trans (le_max_left M 0)
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    · rw [Set.indicator_of_notMem hqT, norm_zero]
      exact mul_nonneg (le_max_right M 0) (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun z ξ ↦ T.indicator (fun q : ℝ × ℝ ↦ dψ q.1 * f q.2) (z, ξ)) hF_int
  have hlhs : ∫ z in Ioo (-h) h, dψ z * (- ∫ ξ in (-h)..z, f ξ) =
      - ∫ z in Ioo (-h) h, ∫ ξ in Ioo (-h) h,
        T.indicator (fun q : ℝ × ℝ ↦ dψ q.1 * f q.2) (z, ξ) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    have hind : (fun ξ ↦ T.indicator (fun q : ℝ × ℝ ↦ dψ q.1 * f q.2) (z, ξ)) =
        (Iic z).indicator (fun ξ ↦ dψ z * f ξ) := by
      ext ξ; by_cases hle : ξ ≤ z <;> simp [T, hle]
    rw [hind, setIntegral_indicator measurableSet_Iic,
      show Ioo (-h) h ∩ Iic z = Ioc (-h) z from by
        ext ξ; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hz.2⟩, h2⟩⟩,
      integral_const_mul, intervalIntegral.integral_of_le hz.1.le]; ring
  have hrhs : ∫ ξ in Ioo (-h) h, ∫ z in Ioo (-h) h,
        T.indicator (fun q : ℝ × ℝ ↦ dψ q.1 * f q.2) (z, ξ) =
      - ∫ ξ in Ioo (-h) h, ψ ξ * f ξ := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
    have hind : (fun z ↦ T.indicator (fun q : ℝ × ℝ ↦ dψ q.1 * f q.2) (z, ξ)) =
        (Ici ξ).indicator (fun z ↦ dψ z * f ξ) := by
      ext z; by_cases hle : ξ ≤ z <;> simp [T, hle]
    rw [hind, setIntegral_indicator measurableSet_Ici,
      show Ioo (-h) h ∩ Ici ξ = Ico ξ h from by
        ext z; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hξ.1.trans_le h1, h2⟩, h1⟩⟩,
      integral_mul_const, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hξ.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hdψ_deriv z)
        (hdψ_cont.intervalIntegrable _ _), hψ_top]
    ring
  rw [hlhs, hswap, hrhs, neg_neg]

theorem hasWeakLineDerivOn_verticalAntideriv {L₁ L₂ h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    HasWeakLineDerivOn volume (periodicBoxOpens L₁ L₂ h)
      (verticalAntideriv (-h) g) (-g) (EuclideanSpace.single 2 1) := by
  have hw_lp := memLp_verticalAntideriv_periodicBox hh hg
  have hw_int : IntegrableOn (verticalAntideriv (-h) g) (periodicBox L₁ L₂ h) volume :=
    memLp_two_integrableOn_periodicBox hw_lp
  have hg_int : IntegrableOn g (periodicBox L₁ L₂ h) volume :=
    memLp_two_integrableOn_periodicBox hg
  refine (hasWeakLineDerivOn_iff_testFunction).mpr
    ⟨inferInstance, hw_int.locallyIntegrableOn, hg_int.neg.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hcompl_l : ∀ x ∉ periodicBox L₁ L₂ h,
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1) •
        verticalAntideriv (-h) g x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
      fun hm ↦ hx (φ.tsupport_subset hm)
    have hev : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
      rw [hev.fderiv_eq]; simp
    rw [((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv, hfd]
    simp
  have hcompl_r : ∀ x ∉ periodicBox L₁ L₂ h,
      (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x • (-g) x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
      fun hm ↦ hx (φ.tsupport_subset hm)
    rw [image_eq_zero_of_notMem_tsupport hnot]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_l,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_r]
  have hrew_l : ∀ x : EuclideanSpace ℝ (Fin 3),
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1) •
        verticalAntideriv (-h) g x =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1) *
        verticalAntideriv (-h) g x := fun x ↦ by
    rw [((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv, smul_eq_mul]
  simp_rw [hrew_l]
  have hrew_r : - ∫ x in periodicBox L₁ L₂ h, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x • (-g) x =
      ∫ x in periodicBox L₁ L₂ h, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * g x := by
    rw [← integral_neg]
    refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
    simp [smul_eq_mul]
  rw [hrew_r]
  obtain ⟨M1, hM1⟩ := (isBounded_periodicBox L₁ L₂ h).isCompact_closure.exists_bound_of_continuousOn
    ((φ.contDiff.continuous_fderiv (by simp) |>.clm_apply continuous_const).continuousOn)
  obtain ⟨M2, hM2⟩ := (isBounded_periodicBox L₁ L₂ h).isCompact_closure.exists_bound_of_continuousOn
    φ.contDiff.continuous.continuousOn
  have hint_l : IntegrableOn (fun x ↦
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single 2 1) *
        verticalAntideriv (-h) g x) (periodicBox L₁ L₂ h) volume := by
    refine (hw_int.norm.const_mul (max M1 0)).mono'
      (((φ.contDiff.continuous_fderiv (by simp) |>.clm_apply
        continuous_const).aestronglyMeasurable).mul hw_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (isOpen_periodicBox L₁ L₂ h).measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hM1 x (subset_closure hx)).trans (le_max_left _ _)) (norm_nonneg _)
  have hint_r : IntegrableOn (fun x ↦
      (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * g x) (periodicBox L₁ L₂ h) volume := by
    refine (hg_int.norm.const_mul (max M2 0)).mono'
      (φ.contDiff.continuous.aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (isOpen_periodicBox L₁ L₂ h).measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hM2 x (subset_closure hx)).trans (le_max_left _ _)) (norm_nonneg _)
  rw [setIntegral_periodicBox hint_l, setIntegral_periodicBox hint_r]
  have hg_prod := integrable_prod_restrict_of_integrableOn_cylSlab hg_int
  refine integral_congr_ae ?_
  filter_upwards [hg_prod.prod_right_ae] with y hy
  simpa only [verticalAntideriv_def, slabHoriz_slabJoin, slabVert_slabJoin] using
    verticalAntideriv_ibp_slice (φ := φ) hy

theorem weakPartialDeriv_baroclinic_ae {L₁ L₂ h : ℝ} (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemHorizHk (periodicBox L₁ L₂ h) 1 uh)
    (hu3 : MemDomainHk (periodicBox L₁ L₂ h) 1 u3)
    (heq : u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh) :
    weakPartialDeriv (periodicBox L₁ L₂ h) 2 u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      -weakHorizDiv (periodicBox L₁ L₂ h) uh := by
  have hdiv_lp : MemLp (weakHorizDiv (periodicBox L₁ L₂ h) uh) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    have h0 : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (fun y ↦ uh y 0)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
        ((huh 0).weakPartialDeriv_mem 0)
    have h1 : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (fun y ↦ uh y 1)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
        ((huh 1).weakPartialDeriv_mem 1)
    exact h0.add h1
  have hline := (hasWeakLineDerivOn_verticalAntideriv hh hdiv_lp).congr_ae heq.symm
  exact weakPartialDeriv_ae_eq_of_hasWeakLineDerivOn (hΩ := isOpen_periodicBox L₁ L₂ h) 2 hu3 hline

end BaroclinicWeakDeriv

/-! ### 3. Fourier characterization, exact `(4 * h ^ 2 + 1)` bounds, and baroclinic synthesis -/

section BaroclinicFourier

theorem perFourierCoeff_baroclinic_eq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 1 uh)
    (hper_uh : ∀ i : Fin 2, IsBoxPeriodicAE L₁ L₂ h (fun x ↦ uh x i))
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 1 u3)
    (hper_u3 : IsBoxPeriodicAE L₁ L₂ h u3)
    (hodd_u3 : IsOddInZ u3)
    (heq : u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh) :
    (∀ k : Mode3, k 2 = 0 →
      perFourierCoeff L₁ L₂ h u3 k = 0 ∧
        (modeFreq L₁ L₂ h k 0 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k +
          (modeFreq L₁ L₂ h k 1 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k = 0) ∧
    (∀ k : Mode3, k 2 ≠ 0 →
      perFourierCoeff L₁ L₂ h u3 k =
        -((modeFreq L₁ L₂ h k 0 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k +
          (modeFreq L₁ L₂ h k 1 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k) /
          (modeFreq L₁ L₂ h k 2 : ℂ)) := by
  have hwd := weakPartialDeriv_baroclinic_ae hh huh.1 hu3.1 heq
  have hd0_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (fun y ↦ uh y 0)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp ((huh.1 0).weakPartialDeriv_mem 0)
  have hd1_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (fun y ↦ uh y 1)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp ((huh.1 1).weakPartialDeriv_mem 1)
  have hrel : ∀ k : Mode3,
      (modeFreq L₁ L₂ h k 2 : ℂ) * perFourierCoeff L₁ L₂ h u3 k =
        -((modeFreq L₁ L₂ h k 0 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k +
          (modeFreq L₁ L₂ h k 1 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k) := fun k ↦ by
    have h1 := perFourierCoeff_congr_ae hwd k
    rw [perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hu3.2 hper_u3 2 k,
      perFourierCoeff_neg_fun, show weakHorizDiv (periodicBox L₁ L₂ h) uh =
        weakPartialDeriv (periodicBox L₁ L₂ h) 0 (fun y ↦ uh y 0) +
          weakPartialDeriv (periodicBox L₁ L₂ h) 1 (fun y ↦ uh y 1) from rfl,
      perFourierCoeff_add hd0_lp hd1_lp,
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh (huh.2 0) (hper_uh 0) 0 k,
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh (huh.2 1) (hper_uh 1) 1 k] at h1
    have hfac : Complex.I * ((modeFreq L₁ L₂ h k 2 : ℂ) * perFourierCoeff L₁ L₂ h u3 k) =
        Complex.I * (-((modeFreq L₁ L₂ h k 0 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k +
          (modeFreq L₁ L₂ h k 1 : ℂ) * perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k)) := by
      linear_combination h1
    exact mul_left_cancel₀ Complex.I_ne_zero hfac
  refine ⟨fun k hk2 ↦ ?_, fun k hk2 ↦ ?_⟩
  · have hu3_zero :=
      perFourierCoeff_eq_zero_of_odd_vert_zero (L₁ := L₁) (L₂ := L₂) (h := h) hodd_u3 hk2
    have hξ2 : modeFreq L₁ L₂ h k 2 = 0 := by rw [modeFreq_two, hk2]; simp
    have hr := hrel k
    rw [hξ2] at hr
    simp only [Complex.ofReal_zero, zero_mul] at hr
    exact ⟨hu3_zero, neg_eq_zero.mp hr.symm⟩
  · have hξ2_ne : (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := by
      rw [modeFreq_two]
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero
        (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk2)) hh.ne')
    exact eq_div_of_mul_eq hξ2_ne (by rw [mul_comm]; exact hrel k)

private lemma baroclinic_mode_norm_sq_le_aux {L₁ L₂ h : ℝ} (hh : 0 < h) (k : Mode3)
    (a0 a1 b : ℂ)
    (h0 : k 2 = 0 → b = 0)
    (hne : k 2 ≠ 0 → b = -((modeFreq L₁ L₂ h k 0 : ℂ) * a0 +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a1) / (modeFreq L₁ L₂ h k 2 : ℂ)) :
    ‖b‖ ^ 2 ≤ h ^ 2 * modeFreqSq L₁ L₂ h k * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) := by
  by_cases hk2 : k 2 = 0
  · rw [h0 hk2, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (by positivity)
  · rw [hne hk2, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    have hnum : ‖(modeFreq L₁ L₂ h k 0 : ℂ) * a0 + (modeFreq L₁ L₂ h k 1 : ℂ) * a1‖ ^ 2 ≤
        modeFreqSq L₁ L₂ h k * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) := by
      have htri : ‖(modeFreq L₁ L₂ h k 0 : ℂ) * a0 + (modeFreq L₁ L₂ h k 1 : ℂ) * a1‖ ≤
          |modeFreq L₁ L₂ h k 0| * ‖a0‖ + |modeFreq L₁ L₂ h k 1| * ‖a1‖ :=
        (norm_add_le _ _).trans (by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, le_rfl])
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs : (|modeFreq L₁ L₂ h k 0| * ‖a0‖ + |modeFreq L₁ L₂ h k 1| * ‖a1‖) ^ 2 ≤
          (modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2) * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) := by
        have hsq_nn := sq_nonneg (|modeFreq L₁ L₂ h k 0| * ‖a1‖ - |modeFreq L₁ L₂ h k 1| * ‖a0‖)
        nlinarith [sq_abs (modeFreq L₁ L₂ h k 0), sq_abs (modeFreq L₁ L₂ h k 1), hsq_nn]
      have hfreq : modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
        rw [modeFreqSq_def, Fin.sum_univ_three]
        linarith [sq_nonneg (modeFreq L₁ L₂ h k 2)]
      exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right hfreq (by positivity)))
    have hden_ge : 1 / h ^ 2 ≤ modeFreq L₁ L₂ h k 2 ^ 2 := by
      rw [modeFreq_two, div_pow, mul_pow]
      have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      have hk_int : (1 : ℝ) ≤ (k 2 : ℝ) ^ 2 := by
        have habs : (1 : ℤ) ≤ |k 2| := Int.one_le_abs hk2
        have hcast : (1 : ℝ) ≤ |(k 2 : ℝ)| := by exact_mod_cast habs
        nlinarith [sq_abs (k 2 : ℝ)]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg h)
    have hden_pos : 0 < modeFreq L₁ L₂ h k 2 ^ 2 := lt_of_lt_of_le (by positivity) hden_ge
    rw [div_le_iff₀ hden_pos]
    calc ‖(modeFreq L₁ L₂ h k 0 : ℂ) * a0 + (modeFreq L₁ L₂ h k 1 : ℂ) * a1‖ ^ 2
        ≤ modeFreqSq L₁ L₂ h k * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) := hnum
      _ = h ^ 2 * modeFreqSq L₁ L₂ h k * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) * (1 / h ^ 2) := by
          field_simp [hh.ne']
      _ ≤ h ^ 2 * modeFreqSq L₁ L₂ h k * (‖a0‖ ^ 2 + ‖a1‖ ^ 2) * modeFreq L₁ L₂ h k 2 ^ 2 :=
          mul_le_mul_of_nonneg_left hden_ge
            (mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (by positivity))

theorem perFourierCoeff_baroclinic_norm_sq_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 1 uh)
    (hper_uh : ∀ i : Fin 2, IsBoxPeriodicAE L₁ L₂ h (fun x ↦ uh x i))
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 1 u3)
    (hper_u3 : IsBoxPeriodicAE L₁ L₂ h u3)
    (hodd_u3 : IsOddInZ u3)
    (heq : u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh) (k : Mode3) :
    ‖perFourierCoeff L₁ L₂ h u3 k‖ ^ 2 ≤
      h ^ 2 * modeFreqSq L₁ L₂ h k * horizModeNormSq L₁ L₂ h uh k := by
  obtain ⟨h0, hne⟩ := perFourierCoeff_baroclinic_eq hL₁ hL₂ hh huh hper_uh hu3 hper_u3 hodd_u3 heq
  exact baroclinic_mode_norm_sq_le_aux hh k _ _ _ (fun hk ↦ (h0 k hk).1) (hne k)

/-- Exact periodic baroclinic `H¹` bound `‖u₃‖_{H¹}² ≤ (4 h² + 1) ‖∇ u_h‖_{H¹}²`. -/
theorem domainHkNormSq_one_baroclinic_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh)
    (hper_uh : ∀ i : Fin 2, IsBoxPeriodicAE L₁ L₂ h (fun x ↦ uh x i))
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 1 u3)
    (hper_u3 : IsBoxPeriodicAE L₁ L₂ h u3)
    (hodd_u3 : IsOddInZ u3)
    (heq : u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh) :
    domainHkNormSq (periodicBox L₁ L₂ h) 1 u3 ≤
      (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 1 uh := by
  have hm : ∀ i : Fin 2, MemPeriodicDomainHk L₁ L₂ h 2 (fun x ↦ uh x i) :=
    fun i ↦ ⟨huh.1 i, huh.2 i⟩
  have hsum_u3 := summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hu3 hper_u3
  have hsum_uh : Summable (fun k : Mode3 ↦
      h ^ 2 * (modeFreqSq L₁ L₂ h k * (1 + modeFreqSq L₁ L₂ h k) *
        horizModeNormSq L₁ L₂ h uh k)) := by
    have h0 := summable_modeFreqSq_mul_modeWeight hL₁ hL₂ hh (s := 1) (hm 0) (hper_uh 0)
    have h1 := summable_modeFreqSq_mul_modeWeight hL₁ hL₂ hh (s := 1) (hm 1) (hper_uh 1)
    refine ((h0.add h1).mul_left (h ^ 2)).congr fun k ↦ ?_
    simp only [modeWeight_def, pow_one, horizModeNormSq_def]; ring
  have hpw : ∀ k : Mode3,
      modeWeight L₁ L₂ h 1 k * ‖perFourierCoeff L₁ L₂ h u3 k‖ ^ 2 ≤
        h ^ 2 * (modeFreqSq L₁ L₂ h k * (1 + modeFreqSq L₁ L₂ h k) *
          horizModeNormSq L₁ L₂ h uh k) := fun k ↦ by
    have hbd := perFourierCoeff_baroclinic_norm_sq_le hL₁ hL₂ hh (huh.mono (by omega)) hper_uh
      hu3 hper_u3 hodd_u3 heq k
    rw [modeWeight_def, pow_one]
    calc (1 + modeFreqSq L₁ L₂ h k) * ‖perFourierCoeff L₁ L₂ h u3 k‖ ^ 2
        ≤ (1 + modeFreqSq L₁ L₂ h k) *
            (h ^ 2 * modeFreqSq L₁ L₂ h k * horizModeNormSq L₁ L₂ h uh k) :=
          mul_le_mul_of_nonneg_left hbd
            (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
      _ = h ^ 2 * (modeFreqSq L₁ L₂ h k * (1 + modeFreqSq L₁ L₂ h k) *
            horizModeNormSq L₁ L₂ h uh k) := by ring
  have htsum := hsum_u3.tsum_le_tsum hpw hsum_uh
  rw [tsum_mul_left] at htsum
  have hstep : domainHkNormSq (periodicBox L₁ L₂ h) 1 u3 ≤
      h ^ 2 * horizGradHkNormSq (periodicBox L₁ L₂ h) 1 uh := by
    rw [domainHkNormSq_one_eq_fourierHkSq hL₁ hL₂ hh hu3 hper_u3, fourierHkSq_def,
      horizGradHkNormSq_one_eq_tsum hL₁ hL₂ hh huh hper_uh]
    calc boxVolume L₁ L₂ h * ∑' k, modeWeight L₁ L₂ h 1 k * ‖perFourierCoeff L₁ L₂ h u3 k‖ ^ 2
        ≤ boxVolume L₁ L₂ h * (h ^ 2 * ∑' k,
            modeFreqSq L₁ L₂ h k * (1 + modeFreqSq L₁ L₂ h k) * horizModeNormSq L₁ L₂ h uh k) :=
          mul_le_mul_of_nonneg_left htsum (boxVolume_pos hL₁ hL₂ hh).le
      _ = h ^ 2 * (boxVolume L₁ L₂ h * ∑' k,
            modeFreqSq L₁ L₂ h k * (1 + modeFreqSq L₁ L₂ h k) * horizModeNormSq L₁ L₂ h uh k) := by
          ring
  exact hstep.trans (mul_le_mul_of_nonneg_right (by nlinarith)
    (horizGradHkNormSq_nonneg _ _ _))

/-- Exact periodic baroclinic `H²` bound `‖u₃‖_{H²}² ≤ (4 h² + 1) ‖∇ u_h‖_{H²}²`. -/
theorem domainHkNormSq_two_baroclinic_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 3 uh)
    (hper_uh : ∀ i : Fin 2, IsBoxPeriodicAE L₁ L₂ h (fun x ↦ uh x i))
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3)
    (hper_u3 : IsBoxPeriodicAE L₁ L₂ h u3)
    (hodd_u3 : IsOddInZ u3)
    (heq : u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh) :
    domainHkNormSq (periodicBox L₁ L₂ h) 2 u3 ≤
      (4 * h ^ 2 + 1) * horizGradHkNormSq (periodicBox L₁ L₂ h) 2 uh := by
  have hm : ∀ i : Fin 2, MemPeriodicDomainHk L₁ L₂ h 3 (fun x ↦ uh x i) :=
    fun i ↦ ⟨huh.1 i, huh.2 i⟩
  have hsum_u3 : Summable (fun k : Mode3 ↦
      (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
        ‖perFourierCoeff L₁ L₂ h u3 k‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k ↦ by positivity [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
      (fun k ↦ mul_le_mul_of_nonneg_right (by
        rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
        (sq_nonneg _))
      (summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hu3 hper_u3)
  have hsum_uh : Summable (fun k : Mode3 ↦
      (3 * h ^ 2) * (modeFreqSq L₁ L₂ h k *
        (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
        horizModeNormSq L₁ L₂ h uh k)) := by
    have h0 := summable_modeFreqSq_mul_modeWeight hL₁ hL₂ hh (s := 2) (hm 0) (hper_uh 0)
    have h1 := summable_modeFreqSq_mul_modeWeight hL₁ hL₂ hh (s := 2) (hm 1) (hper_uh 1)
    refine Summable.of_nonneg_of_le
      (fun k ↦ by positivity [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k,
        horizModeNormSq_nonneg L₁ L₂ h uh k])
      (fun k ↦ ?_) ((h0.add h1).mul_left (3 * h ^ 2))
    have hpoly : 1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2 ≤
        modeWeight L₁ L₂ h 2 k := by
      rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
    have hrew : (3 * h ^ 2) * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
          ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0) k‖ ^ 2 +
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
          ‖perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1) k‖ ^ 2) =
        (3 * h ^ 2) * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k *
          horizModeNormSq L₁ L₂ h uh k) := by
      rw [horizModeNormSq_def]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly (modeFreqSq_nonneg k))
        (horizModeNormSq_nonneg L₁ L₂ h uh k))
      (by positivity)
  have hpw : ∀ k : Mode3,
      (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
          ‖perFourierCoeff L₁ L₂ h u3 k‖ ^ 2 ≤
        (3 * h ^ 2) * (modeFreqSq L₁ L₂ h k *
          (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
          horizModeNormSq L₁ L₂ h uh k) := fun k ↦ by
    have hbd := perFourierCoeff_baroclinic_norm_sq_le hL₁ hL₂ hh (huh.mono (by omega)) hper_uh
      (hu3.mono (by omega)) hper_u3 hodd_u3 heq k
    have hr := modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k
    have hpoly : 1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2 ≤
        3 * (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) := by
      nlinarith
    calc (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
            ‖perFourierCoeff L₁ L₂ h u3 k‖ ^ 2
        ≤ (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
            (h ^ 2 * modeFreqSq L₁ L₂ h k * horizModeNormSq L₁ L₂ h uh k) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ ≤ (3 * (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2)) *
            (h ^ 2 * modeFreqSq L₁ L₂ h k * horizModeNormSq L₁ L₂ h uh k) :=
          mul_le_mul_of_nonneg_right hpoly
            (mul_nonneg (mul_nonneg (sq_nonneg _) hr) (horizModeNormSq_nonneg L₁ L₂ h uh k))
      _ = (3 * h ^ 2) * (modeFreqSq L₁ L₂ h k *
            (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
            horizModeNormSq L₁ L₂ h uh k) := by ring
  have htsum := hsum_u3.tsum_le_tsum hpw hsum_uh
  rw [tsum_mul_left] at htsum
  have hup := (domainHkNormSq_two_bounds_tsum hL₁ hL₂ hh hu3 hper_u3).1
  have hlo := horizGradHkNormSq_two_lower_tsum hL₁ hL₂ hh huh hper_uh
  have hstep : domainHkNormSq (periodicBox L₁ L₂ h) 2 u3 ≤
      (3 * h ^ 2) * horizGradHkNormSq (periodicBox L₁ L₂ h) 2 uh := by
    calc domainHkNormSq (periodicBox L₁ L₂ h) 2 u3
        ≤ boxVolume L₁ L₂ h * ∑' k,
            (1 + modeFreqSq L₁ L₂ h k + (modeFreqSq L₁ L₂ h k) ^ 2) *
              ‖perFourierCoeff L₁ L₂ h u3 k‖ ^ 2 := hup
      _ ≤ boxVolume L₁ L₂ h * ((3 * h ^ 2) * ∑' k,
            modeFreqSq L₁ L₂ h k *
              (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
              horizModeNormSq L₁ L₂ h uh k) :=
          mul_le_mul_of_nonneg_left htsum (boxVolume_pos hL₁ hL₂ hh).le
      _ = (3 * h ^ 2) * (boxVolume L₁ L₂ h * ∑' k,
            modeFreqSq L₁ L₂ h k *
              (1 + modeFreqSq L₁ L₂ h k + (1 / 3 : ℝ) * (modeFreqSq L₁ L₂ h k) ^ 2) *
              horizModeNormSq L₁ L₂ h uh k) := by ring
      _ ≤ (3 * h ^ 2) * horizGradHkNormSq (periodicBox L₁ L₂ h) 2 uh :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
  exact hstep.trans (mul_le_mul_of_nonneg_right (by nlinarith)
    (horizGradHkNormSq_nonneg _ _ _))

/-- Diagnostic baroclinic vertical velocity Fourier coefficient reconstructed from horizontal
velocity Fourier coefficients `a : Fin 2 → Mode3 → ℂ`. -/
def baroclinicCoeff (L₁ L₂ h : ℝ) (a : Fin 2 → Mode3 → ℂ) (k : Mode3) : ℂ :=
  if k 2 = 0 then 0
  else -((modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k) /
    (modeFreq L₁ L₂ h k 2 : ℂ)

theorem baroclinicCoeff_def (L₁ L₂ h : ℝ) (a : Fin 2 → Mode3 → ℂ) (k : Mode3) :
    baroclinicCoeff L₁ L₂ h a k =
      if k 2 = 0 then 0
      else -((modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k) /
        (modeFreq L₁ L₂ h k 2 : ℂ) := rfl

theorem baroclinicCoeff_herm {L₁ L₂ h : ℝ} {a : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ i k, a i (-k) = starRingEnd ℂ (a i k)) (k : Mode3) :
    baroclinicCoeff L₁ L₂ h a (-k) = starRingEnd ℂ (baroclinicCoeff L₁ L₂ h a k) := by
  have hmf_neg : ∀ j : Fin 3, modeFreq L₁ L₂ h (-k) j = -modeFreq L₁ L₂ h k j := fun j ↦ by
    rw [modeFreq_def, modeFreq_def, Pi.neg_apply, Int.cast_neg]; ring
  rw [baroclinicCoeff_def, baroclinicCoeff_def]
  by_cases hk2 : k 2 = 0
  · have hk2' : (-k) 2 = 0 := by simp [hk2]
    simp [hk2, hk2']
  · have hk2' : (-k) 2 ≠ 0 := by simp [hk2]
    simp only [hk2, hk2', ↓reduceIte, hmf_neg, ha_herm, map_div₀, map_neg, map_add, map_mul,
      Complex.conj_ofReal, Complex.ofReal_neg]
    ring

theorem baroclinicCoeff_odd {L₁ L₂ h : ℝ} {a : Fin 2 → Mode3 → ℂ}
    (ha_even : ∀ i k, a i (modeVertReflect k) = a i k) (k : Mode3) :
    baroclinicCoeff L₁ L₂ h a (modeVertReflect k) = -baroclinicCoeff L₁ L₂ h a k := by
  have hmf0 : modeFreq L₁ L₂ h (modeVertReflect k) 0 = modeFreq L₁ L₂ h k 0 := by
    rw [modeFreq_def, modeFreq_def, modeVertReflect_zero]
  have hmf1 : modeFreq L₁ L₂ h (modeVertReflect k) 1 = modeFreq L₁ L₂ h k 1 := by
    rw [modeFreq_def, modeFreq_def, modeVertReflect_one]
  have hmf2 : modeFreq L₁ L₂ h (modeVertReflect k) 2 = -modeFreq L₁ L₂ h k 2 := by
    rw [modeFreq_def, modeFreq_def, modeVertReflect_two, Int.cast_neg]; ring
  rw [baroclinicCoeff_def, baroclinicCoeff_def]
  by_cases hk2 : k 2 = 0
  · have hk2' : modeVertReflect k 2 = 0 := by simp [hk2]
    simp [hk2, hk2']
  · have hk2' : modeVertReflect k 2 ≠ 0 := by simp [hk2]
    simp only [hk2, hk2', ↓reduceIte, hmf0, hmf1, hmf2, ha_even, Complex.ofReal_neg]
    ring

theorem baroclinicCoeff_norm_sq_le {L₁ L₂ h : ℝ} (hh : 0 < h)
    (a : Fin 2 → Mode3 → ℂ) (k : Mode3) :
    ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2 ≤
      h ^ 2 * modeFreqSq L₁ L₂ h k * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2) :=
  baroclinic_mode_norm_sq_le_aux hh k (a 0 k) (a 1 k) (baroclinicCoeff L₁ L₂ h a k)
    (fun hk ↦ by simp [baroclinicCoeff_def, hk])
    (fun hk ↦ by simp [baroclinicCoeff_def, hk])

private lemma isOddInZ_fourierPoly_modeBox {L₁ L₂ h : ℝ} {b : Mode3 → ℂ}
    (hb_odd : ∀ k, b (modeVertReflect k) = -b k) (N : ℕ) :
    IsOddInZ (fourierPoly L₁ L₂ h (modeBox N) b) := by
  intro x
  simp only [fourierPoly_def, ← Complex.neg_re, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ modeVertReflect k) (fun k hk ↦ vertReflect_mem_modeBox hk)
    (fun k₁ _ k₂ _ h12 ↦ by
      have := congrArg modeVertReflect h12
      simpa only [modeVertReflect_invol] using this)
    (fun k hk ↦ ⟨modeVertReflect k, vertReflect_mem_modeBox hk, modeVertReflect_invol k⟩)
    fun k _ ↦ by
      rw [hb_odd k, perMode_vertReflect]; ring

private lemma fourierPoly_baroclinic_eq_verticalAntideriv {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a : Fin 2 → Mode3 → ℂ}
    (ha_even : ∀ i k, a i (modeVertReflect k) = a i k)
    (ha_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    fourierPoly L₁ L₂ h (modeBox N) (baroclinicCoeff L₁ L₂ h a) x =
      verticalAntideriv (-h)
        (fourierPoly L₁ L₂ h (modeBox N) fun k ↦
          (Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ)) * a 0 k +
            (Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ)) * a 1 k) x := by
  let b := baroclinicCoeff L₁ L₂ h a
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fourierPoly L₁ L₂ h (modeBox N) fun k ↦
    (Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ)) * a 0 k +
      (Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ)) * a 1 k
  let p : EuclideanSpace ℝ (Fin 3) → ℝ := fourierPoly L₁ L₂ h (modeBox N) b
  have hp_odd : IsOddInZ p :=
    isOddInZ_fourierPoly_modeBox (baroclinicCoeff_odd (L₁ := L₁) (L₂ := L₂) (h := h) ha_even) N
  have hp_per : IsBoxPeriodic L₁ L₂ h p :=
    isBoxPeriodic_fourierPoly hL₁.ne' hL₂.ne' hh.ne' (modeBox N) b
  have hp_base : p (slabJoin (slabHoriz x) (-h)) = 0 := by
    have h1 : p (slabJoin (slabHoriz x) h) = p (slabJoin (slabHoriz x) (-h)) := by
      have hsh : slabJoin (slabHoriz x) (-h) + EuclideanSpace.single 2 (2 * h) =
          slabJoin (slabHoriz x) h := by
        ext j; fin_cases j <;> simp; ring
      rw [← hsh, hp_per.2.2]
    have h2 : p (slabJoin (slabHoriz x) h) = -p (slabJoin (slabHoriz x) (-h)) := by
      have hr : vertReflect (slabJoin (slabHoriz x) (-h)) = slabJoin (slabHoriz x) h := by
        rw [vertReflect_slabJoin, neg_neg]
      rw [← hr, hp_odd]
    linarith
  have hp_deriv : ∀ z : ℝ,
      HasDerivAt (fun t ↦ p (slabJoin (slabHoriz x) t)) (-q (slabJoin (slabHoriz x) z)) z := by
    intro z
    have hfd := (((contDiff_fourierPoly (L₁ := L₁) (L₂ := L₂) (h := h) (modeBox N) b).differentiable
      (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt z
      (hasDerivAt_slabJoin_vert (slabHoriz x) z)
    refine hfd.congr_deriv ?_
    rw [fderiv_fourierPoly_single]
    simp only [q, fourierPoly_def, ← Complex.neg_re, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk2 : k 2 = 0
    · have hξ2 : modeFreq L₁ L₂ h k 2 = 0 := by rw [modeFreq_two, hk2]; simp
      have hdiv0 := ha_div k hk2
      have hq0 : (Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ)) * a 0 k +
          (Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ)) * a 1 k = 0 := by
        calc (Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ)) * a 0 k +
              (Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ)) * a 1 k
            = Complex.I * ((modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k +
                (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k) := by ring
          _ = 0 := by rw [hdiv0, mul_zero]
      simp [b, baroclinicCoeff_def, hk2, hξ2, hq0]
    · have hξ2_ne : (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := by
        rw [modeFreq_two]
        exact Complex.ofReal_ne_zero.mpr (div_ne_zero
          (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk2)) hh.ne')
      simp only [b, baroclinicCoeff_def, hk2, ↓reduceIte]
      field_simp [hξ2_ne]
  have hcont_q : Continuous (fun z : ℝ ↦ -q (slabJoin (slabHoriz x) z)) :=
    ((contDiff_fourierPoly (L₁ := L₁) (L₂ := L₂) (h := h) (modeBox N) _).continuous.comp
      (continuous_slabJoin_vert (slabHoriz x))).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hp_deriv z) (hcont_q.intervalIntegrable (-h) (slabVert x))
  rw [hp_base, sub_zero, slabJoin_slabHoriz_slabVert] at hftc
  change p x = verticalAntideriv (-h) q x
  rw [verticalAntideriv_def, ← hftc, intervalIntegral.integral_neg]

private lemma memLp_fourierPoly {L₁ L₂ h : ℝ} (S : Finset Mode3) (c : Mode3 → ℂ) :
    MemLp (fourierPoly L₁ L₂ h S c) 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
  have hcont : Continuous (fourierPoly L₁ L₂ h S c) :=
    (contDiff_fourierPoly (L₁ := L₁) (L₂ := L₂) (h := h) S c).continuous
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
    (((hcont.pow 2).continuousOn.integrableOn_compact
      (isBounded_periodicBox L₁ L₂ h).isCompact_closure).mono_set subset_closure)

/-- Partial Fourier sums on `modeBox N` converge in `L²(periodicBox)` to any `L²` function
whose Fourier coefficients are `c`. -/
theorem tendsto_setIntegral_sq_fourierPoly_sub {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {c : Mode3 → ℂ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc_herm : ∀ k, c (-k) = starRingEnd ℂ (c k))
    (hf_lp : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hf_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h f k = c k) :
    Tendsto (fun N : ℕ ↦
      ∫ x in periodicBox L₁ L₂ h, (fourierPoly L₁ L₂ h (modeBox N) c x - f x) ^ 2)
      atTop (𝓝 0) := by
  have hsum_c : Summable (fun k : Mode3 ↦ ‖c k‖ ^ 2) :=
    (hasSum_sq_perFourierCoeff hL₁ hL₂ hh hf_lp).summable.congr fun k ↦ by rw [hf_fc k]
  have hrew : ∀ N : ℕ,
      ∫ x in periodicBox L₁ L₂ h, (fourierPoly L₁ L₂ h (modeBox N) c x - f x) ^ 2 =
      boxVolume L₁ L₂ h *
        ((∑' k : Mode3, ‖c k‖ ^ 2) - ∑ k ∈ modeBox N, ‖c k‖ ^ 2) := fun N ↦ by
    have hp_lp : MemLp (fourierPoly L₁ L₂ h (modeBox N) c) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      memLp_fourierPoly (modeBox N) c
    have hsub_eq : (fun x ↦ (fourierPoly L₁ L₂ h (modeBox N) c x - f x) ^ 2) =
        fun x ↦ (fourierPoly L₁ L₂ h (modeBox N) c - f) x ^ 2 := rfl
    rw [hsub_eq, setIntegral_sq_eq_fourierHkSq_zero hL₁ hL₂ hh (hp_lp.sub hf_lp), fourierHkSq_def]
    congr 1
    have hterm : (fun k : Mode3 ↦
        modeWeight L₁ L₂ h 0 k *
          ‖perFourierCoeff L₁ L₂ h (fourierPoly L₁ L₂ h (modeBox N) c - f) k‖ ^ 2) =
        fun k ↦ if k ∈ modeBox N then 0 else ‖c k‖ ^ 2 := by
      ext k
      rw [modeWeight_def, pow_zero, one_mul, perFourierCoeff_sub hp_lp hf_lp,
        perFourierCoeff_fourierPoly hL₁ hL₂ hh (fun _ hk ↦ neg_mem_modeBox hk) hc_herm,
        hf_fc k]
      split_ifs <;> simp
    rw [hterm]
    have hsplit : ∑' k : Mode3, (if k ∈ modeBox N then (0 : ℝ) else ‖c k‖ ^ 2) +
        ∑ k ∈ modeBox N, ‖c k‖ ^ 2 = ∑' k : Mode3, ‖c k‖ ^ 2 := by
      have h2_eq : ∑' k : Mode3, (if k ∈ modeBox N then ‖c k‖ ^ 2 else 0) =
          ∑ k ∈ modeBox N, ‖c k‖ ^ 2 := by
        rw [tsum_eq_sum (s := modeBox N) fun k hk ↦ by simp [hk]]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      rw [← h2_eq]
      have h1 : Summable (fun k : Mode3 ↦ if k ∈ modeBox N then (0 : ℝ) else ‖c k‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> simp) hsum_c
      have h2 : Summable (fun k : Mode3 ↦ if k ∈ modeBox N then ‖c k‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hk]
      rw [← h1.tsum_add h2]
      exact tsum_congr fun k ↦ by split_ifs <;> ring
    linarith
  simp_rw [hrew]
  have h0 := ((tendsto_const_nhds (x := ∑' k : Mode3, ‖c k‖ ^ 2)).sub
    (tendsto_sum_modeBox hsum_c)).const_mul (boxVolume L₁ L₂ h)
  simpa [sub_self, mul_zero] using h0

/-- Synthesis of a periodic odd baroclinic vertical velocity from `H^{s+1}` barotropic
divergence-free even horizontal velocity Fourier coefficients (`2 ≤ s`). -/
theorem fourierEval_baroclinic_props {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {s : ℕ} (hs : 2 ≤ s)
    {a : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ i k, a i (-k) = starRingEnd ℂ (a i k))
    (ha_even : ∀ i k, a i (modeVertReflect k) = a i k)
    (ha_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (ha_sum : ∀ i : Fin 2,
      Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h (s + 1) k * ‖a i k‖ ^ 2)) :
    let b := baroclinicCoeff L₁ L₂ h a
    let u3 := fourierEval L₁ L₂ h b
    let uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![fourierEval L₁ L₂ h (a 0) x, fourierEval L₁ L₂ h (a 1) x]
    MemPeriodicDomainHk L₁ L₂ h s u3 ∧
    Continuous u3 ∧
    IsBoxPeriodic L₁ L₂ h u3 ∧
    IsOddInZ u3 ∧
    (∀ k : Mode3, perFourierCoeff L₁ L₂ h u3 k = b k) ∧
    u3 =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh := by
  intro b u3 uh
  have hb_herm := baroclinicCoeff_herm (L₁ := L₁) (L₂ := L₂) (h := h) ha_herm
  have hb_odd := baroclinicCoeff_odd (L₁ := L₁) (L₂ := L₂) (h := h) ha_even
  have hb_sum : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖b k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)) (fun k ↦ ?_)
      (((ha_sum 0).add (ha_sum 1)).mul_left (h ^ 2))
    have hbd := baroclinicCoeff_norm_sq_le (L₁ := L₁) (L₂ := L₂) hh a k
    have hmw : modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k ≤ modeWeight L₁ L₂ h (s + 1) k := by
      rw [modeWeight_def, modeWeight_def, pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]) s)
    calc modeWeight L₁ L₂ h s k * ‖b k‖ ^ 2
        ≤ modeWeight L₁ L₂ h s k *
            (h ^ 2 * modeFreqSq L₁ L₂ h k * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd (modeWeight_pos s k).le
      _ = h ^ 2 * ((modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k) *
            (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) := by ring
      _ ≤ h ^ 2 * (modeWeight L₁ L₂ h (s + 1) k * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmw (by positivity)) (sq_nonneg _)
      _ = h ^ 2 * (modeWeight L₁ L₂ h (s + 1) k * ‖a 0 k‖ ^ 2 +
            modeWeight L₁ L₂ h (s + 1) k * ‖a 1 k‖ ^ 2) := by ring
  obtain ⟨hu3_mem, hu3_cont, hu3_per, hu3_fc⟩ :=
    fourierEval_props hL₁ hL₂ hh hs hb_herm hb_sum
  have huh_props : ∀ i : Fin 2,
      MemPeriodicDomainHk L₁ L₂ h (s + 1) (fun x ↦ uh x i) ∧
      IsBoxPeriodic L₁ L₂ h (fun x ↦ uh x i) ∧
      ∀ k, perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k = a i k := fun i ↦ by
    have hcomp : (fun x ↦ uh x i) = fourierEval L₁ L₂ h (a i) := by
      ext x; fin_cases i <;> rfl
    rw [hcomp]
    obtain ⟨hm, _, hp, hfc⟩ := fourierEval_props hL₁ hL₂ hh (by omega) (ha_herm i) (ha_sum i)
    exact ⟨hm, hp, hfc⟩
  refine ⟨hu3_mem, hu3_cont, hu3_per, isOddInZ_fourierEval hb_odd, hu3_fc, ?_⟩
  let q_coeff : Mode3 → ℂ := fun k ↦
    (Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ)) * a 0 k +
      (Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ)) * a 1 k
  have hd0_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (fun x ↦ uh x 0)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (((huh_props 0).1.1.mono (by omega)).weakPartialDeriv_mem 0)
  have hd1_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (fun x ↦ uh x 1)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (((huh_props 1).1.1.mono (by omega)).weakPartialDeriv_mem 1)
  have hdiv_lp : MemLp (weakHorizDiv (periodicBox L₁ L₂ h) uh) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := hd0_lp.add hd1_lp
  have hdiv_fc : ∀ k : Mode3,
      perFourierCoeff L₁ L₂ h (weakHorizDiv (periodicBox L₁ L₂ h) uh) k = q_coeff k := fun k ↦ by
    rw [show weakHorizDiv (periodicBox L₁ L₂ h) uh =
        weakPartialDeriv (periodicBox L₁ L₂ h) 0 (fun x ↦ uh x 0) +
          weakPartialDeriv (periodicBox L₁ L₂ h) 1 (fun x ↦ uh x 1) from rfl,
      perFourierCoeff_add hd0_lp hd1_lp,
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh ((huh_props 0).1.2.mono (by omega))
        (huh_props 0).2.1.isBoxPeriodicAE 0 k,
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh ((huh_props 1).1.2.mono (by omega))
        (huh_props 1).2.1.isBoxPeriodicAE 1 k,
      (huh_props 0).2.2 k, (huh_props 1).2.2 k]
  have hq_herm : ∀ k, q_coeff (-k) = starRingEnd ℂ (q_coeff k) := fun k ↦ by
    have hmf_neg : ∀ j : Fin 3, modeFreq L₁ L₂ h (-k) j = -modeFreq L₁ L₂ h k j := fun j ↦ by
      rw [modeFreq_def, modeFreq_def, Pi.neg_apply, Int.cast_neg]; ring
    simp only [q_coeff, hmf_neg, ha_herm, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg]
    ring
  have hlim_q := tendsto_setIntegral_sq_fourierPoly_sub hL₁ hL₂ hh hq_herm hdiv_lp hdiv_fc
  have hw_lp : MemLp (weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_verticalAntideriv_periodicBox hh hdiv_lp
  have hlim_w : Tendsto (fun N : ℕ ↦
      ∫ x in periodicBox L₁ L₂ h,
        (fourierPoly L₁ L₂ h (modeBox N) b x -
          weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_)
      (by simpa only [mul_zero] using hlim_q.const_mul ((h - (-h)) ^ 2))
    have hdiff_lp : MemLp (fourierPoly L₁ L₂ h (modeBox N) q_coeff -
        weakHorizDiv (periodicBox L₁ L₂ h) uh) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memLp_fourierPoly (modeBox N) q_coeff).sub hdiv_lp
    have hv_lp := memLp_verticalAntideriv_periodicBox hh hdiff_lp
    have hdiv_prod :=
      integrable_prod_restrict_of_integrableOn_cylSlab (memLp_two_integrableOn_periodicBox hdiv_lp)
    have hae_sub : (fun x ↦ fourierPoly L₁ L₂ h (modeBox N) b x -
          weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      verticalAntideriv (-h) (fourierPoly L₁ L₂ h (modeBox N) q_coeff -
        weakHorizDiv (periodicBox L₁ L₂ h) uh) := by
      let μy : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (periodicRect L₁ L₂)
      let μz : Measure ℝ := volume.restrict (Ioo (-h) h)
      have hmp := measurePreserving_slabMeasurableEquiv_periodicBox L₁ L₂ h
      have hpull : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            fourierPoly L₁ L₂ h (modeBox N) b (slabMeasurableEquiv p) -
              weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh (slabMeasurableEquiv p))
          =ᵐ[μy.prod μz]
          (fun p ↦ verticalAntideriv (-h) (fourierPoly L₁ L₂ h (modeBox N) q_coeff -
            weakHorizDiv (periodicBox L₁ L₂ h) uh) (slabMeasurableEquiv p)) := by
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μy) (ν := μz)).ae
            hdiv_prod.prod_right_ae,
          (Measure.quasiMeasurePreserving_snd (μ := μy) (ν := μz)).ae
            (ae_restrict_mem measurableSet_Ioo)] with p hy hpz
        rw [slabMeasurableEquiv_apply,
          fourierPoly_baroclinic_eq_verticalAntideriv hL₁ hL₂ hh ha_even ha_div N,
          verticalAntideriv_def, weakBaroclinicVertVel_apply, verticalAntideriv_def,
          slabHoriz_slabJoin, slabVert_slabJoin]
        have hq_ii : IntervalIntegrable
            (fun ξ ↦ fourierPoly L₁ L₂ h (modeBox N) q_coeff (slabJoin p.1 ξ)) volume (-h) p.2 :=
          ((contDiff_fourierPoly (L₁ := L₁) (L₂ := L₂) (h := h) (modeBox N) q_coeff).continuous.comp
            (continuous_slabJoin_vert p.1)).intervalIntegrable _ _
        have hd_ii : IntervalIntegrable
            (fun ξ ↦ weakHorizDiv (periodicBox L₁ L₂ h) uh (slabJoin p.1 ξ)) volume (-h) p.2 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpz.1.le]
          exact IntegrableOn.mono_set hy fun _ hξ ↦ ⟨hξ.1, hξ.2.trans_lt hpz.2⟩
        simp only [Pi.sub_apply]
        rw [intervalIntegral.integral_sub hq_ii hd_ii]; ring
      have hsymm := (hmp.symm slabMeasurableEquiv).quasiMeasurePreserving.ae_eq_comp hpull
      exact hsymm.mono fun x hx ↦ by simpa using hx
    rw [integral_congr_ae (hae_sub.mono fun _ hx ↦ congrArg (fun t : ℝ ↦ t ^ 2) hx)]
    simpa only [periodicBox_def, verticalAntideriv_def, Pi.sub_apply] using
      setIntegral_sq_verticalAntideriv_cylSlab_le (by linarith) hdiff_lp hv_lp.integrable_sq
  have hu3_lp : MemLp u3 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hu3_mem.1.mono (Nat.zero_le _))
  have hlim_u3 := tendsto_setIntegral_sq_fourierPoly_sub hL₁ hL₂ hh hb_herm hu3_lp hu3_fc
  have hint_le : ∀ N : ℕ,
      ∫ x in periodicBox L₁ L₂ h,
        (u3 x - weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x) ^ 2 ≤
      2 * (∫ x in periodicBox L₁ L₂ h, (fourierPoly L₁ L₂ h (modeBox N) b x - u3 x) ^ 2) +
        2 * (∫ x in periodicBox L₁ L₂ h, (fourierPoly L₁ L₂ h (modeBox N) b x -
          weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x) ^ 2) := fun N ↦ by
    have hp_lp : MemLp (fourierPoly L₁ L₂ h (modeBox N) b) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      memLp_fourierPoly (modeBox N) b
    have h1 : Integrable (fun x ↦ 2 * (fourierPoly L₁ L₂ h (modeBox N) b x - u3 x) ^ 2)
        (volume.restrict (periodicBox L₁ L₂ h)) := by
      simpa only [Pi.sub_apply] using (hp_lp.sub hu3_lp).integrable_sq.const_mul 2
    have h2 : Integrable (fun x ↦ 2 * (fourierPoly L₁ L₂ h (modeBox N) b x -
        weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x) ^ 2)
        (volume.restrict (periodicBox L₁ L₂ h)) := by
      simpa only [Pi.sub_apply] using (hp_lp.sub hw_lp).integrable_sq.const_mul 2
    have hfg : Integrable (fun x ↦ (u3 x -
        weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x) ^ 2)
        (volume.restrict (periodicBox L₁ L₂ h)) := by
      simpa only [Pi.sub_apply] using (hu3_lp.sub hw_lp).integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
    refine integral_mono_ae hfg (h1.add h2) (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((fourierPoly L₁ L₂ h (modeBox N) b x - u3 x) +
      (fourierPoly L₁ L₂ h (modeBox N) b x -
        weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x))]
  have hle0 : ∫ x in periodicBox L₁ L₂ h,
      (u3 x - weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x) ^ 2 ≤ 0 :=
    ge_of_tendsto (by simpa using (hlim_u3.const_mul 2).add (hlim_w.const_mul 2))
      (Filter.Eventually.of_forall hint_le)
  have hfg_int : Integrable (fun x ↦ (u3 x -
      weakBaroclinicVertVel (periodicBox L₁ L₂ h) (-h) uh x) ^ 2)
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    simpa only [Pi.sub_apply] using (hu3_lp.sub hw_lp).integrable_sq
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hfg_int).mp (le_antisymm hle0 (integral_nonneg fun _ ↦ sq_nonneg _))
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end BaroclinicFourier

end TauCeti.PDE
