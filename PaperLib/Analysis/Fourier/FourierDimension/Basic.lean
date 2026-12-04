module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Decay

/-!
# Fourier Dimension of Subsets of Euclidean Space

Foundational theory of Fourier decay of finite Borel measures and Fourier dimension of subsets of
`EuclideanSpace ℝ (Fin d)`:

1. **Polynomial Fourier decay** (`PaperLib.MeasureTheory.FourierDimension.HasFourierDecay`): a
   Borel measure `μ` satisfies `HasFourierDecay μ β` if `‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)`
   for all `ξ ≠ 0` and some constant `C : ℝ`. We develop monotonicity in `β`, invariance under
   translations and positive scalings, reduction to large frequencies
   (`HasFourierDecay.of_eventually`), and equivalence with the ℓ∞ coordinate norm
   `‖WithLp.ofLp ξ‖` (`hasFourierDecay_iff_piNorm`).
2. **Smooth-cutoff stability** (`hasFourierDecay_withDensity_of_contDiff_hasCompactSupport`):
   multiplying a finite Borel measure `μ` satisfying `HasFourierDecay μ β` (`0 ≤ β`) by a
   nonnegative smooth compactly supported density `f` preserves finite total mass, keeps the
   support inside `μ.support ∩ tsupport f`, preserves concentration on any set `E`, and preserves
   `HasFourierDecay _ β`.
3. **Topological-support and measure-theoretic Fourier dimensions** (`fourierDim`,
   `measFourierDim` in `PaperLib.MeasureTheory.FourierDimension`): the supremum of `β ∈ [0, d]`
   admitted by a Borel probability measure with `HasFourierDecay μ β` and either `μ.support ⊆ E` or
   `μ Eᶜ = 0`. We establish basic bounds (`0 ≤ · ≤ d`), empty-set vanishing,
   introduction/elimination characterizations, the comparison `fourierDim E ≤ measFourierDim E`
   with equality on closed sets, monotonicity, translation invariance, full dimension `d` for
   full-measure sets and sets with nonempty interior, and concrete singleton / whole-space
   witnesses.

## Main declarations

* `HasFourierDecay`, `hasFourierDecay_def`, `HasFourierDecay.zero`, `HasFourierDecay.mono`,
  `HasFourierDecay.map_add_const`, `HasFourierDecay.smul`, `HasFourierDecay.of_eventually`,
  `hasFourierDecay_iff_piNorm`
* `hasFourierDecay_withDensity_of_contDiff_hasCompactSupport`,
  `support_withDensity_ofReal_subset`, `withDensity_ofReal_compl_eq_zero`
* `fourierDim`, `fourierDim_def`, `measFourierDim`, `measFourierDim_def`
* `fourierDim_nonneg`, `fourierDim_le_dim`, `fourierDim_empty`,
  `measFourierDim_nonneg`, `measFourierDim_le_dim`, `measFourierDim_empty`
* `le_fourierDim_of_exists_measure`, `exists_measure_of_lt_fourierDim`,
  `fourierDim_le_of_forall`, `le_fourierDim_of_forall_lt`,
  `le_measFourierDim_of_exists_measure`, `exists_measure_of_lt_measFourierDim`,
  `measFourierDim_le_of_forall`, `le_measFourierDim_of_forall_lt`
* `fourierDim_le_measFourierDim`, `fourierDim_eq_measFourierDim_of_isClosed`,
  `fourierDim_mono`, `measFourierDim_mono`
* `fourierDim_image_add_const`, `fourierDim_image_sub_const`, `fourierDim_preimage_add_const`,
  `measFourierDim_image_add_const`, `measFourierDim_image_sub_const`,
  `measFourierDim_preimage_add_const`
* `measFourierDim_eq_dim_of_volume_compl_eq_zero`, `fourierDim_eq_dim_of_nonempty_interior`,
  `fourierDim_singleton_eq_zero`, `measFourierDim_singleton_eq_zero`,
  `fourierDim_univ_eq_dim`, `measFourierDim_univ_eq_dim`

## Implementation notes

* **Infinite-measure convention**: `fourierMeasure μ ξ` is defined as the Bochner integral of the
  unit-modulus character `expChar ξ`. When `μ` is infinite, `expChar ξ` is not integrable, so
  `fourierMeasure μ ξ = 0` and `μ.real Set.univ = 0` by Mathlib's default Bochner-integral
  convention. Consequently, `norm_fourierMeasure_le` and elementary `HasFourierDecay` lemmas
  (`HasFourierDecay.zero`, `HasFourierDecay.mono`, `HasFourierDecay.smul`,
  `HasFourierDecay.of_eventually`) hold unconditionally without `[IsFiniteMeasure μ]`. Both
  `fourierDim` and `measFourierDim` quantify strictly over `IsProbabilityMeasure μ`, so Fourier
  dimension is unaffected by this convention.

## References

* Pertti Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  `doi:10.1017/cbo9781316227619`.
* Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`.
* Jean Bourgain and Semyon Dyatlov, *Fourier dimension and spectral gaps for hyperbolic surfaces*,
  Geometric and Functional Analysis (2017), `doi:10.1007/s00039-017-0412-0`.
* R. Salem, *Sets of uniqueness and sets of multiplicity*, Transactions of the American
  Mathematical Society (1943), `doi:10.1090/s0002-9947-1943-0008428-8`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

namespace PaperLib.MeasureTheory.FourierDimension

/-! ### Polynomial Fourier decay of measures -/

section HasFourierDecay

variable {d : ℕ}

/-- A Borel measure `μ` on `EuclideanSpace ℝ (Fin d)` has polynomial Fourier decay of order `β`
if there exists `C : ℝ` such that `‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)` for all nonzero
frequencies `ξ`. By Mathlib's Bochner-integral convention, `fourierMeasure μ` vanishes identically
on infinite measures, so elementary decay lemmas hold without `[IsFiniteMeasure μ]`. -/
@[expose] def HasFourierDecay (μ : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 → ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)

lemma hasFourierDecay_def (μ : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ) :
    HasFourierDecay μ β ↔
      ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2) :=
  Iff.rfl

/-- Every Borel measure has Fourier decay of order `0` (via `norm_fourierMeasure_le`, using the
Bochner-integral convention on infinite measures). -/
lemma HasFourierDecay.zero (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    HasFourierDecay μ 0 :=
  ⟨μ.real Set.univ, fun ξ _ ↦ by simpa using norm_fourierMeasure_le μ ξ⟩

/-- Fourier decay is antitone in nonnegative exponents (holding for all measures via
`norm_fourierMeasure_le`). -/
lemma HasFourierDecay.mono {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (h : HasFourierDecay μ β₂) :
    HasFourierDecay μ β₁ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C (μ.real Set.univ), fun ξ hξ ↦ ?_⟩
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rcases le_total ‖ξ‖ 1 with hle | hge
  · have hpow : (1 : ℝ) ≤ ‖ξ‖ ^ (-β₁ / 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hnorm_pos hle (by linarith)
    calc ‖fourierMeasure μ ξ‖ ≤ μ.real Set.univ := norm_fourierMeasure_le μ ξ
      _ ≤ max C (μ.real Set.univ) := le_max_right _ _
      _ = max C (μ.real Set.univ) * 1 := (mul_one _).symm
      _ ≤ max C (μ.real Set.univ) * ‖ξ‖ ^ (-β₁ / 2) :=
          mul_le_mul_of_nonneg_left hpow (le_trans measureReal_nonneg (le_max_right _ _))
  · have hpow : ‖ξ‖ ^ (-β₂ / 2) ≤ ‖ξ‖ ^ (-β₁ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hge (by linarith)
    have hmax_nonneg : 0 ≤ max C (μ.real Set.univ) :=
      le_trans measureReal_nonneg (le_max_right _ _)
    calc ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β₂ / 2) := hC ξ hξ
      _ ≤ max C (μ.real Set.univ) * ‖ξ‖ ^ (-β₂ / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hnorm_pos.le _)
      _ ≤ max C (μ.real Set.univ) * ‖ξ‖ ^ (-β₁ / 2) :=
          mul_le_mul_of_nonneg_left hpow hmax_nonneg

/-- Translating a measure preserves polynomial Fourier decay. -/
lemma HasFourierDecay.map_add_const {μ : Measure (EuclideanSpace ℝ (Fin d))} {β : ℝ}
    (h : HasFourierDecay μ β) (a : EuclideanSpace ℝ (Fin d)) :
    HasFourierDecay (μ.map (· + a)) β := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun ξ hξ ↦ ?_⟩
  rw [fourierMeasure_map_add_const, norm_mul, norm_expChar, one_mul]
  exact hC ξ hξ

/-- Scaling a measure by an extended nonnegative scalar preserves polynomial Fourier decay
(when `c = ∞`, `c.toReal = 0` matches the Bochner-integral convention on infinite measures). -/
lemma HasFourierDecay.smul {μ : Measure (EuclideanSpace ℝ (Fin d))} {β : ℝ}
    (h : HasFourierDecay μ β) (c : ℝ≥0∞) : HasFourierDecay (c • μ) β := by
  obtain ⟨C, hC⟩ := h
  refine ⟨c.toReal * C, fun ξ hξ ↦ ?_⟩
  rw [fourierMeasure_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC ξ hξ) ENNReal.toReal_nonneg

/-- For `0 ≤ β`, an asymptotic Fourier decay estimate for `R ≤ ‖ξ‖` implies global
`HasFourierDecay μ β` (using `norm_fourierMeasure_le` on the bounded region `‖ξ‖ ≤ R`). -/
lemma HasFourierDecay.of_eventually {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {β R C : ℝ} (hβ : 0 ≤ β)
    (h : ∀ ξ : EuclideanSpace ℝ (Fin d), R ≤ ‖ξ‖ → ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)) :
    HasFourierDecay μ β := by
  refine ⟨max C (μ.real Set.univ * R ^ (β / 2)), fun ξ hξ ↦ ?_⟩
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rcases le_total R ‖ξ‖ with hge | hle
  · exact (h ξ hge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hnorm_pos.le _))
  · have hpow : ‖ξ‖ ^ (β / 2) ≤ R ^ (β / 2) :=
      Real.rpow_le_rpow hnorm_pos.le hle (by linarith)
    have hinv : (1 : ℝ) ≤ R ^ (β / 2) * ‖ξ‖ ^ (-β / 2) := by
      have h1 : ‖ξ‖ ^ (β / 2) * ‖ξ‖ ^ (-β / 2) = 1 := by
        rw [← Real.rpow_add hnorm_pos, show β / 2 + -β / 2 = 0 by ring, Real.rpow_zero]
      calc (1 : ℝ) = ‖ξ‖ ^ (β / 2) * ‖ξ‖ ^ (-β / 2) := h1.symm
        _ ≤ R ^ (β / 2) * ‖ξ‖ ^ (-β / 2) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hnorm_pos.le _)
    calc ‖fourierMeasure μ ξ‖ ≤ μ.real Set.univ := norm_fourierMeasure_le μ ξ
      _ = μ.real Set.univ * 1 := (mul_one _).symm
      _ ≤ μ.real Set.univ * (R ^ (β / 2) * ‖ξ‖ ^ (-β / 2)) :=
          mul_le_mul_of_nonneg_left hinv measureReal_nonneg
      _ = (μ.real Set.univ * R ^ (β / 2)) * ‖ξ‖ ^ (-β / 2) := (mul_assoc _ _ _).symm
      _ ≤ max C (μ.real Set.univ * R ^ (β / 2)) * ‖ξ‖ ^ (-β / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hnorm_pos.le _)

private lemma piNorm_le_euclideanNorm (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.ofLp ξ‖ ≤ ‖ξ‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).2 fun i ↦ ?_
  simpa using PiLp.norm_apply_le ξ i

private lemma euclideanNorm_le_sqrt_mul_piNorm (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ≤ Real.sqrt (d : ℝ) * ‖WithLp.ofLp ξ‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin d, ‖ξ i‖ ^ 2 ≤ (d : ℝ) * ‖WithLp.ofLp ξ‖ ^ 2 := by
    calc ∑ i : Fin d, ‖ξ i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖WithLp.ofLp ξ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            gcongr
            exact norm_le_pi_norm (WithLp.ofLp ξ) i
      _ = (d : ℝ) * ‖WithLp.ofLp ξ‖ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖ξ i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * ‖WithLp.ofLp ξ‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (d : ℝ) * Real.sqrt (‖WithLp.ofLp ξ‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt (d : ℝ) * ‖WithLp.ofLp ξ‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Polynomial Fourier decay with respect to the Euclidean norm is equivalent to polynomial
Fourier decay with respect to the ℓ∞ coordinate norm `‖WithLp.ofLp ξ‖`. -/
theorem hasFourierDecay_iff_piNorm (μ : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ) :
    HasFourierDecay μ β ↔
      ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        ‖fourierMeasure μ ξ‖ ≤ C * ‖WithLp.ofLp ξ‖ ^ (-β / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · constructor <;> intro _ <;> refine ⟨0, fun ξ hξ ↦ absurd (Subsingleton.elim ξ 0) hξ⟩
  have hd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hpi_pos : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 → 0 < ‖WithLp.ofLp ξ‖ := fun ξ hξ ↦ by
    refine norm_pos_iff.mpr fun h0 ↦ hξ ?_
    ext i
    exact congrFun h0 i
  have hne0 : (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h0
    simp at this
  constructor
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := by
      have hpos : 0 < ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ ^ (-β / 2) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr hne0) _
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC _ hne0)) hpos
    rcases le_total 0 β with hβ | hβ
    · refine ⟨C, fun ξ hξ ↦ ?_⟩
      have hle : ‖ξ‖ ^ (-β / 2) ≤ ‖WithLp.ofLp ξ‖ ^ (-β / 2) :=
        Real.rpow_le_rpow_of_nonpos (hpi_pos ξ hξ) (piNorm_le_euclideanNorm ξ) (by linarith)
      exact (hC ξ hξ).trans (mul_le_mul_of_nonneg_left hle hC0)
    · refine ⟨C * (Real.sqrt (d : ℝ)) ^ (-β / 2), fun ξ hξ ↦ ?_⟩
      have hle : ‖ξ‖ ^ (-β / 2) ≤ (Real.sqrt (d : ℝ)) ^ (-β / 2) * ‖WithLp.ofLp ξ‖ ^ (-β / 2) := by
        rw [← Real.mul_rpow hd_pos.le (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (euclideanNorm_le_sqrt_mul_piNorm ξ) (by linarith)
      exact (hC ξ hξ).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle hC0)
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := by
      have hpos : 0 < ‖WithLp.ofLp (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))‖ ^ (-β / 2) :=
        Real.rpow_pos_of_pos (hpi_pos _ hne0) _
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC _ hne0)) hpos
    rcases le_total 0 β with hβ | hβ
    · refine ⟨C * (Real.sqrt (d : ℝ)) ^ (β / 2), fun ξ hξ ↦ ?_⟩
      have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hle : ‖WithLp.ofLp ξ‖ ^ (-β / 2) ≤ (Real.sqrt (d : ℝ)) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) := by
        have h1 : (Real.sqrt (d : ℝ) * ‖WithLp.ofLp ξ‖) ^ (-β / 2) ≤ ‖ξ‖ ^ (-β / 2) :=
          Real.rpow_le_rpow_of_nonpos hnorm_pos (euclideanNorm_le_sqrt_mul_piNorm ξ) (by linarith)
        rw [Real.mul_rpow hd_pos.le (norm_nonneg _)] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hd_pos.le (β / 2))
        rw [← mul_assoc, ← Real.rpow_add hd_pos, show β / 2 + -β / 2 = 0 by ring,
          Real.rpow_zero, one_mul] at hmul
        exact hmul
      exact (hC ξ hξ).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle hC0)
    · refine ⟨C, fun ξ hξ ↦ ?_⟩
      have hle : ‖WithLp.ofLp ξ‖ ^ (-β / 2) ≤ ‖ξ‖ ^ (-β / 2) :=
        Real.rpow_le_rpow (norm_nonneg _) (piNorm_le_euclideanNorm ξ) (by linarith)
      exact (hC ξ hξ).trans (mul_le_mul_of_nonneg_left hle hC0)

end HasFourierDecay

/-! ### Smooth-cutoff preservation of Fourier decay -/

section SmoothCutoff

variable {d : ℕ}

/-- The topological support of `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` is contained in
`μ.support ∩ tsupport f`. -/
lemma support_withDensity_ofReal_subset (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).support ⊆ μ.support ∩ tsupport f := by
  refine subset_inter ?_ ?_
  · exact (withDensity_absolutelyContinuous μ _).support_mono
  · refine Measure.support_subset_of_isClosed (isClosed_tsupport f) ?_
    rw [mem_ae_iff, withDensity_apply _ (isClosed_tsupport f).isOpen_compl.measurableSet]
    refine setLIntegral_eq_zero (isClosed_tsupport f).isOpen_compl.measurableSet fun x hx ↦ ?_
    have hfx : f x = 0 := Function.notMem_support.mp fun hs ↦ hx (subset_tsupport f hs)
    simp [hfx]

/-- Density multiplication preserves measure concentration on any subset `E`. -/
lemma withDensity_ofReal_compl_eq_zero {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : μ Eᶜ = 0) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) Eᶜ = 0 :=
  withDensity_absolutelyContinuous μ _ hE

private lemma integrable_fourier_of_contDiff_hasCompactSupport
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) :
    Integrable (𝓕 g) volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hg hsupp (d + 1)
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; push_cast; linarith
  have hint_weight : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))) volume :=
    integrable_one_add_norm hdim
  refine (hint_weight.const_mul (max C 0)).mono'
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂
      (hg.continuous.integrable_of_hasCompactSupport hsupp)).aestronglyMeasurable
    (ae_of_all volume fun η ↦ ?_)
  have h1 : 0 < 1 + ‖η‖ := by positivity
  have hpow_pos : 0 < (1 + ‖η‖) ^ (d + 1) := pow_pos h1 _
  have hle : ‖𝓕 g η‖ ≤ max C 0 * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpow_pos, mul_comm]
    exact (hC η).trans (le_max_left C 0)
  simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right C 0)
    (Real.rpow_nonneg h1.le _))] using hle

private lemma fourierMeasure_withDensity_eq_integral_fourier
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ξ =
      ∫ η, 𝓕 (fun x ↦ (f x : ℂ)) η * fourierMeasure μ (ξ - η) ∂volume := by
  set g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (f x : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
  have hg_supp : HasCompactSupport g := hsupp.comp_left Complex.ofReal_zero
  have hg_int : Integrable g volume :=
    hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp
  have hFg_int : Integrable (𝓕 g) volume :=
    integrable_fourier_of_contDiff_hasCompactSupport hg_smooth hg_supp
  have hinv : ∀ x, g x = ∫ η, 𝓕 g η * expChar (-η) x ∂volume := fun x ↦ by
    have h1 := congrFun (hg_smooth.continuous.fourierInv_fourier_eq hg_int hFg_int) x
    rw [← h1, Real.fourierInv_eq']
    congr 1; ext η
    rw [smul_eq_mul, mul_comm, expChar_def]
    congr 2
    rw [inner_neg_left, real_inner_comm]
    push_cast; ring
  have hmeas_f : Measurable (fun x ↦ ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf.continuous.measurable
  rw [fourierMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas_f
      (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun x ↦ (ENNReal.ofReal (f x)).toReal • expChar ξ x) =
      fun x ↦ (∫ η, 𝓕 g η * expChar (-η) x ∂volume) * expChar ξ x := by
    ext x
    rw [ENNReal.toReal_ofReal (hf_nonneg x), Complex.real_smul, ← hinv x]
  rw [hrew]
  have hrew2 : (fun x ↦ (∫ η, 𝓕 g η * expChar (-η) x ∂volume) * expChar ξ x) =
      fun x ↦ ∫ η, 𝓕 g η * expChar (ξ - η) x ∂volume := by
    ext x
    rw [← integral_mul_const]
    congr 1; ext η
    rw [mul_assoc, ← expChar_add_left, neg_add_eq_sub]
  rw [hrew2]
  have hprod_int : Integrable (Function.uncurry fun (x η : EuclideanSpace ℝ (Fin d)) ↦
      𝓕 g η * expChar (ξ - η) x) (μ.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (x η : EuclideanSpace ℝ (Fin d)) ↦
        𝓕 g η * expChar (ξ - η) x) (μ.prod volume) := by
      have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          𝓕 g p.2) :=
        (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hg_int).comp continuous_snd
      have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          expChar (ξ - p.2) p.1) := by
        simp_rw [expChar_def]
        fun_prop
      exact (hc1.mul hc2).aestronglyMeasurable
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 : ℝ) * ‖𝓕 g p.2‖) (μ.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod hFg_int.norm
    refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
    simp [Function.uncurry, norm_expChar]
  rw [integral_integral_swap hprod_int]
  congr 1; ext η
  rw [integral_const_mul, fourierMeasure_def]

private lemma rpow_neg_half_le_of_half_le {a b β : ℝ} (ha : 0 < a) (hba : a / 2 ≤ b) (hβ : 0 ≤ β) :
    b ^ (-β / 2) ≤ (2 : ℝ) ^ (β / 2) * a ^ (-β / 2) := by
  have h1 : b ^ (-β / 2) ≤ (a / 2) ^ (-β / 2) :=
    Real.rpow_le_rpow_of_nonpos (half_pos ha) hba (by linarith)
  have h2 : b ^ (-β / 2) ≤ a ^ (-β / 2) / (2 : ℝ) ^ (-β / 2) := by
    have hdiv := Real.div_rpow ha.le (by norm_num : (0 : ℝ) ≤ 2) (-β / 2)
    simpa only [← hdiv] using h1
  have h3 : (2 : ℝ) ^ (-β / 2) = ((2 : ℝ) ^ (β / 2))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_div]
  rw [h3, div_inv_eq_mul, mul_comm] at h2
  exact h2

/-- **Smooth-cutoff preservation of polynomial Fourier decay.** Multiplying a finite Borel measure
`μ` with `HasFourierDecay μ β` (`0 ≤ β`) by a nonnegative smooth compactly supported density `f`
yields a finite measure whose Fourier transform again satisfies `HasFourierDecay _ β`. -/
theorem hasFourierDecay_withDensity_of_contDiff_hasCompactSupport
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β) (hμ : HasFourierDecay μ β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (hf_nonneg : ∀ x, 0 ≤ f x) :
    IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∧
      HasFourierDecay (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) β := by
  have hfin : IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
    obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hf.continuous
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    have hle : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ _x, ENNReal.ofReal M ∂μ :=
      lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ((le_abs_self (f x)).trans (hM x))
    exact hle.trans_lt (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ))
  refine ⟨hfin, ?_⟩
  set g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (f x : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
  have hg_supp : HasCompactSupport g := hsupp.comp_left Complex.ofReal_zero
  have hg_int : Integrable g volume :=
    hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp
  have hFg_int : Integrable (𝓕 g) volume :=
    integrable_fourier_of_contDiff_hasCompactSupport hg_smooth hg_supp
  obtain ⟨Cμ, hCμ⟩ := hμ
  set C₀ : ℝ := max Cμ 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right _ _
  have hCμ' : ∀ ζ : EuclideanSpace ℝ (Fin d), ζ ≠ 0 →
      ‖fourierMeasure μ ζ‖ ≤ C₀ * ‖ζ‖ ^ (-β / 2) := fun ζ hζ ↦
    (hCμ ζ hζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  set N : ℕ := d + 1 + Nat.ceil (β / 2)
  obtain ⟨CN, hCN⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hg_smooth hg_supp N
  set C₁ : ℝ := max CN 0
  have hC₁_nonneg : 0 ≤ C₁ := le_max_right _ _
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; push_cast; linarith
  have hint_tail : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))) volume :=
    integrable_one_add_norm hdim
  set I_F : ℝ := ∫ η : EuclideanSpace ℝ (Fin d), ‖𝓕 g η‖ ∂volume
  set I_w : ℝ := ∫ η : EuclideanSpace ℝ (Fin d), (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) ∂volume
  refine HasFourierDecay.of_eventually (R := 1) hβ
    (C := C₀ * (2 : ℝ) ^ (β / 2) * I_F + μ.real Set.univ * C₁ * (2 : ℝ) ^ (β / 2) * I_w)
    fun ξ hξ1 ↦ ?_
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ1
  rw [fourierMeasure_withDensity_eq_integral_fourier μ hf hsupp hf_nonneg ξ]
  have hbound_pt : ∀ η : EuclideanSpace ℝ (Fin d),
      ‖𝓕 g η * fourierMeasure μ (ξ - η)‖ ≤
        C₀ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) * ‖𝓕 g η‖ +
          μ.real Set.univ * C₁ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) *
            (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := fun η ↦ by
    have hterm1_nonneg : 0 ≤ C₀ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) * ‖𝓕 g η‖ := by positivity
    have hterm2_nonneg : 0 ≤ μ.real Set.univ * C₁ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) *
        (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
      have : 0 ≤ (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (by positivity) _
      have : 0 ≤ μ.real Set.univ := measureReal_nonneg
      positivity
    rw [norm_mul]
    rcases le_total ‖η‖ (‖ξ‖ / 2) with hsmall | hlarge
    · have hsub_ge : ‖ξ‖ / 2 ≤ ‖ξ - η‖ := by
        have htri := norm_sub_norm_le ξ η
        linarith
      have hsub_pos : 0 < ‖ξ - η‖ := lt_of_lt_of_le (half_pos hξ_pos) hsub_ge
      have hsub_ne : ξ - η ≠ 0 := norm_pos_iff.mp hsub_pos
      have hpow : ‖ξ - η‖ ^ (-β / 2) ≤ (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) :=
        rpow_neg_half_le_of_half_le hξ_pos hsub_ge hβ
      have hmain : ‖𝓕 g η‖ * ‖fourierMeasure μ (ξ - η)‖ ≤
          C₀ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) * ‖𝓕 g η‖ := by
        calc ‖𝓕 g η‖ * ‖fourierMeasure μ (ξ - η)‖
            ≤ ‖𝓕 g η‖ * (C₀ * ‖ξ - η‖ ^ (-β / 2)) :=
              mul_le_mul_of_nonneg_left (hCμ' (ξ - η) hsub_ne) (norm_nonneg _)
          _ ≤ ‖𝓕 g η‖ * (C₀ * ((2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC₀_nonneg) (norm_nonneg _)
          _ = C₀ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) * ‖𝓕 g η‖ := by ring
      linarith
    · have h1η_pos : 0 < 1 + ‖η‖ := by positivity
      have h1η_ge : ‖ξ‖ / 2 ≤ 1 + ‖η‖ := by linarith
      have hceil : β / 2 ≤ (Nat.ceil (β / 2) : ℝ) := Nat.le_ceil (β / 2)
      have hN_cast : (N : ℝ) = ((d + 1 : ℕ) : ℝ) + (Nat.ceil (β / 2) : ℝ) := by
        simp [N]
      have hdecay : ‖𝓕 g η‖ ≤ C₁ * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) *
          (1 + ‖η‖) ^ (-(Nat.ceil (β / 2) : ℝ)) := by
        have hCN' := (hCN η).trans (le_max_left CN 0)
        have hposN : 0 < (1 + ‖η‖) ^ N := pow_pos h1η_pos N
        have hdiv : ‖𝓕 g η‖ ≤ C₁ * ((1 + ‖η‖) ^ N)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hposN, mul_comm]; exact hCN'
        calc ‖𝓕 g η‖ ≤ C₁ * ((1 + ‖η‖) ^ N)⁻¹ := hdiv
          _ = C₁ * (1 + ‖η‖) ^ (-(N : ℝ)) := by
              rw [Real.rpow_neg h1η_pos.le, Real.rpow_natCast]
          _ = C₁ * ((1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) *
                (1 + ‖η‖) ^ (-(Nat.ceil (β / 2) : ℝ))) := by
              rw [← Real.rpow_add h1η_pos, hN_cast]; congr 2; ring
          _ = C₁ * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) *
                (1 + ‖η‖) ^ (-(Nat.ceil (β / 2) : ℝ)) := (mul_assoc _ _ _).symm
      have hge1 : 1 ≤ 1 + ‖η‖ := by linarith [norm_nonneg η]
      have hceil_pow : (1 + ‖η‖) ^ (-(Nat.ceil (β / 2) : ℝ)) ≤ (1 + ‖η‖) ^ (-β / 2) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      have hξ_pow : (1 + ‖η‖) ^ (-β / 2) ≤ (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) :=
        rpow_neg_half_le_of_half_le hξ_pos h1η_ge hβ
      have hFg_bound : ‖𝓕 g η‖ ≤ C₁ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) *
          (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
        calc ‖𝓕 g η‖
            ≤ C₁ * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) *
                (1 + ‖η‖) ^ (-(Nat.ceil (β / 2) : ℝ)) := hdecay
          _ ≤ C₁ * (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2)) :=
              mul_le_mul_of_nonneg_left (hceil_pow.trans hξ_pow)
                (mul_nonneg hC₁_nonneg (Real.rpow_nonneg h1η_pos.le _))
          _ = C₁ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) *
                (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by ring
      have hmain : ‖𝓕 g η‖ * ‖fourierMeasure μ (ξ - η)‖ ≤
          μ.real Set.univ * C₁ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) *
            (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
        calc ‖𝓕 g η‖ * ‖fourierMeasure μ (ξ - η)‖
            ≤ ‖𝓕 g η‖ * μ.real Set.univ :=
              mul_le_mul_of_nonneg_left (norm_fourierMeasure_le μ (ξ - η)) (norm_nonneg _)
          _ = μ.real Set.univ * ‖𝓕 g η‖ := mul_comm _ _
          _ ≤ μ.real Set.univ * (C₁ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) *
                (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hFg_bound measureReal_nonneg
          _ = μ.real Set.univ * C₁ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) *
                (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) := by ring
      linarith
  have hint_lhs : Integrable (fun η ↦ 𝓕 g η * fourierMeasure μ (ξ - η)) volume := by
    have hcont : Continuous (fun η ↦ 𝓕 g η * fourierMeasure μ (ξ - η)) :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg_int).mul
        ((continuous_fourierMeasure μ).comp (continuous_const.sub continuous_id))
    refine (hFg_int.norm.const_mul (μ.real Set.univ)).mono' hcont.aestronglyMeasurable
      (ae_of_all volume fun η ↦ ?_)
    rw [norm_mul, mul_comm (μ.real Set.univ)]
    exact mul_le_mul_of_nonneg_left (norm_fourierMeasure_le μ (ξ - η)) (norm_nonneg _)
  have hint_rhs : Integrable (fun η ↦
      C₀ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) * ‖𝓕 g η‖ +
        μ.real Set.univ * C₁ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) *
          (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))) volume :=
    (hFg_int.norm.const_mul _).add (hint_tail.const_mul _)
  calc ‖∫ η, 𝓕 g η * fourierMeasure μ (ξ - η) ∂volume‖
      ≤ ∫ η, ‖𝓕 g η * fourierMeasure μ (ξ - η)‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ η, (C₀ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) * ‖𝓕 g η‖ +
          μ.real Set.univ * C₁ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) *
            (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))) ∂volume :=
        integral_mono hint_lhs.norm hint_rhs hbound_pt
    _ = C₀ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) * I_F +
          μ.real Set.univ * C₁ * (2 : ℝ) ^ (β / 2) * ‖ξ‖ ^ (-β / 2) * I_w := by
        rw [integral_add (hFg_int.norm.const_mul _) (hint_tail.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = (C₀ * (2 : ℝ) ^ (β / 2) * I_F + μ.real Set.univ * C₁ * (2 : ℝ) ^ (β / 2) * I_w) *
          ‖ξ‖ ^ (-β / 2) := by ring

end SmoothCutoff

/-! ### Topological-support and measure-theoretic Fourier dimensions -/

section FourierDim

variable {d : ℕ}

/-- The topological-support Fourier dimension of a subset `E` of `EuclideanSpace ℝ (Fin d)`:
the supremum of `β ∈ [0, d]` admitted by a Borel probability measure `μ` with `μ.support ⊆ E`
and `HasFourierDecay μ β`. -/
@[expose] def fourierDim (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧ β ≤ (d : ℝ) ∧
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ ∧ μ.support ⊆ E ∧ HasFourierDecay μ β}

/-- The measure-theoretic (concentrated-support) Fourier dimension of a subset `E` of
`EuclideanSpace ℝ (Fin d)`: the supremum of `β ∈ [0, d]` admitted by a Borel probability measure
`μ` with `μ Eᶜ = 0` and `HasFourierDecay μ β`. -/
@[expose] def measFourierDim (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧ β ≤ (d : ℝ) ∧
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ HasFourierDecay μ β}

lemma fourierDim_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    fourierDim E =
      sSup {β : ℝ | 0 ≤ β ∧ β ≤ (d : ℝ) ∧
        ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
          IsProbabilityMeasure μ ∧ μ.support ⊆ E ∧ HasFourierDecay μ β} :=
  rfl

lemma measFourierDim_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    measFourierDim E =
      sSup {β : ℝ | 0 ≤ β ∧ β ≤ (d : ℝ) ∧
        ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
          IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ HasFourierDecay μ β} :=
  rfl

private lemma fourierDim_bddAbove (E : Set (EuclideanSpace ℝ (Fin d))) :
    BddAbove {β : ℝ | 0 ≤ β ∧ β ≤ (d : ℝ) ∧
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
        IsProbabilityMeasure μ ∧ μ.support ⊆ E ∧ HasFourierDecay μ β} :=
  ⟨(d : ℝ), fun _ h ↦ h.2.1⟩

private lemma measFourierDim_bddAbove (E : Set (EuclideanSpace ℝ (Fin d))) :
    BddAbove {β : ℝ | 0 ≤ β ∧ β ≤ (d : ℝ) ∧
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
        IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ HasFourierDecay μ β} :=
  ⟨(d : ℝ), fun _ h ↦ h.2.1⟩

lemma fourierDim_nonneg (E : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ fourierDim E :=
  Real.sSup_nonneg fun _ h ↦ h.1

lemma measFourierDim_nonneg (E : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ measFourierDim E :=
  Real.sSup_nonneg fun _ h ↦ h.1

lemma fourierDim_le_dim (E : Set (EuclideanSpace ℝ (Fin d))) : fourierDim E ≤ (d : ℝ) :=
  Real.sSup_le (fun _ h ↦ h.2.1) (Nat.cast_nonneg d)

lemma measFourierDim_le_dim (E : Set (EuclideanSpace ℝ (Fin d))) : measFourierDim E ≤ (d : ℝ) :=
  Real.sSup_le (fun _ h ↦ h.2.1) (Nat.cast_nonneg d)

@[simp] lemma fourierDim_empty : fourierDim (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hempty : {β : ℝ | 0 ≤ β ∧ β ≤ (d : ℝ) ∧
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
        IsProbabilityMeasure μ ∧ μ.support ⊆ ∅ ∧ HasFourierDecay μ β} = ∅ := by
    ext β; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, μ, hμ, hsupp, _⟩
    have h0 : μ = 0 := Measure.support_eq_empty_iff.mp (Set.subset_empty_iff.mp hsupp)
    have h1 : μ Set.univ = 1 := hμ.measure_univ
    simp [h0] at h1
  rw [fourierDim_def, hempty, Real.sSup_empty]

@[simp] lemma measFourierDim_empty :
    measFourierDim (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hempty : {β : ℝ | 0 ≤ β ∧ β ≤ (d : ℝ) ∧
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
        IsProbabilityMeasure μ ∧ μ ∅ᶜ = 0 ∧ HasFourierDecay μ β} = ∅ := by
    ext β; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, μ, hμ, hcompl, _⟩
    rw [Set.compl_empty, hμ.measure_univ] at hcompl
    exact one_ne_zero hcompl
  rw [measFourierDim_def, hempty, Real.sSup_empty]

/-- Lower bound for `fourierDim E` from a witnessing probability measure. -/
lemma le_fourierDim_of_exists_measure {E : Set (EuclideanSpace ℝ (Fin d))} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβd : β ≤ (d : ℝ))
    (h : ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ ∧ μ.support ⊆ E ∧ HasFourierDecay μ β) :
    β ≤ fourierDim E :=
  le_csSup (fourierDim_bddAbove E) ⟨hβ0, hβd, h⟩

/-- Lower bound for `measFourierDim E` from a witnessing probability measure. -/
lemma le_measFourierDim_of_exists_measure {E : Set (EuclideanSpace ℝ (Fin d))} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβd : β ≤ (d : ℝ))
    (h : ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ HasFourierDecay μ β) :
    β ≤ measFourierDim E :=
  le_csSup (measFourierDim_bddAbove E) ⟨hβ0, hβd, h⟩

/-- Elimination lemma for `fourierDim`: any nonnegative `β < fourierDim E` is witnessed by a
Borel probability measure with `μ.support ⊆ E` and `HasFourierDecay μ β`. -/
lemma exists_measure_of_lt_fourierDim {E : Set (EuclideanSpace ℝ (Fin d))} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < fourierDim E) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ ∧ μ.support ⊆ E ∧ HasFourierDecay μ β := by
  have hne : {α : ℝ | 0 ≤ α ∧ α ≤ (d : ℝ) ∧
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
        IsProbabilityMeasure μ ∧ μ.support ⊆ E ∧ HasFourierDecay μ α}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : fourierDim E = 0 := by rw [fourierDim_def, h, Real.sSup_empty]
    linarith
  obtain ⟨β', ⟨_, _, μ, hμ, hsupp, hdec⟩, hlt⟩ :=
    exists_lt_of_lt_csSup hne (by simpa only [fourierDim_def] using hβ)
  exact ⟨μ, hμ, hsupp, hdec.mono hβ0 hlt.le⟩

/-- Elimination lemma for `measFourierDim`: any nonnegative `β < measFourierDim E` is witnessed by
a Borel probability measure with `μ Eᶜ = 0` and `HasFourierDecay μ β`. -/
lemma exists_measure_of_lt_measFourierDim {E : Set (EuclideanSpace ℝ (Fin d))} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < measFourierDim E) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ HasFourierDecay μ β := by
  have hne : {α : ℝ | 0 ≤ α ∧ α ≤ (d : ℝ) ∧
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
        IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ HasFourierDecay μ α}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : measFourierDim E = 0 := by rw [measFourierDim_def, h, Real.sSup_empty]
    linarith
  obtain ⟨β', ⟨_, _, μ, hμ, hcompl, hdec⟩, hlt⟩ :=
    exists_lt_of_lt_csSup hne (by simpa only [measFourierDim_def] using hβ)
  exact ⟨μ, hμ, hcompl, hdec.mono hβ0 hlt.le⟩

/-- Upper bound for `fourierDim E` by bounding all admissible exponents `β`. -/
lemma fourierDim_le_of_forall {E : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ β : ℝ, 0 ≤ β → β ≤ (d : ℝ) →
      (∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure μ ∧ μ.support ⊆ E ∧ HasFourierDecay μ β) → β ≤ s) :
    fourierDim E ≤ s :=
  Real.sSup_le (fun β ⟨hβ0, hβd, hμ⟩ ↦ h β hβ0 hβd hμ) hs

/-- Upper bound for `measFourierDim E` by bounding all admissible exponents `β`. -/
lemma measFourierDim_le_of_forall {E : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ β : ℝ, 0 ≤ β → β ≤ (d : ℝ) →
      (∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ HasFourierDecay μ β) → β ≤ s) :
    measFourierDim E ≤ s :=
  Real.sSup_le (fun β ⟨hβ0, hβd, hμ⟩ ↦ h β hβ0 hβd hμ) hs

/-- Lower bound for `fourierDim E` by showing every strictly smaller `β` satisfies
`β ≤ fourierDim E`. -/
lemma le_fourierDim_of_forall_lt {E : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (h : ∀ β : ℝ, β < s → β ≤ fourierDim E) : s ≤ fourierDim E :=
  le_of_forall_lt fun β hβ ↦
    lt_of_lt_of_le (by linarith : β < (β + s) / 2) (h _ (by linarith))

/-- Lower bound for `measFourierDim E` by showing every strictly smaller `β` satisfies
`β ≤ measFourierDim E`. -/
lemma le_measFourierDim_of_forall_lt {E : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (h : ∀ β : ℝ, β < s → β ≤ measFourierDim E) : s ≤ measFourierDim E :=
  le_of_forall_lt fun β hβ ↦
    lt_of_lt_of_le (by linarith : β < (β + s) / 2) (h _ (by linarith))

/-- The topological-support Fourier dimension never exceeds the measure-theoretic Fourier
dimension. -/
theorem fourierDim_le_measFourierDim (E : Set (EuclideanSpace ℝ (Fin d))) :
    fourierDim E ≤ measFourierDim E := by
  refine fourierDim_le_of_forall (measFourierDim_nonneg E) fun β hβ0 hβd ⟨μ, hμ, hsupp, hdec⟩ ↦ ?_
  refine le_measFourierDim_of_exists_measure hβ0 hβd ⟨μ, hμ, ?_, hdec⟩
  exact measure_mono_null (Set.compl_subset_compl.mpr hsupp) Measure.measure_compl_support

/-- On any closed subset `E`, the topological-support and measure-theoretic Fourier dimensions
coincide. -/
theorem fourierDim_eq_measFourierDim_of_isClosed {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsClosed E) : fourierDim E = measFourierDim E := by
  refine le_antisymm (fourierDim_le_measFourierDim E) ?_
  refine measFourierDim_le_of_forall (fourierDim_nonneg E) fun β hβ0 hβd ⟨μ, hμ, hcompl, hdec⟩ ↦ ?_
  refine le_fourierDim_of_exists_measure hβ0 hβd ⟨μ, hμ, ?_, hdec⟩
  exact Measure.support_subset_of_isClosed hE (mem_ae_iff.mpr hcompl)

/-- `fourierDim` is monotone with respect to set inclusion. -/
lemma fourierDim_mono {E F : Set (EuclideanSpace ℝ (Fin d))} (h : E ⊆ F) :
    fourierDim E ≤ fourierDim F :=
  fourierDim_le_of_forall (fourierDim_nonneg F) fun _ hβ0 hβd ⟨μ, hμ, hsupp, hdec⟩ ↦
    le_fourierDim_of_exists_measure hβ0 hβd ⟨μ, hμ, hsupp.trans h, hdec⟩

/-- `measFourierDim` is monotone with respect to set inclusion. -/
lemma measFourierDim_mono {E F : Set (EuclideanSpace ℝ (Fin d))} (h : E ⊆ F) :
    measFourierDim E ≤ measFourierDim F :=
  measFourierDim_le_of_forall (measFourierDim_nonneg F) fun _ hβ0 hβd ⟨μ, hμ, hcompl, hdec⟩ ↦
    le_measFourierDim_of_exists_measure hβ0 hβd
      ⟨μ, hμ, measure_mono_null (Set.compl_subset_compl.mpr h) hcompl, hdec⟩

/-! ### Translation invariance -/

private lemma support_map_add_const_subset (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    (μ.map (· + a)).support ⊆ (· + a) '' μ.support := by
  intro y hy
  refine ⟨y - a, ?_, sub_add_cancel y a⟩
  rw [Measure.mem_support_iff_forall] at hy ⊢
  intro U hU
  have hV : (· + a) '' U ∈ 𝓝 y := by
    have hpre : (· + (-a)) ⁻¹' U = (· + a) '' U := by
      ext z; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hz ↦ ⟨z + (-a), hz, by abel⟩, fun ⟨w, hw, hwz⟩ ↦ by
        rw [← hwz]; simpa using hw⟩
    rw [← hpre]
    exact (continuous_add_const (-a)).continuousAt.preimage_mem_nhds
      (by simpa [sub_eq_add_neg] using hU)
  obtain ⟨V, hVsub, hVopen, hyV⟩ := mem_nhds_iff.mp hV
  have hpos : 0 < (μ.map (· + a)) V := hy V (hVopen.mem_nhds hyV)
  rw [Measure.map_apply (measurable_add_const a) hVopen.measurableSet] at hpos
  have hsub : (· + a) ⁻¹' V ⊆ U := fun z hz ↦ by
    obtain ⟨u, hu, heq⟩ := hVsub hz
    rwa [← add_right_cancel heq]
  exact hpos.trans_le (measure_mono hsub)

private lemma fourierDim_le_fourierDim_image_add_const (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    fourierDim E ≤ fourierDim ((· + a) '' E) := by
  refine fourierDim_le_of_forall (fourierDim_nonneg _) fun β hβ0 hβd ⟨μ, hμ, hsupp, hdec⟩ ↦ ?_
  have hprob : IsProbabilityMeasure (μ.map (· + a)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const a).aemeasurable).mpr hμ
  refine le_fourierDim_of_exists_measure hβ0 hβd ⟨μ.map (· + a), hprob, ?_, hdec.map_add_const a⟩
  exact (support_map_add_const_subset μ a).trans (Set.image_mono hsupp)

/-- `fourierDim` is invariant under right translation. -/
theorem fourierDim_image_add_const (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    fourierDim ((· + a) '' E) = fourierDim E := by
  refine le_antisymm ?_ (fourierDim_le_fourierDim_image_add_const E a)
  have hback : (· + (-a)) '' ((· + a) '' E) = E := by
    ext x; simp
  simpa only [hback] using fourierDim_le_fourierDim_image_add_const ((· + a) '' E) (-a)

/-- `fourierDim` is invariant under subtraction of a constant vector. -/
lemma fourierDim_image_sub_const (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    fourierDim ((· - a) '' E) = fourierDim E := by
  simpa [sub_eq_add_neg] using fourierDim_image_add_const E (-a)

/-- `fourierDim` is invariant under preimage by translation. -/
lemma fourierDim_preimage_add_const (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    fourierDim ((· + a) ⁻¹' E) = fourierDim E := by
  have heq : (· + a) ⁻¹' E = (· + (-a)) '' E := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x + a, hx, by abel⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy⟩
  rw [heq, fourierDim_image_add_const]

private lemma measFourierDim_le_measFourierDim_image_add_const (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    measFourierDim E ≤ measFourierDim ((· + a) '' E) := by
  refine measFourierDim_le_of_forall (measFourierDim_nonneg _)
    fun β hβ0 hβd ⟨μ, hμ, hcompl, hdec⟩ ↦ ?_
  have hprob : IsProbabilityMeasure (μ.map (· + a)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const a).aemeasurable).mpr hμ
  refine le_measFourierDim_of_exists_measure hβ0 hβd
    ⟨μ.map (· + a), hprob, ?_, hdec.map_add_const a⟩
  have hpre : (· + a) ⁻¹' ((· + a) '' E)ᶜ = Eᶜ := by
    ext x; simp
  have hmap : μ.map (· + a) ((· + a) '' E)ᶜ = μ ((· + a) ⁻¹' ((· + a) '' E)ᶜ) := by
    simpa [MeasurableEquiv.coe_addRight] using
      (MeasurableEquiv.addRight a).map_apply (μ := μ) ((· + a) '' E)ᶜ
  rw [hmap, hpre]
  exact hcompl

/-- `measFourierDim` is invariant under right translation. -/
theorem measFourierDim_image_add_const (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    measFourierDim ((· + a) '' E) = measFourierDim E := by
  refine le_antisymm ?_ (measFourierDim_le_measFourierDim_image_add_const E a)
  have hback : (· + (-a)) '' ((· + a) '' E) = E := by
    ext x; simp
  simpa only [hback] using measFourierDim_le_measFourierDim_image_add_const ((· + a) '' E) (-a)

/-- `measFourierDim` is invariant under subtraction of a constant vector. -/
lemma measFourierDim_image_sub_const (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    measFourierDim ((· - a) '' E) = measFourierDim E := by
  simpa [sub_eq_add_neg] using measFourierDim_image_add_const E (-a)

/-- `measFourierDim` is invariant under preimage by translation. -/
lemma measFourierDim_preimage_add_const (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    measFourierDim ((· + a) ⁻¹' E) = measFourierDim E := by
  have heq : (· + a) ⁻¹' E = (· + (-a)) '' E := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x + a, hx, by abel⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy⟩
  rw [heq, measFourierDim_image_add_const]

/-! ### Full-measure sets, nonempty interior, and concrete witnesses -/

private lemma fourierMeasure_withDensity_volume_eq_fourier
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) ξ =
      𝓕 (fun x ↦ (f x : ℂ)) ξ := by
  have hmeas_f : Measurable (fun x ↦ ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf.continuous.measurable
  rw [fourierMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas_f
      (ae_of_all volume fun _ ↦ ENNReal.ofReal_lt_top),
    Real.fourier_eq']
  congr 1; ext x
  rw [ENNReal.toReal_ofReal (hf_nonneg x), Complex.real_smul, smul_eq_mul, mul_comm, expChar_def]
  congr 2
  rw [real_inner_comm]
  push_cast; ring

private lemma exists_bump_probability_measure (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ ∧ μ ≪ volume ∧ μ.support ⊆ Metric.closedBall x₀ r ∧
        HasFourierDecay μ (d : ℝ) := by
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := b.normed volume
  have hf_smooth : ContDiff ℝ ∞ f := b.contDiff_normed
  have hf_supp : HasCompactSupport f := b.hasCompactSupport_normed
  have hf_nonneg : ∀ x, 0 ≤ f x := b.nonneg_normed
  have hf_int : ∫ x, f x ∂volume = 1 := b.integral_normed
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (ae_of_all volume hf_nonneg),
      hf_int, ENNReal.ofReal_one]
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hμ_supp : μ.support ⊆ Metric.closedBall x₀ r := by
    refine (support_withDensity_ofReal_subset volume f).trans ?_
    rw [b.tsupport_normed_eq]
    exact Set.inter_subset_right
  have hμ_decay : HasFourierDecay μ (d : ℝ) := by
    set g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (f x : ℂ)
    have hg_smooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf_smooth
    have hg_supp : HasCompactSupport g := hf_supp.comp_left Complex.ofReal_zero
    obtain ⟨C, _, hC⟩ := TauCeti.exists_norm_pow_mul_norm_fourier_le hg_smooth hg_supp d
    refine HasFourierDecay.of_eventually (R := 1) (Nat.cast_nonneg d) (C := C) fun ξ hξ1 ↦ ?_
    have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ1
    rw [fourierMeasure_withDensity_volume_eq_fourier hf_smooth hf_nonneg ξ]
    have hpow_ge : ‖ξ‖ ^ ((d : ℝ) / 2) ≤ ‖ξ‖ ^ (d : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hC' : ‖ξ‖ ^ (d : ℝ) * ‖𝓕 g ξ‖ ≤ C := by
      simpa only [Real.rpow_natCast] using hC ξ
    have hle1 : ‖ξ‖ ^ ((d : ℝ) / 2) * ‖𝓕 g ξ‖ ≤ C :=
      (mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)).trans hC'
    calc ‖𝓕 g ξ‖ = (‖ξ‖ ^ ((d : ℝ) / 2) * ‖𝓕 g ξ‖) * ‖ξ‖ ^ (-(d : ℝ) / 2) := by
          rw [mul_comm (‖ξ‖ ^ _), mul_assoc, ← Real.rpow_add hξ_pos,
            show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
      _ ≤ C * ‖ξ‖ ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hξ_pos.le _)
  exact ⟨μ, hμ_prob, hμ_ac, hμ_supp, hμ_decay⟩

/-- Any subset of `EuclideanSpace ℝ (Fin d)` whose complement has Lebesgue measure zero has
measure-theoretic Fourier dimension equal to `d`. -/
theorem measFourierDim_eq_dim_of_volume_compl_eq_zero {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : volume Eᶜ = 0) : measFourierDim E = (d : ℝ) := by
  refine le_antisymm (measFourierDim_le_dim E) ?_
  obtain ⟨μ, hμ, hμ_ac, _, hdec⟩ := exists_bump_probability_measure (0 : EuclideanSpace ℝ (Fin d))
    zero_lt_one
  exact le_measFourierDim_of_exists_measure (Nat.cast_nonneg d) le_rfl
    ⟨μ, hμ, hμ_ac hE, hdec⟩

/-- Any subset of `EuclideanSpace ℝ (Fin d)` with nonempty interior has topological-support Fourier
dimension equal to `d`. -/
theorem fourierDim_eq_dim_of_nonempty_interior {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : (interior E).Nonempty) : fourierDim E = (d : ℝ) := by
  refine le_antisymm (fourierDim_le_dim E) ?_
  obtain ⟨x₀, hx₀⟩ := hE
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  obtain ⟨μ, hμ, _, hsupp, hdec⟩ := exists_bump_probability_measure x₀ (half_pos hr)
  refine le_fourierDim_of_exists_measure (Nat.cast_nonneg d) le_rfl ⟨μ, hμ, ?_, hdec⟩
  exact hsupp.trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans
    (hball.trans interior_subset))

/-- Every singleton has measure-theoretic Fourier dimension `0`. -/
theorem measFourierDim_singleton_eq_zero (x : EuclideanSpace ℝ (Fin d)) :
    measFourierDim ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact le_antisymm (by simpa using measFourierDim_le_dim ({x} : Set (EuclideanSpace ℝ (Fin 0))))
      (measFourierDim_nonneg _)
  refine le_antisymm ?_ (measFourierDim_nonneg _)
  refine measFourierDim_le_of_forall le_rfl fun β _ _ ⟨μ, hμ, hcompl, C, hC⟩ ↦ ?_
  by_contra hgt
  push Not at hgt
  have hμ_dirac : μ = Measure.dirac x := by
    ext s hs
    by_cases hx : x ∈ s
    · have hsub : sᶜ ⊆ ({x} : Set (EuclideanSpace ℝ (Fin d)))ᶜ :=
        Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)
      have hsc : μ sᶜ = 0 := measure_mono_null hsub hcompl
      have hsum := measure_add_measure_compl (μ := μ) hs
      rw [hsc, add_zero, hμ.measure_univ] at hsum
      rw [hsum, Measure.dirac_apply' _ hs, Set.indicator_of_mem hx, Pi.one_apply]
    · have hsub : s ⊆ ({x} : Set (EuclideanSpace ℝ (Fin d)))ᶜ := fun y hy hyx ↦
        hx (by rwa [← Set.mem_singleton_iff.mp hyx])
      rw [measure_mono_null hsub hcompl, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx]
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_ne : e ≠ 0 := by
    intro h0; rw [h0, norm_zero] at he_norm; exact zero_ne_one he_norm
  have hbound : ∀ t : ℝ, 0 < t → (1 : ℝ) ≤ C * t ^ (-β / 2) := fun t ht ↦ by
    have hte_ne : t • e ≠ 0 := smul_ne_zero ht.ne' he_ne
    have h1 := hC (t • e) hte_ne
    rw [hμ_dirac, fourierMeasure_dirac, norm_expChar, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, he_norm, mul_one] at h1
    exact h1
  have hCpos : 0 < C := by
    have h1 := hbound 1 zero_lt_one
    rw [Real.one_rpow, mul_one] at h1
    linarith
  have ht_pos : 0 < (2 * C) ^ (2 / β) := Real.rpow_pos_of_pos (by linarith) _
  have hcontra := hbound ((2 * C) ^ (2 / β)) ht_pos
  rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * C),
    show 2 / β * (-β / 2) = (-1 : ℝ) by field_simp, Real.rpow_neg_one,
    mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul] at hcontra
  norm_num at hcontra

/-- Every singleton has topological-support Fourier dimension `0`. -/
theorem fourierDim_singleton_eq_zero (x : EuclideanSpace ℝ (Fin d)) :
    fourierDim ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  le_antisymm ((fourierDim_le_measFourierDim {x}).trans_eq (measFourierDim_singleton_eq_zero x))
    (fourierDim_nonneg _)

/-- The whole space `EuclideanSpace ℝ (Fin d)` has topological-support Fourier dimension `d`. -/
@[simp] theorem fourierDim_univ_eq_dim :
    fourierDim (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = (d : ℝ) :=
  fourierDim_eq_dim_of_nonempty_interior (by simp)

/-- The whole space `EuclideanSpace ℝ (Fin d)` has measure-theoretic Fourier dimension `d`. -/
@[simp] theorem measFourierDim_univ_eq_dim :
    measFourierDim (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = (d : ℝ) :=
  measFourierDim_eq_dim_of_volume_compl_eq_zero (by simp)

end FourierDim

end PaperLib.MeasureTheory.FourierDimension
