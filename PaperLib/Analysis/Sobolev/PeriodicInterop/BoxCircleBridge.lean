module

public import PaperLib.Analysis.Sobolev.PeriodicInterop.TorusSobolevEquiv
public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import PaperLib.Analysis.BourgainSpace.PeriodicSobolev
public import TauCeti.Analysis.Sobolev.Circle.Basic

/-!
# Periodic Box, Torus, Circle, and Scaled Bourgain Sobolev Bridges

This module establishes cross-stack isometric and continuous linear equivalences connecting four
canonical periodic Sobolev Hilbert spaces under standard Lean axioms:

* `PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) s` (isotropic $d$-dimensional periodic box
  Sobolev space of real order $s$),
* `UnitAddTorus.TorusSobolev d L m` and `UnitAddTorus.PeriodicSobolev d L m` (complex and real
  $d$-dimensional torus Sobolev spaces of integer order $m$),
* `TauCeti.CircleSobolev s ℂ` (one-dimensional circle Sobolev space with linear-modulus weight
  $(1 + |n|)^s$), and
* `MeasureTheory.PeriodicSobolev L s` (one-dimensional scaled periodic Sobolev space on
  $\mathbb{R} / (2\pi L \mathbb{Z})$ from the Bourgain stack).

## Main declarations

* Isotropic box–torus isometry and period rescaling:
  `UnitAddTorus.PeriodicInterop.periodicBox_freqSq_const`,
  `UnitAddTorus.PeriodicInterop.periodicBox_boxVol_const`,
  `UnitAddTorus.PeriodicInterop.periodicBoxToTorusIsometry`,
  `UnitAddTorus.PeriodicInterop.periodicBoxScaleEquiv`,
  `UnitAddTorus.PeriodicInterop.periodicBoxToTorusRescalingEquiv`,
  `UnitAddTorus.PeriodicInterop.periodicBoxRescalingEquiv`,
  `UnitAddTorus.PeriodicInterop.periodicBoxSamePeriodPeriodicEquiv`.
* Dimension-1 circle Sobolev bridge:
  `UnitAddTorus.PeriodicInterop.circleWeight_sq_comparison`,
  `UnitAddTorus.PeriodicInterop.dimOneBoxCircleSobolevEquiv`,
  `UnitAddTorus.PeriodicInterop.dimOneCircleSobolevEquiv`,
  `UnitAddTorus.PeriodicInterop.dimOnePeriodicCircleSobolevEquiv`.
* Dimension-1 Bourgain periodic Sobolev bridge and compatibility triangle:
  `UnitAddTorus.PeriodicInterop.bourgainPeriodicSobolevCongr`,
  `UnitAddTorus.PeriodicInterop.bourgainPeriodicSobolevBoxIsometry`,
  `UnitAddTorus.PeriodicInterop.bourgainPeriodicSobolevBridge`,
  `UnitAddTorus.PeriodicInterop.bourgainPeriodicSobolevSameParamEquiv`,
  `UnitAddTorus.PeriodicInterop.dimOneCircleSobolevEquiv_compat_bourgain`,
  `UnitAddTorus.PeriodicInterop.exists_nontrivial_boxCircleBridge_witness`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace UnitAddTorus.PeriodicInterop

/-! ### 1. Isotropic `PeriodicBoxSobolev` ↔ `TorusSobolev` Isometry and Period Rescaling -/

section BoxTorusIsometryAndRescaling

/-- On an isotropic box with constant positive side length `L`, `PeriodicBox.freqSq` agrees
identically with `UnitAddTorus.periodicFreqSq`. -/
theorem periodicBox_freqSq_const {d : ℕ} {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    PeriodicBox.freqSq (fun _ : Fin d ↦ L) k = periodicFreqSq L k := by
  rw [PeriodicBox.freqSq_def, periodicFreqSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PeriodicBox.freq_of_pos hL k]

/-- On an isotropic box with constant positive side length `L`, `PeriodicBox.boxVol` equals
`L ^ d`. -/
theorem periodicBox_boxVol_const (d : ℕ) {L : ℝ} (hL : 0 < L) :
    PeriodicBox.boxVol (fun _ : Fin d ↦ L) = L ^ d := by
  rw [PeriodicBox.boxVol_eq_prod fun _ ↦ hL, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem periodicBox_normWeight_eq_modeScale {d : ℕ} {L : ℝ} (hL : 0 < L) (m : ℕ)
    (k : Fin d → ℤ) :
    PeriodicBox.normWeight (fun _ : Fin d ↦ L) (m : ℝ) k = PeriodicSobolev.modeScale d L m k := by
  have hsq : PeriodicBox.normWeight (fun _ : Fin d ↦ L) (m : ℝ) k ^ 2 =
      PeriodicSobolev.modeScale d L m k ^ 2 := by
    rw [PeriodicBox.normWeight_sq, periodicBox_boxVol_const d hL, periodicBox_freqSq_const hL k,
      Real.rpow_natCast, PeriodicSobolev.modeScale_sq hL.le m k]
  have h1 := PeriodicBox.normWeight_nonneg (fun _ : Fin d ↦ L) (m : ℝ) k
  have h2 := PeriodicSobolev.modeScale_nonneg d L m k
  nlinarith

/-- Exact `ℂ`-linear isometric equivalence between the isotropic periodic box Sobolev space
`PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) m` and the complex torus Sobolev space
`TorusSobolev d L m`, preserving every multivariate Fourier coefficient identically. -/
def periodicBoxToTorusIsometry (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ) ≃ₗᵢ[ℂ] TorusSobolev d L m :=
  (PeriodicBox.toℓ2ₗᵢ (L := fun _ : Fin d ↦ L) (s := (m : ℝ))).trans
    (torusSobolevToWeightedL2 d L m).symm

/-- Definitional unfolding of `periodicBoxToTorusIsometry`. -/
theorem periodicBoxToTorusIsometry_def (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    periodicBoxToTorusIsometry d L m =
      (PeriodicBox.toℓ2ₗᵢ (L := fun _ : Fin d ↦ L) (s := (m : ℝ))).trans
        (torusSobolevToWeightedL2 d L m).symm := by rfl

/-- `periodicBoxToTorusIsometry` preserves every multivariate Fourier coefficient identically. -/
@[simp]
theorem mFourierCoeff_periodicBoxToTorusIsometry {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ)) (k : Fin d → ℤ) :
    mFourierCoeff (periodicBoxToTorusIsometry d L m u).val k = u.coeff k := by
  rw [periodicBoxToTorusIsometry_def, LinearIsometryEquiv.trans_apply,
    mFourierCoeff_torusSobolevToWeightedL2_symm, PeriodicBox.toℓ2ₗᵢ_apply,
    PeriodicBox.toℓ2_apply, periodicBox_normWeight_eq_modeScale hL.out m k]
  have hne : (PeriodicSobolev.modeScale d L m k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (PeriodicSobolev.modeScale_pos hL.out m k).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- The inverse of `periodicBoxToTorusIsometry` recovers the multivariate Fourier coefficients of a
torus Sobolev function identically. -/
@[simp]
theorem coeff_periodicBoxToTorusIsometry_symm {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (w : TorusSobolev d L m) (k : Fin d → ℤ) :
    ((periodicBoxToTorusIsometry d L m).symm w).coeff k = mFourierCoeff w.val k := by
  change (PeriodicBox.toℓ2ₗᵢ.symm (torusSobolevToWeightedL2 d L m w)).coeff k = _
  rw [PeriodicBox.toℓ2ₗᵢ_symm_apply, PeriodicBox.ofℓ2_coeff, torusSobolevToWeightedL2_apply,
    periodicBox_normWeight_eq_modeScale hL.out m k]
  have hne : (PeriodicSobolev.modeScale d L m k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (PeriodicSobolev.modeScale_pos hL.out m k).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Norm preservation of `periodicBoxToTorusIsometry`. -/
theorem norm_periodicBoxToTorusIsometry {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ)) :
    ‖periodicBoxToTorusIsometry d L m u‖ = ‖u‖ :=
  (periodicBoxToTorusIsometry d L m).norm_map u

private theorem periodicBox_normWeight_rescaling_sq {d : ℕ} {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (s : ℝ) (k : Fin d → ℤ) :
    ((L₂ / L₁) ^ d * japaneseBracketRatioLo ((L₁ / L₂) ^ 2) s) *
        PeriodicBox.normWeight (fun _ : Fin d ↦ L₁) s k ^ 2 ≤
      PeriodicBox.normWeight (fun _ : Fin d ↦ L₂) s k ^ 2 ∧
    PeriodicBox.normWeight (fun _ : Fin d ↦ L₂) s k ^ 2 ≤
      ((L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s) *
        PeriodicBox.normWeight (fun _ : Fin d ↦ L₁) s k ^ 2 := by
  have hcomp := periodicFreqSq_rescaling_comparison (d := d) (s := s) hL₁ hL₂ k
  rw [PeriodicBox.normWeight_sq, PeriodicBox.normWeight_sq, periodicBox_boxVol_const d hL₁,
    periodicBox_boxVol_const d hL₂, periodicBox_freqSq_const hL₁ k,
    periodicBox_freqSq_const hL₂ k]
  have hL₂d : L₂ ^ d = (L₂ / L₁) ^ d * L₁ ^ d := by
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hL₁ d).ne']
  constructor
  · calc
      ((L₂ / L₁) ^ d * japaneseBracketRatioLo ((L₁ / L₂) ^ 2) s) *
          (L₁ ^ d * (1 + periodicFreqSq L₁ k) ^ s) =
        L₂ ^ d * (japaneseBracketRatioLo ((L₁ / L₂) ^ 2) s *
          (1 + periodicFreqSq L₁ k) ^ s) := by rw [hL₂d]; ring
      _ ≤ L₂ ^ d * (1 + periodicFreqSq L₂ k) ^ s :=
        mul_le_mul_of_nonneg_left hcomp.1 (pow_nonneg hL₂.le d)
  · calc
      L₂ ^ d * (1 + periodicFreqSq L₂ k) ^ s ≤
        L₂ ^ d * (japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s *
          (1 + periodicFreqSq L₁ k) ^ s) :=
        mul_le_mul_of_nonneg_left hcomp.2 (pow_nonneg hL₂.le d)
      _ = ((L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s) *
          (L₁ ^ d * (1 + periodicFreqSq L₁ k) ^ s) := by rw [hL₂d]; ring

private theorem periodicBox_normWeight_rescaling_upper {d : ℕ} {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (s : ℝ) (k : Fin d → ℤ) :
    PeriodicBox.normWeight (fun _ : Fin d ↦ L₂) s k ≤
      Real.sqrt ((L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s) *
        PeriodicBox.normWeight (fun _ : Fin d ↦ L₁) s k := by
  have hc_nn : 0 ≤ (L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s :=
    mul_nonneg (pow_nonneg (div_pos hL₂ hL₁).le d)
      (japaneseBracketRatioHi_pos (sq_pos_of_pos (div_pos hL₁ hL₂)) s).le
  have hsq := (periodicBox_normWeight_rescaling_sq hL₁ hL₂ s k).2
  have hsq' : PeriodicBox.normWeight (fun _ : Fin d ↦ L₂) s k ^ 2 ≤
      (Real.sqrt ((L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s) *
        PeriodicBox.normWeight (fun _ : Fin d ↦ L₁) s k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc_nn]
    exact hsq
  exact (pow_le_pow_iff_left₀ (PeriodicBox.normWeight_nonneg _ _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (PeriodicBox.normWeight_nonneg _ _ _)) two_ne_zero).1 hsq'

private def periodicBoxScaleCLM (d : ℕ) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L₁) s →L[ℂ]
      PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L₂) s := by
  set C : ℝ := Real.sqrt ((L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s)
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hC_sq : C ^ 2 = (L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s :=
    Real.sq_sqrt (mul_nonneg (pow_nonneg (div_pos hL₂ hL₁).le d)
      (japaneseBracketRatioHi_pos (sq_pos_of_pos (div_pos hL₁ hL₂)) s).le)
  let toL : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L₁) s →ₗ[ℂ]
      PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L₂) s :=
    { toFun := fun u ↦ ⟨u.coeff, (u.memℓp.const_smul C).mono' fun k ↦ by
        rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul,
          Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _),
          Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _),
          Real.norm_of_nonneg hC_nn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (periodicBox_normWeight_rescaling_upper hL₁ hL₂ s k) (norm_nonneg _)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine toL.mkContinuous C fun u ↦ ?_
  have hsq : ‖toL u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (PeriodicBox.hasSum_norm_sq (toL u))
      ((PeriodicBox.hasSum_norm_sq u).mul_left (C ^ 2))
    have hcoeff : (toL u).coeff k = u.coeff k := rfl
    rw [hcoeff, hC_sq, ← PeriodicBox.normWeight_sq, ← PeriodicBox.normWeight_sq]
    have hle := (periodicBox_normWeight_rescaling_sq hL₁ hL₂ s k).2
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u.coeff k‖)
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _)) two_ne_zero).1 hsq

/-- Coefficient-preserving continuous `ℂ`-linear equivalence rescaling isotropic periodic box
Sobolev spaces across arbitrary positive periods `L₁, L₂ > 0` and real regularity orders `s : ℝ`. -/
def periodicBoxScaleEquiv (d : ℕ) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L₁) s ≃L[ℂ]
      PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L₂) s :=
  ContinuousLinearEquiv.equivOfInverse
    (periodicBoxScaleCLM d hL₁ hL₂ s) (periodicBoxScaleCLM d hL₂ hL₁ s)
    (fun _ ↦ PeriodicBox.PeriodicBoxSobolev.ext rfl)
    (fun _ ↦ PeriodicBox.PeriodicBoxSobolev.ext rfl)

/-- `periodicBoxScaleEquiv` preserves every Fourier coefficient identically. -/
@[simp]
theorem coeff_periodicBoxScaleEquiv (d : ℕ) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L₁) s) (k : Fin d → ℤ) :
    (periodicBoxScaleEquiv d hL₁ hL₂ s u).coeff k = u.coeff k := by rfl

/-- The inverse of `periodicBoxScaleEquiv` preserves every Fourier coefficient identically. -/
@[simp]
theorem coeff_periodicBoxScaleEquiv_symm (d : ℕ) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (s : ℝ)
    (v : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L₂) s) (k : Fin d → ℤ) :
    ((periodicBoxScaleEquiv d hL₁ hL₂ s).symm v).coeff k = v.coeff k := by rfl

/-- Explicit two-sided norm comparison bounds for period rescaling on `PeriodicBoxSobolev`. -/
theorem norm_periodicBoxScaleEquiv_bounds (d : ℕ) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (s : ℝ) (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L₁) s) :
    Real.sqrt ((L₂ / L₁) ^ d * japaneseBracketRatioLo ((L₁ / L₂) ^ 2) s) * ‖u‖ ≤
      ‖periodicBoxScaleEquiv d hL₁ hL₂ s u‖ ∧
    ‖periodicBoxScaleEquiv d hL₁ hL₂ s u‖ ≤
      Real.sqrt ((L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s) * ‖u‖ := by
  have hcLo_nn : 0 ≤ (L₂ / L₁) ^ d * japaneseBracketRatioLo ((L₁ / L₂) ^ 2) s :=
    mul_nonneg (pow_nonneg (div_pos hL₂ hL₁).le d)
      (japaneseBracketRatioLo_pos (sq_pos_of_pos (div_pos hL₁ hL₂)) s).le
  have hcHi_nn : 0 ≤ (L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s :=
    mul_nonneg (pow_nonneg (div_pos hL₂ hL₁).le d)
      (japaneseBracketRatioHi_pos (sq_pos_of_pos (div_pos hL₁ hL₂)) s).le
  constructor
  · have hsq : (Real.sqrt ((L₂ / L₁) ^ d * japaneseBracketRatioLo ((L₁ / L₂) ^ 2) s) * ‖u‖) ^ 2 ≤
        ‖periodicBoxScaleEquiv d hL₁ hL₂ s u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hcLo_nn]
      refine hasSum_le (fun k ↦ ?_)
        ((PeriodicBox.hasSum_norm_sq u).mul_left
          ((L₂ / L₁) ^ d * japaneseBracketRatioLo ((L₁ / L₂) ^ 2) s))
        (PeriodicBox.hasSum_norm_sq (periodicBoxScaleEquiv d hL₁ hL₂ s u))
      rw [coeff_periodicBoxScaleEquiv, ← PeriodicBox.normWeight_sq, ← PeriodicBox.normWeight_sq]
      have hle := (periodicBox_normWeight_rescaling_sq hL₁ hL₂ s k).1
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u.coeff k‖)
      linarith
    exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).1 hsq
  · have hsq : ‖periodicBoxScaleEquiv d hL₁ hL₂ s u‖ ^ 2 ≤
        (Real.sqrt ((L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hcHi_nn]
      refine hasSum_le (fun k ↦ ?_)
        (PeriodicBox.hasSum_norm_sq (periodicBoxScaleEquiv d hL₁ hL₂ s u))
        ((PeriodicBox.hasSum_norm_sq u).mul_left
          ((L₂ / L₁) ^ d * japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s))
      rw [coeff_periodicBoxScaleEquiv, ← PeriodicBox.normWeight_sq, ← PeriodicBox.normWeight_sq]
      have hle := (periodicBox_normWeight_rescaling_sq hL₁ hL₂ s k).2
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u.coeff k‖)
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 hsq

/-- Exact $L^2$ ($s = 0$) norm scaling law under `periodicBoxScaleEquiv`. -/
theorem norm_periodicBoxScaleEquiv_zero (d : ℕ) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L₁) 0) :
    ‖periodicBoxScaleEquiv d hL₁ hL₂ 0 u‖ = Real.sqrt ((L₂ / L₁) ^ d) * ‖u‖ := by
  have hb := norm_periodicBoxScaleEquiv_bounds d hL₁ hL₂ 0 u
  have hlo : japaneseBracketRatioLo ((L₁ / L₂) ^ 2) 0 = 1 := by
    simp [japaneseBracketRatioLo_def]
  have hhi : japaneseBracketRatioHi ((L₁ / L₂) ^ 2) 0 = 1 := by
    simp [japaneseBracketRatioHi_def]
  rw [hlo, hhi, mul_one] at hb
  exact le_antisymm hb.2 hb.1

/-- Continuous `ℂ`-linear equivalence rescaling `PeriodicBoxSobolev (fun _ : Fin d ↦ L) m` to the
unit-period complex torus Sobolev space `TorusSobolev d 1 m`. -/
def periodicBoxToTorusRescalingEquiv (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ) ≃L[ℂ] TorusSobolev d 1 m :=
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  (periodicBoxScaleEquiv d hL.out zero_lt_one (m : ℝ)).trans
    (periodicBoxToTorusIsometry d 1 m).toContinuousLinearEquiv

/-- Fourier coefficients are preserved identically by `periodicBoxToTorusRescalingEquiv`. -/
@[simp]
theorem mFourierCoeff_periodicBoxToTorusRescalingEquiv {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ)) (k : Fin d → ℤ) :
    mFourierCoeff (periodicBoxToTorusRescalingEquiv d L m u).val k = u.coeff k := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change mFourierCoeff
    (periodicBoxToTorusIsometry d 1 m (periodicBoxScaleEquiv d ‹Fact (0 < L)›.out zero_lt_one
      (m : ℝ) u)).val k = u.coeff k
  rw [mFourierCoeff_periodicBoxToTorusIsometry, coeff_periodicBoxScaleEquiv]

/-- Inverse Fourier coefficients of `periodicBoxToTorusRescalingEquiv`. -/
@[simp]
theorem coeff_periodicBoxToTorusRescalingEquiv_symm {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (w : TorusSobolev d 1 m) (k : Fin d → ℤ) :
    ((periodicBoxToTorusRescalingEquiv d L m).symm w).coeff k = mFourierCoeff w.val k := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change ((periodicBoxScaleEquiv d ‹Fact (0 < L)›.out zero_lt_one (m : ℝ)).symm
    ((periodicBoxToTorusIsometry d 1 m).symm w)).coeff k = mFourierCoeff w.val k
  rw [coeff_periodicBoxScaleEquiv_symm, coeff_periodicBoxToTorusIsometry_symm]

private def cleRestrictScalarsReal {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F) : E ≃L[ℝ] F where
  toLinearEquiv := e.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := e.continuous
  continuous_invFun := e.symm.continuous

/-- Continuous `ℝ`-linear equivalence rescaling `PeriodicBoxSobolev (fun _ : Fin d ↦ L) m` to the
complexified unit-period real periodic Sobolev space
`WithLp 2 (PeriodicSobolev d 1 m × PeriodicSobolev d 1 m)`. -/
def periodicBoxRescalingEquiv (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ) ≃L[ℝ]
      WithLp 2 (PeriodicSobolev d 1 m × PeriodicSobolev d 1 m) :=
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  (cleRestrictScalarsReal (periodicBoxToTorusRescalingEquiv d L m)).trans
    (periodicSobolevContinuousLinearEquivTorus d 1 m).symm

/-- Explicit two-sided `L`-dependent norm bounds for `periodicBoxRescalingEquiv`. -/
theorem norm_periodicBoxRescalingEquiv_bounds (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ)) :
    Real.sqrt ((L ^ d)⁻¹ * japaneseBracketRatioLo (L ^ 2) (m : ℝ)) * ‖u‖ ≤
      ‖periodicBoxRescalingEquiv d L m u‖ ∧
    ‖periodicBoxRescalingEquiv d L m u‖ ≤
      Real.sqrt ((L ^ d)⁻¹ * japaneseBracketRatioHi (L ^ 2) (m : ℝ)) * ‖u‖ := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hnorm : ‖periodicBoxRescalingEquiv d L m u‖ =
      ‖periodicBoxScaleEquiv d hL.out zero_lt_one (m : ℝ) u‖ := by
    have h1 : ‖(periodicSobolevContinuousLinearEquivTorus d 1 m).symm
        (periodicBoxToTorusRescalingEquiv d L m u)‖ =
        ‖periodicBoxToTorusRescalingEquiv d L m u‖ := by
      have hsym := norm_periodicSobolevContinuousLinearEquivTorus
        ((periodicSobolevContinuousLinearEquivTorus d 1 m).symm
          (periodicBoxToTorusRescalingEquiv d L m u))
      rw [ContinuousLinearEquiv.apply_symm_apply] at hsym
      exact hsym.symm
    change ‖(periodicSobolevContinuousLinearEquivTorus d 1 m).symm
        (periodicBoxToTorusRescalingEquiv d L m u)‖ = _
    rw [h1]
    exact norm_periodicBoxToTorusIsometry
      (periodicBoxScaleEquiv d hL.out zero_lt_one (m : ℝ) u)
  rw [hnorm]
  have hb := norm_periodicBoxScaleEquiv_bounds d hL.out zero_lt_one (m : ℝ) u
  have hdiv1 : ((1 : ℝ) / L) ^ d = (L ^ d)⁻¹ := by rw [one_div, inv_pow]
  have hdiv2 : (L / (1 : ℝ)) ^ 2 = L ^ 2 := by simp
  simpa only [hdiv1, hdiv2] using hb

/-- Exact $L^{-d/2}$ norm scaling law for `periodicBoxRescalingEquiv` at order `m = 0`. -/
theorem norm_periodicBoxRescalingEquiv_zero (d : ℕ) (L : ℝ) [hL : Fact (0 < L)]
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (0 : ℕ)) :
    ‖periodicBoxRescalingEquiv d L 0 u‖ = Real.sqrt ((L ^ d)⁻¹) * ‖u‖ := by
  have hb := norm_periodicBoxRescalingEquiv_bounds d L 0 u
  have hlo : japaneseBracketRatioLo (L ^ 2) ((0 : ℕ) : ℝ) = 1 := by
    simp [japaneseBracketRatioLo_def]
  have hhi : japaneseBracketRatioHi (L ^ 2) ((0 : ℕ) : ℝ) = 1 := by
    simp [japaneseBracketRatioHi_def]
  rw [hlo, hhi, mul_one] at hb
  exact le_antisymm hb.2 hb.1

/-- Same-period `ℝ`-linear isometric equivalence between `PeriodicBoxSobolev (fun _ : Fin d ↦ L) m`
and the complexified real periodic Sobolev space
`WithLp 2 (PeriodicSobolev d L m × PeriodicSobolev d L m)`. -/
def periodicBoxSamePeriodPeriodicEquiv (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ) ≃ₗᵢ[ℝ]
      WithLp 2 (PeriodicSobolev d L m × PeriodicSobolev d L m) where
  toLinearEquiv :=
    ((periodicBoxToTorusIsometry d L m).toLinearEquiv.restrictScalars ℝ).trans
      (periodicSobolevProdIsometryEquivTorus d L m).symm.toLinearEquiv
  norm_map' u := by
    change ‖(periodicSobolevProdIsometryEquivTorus d L m).symm
      (periodicBoxToTorusIsometry d L m u)‖ = ‖u‖
    rw [(periodicSobolevProdIsometryEquivTorus d L m).symm.norm_map,
      (periodicBoxToTorusIsometry d L m).norm_map]

/-- Definitional action of `periodicBoxSamePeriodPeriodicEquiv`. -/
theorem periodicBoxSamePeriodPeriodicEquiv_apply {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ)) :
    periodicBoxSamePeriodPeriodicEquiv d L m u =
      (periodicSobolevProdIsometryEquivTorus d L m).symm (periodicBoxToTorusIsometry d L m u) := by
  rfl

end BoxTorusIsometryAndRescaling

/-! ### 2. Dimension-1 Bridge to `TauCeti.CircleSobolev` -/

section CircleSobolevBridge

/-- Exact two-sided comparison between the squared `TauCeti.CircleSobolev` weight
`(1 + |n|)^(2s)` and the Euclidean Japanese-bracket weight `(1 + n^2)^s` for all `s : ℝ` and
`n : ℤ`. -/
theorem circleWeight_sq_comparison (s : ℝ) (n : ℤ) :
    min (1 : ℝ) ((2 : ℝ) ^ s) * (1 + (n : ℝ) ^ 2) ^ s ≤
      TauCeti.CircleSobolev.weight (2 * s) n ∧
    TauCeti.CircleSobolev.weight (2 * s) n ≤
      max (1 : ℝ) ((2 : ℝ) ^ s) * (1 + (n : ℝ) ^ 2) ^ s := by
  have h1n_pos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  have h1a_nn : 0 ≤ 1 + |(n : ℝ)| := by positivity
  have hsq_eq : TauCeti.CircleSobolev.weight (2 * s) n = ((1 + |(n : ℝ)|) ^ 2) ^ s := by
    rw [TauCeti.CircleSobolev.weight_def, ← Real.rpow_natCast (1 + |(n : ℝ)|) 2,
      ← Real.rpow_mul h1a_nn]
    norm_num
  have hlo_lin : 1 + (n : ℝ) ^ 2 ≤ (1 + |(n : ℝ)|) ^ 2 := by
    nlinarith [abs_nonneg (n : ℝ), sq_abs (n : ℝ)]
  have hhi_lin : (1 + |(n : ℝ)|) ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (1 - |(n : ℝ)|), sq_abs (n : ℝ)]
  rw [hsq_eq]
  rcases le_total 0 s with hs | hs
  · have h1 : (1 + (n : ℝ) ^ 2) ^ s ≤ ((1 + |(n : ℝ)|) ^ 2) ^ s :=
      Real.rpow_le_rpow h1n_pos.le hlo_lin hs
    have h2 : ((1 + |(n : ℝ)|) ^ 2) ^ s ≤ (2 : ℝ) ^ s * (1 + (n : ℝ) ^ 2) ^ s := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h1n_pos.le]
      exact Real.rpow_le_rpow (sq_nonneg _) hhi_lin hs
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg h1n_pos.le s)) (by simpa using h1),
      le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg h1n_pos.le s))⟩
  · have h1 : (2 : ℝ) ^ s * (1 + (n : ℝ) ^ 2) ^ s ≤ ((1 + |(n : ℝ)|) ^ 2) ^ s := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h1n_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hhi_lin hs
    have h2 : ((1 + |(n : ℝ)|) ^ 2) ^ s ≤ (1 + (n : ℝ) ^ 2) ^ s :=
      Real.rpow_le_rpow_of_nonpos h1n_pos hlo_lin hs
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg h1n_pos.le s)) h1,
      le_trans h2 (by
        simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ((2 : ℝ) ^ s))
          (Real.rpow_nonneg h1n_pos.le s))⟩

private theorem dimOne_circleWeight_vs_boxWeight_sq {L : ℝ} (hL : 0 < L) (s : ℝ) (n : ℤ) :
    (min (1 : ℝ) ((2 : ℝ) ^ s) /
        (L * japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s)) *
        PeriodicBox.normWeight (fun _ : Fin 1 ↦ L) s (fun _ ↦ n) ^ 2 ≤
      TauCeti.CircleSobolev.weight (2 * s) n ∧
    TauCeti.CircleSobolev.weight (2 * s) n ≤
      (max (1 : ℝ) ((2 : ℝ) ^ s) /
        (L * japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s)) *
        PeriodicBox.normWeight (fun _ : Fin 1 ↦ L) s (fun _ ↦ n) ^ 2 := by
  have hc : 0 < (2 * Real.pi / L) ^ 2 := sq_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hL)
  have hαLo : 0 < japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s :=
    japaneseBracketRatioLo_pos hc s
  have hαHi : 0 < japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s :=
    japaneseBracketRatioHi_pos hc s
  have hmin_nn : 0 ≤ min (1 : ℝ) ((2 : ℝ) ^ s) :=
    le_min zero_le_one (Real.rpow_nonneg (by norm_num) s)
  have hmax_nn : 0 ≤ max (1 : ℝ) ((2 : ℝ) ^ s) := le_max_of_le_left zero_le_one
  have hcw := circleWeight_sq_comparison s n
  have hjw := norm_comparison_japaneseWeight (d := 1) (s := s) hL (fun _ : Fin 1 ↦ n)
  have heuc : euclidFreqSq (fun _ : Fin 1 ↦ n) = (n : ℝ) ^ 2 := by
    simp [euclidFreqSq_def]
  rw [heuc] at hjw
  rw [PeriodicBox.normWeight_sq, periodicBox_boxVol_const 1 hL, pow_one,
    periodicBox_freqSq_const hL (fun _ ↦ n)]
  constructor
  · have hstep : (1 + periodicFreqSq L (fun _ : Fin 1 ↦ n)) ^ s /
        japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s ≤ (1 + (n : ℝ) ^ 2) ^ s :=
      (div_le_iff₀ hαHi).2 (by linarith [hjw.2])
    have hmul := mul_le_mul_of_nonneg_left hstep hmin_nn
    refine le_trans ?_ (le_trans hmul hcw.1)
    have hLne : L ≠ 0 := hL.ne'
    have hHne : japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s ≠ 0 := hαHi.ne'
    field_simp [hLne, hHne]
    exact le_rfl
  · have hstep : (1 + (n : ℝ) ^ 2) ^ s ≤
        (1 + periodicFreqSq L (fun _ : Fin 1 ↦ n)) ^ s /
          japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s :=
      (le_div_iff₀ hαLo).2 (by linarith [hjw.1])
    have hmul := mul_le_mul_of_nonneg_left hstep hmax_nn
    refine le_trans hcw.2 (le_trans hmul ?_)
    have hLne : L ≠ 0 := hL.ne'
    have hLne' : japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s ≠ 0 := hαLo.ne'
    field_simp [hLne, hLne']
    exact le_rfl

private theorem circleWeight_sq_eq (s : ℝ) (n : ℤ) :
    TauCeti.CircleSobolev.weight s n ^ 2 = TauCeti.CircleSobolev.weight (2 * s) n := by
  rw [sq, ← TauCeti.CircleSobolev.weight_add, two_mul]

private theorem fin1_eq_const (k : Fin 1 → ℤ) : (fun _ : Fin 1 ↦ k 0) = k :=
  funext fun i ↦ congrArg k (Subsingleton.elim 0 i)

private theorem dimOne_box_hasSum_normWeight_sq {L s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ L) s) :
    HasSum (fun n : ℤ ↦
      PeriodicBox.normWeight (fun _ : Fin 1 ↦ L) s (fun _ ↦ n) ^ 2 *
        ‖u.coeff (fun _ ↦ n)‖ ^ 2) (‖u‖ ^ 2) := by
  let e1 : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  refine (e1.symm.hasSum_iff.2 (PeriodicBox.hasSum_norm_sq u)).congr_fun fun n ↦ ?_
  change _ = PeriodicBox.boxVol (fun _ : Fin 1 ↦ L) *
    (1 + PeriodicBox.freqSq (fun _ : Fin 1 ↦ L) (fun _ ↦ n)) ^ s *
    ‖u.coeff (fun _ ↦ n)‖ ^ 2
  rw [PeriodicBox.normWeight_sq]

/-- Continuous `ℂ`-linear equivalence between the 1D periodic box Sobolev space
`PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ L) s` and `TauCeti.CircleSobolev s ℂ`,
identifying the `k`-th Fourier coefficient on `Fin 1 → ℤ` with the `n`-th coefficient on `ℤ`. -/
def dimOneBoxCircleSobolevEquiv {L : ℝ} (hL : 0 < L) (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ L) s ≃L[ℂ] TauCeti.CircleSobolev s ℂ := by
  have hc : 0 < (2 * Real.pi / L) ^ 2 := sq_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hL)
  have hαLo : 0 < japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s :=
    japaneseBracketRatioLo_pos hc s
  have hαHi : 0 < japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s :=
    japaneseBracketRatioHi_pos hc s
  have hmin_pos : 0 < min (1 : ℝ) ((2 : ℝ) ^ s) :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos s)
  have hmax_pos : 0 < max (1 : ℝ) ((2 : ℝ) ^ s) := lt_max_of_lt_left zero_lt_one
  set cLo : ℝ := Real.sqrt (min (1 : ℝ) ((2 : ℝ) ^ s) /
    (L * japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s))
  set cHi : ℝ := Real.sqrt (max (1 : ℝ) ((2 : ℝ) ^ s) /
    (L * japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s))
  have hcLo_pos : 0 < cLo := Real.sqrt_pos.2 (div_pos hmin_pos (mul_pos hL hαHi))
  have hcHi_pos : 0 < cHi := Real.sqrt_pos.2 (div_pos hmax_pos (mul_pos hL hαLo))
  have hcLo_sq : cLo ^ 2 =
      min (1 : ℝ) ((2 : ℝ) ^ s) / (L * japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s) :=
    Real.sq_sqrt (div_pos hmin_pos (mul_pos hL hαHi)).le
  have hcHi_sq : cHi ^ 2 =
      max (1 : ℝ) ((2 : ℝ) ^ s) / (L * japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s) :=
    Real.sq_sqrt (div_pos hmax_pos (mul_pos hL hαLo)).le
  have hbwd_sq (k : Fin 1 → ℤ) :
      PeriodicBox.normWeight (fun _ : Fin 1 ↦ L) s k ^ 2 ≤
        (cLo⁻¹) ^ 2 * TauCeti.CircleSobolev.weight (2 * s) (k 0) := by
    rw [← fin1_eq_const k, inv_pow]
    have h1 := (dimOne_circleWeight_vs_boxWeight_sq hL s (k 0)).1
    rw [← hcLo_sq] at h1
    have hpos : 0 < cLo ^ 2 := sq_pos_of_pos hcLo_pos
    have := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hpos).le
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at this
  let e1 : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  let toL : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ L) s →ₗ[ℂ]
      TauCeti.CircleSobolev s ℂ :=
    { toFun := fun u ↦ ⟨fun n ↦ u.coeff (fun _ ↦ n), by
        rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
          ((dimOne_box_hasSum_normWeight_sq u).summable.mul_left (cHi ^ 2))
        rw [mul_pow, circleWeight_sq_eq, hcHi_sq]
        have := mul_le_mul_of_nonneg_right (dimOne_circleWeight_vs_boxWeight_sq hL s n).2
          (sq_nonneg ‖u.coeff (fun _ ↦ n)‖)
        linarith⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invL : TauCeti.CircleSobolev s ℂ →ₗ[ℂ]
      PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ L) s :=
    { toFun := fun a ↦ ⟨fun k ↦ a.coeff (k 0), by
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have ha' : Summable (fun k : Fin 1 → ℤ ↦
            (cLo⁻¹) ^ 2 * (TauCeti.CircleSobolev.weight (2 * s) (k 0) * ‖a.coeff (k 0)‖ ^ 2)) :=
          (e1.summable_iff.2 (TauCeti.CircleSobolev.hasSum_norm_sq a).summable).mul_left
            ((cLo⁻¹) ^ 2)
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ha'
        rw [norm_smul, Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _), mul_pow]
        have := mul_le_mul_of_nonneg_right (hbwd_sq k) (sq_nonneg ‖a.coeff (k 0)‖)
        linarith⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ContinuousLinearEquiv.equivOfInverse
    (toL.mkContinuous cHi fun u ↦ ?_) (invL.mkContinuous cLo⁻¹ fun a ↦ ?_)
    (fun u ↦ PeriodicBox.PeriodicBoxSobolev.ext (funext fun k ↦ by
      change u.coeff (fun _ ↦ k 0) = u.coeff k
      rw [fin1_eq_const k]))
    (fun _ ↦ TauCeti.CircleSobolev.ext rfl)
  · have hsq : ‖toL u‖ ^ 2 ≤ (cHi * ‖u‖) ^ 2 := by
      rw [mul_pow]
      refine hasSum_le (fun n ↦ ?_) (TauCeti.CircleSobolev.hasSum_norm_sq (toL u))
        ((dimOne_box_hasSum_normWeight_sq u).mul_left (cHi ^ 2))
      change TauCeti.CircleSobolev.weight (2 * s) n * ‖u.coeff (fun _ ↦ n)‖ ^ 2 ≤ _
      rw [hcHi_sq]
      have := mul_le_mul_of_nonneg_right (dimOne_circleWeight_vs_boxWeight_sq hL s n).2
        (sq_nonneg ‖u.coeff (fun _ ↦ n)‖)
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hcHi_pos.le (norm_nonneg _))
      two_ne_zero).1 hsq
  · have hsq : ‖invL a‖ ^ 2 ≤ (cLo⁻¹ * ‖a‖) ^ 2 := by
      rw [mul_pow]
      have ha_eq : HasSum (fun k : Fin 1 → ℤ ↦
          (cLo⁻¹) ^ 2 * (TauCeti.CircleSobolev.weight (2 * s) (k 0) * ‖a.coeff (k 0)‖ ^ 2))
          ((cLo⁻¹) ^ 2 * ‖a‖ ^ 2) :=
        (e1.hasSum_iff.2 (TauCeti.CircleSobolev.hasSum_norm_sq a)).mul_left ((cLo⁻¹) ^ 2)
      refine hasSum_le (fun k ↦ ?_) (PeriodicBox.hasSum_norm_sq (invL a)) ha_eq
      change PeriodicBox.boxVol (fun _ : Fin 1 ↦ L) *
        (1 + PeriodicBox.freqSq (fun _ : Fin 1 ↦ L) k) ^ s * ‖a.coeff (k 0)‖ ^ 2 ≤ _
      rw [← PeriodicBox.normWeight_sq]
      have := mul_le_mul_of_nonneg_right (hbwd_sq k) (sq_nonneg ‖a.coeff (k 0)‖)
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (inv_nonneg.2 hcLo_pos.le) (norm_nonneg _)) two_ne_zero).1 hsq

/-- Fourier coefficient action of `dimOneBoxCircleSobolevEquiv`. -/
@[simp]
theorem coeff_dimOneBoxCircleSobolevEquiv {L : ℝ} (hL : 0 < L) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ L) s) (n : ℤ) :
    (dimOneBoxCircleSobolevEquiv hL s u).coeff n = u.coeff (fun _ ↦ n) := by rfl

/-- Inverse Fourier coefficient action of `dimOneBoxCircleSobolevEquiv`. -/
@[simp]
theorem coeff_dimOneBoxCircleSobolevEquiv_symm {L : ℝ} (hL : 0 < L) (s : ℝ)
    (a : TauCeti.CircleSobolev s ℂ) (k : Fin 1 → ℤ) :
    ((dimOneBoxCircleSobolevEquiv hL s).symm a).coeff k = a.coeff (k 0) := by rfl

/-- Explicit two-sided norm bounds for `dimOneBoxCircleSobolevEquiv`. -/
theorem norm_dimOneBoxCircleSobolevEquiv_bounds {L : ℝ} (hL : 0 < L) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ L) s) :
    Real.sqrt (min (1 : ℝ) ((2 : ℝ) ^ s) /
        (L * japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s)) * ‖u‖ ≤
      ‖dimOneBoxCircleSobolevEquiv hL s u‖ ∧
    ‖dimOneBoxCircleSobolevEquiv hL s u‖ ≤
      Real.sqrt (max (1 : ℝ) ((2 : ℝ) ^ s) /
        (L * japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s)) * ‖u‖ := by
  have hc : 0 < (2 * Real.pi / L) ^ 2 := sq_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hL)
  have hαLo : 0 < japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s :=
    japaneseBracketRatioLo_pos hc s
  have hαHi : 0 < japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s :=
    japaneseBracketRatioHi_pos hc s
  have hmin_pos : 0 < min (1 : ℝ) ((2 : ℝ) ^ s) :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos s)
  have hmax_pos : 0 < max (1 : ℝ) ((2 : ℝ) ^ s) := lt_max_of_lt_left zero_lt_one
  have hu_sum := dimOne_box_hasSum_normWeight_sq u
  constructor
  · have hsq : (Real.sqrt (min (1 : ℝ) ((2 : ℝ) ^ s) /
          (L * japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s)) * ‖u‖) ^ 2 ≤
        ‖dimOneBoxCircleSobolevEquiv hL s u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_pos hmin_pos (mul_pos hL hαHi)).le]
      refine hasSum_le (fun n ↦ ?_)
        (hu_sum.mul_left (min (1 : ℝ) ((2 : ℝ) ^ s) /
          (L * japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s)))
        (TauCeti.CircleSobolev.hasSum_norm_sq (dimOneBoxCircleSobolevEquiv hL s u))
      rw [coeff_dimOneBoxCircleSobolevEquiv]
      have hle := (dimOne_circleWeight_vs_boxWeight_sq hL s n).1
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u.coeff (fun _ ↦ n)‖)
      linarith
    exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).1 hsq
  · have hsq : ‖dimOneBoxCircleSobolevEquiv hL s u‖ ^ 2 ≤
        (Real.sqrt (max (1 : ℝ) ((2 : ℝ) ^ s) /
          (L * japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s)) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_pos hmax_pos (mul_pos hL hαLo)).le]
      refine hasSum_le (fun n ↦ ?_)
        (TauCeti.CircleSobolev.hasSum_norm_sq (dimOneBoxCircleSobolevEquiv hL s u))
        (hu_sum.mul_left (max (1 : ℝ) ((2 : ℝ) ^ s) /
          (L * japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s)))
      rw [coeff_dimOneBoxCircleSobolevEquiv]
      have hle := (dimOne_circleWeight_vs_boxWeight_sq hL s n).2
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u.coeff (fun _ ↦ n)‖)
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 hsq

/-- Continuous `ℂ`-linear equivalence bridging the 1D torus Sobolev space `TorusSobolev 1 L m` to
`TauCeti.CircleSobolev (m : ℝ) ℂ`, preserving Fourier coefficients identically. -/
def dimOneCircleSobolevEquiv (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    TorusSobolev 1 L m ≃L[ℂ] TauCeti.CircleSobolev (m : ℝ) ℂ :=
  (periodicBoxToTorusIsometry 1 L m).symm.toContinuousLinearEquiv.trans
    (dimOneBoxCircleSobolevEquiv hL.out (m : ℝ))

/-- Fourier coefficient action of `dimOneCircleSobolevEquiv`. -/
@[simp]
theorem coeff_dimOneCircleSobolevEquiv {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev 1 L m) (n : ℤ) :
    (dimOneCircleSobolevEquiv L m u).coeff n = mFourierCoeff u.val (fun _ ↦ n) := by
  change (dimOneBoxCircleSobolevEquiv ‹Fact (0 < L)›.out (m : ℝ)
    ((periodicBoxToTorusIsometry 1 L m).symm u)).coeff n = _
  rw [coeff_dimOneBoxCircleSobolevEquiv, coeff_periodicBoxToTorusIsometry_symm]

/-- Inverse Fourier coefficient action of `dimOneCircleSobolevEquiv`. -/
@[simp]
theorem mFourierCoeff_dimOneCircleSobolevEquiv_symm {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (a : TauCeti.CircleSobolev (m : ℝ) ℂ) (k : Fin 1 → ℤ) :
    mFourierCoeff ((dimOneCircleSobolevEquiv L m).symm a).val k = a.coeff (k 0) := by
  change mFourierCoeff (periodicBoxToTorusIsometry 1 L m
    ((dimOneBoxCircleSobolevEquiv ‹Fact (0 < L)›.out (m : ℝ)).symm a)).val k = _
  rw [mFourierCoeff_periodicBoxToTorusIsometry, coeff_dimOneBoxCircleSobolevEquiv_symm]

/-- Explicit two-sided norm bounds for `dimOneCircleSobolevEquiv`. -/
theorem norm_dimOneCircleSobolevEquiv_bounds (L : ℝ) [hL : Fact (0 < L)] (m : ℕ)
    (u : TorusSobolev 1 L m) :
    Real.sqrt (min (1 : ℝ) ((2 : ℝ) ^ (m : ℝ)) /
        (L * japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) (m : ℝ))) * ‖u‖ ≤
      ‖dimOneCircleSobolevEquiv L m u‖ ∧
    ‖dimOneCircleSobolevEquiv L m u‖ ≤
      Real.sqrt (max (1 : ℝ) ((2 : ℝ) ^ (m : ℝ)) /
        (L * japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) (m : ℝ))) * ‖u‖ := by
  have hb := norm_dimOneBoxCircleSobolevEquiv_bounds hL.out (m : ℝ)
    ((periodicBoxToTorusIsometry 1 L m).symm u)
  rw [(periodicBoxToTorusIsometry 1 L m).symm.norm_map] at hb
  exact hb

/-- Continuous `ℝ`-linear equivalence bridging the complexified 1D real periodic Sobolev space
`WithLp 2 (PeriodicSobolev 1 L m × PeriodicSobolev 1 L m)` to `TauCeti.CircleSobolev (m : ℝ) ℂ`. -/
def dimOnePeriodicCircleSobolevEquiv (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    WithLp 2 (PeriodicSobolev 1 L m × PeriodicSobolev 1 L m) ≃L[ℝ]
      TauCeti.CircleSobolev (m : ℝ) ℂ :=
  (periodicSobolevContinuousLinearEquivTorus 1 L m).trans
    (cleRestrictScalarsReal (dimOneCircleSobolevEquiv L m))

/-- Definitional action of `dimOnePeriodicCircleSobolevEquiv`. -/
theorem dimOnePeriodicCircleSobolevEquiv_apply {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (p : WithLp 2 (PeriodicSobolev 1 L m × PeriodicSobolev 1 L m)) :
    dimOnePeriodicCircleSobolevEquiv L m p =
      dimOneCircleSobolevEquiv L m (periodicSobolevContinuousLinearEquivTorus 1 L m p) := by rfl

end CircleSobolevBridge

/-! ### 3. Dimension-1 Bridge to `MeasureTheory.PeriodicSobolev` (Bourgain Stack) -/

section BourgainBridge

private def periodicBoxCongr_helper {d : ℕ} {L₁ L₂ : Fin d → ℝ} (h : L₁ = L₂) (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev L₁ s ≃ₗᵢ[ℂ] PeriodicBox.PeriodicBoxSobolev L₂ s := by
  subst h
  exact LinearIsometryEquiv.refl ℂ _

private theorem coeff_periodicBoxCongr_helper {d : ℕ} {L₁ L₂ : Fin d → ℝ} (h : L₁ = L₂) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev L₁ s) (k : Fin d → ℤ) :
    (periodicBoxCongr_helper h s u).coeff k = u.coeff k := by
  subst h; rfl

private theorem coeff_periodicBoxCongr_helper_symm {d : ℕ} {L₁ L₂ : Fin d → ℝ} (h : L₁ = L₂)
    (s : ℝ) (v : PeriodicBox.PeriodicBoxSobolev L₂ s) (k : Fin d → ℤ) :
    ((periodicBoxCongr_helper h s).symm v).coeff k = v.coeff k := by
  subst h; rfl

/-- Parameter-equality isometric transport on `MeasureTheory.PeriodicSobolev`. -/
def bourgainPeriodicSobolevCongr {L₁ L₂ : ℝ} (h : L₁ = L₂) (s : ℝ) :
    MeasureTheory.PeriodicSobolev L₁ s ≃ₗᵢ[ℂ] MeasureTheory.PeriodicSobolev L₂ s := by
  subst h
  exact LinearIsometryEquiv.refl ℂ _

/-- `bourgainPeriodicSobolevCongr` preserves Fourier coefficients identically. -/
@[simp]
theorem coeff_bourgainPeriodicSobolevCongr {L₁ L₂ : ℝ} (h : L₁ = L₂) (s : ℝ)
    (f : MeasureTheory.PeriodicSobolev L₁ s) (k : ℤ) :
    (bourgainPeriodicSobolevCongr h s f).coeff k = f.coeff k := by
  subst h; rfl

private theorem bourgain_scaledFreqWeight_eq_boxSobolevWeight {L : ℝ} (hL : 0 < L) (s : ℝ)
    (k : ℤ) :
    MeasureTheory.scaledFreqWeight L s k =
      PeriodicBox.sobolevWeight (fun _ : Fin 1 ↦ 2 * Real.pi * L) s (fun _ ↦ k) := by
  have h2piL : 0 < 2 * Real.pi * L := by positivity
  rw [MeasureTheory.scaledFreqWeight_apply, MeasureTheory.japBracket_apply,
    MeasureTheory.scaledFreq_apply, MeasureTheory.posScale_of_pos hL,
    PeriodicBox.sobolevWeight_def, PeriodicBox.freqSq_def, Fin.sum_univ_one,
    PeriodicBox.freq_of_pos h2piL]
  have hfreq : 2 * Real.pi * (k : ℝ) / (2 * Real.pi * L) = (k : ℝ) / L := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [h2pi, hL.ne']
  rw [hfreq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

private theorem bourgain_weight_mul_period {L : ℝ} (hL : 0 < L) (s : ℝ) (k : ℤ) :
    ((2 * Real.pi * MeasureTheory.posScale L) ^ (-(1 / 2 : ℝ)) *
        MeasureTheory.scaledFreqWeight L s k) * (2 * Real.pi * L) =
      PeriodicBox.normWeight (fun _ : Fin 1 ↦ 2 * Real.pi * L) s (fun _ ↦ k) := by
  have h2piL : 0 < 2 * Real.pi * L := by positivity
  rw [MeasureTheory.posScale_of_pos hL, bourgain_scaledFreqWeight_eq_boxSobolevWeight hL s k,
    PeriodicBox.normWeight_def, periodicBox_boxVol_const 1 h2piL, pow_one, Real.sqrt_eq_rpow]
  have hpow : (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * L) =
      (2 * Real.pi * L) ^ (1 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (2 * Real.pi * L)]
    rw [← Real.rpow_add h2piL]
    norm_num
  calc
    (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
        PeriodicBox.sobolevWeight (fun _ : Fin 1 ↦ 2 * Real.pi * L) s (fun _ ↦ k) *
        (2 * Real.pi * L) =
      ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * L)) *
        PeriodicBox.sobolevWeight (fun _ : Fin 1 ↦ 2 * Real.pi * L) s (fun _ ↦ k) := by ring
    _ = (2 * Real.pi * L) ^ (1 / 2 : ℝ) *
        PeriodicBox.sobolevWeight (fun _ : Fin 1 ↦ 2 * Real.pi * L) s (fun _ ↦ k) := by
      rw [hpow]

private theorem bourgain_scaledFreqWeight_two_mul {L : ℝ} (hL : 0 < L) (s : ℝ) (k : ℤ) :
    MeasureTheory.scaledFreqWeight L (2 * s) k =
      (1 + PeriodicBox.freqSq (fun _ : Fin 1 ↦ 2 * Real.pi * L) (fun _ ↦ k)) ^ s := by
  rw [bourgain_scaledFreqWeight_eq_boxSobolevWeight hL (2 * s) k, PeriodicBox.sobolevWeight_def]
  ring_nf

private theorem bourgain_memℓ2_of_box {L : ℝ} (hL : 0 < L) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ 2 * Real.pi * L) s) :
    Memℓp (fun k : ℤ ↦
      ((2 * Real.pi * MeasureTheory.posScale L) ^ (-(1 / 2 : ℝ)) *
          MeasureTheory.scaledFreqWeight L s k : ℝ) •
        (((2 * Real.pi * L : ℝ) : ℂ) * u.coeff (fun _ ↦ k))) 2 := by
  let e1 : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hu := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 u.memℓp
  refine (e1.symm.summable_iff.2 hu).congr fun k ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_apply]
  congr 1
  change ‖PeriodicBox.normWeight (fun _ : Fin 1 ↦ 2 * Real.pi * L) s (fun _ ↦ k) •
      u.coeff (fun _ ↦ k)‖ =
    ‖((2 * Real.pi * MeasureTheory.posScale L) ^ (-(1 / 2 : ℝ)) *
        MeasureTheory.scaledFreqWeight L s k) •
      (((2 * Real.pi * L : ℝ) : ℂ) * u.coeff (fun _ ↦ k))‖
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    bourgain_weight_mul_period hL s k]

/-- Exact `ℂ`-linear isometric equivalence between the 1D periodic box Sobolev space
`PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ 2 * Real.pi * L) s` and the scaled Bourgain
periodic Sobolev space `MeasureTheory.PeriodicSobolev L s`, rescaling Fourier coefficients by the
exact period factor `2 * Real.pi * L`. -/
def bourgainPeriodicSobolevBoxIsometry {L : ℝ} (hL : 0 < L) (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ 2 * Real.pi * L) s ≃ₗᵢ[ℂ]
      MeasureTheory.PeriodicSobolev L s where
  toFun u :=
    { coeff := fun k ↦ ((2 * Real.pi * L : ℝ) : ℂ) * u.coeff (fun _ ↦ k)
      memℓ2 := bourgain_memℓ2_of_box hL s u }
  invFun f :=
    { coeff := fun k ↦ (((2 * Real.pi * L)⁻¹ : ℝ) : ℂ) * f.coeff (k 0)
      memℓp := by
        let e1 : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
        have h2piL : 0 < 2 * Real.pi * L := by positivity
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 f.memℓ2
        refine (e1.summable_iff.2 hf).congr fun k ↦ ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_apply]
        congr 1
        change ‖((2 * Real.pi * MeasureTheory.posScale L) ^ (-(1 / 2 : ℝ)) *
              MeasureTheory.scaledFreqWeight L s (k 0)) • f.coeff (k 0)‖ =
          ‖PeriodicBox.normWeight (fun _ : Fin 1 ↦ 2 * Real.pi * L) s k •
            ((((2 * Real.pi * L)⁻¹ : ℝ) : ℂ) * f.coeff (k 0))‖
        rw [← fin1_eq_const k, ← bourgain_weight_mul_period hL s (k 0), Complex.real_smul,
          Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel_right₀ h2piL.ne'] }
  left_inv u := by
    ext k
    have h2piL : (2 * Real.pi * L : ℝ) ≠ 0 := (by positivity : 0 < 2 * Real.pi * L).ne'
    change (((2 * Real.pi * L)⁻¹ : ℝ) : ℂ) *
      (((2 * Real.pi * L : ℝ) : ℂ) * u.coeff (fun _ ↦ k 0)) = u.coeff k
    rw [fin1_eq_const k, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h2piL,
      Complex.ofReal_one, one_mul]
  right_inv f := by
    ext k
    have h2piL : (2 * Real.pi * L : ℝ) ≠ 0 := (by positivity : 0 < 2 * Real.pi * L).ne'
    change ((2 * Real.pi * L : ℝ) : ℂ) *
      ((((2 * Real.pi * L)⁻¹ : ℝ) : ℂ) * f.coeff k) = f.coeff k
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h2piL, Complex.ofReal_one, one_mul]
  map_add' u v := by
    ext k
    change ((2 * Real.pi * L : ℝ) : ℂ) * (u.coeff (fun _ ↦ k) + v.coeff (fun _ ↦ k)) =
      ((2 * Real.pi * L : ℝ) : ℂ) * u.coeff (fun _ ↦ k) +
      ((2 * Real.pi * L : ℝ) : ℂ) * v.coeff (fun _ ↦ k)
    ring
  map_smul' c u := by
    ext k
    change ((2 * Real.pi * L : ℝ) : ℂ) * (c * u.coeff (fun _ ↦ k)) =
      c * (((2 * Real.pi * L : ℝ) : ℂ) * u.coeff (fun _ ↦ k))
    ring
  norm_map' u := by
    let e1 : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
    have h2piL : 0 < 2 * Real.pi * L := by positivity
    let f : MeasureTheory.PeriodicSobolev L s :=
      { coeff := fun k ↦ ((2 * Real.pi * L : ℝ) : ℂ) * u.coeff (fun _ ↦ k)
        memℓ2 := bourgain_memℓ2_of_box hL s u }
    change ‖f‖ = ‖u‖
    have hsq : ‖f‖ ^ 2 = ‖u‖ ^ 2 := by
      have hu := e1.symm.hasSum_iff.2 (PeriodicBox.hasSum_norm_sq u)
      have hf := MeasureTheory.PeriodicSobolev.hasSum_norm_sq hL f
      refine hf.unique (hu.congr_fun fun k ↦ ?_)
      change (2 * Real.pi * L)⁻¹ * MeasureTheory.scaledFreqWeight L (2 * s) k *
          ‖((2 * Real.pi * L : ℝ) : ℂ) * u.coeff (fun _ ↦ k)‖ ^ 2 =
        PeriodicBox.boxVol (fun _ : Fin 1 ↦ 2 * Real.pi * L) *
          (1 + PeriodicBox.freqSq (fun _ : Fin 1 ↦ 2 * Real.pi * L) (fun _ ↦ k)) ^ s *
          ‖u.coeff (fun _ ↦ k)‖ ^ 2
      rw [periodicBox_boxVol_const 1 h2piL, pow_one, bourgain_scaledFreqWeight_two_mul hL s k,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg h2piL.le, mul_pow]
      field_simp [h2piL.ne']
    nlinarith [norm_nonneg f, norm_nonneg u]

/-- Fourier coefficient action of `bourgainPeriodicSobolevBoxIsometry`. -/
@[simp]
theorem coeff_bourgainPeriodicSobolevBoxIsometry {L : ℝ} (hL : 0 < L) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ 2 * Real.pi * L) s) (k : ℤ) :
    (bourgainPeriodicSobolevBoxIsometry hL s u).coeff k =
      ((2 * Real.pi * L : ℝ) : ℂ) * u.coeff (fun _ ↦ k) := by rfl

/-- Inverse Fourier coefficient action of `bourgainPeriodicSobolevBoxIsometry`. -/
@[simp]
theorem coeff_bourgainPeriodicSobolevBoxIsometry_symm {L : ℝ} (hL : 0 < L) (s : ℝ)
    (f : MeasureTheory.PeriodicSobolev L s) (k : Fin 1 → ℤ) :
    ((bourgainPeriodicSobolevBoxIsometry hL s).symm f).coeff k =
      (((2 * Real.pi * L)⁻¹ : ℝ) : ℂ) * f.coeff (k 0) := by rfl

/-- Norm preservation of `bourgainPeriodicSobolevBoxIsometry`. -/
theorem norm_bourgainPeriodicSobolevBoxIsometry {L : ℝ} (hL : 0 < L) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ 2 * Real.pi * L) s) :
    ‖bourgainPeriodicSobolevBoxIsometry hL s u‖ = ‖u‖ :=
  (bourgainPeriodicSobolevBoxIsometry hL s).norm_map u

/-- Exact `ℂ`-linear isometric equivalence between the 1D torus Sobolev space `TorusSobolev 1 L m`
and the scaled Bourgain periodic Sobolev space
`MeasureTheory.PeriodicSobolev (L / (2 * Real.pi)) (m : ℝ)`, rescaling Fourier coefficients by the
exact period `L`. -/
def bourgainPeriodicSobolevBridge (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    TorusSobolev 1 L m ≃ₗᵢ[ℂ] MeasureTheory.PeriodicSobolev (L / (2 * Real.pi)) (m : ℝ) :=
  have hEq : (fun _ : Fin 1 ↦ L) = (fun _ : Fin 1 ↦ 2 * Real.pi * (L / (2 * Real.pi))) :=
    funext fun _ ↦ (mul_div_cancel₀ L (mul_ne_zero two_ne_zero Real.pi_ne_zero)).symm
  have hL' : 0 < L / (2 * Real.pi) := div_pos hL.out (mul_pos two_pos Real.pi_pos)
  ((periodicBoxToTorusIsometry 1 L m).symm.trans (periodicBoxCongr_helper hEq (m : ℝ))).trans
    (bourgainPeriodicSobolevBoxIsometry hL' (m : ℝ))

/-- Fourier coefficient action of `bourgainPeriodicSobolevBridge`. -/
@[simp]
theorem coeff_bourgainPeriodicSobolevBridge {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev 1 L m) (k : ℤ) :
    (bourgainPeriodicSobolevBridge L m u).coeff k =
      (L : ℂ) * mFourierCoeff u.val (fun _ ↦ k) := by
  have hEq : (fun _ : Fin 1 ↦ L) = (fun _ : Fin 1 ↦ 2 * Real.pi * (L / (2 * Real.pi))) :=
    funext fun _ ↦ (mul_div_cancel₀ L (mul_ne_zero two_ne_zero Real.pi_ne_zero)).symm
  have hL' : 0 < L / (2 * Real.pi) := div_pos hL.out (mul_pos two_pos Real.pi_pos)
  change (bourgainPeriodicSobolevBoxIsometry hL' (m : ℝ)
    (periodicBoxCongr_helper hEq (m : ℝ) ((periodicBoxToTorusIsometry 1 L m).symm u))).coeff k = _
  rw [coeff_bourgainPeriodicSobolevBoxIsometry, coeff_periodicBoxCongr_helper,
    coeff_periodicBoxToTorusIsometry_symm,
    mul_div_cancel₀ L (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- Inverse Fourier coefficient action of `bourgainPeriodicSobolevBridge`. -/
@[simp]
theorem mFourierCoeff_bourgainPeriodicSobolevBridge_symm {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (f : MeasureTheory.PeriodicSobolev (L / (2 * Real.pi)) (m : ℝ)) (k : Fin 1 → ℤ) :
    mFourierCoeff ((bourgainPeriodicSobolevBridge L m).symm f).val k =
      ((L⁻¹ : ℝ) : ℂ) * f.coeff (k 0) := by
  have hEq : (fun _ : Fin 1 ↦ L) = (fun _ : Fin 1 ↦ 2 * Real.pi * (L / (2 * Real.pi))) :=
    funext fun _ ↦ (mul_div_cancel₀ L (mul_ne_zero two_ne_zero Real.pi_ne_zero)).symm
  have hL' : 0 < L / (2 * Real.pi) := div_pos hL.out (mul_pos two_pos Real.pi_pos)
  change mFourierCoeff (periodicBoxToTorusIsometry 1 L m
    ((periodicBoxCongr_helper hEq (m : ℝ)).symm
      ((bourgainPeriodicSobolevBoxIsometry hL' (m : ℝ)).symm f))).val k = _
  rw [mFourierCoeff_periodicBoxToTorusIsometry, coeff_periodicBoxCongr_helper_symm,
    coeff_bourgainPeriodicSobolevBoxIsometry_symm,
    mul_div_cancel₀ L (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- Norm preservation of `bourgainPeriodicSobolevBridge`. -/
theorem norm_bourgainPeriodicSobolevBridge {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev 1 L m) :
    ‖bourgainPeriodicSobolevBridge L m u‖ = ‖u‖ :=
  (bourgainPeriodicSobolevBridge L m).norm_map u

/-- Same-parameter continuous `ℂ`-linear equivalence bridging `TorusSobolev 1 L m` to
`MeasureTheory.PeriodicSobolev L (m : ℝ)` via isotropic period rescaling from `L` to
`2 * Real.pi * L`. -/
def bourgainPeriodicSobolevSameParamEquiv (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    TorusSobolev 1 L m ≃L[ℂ] MeasureTheory.PeriodicSobolev L (m : ℝ) :=
  ((periodicBoxToTorusIsometry 1 L m).symm.toContinuousLinearEquiv.trans
    (periodicBoxScaleEquiv 1 hL.out (mul_pos (mul_pos two_pos Real.pi_pos) hL.out) (m : ℝ))).trans
      (bourgainPeriodicSobolevBoxIsometry hL.out (m : ℝ)).toContinuousLinearEquiv

/-- Fourier coefficient action of `bourgainPeriodicSobolevSameParamEquiv`. -/
@[simp]
theorem coeff_bourgainPeriodicSobolevSameParamEquiv {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev 1 L m) (k : ℤ) :
    (bourgainPeriodicSobolevSameParamEquiv L m u).coeff k =
      ((2 * Real.pi * L : ℝ) : ℂ) * mFourierCoeff u.val (fun _ ↦ k) := by
  change (bourgainPeriodicSobolevBoxIsometry hL.out (m : ℝ)
    (periodicBoxScaleEquiv 1 hL.out (mul_pos (mul_pos two_pos Real.pi_pos) hL.out) (m : ℝ)
      ((periodicBoxToTorusIsometry 1 L m).symm u))).coeff k = _
  rw [coeff_bourgainPeriodicSobolevBoxIsometry, coeff_periodicBoxScaleEquiv,
    coeff_periodicBoxToTorusIsometry_symm]

/-- Compatibility triangle at `L = 2 * Real.pi`: composing `bourgainPeriodicSobolevBridge` with
`MeasureTheory.PeriodicSobolev.equivCircleSobolev` agrees with `dimOneCircleSobolevEquiv` up to
the exact period normalization scalar `2 * Real.pi`. -/
theorem dimOneCircleSobolevEquiv_compat_bourgain (m : ℕ) (u : TorusSobolev 1 (2 * Real.pi) m) :
    let : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩
    MeasureTheory.PeriodicSobolev.equivCircleSobolev (m : ℝ)
        (bourgainPeriodicSobolevCongr (div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)) (m : ℝ)
          (bourgainPeriodicSobolevBridge (2 * Real.pi) m u)) =
      ((2 * Real.pi : ℝ) : ℂ) • dimOneCircleSobolevEquiv (2 * Real.pi) m u := by
  let : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩
  apply TauCeti.CircleSobolev.ext
  funext n
  have h1 : (MeasureTheory.PeriodicSobolev.equivCircleSobolev (m : ℝ)
      (bourgainPeriodicSobolevCongr (div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)) (m : ℝ)
        (bourgainPeriodicSobolevBridge (2 * Real.pi) m u))).coeff n =
      ((2 * Real.pi : ℝ) : ℂ) * mFourierCoeff u.val (fun _ ↦ n) := by
    rw [MeasureTheory.PeriodicSobolev.coeff_equivCircleSobolev,
      coeff_bourgainPeriodicSobolevCongr, coeff_bourgainPeriodicSobolevBridge]
  have h2 : (((2 * Real.pi : ℝ) : ℂ) • dimOneCircleSobolevEquiv (2 * Real.pi) m u).coeff n =
      ((2 * Real.pi : ℝ) : ℂ) * mFourierCoeff u.val (fun _ ↦ n) := by
    rw [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      coeff_dimOneCircleSobolevEquiv]
  exact h1.trans h2.symm

/-- Non-degenerate witness on `d = 1`, `L = 2`, `m = 1` using Fourier mode `k = 1`: verifies
explicit strictly positive norms simultaneously across `PeriodicBoxSobolev`, `TorusSobolev`,
`TauCeti.CircleSobolev`, and `MeasureTheory.PeriodicSobolev`. -/
theorem exists_nontrivial_boxCircleBridge_witness :
    let : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    ∃ u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ (2 : ℝ)) ((1 : ℕ) : ℝ),
      u ≠ 0 ∧
      0 < ‖u‖ ∧
      ‖u‖ ^ 2 = 2 * (1 + Real.pi ^ 2) ∧
      ‖periodicBoxToTorusIsometry 1 2 1 u‖ ^ 2 = 2 * (1 + Real.pi ^ 2) ∧
      ‖dimOneCircleSobolevEquiv 2 1 (periodicBoxToTorusIsometry 1 2 1 u)‖ = 2 ∧
      ‖bourgainPeriodicSobolevBridge 2 1 (periodicBoxToTorusIsometry 1 2 1 u)‖ ^ 2 =
        2 * (1 + Real.pi ^ 2) := by
  let : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 1 ↦ (2 : ℝ)) ((1 : ℕ) : ℝ) :=
    PeriodicBox.single (fun _ : Fin 1 ↦ (2 : ℝ)) ((1 : ℕ) : ℝ) (fun _ ↦ 1) 1
  have hu_norm_sq : ‖u‖ ^ 2 = 2 * (1 + Real.pi ^ 2) := by
    change ‖PeriodicBox.single (fun _ : Fin 1 ↦ (2 : ℝ)) ((1 : ℕ) : ℝ) (fun _ ↦ 1) 1‖ ^ 2 = _
    rw [PeriodicBox.norm_single, norm_one, mul_one, PeriodicBox.normWeight_sq,
      periodicBox_boxVol_const 1 (by norm_num : (0 : ℝ) < 2),
      periodicBox_freqSq_const (by norm_num : (0 : ℝ) < 2) (fun _ ↦ 1),
      periodicFreqSq_def]
    simp only [Fin.sum_univ_one, Int.cast_one, Nat.cast_one, Real.rpow_one, pow_one, mul_one]
    ring
  have hu_pos : 0 < ‖u‖ := by
    have hsq_pos : 0 < ‖u‖ ^ 2 := by rw [hu_norm_sq]; positivity
    nlinarith [norm_nonneg u]
  have hu_ne : u ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hu_pos
    exact lt_irrefl 0 hu_pos
  have hcirc_eq : dimOneCircleSobolevEquiv 2 1 (periodicBoxToTorusIsometry 1 2 1 u) =
      TauCeti.CircleSobolev.single (s := ((1 : ℕ) : ℝ)) 1 (1 : ℂ) := by
    apply TauCeti.CircleSobolev.ext
    funext n
    rw [coeff_dimOneCircleSobolevEquiv, mFourierCoeff_periodicBoxToTorusIsometry,
      TauCeti.CircleSobolev.coeff_single, Pi.single_apply]
    change (PeriodicBox.single (fun _ : Fin 1 ↦ (2 : ℝ)) ((1 : ℕ) : ℝ) (fun _ ↦ 1) 1).coeff
      (fun _ ↦ n) = if n = 1 then (1 : ℂ) else 0
    rw [PeriodicBox.single_coeff]
    have hiff : (fun _ : Fin 1 ↦ n) = (fun _ : Fin 1 ↦ (1 : ℤ)) ↔ n = 1 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ h ▸ rfl⟩
    simp [hiff]
  have hcirc_norm : ‖dimOneCircleSobolevEquiv 2 1 (periodicBoxToTorusIsometry 1 2 1 u)‖ = 2 := by
    rw [hcirc_eq, TauCeti.CircleSobolev.norm_single, TauCeti.CircleSobolev.weight_def]
    norm_num
  refine ⟨u, hu_ne, hu_pos, hu_norm_sq, ?_, hcirc_norm, ?_⟩
  · rw [norm_periodicBoxToTorusIsometry, hu_norm_sq]
  · rw [norm_bourgainPeriodicSobolevBridge, norm_periodicBoxToTorusIsometry, hu_norm_sq]

end BourgainBridge

end UnitAddTorus.PeriodicInterop
