/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P1.RapidDecayLattice
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P1.TorusSmoothSeminorms

import TauCeti.Analysis.Fourier.Monomial

/-!
# Pontryagin–Fourier Isomorphism on $\mathbb{T}^d$ and $\mathcal{S}(\mathbb{Z}^d, \mathbb{C})$

This module establishes the canonical Pontryagin–Fourier continuous `ℂ`-linear isomorphism between
the Fréchet space `UnitAddTorus.SmoothTorus d` of smooth complex-valued functions on the
`d`-dimensional unit additive torus `UnitAddTorus d = (ℝ / ℤ)^d` (`[Fintype d]`) and the Fréchet
space `RapidDecayLattice d` of rapidly decreasing complex-valued sequences on `d → ℤ`.

## Main definitions

* `PaperLib.UnitAddTorus.SmoothTorus.fourierCoeffLM`: the `ℂ`-linear Fourier coefficient map
  `SmoothTorus d →ₗ[ℂ] RapidDecayLattice d`.
* `PaperLib.UnitAddTorus.SmoothTorus.fourierCoeffCLM`: the continuous `ℂ`-linear Fourier
  coefficient map `SmoothTorus d →L[ℂ] RapidDecayLattice d`.
* `PaperLib.UnitAddTorus.SmoothTorus.fourierSynthLM`: the `ℂ`-linear Fourier synthesis map
  `RapidDecayLattice d →ₗ[ℂ] SmoothTorus d`.
* `PaperLib.UnitAddTorus.SmoothTorus.fourierSynthCLM`: the continuous `ℂ`-linear Fourier synthesis
  map `RapidDecayLattice d →L[ℂ] SmoothTorus d`.
* `PaperLib.UnitAddTorus.SmoothTorus.fourierEquivRapidDecay`: the continuous `ℂ`-linear
  equivalence `SmoothTorus d ≃L[ℂ] RapidDecayLattice d`.

## Main results

* `PaperLib.UnitAddTorus.SmoothTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le_sobolevSeminorm`:
  explicit polynomial decay bound `(1 + ‖ξ‖)^k * ‖mFourierCoeff f ξ‖ ≤ 2^k * sobolevSeminorm d k f`.
* `PaperLib.UnitAddTorus.SmoothTorus.mFourierCoeff_isRapidDecay`: the Fourier coefficients of a
  smooth function on `UnitAddTorus d` belong to `RapidDecayLattice d`.
* `PaperLib.UnitAddTorus.SmoothTorus.fourierSynth_mem_smoothFunctions`: the Fourier synthesis series
  of a rapidly decreasing sequence defines a smooth function on `UnitAddTorus d`.
* `PaperLib.UnitAddTorus.SmoothTorus.mFourierCoeff_fourierSynthLM`,
  `PaperLib.UnitAddTorus.SmoothTorus.fourierCoeffLM_fourierSynthLM`,
  `PaperLib.UnitAddTorus.SmoothTorus.fourierSynthLM_fourierCoeffLM`,
  `PaperLib.UnitAddTorus.SmoothTorus.fourierCoeffCLM_fourierSynthCLM`,
  `PaperLib.UnitAddTorus.SmoothTorus.fourierSynthCLM_fourierCoeffCLM`: mutual inverse identities
  for Fourier coefficients and Fourier synthesis.
* `PaperLib.UnitAddTorus.SmoothTorus.fourierEquivRapidDecay_mFourierSmoothTorus`: on Fourier
  monomials, `fourierEquivRapidDecay` sends `mFourierSmoothTorus ξ` to `RapidDecayLattice.delta ξ`.
* `PaperLib.UnitAddTorus.SmoothTorus.instCompleteSpace`: `SmoothTorus d` is a complete Fréchet
  space, transported from `RapidDecayLattice d` along `fourierEquivRapidDecay d`.

## References

* [F. Trèves, *Topological vector spaces, distributions and kernels*][treves1967] (1967), Academic
  Press, New York-London, Chapters 10 & 51, MR225131.
* [W. Rudin, *Functional analysis*][rudin1991] (1991), New York, NY: McGraw-Hill, Chapter 7, ISBN
  0-07-054236-8, Zbl 0867.46001.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Springer, Berlin, Chapter 7,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.

## Tags

Fourier series, smooth torus, rapid decay, Schwartz space, Pontryagin duality, Fréchet space
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal Real

namespace PaperLib.UnitAddTorus.SmoothTorus

open _root_.UnitAddTorus _root_.UnitAddTorus.SmoothTorus TauCeti.UnitAddTorus

section FourierBridge

section Helpers

variable {d : Type*} [Fintype d]

private lemma norm_sq_le_sum_sq (ξ : d → ℤ) : ‖ξ‖ ^ 2 ≤ ∑ i : d, (ξ i : ℝ) ^ 2 := by
  rcases isEmpty_or_nonempty d with hd | hd
  · have h0 : ξ = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · obtain ⟨j, -, hj⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j : d ↦ ‖ξ j‖₊
    have hξj : ‖ξ‖ = |(ξ j : ℝ)| := by
      rw [← coe_nnNorm, Pi.nnNorm_def, hj, coe_nnNorm, Int.norm_eq_abs]
    rw [hξj, sq_abs]
    exact Finset.single_le_sum (f := fun i : d ↦ (ξ i : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

private lemma one_add_norm_pow_le_sobolevWeight (k : ℕ) (ξ : d → ℤ) :
    (1 + ‖ξ‖) ^ k ≤ 2 ^ k * sobolevWeight d k ξ := by
  have hsum_nn : 0 ≤ 1 + ∑ i : d, (ξ i : ℝ) ^ 2 := by positivity
  have h1 : 1 + ‖ξ‖ ≤ 2 * sobolevWeight d 1 ξ := by
    have hsq : (1 + ‖ξ‖) ^ 2 ≤ (2 * sobolevWeight d 1 ξ) ^ 2 := by
      rw [mul_pow, sobolevWeight_sq, pow_one]
      nlinarith [norm_sq_le_sum_sq ξ, sq_nonneg (‖ξ‖ - 1)]
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg zero_le_two (sobolevWeight_pos d 1 ξ).le) hsq
  calc (1 + ‖ξ‖) ^ k
      ≤ (2 * sobolevWeight d 1 ξ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = 2 ^ k * sobolevWeight d k ξ := by
        rw [mul_pow, sobolevWeight_def, sobolevWeight_def, Nat.cast_one,
          ← Real.rpow_natCast ((1 + ∑ i : d, (ξ i : ℝ) ^ 2) ^ ((1 : ℝ) / 2)),
          ← Real.rpow_mul hsum_nn]
        congr 2; ring

/-- The Fourier coefficient sequence of a smooth function on the torus has rapid polynomial decay,
bounded explicitly by `2 ^ k * sobolevSeminorm d k f`. -/
theorem one_add_norm_pow_mul_norm_mFourierCoeff_le_sobolevSeminorm (f : SmoothTorus d) (k : ℕ)
    (ξ : d → ℤ) :
    (1 + ‖ξ‖) ^ k * ‖mFourierCoeff (f : UnitAddTorus d → ℂ) ξ‖ ≤
      2 ^ k * sobolevSeminorm d k f := by
  have hterm_sq : (sobolevWeight d k ξ * ‖mFourierCoeff (f : UnitAddTorus d → ℂ) ξ‖) ^ 2 ≤
      (sobolevSeminorm d k f) ^ 2 := by
    rw [sobolevSeminorm_sq, mul_pow, sobolevWeight_sq]
    exact (summable_sobolevSeminorm_term d k f).le_tsum ξ fun _ _ ↦ by positivity
  have hterm : sobolevWeight d k ξ * ‖mFourierCoeff (f : UnitAddTorus d → ℂ) ξ‖ ≤
      sobolevSeminorm d k f :=
    le_of_pow_le_pow_left₀ two_ne_zero (apply_nonneg _ _) hterm_sq
  calc (1 + ‖ξ‖) ^ k * ‖mFourierCoeff (f : UnitAddTorus d → ℂ) ξ‖
      ≤ (2 ^ k * sobolevWeight d k ξ) * ‖mFourierCoeff (f : UnitAddTorus d → ℂ) ξ‖ := by
        gcongr
        exact one_add_norm_pow_le_sobolevWeight k ξ
    _ = 2 ^ k * (sobolevWeight d k ξ * ‖mFourierCoeff (f : UnitAddTorus d → ℂ) ξ‖) := by ring
    _ ≤ 2 ^ k * sobolevSeminorm d k f := by gcongr

/-- The Fourier coefficient sequence `ξ ↦ mFourierCoeff f ξ` of a smooth function `f` on
`UnitAddTorus d` belongs to `RapidDecayLattice d`. -/
theorem mFourierCoeff_isRapidDecay (f : SmoothTorus d) :
    RapidDecayLattice.IsRapidDecay (fun ξ : d → ℤ ↦ mFourierCoeff (f : UnitAddTorus d → ℂ) ξ) :=
  fun k ↦ ⟨2 ^ k * sobolevSeminorm d k f,
    one_add_norm_pow_mul_norm_mFourierCoeff_le_sobolevSeminorm f k⟩

private lemma summable_rapidDecay_mFourier (c : RapidDecayLattice d) (z : UnitAddTorus d) :
    Summable fun ξ : d → ℤ ↦ c ξ • mFourier ξ z := by
  have h1 : Summable fun ξ : d → ℤ ↦ ‖c ξ‖ := by
    simpa using (RapidDecayLattice.isRapidDecay_iff_summable_rpow le_rfl).mp c.rapidDecay 0
  refine Summable.of_norm_bounded h1 fun ξ ↦ ?_
  rw [norm_smul, norm_mFourier_apply, mul_one]

/-- The Fourier synthesis series `z ↦ ∑' ξ, c ξ • mFourier ξ z` of a rapidly decreasing sequence
`c : RapidDecayLattice d` defines a smooth function on `UnitAddTorus d`. -/
theorem fourierSynth_mem_smoothFunctions (c : RapidDecayLattice d) :
    (fun z : UnitAddTorus d ↦ ∑' ξ : d → ℤ, c ξ • mFourier ξ z) ∈ smoothFunctions d := by
  refine tsum_smul_mFourier_mem_smoothFunctions_of_bounded fun k ↦ ?_
  refine ⟨RapidDecayLattice.supSeminorm d k c, fun ξ ↦ ?_⟩
  calc ‖ξ‖ ^ k * ‖c ξ‖
      ≤ (1 + ‖ξ‖) ^ k * ‖c ξ‖ := by gcongr; linarith [norm_nonneg ξ]
    _ ≤ RapidDecayLattice.supSeminorm d k c := RapidDecayLattice.le_supSeminorm d k c ξ

private lemma sobolevWeight_le_one_add_norm_pow (s : ℕ) (ξ : d → ℤ) :
    sobolevWeight d s ξ ≤ ((Fintype.card d + 1 : ℕ) : ℝ) ^ s * (1 + ‖ξ‖) ^ s := by
  have hsum_le : 1 + ∑ i : d, (ξ i : ℝ) ^ 2 ≤ ((Fintype.card d + 1 : ℕ) : ℝ) * (1 + ‖ξ‖) ^ 2 := by
    have hcoord (i : d) : (ξ i : ℝ) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      have hi : |(ξ i : ℝ)| ≤ ‖ξ‖ := by
        rw [← Int.norm_eq_abs]
        exact norm_le_pi_norm ξ i
      nlinarith [abs_nonneg (ξ i : ℝ), sq_abs (ξ i : ℝ)]
    have hfin : ∑ i : d, (ξ i : ℝ) ^ 2 ≤ (Fintype.card d : ℝ) * ‖ξ‖ ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by simp)
    have hsq : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
    have h1 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card d)]
  have hcard : (1 : ℝ) ≤ ((Fintype.card d + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (Fintype.card d)
  have hsq : (sobolevWeight d s ξ) ^ 2 ≤
      (((Fintype.card d + 1 : ℕ) : ℝ) ^ s * (1 + ‖ξ‖) ^ s) ^ 2 := by
    rw [sobolevWeight_sq, mul_pow, ← pow_mul, ← pow_mul, mul_comm s 2, pow_mul, pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ s
    have hcard_sq : ((Fintype.card d + 1 : ℕ) : ℝ) ≤ ((Fintype.card d + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard_sq (by positivity))
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

end Helpers

section Maps

variable (d : Type*) [Fintype d]

/-- The Fourier coefficient linear map `SmoothTorus d →ₗ[ℂ] RapidDecayLattice d`. -/
def fourierCoeffLM : SmoothTorus d →ₗ[ℂ] RapidDecayLattice d where
  toFun f := ⟨fun ξ ↦ mFourierCoeff (f : UnitAddTorus d → ℂ) ξ, mFourierCoeff_isRapidDecay f⟩
  map_add' f g := RapidDecayLattice.ext_of_forall fun ξ ↦
    mFourierCoeff_add f.integrable g.integrable ξ
  map_smul' c f := RapidDecayLattice.ext_of_forall fun ξ ↦
    mFourierCoeff_smul c (f : UnitAddTorus d → ℂ) ξ

/-- The Fourier coefficient map `SmoothTorus d →L[ℂ] RapidDecayLattice d` as a continuous
`ℂ`-linear map. -/
def fourierCoeffCLM : SmoothTorus d →L[ℂ] RapidDecayLattice d where
  toLinearMap := fourierCoeffLM d
  cont := (withSeminorms_sobolevSeminorm d).continuous_of_isBounded
    (RapidDecayLattice.withSeminorms_supSeminorm d) (fourierCoeffLM d) <|
    Seminorm.IsBounded.of_real fun k ↦ ⟨{k}, 2 ^ k, fun f ↦ by
      simp only [Finset.sup_singleton]
      exact (RapidDecayLattice.supSeminorm_le_iff d).mpr
        (one_add_norm_pow_mul_norm_mFourierCoeff_le_sobolevSeminorm f k)⟩

/-- Fourier synthesis linear map `RapidDecayLattice d →ₗ[ℂ] SmoothTorus d`, sending a rapidly
decreasing sequence `c` to the smooth function `z ↦ ∑' ξ, c ξ • mFourier ξ z`. -/
def fourierSynthLM : RapidDecayLattice d →ₗ[ℂ] SmoothTorus d where
  toFun c := ⟨fun z ↦ ∑' ξ : d → ℤ, c ξ • mFourier ξ z, fourierSynth_mem_smoothFunctions c⟩
  map_add' c₁ c₂ := SmoothTorus.ext_apply fun z ↦ by
    change (∑' ξ : d → ℤ, (c₁ ξ + c₂ ξ) • mFourier ξ z) =
      (∑' ξ : d → ℤ, c₁ ξ • mFourier ξ z) + (∑' ξ : d → ℤ, c₂ ξ • mFourier ξ z)
    simp_rw [add_smul]
    exact (summable_rapidDecay_mFourier c₁ z).tsum_add (summable_rapidDecay_mFourier c₂ z)
  map_smul' a c := SmoothTorus.ext_apply fun z ↦ by
    change (∑' ξ : d → ℤ, (a * c ξ) • mFourier ξ z) = a * ∑' ξ : d → ℤ, c ξ • mFourier ξ z
    simp_rw [smul_eq_mul, mul_assoc]
    exact tsum_mul_left

end Maps

section Equiv

variable {d : Type*} [Fintype d]

/-- Pointwise evaluation of `fourierCoeffLM`. -/
@[simp]
theorem fourierCoeffLM_apply (f : SmoothTorus d) (ξ : d → ℤ) :
    fourierCoeffLM d f ξ = mFourierCoeff (f : UnitAddTorus d → ℂ) ξ := by rfl

/-- Pointwise evaluation of `fourierCoeffCLM`. -/
@[simp]
theorem fourierCoeffCLM_apply (f : SmoothTorus d) (ξ : d → ℤ) :
    fourierCoeffCLM d f ξ = mFourierCoeff (f : UnitAddTorus d → ℂ) ξ := by rfl

/-- Pointwise evaluation of `fourierSynthLM`. -/
@[simp]
theorem fourierSynthLM_apply (c : RapidDecayLattice d) (z : UnitAddTorus d) :
    fourierSynthLM d c z = ∑' ξ : d → ℤ, c ξ • mFourier ξ z := by rfl

/-- Underlying linear map of `fourierCoeffCLM d`. -/
theorem fourierCoeffCLM_toLinearMap :
    (fourierCoeffCLM d).toLinearMap = fourierCoeffLM d := by rfl

/-- The Fourier coefficients of `fourierSynthLM d c` recover `c`. -/
@[simp]
theorem mFourierCoeff_fourierSynthLM (c : RapidDecayLattice d) (ξ : d → ℤ) :
    mFourierCoeff (fourierSynthLM d c : UnitAddTorus d → ℂ) ξ = c ξ := by
  have hsum : Summable fun n : d → ℤ ↦ ‖c n‖ := by
    simpa using (RapidDecayLattice.isRapidDecay_iff_summable_rpow le_rfl).mp c.rapidDecay 0
  exact mFourierCoeff_tsum_smul_mFourier hsum ξ

/-- Fourier synthesis followed by Fourier coefficients is the identity on `RapidDecayLattice d`. -/
@[simp]
theorem fourierCoeffLM_fourierSynthLM (c : RapidDecayLattice d) :
    fourierCoeffLM d (fourierSynthLM d c) = c :=
  RapidDecayLattice.ext_of_forall fun ξ ↦ mFourierCoeff_fourierSynthLM c ξ

/-- Fourier coefficients followed by Fourier synthesis is the identity on `SmoothTorus d`. -/
@[simp]
theorem fourierSynthLM_fourierCoeffLM (f : SmoothTorus d) :
    fourierSynthLM d (fourierCoeffLM d f) = f := by
  refine SmoothTorus.ext_apply fun z ↦ ?_
  rw [fourierSynthLM_apply]
  exact (Pi.hasSum.mp (hasSum_mFourierCoeff_smul_mFourier (SmoothTorus.smooth f)) z).tsum_eq

end Equiv

section ContinuousEquiv

variable (d : Type*) [Fintype d]

/-- The Fourier synthesis map `RapidDecayLattice d →L[ℂ] SmoothTorus d` as a continuous
`ℂ`-linear map. -/
def fourierSynthCLM : RapidDecayLattice d →L[ℂ] SmoothTorus d where
  toLinearMap := fourierSynthLM d
  cont := (RapidDecayLattice.withSeminorms_lpSeminorm d 2 (by simp)).continuous_of_isBounded
    (withSeminorms_sobolevSeminorm d) (fourierSynthLM d) <|
    Seminorm.IsBounded.of_real fun s ↦ by
      refine ⟨{s}, ((Fintype.card d + 1 : ℕ) : ℝ) ^ s, fun c ↦ ?_⟩
      simp only [Finset.sup_singleton]
      set C : ℝ := ((Fintype.card d + 1 : ℕ) : ℝ) ^ s
      have hC : 0 ≤ C := by positivity
      have hsq : (sobolevSeminorm d s (fourierSynthLM d c)) ^ 2 ≤
          (C * RapidDecayLattice.lpSeminorm d 2 (by simp) s c) ^ 2 := by
        rw [sobolevSeminorm_sq, mul_pow, RapidDecayLattice.lpSeminorm_eq_tsum_rpow]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hsum_rhs : Summable fun ξ : d → ℤ ↦ ((1 + ‖ξ‖) ^ s * ‖c ξ‖) ^ 2 := by
          simpa using (RapidDecayLattice.isRapidDecay_iff_summable_rpow
            (by norm_num : (1 : ℝ) ≤ 2)).mp c.rapidDecay s
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity),
          ← tsum_mul_left]
        refine (summable_sobolevSeminorm_term d s (fourierSynthLM d c)).tsum_le_tsum (fun ξ ↦ ?_)
          (hsum_rhs.mul_left (C ^ 2))
        rw [mFourierCoeff_fourierSynthLM, ← sobolevWeight_sq, ← mul_pow, ← mul_pow]
        have hle := mul_le_mul_of_nonneg_right (sobolevWeight_le_one_add_norm_pow s ξ)
          (norm_nonneg (c ξ))
        rw [mul_assoc] at hle
        exact pow_le_pow_left₀ (mul_nonneg (sobolevWeight_pos d s ξ).le (norm_nonneg _)) hle 2
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (apply_nonneg _ _)) hsq

/-- **Pontryagin–Fourier topological linear isomorphism $C^\infty(\mathbb{T}^d) \simeq_L
\mathcal{S}(\mathbb{Z}^d, \mathbb{C})$**: taking Fourier coefficients and Fourier synthesis form
mutually inverse continuous `ℂ`-linear equivalences between `SmoothTorus d` and
`RapidDecayLattice d`. -/
def fourierEquivRapidDecay : SmoothTorus d ≃L[ℂ] RapidDecayLattice d where
  toLinearMap := fourierCoeffLM d
  invFun := fourierSynthCLM d
  left_inv := fourierSynthLM_fourierCoeffLM
  right_inv := fourierCoeffLM_fourierSynthLM
  continuous_toFun := (fourierCoeffCLM d).continuous
  continuous_invFun := (fourierSynthCLM d).continuous

end ContinuousEquiv

section ContinuousEquivAPI

variable {d : Type*} [Fintype d]

/-- Pointwise evaluation of `fourierSynthCLM`. -/
@[simp]
theorem fourierSynthCLM_apply (c : RapidDecayLattice d) (z : UnitAddTorus d) :
    fourierSynthCLM d c z = ∑' ξ : d → ℤ, c ξ • mFourier ξ z := by rfl

/-- Underlying linear map of `fourierSynthCLM d`. -/
theorem fourierSynthCLM_toLinearMap :
    (fourierSynthCLM d).toLinearMap = fourierSynthLM d := by rfl

/-- The Fourier coefficients of `fourierSynthCLM d c` recover `c`. -/
@[simp]
theorem mFourierCoeff_fourierSynthCLM (c : RapidDecayLattice d) (ξ : d → ℤ) :
    mFourierCoeff (fourierSynthCLM d c : UnitAddTorus d → ℂ) ξ = c ξ :=
  mFourierCoeff_fourierSynthLM c ξ

/-- Continuous Fourier synthesis followed by continuous Fourier coefficients is the identity on
`RapidDecayLattice d`. -/
@[simp]
theorem fourierCoeffCLM_fourierSynthCLM (c : RapidDecayLattice d) :
    fourierCoeffCLM d (fourierSynthCLM d c) = c :=
  fourierCoeffLM_fourierSynthLM c

/-- Continuous Fourier coefficients followed by continuous Fourier synthesis is the identity on
`SmoothTorus d`. -/
@[simp]
theorem fourierSynthCLM_fourierCoeffCLM (f : SmoothTorus d) :
    fourierSynthCLM d (fourierCoeffCLM d f) = f :=
  fourierSynthLM_fourierCoeffLM f

/-- Pointwise evaluation of `fourierEquivRapidDecay`. -/
@[simp]
theorem fourierEquivRapidDecay_apply (f : SmoothTorus d) (ξ : d → ℤ) :
    fourierEquivRapidDecay d f ξ = mFourierCoeff (f : UnitAddTorus d → ℂ) ξ := by rfl

/-- Pointwise evaluation of `(fourierEquivRapidDecay d).symm`. -/
@[simp]
theorem fourierEquivRapidDecay_symm_apply (c : RapidDecayLattice d) (z : UnitAddTorus d) :
    (fourierEquivRapidDecay d).symm c z = ∑' ξ : d → ℤ, c ξ • mFourier ξ z := by rfl

/-- Forward continuous linear map underlying `fourierEquivRapidDecay d`. -/
theorem fourierEquivRapidDecay_toContinuousLinearMap :
    (fourierEquivRapidDecay d : SmoothTorus d →L[ℂ] RapidDecayLattice d) =
      fourierCoeffCLM d := by
  ext f ξ; rfl

/-- Inverse continuous linear map underlying `(fourierEquivRapidDecay d).symm`. -/
theorem fourierEquivRapidDecay_symm_toContinuousLinearMap :
    ((fourierEquivRapidDecay d).symm : RapidDecayLattice d →L[ℂ] SmoothTorus d) =
      fourierSynthCLM d := by
  ext c z; rfl

/-- `fourierEquivRapidDecay` maps each Fourier monomial `mFourierSmoothTorus ξ` to the canonical
point mass `RapidDecayLattice.delta ξ`. -/
@[simp]
theorem fourierEquivRapidDecay_mFourierSmoothTorus (ξ : d → ℤ) :
    fourierEquivRapidDecay d (mFourierSmoothTorus ξ) = RapidDecayLattice.delta ξ := by
  classical
  refine RapidDecayLattice.ext_of_forall fun η ↦ ?_
  rw [fourierEquivRapidDecay_apply, coe_mFourierSmoothTorus, mFourierCoeff_mFourier,
    RapidDecayLattice.delta_apply]
  by_cases h : η = ξ
  · subst h; simp
  · simp [h]

/-- `SmoothTorus d` is a complete uniform (Fréchet) space, transported from `RapidDecayLattice d`
along the continuous linear equivalence `fourierEquivRapidDecay d`. Kept as a `theorem` rather than
an `instance` to avoid duplicating the canonical `CompleteSpace` instance on
`SchwartzBruhat.SmoothTorus d`. -/
theorem instCompleteSpace : CompleteSpace (SmoothTorus d) := by
  let e := fourierEquivRapidDecay d
  have hlin : IsUniformInducing e :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := e.toLinearEquiv.toAddMonoidHom)
      e.toHomeomorph.isEmbedding.isInducing
  have hrange : Set.range e = Set.univ := e.surjective.range_eq
  exact (completeSpace_iff_isComplete_range hlin).mpr (hrange ▸ isComplete_univ)

end ContinuousEquivAPI

end FourierBridge

end PaperLib.UnitAddTorus.SmoothTorus
