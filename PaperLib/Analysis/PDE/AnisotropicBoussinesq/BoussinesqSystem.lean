module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Ladyzhenskaya
public import PaperLib.Analysis.Sobolev.PeriodicBox.PeriodicCalculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import PaperLib.Analysis.Sobolev.PeriodicBox.Compactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Anisotropic Boussinesq System on $\mathbb{T}^2$

This module extends the periodic box Sobolev calculus of
`PaperLib.Analysis.Sobolev.PeriodicBox.PeriodicCalculus` and `Ladyzhenskaya` with:

1. **$H^2$ bilinear Leibniz rule and divergence-free convective calculus**: the $H^2$ product
   Leibniz identity in $L^2(\Omega)$ via `mulH1ToL2`, the bilinear convective derivative
   `PaperLib.PeriodicBox.convectiveDeriv`, conservative divergence identity
   `u · ∇f = ∂₁(u₁ f) + ∂₂(u₂ f)`, and Fourier skew-symmetry
   `Re ⟪convectiveDeriv u f, inclusion f⟫ = 0` for real divergence-free `u`.
2. **Perturbation Boussinesq system on $\mathbb{T}^2 = [0, 2\pi]^2$**: admissible initial data
   `PaperLib.AnisotropicBoussinesq.IsAdmissibleBoussinesqInit`, global perturbation solutions
   `PaperLib.AnisotropicBoussinesq.IsGlobalBoussinesqSol`, and uniform stability/dissipation bounds
   `PaperLib.AnisotropicBoussinesq.HasUniformBoussinesqBounds`.
3. **Exact invariant properties and uniqueness (under standard Lean axioms)**:
   * Spatial mean sinusoidal oscillation and zero-mean preservation
     (`boussinesq_spatialMean_evolution`, `boussinesq_boxIntegral_evolution`,
     `boussinesq_zeroMean_preservation`).
   * Unconditional $L^2$ energy monotonicity (`ν ≥ 0`, `η ≥ 0`) and zero-equilibrium uniqueness
     (`boussinesq_l2_energy_identity`, `boussinesq_l2_energy_mono`,
     `boussinesq_zero_equilibrium_unique`).

## Main declarations

* Bilinear & differential calculus (`PaperLib.PeriodicBox`):
  `PaperLib.PeriodicBox.partialDerivSq`, `PaperLib.PeriodicBox.partialDeriv_mul_h2_coeff`,
  `PaperLib.PeriodicBox.inclusion_partialDeriv_mul_h2`, `PaperLib.PeriodicBox.convectiveDeriv`,
  `PaperLib.PeriodicBox.convectiveDeriv_eq_sum_partialDeriv`,
  `PaperLib.PeriodicBox.norm_convectiveDeriv_le`,
  `PaperLib.PeriodicBox.re_inner_convectiveDeriv_eq_zero`.
* Boussinesq formulations (`PaperLib.AnisotropicBoussinesq`):
  `PaperLib.AnisotropicBoussinesq.twoPiBox`,
  `PaperLib.AnisotropicBoussinesq.IsAdmissibleBoussinesqInit`,
  `PaperLib.AnisotropicBoussinesq.IsGlobalBoussinesqSol`,
  `PaperLib.AnisotropicBoussinesq.HasUniformBoussinesqBounds`.
* Mean evolution, energy monotonicity & uniqueness:
  `PaperLib.AnisotropicBoussinesq.boussinesq_spatialMean_evolution`,
  `PaperLib.AnisotropicBoussinesq.boussinesq_boxIntegral_evolution`,
  `PaperLib.AnisotropicBoussinesq.boussinesq_zeroMean_preservation`,
  `PaperLib.AnisotropicBoussinesq.boussinesq_l2_energy_identity`,
  `PaperLib.AnisotropicBoussinesq.boussinesq_l2_energy_mono`,
  `PaperLib.AnisotropicBoussinesq.boussinesq_zero_equilibrium_unique`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology _root_.PeriodicBox
open scoped ENNReal InnerProductSpace

namespace PaperLib.PeriodicBox

/-! ### 1. Second-Order Directional Derivatives and `H²` Bilinear Convection -/

section BilinearCalculus

/-- Second-order directional spectral derivative `∂_{jj} : H² →L[ℂ] H⁰`. -/
def partialDerivSq (L : Fin 2 → ℝ) (j : Fin 2) :
    PeriodicBoxSobolev L 2 →L[ℂ] PeriodicBoxSobolev L 0 :=
  (partialDeriv L j 0).comp
    ((PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp
      ((partialDeriv L j 1).comp (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2))))

theorem partialDerivSq_def (L : Fin 2 → ℝ) (j : Fin 2) (u : PeriodicBoxSobolev L 2) :
    partialDerivSq L j u =
      partialDeriv L j 0
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u))) := by
  rfl

@[simp, grind =] theorem partialDerivSq_coeff (L : Fin 2 → ℝ) (j : Fin 2)
    (u : PeriodicBoxSobolev L 2) (k : Fin 2 → ℤ) :
    (partialDerivSq L j u).coeff k = -((freq L k j : ℂ) ^ 2) * u.coeff k := by
  simp only [partialDerivSq_def, partialDeriv_coeff, inclusion_coeff]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc Complex.I * (freq L k j : ℂ) * (Complex.I * (freq L k j : ℂ) * u.coeff k)
    _ = (Complex.I * Complex.I) * (freq L k j : ℂ) ^ 2 * u.coeff k := by ring
    _ = -((freq L k j : ℂ) ^ 2) * u.coeff k := by rw [hI2]; ring

theorem norm_partialDerivSq_le (L : Fin 2 → ℝ) (j : Fin 2) (u : PeriodicBoxSobolev L 2) :
    ‖partialDerivSq L j u‖ ≤ ‖u‖ := by
  rw [partialDerivSq_def]
  exact (norm_partialDeriv_le L j 0 _).trans
    ((norm_inclusion_le _ _).trans
      ((norm_partialDeriv_le L j 1 _).trans (norm_inclusion_le _ u)))

theorem IsReal.partialDerivSq {L : Fin 2 → ℝ} {j : Fin 2} {u : PeriodicBoxSobolev L 2}
    (hu : IsReal u) : IsReal (partialDerivSq L j u) :=
  (((hu.inclusion _).partialDeriv).inclusion _).partialDeriv

theorem isZeroMean_partialDerivSq (L : Fin 2 → ℝ) (j : Fin 2) (u : PeriodicBoxSobolev L 2) :
    IsZeroMean (partialDerivSq L j u) :=
  isZeroMean_partialDeriv L j 0 _

/-- Integration-by-parts inner product identity `⟪∂_{jj} u, inclusion u⟫ = -‖∂_j u‖^2`. -/
theorem inner_partialDerivSq_eq_neg_norm_sq (L : Fin 2 → ℝ) (j : Fin 2)
    (u : PeriodicBoxSobolev L 2) :
    ⟪partialDerivSq L j u, PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) u⟫_ℂ =
      -((‖partialDeriv L j 0
          (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) u)‖ ^ 2 : ℝ) : ℂ) := by
  have hL := hasSum_inner (partialDerivSq L j u)
    (PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) u)
  have hR :=
    ((hasSum_norm_sq
      (partialDeriv L j 0 (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) u))).map
      Complex.ofRealHom Complex.continuous_ofReal).neg
  dsimp only [Function.comp_def] at hR
  have hEq :
      (fun k ↦ -(Complex.ofRealHom
        (boxVol L * (1 + freqSq L k) ^ (0 : ℝ) *
          ‖(partialDeriv L j 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) u)).coeff k‖ ^ 2))) =
      fun k ↦ ((boxVol L * (1 + freqSq L k) ^ (0 : ℝ) : ℝ) : ℂ) *
        starRingEnd ℂ ((partialDerivSq L j u).coeff k) *
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) u).coeff k := by
    ext k
    simp only [partialDerivSq_coeff, inclusion_coeff, partialDeriv_coeff,
      Complex.ofRealHom_eq_coe, Real.rpow_zero, mul_one, map_mul, map_neg, map_pow,
      Complex.conj_ofReal, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [← Complex.ofReal_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    push_cast; ring
  rw [hEq] at hR
  exact hL.unique hR

/-- `H²` product Leibniz identity on Fourier coefficients via `mulH1ToL2`. -/
theorem partialDeriv_mul_h2_coeff (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (j : Fin 2)
    (u v : PeriodicBoxSobolev L 2) (k : Fin 2 → ℤ) :
    (partialDeriv L j 1
        (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (mul (by norm_num : (2 : ℝ) / 2 < 2) u v))).coeff k =
      (mulH1ToL2 L hL
            (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u))
            (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) v) +
          mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)
            (partialDeriv L j 1
              (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) v))).coeff k := by
  have hs1 : (2 : ℝ) / 2 < 2 := by norm_num
  have hsum1 := summable_coeff_mul_sub_h1
    (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u))
    (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) v) k
  have hsum2 := summable_coeff_mul_sub_h1
    (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)
    (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) v)) k
  rw [add_coeff, mulH1ToL2_coeff, mulH1ToL2_coeff, ← hsum1.tsum_add hsum2, partialDeriv_coeff,
    inclusion_coeff, mul_coeff hs1 u v k, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hfreq : freq L k j = freq L m j + freq L (k - m) j := by rw [← freq_add, add_sub_cancel]
  simp only [partialDeriv_coeff, inclusion_coeff, hfreq, Complex.ofReal_add]
  ring

/-- `H²` product Leibniz identity in `L²(Ω)`: `∂_j(uv) = (∂_j u)v + u(∂_j v)`. -/
theorem inclusion_partialDeriv_mul_h2 (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (j : Fin 2)
    (u v : PeriodicBoxSobolev L 2) :
    PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (partialDeriv L j 1
          (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (mul (by norm_num : (2 : ℝ) / 2 < 2) u v))) =
      mulH1ToL2 L hL
          (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u))
          (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) v) +
        mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)
          (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) v)) := by
  ext k
  rw [inclusion_coeff, partialDeriv_mul_h2_coeff L hL j u v k]

/-- Convective derivative `u · ∇f = u₁ ∂₁f + u₂ ∂₂f` in `L²(Ω)` for `u ∈ H²(Ω)²`, `f ∈ H²(Ω)`. -/
def convectiveDeriv (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    (u : PeriodicVecField L 2) (f : PeriodicBoxSobolev L 2) : PeriodicBoxSobolev L 0 :=
  ∑ j : Fin 2, mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j))
    (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f))

theorem convectiveDeriv_def (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    (u : PeriodicVecField L 2) (f : PeriodicBoxSobolev L 2) :
    convectiveDeriv L hL u f =
      ∑ j : Fin 2, mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j))
        (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f)) := by
  rfl

@[simp, grind =] theorem convectiveDeriv_coeff (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    (u : PeriodicVecField L 2) (f : PeriodicBoxSobolev L 2) (k : Fin 2 → ℤ) :
    (convectiveDeriv L hL u f).coeff k = ∑ j : Fin 2, ∑' m : Fin 2 → ℤ,
      (u j).coeff m * (Complex.I * (freq L (k - m) j : ℂ) * f.coeff (k - m)) := by
  simp only [convectiveDeriv_def, sum_coeff, mulH1ToL2_coeff, inclusion_coeff, partialDeriv_coeff]

@[simp] theorem convectiveDeriv_zero_left (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    (f : PeriodicBoxSobolev L 2) : convectiveDeriv L hL 0 f = 0 := by
  ext k
  simp [convectiveDeriv_coeff, MulZeroClass.zero_mul]

@[simp] theorem convectiveDeriv_zero_right (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    (u : PeriodicVecField L 2) : convectiveDeriv L hL u 0 = 0 := by
  ext k
  simp [convectiveDeriv_coeff, MulZeroClass.mul_zero]

theorem IsReal.convectiveDeriv {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j)
    {u : PeriodicVecField L 2} {f : PeriodicBoxSobolev L 2}
    (hu : IsRealVec u) (hf : IsReal f) : IsReal (convectiveDeriv L hL u f) := by
  rw [convectiveDeriv_def, Fin.sum_univ_two]
  refine IsReal.add ?_ ?_
  · rw [isReal_def, conj_mulH1ToL2, (hu 0).inclusion _, (hf.inclusion _).partialDeriv]
  · rw [isReal_def, conj_mulH1ToL2, (hu 1).inclusion _, (hf.inclusion _).partialDeriv]

/-- Conservative divergence identity `u · ∇f = ∂₁(u₁ f) + ∂₂(u₂ f)` in `L²(Ω)` when `∇ · u = 0`. -/
theorem convectiveDeriv_eq_sum_partialDeriv (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    {u : PeriodicVecField L 2}
    (hdiv : IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u))
    (f : PeriodicBoxSobolev L 2) :
    convectiveDeriv L hL u f = ∑ j : Fin 2,
      PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (partialDeriv L j 1
          (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (mul (by norm_num : (2 : ℝ) / 2 < 2) (u j) f))) := by
  have hsum : (∑ j : Fin 2,
      mulH1ToL2 L hL
        (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (u j)))
        (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) f)) = 0 := by
    rw [Fin.sum_univ_two, ← ContinuousLinearMap.map_add₂]
    have hd : partialDeriv L 0 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (u 0)) +
        partialDeriv L 1 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (u 1)) = 0 := by
      rw [isDivFree_def, inclusionVec_apply, inclusionVec_apply] at hdiv
      exact hdiv
    rw [hd, map_zero, zero_apply]
  have hleib : ∑ j : Fin 2, PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (partialDeriv L j 1
        (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (mul (by norm_num : (2 : ℝ) / 2 < 2) (u j) f))) =
      (∑ j : Fin 2, mulH1ToL2 L hL
        (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) (u j)))
        (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) f)) + convectiveDeriv L hL u f := by
    simp_rw [inclusion_partialDeriv_mul_h2 L hL _ _ f, Finset.sum_add_distrib, convectiveDeriv_def]
  rw [hleib, hsum, zero_add]

theorem norm_convectiveDeriv_le (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    (u : PeriodicVecField L 2) (f : PeriodicBoxSobolev L 2) :
    ‖convectiveDeriv L hL u f‖ ≤ Real.sqrt 2 * ladyzhenskayaConst L * ‖u‖ * ‖f‖ := by
  have hj (j : Fin 2) :
      ‖mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j))
        (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f))‖ ≤
        ladyzhenskayaConst L * ‖u j‖ * ‖f‖ := by
    refine (norm_mulH1ToL2_le L hL _ _).trans ?_
    have hC := ladyzhenskayaConst_nonneg L
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_inclusion_le _ (u j)) hC)
      ((norm_partialDeriv_le L j 1 _).trans (norm_inclusion_le _ f)) (norm_nonneg _)
      (mul_nonneg hC (norm_nonneg _))
  have hsum_u : ‖u 0‖ + ‖u 1‖ ≤ Real.sqrt 2 * ‖u‖ := by
    have hsq : (‖u 0‖ + ‖u 1‖) ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      nlinarith [sq_nonneg (‖u 0‖ - ‖u 1‖)]
    exact (pow_le_pow_iff_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).1 hsq
  calc ‖convectiveDeriv L hL u f‖
    _ ≤ ‖mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u 0))
          (partialDeriv L 0 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f))‖ +
        ‖mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u 1))
          (partialDeriv L 1 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f))‖ := by
      rw [convectiveDeriv_def, Fin.sum_univ_two]; exact norm_add_le _ _
    _ ≤ ladyzhenskayaConst L * (‖u 0‖ + ‖u 1‖) * ‖f‖ := by
      linarith [hj 0, hj 1]
    _ ≤ Real.sqrt 2 * ladyzhenskayaConst L * ‖u‖ * ‖f‖ := by
      have hC := ladyzhenskayaConst_nonneg L
      calc ladyzhenskayaConst L * (‖u 0‖ + ‖u 1‖) * ‖f‖
        _ ≤ ladyzhenskayaConst L * (Real.sqrt 2 * ‖u‖) * ‖f‖ := by gcongr
        _ = Real.sqrt 2 * ladyzhenskayaConst L * ‖u‖ * ‖f‖ := by ring

private lemma summable_convective_prod (L : Fin 2 → ℝ) (j : Fin 2) (u : PeriodicVecField L 2)
    (f : PeriodicBoxSobolev L 2) :
    Summable fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
      ‖(u j).coeff p.1‖ *
        ‖(partialDeriv L j 1
          (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f)).coeff p.2‖ *
        ‖f.coeff (p.1 + p.2)‖ := by
  have hu1 : Summable fun n : Fin 2 → ℤ ↦ ‖(u j).coeff n‖ :=
    summable_norm_coeff (by norm_num : (2 : ℝ) / 2 < 2) (u j)
  have hsq_l2 (w : PeriodicBoxSobolev L 0) : Summable fun m : Fin 2 → ℤ ↦ ‖w.coeff m‖ ^ 2 := by
    have hV : 0 < boxVol L := boxVol_pos L
    refine ((hasSum_norm_sq w).summable.mul_left (boxVol L)⁻¹).congr fun m ↦ ?_
    simp [inv_mul_cancel_left₀ hV.ne']
  let df : PeriodicBoxSobolev L 0 :=
    PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f))
  let f0 : PeriodicBoxSobolev L 0 := PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) f
  have hdf : Summable fun m : Fin 2 → ℤ ↦ ‖df.coeff m‖ ^ 2 := hsq_l2 df
  have hf0 : Summable fun k : Fin 2 → ℤ ↦ ‖f0.coeff k‖ ^ 2 := hsq_l2 f0
  have hp1 : Summable fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦ ‖(u j).coeff p.1‖ * ‖df.coeff p.2‖ ^ 2 :=
    hu1.mul_of_nonneg hdf (fun _ ↦ norm_nonneg _) (fun _ ↦ sq_nonneg _)
  let σ : (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
    { toFun := fun p ↦ (p.1, p.1 + p.2)
      invFun := fun p ↦ (p.1, p.2 - p.1)
      left_inv := fun p ↦ Prod.ext rfl (add_sub_cancel_left p.1 p.2)
      right_inv := fun p ↦ Prod.ext rfl (add_sub_cancel p.1 p.2) }
  have hp2 : Summable fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
      ‖(u j).coeff p.1‖ * ‖f0.coeff (p.1 + p.2)‖ ^ 2 :=
    (σ.summable_iff).2
      (hu1.mul_of_nonneg hf0 (fun _ ↦ norm_nonneg _) (fun _ ↦ sq_nonneg _))
  refine ((hp1.add hp2).div_const 2).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
  have hnorm_df : ‖df.coeff p.2‖ =
      ‖(partialDeriv L j 1
        (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f)).coeff p.2‖ := by
    simp [df]
  have hnorm_f0 : ‖f0.coeff (p.1 + p.2)‖ = ‖f.coeff (p.1 + p.2)‖ := by simp [f0]
  rw [← hnorm_df, ← hnorm_f0]
  dsimp only
  nlinarith [norm_nonneg ((u j).coeff p.1), sq_nonneg (‖df.coeff p.2‖ - ‖f0.coeff (p.1 + p.2)‖)]

/-- Fourier skew-symmetry of divergence-free convection:
`Re ⟪convectiveDeriv u f, inclusion f⟫_{L²} = 0` when `IsRealVec u` and `IsDivFree u`. -/
theorem re_inner_convectiveDeriv_eq_zero (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j)
    {u : PeriodicVecField L 2} (hu_real : IsRealVec u)
    (hu_div : IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u))
    (f : PeriodicBoxSobolev L 2) :
    (⟪convectiveDeriv L hL u f,
      PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) f⟫_ℂ).re = 0 := by
  let f0 : PeriodicBoxSobolev L 0 := PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) f
  let df (j : Fin 2) : PeriodicBoxSobolev L 1 :=
    partialDeriv L j 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) f)
  let F (j : Fin 2) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℂ :=
    starRingEnd ℂ ((u j).coeff p.1) * starRingEnd ℂ ((df j).coeff p.2) * f.coeff (p.1 + p.2)
  let G (j : Fin 2) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℂ :=
    starRingEnd ℂ (f.coeff p.2) * ((u j).coeff (-p.1) * (df j).coeff (p.1 + p.2))
  have hF_sum (j : Fin 2) : Summable (F j) :=
    (summable_convective_prod L j u f).of_norm_bounded fun p ↦ by
      simp only [F, df, norm_mul, Complex.norm_conj]; exact le_of_eq (by ring)
  have hG_sum (j : Fin 2) : Summable (G j) := by
    let τ : (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
      { toFun := fun p ↦ (-p.1, p.1 + p.2)
        invFun := fun p ↦ (-p.1, p.1 + p.2)
        left_inv := fun p ↦ Prod.ext (neg_neg p.1) (neg_add_cancel_left p.1 p.2)
        right_inv := fun p ↦ Prod.ext (neg_neg p.1) (neg_add_cancel_left p.1 p.2) }
    have hbase := (τ.summable_iff).2 (summable_convective_prod L j u f)
    refine hbase.of_norm_bounded fun p ↦ ?_
    dsimp only [Function.comp_def, τ, Equiv.coe_fn_mk]
    rw [neg_add_cancel_left]
    simp only [G, df, norm_mul, Complex.norm_conj]
    exact le_of_eq (by ring)
  have hF_tsum (j : Fin 2) :
      (boxVol L : ℂ) * ∑' p, F j p =
        ⟪mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j)) (df j),
          f0⟫_ℂ := by
    have h1 := (hasSum_inner
      (mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j)) (df j)) f0).tsum_eq
    have hprod : ∑' p, F j p = ∑' k : Fin 2 → ℤ,
        starRingEnd ℂ
          ((mulH1ToL2 L hL
            (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j)) (df j)).coeff k) *
          f0.coeff k := by
      let σ : (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
        { toFun := fun p ↦ (p.2, p.1 - p.2)
          invFun := fun p ↦ (p.1 + p.2, p.1)
          left_inv := fun p ↦ Prod.ext (add_sub_cancel p.2 p.1) rfl
          right_inv := fun p ↦ Prod.ext rfl (add_sub_cancel_left p.1 p.2) }
      rw [← σ.tsum_eq (F j)]
      have hsum_σ := (σ.summable_iff).2 (hF_sum j)
      change ∑' c, ((F j) ∘ σ) c = _
      rw [hsum_σ.tsum_prod' (fun _ ↦ hsum_σ.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)]
      refine tsum_congr fun k ↦ ?_
      rw [mulH1ToL2_coeff, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      simp [F, σ, f0]
    rw [← h1, hprod, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [Real.rpow_zero, mul_one]; ring
  have hG_tsum (j : Fin 2) :
      (boxVol L : ℂ) * ∑' p, G j p =
        ⟪f0,
          mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j)) (df j)⟫_ℂ := by
    have h1 := (hasSum_inner f0
      (mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j)) (df j))).tsum_eq
    have hprod : ∑' p, G j p = ∑' m : Fin 2 → ℤ,
        starRingEnd ℂ (f0.coeff m) *
          (mulH1ToL2 L hL
            (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j)) (df j)).coeff m := by
      let σ : (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
        { toFun := fun p ↦ (-p.2, p.1)
          invFun := fun p ↦ (p.2, -p.1)
          left_inv := fun p ↦ Prod.ext rfl (neg_neg p.2)
          right_inv := fun p ↦ Prod.ext (neg_neg p.1) rfl }
      rw [← σ.tsum_eq (G j)]
      have hsum_σ := (σ.summable_iff).2 (hG_sum j)
      change ∑' c, ((G j) ∘ σ) c = _
      rw [hsum_σ.tsum_prod' (fun _ ↦ hsum_σ.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)]
      refine tsum_congr fun m ↦ ?_
      rw [mulH1ToL2_coeff, ← tsum_mul_left]
      refine tsum_congr fun r ↦ ?_
      simp [G, σ, f0, neg_add_eq_sub]
    rw [← h1, hprod, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [Real.rpow_zero, mul_one]; ring
  have hsum_zero : ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), ∑ j : Fin 2, (F j p + G j p) = 0 := by
    have hpt (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ∑ j : Fin 2, (F j p + G j p) = 0 := by
      have hreal (j : Fin 2) : (u j).coeff (-p.1) = starRingEnd ℂ ((u j).coeff p.1) :=
        (isReal_iff_coeff (u j)).1 (hu_real j) p.1
      have hdiv_conj : ∑ j : Fin 2,
          starRingEnd ℂ ((u j).coeff p.1) * (Complex.I * (freq L p.1 j : ℂ)) = 0 := by
        have hd := (isDivFree_iff_coeff (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u)).1
          hu_div p.1
        have hcd := congrArg (fun z : ℂ ↦ -(Complex.I * starRingEnd ℂ z)) hd
        simp only [map_add, map_mul, Complex.conj_ofReal, map_zero, inclusionVec_apply,
          inclusion_coeff, Fin.sum_univ_two] at hcd ⊢
        linear_combination -hcd
      have hterm (j : Fin 2) : F j p + G j p =
          (starRingEnd ℂ (f.coeff p.2) * f.coeff (p.1 + p.2)) *
            (starRingEnd ℂ ((u j).coeff p.1) * (Complex.I * (freq L p.1 j : ℂ))) := by
        have hfq : freq L (p.1 + p.2) j - freq L p.2 j = freq L p.1 j := by
          rw [freq_add]; ring
        simp only [F, G, df, partialDeriv_coeff, inclusion_coeff, hreal j, map_mul,
          Complex.conj_I, Complex.conj_ofReal]
        calc starRingEnd ℂ ((u j).coeff p.1) *
              (-Complex.I * (freq L p.2 j : ℂ) * starRingEnd ℂ (f.coeff p.2)) *
              f.coeff (p.1 + p.2) +
              starRingEnd ℂ (f.coeff p.2) *
                (starRingEnd ℂ ((u j).coeff p.1) *
                  (Complex.I * (freq L (p.1 + p.2) j : ℂ) * f.coeff (p.1 + p.2)))
          _ = (starRingEnd ℂ (f.coeff p.2) * f.coeff (p.1 + p.2)) *
                (starRingEnd ℂ ((u j).coeff p.1) *
                  (Complex.I * ((freq L (p.1 + p.2) j - freq L p.2 j : ℝ) : ℂ))) := by
            push_cast; ring
          _ = (starRingEnd ℂ (f.coeff p.2) * f.coeff (p.1 + p.2)) *
                (starRingEnd ℂ ((u j).coeff p.1) * (Complex.I * (freq L p.1 j : ℂ))) := by
            rw [hfq]
      simp only [hterm, ← Finset.mul_sum, hdiv_conj, MulZeroClass.mul_zero]
    simp_rw [hpt, tsum_zero]
  have htot : ⟪convectiveDeriv L hL u f, f0⟫_ℂ + ⟪f0, convectiveDeriv L hL u f⟫_ℂ = 0 := by
    have hsplit : ⟪convectiveDeriv L hL u f, f0⟫_ℂ + ⟪f0, convectiveDeriv L hL u f⟫_ℂ =
        (boxVol L : ℂ) * ∑ j : Fin 2, ∑' p, (F j p + G j p) := by
      rw [convectiveDeriv_def, sum_inner, inner_sum]
      change (∑ j : Fin 2,
          ⟪mulH1ToL2 L hL (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j)) (df j),
            f0⟫_ℂ) +
        (∑ j : Fin 2,
          ⟪f0, mulH1ToL2 L hL
            (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u j)) (df j)⟫_ℂ) = _
      simp_rw [← hF_tsum, ← hG_tsum, ← Finset.mul_sum, ← _root_.mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ((hF_sum j).tsum_add (hG_sum j)).symm
    rw [hsplit, ← Summable.tsum_finsetSum fun j _ ↦ (hF_sum j).add (hG_sum j), hsum_zero,
      MulZeroClass.mul_zero]
  have hre : 2 * (⟪convectiveDeriv L hL u f, f0⟫_ℂ).re = 0 := by
    have h := congrArg Complex.re htot
    rwa [Complex.add_re, Complex.zero_re, ← inner_conj_symm f0, Complex.conj_re, ← two_mul] at h
  linarith

end BilinearCalculus

end PaperLib.PeriodicBox

namespace PaperLib.AnisotropicBoussinesq

open _root_.PeriodicBox PaperLib.PeriodicBox

/-! ### 2. Perturbation Boussinesq System on $\mathbb{T}^2 = [0, 2\pi]^2$ -/

section Definitions

/-- Standard `2π × 2π` periodic box side lengths `(2π, 2π)`. -/
def twoPiBox : Fin 2 → ℝ := fun _ ↦ 2 * Real.pi

theorem twoPiBox_apply (j : Fin 2) : twoPiBox j = 2 * Real.pi := by rfl

theorem twoPiBox_pos (j : Fin 2) : 0 < twoPiBox j := by rw [twoPiBox_apply]; positivity

@[simp, grind =] theorem freq_twoPiBox (k : Fin 2 → ℤ) (j : Fin 2) :
    freq twoPiBox k j = (k j : ℝ) := by
  rw [freq_of_pos (twoPiBox_pos j) k, twoPiBox_apply]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]

@[simp, grind =] theorem freqSq_twoPiBox (k : Fin 2 → ℤ) :
    freqSq twoPiBox k = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
  rw [freqSq_def, Fin.sum_univ_two, freq_twoPiBox, freq_twoPiBox]

@[simp, grind =] theorem boxVol_twoPiBox : boxVol twoPiBox = (2 * Real.pi) ^ 2 := by
  simp only [boxVol_eq_prod twoPiBox_pos, Fin.prod_univ_two, twoPiBox_apply, sq]

/-- Pointwise Fourier synthesis `evalTwoPi u x` for `u : PeriodicBoxSobolev twoPiBox s`. -/
def evalTwoPi {s : ℝ} (u : PeriodicBoxSobolev twoPiBox s) (x : Fin 2 → ℝ) : ℂ :=
  ∑' k : Fin 2 → ℤ, u.coeff k * boxChar 0 twoPiBox k x

theorem evalTwoPi_def {s : ℝ} (u : PeriodicBoxSobolev twoPiBox s) (x : Fin 2 → ℝ) :
    evalTwoPi u x = ∑' k : Fin 2 → ℤ, u.coeff k * boxChar 0 twoPiBox k x := by rfl

theorem integral_evalTwoPi_eq {s : ℝ} (hs : (2 : ℝ) / 2 < s) (u : PeriodicBoxSobolev twoPiBox s) :
    ∫ x in boxDomain 0 twoPiBox, evalTwoPi u x = (boxVol twoPiBox : ℂ) * u.coeff 0 := by
  let L₀ : Fin 2 → ℝ := fun j ↦ twoPiBox j - (0 : Fin 2 → ℝ) j
  have hL : L₀ = twoPiBox := funext fun j ↦ sub_zero _
  let u₀ : PeriodicBoxSobolev L₀ s := ⟨u.coeff, by simpa only [hL] using u.memℓp⟩
  have h := integral_eval_eq_boxVol_mul_coeff_zero 0 twoPiBox twoPiBox_pos hs u₀
  have hev : (fun x ↦ eval 0 twoPiBox u₀ x) = evalTwoPi u := by
    ext x; rw [eval_def, evalTwoPi_def]
  rw [hev] at h
  have hvol : boxVol L₀ = boxVol twoPiBox := by rw [hL]
  have hcoef : u₀.coeff 0 = u.coeff 0 := rfl
  change ∫ x in boxDomain 0 twoPiBox, evalTwoPi u x = (boxVol L₀ : ℂ) * u₀.coeff 0 at h
  rw [h, hvol, hcoef]

theorem isZeroMean_iff_integral_eval_eq_zero_twoPi {s : ℝ} (hs : (2 : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev twoPiBox s) :
    IsZeroMean u ↔ ∫ x in boxDomain 0 twoPiBox, evalTwoPi u x = 0 := by
  rw [integral_evalTwoPi_eq hs u, mul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.2 (boxVol_pos _).ne'), isZeroMean_iff]

theorem isDivFree_inclusionVec_two_iff (u : PeriodicVecField twoPiBox 2) :
    IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u) ↔
      ∀ k : Fin 2 → ℤ, (k 0 : ℂ) * (u 0).coeff k + (k 1 : ℂ) * (u 1).coeff k = 0 := by
  rw [isDivFree_iff_coeff]
  simp only [inclusionVec_apply, inclusion_coeff, freq_twoPiBox, Complex.ofReal_intCast]

/-- `ε`-admissible initial data `(u₀, θ₀) ∈ H²(𝕋²)² × H²(𝕋²)` for the perturbation
anisotropic Boussinesq system: real-valued, divergence-free, zero spatial mean in all components,
and `‖u₀‖_{H²} + ‖θ₀‖_{H²} ≤ ε`. -/
@[expose] def IsAdmissibleBoussinesqInit (ε : ℝ) (u₀ : PeriodicVecField twoPiBox 2)
    (θ₀ : PeriodicBoxSobolev twoPiBox 2) : Prop :=
  IsRealVec u₀ ∧ IsReal θ₀ ∧
    IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u₀) ∧
    IsZeroMean (u₀ 0) ∧ IsZeroMean (u₀ 1) ∧ IsZeroMean θ₀ ∧ ‖u₀‖ + ‖θ₀‖ ≤ ε

theorem isAdmissibleBoussinesqInit_def (ε : ℝ) (u₀ : PeriodicVecField twoPiBox 2)
    (θ₀ : PeriodicBoxSobolev twoPiBox 2) :
    IsAdmissibleBoussinesqInit ε u₀ θ₀ ↔
      IsRealVec u₀ ∧ IsReal θ₀ ∧ IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u₀) ∧
        IsZeroMean (u₀ 0) ∧ IsZeroMean (u₀ 1) ∧ IsZeroMean θ₀ ∧ ‖u₀‖ + ‖θ₀‖ ≤ ε := Iff.rfl

@[grind =] theorem isAdmissibleBoussinesqInit_iff (ε : ℝ)
    (u₀ : PeriodicVecField twoPiBox 2) (θ₀ : PeriodicBoxSobolev twoPiBox 2) :
    IsAdmissibleBoussinesqInit ε u₀ θ₀ ↔
      IsRealVec u₀ ∧ IsReal θ₀ ∧ IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u₀) ∧
        IsZeroMean (u₀ 0) ∧ IsZeroMean (u₀ 1) ∧ IsZeroMean θ₀ ∧ ‖u₀‖ + ‖θ₀‖ ≤ ε := Iff.rfl

theorem IsAdmissibleBoussinesqInit.isRealVec {ε : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} (h : IsAdmissibleBoussinesqInit ε u₀ θ₀) :
    IsRealVec u₀ := h.1

theorem IsAdmissibleBoussinesqInit.isReal_θ {ε : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} (h : IsAdmissibleBoussinesqInit ε u₀ θ₀) :
    IsReal θ₀ := h.2.1

theorem IsAdmissibleBoussinesqInit.isDivFree {ε : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} (h : IsAdmissibleBoussinesqInit ε u₀ θ₀) :
    IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u₀) := h.2.2.1

theorem IsAdmissibleBoussinesqInit.isZeroMean_u₀ {ε : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} (h : IsAdmissibleBoussinesqInit ε u₀ θ₀) :
    IsZeroMean (u₀ 0) := h.2.2.2.1

theorem IsAdmissibleBoussinesqInit.isZeroMean_u₁ {ε : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} (h : IsAdmissibleBoussinesqInit ε u₀ θ₀) :
    IsZeroMean (u₀ 1) := h.2.2.2.2.1

theorem IsAdmissibleBoussinesqInit.isZeroMean_θ {ε : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} (h : IsAdmissibleBoussinesqInit ε u₀ θ₀) :
    IsZeroMean θ₀ := h.2.2.2.2.2.1

theorem IsAdmissibleBoussinesqInit.norm_add_le {ε : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} (h : IsAdmissibleBoussinesqInit ε u₀ θ₀) :
    ‖u₀‖ + ‖θ₀‖ ≤ ε := h.2.2.2.2.2.2

theorem isAdmissibleBoussinesqInit_zero {ε : ℝ} (hε : 0 ≤ ε) :
    IsAdmissibleBoussinesqInit ε (0 : PeriodicVecField twoPiBox 2) 0 := by
  refine ⟨isRealVec_zero, isReal_zero, ?_, isZeroMean_zero, isZeroMean_zero, isZeroMean_zero, ?_⟩
  · simp
  · simpa using hε

/-- Global perturbation solution `(u, θ)` of the 2D anisotropic Boussinesq system on `𝕋²` with
parameters `(ν, η)` and initial data `(u₀, θ₀)` in `L^∞(0, ∞; H²) ∩ ⋂_{0 ≤ s < 2} C([0, ∞); H^s)`
with weak time derivatives `∂_t(u, θ) ∈ L^∞(0, ∞; L²)` and real-valued pressure `p(t) ∈ H¹`. -/
@[expose] def IsGlobalBoussinesqSol (ν η : ℝ) (u₀ : PeriodicVecField twoPiBox 2)
    (θ₀ : PeriodicBoxSobolev twoPiBox 2) (u : ℝ → PeriodicVecField twoPiBox 2)
    (θ : ℝ → PeriodicBoxSobolev twoPiBox 2) : Prop :=
  u 0 = u₀ ∧ θ 0 = θ₀ ∧
    (∀ t ≥ 0, IsRealVec (u t) ∧ IsReal (θ t) ∧
      IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) (u t))) ∧
    MemLp u ∞ (volume.restrict (Ici 0)) ∧ MemLp θ ∞ (volume.restrict (Ici 0)) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ hs2 : s < 2,
      ContinuousOn (fun t ↦ inclusionVec hs2.le (u t)) (Ici 0) ∧
      ContinuousOn (fun t ↦ PeriodicBox.inclusion hs2.le (θ t)) (Ici 0)) ∧
    ∃ (du : ℝ → PeriodicVecField twoPiBox 0) (dθ : ℝ → PeriodicBoxSobolev twoPiBox 0)
      (p : ℝ → PeriodicBoxSobolev twoPiBox 1),
      MemLp du ∞ (volume.restrict (Ici 0)) ∧ MemLp dθ ∞ (volume.restrict (Ici 0)) ∧
        (∀ t ≥ 0, IsReal (p t)) ∧
        (∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
          inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (u t₂) -
              inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (u t₁) = ∫ τ in t₁..t₂, du τ ∧
          PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t₂) -
              PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t₁) = ∫ τ in t₁..t₂, dθ τ) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0),
          du t 0 + convectiveDeriv twoPiBox twoPiBox_pos (u t) (u t 0) =
            -(partialDeriv twoPiBox 0 0
                (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (p t))) +
              (ν : ℂ) • partialDerivSq twoPiBox 0 (u t 0) ∧
          du t 1 + convectiveDeriv twoPiBox twoPiBox_pos (u t) (u t 1) =
            -(partialDeriv twoPiBox 1 0
                (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (p t))) +
              (ν : ℂ) • partialDerivSq twoPiBox 0 (u t 1) +
              PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t) ∧
          dθ t + convectiveDeriv twoPiBox twoPiBox_pos (u t) (θ t) +
            PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u t 1) =
            (η : ℂ) • partialDerivSq twoPiBox 1 (θ t))

theorem isGlobalBoussinesqSol_def (ν η : ℝ) (u₀ : PeriodicVecField twoPiBox 2)
    (θ₀ : PeriodicBoxSobolev twoPiBox 2) (u : ℝ → PeriodicVecField twoPiBox 2)
    (θ : ℝ → PeriodicBoxSobolev twoPiBox 2) :
    IsGlobalBoussinesqSol ν η u₀ θ₀ u θ ↔
      u 0 = u₀ ∧ θ 0 = θ₀ ∧
        (∀ t ≥ 0, IsRealVec (u t) ∧ IsReal (θ t) ∧
          IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) (u t))) ∧
        MemLp u ∞ (volume.restrict (Ici 0)) ∧ MemLp θ ∞ (volume.restrict (Ici 0)) ∧
        (∀ s : ℝ, 0 ≤ s → ∀ hs2 : s < 2,
          ContinuousOn (fun t ↦ inclusionVec hs2.le (u t)) (Ici 0) ∧
          ContinuousOn (fun t ↦ PeriodicBox.inclusion hs2.le (θ t)) (Ici 0)) ∧
        ∃ (du : ℝ → PeriodicVecField twoPiBox 0) (dθ : ℝ → PeriodicBoxSobolev twoPiBox 0)
          (p : ℝ → PeriodicBoxSobolev twoPiBox 1),
          MemLp du ∞ (volume.restrict (Ici 0)) ∧ MemLp dθ ∞ (volume.restrict (Ici 0)) ∧
            (∀ t ≥ 0, IsReal (p t)) ∧
            (∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
              inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (u t₂) -
                  inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (u t₁) = ∫ τ in t₁..t₂, du τ ∧
              PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t₂) -
                  PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t₁) =
                ∫ τ in t₁..t₂, dθ τ) ∧
            (∀ᵐ t ∂volume.restrict (Ici 0),
              du t 0 + convectiveDeriv twoPiBox twoPiBox_pos (u t) (u t 0) =
                -(partialDeriv twoPiBox 0 0
                    (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (p t))) +
                  (ν : ℂ) • partialDerivSq twoPiBox 0 (u t 0) ∧
              du t 1 + convectiveDeriv twoPiBox twoPiBox_pos (u t) (u t 1) =
                -(partialDeriv twoPiBox 1 0
                    (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (p t))) +
                  (ν : ℂ) • partialDerivSq twoPiBox 0 (u t 1) +
                  PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t) ∧
              dθ t + convectiveDeriv twoPiBox twoPiBox_pos (u t) (θ t) +
                PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u t 1) =
                (η : ℂ) • partialDerivSq twoPiBox 1 (θ t)) := Iff.rfl

theorem IsGlobalBoussinesqSol.init_u {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (h : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ) :
    u 0 = u₀ := h.1

theorem IsGlobalBoussinesqSol.init_θ {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (h : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ) :
    θ 0 = θ₀ := h.2.1

theorem IsGlobalBoussinesqSol.isRealVec {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (h : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ)
    {t : ℝ} (ht : 0 ≤ t) : IsRealVec (u t) := (h.2.2.1 t ht).1

theorem IsGlobalBoussinesqSol.isReal_θ {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (h : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ)
    {t : ℝ} (ht : 0 ≤ t) : IsReal (θ t) := (h.2.2.1 t ht).2.1

theorem IsGlobalBoussinesqSol.isDivFree {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (h : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ)
    {t : ℝ} (ht : 0 ≤ t) : IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) (u t)) :=
  (h.2.2.1 t ht).2.2

theorem IsGlobalBoussinesqSol.memLp_u {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (h : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ) :
    MemLp u ∞ (volume.restrict (Ici 0)) := h.2.2.2.1

theorem IsGlobalBoussinesqSol.memLp_θ {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (h : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ) :
    MemLp θ ∞ (volume.restrict (Ici 0)) := h.2.2.2.2.1

theorem IsGlobalBoussinesqSol.continuousOn_u {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (h : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) :
    ContinuousOn (fun t ↦ inclusionVec hs2.le (u t)) (Ici 0) :=
  (h.2.2.2.2.2.1 s hs0 hs2).1

theorem IsGlobalBoussinesqSol.continuousOn_θ {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (h : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) :
    ContinuousOn (fun t ↦ PeriodicBox.inclusion hs2.le (θ t)) (Ici 0) :=
  (h.2.2.2.2.2.1 s hs0 hs2).2

/-- Uniform `H²` stability and integrable anisotropic/vertical-mean dissipation bounds
on `[0, ∞)`, with `HasPartialDerivIn` and `IntegrableOn` explicitly guarding every integrand. -/
@[expose] def HasUniformBoussinesqBounds (CStar Cnu ε ν η : ℝ)
    (u : ℝ → PeriodicVecField twoPiBox 2) (θ : ℝ → PeriodicBoxSobolev twoPiBox 2) : Prop :=
  (∀ t ≥ 0, ‖u t‖ + ‖θ t‖ ≤ CStar * ε) ∧
    (∀ᵐ t ∂volume.restrict (Ici 0),
      HasPartialDerivIn twoPiBox 0 2 (u t 0) ∧ HasPartialDerivIn twoPiBox 0 2 (u t 1) ∧
        HasPartialDerivIn twoPiBox 1 2 (θ t)) ∧
    IntegrableOn (fun t ↦
      ν * (partialDerivInNormSq twoPiBox 0 2 (u t 0) +
        partialDerivInNormSq twoPiBox 0 2 (u t 1)) +
      η * partialDerivInNormSq twoPiBox 1 2 (θ t)) (Ici 0) volume ∧
    (∫ t in Ici 0,
      (ν * (partialDerivInNormSq twoPiBox 0 2 (u t 0) +
        partialDerivInNormSq twoPiBox 0 2 (u t 1)) +
      η * partialDerivInNormSq twoPiBox 1 2 (θ t))) ≤ Cnu * ε ^ 2 ∧
    IntegrableOn (fun t ↦
      ‖partialDeriv twoPiBox 0 0
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (vertMean twoPiBox 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (θ t))))‖ ^ 2)
      (Ici 0) volume ∧
    (∫ t in Ici 0,
      ‖partialDeriv twoPiBox 0 0
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (vertMean twoPiBox 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (θ t))))‖ ^ 2) ≤
      Cnu * ε ^ 2

theorem hasUniformBoussinesqBounds_def (CStar Cnu ε ν η : ℝ)
    (u : ℝ → PeriodicVecField twoPiBox 2) (θ : ℝ → PeriodicBoxSobolev twoPiBox 2) :
    HasUniformBoussinesqBounds CStar Cnu ε ν η u θ ↔
      (∀ t ≥ 0, ‖u t‖ + ‖θ t‖ ≤ CStar * ε) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0),
          HasPartialDerivIn twoPiBox 0 2 (u t 0) ∧ HasPartialDerivIn twoPiBox 0 2 (u t 1) ∧
            HasPartialDerivIn twoPiBox 1 2 (θ t)) ∧
        IntegrableOn (fun t ↦
          ν * (partialDerivInNormSq twoPiBox 0 2 (u t 0) +
            partialDerivInNormSq twoPiBox 0 2 (u t 1)) +
          η * partialDerivInNormSq twoPiBox 1 2 (θ t)) (Ici 0) volume ∧
        (∫ t in Ici 0,
          (ν * (partialDerivInNormSq twoPiBox 0 2 (u t 0) +
            partialDerivInNormSq twoPiBox 0 2 (u t 1)) +
          η * partialDerivInNormSq twoPiBox 1 2 (θ t))) ≤ Cnu * ε ^ 2 ∧
        IntegrableOn (fun t ↦
          ‖partialDeriv twoPiBox 0 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
              (vertMean twoPiBox 1
                (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (θ t))))‖ ^ 2)
          (Ici 0) volume ∧
        (∫ t in Ici 0,
          ‖partialDeriv twoPiBox 0 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
              (vertMean twoPiBox 1
                (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (θ t))))‖ ^ 2) ≤
          Cnu * ε ^ 2 := Iff.rfl

theorem HasUniformBoussinesqBounds.norm_add_le {CStar Cnu ε ν η : ℝ}
    {u : ℝ → PeriodicVecField twoPiBox 2} {θ : ℝ → PeriodicBoxSobolev twoPiBox 2}
    (h : HasUniformBoussinesqBounds CStar Cnu ε ν η u θ) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ + ‖θ t‖ ≤ CStar * ε := h.1 t ht

theorem HasUniformBoussinesqBounds.ae_hasPartialDerivIn {CStar Cnu ε ν η : ℝ}
    {u : ℝ → PeriodicVecField twoPiBox 2} {θ : ℝ → PeriodicBoxSobolev twoPiBox 2}
    (h : HasUniformBoussinesqBounds CStar Cnu ε ν η u θ) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      HasPartialDerivIn twoPiBox 0 2 (u t 0) ∧ HasPartialDerivIn twoPiBox 0 2 (u t 1) ∧
        HasPartialDerivIn twoPiBox 1 2 (θ t) := h.2.1

theorem HasUniformBoussinesqBounds.integrableOn_dissip {CStar Cnu ε ν η : ℝ}
    {u : ℝ → PeriodicVecField twoPiBox 2} {θ : ℝ → PeriodicBoxSobolev twoPiBox 2}
    (h : HasUniformBoussinesqBounds CStar Cnu ε ν η u θ) :
    IntegrableOn (fun t ↦
      ν * (partialDerivInNormSq twoPiBox 0 2 (u t 0) +
        partialDerivInNormSq twoPiBox 0 2 (u t 1)) +
      η * partialDerivInNormSq twoPiBox 1 2 (θ t)) (Ici 0) volume := h.2.2.1

theorem HasUniformBoussinesqBounds.integral_dissip_le {CStar Cnu ε ν η : ℝ}
    {u : ℝ → PeriodicVecField twoPiBox 2} {θ : ℝ → PeriodicBoxSobolev twoPiBox 2}
    (h : HasUniformBoussinesqBounds CStar Cnu ε ν η u θ) :
    ∫ t in Ici 0,
      (ν * (partialDerivInNormSq twoPiBox 0 2 (u t 0) +
        partialDerivInNormSq twoPiBox 0 2 (u t 1)) +
      η * partialDerivInNormSq twoPiBox 1 2 (θ t)) ≤ Cnu * ε ^ 2 := h.2.2.2.1

theorem HasUniformBoussinesqBounds.integrableOn_vertMean {CStar Cnu ε ν η : ℝ}
    {u : ℝ → PeriodicVecField twoPiBox 2} {θ : ℝ → PeriodicBoxSobolev twoPiBox 2}
    (h : HasUniformBoussinesqBounds CStar Cnu ε ν η u θ) :
    IntegrableOn (fun t ↦
      ‖partialDeriv twoPiBox 0 0
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (vertMean twoPiBox 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (θ t))))‖ ^ 2)
      (Ici 0) volume := h.2.2.2.2.1

theorem HasUniformBoussinesqBounds.integral_vertMean_le {CStar Cnu ε ν η : ℝ}
    {u : ℝ → PeriodicVecField twoPiBox 2} {θ : ℝ → PeriodicBoxSobolev twoPiBox 2}
    (h : HasUniformBoussinesqBounds CStar Cnu ε ν η u θ) :
    ∫ t in Ici 0,
      ‖partialDeriv twoPiBox 0 0
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (vertMean twoPiBox 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (θ t))))‖ ^ 2 ≤
      Cnu * ε ^ 2 := h.2.2.2.2.2

end Definitions

/-! ### 3. Spatial Mean Evolution, Energy Monotonicity, and Uniqueness -/

section Helpers

private lemma intervalIntegrable_of_memLp_top_Ici {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₁ t₂ : ℝ} (hf : MemLp f ∞ (volume.restrict (Ici 0)))
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) : IntervalIntegrable f volume t₁ t₂ := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂]
  have hsub : Icc t₁ t₂ ⊆ Ici 0 := fun x hx ↦ ht₁.trans hx.1
  have hf_cc : MemLp f ∞ (volume.restrict (Icc t₁ t₂)) :=
    hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (volume.restrict (Icc t₁ t₂)) := ⟨by simp⟩
  exact hf_cc.integrable le_top

private lemma ae_restrict_Ioc_of_Ici {P : ℝ → Prop} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (hP : ∀ᵐ t ∂volume.restrict (Ici 0), P t) :
    ∀ᵐ t ∂volume.restrict (Ioc t₁ t₂), P t := by
  have hsub : Ioc t₁ t₂ ⊆ Ici 0 := fun x hx ↦ ht₁.trans hx.1.le
  exact ae_mono (Measure.restrict_mono hsub le_rfl) hP

private def realInnerBilin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ (⟪x, y⟫_ℂ).re
          map_add' := fun y₁ y₂ ↦ by rw [inner_add_right, Complex.add_re]
          map_smul' := fun c y ↦ by
            rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
            simp [Complex.mul_re] }
      map_add' := fun x₁ x₂ ↦ by
        ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_left,
          Complex.add_re]
      map_smul' := fun c x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
        simp [Complex.mul_re] }
    1 fun x y ↦ by
      rw [one_mul]
      exact (Complex.abs_re_le_norm ⟪x, y⟫_ℂ).trans (norm_inner_le_norm x y)

@[simp] private lemma realInnerBilin_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) : realInnerBilin x y = (⟪x, y⟫_ℂ).re := by rfl

private lemma realInnerBilin_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : realInnerBilin x y = realInnerBilin y x := by
  simp only [realInnerBilin_apply, ← inner_conj_symm x y, Complex.conj_re]

private lemma norm_sq_sub_eq_two_mul_intervalIntegral_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {g f : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t)
    (hg : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → g t₂ - g t₁ = ∫ τ in t₁..t₂, f τ) :
    ‖g t‖ ^ 2 - ‖g 0‖ ^ 2 = 2 * ∫ τ in (0 : ℝ)..t, (⟪f τ, g τ⟫_ℂ).re := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hfμ : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hf
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ realInnerBilin (f p.1) (f p.2)) (μ.prod μ) :=
    hfμ.op_fst_snd (by fun_prop) ⟨‖realInnerBilin‖, fun x y ↦ realInnerBilin.le_opNorm₂ x y⟩ hfμ
  have htri_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have htri_int : Integrable
      (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then realInnerBilin (f p.1) (f p.2) else 0) (μ.prod μ) :=
    (hprod_int.indicator htri_meas).congr
      (Eventually.of_forall fun p ↦ by simp [Set.indicator])
  have hdiag_null : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply hdiag_meas,
      lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_), lintegral_zero]
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    rw [hpre]; simp [μ]
  have hae_neq : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
    rwa [ae_iff, show {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} by ext; simp]
  have hsplit_ae :
      (fun p : ℝ × ℝ ↦
        (if p.2 ≤ p.1 then realInnerBilin (f p.1) (f p.2) else 0) +
        (if p.1 ≤ p.2 then realInnerBilin (f p.1) (f p.2) else 0)) =ᵐ[μ.prod μ]
      fun p : ℝ × ℝ ↦ realInnerBilin (f p.1) (f p.2) := by
    filter_upwards [hae_neq] with p hp
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · simp [hlt.le, not_le.2 hlt]
    · simp [hgt.le, not_le.2 hgt]
  let I : ℝ := ∫ p, (if p.2 ≤ p.1 then realInnerBilin (f p.1) (f p.2) else 0) ∂(μ.prod μ)
  have hswap : I = ∫ p, (if p.1 ≤ p.2 then realInnerBilin (f p.1) (f p.2) else 0) ∂(μ.prod μ) := by
    dsimp only [I]; rw [← integral_prod_swap]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
    split_ifs
    · exact realInnerBilin_symm _ _
    · rfl
  have htri_swap_int : Integrable
      (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then realInnerBilin (f p.1) (f p.2) else 0) (μ.prod μ) :=
    htri_int.swap.congr (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
      split_ifs
      · exact realInnerBilin_symm _ _
      · rfl)
  have h2I : 2 * I = ∫ p, realInnerBilin (f p.1) (f p.2) ∂(μ.prod μ) := by
    calc 2 * I = I + I := two_mul I
      _ = I + ∫ p, (if p.1 ≤ p.2 then realInnerBilin (f p.1) (f p.2) else 0) ∂(μ.prod μ) := by
        nth_rw 2 [hswap]
      _ = ∫ p, ((if p.2 ≤ p.1 then realInnerBilin (f p.1) (f p.2) else 0) +
            (if p.1 ≤ p.2 then realInnerBilin (f p.1) (f p.2) else 0)) ∂(μ.prod μ) :=
        (integral_add htri_int htri_swap_int).symm
      _ = ∫ p, realInnerBilin (f p.1) (f p.2) ∂(μ.prod μ) := integral_congr_ae hsplit_ae
  have hprod_norm : ∫ p, realInnerBilin (f p.1) (f p.2) ∂(μ.prod μ) = ‖g t - g 0‖ ^ 2 := by
    rw [integral_prod_bilin realInnerBilin hfμ hfμ, realInnerBilin_apply]
    have hgt : g t - g 0 = ∫ τ, f τ ∂μ := by
      simpa only [μ, intervalIntegral.integral_of_le ht] using hg le_rfl ht
    rw [← hgt, ← RCLike.re_to_complex (x := ⟪g t - g 0, g t - g 0⟫_ℂ), inner_self_eq_norm_sq]
  have hgτ_eq (τ : ℝ) (hτ : τ ∈ Ioc 0 t) :
      g τ - g 0 = ∫ s, (if s ≤ τ then f s else 0) ∂μ := by
    have h1 := hg le_rfl hτ.1.le
    rw [intervalIntegral.integral_of_le hτ.1.le] at h1
    have hsub : Ioc 0 τ = Iic τ ∩ Ioc 0 t := by
      ext s; simp only [mem_Ioc, mem_inter_iff, mem_Iic]; constructor
      · intro ⟨hs0, hsτ⟩; exact ⟨hsτ, hs0, hsτ.trans hτ.2⟩
      · intro ⟨hsτ, hs0, _⟩; exact ⟨hs0, hsτ⟩
    rw [h1, hsub, ← Measure.restrict_restrict measurableSet_Iic,
      ← integral_indicator measurableSet_Iic]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp [Set.indicator])
  have hint_y (τ : ℝ) (hτ : τ ∈ Ioc 0 t) :
      (∫ y, if (τ, y).2 ≤ (τ, y).1 then realInnerBilin (f (τ, y).1) (f (τ, y).2) else 0 ∂μ) =
        realInnerBilin (f τ) (g τ - g 0) := by
    have hmeas_y : Integrable (fun s ↦ if s ≤ τ then f s else 0) μ :=
      (hfμ.indicator (measurableSet_Iic (a := τ))).congr
        (Eventually.of_forall fun s ↦ by simp [Set.indicator])
    have hif :
        (fun y ↦ if (τ, y).2 ≤ (τ, y).1 then realInnerBilin (f (τ, y).1) (f (τ, y).2) else 0) =
          fun y ↦ realInnerBilin (f τ) (if y ≤ τ then f y else 0) := by
      ext y; dsimp only; split_ifs <;> simp
    rw [hif, (realInnerBilin (f τ)).integral_comp_comm hmeas_y, ← hgτ_eq τ hτ]
  have hI_iter : I = ∫ τ, realInnerBilin (f τ) (g τ - g 0) ∂μ := by
    dsimp only [I]; rw [integral_prod _ htri_int]
    exact setIntegral_congr_fun measurableSet_Ioc hint_y
  have hbase_int : Integrable (fun τ ↦ realInnerBilin (f τ) (g 0)) μ :=
    (realInnerBilin.flip (g 0)).integrable_comp hfμ
  have hdiff_int : Integrable (fun τ ↦ realInnerBilin (f τ) (g τ - g 0)) μ :=
    htri_int.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ hint_y τ hτ)
  have hsplit_main :
      ∫ τ in (0 : ℝ)..t, (⟪f τ, g τ⟫_ℂ).re = I + realInnerBilin (g t - g 0) (g 0) := by
    rw [intervalIntegral.integral_of_le ht]
    have hfull : (fun τ ↦ (⟪f τ, g τ⟫_ℂ).re) =
        fun τ ↦ realInnerBilin (f τ) (g τ - g 0) + realInnerBilin (f τ) (g 0) := by
      ext τ; rw [← realInnerBilin_apply, ← map_add, sub_add_cancel]
    rw [hfull, integral_add hdiff_int hbase_int, ← hI_iter]
    congr 1
    have hlin := (realInnerBilin.flip (g 0)).integral_comp_comm hfμ
    have hgt : g t - g 0 = ∫ τ, f τ ∂μ := by
      simpa only [μ, intervalIntegral.integral_of_le ht] using hg le_rfl ht
    simpa [ContinuousLinearMap.flip_apply, ← hgt] using hlin
  have halg : ‖g t‖ ^ 2 - ‖g 0‖ ^ 2 = ‖g t - g 0‖ ^ 2 + 2 * (⟪g t - g 0, g 0⟫_ℂ).re := by
    have hsq : ‖g t‖ ^ 2 = ‖(g t - g 0) + g 0‖ ^ 2 := by rw [sub_add_cancel]
    rw [hsq, @norm_add_sq ℂ]; simp only [RCLike.re_to_complex]; ring
  rw [halg, hsplit_main, _root_.mul_add, h2I, hprod_norm, realInnerBilin_apply]

private lemma intervalIntegrable_re_inner_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f g : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hg : ContinuousOn g (Ici 0)) :
    IntervalIntegrable (fun τ ↦ (⟪f τ, g τ⟫_ℂ).re) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hf ⊢
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono fun (x : ℝ) (hx : x ∈ Icc 0 t) ↦ hx.1)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)) :=
    (hg.mono fun (x : ℝ) (hx : x ∈ Ioc 0 t) ↦ hx.1.le).aestronglyMeasurable measurableSet_Ioc
  have hmeas : AEStronglyMeasurable (fun τ ↦ realInnerBilin (f τ) (g τ))
      (volume.restrict (Ioc 0 t)) :=
    (realInnerBilin (E := E)).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg_meas)
  refine (hf.norm.mul_const C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans <|
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC τ ⟨hτ.1.le, hτ.2⟩)
      (norm_nonneg _))

end Helpers

section MeanAndEnergy

private lemma inner_grad_eq_zero_of_isDivFree {L : Fin 2 → ℝ} (p : PeriodicBoxSobolev L 1)
    {u : PeriodicVecField L 2}
    (hu_div : IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u)) :
    ⟪partialDeriv L 0 0 (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) p),
        PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u 0)⟫_ℂ +
      ⟪partialDeriv L 1 0 (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) p),
        PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u 1)⟫_ℂ = 0 := by
  have h0 := hasSum_inner
    (partialDeriv L 0 0 (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) p))
    (PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u 0))
  have h1 := hasSum_inner
    (partialDeriv L 1 0 (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) p))
    (PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u 1))
  have hsum := h0.add h1
  let p1 := PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) p
  have hterm : ∀ k : Fin 2 → ℤ,
      ((boxVol L * (1 + freqSq L k) ^ (0 : ℝ) : ℝ) : ℂ) *
          starRingEnd ℂ ((partialDeriv L 0 0 p1).coeff k) *
          (PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u 0)).coeff k +
        ((boxVol L * (1 + freqSq L k) ^ (0 : ℝ) : ℝ) : ℂ) *
          starRingEnd ℂ ((partialDeriv L 1 0 p1).coeff k) *
          (PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u 1)).coeff k = 0 := by
    intro k
    have hd := (isDivFree_iff_coeff (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u)).1 hu_div k
    simp only [inclusionVec_apply, inclusion_coeff] at hd
    simp only [p1, inclusion_coeff, partialDeriv_coeff, Real.rpow_zero, mul_one, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    calc ((boxVol L : ℝ) : ℂ) * (-Complex.I * (freq L k 0 : ℂ) * starRingEnd ℂ (p.coeff k)) *
          (u 0).coeff k +
        ((boxVol L : ℝ) : ℂ) * (-Complex.I * (freq L k 1 : ℂ) * starRingEnd ℂ (p.coeff k)) *
          (u 1).coeff k
      _ = ((boxVol L : ℝ) : ℂ) * (-Complex.I * starRingEnd ℂ (p.coeff k)) *
          ((freq L k 0 : ℂ) * (u 0).coeff k + (freq L k 1 : ℂ) * (u 1).coeff k) := by ring
      _ = 0 := by rw [hd, MulZeroClass.mul_zero]
  rw [← hsum.tsum_eq, show (fun k ↦ _) = fun _ ↦ (0 : ℂ) from funext hterm, tsum_zero]

private lemma convectiveDeriv_coeff_zero {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j)
    {u : PeriodicVecField L 2} (hdiv : IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) u))
    (f : PeriodicBoxSobolev L 2) : (convectiveDeriv L hL u f).coeff 0 = 0 := by
  rw [convectiveDeriv_eq_sum_partialDeriv L hL hdiv f, Fin.sum_univ_two, add_coeff,
    inclusion_coeff, inclusion_coeff, partialDeriv_coeff_zero, partialDeriv_coeff_zero, add_zero]

/-- **Spatial mean evolution** (Fourier coefficient form): for any global perturbation solution
`(u, θ)` on `[0, ∞)`, `u₁` preserves its spatial mean while `(θ̂₀, û₂,₀)` rotate sinusoidally with
period `2π`. -/
theorem boussinesq_spatialMean_evolution {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (hsol : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ)
    {t : ℝ} (ht : 0 ≤ t) :
    (u t 0).coeff 0 = (u₀ 0).coeff 0 ∧
      (θ t).coeff 0 =
        (Real.cos t : ℂ) * θ₀.coeff 0 - (Real.sin t : ℂ) * (u₀ 1).coeff 0 ∧
      (u t 1).coeff 0 =
        (Real.sin t : ℂ) * θ₀.coeff 0 + (Real.cos t : ℂ) * (u₀ 1).coeff 0 := by
  rcases hsol with ⟨hu0, hθ0, hprop, _, _, hcont, du, dθ, p, hdu, hdθ, _, hweak, hpde⟩
  let m0 : ℝ → ℂ := fun τ ↦ (u τ 0).coeff 0
  let m1 : ℝ → ℂ := fun τ ↦ (u τ 1).coeff 0
  let mθ : ℝ → ℂ := fun τ ↦ (θ τ).coeff 0
  let dm0 : ℝ → ℂ := fun τ ↦ (du τ 0).coeff 0
  let dm1 : ℝ → ℂ := fun τ ↦ (du τ 1).coeff 0
  let dmθ : ℝ → ℂ := fun τ ↦ (dθ τ).coeff 0
  let eval0 : PeriodicBoxSobolev twoPiBox 0 →L[ℝ] ℂ :=
    (coeffCLM twoPiBox 0 0).restrictScalars ℝ
  let proj0 : PeriodicVecField twoPiBox 0 →L[ℝ] PeriodicBoxSobolev twoPiBox 0 :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 ↦ PeriodicBoxSobolev twoPiBox 0) 0).restrictScalars ℝ
  let proj1 : PeriodicVecField twoPiBox 0 →L[ℝ] PeriodicBoxSobolev twoPiBox 0 :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 ↦ PeriodicBoxSobolev twoPiBox 0) 1).restrictScalars ℝ
  let L0 : PeriodicVecField twoPiBox 0 →L[ℝ] ℂ := eval0.comp proj0
  let L1 : PeriodicVecField twoPiBox 0 →L[ℝ] ℂ := eval0.comp proj1
  have hdu_int {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
      IntervalIntegrable du volume t₁ t₂ :=
    intervalIntegrable_of_memLp_top_Ici hdu ht₁ ht₁₂
  have hdθ_int {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
      IntervalIntegrable dθ volume t₁ t₂ :=
    intervalIntegrable_of_memLp_top_Ici hdθ ht₁ ht₁₂
  have hm0_diff {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
      m0 t₂ - m0 t₁ = ∫ τ in t₁..t₂, dm0 τ := by
    have hc := congrArg L0 (hweak ht₁ ht₁₂).1
    rw [map_sub, ← L0.intervalIntegral_comp_comm (hdu_int ht₁ ht₁₂)] at hc
    simpa [m0, dm0, L0, eval0, proj0] using hc
  have hm1_diff {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
      m1 t₂ - m1 t₁ = ∫ τ in t₁..t₂, dm1 τ := by
    have hc := congrArg L1 (hweak ht₁ ht₁₂).1
    rw [map_sub, ← L1.intervalIntegral_comp_comm (hdu_int ht₁ ht₁₂)] at hc
    simpa [m1, dm1, L1, eval0, proj1] using hc
  have hmθ_diff {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
      mθ t₂ - mθ t₁ = ∫ τ in t₁..t₂, dmθ τ := by
    have hc := congrArg eval0 (hweak ht₁ ht₁₂).2
    rw [map_sub, ← eval0.intervalIntegral_comp_comm (hdθ_int ht₁ ht₁₂)] at hc
    simpa [mθ, dmθ, eval0] using hc
  have hae_eq : ∀ᵐ τ ∂volume.restrict (Ici 0),
      dm0 τ = 0 ∧ dm1 τ = mθ τ ∧ dmθ τ = -m1 τ := by
    filter_upwards [hpde, ae_restrict_mem measurableSet_Ici] with τ ⟨h0, h1, hθ⟩ hτ_mem
    have hdiv := (hprop τ hτ_mem).2.2
    have h0' := congrArg (fun w : PeriodicBoxSobolev twoPiBox 0 ↦ w.coeff 0) h0
    have h1' := congrArg (fun w : PeriodicBoxSobolev twoPiBox 0 ↦ w.coeff 0) h1
    have hθ' := congrArg (fun w : PeriodicBoxSobolev twoPiBox 0 ↦ w.coeff 0) hθ
    simp only [add_coeff, neg_coeff, smul_coeff, inclusion_coeff, partialDeriv_coeff_zero,
      partialDerivSq_coeff, freq_twoPiBox, neg_zero] at h0' h1' hθ'
    rw [convectiveDeriv_coeff_zero twoPiBox_pos hdiv] at h0' h1' hθ'
    exact ⟨by simpa [dm0] using h0', by simpa [dm1, mθ] using h1',
      eq_neg_of_add_eq_zero_left (by simpa [dmθ, m1] using hθ')⟩
  have hm0_const : m0 t = m0 0 := by
    have hdiff := hm0_diff le_rfl ht
    have hae := ae_restrict_Ioc_of_Ici (t₂ := t) le_rfl hae_eq
    rw [intervalIntegral.integral_of_le ht,
      integral_congr_ae (hae.mono fun τ h ↦ h.1), integral_zero] at hdiff
    exact sub_eq_zero.1 hdiff
  have hm0_res : (u t 0).coeff 0 = (u₀ 0).coeff 0 := by simpa [m0, hu0] using hm0_const
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hu0, hθ0]
  have hm1_cont : ContinuousOn m1 (Ici 0) :=
    ((eval0.comp proj1).continuous.comp_continuousOn (hcont 0 le_rfl (by norm_num)).1).congr
      fun _ _ ↦ by simp [m1, eval0, proj1]
  have hmθ_cont : ContinuousOn mθ (Ici 0) :=
    (eval0.continuous.comp_continuousOn (hcont 0 le_rfl (by norm_num)).2).congr
      fun _ _ ↦ by simp [mθ, eval0]
  let m1e : ℝ → ℂ := fun τ ↦ m1 (max 0 τ)
  let mθe : ℝ → ℂ := fun τ ↦ mθ (max 0 τ)
  have hm1e_cont : Continuous m1e :=
    hm1_cont.comp_continuous (continuous_const.max continuous_id) fun x ↦ le_max_left 0 x
  have hmθe_cont : Continuous mθe :=
    hmθ_cont.comp_continuous (continuous_const.max continuous_id) fun x ↦ le_max_left 0 x
  have hm1e_eq {τ : ℝ} (hτ : 0 ≤ τ) : m1e τ = m1 τ := by simp [m1e, hτ]
  have hmθe_eq {τ : ℝ} (hτ : 0 ≤ τ) : mθe τ = mθ τ := by simp [mθe, hτ]
  have hm1_deriv (τ : ℝ) (hτ : 0 < τ) : HasDerivAt m1e (mθe τ) τ := by
    have hev : (fun s ↦ m1e s) =ᶠ[𝓝 τ] fun s ↦ m1 0 + ∫ r in (0 : ℝ)..s, mθe r := by
      filter_upwards [Ioi_mem_nhds hτ] with s hs
      have hdiff := hm1_diff le_rfl hs.le
      have hae := (ae_restrict_Ioc_of_Ici (t₂ := s) le_rfl hae_eq).and
        (ae_restrict_mem measurableSet_Ioc)
      have hint_eq : ∫ r in (0 : ℝ)..s, dm1 r = ∫ r in (0 : ℝ)..s, mθe r := by
        rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
        exact integral_congr_ae (hae.mono fun r hr ↦ by rw [hr.1.2.1, hmθe_eq hr.2.1.le])
      rw [hint_eq] at hdiff
      rw [hm1e_eq hs.le]; exact eq_add_of_sub_eq' hdiff
    have hint : IntervalIntegrable mθe volume 0 τ := hmθe_cont.intervalIntegrable 0 τ
    have hd := (intervalIntegral.integral_hasDerivAt_right hint
      hmθe_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hmθe_cont.continuousAt).const_add
      (m1 0)
    exact hd.congr_of_eventuallyEq hev
  have hmθ_deriv (τ : ℝ) (hτ : 0 < τ) : HasDerivAt mθe (-m1e τ) τ := by
    have hev : (fun s ↦ mθe s) =ᶠ[𝓝 τ] fun s ↦ mθ 0 + ∫ r in (0 : ℝ)..s, -m1e r := by
      filter_upwards [Ioi_mem_nhds hτ] with s hs
      have hdiff := hmθ_diff le_rfl hs.le
      have hae := (ae_restrict_Ioc_of_Ici (t₂ := s) le_rfl hae_eq).and
        (ae_restrict_mem measurableSet_Ioc)
      have hint_eq : ∫ r in (0 : ℝ)..s, dmθ r = ∫ r in (0 : ℝ)..s, -m1e r := by
        rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
        exact integral_congr_ae
          (hae.mono fun r hr ↦ by dsimp only; rw [hr.1.2.2, hm1e_eq hr.2.1.le])
      rw [hint_eq] at hdiff
      rw [hmθe_eq hs.le]; exact eq_add_of_sub_eq' hdiff
    have hint : IntervalIntegrable (fun r ↦ -m1e r) volume 0 τ :=
      hm1e_cont.neg.intervalIntegrable 0 τ
    have hd := (intervalIntegral.integral_hasDerivAt_right hint
      hm1e_cont.neg.aestronglyMeasurable.stronglyMeasurableAtFilter
      hm1e_cont.neg.continuousAt).const_add (mθ 0)
    exact hd.congr_of_eventuallyEq hev
  let y1 : ℝ → ℂ := fun τ ↦ (Real.cos τ : ℂ) * mθe τ + (Real.sin τ : ℂ) * m1e τ
  let y2 : ℝ → ℂ := fun τ ↦ -(Real.sin τ : ℂ) * mθe τ + (Real.cos τ : ℂ) * m1e τ
  have hy1_cont : Continuous y1 :=
    (Complex.continuous_ofReal.comp Real.continuous_cos |>.mul hmθe_cont).add
      (Complex.continuous_ofReal.comp Real.continuous_sin |>.mul hm1e_cont)
  have hy2_cont : Continuous y2 :=
    ((Complex.continuous_ofReal.comp Real.continuous_sin).neg.mul hmθe_cont).add
      (Complex.continuous_ofReal.comp Real.continuous_cos |>.mul hm1e_cont)
  have hy_const {y : ℝ → ℂ} (hy_c : Continuous y) (hy_d : ∀ τ > 0, HasDerivAt y 0 τ) :
      y t = y 0 := by
    have hc : ∀ τ ∈ Ioi (0 : ℝ), y τ = y t := fun τ hτ ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun x hx ↦ (hy_d x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ (hy_d x hx).deriv) hτ ht_pos
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' <|
      eventually_mem_nhdsWithin.mono fun τ hτ ↦ (hc τ hτ).symm)
      (hy_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hy1_eq : y1 t = y1 0 := hy_const hy1_cont fun τ hτ ↦ by
    have hcos : HasDerivAt (fun s ↦ (Real.cos s : ℂ)) (-(Real.sin τ : ℂ)) τ := by
      simpa using (Real.hasDerivAt_cos τ).ofReal_comp
    convert (hcos.mul (hmθ_deriv τ hτ)).add
      ((Real.hasDerivAt_sin τ).ofReal_comp.mul (hm1_deriv τ hτ)) using 1; ring
  have hy2_eq : y2 t = y2 0 := hy_const hy2_cont fun τ hτ ↦ by
    have hcos : HasDerivAt (fun s ↦ (Real.cos s : ℂ)) (-(Real.sin τ : ℂ)) τ := by
      simpa using (Real.hasDerivAt_cos τ).ofReal_comp
    have hsin : HasDerivAt (fun s ↦ -(Real.sin s : ℂ)) (-(Real.cos τ : ℂ)) τ := by
      simpa using ((Real.hasDerivAt_sin τ).ofReal_comp).const_mul (-1 : ℂ)
    convert (hsin.mul (hmθ_deriv τ hτ)).add (hcos.mul (hm1_deriv τ hτ)) using 1; ring
  have hy1_val : (Real.cos t : ℂ) * mθ t + (Real.sin t : ℂ) * m1 t = θ₀.coeff 0 := by
    have h0' : y1 0 = θ₀.coeff 0 := by simp [y1, hmθe_eq le_rfl, mθ, hθ0]
    simpa [y1, hmθe_eq ht, hm1e_eq ht] using hy1_eq.trans h0'
  have hy2_val : -(Real.sin t : ℂ) * mθ t + (Real.cos t : ℂ) * m1 t = (u₀ 1).coeff 0 := by
    have h0' : y2 0 = (u₀ 1).coeff 0 := by simp [y2, hm1e_eq le_rfl, m1, hu0]
    simpa [y2, hmθe_eq ht, hm1e_eq ht] using hy2_eq.trans h0'
  have hsc : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  refine ⟨hm0_res, ?_, ?_⟩
  · change mθ t = (Real.cos t : ℂ) * θ₀.coeff 0 - (Real.sin t : ℂ) * (u₀ 1).coeff 0
    linear_combination (Real.cos t : ℂ) * hy1_val - (Real.sin t : ℂ) * hy2_val - mθ t * hsc
  · change m1 t = (Real.sin t : ℂ) * θ₀.coeff 0 + (Real.cos t : ℂ) * (u₀ 1).coeff 0
    linear_combination (Real.sin t : ℂ) * hy1_val + (Real.cos t : ℂ) * hy2_val - m1 t * hsc

/-- **Spatial mean evolution** (physical box-integral form) on `boxDomain 0 twoPiBox`. -/
theorem boussinesq_boxIntegral_evolution {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (hsol : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in boxDomain 0 twoPiBox, evalTwoPi (u t 0) x =
        ∫ x in boxDomain 0 twoPiBox, evalTwoPi (u₀ 0) x ∧
      ∫ x in boxDomain 0 twoPiBox, evalTwoPi (θ t) x =
        (Real.cos t : ℂ) * (∫ x in boxDomain 0 twoPiBox, evalTwoPi θ₀ x) -
          (Real.sin t : ℂ) * (∫ x in boxDomain 0 twoPiBox, evalTwoPi (u₀ 1) x) ∧
      ∫ x in boxDomain 0 twoPiBox, evalTwoPi (u t 1) x =
        (Real.sin t : ℂ) * (∫ x in boxDomain 0 twoPiBox, evalTwoPi θ₀ x) +
          (Real.cos t : ℂ) * (∫ x in boxDomain 0 twoPiBox, evalTwoPi (u₀ 1) x) := by
  have hs : (2 : ℝ) / 2 < 2 := by norm_num
  obtain ⟨h0, hθ, h1⟩ := boussinesq_spatialMean_evolution hsol ht
  simp only [integral_evalTwoPi_eq hs]
  refine ⟨by rw [h0], ?_, ?_⟩
  · rw [hθ]; ring
  · rw [h1]; ring

/-- **Zero-mean preservation**: if all initial spatial means vanish, then `IsZeroMean (u t 0)`,
`IsZeroMean (u t 1)`, `IsZeroMean (θ t)`, and `horizMean twoPiBox 2 (u t 1) = 0` for all `t ≥ 0`. -/
theorem boussinesq_zeroMean_preservation {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (hsol : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ)
    (hz0 : IsZeroMean (u₀ 0)) (hz1 : IsZeroMean (u₀ 1)) (hzθ : IsZeroMean θ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    IsZeroMean (u t 0) ∧ IsZeroMean (u t 1) ∧ IsZeroMean (θ t) ∧
      horizMean twoPiBox 2 (u t 1) = 0 := by
  obtain ⟨h0, hθ, h1⟩ := boussinesq_spatialMean_evolution hsol ht
  rw [isZeroMean_iff] at hz0 hz1 hzθ
  have hzm0 : IsZeroMean (u t 0) := by rw [isZeroMean_iff, h0, hz0]
  have hzm1 : IsZeroMean (u t 1) := by rw [isZeroMean_iff, h1, hz1, hzθ]; simp
  have hzmθ : IsZeroMean (θ t) := by rw [isZeroMean_iff, hθ, hz1, hzθ]; simp
  have hbar : horizMean twoPiBox 2 (u t 1) = 0 := by
    have hdiv := (isDivFree_inclusionVec_two_iff (u t)).1 (hsol.isDivFree ht)
    ext k
    rw [horizMean_coeff, zero_coeff]
    split_ifs with hk0
    · by_cases hk1 : k 1 = 0
      · have hk : k = 0 := funext fun j ↦ by fin_cases j <;> assumption
        rw [hk]; exact hzm1
      · have hd := hdiv k
        simp [hk0] at hd
        exact hd.resolve_left hk1
    · rfl
  exact ⟨hzm0, hzm1, hzmθ, hbar⟩

/-- Exact $L^2$ energy identity on `[0, t]` for global perturbation Boussinesq solutions:
buoyancy, convective, and pressure terms cancel, leaving only horizontal velocity and vertical
thermal dissipation. -/
theorem boussinesq_l2_energy_identity {ν η : ℝ} {u₀ : PeriodicVecField twoPiBox 2}
    {θ₀ : PeriodicBoxSobolev twoPiBox 2} {u : ℝ → PeriodicVecField twoPiBox 2}
    {θ : ℝ → PeriodicBoxSobolev twoPiBox 2} (hsol : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (u t)‖ ^ 2 +
        ‖PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t)‖ ^ 2 =
      ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 2) u₀‖ ^ 2 +
        ‖PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) θ₀‖ ^ 2 -
        2 * ∫ τ in (0 : ℝ)..t,
          (ν * (‖partialDeriv twoPiBox 0 0
              (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (u τ 0))‖ ^ 2 +
            ‖partialDeriv twoPiBox 0 0
              (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (u τ 1))‖ ^ 2) +
          η * ‖partialDeriv twoPiBox 1 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (θ τ))‖ ^ 2) := by
  rcases hsol with ⟨hu0, hθ0, hprop, _, _, hcont, du, dθ, p, hdu, hdθ, _, hweak, hpde⟩
  let g0 : ℝ → PeriodicBoxSobolev twoPiBox 0 := fun τ ↦
    PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u τ 0)
  let g1 : ℝ → PeriodicBoxSobolev twoPiBox 0 := fun τ ↦
    PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u τ 1)
  let gθ : ℝ → PeriodicBoxSobolev twoPiBox 0 := fun τ ↦
    PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ τ)
  let proj0 : PeriodicVecField twoPiBox 0 →L[ℝ] PeriodicBoxSobolev twoPiBox 0 :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 ↦ PeriodicBoxSobolev twoPiBox 0) 0).restrictScalars ℝ
  let proj1 : PeriodicVecField twoPiBox 0 →L[ℝ] PeriodicBoxSobolev twoPiBox 0 :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 ↦ PeriodicBoxSobolev twoPiBox 0) 1).restrictScalars ℝ
  have hdu_int : IntervalIntegrable du volume 0 t :=
    intervalIntegrable_of_memLp_top_Ici hdu le_rfl ht
  have hdθ_int : IntervalIntegrable dθ volume 0 t :=
    intervalIntegrable_of_memLp_top_Ici hdθ le_rfl ht
  have hdu0_int : IntervalIntegrable (fun τ ↦ du τ 0) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 <|
      proj0.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hdu_int)
  have hdu1_int : IntervalIntegrable (fun τ ↦ du τ 1) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 <|
      proj1.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hdu_int)
  have hg0_weak : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
      g0 t₂ - g0 t₁ = ∫ τ in t₁..t₂, du τ 0 := fun t₁ t₂ ht₁ ht₁₂ ↦ by
    have hc := congrArg proj0 (hweak ht₁ ht₁₂).1
    rw [map_sub, ← proj0.intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_top_Ici hdu ht₁ ht₁₂)] at hc
    simpa [g0, proj0] using hc
  have hg1_weak : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
      g1 t₂ - g1 t₁ = ∫ τ in t₁..t₂, du τ 1 := fun t₁ t₂ ht₁ ht₁₂ ↦ by
    have hc := congrArg proj1 (hweak ht₁ ht₁₂).1
    rw [map_sub, ← proj1.intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_top_Ici hdu ht₁ ht₁₂)] at hc
    simpa [g1, proj1] using hc
  have hgθ_weak : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
      gθ t₂ - gθ t₁ = ∫ τ in t₁..t₂, dθ τ := fun t₁ t₂ ht₁ ht₁₂ ↦ (hweak ht₁ ht₁₂).2
  have he0 := norm_sq_sub_eq_two_mul_intervalIntegral_inner ht hdu0_int hg0_weak
  have he1 := norm_sq_sub_eq_two_mul_intervalIntegral_inner ht hdu1_int hg1_weak
  have heθ := norm_sq_sub_eq_two_mul_intervalIntegral_inner ht hdθ_int hgθ_weak
  have hae_sum : ∀ᵐ τ ∂volume.restrict (Ioc 0 t),
      (⟪du τ 0, g0 τ⟫_ℂ).re + (⟪du τ 1, g1 τ⟫_ℂ).re + (⟪dθ τ, gθ τ⟫_ℂ).re =
        -(ν * (‖partialDeriv twoPiBox 0 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (u τ 0))‖ ^ 2 +
          ‖partialDeriv twoPiBox 0 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (u τ 1))‖ ^ 2) +
          η * ‖partialDeriv twoPiBox 1 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (θ τ))‖ ^ 2) := by
    filter_upwards [ae_restrict_Ioc_of_Ici le_rfl hpde,
      ae_restrict_mem measurableSet_Ioc] with τ ⟨h0, h1, hθ⟩ hτ
    have hτ0 : 0 ≤ τ := hτ.1.le
    have hu_real := (hprop τ hτ0).1
    have hu_div := (hprop τ hτ0).2.2
    have hconv0 := re_inner_convectiveDeriv_eq_zero twoPiBox twoPiBox_pos hu_real hu_div (u τ 0)
    have hconv1 := re_inner_convectiveDeriv_eq_zero twoPiBox twoPiBox_pos hu_real hu_div (u τ 1)
    have hconvθ := re_inner_convectiveDeriv_eq_zero twoPiBox twoPiBox_pos hu_real hu_div (θ τ)
    have hgrad := inner_grad_eq_zero_of_isDivFree (p τ) hu_div
    let p1 : PeriodicBoxSobolev twoPiBox (0 + 1) :=
      PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (p τ)
    have h0_eq : du τ 0 = -(convectiveDeriv twoPiBox twoPiBox_pos (u τ) (u τ 0)) -
        partialDeriv twoPiBox 0 0 p1 + (ν : ℂ) • partialDerivSq twoPiBox 0 (u τ 0) :=
      (eq_sub_iff_add_eq.2 h0).trans (by dsimp only [p1]; abel)
    have h1_eq : du τ 1 = -(convectiveDeriv twoPiBox twoPiBox_pos (u τ) (u τ 1)) -
        partialDeriv twoPiBox 1 0 p1 + (ν : ℂ) • partialDerivSq twoPiBox 0 (u τ 1) +
        gθ τ :=
      (eq_sub_iff_add_eq.2 h1).trans (by dsimp only [p1, gθ]; abel)
    have hθ_eq : dθ τ = -(convectiveDeriv twoPiBox twoPiBox_pos (u τ) (θ τ)) - g1 τ +
        (η : ℂ) • partialDerivSq twoPiBox 1 (θ τ) := by
      calc dθ τ = (dθ τ + convectiveDeriv twoPiBox twoPiBox_pos (u τ) (θ τ) + g1 τ) -
            convectiveDeriv twoPiBox twoPiBox_pos (u τ) (θ τ) - g1 τ := by abel
        _ = _ := by dsimp only [g1]; rw [hθ]; abel
    have hre0 : (⟪du τ 0, g0 τ⟫_ℂ).re =
        -(⟪partialDeriv twoPiBox 0 0 p1, g0 τ⟫_ℂ).re -
          ν * ‖partialDeriv twoPiBox 0 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (u τ 0))‖ ^ 2 := by
      rw [h0_eq, inner_add_left, inner_sub_left, inner_neg_left, inner_smul_left,
        Complex.conj_ofReal, inner_partialDerivSq_eq_neg_norm_sq]
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, MulZeroClass.zero_mul, sub_zero]
      rw [show (⟪convectiveDeriv twoPiBox twoPiBox_pos (u τ) (u τ 0), g0 τ⟫_ℂ).re = 0
        from hconv0]
      ring
    have hre1 : (⟪du τ 1, g1 τ⟫_ℂ).re =
        -(⟪partialDeriv twoPiBox 1 0 p1, g1 τ⟫_ℂ).re -
          ν * ‖partialDeriv twoPiBox 0 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (u τ 1))‖ ^ 2 +
          (⟪gθ τ, g1 τ⟫_ℂ).re := by
      rw [h1_eq, inner_add_left, inner_add_left, inner_sub_left, inner_neg_left,
        inner_smul_left, Complex.conj_ofReal, inner_partialDerivSq_eq_neg_norm_sq]
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, MulZeroClass.zero_mul, sub_zero]
      rw [show (⟪convectiveDeriv twoPiBox twoPiBox_pos (u τ) (u τ 1), g1 τ⟫_ℂ).re = 0
        from hconv1]
      ring
    have hreθ : (⟪dθ τ, gθ τ⟫_ℂ).re =
        -(⟪g1 τ, gθ τ⟫_ℂ).re -
          η * ‖partialDeriv twoPiBox 1 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (θ τ))‖ ^ 2 := by
      rw [hθ_eq, inner_add_left, inner_sub_left, inner_neg_left,
        inner_smul_left, Complex.conj_ofReal, inner_partialDerivSq_eq_neg_norm_sq]
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, MulZeroClass.zero_mul, sub_zero]
      rw [show (⟪convectiveDeriv twoPiBox twoPiBox_pos (u τ) (θ τ), gθ τ⟫_ℂ).re = 0
        from hconvθ]
      ring
    have hgrad_re : (⟪partialDeriv twoPiBox 0 0 p1, g0 τ⟫_ℂ).re +
        (⟪partialDeriv twoPiBox 1 0 p1, g1 τ⟫_ℂ).re = 0 := by
      change (⟪partialDeriv twoPiBox 0 0 p1, g0 τ⟫_ℂ +
        ⟪partialDeriv twoPiBox 1 0 p1, g1 τ⟫_ℂ).re = 0
      rw [hgrad, Complex.zero_re]
    have hbuoy : (⟪gθ τ, g1 τ⟫_ℂ).re - (⟪g1 τ, gθ τ⟫_ℂ).re = 0 := by
      rw [← inner_conj_symm (g1 τ) (gθ τ), Complex.conj_re, sub_self]
    rw [hre0, hre1, hreθ]
    linear_combination -hgrad_re + hbuoy
  have hcont_g0 : ContinuousOn g0 (Ici 0) :=
    (proj0.continuous.comp_continuousOn (hcont 0 le_rfl (by norm_num)).1).congr fun _ _ ↦
      (inclusionVec_apply _ _ _).symm
  have hcont_g1 : ContinuousOn g1 (Ici 0) :=
    (proj1.continuous.comp_continuousOn (hcont 0 le_rfl (by norm_num)).1).congr fun _ _ ↦
      (inclusionVec_apply _ _ _).symm
  have hcont_gθ : ContinuousOn gθ (Ici 0) := (hcont 0 le_rfl (by norm_num)).2
  have hi0 := intervalIntegrable_re_inner_of_continuousOn ht hdu0_int hcont_g0
  have hi1 := intervalIntegrable_re_inner_of_continuousOn ht hdu1_int hcont_g1
  have hiθ := intervalIntegrable_re_inner_of_continuousOn ht hdθ_int hcont_gθ
  have hsum_int :
      (∫ τ in (0 : ℝ)..t, (⟪du τ 0, g0 τ⟫_ℂ).re) +
          (∫ τ in (0 : ℝ)..t, (⟪du τ 1, g1 τ⟫_ℂ).re) +
          (∫ τ in (0 : ℝ)..t, (⟪dθ τ, gθ τ⟫_ℂ).re) =
        -(∫ τ in (0 : ℝ)..t,
          (ν * (‖partialDeriv twoPiBox 0 0
              (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (u τ 0))‖ ^ 2 +
            ‖partialDeriv twoPiBox 0 0
              (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (u τ 1))‖ ^ 2) +
          η * ‖partialDeriv twoPiBox 1 0
            (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (θ τ))‖ ^ 2)) := by
    rw [← intervalIntegral.integral_add hi0 hi1, ← intervalIntegral.integral_add (hi0.add hi1) hiθ,
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le ht]
    exact integral_congr_ae (hae_sum.mono fun τ hτ ↦ by simpa using hτ)
  have hnt : ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (u t)‖ ^ 2 = ‖g0 t‖ ^ 2 + ‖g1 t‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [inclusionVec_apply, g0, g1]
  have hn0 : ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 2) u₀‖ ^ 2 = ‖g0 0‖ ^ 2 + ‖g1 0‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, ← hu0]; simp [inclusionVec_apply, g0, g1]
  have hgθ0 : ‖gθ 0‖ ^ 2 = ‖PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) θ₀‖ ^ 2 := by
    rw [← hθ0]
  rw [hnt, hn0, ← hgθ0]
  linarith [he0, he1, heθ, hsum_int]

/-- **Unconditional $L^2$ energy monotonicity** for global perturbation Boussinesq solutions when
`ν ≥ 0` and `η ≥ 0`. -/
theorem boussinesq_l2_energy_mono {ν η : ℝ} (hν : 0 ≤ ν) (hη : 0 ≤ η)
    {u₀ : PeriodicVecField twoPiBox 2} {θ₀ : PeriodicBoxSobolev twoPiBox 2}
    {u : ℝ → PeriodicVecField twoPiBox 2} {θ : ℝ → PeriodicBoxSobolev twoPiBox 2}
    (hsol : IsGlobalBoussinesqSol ν η u₀ θ₀ u θ) {t : ℝ} (ht : 0 ≤ t) :
    ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (u t)‖ ^ 2 +
        ‖PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t)‖ ^ 2 ≤
      ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 2) u₀‖ ^ 2 +
        ‖PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) θ₀‖ ^ 2 := by
  have hid := boussinesq_l2_energy_identity hsol ht
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..t,
      (ν * (‖partialDeriv twoPiBox 0 0
          (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (u τ 0))‖ ^ 2 +
        ‖partialDeriv twoPiBox 0 0
          (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (u τ 1))‖ ^ 2) +
      η * ‖partialDeriv twoPiBox 1 0
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) (θ τ))‖ ^ 2) :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ by positivity
  linarith

/-- **Unconditional zero-equilibrium uniqueness** (`ν ≥ 0`, `η ≥ 0`): the zero initial datum
`(0, 0)` admits only the identically zero global perturbation Boussinesq solution. -/
theorem boussinesq_zero_equilibrium_unique {ν η : ℝ} (hν : 0 ≤ ν) (hη : 0 ≤ η)
    {u : ℝ → PeriodicVecField twoPiBox 2} {θ : ℝ → PeriodicBoxSobolev twoPiBox 2}
    (hsol : IsGlobalBoussinesqSol ν η 0 0 u θ) {t : ℝ} (ht : 0 ≤ t) :
    u t = 0 ∧ θ t = 0 := by
  have hm := boussinesq_l2_energy_mono hν hη hsol ht
  simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hm
  have hu0 : inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (u t) = 0 :=
    norm_eq_zero.1 ((sq_eq_zero_iff.1 (le_antisymm
      (hm.trans' (le_add_of_nonneg_right (sq_nonneg _))) (sq_nonneg _))))
  have hθ0 : PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t) = 0 :=
    norm_eq_zero.1 ((sq_eq_zero_iff.1 (le_antisymm
      (hm.trans' (le_add_of_nonneg_left (sq_nonneg _))) (sq_nonneg _))))
  refine ⟨?_, PeriodicBox.inclusion_injective (by norm_num : (0 : ℝ) ≤ 2) (by simpa using hθ0)⟩
  ext i k
  have hi : PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u t i) =
      PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) 0 := by
    simpa only [inclusionVec_apply, PiLp.zero_apply, map_zero] using
      congrArg (fun w : PeriodicVecField twoPiBox 0 ↦ w i) hu0
  rw [PeriodicBox.inclusion_injective (by norm_num : (0 : ℝ) ≤ 2) hi]
  simp [PiLp.zero_apply]

end MeanAndEnergy

end PaperLib.AnisotropicBoussinesq
