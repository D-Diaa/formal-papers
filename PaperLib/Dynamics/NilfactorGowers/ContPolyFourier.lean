module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussKernel
public import PaperLib.Dynamics.NilfactorGowers.DiscreteFourier
public import PaperLib.Dynamics.NilfactorGowers.MajorArcApprox

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Continuous Polynomial Curve Averages and Fourier Bridges on $\mathbb{R}^d$

This module defines the continuous polynomial-curve operators and establishes their exact
Fourier/spatial identities and $L^p$ properties on $\mathbb{R}^d$:

1. Core definitions: `contPolyAvg`, `gaussDiff`, `gaussDiffMult`, the set-indexed,
   $\mathbb{Z}$-indexed, and $\mathbb{N}$-indexed dyadic maximal operators `anisoGaussMaximalOn`,
   `anisoGaussMaximalZ`, `anisoGaussMaximal`, `contPolyMaximalOn`, `contPolyMaximalZ`, and
   `contPolyMaximal`.
2. Fourier inversion, Plancherel's theorem on `Fin d → ℝ`, and exact spatial/multiplier
   identities `contMult_anisoGaussMultZ_eq_anisoGaussAvgZ`, `contFourier_anisoGaussAvgZ`,
   and `contMult_contPolyMult_eq_contPolyAvg`.
3. Measurability, anisotropic dilation covariance, spatial $L^p$ contraction, a.e. additivity on
   $L^{p_0} + L^{p_1}$, and approximate-identity convergence (`tendsto_eLpNorm_anisoGaussAvgZ_neg`,
   `tendsto_eLpNorm_anisoGaussAvgZ_pos`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators FourierTransform Topology

open MeasureTheory.ContinuousPolyVar MeasureTheory.IonescuWainger MeasureTheory.MajorArcApprox

namespace PaperLib.Dynamics.NilfactorGowers

public section

/-! ### 1. Core Definitions -/

/-- Continuous polynomial curve average
$A_t F(x) = \int_0^1 F(x_0 + t s, \dots, x_{d-1} + (t s)^d)\,ds$ on $\mathbb{R}^d$. -/
noncomputable def contPolyAvg (d : ℕ) (t : ℝ) (F : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..1, F (fun j ↦ x j + (t * s) ^ (j.1 + 1))

theorem contPolyAvg_apply (d : ℕ) (t : ℝ) (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    contPolyAvg d t F x =
      ∫ s in (0 : ℝ)..1, F (fun j ↦ x j + (t * s) ^ (j.1 + 1)) := by rfl

@[simp]
theorem contPolyAvg_zero (d : ℕ) (t : ℝ) (x : Fin d → ℝ) :
    contPolyAvg d t (0 : (Fin d → ℝ) → ℂ) x = 0 := by simp [contPolyAvg]

@[simp]
theorem contPolyAvg_zero_scale (d : ℕ) (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    contPolyAvg d 0 F x = F x := by
  rw [contPolyAvg_apply]
  have hfn : (fun s : ℝ ↦ F (fun j : Fin d ↦ x j + (0 * s) ^ (j.1 + 1))) = fun _ ↦ F x := by
    ext s; congr 1; ext j; simp [zero_pow (Nat.succ_ne_zero j.1)]
  rw [hfn, intervalIntegral.integral_const, sub_zero, one_smul]

/-- $\mathbb{Z}$-indexed Gaussian Littlewood–Paley difference operator
$\Delta_j F = G_{j-1} F - G_j F$. -/
noncomputable def gaussDiff (d : ℕ) (j : ℤ) (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  anisoGaussAvgZ d (j - 1) F x - anisoGaussAvgZ d j F x

theorem gaussDiff_apply (d : ℕ) (j : ℤ) (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    gaussDiff d j F x = anisoGaussAvgZ d (j - 1) F x - anisoGaussAvgZ d j F x := by rfl

@[simp]
theorem gaussDiff_zero (d : ℕ) (j : ℤ) (x : Fin d → ℝ) :
    gaussDiff d j (0 : (Fin d → ℝ) → ℂ) x = 0 := by simp [gaussDiff]

/-- Fourier multiplier $\psi_j(\xi) = \widehat{G_{j-1}}(\xi) - \widehat{G_j}(\xi)$ of
`gaussDiff d j`. -/
noncomputable def gaussDiffMult (d : ℕ) (j : ℤ) (ξ : Fin d → ℝ) : ℂ :=
  anisoGaussMultZ d (j - 1) ξ - anisoGaussMultZ d j ξ

theorem gaussDiffMult_apply (d : ℕ) (j : ℤ) (ξ : Fin d → ℝ) :
    gaussDiffMult d j ξ = anisoGaussMultZ d (j - 1) ξ - anisoGaussMultZ d j ξ := by rfl

@[simp]
theorem gaussDiffMult_zero (d : ℕ) (j : ℤ) :
    gaussDiffMult d j (0 : Fin d → ℝ) = 0 := by simp [gaussDiffMult]

/-- Dyadic anisotropic Gaussian maximal operator over a set of integer scales `S : Set ℤ` on
nonnegative extended-real functions. -/
noncomputable def anisoGaussMaximalOn (d : ℕ) (S : Set ℤ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k ∈ S, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernelZ d k y) * w (x + y)

theorem anisoGaussMaximalOn_apply (d : ℕ) (S : Set ℤ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) :
    anisoGaussMaximalOn d S w x =
      ⨆ k ∈ S, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernelZ d k y) * w (x + y) := by rfl

/-- Full $\mathbb{Z}$-indexed dyadic anisotropic Gaussian maximal operator on nonnegative
extended-real functions. -/
noncomputable def anisoGaussMaximalZ (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℤ, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernelZ d k y) * w (x + y)

theorem anisoGaussMaximalZ_apply (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    anisoGaussMaximalZ d w x =
      ⨆ k : ℤ, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernelZ d k y) * w (x + y) := by rfl

/-- Dyadic anisotropic Gaussian maximal operator on nonnegative extended-real functions. -/
noncomputable def anisoGaussMaximal (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernel d k y) * w (x + y)

theorem anisoGaussMaximal_apply (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    anisoGaussMaximal d w x =
      ⨆ k : ℕ, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernel d k y) * w (x + y) := by rfl

@[simp]
theorem anisoGaussMaximalOn_zero (d : ℕ) (S : Set ℤ) (x : Fin d → ℝ) :
    anisoGaussMaximalOn d S 0 x = 0 := by simp [anisoGaussMaximalOn]

@[simp]
theorem anisoGaussMaximalOn_empty (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    anisoGaussMaximalOn d ∅ w x = 0 := by simp [anisoGaussMaximalOn]

@[simp]
theorem anisoGaussMaximalOn_univ (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    anisoGaussMaximalOn d Set.univ w x = anisoGaussMaximalZ d w x := by
  simp [anisoGaussMaximalOn, anisoGaussMaximalZ]

@[simp]
theorem anisoGaussMaximalZ_zero (d : ℕ) (x : Fin d → ℝ) :
    anisoGaussMaximalZ d 0 x = 0 := by simp [anisoGaussMaximalZ]

@[simp]
theorem anisoGaussMaximal_zero (d : ℕ) (x : Fin d → ℝ) :
    anisoGaussMaximal d 0 x = 0 := by simp [anisoGaussMaximal]

theorem anisoGaussMaximalOn_le_of_subset {d : ℕ} {S₁ S₂ : Set ℤ} (hS : S₁ ⊆ S₂)
    (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    anisoGaussMaximalOn d S₁ w x ≤ anisoGaussMaximalOn d S₂ w x := by
  rw [anisoGaussMaximalOn_apply, anisoGaussMaximalOn_apply]
  exact iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hS hk) le_rfl

theorem anisoGaussMaximalOn_mono {d : ℕ} (S : Set ℤ) {w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞}
    (hw : ∀ y, w₁ y ≤ w₂ y) (x : Fin d → ℝ) :
    anisoGaussMaximalOn d S w₁ x ≤ anisoGaussMaximalOn d S w₂ x := by
  rw [anisoGaussMaximalOn_apply, anisoGaussMaximalOn_apply]
  refine iSup₂_mono fun _ _ ↦ lintegral_mono fun y ↦ ?_
  gcongr; exact hw _

theorem anisoGaussMaximalZ_mono {d : ℕ} {w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞}
    (hw : ∀ y, w₁ y ≤ w₂ y) (x : Fin d → ℝ) :
    anisoGaussMaximalZ d w₁ x ≤ anisoGaussMaximalZ d w₂ x := by
  rw [anisoGaussMaximalZ_apply, anisoGaussMaximalZ_apply]
  refine iSup_mono fun _ ↦ lintegral_mono fun y ↦ ?_
  gcongr; exact hw _

theorem anisoGaussMaximal_mono {d : ℕ} {w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞}
    (hw : ∀ y, w₁ y ≤ w₂ y) (x : Fin d → ℝ) :
    anisoGaussMaximal d w₁ x ≤ anisoGaussMaximal d w₂ x := by
  rw [anisoGaussMaximal_apply, anisoGaussMaximal_apply]
  refine iSup_mono fun _ ↦ lintegral_mono fun y ↦ ?_
  gcongr; exact hw _

theorem anisoGaussMaximal_eq_anisoGaussMaximalOn (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) :
    anisoGaussMaximal d w x = anisoGaussMaximalOn d (Set.range ((↑) : ℕ → ℤ)) w x := by
  rw [anisoGaussMaximal_apply, anisoGaussMaximalOn_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun k ↦ le_iSup₂_of_le (k : ℤ) ⟨k, rfl⟩ ?_
    simp_rw [anisoGaussKernel_eq_anisoGaussKernelZ]; exact le_rfl
  · refine iSup₂_le ?_; rintro k ⟨n, rfl⟩
    refine le_iSup_of_le n ?_; simp_rw [anisoGaussKernel_eq_anisoGaussKernelZ]; exact le_rfl

theorem anisoGaussMaximal_le_anisoGaussMaximalZ (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) :
    anisoGaussMaximal d w x ≤ anisoGaussMaximalZ d w x := by
  rw [anisoGaussMaximal_eq_anisoGaussMaximalOn, ← anisoGaussMaximalOn_univ]
  exact anisoGaussMaximalOn_le_of_subset (Set.subset_univ _) w x

/-- Dyadic continuous polynomial-curve maximal operator over a set of integer scales `S : Set ℤ`
on nonnegative extended-real functions. -/
noncomputable def contPolyMaximalOn (d : ℕ) (S : Set ℤ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k ∈ S, ∫⁻ s in Ioc (0 : ℝ) 1, w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1))

theorem contPolyMaximalOn_apply (d : ℕ) (S : Set ℤ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) :
    contPolyMaximalOn d S w x =
      ⨆ k ∈ S, ∫⁻ s in Ioc (0 : ℝ) 1, w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1)) := by rfl

/-- Full $\mathbb{Z}$-indexed dyadic continuous polynomial-curve maximal operator on nonnegative
extended-real functions. -/
noncomputable def contPolyMaximalZ (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℤ, ∫⁻ s in Ioc (0 : ℝ) 1, w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1))

theorem contPolyMaximalZ_apply (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    contPolyMaximalZ d w x =
      ⨆ k : ℤ, ∫⁻ s in Ioc (0 : ℝ) 1, w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1)) := by rfl

/-- Dyadic continuous polynomial-curve maximal operator on nonnegative extended-real functions. -/
noncomputable def contPolyMaximal (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ∫⁻ s in Ioc (0 : ℝ) 1, w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1))

theorem contPolyMaximal_apply (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    contPolyMaximal d w x =
      ⨆ k : ℕ, ∫⁻ s in Ioc (0 : ℝ) 1, w (fun j ↦ x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1)) := by rfl

@[simp]
theorem contPolyMaximalOn_zero (d : ℕ) (S : Set ℤ) (x : Fin d → ℝ) :
    contPolyMaximalOn d S 0 x = 0 := by simp [contPolyMaximalOn]

@[simp]
theorem contPolyMaximalOn_empty (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    contPolyMaximalOn d ∅ w x = 0 := by simp [contPolyMaximalOn]

@[simp]
theorem contPolyMaximalOn_univ (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    contPolyMaximalOn d Set.univ w x = contPolyMaximalZ d w x := by
  simp [contPolyMaximalOn, contPolyMaximalZ]

@[simp]
theorem contPolyMaximalZ_zero (d : ℕ) (x : Fin d → ℝ) :
    contPolyMaximalZ d 0 x = 0 := by simp [contPolyMaximalZ]

@[simp]
theorem contPolyMaximal_zero (d : ℕ) (x : Fin d → ℝ) :
    contPolyMaximal d 0 x = 0 := by simp [contPolyMaximal]

theorem contPolyMaximalOn_le_of_subset {d : ℕ} {S₁ S₂ : Set ℤ} (hS : S₁ ⊆ S₂)
    (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    contPolyMaximalOn d S₁ w x ≤ contPolyMaximalOn d S₂ w x := by
  rw [contPolyMaximalOn_apply, contPolyMaximalOn_apply]
  exact iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hS hk) le_rfl

theorem contPolyMaximalOn_mono {d : ℕ} (S : Set ℤ) {w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞}
    (hw : ∀ y, w₁ y ≤ w₂ y) (x : Fin d → ℝ) :
    contPolyMaximalOn d S w₁ x ≤ contPolyMaximalOn d S w₂ x := by
  rw [contPolyMaximalOn_apply, contPolyMaximalOn_apply]
  refine iSup₂_mono fun _ _ ↦ lintegral_mono fun s ↦ ?_
  exact hw _

theorem contPolyMaximalZ_mono {d : ℕ} {w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞}
    (hw : ∀ y, w₁ y ≤ w₂ y) (x : Fin d → ℝ) :
    contPolyMaximalZ d w₁ x ≤ contPolyMaximalZ d w₂ x := by
  rw [contPolyMaximalZ_apply, contPolyMaximalZ_apply]
  refine iSup_mono fun _ ↦ lintegral_mono fun s ↦ ?_
  exact hw _

theorem contPolyMaximal_mono {d : ℕ} {w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞}
    (hw : ∀ y, w₁ y ≤ w₂ y) (x : Fin d → ℝ) :
    contPolyMaximal d w₁ x ≤ contPolyMaximal d w₂ x := by
  rw [contPolyMaximal_apply, contPolyMaximal_apply]
  refine iSup_mono fun _ ↦ lintegral_mono fun s ↦ ?_
  exact hw _

theorem contPolyMaximal_eq_contPolyMaximalOn (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) :
    contPolyMaximal d w x = contPolyMaximalOn d (Set.range ((↑) : ℕ → ℤ)) w x := by
  rw [contPolyMaximal_apply, contPolyMaximalOn_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun k ↦ ?_
    refine le_iSup₂_of_le (k : ℤ) ⟨k, rfl⟩ ?_
    simp [zpow_natCast]
  · refine iSup₂_le ?_
    rintro k ⟨n, rfl⟩
    refine le_iSup_of_le n ?_
    simp [zpow_natCast]

theorem contPolyMaximal_le_contPolyMaximalZ (d : ℕ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) :
    contPolyMaximal d w x ≤ contPolyMaximalZ d w x := by
  rw [contPolyMaximal_eq_contPolyMaximalOn, ← contPolyMaximalOn_univ]
  exact contPolyMaximalOn_le_of_subset (Set.subset_univ _) w x

/-! ### 2. Continuous Fourier Inversion, Plancherel, and Convolution Identities -/

/-- Unit modulus of $\exp(c \pi i \sum_j u_j v_j)$ for real vectors $u, v$. -/
theorem norm_exp_pi_I_sum {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    ‖Complex.exp ((c : ℂ) * Real.pi * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  have hre : ((c : ℂ) * Real.pi * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ)).re = 0 := by
    have hs : (∑ i : Fin d, (u i : ℂ) * (v i : ℂ)) = ((∑ i : Fin d, u i * v i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hs, show ((c : ℂ) * Real.pi * Complex.I) * ((∑ i : Fin d, u i * v i : ℝ) : ℂ) =
      ((c * Real.pi * ∑ i : Fin d, u i * v i : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma inner_toLp_eq {d : ℕ} (x ξ : Fin d → ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (WithLp.toLp 2 x) (WithLp.toLp 2 ξ) =
      ∑ i : Fin d, x i * ξ i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma fourier_comp_ofLp_eq_contFourier {d : ℕ} (F : (Fin d → ℝ) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ F (WithLp.ofLp x)) ξ =
      contFourier F (WithLp.ofLp ξ) := by
  rw [Real.fourier_eq']
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.integral_comp' (g := fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(-2 * Real.pi * @inner ℝ _ _ x ξ) * Complex.I) • F (WithLp.ofLp x))]
  change ∫ x : Fin d → ℝ, _ = ∫ x : Fin d → ℝ, F x *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * ((WithLp.ofLp ξ) i : ℂ))
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [MeasurableEquiv.coe_toLp]
  have hξ : WithLp.toLp 2 (WithLp.ofLp ξ) = ξ := rfl
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (WithLp.toLp 2 x) ξ =
      ∑ i : Fin d, x i * (WithLp.ofLp ξ) i := by
    rw [← hξ]; exact inner_toLp_eq x (WithLp.ofLp ξ)
  rw [hinner, smul_eq_mul, mul_comm]
  congr 2; push_cast; ring

private lemma fourierInv_comp_ofLp_eq_contFourierInv {d : ℕ} (G : (Fin d → ℝ) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ G (WithLp.ofLp ξ)) x =
      contFourierInv G (WithLp.ofLp x) := by
  rw [Real.fourierInv_eq']
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.integral_comp' (g := fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(2 * Real.pi * @inner ℝ _ _ ξ x) * Complex.I) • G (WithLp.ofLp ξ))]
  change ∫ ξ : Fin d → ℝ, _ = ∫ ξ : Fin d → ℝ, G ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((WithLp.ofLp x) i : ℂ) * (ξ i : ℂ))
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [MeasurableEquiv.coe_toLp]
  have hx : WithLp.toLp 2 (WithLp.ofLp x) = x := rfl
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (WithLp.toLp 2 ξ) x =
      ∑ i : Fin d, ξ i * (WithLp.ofLp x) i := by
    rw [← hx]; exact inner_toLp_eq ξ (WithLp.ofLp x)
  rw [hinner, smul_eq_mul, mul_comm]
  congr 2
  have hsum : (∑ i : Fin d, ξ i * (WithLp.ofLp x) i) =
      ∑ i : Fin d, (WithLp.ofLp x) i * ξ i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum]; push_cast; ring

private lemma integrable_comp_ofLp {d : ℕ} {F : (Fin d → ℝ) → ℂ} (hF : Integrable F volume) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ F (WithLp.ofLp u)) volume := by
  have hmp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      volume volume := PiLp.volume_preserving_ofLp (Fin d)
  exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hF).comp_measurePreserving hmp)

/-- Fourier inversion for `contFourier` and `contFourierInv` on `Fin d → ℝ`. -/
theorem contFourierInv_contFourier_eq {d : ℕ} {F : (Fin d → ℝ) → ℂ}
    (hF_cont : Continuous F) (hF_int : Integrable F volume)
    (hF_fourier_int : Integrable (contFourier F) volume) (x : Fin d → ℝ) :
    contFourierInv (contFourier F) x = F x := by
  let fE : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ F (WithLp.ofLp u)
  have hfE_cont : Continuous fE := hF_cont.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  have hfE_int : Integrable fE volume := integrable_comp_ofLp hF_int
  have hfE_four : 𝓕 fE = fun ξ ↦ contFourier F (WithLp.ofLp ξ) := by
    ext ξ; exact fourier_comp_ofLp_eq_contFourier F ξ
  have hfE_four_int : Integrable (𝓕 fE) volume := by
    rw [hfE_four]; exact integrable_comp_ofLp hF_fourier_int
  have hinv := congrFun (hfE_cont.fourierInv_fourier_eq hfE_int hfE_four_int) (WithLp.toLp 2 x)
  rw [hfE_four, fourierInv_comp_ofLp_eq_contFourierInv] at hinv
  exact hinv

/-- Continuity of `contFourier F` for integrable $F \in L^1(\mathbb{R}^d)$. -/
theorem continuous_contFourier {d : ℕ} {F : (Fin d → ℝ) → ℂ} (hF : Integrable F volume) :
    Continuous (contFourier F) := by
  have hE : Continuous (𝓕 (fun u : EuclideanSpace ℝ (Fin d) ↦ F (WithLp.ofLp u))) :=
    (integrable_comp_ofLp hF).continuous_fourier
  have hrew : 𝓕 (fun u : EuclideanSpace ℝ (Fin d) ↦ F (WithLp.ofLp u)) =
      fun ξ ↦ contFourier F (WithLp.ofLp ξ) := by
    ext ξ; exact fourier_comp_ofLp_eq_contFourier F ξ
  rw [hrew] at hE
  exact hE.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

/-- Any continuous integrable function on `Fin d → ℝ` with integrable Fourier transform is
bounded and belongs to $L^p(\mathbb{R}^d)$ for all $1 \le p \le \infty$. -/
theorem memLp_of_continuous_integrable_fourier {d : ℕ} {F : (Fin d → ℝ) → ℂ}
    (hF_cont : Continuous F) (hF_int : Integrable F volume)
    (hF_fourier_int : Integrable (contFourier F) volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp F p volume := by
  set M : ℝ := ∫ ξ : Fin d → ℝ, ‖contFourier F ξ‖
  have hbound : ∀ x : Fin d → ℝ, ‖F x‖ ≤ M := fun x ↦ by
    rw [← contFourierInv_contFourier_eq hF_cont hF_int hF_fourier_int x]
    change ‖∫ ξ : Fin d → ℝ, contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans
      (le_of_eq (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)))
    dsimp only
    rw [norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_exp_pi_I_sum 2 x ξ, mul_one]
  rcases eq_or_ne p ⊤ with rfl | hpt
  · exact memLp_top_of_bound hF_cont.aestronglyMeasurable M (ae_of_all _ hbound)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
    rw [memLp_iff, eLpNorm_eq_eLpNorm' hp0 hpt hF_cont.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (lt_top_iff_ne_top.mp ?_)
    have hpt_bd : ∀ x : Fin d → ℝ,
        ‖F x‖ₑ ^ p.toReal ≤ ENNReal.ofReal M ^ (p.toReal - 1) * ‖F x‖ₑ := fun x ↦ by
      have heq : ‖F x‖ₑ ^ p.toReal = ‖F x‖ₑ ^ (p.toReal - 1) * ‖F x‖ₑ := by
        conv_lhs => rw [← sub_add_cancel p.toReal 1]
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
      rw [heq]
      refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ (by linarith)) _
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound x)
    calc ∫⁻ x : Fin d → ℝ, ‖F x‖ₑ ^ p.toReal
        ≤ ∫⁻ x : Fin d → ℝ, ENNReal.ofReal M ^ (p.toReal - 1) * ‖F x‖ₑ := lintegral_mono hpt_bd
      _ = ENNReal.ofReal M ^ (p.toReal - 1) * ∫⁻ x : Fin d → ℝ, ‖F x‖ₑ :=
          lintegral_const_mul _ hF_cont.measurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top) hF_int.2

/-- Plancherel's theorem on $L^1 \cap L^2(\mathbb{R}^d)$ for `contFourier`. -/
theorem eLpNorm_contFourier_two_eq {d : ℕ} {F : (Fin d → ℝ) → ℂ}
    (hF_int : Integrable F volume) (hF₂ : MemLp F 2 volume) :
    eLpNorm (contFourier F) 2 volume = eLpNorm F 2 volume := by
  have hmp_of : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      volume volume := PiLp.volume_preserving_ofLp (Fin d)
  let fE : EuclideanSpace ℝ (Fin d) → ℂ := F ∘ WithLp.ofLp
  have hfE_int : Integrable fE volume := integrable_comp_ofLp hF_int
  have hfE₂ : MemLp fE 2 volume := hF₂.comp_measurePreserving hmp_of
  have hfour_eq : 𝓕 fE = contFourier F ∘ WithLp.ofLp := by
    ext ξ; exact fourier_comp_ofLp_eq_contFourier F ξ
  have hplan := hfE_int.eLpNorm_fourier_two_eq hfE₂
  rw [hfour_eq, eLpNorm_comp_measurePreserving (continuous_contFourier hF_int).aestronglyMeasurable
    hmp_of, eLpNorm_comp_measurePreserving hF₂.aestronglyMeasurable hmp_of] at hplan
  exact hplan

/-- Plancherel's theorem on $L^1 \cap L^2(\mathbb{R}^d)$ for `contFourierInv`. -/
theorem eLpNorm_contFourierInv_two_eq {d : ℕ} {G : (Fin d → ℝ) → ℂ}
    (hG_int : Integrable G volume) (hG₂ : MemLp G 2 volume) :
    eLpNorm (contFourierInv G) 2 volume = eLpNorm G 2 volume := by
  have hneg_eq : contFourierInv G = contFourier G ∘ Neg.neg := by
    ext x
    simp only [Function.comp_apply]
    change ∫ ξ : Fin d → ℝ, G ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
      ∫ ξ : Fin d → ℝ, G ξ *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (ξ i : ℂ) * (((-x) i : ℝ) : ℂ))
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    congr 2
    have hsum : (∑ i : Fin d, (ξ i : ℂ) * (((-x) i : ℝ) : ℂ)) =
        -∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ) := by
      simp [Pi.neg_apply, Finset.sum_neg_distrib, mul_comm]
    rw [hsum]; ring
  have hmp_neg : MeasurePreserving (Neg.neg : (Fin d → ℝ) → (Fin d → ℝ)) volume volume :=
    Measure.measurePreserving_neg volume
  rw [hneg_eq, eLpNorm_comp_measurePreserving (continuous_contFourier hG_int).aestronglyMeasurable
    hmp_neg]
  exact eLpNorm_contFourier_two_eq hG_int hG₂

private lemma integral_gauss1D_exp {s : ℝ} (hs : 0 < s) (v : ℝ) :
    ∫ ξ : ℝ, (Real.exp (-Real.pi * (s * ξ) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) =
      ((s⁻¹ * Real.exp (-Real.pi * (v / s) ^ 2) : ℝ) : ℂ) := by
  have hb : 0 < ((s ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact pow_pos hs 2
  have hfg := congrFun (fourier_gaussian_pi (b := ((s ^ 2 : ℝ) : ℂ)) hb) (-v)
  rw [Real.fourier_real_eq_integral_exp_smul] at hfg
  have hlhs : ∫ ξ : ℝ, (Real.exp (-Real.pi * (s * ξ) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) =
      ∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * (-v)) * Complex.I) •
        Complex.exp (-↑Real.pi * ((s ^ 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm, Complex.ofReal_exp]
    congr 2 <;> push_cast <;> ring
  rw [hlhs, hfg]
  have hpow : (((s ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (s : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow (sq_nonneg s)]
    norm_cast
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  rw [hpow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, one_div]
  congr 2
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast
  field_simp [hs0]

private lemma integral_anisoGaussMultZ_exp {d : ℕ} (k : ℤ) (v : Fin d → ℝ) :
    ∫ ξ : Fin d → ℝ, anisoGaussMultZ d k ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (v j : ℂ) * (ξ j : ℂ)) =
      (anisoGaussKernelZ d k v : ℂ) := by
  have hprod : (fun ξ : Fin d → ℝ ↦ anisoGaussMultZ d k ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (v j : ℂ) * (ξ j : ℂ))) =
      fun ξ ↦ ∏ j : Fin d,
        (Real.exp (-Real.pi * (anisoScaleZ j k * ξ j) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (v j : ℂ) * (ξ j : ℂ)) := by
    ext ξ
    change (Real.exp (-Real.pi * ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (v j : ℂ) * (ξ j : ℂ)) = _
    rw [Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod,
      Finset.mul_sum, Complex.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ by ring_nf
  rw [hprod]
  change ∫ ξ : Fin d → ℝ, _ ∂Measure.pi (fun _ : Fin d ↦ volume) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (t : ℝ) ↦
    (Real.exp (-Real.pi * (anisoScaleZ j k * t) ^ 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (v j : ℂ) * (t : ℂ)))]
  change ∏ j : Fin d, _ = ((∏ j : Fin d, (2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) *
      Real.exp (-Real.pi * (v j / anisoScaleZ j k) ^ 2) : ℝ) : ℂ)
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [integral_gauss1D_exp (anisoScaleZ_pos j k) (v j)]
  congr 1
  have hinv : (anisoScaleZ j k)⁻¹ = (2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) := by
    change ((2 : ℝ) ^ (k * ((j.1 + 1 : ℕ) : ℤ)))⁻¹ = _
    rw [zpow_neg]
  rw [hinv]

private lemma integral_anisoGaussKernelZ_exp {d : ℕ} (k : ℤ) (ξ : Fin d → ℝ) :
    ∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (y j : ℂ) * (ξ j : ℂ)) =
      anisoGaussMultZ d k ξ := by
  have hprod : (fun y : Fin d → ℝ ↦ (anisoGaussKernelZ d k y : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (y j : ℂ) * (ξ j : ℂ))) =
      fun y ↦ ∏ j : Fin d,
        (((2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) *
          Real.exp (-Real.pi * (y j / anisoScaleZ j k) ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (y j : ℂ) * (ξ j : ℂ)) := by
    ext y
    change ((∏ j : Fin d, (2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) *
        Real.exp (-Real.pi * (y j / anisoScaleZ j k) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (y j : ℂ) * (ξ j : ℂ)) = _
    rw [Complex.ofReal_prod, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ by ring_nf
  rw [hprod]
  change ∫ y : Fin d → ℝ, _ ∂Measure.pi (fun _ : Fin d ↦ volume) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (t : ℝ) ↦
    (((2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) *
      Real.exp (-Real.pi * (t / anisoScaleZ j k) ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ j : ℂ)))]
  change ∏ j : Fin d, _ =
    (Real.exp (-Real.pi * ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2) : ℂ)
  rw [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hs : 0 < anisoScaleZ j k := anisoScaleZ_pos j k
  have hs_inv : 0 < (anisoScaleZ j k)⁻¹ := inv_pos.mpr hs
  have hrew : (fun t : ℝ ↦ (((2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) *
        Real.exp (-Real.pi * (t / anisoScaleZ j k) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ j : ℂ))) =
      fun t ↦ (((anisoScaleZ j k)⁻¹ : ℝ) : ℂ) *
        ((Real.exp (-Real.pi * ((anisoScaleZ j k)⁻¹ * t) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * (t : ℂ))) := by
    ext t
    have hinv : (2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) = (anisoScaleZ j k)⁻¹ := by
      change (2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) = ((2 : ℝ) ^ (k * ((j.1 + 1 : ℕ) : ℤ)))⁻¹
      rw [zpow_neg]
    rw [hinv, Complex.ofReal_mul, div_eq_inv_mul, mul_assoc]
    congr 3; ring
  rw [hrew, integral_const_mul, integral_gauss1D_exp hs_inv (ξ j), ← Complex.ofReal_mul, inv_inv,
    ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, div_inv_eq_mul, mul_comm (ξ j)]

/-- `anisoGaussMultZ d k` is integrable on $\mathbb{R}^d$. -/
theorem integrable_anisoGaussMultZ {d : ℕ} (k : ℤ) :
    Integrable (anisoGaussMultZ d k) volume := by
  have hrew : anisoGaussMultZ d k = fun ξ : Fin d → ℝ ↦
      ∏ j : Fin d, (Real.exp (-Real.pi * (anisoScaleZ j k * ξ j) ^ 2) : ℂ) := by
    ext ξ
    change (Real.exp (-Real.pi * ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2) : ℂ) = _
    rw [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
  rw [hrew]
  refine Integrable.fintype_prod (f := fun j (t : ℝ) ↦
    (Real.exp (-Real.pi * (anisoScaleZ j k * t) ^ 2) : ℂ)) fun j ↦ ?_
  have hs : 0 < Real.pi * anisoScaleZ j k ^ 2 :=
    mul_pos Real.pi_pos (pow_pos (anisoScaleZ_pos j k) 2)
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-(Real.pi * anisoScaleZ j k ^ 2) * t ^ 2))
      volume := integrable_exp_neg_mul_sq hs
  exact hint.ofReal.congr (ae_of_all _ fun t ↦ by dsimp only; congr 2; ring)

/-- Exact multiplier-to-convolution identity for `anisoGaussMultZ` and `anisoGaussAvgZ`:
valid for every integrable $F \in L^1(\mathbb{R}^d)$ and every $x \in \mathbb{R}^d$. -/
theorem contMult_anisoGaussMultZ_eq_anisoGaussAvgZ {d : ℕ} (k : ℤ) {F : (Fin d → ℝ) → ℂ}
    (hF : Integrable F volume) (x : Fin d → ℝ) :
    contMult (anisoGaussMultZ d k) F x = anisoGaussAvgZ d k F x := by
  have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      anisoGaussMultZ d k p.1 * F p.2 *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, ((x j - p.2 j : ℝ) : ℂ) * (p.1 j : ℂ))) (volume.prod volume) := by
    have hmeas_m : Continuous (anisoGaussMultZ d k) := by
      change Continuous fun ξ : Fin d → ℝ ↦
        (Real.exp (-Real.pi * ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2) : ℂ)
      fun_prop
    have hmeas_exp : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, ((x j - p.2 j : ℝ) : ℂ) * (p.1 j : ℂ)) := by fun_prop
    refine ((integrable_anisoGaussMultZ k).norm.mul_prod hF.norm).mono ?_ (ae_of_all _ fun p ↦ ?_)
    · exact ((hmeas_m.comp continuous_fst).aestronglyMeasurable.mul
        (hF.aestronglyMeasurable.comp_snd)).mul hmeas_exp.aestronglyMeasurable
    · rw [norm_mul, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        norm_exp_pi_I_sum 2 (fun j ↦ x j - p.2 j) p.1, mul_one,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h1 : contMult (anisoGaussMultZ d k) F x =
      ∫ ξ : Fin d → ℝ, ∫ u : Fin d → ℝ,
        anisoGaussMultZ d k ξ * F u *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, ((x j - u j : ℝ) : ℂ) * (ξ j : ℂ)) := by
    change ∫ ξ : Fin d → ℝ, anisoGaussMultZ d k ξ *
        (∫ u : Fin d → ℝ, F u *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (u j : ℂ) * (ξ j : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) = _
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (u j : ℂ) * (ξ j : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, ((x j - u j : ℝ) : ℂ) * (ξ j : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have hsub : (∑ j : Fin d, ((x j - u j : ℝ) : ℂ) * (ξ j : ℂ)) =
          (∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) - ∑ j : Fin d, (u j : ℂ) * (ξ j : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      rw [hsub]; ring
    calc anisoGaussMultZ d k ξ * (F u *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (u j : ℂ) * (ξ j : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))
        = anisoGaussMultZ d k ξ * F u *
            (Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (u j : ℂ) * (ξ j : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))) := by
          ring
      _ = _ := by rw [hexp]
  rw [h1, integral_integral_swap hprod_int]
  have hinner : ∀ u : Fin d → ℝ,
      (∫ ξ : Fin d → ℝ, anisoGaussMultZ d k ξ * F u *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, ((x j - u j : ℝ) : ℂ) * (ξ j : ℂ))) =
        (anisoGaussKernelZ d k (u - x) : ℂ) * F u := fun u ↦ by
    have hrew : (fun ξ : Fin d → ℝ ↦ anisoGaussMultZ d k ξ * F u *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, ((x j - u j : ℝ) : ℂ) * (ξ j : ℂ))) =
        fun ξ ↦ F u * (anisoGaussMultZ d k ξ *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, (((x - u) j : ℝ) : ℂ) * (ξ j : ℂ))) := by
      ext ξ; simp only [Pi.sub_apply]; ring
    rw [hrew, integral_const_mul, integral_anisoGaussMultZ_exp k (x - u), mul_comm]
    congr 2
    rw [show x - u = -(u - x) from (neg_sub u x).symm, anisoGaussKernelZ_neg]
  simp_rw [hinner]
  change ∫ u : Fin d → ℝ, (anisoGaussKernelZ d k (u - x) : ℂ) * F u =
    ∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * F (x + y)
  rw [← integral_add_left_eq_self (μ := (volume : Measure (Fin d → ℝ)))
    (fun y : Fin d → ℝ ↦ (anisoGaussKernelZ d k (y - x) : ℂ) * F y) x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [add_sub_cancel_left]

/-- Exact multiplier-to-convolution identity for `anisoGaussMult` and `anisoGaussAvg`. -/
theorem contMult_anisoGaussMult_eq_anisoGaussAvg {d k : ℕ} {F : (Fin d → ℝ) → ℂ}
    (hF : Integrable F volume) (x : Fin d → ℝ) :
    contMult (anisoGaussMult d k) F x = anisoGaussAvg d k F x := by
  have hm : anisoGaussMult d k = anisoGaussMultZ d (k : ℤ) := by
    ext ξ; exact anisoGaussMult_eq_anisoGaussMultZ d k ξ
  rw [hm, anisoGaussAvg_eq_anisoGaussAvgZ, contMult_anisoGaussMultZ_eq_anisoGaussAvgZ _ hF x]

/-- Fourier transform of `anisoGaussAvgZ d k F` for $F \in L^1(\mathbb{R}^d)$. -/
theorem contFourier_anisoGaussAvgZ {d : ℕ} (k : ℤ) {F : (Fin d → ℝ) → ℂ}
    (hF : Integrable F volume) (ξ : Fin d → ℝ) :
    contFourier (anisoGaussAvgZ d k F) ξ = anisoGaussMultZ d k ξ * contFourier F ξ := by
  have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (anisoGaussKernelZ d k p.2 : ℂ) * F (p.1 + p.2) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (p.1 j : ℂ) * (ξ j : ℂ)))
      (volume.prod volume) := by
    have hmeas_exp : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (p.1 j : ℂ) * (ξ j : ℂ)) := by
      fun_prop
    have hsh : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ F (p.1 + p.2))
        (volume.prod volume) := by
      let F' := hF.aestronglyMeasurable.mk F
      have hF'_m : Measurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      refine (hF'_m.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable.congr ?_
      set N : Set (Fin d → ℝ) := toMeasurable volume {u : Fin d → ℝ | F' u ≠ F u}
      have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
      have hN_vol : volume N = 0 := by
        rw [measure_toMeasurable]
        exact hF.aestronglyMeasurable.ae_eq_mk.symm
      have hpre_meas : MeasurableSet ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2) ⁻¹' N) :=
        hN_meas.preimage (measurable_fst.add measurable_snd)
      have hpre_zero : (volume.prod volume)
          ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2) ⁻¹' N) = 0 := by
        rw [Measure.prod_apply_symm hpre_meas]
        have hslice : ∀ y : Fin d → ℝ,
            volume ((fun x : Fin d → ℝ ↦ (x, y)) ⁻¹'
              ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2) ⁻¹' N)) = 0 := fun y ↦
          (measurePreserving_add_right volume y).quasiMeasurePreserving.preimage_null hN_vol
        simp [hslice]
      change (volume.prod volume)
        {p : (Fin d → ℝ) × (Fin d → ℝ) | ¬ F' (p.1 + p.2) = F (p.1 + p.2)} = 0
      exact measure_mono_null (fun p hp ↦ subset_toMeasurable volume {u | F' u ≠ F u} hp) hpre_zero
    have hmeas_prod : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (anisoGaussKernelZ d k p.2 : ℂ) * F (p.1 + p.2) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (p.1 j : ℂ) * (ξ j : ℂ)))
        (volume.prod volume) :=
      (((Complex.continuous_ofReal.comp
        (continuous_anisoGaussKernelZ d k)).comp continuous_snd).aestronglyMeasurable.mul hsh).mul
          hmeas_exp.aestronglyMeasurable
    refine ⟨hmeas_prod, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas_prod.eNorm]
    have hinner : ∀ y : Fin d → ℝ,
        ∫⁻ x : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ) * F (x + y) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))‖ₑ =
          ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * ∫⁻ u : Fin d → ℝ, ‖F u‖ₑ := fun y ↦ by
      have hpt : ∀ x : Fin d → ℝ,
          ‖(anisoGaussKernelZ d k y : ℂ) * F (x + y) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))‖ₑ =
          ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * ‖F (x + y)‖ₑ := fun x ↦ by
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm (Complex.exp _),
          show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, norm_exp_pi_I_sum (-2) x ξ,
          ENNReal.ofReal_one, mul_one]
      simp_rw [hpt, lintegral_const_mul' _ _ eNorm_ne_top,
        lintegral_add_right_eq_self (fun u ↦ ‖F u‖ₑ) y]
    simp_rw [hinner]
    have hmK : Measurable fun y : Fin d → ℝ ↦ ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ :=
      (Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d k)).measurable.eNorm
    rw [lintegral_mul_const _ hmK, lintegral_enorm_anisoGaussKernelZ, one_mul]
    exact hF.2
  have hlhs : contFourier (anisoGaussAvgZ d k F) ξ =
      ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        (anisoGaussKernelZ d k y : ℂ) * F (x + y) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) := by
    change ∫ x : Fin d → ℝ,
        (∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * F (x + y)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) = _
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← integral_mul_const]
  rw [hlhs, integral_integral_swap hprod_int]
  have hinner : ∀ y : Fin d → ℝ,
      (∫ x : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * F (x + y) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))) =
        (anisoGaussKernelZ d k y : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (y j : ℂ) * (ξ j : ℂ)) *
          contFourier F ξ := fun y ↦ by
    have hrew : (fun x : Fin d → ℝ ↦ (anisoGaussKernelZ d k y : ℂ) * F (x + y) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ j : Fin d, (((x + y) j - y j : ℝ) : ℂ) * (ξ j : ℂ))) =
        fun x ↦ (anisoGaussKernelZ d k y : ℂ) * F (x + y) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) := by
      ext x; simp [Pi.add_apply]
    rw [← hrew, integral_add_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
      (fun u : Fin d → ℝ ↦ (anisoGaussKernelZ d k y : ℂ) * F u *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ j : Fin d, ((u j - y j : ℝ) : ℂ) * (ξ j : ℂ))) y]
    have hfac : (fun u : Fin d → ℝ ↦ (anisoGaussKernelZ d k y : ℂ) * F u *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ j : Fin d, ((u j - y j : ℝ) : ℂ) * (ξ j : ℂ))) =
        fun u ↦ ((anisoGaussKernelZ d k y : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (y j : ℂ) * (ξ j : ℂ))) *
          (F u * Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (u j : ℂ) * (ξ j : ℂ))) := by
      ext u
      have hexp : Complex.exp (-2 * Real.pi * Complex.I *
            ∑ j : Fin d, ((u j - y j : ℝ) : ℂ) * (ξ j : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (y j : ℂ) * (ξ j : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (u j : ℂ) * (ξ j : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        have hs : (∑ j : Fin d, ((u j - y j : ℝ) : ℂ) * (ξ j : ℂ)) =
            (∑ j : Fin d, (u j : ℂ) * (ξ j : ℂ)) - ∑ j : Fin d, (y j : ℂ) * (ξ j : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
        rw [hs]; ring
      rw [hexp]; ring
    rw [hfac, integral_const_mul]; rfl
  simp_rw [hinner]
  rw [integral_mul_const, integral_anisoGaussKernelZ_exp]

/-- Exact multiplier-to-curve-average identity for `contPolyMult` and `contPolyAvg`. -/
theorem contMult_contPolyMult_eq_contPolyAvg {d : ℕ} (t : ℝ) {F : (Fin d → ℝ) → ℂ}
    (hF_cont : Continuous F) (hF_int : Integrable F volume)
    (hF_fourier_int : Integrable (contFourier F) volume) (x : Fin d → ℝ) :
    contMult (contPolyMult d t) F x = contPolyAvg d t F x := by
  have hprod_int : Integrable (fun p : (Fin d → ℝ) × ℝ ↦
      contFourier F p.1 *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, ((x j + (t * p.2) ^ (j.1 + 1) : ℝ) : ℂ) * (p.1 j : ℂ)))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hmeas_exp : Continuous fun p : (Fin d → ℝ) × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, ((x j + (t * p.2) ^ (j.1 + 1) : ℝ) : ℂ) * (p.1 j : ℂ)) := by fun_prop
    have hone : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      integrableOn_const (by simp)
    refine (hF_fourier_int.norm.mul_prod hone).mono ?_ (ae_of_all _ fun p ↦ ?_)
    · exact ((continuous_contFourier hF_int).comp continuous_fst).aestronglyMeasurable.mul
        hmeas_exp.aestronglyMeasurable
    · rw [norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        norm_exp_pi_I_sum 2 (fun j ↦ x j + (t * p.2) ^ (j.1 + 1)) p.1, mul_one,
        Real.norm_of_nonneg (norm_nonneg _)]
  have h1 : contMult (contPolyMult d t) F x =
      ∫ ξ : Fin d → ℝ, ∫ s in Ioc (0 : ℝ) 1,
        contFourier F ξ *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, ((x j + (t * s) ^ (j.1 + 1) : ℝ) : ℂ) * (ξ j : ℂ)) := by
    change ∫ ξ : Fin d → ℝ, contPolyMult d t ξ * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) = _
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [contPolyMult_apply, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    have hcast : ((∑ j : Fin d, (t * s) ^ (j.1 + 1) * ξ j : ℝ) : ℂ) =
        ∑ j : Fin d, (((t * s) ^ (j.1 + 1) : ℝ) : ℂ) * (ξ j : ℂ) := by push_cast; rfl
    rw [hcast]
    have hexp : Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, (((t * s) ^ (j.1 + 1) : ℝ) : ℂ) * (ξ j : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin d, ((x j + (t * s) ^ (j.1 + 1) : ℝ) : ℂ) * (ξ j : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have hs : (∑ j : Fin d, ((x j + (t * s) ^ (j.1 + 1) : ℝ) : ℂ) * (ξ j : ℂ)) =
          (∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) +
            ∑ j : Fin d, (((t * s) ^ (j.1 + 1) : ℝ) : ℂ) * (ξ j : ℂ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      rw [hs]; ring
    calc Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, (((t * s) ^ (j.1 + 1) : ℝ) : ℂ) * (ξ j : ℂ)) *
          contFourier F ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))
        = contFourier F ξ * (Complex.exp (2 * Real.pi * Complex.I *
            ∑ j : Fin d, (((t * s) ^ (j.1 + 1) : ℝ) : ℂ) * (ξ j : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))) := by
          ring
      _ = _ := by rw [hexp]
  rw [h1, integral_integral_swap hprod_int, contPolyAvg_apply,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  exact contFourierInv_contFourier_eq hF_cont hF_int hF_fourier_int
    (fun j ↦ x j + (t * s) ^ (j.1 + 1))

/-! ### 3. Spatial $L^p$ Contraction, Additivity, and Approximate-Identity Convergence -/

private lemma measurable_polyShift (d : ℕ) (t : ℝ) :
    Measurable fun p : (Fin d → ℝ) × ℝ ↦ (fun j : Fin d ↦ p.1 j + (t * p.2) ^ (j.1 + 1)) := by
  rw [measurable_pi_iff]
  intro j
  exact ((measurable_pi_apply j).comp measurable_fst).add
    ((measurable_const.mul measurable_snd).pow_const (j.1 + 1))

/-- Measurability of `contPolyAvg d t F`. -/
@[fun_prop]
theorem measurable_contPolyAvg (d : ℕ) (t : ℝ) {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) :
    Measurable (contPolyAvg d t F) := by
  have heq : contPolyAvg d t F = fun x ↦
      ∫ s in Ioc (0 : ℝ) 1, F (fun j ↦ x j + (t * s) ^ (j.1 + 1)) := by
    ext x; rw [contPolyAvg_apply, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [heq]
  have hm : StronglyMeasurable
      (Function.uncurry fun (x : Fin d → ℝ) (s : ℝ) ↦ F (fun j ↦ x j + (t * s) ^ (j.1 + 1))) :=
    (hF.comp (measurable_polyShift d t)).stronglyMeasurable
  exact hm.integral_prod_right.measurable

/-- Measurability of `contPolyMaximalOn d S w`. -/
@[fun_prop]
theorem measurable_contPolyMaximalOn (d : ℕ) (S : Set ℤ) {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : Measurable w) :
    Measurable (contPolyMaximalOn d S w) :=
  Measurable.iSup fun k ↦ Measurable.iSup fun _ ↦
    Measurable.lintegral_prod_right' (hw.comp (measurable_polyShift d ((2 : ℝ) ^ k)))

/-- Measurability of `contPolyMaximalZ d w`. -/
@[fun_prop]
theorem measurable_contPolyMaximalZ (d : ℕ) {w : (Fin d → ℝ) → ℝ≥0∞} (hw : Measurable w) :
    Measurable (contPolyMaximalZ d w) :=
  Measurable.iSup fun k ↦
    Measurable.lintegral_prod_right' (hw.comp (measurable_polyShift d ((2 : ℝ) ^ k)))

/-- Measurability of `contPolyMaximal d w`. -/
@[fun_prop]
theorem measurable_contPolyMaximal (d : ℕ) {w : (Fin d → ℝ) → ℝ≥0∞} (hw : Measurable w) :
    Measurable (contPolyMaximal d w) :=
  Measurable.iSup fun k ↦
    Measurable.lintegral_prod_right' (hw.comp (measurable_polyShift d ((2 : ℝ) ^ k)))

/-- Measurability of `anisoGaussMaximalOn d S w`. -/
@[fun_prop]
theorem measurable_anisoGaussMaximalOn (d : ℕ) (S : Set ℤ) {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : Measurable w) :
    Measurable (anisoGaussMaximalOn d S w) :=
  Measurable.iSup fun k ↦ Measurable.iSup fun _ ↦ by
    have hmeas : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ENNReal.ofReal (anisoGaussKernelZ d k z.2) * w (z.1 + z.2) :=
      ((continuous_anisoGaussKernelZ d k).measurable.ennreal_ofReal.comp measurable_snd).mul
        (hw.comp (measurable_fst.add measurable_snd))
    exact Measurable.lintegral_prod_right' hmeas

/-- Measurability of `anisoGaussMaximalZ d w`. -/
@[fun_prop]
theorem measurable_anisoGaussMaximalZ (d : ℕ) {w : (Fin d → ℝ) → ℝ≥0∞} (hw : Measurable w) :
    Measurable (anisoGaussMaximalZ d w) :=
  Measurable.iSup fun k ↦ by
    have hmeas : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ENNReal.ofReal (anisoGaussKernelZ d k z.2) * w (z.1 + z.2) :=
      ((continuous_anisoGaussKernelZ d k).measurable.ennreal_ofReal.comp measurable_snd).mul
        (hw.comp (measurable_fst.add measurable_snd))
    exact Measurable.lintegral_prod_right' hmeas

/-- Measurability of `anisoGaussMaximal d w`. -/
@[fun_prop]
theorem measurable_anisoGaussMaximal (d : ℕ) {w : (Fin d → ℝ) → ℝ≥0∞} (hw : Measurable w) :
    Measurable (anisoGaussMaximal d w) :=
  Measurable.iSup fun k ↦ by
    have hmeas : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ENNReal.ofReal (anisoGaussKernel d k z.2) * w (z.1 + z.2) := by
      have hK : Continuous (anisoGaussKernel d k) := by
        have hEq : anisoGaussKernel d k = anisoGaussKernelZ d (k : ℤ) := by
          ext y; exact anisoGaussKernel_eq_anisoGaussKernelZ d k y
        rw [hEq]; exact continuous_anisoGaussKernelZ d (k : ℤ)
      exact (hK.measurable.ennreal_ofReal.comp measurable_snd).mul
        (hw.comp (measurable_fst.add measurable_snd))
    exact Measurable.lintegral_prod_right' hmeas

private lemma prod_zpow_two {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ (f i) = (2 : ℝ) ^ (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma anisoGaussKernelZ_scale_add {d : ℕ} (k r : ℤ) (u : Fin d → ℝ) :
    (2 : ℝ) ^ (r * (anisoDim d : ℤ)) * anisoGaussKernelZ d (k + r) (anisoDil d r u) =
      anisoGaussKernelZ d k u := by
  change (2 : ℝ) ^ (r * (anisoDim d : ℤ)) *
    ∏ j : Fin d, (2 : ℝ) ^ (-((k + r) * ((j.1 + 1 : ℕ) : ℤ))) *
      Real.exp (-Real.pi * (anisoScaleZ j r * u j / anisoScaleZ j (k + r)) ^ 2) =
    ∏ j : Fin d, (2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) *
      Real.exp (-Real.pi * (u j / anisoScaleZ j k) ^ 2)
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  have hprod_pow : (2 : ℝ) ^ (r * (anisoDim d : ℤ)) *
      ∏ j : Fin d, (2 : ℝ) ^ (-((k + r) * ((j.1 + 1 : ℕ) : ℤ))) =
      ∏ j : Fin d, (2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) := by
    rw [prod_zpow_two, prod_zpow_two, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, anisoDim_def]
    push_cast; ring
  rw [Finset.prod_mul_distrib, hprod_pow]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [anisoScaleZ_add, mul_comm (anisoScaleZ j k),
    mul_div_mul_left _ _ (anisoScaleZ_pos j r).ne']

/-- Anisotropic dilation covariance of `anisoGaussMaximalOn`. -/
theorem anisoGaussMaximalOn_comp_anisoDil (d : ℕ) (S : Set ℤ) (r : ℤ)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : Measurable w) (x : Fin d → ℝ) :
    anisoGaussMaximalOn d S (fun u ↦ w (anisoDil d r u)) x =
      anisoGaussMaximalOn d ((· + r) '' S) w (anisoDil d r x) := by
  rw [anisoGaussMaximalOn_apply, anisoGaussMaximalOn_apply, iSup_image]
  refine iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  have hmeas_v : Measurable fun y : Fin d → ℝ ↦
      ENNReal.ofReal (anisoGaussKernelZ d (k + r) y) * w (anisoDil d r x + y) :=
    (continuous_anisoGaussKernelZ d (k + r)).measurable.ennreal_ofReal.mul
      (hw.comp (measurable_const.add measurable_id))
  have hmul := congrArg (ENNReal.ofReal ((2 : ℝ) ^ (r * (anisoDim d : ℤ))) * ·)
    (lintegral_comp_anisoDil d r hmeas_v)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
    ENNReal.ofReal_one, one_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmul
  rw [← hmul]
  refine lintegral_congr fun u ↦ ?_
  have hadd : anisoDil d r x + anisoDil d r u = anisoDil d r (x + u) := by
    ext j; exact (mul_add _ _ _).symm
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), anisoGaussKernelZ_scale_add, hadd]

/-- Anisotropic dilation invariance of `anisoGaussMaximalZ`. -/
theorem anisoGaussMaximalZ_comp_anisoDil (d : ℕ) (r : ℤ) {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : Measurable w) (x : Fin d → ℝ) :
    anisoGaussMaximalZ d (fun u ↦ w (anisoDil d r u)) x =
      anisoGaussMaximalZ d w (anisoDil d r x) := by
  rw [← anisoGaussMaximalOn_univ, ← anisoGaussMaximalOn_univ,
    anisoGaussMaximalOn_comp_anisoDil d Set.univ r hw x]
  rw [show (· + r) '' (Set.univ : Set ℤ) = Set.univ from
    Set.ext fun k ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨k - r, trivial, sub_add_cancel k r⟩⟩]

/-- Anisotropic dilation covariance of `contPolyMaximalOn`. -/
theorem contPolyMaximalOn_comp_anisoDil (d : ℕ) (S : Set ℤ) (r : ℤ)
    (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    contPolyMaximalOn d S (fun u ↦ w (anisoDil d r u)) x =
      contPolyMaximalOn d ((· + r) '' S) w (anisoDil d r x) := by
  rw [contPolyMaximalOn_apply, contPolyMaximalOn_apply, iSup_image]
  refine iSup_congr fun k ↦ iSup_congr fun _ ↦ lintegral_congr fun s ↦ ?_
  congr 1
  ext j
  change anisoScaleZ j r * (x j + ((2 : ℝ) ^ k * s) ^ (j.1 + 1)) =
    anisoScaleZ j r * x j + ((2 : ℝ) ^ (k + r) * s) ^ (j.1 + 1)
  rw [mul_add]
  congr 1
  have hpow : anisoScaleZ j r = ((2 : ℝ) ^ r) ^ (j.1 + 1) := by
    rw [anisoScaleZ_def, zpow_mul, zpow_natCast]
  rw [hpow, ← mul_pow, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm r k]

/-- Anisotropic dilation invariance of `contPolyMaximalZ`. -/
theorem contPolyMaximalZ_comp_anisoDil (d : ℕ) (r : ℤ) (w : (Fin d → ℝ) → ℝ≥0∞)
    (x : Fin d → ℝ) :
    contPolyMaximalZ d (fun u ↦ w (anisoDil d r u)) x =
      contPolyMaximalZ d w (anisoDil d r x) := by
  rw [← contPolyMaximalOn_univ, ← contPolyMaximalOn_univ, contPolyMaximalOn_comp_anisoDil]
  have himg : (· + r) '' (Set.univ : Set ℤ) = Set.univ :=
    Set.ext fun k ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨k - r, trivial, sub_add_cancel k r⟩⟩
  rw [himg]

/-- Pointwise extended-norm bound `‖contPolyAvg d t F x‖ₑ ≤ ∫⁻_{s ∈ (0,1]} ‖F(x + γ_t(s))‖ₑ`. -/
theorem enorm_contPolyAvg_le (d : ℕ) (t : ℝ) (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    ‖contPolyAvg d t F x‖ₑ ≤
      ∫⁻ s in Ioc (0 : ℝ) 1, ‖F (fun j ↦ x j + (t * s) ^ (j.1 + 1))‖ₑ := by
  rw [contPolyAvg_apply, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact eNorm_integral_le_lintegral_eNorm _

/-- $L^p$ contraction of the nonnegative curve average (`1 ≤ p < ∞`). -/
theorem lintegral_rpow_curveAvg_le (d : ℕ) (t : ℝ) {p : ℝ} (hp : 1 ≤ p)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ x : Fin d → ℝ,
        (∫⁻ s in Ioc (0 : ℝ) 1, w (fun j ↦ x j + (t * s) ^ (j.1 + 1))) ^ p ≤
      ∫⁻ x : Fin d → ℝ, w x ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure (Fin d → ℝ)))
    (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (f := fun x s ↦ w (fun j ↦ x j + (t * s) ^ (j.1 + 1)))
    (hw.comp (measurable_polyShift d t)).aemeasurable hp
  have hrhs : ∫⁻ s in Ioc (0 : ℝ) 1,
      (∫⁻ x : Fin d → ℝ, w (fun j ↦ x j + (t * s) ^ (j.1 + 1)) ^ p) ^ (1 / p) =
      (∫⁻ x : Fin d → ℝ, w x ^ p) ^ (1 / p) := by
    have hinner : ∀ s : ℝ,
        ∫⁻ x : Fin d → ℝ, w (fun j ↦ x j + (t * s) ^ (j.1 + 1)) ^ p =
          ∫⁻ x : Fin d → ℝ, w x ^ p := fun s ↦
      lintegral_add_right_eq_self (fun x ↦ w x ^ p) (fun j ↦ (t * s) ^ (j.1 + 1))
    simp_rw [hinner, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, mul_one]
  rw [hrhs] at hmink
  have hpow := ENNReal.rpow_le_rpow hmink hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow

/-- $L^p$ contraction of `contPolyAvg d t` for all $1 \le p < \infty$. -/
theorem eLpNorm_contPolyAvg_le (d : ℕ) (t : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) :
    eLpNorm (contPolyAvg d t F) p volume ≤ eLpNorm F p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
  rw [eLpNorm_eq_eLpNorm' hp0 hpt (measurable_contPolyAvg d t hF).aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp0 hpt hF.aestronglyMeasurable]
  simp only [eLpNorm', one_div]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ x : Fin d → ℝ, ‖contPolyAvg d t F x‖ₑ ^ p.toReal
      ≤ ∫⁻ x : Fin d → ℝ,
          (∫⁻ s in Ioc (0 : ℝ) 1, ‖F (fun j ↦ x j + (t * s) ^ (j.1 + 1))‖ₑ) ^ p.toReal :=
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (enorm_contPolyAvg_le d t F x) (by linarith)
    _ ≤ ∫⁻ x : Fin d → ℝ, ‖F x‖ₑ ^ p.toReal :=
        lintegral_rpow_curveAvg_le d t hpr hF.eNorm

/-- For `MemLp F p volume` ($1 \le p < \infty$), the polynomial-curve integrand is integrable
on `(0, 1]` for a.e. $x \in \mathbb{R}^d$. -/
theorem integrable_polyShift_ae (d : ℕ) (t : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) (hFLp : MemLp F p volume) :
    ∀ᵐ x : Fin d → ℝ ∂volume,
      Integrable (fun s : ℝ ↦ F (fun j ↦ x j + (t * s) ^ (j.1 + 1)))
        (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpr0 : 0 < p.toReal := by linarith
  have hfin : ∫⁻ x : Fin d → ℝ,
      (∫⁻ s in Ioc (0 : ℝ) 1, ‖F (fun j ↦ x j + (t * s) ^ (j.1 + 1))‖ₑ) ^ p.toReal < ⊤ := by
    refine (lintegral_rpow_curveAvg_le d t hpr hF.eNorm).trans_lt ?_
    have hlt := hFLp.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hF.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpr0)).mp hlt
  filter_upwards [ae_lt_top (Measurable.pow_const
    (Measurable.lintegral_prod_right' (hF.eNorm.comp (measurable_polyShift d t))) _) hfin.ne]
    with x hx
  have hlt : ∫⁻ s in Ioc (0 : ℝ) 1, ‖F (fun j ↦ x j + (t * s) ^ (j.1 + 1))‖ₑ < ⊤ := by
    by_contra hge
    have htop : ∫⁻ s in Ioc (0 : ℝ) 1, ‖F (fun j ↦ x j + (t * s) ^ (j.1 + 1))‖ₑ = ⊤ :=
      top_unique (not_lt.mp hge)
    change (∫⁻ s in Ioc (0 : ℝ) 1, ‖F (fun j ↦ x j + (t * s) ^ (j.1 + 1))‖ₑ) ^ p.toReal < ⊤ at hx
    rw [htop, ENNReal.top_rpow_of_pos hpr0] at hx
    exact lt_irrefl ⊤ hx
  exact ⟨(hF.comp ((measurable_polyShift d t).comp (measurable_const.prodMk measurable_id)))
    |>.aestronglyMeasurable, hlt⟩

/-- Almost-everywhere additivity of `contPolyAvg d t` on $L^{p_0} + L^{p_1}$. -/
theorem contPolyAvg_add_ae (d : ℕ) (t : ℝ) {p₀ p₁ : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₀t : p₀ ≠ ⊤) (hp₁ : 1 ≤ p₁) (hp₁t : p₁ ≠ ⊤)
    {f₁ f₂ : (Fin d → ℝ) → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁Lp : MemLp f₁ p₀ volume) (hf₂Lp : MemLp f₂ p₁ volume) :
    contPolyAvg d t (f₁ + f₂) =ᵐ[volume] contPolyAvg d t f₁ + contPolyAvg d t f₂ := by
  filter_upwards [integrable_polyShift_ae d t hp₀ hp₀t hf₁ hf₁Lp,
    integrable_polyShift_ae d t hp₁ hp₁t hf₂ hf₂Lp] with x hx₁ hx₂
  simp only [contPolyAvg_apply, Pi.add_apply,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact integral_add hx₁ hx₂

/-- Almost-everywhere additivity of `anisoGaussAvgZ d k` on $L^{p_0} + L^{p_1}$. -/
theorem anisoGaussAvgZ_add_ae_of_memLp (d : ℕ) (k : ℤ) {p₀ p₁ : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₀t : p₀ ≠ ⊤) (hp₁ : 1 ≤ p₁) (hp₁t : p₁ ≠ ⊤)
    {f₁ f₂ : (Fin d → ℝ) → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁Lp : MemLp f₁ p₀ volume) (hf₂Lp : MemLp f₂ p₁ volume) :
    anisoGaussAvgZ d k (f₁ + f₂) =ᵐ[volume] anisoGaussAvgZ d k f₁ + anisoGaussAvgZ d k f₂ := by
  filter_upwards [integrable_anisoGaussKernelZ_mul_shift_ae d k hp₀ hp₀t hf₁ hf₁Lp,
    integrable_anisoGaussKernelZ_mul_shift_ae d k hp₁ hp₁t hf₂ hf₂Lp] with x hx₁ hx₂
  change ∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * (f₁ (x + y) + f₂ (x + y)) =
    (∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f₁ (x + y)) +
      ∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f₂ (x + y)
  simp_rw [mul_add]
  exact integral_add hx₁ hx₂

private lemma anisoGaussKernelZ_scale_zero {d : ℕ} (k : ℤ) (u : Fin d → ℝ) :
    (2 : ℝ) ^ (k * (anisoDim d : ℤ)) * anisoGaussKernelZ d k (anisoDil d k u) =
      anisoGaussKernelZ d 0 u := by
  simpa using anisoGaussKernelZ_scale_add 0 k u

/-- For $f \in C_c(\mathbb{R}^d)$ and $1 < p < \infty$, `anisoGaussAvgZ d (-R) f → f` in $L^p$
as $R \to \infty$. -/
theorem tendsto_eLpNorm_anisoGaussAvgZ_neg {d : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    {f : (Fin d → ℝ) → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Tendsto (fun R : ℕ ↦ eLpNorm (anisoGaussAvgZ d (-(R : ℤ)) f - f) p volume)
      atTop (𝓝 0) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpr0 : 0 < p.toReal := by linarith
  have hf_Lp : MemLp f p volume := hf_cont.memLp_of_hasCompactSupport hf_supp
  have hshift_eq : ∀ v : Fin d → ℝ,
      eLpNorm (fun x : Fin d → ℝ ↦ f (x + v) - f x) p volume =
        (∫⁻ x : Fin d → ℝ, ‖f (x + v) - f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := fun v ↦ by
    have hcm : Continuous fun x : Fin d → ℝ ↦ f (x + v) - f x := by fun_prop
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hcm.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
  have hshift_meas : Measurable fun v : Fin d → ℝ ↦
      eLpNorm (fun x : Fin d → ℝ ↦ f (x + v) - f x) p volume := by
    have h1 : Measurable fun v : Fin d → ℝ ↦
        (∫⁻ x : Fin d → ℝ, ‖f (x + v) - f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
      (((hf_cont.comp (continuous_snd.add continuous_fst)).sub
        (hf_cont.comp continuous_snd)).measurable.eNorm.pow_const p.toReal
          |>.lintegral_prod_right').pow_const (1 / p.toReal)
    have hfun : (fun v : Fin d → ℝ ↦ eLpNorm (fun x : Fin d → ℝ ↦ f (x + v) - f x) p volume) =
        fun v ↦ (∫⁻ x : Fin d → ℝ, ‖f (x + v) - f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
      funext hshift_eq
    rwa [hfun]
  have hdiff_le : ∀ k : ℤ,
      eLpNorm (anisoGaussAvgZ d k f - f) p volume ≤
        ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernelZ d 0 u) *
          eLpNorm (fun x : Fin d → ℝ ↦ f (x + anisoDil d k u) - f x) p volume := fun k ↦ by
    have hpt_x : ∀ x : Fin d → ℝ,
        ‖anisoGaussAvgZ d k f x - f x‖ₑ ≤
          ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernelZ d k y) * ‖f (x + y) - f x‖ₑ := by
      intro x
      have h1 : anisoGaussAvgZ d k f x - f x =
          ∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * (f (x + y) - f x) := by
        have hfx : f x = ∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f x := by
          rw [integral_mul_const, show (∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ)) =
              ((∫ y : Fin d → ℝ, anisoGaussKernelZ d k y : ℝ) : ℂ) from integral_ofReal,
            integral_anisoGaussKernelZ, Complex.ofReal_one, one_mul]
        have hint1 : Integrable (fun y : Fin d → ℝ ↦ (anisoGaussKernelZ d k y : ℂ) * f (x + y))
            volume := by
          obtain ⟨M, hM⟩ := hf_cont.bounded_above_of_compact_support hf_supp
          refine ((integrable_anisoGaussKernelZ d k).norm.const_mul (max M 0)).mono ?_
            (ae_of_all _ fun y ↦ ?_)
          · exact ((Complex.continuous_ofReal.comp
              (continuous_anisoGaussKernelZ d k)).mul
                (hf_cont.comp (continuous_const.add continuous_id))).aestronglyMeasurable
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _)
              (norm_nonneg _)), mul_comm]
            exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
        have hint2 : Integrable (fun y : Fin d → ℝ ↦ (anisoGaussKernelZ d k y : ℂ) * f x) volume :=
          (integrable_anisoGaussKernelZ d k).ofReal.mul_const (f x)
        change (∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f (x + y)) - f x = _
        conv_lhs => rw [hfx]
        rw [← integral_sub hint1 hint2]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      rw [h1]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
      rw [eNorm_mul, ← ofReal_norm (anisoGaussKernelZ d k y : ℂ), Complex.norm_real,
        Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d k y)]
    have hmeas_diff : Measurable (anisoGaussAvgZ d k f - f) :=
      (measurable_anisoGaussAvgZ d k hf_cont.measurable).sub hf_cont.measurable
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hmeas_diff.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
    have hmeas_g : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ENNReal.ofReal (anisoGaussKernelZ d k z.2) * ‖f (z.1 + z.2) - f z.1‖ₑ :=
      ((continuous_anisoGaussKernelZ d k).measurable.ennreal_ofReal.comp measurable_snd).mul
        ((hf_cont.comp (continuous_fst.add continuous_snd)).sub
          (hf_cont.comp continuous_fst)).measurable.eNorm
    have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure (Fin d → ℝ)))
      (ν := (volume : Measure (Fin d → ℝ)))
      (f := fun x y ↦ ENNReal.ofReal (anisoGaussKernelZ d k y) * ‖f (x + y) - f x‖ₑ)
      hmeas_g.aemeasurable hpr.le
    calc (∫⁻ x : Fin d → ℝ, ‖(anisoGaussAvgZ d k f - f) x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∫⁻ x : Fin d → ℝ, (∫⁻ y : Fin d → ℝ,
            ENNReal.ofReal (anisoGaussKernelZ d k y) * ‖f (x + y) - f x‖ₑ) ^ p.toReal) ^
              (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt_x x) hpr0.le)
            (by positivity)
      _ ≤ ∫⁻ y : Fin d → ℝ, (∫⁻ x : Fin d → ℝ,
            (ENNReal.ofReal (anisoGaussKernelZ d k y) * ‖f (x + y) - f x‖ₑ) ^ p.toReal) ^
              (1 / p.toReal) := hmink
      _ = ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernelZ d k y) *
            eLpNorm (fun x : Fin d → ℝ ↦ f (x + y) - f x) p volume := by
          refine lintegral_congr fun y ↦ ?_
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
          rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hpr0.le ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hpr0.ne', ENNReal.rpow_one, hshift_eq]
      _ = ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernelZ d 0 u) *
            eLpNorm (fun x : Fin d → ℝ ↦ f (x + anisoDil d k u) - f x) p volume := by
          have hmeas_v : Measurable fun y : Fin d → ℝ ↦
              ENNReal.ofReal (anisoGaussKernelZ d k y) *
                eLpNorm (fun x : Fin d → ℝ ↦ f (x + y) - f x) p volume :=
            (continuous_anisoGaussKernelZ d k).measurable.ennreal_ofReal.mul hshift_meas
          have hmul := congrArg (ENNReal.ofReal ((2 : ℝ) ^ (k * (anisoDim d : ℤ))) * ·)
            (lintegral_comp_anisoDil d k hmeas_v)
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
            ENNReal.ofReal_one, one_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmul
          rw [← hmul]
          refine lintegral_congr fun u ↦ ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), anisoGaussKernelZ_scale_zero]
  have hbound : ∀ (R : ℕ) (u : Fin d → ℝ),
      ENNReal.ofReal (anisoGaussKernelZ d 0 u) *
        eLpNorm (fun x : Fin d → ℝ ↦ f (x + anisoDil d (-(R : ℤ)) u) - f x) p volume ≤
      ENNReal.ofReal (anisoGaussKernelZ d 0 u) * (2 * eLpNorm f p volume) := fun R u ↦ by
    gcongr
    have hcomp : eLpNorm (fun x : Fin d → ℝ ↦ f (x + anisoDil d (-(R : ℤ)) u)) p volume =
        eLpNorm f p volume := by
      change eLpNorm (f ∘ fun x ↦ x + anisoDil d (-(R : ℤ)) u) p volume = _
      exact eLpNorm_comp_measurePreserving hf_cont.aestronglyMeasurable
        (measurePreserving_add_right volume _)
    calc eLpNorm (fun x : Fin d → ℝ ↦ f (x + anisoDil d (-(R : ℤ)) u) - f x) p volume
        ≤ eLpNorm (fun x : Fin d → ℝ ↦ f (x + anisoDil d (-(R : ℤ)) u)) p volume +
            eLpNorm f p volume := eLpNorm_sub_le hp1
      _ = 2 * eLpNorm f p volume := by rw [hcomp, two_mul]
  have hdom_ne_top : ∫⁻ u : Fin d → ℝ,
      ENNReal.ofReal (anisoGaussKernelZ d 0 u) * (2 * eLpNorm f p volume) ≠ ⊤ := by
    rw [lintegral_mul_const _ (continuous_anisoGaussKernelZ d 0).measurable.ennreal_ofReal]
    have hK1 : ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernelZ d 0 u) = 1 := by
      have h := lintegral_enorm_anisoGaussKernelZ d 0
      simpa only [← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d 0 _)] using h
    rw [hK1, one_mul]
    exact ENNReal.mul_ne_top (by simp) hf_Lp.eLpNorm_ne_top
  have hpt_tendsto : ∀ u : Fin d → ℝ,
      Tendsto (fun R : ℕ ↦ ENNReal.ofReal (anisoGaussKernelZ d 0 u) *
        eLpNorm (fun x : Fin d → ℝ ↦ f (x + anisoDil d (-(R : ℤ)) u) - f x) p volume)
        atTop (𝓝 0) := fun u ↦ by
    have hu_zero : Tendsto (fun R : ℕ ↦ anisoDil d (-(R : ℤ)) u) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro j
      change Tendsto (fun R : ℕ ↦ anisoScaleZ j (-(R : ℤ)) * u j) atTop (𝓝 0)
      have hscale : Tendsto (fun R : ℕ ↦ anisoScaleZ j (-(R : ℤ))) atTop (𝓝 0) := by
        have hrew : (fun R : ℕ ↦ anisoScaleZ j (-(R : ℤ))) =
            fun R : ℕ ↦ (((2 : ℝ) ^ (j.1 + 1))⁻¹) ^ R := by
          ext R
          change (2 : ℝ) ^ (-(R : ℤ) * ((j.1 + 1 : ℕ) : ℤ)) = _
          rw [show -(R : ℤ) * ((j.1 + 1 : ℕ) : ℤ) = -(((j.1 + 1) * R : ℕ) : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast, pow_mul, inv_pow]
        rw [hrew]
        refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega))
      simpa using hscale.mul_const (u j)
    have hshift : Tendsto (fun v : Fin d → ℝ ↦ eLpNorm (fun x ↦ f (x + v) - f x) p volume)
        (𝓝 0) (𝓝 0) := by
      have huc : UniformContinuous f := hf_supp.uniformContinuous_of_continuous hf_cont
      set K : Set (Fin d → ℝ) := (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2) ''
        (tsupport f ×ˢ Metric.closedBall (0 : Fin d → ℝ) 1)
      have hK_comp : IsCompact K :=
        (hf_supp.isCompact.prod (isCompact_closedBall 0 1)).image
          (continuous_fst.add continuous_snd)
      have hK_vol : volume K < ⊤ := hK_comp.measure_lt_top
      have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      rcases eq_or_ne ε ⊤ with rfl | hεt
      · exact Filter.Eventually.of_forall fun _ ↦ le_top
      set M : ℝ≥0∞ := volume K ^ (1 / p.toReal)
      have hM_ne : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_vol.ne
      set δ : ℝ := ε.toReal / (M.toReal + 1)
      have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' hεt) (by positivity)
      rw [Metric.uniformContinuous_iff] at huc
      obtain ⟨η, hη, hη_uc⟩ := huc δ hδ
      filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℝ) (lt_min hη zero_lt_one)] with v hv
      have hv_lt : ‖v‖ < min η 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
      have hv_η : ‖v‖ < η := hv_lt.trans_le (min_le_left _ _)
      have hv_1 : ‖v‖ ≤ 1 := (hv_lt.trans_le (min_le_right _ _)).le
      have hpt_bd : ∀ x : Fin d → ℝ,
          ‖f (x + v) - f x‖ₑ ≤ K.indicator (fun _ ↦ ENNReal.ofReal δ) x := fun x ↦ by
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal (le_of_lt ?_)
          rw [← dist_eq_norm]
          exact hη_uc (by simpa [dist_eq_norm] using hv_η)
        · rw [Set.indicator_of_notMem hx]
          have h1 : x ∉ tsupport f := fun h ↦
            hx ⟨(x, 0), ⟨h, by simp⟩, add_zero x⟩
          have h2 : x + v ∉ tsupport f := fun h ↦
            hx ⟨(x + v, -v), ⟨h, by simpa [Metric.mem_closedBall, dist_zero_right, norm_neg]
              using hv_1⟩, add_neg_cancel_right x v⟩
          rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
            sub_self, eNorm_zero]
      rw [hshift_eq v]
      calc (∫⁻ x : Fin d → ℝ, ‖f (x + v) - f x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
          ≤ (∫⁻ x : Fin d → ℝ, (K.indicator (fun _ ↦ ENNReal.ofReal δ) x) ^ p.toReal) ^
              (1 / p.toReal) :=
            ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt_bd x) hpr0.le)
              (by positivity)
        _ = (∫⁻ x in K, ENNReal.ofReal δ ^ p.toReal) ^ (1 / p.toReal) := by
            congr 1
            rw [← lintegral_indicator hK_meas]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x ∈ K <;> simp [hx, ENNReal.zero_rpow_of_pos hpr0]
        _ = ENNReal.ofReal δ * M := by
            rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
        _ ≤ ε := by
            rw [← ENNReal.ofReal_toReal hM_ne, ← ENNReal.ofReal_toReal hεt,
              ← ENNReal.ofReal_mul hδ.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
            have hε0 : 0 ≤ ε.toReal := ENNReal.toReal_nonneg
            dsimp only [δ]
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
            nlinarith
    have hcomp := hshift.comp hu_zero
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hcomp (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ bot_le) (fun R ↦ hdiff_le (-(R : ℤ)))
  have hmeas_n : ∀ R : ℕ, Measurable fun u : Fin d → ℝ ↦
      ENNReal.ofReal (anisoGaussKernelZ d 0 u) *
        eLpNorm (fun x : Fin d → ℝ ↦ f (x + anisoDil d (-(R : ℤ)) u) - f x) p volume := fun R ↦
    ((continuous_anisoGaussKernelZ d 0).measurable.ennreal_ofReal).mul
      (hshift_meas.comp (measurable_pi_iff.mpr fun j ↦
        measurable_const.mul (measurable_pi_apply j)))
  have hlim := tendsto_lintegral_of_dominated_convergence
    (fun u ↦ ENNReal.ofReal (anisoGaussKernelZ d 0 u) * (2 * eLpNorm f p volume))
    hmeas_n (fun R ↦ ae_of_all _ (hbound R)) hdom_ne_top (ae_of_all _ hpt_tendsto)
  simpa only [lintegral_zero] using hlim

/-- For $1 \le d$, $f \in C_c(\mathbb{R}^d)$, and $1 < p < \infty$,
`anisoGaussAvgZ d R f → 0` in $L^p$ as $R \to \infty$. -/
theorem tendsto_eLpNorm_anisoGaussAvgZ_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ⊤) {f : (Fin d → ℝ) → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Tendsto (fun R : ℕ ↦ eLpNorm (anisoGaussAvgZ d (R : ℤ) f) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpr0 : 0 < p.toReal := by linarith
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hL1_ne : ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ≠ ⊤ := hf_int.2.ne
  have hK_sup : ∀ (R : ℕ) (y : Fin d → ℝ),
      anisoGaussKernelZ d (R : ℤ) y ≤ (2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ))) := fun R y ↦ by
    change ∏ j : Fin d, (2 : ℝ) ^ (-((R : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) *
        Real.exp (-Real.pi * (y j / anisoScaleZ j (R : ℤ)) ^ 2) ≤ _
    calc ∏ j : Fin d, (2 : ℝ) ^ (-((R : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) *
            Real.exp (-Real.pi * (y j / anisoScaleZ j (R : ℤ)) ^ 2)
        ≤ ∏ j : Fin d, (2 : ℝ) ^ (-((R : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) := by
          induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.prod_cons]
            refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
            refine mul_le_of_le_one_right (by positivity) ?_
            rw [Real.exp_le_one_iff]
            have : 0 ≤ Real.pi * (y a / anisoScaleZ a (R : ℤ)) ^ 2 := by positivity
            linarith
      _ = (2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ))) := by
          have hsum : ∏ j : Fin d, (2 : ℝ) ^ (-((R : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) =
              (2 : ℝ) ^ (∑ j : Fin d, -((R : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) := by
            clear y
            induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          rw [hsum]; congr 1
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum, anisoDim_def]
          push_cast; ring
  have hbd : ∀ R : ℕ,
      eLpNorm (anisoGaussAvgZ d (R : ℤ) f) p volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) ^ ((p.toReal - 1) / p.toReal) *
          (∫⁻ x : Fin d → ℝ, ‖f x‖ₑ) := fun R ↦ by
    have hpt_x : ∀ x : Fin d → ℝ,
        ‖anisoGaussAvgZ d (R : ℤ) f x‖ₑ ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) *
            ∫⁻ u : Fin d → ℝ, ‖f u‖ₑ := by
      intro x
      change ‖∫ y : Fin d → ℝ, (anisoGaussKernelZ d (R : ℤ) y : ℂ) * f (x + y)‖ₑ ≤ _
      calc ‖∫ y : Fin d → ℝ, (anisoGaussKernelZ d (R : ℤ) y : ℂ) * f (x + y)‖ₑ
          ≤ ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d (R : ℤ) y : ℂ) * f (x + y)‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) *
              ‖f (x + y)‖ₑ := by
            refine lintegral_mono fun y ↦ ?_
            rw [eNorm_mul, ← ofReal_norm (anisoGaussKernelZ d (R : ℤ) y : ℂ), Complex.norm_real,
              Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d (R : ℤ) y)]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hK_sup R y)) _
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) *
              ∫⁻ u : Fin d → ℝ, ‖f u‖ₑ := by
            have hm_sh : Measurable fun y : Fin d → ℝ ↦ ‖f (x + y)‖ₑ :=
              hf_cont.measurable.eNorm.comp (measurable_const.add measurable_id)
            rw [lintegral_const_mul _ hm_sh, lintegral_add_left_eq_self (fun u ↦ ‖f u‖ₑ) x]
    have hL1 : ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvgZ d (R : ℤ) f x‖ₑ ≤
        ∫⁻ u : Fin d → ℝ, ‖f u‖ₑ := by
      have h := eLpNorm_anisoGaussAvgZ_le d (R : ℤ) le_rfl ENNReal.one_ne_top hf_cont.measurable
      rwa [eLpNorm_one_eq_lintegral_eNorm
        (measurable_anisoGaussAvgZ d (R : ℤ) hf_cont.measurable).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm hf_cont.aestronglyMeasurable] at h
    rw [eLpNorm_eq_eLpNorm' hp0 hpt
      (measurable_anisoGaussAvgZ d (R : ℤ) hf_cont.measurable).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    have hpow_split : ∀ x : Fin d → ℝ,
        ‖anisoGaussAvgZ d (R : ℤ) f x‖ₑ ^ p.toReal ≤
          (ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) *
            ∫⁻ u : Fin d → ℝ, ‖f u‖ₑ) ^ (p.toReal - 1) *
            ‖anisoGaussAvgZ d (R : ℤ) f x‖ₑ := fun x ↦ by
      have heq : ‖anisoGaussAvgZ d (R : ℤ) f x‖ₑ ^ p.toReal =
          ‖anisoGaussAvgZ d (R : ℤ) f x‖ₑ ^ (p.toReal - 1) * ‖anisoGaussAvgZ d (R : ℤ) f x‖ₑ := by
        conv_lhs => rw [← sub_add_cancel p.toReal 1]
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
      rw [heq]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hpt_x x) (by linarith)) _
    calc (∫⁻ x : Fin d → ℝ, ‖anisoGaussAvgZ d (R : ℤ) f x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∫⁻ x : Fin d → ℝ,
            (ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) *
              ∫⁻ u : Fin d → ℝ, ‖f u‖ₑ) ^ (p.toReal - 1) *
              ‖anisoGaussAvgZ d (R : ℤ) f x‖ₑ) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpow_split) (by positivity)
      _ = ((ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) *
            ∫⁻ u : Fin d → ℝ, ‖f u‖ₑ) ^ (p.toReal - 1) *
            ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvgZ d (R : ℤ) f x‖ₑ) ^ (1 / p.toReal) := by
          rw [lintegral_const_mul _ (measurable_anisoGaussAvgZ d (R : ℤ) hf_cont.measurable).eNorm]
      _ ≤ ((ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) *
            ∫⁻ u : Fin d → ℝ, ‖f u‖ₑ) ^ (p.toReal - 1) *
            ∫⁻ u : Fin d → ℝ, ‖f u‖ₑ) ^ (1 / p.toReal) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) ^ ((p.toReal - 1) / p.toReal) *
            (∫⁻ u : Fin d → ℝ, ‖f u‖ₑ) := by
          have hmerge : (ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) *
                ∫⁻ u : Fin d → ℝ, ‖f u‖ₑ) ^ (p.toReal - 1) * (∫⁻ u : Fin d → ℝ, ‖f u‖ₑ) =
              ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) ^ (p.toReal - 1) *
                (∫⁻ u : Fin d → ℝ, ‖f u‖ₑ) ^ p.toReal := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_assoc]
            congr 1
            conv_rhs => rw [← sub_add_cancel p.toReal 1]
            rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
          rw [hmerge, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one, mul_one_div]
  have hrhs_zero : Tendsto (fun R : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) ^ ((p.toReal - 1) / p.toReal) *
        (∫⁻ x : Fin d → ℝ, ‖f x‖ₑ)) atTop (𝓝 0) := by
    have hdim : 0 < anisoDim d := anisoDim_pos hd
    have hbase : Tendsto (fun R : ℕ ↦ (2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) atTop (𝓝 0) := by
      have hrew : (fun R : ℕ ↦ (2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) =
          fun R : ℕ ↦ (((2 : ℝ) ^ (anisoDim d))⁻¹) ^ R := by
        ext R
        rw [show -((R : ℤ) * (anisoDim d : ℤ)) = -((anisoDim d * R : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, pow_mul, inv_pow]
      rw [hrew]
      refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hdim.ne')
    have h1 : Tendsto (fun R : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ))))) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hbase
      simpa [Function.comp_def] using hc
    have h2 : Tendsto (fun R : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-((R : ℤ) * (anisoDim d : ℤ)))) ^ ((p.toReal - 1) / p.toReal))
        atTop (𝓝 0) := by
      have hpos : 0 < (p.toReal - 1) / p.toReal := div_pos (by linarith) hpr0
      have hcont : ContinuousAt (fun x : ℝ≥0∞ ↦ x ^ ((p.toReal - 1) / p.toReal)) 0 :=
        (ENNReal.continuous_rpow_const (y := (p.toReal - 1) / p.toReal)).continuousAt
      have hlim := hcont.tendsto.comp h1
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hpos] using hlim
    have hmul := ENNReal.Tendsto.mul_const h2 (Or.inr hL1_ne)
    simpa [zero_mul] using hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_zero (fun _ ↦ bot_le) hbd

end

end PaperLib.Dynamics.NilfactorGowers
