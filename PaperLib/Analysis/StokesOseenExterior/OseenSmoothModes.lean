module

public import PaperLib.Analysis.StokesOseenExterior.OseenDensity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Smooth Mode-Wise Oseen Solver on $\mathbb{T}_1 \times \mathbb{R}^3$

This module constructs the exact classical smooth solution $(u, Du, D^2 u, W_t, \mathfrak{p},
D\mathfrak{p})$ of the time-periodic Oseen system on $\mathbb{T}_1 \times \mathbb{R}^3$ for any
annulus-bandlimited trigonometric-Schwartz forcing $F \in \mathrm{AnnulusTrigPoly}$ and
$\lambda > 0$:

1. **Annulus Fourier multipliers on Schwartz space**: `annulusMultSchwartz` realizes any smooth
   multiplier on $\mathbb{R}^3 \setminus \{0\}$ as a Schwartz-to-Schwartz operator on
   annulus-bandlimited Schwartz functions, agreeing pointwise with `euclideanFourierMultiplierOp`.
2. **Smoothness and algebraic identities of Oseen symbols**: smoothness on $\mathbb{R}^3 \setminus
   \{0\}$ of the pressure symbol `pSym`, Riesz symbols `rieszSymbol3D`, and Oseen dispersion
   inverse `(oseenDisp lam k ·)⁻¹`.
3. **Mode-wise and space-time smooth Oseen solution**: definitions `pMode`, `dpMode`, `gMode`,
   `uMode`, `duMode`, `d2uMode`, `wtMode` and their trigonometric-Schwartz sums `smoothU`,
   `smoothDu`, `smoothD2u`, `smoothWt`, `smoothP`, `smoothDp`, `smoothG`, together with linearity
   in $F$, pointwise divergence-free and PDE identities, and slicewise stationary Oseen relation.
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior
open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform LineDeriv NNReal SchwartzMap Topology
  ComplexInnerProductSpace

/-! ### Section 1: Annulus Fourier Multipliers and Partial Derivatives on Schwartz Space -/

section AnnulusMultiplierSchwartz

private def annulusBumpOut (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : Euclid3) :=
  ⟨R, 2 * R, hR, by linarith⟩

private def annulusBumpIn (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : Euclid3) :=
  ⟨r / 2, r, by linarith, by linarith⟩

private def annulusCutoff (r R : ℝ) (hr : 0 < r) (hR : r < R) (ξ : Euclid3) : ℝ :=
  annulusBumpOut R (hr.trans hR) ξ - annulusBumpIn r hr ξ

private lemma contDiff_annulusCutoff {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ContDiff ℝ ∞ (annulusCutoff r R hr hR) :=
  (annulusBumpOut R (hr.trans hR)).contDiff.sub (annulusBumpIn r hr).contDiff

private lemma hasCompactSupport_annulusCutoff {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    HasCompactSupport (annulusCutoff r R hr hR) :=
  (annulusBumpOut R (hr.trans hR)).hasCompactSupport.sub (annulusBumpIn r hr).hasCompactSupport

private lemma annulusCutoff_eq_zero_of_lt {r R : ℝ} (hr : 0 < r) (hR : r < R) {ξ : Euclid3}
    (hξ : ‖ξ‖ < r / 2) : annulusCutoff r R hr hR ξ = 0 := by
  unfold annulusCutoff
  have h1 : annulusBumpOut R (hr.trans hR) ξ = 1 :=
    (annulusBumpOut R (hr.trans hR)).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖ξ‖ ≤ R
      exact hξ.le.trans (by linarith))
  have h2 : annulusBumpIn r hr ξ = 1 :=
    (annulusBumpIn r hr).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖ξ‖ ≤ r / 2
      exact hξ.le)
  rw [h1, h2, sub_self]

private lemma annulusCutoff_eq_one_of_mem {r R : ℝ} (hr : 0 < r) (hR : r < R) {ξ : Euclid3}
    (hlo : r ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ R) : annulusCutoff r R hr hR ξ = 1 := by
  unfold annulusCutoff
  have h1 : annulusBumpOut R (hr.trans hR) ξ = 1 :=
    (annulusBumpOut R (hr.trans hR)).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖ξ‖ ≤ R
      exact hhi)
  have h2 : annulusBumpIn r hr ξ = 0 :=
    (annulusBumpIn r hr).zero_of_le_dist (by
      rw [dist_zero_right]
      change r ≤ ‖ξ‖
      exact hlo)
  rw [h1, h2, sub_zero]

private lemma contDiff_annulusCutoff_mul {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : Euclid3 → ℂ} (hm : ContDiffOn ℝ ∞ m {ξ : Euclid3 | ξ ≠ 0}) :
    ContDiff ℝ ∞ (fun ξ : Euclid3 ↦ (annulusCutoff r R hr hR ξ : ℂ) * m ξ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases h0 : ‖ξ‖ < r / 2
  · have hopen : IsOpen (Metric.ball (0 : Euclid3) (r / 2)) := Metric.isOpen_ball
    have hmem : ξ ∈ Metric.ball (0 : Euclid3) (r / 2) := by
      simpa [Metric.mem_ball, dist_zero_right] using h0
    have hcd : ContDiffOn ℝ ∞ (fun η : Euclid3 ↦ (annulusCutoff r R hr hR η : ℂ) * m η)
        (Metric.ball (0 : Euclid3) (r / 2)) :=
      (contDiffOn_const (c := (0 : ℂ))).congr fun η hη ↦ by
        have hlt : ‖η‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hη
        simp [annulusCutoff_eq_zero_of_lt hr hR hlt]
    exact hcd.contDiffAt (hopen.mem_nhds hmem)
  · have hne : ξ ≠ 0 := by
      intro hz
      subst hz
      simp only [norm_zero] at h0
      linarith
    have hopen : IsOpen {η : Euclid3 | η ≠ 0} := isOpen_ne
    have hcd : ContDiffOn ℝ ∞ (fun η : Euclid3 ↦ (annulusCutoff r R hr hR η : ℂ) * m η)
        {η : Euclid3 | η ≠ 0} :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_annulusCutoff hr hR)).contDiffOn.mul hm
    exact hcd.contDiffAt (hopen.mem_nhds hne)

private def annulusMultHat (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (m : Euclid3 → ℂ) (hm : ContDiffOn ℝ ∞ m {ξ : Euclid3 | ξ ≠ 0})
    (ψ : 𝓢(Euclid3, ℂ)) : 𝓢(Euclid3, ℂ) :=
  let hsupp : HasCompactSupport (fun ξ : Euclid3 ↦
      ((annulusCutoff r R hr hR ξ : ℂ) * m ξ) * (𝓕 ψ : 𝓢(Euclid3, ℂ)) ξ) :=
    (((hasCompactSupport_annulusCutoff hr hR).comp_left Complex.ofReal_zero).mul_right).mul_right
  let hcd : ContDiff ℝ ∞ (fun ξ : Euclid3 ↦
      ((annulusCutoff r R hr hR ξ : ℂ) * m ξ) * (𝓕 ψ : 𝓢(Euclid3, ℂ)) ξ) :=
    (contDiff_annulusCutoff_mul hr hR hm).mul ((𝓕 ψ : 𝓢(Euclid3, ℂ)).smooth ⊤)
  hsupp.toSchwartzMap hcd

/-- Schwartz-space realization of a smooth multiplier $m$ on $\mathbb{R}^3 \setminus \{0\}$
acting on Schwartz functions whose Fourier transform is supported in the annulus
$r \le \|\xi\| \le R$. -/
def annulusMultSchwartz (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (m : Euclid3 → ℂ) (hm : ContDiffOn ℝ ∞ m {ξ : Euclid3 | ξ ≠ 0})
    (ψ : 𝓢(Euclid3, ℂ)) : 𝓢(Euclid3, ℂ) :=
  𝓕⁻ (annulusMultHat r R hr hR m hm ψ)

/-- Injectivity of the Fourier transform on Schwartz functions `𝓢(Euclid3, ℂ)`. -/
lemma schwartz_eq_of_fourier_eq {φ ψ : 𝓢(Euclid3, ℂ)}
    (h : ∀ ξ : Euclid3, 𝓕 (φ : Euclid3 → ℂ) ξ = 𝓕 (ψ : Euclid3 → ℂ) ξ) : φ = ψ := by
  have hf : (𝓕 φ : 𝓢(Euclid3, ℂ)) = (𝓕 ψ : 𝓢(Euclid3, ℂ)) := by
    ext ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    exact h ξ
  calc φ = 𝓕⁻ (𝓕 φ : 𝓢(Euclid3, ℂ)) :=
        (SchwartzMap.instFourierPair.fourierInv_fourier_eq φ).symm
    _ = 𝓕⁻ (𝓕 ψ : 𝓢(Euclid3, ℂ)) := congrArg (𝓕⁻ ·) hf
    _ = ψ := SchwartzMap.instFourierPair.fourierInv_fourier_eq ψ

/-- Exact Fourier transform of `annulusMultSchwartz` on annulus-bandlimited Schwartz inputs. -/
lemma fourier_annulusMultSchwartz {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : Euclid3 → ℂ} (hm : ContDiffOn ℝ ∞ m {ξ : Euclid3 | ξ ≠ 0})
    {ψ : 𝓢(Euclid3, ℂ)}
    (hsupp : ∀ ξ : Euclid3, 𝓕 (ψ : Euclid3 → ℂ) ξ ≠ 0 → r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R)
    (ξ : Euclid3) :
    𝓕 (annulusMultSchwartz r R hr hR m hm ψ : Euclid3 → ℂ) ξ =
      m ξ * 𝓕 (ψ : Euclid3 → ℂ) ξ := by
  have h1 : 𝓕 (annulusMultSchwartz r R hr hR m hm ψ : Euclid3 → ℂ) ξ =
      annulusMultHat r R hr hR m hm ψ ξ := by
    rw [annulusMultSchwartz, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  rw [h1]
  have h2 : annulusMultHat r R hr hR m hm ψ ξ =
      ((annulusCutoff r R hr hR ξ : ℂ) * m ξ) * 𝓕 (ψ : Euclid3 → ℂ) ξ := by
    dsimp only [annulusMultHat]
    rw [HasCompactSupport.toSchwartzMap_toFun, SchwartzMap.fourier_coe]
  rw [h2]
  by_cases hψ : 𝓕 (ψ : Euclid3 → ℂ) ξ = 0
  · simp [hψ]
  · obtain ⟨hlo, hhi⟩ := hsupp ξ hψ
    rw [annulusCutoff_eq_one_of_mem hr hR hlo hhi, Complex.ofReal_one, one_mul]

/-- Frequency support preservation under `annulusMultSchwartz`. -/
lemma fourier_annulusMultSchwartz_supp {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : Euclid3 → ℂ} (hm : ContDiffOn ℝ ∞ m {ξ : Euclid3 | ξ ≠ 0})
    {ψ : 𝓢(Euclid3, ℂ)}
    (hsupp : ∀ ξ : Euclid3, 𝓕 (ψ : Euclid3 → ℂ) ξ ≠ 0 → r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R)
    {ξ : Euclid3} (hne : 𝓕 (annulusMultSchwartz r R hr hR m hm ψ : Euclid3 → ℂ) ξ ≠ 0) :
    r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R := by
  rw [fourier_annulusMultSchwartz hr hR hm hsupp] at hne
  exact hsupp ξ (right_ne_zero_of_mul hne)

/-- Pointwise agreement of `annulusMultSchwartz` with `euclideanFourierMultiplierOp`. -/
lemma annulusMultSchwartz_eq_euclideanFourierMultiplierOp {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : Euclid3 → ℂ} (hm : ContDiffOn ℝ ∞ m {ξ : Euclid3 | ξ ≠ 0})
    {ψ : 𝓢(Euclid3, ℂ)}
    (hsupp : ∀ ξ : Euclid3, 𝓕 (ψ : Euclid3 → ℂ) ξ ≠ 0 → r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R)
    (x : Euclid3) :
    annulusMultSchwartz r R hr hR m hm ψ x = euclideanFourierMultiplierOp m ψ x := by
  rw [annulusMultSchwartz, SchwartzMap.fourierInv_coe, euclideanFourierMultiplierOp_apply]
  have heq : (annulusMultHat r R hr hR m hm ψ : Euclid3 → ℂ) =
      fun ξ ↦ m ξ * 𝓕 (ψ : Euclid3 → ℂ) ξ := by
    ext ξ
    have h1 : annulusMultHat r R hr hR m hm ψ ξ =
        𝓕 (annulusMultSchwartz r R hr hR m hm ψ : Euclid3 → ℂ) ξ := by
      rw [annulusMultSchwartz, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    rw [h1, fourier_annulusMultSchwartz hr hR hm hsupp]
  rw [heq]
  congr 1

/-- Fourier transform of a coordinate line derivative of a Schwartz function on $\mathbb{R}^3$. -/
lemma fourier_lineDerivOp_single (a : Fin 3) (ψ : 𝓢(Euclid3, ℂ)) (ξ : Euclid3) :
    𝓕 ((∂_{EuclideanSpace.single a (1 : ℝ)} ψ : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ =
      (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (ξ a : ℂ)) * 𝓕 (ψ : Euclid3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_eq]
  have ht : (inner ℝ · (EuclideanSpace.single a (1 : ℝ))).HasTemperateGrowth :=
    ((innerSL ℝ).flip (EuclideanSpace.single a (1 : ℝ))).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, SchwartzMap.fourier_coe, smul_eq_mul,
    Complex.real_smul, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
  push_cast
  ring

/-- Evaluation of coordinate `lineDerivOp` on a Schwartz function equals `fderiv` along $e_a$. -/
lemma lineDerivOp_single_apply (a : Fin 3) (ψ : 𝓢(Euclid3, ℂ)) (x : Euclid3) :
    (∂_{EuclideanSpace.single a (1 : ℝ)} ψ) x =
      fderiv ℝ (ψ : Euclid3 → ℂ) x (EuclideanSpace.single a (1 : ℝ)) := by
  rfl

/-- Linearity of coordinate `lineDerivOp` on a finite linear combination of Schwartz functions. -/
lemma lineDerivOp_single_finset_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (φ : ι → 𝓢(Euclid3, ℂ)) (a : Fin 3) :
    ∂_{EuclideanSpace.single a (1 : ℝ)} (∑ k ∈ s, c k • φ k) =
      ∑ k ∈ s, c k • ∂_{EuclideanSpace.single a (1 : ℝ)} (φ k) := by
  let L : 𝓢(Euclid3, ℂ) →L[ℂ] 𝓢(Euclid3, ℂ) :=
    (SchwartzMap.evalCLM ℂ Euclid3 ℂ (EuclideanSpace.single a (1 : ℝ))).comp
      (SchwartzMap.fderivCLM ℂ Euclid3 ℂ)
  have hL : ∀ ψ : 𝓢(Euclid3, ℂ), ∂_{EuclideanSpace.single a (1 : ℝ)} ψ = L ψ := fun _ ↦ rfl
  rw [hL, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, ← hL]

/-- Real and imaginary partial derivatives of a complex $C^1$ function on $\mathbb{R}^3$ recombine
into its `fderiv` along $e_a$. -/
lemma partialDerivReal_re_im_eq_fderiv {u : Euclid3 → ℂ} (hu : Differentiable ℝ u)
    (a : Fin 3) (x : Euclid3) :
    (partialDerivReal a (fun y ↦ (u y).re) x : ℂ) +
        Complex.I * (partialDerivReal a (fun y ↦ (u y).im) x : ℂ) =
      fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ)) := by
  have hre : partialDerivReal a (fun y ↦ (u y).re) x =
      (fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))).re := by
    rw [partialDerivReal_apply]
    have hcomp := (Complex.reCLM.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.reCLM ∘ u) x (EuclideanSpace.single a (1 : ℝ)) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  have him : partialDerivReal a (fun y ↦ (u y).im) x =
      (fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))).im := by
    rw [partialDerivReal_apply]
    have hcomp := (Complex.imCLM.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.imCLM ∘ u) x (EuclideanSpace.single a (1 : ℝ)) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
  rw [hre, him, mul_comm Complex.I]
  exact Complex.re_add_im _

/-- Fourier transform of the zero Schwartz function vanishes identically. -/
lemma fourier_zero_schwartz (ξ : Euclid3) :
    𝓕 ((0 : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ = 0 := by
  rw [← SchwartzMap.fourier_coe]
  change (SchwartzMap.fourierTransformCLM ℂ (0 : 𝓢(Euclid3, ℂ))) ξ = 0
  rw [map_zero, zero_apply]

/-- Fourier transform of a finite sum of Schwartz functions. -/
lemma fourier_finsetSum_schwartz {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Euclid3, ℂ))
    (ξ : Euclid3) :
    𝓕 ((∑ i ∈ s, f i : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ =
      ∑ i ∈ s, 𝓕 (f i : Euclid3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe]
  change (SchwartzMap.fourierTransformCLM ℂ (∑ i ∈ s, f i)) ξ = _
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (𝓕 (f i) : 𝓢(Euclid3, ℂ)) ξ = _
  rw [SchwartzMap.fourier_coe]

/-- Fourier transform of a scalar multiple of a Schwartz function. -/
lemma fourier_smul_schwartz (c : ℂ) (ψ : 𝓢(Euclid3, ℂ)) (ξ : Euclid3) :
    𝓕 ((c • ψ : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ = c * 𝓕 (ψ : Euclid3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe]
  change (SchwartzMap.fourierTransformCLM ℂ (c • ψ)) ξ = _
  rw [map_smul, smul_apply, smul_eq_mul]
  change c * (𝓕 ψ : 𝓢(Euclid3, ℂ)) ξ = _
  rw [SchwartzMap.fourier_coe]

/-- Fourier transform of a difference of Schwartz functions. -/
lemma fourier_sub_schwartz (φ ψ : 𝓢(Euclid3, ℂ)) (ξ : Euclid3) :
    𝓕 ((φ - ψ : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ =
      𝓕 (φ : Euclid3 → ℂ) ξ - 𝓕 (ψ : Euclid3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe]
  change (SchwartzMap.fourierTransformCLM ℂ (φ - ψ)) ξ = _
  rw [map_sub, sub_apply]
  change (𝓕 φ : 𝓢(Euclid3, ℂ)) ξ - (𝓕 ψ : 𝓢(Euclid3, ℂ)) ξ = _
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]

/-- Fourier transform of a sum of Schwartz functions. -/
lemma fourier_add_schwartz (φ ψ : 𝓢(Euclid3, ℂ)) (ξ : Euclid3) :
    𝓕 ((φ + ψ : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ =
      𝓕 (φ : Euclid3 → ℂ) ξ + 𝓕 (ψ : Euclid3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe]
  change (SchwartzMap.fourierTransformCLM ℂ (φ + ψ)) ξ = _
  rw [map_add, add_apply]
  change (𝓕 φ : 𝓢(Euclid3, ℂ)) ξ + (𝓕 ψ : 𝓢(Euclid3, ℂ)) ξ = _
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]

/-- Fourier transform of a negated Schwartz function. -/
lemma fourier_neg_schwartz (ψ : 𝓢(Euclid3, ℂ)) (ξ : Euclid3) :
    𝓕 ((-ψ : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ = -𝓕 (ψ : Euclid3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe]
  change (SchwartzMap.fourierTransformCLM ℂ (-ψ)) ξ = _
  rw [map_neg, neg_apply]
  change -(𝓕 ψ : 𝓢(Euclid3, ℂ)) ξ = _
  rw [SchwartzMap.fourier_coe]

end AnnulusMultiplierSchwartz

/-! ### Section 2: Smoothness and Algebra of Oseen Fourier Symbols on $\mathbb{R}^3 \setminus \{0\}$
-/

section OseenSymbolsSmooth

/-- Pressure Fourier multiplier symbol $(-i / (2\pi)) \xi_b / \|\xi\|^2$ on $\mathbb{R}^3$. -/
def pSym (b : Fin 3) (ξ : Euclid3) : ℂ :=
  ((-Complex.I) / ((2 * Real.pi : ℝ) : ℂ)) * (ξ b : ℂ) * (∑ j : Fin 3, (ξ j : ℂ) ^ 2)⁻¹

/-- Definitional unfolding of `pSym`. -/
lemma pSym_def (b : Fin 3) (ξ : Euclid3) :
    pSym b ξ =
      ((-Complex.I) / ((2 * Real.pi : ℝ) : ℂ)) * (ξ b : ℂ) *
        (∑ j : Fin 3, (ξ j : ℂ) ^ 2)⁻¹ := by rfl

/-- Time-periodic Oseen mode dispersion symbol
$D_\lambda(k, \xi) = 2\pi i k + 4\pi^2 \|\xi\|^2 - 2\pi i \lambda \xi_0$. -/
def oseenDisp (lam : ℝ) (k : ℤ) (ξ : Euclid3) : ℂ :=
  Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) + stationaryOseenDisp3D lam ξ

/-- Definitional unfolding of `oseenDisp`. -/
lemma oseenDisp_def (lam : ℝ) (k : ℤ) (ξ : Euclid3) :
    oseenDisp lam k ξ =
      Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) + stationaryOseenDisp3D lam ξ := by rfl

/-- At $k = 0$, `oseenDisp` equals `stationaryOseenDisp3D`. -/
@[simp]
lemma oseenDisp_zero (lam : ℝ) (ξ : Euclid3) :
    oseenDisp lam 0 ξ = stationaryOseenDisp3D lam ξ := by
  simp [oseenDisp_def]

/-- For every $k \in \mathbb{Z}$, `oseenDisp lam k ξ` equals `oscOseenDisp4D lam (k, ξ)`. -/
lemma oseenDisp_eq_oscOseenDisp4D (lam : ℝ) (k : ℤ) (ξ : Euclid3) :
    oseenDisp lam k ξ = oscOseenDisp4D lam (spaceTimeToEuclid4 (k : ℝ) ξ) := by
  rw [oseenDisp_def, stationaryOseenDisp3D_def, oscOseenDisp4D_def, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [spaceTimeToEuclid4_zero, spaceTimeToEuclid4_one, spaceTimeToEuclid4_two,
    spaceTimeToEuclid4_three, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- Non-vanishing of $\sum_j \xi_j^2$ on $\mathbb{R}^3 \setminus \{0\}$. -/
lemma sum_sq_ne_zero_of_ne_zero {ξ : Euclid3} (hξ : ξ ≠ 0) :
    (∑ j : Fin 3, (ξ j : ℂ) ^ 2) ≠ 0 := by
  have heq : (∑ j : Fin 3, (ξ j : ℂ) ^ 2) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  rw [heq]
  exact Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ))

/-- Non-vanishing of `oseenDisp lam k ξ` on $\mathbb{R}^3 \setminus \{0\}$. -/
lemma oseenDisp_ne_zero_of_ne_zero (lam : ℝ) (k : ℤ) {ξ : Euclid3} (hξ : ξ ≠ 0) :
    oseenDisp lam k ξ ≠ 0 := by
  intro h0
  have hre : (oseenDisp lam k ξ).re = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
    rw [oseenDisp_def, stationaryOseenDisp3D_def, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re]
    ring
  have hre0 : (oseenDisp lam k ξ).re = 0 := by rw [h0, Complex.zero_re]
  have hpos : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
    have hnorm : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    positivity
  linarith

/-- Smoothness of `pSym b` on $\mathbb{R}^3 \setminus \{0\}$. -/
lemma contDiffOn_pSym (b : Fin 3) :
    ContDiffOn ℝ ∞ (pSym b) {ξ : Euclid3 | ξ ≠ 0} := by
  have hsum : ContDiff ℝ ∞ (fun ξ : Euclid3 ↦ ∑ j : Fin 3, (ξ j : ℂ) ^ 2) :=
    ContDiff.sum fun j _ ↦
      (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow 2
  have hnum : ContDiff ℝ ∞ (fun ξ : Euclid3 ↦
      ((-Complex.I) / ((2 * Real.pi : ℝ) : ℂ)) * (ξ b : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff)
  exact hnum.contDiffOn.mul
    (hsum.contDiffOn.inv fun ξ (hξ : ξ ≠ 0) ↦ sum_sq_ne_zero_of_ne_zero hξ)

/-- Smoothness of `rieszSymbol3D a b` on $\mathbb{R}^3 \setminus \{0\}$. -/
lemma contDiffOn_rieszSymbol3D (a b : Fin 3) :
    ContDiffOn ℝ ∞ (rieszSymbol3D a b) {ξ : Euclid3 | ξ ≠ 0} := by
  have heq : rieszSymbol3D a b = fun ξ : Euclid3 ↦
      ((ξ a : ℂ) * (ξ b : ℂ)) * (∑ j : Fin 3, (ξ j : ℂ) ^ 2)⁻¹ := by
    ext ξ
    rw [rieszSymbol3D_def]
  rw [heq]
  have hsum : ContDiff ℝ ∞ (fun ξ : Euclid3 ↦ ∑ j : Fin 3, (ξ j : ℂ) ^ 2) :=
    ContDiff.sum fun j _ ↦
      (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow 2
  have hnum : ContDiff ℝ ∞ (fun ξ : Euclid3 ↦ (ξ a : ℂ) * (ξ b : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff).mul
      (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff)
  exact hnum.contDiffOn.mul
    (hsum.contDiffOn.inv fun ξ (hξ : ξ ≠ 0) ↦ sum_sq_ne_zero_of_ne_zero hξ)

/-- Smoothness of `(oseenDisp lam k ·)⁻¹` on $\mathbb{R}^3 \setminus \{0\}$. -/
lemma contDiffOn_oseenDisp_inv (lam : ℝ) (k : ℤ) :
    ContDiffOn ℝ ∞ (fun ξ : Euclid3 ↦ (oseenDisp lam k ξ)⁻¹) {ξ : Euclid3 | ξ ≠ 0} := by
  have hdisp : ContDiff ℝ ∞ (oseenDisp lam k) := by
    have heq : oseenDisp lam k = fun ξ : Euclid3 ↦
        Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) +
          ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (∑ j : Fin 3, (ξ j : ℂ) ^ 2) -
          Complex.I * ((2 * Real.pi * lam : ℝ) : ℂ) * (ξ 0 : ℂ) := by
      ext ξ
      rw [oseenDisp_def, stationaryOseenDisp3D_def, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      push_cast
      ring
    rw [heq]
    have hsum : ContDiff ℝ ∞ (fun ξ : Euclid3 ↦ ∑ j : Fin 3, (ξ j : ℂ) ^ 2) :=
      ContDiff.sum fun j _ ↦
        (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow 2
    exact (contDiff_const.add (contDiff_const.mul hsum)).sub
      (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff))
  exact hdisp.contDiffOn.inv fun ξ (hξ : ξ ≠ 0) ↦ oseenDisp_ne_zero_of_ne_zero lam k hξ

/-- Algebraic identity: $(2\pi i \xi_a) \cdot p^{\mathrm{sym}}_b(\xi) =
m_{a,b}^{\mathrm{Riesz}}(\xi)$. -/
lemma twoPiI_mul_pSym (a b : Fin 3) (ξ : Euclid3) :
    (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (ξ a : ℂ)) * pSym b ξ = rieszSymbol3D a b ξ := by
  rw [pSym_def, rieszSymbol3D_def]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  field_simp [h2pi]
  ring_nf
  rw [Complex.I_sq]
  ring

end OseenSymbolsSmooth

/-! ### Section 3: Mode-Wise and Space-Time Smooth Oseen Solution -/

section SmoothOseenSolution

/-- Pressure mode $\hat{\mathfrak{p}}_k(\xi) = \sum_b p^{\mathrm{sym}}_b(\xi)
\hat{\varphi}_{k,b}(\xi)$. -/
def pMode (F : AnnulusTrigPoly) (k : ℤ) : 𝓢(Euclid3, ℂ) :=
  ∑ b : Fin 3, annulusMultSchwartz F.r F.R F.hr F.hR (pSym b) (contDiffOn_pSym b) (F.φ k b)

/-- Pressure gradient mode $\partial_{x_a} \mathfrak{p}_k$. -/
def dpMode (F : AnnulusTrigPoly) (k : ℤ) (a : Fin 3) : 𝓢(Euclid3, ℂ) :=
  ∑ b : Fin 3, annulusMultSchwartz F.r F.R F.hr F.hR (rieszSymbol3D a b)
    (contDiffOn_rieszSymbol3D a b) (F.φ k b)

/-- Solenoidal forcing mode $g_{k,j} = \varphi_{k,j} - (\nabla \mathfrak{p}_k)_j$. -/
def gMode (F : AnnulusTrigPoly) (k : ℤ) (j : Fin 3) : 𝓢(Euclid3, ℂ) :=
  F.φ k j - dpMode F k j

/-- Velocity mode $\hat{u}_{k,j}(\xi) = D_\lambda(k, \xi)^{-1} \hat{g}_{k,j}(\xi)$. -/
def uMode (lam : ℝ) (F : AnnulusTrigPoly) (k : ℤ) (j : Fin 3) : 𝓢(Euclid3, ℂ) :=
  annulusMultSchwartz F.r F.R F.hr F.hR (fun ξ ↦ (oseenDisp lam k ξ)⁻¹)
    (contDiffOn_oseenDisp_inv lam k) (gMode F k j)

/-- Velocity gradient mode $\partial_{x_a} u_{k,j}$. -/
def duMode (lam : ℝ) (F : AnnulusTrigPoly) (k : ℤ) (j a : Fin 3) : 𝓢(Euclid3, ℂ) :=
  ∂_{EuclideanSpace.single a (1 : ℝ)} (uMode lam F k j)

/-- Velocity Hessian mode $\partial_{x_b} \partial_{x_a} u_{k,j}$. -/
def d2uMode (lam : ℝ) (F : AnnulusTrigPoly) (k : ℤ) (j a b : Fin 3) : 𝓢(Euclid3, ℂ) :=
  ∂_{EuclideanSpace.single b (1 : ℝ)} (duMode lam F k j a)

/-- Time-derivative mode $2\pi i k \, u_{k,j}$. -/
def wtMode (lam : ℝ) (F : AnnulusTrigPoly) (k : ℤ) (j : Fin 3) : 𝓢(Euclid3, ℂ) :=
  (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) • uMode lam F k j

/-- Definitional unfolding of `duMode`. -/
lemma duMode_def (lam : ℝ) (F : AnnulusTrigPoly) (k : ℤ) (j a : Fin 3) :
    duMode lam F k j a = ∂_{EuclideanSpace.single a (1 : ℝ)} (uMode lam F k j) := by rfl

/-- Definitional unfolding of `d2uMode`. -/
lemma d2uMode_def (lam : ℝ) (F : AnnulusTrigPoly) (k : ℤ) (j a b : Fin 3) :
    d2uMode lam F k j a b = ∂_{EuclideanSpace.single b (1 : ℝ)} (duMode lam F k j a) := by rfl

/-- Pointwise formula for `wtMode`. -/
@[simp]
lemma wtMode_apply (lam : ℝ) (F : AnnulusTrigPoly) (k : ℤ) (j : Fin 3) (x : Euclid3) :
    wtMode lam F k j x =
      (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * uMode lam F k j x := by rfl

/-- Fourier transform of `pMode F k`. -/
lemma fourier_pMode (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) (ξ : Euclid3) :
    𝓕 (pMode F k : Euclid3 → ℂ) ξ =
      ∑ b : Fin 3, pSym b ξ * 𝓕 (F.φ k b : Euclid3 → ℂ) ξ := by
  rw [pMode, fourier_finsetSum_schwartz]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact fourier_annulusMultSchwartz F.hr F.hR (contDiffOn_pSym b) (F.hsupp k hk b) ξ

/-- Fourier transform of `dpMode F k a`. -/
lemma fourier_dpMode (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) (a : Fin 3) (ξ : Euclid3) :
    𝓕 (dpMode F k a : Euclid3 → ℂ) ξ =
      ∑ b : Fin 3, rieszSymbol3D a b ξ * 𝓕 (F.φ k b : Euclid3 → ℂ) ξ := by
  rw [dpMode, fourier_finsetSum_schwartz]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact fourier_annulusMultSchwartz F.hr F.hR (contDiffOn_rieszSymbol3D a b) (F.hsupp k hk b) ξ

/-- `dpMode F k a` equals the coordinate line derivative $\partial_{x_a} \mathfrak{p}_k$. -/
lemma dpMode_eq_lineDerivOp_pMode (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) (a : Fin 3) :
    dpMode F k a = ∂_{EuclideanSpace.single a (1 : ℝ)} (pMode F k) := by
  apply schwartz_eq_of_fourier_eq
  intro ξ
  rw [fourier_dpMode F hk a ξ, fourier_lineDerivOp_single, fourier_pMode F hk ξ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_assoc, twoPiI_mul_pSym]

/-- Fourier transform of `gMode F k j`. -/
lemma fourier_gMode (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) (j : Fin 3) (ξ : Euclid3) :
    𝓕 (gMode F k j : Euclid3 → ℂ) ξ =
      𝓕 (F.φ k j : Euclid3 → ℂ) ξ -
        ∑ b : Fin 3, rieszSymbol3D j b ξ * 𝓕 (F.φ k b : Euclid3 → ℂ) ξ := by
  rw [gMode, fourier_sub_schwartz, fourier_dpMode F hk j ξ]

/-- Frequency support of `gMode F k j` lies in the annulus $F.r \le \|\xi\| \le F.R$. -/
lemma fourier_gMode_supp (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) (j : Fin 3) {ξ : Euclid3}
    (hne : 𝓕 (gMode F k j : Euclid3 → ℂ) ξ ≠ 0) : F.r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ F.R := by
  rw [fourier_gMode F hk j ξ] at hne
  by_contra hnot
  have hall : ∀ b : Fin 3, 𝓕 (F.φ k b : Euclid3 → ℂ) ξ = 0 := fun b ↦ by
    by_contra hb
    exact hnot (F.hsupp k hk b ξ hb)
  apply hne
  simp [hall]

/-- Fourier transform of `uMode lam F k j`. -/
lemma fourier_uMode (lam : ℝ) (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) (j : Fin 3)
    (ξ : Euclid3) :
    𝓕 (uMode lam F k j : Euclid3 → ℂ) ξ =
      (oseenDisp lam k ξ)⁻¹ * 𝓕 (gMode F k j : Euclid3 → ℂ) ξ :=
  fourier_annulusMultSchwartz F.hr F.hR (contDiffOn_oseenDisp_inv lam k)
    (fun _ hne ↦ fourier_gMode_supp F hk j hne) ξ

/-- Fourier transform of `duMode lam F k j a`. -/
lemma fourier_duMode (lam : ℝ) (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) (j a : Fin 3)
    (ξ : Euclid3) :
    𝓕 (duMode lam F k j a : Euclid3 → ℂ) ξ =
      (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (ξ a : ℂ)) *
        (oseenDisp lam k ξ)⁻¹ * 𝓕 (gMode F k j : Euclid3 → ℂ) ξ := by
  rw [duMode, fourier_lineDerivOp_single, fourier_uMode lam F hk j ξ]
  ring

/-- Fourier transform of `d2uMode lam F k j a b`. -/
lemma fourier_d2uMode (lam : ℝ) (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) (j a b : Fin 3)
    (ξ : Euclid3) :
    𝓕 (d2uMode lam F k j a b : Euclid3 → ℂ) ξ =
      (((-(4 * Real.pi ^ 2) : ℝ) : ℂ) * ((ξ a : ℂ) * (ξ b : ℂ))) *
        (oseenDisp lam k ξ)⁻¹ * 𝓕 (gMode F k j : Euclid3 → ℂ) ξ := by
  rw [d2uMode, fourier_lineDerivOp_single, fourier_duMode lam F hk j a ξ]
  have hI : (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (ξ b : ℂ)) *
      (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (ξ a : ℂ)) =
      (((-(4 * Real.pi ^ 2) : ℝ) : ℂ) * ((ξ a : ℂ) * (ξ b : ℂ))) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← mul_assoc, ← mul_assoc, hI]

/-- Fourier transform of `wtMode lam F k j`. -/
lemma fourier_wtMode (lam : ℝ) (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) (j : Fin 3)
    (ξ : Euclid3) :
    𝓕 (wtMode lam F k j : Euclid3 → ℂ) ξ =
      (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) *
        (oseenDisp lam k ξ)⁻¹ * 𝓕 (gMode F k j : Euclid3 → ℂ) ξ := by
  rw [wtMode, fourier_smul_schwartz, fourier_uMode lam F hk j ξ]
  ring

/-- Mode-wise divergence-free identity $\sum_j \partial_{x_j} u_{k,j} = 0$. -/
lemma sum_duMode_diag_eq_zero (lam : ℝ) (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) :
    (∑ j : Fin 3, duMode lam F k j j) = 0 := by
  apply schwartz_eq_of_fourier_eq
  intro ξ
  rw [fourier_finsetSum_schwartz, fourier_zero_schwartz]
  by_cases hξ : ξ = 0
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [fourier_duMode lam F hk j j ξ, hξ]
    simp
  · have hsum_ne : (∑ a : Fin 3, (ξ a : ℂ) ^ 2) ≠ 0 := sum_sq_ne_zero_of_ne_zero hξ
    have hg_div : ∑ j : Fin 3, (ξ j : ℂ) * 𝓕 (gMode F k j : Euclid3 → ℂ) ξ = 0 := by
      simp_rw [fourier_gMode F hk _ ξ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ b : Fin 3,
          (∑ j : Fin 3, (ξ j : ℂ) * (rieszSymbol3D j b ξ * 𝓕 (F.φ k b : Euclid3 → ℂ) ξ)) =
            (ξ b : ℂ) * 𝓕 (F.φ k b : Euclid3 → ℂ) ξ := fun b ↦ by
        have hfact : ∀ j : Fin 3,
            (ξ j : ℂ) * (rieszSymbol3D j b ξ * 𝓕 (F.φ k b : Euclid3 → ℂ) ξ) =
              ((ξ j : ℂ) ^ 2) *
                ((∑ a : Fin 3, (ξ a : ℂ) ^ 2)⁻¹ *
                  ((ξ b : ℂ) * 𝓕 (F.φ k b : Euclid3 → ℂ) ξ)) := by
          intro j
          rw [rieszSymbol3D_def]
          ring
        simp_rw [hfact, ← Finset.sum_mul, ← mul_assoc, mul_inv_cancel₀ hsum_ne, one_mul]
      simp_rw [hterm, sub_self]
    have hfactor : ∀ j : Fin 3,
        𝓕 (duMode lam F k j j : Euclid3 → ℂ) ξ =
          (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (oseenDisp lam k ξ)⁻¹) *
            ((ξ j : ℂ) * 𝓕 (gMode F k j : Euclid3 → ℂ) ξ) := fun j ↦ by
      rw [fourier_duMode lam F hk j j ξ]
      ring
    simp_rw [hfactor, ← Finset.mul_sum, hg_div, mul_zero]

/-- Mode-wise classical Oseen PDE identity:
$W_{t,k,j} - \sum_a \partial_{x_a}^2 u_{k,j} - \lambda \partial_{x_0} u_{k,j} + (\nabla
\mathfrak{p}_k)_j = \varphi_{k,j}$. -/
lemma mode_oseen_pde_eq (lam : ℝ) (F : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ F.I) (j : Fin 3) :
    wtMode lam F k j - (∑ a : Fin 3, d2uMode lam F k j a a) -
        (lam : ℂ) • duMode lam F k j 0 + dpMode F k j = F.φ k j := by
  apply schwartz_eq_of_fourier_eq
  intro ξ
  rw [fourier_add_schwartz, fourier_sub_schwartz, fourier_sub_schwartz, fourier_smul_schwartz,
    fourier_finsetSum_schwartz, fourier_wtMode lam F hk j ξ, fourier_duMode lam F hk j 0 ξ,
    fourier_dpMode F hk j ξ]
  have hlap : (∑ a : Fin 3, 𝓕 (d2uMode lam F k j a a : Euclid3 → ℂ) ξ) =
      (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (oseenDisp lam k ξ)⁻¹) *
        𝓕 (gMode F k j : Euclid3 → ℂ) ξ := by
    have h1 : ∀ a : Fin 3,
        𝓕 (d2uMode lam F k j a a : Euclid3 → ℂ) ξ =
          ((ξ a : ℂ) ^ 2) *
            (((-(4 * Real.pi ^ 2) : ℝ) : ℂ) * (oseenDisp lam k ξ)⁻¹ *
              𝓕 (gMode F k j : Euclid3 → ℂ) ξ) := fun a ↦ by
      rw [fourier_d2uMode lam F hk j a a ξ]
      ring
    simp_rw [h1, ← Finset.sum_mul]
    have hnsq : (∑ a : Fin 3, (ξ a : ℂ) ^ 2) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
    rw [hnsq]
    push_cast
    ring
  rw [hlap]
  by_cases hξ : ξ = 0
  · have hφ0 : ∀ b : Fin 3, 𝓕 (F.φ k b : Euclid3 → ℂ) ξ = 0 := fun b ↦ by
      by_contra hne
      have hlo := (F.hsupp k hk b ξ hne).1
      rw [hξ, norm_zero] at hlo
      linarith [F.hr]
    have hg0 : 𝓕 (gMode F k j : Euclid3 → ℂ) ξ = 0 := by
      rw [fourier_gMode F hk j ξ]
      simp [hφ0]
    simp [hg0, hφ0]
  · have hDne : oseenDisp lam k ξ ≠ 0 := oseenDisp_ne_zero_of_ne_zero lam k hξ
    have hcomb :
        (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * (oseenDisp lam k ξ)⁻¹ *
            𝓕 (gMode F k j : Euclid3 → ℂ) ξ -
          (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * (oseenDisp lam k ξ)⁻¹) *
            𝓕 (gMode F k j : Euclid3 → ℂ) ξ -
          (lam : ℂ) * ((Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (ξ 0 : ℂ)) *
            (oseenDisp lam k ξ)⁻¹ * 𝓕 (gMode F k j : Euclid3 → ℂ) ξ) =
          (oseenDisp lam k ξ * (oseenDisp lam k ξ)⁻¹) * 𝓕 (gMode F k j : Euclid3 → ℂ) ξ := by
      rw [oseenDisp_def, stationaryOseenDisp3D_def]
      push_cast
      ring
    rw [hcomb, mul_inv_cancel₀ hDne, one_mul, fourier_gMode F hk j ξ]
    ring

/-- Smooth space-time velocity field `smoothU lam F` on $\mathbb{T}_1 \times \mathbb{R}^3$. -/
def smoothU (lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ trigPolyEval 1 F.I (fun k ↦ uMode lam F k j) z

/-- Smooth space-time velocity gradient `smoothDu lam F`. -/
def smoothDu (lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) : Mat3C :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦ trigPolyEval 1 F.I (fun k ↦ duMode lam F k p.1 p.2) z

/-- Smooth space-time velocity Hessian `smoothD2u lam F`. -/
def smoothD2u (lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) : Hess3C :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 3 × Fin 3 ↦
    trigPolyEval 1 F.I (fun k ↦ d2uMode lam F k p.1 p.2.1 p.2.2) z

/-- Smooth space-time time-derivative field `smoothWt lam F`. -/
def smoothWt (lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ trigPolyEval 1 F.I (fun k ↦ wtMode lam F k j) z

/-- Smooth space-time pressure field `smoothP F`. -/
def smoothP (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) : ℂ :=
  trigPolyEval 1 F.I (pMode F) z

/-- Smooth space-time pressure gradient `smoothDp F`. -/
def smoothDp (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) : Vec3C :=
  WithLp.toLp 2 fun a : Fin 3 ↦ trigPolyEval 1 F.I (fun k ↦ dpMode F k a) z

/-- Smooth solenoidal forcing `smoothG F = F - Dp`. -/
def smoothG (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ trigPolyEval 1 F.I (fun k ↦ gMode F k j) z

/-- Coordinate evaluation of `smoothU`. -/
@[simp]
lemma smoothU_apply (lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3)
    (j : Fin 3) : smoothU lam F z j = trigPolyEval 1 F.I (fun k ↦ uMode lam F k j) z := by rfl

/-- Coordinate evaluation of `smoothDu`. -/
@[simp]
lemma smoothDu_apply (lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3)
    (p : Fin 3 × Fin 3) :
    smoothDu lam F z p = trigPolyEval 1 F.I (fun k ↦ duMode lam F k p.1 p.2) z := by rfl

/-- Coordinate evaluation of `smoothD2u`. -/
@[simp]
lemma smoothD2u_apply (lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3)
    (p : Fin 3 × Fin 3 × Fin 3) :
    smoothD2u lam F z p = trigPolyEval 1 F.I (fun k ↦ d2uMode lam F k p.1 p.2.1 p.2.2) z := by rfl

/-- Coordinate evaluation of `smoothWt`. -/
@[simp]
lemma smoothWt_apply (lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3)
    (j : Fin 3) : smoothWt lam F z j = trigPolyEval 1 F.I (fun k ↦ wtMode lam F k j) z := by rfl

/-- Evaluation of `smoothP`. -/
@[simp]
lemma smoothP_apply (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    smoothP F z = trigPolyEval 1 F.I (pMode F) z := by rfl

/-- Coordinate evaluation of `smoothDp`. -/
@[simp]
lemma smoothDp_apply (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) (a : Fin 3) :
    smoothDp F z a = trigPolyEval 1 F.I (fun k ↦ dpMode F k a) z := by rfl

/-- Coordinate evaluation of `smoothG`. -/
@[simp]
lemma smoothG_apply (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) (j : Fin 3) :
    smoothG F z j = trigPolyEval 1 F.I (fun k ↦ gMode F k j) z := by rfl

/-- Pointwise divergence-free property of `smoothDu lam F`. -/
@[simp]
lemma divOfGrad_smoothDu (lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    divOfGrad (smoothDu lam F z) = 0 := by
  rw [divOfGrad_def]
  simp_rw [smoothDu_apply, trigPolyEval_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [← Finset.mul_sum]
  have hsum : (∑ j : Fin 3, duMode lam F k j j z.2) = 0 := by
    have h0 := congrArg (fun f : 𝓢(Euclid3, ℂ) ↦ f z.2) (sum_duMode_diag_eq_zero lam F hk)
    simpa [sum_apply, zero_apply] using h0
  rw [hsum, mul_zero]

/-- Pointwise classical Oseen PDE identity for the smooth solution. -/
lemma smooth_oseen_pde_pointwise (lam : ℝ) (F : AnnulusTrigPoly)
    (z : AddCircle (1 : ℝ) × Euclid3) (j : Fin 3) :
    smoothWt lam F z j - (∑ a : Fin 3, smoothD2u lam F z (j, a, a)) -
        (lam : ℂ) * smoothDu lam F z (j, 0) + smoothDp F z j = F.eval z j := by
  simp only [smoothWt_apply, smoothD2u_apply, smoothDu_apply, smoothDp_apply,
    AnnulusTrigPoly.eval_apply, trigPolyEval_def]
  rw [Finset.sum_comm (s := Finset.univ) (t := F.I), Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmode := congrArg (fun f : 𝓢(Euclid3, ℂ) ↦ f z.2) (mode_oseen_pde_eq lam F hk j)
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, sum_apply] at hmode
  rw [← hmode, ← Finset.mul_sum]
  ring

/-- Slicewise Schwartz velocity field at time $t \in \mathbb{T}_1$. -/
def smoothUSlice (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) (j : Fin 3) :
    𝓢(Euclid3, ℂ) :=
  ∑ k ∈ F.I, (fourier (T := (1 : ℝ)) k t : ℂ) • uMode lam F k j

/-- Slicewise Schwartz forcing $h_j(t, \cdot) = g_j(t, \cdot) - W_{t,j}(t, \cdot)$ for the
stationary Oseen equation $(-\Delta - \lambda \partial_{x_0}) u_j(t, \cdot) = h_j(t, \cdot)$. -/
def smoothHSlice (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) (j : Fin 3) :
    𝓢(Euclid3, ℂ) :=
  ∑ k ∈ F.I, (fourier (T := (1 : ℝ)) k t : ℂ) • (gMode F k j - wtMode lam F k j)

/-- Evaluation of `smoothUSlice`. -/
lemma smoothUSlice_apply (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) (j : Fin 3)
    (x : Euclid3) :
    smoothUSlice lam F t j x = smoothU lam F (t, x) j := by
  simp [smoothUSlice, smoothU_apply, trigPolyEval_def, sum_apply, smul_apply, smul_eq_mul]

/-- Evaluation of `smoothHSlice`. -/
lemma smoothHSlice_apply (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) (j : Fin 3)
    (x : Euclid3) :
    smoothHSlice lam F t j x = smoothG F (t, x) j - smoothWt lam F (t, x) j := by
  simp [smoothHSlice, smoothG_apply, smoothWt_apply, trigPolyEval_def, sum_apply, smul_apply,
    sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- Slicewise `fderiv` of `smoothUSlice` along $e_a$ equals `smoothDu`. -/
lemma fderiv_smoothUSlice_single (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    (j a : Fin 3) (x : Euclid3) :
    fderiv ℝ (smoothUSlice lam F t j : Euclid3 → ℂ) x (EuclideanSpace.single a (1 : ℝ)) =
      smoothDu lam F (t, x) (j, a) := by
  rw [← lineDerivOp_single_apply, smoothUSlice, lineDerivOp_single_finset_sum_smul]
  simp [duMode_def, smoothDu_apply, trigPolyEval_def, sum_apply, smul_apply, smul_eq_mul]

/-- Slicewise stationary Oseen Fourier relation:
$\mathcal{F}(h_j(t, \cdot))(\xi) = D_\lambda(\xi) \mathcal{F}(u_j(t, \cdot))(\xi)$. -/
theorem fourier_smoothHSlice_eq_stationaryDisp (lam : ℝ) (F : AnnulusTrigPoly)
    (t : AddCircle (1 : ℝ)) (j : Fin 3) (ξ : Euclid3) :
    𝓕 (smoothHSlice lam F t j : Euclid3 → ℂ) ξ =
      stationaryOseenDisp3D lam ξ * 𝓕 (smoothUSlice lam F t j : Euclid3 → ℂ) ξ := by
  rw [smoothHSlice, smoothUSlice, fourier_finsetSum_schwartz, fourier_finsetSum_schwartz,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fourier_smul_schwartz, fourier_smul_schwartz, fourier_sub_schwartz,
    fourier_wtMode lam F hk j ξ, fourier_uMode lam F hk j ξ]
  by_cases hξ : ξ = 0
  · have hg0 : 𝓕 (gMode F k j : Euclid3 → ℂ) ξ = 0 := by
      by_contra hne
      have hlo := (fourier_gMode_supp F hk j hne).1
      rw [hξ, norm_zero] at hlo
      linarith [F.hr]
    simp [hg0]
  · have hDne : oseenDisp lam k ξ ≠ 0 := oseenDisp_ne_zero_of_ne_zero lam k hξ
    have hsplit : stationaryOseenDisp3D lam ξ =
        oseenDisp lam k ξ - Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by
      rw [oseenDisp_def]; ring
    rw [hsplit]
    have h1 : (oseenDisp lam k ξ - Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) *
        ((fourier (T := (1 : ℝ)) k t : ℂ) *
          ((oseenDisp lam k ξ)⁻¹ * 𝓕 (gMode F k j : Euclid3 → ℂ) ξ)) =
        (fourier (T := (1 : ℝ)) k t : ℂ) *
          ((oseenDisp lam k ξ * (oseenDisp lam k ξ)⁻¹) * 𝓕 (gMode F k j : Euclid3 → ℂ) ξ -
            Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (oseenDisp lam k ξ)⁻¹ *
              𝓕 (gMode F k j : Euclid3 → ℂ) ξ) := by ring
    rw [h1, mul_inv_cancel₀ hDne, one_mul]

/- Exact linearity of `smoothP`, `smoothDp`, `smoothG`, `smoothU`, `smoothDu`, `smoothD2u`,
and `smoothWt` under `AnnulusTrigPoly.sub`. -/
section Linearity

private lemma fourier_sub_mode_apply (F G : AnnulusTrigPoly) (k : ℤ)
    (b : Fin 3) (ξ : Euclid3) :
    𝓕 ((F.sub G).φ k b : Euclid3 → ℂ) ξ =
      (if k ∈ F.I then 𝓕 (F.φ k b : Euclid3 → ℂ) ξ else 0) -
        (if k ∈ G.I then 𝓕 (G.φ k b : Euclid3 → ℂ) ξ else 0) := by
  rw [AnnulusTrigPoly.sub_φ, fourier_sub_schwartz]
  congr 1
  · split_ifs
    · rfl
    · exact fourier_zero_schwartz ξ
  · split_ifs
    · rfl
    · exact fourier_zero_schwartz ξ

private lemma trigPolyEval_sub_of_mode_fourier {F G : AnnulusTrigPoly}
    {mFG mF mG : ℤ → 𝓢(Euclid3, ℂ)}
    (h : ∀ k ∈ (F.sub G).I, ∀ ξ : Euclid3,
      𝓕 (mFG k : Euclid3 → ℂ) ξ =
        (if k ∈ F.I then 𝓕 (mF k : Euclid3 → ℂ) ξ else 0) -
          (if k ∈ G.I then 𝓕 (mG k : Euclid3 → ℂ) ξ else 0))
    (z : AddCircle (1 : ℝ) × Euclid3) :
    trigPolyEval 1 (F.sub G).I mFG z =
      trigPolyEval 1 F.I mF z - trigPolyEval 1 G.I mG z := by
  have hmode : ∀ k ∈ (F.sub G).I,
      mFG k = (if k ∈ F.I then mF k else 0) - (if k ∈ G.I then mG k else 0) := fun k hk ↦ by
    apply schwartz_eq_of_fourier_eq
    intro ξ
    rw [h k hk ξ, fourier_sub_schwartz]
    congr 1
    · split_ifs
      · rfl
      · exact (fourier_zero_schwartz ξ).symm
    · split_ifs
      · rfl
      · exact (fourier_zero_schwartz ξ).symm
  simp only [trigPolyEval_def]
  have hsum : ∑ k ∈ (F.sub G).I, fourier k z.1 * mFG k z.2 =
      (∑ k ∈ (F.sub G).I, fourier k z.1 * (if k ∈ F.I then mF k else 0) z.2) -
        (∑ k ∈ (F.sub G).I, fourier k z.1 * (if k ∈ G.I then mG k else 0) z.2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hmode k hk, sub_apply, mul_sub]
  rw [hsum]
  have hF : ∑ k ∈ (F.sub G).I, fourier k z.1 * (if k ∈ F.I then mF k else 0) z.2 =
      ∑ k ∈ F.I, fourier k z.1 * mF k z.2 := by
    rw [AnnulusTrigPoly.sub_I, ← Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_; simp only [hk, ↓reduceIte]
    · intro k _ hk; simp only [hk, ↓reduceIte, zero_apply, mul_zero]
  have hG : ∑ k ∈ (F.sub G).I, fourier k z.1 * (if k ∈ G.I then mG k else 0) z.2 =
      ∑ k ∈ G.I, fourier k z.1 * mG k z.2 := by
    rw [AnnulusTrigPoly.sub_I, ← Finset.sum_subset Finset.subset_union_right]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_; simp only [hk, ↓reduceIte]
    · intro k _ hk; simp only [hk, ↓reduceIte, zero_apply, mul_zero]
  rw [hF, hG]

private lemma fourier_gMode_sub (F G : AnnulusTrigPoly) {k : ℤ} (hk : k ∈ (F.sub G).I)
    (j : Fin 3) (ξ : Euclid3) :
    𝓕 (gMode (F.sub G) k j : Euclid3 → ℂ) ξ =
      (if k ∈ F.I then 𝓕 (gMode F k j : Euclid3 → ℂ) ξ else 0) -
        (if k ∈ G.I then 𝓕 (gMode G k j : Euclid3 → ℂ) ξ else 0) := by
  rw [fourier_gMode (F.sub G) hk j ξ, fourier_sub_mode_apply F G k j ξ]
  simp_rw [fourier_sub_mode_apply F G k _ ξ, mul_sub, Finset.sum_sub_distrib]
  by_cases hkF : k ∈ F.I <;> by_cases hkG : k ∈ G.I
  · simp only [hkF, hkG, ↓reduceIte, fourier_gMode F hkF j ξ, fourier_gMode G hkG j ξ]; ring
  · simp only [hkF, hkG, ↓reduceIte, fourier_gMode F hkF j ξ, mul_zero, Finset.sum_const_zero,
      sub_zero]
  · simp only [hkF, hkG, ↓reduceIte, fourier_gMode G hkG j ξ, mul_zero, Finset.sum_const_zero,
      zero_sub]; ring
  · simp only [hkF, hkG, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self]

/-- Linearity of `smoothP` under `AnnulusTrigPoly.sub`. -/
lemma smoothP_sub (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    smoothP (F.sub G) z = smoothP F z - smoothP G z := by
  refine trigPolyEval_sub_of_mode_fourier (fun k hk ξ ↦ ?_) z
  rw [fourier_pMode (F.sub G) hk ξ]
  simp_rw [fourier_sub_mode_apply F G k _ ξ, mul_sub, Finset.sum_sub_distrib]
  by_cases hkF : k ∈ F.I <;> by_cases hkG : k ∈ G.I <;>
    simp [hkF, hkG, fourier_pMode]

/-- Linearity of `smoothDp` under `AnnulusTrigPoly.sub`. -/
@[simp]
lemma smoothDp_sub (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    smoothDp (F.sub G) z = smoothDp F z - smoothDp G z := by
  ext a
  simp only [PiLp.sub_apply, smoothDp_apply]
  refine trigPolyEval_sub_of_mode_fourier (fun k hk ξ ↦ ?_) z
  rw [fourier_dpMode (F.sub G) hk a ξ]
  simp_rw [fourier_sub_mode_apply F G k _ ξ, mul_sub, Finset.sum_sub_distrib]
  by_cases hkF : k ∈ F.I <;> by_cases hkG : k ∈ G.I <;>
    simp [hkF, hkG, fourier_dpMode]

/-- Linearity of `smoothU` under `AnnulusTrigPoly.sub`. -/
@[simp]
lemma smoothU_sub (lam : ℝ) (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    smoothU lam (F.sub G) z = smoothU lam F z - smoothU lam G z := by
  ext j
  simp only [PiLp.sub_apply, smoothU_apply]
  refine trigPolyEval_sub_of_mode_fourier (fun k hk ξ ↦ ?_) z
  rw [fourier_uMode lam (F.sub G) hk j ξ, fourier_gMode_sub F G hk j ξ, mul_sub]
  by_cases hkF : k ∈ F.I <;> by_cases hkG : k ∈ G.I <;>
    simp [hkF, hkG, fourier_uMode]

/-- Linearity of `smoothDu` under `AnnulusTrigPoly.sub`. -/
@[simp]
lemma smoothDu_sub (lam : ℝ) (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    smoothDu lam (F.sub G) z = smoothDu lam F z - smoothDu lam G z := by
  ext ⟨j, a⟩
  simp only [PiLp.sub_apply, smoothDu_apply]
  refine trigPolyEval_sub_of_mode_fourier (fun k hk ξ ↦ ?_) z
  rw [fourier_duMode lam (F.sub G) hk j a ξ, fourier_gMode_sub F G hk j ξ, mul_sub]
  by_cases hkF : k ∈ F.I <;> by_cases hkG : k ∈ G.I <;>
    simp [hkF, hkG, fourier_duMode]

/-- Linearity of `smoothD2u` under `AnnulusTrigPoly.sub`. -/
@[simp]
lemma smoothD2u_sub (lam : ℝ) (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    smoothD2u lam (F.sub G) z = smoothD2u lam F z - smoothD2u lam G z := by
  ext ⟨j, a, b⟩
  simp only [PiLp.sub_apply, smoothD2u_apply]
  refine trigPolyEval_sub_of_mode_fourier (fun k hk ξ ↦ ?_) z
  rw [fourier_d2uMode lam (F.sub G) hk j a b ξ, fourier_gMode_sub F G hk j ξ, mul_sub]
  by_cases hkF : k ∈ F.I <;> by_cases hkG : k ∈ G.I <;>
    simp [hkF, hkG, fourier_d2uMode]

/-- Linearity of `smoothWt` under `AnnulusTrigPoly.sub`. -/
@[simp]
lemma smoothWt_sub (lam : ℝ) (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    smoothWt lam (F.sub G) z = smoothWt lam F z - smoothWt lam G z := by
  ext j
  simp only [PiLp.sub_apply, smoothWt_apply]
  refine trigPolyEval_sub_of_mode_fourier (fun k hk ξ ↦ ?_) z
  rw [fourier_wtMode lam (F.sub G) hk j ξ, fourier_gMode_sub F G hk j ξ, mul_sub]
  by_cases hkF : k ∈ F.I <;> by_cases hkG : k ∈ G.I <;>
    simp [hkF, hkG, fourier_wtMode]

end Linearity

end SmoothOseenSolution

end TauCeti.PDE
