module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.Frechet

/-!
# Anisotropic Refinable Mollifiers and Dyadic Kernels

This module develops anisotropic dilations and rescaled test functions on $\mathbb{R}^d$,
test-function convolution with derivative and LF-topology convergence estimates, iterated dyadic
convolution kernels, and the existence of compactly supported smooth refinable anisotropic
mollifiers.

## Main declarations

* `ProbabilityTheory.anisoDil`, `ProbabilityTheory.anisoDilCLE`, `ProbabilityTheory.anisoScale`:
  inverse anisotropic dilations and anisotropically rescaled test functions on $\mathbb{R}^d$.
* `ProbabilityTheory.convTF`, `ProbabilityTheory.tendsto_convTF_of_shrinking`:
  convolution of test functions in $\mathcal{D}(\mathbb{R}^d, \mathbb{R})$, derivative bounds, and
  convergence in the LF topology under shrinking mollifiers.
* `ProbabilityTheory.dScale`, `ProbabilityTheory.iterKern`:
  dyadic rescaling and iterated dyadic convolution kernels.
* `ProbabilityTheory.exists_refinable_mollifier`: existence of even nonnegative compactly supported
  smooth kernels $\varrho, \phi_0 \in \mathcal{D}(\mathbb{R}^d, \mathbb{R})$ satisfying the exact
  dyadic refinement equation $\phi_0 = \varrho_{1/2} \star \phi_{1/2}$.
-/

public section

open Finset MeasureTheory TopologicalSpace ContinuousLinearMap Filter
open scoped Distributions Topology Convolution Pointwise

namespace ProbabilityTheory

/-! ### Anisotropic dilations and rescaled test functions -/

section AnisotropicDilation

/-- Inverse anisotropic dilation $\Lambda_{\mathfrak{s}, \lambda}^{-1}(z)_i =
\lambda^{-\mathfrak{s}_i} z_i$. -/
@[expose]
noncomputable def anisoDil {d : ℕ} (s : Fin d → ℕ) (lam : ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ lam ^ (-(s i : ℤ)) * z i

@[simp] theorem anisoDil_apply {d : ℕ} (s : Fin d → ℕ) (lam : ℝ) (z : Fin d → ℝ) (i : Fin d) :
    anisoDil s lam z i = lam ^ (-(s i : ℤ)) * z i := rfl

/-- Continuous linear equivalence implementing inverse anisotropic dilation. -/
@[expose]
noncomputable def anisoDilCLE {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) where
  toFun := anisoDil s lam
  invFun z i := lam ^ (s i : ℤ) * z i
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp; ring
  left_inv _ := by
    ext i; simp only [anisoDil_apply]
    rw [← mul_assoc, ← zpow_add₀ hlam.ne', add_neg_cancel, zpow_zero, one_mul]
  right_inv _ := by
    ext i; simp only [anisoDil_apply]
    rw [← mul_assoc, ← zpow_add₀ hlam.ne', neg_add_cancel, zpow_zero, one_mul]
  continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

@[simp] theorem anisoDilCLE_apply {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam)
    (z : Fin d → ℝ) : anisoDilCLE s hlam z = anisoDil s lam z := rfl

private lemma det_anisoDilCLE {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    LinearMap.det ((anisoDilCLE s hlam : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
      (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = lam ^ (-(∑ i : Fin d, s i : ℤ)) := by
  have heq : ((anisoDilCLE s hlam : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
      (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      Matrix.toLin' (Matrix.diagonal fun i ↦ lam ^ (-(s i : ℤ))) := by
    ext z i; simp [anisoDilCLE, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [heq, LinearMap.det_toLin', Matrix.det_diagonal]
  simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← Nat.cast_sum, zpow_natCast]

/-- Change of variables for inverse anisotropic dilation composed with translation. -/
theorem integral_anisoDil_sub {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (g : (Fin d → ℝ) → ℝ) :
    ∫ y, lam ^ (-(∑ i : Fin d, s i : ℤ)) * g (anisoDil s lam (y - x)) = ∫ z, g z := by
  let L := anisoDilCLE s hlam
  have hdet : LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      lam ^ (-(∑ i : Fin d, s i : ℤ)) := det_anisoDilCLE s hlam
  have hdet_ne : LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 := by
    rw [hdet]; exact zpow_ne_zero _ hlam.ne'
  have hpos : 0 < lam ^ (-(∑ i : Fin d, s i : ℤ)) := zpow_pos hlam _
  rw [integral_const_mul]
  change lam ^ (-(∑ i : Fin d, s i : ℤ)) * ∫ y, g (L (y - x)) = _
  rw [integral_sub_right_eq_self (fun y ↦ g (L y)) x]
  have hmap := (integral_map_equiv (μ := volume) L.toHomeomorph.toMeasurableEquiv g).symm
  change lam ^ (-(∑ i : Fin d, s i : ℤ)) * ∫ y, g (L.toHomeomorph.toMeasurableEquiv y) = _
  rw [hmap]
  have hmeas : Measure.map L.toHomeomorph.toMeasurableEquiv (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal |(LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹| •
        (volume : Measure (Fin d → ℝ)) :=
    Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_ne volume
  rw [hmeas, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    hdet, abs_of_pos (inv_pos.mpr hpos), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Anisotropically rescaled test function
$\varphi_x^\lambda(y) = \lambda^{-|\mathfrak{s}|} \varphi(\Lambda_{\mathfrak{s},\lambda}^{-1}(y-x))$
in $\mathcal{D}(\mathbb{R}^d, \mathbb{R})$. -/
@[expose]
noncomputable def anisoScale {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) where
  toFun y := lam ^ (-(∑ i : Fin d, s i : ℤ)) * φ (anisoDil s lam (y - x))
  contDiff' := by
    have haff : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin d → ℝ ↦ anisoDil s lam (y - x)) :=
      contDiff_pi.mpr fun i ↦ by
        simpa only [anisoDil_apply, Pi.sub_apply] using
          (contDiff_const (c := lam ^ (-(s i : ℤ)))).mul
            ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).sub (contDiff_const (c := x i)))
    exact contDiff_const.mul (φ.contDiff.comp haff)
  hasCompactSupport' := by
    let h : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
      (Homeomorph.subRight x).trans (anisoDilCLE s hlam).toHomeomorph
    exact (φ.hasCompactSupport.comp_homeomorph h).mul_left
  tsupport_subset' := Set.subset_univ _

@[simp] theorem anisoScale_apply {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (y : Fin d → ℝ) :
    anisoScale s x hlam φ y =
      lam ^ (-(∑ i : Fin d, s i : ℤ)) * φ (anisoDil s lam (y - x)) := rfl

theorem anisoScale_zero_sub {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (y : Fin d → ℝ) :
    anisoScale s 0 hlam φ (y - x) = anisoScale s x hlam φ y := by
  simp [anisoScale_apply]

theorem anisoScale_nonneg {d : ℕ} {s : Fin d → ℕ} (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ : ∀ z, 0 ≤ φ z) (y : Fin d → ℝ) : 0 ≤ anisoScale s x hlam φ y :=
  mul_nonneg (zpow_nonneg hlam.le _) (hφ _)

theorem anisoScale_even {d : ℕ} {s : Fin d → ℕ} {lam : ℝ} (hlam : 0 < lam)
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hφ : ∀ z, φ (-z) = φ z) (y : Fin d → ℝ) :
    anisoScale s 0 hlam φ (-y) = anisoScale s 0 hlam φ y := by
  simp only [anisoScale_apply, sub_zero]
  have hneg : anisoDil s lam (-y) = -anisoDil s lam y := by
    ext i; simp [anisoDil_apply]
  rw [hneg, hφ]

theorem anisoScale_comm_pts {d : ℕ} {s : Fin d → ℕ} {lam : ℝ} (hlam : 0 < lam)
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hφ : ∀ z, φ (-z) = φ z) (x y : Fin d → ℝ) :
    anisoScale s x hlam φ y = anisoScale s y hlam φ x := by
  rw [← anisoScale_zero_sub s x hlam φ y, ← anisoScale_zero_sub s y hlam φ x,
    ← neg_sub x y, anisoScale_even hlam hφ]

theorem integral_anisoScale {d : ℕ} {s : Fin d → ℕ} (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    ∫ y, (anisoScale s x hlam φ : (Fin d → ℝ) → ℝ) y = ∫ z, (φ : (Fin d → ℝ) → ℝ) z :=
  integral_anisoDil_sub s x hlam φ

theorem integral_abs_anisoScale {d : ℕ} {s : Fin d → ℕ} (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    ∫ y, |(anisoScale s x hlam φ : (Fin d → ℝ) → ℝ) y| = ∫ z, |(φ : (Fin d → ℝ) → ℝ) z| := by
  have hfun : (fun y ↦ |(anisoScale s x hlam φ : (Fin d → ℝ) → ℝ) y|) =
      fun y ↦ lam ^ (-(∑ i : Fin d, s i : ℤ)) * |φ (anisoDil s lam (y - x))| := by
    ext y; rw [anisoScale_apply, abs_mul, abs_of_pos (zpow_pos hlam _)]
  rw [hfun]; exact integral_anisoDil_sub s x hlam (fun z ↦ |φ z|)

theorem anisoScale_comp {d : ℕ} (s : Fin d → ℕ) {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    anisoScale s 0 h₁ (anisoScale s 0 h₂ φ) = anisoScale s 0 (mul_pos h₁ h₂) φ := by
  ext y
  simp only [anisoScale_apply, sub_zero]
  rw [← mul_assoc, ← mul_zpow]
  congr 2
  ext i
  simp only [anisoDil_apply]
  rw [← mul_assoc, ← mul_zpow, mul_comm lam₂ lam₁]

theorem tsupport_anisoScale_coord {d : ℕ} {s : Fin d → ℕ} (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} {R : ℝ}
    (hsupp : tsupport (φ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 R) :
    tsupport (anisoScale s x hlam φ : (Fin d → ℝ) → ℝ) ⊆
      {y : Fin d → ℝ | ∀ i, |y i - x i| ≤ R * lam ^ s i} := by
  have hclosed : IsClosed {y : Fin d → ℝ | ∀ i, |y i - x i| ≤ R * lam ^ s i} := by
    have : {y : Fin d → ℝ | ∀ i, |y i - x i| ≤ R * lam ^ s i} =
        ⋂ i : Fin d, {y : Fin d → ℝ | |y i - x i| ≤ R * lam ^ s i} := by ext y; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le
      (continuous_abs.comp ((continuous_apply i).sub continuous_const)) continuous_const
  refine closure_minimal (fun y hy i ↦ ?_) hclosed
  simp only [Function.mem_support, anisoScale_apply] at hy
  have hmem : anisoDil s lam (y - x) ∈ Metric.closedBall (0 : Fin d → ℝ) R :=
    hsupp (subset_tsupport (φ : (Fin d → ℝ) → ℝ) (right_ne_zero_of_mul hy))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hi : |lam ^ (-(s i : ℤ)) * (y i - x i)| ≤ R := by
    simpa [anisoDil_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (anisoDil s lam (y - x)) i).trans hmem
  rw [abs_mul, abs_of_pos (zpow_pos hlam _), zpow_neg, zpow_natCast] at hi
  have hpow_pos : (0 : ℝ) < lam ^ s i := pow_pos hlam _
  calc |y i - x i| = ((lam ^ s i)⁻¹ * |y i - x i|) * lam ^ s i := by
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
    _ ≤ R * lam ^ s i := mul_le_mul_of_nonneg_right hi hpow_pos.le

theorem tsupport_anisoScale_closedBall {d : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport (φ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 R) :
    tsupport (anisoScale s 0 hlam φ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (R * lam) := by
  intro y hy
  have hcoord := tsupport_anisoScale_coord 0 hlam hsupp hy
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hR hlam.le)).mpr fun i ↦ ?_
  have hpow : lam ^ s i ≤ lam :=
    (pow_le_pow_of_le_one hlam.le hlam1 (hs i)).trans_eq (pow_one lam)
  simpa [Real.norm_eq_abs] using (hcoord i).trans (mul_le_mul_of_nonneg_left hpow hR)

end AnisotropicDilation

/-! ### Convolution of test functions and derivative bounds -/

section TestConvolution

/-- Convolution of two test functions in $\mathcal{D}(\mathbb{R}^d, \mathbb{R})$. -/
@[expose]
noncomputable def convTF {d : ℕ} (f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) where
  toFun := (f : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] (g : (Fin d → ℝ) → ℝ)
  contDiff' := HasCompactSupport.contDiff_convolution_right (L := lsmul ℝ ℝ) (μ := volume)
    g.hasCompactSupport f.continuous.locallyIntegrable g.contDiff
  hasCompactSupport' := f.hasCompactSupport.convolution (lsmul ℝ ℝ) g.hasCompactSupport
  tsupport_subset' := Set.subset_univ _

theorem coe_convTF {d : ℕ} (f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    (convTF f g : (Fin d → ℝ) → ℝ) =
      (f : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] (g : (Fin d → ℝ) → ℝ) := rfl

@[simp] theorem convTF_apply {d : ℕ} (f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (x : Fin d → ℝ) :
    convTF f g x = ∫ t, (f : (Fin d → ℝ) → ℝ) t * (g : (Fin d → ℝ) → ℝ) (x - t) := by
  change ((f : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] (g : (Fin d → ℝ) → ℝ)) x = _
  simp [convolution_def]

theorem convTF_comm {d : ℕ} (f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    convTF f g = convTF g f := by
  ext x
  simp only [convTF_apply]
  have h := integral_sub_left_eq_self
    (fun t : Fin d → ℝ ↦ (f : (Fin d → ℝ) → ℝ) t * (g : (Fin d → ℝ) → ℝ) (x - t)) volume x
  simpa [sub_sub_cancel, mul_comm] using h.symm

theorem convTF_assoc {d : ℕ} (f g h : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    convTF (convTF f g) h = convTF f (convTF g h) := by
  obtain ⟨M, hM⟩ := h.continuous.bounded_above_of_compact_support h.hasCompactSupport
  have hf : Integrable (f : (Fin d → ℝ) → ℝ) volume :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg : Integrable (g : (Fin d → ℝ) → ℝ) volume :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have heq := MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le
    (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (fun x y z ↦ by simp [mul_assoc])
    (μ := volume) hf hg h.continuous.aestronglyMeasurable (ae_of_all _ hM)
  exact TestFunction.ext fun x ↦ congrFun heq x

theorem convTF_nonneg {d : ℕ} {f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (x : Fin d → ℝ) : 0 ≤ convTF f g x := by
  rw [convTF_apply]
  exact integral_nonneg fun t ↦ mul_nonneg (hf t) (hg (x - t))

theorem convTF_even {d : ℕ} {f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hf : ∀ z, f (-z) = f z) (hg : ∀ z, g (-z) = g z) (x : Fin d → ℝ) :
    convTF f g (-x) = convTF f g x := by
  simp only [convTF_apply]
  have h := integral_neg_eq_self
    (fun t : Fin d → ℝ ↦ (f : (Fin d → ℝ) → ℝ) t * (g : (Fin d → ℝ) → ℝ) (-x - t)) volume
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hsub : -x - -t = -(x - t) := by abel
  dsimp only
  rw [hf t, hsub, hg (x - t)]

theorem integral_convTF {d : ℕ} (f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    ∫ x, (convTF f g : (Fin d → ℝ) → ℝ) x =
      (∫ x, (f : (Fin d → ℝ) → ℝ) x) * (∫ x, (g : (Fin d → ℝ) → ℝ) x) := by
  have hf : Integrable (f : (Fin d → ℝ) → ℝ) volume :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg : Integrable (g : (Fin d → ℝ) → ℝ) volume :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  exact MeasureTheory.integral_convolution (lsmul ℝ ℝ) hf hg

theorem tsupport_convTF_subset_closedBall {d : ℕ} {f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {R₁ R₂ : ℝ} (hf : tsupport (f : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 R₁)
    (hg : tsupport (g : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 R₂) :
    tsupport (convTF f g : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (R₁ + R₂) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  have hmem := MeasureTheory.support_convolution_subset (lsmul ℝ ℝ) hx
  rcases Set.mem_add.mp hmem with ⟨u, hu, v, hv, rfl⟩
  have hu' : ‖u‖ ≤ R₁ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hf (subset_tsupport _ hu)
  have hv' : ‖v‖ ≤ R₂ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hg (subset_tsupport _ hv)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le u v).trans (add_le_add hu' hv')

theorem anisoScale_convTF {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam)
    (f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    anisoScale s 0 hlam (convTF f g) =
      convTF (anisoScale s 0 hlam f) (anisoScale s 0 hlam g) := by
  ext z
  simp only [anisoScale_apply, convTF_apply, sub_zero]
  have hlin : ∀ t : Fin d → ℝ,
      anisoDil s lam (z - t) = anisoDil s lam z - anisoDil s lam t := fun t ↦ by
    ext i; simp [anisoDil_apply, mul_sub]
  calc lam ^ (-(∑ i : Fin d, s i : ℤ)) * ∫ u, (f : (Fin d → ℝ) → ℝ) u * g (anisoDil s lam z - u)
      = lam ^ (-(∑ i : Fin d, s i : ℤ)) *
          ∫ t, lam ^ (-(∑ i : Fin d, s i : ℤ)) *
            ((f : (Fin d → ℝ) → ℝ) (anisoDil s lam (t - 0)) *
              g (anisoDil s lam z - anisoDil s lam (t - 0))) := by
        rw [integral_anisoDil_sub s 0 hlam
          (fun u ↦ (f : (Fin d → ℝ) → ℝ) u * g (anisoDil s lam z - u))]
    _ = ∫ t, (lam ^ (-(∑ i : Fin d, s i : ℤ)) * f (anisoDil s lam t)) *
          (lam ^ (-(∑ i : Fin d, s i : ℤ)) * g (anisoDil s lam (z - t))) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [sub_zero, hlin t]; ring

private lemma iteratedFDeriv_convTF_apply {d : ℕ} (f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (m : ℕ) (z : Fin d → ℝ) :
    iteratedFDeriv ℝ m (convTF f g : (Fin d → ℝ) → ℝ) z =
      ∫ t, (g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t) := by
  rw [convTF_comm f g, coe_convTF]
  have h := HasCompactSupport.iteratedFDeriv_convolution_right (L := lsmul ℝ ℝ) (μ := volume)
    f.hasCompactSupport g.continuous.locallyIntegrable f.contDiff (n := m) (by simp)
  rw [h, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  ext v
  simp [ContinuousLinearMap.compContinuousMultilinearMapL_apply, smul_eq_mul]

/-- Convolution with a nonnegative normalized test function does not increase derivative norms. -/
theorem norm_iteratedFDeriv_convTF_le {d : ℕ} {f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∫ t, (g : (Fin d → ℝ) → ℝ) t = 1)
    {m : ℕ} {B : ℝ} (hB : ∀ u, ‖iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) u‖ ≤ B)
    (z : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ m (convTF f g : (Fin d → ℝ) → ℝ) z‖ ≤ B := by
  rw [iteratedFDeriv_convTF_apply]
  have hg_int : Integrable (g : (Fin d → ℝ) → ℝ) volume :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hle : ∫ t, ‖(g : (Fin d → ℝ) → ℝ) t •
      iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t)‖ ≤ ∫ t, (g : (Fin d → ℝ) → ℝ) t * B := by
    have hcont : Continuous (fun t : Fin d → ℝ ↦
        (g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t)) :=
      g.continuous.smul ((f.contDiff.continuous_iteratedFDeriv (m := m) (by simp)).comp
        (continuous_const.sub continuous_id))
    have hcs : HasCompactSupport (fun t : Fin d → ℝ ↦
        (g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t)) :=
      g.hasCompactSupport.smul_right
    refine integral_mono (hcont.integrable_of_hasCompactSupport hcs).norm (hg_int.mul_const B)
      fun t ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg0 t)]
    exact mul_le_mul_of_nonneg_left (hB (z - t)) (hg0 t)
  calc ‖∫ t, (g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t)‖
      ≤ ∫ t, ‖(g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, (g : (Fin d → ℝ) → ℝ) t * B := hle
    _ = B := by rw [integral_mul_const, hg1, one_mul]

/-- Convolution with a normalized bump of radius $\delta$ moves the $m$-th derivative by at most
$\delta$ times the sup norm of the $(m+1)$-st derivative. -/
theorem norm_iteratedFDeriv_convTF_sub_le {d : ℕ} {f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∫ t, (g : (Fin d → ℝ) → ℝ) t = 1)
    {δ : ℝ} (hg_supp : tsupport (g : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 δ)
    {m : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u, ‖iteratedFDeriv ℝ (m + 1) (f : (Fin d → ℝ) → ℝ) u‖ ≤ B)
    (z : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ m (convTF f g : (Fin d → ℝ) → ℝ) z -
      iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) z‖ ≤ B * δ := by
  rw [iteratedFDeriv_convTF_apply]
  have hg_int : Integrable (g : (Fin d → ℝ) → ℝ) volume :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have h1 : iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) z =
      ∫ t, (g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) z := by
    rw [integral_smul_const, hg1, one_smul]
  have hcont1 : Continuous (fun t : Fin d → ℝ ↦
      (g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t)) :=
    g.continuous.smul ((f.contDiff.continuous_iteratedFDeriv (m := m) (by simp)).comp
      (continuous_const.sub continuous_id))
  have hint1 : Integrable (fun t : Fin d → ℝ ↦
      (g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t)) volume :=
    hcont1.integrable_of_hasCompactSupport g.hasCompactSupport.smul_right
  have hint2 : Integrable (fun t : Fin d → ℝ ↦
      (g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) z) volume :=
    hg_int.smul_const _
  rw [h1, ← integral_sub hint1 hint2]
  have hsub_eq : (fun t : Fin d → ℝ ↦
      (g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t) -
        (g : (Fin d → ℝ) → ℝ) t • iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) z) =
      fun t ↦ (g : (Fin d → ℝ) → ℝ) t •
        (iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t) -
          iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) z) := by
    ext t; rw [smul_sub]
  rw [hsub_eq]
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ)) :=
    (f.contDiff.iteratedFDeriv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hderiv_le : ∀ u ∈ (Set.univ : Set (Fin d → ℝ)),
      ‖fderiv ℝ (iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ)) u‖ ≤ B := fun u _ ↦ by
    rw [norm_fderiv_iteratedFDeriv]; exact hB u
  have hpt : ∀ t : Fin d → ℝ,
      ‖(g : (Fin d → ℝ) → ℝ) t •
        (iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t) -
          iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) z)‖ ≤
      (g : (Fin d → ℝ) → ℝ) t * (B * δ) := fun t ↦ by
    by_cases hgt : (g : (Fin d → ℝ) → ℝ) t = 0
    · simp [hgt]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg0 t)]
      refine mul_le_mul_of_nonneg_left ?_ (hg0 t)
      have ht_le : ‖t‖ ≤ δ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hg_supp (subset_tsupport _ hgt)
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun u _ ↦ hdiff u) hderiv_le convex_univ (Set.mem_univ z) (Set.mem_univ (z - t))
      have hzt : ‖(z - t) - z‖ = ‖t‖ := by rw [sub_sub_cancel_left, norm_neg]
      rw [hzt] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left ht_le hB0)
  have hint_sub : Integrable (fun t : Fin d → ℝ ↦ (g : (Fin d → ℝ) → ℝ) t •
      (iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t) -
        iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) z)) volume :=
    (hint1.sub hint2).congr (ae_of_all _ fun t ↦ (smul_sub _ _ _).symm)
  calc ‖∫ t, (g : (Fin d → ℝ) → ℝ) t •
          (iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t) -
            iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) z)‖
      ≤ ∫ t, ‖(g : (Fin d → ℝ) → ℝ) t •
          (iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) (z - t) -
            iteratedFDeriv ℝ m (f : (Fin d → ℝ) → ℝ) z)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, (g : (Fin d → ℝ) → ℝ) t * (B * δ) :=
        integral_mono hint_sub.norm (hg_int.mul_const (B * δ)) hpt
    _ = B * δ := by rw [integral_mul_const, hg1, one_mul]

/-- Convolution with shrinking nonnegative normalized test functions converges in the LF topology
of $\mathcal{D}(\mathbb{R}^d, \mathbb{R})$. -/
theorem tendsto_convTF_of_shrinking {d : ℕ} {k : ℕ → 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {δ : ℕ → ℝ} (hk0 : ∀ n t, 0 ≤ k n t)
    (hk1 : ∀ n, ∫ t, (k n : (Fin d → ℝ) → ℝ) t = 1)
    (hk_supp : ∀ n, tsupport (k n : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (δ n))
    (hδ1 : ∀ n, δ n ≤ 1) (hδ0 : Tendsto δ atTop (𝓝 0))
    (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    Tendsto (fun n ↦ convTF (k n) ψ) atTop (𝓝 ψ) := by
  let K : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) 1 + tsupport (ψ : (Fin d → ℝ) → ℝ)
  have hK : IsCompact K := (isCompact_closedBall _ _).add ψ.hasCompactSupport.isCompact
  refine TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK (Set.subset_univ _)
    (fun n ↦ ?_) (fun m _ ↦ ?_)
  · refine closure_minimal ?_ hK.isClosed
    intro x hx
    have hmem := MeasureTheory.support_convolution_subset (lsmul ℝ ℝ) hx
    rcases Set.mem_add.mp hmem with ⟨u, hu, v, hv, rfl⟩
    exact Set.add_mem_add
      (Metric.closedBall_subset_closedBall (hδ1 n) (hk_supp n (subset_tsupport _ hu)))
      (subset_tsupport _ hv)
  · obtain ⟨B, hB⟩ :=
      (ψ.contDiff.continuous_iteratedFDeriv (m := m + 1) (by simp)).bounded_above_of_compact_support
        (ψ.hasCompactSupport.iteratedFDeriv (m + 1))
    let B' : ℝ := max B 0
    have hB'0 : 0 ≤ B' := le_max_right _ _
    have hB' : ∀ u, ‖iteratedFDeriv ℝ (m + 1) (ψ : (Fin d → ℝ) → ℝ) u‖ ≤ B' :=
      fun u ↦ (hB u).trans (le_max_left _ _)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto (fun n ↦ B' * δ n) atTop (𝓝 0) := by
      simpa [mul_zero] using hδ0.const_mul B'
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn z
    rw [dist_comm, dist_eq_norm, convTF_comm (k n) ψ]
    exact (norm_iteratedFDeriv_convTF_sub_le (hk0 n) (hk1 n) (hk_supp n) hB'0 hB' z).trans_lt hn

end TestConvolution

/-! ### Dyadic rescaling and iterated dyadic kernels -/

section DyadicKernels

/-- Dyadic rescaling of a test function at scale $2^{-n}$ centered at $0$. -/
@[expose]
noncomputable def dScale {d : ℕ} (s : Fin d → ℕ) (n : ℕ)
    (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
  anisoScale s 0 (zpow_pos zero_lt_two (-(n : ℤ))) φ

@[simp] theorem dyadScale_apply {d : ℕ} (s : Fin d → ℕ) (n : ℕ)
    (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (y : Fin d → ℝ) :
    dScale s n φ y =
      ((2 : ℝ) ^ (-(n : ℤ))) ^ (-(∑ i : Fin d, s i : ℤ)) *
        φ (anisoDil s ((2 : ℝ) ^ (-(n : ℤ))) y) := by
  simp [dScale]

theorem dScale_zero {d : ℕ} (s : Fin d → ℕ) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    dScale s 0 φ = φ := by
  ext y
  simp only [dyadScale_apply, Nat.cast_zero, neg_zero, zpow_zero, one_zpow, one_mul]
  congr 1; ext i; simp [anisoDil_apply]

theorem dyadScale_comp {d : ℕ} (s : Fin d → ℕ) (m n : ℕ) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    dScale s m (dScale s n φ) = dScale s (m + n) φ := by
  rw [dScale, dScale, anisoScale_comp]
  ext z
  simp only [dScale, anisoScale_apply, sub_zero]
  have hm : (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-((m + n : ℕ) : ℤ)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
  simp_rw [hm]

theorem dyadScale_convTF {d : ℕ} (s : Fin d → ℕ) (n : ℕ) (f g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    dScale s n (convTF f g) = convTF (dScale s n f) (dScale s n g) :=
  anisoScale_convTF s _ f g

theorem dyadScale_nonneg {d : ℕ} {s : Fin d → ℕ} {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ : ∀ z, 0 ≤ φ z) (n : ℕ) (z : Fin d → ℝ) : 0 ≤ dScale s n φ z :=
  anisoScale_nonneg 0 (zpow_pos zero_lt_two (-(n : ℤ))) hφ z

theorem dyadScale_even {d : ℕ} {s : Fin d → ℕ} {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ : ∀ z, φ (-z) = φ z) (n : ℕ) (z : Fin d → ℝ) :
    dScale s n φ (-z) = dScale s n φ z :=
  anisoScale_even (zpow_pos zero_lt_two (-(n : ℤ))) hφ z

theorem integral_dyadScale {d : ℕ} (s : Fin d → ℕ) (n : ℕ)
    (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    ∫ z, (dScale s n φ : (Fin d → ℝ) → ℝ) z = ∫ z, (φ : (Fin d → ℝ) → ℝ) z :=
  integral_anisoScale 0 (zpow_pos zero_lt_two (-(n : ℤ))) φ

/-- Iterated dyadic convolution kernel $\varrho_{n+1} \star \dots \star \varrho_{n+k+1}$. -/
@[expose]
noncomputable def iterKern {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n : ℕ) : ℕ → 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)
  | 0 => dScale s (n + 1) ϱ
  | k + 1 => convTF (iterKern s ϱ n k) (dScale s (n + k + 2) ϱ)

@[simp] theorem iterKern_zero {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n : ℕ) : iterKern s ϱ n 0 = dScale s (n + 1) ϱ := rfl

@[simp] theorem iterKern_succ {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n k : ℕ) : iterKern s ϱ n (k + 1) = convTF (iterKern s ϱ n k) (dScale s (n + k + 2) ϱ) :=
  rfl

theorem iterKern_eq_dyadScale {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n k : ℕ) : iterKern s ϱ n k = dScale s n (iterKern s ϱ 0 k) := by
  induction k with
  | zero =>
    rw [iterKern_zero, iterKern_zero, dyadScale_comp]
  | succ k ih =>
    rw [iterKern_succ, ih, iterKern_succ, dyadScale_convTF, dyadScale_comp]
    congr 2; omega

theorem iterKern_zero_succ_eq_left {d : ℕ} (s : Fin d → ℕ)
    (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (k : ℕ) :
    iterKern s ϱ 0 (k + 1) = convTF (dScale s 1 ϱ) (dScale s 1 (iterKern s ϱ 0 k)) := by
  induction k with
  | zero =>
    rw [iterKern_succ, iterKern_zero, dyadScale_comp]
  | succ k ih =>
    calc iterKern s ϱ 0 (k + 2)
        = convTF (iterKern s ϱ 0 (k + 1)) (dScale s (k + 3) ϱ) := by
            rw [iterKern_succ]; congr 2; omega
      _ = convTF (convTF (dScale s 1 ϱ) (dScale s 1 (iterKern s ϱ 0 k)))
            (dScale s 1 (dScale s (k + 2) ϱ)) := by
          rw [ih, dyadScale_comp]; congr 2; omega
      _ = convTF (dScale s 1 ϱ)
            (convTF (dScale s 1 (iterKern s ϱ 0 k)) (dScale s 1 (dScale s (k + 2) ϱ))) :=
          convTF_assoc _ _ _
      _ = convTF (dScale s 1 ϱ) (dScale s 1 (iterKern s ϱ 0 (k + 1))) := by
          rw [← dyadScale_convTF, iterKern_succ]; simp

theorem iterKern_nonneg {d : ℕ} {s : Fin d → ℕ} {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hϱ0 : ∀ z, 0 ≤ ϱ z) (n k : ℕ) (z : Fin d → ℝ) : 0 ≤ iterKern s ϱ n k z := by
  induction k generalizing z with
  | zero => exact dyadScale_nonneg hϱ0 (n + 1) z
  | succ k ih => exact convTF_nonneg ih (dyadScale_nonneg hϱ0 (n + k + 2)) z

theorem iterKern_even {d : ℕ} {s : Fin d → ℕ} {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hϱe : ∀ z, ϱ (-z) = ϱ z) (n k : ℕ) (z : Fin d → ℝ) :
    iterKern s ϱ n k (-z) = iterKern s ϱ n k z := by
  induction k generalizing z with
  | zero => exact dyadScale_even hϱe (n + 1) z
  | succ k ih => exact convTF_even ih (dyadScale_even hϱe (n + k + 2)) z

theorem integral_iterKern {d : ℕ} {s : Fin d → ℕ} {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hϱ1 : ∫ z, (ϱ : (Fin d → ℝ) → ℝ) z = 1) (n k : ℕ) :
    ∫ z, (iterKern s ϱ n k : (Fin d → ℝ) → ℝ) z = 1 := by
  induction k with
  | zero => rw [iterKern_zero, integral_dyadScale, hϱ1]
  | succ k ih => rw [iterKern_succ, integral_convTF, ih, integral_dyadScale, hϱ1, mul_one]

private lemma tsupport_iterKern_zero_subset {d : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hϱs : tsupport (ϱ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2)) (k : ℕ) :
    tsupport (iterKern s ϱ 0 k : (Fin d → ℝ) → ℝ) ⊆
      Metric.closedBall 0 ((1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))) := by
  induction k with
  | zero =>
    have h1 : (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) ≤ 1 := by norm_num
    have hsub := tsupport_anisoScale_closedBall hs (zpow_pos zero_lt_two (-((1 : ℕ) : ℤ))) h1
      (by norm_num) hϱs
    have hr : (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) =
        (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-((0 + 1 : ℕ) : ℤ))) := by norm_num
    rw [iterKern_zero, zero_add, dScale]
    rwa [hr] at hsub
  | succ k ih =>
    have h2le : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) ≤ 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ this
    have hstep : tsupport (dScale s (k + 2) ϱ : (Fin d → ℝ) → ℝ) ⊆
        Metric.closedBall 0 ((1 / 2 : ℝ) * (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) :=
      tsupport_anisoScale_closedBall hs (zpow_pos zero_lt_two (-((k + 2 : ℕ) : ℤ)))
        h2le (by norm_num) hϱs
    have hconv : tsupport (iterKern s ϱ 0 (k + 1) : (Fin d → ℝ) → ℝ) ⊆
        Metric.closedBall 0 ((1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) +
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) := by
      simpa [iterKern_succ] using tsupport_convTF_subset_closedBall ih hstep
    have hr : (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) +
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) =
        (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-((k + 1 + 1 : ℕ) : ℤ))) := by
      have hpow : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by
        rw [show -((k + 2 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) + (-1 : ℤ) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
        rw [h2]; ring
      have heq : (2 : ℝ) ^ (-((k + 1 + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by
        congr 1
      rw [heq, hpow]; ring
    exact hconv.trans (by rw [hr])

private lemma tsupport_iterKern_zero_half {d : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hϱs : tsupport (ϱ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2)) (k : ℕ) :
    tsupport (iterKern s ϱ 0 k : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2) := by
  refine (tsupport_iterKern_zero_subset hs hϱs k).trans (Metric.closedBall_subset_closedBall ?_)
  have hpos : 0 < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := zpow_pos zero_lt_two _
  linarith

theorem tsupport_iterKern_coord {d : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i)
    {ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hϱs : tsupport (ϱ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2)) (n k : ℕ) :
    tsupport (iterKern s ϱ n k : (Fin d → ℝ) → ℝ) ⊆
      {z : Fin d → ℝ | ∀ i, |z i| ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ s i} := by
  rw [iterKern_eq_dyadScale, dScale]
  simpa using tsupport_anisoScale_coord (s := s) 0 (zpow_pos zero_lt_two (-(n : ℤ)))
    (tsupport_iterKern_zero_half hs hϱs k)

theorem iterKern_convTF_iterKern {d : ℕ} (s : Fin d → ℕ) (ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (n k₁ k₂ : ℕ) :
    convTF (iterKern s ϱ n k₁) (iterKern s ϱ (n + k₁ + 1) k₂) =
      iterKern s ϱ n (k₁ + k₂ + 1) := by
  induction k₂ with
  | zero =>
    rw [iterKern_zero, iterKern_succ]
  | succ k₂ ih =>
    rw [iterKern_succ, ← convTF_assoc, ih, iterKern_succ]
    congr 2; omega

theorem iterKern_convTF_dyadScale_refinable {d : ℕ} (s : Fin d → ℕ)
    {ϱ φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (href : φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀)) (n k : ℕ) :
    convTF (iterKern s ϱ n k) (dScale s (n + k + 1) φ₀) = dScale s n φ₀ := by
  have hstep : ∀ m : ℕ, convTF (dScale s (m + 1) ϱ) (dScale s (m + 1) φ₀) =
      dScale s m φ₀ := fun m ↦ by
    have h := congrArg (dScale s m) href
    rw [dyadScale_convTF, dyadScale_comp, dyadScale_comp] at h
    exact h.symm
  induction k with
  | zero =>
    simpa [iterKern_zero] using hstep n
  | succ k ih =>
    rw [iterKern_succ, convTF_assoc]
    have h1 : convTF (dScale s (n + k + 2) ϱ) (dScale s (n + k + 2) φ₀) =
        dScale s (n + k + 1) φ₀ := by
      simpa [Nat.add_assoc] using hstep (n + k + 1)
    rw [show n + (k + 1) + 1 = n + k + 2 by omega, h1, ih]

end DyadicKernels

/-! ### Existence of a refinable smooth compactly supported anisotropic mollifier -/

section RefinableMollifier

/-- Existence of an even, nonnegative, compactly supported smooth refinable anisotropic mollifier
pair $(\varrho, \phi_0)$ with $\phi_0 = \varrho_{1/2} \star \phi_{1/2}$. -/
theorem exists_refinable_mollifier {d : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 0 < s i) :
    ∃ (ϱ φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)),
      (∀ z, 0 ≤ ϱ z) ∧ (∀ z, ϱ (-z) = ϱ z) ∧ (∫ z, (ϱ : (Fin d → ℝ) → ℝ) z = 1) ∧
      (tsupport (ϱ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2)) ∧
      (∀ z, 0 ≤ φ₀ z) ∧ (∀ z, φ₀ (-z) = φ₀ z) ∧ (∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z = 1) ∧
      (tsupport (φ₀ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2)) ∧
      φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀) := by
  obtain ⟨f, hfsupp, hfcs, hfdiff, hfrange, hf0⟩ :=
    exists_contDiff_tsupport_subset (E := Fin d → ℝ) (n := (⊤ : ℕ∞))
      (Metric.closedBall_mem_nhds (0 : Fin d → ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  let gFun : (Fin d → ℝ) → ℝ := fun z ↦ f z + f (-z)
  have hg_diff : ContDiff ℝ (⊤ : ℕ∞) gFun := hfdiff.add (hfdiff.comp contDiff_neg)
  have hg_supp : tsupport gFun ⊆ Metric.closedBall 0 (1 / 2) := by
    refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
    simp only [Function.mem_support, gFun] at hz
    by_cases h1 : f z ≠ 0
    · exact hfsupp (subset_tsupport _ h1)
    · push Not at h1
      have h2 : f (-z) ≠ 0 := by rwa [h1, zero_add] at hz
      have hmem := hfsupp (subset_tsupport _ h2)
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hg_cs : HasCompactSupport gFun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2))
      ((subset_tsupport _).trans hg_supp)
  have hg_nonneg : ∀ z, 0 ≤ gFun z := fun z ↦
    add_nonneg (hfrange (Set.mem_range_self z)).1 (hfrange (Set.mem_range_self (-z))).1
  have hg_pos : 0 < ∫ z, gFun z :=
    hg_diff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_cs hg_nonneg
      (x := 0) (by simp [gFun, hf0])
  let c : ℝ := (∫ z, gFun z)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hg_pos
  let ϱFun : (Fin d → ℝ) → ℝ := fun z ↦ c * gFun z
  have hϱ_supp : tsupport ϱFun ⊆ Metric.closedBall 0 (1 / 2) := by
    refine (tsupport_mul_subset_right (f := fun _ ↦ c) (g := gFun)).trans hg_supp
  let ϱ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
    ⟨ϱFun, contDiff_const.mul hg_diff, hg_cs.mul_left, Set.subset_univ _⟩
  have hϱ0 : ∀ z, 0 ≤ ϱ z := fun z ↦ mul_nonneg hc_pos.le (hg_nonneg z)
  have hϱe : ∀ z, ϱ (-z) = ϱ z := fun z ↦ by
    change c * (f (-z) + f (- -z)) = c * (f z + f (-z))
    rw [neg_neg, add_comm]
  have hϱ1 : ∫ z, (ϱ : (Fin d → ℝ) → ℝ) z = 1 := by
    change ∫ z, c * gFun z = 1
    rw [integral_const_mul, inv_mul_cancel₀ hg_pos.ne']
  -- Uniform derivative bounds `B m` on `iterKern s ϱ 0 k`
  have hBex : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u, ‖iteratedFDeriv ℝ m (dScale s 1 ϱ : (Fin d → ℝ) → ℝ) u‖ ≤ B := fun m ↦ by
    have hcont := (dScale s 1 ϱ).contDiff.continuous_iteratedFDeriv (m := m) (by simp)
    obtain ⟨B, hB⟩ :=
      hcont.bounded_above_of_compact_support ((dScale s 1 ϱ).hasCompactSupport.iteratedFDeriv m)
    exact ⟨max B 0, le_max_right _ _, fun u ↦ (hB u).trans (le_max_left _ _)⟩
  choose B hB0 hB using hBex
  have hpk_deriv : ∀ k m u, ‖iteratedFDeriv ℝ m (iterKern s ϱ 0 k : (Fin d → ℝ) → ℝ) u‖ ≤ B m := by
    intro k m u
    cases k with
    | zero => exact hB m u
    | succ k =>
      rw [iterKern_zero_succ_eq_left]
      exact norm_iteratedFDeriv_convTF_le
        (dyadScale_nonneg (iterKern_nonneg hϱ0 0 k) 1)
        (by rw [integral_dyadScale, integral_iterKern hϱ1 0 k])
        (hB m) u
  -- Embed `iterKern s ϱ 0 k` into the Fréchet space `𝓓_{K}(Fin d → ℝ, ℝ)`
  let K : Compacts (Fin d → ℝ) := ⟨Metric.closedBall 0 (1 / 2), isCompact_closedBall 0 (1 / 2)⟩
  let seq : ℕ → 𝓓_{K}(Fin d → ℝ, ℝ) := fun k ↦
    .of_support_subset (iterKern s ϱ 0 k).contDiff
      ((subset_tsupport _).trans (tsupport_iterKern_zero_half hs hϱ_supp k))
  have hseq_step : ∀ k m u,
      ‖iteratedFDeriv ℝ m ((seq (k + 1) - seq k : 𝓓_{K}(Fin d → ℝ, ℝ)) : (Fin d → ℝ) → ℝ) u‖ ≤
        B (m + 1) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) := fun k m u ↦ by
    have hcoe : ((seq (k + 1) - seq k : 𝓓_{K}(Fin d → ℝ, ℝ)) : (Fin d → ℝ) → ℝ) =
        (iterKern s ϱ 0 (k + 1) : (Fin d → ℝ) → ℝ) - (iterKern s ϱ 0 k : (Fin d → ℝ) → ℝ) := rfl
    rw [hcoe, iteratedFDeriv_sub ((iterKern s ϱ 0 (k + 1)).contDiff.of_le (by simp))
      ((iterKern s ϱ 0 k).contDiff.of_le (by simp)), Pi.sub_apply]
    have h2le : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) ≤ 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ this
    simpa [iterKern_succ] using norm_iteratedFDeriv_convTF_sub_le
      (dyadScale_nonneg hϱ0 (k + 2))
      (by rw [integral_dyadScale, hϱ1])
      (tsupport_anisoScale_closedBall hs (zpow_pos zero_lt_two (-((k + 2 : ℕ) : ℤ)))
        h2le (by norm_num) hϱ_supp)
      (hB0 (m + 1)) (hpk_deriv k (m + 1)) u
  have hcauchy : CauchySeq seq := by
    have hcomp : ∀ m : ℕ,
        CauchySeq (fun k ↦ ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) m (seq k)) := by
      intro m
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (B (m + 1)) (by norm_num) fun k ↦ ?_
      rw [dist_comm, dist_eq_norm, ← map_sub]
      refine (BoundedContinuousFunction.norm_le
        (mul_nonneg (hB0 (m + 1)) (pow_nonneg (by norm_num) k))).mpr fun u ↦ ?_
      rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
      refine (hseq_step k m u).trans ?_
      have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) ^ k := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        have h2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
        rw [h2]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
        have hle : (2 : ℝ) ^ k ≤ 8 * (2 : ℝ) ^ k := by linarith
        have : (2 : ℝ)⁻¹ * (4 * (2 : ℝ) ^ k)⁻¹ = (8 * (2 : ℝ) ^ k)⁻¹ := by ring
        rw [this]
        exact inv_anti₀ hpos hle
      exact mul_le_mul_of_nonneg_left hpow (hB0 (m + 1))
    rw [CauchySeq]
    rw [ContDiffMapSupportedIn.uniformSpace_eq_iInf (E := Fin d → ℝ) (F := ℝ)
      (n := (⊤ : ℕ∞)) (K := K), cauchy_iInf_uniformSpace]
    intro m
    rw [cauchy_comap_uniformSpace, Filter.map_map]
    exact hcomp m
  obtain ⟨φ₀K, hφ₀K⟩ := cauchySeq_tendsto_of_complete hcauchy
  let φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) := TestFunction.ofSupportedIn (Set.subset_univ _) φ₀K
  have hpt : ∀ z, Tendsto (fun k ↦ (iterKern s ϱ 0 k : (Fin d → ℝ) → ℝ) z) atTop (𝓝 (φ₀ z)) :=
    fun z ↦ by
      have hev : Tendsto (fun f : 𝓓_{K}(Fin d → ℝ, ℝ) ↦ f z) (𝓝 φ₀K) (𝓝 (φ₀K z)) :=
        (continuous_eval_const z).continuousAt
      exact hev.comp hφ₀K
  have hφ₀0 : ∀ z, 0 ≤ φ₀ z := fun z ↦
    ge_of_tendsto (hpt z) (Eventually.of_forall fun k ↦ iterKern_nonneg hϱ0 0 k z)
  have hφ₀e : ∀ z, φ₀ (-z) = φ₀ z := fun z ↦
    tendsto_nhds_unique ((hpt (-z)).congr fun k ↦ iterKern_even hϱe 0 k z) (hpt z)
  have hφ₀s : tsupport (φ₀ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 (1 / 2) := φ₀K.tsupport_subset
  have hφ₀1 : ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z = 1 := by
    let bound : (Fin d → ℝ) → ℝ := (Metric.closedBall (0 : Fin d → ℝ) (1 / 2)).indicator fun _ ↦ B 0
    have hfin : volume (Metric.closedBall (0 : Fin d → ℝ) (1 / 2)) ≠ ⊤ :=
      (isCompact_closedBall (0 : Fin d → ℝ) (1 / 2)).measure_lt_top.ne
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := hfin)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    have hlim_int : Tendsto (fun k ↦ ∫ z, (iterKern s ϱ 0 k : (Fin d → ℝ) → ℝ) z) atTop
        (𝓝 (∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z)) := by
      refine tendsto_integral_of_dominated_convergence bound
        (fun k ↦ (iterKern s ϱ 0 k).continuous.aestronglyMeasurable) hbound_int
        (fun k ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ hpt)
      by_cases hz : z ∈ Metric.closedBall (0 : Fin d → ℝ) (1 / 2)
      · dsimp only [bound]
        rw [Set.indicator_of_mem hz]
        simpa [norm_iteratedFDeriv_zero] using hpk_deriv k 0 z
      · have h0 : iterKern s ϱ 0 k z = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_iterKern_zero_half hs hϱ_supp k h)
        dsimp only [bound]
        rw [h0, norm_zero, Set.indicator_of_notMem hz]
    exact tendsto_nhds_unique hlim_int
      (tendsto_const_nhds.congr fun k ↦ (integral_iterKern hϱ1 0 k).symm)
  have href : φ₀ = convTF (dScale s 1 ϱ) (dScale s 1 φ₀) := by
    ext z
    have hlimL : Tendsto (fun k ↦ (iterKern s ϱ 0 (k + 1) : (Fin d → ℝ) → ℝ) z) atTop (𝓝 (φ₀ z)) :=
      (hpt z).comp (tendsto_add_atTop_nat 1)
    have hlimR : Tendsto (fun k ↦ (convTF (dScale s 1 ϱ) (dScale s 1 (iterKern s ϱ 0 k)) :
        (Fin d → ℝ) → ℝ) z) atTop
        (𝓝 ((convTF (dScale s 1 ϱ) (dScale s 1 φ₀) : (Fin d → ℝ) → ℝ) z)) := by
      simp only [convTF_apply]
      have hscale_pos : (0 : ℝ) < ((2 : ℝ) ^ (-((1 : ℕ) : ℤ))) ^ (-(∑ i : Fin d, s i : ℤ)) :=
        zpow_pos (zpow_pos zero_lt_two _) _
      let c₀ : ℝ := ((2 : ℝ) ^ (-((1 : ℕ) : ℤ))) ^ (-(∑ i : Fin d, s i : ℤ)) * B 0
      have hdom : Integrable (fun t : Fin d → ℝ ↦ |(dScale s 1 ϱ : (Fin d → ℝ) → ℝ) t| * c₀)
          volume :=
        ((dScale s 1 ϱ).continuous.integrable_of_hasCompactSupport
          (dScale s 1 ϱ).hasCompactSupport).norm.mul_const c₀
      refine tendsto_integral_of_dominated_convergence _
        (fun k ↦ ((dScale s 1 ϱ).continuous.mul
          ((dScale s 1 (iterKern s ϱ 0 k)).continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable)
        hdom (fun k ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simp only [dyadScale_apply, abs_mul, abs_of_pos hscale_pos]
        exact mul_le_mul_of_nonneg_left
          (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hpk_deriv k 0 _)
          hscale_pos.le
      · refine tendsto_const_nhds.mul ?_
        simp only [dyadScale_apply]
        exact tendsto_const_nhds.mul (hpt _)
    have hlimR' : Tendsto (fun k ↦ (iterKern s ϱ 0 (k + 1) : (Fin d → ℝ) → ℝ) z) atTop
        (𝓝 ((convTF (dScale s 1 ϱ) (dScale s 1 φ₀) : (Fin d → ℝ) → ℝ) z)) :=
      hlimR.congr fun k ↦ by rw [iterKern_zero_succ_eq_left]
    exact tendsto_nhds_unique hlimL hlimR'
  exact ⟨ϱ, φ₀, hϱ0, hϱe, hϱ1, hϱ_supp, hφ₀0, hφ₀e, hφ₀1, hφ₀s, href⟩

end RefinableMollifier

end ProbabilityTheory
