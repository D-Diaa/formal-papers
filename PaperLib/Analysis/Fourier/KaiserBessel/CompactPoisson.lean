module

public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Periodization
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Compactly Supported Two-Dimensional Poisson Summation and Lattice Tails

This module establishes, under standard Lean axioms, two-dimensional spatial Fourier integral
inversion, the exact two-dimensional Poisson summation and aliasing formulas for continuous
compactly supported functions `f : EuclideanSpace ℝ (Fin 2) → ℂ` with summable Fourier samples,
the sharp zero-aliasing trapezoidal rule on bounded boxes, and two-dimensional integer lattice
power-law summability, `L¹` integrability, and quantitative cubic tail estimates.

## Main definitions

* `PaperLib.MeasureTheory.z2Vec`: canonical embedding of `Fin 2 → ℤ` into
  `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.MeasureTheory.spatialFourier2D`: forward spatial two-dimensional Fourier transform
  `∫ x, f x * exp (i ⟪k, x⟫_ℝ)`.
* `PaperLib.MeasureTheory.spatialFourierInv2D`: inverse spatial two-dimensional Fourier
  transform `(2π)⁻¹ ^ 2 * ∫ k, g k * exp (-i ⟪k, x⟫_ℝ)`.

## Main results

* **Integer lattice embedding API**: `PaperLib.MeasureTheory.z2Vec_def`,
  `PaperLib.MeasureTheory.z2Vec_apply`, `PaperLib.MeasureTheory.z2Vec_zero`,
  `PaperLib.MeasureTheory.z2Vec_neg`, `PaperLib.MeasureTheory.z2Vec_add`.
* **Spatial 2D Fourier transform and Fourier integral inversion**:
  `PaperLib.MeasureTheory.spatialFourier2D_def`, `PaperLib.MeasureTheory.spatialFourier2D_zero`,
  `PaperLib.MeasureTheory.spatialFourier2D_add`, `PaperLib.MeasureTheory.spatialFourier2D_smul`,
  `PaperLib.MeasureTheory.spatialFourier2D_eq_fourierInv`,
  `PaperLib.MeasureTheory.spatialFourierInv2D_def`,
  `PaperLib.MeasureTheory.spatialFourierInv2D_zero`,
  `PaperLib.MeasureTheory.spatialFourierInv2D_smul`,
  `PaperLib.MeasureTheory.spatialFourierInv2D_eq_fourier`,
  `PaperLib.MeasureTheory.spatialFourierInv2D_spatialFourier2D`.
* **2D Poisson summation and zero-aliasing trapezoidal rule**:
  `PaperLib.MeasureTheory.finite_support_periodize_z2Vec`,
  `PaperLib.MeasureTheory.summable_periodize_z2Vec`,
  `PaperLib.MeasureTheory.tsum_z2Vec_eq_tsum_spatialFourier2D`,
  `PaperLib.MeasureTheory.sub_tsum_spatialFourier2D_eq_neg_tsum_ne_zero`,
  `PaperLib.MeasureTheory.eq_tsum_spatialFourier2D_of_box_support`,
  `PaperLib.MeasureTheory.exists_aliasing_of_two_pi_div_lt`.
* **2D lattice power-law summability, `L¹` integrability, and cubic tail bound**:
  `PaperLib.MeasureTheory.summable_z2Vec_of_norm_rpow_le`,
  `PaperLib.MeasureTheory.integrable_euclideanFinTwo_of_norm_rpow_le`,
  `PaperLib.MeasureTheory.tsum_z2Vec_cubic_tail_le`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014,
  `doi:10.1007/978-1-4939-1194-3`.
* A. H. Barnett, *Aliasing error of the exp(beta sqrt(1 - z^2)) kernel in the nonuniform fast
  Fourier transform*, Appl. Comput. Harmon. Anal. 51 (2021),
  `doi:10.1016/j.acha.2020.10.002`.
* L. Greengard and J.-Y. Lee, *Accelerating the Nonuniform Fast Fourier Transform*, SIAM Rev. 46
  (2004), `doi:10.1137/s003614450343200x`.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Submodule Topology UnitAddTorus
open scoped Real InnerProductSpace FourierTransform ContDiff SchwartzMap

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

private lemma two_pi_ne_zero_real : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero

private lemma two_pi_ne_zero_complex : (2 * (π : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma finrank_euclideanFinTwo : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [finrank_euclideanSpace_fin]

/-! ### Section 1: Integer lattice embedding in `EuclideanSpace ℝ (Fin 2)` -/

/-- Embedding of the two-dimensional integer lattice `Fin 2 → ℤ` into `EuclideanSpace ℝ (Fin 2)`. -/
def z2Vec (n : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ (n i : ℝ))

/-- Unfolding identity for `z2Vec`. -/
theorem z2Vec_def (n : Fin 2 → ℤ) :
    z2Vec n = WithLp.toLp 2 (fun i ↦ (n i : ℝ)) := by rw [z2Vec]

@[simp, grind =]
theorem z2Vec_apply (n : Fin 2 → ℤ) (i : Fin 2) : z2Vec n i = (n i : ℝ) := by rw [z2Vec_def]

@[simp]
theorem z2Vec_zero : z2Vec 0 = 0 := by ext i; simp

@[simp]
theorem z2Vec_neg (n : Fin 2 → ℤ) : z2Vec (-n) = -z2Vec n := by ext i; simp

@[simp]
theorem z2Vec_add (m n : Fin 2 → ℤ) : z2Vec (m + n) = z2Vec m + z2Vec n := by ext i; simp

/-! ### Section 2: Spatial 2D Fourier transform and Fourier integral inversion -/

private lemma integrable_mul_cexp_inner {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : Integrable g)
    (c : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x ↦ g x * Complex.exp ((c : ℂ) * Complex.I * ⟪k, x⟫_ℝ)) := by
  refine Integrable.mono' hg.norm (hg.aestronglyMeasurable.mul ?_) ?_
  · exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, show (c : ℂ) * Complex.I * (⟪k, x⟫_ℝ : ℂ) =
      ((c * ⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Forward spatial two-dimensional Fourier transform
`spatialFourier2D f k = ∫ x, f x * exp (i ⟪k, x⟫_ℝ)`. -/
def spatialFourier2D (f : EuclideanSpace ℝ (Fin 2) → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 2), f x * Complex.exp (Complex.I * ⟪k, x⟫_ℝ)

/-- Unfolding identity for `spatialFourier2D`. -/
theorem spatialFourier2D_def (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    spatialFourier2D f k =
      ∫ x : EuclideanSpace ℝ (Fin 2), f x * Complex.exp (Complex.I * ⟪k, x⟫_ℝ) := by
  rw [spatialFourier2D]

@[simp]
theorem spatialFourier2D_zero (k : EuclideanSpace ℝ (Fin 2)) :
    spatialFourier2D 0 k = 0 := by simp [spatialFourier2D_def]

/-- Bridge from `spatialFourier2D` to Mathlib's inverse Fourier transform `𝓕⁻`. -/
theorem spatialFourier2D_eq_fourierInv (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    spatialFourier2D f k = 𝓕⁻ f ((2 * Real.pi)⁻¹ • k) := by
  rw [spatialFourier2D_def, Real.fourierInv_eq']
  congr 1 with x
  simp only [smul_eq_mul, inner_smul_right]
  have hreal : 2 * π * ((2 * π)⁻¹ * ⟪x, k⟫_ℝ) = ⟪k, x⟫_ℝ := by
    rw [real_inner_comm]; field_simp [two_pi_ne_zero_real]
  rw [hreal, mul_comm (f x)]
  congr 2; ring

/-- Additivity of `spatialFourier2D` for integrable functions on `EuclideanSpace ℝ (Fin 2)`. -/
theorem spatialFourier2D_add {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (k : EuclideanSpace ℝ (Fin 2)) :
    spatialFourier2D (f₁ + f₂) k = spatialFourier2D f₁ k + spatialFourier2D f₂ k := by
  have hi (g : EuclideanSpace ℝ (Fin 2) → ℂ) (hg : Integrable g) :
      Integrable (fun x ↦ g x * Complex.exp (Complex.I * ⟪k, x⟫_ℝ)) := by
    simpa only [Complex.ofReal_one, one_mul] using integrable_mul_cexp_inner hg 1 k
  rw [spatialFourier2D_def, spatialFourier2D_def, spatialFourier2D_def,
    ← integral_add (hi f₁ hf₁) (hi f₂ hf₂)]
  congr 1 with x
  simp only [Pi.add_apply, add_mul]

/-- Complex scalar homogeneity of `spatialFourier2D`. -/
theorem spatialFourier2D_smul (c : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    spatialFourier2D (c • f) k = c * spatialFourier2D f k := by
  rw [spatialFourier2D_def, spatialFourier2D_def, ← integral_const_mul]
  congr 1 with x
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Inverse spatial two-dimensional Fourier transform
`spatialFourierInv2D g x = (2π)⁻¹ ^ 2 * ∫ k, g k * exp (-i ⟪k, x⟫_ℝ)`. -/
def spatialFourierInv2D (g : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ ^ 2 *
    ∫ k : EuclideanSpace ℝ (Fin 2), g k * Complex.exp (-Complex.I * ⟪k, x⟫_ℝ)

/-- Unfolding identity for `spatialFourierInv2D`. -/
theorem spatialFourierInv2D_def (g : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialFourierInv2D g x = (2 * (Real.pi : ℂ))⁻¹ ^ 2 *
      ∫ k : EuclideanSpace ℝ (Fin 2), g k * Complex.exp (-Complex.I * ⟪k, x⟫_ℝ) := by
  rw [spatialFourierInv2D]

@[simp]
theorem spatialFourierInv2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    spatialFourierInv2D 0 x = 0 := by simp [spatialFourierInv2D_def]

/-- Bridge from `spatialFourierInv2D` to Mathlib's forward Fourier transform `𝓕`. -/
theorem spatialFourierInv2D_eq_fourier (g : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialFourierInv2D g x = (2 * (Real.pi : ℂ))⁻¹ ^ 2 * 𝓕 g ((2 * Real.pi)⁻¹ • x) := by
  rw [spatialFourierInv2D_def, Real.fourier_eq']
  congr 2; ext k
  simp only [smul_eq_mul, inner_smul_right]
  have hreal : -2 * π * ((2 * π)⁻¹ * ⟪k, x⟫_ℝ) = -⟪k, x⟫_ℝ := by field_simp [two_pi_ne_zero_real]
  rw [hreal, mul_comm (g k)]
  congr 2; push_cast; ring

/-- Complex scalar homogeneity of `spatialFourierInv2D`. -/
theorem spatialFourierInv2D_smul (c : ℂ) (g : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialFourierInv2D (c • g) x = c * spatialFourierInv2D g x := by
  have h : (∫ k : EuclideanSpace ℝ (Fin 2), (c • g) k * Complex.exp (-Complex.I * ⟪k, x⟫_ℝ)) =
      c * ∫ k : EuclideanSpace ℝ (Fin 2), g k * Complex.exp (-Complex.I * ⟪k, x⟫_ℝ) := by
    rw [← integral_const_mul]
    congr 1 with k
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [spatialFourierInv2D_def, spatialFourierInv2D_def, h]; ring

/-- Two-dimensional Fourier integral inversion for a continuous compactly supported function `f`
with integrable spatial Fourier transform `spatialFourier2D f`. -/
theorem spatialFourierInv2D_spatialFourier2D {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hhat : Integrable (spatialFourier2D f)) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialFourierInv2D (spatialFourier2D f) x = f x := by
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hhat_eq : 𝓕 f = fun ξ : EuclideanSpace ℝ (Fin 2) ↦ spatialFourier2D f ((-2 * π) • ξ) := by
    ext ξ
    rw [spatialFourier2D_eq_fourierInv, Real.fourierInv_eq_fourier_neg]
    refine congrArg (𝓕 f) ?_
    ext i
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [two_pi_ne_zero_real]
  have hfourier_int : Integrable (𝓕 f) := by
    rw [hhat_eq]
    exact hhat.comp_smul (by linarith [Real.pi_pos] : (-2 * π : ℝ) ≠ 0)
  have hscale : 𝓕 (spatialFourier2D f) ((2 * π)⁻¹ • x) = (2 * (π : ℂ)) ^ 2 * f x := by
    rw [funext (spatialFourier2D_eq_fourierInv f), TauCeti.fourier_comp_smul,
      finrank_euclideanFinTwo, inv_pow, abs_inv, inv_inv,
      abs_of_pos (sq_pos_of_ne_zero two_pi_ne_zero_real), inv_inv,
      smul_inv_smul₀ two_pi_ne_zero_real,
      hf_int.fourier_fourierInv_eq hfourier_int hf_cont.continuousAt, Complex.real_smul]
    push_cast; rfl
  rw [spatialFourierInv2D_eq_fourier, hscale]
  field_simp [two_pi_ne_zero_complex]

/-! ### Section 3: 2D Poisson summation and zero-aliasing trapezoidal rule -/

private noncomputable def stdBasis2D : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.basisFun (Fin 2) ℝ

private lemma stdBasis2D_repr (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    stdBasis2D.repr x i = x i := by simp [stdBasis2D]

private noncomputable def toTorus2D (x : EuclideanSpace ℝ (Fin 2)) : UnitAddTorus (Fin 2) :=
  fun i ↦ (x i : UnitAddCircle)

private lemma toTorus2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    toTorus2D x = fun i ↦ (x i : UnitAddCircle) := rfl

private lemma toTorus2D_eq_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    toTorus2D x = toTorus2D y ↔ ∃ m : Fin 2 → ℤ, y = x + z2Vec m := by
  rw [toTorus2D_def, toTorus2D_def, TauCeti.UnitAddTorus.coe_eq_coe_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by ext i; simpa [z2Vec_apply] using congr_fun hm i⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by subst hm; ext i; simp [z2Vec_apply]⟩⟩

private lemma toTorus2D_add_z2Vec (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ) :
    toTorus2D (x + z2Vec m) = toTorus2D x :=
  (toTorus2D_eq_iff.mpr ⟨m, rfl⟩).symm

private lemma isQuotientMap_toTorus2D : Topology.IsQuotientMap toTorus2D :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.comp
    (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).isQuotientMap

private noncomputable def z2LatticeEquiv :
    (Fin 2 → ℤ) ≃ₗ[ℤ] span ℤ (Set.range stdBasis2D.toBasis) :=
  (stdBasis2D.toBasis.restrictScalars ℤ).equivFun.symm

private lemma coe_z2LatticeEquiv (m : Fin 2 → ℤ) :
    (z2LatticeEquiv m : EuclideanSpace ℝ (Fin 2)) = z2Vec m := by
  ext i
  have h : stdBasis2D.repr (z2LatticeEquiv m : EuclideanSpace ℝ (Fin 2)) i = m i := by
    rw [← stdBasis2D.coe_toBasis_repr_apply, ← stdBasis2D.toBasis.restrictScalars_repr_apply ℤ,
      z2LatticeEquiv, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp
  rw [stdBasis2D_repr] at h; rw [z2Vec_apply, h]

private lemma mFourier_toTorus2D (n : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    mFourier n (toTorus2D x) = Complex.exp (2 * π * Complex.I * ⟪z2Vec n, x⟫_ℝ) := by
  rw [toTorus2D_def, TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1
  rw [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, z2Vec_apply]; push_cast; ring

private lemma mFourier_neg_toTorus2D (n : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    mFourier (-n) (toTorus2D x) = Complex.exp (-2 * π * Complex.I * ⟪z2Vec n, x⟫_ℝ) := by
  rw [mFourier_toTorus2D, z2Vec_neg, inner_neg_left]; congr 1; push_cast; ring

private noncomputable def coords2D : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm

private lemma coords2D_apply (x : EuclideanSpace ℝ (Fin 2)) : coords2D x = fun i ↦ x i := rfl

private lemma measurePreserving_coords2D : MeasurePreserving coords2D :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)

private lemma coords2D_preimage_ae_eq_fundamentalDomain :
    coords2D ⁻¹' {y : Fin 2 → ℝ | ∀ i, y i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)}
      =ᵐ[volume] ZSpan.fundamentalDomain stdBasis2D.toBasis := by
  have hcube : {y : Fin 2 → ℝ | ∀ i, y i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)}
      =ᵐ[volume] univ.pi fun _ : Fin 2 ↦ Ico (0 : ℝ) 1 := by
    have := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ))
      (f := 0) (g := 1)).trans (Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)).symm
    simpa [Set.pi, volume_pi] using this
  have hset : coords2D ⁻¹' (univ.pi fun _ : Fin 2 ↦ Ico (0 : ℝ) 1) =
      ZSpan.fundamentalDomain stdBasis2D.toBasis := by
    ext x
    simp only [mem_preimage, mem_univ_pi, coords2D_apply, ZSpan.mem_fundamentalDomain,
      stdBasis2D.coe_toBasis_repr_apply, stdBasis2D_repr]
  rw [← hset]
  exact measurePreserving_coords2D.quasiMeasurePreserving.preimage_ae_eq hcube

private lemma exists_finset_ball_z2Vec_eq_zero {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : HasCompactSupport g) (R : ℝ) :
    ∃ s : Finset (Fin 2 → ℤ), ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ m ∉ s, g (u + z2Vec m) = 0 := by
  obtain ⟨R₀, hR₀⟩ := hg.isCompact.isBounded.subset_closedBall 0
  let B := max (R₀ + |R| + 1) 0
  have hfin : (closedBall (0 : Fin 2 → ℤ) B).Finite :=
    (isCompact_closedBall (0 : Fin 2 → ℤ) B).finite_of_discrete
  refine ⟨hfin.toFinset, fun u hu m hm ↦ ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hm ?_
  rw [Finite.mem_toFinset, mem_closedBall_zero_iff]
  have h1 : ‖u + z2Vec m‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hmem)
  have h2 : ‖u‖ ≤ |R| := (mem_closedBall_zero_iff.mp hu).trans (le_abs_self R)
  have h3 : ‖z2Vec m‖ ≤ B := by
    have hsub := norm_sub_le (u + z2Vec m) u
    rw [add_sub_cancel_left] at hsub
    exact (hsub.trans (add_le_add h1 h2)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i ↦ ?_
  rw [← Int.norm_cast_real, ← z2Vec_apply]
  exact (PiLp.norm_apply_le (z2Vec m) i).trans h3

/-- Finiteness of the support of the periodized lattice series `m ↦ f (x + L • z2Vec m)` for any
compactly supported function `f : EuclideanSpace ℝ (Fin 2) → ℂ` and nonzero lattice step `L`. -/
theorem finite_support_periodize_z2Vec {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_supp : HasCompactSupport f) {L : ℝ} (hL : L ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    (Function.support (fun m : Fin 2 → ℤ ↦ f (x + L • z2Vec m))).Finite := by
  obtain ⟨s, hs⟩ := exists_finset_ball_z2Vec_eq_zero (hf_supp.comp_smul hL) ‖L⁻¹ • x‖
  refine s.finite_toSet.subset fun m hm ↦ ?_
  by_contra hm_not
  have hzero := hs (L⁻¹ • x) (mem_closedBall_zero_iff.mpr le_rfl) m hm_not
  rw [smul_add, smul_inv_smul₀ hL] at hzero
  exact hm hzero

/-- Summability of the periodized lattice series `m ↦ f (x + L • z2Vec m)` for any compactly
supported function `f : EuclideanSpace ℝ (Fin 2) → ℂ` and nonzero lattice step `L`. -/
theorem summable_periodize_z2Vec {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_supp : HasCompactSupport f) {L : ℝ} (hL : L ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    Summable (fun m : Fin 2 → ℤ ↦ f (x + L • z2Vec m)) :=
  summable_of_hasFiniteSupport (finite_support_periodize_z2Vec hf_supp hL x)

private lemma continuous_periodize_z2Vec {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ ∑' m : Fin 2 → ℤ, g (u + z2Vec m)) := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_ball_z2Vec_eq_zero hg_supp (‖u₀‖ + 1)
  have hev : (fun u ↦ ∑' m : Fin 2 → ℤ, g (u + z2Vec m)) =ᶠ[𝓝 u₀]
      fun u ↦ ∑ m ∈ s, g (u + z2Vec m) := by
    filter_upwards [ball_mem_nhds u₀ one_pos] with u hu
    refine tsum_eq_sum fun m hm ↦ hs u (mem_closedBall_zero_iff.mpr ?_) m hm
    have := norm_sub_norm_le u u₀
    rw [mem_ball, dist_eq_norm] at hu
    linarith
  have hsum_cont : Continuous (fun u ↦ ∑ m ∈ s, g (u + z2Vec m)) := by fun_prop
  exact hsum_cont.continuousAt.congr_of_eventuallyEq hev

private noncomputable def periodizeTorus2D_aux {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    C(EuclideanSpace ℝ (Fin 2), ℂ) :=
  ⟨fun u ↦ ∑' m : Fin 2 → ℤ, g (u + z2Vec m), continuous_periodize_z2Vec hg_cont hg_supp⟩

private lemma factorsThrough_periodizeTorus2D_aux {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Function.FactorsThrough (periodizeTorus2D_aux hg_cont hg_supp) toTorus2D := fun x y h ↦ by
  obtain ⟨m₀, rfl⟩ := toTorus2D_eq_iff.mp h
  dsimp only [periodizeTorus2D_aux, ContinuousMap.coe_mk]
  rw [← (Equiv.addLeft m₀).tsum_eq]; congr 1 with m
  change g (x + z2Vec (m₀ + m)) = g (x + z2Vec m₀ + z2Vec m); rw [z2Vec_add, ← add_assoc]

private noncomputable def periodizeTorus2D {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) : C(UnitAddTorus (Fin 2), ℂ) :=
  isQuotientMap_toTorus2D.lift (f := ⟨toTorus2D, isQuotientMap_toTorus2D.continuous⟩)
    (periodizeTorus2D_aux hg_cont hg_supp) (factorsThrough_periodizeTorus2D_aux hg_cont hg_supp)

private lemma periodizeTorus2D_toTorus2D {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (u : EuclideanSpace ℝ (Fin 2)) :
    periodizeTorus2D hg_cont hg_supp (toTorus2D u) = ∑' m : Fin 2 → ℤ, g (u + z2Vec m) :=
  DFunLike.congr_fun (isQuotientMap_toTorus2D.lift_comp
    (f := ⟨toTorus2D, isQuotientMap_toTorus2D.continuous⟩)
    (periodizeTorus2D_aux hg_cont hg_supp) (factorsThrough_periodizeTorus2D_aux hg_cont hg_supp)) u

private lemma mFourierCoeff_periodizeTorus2D {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (n : Fin 2 → ℤ) :
    mFourierCoeff (periodizeTorus2D hg_cont hg_supp) (-n) =
      ∫ v : EuclideanSpace ℝ (Fin 2), g v * Complex.exp (2 * π * Complex.I * ⟪z2Vec n, v⟫_ℝ) := by
  let D := ZSpan.fundamentalDomain stdBasis2D.toBasis
  have hD_meas : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet stdBasis2D.toBasis
  have hD_bdd : Bornology.IsBounded D := ZSpan.fundamentalDomain_isBounded stdBasis2D.toBasis
  obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall 0
  obtain ⟨s, hs⟩ := exists_finset_ball_z2Vec_eq_zero hg_supp R
  have h1 : mFourierCoeff (periodizeTorus2D hg_cont hg_supp) (-n) =
      ∫ u in D, mFourier n (toTorus2D u) * ∑' m : Fin 2 → ℤ, g (u + z2Vec m) := by
    rw [mFourierCoeff_eq_integral _ (-n) 0, neg_neg,
      ← measurePreserving_coords2D.setIntegral_preimage_emb coords2D.measurableEmbedding,
      setIntegral_congr_set coords2D_preimage_ae_eq_fundamentalDomain]
    refine setIntegral_congr_fun hD_meas fun u _ ↦ ?_
    simp only [coords2D_apply, ← toTorus2D_def, smul_eq_mul, periodizeTorus2D_toTorus2D]
  have hχ : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ mFourier n (toTorus2D u)) :=
    (mFourier n).continuous.comp isQuotientMap_toTorus2D.continuous
  have hint_g : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      g v * Complex.exp (2 * π * Complex.I * ⟪z2Vec n, v⟫_ℝ)) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      integrable_mul_cexp_inner (hg_cont.integrable_of_hasCompactSupport hg_supp) (2 * π) (z2Vec n)
  have h2 : (∫ u in D, mFourier n (toTorus2D u) * ∑' m : Fin 2 → ℤ, g (u + z2Vec m)) =
      ∑ m ∈ s, ∫ u in D, mFourier n (toTorus2D u) * g (u + z2Vec m) := by
    have hfin : ∀ u ∈ D, mFourier n (toTorus2D u) * (∑' m : Fin 2 → ℤ, g (u + z2Vec m)) =
        ∑ m ∈ s, mFourier n (toTorus2D u) * g (u + z2Vec m) := fun u hu ↦ by
      rw [tsum_eq_sum fun m hm ↦ hs u (hR hu) m hm, Finset.mul_sum]
    rw [setIntegral_congr_fun hD_meas hfin, integral_finsetSum]
    intro m _
    exact ((hχ.mul (hg_cont.comp (continuous_id.add continuous_const))).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  have h3 : (∑ m ∈ s, ∫ u in D, mFourier n (toTorus2D u) * g (u + z2Vec m)) =
      ∑' m : Fin 2 → ℤ, ∫ u in D, mFourier n (toTorus2D u) * g (u + z2Vec m) :=
    (tsum_eq_sum fun m hm ↦ by
      rw [setIntegral_congr_fun hD_meas fun u hu ↦ by rw [hs u (hR hu) m hm, mul_zero],
        integral_zero]).symm
  have : VAddInvariantMeasure (span ℤ (Set.range stdBasis2D.toBasis))
      (EuclideanSpace ℝ (Fin 2)) volume :=
    inferInstanceAs (VAddInvariantMeasure
      (span ℤ (Set.range stdBasis2D.toBasis)).toAddSubgroup (EuclideanSpace ℝ (Fin 2)) volume)
  rw [h1, h2, h3,
    (ZSpan.isAddFundamentalDomain stdBasis2D.toBasis volume).integral_eq_tsum'' _ hint_g,
    ← z2LatticeEquiv.toEquiv.tsum_eq]
  congr 1 with m
  refine setIntegral_congr_fun hD_meas fun u _ ↦ ?_
  simp only [LinearEquiv.coe_toEquiv, Submodule.vadd_def, vadd_eq_add, coe_z2LatticeEquiv,
    add_comm (z2Vec m) u]
  rw [← mFourier_toTorus2D, toTorus2D_add_z2Vec, mul_comm]

/-- Two-dimensional Poisson summation formula for continuous compactly supported functions
`f : EuclideanSpace ℝ (Fin 2) → ℂ` with summable Fourier samples
`n ↦ spatialFourier2D f (dk • z2Vec n)`. -/
theorem tsum_z2Vec_eq_tsum_spatialFourier2D {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) {dk : ℝ} (hdk : 0 < dk)
    (hsum : Summable (fun n : Fin 2 → ℤ ↦ spatialFourier2D f (dk • z2Vec n)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∑' m : Fin 2 → ℤ, f (x + (2 * Real.pi / dk) • z2Vec m)) =
      ((dk / (2 * Real.pi) : ℝ) ^ 2 : ℂ) *
        ∑' n : Fin 2 → ℤ,
          spatialFourier2D f (dk • z2Vec n) * Complex.exp (-Complex.I * ⟪dk • z2Vec n, x⟫_ℝ) := by
  let L : ℝ := 2 * π / dk
  have hL_pos : 0 < L := div_pos (mul_pos two_pos Real.pi_pos) hdk
  have hL_ne : L ≠ 0 := hL_pos.ne'
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun u ↦ f (L • u)
  have hg_cont : Continuous g := hf_cont.comp (continuous_const_smul L)
  have hg_supp : HasCompactSupport g := hf_supp.comp_smul hL_ne
  let P := periodizeTorus2D hg_cont hg_supp
  have hcoeff (n : Fin 2 → ℤ) :
      mFourierCoeff P (-n) = ((dk / (2 * π) : ℝ) ^ 2 : ℂ) * spatialFourier2D f (dk • z2Vec n) := by
    rw [mFourierCoeff_periodizeTorus2D]
    have hcov := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y * Complex.exp (Complex.I * ⟪dk • z2Vec n, y⟫_ℝ)) L
    have hint_eq : (∫ v : EuclideanSpace ℝ (Fin 2),
          g v * Complex.exp (2 * π * Complex.I * ⟪z2Vec n, v⟫_ℝ)) =
        ∫ v : EuclideanSpace ℝ (Fin 2),
          f (L • v) * Complex.exp (Complex.I * ⟪dk • z2Vec n, L • v⟫_ℝ) := by
      congr 1 with v; congr 2
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hLdk : dk * (L * ⟪z2Vec n, v⟫_ℝ) = 2 * π * ⟪z2Vec n, v⟫_ℝ := by
        dsimp only [L]; field_simp [hdk.ne']
      rw [hLdk]; push_cast; ring
    rw [hint_eq, hcov, finrank_euclideanFinTwo, abs_inv, abs_of_pos (sq_pos_of_pos hL_pos),
      ← spatialFourier2D_def, Complex.real_smul]
    congr 1
    have hscale : (L ^ 2)⁻¹ = (dk / (2 * π)) ^ 2 := by
      dsimp only [L]; field_simp [hdk.ne', two_pi_ne_zero_real]
    rw [hscale]; push_cast; rfl
  have hsum_coeff : Summable (mFourierCoeff P) := by
    rw [← (Equiv.neg (Fin 2 → ℤ)).summable_iff]
    exact (hsum.mul_left (((dk / (2 * π) : ℝ) ^ 2 : ℂ))).congr fun n ↦ (hcoeff n).symm
  have hseries := hasSum_mFourier_series_apply_of_summable hsum_coeff (toTorus2D (L⁻¹ • x))
  have hlhs : P (toTorus2D (L⁻¹ • x)) = ∑' m : Fin 2 → ℤ, f (x + L • z2Vec m) := by
    rw [periodizeTorus2D_toTorus2D]; congr 1 with m; dsimp only [g]
    rw [smul_add, smul_inv_smul₀ hL_ne]
  rw [hlhs] at hseries
  rw [hseries.tsum_eq.symm, ← (Equiv.neg (Fin 2 → ℤ)).tsum_eq, ← tsum_mul_left]
  congr 1 with n
  simp only [Equiv.neg_apply, smul_eq_mul, hcoeff n, mFourier_neg_toTorus2D, mul_assoc]
  congr 2
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hphase : -2 * π * (L⁻¹ * ⟪z2Vec n, x⟫_ℝ) = -(dk * ⟪z2Vec n, x⟫_ℝ) := by
    dsimp only [L]; field_simp [hdk.ne', two_pi_ne_zero_real]
  congr 1
  convert congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hphase using 1 <;> (push_cast; ring)

/-- Aliasing error formula separating the `m = 0` term in two-dimensional Poisson summation for
continuous compactly supported functions on `EuclideanSpace ℝ (Fin 2)`. -/
theorem sub_tsum_spatialFourier2D_eq_neg_tsum_ne_zero {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) {dk : ℝ} (hdk : 0 < dk)
    (hsum : Summable (fun n : Fin 2 → ℤ ↦ spatialFourier2D f (dk • z2Vec n)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    f x - ((dk / (2 * Real.pi) : ℝ) ^ 2 : ℂ) *
        (∑' n : Fin 2 → ℤ,
          spatialFourier2D f (dk • z2Vec n) * Complex.exp (-Complex.I * ⟪dk • z2Vec n, x⟫_ℝ)) =
      -∑' m : {m : Fin 2 → ℤ // m ≠ 0}, f (x + (2 * Real.pi / dk) • z2Vec m.1) := by
  classical
  have hL : (2 * π / dk) ≠ 0 := (div_pos (mul_pos two_pos Real.pi_pos) hdk).ne'
  have hper := summable_periodize_z2Vec hf_supp hL x
  have hsplit := hper.tsum_eq_add_tsum_ite (0 : Fin 2 → ℤ)
  rw [z2Vec_zero, smul_zero, add_zero] at hsplit
  have hite : (∑' m : Fin 2 → ℤ,
        ite (m = 0) 0 (f (x + (2 * π / dk) • z2Vec m))) =
      ∑' m : {m : Fin 2 → ℤ // m ≠ 0}, f (x + (2 * π / dk) • z2Vec m.1) := by
    let s : Set (Fin 2 → ℤ) := {m : Fin 2 → ℤ | m ≠ 0}
    have hsub := tsum_subtype s (fun m ↦ f (x + (2 * π / dk) • z2Vec m))
    refine Eq.trans ?_ hsub.symm
    congr 1 with m
    by_cases hm : m = 0 <;> simp [s, Set.indicator, hm]
  rw [hite] at hsplit
  rw [← tsum_z2Vec_eq_tsum_spatialFourier2D hf_cont hf_supp hdk hsum x, hsplit]
  ring

private lemma hasCompactSupport_of_box_support {f : EuclideanSpace ℝ (Fin 2) → ℂ} {B : ℝ}
    (hB : 0 ≤ B)
    (hf_box : ∀ z : EuclideanSpace ℝ (Fin 2), B ≤ |z 0| ∨ B ≤ |z 1| → f z = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * B)) fun z hz ↦ ?_
  rw [Function.mem_support] at hz
  have hlt : |z 0| < B ∧ |z 1| < B := by
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    exact hz (hf_box z hnot)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), hlt.1, hlt.2, hB]

/-- Zero-aliasing exact trapezoidal Fourier inversion on `[-L, L]^2` for continuous functions
vanishing outside `(-R - L, R + L)^2` whenever `0 < dk ≤ 2π / (R + 2L)`. -/
theorem eq_tsum_spatialFourier2D_of_box_support {f : EuclideanSpace ℝ (Fin 2) → ℂ} {R L dk : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hf_cont : Continuous f)
    (hf_box : ∀ z : EuclideanSpace ℝ (Fin 2), R + L ≤ |z 0| ∨ R + L ≤ |z 1| → f z = 0)
    (hdk_pos : 0 < dk) (hdk_le : dk ≤ 2 * Real.pi / (R + 2 * L))
    (hsum : Summable (fun n : Fin 2 → ℤ ↦ spatialFourier2D f (dk • z2Vec n)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : |x 0| ≤ L) (hx1 : |x 1| ≤ L) :
    f x = ((dk / (2 * Real.pi) : ℝ) ^ 2 : ℂ) *
      ∑' n : Fin 2 → ℤ,
        spatialFourier2D f (dk • z2Vec n) * Complex.exp (-Complex.I * ⟪dk • z2Vec n, x⟫_ℝ) := by
  have hf_supp : HasCompactSupport f := hasCompactSupport_of_box_support (by linarith) hf_box
  have hstep : R + 2 * L ≤ 2 * π / dk := by
    have hR2L : 0 < R + 2 * L := by linarith
    rw [le_div_iff₀ hdk_pos]
    exact (le_div_iff₀ hR2L).mp hdk_le |>.trans_eq' (mul_comm _ _)
  have hvanish : ∀ m : {m : Fin 2 → ℤ // m ≠ 0},
      f (x + (2 * π / dk) • z2Vec m.1) = 0 := by
    rintro ⟨m, hm⟩
    have hex : ∃ j : Fin 2, m j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hmj : (1 : ℝ) ≤ |(m j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have hstep_pos : 0 ≤ 2 * π / dk := by linarith
    have hmul : R + 2 * L ≤ (2 * π / dk) * |(m j : ℝ)| := by nlinarith
    have hcoord (i : Fin 2) (hxi : |x i| ≤ L) (hmi : R + 2 * L ≤ (2 * π / dk) * |(m i : ℝ)|) :
        R + L ≤ |(x + (2 * π / dk) • z2Vec m) i| := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z2Vec_apply]
      have htri := abs_sub_abs_le_abs_sub ((2 * π / dk) * (m i : ℝ)) (-x i)
      rw [abs_mul, abs_of_nonneg hstep_pos, abs_neg, sub_neg_eq_add, add_comm] at htri
      linarith
    fin_cases j
    · exact hf_box _ (Or.inl (hcoord 0 hx0 hmul))
    · exact hf_box _ (Or.inr (hcoord 1 hx1 hmul))
  have halias := sub_tsum_spatialFourier2D_eq_neg_tsum_ne_zero hf_cont hf_supp hdk_pos hsum x
  simp only [hvanish, tsum_zero, neg_zero] at halias
  exact sub_eq_zero.mp halias

/-- Sharpness of the zero-aliasing threshold `2π / (R + 2L)`: for every `dk > 2π / (R + 2L)`,
there exist a nonnegative real-valued continuous function `f : EuclideanSpace ℝ (Fin 2) → ℂ`
supported strictly inside `(-R - L, R + L)^2` with summable Fourier samples and a target point
`x ∈ [-L, L]^2` where the trapezoidal Fourier series is real and strictly exceeds `f x`. -/
theorem exists_aliasing_of_two_pi_div_lt {R L dk : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hdk : 2 * Real.pi / (R + 2 * L) < dk) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧
      (∀ z, (f z).im = 0 ∧ 0 ≤ (f z).re) ∧
      (∀ z, R + L ≤ |z 0| ∨ R + L ≤ |z 1| → f z = 0) ∧
      Summable (fun n : Fin 2 → ℤ ↦ spatialFourier2D f (dk • z2Vec n)) ∧
      |x 0| ≤ L ∧ |x 1| ≤ L ∧
      (f x).re < (((dk / (2 * Real.pi) : ℝ) ^ 2 : ℂ) *
        ∑' n : Fin 2 → ℤ,
          spatialFourier2D f (dk • z2Vec n) *
            Complex.exp (-Complex.I * ⟪dk • z2Vec n, x⟫_ℝ)).re ∧
      (((dk / (2 * Real.pi) : ℝ) ^ 2 : ℂ) *
        ∑' n : Fin 2 → ℤ,
          spatialFourier2D f (dk • z2Vec n) *
            Complex.exp (-Complex.I * ⟪dk • z2Vec n, x⟫_ℝ)).im = 0 ∧
      f x ≠ ((dk / (2 * Real.pi) : ℝ) ^ 2 : ℂ) *
        ∑' n : Fin 2 → ℤ,
          spatialFourier2D f (dk • z2Vec n) *
            Complex.exp (-Complex.I * ⟪dk • z2Vec n, x⟫_ℝ) := by
  have hR2L : 0 < R + 2 * L := by linarith
  have hdk_pos : 0 < dk := lt_trans (div_pos (mul_pos two_pos Real.pi_pos) hR2L) hdk
  let S : ℝ := 2 * π / dk
  have hS_pos : 0 < S := div_pos (mul_pos two_pos Real.pi_pos) hdk_pos
  have hS_lt : S < R + 2 * L := by
    dsimp only [S]
    rw [div_lt_iff₀ hdk_pos]
    have := (div_lt_iff₀ hR2L).mp hdk
    linarith
  let η : ℝ := min (min (R + 2 * L - S) (R + L)) S / 2
  have hη_pos : 0 < η := by
    dsimp only [η]
    have _h1 : 0 < R + 2 * L - S := by linarith
    have _h2 : 0 < R + L := by linarith
    positivity
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-L, 0]
  let m₁ : Fin 2 → ℤ := ![1, 0]
  let z₁ : EuclideanSpace ℝ (Fin 2) := x₀ + S • z2Vec m₁
  let b : ContDiffBump z₁ := ⟨η / 2, η, half_pos hη_pos, half_lt_self hη_pos⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦ (b z : ℂ)
  have hf_smooth : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hf_supp : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_cont : Continuous f := hf_smooth.continuous
  have hf_real_nonneg : ∀ z, (f z).im = 0 ∧ 0 ≤ (f z).re := fun z ↦
    ⟨Complex.ofReal_im (b z), b.nonneg⟩
  have hf_box : ∀ z : EuclideanSpace ℝ (Fin 2), R + L ≤ |z 0| ∨ R + L ≤ |z 1| → f z = 0 := by
    intro z hz
    rw [Complex.ofReal_eq_zero]
    refine b.zero_of_le_dist ?_
    change η ≤ dist z z₁
    have hz1_0 : z₁ 0 = S - L := by
      simp only [z₁, x₀, m₁, PiLp.add_apply, PiLp.smul_apply, z2Vec_apply, smul_eq_mul]
      norm_num; ring
    have hz1_1 : z₁ 1 = 0 := by simp [z₁, x₀, m₁]
    have hη_le1 : η ≤ (R + 2 * L - S) / 2 := by
      dsimp only [η]
      linarith [min_le_left (min (R + 2 * L - S) (R + L)) S,
        min_le_left (R + 2 * L - S) (R + L)]
    have hη_le2 : η ≤ (R + L) / 2 := by
      dsimp only [η]
      linarith [min_le_left (min (R + 2 * L - S) (R + L)) S,
        min_le_right (R + 2 * L - S) (R + L)]
    have hη_le3 : η ≤ S / 2 := by
      dsimp only [η]
      linarith [min_le_right (min (R + 2 * L - S) (R + L)) S]
    rcases hz with hz0 | hz1
    · have hcoord : |z 0 - z₁ 0| ≤ dist z z₁ := by
        rw [dist_eq_norm, ← Real.norm_eq_abs, ← PiLp.sub_apply]
        exact PiLp.norm_apply_le (z - z₁) 0
      rw [hz1_0] at hcoord
      rcases le_or_gt 0 (z 0) with hsign | hsign
      · rw [abs_of_nonneg hsign] at hz0
        exact ((by linarith : η ≤ z 0 - (S - L)).trans (le_abs_self _)).trans hcoord
      · rw [abs_of_neg hsign] at hz0
        exact ((by linarith : η ≤ -(z 0 - (S - L))).trans (neg_le_abs _)).trans hcoord
    · have hcoord : |z 1 - z₁ 1| ≤ dist z z₁ := by
        rw [dist_eq_norm, ← Real.norm_eq_abs, ← PiLp.sub_apply]
        exact PiLp.norm_apply_le (z - z₁) 1
      rw [hz1_1, sub_zero] at hcoord
      exact (hη_le2.trans (by linarith : (R + L) / 2 ≤ R + L)).trans (hz1.trans hcoord)
  have hsum : Summable (fun n : Fin 2 → ℤ ↦ spatialFourier2D f (dk • z2Vec n)) := by
    let F : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := hf_supp.toSchwartzMap hf_smooth
    have hF_coe : (F : EuclideanSpace ℝ (Fin 2) → ℂ) = f :=
      funext (HasCompactSupport.toSchwartzMap_toFun hf_supp hf_smooth)
    let c : ℝ := (2 * π)⁻¹ * dk
    have hc_ne : c ≠ 0 := mul_ne_zero (inv_ne_zero two_pi_ne_zero_real) hdk_pos.ne'
    let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 c hc_ne)
    let G : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (𝓕⁻ F)
    let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := span ℤ (Set.range stdBasis2D.toBasis)
    have hΛ_sum := ZLattice.summable_poisson_left Λ G 0
    rw [← z2LatticeEquiv.toEquiv.summable_iff] at hΛ_sum
    refine hΛ_sum.congr fun n ↦ ?_
    simp only [Function.comp_apply, zero_add, LinearEquiv.coe_toEquiv, coe_z2LatticeEquiv, G,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, A,
      ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0,
      SchwartzMap.fourierInv_coe, hF_coe, c]
    rw [spatialFourier2D_eq_fourierInv, smul_smul]
  have hx0_0 : |x₀ 0| ≤ L := by simp [x₀, abs_of_pos hL]
  have hx0_1 : |x₀ 1| ≤ L := by simp [x₀, hL.le]
  have hfx0 : f x₀ = 0 := by
    rw [Complex.ofReal_eq_zero]
    refine b.zero_of_le_dist ?_
    change η ≤ dist x₀ z₁
    have hsub : x₀ - z₁ = (-S) • z2Vec m₁ := by
      ext i; simp only [z₁, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdist : dist x₀ z₁ = S := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hS_pos,
        EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [m₁]
    rw [hdist]; dsimp only [η]; linarith [min_le_right (min (R + 2 * L - S) (R + L)) S]
  have hfz1 : f z₁ = 1 := by
    dsimp only [f]
    rw [b.one_of_mem_closedBall (mem_closedBall_self (half_pos hη_pos).le), Complex.ofReal_one]
  have hper := tsum_z2Vec_eq_tsum_spatialFourier2D hf_cont hf_supp hdk_pos hsum x₀
  have hper_sum : Summable (fun m : Fin 2 → ℤ ↦ f (x₀ + S • z2Vec m)) :=
    summable_periodize_z2Vec hf_supp hS_pos.ne' x₀
  have hsum_per : Summable (fun m : Fin 2 → ℤ ↦ (f (x₀ + S • z2Vec m)).re) :=
    Complex.reCLM.summable hper_sum
  have hre_tsum : (∑' m : Fin 2 → ℤ, f (x₀ + S • z2Vec m)).re =
      ∑' m : Fin 2 → ℤ, (f (x₀ + S • z2Vec m)).re :=
    Complex.re_tsum hper_sum
  have him_tsum : (∑' m : Fin 2 → ℤ, f (x₀ + S • z2Vec m)).im =
      ∑' m : Fin 2 → ℤ, (f (x₀ + S • z2Vec m)).im :=
    Complex.im_tsum hper_sum
  have hm1_val : (f (x₀ + S • z2Vec m₁)).re = 1 := by
    change (f z₁).re = 1; rw [hfz1, Complex.one_re]
  have hle : 1 ≤ ∑' m : Fin 2 → ℤ, (f (x₀ + S • z2Vec m)).re := by
    rw [← hm1_val]
    exact hsum_per.le_tsum m₁ (fun _ _ ↦ (hf_real_nonneg _).2)
  have hlt_re : (f x₀).re < (((dk / (2 * Real.pi) : ℝ) ^ 2 : ℂ) *
      ∑' n : Fin 2 → ℤ,
        spatialFourier2D f (dk • z2Vec n) *
          Complex.exp (-Complex.I * ⟪dk • z2Vec n, x₀⟫_ℝ)).re := by
    rw [← hper]
    change (f x₀).re < (∑' m : Fin 2 → ℤ, f (x₀ + S • z2Vec m)).re
    rw [hre_tsum, hfx0, Complex.zero_re]
    linarith
  have him_zero : (((dk / (2 * Real.pi) : ℝ) ^ 2 : ℂ) *
      ∑' n : Fin 2 → ℤ,
        spatialFourier2D f (dk • z2Vec n) *
          Complex.exp (-Complex.I * ⟪dk • z2Vec n, x₀⟫_ℝ)).im = 0 := by
    rw [← hper]
    change (∑' m : Fin 2 → ℤ, f (x₀ + S • z2Vec m)).im = 0
    have him_each : (fun m : Fin 2 → ℤ ↦ (f (x₀ + S • z2Vec m)).im) = fun _ ↦ 0 :=
      funext fun m ↦ (hf_real_nonneg _).1
    rw [him_tsum, him_each, tsum_zero]
  have hneq : f x₀ ≠ ((dk / (2 * Real.pi) : ℝ) ^ 2 : ℂ) *
      ∑' n : Fin 2 → ℤ,
        spatialFourier2D f (dk • z2Vec n) *
          Complex.exp (-Complex.I * ⟪dk • z2Vec n, x₀⟫_ℝ) :=
    fun heq ↦ hlt_re.ne (congrArg Complex.re heq)
  exact ⟨f, x₀, hf_cont, hf_real_nonneg, hf_box, hsum, hx0_0, hx0_1, hlt_re, him_zero, hneq⟩

/-! ### Section 4: 2D lattice power-law summability, `L¹` integrability, and cubic tail bound -/

private def chebyshevNorm2D (n : Fin 2 → ℤ) : ℕ := max (n 0).natAbs (n 1).natAbs

private lemma chebyshevNorm2D_eq_zero_iff {n : Fin 2 → ℤ} :
    chebyshevNorm2D n = 0 ↔ n = 0 := by
  simp only [chebyshevNorm2D, Nat.max_eq_zero_iff, Int.natAbs_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ by fin_cases i <;> simp [h], fun h ↦ by simp [h]⟩

private lemma chebyshevNorm2D_le_norm (n : Fin 2 → ℤ) :
    (chebyshevNorm2D n : ℝ) ≤ ‖z2Vec n‖ := by
  have hcoord (i : Fin 2) : ((n i).natAbs : ℝ) ≤ ‖z2Vec n‖ := by
    have h := PiLp.norm_apply_le (z2Vec n) i
    rwa [z2Vec_apply, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h
  rw [chebyshevNorm2D, Nat.cast_max]
  exact max_le (hcoord 0) (hcoord 1)

private lemma norm_z2Vec_le_sqrt_two_mul_chebyshevNorm2D (n : Fin 2 → ℤ) :
    ‖z2Vec n‖ ≤ √2 * (chebyshevNorm2D n : ℝ) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [z2Vec_apply, Real.norm_eq_abs]
  have h0 : |(n 0 : ℝ)| ≤ (chebyshevNorm2D n : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast le_max_left (n 0).natAbs (n 1).natAbs
  have h1 : |(n 1 : ℝ)| ≤ (chebyshevNorm2D n : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast le_max_right (n 0).natAbs (n 1).natAbs
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg _)), mul_pow,
    Real.sq_sqrt zero_le_two]
  exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (n 0 : ℝ), abs_nonneg (n 1 : ℝ)])

private def chebyshevBoxFinset (r : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)

private lemma mem_chebyshevBoxFinset_iff {r : ℕ} {n : Fin 2 → ℤ} :
    n ∈ chebyshevBoxFinset r ↔ chebyshevNorm2D n ≤ r := by
  simp only [chebyshevBoxFinset, Fintype.mem_piFinset, Finset.mem_Icc, chebyshevNorm2D, max_le_iff]
  refine ⟨fun h ↦ ?_, fun ⟨_h0, _h1⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; exact ⟨by omega, by omega⟩
  · fin_cases i
    · change -(r : ℤ) ≤ n 0 ∧ n 0 ≤ (r : ℤ); omega
    · change -(r : ℤ) ≤ n 1 ∧ n 1 ≤ (r : ℤ); omega

private lemma card_chebyshevBoxFinset (r : ℕ) :
    (chebyshevBoxFinset r).card = (2 * r + 1) ^ 2 := by
  simp only [chebyshevBoxFinset, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const]
  congr 1; omega

private def chebyshevShellFinset (r : ℕ) : Finset (Fin 2 → ℤ) :=
  if r = 0 then {0} else chebyshevBoxFinset r \ chebyshevBoxFinset (r - 1)

private lemma mem_chebyshevShellFinset_iff {r : ℕ} {n : Fin 2 → ℤ} :
    n ∈ chebyshevShellFinset r ↔ chebyshevNorm2D n = r := by
  dsimp only [chebyshevShellFinset]
  split_ifs with hr
  · subst hr; simp [chebyshevNorm2D_eq_zero_iff]
  · simp only [Finset.mem_sdiff, mem_chebyshevBoxFinset_iff]; omega

private lemma card_chebyshevShellFinset_of_pos {r : ℕ} (hr : 1 ≤ r) :
    (chebyshevShellFinset r).card = 8 * r := by
  have hr0 : r ≠ 0 := by omega
  have hsub : chebyshevBoxFinset (r - 1) ⊆ chebyshevBoxFinset r := fun n hn ↦ by
    rw [mem_chebyshevBoxFinset_iff] at hn ⊢; omega
  rw [chebyshevShellFinset, ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim),
    Finset.card_sdiff_of_subset hsub, card_chebyshevBoxFinset, card_chebyshevBoxFinset]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := Nat.exists_eq_succ_of_ne_zero hr0
  simp only [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)

private lemma finite_norm_z2Vec_le {dk K : ℝ} (hdk : 0 < dk) :
    {n : Fin 2 → ℤ | ‖dk • z2Vec n‖ ≤ K}.Finite := by
  rcases lt_or_ge K 0 with hK | _hK
  · refine Set.finite_empty.subset fun n hn ↦ ?_
    exact ((hK.trans_le (norm_nonneg _)).not_ge hn).elim
  · refine (chebyshevBoxFinset ⌊K / dk⌋₊).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hdk] at hn
    rw [Finset.mem_coe, mem_chebyshevBoxFinset_iff]
    exact Nat.le_floor ((le_div_iff₀ hdk).mpr
      ((mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_left (chebyshevNorm2D_le_norm n)
        hdk.le).trans hn)))

/-- Power-law summability on the two-dimensional integer lattice: if `p > 2`, `dk > 0`, and
`‖a n‖ ≤ C * ‖dk • z2Vec n‖ ^ (-p)` outside a ball of radius `K ≥ 0`, then `a` is summable on
`Fin 2 → ℤ`. -/
theorem summable_z2Vec_of_norm_rpow_le {a : (Fin 2 → ℤ) → ℂ} {dk p C K : ℝ}
    (hdk : 0 < dk) (hp : 2 < p) (hK : 0 ≤ K)
    (ha : ∀ n : Fin 2 → ℤ, K < ‖dk • z2Vec n‖ → ‖a n‖ ≤ C * ‖dk • z2Vec n‖ ^ (-p)) :
    Summable a := by
  classical
  let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := span ℤ (Set.range stdBasis2D.toBasis)
  have hr : -p < -(Module.finrank ℤ Λ : ℝ) := by
    rw [LinearEquiv.finrank_eq z2LatticeEquiv.symm, Module.finrank_pi, Fintype.card_fin]
    push_cast; linarith
  have hlat_rpow : Summable (fun ℓ : Λ ↦ ‖(ℓ : EuclideanSpace ℝ (Fin 2))‖ ^ (-p)) :=
    ZLattice.summable_norm_rpow Λ (-p) hr
  rw [← z2LatticeEquiv.toEquiv.summable_iff] at hlat_rpow
  have hz2_rpow : Summable (fun n : Fin 2 → ℤ ↦ ‖z2Vec n‖ ^ (-p)) :=
    hlat_rpow.congr fun n ↦ by
      simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, coe_z2LatticeEquiv]
  let C' : ℝ := max C 0
  have hmaj : Summable (fun n : Fin 2 → ℤ ↦ (C' * dk ^ (-p)) * ‖z2Vec n‖ ^ (-p)) :=
    hz2_rpow.mul_left (C' * dk ^ (-p))
  let tail : Set (Fin 2 → ℤ) := {n : Fin 2 → ℤ | K < ‖dk • z2Vec n‖}
  have htail_sum : Summable (tail.indicator (fun n ↦ ‖a n‖)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) n)
      (fun n ↦ ?_) hmaj
    by_cases hn : n ∈ tail
    · rw [Set.indicator_of_mem hn]
      simp only [tail, Set.mem_ofPred_eq] at hn
      have hpos_dkz : 0 < ‖dk • z2Vec n‖ := hK.trans_lt hn
      have hpos_z : 0 < ‖z2Vec n‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdk] at hpos_dkz
        exact pos_of_mul_pos_right hpos_dkz hdk.le
      calc ‖a n‖ ≤ C * ‖dk • z2Vec n‖ ^ (-p) := ha n hn
        _ ≤ C' * ‖dk • z2Vec n‖ ^ (-p) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hpos_dkz.le _)
        _ = (C' * dk ^ (-p)) * ‖z2Vec n‖ ^ (-p) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdk,
            Real.mul_rpow hdk.le hpos_z.le, mul_assoc]
    · rw [Set.indicator_of_notMem hn]
      have : 0 ≤ C' := le_max_right C 0; positivity
  refine Summable.of_norm (htail_sum.congr_cofinite ?_)
  filter_upwards [(finite_norm_z2Vec_le hdk).compl_mem_cofinite] with n hn
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn
  exact Set.indicator_of_mem hn _

/-- Two-dimensional `L¹` integrability under algebraic power-law decay: any continuous function
`g : EuclideanSpace ℝ (Fin 2) → ℂ` satisfying `‖g k‖ ≤ C * ‖k‖ ^ (-p)` for `‖k‖ > K ≥ 0` with
`p > 2` is integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_euclideanFinTwo_of_norm_rpow_le {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p C K : ℝ} (hg_cont : Continuous g) (hp : 2 < p) (hK : 0 ≤ K)
    (hg : ∀ k : EuclideanSpace ℝ (Fin 2), K < ‖k‖ → ‖g k‖ ≤ C * ‖k‖ ^ (-p)) :
    Integrable g := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 (K + 1)
  have h_on_B : IntegrableOn g B volume :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (K + 1))
  have h_jap : Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
      (max C 0 * 2 ^ p) * (1 + ‖k‖) ^ (-p)) volume :=
    (integrable_one_add_norm (by rw [finrank_euclideanFinTwo]; exact_mod_cast hp)).const_mul _
  have h_on_compl : IntegrableOn g Bᶜ volume := by
    refine Integrable.mono' h_jap.restrict hg_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with k hk
    simp only [B, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hk
    have hk_K : K < ‖k‖ := by linarith
    have hk_pos : 0 < ‖k‖ := by linarith [hK]
    have hrpow : (2 * ‖k‖) ^ (-p) ≤ (1 + ‖k‖) ^ (-p) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) p)
        (Real.rpow_le_rpow (by positivity) (by linarith [hK]) (by positivity))
    rw [Real.mul_rpow zero_le_two hk_pos.le, Real.rpow_neg zero_le_two] at hrpow
    have hscale : ‖k‖ ^ (-p) ≤ 2 ^ p * (1 + ‖k‖) ^ (-p) :=
      (inv_mul_le_iff₀ (Real.rpow_pos_of_pos two_pos p)).mp hrpow
    calc ‖g k‖ ≤ C * ‖k‖ ^ (-p) := hg k hk_K
      _ ≤ max C 0 * ‖k‖ ^ (-p) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hk_pos.le _)
      _ ≤ max C 0 * (2 ^ p * (1 + ‖k‖) ^ (-p)) :=
        mul_le_mul_of_nonneg_left hscale (le_max_right C 0)
      _ = (max C 0 * 2 ^ p) * (1 + ‖k‖) ^ (-p) := by ring
  rw [← integrableOn_univ, ← Set.union_compl_self B]
  exact h_on_B.union h_on_compl

private lemma sum_inv_sq_tail_le (N₀ M : ℕ) :
    (∑ j ∈ Finset.range M, ((N₀ + 1 + j : ℝ) ^ 2)⁻¹) ≤
      ((N₀ + 1 : ℝ) ^ 2)⁻¹ + (N₀ + 1 : ℝ)⁻¹ := by
  induction M with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ m _ =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero]
    have htele : (∑ k ∈ Finset.range m, ((N₀ + 1 + ↑(k + 1) : ℝ) ^ 2)⁻¹) ≤
        ∑ k ∈ Finset.range m, ((N₀ + 1 + k : ℝ)⁻¹ - (N₀ + 1 + (k + 1 : ℕ) : ℝ)⁻¹) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : 0 < (N₀ + 1 + k : ℝ) := by positivity
      have h2 : 0 < (N₀ + 1 + (k + 1 : ℕ) : ℝ) := by positivity
      rw [inv_sub_inv h1.ne' h2.ne',
        show (N₀ + 1 + ↑(k + 1) : ℝ) - (N₀ + 1 + (k : ℝ)) = 1 by push_cast; ring, one_div]
      exact inv_anti₀ (mul_pos h1 h2) (by push_cast; nlinarith)
    have hsum_eq := Finset.sum_range_sub' (fun k : ℕ ↦ (N₀ + 1 + (k : ℝ))⁻¹) m
    simp only [Nat.cast_zero, add_zero] at hsum_eq
    have hpos_end : 0 ≤ (N₀ + 1 + m : ℝ)⁻¹ := by positivity
    linarith

private lemma chebyshev_shell_tail_bound {a : (Fin 2 → ℤ) → ℂ} {dk C K : ℝ}
    (hdk : 0 < dk) (hC : 0 ≤ C) (N₀ : ℕ)
    (ha : ∀ n : Fin 2 → ℤ, K < ‖dk • z2Vec n‖ → ‖a n‖ ≤ C / ‖dk • z2Vec n‖ ^ 3)
    (hmem_shell : ∀ n : {n : Fin 2 → ℤ // K < ‖dk • z2Vec n‖}, N₀ + 1 ≤ chebyshevNorm2D n.1)
    (u : Finset {n : Fin 2 → ℤ // K < ‖dk • z2Vec n‖}) :
    ∑ x ∈ u, ‖a x.1‖ ≤ (8 * C / dk ^ 3) * (((N₀ + 1 : ℝ) ^ 2)⁻¹ + (N₀ + 1 : ℝ)⁻¹) := by
  classical
  by_cases hu : u.Nonempty
  · let R_max : ℕ := u.sup (fun x ↦ chebyshevNorm2D x.1)
    let M : ℕ := R_max + 1 - (N₀ + 1)
    have hstep1 : ∑ x ∈ u, ‖a x.1‖ ≤
        ∑ x ∈ u, (C / dk ^ 3) * ((chebyshevNorm2D x.1 : ℝ) ^ 3)⁻¹ := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hcheb_pos : 0 < (chebyshevNorm2D x.1 : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos N₀) (hmem_shell x))
      have hnorm_ge : dk * (chebyshevNorm2D x.1 : ℝ) ≤ ‖dk • z2Vec x.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdk]
        exact mul_le_mul_of_nonneg_left (chebyshevNorm2D_le_norm x.1) hdk.le
      calc ‖a x.1‖ ≤ C / ‖dk • z2Vec x.1‖ ^ 3 := ha x.1 x.2
        _ ≤ C / (dk * (chebyshevNorm2D x.1 : ℝ)) ^ 3 :=
          div_le_div_of_nonneg_left hC (pow_pos (mul_pos hdk hcheb_pos) 3)
            (pow_le_pow_left₀ (mul_nonneg hdk.le hcheb_pos.le) hnorm_ge 3)
        _ = (C / dk ^ 3) * ((chebyshevNorm2D x.1 : ℝ) ^ 3)⁻¹ := by
          rw [mul_pow, div_eq_mul_inv, mul_inv]; ring
    let shells : Finset (Fin 2 → ℤ) :=
      (Finset.range M).biUnion (fun j ↦ chebyshevShellFinset (N₀ + 1 + j))
    have hsub_shells : u.image Subtype.val ⊆ shells := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      have hlo := hmem_shell x
      have hhi : chebyshevNorm2D x.1 ≤ R_max :=
        Finset.le_sup (f := fun y : {n : Fin 2 → ℤ // K < ‖dk • z2Vec n‖} ↦ chebyshevNorm2D y.1) hx
      exact Finset.mem_biUnion.mpr ⟨chebyshevNorm2D x.1 - (N₀ + 1),
        Finset.mem_range.mpr (by dsimp only [M]; omega),
        mem_chebyshevShellFinset_iff.mpr (by omega)⟩
    have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint
        (fun j ↦ chebyshevShellFinset (N₀ + 1 + j)) := by
      intro j₁ _ j₂ _ hj
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      rw [mem_chebyshevShellFinset_iff] at hn₁ hn₂
      omega
    have hstep2 : ∑ x ∈ u, (C / dk ^ 3) * ((chebyshevNorm2D x.1 : ℝ) ^ 3)⁻¹ ≤
        ∑ n ∈ shells, (C / dk ^ 3) * ((chebyshevNorm2D n : ℝ) ^ 3)⁻¹ := by
      rw [← Finset.sum_image (f := fun n ↦ (C / dk ^ 3) * ((chebyshevNorm2D n : ℝ) ^ 3)⁻¹)
        (fun _ _ _ _ h ↦ Subtype.ext h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_shells fun _ _ _ ↦ by positivity
    have hstep3 : ∑ n ∈ shells, (C / dk ^ 3) * ((chebyshevNorm2D n : ℝ) ^ 3)⁻¹ =
        (8 * C / dk ^ 3) * ∑ j ∈ Finset.range M, ((N₀ + 1 + j : ℝ) ^ 2)⁻¹ := by
      dsimp only [shells]
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcongr : ∑ n ∈ chebyshevShellFinset (N₀ + 1 + j),
            (C / dk ^ 3) * ((chebyshevNorm2D n : ℝ) ^ 3)⁻¹ =
          ∑ _n ∈ chebyshevShellFinset (N₀ + 1 + j),
            (C / dk ^ 3) * ((N₀ + 1 + j : ℝ) ^ 3)⁻¹ :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [mem_chebyshevShellFinset_iff.mp hn]; push_cast; rfl
      rw [hcongr, Finset.sum_const, card_chebyshevShellFinset_of_pos (by omega), nsmul_eq_mul]
      have hr_ne : (N₀ + 1 + j : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hdk.ne', hr_ne]
    exact (hstep1.trans (hstep2.trans_eq hstep3)).trans
      (mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le N₀ M) (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hu, Finset.sum_empty]
    positivity

/-- Quantitative cubic tail bound on the two-dimensional integer lattice: if `dk > 0`, `C ≥ 0`,
`K > 0`, and `‖a n‖ ≤ C / ‖dk • z2Vec n‖ ^ 3` for all `n` with `K < ‖dk • z2Vec n‖`, then
`∑' n : {n // K < ‖dk • z2Vec n‖}, ‖a n.1‖ ≤ C * (16 / (dk * K ^ 2) + 16 / (dk ^ 2 * K))`. -/
theorem tsum_z2Vec_cubic_tail_le {a : (Fin 2 → ℤ) → ℂ} {dk C K : ℝ}
    (hdk : 0 < dk) (hC : 0 ≤ C) (hK : 0 < K)
    (ha : ∀ n : Fin 2 → ℤ, K < ‖dk • z2Vec n‖ → ‖a n‖ ≤ C / ‖dk • z2Vec n‖ ^ 3) :
    (∑' n : {n : Fin 2 → ℤ // K < ‖dk • z2Vec n‖}, ‖a n.1‖) ≤
      C * (16 / (dk * K ^ 2) + 16 / (dk ^ 2 * K)) := by
  let N₀ : ℕ := ⌊K / (√2 * dk)⌋₊
  have hN₀_gt : K / (√2 * dk) < (N₀ + 1 : ℝ) := by
    exact Nat.lt_floor_add_one (K / (√2 * dk))
  have hden_pos : 0 < √2 * dk := mul_pos (Real.sqrt_pos.mpr two_pos) hdk
  have hN₀_pos : 0 < (N₀ + 1 : ℝ) := by positivity
  have hinv_N₀ : (N₀ + 1 : ℝ)⁻¹ < √2 * dk / K := by
    rwa [inv_lt_comm₀ hN₀_pos (div_pos hden_pos hK), inv_div]
  have hinv_sq : ((N₀ + 1 : ℝ) ^ 2)⁻¹ ≤ 2 * dk ^ 2 / K ^ 2 := by
    have hsq := sq_lt_sq' (by linarith [inv_pos.mpr hN₀_pos]) hinv_N₀
    rw [inv_pow] at hsq; exact hsq.le.trans_eq (by rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two])
  have hsqrt2_le_two : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hinv_lin : (N₀ + 1 : ℝ)⁻¹ ≤ 2 * dk / K := hinv_N₀.le.trans (by gcongr)
  have hmem_shell : ∀ n : {n : Fin 2 → ℤ // K < ‖dk • z2Vec n‖},
      N₀ + 1 ≤ chebyshevNorm2D n.1 := by
    rintro ⟨n, hn⟩; change N₀ + 1 ≤ chebyshevNorm2D n
    have hnorm : ‖dk • z2Vec n‖ = dk * ‖z2Vec n‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdk]
    have hle := mul_le_mul_of_nonneg_left (norm_z2Vec_le_sqrt_two_mul_chebyshevNorm2D n) hdk.le
    have h2 : K / (√2 * dk) < (chebyshevNorm2D n : ℝ) := (div_lt_iff₀ hden_pos).mpr (by linarith)
    have h3 := (Nat.floor_lt (a := K / (√2 * dk)) (div_nonneg hK.le hden_pos.le)).mpr h2; omega
  refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun u ↦ ?_
  calc ∑ x ∈ u, ‖a x.1‖
      ≤ (8 * C / dk ^ 3) * (((N₀ + 1 : ℝ) ^ 2)⁻¹ + (N₀ + 1 : ℝ)⁻¹) :=
        chebyshev_shell_tail_bound hdk hC N₀ ha hmem_shell u
    _ ≤ (8 * C / dk ^ 3) * (2 * dk ^ 2 / K ^ 2 + 2 * dk / K) :=
        mul_le_mul_of_nonneg_left (add_le_add hinv_sq hinv_lin) (by positivity)
    _ = C * (16 / (dk * K ^ 2) + 16 / (dk ^ 2 * K)) := by
        field_simp [hdk.ne', hK.ne']; ring

end PaperLib.MeasureTheory
