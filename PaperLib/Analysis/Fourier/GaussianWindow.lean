/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Euclidean Fourier Multiplier Bounds, Linear Equivalence Invariance, and 1D Gaussian Periodization

This module develops general-dimension Euclidean Fourier multiplier tools and 1D Gaussian
periodization bounds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Measure-preserving continuous linear equivalence
  `PaperLib.Analysis.Fourier.prodSuccEquiv` between
  $\mathbb{R} \times \mathbb{R}^d$ and $\mathbb{R}^{d+1}$.
* Linear-equivalence and coordinate-dilation invariance of $(L^q(\mathbb{R}^d), L^s(\mathbb{R}^d))$
  Fourier multipliers (`PaperLib.Analysis.Fourier.isEuclideanLpMultiplier_comp_equiv`,
  `PaperLib.Analysis.Fourier.isEuclideanLpMultiplier_comp_equiv_self`,
  `PaperLib.Analysis.Fourier.isEuclideanLpMultiplier_diagDilate`,
  `PaperLib.Analysis.Fourier.isEuclideanLpMultiplier_coordDilate_self`).
* Uniform pointwise boundedness $\|M(\xi_0)\| \le C_M$ for every continuous $L^q(\mathbb{R}^d)$
  Fourier multiplier in arbitrary dimension $d \in \mathbb{N}$
  (`PaperLib.Analysis.Fourier.norm_le_of_isEuclideanLpMultiplier`).
* Normalized 1D Gaussian kernel `PaperLib.Analysis.Fourier.gaussianWeight` and its elementary
  periodization upper bound for nonnegative continuous $T$-periodic functions
  (`PaperLib.Analysis.Fourier.integral_gaussianWeight_mul_periodic_le`).

## Main definitions

* `PaperLib.Analysis.Fourier.prodSuccLinearEquiv`, `PaperLib.Analysis.Fourier.prodSuccEquiv`:
  product-Euclidean identification $(\mathbb{R} \times \mathbb{R}^d) \simeq_L \mathbb{R}^{d+1}$.
* `PaperLib.Analysis.Fourier.diagDilateLinearEquiv`, `PaperLib.Analysis.Fourier.diagDilateEquiv`,
  `PaperLib.Analysis.Fourier.coordDilateEquiv`: diagonal and single-coordinate dilation
  equivalences on $\mathbb{R}^d$.
* `PaperLib.Analysis.Fourier.gaussianWeight`: normalized 1D Gaussian kernel
  $w_\varepsilon(t) = \varepsilon^{1/2} e^{-\pi \varepsilon t^2}$.

## Main results

* `PaperLib.Analysis.Fourier.measurePreserving_prodSuccEquiv`: measure preservation for
  `prodSuccEquiv`.
* `PaperLib.Analysis.Fourier.isEuclideanLpMultiplier_comp_equiv`,
  `PaperLib.Analysis.Fourier.isEuclideanLpMultiplier_comp_equiv_self`,
  `PaperLib.Analysis.Fourier.isEuclideanLpMultiplier_diagDilate`,
  `PaperLib.Analysis.Fourier.isEuclideanLpMultiplier_coordDilate_self`: linear-equivalence and
  coordinate-scaling invariance of `IsEuclideanLpMultiplier`.
* `PaperLib.Analysis.Fourier.norm_le_of_isEuclideanLpMultiplier`: uniform pointwise bound
  $\|M(\xi_0)\| \le C_M$ for continuous $L^q(\mathbb{R}^d)$ Fourier multipliers.
* `PaperLib.Analysis.Fourier.integral_gaussianWeight`,
  `PaperLib.Analysis.Fourier.integral_gaussianWeight_mul_periodic_le`: unit integral and periodic
  Gaussian window upper bound.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics, vol. 249,
  Springer, 2014, doi:10.1007/978-1-4939-1194-3.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics, vol. 250,
  Springer, 2014, doi:10.1007/978-1-4939-1230-8.
* K. de Leeuw, *On $L_p$ multipliers*, Ann. of Math. (2) 81 (1965), no. 2, 364–379,
  doi:10.2307/1970621.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Fourier

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace
  SchwartzMap Topology

/-! ### Product-Euclidean Identification and Linear-Equivalence Invariance -/

section ProductAndEquivInvariance

/-- Linear equivalence `(ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1))`
prepending the scalar coordinate to `Fin d` coordinates. -/
@[expose]
def prodSuccLinearEquiv (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 p.2)
  invFun v := (v 0, WithLp.toLp 2 (Fin.tail v))
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  left_inv p := Prod.ext rfl (by ext i; simp)
  right_inv v := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; rfl

/-- Continuous linear equivalence
`(ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))`. -/
@[expose]
def prodSuccEquiv (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (prodSuccLinearEquiv d).toContinuousLinearEquiv

@[simp]
theorem prodSuccEquiv_apply (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    prodSuccEquiv d p = WithLp.toLp 2 (Fin.cons p.1 p.2) := rfl

@[simp]
theorem prodSuccEquiv_symm_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    (prodSuccEquiv d).symm v = (v 0, WithLp.toLp 2 (Fin.tail v)) := rfl

theorem inner_prodSuccEquiv (d : ℕ) (t s : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (prodSuccEquiv d (t, x)) (prodSuccEquiv d (s, y)) = t * s + inner ℝ x y := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [prodSuccEquiv_apply, Fin.cons_zero, Fin.cons_succ, RCLike.inner_apply, conj_trivial]
  ring

theorem measurePreserving_prodSuccEquiv (d : ℕ) :
    MeasurePreserving (prodSuccEquiv d)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  let e1 : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ (ℝ × (Fin d → ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let e2 : (ℝ × (Fin d → ℝ)) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (0 : Fin (d + 1))).symm
  let e3 : (Fin (d + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)
  have h1 : MeasurePreserving e1 (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have h2 : MeasurePreserving e2 (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ ℝ) (0 : Fin (d + 1))).symm
  have h3 : MeasurePreserving e3 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm
  have hcomp : MeasurePreserving (e3 ∘ e2 ∘ e1) (volume.prod volume) volume :=
    h3.comp (h2.comp h1)
  have heq : (e3 ∘ e2 ∘ e1 :
      ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))) = prodSuccEquiv d := by
    ext ⟨t, x⟩ i
    simp only [Function.comp_apply, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      prodSuccEquiv_apply, e1, e2, e3]
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  rwa [heq] at hcomp

private def adjointLinearEquiv {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := ContinuousLinearMap.adjoint (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _) x
  invFun x := ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _) x
  map_add' x y := map_add _ x y
  map_smul' c x := map_smul _ c x
  left_inv x := by
    have hcomp :
        (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _).comp
          (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _) = ContinuousLinearMap.id ℝ _ := by
      ext y; simp
    calc ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _)
            (ContinuousLinearMap.adjoint (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _) x)
        = (ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _)).comp
            (ContinuousLinearMap.adjoint (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _)) x := rfl
      _ = ContinuousLinearMap.adjoint
            ((A : EuclideanSpace ℝ (Fin d) →L[ℝ] _).comp
              (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _)) x := by
          rw [ContinuousLinearMap.adjoint_comp]
      _ = x := by rw [hcomp, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  right_inv x := by
    have hcomp :
        (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _).comp
          (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _) = ContinuousLinearMap.id ℝ _ := by
      ext y; simp
    calc ContinuousLinearMap.adjoint (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _)
            (ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _) x)
        = (ContinuousLinearMap.adjoint (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _)).comp
            (ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _)) x := rfl
      _ = ContinuousLinearMap.adjoint
            ((A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _).comp
              (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _)) x := by
          rw [ContinuousLinearMap.adjoint_comp]
      _ = x := by rw [hcomp, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

private def adjointEquiv {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (adjointLinearEquiv A).toContinuousLinearEquiv

private lemma det_adjointEquiv {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ((adjointEquiv A).toLinearEquiv.toLinearMap).det =
      (A.toLinearEquiv.toLinearMap).det := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b]
  have hmat :
      LinearMap.toMatrix b b (adjointEquiv A).toLinearEquiv.toLinearMap =
        Matrix.transpose (LinearMap.toMatrix b b A.toLinearEquiv.toLinearMap) := by
    ext i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    change ContinuousLinearMap.adjoint (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _)
        (EuclideanSpace.basisFun (Fin d) ℝ j) i =
      A (EuclideanSpace.basisFun (Fin d) ℝ i) j
    have h1 := ContinuousLinearMap.adjoint_inner_right
      (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _)
      (EuclideanSpace.basisFun (Fin d) ℝ i)
      (EuclideanSpace.basisFun (Fin d) ℝ j)
    have hinner1 (k : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
        inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ k) v = v k := by
      simpa [EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).repr_apply_apply v k).symm
    have hinner2 (k : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
        inner ℝ v (EuclideanSpace.basisFun (Fin d) ℝ k) = v k := by
      rw [real_inner_comm]
      exact hinner1 k v
    rw [hinner1 i, hinner2 j] at h1
    exact h1
  rw [hmat, Matrix.det_transpose]

private lemma det_symm_eq_inv {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (A.symm.toLinearEquiv.toLinearMap).det = ((A.toLinearEquiv.toLinearMap).det)⁻¹ := by
  have hcomp :
      (A.toLinearEquiv.toLinearMap).comp (A.symm.toLinearEquiv.toLinearMap) = LinearMap.id := by
    ext x; simp
  have hmul :
      (A.toLinearEquiv.toLinearMap).det * (A.symm.toLinearEquiv.toLinearMap).det = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma det_equiv_ne_zero {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (A.toLinearEquiv.toLinearMap).det ≠ 0 := by
  have hcomp :
      (A.toLinearEquiv.toLinearMap).comp (A.symm.toLinearEquiv.toLinearMap) = LinearMap.id := by
    ext x; simp
  have hmul :
      (A.toLinearEquiv.toLinearMap).det * (A.symm.toLinearEquiv.toLinearMap).det = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  exact left_ne_zero_of_mul_eq_one hmul

private lemma measurePreserving_equiv {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving A
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (ENNReal.ofReal |(A.toLinearEquiv.toLinearMap).det|⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨A.continuous.measurable, ?_⟩
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (f := A.toLinearEquiv.toLinearMap)
    (det_equiv_ne_zero A)
  simpa [abs_inv] using hmap

/-- General continuous linear equivalence invariance of $(L^q(\mathbb{R}^d), L^s(\mathbb{R}^d))$
Fourier multipliers: for any $A \in \mathrm{GL}_d(\mathbb{R})$, if $M$ is an $(L^q, L^s)$
multiplier with bound $C_M$, then $\zeta \mapsto M(A \zeta)$ is an $(L^q, L^s)$ multiplier with
bound $|\det A|^{1/s - 1/q} C_M$. -/
theorem isEuclideanLpMultiplier_comp_equiv {d : ℕ} {q s C_M : ℝ} (hq : 0 < q) (hs : 0 < s)
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {M : EuclideanSpace ℝ (Fin d) → ℂ}
    (hM : TauCeti.PDE.IsEuclideanLpMultiplier d q s C_M M) :
    TauCeti.PDE.IsEuclideanLpMultiplier d q s
      (|(A.toLinearEquiv.toLinearMap).det| ^ (1 / s - 1 / q) * C_M)
      (fun ζ ↦ M (A ζ)) := by
  rw [TauCeti.PDE.isEuclideanLpMultiplier_iff] at hM ⊢
  set D : ℝ := |(A.toLinearEquiv.toLinearMap).det|
  have hD_pos : 0 < D := abs_pos.mpr (det_equiv_ne_zero A)
  have hC_nn : 0 ≤ D ^ (1 / s - 1 / q) * C_M :=
    mul_nonneg (Real.rpow_nonneg hD_pos.le _) hM.1
  refine ⟨hC_nn, fun φ ↦ ?_⟩
  let B := adjointEquiv A
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B φ
  have hψ_coe : (ψ : EuclideanSpace ℝ (Fin d) → ℂ) = (φ : EuclideanSpace ℝ (Fin d) → ℂ) ∘ B :=
    rfl
  obtain ⟨hψ_int, hψ_mem, hψ_le⟩ := hM.2 ψ
  have hB_det : |(B.toLinearEquiv.toLinearMap).det| = D := by
    simp [B, D, det_adjointEquiv]
  have hB_adj_symm :
      ContinuousLinearMap.adjoint (B.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _) =
        (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _) := by
    have h1 : (B.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _) =
        ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _) := rfl
    rw [h1, ContinuousLinearMap.adjoint_adjoint]
  have hFψ (ξ : EuclideanSpace ℝ (Fin d)) :
      𝓕 ψ ξ = (D⁻¹ : ℝ) • 𝓕 φ (A.symm ξ) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hψ_coe, B.fourier_comp, hB_det,
      hB_adj_symm]
    rfl
  have hMψ_eq (ξ : EuclideanSpace ℝ (Fin d)) :
      M ξ * 𝓕 ψ ξ = ((D⁻¹ : ℝ) : ℂ) * (M (A (A.symm ξ)) * 𝓕 φ (A.symm ξ)) := by
    rw [hFψ ξ, Complex.real_smul, ContinuousLinearEquiv.apply_symm_apply]; ring
  have hcomp_int : Integrable (fun ξ ↦ M (A (A.symm ξ)) * 𝓕 φ (A.symm ξ)) volume := by
    have h1 := hψ_int.const_mul (D : ℂ)
    refine h1.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hMψ_eq ξ]
    simp only [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hD_pos.ne', Complex.ofReal_one,
      one_mul]
  have hmp_Asymm :
      MeasurePreserving A.symm
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (ENNReal.ofReal D • (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    have hmp := measurePreserving_equiv A.symm
    have hdet_inv : |(A.symm.toLinearEquiv.toLinearMap).det|⁻¹ = D := by
      rw [det_symm_eq_inv, abs_inv, inv_inv]
    rwa [hdet_inv] at hmp
  have hmp_Bsymm :
      MeasurePreserving B.symm
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (ENNReal.ofReal D • (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    have hmp := measurePreserving_equiv B.symm
    have hdet_inv : |(B.symm.toLinearEquiv.toLinearMap).det|⁻¹ = D := by
      rw [det_symm_eq_inv, abs_inv, inv_inv, hB_det]
    rwa [hdet_inv] at hmp
  have hmp_B :
      MeasurePreserving B
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (ENNReal.ofReal D⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    simpa [hB_det] using measurePreserving_equiv B
  have hint_MA : Integrable (fun η ↦ M (A η) * 𝓕 φ η) volume := by
    have hsm := (hmp_Asymm.integrable_comp_emb
      A.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding
      (g := fun η ↦ M (A η) * 𝓕 φ η)).mp hcomp_int
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hD_pos).ne' ENNReal.ofReal_ne_top).mp
      hsm
  have hop_eq : TauCeti.PDE.euclideanFourierMultiplierOp (fun ζ ↦ M (A ζ)) φ =
      fun x ↦ TauCeti.PDE.euclideanFourierMultiplierOp M ψ (B.symm x) := by
    ext x
    rw [TauCeti.PDE.euclideanFourierMultiplierOp_apply,
      TauCeti.PDE.euclideanFourierMultiplierOp_apply]
    have h1 : (fun ξ ↦ M ξ * 𝓕 ψ ξ) =
        ((D⁻¹ : ℝ) • fun η ↦ M (A η) * 𝓕 φ η) ∘ A.symm := by
      ext ξ
      simp only [Function.comp_apply, Pi.smul_apply, hFψ ξ, Complex.real_smul,
        ContinuousLinearEquiv.apply_symm_apply]
      ring
    have hAsymm_det : |(A.symm.toLinearEquiv.toLinearMap).det|⁻¹ = D := by
      rw [det_symm_eq_inv, abs_inv, inv_inv]
    have hAsymm_adj :
        ContinuousLinearMap.adjoint (A.symm.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] _) =
          (B : EuclideanSpace ℝ (Fin d) →L[ℝ] _) := by
      rw [A.symm_symm]
      rfl
    rw [h1, A.symm.fourierInv_comp, hAsymm_det, hAsymm_adj]
    simp only [Real.fourierInv_eq, Pi.smul_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    have hpull :
        (∫ w, Real.fourierChar (inner ℝ w x) • (D⁻¹ : ℝ) • (M (A w) * 𝓕 φ w)) =
          (D⁻¹ : ℝ) • ∫ w, Real.fourierChar (inner ℝ w x) • (M (A w) * 𝓕 φ w) := by
      rw [← integral_smul]
      congr 1; ext w; rw [smul_comm]
    rw [hpull, smul_smul, mul_inv_cancel₀ hD_pos.ne', one_smul]
  have hmem_MA :
      MemLp (TauCeti.PDE.euclideanFourierMultiplierOp (fun ζ ↦ M (A ζ)) φ)
        (ENNReal.ofReal s) volume := by
    rw [hop_eq]
    have hsm : MemLp (TauCeti.PDE.euclideanFourierMultiplierOp M ψ) (ENNReal.ofReal s)
        (ENNReal.ofReal D • volume) := hψ_mem.smul_measure ENNReal.ofReal_ne_top
    exact hsm.comp_measurePreserving hmp_Bsymm
  refine ⟨hint_MA, hmem_MA, ?_⟩
  have hD_ne : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.mpr hD_pos).ne'
  have hDi_ne : ENNReal.ofReal D⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hD_pos)).ne'
  have h_eLp_lhs :
      eLpNorm (TauCeti.PDE.euclideanFourierMultiplierOp (fun ζ ↦ M (A ζ)) φ)
        (ENNReal.ofReal s) volume =
        ENNReal.ofReal (D ^ (1 / s)) *
          eLpNorm (TauCeti.PDE.euclideanFourierMultiplierOp M ψ) (ENNReal.ofReal s) volume := by
    rw [hop_eq]
    change eLpNorm (TauCeti.PDE.euclideanFourierMultiplierOp M ψ ∘ ⇑B.symm)
      (ENNReal.ofReal s) volume = _
    rw [eLpNorm_comp_measurePreserving
      (hψ_mem.aestronglyMeasurable.mono_ac (Measure.AbsolutelyContinuous.rfl.smul_left _))
      hmp_Bsymm,
      eLpNorm_smul_measure_of_ne_zero hD_ne, smul_eq_mul,
      ENNReal.ofReal_rpow_of_pos hD_pos, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hs.le]
  have h_eLp_psi :
      eLpNorm (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume =
        ENNReal.ofReal (D⁻¹ ^ (1 / q)) *
          eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := by
    rw [hψ_coe, eLpNorm_comp_measurePreserving
      ((φ.memLp (ENNReal.ofReal q) volume).aestronglyMeasurable.mono_ac
        (Measure.AbsolutelyContinuous.rfl.smul_left _))
      hmp_B,
      eLpNorm_smul_measure_of_ne_zero hDi_ne, smul_eq_mul,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hD_pos), ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hq.le]
  have hlp_lhs :
      lpNorm (TauCeti.PDE.euclideanFourierMultiplierOp (fun ζ ↦ M (A ζ)) φ)
        (ENNReal.ofReal s) volume =
        D ^ (1 / s) *
          lpNorm (TauCeti.PDE.euclideanFourierMultiplierOp M ψ) (ENNReal.ofReal s) volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, h_eLp_lhs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hD_pos.le _)]
  have hlp_psi :
      lpNorm (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume =
        D⁻¹ ^ (1 / q) *
          lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, h_eLp_psi, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (inv_nonneg.mpr hD_pos.le) _)]
  rw [hlp_lhs]
  calc D ^ (1 / s) *
        lpNorm (TauCeti.PDE.euclideanFourierMultiplierOp M ψ) (ENNReal.ofReal s) volume
      ≤ D ^ (1 / s) *
          (C_M * lpNorm (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume) :=
        mul_le_mul_of_nonneg_left hψ_le (Real.rpow_nonneg hD_pos.le _)
    _ = (D ^ (1 / s) * D⁻¹ ^ (1 / q)) * C_M *
          lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := by
        rw [hlp_psi]; ring
    _ = (D ^ (1 / s - 1 / q) * C_M) *
          lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := by
        rw [Real.inv_rpow hD_pos.le, ← Real.rpow_neg hD_pos.le,
          ← Real.rpow_add hD_pos, sub_eq_add_neg]

/-- Continuous linear equivalence invariance of $L^q(\mathbb{R}^d)$ Fourier multipliers ($q = s$)
with exact operator norm preservation. -/
theorem isEuclideanLpMultiplier_comp_equiv_self {d : ℕ} {q C_M : ℝ} (hq : 0 < q)
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {M : EuclideanSpace ℝ (Fin d) → ℂ}
    (hM : TauCeti.PDE.IsEuclideanLpMultiplier d q q C_M M) :
    TauCeti.PDE.IsEuclideanLpMultiplier d q q C_M (fun ζ ↦ M (A ζ)) := by
  simpa [sub_self, Real.rpow_zero, one_mul] using
    isEuclideanLpMultiplier_comp_equiv hq hq A hM

/-- Diagonal coordinate-scaling linear equivalence $v \mapsto (c_i v_i)_i$ on $\mathbb{R}^d$
for nonzero coordinate factors `c : Fin d → ℝ`. -/
@[expose]
def diagDilateLinearEquiv {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, c i ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 fun i ↦ c i * v i
  invFun v := WithLp.toLp 2 fun i ↦ (c i)⁻¹ * v i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' r v := by ext i; simp; ring
  left_inv v := by ext i; simp [inv_mul_cancel_left₀ (hc i)]
  right_inv v := by ext i; simp [mul_inv_cancel_left₀ (hc i)]

/-- Diagonal coordinate-scaling continuous linear equivalence $v \mapsto (c_i v_i)_i$ on
$\mathbb{R}^d$. -/
@[expose]
def diagDilateEquiv {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, c i ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (diagDilateLinearEquiv c hc).toContinuousLinearEquiv

@[simp]
theorem diagDilateEquiv_apply {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, c i ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    diagDilateEquiv c hc v i = c i * v i := rfl

@[simp]
theorem diagDilateEquiv_symm_apply {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, c i ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (diagDilateEquiv c hc).symm v i = (c i)⁻¹ * v i := rfl

theorem det_diagDilateEquiv {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, c i ≠ 0) :
    ((diagDilateEquiv c hc).toLinearEquiv.toLinearMap).det = ∏ i : Fin d, c i := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat :
      LinearMap.toMatrix b b (diagDilateEquiv c hc).toLinearEquiv.toLinearMap =
        Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    change diagDilateEquiv c hc (EuclideanSpace.basisFun (Fin d) ℝ j) i = if i = j then c i else 0
    rw [diagDilateEquiv_apply]
    by_cases hij : i = j
    · subst hij; simp [EuclideanSpace.basisFun_apply]
    · simp [EuclideanSpace.basisFun_apply, hij]
  rw [hmat, Matrix.det_diagonal]

/-- Diagonal coordinate-scaling invariance for $(L^q(\mathbb{R}^d), L^s(\mathbb{R}^d))$ Fourier
multipliers. -/
theorem isEuclideanLpMultiplier_diagDilate {d : ℕ} {q s C_M : ℝ} (hq : 0 < q) (hs : 0 < s)
    (c : Fin d → ℝ) (hc : ∀ i, c i ≠ 0) {M : EuclideanSpace ℝ (Fin d) → ℂ}
    (hM : TauCeti.PDE.IsEuclideanLpMultiplier d q s C_M M) :
    TauCeti.PDE.IsEuclideanLpMultiplier d q s
      (|∏ i : Fin d, c i| ^ (1 / s - 1 / q) * C_M)
      (fun ζ ↦ M (diagDilateEquiv c hc ζ)) := by
  simpa [det_diagDilateEquiv] using
    isEuclideanLpMultiplier_comp_equiv hq hs (diagDilateEquiv c hc) hM

/-- Single-coordinate dilation continuous linear equivalence scaling coordinate `i` by `c ≠ 0`
on $\mathbb{R}^d$. -/
@[expose]
def coordDilateEquiv {d : ℕ} (i : Fin d) {c : ℝ} (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  diagDilateEquiv (Function.update 1 i c) fun j ↦ by
    by_cases h : j = i
    · subst h; simp [hc]
    · simp [h]

@[simp]
theorem coordDilateEquiv_apply {d : ℕ} (i : Fin d) {c : ℝ} (hc : c ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordDilateEquiv i hc v j = (if j = i then c else 1) * v j := by
  simp only [coordDilateEquiv, diagDilateEquiv_apply]
  by_cases h : j = i <;> simp [h]

@[simp]
theorem coordDilateEquiv_symm_apply {d : ℕ} (i : Fin d) {c : ℝ} (hc : c ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (coordDilateEquiv i hc).symm v j = (if j = i then c⁻¹ else 1) * v j := by
  simp only [coordDilateEquiv, diagDilateEquiv_symm_apply]
  by_cases h : j = i <;> simp [h]

/-- Single-coordinate dilation invariance of $L^q(\mathbb{R}^d)$ Fourier multipliers with exact
bound preservation. -/
theorem isEuclideanLpMultiplier_coordDilate_self {d : ℕ} (i : Fin d) {c q C_M : ℝ}
    (hc : c ≠ 0) (hq : 0 < q) {M : EuclideanSpace ℝ (Fin d) → ℂ}
    (hM : TauCeti.PDE.IsEuclideanLpMultiplier d q q C_M M) :
    TauCeti.PDE.IsEuclideanLpMultiplier d q q C_M
      (fun ζ ↦ M (coordDilateEquiv i hc ζ)) :=
  isEuclideanLpMultiplier_comp_equiv_self hq (coordDilateEquiv i hc) hM

end ProductAndEquivInvariance

/-! ### Pointwise Boundedness of Continuous Euclidean $L^q$ Multipliers -/

section ContinuousMultiplierBoundedness

/-- Every continuous $L^q(\mathbb{R}^d)$ Fourier multiplier with bound $C_M$ is uniformly
pointwise bounded by $C_M$: $\|M(\xi_0)\| \le C_M$ for all $\xi_0 \in \mathbb{R}^d$. -/
theorem norm_le_of_isEuclideanLpMultiplier {d : ℕ} {q C_M : ℝ} (hq : 0 < q)
    {M : EuclideanSpace ℝ (Fin d) → ℂ} (hM_cont : Continuous M)
    (hM : TauCeti.PDE.IsEuclideanLpMultiplier d q q C_M M) (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    ‖M ξ₀‖ ≤ C_M := by
  rw [TauCeti.PDE.isEuclideanLpMultiplier_iff] at hM
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_cd : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (b ξ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hb_cs : HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (b ξ : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hb_cs.toSchwartzMap hb_cd
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ χ
  have hFψ : 𝓕 ψ = χ := FourierTransform.fourier_fourierInv_eq χ
  have hψ_mem : MemLp (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume :=
    ψ.memLp (ENNReal.ofReal q) volume
  have hψ_eLp_pos :
      0 < eLpNorm (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hae : (ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq).ne').mp h0
    have hψ0 : (ψ : EuclideanSpace ℝ (Fin d) → ℂ) = 0 :=
      Measure.eq_of_ae_eq hae ψ.continuous continuous_const
    have hψ_eq : ψ = 0 := by ext x; exact congrFun hψ0 x
    have hχ0 : χ 0 = 0 := by
      have hF0 : 𝓕 ψ = 0 := by
        rw [hψ_eq]
        exact map_zero (SchwartzMap.fourierTransformCLM ℂ)
      rw [← hFψ, hF0]
      rfl
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simp [χ, hb0] at hχ0
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n y ↦
    ∫ η, Real.fourierChar (inner ℝ η y) • (M (ξ₀ + ((n : ℝ) + 1)⁻¹ • η) * χ η)
  obtain ⟨K, hK⟩ := (isCompact_closedBall ξ₀ 1).bddAbove_image hM_cont.norm.continuousOn
  have hF_bound (n : ℕ) :
      eLpNorm (F n) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C_M *
          eLpNorm (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := by
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := ψ.cutoffExponential ε ((2 * Real.pi) • ξ₀) (1 : ℂ)
    have hφ_apply (x : EuclideanSpace ℝ (Fin d)) :
        φ x = Complex.exp (inner ℝ x ((2 * Real.pi) • ξ₀) * Complex.I) * ψ (ε • x) := by
      simp [φ, SchwartzMap.cutoffExponential_apply ψ hε_pos.ne']
    have hFφ (ζ : EuclideanSpace ℝ (Fin d)) :
        𝓕 φ ζ = |ε ^ d|⁻¹ • χ (ε⁻¹ • (ζ - ξ₀)) := by
      have hf := SchwartzMap.fourier_cutoffExponential ψ hε_pos.ne' ((2 * Real.pi) • ξ₀) (1 : ℂ) ζ
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
      have hsc : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ₀) = ξ₀ :=
        inv_smul_smul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ξ₀
      rw [hfin, hsc, hFψ] at hf
      simpa [φ, Complex.real_smul, abs_pow] using hf
    have hTφ_eq (x : EuclideanSpace ℝ (Fin d)) :
        TauCeti.PDE.euclideanFourierMultiplierOp M φ x =
          Real.fourierChar (inner ℝ ξ₀ x) • F n (ε • x) := by
      rw [TauCeti.PDE.euclideanFourierMultiplierOp_apply, Real.fourierInv_eq]
      have h1 : ∀ ζ, Real.fourierChar (inner ℝ ζ x) • (M ζ * 𝓕 φ ζ) =
          (ε ^ d)⁻¹ • (Real.fourierChar (inner ℝ ζ x) • (M ζ * χ (ε⁻¹ • (ζ - ξ₀)))) := by
        intro ζ
        rw [hFφ ζ, abs_of_pos (pow_pos hε_pos d), Complex.real_smul, Complex.real_smul]
        simp only [Circle.smul_def, smul_eq_mul]; ring
      simp_rw [h1, integral_smul]
      rw [← integral_add_left_eq_self _ ξ₀]
      simp_rw [add_sub_cancel_left]
      have hcov := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (fun w ↦ Real.fourierChar (inner ℝ (ξ₀ + w) x) • (M (ξ₀ + w) * χ (ε⁻¹ • w))) ε
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
      rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos hε_pos d))] at hcov
      simp_rw [inv_smul_smul₀ hε_pos.ne'] at hcov
      rw [← hcov]
      have h3 : ∀ η, Real.fourierChar (inner ℝ (ξ₀ + ε • η) x) • (M (ξ₀ + ε • η) * χ η) =
          (Real.fourierChar (inner ℝ ξ₀ x) : ℂ) *
            (Real.fourierChar (inner ℝ η (ε • x)) • (M (ξ₀ + ε • η) * χ η)) := by
        intro η
        rw [inner_add_left, AddChar.map_add_eq_mul, mul_smul, real_inner_smul_left,
          real_inner_smul_right]
        rfl
      simp_rw [h3, integral_const_mul]
      rfl
    obtain ⟨_, hTφ_mem, hTφ_le⟩ := hM.2 φ
    have hnorm_Tφ (x : EuclideanSpace ℝ (Fin d)) :
        ‖TauCeti.PDE.euclideanFourierMultiplierOp M φ x‖ = ‖F n (ε • x)‖ := by
      rw [hTφ_eq x, Circle.norm_smul]
    have hnorm_φ (x : EuclideanSpace ℝ (Fin d)) : ‖φ x‖ = ‖ψ (ε • x)‖ := by
      rw [hφ_apply x, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hF_meas : AEStronglyMeasurable (F n) volume := by
      have h_eq : F n =
          fun y ↦ Real.fourierChar (-inner ℝ ξ₀ (ε⁻¹ • y)) •
            TauCeti.PDE.euclideanFourierMultiplierOp M φ (ε⁻¹ • y) := by
        ext y
        rw [hTφ_eq (ε⁻¹ • y), smul_inv_smul₀ hε_pos.ne', smul_smul, ← AddChar.map_add_eq_mul,
          neg_add_cancel, AddChar.map_zero_eq_one, one_smul]
      rw [h_eq]
      have hsm := hTφ_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hε_pos.ne')))
      have hchar : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          Real.fourierChar (-inner ℝ ξ₀ (ε⁻¹ • y))) :=
        Real.continuous_fourierChar.comp
          ((continuous_const.inner (continuous_const_smul ε⁻¹)).neg)
      exact hchar.aestronglyMeasurable.smul hsm
    have h_eLp_Tφ :
        eLpNorm (TauCeti.PDE.euclideanFourierMultiplierOp M φ) (ENNReal.ofReal q) volume =
          eLpNorm (fun x ↦ F n (ε • x)) (ENNReal.ofReal q) volume :=
      eLpNorm_congr_norm_ae hTφ_mem.aestronglyMeasurable
        (hF_meas.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_smul volume hε_pos.ne'))
        (Eventually.of_forall hnorm_Tφ)
    have h_eLp_φ : eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume =
        eLpNorm (fun x ↦ ψ (ε • x)) (ENNReal.ofReal q) volume :=
      eLpNorm_congr_norm_ae φ.continuous.aestronglyMeasurable
        (ψ.continuous.comp (continuous_const_smul ε)).aestronglyMeasurable
        (Eventually.of_forall hnorm_φ)
    have hscale (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : AEStronglyMeasurable f volume) :
        eLpNorm (fun x ↦ f (ε • x)) (ENNReal.ofReal q) volume =
          ENNReal.ofReal (ε ^ (-(d : ℝ) / q)) * eLpNorm f (ENNReal.ofReal q) volume := by
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
      have hmp : MeasurePreserving (ε • ·) (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (ENNReal.ofReal (ε ^ d)⁻¹ • volume) := by
        refine ⟨measurable_const_smul ε, ?_⟩
        rw [Measure.map_addHaar_smul volume hε_pos.ne', hfin,
          abs_of_pos (inv_pos.mpr (pow_pos hε_pos d))]
      change eLpNorm (f ∘ (ε • ·)) (ENNReal.ofReal q) volume = _
      rw [eLpNorm_comp_measurePreserving
        (hf.mono_ac (Measure.AbsolutelyContinuous.rfl.smul_left _)) hmp,
        eLpNorm_smul_measure_of_ne_zero
          (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hε_pos d))).ne',
        smul_eq_mul, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hε_pos d)),
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hq.le]
      congr 2
      rw [← Real.rpow_natCast ε d, ← Real.rpow_neg hε_pos.le, ← Real.rpow_mul hε_pos.le]
      congr 1; ring
    have heLp_le :
        eLpNorm (TauCeti.PDE.euclideanFourierMultiplierOp M φ) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal C_M *
            eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := by
      rw [← ENNReal.ofReal_toReal hTφ_mem.eLpNorm_ne_top,
        ← ENNReal.ofReal_toReal (φ.memLp (ENNReal.ofReal q) volume).eLpNorm_ne_top,
        ← ENNReal.ofReal_mul hM.1]
      exact ENNReal.ofReal_le_ofReal hTφ_le
    rw [h_eLp_Tφ, h_eLp_φ, hscale (F n) hF_meas, hscale ψ hψ_mem.aestronglyMeasurable] at heLp_le
    rw [mul_left_comm] at heLp_le
    have hsc_pos : ENNReal.ofReal (ε ^ (-(d : ℝ) / q)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε_pos _)).ne'
    exact (ENNReal.mul_le_mul_iff_right hsc_pos ENNReal.ofReal_ne_top).mp heLp_le
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hle := hF_bound n
    exact aestronglyMeasurable_of_eLpNorm_ne_top
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ_mem.eLpNorm_lt_top)).ne
  have hF_tendsto (y : EuclideanSpace ℝ (Fin d)) :
      Tendsto (fun n ↦ F n y) atTop (𝓝 (M ξ₀ * ψ y)) := by
    have hlim : M ξ₀ * ψ y = ∫ η, Real.fourierChar (inner ℝ η y) • (M ξ₀ * χ η) := by
      have hψy : ψ y = ∫ η, Real.fourierChar (inner ℝ η y) • χ η := by
        change (𝓕⁻ χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) y = _
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      rw [hψy, ← integral_const_mul]
      congr 1; ext η; simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hlim]
    refine tendsto_integral_of_dominated_convergence (fun η ↦ max K 0 * ‖χ η‖) ?_ ?_ ?_ ?_
    · intro n
      have hchar : Continuous (fun η : EuclideanSpace ℝ (Fin d) ↦
          Real.fourierChar (inner ℝ η y)) :=
        Real.continuous_fourierChar.comp (Continuous.inner continuous_id continuous_const)
      have hM_arg : Continuous (fun η : EuclideanSpace ℝ (Fin d) ↦
          M (ξ₀ + ((n : ℝ) + 1)⁻¹ • η)) :=
        hM_cont.comp (continuous_const.add (continuous_const_smul (((n : ℝ) + 1)⁻¹ : ℝ)))
      exact (hchar.smul (hM_arg.mul χ.continuous)).aestronglyMeasurable
    · exact χ.integrable.norm.const_mul _
    · intro n
      refine Eventually.of_forall fun η ↦ ?_
      rw [Circle.norm_smul, norm_mul]
      by_cases hη : ‖η‖ ≤ 1
      · have hmem : ξ₀ + ((n : ℝ) + 1)⁻¹ • η ∈ Metric.closedBall ξ₀ 1 := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
          exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith))
            (norm_nonneg η)).trans (by linarith)
        have hMle : ‖M (ξ₀ + ((n : ℝ) + 1)⁻¹ • η)‖ ≤ max K 0 :=
          (hK ⟨_, hmem, rfl⟩).trans (le_max_left K 0)
        exact mul_le_mul_of_nonneg_right hMle (norm_nonneg _)
      · have hχ0 : χ η = 0 := by
          have hb0 : b η = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; linarith)
          simp [χ, hb0]
        simp [hχ0]
    · refine Eventually.of_forall fun η ↦ ?_
      have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have harg : Tendsto (fun n : ℕ ↦ ξ₀ + ((n : ℝ) + 1)⁻¹ • η) atTop (𝓝 ξ₀) := by
        simpa using tendsto_const_nhds.add (hinv0.smul_const η)
      exact tendsto_const_nhds.smul ((hM_cont.tendsto ξ₀ |>.comp harg).mul tendsto_const_nhds)
  have hfatou : eLpNorm (fun y ↦ M ξ₀ * ψ y) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal C_M * eLpNorm (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hF_bound) hF_meas
      (hψ_mem.const_mul (M ξ₀)).aestronglyMeasurable (Eventually.of_forall hF_tendsto)
  have hsmul : eLpNorm (fun y ↦ M ξ₀ * ψ y) (ENNReal.ofReal q) volume =
      ‖M ξ₀‖ₑ * eLpNorm (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := by
    change eLpNorm (M ξ₀ • (ψ : EuclideanSpace ℝ (Fin d) → ℂ)) (ENNReal.ofReal q) volume = _
    exact eLpNorm_const_smul (M ξ₀) (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume
  rw [hsmul] at hfatou
  have hen : ‖M ξ₀‖ₑ ≤ ENNReal.ofReal C_M :=
    (ENNReal.mul_le_mul_iff_left hψ_eLp_pos.ne' hψ_mem.eLpNorm_ne_top).mp hfatou
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM.1] at hen

end ContinuousMultiplierBoundedness

/-! ### 1D Gaussian Periodization Upper Bound -/

section GaussianPeriodization

/-- Normalized 1D Gaussian kernel $w_\varepsilon(t) = \varepsilon^{1/2} e^{-\pi \varepsilon t^2}$
of total integral $1$. -/
@[expose]
def gaussianWeight (ε t : ℝ) : ℝ :=
  ε ^ (1 / 2 : ℝ) * Real.exp (-Real.pi * ε * t ^ 2)

theorem gaussianWeight_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ gaussianWeight ε t := by
  rw [gaussianWeight]; positivity

theorem integrable_gaussianWeight {ε : ℝ} (hε : 0 < ε) :
    Integrable (gaussianWeight ε) volume := by
  have h : gaussianWeight ε = fun t ↦ ε ^ (1 / 2 : ℝ) * Real.exp (-(Real.pi * ε) * t ^ 2) := by
    ext t; simp [gaussianWeight, mul_assoc]
  rw [h]
  exact (integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hε)).const_mul _

theorem integral_gaussianWeight {ε : ℝ} (hε : 0 < ε) :
    ∫ t : ℝ, gaussianWeight ε t = 1 := by
  have h : (fun t ↦ gaussianWeight ε t) =
      fun t ↦ ε ^ (1 / 2 : ℝ) * Real.exp (-(Real.pi * ε) * t ^ 2) := by
    ext t; simp [gaussianWeight, mul_assoc]
  rw [h, integral_const_mul, integral_gaussian (Real.pi * ε),
    div_mul_cancel_left₀ Real.pi_ne_zero, Real.sqrt_inv, Real.sqrt_eq_rpow]
  exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hε _).ne'

private lemma summable_gaussianWeight_lattice {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    Summable (fun n : ℤ ↦ gaussianWeight ε ((n : ℝ) * T)) := by
  have hpeT : 0 < Real.pi * ε * T ^ 2 := by positivity
  let r : ℝ := Real.exp (-Real.pi * ε * T ^ 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun k : ℕ ↦ ε ^ (1 / 2 : ℝ) * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_nonneg_of_le (fun k ↦ gaussianWeight_nonneg hε _) (fun k ↦ ?_) hnat
    dsimp only [r]
    rw [gaussianWeight]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε.le _)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0]
    have hsq : -Real.pi * ε * (((k : ℤ) : ℝ) * T) ^ 2 =
        -((k : ℝ) ^ 2 * (Real.pi * ε * T ^ 2)) := by
      push_cast; ring
    have hrhs : (k : ℝ) * (-Real.pi * ε * T ^ 2) = -((k : ℝ) * (Real.pi * ε * T ^ 2)) := by ring
    rw [hsq, hrhs]
    nlinarith
  · refine Summable.of_nonneg_of_le (fun k ↦ gaussianWeight_nonneg hε _) (fun k ↦ ?_) hnat
    dsimp only [r]
    rw [gaussianWeight]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε.le _)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0]
    have hsq : -Real.pi * ε * (((-(k : ℤ) : ℤ) : ℝ) * T) ^ 2 =
        -((k : ℝ) ^ 2 * (Real.pi * ε * T ^ 2)) := by
      push_cast; ring
    have hrhs : (k : ℝ) * (-Real.pi * ε * T ^ 2) = -((k : ℝ) * (Real.pi * ε * T ^ 2)) := by ring
    rw [hsq, hrhs]
    nlinarith

/-- Elementary 1D Gaussian periodization upper bound: for any nonnegative continuous $T$-periodic
function $f : \mathbb{R} \to \mathbb{R}$ and any $\varepsilon > 0$,
$\int_{\mathbb{R}} w_\varepsilon(t) f(t)\,dt \le (1/T + 2\varepsilon^{1/2}) \int_0^T f(s)\,ds$. -/
theorem integral_gaussianWeight_mul_periodic_le {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f T)
    (hf_nn : ∀ t, 0 ≤ f t) :
    ∫ t : ℝ, gaussianWeight ε t * f t ≤
      (1 / T + 2 * ε ^ (1 / 2 : ℝ)) * ∫ s in (0 : ℝ)..T, f s := by
  have hsum := summable_gaussianWeight_lattice hT hε
  let wU : ℤ → ℝ := fun n ↦ if 0 ≤ n then gaussianWeight ε ((n : ℝ) * T)
    else gaussianWeight ε (((n + 1 : ℤ) : ℝ) * T)
  let wL : ℤ → ℝ := fun n ↦ if 0 ≤ n then gaussianWeight ε (((n + 1 : ℤ) : ℝ) * T)
    else gaussianWeight ε ((n : ℝ) * T)
  have hsum_shift : Summable (fun n : ℤ ↦ gaussianWeight ε (((n + 1 : ℤ) : ℝ) * T)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hsum
  have hwU_sum : Summable wU := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by dsimp only [wU]; split_ifs <;> exact gaussianWeight_nonneg hε _)
      (fun n ↦ ?_) (hsum.add hsum_shift)
    dsimp only [wU]; split_ifs
    · exact le_add_of_nonneg_right (gaussianWeight_nonneg hε _)
    · exact le_add_of_nonneg_left (gaussianWeight_nonneg hε _)
  have hwL_sum : Summable wL := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by dsimp only [wL]; split_ifs <;> exact gaussianWeight_nonneg hε _)
      (fun n ↦ ?_) (hsum.add hsum_shift)
    dsimp only [wL]; split_ifs
    · exact le_add_of_nonneg_left (gaussianWeight_nonneg hε _)
    · exact le_add_of_nonneg_right (gaussianWeight_nonneg hε _)
  let S : ℝ := ∑' n : ℤ, gaussianWeight ε ((n : ℝ) * T)
  have hwU_val : ∑' n : ℤ, wU n = S + ε ^ (1 / 2 : ℝ) := by
    have h1 : Summable (fun n : ℤ ↦ if 0 ≤ n then gaussianWeight ε ((n : ℝ) * T) else 0) :=
      hsum.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact gaussianWeight_nonneg hε _; rfl])
        (fun n ↦ by split_ifs <;> [rfl; exact gaussianWeight_nonneg hε _])
    have h2 : Summable (fun n : ℤ ↦
        if 0 ≤ n then 0 else gaussianWeight ε (((n + 1 : ℤ) : ℝ) * T)) :=
      hsum_shift.of_nonneg_of_le
        (fun n ↦ by split_ifs <;> [rfl; exact gaussianWeight_nonneg hε _])
        (fun n ↦ by split_ifs <;> [exact gaussianWeight_nonneg hε _; rfl])
    have hwU_eq : (∑' n : ℤ, wU n) =
        (∑' n : ℤ, if 0 ≤ n then gaussianWeight ε ((n : ℝ) * T) else 0) +
        (∑' n : ℤ, if 0 ≤ n then 0 else gaussianWeight ε (((n + 1 : ℤ) : ℝ) * T)) := by
      rw [← h1.tsum_add h2]; congr 1; ext n; dsimp only [wU]; split_ifs <;> simp
    have hshift : (∑' n : ℤ, if 0 ≤ n then 0 else gaussianWeight ε (((n + 1 : ℤ) : ℝ) * T)) =
        (∑' m : ℤ, if m ≤ 0 then gaussianWeight ε ((m : ℝ) * T) else 0) := by
      symm
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      congr 1; ext n
      dsimp only [Equiv.addRight]
      by_cases hn : 0 ≤ n
      · have hnot : ¬ (n + 1 ≤ 0) := by omega
        simp [hn, hnot]
      · have hle : n + 1 ≤ 0 := by omega
        simp [hn, hle]
    have hle0 : Summable (fun m : ℤ ↦ if m ≤ 0 then gaussianWeight ε ((m : ℝ) * T) else 0) :=
      hsum.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact gaussianWeight_nonneg hε _; rfl])
        (fun m ↦ by split_ifs <;> [rfl; exact gaussianWeight_nonneg hε _])
    rw [hwU_eq, hshift, ← h1.tsum_add hle0]
    have hpt : (fun n : ℤ ↦ (if 0 ≤ n then gaussianWeight ε ((n : ℝ) * T) else 0) +
          (if n ≤ 0 then gaussianWeight ε ((n : ℝ) * T) else 0)) =
        fun n : ℤ ↦ gaussianWeight ε ((n : ℝ) * T) + if n = 0 then ε ^ (1 / 2 : ℝ) else 0 := by
      ext n
      by_cases h0 : n = 0
      · subst h0; simp [gaussianWeight]
      · rcases lt_or_gt_of_ne h0 with hlt | hgt
        · simp [not_le.mpr hlt, hlt.le, h0]
        · simp [hgt.le, not_le.mpr hgt, h0]
    rw [hpt, hsum.tsum_add (hasSum_ite_eq (0 : ℤ) (ε ^ (1 / 2 : ℝ))).summable, tsum_ite_eq]
  have hwL_val : ∑' n : ℤ, wL n = S - ε ^ (1 / 2 : ℝ) := by
    have h1 : Summable (fun n : ℤ ↦
        if 0 ≤ n then gaussianWeight ε (((n + 1 : ℤ) : ℝ) * T) else 0) :=
      hsum_shift.of_nonneg_of_le
        (fun n ↦ by split_ifs <;> [exact gaussianWeight_nonneg hε _; rfl])
        (fun n ↦ by split_ifs <;> [rfl; exact gaussianWeight_nonneg hε _])
    have h2 : Summable (fun n : ℤ ↦ if 0 ≤ n then 0 else gaussianWeight ε ((n : ℝ) * T)) :=
      hsum.of_nonneg_of_le (fun n ↦ by split_ifs <;> [rfl; exact gaussianWeight_nonneg hε _])
        (fun n ↦ by split_ifs <;> [exact gaussianWeight_nonneg hε _; rfl])
    have hwL_eq : (∑' n : ℤ, wL n) =
        (∑' n : ℤ, if 0 ≤ n then gaussianWeight ε (((n + 1 : ℤ) : ℝ) * T) else 0) +
        (∑' n : ℤ, if 0 ≤ n then 0 else gaussianWeight ε ((n : ℝ) * T)) := by
      rw [← h1.tsum_add h2]; congr 1; ext n; dsimp only [wL]; split_ifs <;> simp
    have hshift : (∑' n : ℤ, if 0 ≤ n then gaussianWeight ε (((n + 1 : ℤ) : ℝ) * T) else 0) =
        (∑' m : ℤ, if 0 < m then gaussianWeight ε ((m : ℝ) * T) else 0) := by
      symm
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      congr 1; ext n
      dsimp only [Equiv.addRight]
      by_cases hn : 0 ≤ n
      · have hpos : 0 < n + 1 := by omega
        simp [hn, hpos]
      · have hnot : ¬ (0 < n + 1) := by omega
        simp [hn, hnot]
    have hpos : Summable (fun m : ℤ ↦ if 0 < m then gaussianWeight ε ((m : ℝ) * T) else 0) :=
      hsum.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact gaussianWeight_nonneg hε _; rfl])
        (fun m ↦ by split_ifs <;> [rfl; exact gaussianWeight_nonneg hε _])
    rw [hwL_eq, hshift, ← hpos.tsum_add h2]
    have hpt : (fun n : ℤ ↦ (if 0 < n then gaussianWeight ε ((n : ℝ) * T) else 0) +
          (if 0 ≤ n then 0 else gaussianWeight ε ((n : ℝ) * T))) =
        fun n : ℤ ↦ gaussianWeight ε ((n : ℝ) * T) - if n = 0 then ε ^ (1 / 2 : ℝ) else 0 := by
      ext n
      by_cases h0 : n = 0
      · subst h0; simp [gaussianWeight]
      · rcases lt_or_gt_of_ne h0 with hlt | hgt
        · simp [not_lt.mpr hlt.le, not_le.mpr hlt, h0]
        · simp [hgt, hgt.le, h0]
    rw [hpt, hsum.tsum_sub (hasSum_ite_eq (0 : ℤ) (ε ^ (1 / 2 : ℝ))).summable, tsum_ite_eq]
  have hmono_pt (n : ℤ) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) :
      wL n ≤ gaussianWeight ε ((n : ℝ) * T + s) ∧
        gaussianWeight ε ((n : ℝ) * T + s) ≤ wU n := by
    dsimp only [wL, wU]
    have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
    have hsq_le (a b : ℝ) (hab : a ^ 2 ≤ b ^ 2) :
        gaussianWeight ε b ≤ gaussianWeight ε a := by
      rw [gaussianWeight, gaussianWeight]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hε.le _)
      nlinarith
    by_cases hn : 0 ≤ n
    · simp only [hn, ite_true]
      have hn' : (0 : ℝ) ≤ (n : ℝ) * T := mul_nonneg (by exact_mod_cast hn) hT.le
      have h1 : ((n : ℝ) * T + s) ^ 2 ≤ (((n + 1 : ℤ) : ℝ) * T) ^ 2 := by
        push_cast; nlinarith
      have h2 : ((n : ℝ) * T) ^ 2 ≤ ((n : ℝ) * T + s) ^ 2 := by nlinarith
      exact ⟨hsq_le _ _ h1, hsq_le _ _ h2⟩
    · simp only [hn, ite_false]
      have hn1 : (n + 1 : ℤ) ≤ 0 := by omega
      have hn1' : ((n : ℝ) + 1) * T ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn1) hT.le
      have hsum_le : (n : ℝ) * T + s ≤ 0 := by nlinarith
      have h1 : ((n : ℝ) * T + s) ^ 2 ≤ ((n : ℝ) * T) ^ 2 := by nlinarith
      have h2 : (((n + 1 : ℤ) : ℝ) * T) ^ 2 ≤ ((n : ℝ) * T + s) ^ 2 := by
        push_cast; nlinarith
      exact ⟨hsq_le _ _ h1, hsq_le _ _ h2⟩
  let I : ℤ → Set ℝ := fun n ↦ Set.Ico ((n : ℝ) * T) (((n + 1 : ℤ) : ℝ) * T)
  have hI_meas (n : ℤ) : MeasurableSet (I n) := measurableSet_Ico
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h1 : (m + 1 : ℤ) ≤ n := by omega
      have h2 : (((m + 1 : ℤ) : ℝ) * T) ≤ (n : ℝ) * T :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr h1) hT.le
      linarith [hxm.2, hxn.1]
    · have h1 : (n + 1 : ℤ) ≤ m := by omega
      have h2 : (((n + 1 : ℤ) : ℝ) * T) ≤ (m : ℝ) * T :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr h1) hT.le
      linarith [hxn.2, hxm.1]
  have hI_univ : (⋃ n : ℤ, I n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, I, Set.mem_Ico]
    refine ⟨⌊x / T⌋, ?_, ?_⟩
    · exact (le_div_iff₀ hT).mp (Int.floor_le (x / T))
    · push_cast; exact (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))
  have hdecomp (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
      (hg_nn : ∀ t, 0 ≤ g t) :
      (∑' n : ℤ, wL n) * (∫ s in (0 : ℝ)..T, g s) ≤ ∫ t : ℝ, gaussianWeight ε t * g t ∧
        ∫ t : ℝ, gaussianWeight ε t * g t ≤ (∑' n : ℤ, wU n) * (∫ s in (0 : ℝ)..T, g s) := by
    obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := T) |>.bddAbove_image hg_cont.continuousOn
    have hg_bdd (t : ℝ) : g t ≤ M := by
      have hmem : t - (⌊t / T⌋ : ℤ) * T ∈ Set.Icc 0 T := by
        refine ⟨?_, ?_⟩
        · have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
        · have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith
      have hper_eq : g (t - (⌊t / T⌋ : ℤ) * T) = g t := by
        simpa [zsmul_eq_mul] using hg_per.sub_int_mul_eq (x := t) ⌊t / T⌋
      rw [← hper_eq]
      exact hM ⟨_, hmem, rfl⟩
    have hint : Integrable (fun t ↦ gaussianWeight ε t * g t) volume := by
      refine ((integrable_gaussianWeight hε).const_mul (max M 0)).mono'
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2)))).mul hg_cont).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianWeight_nonneg hε t) (hg_nn t)), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hg_bdd t).trans (le_max_left M 0))
        (gaussianWeight_nonneg hε t)
    have hsplit : ∫ t : ℝ, gaussianWeight ε t * g t =
        ∑' n : ℤ, ∫ t in I n, gaussianWeight ε t * g t := by
      rw [← setIntegral_univ, ← hI_univ,
        integral_iUnion hI_meas hI_disj hint.integrableOn]
    have hcell (n : ℤ) :
        wL n * (∫ s in (0 : ℝ)..T, g s) ≤ ∫ t in I n, gaussianWeight ε t * g t ∧
        ∫ t in I n, gaussianWeight ε t * g t ≤ wU n * (∫ s in (0 : ℝ)..T, g s) := by
      have hI_eq : ∫ t in I n, gaussianWeight ε t * g t =
          ∫ s in (0 : ℝ)..T, gaussianWeight ε ((n : ℝ) * T + s) * g s := by
        have hle_n : (n : ℝ) * T ≤ (((n + 1 : ℤ) : ℝ) * T) := by push_cast; nlinarith
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_n]
        have hstep : (((n + 1 : ℤ) : ℝ) * T) = (n : ℝ) * T + T := by push_cast; ring
        rw [hstep]
        have hshift_int := intervalIntegral.integral_comp_add_left
          (fun t ↦ gaussianWeight ε t * g t) ((n : ℝ) * T) (a := 0) (b := T)
        rw [add_zero] at hshift_int
        rw [← hshift_int]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hper_n : g ((n : ℝ) * T + s) = g s := by
          rw [add_comm]; simpa [zsmul_eq_mul] using hg_per.int_mul n s
        rw [hper_n]
      rw [hI_eq]
      have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable 0 T
      have hwg_int : IntervalIntegrable (fun s ↦ gaussianWeight ε ((n : ℝ) * T + s) * g s)
          volume 0 T :=
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_const.add continuous_id).pow 2)))).mul
          hg_cont).intervalIntegrable 0 T
      constructor
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hT.le (hg_int.const_mul _) hwg_int fun s hs ↦ ?_
        exact mul_le_mul_of_nonneg_right (hmono_pt n hs.1 hs.2).1 (hg_nn s)
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hT.le hwg_int (hg_int.const_mul _) fun s hs ↦ ?_
        exact mul_le_mul_of_nonneg_right (hmono_pt n hs.1 hs.2).2 (hg_nn s)
    have hcell_sum : Summable (fun n : ℤ ↦ ∫ t in I n, gaussianWeight ε t * g t) := by
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ (hcell n).2)
        (hwU_sum.mul_right (∫ s in (0 : ℝ)..T, g s))
      exact setIntegral_nonneg (hI_meas n) fun t _ ↦
        mul_nonneg (gaussianWeight_nonneg hε t) (hg_nn t)
    rw [hsplit, ← hwL_sum.tsum_mul_right, ← hwU_sum.tsum_mul_right]
    exact ⟨Summable.tsum_le_tsum (fun n ↦ (hcell n).1) (hwL_sum.mul_right _) hcell_sum,
      Summable.tsum_le_tsum (fun n ↦ (hcell n).2) hcell_sum (hwU_sum.mul_right _)⟩
  have h1 := (hdecomp (fun _ ↦ 1) continuous_const (fun _ ↦ rfl) (fun _ ↦ zero_le_one)).1
  simp only [mul_one, integral_gaussianWeight hε, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, hwL_val] at h1
  have hS_le : S ≤ 1 / T + ε ^ (1 / 2 : ℝ) := by
    have : S - ε ^ (1 / 2 : ℝ) ≤ 1 / T := (le_div_iff₀ hT).mpr h1
    linarith
  have hf_ub := (hdecomp f hf_cont hf_per hf_nn).2
  rw [hwU_val] at hf_ub
  have hIf_nn : 0 ≤ ∫ s in (0 : ℝ)..T, f s :=
    intervalIntegral.integral_nonneg hT.le fun s _ ↦ hf_nn s
  exact hf_ub.trans (mul_le_mul_of_nonneg_right (by linarith) hIf_nn)

end GaussianPeriodization

end PaperLib.Analysis.Fourier
