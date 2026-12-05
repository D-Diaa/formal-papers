/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CompensatedCompactness.WeakStarLamination
public import PaperLib.Analysis.PDE.ConvectiveCurl

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Distributional Div, Curl, and Space-Time Gauss–Faraday PDEs

Distributional formulations of 3D divergence-free and curl-free fields on
`EuclideanSpace ℝ (Fin 3)` and the 4D space-time Gauss–Faraday system
($\nabla_x \cdot B = 0$, $\partial_t B + \nabla_x \times E = 0$) on
`EuclideanSpace ℝ (Fin 3) × ℝ`, with classical $C^1$ compatibility, weak-$*$ $L^\infty$ closure,
and bounded measurable plane-wave / laminate solutions.

## Main declarations

* `PaperLib.CompensatedCompactness.spaceTime3EquivEuclid4`,
  `PaperLib.CompensatedCompactness.inner_spaceTime3EquivEuclid4`,
  `PaperLib.CompensatedCompactness.norm_sq_spaceTime3EquivEuclid4`,
  `PaperLib.CompensatedCompactness.measurePreserving_spaceTime3EquivEuclid4`,
  `PaperLib.CompensatedCompactness.measurePreserving_spaceTime3EquivEuclid4_symm`
* `PaperLib.CompensatedCompactness.IsDistDivFreeOn`,
  `PaperLib.CompensatedCompactness.IsDistCurlFreeOn`,
  `PaperLib.CompensatedCompactness.IsDistGaussFaradayOn`,
  `PaperLib.CompensatedCompactness.isDistGaussFaradayOn_comp_fst`
* `PaperLib.CompensatedCompactness.isDistDivFreeOn_of_contDiffOn`,
  `PaperLib.CompensatedCompactness.isDistCurlFreeOn_of_contDiffOn`,
  `PaperLib.CompensatedCompactness.isDistGaussFaradayOn_of_contDiffOn`
* `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.tendsto_integral_inner`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.isDistDivFreeOn`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.isDistCurlFreeOn`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.isDistGaussFaradayOn`
* `PaperLib.CompensatedCompactness.isDistDivFreeOn_planeWave`,
  `PaperLib.CompensatedCompactness.isDistCurlFreeOn_planeWave`,
  `PaperLib.CompensatedCompactness.isDistGaussFaradayOn_planeWave`,
  `PaperLib.CompensatedCompactness.isDistDivFreeOn_laminatePlaneWave`,
  `PaperLib.CompensatedCompactness.isDistCurlFreeOn_laminatePlaneWave`,
  `PaperLib.CompensatedCompactness.isDistGaussFaradayOn_laminatePlaneWave`

## References

* L. C. Evans, *Weak Convergence Methods for Nonlinear Partial Differential Equations*,
  CBMS Regional Conference Series in Mathematics, 1990. DOI `10.1090/cbms/074`.
* G. Anzellotti, *Pairings between measures and bounded functions and compensated compactness*,
  Ann. Mat. Pura Appl. 135 (1983), no. 1, 293--318. DOI `10.1007/bf01781073`.
* L. Tartar, *The Compensated Compactness Method Applied to Systems of Conservation Laws*,
  in *Systems of Nonlinear Partial Differential Equations*, Springer, 1983, 263--285.
  DOI `10.1007/978-94-009-7189-9_13`.
* L. C. Evans, *Partial Differential Equations*, AMS, 2010. DOI `10.1090/gsm/019`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010. DOI `10.1007/978-0-387-70914-7`.
-/

public section

noncomputable section

namespace PaperLib.CompensatedCompactness

open Filter MeasureTheory PaperLib.Analysis.PDE Set TauCeti.PDE
open scoped InnerProductSpace Topology

/-! ### 1. 4D Space-Time Euclidean Equivalence -/

section SpaceTimeEquiv

/-- Canonical continuous linear equivalence identifying 4D space-time
`EuclideanSpace ℝ (Fin 3) × ℝ` with `EuclideanSpace ℝ (Fin 4)` via
`(x, t) ↦ (x₀, x₁, x₂, t)`. -/
def spaceTime3EquivEuclid4 :
    (EuclideanSpace ℝ (Fin 3) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2, p.2]
      invFun := fun y ↦ (WithLp.toLp 2 ![y 0, y 1, y 2], y 3)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun _ ↦ Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }

theorem spaceTime3EquivEuclid4_def (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    spaceTime3EquivEuclid4 p = WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2, p.2] := by rfl

@[simp, grind =] theorem spaceTime3EquivEuclid4_apply_zero (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    spaceTime3EquivEuclid4 p 0 = p.1 0 := by rfl

@[simp, grind =] theorem spaceTime3EquivEuclid4_apply_one (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    spaceTime3EquivEuclid4 p 1 = p.1 1 := by rfl

@[simp, grind =] theorem spaceTime3EquivEuclid4_apply_two (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    spaceTime3EquivEuclid4 p 2 = p.1 2 := by rfl

@[simp, grind =] theorem spaceTime3EquivEuclid4_apply_three (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    spaceTime3EquivEuclid4 p 3 = p.2 := by rfl

@[simp, grind =] theorem spaceTime3EquivEuclid4_symm_apply_fst_zero (y : EuclideanSpace ℝ (Fin 4)) :
    (spaceTime3EquivEuclid4.symm y).1 0 = y 0 := by rfl

@[simp, grind =] theorem spaceTime3EquivEuclid4_symm_apply_fst_one (y : EuclideanSpace ℝ (Fin 4)) :
    (spaceTime3EquivEuclid4.symm y).1 1 = y 1 := by rfl

@[simp, grind =] theorem spaceTime3EquivEuclid4_symm_apply_fst_two (y : EuclideanSpace ℝ (Fin 4)) :
    (spaceTime3EquivEuclid4.symm y).1 2 = y 2 := by rfl

@[simp, grind =] theorem spaceTime3EquivEuclid4_symm_apply_snd (y : EuclideanSpace ℝ (Fin 4)) :
    (spaceTime3EquivEuclid4.symm y).2 = y 3 := by rfl

/-- The Euclidean inner product transported by `spaceTime3EquivEuclid4` is
`⟪p.1, q.1⟫_ℝ + p.2 * q.2`. -/
theorem inner_spaceTime3EquivEuclid4 (p q : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ⟪spaceTime3EquivEuclid4 p, spaceTime3EquivEuclid4 q⟫_ℝ = ⟪p.1, q.1⟫_ℝ + p.2 * q.2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial, spaceTime3EquivEuclid4_apply_zero, spaceTime3EquivEuclid4_apply_one,
    spaceTime3EquivEuclid4_apply_two, spaceTime3EquivEuclid4_apply_three]; ring

/-- The squared Euclidean norm transported by `spaceTime3EquivEuclid4` is `‖p.1‖² + p.2²`. -/
theorem norm_sq_spaceTime3EquivEuclid4 (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ‖spaceTime3EquivEuclid4 p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_spaceTime3EquivEuclid4, real_inner_self_eq_norm_sq]; ring

private def spaceTime3Lp2IsoEuclid4 :
    WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  { toLinearEquiv :=
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)).trans
        spaceTime3EquivEuclid4.toLinearEquiv
    norm_map' := fun p ↦ by
      have hsq : ‖spaceTime3EquivEuclid4 (WithLp.ofLp p)‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [norm_sq_spaceTime3EquivEuclid4, ← real_inner_self_eq_norm_sq p,
          WithLp.prod_inner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- `spaceTime3EquivEuclid4` preserves Lebesgue volume between `EuclideanSpace ℝ (Fin 3) × ℝ`
and `EuclideanSpace ℝ (Fin 4)`. -/
theorem measurePreserving_spaceTime3EquivEuclid4 :
    MeasurePreserving spaceTime3EquivEuclid4 volume volume :=
  spaceTime3Lp2IsoEuclid4.measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 3)) ℝ)

/-- `spaceTime3EquivEuclid4.symm` preserves Lebesgue volume. -/
theorem measurePreserving_spaceTime3EquivEuclid4_symm :
    MeasurePreserving spaceTime3EquivEuclid4.symm volume volume :=
  measurePreserving_spaceTime3EquivEuclid4.symm
    spaceTime3EquivEuclid4.toHomeomorph.toMeasurableEquiv

end SpaceTimeEquiv

/-! ### 2. Private Calculus and Integrability Helpers -/

private lemma spaceTime_isAddHaarMeasure :
    (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)).IsAddHaarMeasure := by
  rw [← measurePreserving_spaceTime3EquivEuclid4_symm.map_eq]
  exact Measure.MapLinearEquiv.isAddHaarMeasure volume
    spaceTime3EquivEuclid4.symm.toLinearEquiv

private lemma partialDeriv_spaceTime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 3) × ℝ → F} {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hf : DifferentiableAt ℝ f p) (i : Fin 3) :
    partialDeriv i (fun x ↦ f (x, p.2)) p.1 = fderiv ℝ f p (EuclideanSpace.single i 1, 0) := by
  have hcomp : HasFDerivAt (fun x ↦ f (x, p.2))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p.1 :=
    hf.hasFDerivAt.comp p.1 (hasFDerivAt_id p.1 |>.prodMk (hasFDerivAt_const p.2 p.1))
  rw [partialDeriv_apply, hcomp.fderiv]; rfl

private lemma deriv_spaceTime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 3) × ℝ → F} {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    deriv (fun s ↦ f (p.1, s)) p.2 = fderiv ℝ f p (0, 1) := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 hpath).deriv

private lemma fderiv_coord_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → EuclideanSpace ℝ (Fin 3)} {p : X} (hu : DifferentiableAt ℝ u p) (j : Fin 3) (v : X) :
    fderiv ℝ u p v j = fderiv ℝ (fun q ↦ u q j) p v := by
  have hcomp : HasFDerivAt (fun q ↦ u q j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ u p)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp p hu.hasFDerivAt
  rw [hcomp.fderiv]; rfl

private lemma inner_spatialGrad_eq_fderiv {ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, spatialGrad ψ x⟫_ℝ = fderiv ℝ ψ x v := by
  rw [spatialGrad_eq_gradient, real_inner_comm, inner_gradient_left]

private lemma inner_spatialGrad_spaceTime {ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hψ : DifferentiableAt ℝ ψ p)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, spatialGrad (fun x ↦ ψ (x, p.2)) p.1⟫_ℝ = fderiv ℝ ψ p (v, 0) := by
  rw [inner_spatialGrad_eq_fderiv v]
  have hcomp : HasFDerivAt (fun x ↦ ψ (x, p.2))
      ((fderiv ℝ ψ p).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p.1 :=
    hψ.hasFDerivAt.comp p.1 (hasFDerivAt_id p.1 |>.prodMk (hasFDerivAt_const p.2 p.1))
  rw [hcomp.fderiv]; rfl

private lemma inner_spatialCurl_eq_sum_fderiv
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, spatialCurl Ψ x⟫_ℝ =
      -∑ j : Fin 3, fderiv ℝ (fun y ↦ Ψ y j) x (crossVec3 v (EuclideanSpace.single j 1)) := by
  have hfd : ∀ (j : Fin 3) (w : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (fun y ↦ Ψ y j) x w = ∑ i : Fin 3, w i * partialDeriv i (fun y ↦ Ψ y j) x := by
    intro j w
    rw [← inner_spatialGrad_eq_fderiv w, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, spatialGrad_apply, mul_comm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, hfd,
    spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
    crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
    PiLp.single_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false]; ring

private lemma inner_deriv_sub_inner_spatialCurl_spaceTime
    {Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hΨ : DifferentiableAt ℝ Ψ p)
    (Bbar Ebar : EuclideanSpace ℝ (Fin 3)) :
    ⟪Bbar, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ -
      ⟪Ebar, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ =
      ∑ j : Fin 3, fderiv ℝ (fun q ↦ Ψ q j) p
        (crossVec3 Ebar (EuclideanSpace.single j 1), Bbar j) := by
  have hΨ_j : ∀ j : Fin 3, DifferentiableAt ℝ (fun q ↦ Ψ q j) p := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp p hΨ
  have hdt : ∀ j : Fin 3,
      deriv (fun s ↦ Ψ (p.1, s)) p.2 j = fderiv ℝ (fun q ↦ Ψ q j) p (0, 1) := fun j ↦ by
    rw [deriv_spaceTime hΨ, fderiv_coord_apply hΨ]
  have hdx : ∀ (j : Fin 3) (w : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (fun x ↦ Ψ (x, p.2) j) p.1 w = fderiv ℝ (fun q ↦ Ψ q j) p (w, 0) := fun j w ↦ by
    have hcomp : HasFDerivAt (fun x ↦ Ψ (x, p.2) j)
        ((fderiv ℝ (fun q ↦ Ψ q j) p).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p.1 :=
      HasFDerivAt.comp p.1 (g := fun q ↦ Ψ q j) (f := fun x ↦ (x, p.2))
        (hΨ_j j).hasFDerivAt (hasFDerivAt_id p.1 |>.prodMk (hasFDerivAt_const p.2 p.1))
    rw [hcomp.fderiv]; rfl
  rw [inner_spatialCurl_eq_sum_fderiv Ebar, sub_neg_eq_add, PiLp.inner_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, hdt j, hdx j]
  have hsplit : (crossVec3 Ebar (EuclideanSpace.single j 1), Bbar j) =
      (crossVec3 Ebar (EuclideanSpace.single j 1), 0) + Bbar j • (0, (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, add_comm, mul_comm]

private lemma spatialGrad_eq_zero_of_notMem_tsupport {ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ tsupport ψ) : spatialGrad ψ x = 0 := by
  ext i; rw [spatialGrad_apply, partialDeriv_apply, fderiv_of_notMem_tsupport ℝ hx]; simp

private lemma spatialCurl_eq_zero_of_notMem_tsupport
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ tsupport Ψ) : spatialCurl Ψ x = 0 := by
  have h0 : ∀ i : Fin 3, fderiv ℝ (fun y ↦ Ψ y i) x = 0 := fun i ↦
    ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by simp [hy])).fderiv
  ext i; fin_cases i <;>
    simp [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      partialDeriv_apply, h0]

private lemma spatialGrad_spaceTime_eq_zero_of_notMem_tsupport
    {ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∉ tsupport ψ) : spatialGrad (fun x ↦ ψ (x, p.2)) p.1 = 0 := by
  have hf0 : fderiv ℝ (fun x ↦ ψ (x, p.2)) p.1 = 0 :=
    ((hasFDerivAt_const (0 : ℝ) p.1).congr_of_eventuallyEq
      ((continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp))).fderiv
  ext i; simp [spatialGrad_apply, partialDeriv_apply, hf0]

private lemma deriv_spaceTime_eq_zero_of_notMem_tsupport
    {Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∉ tsupport Ψ) :
    deriv (fun s ↦ Ψ (p.1, s)) p.2 = 0 :=
  ((hasDerivAt_const p.2 (0 : EuclideanSpace ℝ (Fin 3))).congr_of_eventuallyEq
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hp))).deriv

private lemma spatialCurl_spaceTime_eq_zero_of_notMem_tsupport
    {Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∉ tsupport Ψ) :
    spatialCurl (fun x ↦ Ψ (x, p.2)) p.1 = 0 := by
  have hnhds : (fun x ↦ Ψ (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hp)
  have h0 : ∀ i : Fin 3, fderiv ℝ (fun x ↦ Ψ (x, p.2) i) p.1 = 0 := fun i ↦
    ((hasFDerivAt_const (0 : ℝ) p.1).congr_of_eventuallyEq
      (hnhds.mono fun x hx ↦ by simp [hx])).fderiv
  ext i; fin_cases i <;>
    simp [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      partialDeriv_apply, h0]

private lemma continuous_spatialGrad_of_contDiff {ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) : Continuous (spatialGrad ψ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun _ ↦ (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma hasCompactSupport_of_vanish_off {X F : Type*} [TopologicalSpace X] [T2Space X]
    [Zero F] {g : X → F} {K : Set X} (hK : IsCompact K) (hK_closed : IsClosed K)
    (hvan : ∀ x ∉ K, g x = 0) : HasCompactSupport g ∧ tsupport g ⊆ K := by
  have hsub : Function.support g ⊆ K := fun x hx ↦ by by_contra hn; exact hx (hvan x hn)
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK hsub, closure_minimal hsub hK_closed⟩

private lemma continuous_spatialCurl_of_contDiff
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΨ : ContDiff ℝ 1 Ψ) :
    Continuous (spatialCurl Ψ) := by
  have hpd : ∀ i j : Fin 3, Continuous (partialDeriv i (fun y ↦ Ψ y j)) := fun _ j ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hΨ).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact (hpd 1 2).sub (hpd 2 1)
      · exact (hpd 2 0).sub (hpd 0 2)
      · exact (hpd 0 1).sub (hpd 1 0))

private lemma continuous_spatialGrad_spaceTime {ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ spatialGrad (fun x ↦ ψ (x, p.2)) p.1 := by
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ ?_)
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      partialDeriv i (fun x ↦ ψ (x, p.2)) p.1) =
      fun p ↦ fderiv ℝ ψ p (EuclideanSpace.single i 1, 0) :=
    funext fun p ↦ partialDeriv_spaceTime (hψ.differentiable one_ne_zero p) i
  simpa only [spatialGrad_apply, heq] using
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_spaceTime
    {Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} (hΨ : ContDiff ℝ 1 Ψ) :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (fun s ↦ Ψ (p.1, s)) p.2 := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (fun s ↦ Ψ (p.1, s)) p.2) =
      fun p ↦ fderiv ℝ Ψ p (0, 1) :=
    funext fun p ↦ deriv_spaceTime (hΨ.differentiable one_ne_zero p)
  rw [heq]; exact (hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_spatialCurl_spaceTime
    {Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} (hΨ : ContDiff ℝ 1 Ψ) :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ spatialCurl (fun x ↦ Ψ (x, p.2)) p.1 := by
  have hcoord : ∀ j : Fin 3, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ Ψ p j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hΨ
  have hpd : ∀ i j : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      partialDeriv i (fun x ↦ Ψ (x, p.2) j) p.1 := fun i j ↦ by
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        partialDeriv i (fun x ↦ Ψ (x, p.2) j) p.1) =
        fun p ↦ fderiv ℝ (fun q ↦ Ψ q j) p (EuclideanSpace.single i 1, 0) :=
      funext fun p ↦ partialDeriv_spaceTime ((hcoord j).differentiable one_ne_zero p) i
    rw [heq]; exact ((hcoord j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact (hpd 1 2).sub (hpd 2 1)
      · exact (hpd 2 0).sub (hpd 0 2)
      · exact (hpd 0 1).sub (hpd 1 0))

private lemma locallyIntegrableOn_congr_ae {X F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup F] {Ω : Set X} {u v : X → F}
    (hu : LocallyIntegrableOn u Ω μ) (heq : u =ᵐ[μ.restrict Ω] v) :
    LocallyIntegrableOn v Ω μ := by
  intro x hx
  obtain ⟨s, hs_nhds, hs_int⟩ := hu x hx
  refine ⟨s ∩ Ω, inter_mem hs_nhds self_mem_nhdsWithin, ?_⟩
  have hle : μ.restrict (s ∩ Ω) ≤ μ.restrict Ω := Measure.restrict_mono inter_subset_right le_rfl
  exact (hs_int.mono_set inter_subset_left).congr (heq.filter_mono (ae_mono hle))

private lemma integrableOn_inner_of_locallyIntegrableOn {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasureSpace X] [BorelSpace X]
    {Ω : Set X} {B Φ : X → EuclideanSpace ℝ (Fin 3)}
    (hB : LocallyIntegrableOn B Ω volume) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_sub : tsupport Φ ⊆ Ω) :
    IntegrableOn (fun x ↦ ⟪B x, Φ x⟫_ℝ) Ω volume := by
  let K : Set X := tsupport Φ
  have hK_meas : MeasurableSet K := hΦ_supp.isClosed.measurableSet
  have hB_K : IntegrableOn B K volume := (hB.mono_set hΦ_sub).integrableOn_isCompact hΦ_supp
  obtain ⟨M, hM⟩ := hΦ_supp.exists_bound_of_continuous hΦ_cont
  have hmeas : AEStronglyMeasurable (fun x ↦ ⟪B x, Φ x⟫_ℝ) (volume.restrict K) :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous₂.comp_aestronglyMeasurable
      (hB_K.aestronglyMeasurable.prodMk hΦ_cont.aestronglyMeasurable)
  have hint_K : IntegrableOn (fun x ↦ ⟪B x, Φ x⟫_ℝ) K volume :=
    (hB_K.norm.mul_const (max M 0)).mono' hmeas (.of_forall fun x ↦
      (abs_real_inner_le_norm (B x) (Φ x)).trans
        (mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 0)) (norm_nonneg _)))
  have hind : (fun x ↦ ⟪B x, Φ x⟫_ℝ) = K.indicator (fun x ↦ ⟪B x, Φ x⟫_ℝ) := by
    ext x; by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  rw [IntegrableOn, hind, integrable_indicator_iff hK_meas, IntegrableOn,
    Measure.restrict_restrict hK_meas, inter_eq_self_of_subset_left hΦ_sub]
  exact hint_K

private lemma locallyIntegrableOn_of_measurable_bounded {X F : Type*}
    [TopologicalSpace X] [MeasureSpace X] [IsLocallyFiniteMeasure (volume (α := X))]
    [NormedAddCommGroup F] {Ω : Set X} {u : X → F} {C : ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict Ω)) (hu_bdd : ∀ x : X, ‖u x‖ ≤ C) :
    LocallyIntegrableOn u Ω volume := by
  intro x _
  obtain ⟨U, hU_nhds, hU_lt⟩ := (volume (α := X)).finiteAt_nhds x
  refine ⟨U ∩ Ω, inter_mem (nhdsWithin_le_nhds hU_nhds) self_mem_nhdsWithin, ?_⟩
  have hle : volume.restrict (U ∩ Ω) ≤ volume.restrict Ω :=
    Measure.restrict_mono inter_subset_right le_rfl
  have _ : IsFiniteMeasure (volume.restrict (U ∩ Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_left).trans_lt hU_lt⟩
  exact (integrable_const C).mono' (hu_meas.mono_measure hle) (.of_forall fun y ↦ hu_bdd y)

private lemma integrableOn_mul_fderiv_of_contDiffOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume (α := X))]
    {Ω : Set X} (hΩ : IsOpen Ω) {f g : X → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω) (v : X) :
    IntegrableOn (fun x ↦ f x * fderiv ℝ g x v) Ω volume ∧
    IntegrableOn (fun x ↦ g x * fderiv ℝ f x v) Ω volume := by
  have h1_cont : Continuous fun x : X ↦ f x * fderiv ℝ g x v := by
    have hdg_sub : tsupport (fun x ↦ fderiv ℝ g x v) ⊆ Ω :=
      (closure_minimal (fun x hx ↦ by
        by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
        (isClosed_tsupport g)).trans hgs
    have hdg_cont : ContinuousOn (fun x ↦ fderiv ℝ g x v) Ω :=
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    exact ((ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right
      (contDiffOn_zero.mpr hf.continuousOn) (contDiffOn_zero.mpr hdg_cont) hΩ hdg_sub).continuous
  have h2_cont : Continuous fun x : X ↦ g x * fderiv ℝ f x v := by
    have hdf_cont : ContinuousOn (fun x ↦ fderiv ℝ f x v) Ω := fun x hx ↦
      ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp x
        ((hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 0) (by norm_num))).continuousAt
        |>.continuousWithinAt
    exact (((ContinuousLinearMap.mul ℝ ℝ).flip).contDiff_of_tsupport_subset_right
      (contDiffOn_zero.mpr hdf_cont) (contDiffOn_zero.mpr hg.continuous.continuousOn) hΩ
      hgs).continuous
  exact ⟨(h1_cont.integrable_of_hasCompactSupport
      ((hgc.fderiv_apply (𝕜 := ℝ) v).mul_left)).integrableOn,
    (h2_cont.integrable_of_hasCompactSupport hgc.mul_right).integrableOn⟩

private lemma integrableOn_inner_deriv_and_curl_spaceTime
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B E Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : LocallyIntegrableOn B Ω volume) (hE : LocallyIntegrableOn E Ω volume)
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hsupp : HasCompactSupport Ψ) (hsub : tsupport Ψ ⊆ Ω) :
    IntegrableOn (fun p ↦ ⟪B p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ) Ω volume ∧
    IntegrableOn (fun p ↦ ⟪E p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) Ω volume := by
  have h1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by simp)
  obtain ⟨hd_supp, hd_sub⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport Ψ)
    fun _ hp ↦ deriv_spaceTime_eq_zero_of_notMem_tsupport hp
  obtain ⟨hc_supp, hc_sub⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport Ψ)
    fun _ hp ↦ spatialCurl_spaceTime_eq_zero_of_notMem_tsupport hp
  exact ⟨integrableOn_inner_of_locallyIntegrableOn hB (continuous_deriv_spaceTime h1) hd_supp
      (hd_sub.trans hsub),
    integrableOn_inner_of_locallyIntegrableOn hE (continuous_spatialCurl_spaceTime h1) hc_supp
      (hc_sub.trans hsub)⟩

private lemma setIntegral_mul_fderiv_eq_neg_of_contDiffOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasureSpace X] [BorelSpace X] [(volume (α := X)).IsAddHaarMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) {f g : X → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω) (v : X) :
    ∫ x in Ω, f x * fderiv ℝ g x v = -∫ x in Ω, g x * fderiv ℝ f x v := by
  let u : X → ℝ := fun x ↦ g x * f x
  have hu_diff : ContDiff ℝ 1 u := by
    simpa only [u, smul_eq_mul] using hf.contDiff_smul_of_tsupport_subset hΩ hg.contDiffOn hgs
  have hu_fderiv : ∀ x : X, fderiv ℝ u x v = f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
    intro x; by_cases hx : x ∈ Ω
    · have hfx : DifferentiableAt ℝ f x :=
        (hf.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
      have hmul := ((hg.differentiable one_ne_zero x).hasFDerivAt.mul hfx.hasFDerivAt).fderiv
      change fderiv ℝ (g * f) x v = _; rw [hmul]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    · have hnot : x ∉ tsupport g := fun h ↦ hx (hgs h)
      have hu0 : u =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun y hy ↦ by simp [u, hy]
      rw [hu0.fderiv_eq, fderiv_of_notMem_tsupport ℝ hnot,
        image_eq_zero_of_notMem_tsupport hnot]; simp
  obtain ⟨h1_on, h2_on⟩ := integrableOn_mul_fderiv_of_contDiffOn hΩ hf hg hgc hgs v
  have h1_int : Integrable (fun x : X ↦ f x * fderiv ℝ g x v) volume := by
    rw [← integrable_indicator_iff hΩ.measurableSet] at h1_on
    exact h1_on.congr (.of_forall fun x ↦ by
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hgs h))])
  have h2_int : Integrable (fun x : X ↦ g x * fderiv ℝ f x v) volume := by
    rw [← integrable_indicator_iff hΩ.measurableSet] at h2_on
    exact h2_on.congr (.of_forall fun x ↦ by
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hgs h))])
  have hzero : ∫ x : X, fderiv ℝ u x v = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hu_diff hgc.mul_right v
  simp_rw [hu_fderiv] at hzero
  rw [integral_add h1_int h2_int] at hzero
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      simp [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hgs h))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hgs h))])]
  linarith

/-! ### 3. Distributional Div-Free, Curl-Free, and Gauss–Faraday Predicates -/

section DistributionalPredicates

/-- A 3D vector field `B` is **distributionally divergence-free** on `Ω ⊆ ℝ³` if `B` is locally
integrable on `Ω` and `∫ x in Ω, ⟪B x, spatialGrad ψ x⟫_ℝ = 0` for all `ψ ∈ C_c^∞(Ω; ℝ)`. -/
@[expose] def IsDistDivFreeOn (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  LocallyIntegrableOn B Ω volume ∧
    ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        ∫ x in Ω, ⟪B x, spatialGrad ψ x⟫_ℝ = 0

theorem isDistDivFreeOn_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsDistDivFreeOn Ω B = (LocallyIntegrableOn B Ω volume ∧
      ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
          ∫ x in Ω, ⟪B x, spatialGrad ψ x⟫_ℝ = 0) := rfl

@[grind =] theorem isDistDivFreeOn_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    IsDistDivFreeOn Ω B ↔ LocallyIntegrableOn B Ω volume ∧
      ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
          ∫ x in Ω, ⟪B x, spatialGrad ψ x⟫_ℝ = 0 := Iff.rfl

/-- A 3D vector field `E` is **distributionally curl-free** on `Ω ⊆ ℝ³` if `E` is locally
integrable on `Ω` and `∫ x in Ω, ⟪E x, spatialCurl Ψ x⟫_ℝ = 0` for all `Ψ ∈ C_c^∞(Ω; ℝ³)`. -/
@[expose] def IsDistCurlFreeOn (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  LocallyIntegrableOn E Ω volume ∧
    ∀ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Ω →
        ∫ x in Ω, ⟪E x, spatialCurl Ψ x⟫_ℝ = 0

theorem isDistCurlFreeOn_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsDistCurlFreeOn Ω E = (LocallyIntegrableOn E Ω volume ∧
      ∀ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Ω →
          ∫ x in Ω, ⟪E x, spatialCurl Ψ x⟫_ℝ = 0) := rfl

@[grind =] theorem isDistCurlFreeOn_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    IsDistCurlFreeOn Ω E ↔ LocallyIntegrableOn E Ω volume ∧
      ∀ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Ω →
          ∫ x in Ω, ⟪E x, spatialCurl Ψ x⟫_ℝ = 0 := Iff.rfl

/-- A space-time pair `(B, E)` on `Ω ⊆ ℝ³ × ℝ` satisfies the **distributional Gauss–Faraday
system** (`∇_x · B = 0`, `∂_t B + ∇_x × E = 0`). -/
@[expose] def IsDistGaussFaradayOn (Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (B E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  LocallyIntegrableOn B Ω volume ∧ LocallyIntegrableOn E Ω volume ∧
    (∀ ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        ∫ p in Ω, ⟪B p, spatialGrad (fun x ↦ ψ (x, p.2)) p.1⟫_ℝ = 0) ∧
    (∀ Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Ω →
        ∫ p in Ω, (⟪B p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ -
          ⟪E p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) = 0)

theorem isDistGaussFaradayOn_def (Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (B E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsDistGaussFaradayOn Ω B E = (LocallyIntegrableOn B Ω volume ∧
      LocallyIntegrableOn E Ω volume ∧
        (∀ ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
            ∫ p in Ω, ⟪B p, spatialGrad (fun x ↦ ψ (x, p.2)) p.1⟫_ℝ = 0) ∧
        (∀ Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3),
          ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Ω →
            ∫ p in Ω, (⟪B p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ -
              ⟪E p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) = 0)) := rfl

@[grind =] theorem isDistGaussFaradayOn_iff {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsDistGaussFaradayOn Ω B E ↔ LocallyIntegrableOn B Ω volume ∧
      LocallyIntegrableOn E Ω volume ∧
        (∀ ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
            ∫ p in Ω, ⟪B p, spatialGrad (fun x ↦ ψ (x, p.2)) p.1⟫_ℝ = 0) ∧
        (∀ Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3),
          ContDiff ℝ (⊤ : ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Ω →
            ∫ p in Ω, (⟪B p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ -
              ⟪E p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) = 0) := Iff.rfl

/-- Almost-everywhere congruence invariance of `IsDistDivFreeOn`. -/
theorem IsDistDivFreeOn.congr_ae {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {B B' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistDivFreeOn Ω B) (heq : B =ᵐ[volume.restrict Ω] B') : IsDistDivFreeOn Ω B' :=
  ⟨locallyIntegrableOn_congr_ae h.1 heq, fun ψ hψ hsupp hsub ↦
    (integral_congr_ae (heq.symm.mono fun _ hx ↦ by simp [hx])).trans (h.2 ψ hψ hsupp hsub)⟩

/-- Domain monotonicity of `IsDistDivFreeOn`. -/
theorem IsDistDivFreeOn.mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin 3))}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistDivFreeOn Ω B) (hsub : Ω' ⊆ Ω) : IsDistDivFreeOn Ω' B := by
  refine ⟨h.1.mono_set hsub, fun ψ hψ hsupp hψsub ↦ ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      simp [spatialGrad_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψsub hm))]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx ↦ by
      simp [spatialGrad_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsub (hψsub hm)))])]
  exact h.2 ψ hψ hsupp (hψsub.trans hsub)

/-- Constant 3D vector fields are distributionally divergence-free. -/
theorem isDistDivFreeOn_const (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) : IsDistDivFreeOn Ω (fun _ ↦ c) := by
  refine ⟨locallyIntegrableOn_const c, fun ψ hψ hsupp hsub ↦ ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    simp [spatialGrad_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hsub hmem))])]
  simp_rw [inner_spatialGrad_eq_fderiv c]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hψ.of_le (by simp)) hsupp c

/-- The zero 3D vector field is distributionally divergence-free. -/
theorem isDistDivFreeOn_zero (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsDistDivFreeOn Ω (fun _ ↦ 0) := isDistDivFreeOn_const Ω 0

/-- Sums of distributionally divergence-free fields are distributionally divergence-free. -/
theorem IsDistDivFreeOn.add {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsDistDivFreeOn Ω B₁) (h₂ : IsDistDivFreeOn Ω B₂) :
    IsDistDivFreeOn Ω (fun x ↦ B₁ x + B₂ x) := by
  refine ⟨h₁.1.add h₂.1, fun ψ hψ hsupp hsub ↦ ?_⟩
  have hg_cont := continuous_spatialGrad_of_contDiff (hψ.of_le (by simp))
  obtain ⟨hg_supp, hg_sub⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport ψ)
    fun _ hx ↦ spatialGrad_eq_zero_of_notMem_tsupport hx
  simp_rw [inner_add_left]
  rw [integral_add
    (integrableOn_inner_of_locallyIntegrableOn h₁.1 hg_cont hg_supp (hg_sub.trans hsub))
    (integrableOn_inner_of_locallyIntegrableOn h₂.1 hg_cont hg_supp (hg_sub.trans hsub)),
    h₁.2 ψ hψ hsupp hsub, h₂.2 ψ hψ hsupp hsub, add_zero]

/-- Real scalar multiples of distributionally divergence-free fields are divergence-free. -/
theorem IsDistDivFreeOn.smul {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistDivFreeOn Ω B) (c : ℝ) : IsDistDivFreeOn Ω (fun x ↦ c • B x) :=
  ⟨h.1.smul c, fun ψ hψ hsupp hsub ↦ by
    simp_rw [real_inner_smul_left, integral_const_mul, h.2 ψ hψ hsupp hsub, mul_zero]⟩

/-- Negation preserves `IsDistDivFreeOn`. -/
theorem IsDistDivFreeOn.neg {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistDivFreeOn Ω B) : IsDistDivFreeOn Ω (fun x ↦ -B x) := by simpa using h.smul (-1)

/-- Differences of distributionally divergence-free fields are distributionally divergence-free. -/
theorem IsDistDivFreeOn.sub {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsDistDivFreeOn Ω B₁) (h₂ : IsDistDivFreeOn Ω B₂) :
    IsDistDivFreeOn Ω (fun x ↦ B₁ x - B₂ x) := by simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Almost-everywhere congruence invariance of `IsDistCurlFreeOn`. -/
theorem IsDistCurlFreeOn.congr_ae {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {E E' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistCurlFreeOn Ω E) (heq : E =ᵐ[volume.restrict Ω] E') : IsDistCurlFreeOn Ω E' :=
  ⟨locallyIntegrableOn_congr_ae h.1 heq, fun Ψ hΨ hsupp hsub ↦
    (integral_congr_ae (heq.symm.mono fun _ hx ↦ by simp [hx])).trans (h.2 Ψ hΨ hsupp hsub)⟩

/-- Domain monotonicity of `IsDistCurlFreeOn`. -/
theorem IsDistCurlFreeOn.mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin 3))}
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistCurlFreeOn Ω E) (hsub : Ω' ⊆ Ω) : IsDistCurlFreeOn Ω' E := by
  refine ⟨h.1.mono_set hsub, fun Ψ hΨ hsupp hΨsub ↦ ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      simp [spatialCurl_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hΨsub hm))]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx ↦ by
      simp [spatialCurl_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsub (hΨsub hm)))])]
  exact h.2 Ψ hΨ hsupp (hΨsub.trans hsub)

/-- Constant 3D vector fields are distributionally curl-free. -/
theorem isDistCurlFreeOn_const (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) : IsDistCurlFreeOn Ω (fun _ ↦ c) := by
  refine ⟨locallyIntegrableOn_const c, fun Ψ hΨ hsupp hsub ↦ ?_⟩
  have h1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by simp)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    simp [spatialCurl_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hsub hmem))])]
  simp_rw [inner_spatialCurl_eq_sum_fderiv c]
  rw [integral_neg, integral_finsetSum]
  · simp only [neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp h1)
      (hsupp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j))) _
  · intro j _
    exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp h1)
      (hsupp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j))) _

/-- The zero 3D vector field is distributionally curl-free. -/
theorem isDistCurlFreeOn_zero (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsDistCurlFreeOn Ω (fun _ ↦ 0) := isDistCurlFreeOn_const Ω 0

/-- Sums of distributionally curl-free fields are distributionally curl-free. -/
theorem IsDistCurlFreeOn.add {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {E₁ E₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsDistCurlFreeOn Ω E₁) (h₂ : IsDistCurlFreeOn Ω E₂) :
    IsDistCurlFreeOn Ω (fun x ↦ E₁ x + E₂ x) := by
  refine ⟨h₁.1.add h₂.1, fun Ψ hΨ hsupp hsub ↦ ?_⟩
  have hc_cont := continuous_spatialCurl_of_contDiff (hΨ.of_le (by simp))
  obtain ⟨hc_supp, hc_sub⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport Ψ)
    fun _ hx ↦ spatialCurl_eq_zero_of_notMem_tsupport hx
  simp_rw [inner_add_left]
  rw [integral_add
    (integrableOn_inner_of_locallyIntegrableOn h₁.1 hc_cont hc_supp (hc_sub.trans hsub))
    (integrableOn_inner_of_locallyIntegrableOn h₂.1 hc_cont hc_supp (hc_sub.trans hsub)),
    h₁.2 Ψ hΨ hsupp hsub, h₂.2 Ψ hΨ hsupp hsub, add_zero]

/-- Real scalar multiples of distributionally curl-free fields are curl-free. -/
theorem IsDistCurlFreeOn.smul {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistCurlFreeOn Ω E) (c : ℝ) : IsDistCurlFreeOn Ω (fun x ↦ c • E x) :=
  ⟨h.1.smul c, fun Ψ hΨ hsupp hsub ↦ by
    simp_rw [real_inner_smul_left, integral_const_mul, h.2 Ψ hΨ hsupp hsub, mul_zero]⟩

/-- Negation preserves `IsDistCurlFreeOn`. -/
theorem IsDistCurlFreeOn.neg {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistCurlFreeOn Ω E) : IsDistCurlFreeOn Ω (fun x ↦ -E x) := by simpa using h.smul (-1)

/-- Differences of distributionally curl-free fields are distributionally curl-free. -/
theorem IsDistCurlFreeOn.sub {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {E₁ E₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsDistCurlFreeOn Ω E₁) (h₂ : IsDistCurlFreeOn Ω E₂) :
    IsDistCurlFreeOn Ω (fun x ↦ E₁ x - E₂ x) := by simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Almost-everywhere congruence invariance of `IsDistGaussFaradayOn`. -/
theorem IsDistGaussFaradayOn.congr_ae {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B B' E E' : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistGaussFaradayOn Ω B E)
    (hB : B =ᵐ[volume.restrict Ω] B') (hE : E =ᵐ[volume.restrict Ω] E') :
    IsDistGaussFaradayOn Ω B' E' :=
  ⟨locallyIntegrableOn_congr_ae h.1 hB, locallyIntegrableOn_congr_ae h.2.1 hE,
    fun ψ hψ hsupp hsub ↦
      (integral_congr_ae (hB.symm.mono fun _ hp ↦ by simp [hp])).trans (h.2.2.1 ψ hψ hsupp hsub),
    fun Ψ hΨ hsupp hsub ↦
      (integral_congr_ae ((hB.symm.and hE.symm).mono fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2])).trans
        (h.2.2.2 Ψ hΨ hsupp hsub)⟩

/-- Domain monotonicity of `IsDistGaussFaradayOn`. -/
theorem IsDistGaussFaradayOn.mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistGaussFaradayOn Ω B E) (hsub : Ω' ⊆ Ω) : IsDistGaussFaradayOn Ω' B E := by
  refine ⟨h.1.mono_set hsub, h.2.1.mono_set hsub, fun ψ hψ hsupp hψsub ↦ ?_,
    fun Ψ hΨ hsupp hΨsub ↦ ?_⟩
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
        simp [spatialGrad_spaceTime_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hψsub hm))]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun p hp ↦ by
        simp [spatialGrad_spaceTime_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hsub (hψsub hm)))])]
    exact h.2.2.1 ψ hψ hsupp (hψsub.trans hsub)
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
        simp [deriv_spaceTime_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hΨsub hm)),
          spatialCurl_spaceTime_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hΨsub hm))]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun p hp ↦ by
        simp [deriv_spaceTime_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hsub (hΨsub hm))),
          spatialCurl_spaceTime_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hsub (hΨsub hm)))])]
    exact h.2.2.2 Ψ hΨ hsupp (hΨsub.trans hsub)

/-- Constant space-time field pairs satisfy the distributional Gauss–Faraday system. -/
theorem isDistGaussFaradayOn_const (Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (cB cE : EuclideanSpace ℝ (Fin 3)) :
    IsDistGaussFaradayOn Ω (fun _ ↦ cB) (fun _ ↦ cE) := by
  have _ := spaceTime_isAddHaarMeasure
  refine ⟨locallyIntegrableOn_const cB, locallyIntegrableOn_const cE,
    fun ψ hψ hsupp hsub ↦ ?_, fun Ψ hΨ hsupp hsub ↦ ?_⟩
  · have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
      simp [spatialGrad_spaceTime_eq_zero_of_notMem_tsupport (fun hmem ↦ hp (hsub hmem))])]
    simp_rw [inner_spatialGrad_spaceTime (h1.differentiable one_ne_zero _) cB]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport h1 hsupp (cB, 0)
  · have h1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by simp)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
      simp [deriv_spaceTime_eq_zero_of_notMem_tsupport (fun hmem ↦ hp (hsub hmem)),
        spatialCurl_spaceTime_eq_zero_of_notMem_tsupport (fun hmem ↦ hp (hsub hmem))])]
    simp_rw [inner_deriv_sub_inner_spatialCurl_spaceTime (h1.differentiable one_ne_zero _) cB cE]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun j _ ↦ TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp h1)
        (hsupp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j))) _
    · intro j _
      exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp h1)
        (hsupp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j))) _

/-- The zero space-time pair satisfies the distributional Gauss–Faraday system. -/
theorem isDistGaussFaradayOn_zero (Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) :
    IsDistGaussFaradayOn Ω (fun _ ↦ 0) (fun _ ↦ 0) := isDistGaussFaradayOn_const Ω 0 0

/-- Sums of distributional Gauss–Faraday pairs satisfy the distributional Gauss–Faraday system. -/
theorem IsDistGaussFaradayOn.add {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B₁ B₂ E₁ E₂ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsDistGaussFaradayOn Ω B₁ E₁) (h₂ : IsDistGaussFaradayOn Ω B₂ E₂) :
    IsDistGaussFaradayOn Ω (fun p ↦ B₁ p + B₂ p) (fun p ↦ E₁ p + E₂ p) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun ψ hψ hsupp hsub ↦ ?_,
    fun Ψ hΨ hsupp hsub ↦ ?_⟩
  · have hg_cont := continuous_spatialGrad_spaceTime (hψ.of_le (by simp))
    obtain ⟨hg_supp, hg_sub⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport ψ)
      fun _ hp ↦ spatialGrad_spaceTime_eq_zero_of_notMem_tsupport hp
    simp_rw [inner_add_left]
    rw [integral_add
      (integrableOn_inner_of_locallyIntegrableOn h₁.1 hg_cont hg_supp (hg_sub.trans hsub))
      (integrableOn_inner_of_locallyIntegrableOn h₂.1 hg_cont hg_supp (hg_sub.trans hsub)),
      h₁.2.2.1 ψ hψ hsupp hsub, h₂.2.2.1 ψ hψ hsupp hsub, add_zero]
  · obtain ⟨h1B, h1E⟩ := integrableOn_inner_deriv_and_curl_spaceTime h₁.1 h₁.2.1 hΨ hsupp hsub
    obtain ⟨h2B, h2E⟩ := integrableOn_inner_deriv_and_curl_spaceTime h₂.1 h₂.2.1 hΨ hsupp hsub
    have hi1 : IntegrableOn (fun p ↦ ⟪B₁ p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ -
        ⟪E₁ p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) Ω volume := h1B.sub h1E
    have hi2 : IntegrableOn (fun p ↦ ⟪B₂ p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ -
        ⟪E₂ p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) Ω volume := h2B.sub h2E
    have hsplit : (fun p ↦ ⟪B₁ p + B₂ p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ -
        ⟪E₁ p + E₂ p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) =
        fun p ↦ (⟪B₁ p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ -
          ⟪E₁ p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) +
          (⟪B₂ p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ -
          ⟪E₂ p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) := by
      ext p; simp only [inner_add_left]; ring
    rw [hsplit, integral_add hi1 hi2, h₁.2.2.2 Ψ hΨ hsupp hsub, h₂.2.2.2 Ψ hΨ hsupp hsub,
      add_zero]

/-- Real scalar multiplication preserves `IsDistGaussFaradayOn`. -/
theorem IsDistGaussFaradayOn.smul {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistGaussFaradayOn Ω B E) (c : ℝ) :
    IsDistGaussFaradayOn Ω (fun p ↦ c • B p) (fun p ↦ c • E p) :=
  ⟨h.1.smul c, h.2.1.smul c,
    fun ψ hψ hsupp hsub ↦ by
      simp_rw [real_inner_smul_left, integral_const_mul, h.2.2.1 ψ hψ hsupp hsub, mul_zero],
    fun Ψ hΨ hsupp hsub ↦ by
      simp_rw [real_inner_smul_left, ← mul_sub, integral_const_mul, h.2.2.2 Ψ hΨ hsupp hsub,
        mul_zero]⟩

/-- Negation preserves `IsDistGaussFaradayOn`. -/
theorem IsDistGaussFaradayOn.neg {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsDistGaussFaradayOn Ω B E) :
    IsDistGaussFaradayOn Ω (fun p ↦ -B p) (fun p ↦ -E p) := by simpa using h.smul (-1)

/-- Differences of distributional Gauss–Faraday pairs satisfy `IsDistGaussFaradayOn`. -/
theorem IsDistGaussFaradayOn.sub {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B₁ B₂ E₁ E₂ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsDistGaussFaradayOn Ω B₁ E₁) (h₂ : IsDistGaussFaradayOn Ω B₂ E₂) :
    IsDistGaussFaradayOn Ω (fun p ↦ B₁ p - B₂ p) (fun p ↦ E₁ p - E₂ p) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Time-independent lifting: if `B` is distributionally divergence-free and `E` is
distributionally curl-free on `Ω ⊆ ℝ³`, then `((x, t) ↦ B x, (x, t) ↦ E x)` satisfies the
distributional Gauss–Faraday system on `Ω × ℝ`. -/
theorem isDistGaussFaradayOn_comp_fst {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {B E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : IsDistDivFreeOn Ω B) (hE : IsDistCurlFreeOn Ω E) :
    IsDistGaussFaradayOn (Ω ×ˢ (univ : Set ℝ)) (fun p ↦ B p.1) (fun p ↦ E p.1) := by
  have hloc : ∀ {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      LocallyIntegrableOn u Ω volume →
      LocallyIntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ u p.1) (Ω ×ˢ univ) volume := by
    intro u hu p hp
    obtain ⟨s, hs_nhds, hs_int⟩ := hu p.1 hp.1
    refine ⟨s ×ˢ Icc (p.2 - 1) (p.2 + 1), ?_, ?_⟩
    · have hI : Icc (p.2 - 1) (p.2 + 1) ∈ 𝓝[(univ : Set ℝ)] p.2 := by
        rw [nhdsWithin_univ]; exact Icc_mem_nhds (by linarith) (by linarith)
      rw [nhdsWithin_prod_eq]; exact prod_mem_prod hs_nhds hI
    · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have _ : IsFiniteMeasure (volume.restrict (Icc (p.2 - 1) (p.2 + 1))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      exact hs_int.comp_fst (volume.restrict (Icc (p.2 - 1) (p.2 + 1)))
  have hB_loc := hloc hB.1; have hE_loc := hloc hE.1
  have hslice_supp : ∀ {F : Type} [Zero F] {f : EuclideanSpace ℝ (Fin 3) × ℝ → F},
      HasCompactSupport f → tsupport f ⊆ Ω ×ˢ (univ : Set ℝ) → ∀ t : ℝ,
      HasCompactSupport (fun x ↦ f (x, t)) ∧ tsupport (fun x ↦ f (x, t)) ⊆ Ω := by
    intro F _ f hf_supp hf_sub t
    let K : Set (EuclideanSpace ℝ (Fin 3)) := (fun x ↦ (x, t)) ⁻¹' tsupport f
    have hK_closed : IsClosed K :=
      (isClosed_tsupport f).preimage (continuous_id.prodMk continuous_const)
    have hK_cpt : IsCompact K :=
      (hf_supp.image continuous_fst).of_isClosed_subset hK_closed fun x hx ↦ ⟨(x, t), hx, rfl⟩
    have hsupp_sub : Function.support (fun x ↦ f (x, t)) ⊆ K := fun x hx ↦ subset_tsupport f hx
    exact ⟨HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp_sub,
      (closure_minimal hsupp_sub hK_closed).trans fun x hx ↦ (hf_sub hx).1⟩
  have hvol_prod : (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)).restrict
      (Ω ×ˢ (univ : Set ℝ)) = (volume.restrict Ω).prod volume := by
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  refine ⟨hB_loc, hE_loc, fun ψ hψ hsupp hsub ↦ ?_, fun Ψ hΨ hsupp hsub ↦ ?_⟩
  · have hg_cont := continuous_spatialGrad_spaceTime (hψ.of_le (by simp))
    obtain ⟨hg_supp, hg_sub⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport ψ)
      fun _ hp ↦ spatialGrad_spaceTime_eq_zero_of_notMem_tsupport hp
    have hint := integrableOn_inner_of_locallyIntegrableOn hB_loc hg_cont hg_supp
      (hg_sub.trans hsub)
    rw [IntegrableOn, hvol_prod] at hint
    rw [hvol_prod, integral_prod_symm _ hint]
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    obtain ⟨ht_supp, ht_sub⟩ := hslice_supp hsupp hsub t
    exact hB.2 (fun x ↦ ψ (x, t)) (hψ.comp (contDiff_id.prodMk contDiff_const)) ht_supp ht_sub
  · have h1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by simp)
    obtain ⟨hint1, hint2⟩ := integrableOn_inner_deriv_and_curl_spaceTime hB_loc hE_loc hΨ hsupp hsub
    rw [integral_sub hint1 hint2]
    have hterm1 : ∫ p in Ω ×ˢ (univ : Set ℝ), ⟪B p.1, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ = 0 := by
      rw [IntegrableOn, hvol_prod] at hint1
      rw [hvol_prod, integral_prod _ hint1]
      refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
      have hslice_t : ContDiff ℝ 1 (fun s : ℝ ↦ ⟪B x, Ψ (x, s)⟫_ℝ) :=
        (innerSL ℝ (B x)).contDiff.comp (h1.comp (contDiff_const.prodMk contDiff_id))
      have hsupp_t : HasCompactSupport (fun s : ℝ ↦ ⟪B x, Ψ (x, s)⟫_ℝ) := by
        let Kt : Set ℝ := (fun s ↦ (x, s)) ⁻¹' tsupport Ψ
        have hKt_closed : IsClosed Kt :=
          (isClosed_tsupport Ψ).preimage (continuous_const.prodMk continuous_id)
        have hKt_cpt : IsCompact Kt :=
          (hsupp.image continuous_snd).of_isClosed_subset hKt_closed fun s hs ↦ ⟨(x, s), hs, rfl⟩
        exact HasCompactSupport.of_support_subset_isCompact hKt_cpt fun s hs ↦
          subset_tsupport Ψ fun h0 ↦ hs (by simp [h0])
      have hderiv_eq : ∀ s : ℝ, ⟪B x, deriv (fun t ↦ Ψ (x, t)) s⟫_ℝ =
          fderiv ℝ (fun t : ℝ ↦ ⟪B x, Ψ (x, t)⟫_ℝ) s 1 := fun s ↦ by
        have hΨs : DifferentiableAt ℝ (fun t : ℝ ↦ Ψ (x, t)) s :=
          (h1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero s
        have hhd : HasDerivAt (fun t : ℝ ↦ ⟪B x, Ψ (x, t)⟫_ℝ)
            ⟪B x, deriv (fun t ↦ Ψ (x, t)) s⟫_ℝ s :=
          (innerSL ℝ (B x)).hasFDerivAt.comp_hasDerivAt s hΨs.hasDerivAt
        rw [hhd.hasFDerivAt.fderiv]
        simp
      simp_rw [hderiv_eq]
      exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hslice_t hsupp_t 1
    have hterm2 : ∫ p in Ω ×ˢ (univ : Set ℝ),
        ⟪E p.1, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ = 0 := by
      rw [IntegrableOn, hvol_prod] at hint2
      rw [hvol_prod, integral_prod_symm _ hint2]
      refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
      obtain ⟨ht_supp, ht_sub⟩ := hslice_supp hsupp hsub t
      exact hE.2 (fun x ↦ Ψ (x, t)) (hΨ.comp (contDiff_id.prodMk contDiff_const)) ht_supp ht_sub
    rw [hterm1, hterm2, sub_self]

end DistributionalPredicates

/-! ### 4. Classical $C^1$ Compatibility -/

section ClassicalCompatibility

private lemma setIntegral_sub_pairs {X : Type*} [MeasureSpace X] {Ω : Set X}
    {f₁ f₂ g₁ g₂ h₁ h₂ : X → ℝ}
    (hf₁ : IntegrableOn f₁ Ω volume) (hf₂ : IntegrableOn f₂ Ω volume)
    (hg₁ : IntegrableOn g₁ Ω volume) (hg₂ : IntegrableOn g₂ Ω volume)
    (hh₁ : IntegrableOn h₁ Ω volume) (hh₂ : IntegrableOn h₂ Ω volume) :
    (∫ x in Ω, (f₁ x - f₂ x) + ((g₁ x - g₂ x) + (h₁ x - h₂ x))) =
      ((∫ x in Ω, f₁ x) - ∫ x in Ω, f₂ x) +
        (((∫ x in Ω, g₁ x) - ∫ x in Ω, g₂ x) + ((∫ x in Ω, h₁ x) - ∫ x in Ω, h₂ x)) := by
  have hf : IntegrableOn (fun x ↦ f₁ x - f₂ x) Ω volume := hf₁.sub hf₂
  have hg : IntegrableOn (fun x ↦ g₁ x - g₂ x) Ω volume := hg₁.sub hg₂
  have hh : IntegrableOn (fun x ↦ h₁ x - h₂ x) Ω volume := hh₁.sub hh₂
  have hgh : IntegrableOn (fun x ↦ (g₁ x - g₂ x) + (h₁ x - h₂ x)) Ω volume := hg.add hh
  rw [integral_add hf hgh, integral_sub hf₁ hf₂, integral_add hg hh, integral_sub hg₁ hg₂,
    integral_sub hh₁ hh₂]

/-- Every classical $C^1$ divergence-free field on an open set `Ω ⊆ ℝ³` is distributionally
divergence-free on `Ω`. -/
theorem isDistDivFreeOn_of_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hB : ContDiffOn ℝ 1 B Ω)
    (hdiv : ∀ x ∈ Ω, spatialDiv B x = 0) : IsDistDivFreeOn Ω B := by
  refine ⟨hB.continuousOn.locallyIntegrableOn hΩ.measurableSet, fun ψ hψ hsupp hsub ↦ ?_⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hBi : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun x ↦ B x i) Ω := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hB
  have hint : ∀ i : Fin 3,
      IntegrableOn (fun x ↦ B x i * partialDeriv i ψ x) Ω volume ∧
      IntegrableOn (fun x ↦ ψ x * partialDeriv i (fun y ↦ B y i) x) Ω volume := fun i ↦
    integrableOn_mul_fderiv_of_contDiffOn hΩ (hBi i) hψ1 hsupp hsub (EuclideanSpace.single i 1)
  have hexpand : (fun x ↦ ⟪B x, spatialGrad ψ x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, B x i * partialDeriv i ψ x := by
    ext x; simp [PiLp.inner_apply, RCLike.inner_apply, spatialGrad_apply, mul_comm]
  rw [hexpand, integral_finsetSum _ fun i _ ↦ (hint i).1]
  have hibp : ∀ i : Fin 3,
      (∫ x in Ω, B x i * partialDeriv i ψ x) =
        -∫ x in Ω, ψ x * partialDeriv i (fun y ↦ B y i) x := fun i ↦
    setIntegral_mul_fderiv_eq_neg_of_contDiffOn hΩ (hBi i) hψ1 hsupp hsub
      (EuclideanSpace.single i 1)
  simp_rw [hibp, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ (hint i).2,
    ← Finset.mul_sum]
  have hzero : ∫ x in Ω, ψ x * ∑ i : Fin 3, partialDeriv i (fun y ↦ B y i) x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [← spatialDiv_apply, hdiv x hx, mul_zero]
  rw [hzero, neg_zero]

/-- Every classical $C^1$ curl-free field on an open set `Ω ⊆ ℝ³` is distributionally
curl-free on `Ω`. -/
theorem isDistCurlFreeOn_of_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hE : ContDiffOn ℝ 1 E Ω)
    (hcurl : ∀ x ∈ Ω, spatialCurl E x = 0) : IsDistCurlFreeOn Ω E := by
  refine ⟨hE.continuousOn.locallyIntegrableOn hΩ.measurableSet, fun Ψ hΨ hsupp hsub ↦ ?_⟩
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by simp)
  have hEi : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun x ↦ E x i) Ω := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hE
  have hΨj : ∀ j : Fin 3, ContDiff ℝ 1 (fun x ↦ Ψ x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hΨ1
  have hΨj_supp : ∀ j : Fin 3, HasCompactSupport (fun x ↦ Ψ x j) ∧
      tsupport (fun x ↦ Ψ x j) ⊆ Ω := fun j ↦
    ⟨hsupp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j)),
      (closure_minimal (s := Function.support (fun x ↦ Ψ x j))
        (fun x hx ↦ subset_tsupport Ψ fun h0 ↦ hx (by simp [h0]))
        (isClosed_tsupport Ψ)).trans hsub⟩
  have hint : ∀ (a b c : Fin 3),
      IntegrableOn (fun x ↦ E x a * partialDeriv b (fun y ↦ Ψ y c) x) Ω volume ∧
      IntegrableOn (fun x ↦ Ψ x c * partialDeriv b (fun y ↦ E y a) x) Ω volume := fun a b c ↦
    integrableOn_mul_fderiv_of_contDiffOn hΩ (hEi a) (hΨj c) (hΨj_supp c).1 (hΨj_supp c).2
      (EuclideanSpace.single b 1)
  have hibp : ∀ (a b c : Fin 3),
      (∫ x in Ω, E x a * partialDeriv b (fun y ↦ Ψ y c) x) =
        -∫ x in Ω, Ψ x c * partialDeriv b (fun y ↦ E y a) x := fun a b c ↦
    setIntegral_mul_fderiv_eq_neg_of_contDiffOn hΩ (hEi a) (hΨj c) (hΨj_supp c).1 (hΨj_supp c).2
      (EuclideanSpace.single b 1)
  have hexpand : (fun x ↦ ⟪E x, spatialCurl Ψ x⟫_ℝ) = fun x ↦
      (E x 0 * partialDeriv 1 (fun y ↦ Ψ y 2) x - E x 0 * partialDeriv 2 (fun y ↦ Ψ y 1) x) +
      ((E x 1 * partialDeriv 2 (fun y ↦ Ψ y 0) x - E x 1 * partialDeriv 0 (fun y ↦ Ψ y 2) x) +
       (E x 2 * partialDeriv 0 (fun y ↦ Ψ y 1) x - E x 2 * partialDeriv 1 (fun y ↦ Ψ y 0) x)) := by
    ext x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two]; ring
  have hcurl_int : ∫ x in Ω, ⟪spatialCurl E x, Ψ x⟫_ℝ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hcurl x hx]
  have hcurl_expand : (fun x ↦ ⟪spatialCurl E x, Ψ x⟫_ℝ) = fun x ↦
      (Ψ x 0 * partialDeriv 1 (fun y ↦ E y 2) x - Ψ x 0 * partialDeriv 2 (fun y ↦ E y 1) x) +
      ((Ψ x 1 * partialDeriv 2 (fun y ↦ E y 0) x - Ψ x 1 * partialDeriv 0 (fun y ↦ E y 2) x) +
       (Ψ x 2 * partialDeriv 0 (fun y ↦ E y 1) x - Ψ x 2 * partialDeriv 1 (fun y ↦ E y 0) x)) := by
    ext x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two]; ring
  rw [hexpand, setIntegral_sub_pairs (hint 0 1 2).1 (hint 0 2 1).1 (hint 1 2 0).1 (hint 1 0 2).1
    (hint 2 0 1).1 (hint 2 1 0).1,
    hibp 0 1 2, hibp 0 2 1, hibp 1 2 0, hibp 1 0 2, hibp 2 0 1, hibp 2 1 0]
  rw [hcurl_expand, setIntegral_sub_pairs (hint 2 1 0).2 (hint 1 2 0).2 (hint 0 2 1).2
    (hint 2 0 1).2 (hint 1 0 2).2 (hint 0 1 2).2] at hcurl_int
  linarith

/-- Every classical $C^1$ solution `(B, E)` of the Gauss–Faraday system on an open space-time
domain `Ω ⊆ ℝ³ × ℝ` satisfies the distributional Gauss–Faraday system on `Ω`. -/
theorem isDistGaussFaradayOn_of_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hΩ : IsOpen Ω)
    {B E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : ContDiffOn ℝ 1 B Ω) (hE : ContDiffOn ℝ 1 E Ω)
    (hgauss : ∀ p ∈ Ω, spatialDiv (fun x ↦ B (x, p.2)) p.1 = 0)
    (hfaraday : ∀ p ∈ Ω,
      deriv (fun s ↦ B (p.1, s)) p.2 + spatialCurl (fun x ↦ E (x, p.2)) p.1 = 0) :
    IsDistGaussFaradayOn Ω B E := by
  have _ := spaceTime_isAddHaarMeasure
  have hBi : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun p ↦ B p i) Ω := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hB
  have hEi : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun p ↦ E p i) Ω := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hE
  refine ⟨hB.continuousOn.locallyIntegrableOn hΩ.measurableSet,
    hE.continuousOn.locallyIntegrableOn hΩ.measurableSet,
    fun ψ hψ hsupp hsub ↦ ?_, fun Ψ hΨ hsupp hsub ↦ ?_⟩
  · have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hint : ∀ i : Fin 3,
        IntegrableOn (fun p ↦ B p i * fderiv ℝ ψ p (EuclideanSpace.single i 1, 0)) Ω volume ∧
        IntegrableOn (fun p ↦ ψ p * fderiv ℝ (fun q ↦ B q i) p (EuclideanSpace.single i 1, 0))
          Ω volume := fun i ↦
      integrableOn_mul_fderiv_of_contDiffOn hΩ (hBi i) hψ1 hsupp hsub (EuclideanSpace.single i 1, 0)
    have h_eq : ∀ p ∈ Ω, ⟪B p, spatialGrad (fun x ↦ ψ (x, p.2)) p.1⟫_ℝ =
        ∑ i : Fin 3, B p i * fderiv ℝ ψ p (EuclideanSpace.single i 1, 0) := fun p _ ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, spatialGrad_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [partialDeriv_spaceTime (hψ1.differentiable one_ne_zero p) i, mul_comm]
    rw [setIntegral_congr_fun hΩ.measurableSet h_eq, integral_finsetSum _ fun i _ ↦ (hint i).1]
    have hibp : ∀ i : Fin 3,
        (∫ p in Ω, B p i * fderiv ℝ ψ p (EuclideanSpace.single i 1, 0)) =
          -∫ p in Ω, ψ p * fderiv ℝ (fun q ↦ B q i) p (EuclideanSpace.single i 1, 0) := fun i ↦
      setIntegral_mul_fderiv_eq_neg_of_contDiffOn hΩ (hBi i) hψ1 hsupp hsub _
    simp_rw [hibp, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ (hint i).2]
    have hzero : ∫ p in Ω, ∑ i : Fin 3,
        ψ p * fderiv ℝ (fun q ↦ B q i) p (EuclideanSpace.single i 1, 0) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      have hdiv_eq : ∑ i : Fin 3,
          ψ p * fderiv ℝ (fun q ↦ B q i) p (EuclideanSpace.single i 1, 0) =
          ψ p * spatialDiv (fun x ↦ B (x, p.2)) p.1 := by
        rw [spatialDiv_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [partialDeriv_spaceTime
          (((hBi i).differentiableOn one_ne_zero p hp).differentiableAt (hΩ.mem_nhds hp)) i]
      rw [hdiv_eq, hgauss p hp, mul_zero]
    rw [hzero, neg_zero]
  · have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by simp)
    have hΨj : ∀ j : Fin 3, ContDiff ℝ 1 (fun p ↦ Ψ p j) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hΨ1
    have hΨj_supp : ∀ j : Fin 3, HasCompactSupport (fun p ↦ Ψ p j) ∧
        tsupport (fun p ↦ Ψ p j) ⊆ Ω := fun j ↦
      ⟨hsupp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j)),
        (closure_minimal (s := Function.support (fun p ↦ Ψ p j))
          (fun p hp ↦ subset_tsupport Ψ fun h0 ↦ hp (by simp [h0]))
          (isClosed_tsupport Ψ)).trans hsub⟩
    have hibpB : ∀ j : Fin 3,
        (∫ p in Ω, B p j * fderiv ℝ (fun q ↦ Ψ q j) p (0, 1)) =
          -∫ p in Ω, Ψ p j * fderiv ℝ (fun q ↦ B q j) p (0, 1) := fun j ↦
      setIntegral_mul_fderiv_eq_neg_of_contDiffOn hΩ (hBi j) (hΨj j)
        (hΨj_supp j).1 (hΨj_supp j).2 (0, 1)
    have hibpE : ∀ (a b c : Fin 3),
        (∫ p in Ω, E p a * fderiv ℝ (fun q ↦ Ψ q c) p (EuclideanSpace.single b 1, 0)) =
          -∫ p in Ω, Ψ p c * fderiv ℝ (fun q ↦ E q a) p (EuclideanSpace.single b 1, 0) :=
      fun a b c ↦ setIntegral_mul_fderiv_eq_neg_of_contDiffOn hΩ (hEi a) (hΨj c)
        (hΨj_supp c).1 (hΨj_supp c).2 (EuclideanSpace.single b 1, 0)
    have hdt_Ψ : ∀ (p : EuclideanSpace ℝ (Fin 3) × ℝ) (j : Fin 3),
        deriv (fun s ↦ Ψ (p.1, s)) p.2 j = fderiv ℝ (fun q ↦ Ψ q j) p (0, 1) := fun p j ↦ by
      rw [deriv_spaceTime (hΨ1.differentiable one_ne_zero p),
        fderiv_coord_apply (hΨ1.differentiable one_ne_zero p)]
    have hpd_Ψ : ∀ (p : EuclideanSpace ℝ (Fin 3) × ℝ) (b c : Fin 3),
        partialDeriv b (fun x ↦ Ψ (x, p.2) c) p.1 =
          fderiv ℝ (fun q ↦ Ψ q c) p (EuclideanSpace.single b 1, 0) := fun p b c ↦
      partialDeriv_spaceTime ((hΨj c).differentiable one_ne_zero p) b
    have hB_int : ∀ j : Fin 3,
        IntegrableOn (fun p ↦ B p j * fderiv ℝ (fun q ↦ Ψ q j) p (0, 1)) Ω volume ∧
        IntegrableOn (fun p ↦ Ψ p j * fderiv ℝ (fun q ↦ B q j) p (0, 1)) Ω volume := fun j ↦
      integrableOn_mul_fderiv_of_contDiffOn hΩ (hBi j) (hΨj j)
        (hΨj_supp j).1 (hΨj_supp j).2 (0, 1)
    have hE_int : ∀ (a b c : Fin 3),
        IntegrableOn (fun p ↦ E p a * fderiv ℝ (fun q ↦ Ψ q c) p (EuclideanSpace.single b 1, 0))
          Ω volume ∧
        IntegrableOn (fun p ↦ Ψ p c * fderiv ℝ (fun q ↦ E q a) p (EuclideanSpace.single b 1, 0))
          Ω volume := fun a b c ↦
      integrableOn_mul_fderiv_of_contDiffOn hΩ (hEi a) (hΨj c)
        (hΨj_supp c).1 (hΨj_supp c).2 (EuclideanSpace.single b 1, 0)
    have hLHS1 : (fun p ↦ ⟪B p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ) =
        fun p ↦ ∑ j : Fin 3, B p j * fderiv ℝ (fun q ↦ Ψ q j) p (0, 1) := by
      ext p; simp [PiLp.inner_apply, RCLike.inner_apply, hdt_Ψ, mul_comm]
    have hLHS2 : (fun p ↦ ⟪E p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) = fun p ↦
        (E p 0 * fderiv ℝ (fun q ↦ Ψ q 2) p (EuclideanSpace.single 1 1, 0) -
          E p 0 * fderiv ℝ (fun q ↦ Ψ q 1) p (EuclideanSpace.single 2 1, 0)) +
        ((E p 1 * fderiv ℝ (fun q ↦ Ψ q 0) p (EuclideanSpace.single 2 1, 0) -
          E p 1 * fderiv ℝ (fun q ↦ Ψ q 2) p (EuclideanSpace.single 0 1, 0)) +
         (E p 2 * fderiv ℝ (fun q ↦ Ψ q 1) p (EuclideanSpace.single 0 1, 0) -
          E p 2 * fderiv ℝ (fun q ↦ Ψ q 0) p (EuclideanSpace.single 1 1, 0))) := by
      ext p
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two, hpd_Ψ]; ring
    have hI1 : IntegrableOn (fun p ↦ ⟪B p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ) Ω volume :=
      hLHS1 ▸ integrable_finsetSum _ fun j _ ↦ (hB_int j).1
    have hI2 : IntegrableOn (fun p ↦ ⟪E p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) Ω volume :=
      hLHS2 ▸ (((hE_int 0 1 2).1.sub (hE_int 0 2 1).1).add
        (((hE_int 1 2 0).1.sub (hE_int 1 0 2).1).add ((hE_int 2 0 1).1.sub (hE_int 2 1 0).1)))
    have hRHS_zero : ∫ p in Ω,
        ((∑ j : Fin 3, Ψ p j * fderiv ℝ (fun q ↦ B q j) p (0, 1)) +
         ((Ψ p 0 * fderiv ℝ (fun q ↦ E q 2) p (EuclideanSpace.single 1 1, 0) -
           Ψ p 0 * fderiv ℝ (fun q ↦ E q 1) p (EuclideanSpace.single 2 1, 0)) +
          ((Ψ p 1 * fderiv ℝ (fun q ↦ E q 0) p (EuclideanSpace.single 2 1, 0) -
            Ψ p 1 * fderiv ℝ (fun q ↦ E q 2) p (EuclideanSpace.single 0 1, 0)) +
           (Ψ p 2 * fderiv ℝ (fun q ↦ E q 1) p (EuclideanSpace.single 0 1, 0) -
            Ψ p 2 * fderiv ℝ (fun q ↦ E q 0) p (EuclideanSpace.single 1 1, 0))))) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      have hBp : DifferentiableAt ℝ B p :=
        (hB.differentiableOn one_ne_zero p hp).differentiableAt (hΩ.mem_nhds hp)
      have hdt_B : ∀ j : Fin 3,
          deriv (fun s ↦ B (p.1, s)) p.2 j = fderiv ℝ (fun q ↦ B q j) p (0, 1) := fun j ↦ by
        rw [deriv_spaceTime hBp, fderiv_coord_apply hBp]
      have hpd_E : ∀ (a b : Fin 3),
          partialDeriv b (fun x ↦ E (x, p.2) a) p.1 =
            fderiv ℝ (fun q ↦ E q a) p (EuclideanSpace.single b 1, 0) := fun a b ↦
        partialDeriv_spaceTime
          (((hEi a).differentiableOn one_ne_zero p hp).differentiableAt (hΩ.mem_nhds hp)) b
      have hinner : ⟪deriv (fun s ↦ B (p.1, s)) p.2 + spatialCurl (fun x ↦ E (x, p.2)) p.1,
          Ψ p⟫_ℝ = 0 := by rw [hfaraday p hp, inner_zero_left]
      simp only [PiLp.inner_apply, PiLp.add_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, hdt_B, spatialCurl_apply_zero, spatialCurl_apply_one,
        spatialCurl_apply_two, hpd_E] at hinner
      simp only [Fin.sum_univ_three]; linarith
    have hRHS_E_int : IntegrableOn (fun p ↦
        (Ψ p 0 * fderiv ℝ (fun q ↦ E q 2) p (EuclideanSpace.single 1 1, 0) -
          Ψ p 0 * fderiv ℝ (fun q ↦ E q 1) p (EuclideanSpace.single 2 1, 0)) +
        ((Ψ p 1 * fderiv ℝ (fun q ↦ E q 0) p (EuclideanSpace.single 2 1, 0) -
          Ψ p 1 * fderiv ℝ (fun q ↦ E q 2) p (EuclideanSpace.single 0 1, 0)) +
         (Ψ p 2 * fderiv ℝ (fun q ↦ E q 1) p (EuclideanSpace.single 0 1, 0) -
          Ψ p 2 * fderiv ℝ (fun q ↦ E q 0) p (EuclideanSpace.single 1 1, 0)))) Ω volume :=
      ((hE_int 2 1 0).2.sub (hE_int 1 2 0).2).add
        (((hE_int 0 2 1).2.sub (hE_int 2 0 1).2).add ((hE_int 1 0 2).2.sub (hE_int 0 1 2).2))
    rw [integral_sub hI1 hI2, hLHS1, hLHS2, integral_finsetSum _ fun j _ ↦ (hB_int j).1,
      setIntegral_sub_pairs (hE_int 0 1 2).1 (hE_int 0 2 1).1 (hE_int 1 2 0).1 (hE_int 1 0 2).1
        (hE_int 2 0 1).1 (hE_int 2 1 0).1]
    simp_rw [hibpB, hibpE, Fin.sum_univ_three]
    rw [integral_add (integrable_finsetSum _ fun j _ ↦ (hB_int j).2) hRHS_E_int,
      integral_finsetSum _ fun j _ ↦ (hB_int j).2,
      setIntegral_sub_pairs (hE_int 2 1 0).2 (hE_int 1 2 0).2 (hE_int 0 2 1).2 (hE_int 2 0 1).2
        (hE_int 1 0 2).2 (hE_int 0 1 2).2] at hRHS_zero
    simp only [Fin.sum_univ_three] at hRHS_zero; linarith

end ClassicalCompatibility

/-! ### 5. Weak-$*$ $L^\infty$ Closure of Distributional Solutions -/

section WeakStarClosure

/-- Pairing a weakly-$*$ $L^\infty$-convergent sequence of 3D vector fields against any
`L¹(Ω; ℝ³)` vector test field passes to the limit. -/
theorem TendstoWeakStarLInf.tendsto_integral_inner {X : Type*} [MeasureSpace X]
    [SigmaFinite (volume (α := X))] {Ω : Set X}
    {u : ℕ → X → EuclideanSpace ℝ (Fin 3)} {u₀ Φ : X → EuclideanSpace ℝ (Fin 3)}
    (h : TendstoWeakStarLInf Ω u u₀) (hΦ : IntegrableOn Φ Ω volume) :
    Tendsto (fun n : ℕ ↦ ∫ x in Ω, ⟪u n x, Φ x⟫_ℝ) atTop
      (𝓝 (∫ x in Ω, ⟪u₀ x, Φ x⟫_ℝ)) := by
  have hΦi : ∀ i : Fin 3, IntegrableOn (fun x ↦ Φ x i) Ω volume := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hΦ
  have hcomp : ∀ i : Fin 3,
      Tendsto (fun n : ℕ ↦ ∫ x in Ω, Φ x i * u n x i) atTop
        (𝓝 (∫ x in Ω, Φ x i * u₀ x i)) := fun i ↦ by
    simpa only [smul_eq_mul, PiLp.proj_apply] using
      (h.comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i)).2.2.2 (fun x ↦ Φ x i) (hΦi i)
  have hsum_n : ∀ n : ℕ, (∫ x in Ω, ⟪u n x, Φ x⟫_ℝ) =
      ∑ i : Fin 3, ∫ x in Ω, Φ x i * u n x i := fun n ↦ by
    have hci : ∀ i : Fin 3, IntegrableOn (fun x ↦ Φ x i * u n x i) Ω volume := fun i ↦ by
      simpa only [smul_eq_mul, PiLp.proj_apply] using
        ((h.comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i)).integrableOn_smul (hΦi i)).1 n
    rw [← integral_finsetSum _ fun i _ ↦ hci i]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm])
  have hsum_0 : (∫ x in Ω, ⟪u₀ x, Φ x⟫_ℝ) = ∑ i : Fin 3, ∫ x in Ω, Φ x i * u₀ x i := by
    have hci : ∀ i : Fin 3, IntegrableOn (fun x ↦ Φ x i * u₀ x i) Ω volume := fun i ↦ by
      simpa only [smul_eq_mul, PiLp.proj_apply] using
        ((h.comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i)).integrableOn_smul (hΦi i)).2
    rw [← integral_finsetSum _ fun i _ ↦ hci i]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm])
  simp_rw [hsum_n, hsum_0]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ hcomp i

/-- Weak-$*$ $L^\infty$ limits of distributionally divergence-free 3D fields are distributionally
divergence-free. -/
theorem TendstoWeakStarLInf.isDistDivFreeOn {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {B : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {B₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hconv : TendstoWeakStarLInf Ω B B₀) (hdiv : ∀ n : ℕ, IsDistDivFreeOn Ω (B n)) :
    IsDistDivFreeOn Ω B₀ := by
  refine ⟨hconv.locallyIntegrableOn, fun ψ hψ hsupp hsub ↦ ?_⟩
  obtain ⟨hg_supp, _⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport ψ)
    fun _ hx ↦ spatialGrad_eq_zero_of_notMem_tsupport hx
  have htend := hconv.tendsto_integral_inner
    ((continuous_spatialGrad_of_contDiff (hψ.of_le (by simp))).integrable_of_hasCompactSupport
      hg_supp).integrableOn
  rw [show (fun n : ℕ ↦ ∫ x in Ω, ⟪B n x, spatialGrad ψ x⟫_ℝ) = fun _ ↦ 0 from
    funext fun n ↦ (hdiv n).2 ψ hψ hsupp hsub] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Weak-$*$ $L^\infty$ limits of distributionally curl-free 3D fields are distributionally
curl-free. -/
theorem TendstoWeakStarLInf.isDistCurlFreeOn {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {E : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hconv : TendstoWeakStarLInf Ω E E₀) (hcurl : ∀ n : ℕ, IsDistCurlFreeOn Ω (E n)) :
    IsDistCurlFreeOn Ω E₀ := by
  refine ⟨hconv.locallyIntegrableOn, fun Ψ hΨ hsupp hsub ↦ ?_⟩
  obtain ⟨hc_supp, _⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport Ψ)
    fun _ hx ↦ spatialCurl_eq_zero_of_notMem_tsupport hx
  have htend := hconv.tendsto_integral_inner
    ((continuous_spatialCurl_of_contDiff (hΨ.of_le (by simp))).integrable_of_hasCompactSupport
      hc_supp).integrableOn
  rw [show (fun n : ℕ ↦ ∫ x in Ω, ⟪E n x, spatialCurl Ψ x⟫_ℝ) = fun _ ↦ 0 from
    funext fun n ↦ (hcurl n).2 Ψ hΨ hsupp hsub] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Weak-$*$ $L^\infty$ limits of distributional Gauss–Faraday solutions satisfy the
distributional Gauss–Faraday system. -/
theorem TendstoWeakStarLInf.isDistGaussFaradayOn {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B E : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {B₀ E₀ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : TendstoWeakStarLInf Ω B B₀) (hE : TendstoWeakStarLInf Ω E E₀)
    (hgf : ∀ n : ℕ, IsDistGaussFaradayOn Ω (B n) (E n)) :
    IsDistGaussFaradayOn Ω B₀ E₀ := by
  refine ⟨hB.locallyIntegrableOn, hE.locallyIntegrableOn,
    fun ψ hψ hsupp hsub ↦ ?_, fun Ψ hΨ hsupp hsub ↦ ?_⟩
  · obtain ⟨hg_supp, _⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport ψ)
      fun _ hp ↦ spatialGrad_spaceTime_eq_zero_of_notMem_tsupport hp
    have htend := hB.tendsto_integral_inner
      ((continuous_spatialGrad_spaceTime (hψ.of_le (by simp))).integrable_of_hasCompactSupport
        hg_supp).integrableOn
    rw [show (fun n : ℕ ↦ ∫ p in Ω, ⟪B n p, spatialGrad (fun x ↦ ψ (x, p.2)) p.1⟫_ℝ) =
        fun _ ↦ 0 from funext fun n ↦ (hgf n).2.2.1 ψ hψ hsupp hsub] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  · have h1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by simp)
    obtain ⟨hd_supp, _⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport Ψ)
      fun _ hp ↦ deriv_spaceTime_eq_zero_of_notMem_tsupport hp
    obtain ⟨hc_supp, _⟩ := hasCompactSupport_of_vanish_off hsupp (isClosed_tsupport Ψ)
      fun _ hp ↦ spatialCurl_spaceTime_eq_zero_of_notMem_tsupport hp
    have htend := (hB.tendsto_integral_inner
        ((continuous_deriv_spaceTime h1).integrable_of_hasCompactSupport hd_supp).integrableOn).sub
      (hE.tendsto_integral_inner
        ((continuous_spatialCurl_spaceTime h1).integrable_of_hasCompactSupport
          hc_supp).integrableOn)
    have hsub_n : ∀ n : ℕ,
        (∫ p in Ω, ⟪B n p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ) -
          (∫ p in Ω, ⟪E n p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ) = 0 := fun n ↦ by
      obtain ⟨h1n, h2n⟩ :=
        integrableOn_inner_deriv_and_curl_spaceTime (hgf n).1 (hgf n).2.1 hΨ hsupp hsub
      rw [← integral_sub h1n h2n]
      exact (hgf n).2.2.2 Ψ hΨ hsupp hsub
    obtain ⟨h10, h20⟩ := integrableOn_inner_deriv_and_curl_spaceTime
      hB.locallyIntegrableOn hE.locallyIntegrableOn hΨ hsupp hsub
    rw [integral_sub h10 h20]
    rw [show (fun n : ℕ ↦ (∫ p in Ω, ⟪B n p, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ) -
        (∫ p in Ω, ⟪E n p, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ)) = fun _ ↦ 0 from
      funext hsub_n] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds

end WeakStarClosure

/-! ### 6. Plane-Wave and Oscillating Laminate Distributional Solutions -/

section PlaneWaveSolutions

private lemma integral_spaceTime_planeWave_fderiv_eq_zero {f : ℝ → ℝ} {C : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ s : ℝ, |f s| ≤ C)
    {ξx : EuclideanSpace ℝ (Fin 3)} {ξt : ℝ} {w : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hwξ : ⟪w.1, ξx⟫_ℝ + w.2 * ξt = 0)
    {g : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, f (⟪p.1, ξx⟫_ℝ + p.2 * ξt) * fderiv ℝ g p w = 0 := by
  let e := spaceTime3EquivEuclid4
  let g₄ : EuclideanSpace ℝ (Fin 4) → ℝ := g ∘ e.symm
  have h4 := integral_planeWave_fderiv_eq_zero hf_meas hf_bdd
    (show ⟪e w, e (ξx, ξt)⟫_ℝ = 0 by rwa [inner_spaceTime3EquivEuclid4])
    (hg.comp e.symm.contDiff) (hgc.comp_homeomorph e.symm.toHomeomorph)
  have hfderiv_eq : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      fderiv ℝ g₄ (e p) (e w) = fderiv ℝ g p w := fun p ↦ by
    have hcomp : HasFDerivAt g₄
        ((fderiv ℝ g (e.symm (e p))).comp e.symm.toContinuousLinearMap) (e p) :=
      ((hg.differentiable one_ne_zero _).hasFDerivAt).comp (e p) e.symm.hasFDerivAt
    rw [hcomp.fderiv]; simp [e]
  have htrans := measurePreserving_spaceTime3EquivEuclid4.integral_comp
    e.toHomeomorph.measurableEmbedding (fun y : EuclideanSpace ℝ (Fin 4) ↦
      f ⟪y, e (ξx, ξt)⟫_ℝ * fderiv ℝ g₄ y (e w))
  rw [h4] at htrans
  refine Eq.trans ?_ htrans
  congr 1; ext p; rw [inner_spaceTime3EquivEuclid4, hfderiv_eq]

/-- Bounded measurable plane waves `x ↦ f ⟪x, ξ⟫_ℝ • Bbar` with `⟪Bbar, ξ⟫_ℝ = 0` are
distributionally divergence-free on every domain `Ω ⊆ ℝ³`. -/
theorem isDistDivFreeOn_planeWave {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {f : ℝ → ℝ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ s : ℝ, |f s| ≤ C)
    {Bbar ξ : EuclideanSpace ℝ (Fin 3)} (hBξ : ⟪Bbar, ξ⟫_ℝ = 0) :
    IsDistDivFreeOn Ω (fun x ↦ f ⟪x, ξ⟫_ℝ • Bbar) := by
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ f ⟪x, ξ⟫_ℝ • Bbar :=
    (hf_meas.comp (continuous_id.inner continuous_const).measurable).smul_const Bbar
  refine ⟨locallyIntegrableOn_of_measurable_bounded hmeas.aestronglyMeasurable
      (C := max C 0 * ‖Bbar‖) (fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hf_bdd _).trans (le_max_left C 0)) (norm_nonneg _)),
    fun ψ hψ hsupp hsub ↦ ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    simp [spatialGrad_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hsub hmem))])]
  simp_rw [real_inner_smul_left, inner_spatialGrad_eq_fderiv Bbar]
  exact integral_planeWave_fderiv_eq_zero hf_meas hf_bdd hBξ (hψ.of_le (by simp)) hsupp

private lemma inner_crossVec3_single_eq_crossVec3_coord
    (Ebar ξ : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    ⟪crossVec3 Ebar (EuclideanSpace.single j 1), ξ⟫_ℝ = crossVec3 ξ Ebar j := by
  fin_cases j <;>
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
      PiLp.single_apply, Fin.isValue] <;> norm_num <;> ring

/-- Bounded measurable plane waves `x ↦ f ⟪x, ξ⟫_ℝ • Ebar` with `ξ × Ebar = 0` are
distributionally curl-free on every domain `Ω ⊆ ℝ³`. -/
theorem isDistCurlFreeOn_planeWave {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {f : ℝ → ℝ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ s : ℝ, |f s| ≤ C)
    {Ebar ξ : EuclideanSpace ℝ (Fin 3)} (hEξ : crossVec3 ξ Ebar = 0) :
    IsDistCurlFreeOn Ω (fun x ↦ f ⟪x, ξ⟫_ℝ • Ebar) := by
  have hf_comp : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ f ⟪x, ξ⟫_ℝ :=
    hf_meas.comp (continuous_id.inner continuous_const).measurable
  refine ⟨locallyIntegrableOn_of_measurable_bounded (hf_comp.smul_const Ebar).aestronglyMeasurable
      (C := max C 0 * ‖Ebar‖) (fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hf_bdd _).trans (le_max_left C 0)) (norm_nonneg _)),
    fun Ψ hΨ hsupp hsub ↦ ?_⟩
  have h1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by simp)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    simp [spatialCurl_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hsub hmem))])]
  simp_rw [real_inner_smul_left, inner_spatialCurl_eq_sum_fderiv Ebar, mul_neg, Finset.mul_sum]
  rw [integral_neg, integral_finsetSum]
  · simp only [neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have horth : ⟪crossVec3 Ebar (EuclideanSpace.single j 1), ξ⟫_ℝ = 0 := by
      rw [inner_crossVec3_single_eq_crossVec3_coord, hEξ]; rfl
    exact integral_planeWave_fderiv_eq_zero hf_meas hf_bdd horth
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp h1)
      (hsupp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j)))
  · intro j _
    have hint_j := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp h1)
      (hsupp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j)))
      (crossVec3 Ebar (EuclideanSpace.single j 1))
    refine (hint_j.norm.const_mul (max C 0)).mono'
      (hf_comp.aestronglyMeasurable.mul hint_j.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hf_bdd _).trans (le_max_left C 0)) (abs_nonneg _)

/-- Bounded measurable space-time plane waves solving the algebraic Gauss–Faraday wave-cone
relations (`⟪Bbar, ξx⟫_ℝ = 0` and `ξt • Bbar + ξx × Ebar = 0`) solve the distributional
Gauss–Faraday system on every space-time domain `Ω ⊆ ℝ³ × ℝ`. -/
theorem isDistGaussFaradayOn_planeWave {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : ℝ → ℝ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ s : ℝ, |f s| ≤ C)
    {Bbar Ebar ξx : EuclideanSpace ℝ (Fin 3)} {ξt : ℝ}
    (hgauss : ⟪Bbar, ξx⟫_ℝ = 0) (hfaraday : ξt • Bbar + crossVec3 ξx Ebar = 0) :
    IsDistGaussFaradayOn Ω
      (fun p ↦ f (⟪p.1, ξx⟫_ℝ + p.2 * ξt) • Bbar)
      (fun p ↦ f (⟪p.1, ξx⟫_ℝ + p.2 * ξt) • Ebar) := by
  have _ := spaceTime_isAddHaarMeasure
  have hphase : Measurable fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f (⟪p.1, ξx⟫_ℝ + p.2 * ξt) :=
    hf_meas.comp (((continuous_fst.inner continuous_const).add
      (continuous_snd.mul continuous_const)).measurable)
  have hloc : ∀ v : EuclideanSpace ℝ (Fin 3),
      LocallyIntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        f (⟪p.1, ξx⟫_ℝ + p.2 * ξt) • v) Ω volume := fun v ↦
    locallyIntegrableOn_of_measurable_bounded (hphase.smul_const v).aestronglyMeasurable
      (C := max C 0 * ‖v‖) fun p ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hf_bdd _).trans (le_max_left C 0)) (norm_nonneg _)
  refine ⟨hloc Bbar, hloc Ebar, fun ψ hψ hsupp hsub ↦ ?_, fun Ψ hΨ hsupp hsub ↦ ?_⟩
  · have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
      simp [spatialGrad_spaceTime_eq_zero_of_notMem_tsupport (fun hmem ↦ hp (hsub hmem))])]
    simp_rw [real_inner_smul_left,
      inner_spatialGrad_spaceTime (h1.differentiable one_ne_zero _) Bbar]
    exact integral_spaceTime_planeWave_fderiv_eq_zero hf_meas hf_bdd
      (w := (Bbar, 0)) (by simpa using hgauss) h1 hsupp
  · have h1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by simp)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ by
      simp [deriv_spaceTime_eq_zero_of_notMem_tsupport (fun hmem ↦ hp (hsub hmem)),
        spatialCurl_spaceTime_eq_zero_of_notMem_tsupport (fun hmem ↦ hp (hsub hmem))])]
    have hexpand : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ,
        ⟪f (⟪p.1, ξx⟫_ℝ + p.2 * ξt) • Bbar, deriv (fun s ↦ Ψ (p.1, s)) p.2⟫_ℝ -
          ⟪f (⟪p.1, ξx⟫_ℝ + p.2 * ξt) • Ebar, spatialCurl (fun x ↦ Ψ (x, p.2)) p.1⟫_ℝ =
          ∑ j : Fin 3, f (⟪p.1, ξx⟫_ℝ + p.2 * ξt) *
            fderiv ℝ (fun q ↦ Ψ q j) p (crossVec3 Ebar (EuclideanSpace.single j 1), Bbar j) := by
      intro p
      rw [real_inner_smul_left, real_inner_smul_left, ← mul_sub,
        inner_deriv_sub_inner_spatialCurl_spaceTime (h1.differentiable one_ne_zero p) Bbar Ebar,
        Finset.mul_sum]
    simp_rw [hexpand]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have horth : ⟪crossVec3 Ebar (EuclideanSpace.single j 1), ξx⟫_ℝ + Bbar j * ξt = 0 := by
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) hfaraday
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hcoord
        rw [inner_crossVec3_single_eq_crossVec3_coord]; linarith
      exact integral_spaceTime_planeWave_fderiv_eq_zero hf_meas hf_bdd horth
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp h1)
        (hsupp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j)))
    · intro j _
      have hint_j := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp h1)
        (hsupp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) j)))
        (crossVec3 Ebar (EuclideanSpace.single j 1), Bbar j)
      refine (hint_j.norm.const_mul (max C 0)).mono'
        (hphase.aestronglyMeasurable.mul hint_j.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hf_bdd _).trans (le_max_left C 0)) (abs_nonneg _)

private lemma abs_laminateStep_le_general (lam s : ℝ) :
    |laminateStep lam s| ≤ max |1 - lam| |lam| := by
  rw [laminateStep_def]; split_ifs
  · exact le_max_left _ _
  · rw [abs_neg]; exact le_max_right _ _

/-- Every oscillating 3D `laminatePlaneWave` whose jump `B₁ - B₂` is orthogonal to `ξ` is
distributionally divergence-free on `Ω`. -/
theorem isDistDivFreeOn_laminatePlaneWave {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {B₁ B₂ ξ : EuclideanSpace ℝ (Fin 3)} (hBξ : ⟪B₁ - B₂, ξ⟫_ℝ = 0) (lam : ℝ) (n : ℕ) :
    IsDistDivFreeOn Ω (laminatePlaneWave B₁ B₂ lam ξ n) := by
  have hconst := isDistDivFreeOn_const Ω (lam • B₁ + (1 - lam) • B₂)
  have hwave := isDistDivFreeOn_planeWave (Ω := Ω)
    (f := fun s ↦ laminateStep lam (((n : ℝ) + 1) * s))
    ((measurable_laminateStep lam).comp (measurable_const.mul measurable_id))
    (fun s ↦ abs_laminateStep_le_general lam _) hBξ
  simpa only [laminatePlaneWave_def] using hconst.add hwave

/-- Every oscillating 3D `laminatePlaneWave` whose jump `E₁ - E₂` satisfies `ξ × (E₁ - E₂) = 0`
is distributionally curl-free on `Ω`. -/
theorem isDistCurlFreeOn_laminatePlaneWave {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {E₁ E₂ ξ : EuclideanSpace ℝ (Fin 3)} (hEξ : crossVec3 ξ (E₁ - E₂) = 0) (lam : ℝ) (n : ℕ) :
    IsDistCurlFreeOn Ω (laminatePlaneWave E₁ E₂ lam ξ n) := by
  have hconst := isDistCurlFreeOn_const Ω (lam • E₁ + (1 - lam) • E₂)
  have hwave := isDistCurlFreeOn_planeWave (Ω := Ω)
    (f := fun s ↦ laminateStep lam (((n : ℝ) + 1) * s))
    ((measurable_laminateStep lam).comp (measurable_const.mul measurable_id))
    (fun s ↦ abs_laminateStep_le_general lam _) hEξ
  simpa only [laminatePlaneWave_def] using hconst.add hwave

/-- Every oscillating 4D space-time `laminatePlaneWave` pair (pulled back via
`spaceTime3EquivEuclid4`) whose jump `(B₁ - B₂, E₁ - E₂)` satisfies the Gauss–Faraday wave-cone
relations solves the distributional Gauss–Faraday system on `Ω ⊆ ℝ³ × ℝ`. -/
theorem isDistGaussFaradayOn_laminatePlaneWave {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B₁ B₂ E₁ E₂ ξx : EuclideanSpace ℝ (Fin 3)} {ξt : ℝ}
    (hgauss : ⟪B₁ - B₂, ξx⟫_ℝ = 0)
    (hfaraday : ξt • (B₁ - B₂) + crossVec3 ξx (E₁ - E₂) = 0) (lam : ℝ) (n : ℕ) :
    IsDistGaussFaradayOn Ω
      (fun p ↦ laminatePlaneWave B₁ B₂ lam (spaceTime3EquivEuclid4 (ξx, ξt)) n
        (spaceTime3EquivEuclid4 p))
      (fun p ↦ laminatePlaneWave E₁ E₂ lam (spaceTime3EquivEuclid4 (ξx, ξt)) n
        (spaceTime3EquivEuclid4 p)) := by
  have hconst := isDistGaussFaradayOn_const Ω
    (lam • B₁ + (1 - lam) • B₂) (lam • E₁ + (1 - lam) • E₂)
  have hwave := isDistGaussFaradayOn_planeWave (Ω := Ω)
    (f := fun s ↦ laminateStep lam (((n : ℝ) + 1) * s))
    ((measurable_laminateStep lam).comp (measurable_const.mul measurable_id))
    (fun s ↦ abs_laminateStep_le_general lam _) hgauss hfaraday
  simpa only [laminatePlaneWave_apply, inner_spaceTime3EquivEuclid4] using hconst.add hwave

end PlaneWaveSolutions

end PaperLib.CompensatedCompactness
