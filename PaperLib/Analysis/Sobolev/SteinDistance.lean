/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SteinProfile

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stein's Smooth Regularized Vertical Distance on a Lipschitz Hypograph

This module constructs Stein's smooth regularized vertical distance `steinRegDist φ M` on the
hypograph `hypograph φ = {y ∈ ℝ^{d+1} | y_d < φ(y')}` of an `M`-Lipschitz boundary profile
`φ : ℝ^d → ℝ` (`M : ℝ≥0`) in arbitrary dimension `d : ℕ`:

1. Using `steinRegProfile φ` from `PaperLib.Analysis.Sobolev.SteinProfile`, we define
   `Θ(x', t) = (x', steinRegProfile φ (x', t) - A(M) · t)` on `upperHalf d` with
   `A(M) = (C_vert + 2) M + 1`.
2. We prove `Θ : upperHalf d → hypograph φ` is a global bijection with invertible lower-triangular
   Fréchet derivative everywhere, and deduce `ContDiffOn ℝ ∞ Θ⁻¹ (hypograph φ)` via Mathlib's
   inverse function theorem (`ContDiffAt.to_localInverse`).
3. Scaling the last coordinate `steinRegDist φ M y := c₀(M) · (Θ⁻¹ y)_d` yields positivity,
   uniform two-sided comparability `2(φ(y') - y_d) ≤ δ*(y) ≤ C(d, M)(φ(y') - y_d)`, `C^∞`
   regularity, vertical slope bound `∂_d δ*(y) ≤ -2`, and uniform weighted higher-order derivative
   bounds `|∂^α δ*(y)| ≤ C(d, M, α) · δ*(y)^(1 - |α|)`.

## Main declarations

* `PaperLib.Analysis.Sobolev.hypograph`, `PaperLib.Analysis.Sobolev.steinRegDist`.
* `PaperLib.Analysis.Sobolev.steinRegDist_pos`,
  `PaperLib.Analysis.Sobolev.two_mul_sub_le_steinRegDist`,
  `PaperLib.Analysis.Sobolev.steinRegDist_le_mul_sub`,
  `PaperLib.Analysis.Sobolev.contDiffOn_steinRegDist`,
  `PaperLib.Analysis.Sobolev.coordPartialDeriv_last_steinRegDist_le`,
  `PaperLib.Analysis.Sobolev.exists_steinRegDist_deriv_bound`.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.Analysis.Sobolev

/-- Open hypograph `{y ∈ ℝ^{d+1} | y_d < φ(y')}` of a boundary profile `φ : ℝ^d → ℝ`. -/
@[expose] def hypograph {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {y | y (Fin.last d) < φ (tangentialCoord y)}

/-- Membership characterization for `hypograph φ`. -/
@[simp] theorem mem_hypograph {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin (d + 1))} :
    y ∈ hypograph φ ↔ y (Fin.last d) < φ (tangentialCoord y) := Iff.rfl

section Helpers

private abbrev EuclidD (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

private abbrev EuclidD1 (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1))

private def multiIndexAbs {n : ℕ} (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, α i

private def unitMultiIndex {n : ℕ} (j : Fin n) : Fin n → ℕ := Pi.single j 1

private theorem multiIndexAbs_unitMultiIndex {n : ℕ} (j : Fin n) :
    multiIndexAbs (unitMultiIndex j) = 1 := by
  simp [multiIndexAbs, unitMultiIndex]

private theorem multiIndexAbs_add {n : ℕ} (α β : Fin n → ℕ) :
    multiIndexAbs (α + β) = multiIndexAbs α + multiIndexAbs β :=
  Finset.sum_add_distrib

private theorem multiIndexAbs_zero {n : ℕ} : multiIndexAbs (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexAbs]

private theorem eq_zero_of_multiIndexAbs_eq_zero {n : ℕ} {α : Fin n → ℕ}
    (h : multiIndexAbs α = 0) : α = 0 := by
  ext i
  exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

private def euclideanJoin {d : ℕ} (x' : EuclidD d) (t : ℝ) : EuclidD1 d :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ x' i) t)

@[simp] private theorem euclideanJoin_castSucc {d : ℕ} (x' : EuclidD d) (t : ℝ) (i : Fin d) :
    euclideanJoin x' t i.castSucc = x' i := by
  simp [euclideanJoin, Fin.snoc_castSucc]

@[simp] private theorem euclideanJoin_last {d : ℕ} (x' : EuclidD d) (t : ℝ) :
    euclideanJoin x' t (Fin.last d) = t := by
  simp [euclideanJoin, Fin.snoc_last]

@[simp] private theorem tangentialCoord_euclideanJoin {d : ℕ} (x' : EuclidD d) (t : ℝ) :
    tangentialCoord (euclideanJoin x' t) = x' := by
  ext i; simp

@[simp] private theorem euclideanJoin_tangentialCoord_last {d : ℕ} (x : EuclidD1 d) :
    euclideanJoin (tangentialCoord x) (x (Fin.last d)) = x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j; simp

private def tangentialCLM (d : ℕ) : EuclidD1 d →L[ℝ] EuclidD d :=
  LinearMap.toContinuousLinearMap
    { toFun := tangentialCoord
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

private theorem tangentialCLM_apply {d : ℕ} (x : EuclidD1 d) :
    tangentialCLM d x = tangentialCoord x := rfl

private def steinJoinCLM (d : ℕ) : EuclidD d × ℝ →L[ℝ] EuclidD1 d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ euclideanJoin p.1 p.2
      map_add' := fun p q ↦ by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      map_smul' := fun c p ↦ by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp }

private theorem steinJoinCLM_apply {d : ℕ} (p : EuclidD d × ℝ) :
    steinJoinCLM d p = euclideanJoin p.1 p.2 := rfl

private theorem isOpen_hypograph {d : ℕ} {φ : EuclidD d → ℝ} (hφ : Continuous φ) :
    IsOpen (hypograph φ) :=
  isOpen_lt (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).continuous
    (hφ.comp (tangentialCLM d).continuous)

private theorem isOpen_upperHalf (d : ℕ) : IsOpen (upperHalf d) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).continuous

private theorem tangentialCoord_single_castSucc {d : ℕ} (i : Fin d) :
    tangentialCoord (EuclideanSpace.single i.castSucc (1 : ℝ) : EuclidD1 d) =
      EuclideanSpace.single i (1 : ℝ) := by
  ext k
  by_cases hik : k = i
  · subst hik; simp
  · simp [hik]

private theorem tangentialCoord_single_last {d : ℕ} :
    tangentialCoord (EuclideanSpace.single (Fin.last d) (1 : ℝ) : EuclidD1 d) = 0 := by
  ext k; simp

private theorem coordPartialDeriv_congr_of_eventuallyEq {n : ℕ} {f g : EuclidD n → ℝ}
    {x : EuclidD n} (h : f =ᶠ[𝓝 x] g) (j : Fin n) :
    coordPartialDeriv j f x = coordPartialDeriv j g x := by
  simp only [coordPartialDeriv_apply, h.fderiv_eq]

end Helpers

/-! ### Global diffeomorphism `Θ`, inverse, and regularized distance `steinRegDist` -/

section SteinRegularizedDistance

private def cVertConst (d : ℕ) : ℝ :=
  steinRegProfileDerivConst (unitMultiIndex (Fin.last d))

private theorem cVertConst_nonneg (d : ℕ) : 0 ≤ cVertConst d :=
  steinRegProfileDerivConst_nonneg (unitMultiIndex (Fin.last d))

private def slopeShift (d : ℕ) (M : ℝ≥0) : ℝ :=
  (cVertConst d + 2) * (M : ℝ) + 1

private def regDistScale (d : ℕ) (M : ℝ≥0) : ℝ :=
  2 * (slopeShift d M + (cVertConst d + 1) * (M : ℝ))

private theorem regDistScale_pos (d : ℕ) (M : ℝ≥0) : 0 < regDistScale d M := by
  unfold regDistScale slopeShift
  nlinarith [cVertConst_nonneg d, M.coe_nonneg]

private def thetaMap {d : ℕ} (φ : EuclidD d → ℝ) (M : ℝ≥0) (x : EuclidD1 d) : EuclidD1 d :=
  euclideanJoin (tangentialCoord x) (steinRegProfile φ x - slopeShift d M * x (Fin.last d))

private theorem contDiffOn_thetaMap {d : ℕ} {φ : EuclidD d → ℝ} (hφ : Continuous φ) (M : ℝ≥0) :
    ContDiffOn ℝ ∞ (thetaMap φ M) (upperHalf d) := by
  have h1 : ContDiffOn ℝ ∞
      (fun x : EuclidD1 d ↦
        (tangentialCoord x, steinRegProfile φ x - slopeShift d M * x (Fin.last d)))
      (upperHalf d) :=
    (tangentialCLM d).contDiff.contDiffOn.prodMk
      ((contDiffOn_steinRegProfile hφ).sub
        (contDiff_const.contDiffOn.mul
          (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).contDiff.contDiffOn))
  exact (steinJoinCLM d).contDiff.comp_contDiffOn h1

private theorem thetaMap_mapsTo_hypograph {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) {x : EuclidD1 d} (hx : x ∈ upperHalf d) :
    thetaMap φ M x ∈ hypograph φ ∧
      (slopeShift d M - (M : ℝ)) * x (Fin.last d) ≤
        φ (tangentialCoord x) - thetaMap φ M x (Fin.last d) ∧
      φ (tangentialCoord x) - thetaMap φ M x (Fin.last d) ≤
        (slopeShift d M + (M : ℝ)) * x (Fin.last d) := by
  have habs := abs_steinRegProfile_sub_le hφ hx
  rw [abs_le] at habs
  have h2 : thetaMap φ M x (Fin.last d) =
      steinRegProfile φ x - slopeShift d M * x (Fin.last d) := by
    simp [thetaMap]
  have htan : tangentialCoord (thetaMap φ M x) = tangentialCoord x := by
    simp [thetaMap]
  have hlo : (slopeShift d M - (M : ℝ)) * x (Fin.last d) ≤
      φ (tangentialCoord x) - thetaMap φ M x (Fin.last d) := by
    rw [h2]; linarith [habs.2]
  have hhi : φ (tangentialCoord x) - thetaMap φ M x (Fin.last d) ≤
      (slopeShift d M + (M : ℝ)) * x (Fin.last d) := by
    rw [h2]; linarith [habs.1]
  have hxpos : 0 < x (Fin.last d) := hx
  have hslope : 0 < slopeShift d M - (M : ℝ) := by
    unfold slopeShift; nlinarith [cVertConst_nonneg d, M.coe_nonneg]
  have hmem : thetaMap φ M x ∈ hypograph φ := by
    change thetaMap φ M x (Fin.last d) < φ (tangentialCoord (thetaMap φ M x))
    rw [htan]; nlinarith
  exact ⟨hmem, hlo, hhi⟩

private theorem coordPartialDeriv_last_steinRegProfile_le {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) {x : EuclidD1 d} (hx : x ∈ upperHalf d) :
    |coordPartialDeriv (Fin.last d) (steinRegProfile φ) x| ≤ cVertConst d * (M : ℝ) := by
  have h := abs_multiIndexPartialDeriv_steinRegProfile_le hφ
    (α := unitMultiIndex (Fin.last d)) (by simp [unitMultiIndex]) hx
  have h1 : (∑ i : Fin (d + 1), (unitMultiIndex (Fin.last d) i : ℤ)) = 1 := by
    rw [← Nat.cast_sum]; exact_mod_cast multiIndexAbs_unitMultiIndex (Fin.last d)
  rw [h1, sub_self, zpow_zero, mul_one] at h
  simpa [cVertConst, unitMultiIndex, multiIndexPartialDeriv_single] using h

private theorem thetaMap_injOn {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0} (hφ : LipschitzWith M φ) :
    InjOn (thetaMap φ M) (upperHalf d) := by
  have hφc := hφ.continuous
  intro x₁ hx₁ x₂ hx₂ heq
  have htan : tangentialCoord x₁ = tangentialCoord x₂ := by
    have := congrArg tangentialCoord heq
    simpa [thetaMap] using this
  let x' := tangentialCoord x₁
  let g : ℝ → ℝ := fun t ↦ steinRegProfile φ (euclideanJoin x' t) - slopeShift d M * t
  have hanti : StrictAntiOn g (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · have hcont_line : ContinuousOn (fun t : ℝ ↦ euclideanJoin x' t) (Ioi 0) :=
        ((steinJoinCLM d).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hcd_line : ContinuousOn (fun t : ℝ ↦ steinRegProfile φ (euclideanJoin x' t))
          (Ioi 0) :=
        (contDiffOn_steinRegProfile hφc).continuousOn.comp hcont_line fun t ht ↦ by
          change 0 < euclideanJoin x' t (Fin.last d); simpa using ht
      exact hcd_line.sub (continuous_const.mul continuous_id).continuousOn
    · intro t ht
      rw [interior_Ioi] at ht
      have hmem : euclideanJoin x' t ∈ upperHalf d := by
        change 0 < euclideanJoin x' t (Fin.last d); simpa using ht
      have hline : HasDerivAt (fun s : ℝ ↦ euclideanJoin x' s)
          (EuclideanSpace.single (Fin.last d) 1) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (x', s)) ((0 : EuclidD d), (1 : ℝ)) t :=
          (hasDerivAt_const t x').prodMk (hasDerivAt_id t)
        have h2 := (steinJoinCLM d).hasFDerivAt.comp_hasDerivAt t h1
        have heq_vec : steinJoinCLM d ((0 : EuclidD d), (1 : ℝ)) =
            EuclideanSpace.single (Fin.last d) 1 := by
          ext i; refine Fin.lastCases ?_ ?_ i <;> simp [steinJoinCLM_apply]
        simpa only [Function.comp_def, steinJoinCLM_apply, heq_vec] using h2
      have hreg : HasFDerivAt (steinRegProfile φ)
          (fderiv ℝ (steinRegProfile φ) (euclideanJoin x' t)) (euclideanJoin x' t) :=
        ((contDiffOn_steinRegProfile hφc).contDiffAt
          ((isOpen_upperHalf d).mem_nhds hmem)).differentiableAt (by simp) |>.hasFDerivAt
      have hgderiv : HasDerivAt g
          (coordPartialDeriv (Fin.last d) (steinRegProfile φ) (euclideanJoin x' t) -
            slopeShift d M) t := by
        have h1 := hreg.comp_hasDerivAt t hline
        have h2 : HasDerivAt (fun s : ℝ ↦ slopeShift d M * s) (slopeShift d M) t := by
          simpa using (hasDerivAt_id t).const_mul (slopeShift d M)
        simpa only [g, Function.comp_def, coordPartialDeriv_apply] using h1.fun_sub h2
      rw [hgderiv.deriv]
      have hbd := (abs_le.mp (coordPartialDeriv_last_steinRegProfile_le hφ hmem)).2
      unfold slopeShift; linarith [M.coe_nonneg]
  have h2eq : g (x₁ (Fin.last d)) = g (x₂ (Fin.last d)) := by
    have h1 := congrArg (fun z : EuclidD1 d ↦ z (Fin.last d)) heq
    have hx₁split : euclideanJoin x' (x₁ (Fin.last d)) = x₁ := by simp [x']
    have hx₂split : euclideanJoin x' (x₂ (Fin.last d)) = x₂ := by simp [x', htan]
    simpa [g, thetaMap, hx₁split, hx₂split] using h1
  have ht_eq : x₁ (Fin.last d) = x₂ (Fin.last d) := hanti.injOn hx₁ hx₂ h2eq
  rw [← euclideanJoin_tangentialCoord_last x₁, ← euclideanJoin_tangentialCoord_last x₂,
    htan, ht_eq]

private theorem thetaMap_surjOn {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0} (hφ : LipschitzWith M φ) :
    SurjOn (thetaMap φ M) (upperHalf d) (hypograph φ) := by
  have hφc := hφ.continuous
  intro y hy
  let x' := tangentialCoord y
  let distV : ℝ := φ x' - y (Fin.last d)
  have hd : 0 < distV := sub_pos.mpr hy
  have hAp : 0 < slopeShift d M + (M : ℝ) := by
    unfold slopeShift; nlinarith [cVertConst_nonneg d, M.coe_nonneg]
  have hAm : 0 < slopeShift d M - (M : ℝ) := by
    unfold slopeShift; nlinarith [cVertConst_nonneg d, M.coe_nonneg]
  let tLo : ℝ := distV / (2 * (slopeShift d M + (M : ℝ)))
  let tHi : ℝ := 2 * distV / (slopeShift d M - (M : ℝ))
  have htLo : 0 < tLo := div_pos hd (by linarith)
  have htLo_le_hi : tLo ≤ tHi := by
    change distV / (2 * (slopeShift d M + (M : ℝ))) ≤ 2 * distV / (slopeShift d M - (M : ℝ))
    rw [div_le_div_iff₀ (by linarith) hAm]
    nlinarith [M.coe_nonneg]
  let g : ℝ → ℝ := fun t ↦ steinRegProfile φ (euclideanJoin x' t) - slopeShift d M * t
  have hgcont : ContinuousOn g (Icc tLo tHi) := by
    have hsub : Icc tLo tHi ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le htLo ht.1
    have hline : ContinuousOn (fun t : ℝ ↦ euclideanJoin x' t) (Icc tLo tHi) :=
      ((steinJoinCLM d).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ((contDiffOn_steinRegProfile hφc).continuousOn.comp hline fun t ht ↦ by
      change 0 < euclideanJoin x' t (Fin.last d); simpa using hsub ht).sub
      (continuous_const.mul continuous_id).continuousOn
  have hgLo : y (Fin.last d) ≤ g tLo := by
    have hbd := (thetaMap_mapsTo_hypograph hφ (x := euclideanJoin x' tLo)
      (by change 0 < euclideanJoin x' tLo (Fin.last d); simpa using htLo)).2.2
    have hval : thetaMap φ M (euclideanJoin x' tLo) (Fin.last d) = g tLo := by simp [thetaMap, g]
    have hmul : (slopeShift d M + (M : ℝ)) * tLo = distV / 2 := by dsimp [tLo]; field_simp
    have h2 : euclideanJoin x' tLo (Fin.last d) = tLo := by simp
    simp only [tangentialCoord_euclideanJoin, hval, h2] at hbd
    rw [hmul] at hbd
    linarith
  have hgHi : g tHi ≤ y (Fin.last d) := by
    have htHi : 0 < tHi := lt_of_lt_of_le htLo htLo_le_hi
    have hbd := (thetaMap_mapsTo_hypograph hφ (x := euclideanJoin x' tHi)
      (by change 0 < euclideanJoin x' tHi (Fin.last d); simpa using htHi)).2.1
    have hval : thetaMap φ M (euclideanJoin x' tHi) (Fin.last d) = g tHi := by simp [thetaMap, g]
    have hmul : (slopeShift d M - (M : ℝ)) * tHi = 2 * distV := by dsimp [tHi]; field_simp
    have h2 : euclideanJoin x' tHi (Fin.last d) = tHi := by simp
    simp only [tangentialCoord_euclideanJoin, hval, h2] at hbd
    rw [hmul] at hbd
    linarith
  obtain ⟨t, htIcc, hgt⟩ := intermediate_value_Icc' htLo_le_hi hgcont ⟨hgHi, hgLo⟩
  have htpos : 0 < t := lt_of_lt_of_le htLo htIcc.1
  refine ⟨euclideanJoin x' t, by change 0 < euclideanJoin x' t (Fin.last d); simpa using htpos, ?_⟩
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simpa [thetaMap, g] using hgt
  · intro j; simp [thetaMap, x']

private theorem exists_fderiv_thetaMap_equiv {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) {x : EuclidD1 d} (hx : x ∈ upperHalf d) :
    ∃ e : EuclidD1 d ≃L[ℝ] EuclidD1 d,
      (e : EuclidD1 d →L[ℝ] EuclidD1 d) = fderiv ℝ (thetaMap φ M) x := by
  have hφc := hφ.continuous
  set L : EuclidD1 d →L[ℝ] ℝ :=
    fderiv ℝ (fun z : EuclidD1 d ↦ steinRegProfile φ z - slopeShift d M * z (Fin.last d)) x
  have hreg_cd : ContDiffAt ℝ ∞ (steinRegProfile φ) x :=
    (contDiffOn_steinRegProfile hφc).contDiffAt ((isOpen_upperHalf d).mem_nhds hx)
  have hdiff_s : DifferentiableAt ℝ
      (fun z : EuclidD1 d ↦ steinRegProfile φ z - slopeShift d M * z (Fin.last d)) x :=
    (hreg_cd.differentiableAt (by simp)).fun_sub
      (((EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).differentiableAt).const_mul _)
  have hLval : L (EuclideanSpace.single (Fin.last d) 1) =
      coordPartialDeriv (Fin.last d) (steinRegProfile φ) x - slopeShift d M := by
    have hfd_reg := (hreg_cd.differentiableAt (by simp)).hasFDerivAt
    have hfd_lin : HasFDerivAt (fun z : EuclidD1 d ↦ slopeShift d M * z (Fin.last d))
        (slopeShift d M • (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).hasFDerivAt.const_mul
        (slopeShift d M)
    have hLeq : L = fderiv ℝ (steinRegProfile φ) x -
        slopeShift d M • (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ) :=
      (hfd_reg.fun_sub hfd_lin).fderiv
    rw [hLeq]
    simp
  set c : ℝ := L (EuclideanSpace.single (Fin.last d) 1)
  have hcneg : c < 0 := by
    rw [hLval]
    have hbd := (abs_le.mp (coordPartialDeriv_last_steinRegProfile_le hφ hx)).2
    unfold slopeShift; linarith [M.coe_nonneg]
  have hcne : c ≠ 0 := ne_of_lt hcneg
  let T : EuclidD1 d →L[ℝ] EuclidD1 d := (steinJoinCLM d).comp ((tangentialCLM d).prod L)
  have hTeq : T = fderiv ℝ (thetaMap φ M) x := by
    have hpair : HasFDerivAt
        (fun z : EuclidD1 d ↦
          (tangentialCoord z, steinRegProfile φ z - slopeShift d M * z (Fin.last d)))
        ((tangentialCLM d).prod L) x :=
      (tangentialCLM d).hasFDerivAt.prodMk hdiff_s.hasFDerivAt
    exact ((steinJoinCLM d).hasFDerivAt.comp x hpair).fderiv.symm
  let embed0 : EuclidD d →L[ℝ] EuclidD1 d :=
    (steinJoinCLM d).comp (ContinuousLinearMap.inl ℝ (EuclidD d) ℝ)
  let invVert : EuclidD1 d →L[ℝ] ℝ :=
    c⁻¹ • ((EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ) -
      L.comp (embed0.comp (tangentialCLM d)))
  let S : EuclidD1 d →L[ℝ] EuclidD1 d := (steinJoinCLM d).comp ((tangentialCLM d).prod invVert)
  have hsplit_decomp : ∀ v : EuclidD1 d,
      v = embed0 (tangentialCoord v) + v (Fin.last d) • EuclideanSpace.single (Fin.last d) 1 := by
    intro v
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [embed0, steinJoinCLM_apply]
    · intro j
      have hne : j.castSucc ≠ Fin.last d := Fin.castSucc_ne_last j
      simp [embed0, steinJoinCLM_apply, hne]
  have hTS : ∀ w : EuclidD1 d, T (S w) = w := by
    intro w
    have hSw_tan : tangentialCoord (S w) = tangentialCoord w := by
      simp [S, steinJoinCLM_apply, tangentialCLM_apply]
    have hSw_last : S w (Fin.last d) = invVert w := by
      simp [S, steinJoinCLM_apply]
    have hLSw : L (S w) = w (Fin.last d) := by
      conv_lhs => rw [hsplit_decomp (S w), hSw_tan, hSw_last]
      rw [map_add, map_smul, smul_eq_mul]
      simp only [invVert, _root_.smul_apply, _root_.sub_apply,
        ContinuousLinearMap.comp_apply, tangentialCLM_apply, smul_eq_mul]
      change L (embed0 (tangentialCoord w)) +
        c⁻¹ * (w (Fin.last d) - L (embed0 (tangentialCoord w))) * c = w (Fin.last d)
      field_simp [hcne]; ring
    have htan_TS : tangentialCoord (T (S w)) = tangentialCoord w := by
      simp [T, steinJoinCLM_apply, tangentialCLM_apply, hSw_tan]
    conv_lhs => rw [← euclideanJoin_tangentialCoord_last (T (S w)), htan_TS]
    conv_rhs => rw [← euclideanJoin_tangentialCoord_last w]
    congr 1
    simp [T, steinJoinCLM_apply, hLSw]
  have hST : ∀ v : EuclidD1 d, S (T v) = v := by
    intro v
    have hTv_tan : tangentialCoord (T v) = tangentialCoord v := by
      simp [T, steinJoinCLM_apply, tangentialCLM_apply]
    have hTv_last : T v (Fin.last d) = L v := by
      simp [T, steinJoinCLM_apply]
    have hinvTv : invVert (T v) = v (Fin.last d) := by
      simp only [invVert, _root_.smul_apply, _root_.sub_apply,
        ContinuousLinearMap.comp_apply, tangentialCLM_apply, smul_eq_mul]
      change c⁻¹ * (T v (Fin.last d) - L (embed0 (tangentialCoord (T v)))) = v (Fin.last d)
      rw [hTv_last, hTv_tan]
      have hLv : L v = L (embed0 (tangentialCoord v)) + v (Fin.last d) * c := by
        conv_lhs => rw [hsplit_decomp v]
        rw [map_add, map_smul, smul_eq_mul]
      rw [hLv]
      field_simp [hcne]; ring
    have htan_ST : tangentialCoord (S (T v)) = tangentialCoord v := by
      simp [S, steinJoinCLM_apply, tangentialCLM_apply, hTv_tan]
    conv_lhs => rw [← euclideanJoin_tangentialCoord_last (S (T v)), htan_ST]
    conv_rhs => rw [← euclideanJoin_tangentialCoord_last v]
    congr 1
    simp [S, steinJoinCLM_apply, hinvTv]
  exact ⟨ContinuousLinearEquiv.equivOfInverse T S hST hTS, hTeq⟩

private def thetaInv {d : ℕ} (φ : EuclidD d → ℝ) (M : ℝ≥0) (y : EuclidD1 d) : EuclidD1 d := by
  classical
  exact if h : ∃ x ∈ upperHalf d, thetaMap φ M x = y then Classical.choose h else 0

private theorem thetaInv_spec {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0} (hφ : LipschitzWith M φ)
    {y : EuclidD1 d} (hy : y ∈ hypograph φ) :
    thetaInv φ M y ∈ upperHalf d ∧ thetaMap φ M (thetaInv φ M y) = y := by
  have hex : ∃ x ∈ upperHalf d, thetaMap φ M x = y := thetaMap_surjOn hφ hy
  rw [thetaInv, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

private theorem thetaInv_tangentialCoord {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) {y : EuclidD1 d} (hy : y ∈ hypograph φ) :
    tangentialCoord (thetaInv φ M y) = tangentialCoord y := by
  have h := congrArg tangentialCoord (thetaInv_spec hφ hy).2
  simpa [thetaMap] using h

private theorem contDiffOn_thetaInv {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) :
    ContDiffOn ℝ ∞ (thetaInv φ M) (hypograph φ) := by
  have hφc := hφ.continuous
  have hhypOpen := isOpen_hypograph hφc
  intro y hy
  obtain ⟨hxU, hθx⟩ := thetaInv_spec hφ hy
  obtain ⟨e, he⟩ := exists_fderiv_thetaMap_equiv hφ hxU
  have hcd_x : ContDiffAt ℝ ∞ (thetaMap φ M) (thetaInv φ M y) :=
    (contDiffOn_thetaMap hφc M).contDiffAt ((isOpen_upperHalf d).mem_nhds hxU)
  have hfd_x : HasFDerivAt (thetaMap φ M) (e : EuclidD1 d →L[ℝ] EuclidD1 d)
      (thetaInv φ M y) := by
    rw [he]
    exact (hcd_x.differentiableAt (by simp)).hasFDerivAt
  have hstrict : HasStrictFDerivAt (thetaMap φ M) (e : EuclidD1 d →L[ℝ] EuclidD1 d)
      (thetaInv φ M y) :=
    hcd_x.hasStrictFDerivAt hfd_x (by simp)
  let g : EuclidD1 d → EuclidD1 d := hcd_x.localInverse hfd_x (by simp)
  have hg_eq : g = hstrict.localInverse (thetaMap φ M) e (thetaInv φ M y) := rfl
  have hgcd : ContDiffAt ℝ ∞ g y := by
    simpa [hθx] using hcd_x.to_localInverse hfd_x (by simp)
  have hrinv : ∀ᶠ y' in 𝓝 y, thetaMap φ M (g y') = y' := by
    rw [hg_eq]
    simpa [hθx] using hstrict.eventually_right_inverse
  have hmemU : ∀ᶠ y' in 𝓝 y, g y' ∈ upperHalf d := by
    have hgy : g y = thetaInv φ M y := by
      simpa [hθx] using hcd_x.localInverse_apply_image hfd_x (by simp)
    exact hgcd.continuousAt.eventually_mem ((isOpen_upperHalf d).mem_nhds (hgy ▸ hxU))
  have hmemHyp : ∀ᶠ y' in 𝓝 y, y' ∈ hypograph φ := hhypOpen.mem_nhds hy
  have hcongr : thetaInv φ M =ᶠ[𝓝 y] g := by
    filter_upwards [hrinv, hmemU, hmemHyp] with y' hy'_inv hy'_U hy'_hyp
    have hspec' := thetaInv_spec hφ hy'_hyp
    exact thetaMap_injOn hφ hspec'.1 hy'_U (hspec'.2.trans hy'_inv.symm)
  exact (hgcd.congr_of_eventuallyEq hcongr).contDiffWithinAt

private def rawRegDist {d : ℕ} (φ : EuclidD d → ℝ) (M : ℝ≥0) (y : EuclidD1 d) : ℝ :=
  thetaInv φ M y (Fin.last d)

/-- Stein's smooth regularized vertical distance `δ*(y) = c₀(M) · (Θ⁻¹ y)_d` on the hypograph
`{y ∈ ℝ^{d+1} | y_d < φ(y')}` of an `M`-Lipschitz profile `φ : ℝ^d → ℝ`. -/
def steinRegDist {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ≥0)
    (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  regDistScale d M * rawRegDist φ M y

private theorem rawRegDist_pos {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0} (hφ : LipschitzWith M φ)
    {y : EuclidD1 d} (hy : y ∈ hypograph φ) : 0 < rawRegDist φ M y :=
  (thetaInv_spec hφ hy).1

private theorem contDiffOn_rawRegDist {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) :
    ContDiffOn ℝ ∞ (rawRegDist φ M) (hypograph φ) :=
  (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).contDiff.comp_contDiffOn
    (contDiffOn_thetaInv hφ)

/-- Positivity `0 < δ*(y)` of `steinRegDist` on the hypograph of `φ`. -/
theorem steinRegDist_pos {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : y ∈ hypograph φ) :
    0 < steinRegDist φ M y :=
  mul_pos (regDistScale_pos d M) (rawRegDist_pos hφ hy)

/-- Lower comparability `2(φ(y') - y_d) ≤ δ*(y)` on the hypograph of `φ`. -/
theorem two_mul_sub_le_steinRegDist {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : y ∈ hypograph φ) :
    2 * (φ (tangentialCoord y) - y (Fin.last d)) ≤ steinRegDist φ M y := by
  have hspec := thetaInv_spec hφ hy
  have hmaps := thetaMap_mapsTo_hypograph hφ hspec.1
  have htan := thetaInv_tangentialCoord hφ hy
  have hhi : φ (tangentialCoord y) - y (Fin.last d) ≤
      (slopeShift d M + (M : ℝ)) * rawRegDist φ M y := by
    simpa [rawRegDist, htan, hspec.2] using hmaps.2.2
  have hscale : 2 * (slopeShift d M + (M : ℝ)) ≤ regDistScale d M := by
    unfold regDistScale slopeShift
    nlinarith [cVertConst_nonneg d, M.coe_nonneg]
  change 2 * (φ (tangentialCoord y) - y (Fin.last d)) ≤ regDistScale d M * rawRegDist φ M y
  nlinarith [rawRegDist_pos hφ hy]

/-- Uniform upper comparability `δ*(y) ≤ C (φ(y') - y_d)` on `hypograph φ`, with `C > 0`
depending only on `d` and `M`. -/
theorem steinRegDist_le_mul_sub (d : ℕ) (M : ℝ≥0) :
    ∃ C > 0, ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, LipschitzWith M φ →
      ∀ y ∈ hypograph φ, steinRegDist φ M y ≤ C * (φ (tangentialCoord y) - y (Fin.last d)) := by
  refine ⟨regDistScale d M, regDistScale_pos d M, fun {φ} hφ y hy ↦ ?_⟩
  have hspec := thetaInv_spec hφ hy
  have hmaps := thetaMap_mapsTo_hypograph hφ hspec.1
  have htan := thetaInv_tangentialCoord hφ hy
  have hlo : (slopeShift d M - (M : ℝ)) * rawRegDist φ M y ≤
      φ (tangentialCoord y) - y (Fin.last d) := by
    simpa [rawRegDist, htan, hspec.2] using hmaps.2.1
  have hge1 : 1 ≤ slopeShift d M - (M : ℝ) := by
    unfold slopeShift; nlinarith [cVertConst_nonneg d, M.coe_nonneg]
  have hraw : rawRegDist φ M y ≤ φ (tangentialCoord y) - y (Fin.last d) := by
    nlinarith [rawRegDist_pos hφ hy]
  change regDistScale d M * rawRegDist φ M y ≤
    regDistScale d M * (φ (tangentialCoord y) - y (Fin.last d))
  exact mul_le_mul_of_nonneg_left hraw (regDistScale_pos d M).le

/-- Smoothness `ContDiffOn ℝ ∞ (steinRegDist φ M) (hypograph φ)`. -/
theorem contDiffOn_steinRegDist {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) :
    ContDiffOn ℝ ∞ (steinRegDist φ M) (hypograph φ) :=
  contDiff_const.contDiffOn.mul (contDiffOn_rawRegDist hφ)

/-! ### Exact first derivatives and uniform weighted higher-order bounds for `steinRegDist` -/

private theorem coordPartialDeriv_comp_thetaInv {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) {F : EuclidD1 d → ℝ} (hF : ContDiffOn ℝ ∞ F (upperHalf d))
    (j : Fin (d + 1)) {y : EuclidD1 d} (hy : y ∈ hypograph φ) :
    coordPartialDeriv j (fun z ↦ F (thetaInv φ M z)) y =
      (if j = Fin.last d then 0 else coordPartialDeriv j F (thetaInv φ M y)) +
        coordPartialDeriv (Fin.last d) F (thetaInv φ M y) *
          coordPartialDeriv j (rawRegDist φ M) y := by
  have hφc := hφ.continuous
  have hhypOpen := isOpen_hypograph hφc
  have hspec := thetaInv_spec hφ hy
  have hθcd : ContDiffAt ℝ ∞ (thetaInv φ M) y :=
    (contDiffOn_thetaInv hφ).contDiffAt (hhypOpen.mem_nhds hy)
  have hFcd : ContDiffAt ℝ ∞ F (thetaInv φ M y) :=
    hF.contDiffAt ((isOpen_upperHalf d).mem_nhds hspec.1)
  have hcomp := (hFcd.differentiableAt (by simp)).hasFDerivAt.comp y
    (hθcd.differentiableAt (by simp)).hasFDerivAt
  rw [coordPartialDeriv_apply]
  change fderiv ℝ (F ∘ thetaInv φ M) y (EuclideanSpace.single j 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hv_eq : fderiv ℝ (thetaInv φ M) y (EuclideanSpace.single j 1) =
      (if j = Fin.last d then 0 else EuclideanSpace.single j 1) +
        coordPartialDeriv j (rawRegDist φ M) y • EuclideanSpace.single (Fin.last d) 1 := by
    have hsplit : thetaInv φ M =ᶠ[𝓝 y]
        fun z ↦ euclideanJoin (tangentialCoord z) (rawRegDist φ M z) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨hypograph φ, hhypOpen.mem_nhds hy, ?_⟩
      intro z hz
      have h1 := euclideanJoin_tangentialCoord_last (thetaInv φ M z)
      have h2 := thetaInv_tangentialCoord hφ hz
      simpa [rawRegDist, h2] using h1.symm
    have hraw_fd := ((contDiffOn_rawRegDist hφ).contDiffAt
      (hhypOpen.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
    have hpair := (tangentialCLM d).hasFDerivAt.prodMk hraw_fd
    have hsp : HasFDerivAt
        (fun z : EuclidD1 d ↦ euclideanJoin (tangentialCoord z) (rawRegDist φ M z))
        ((steinJoinCLM d).comp ((tangentialCLM d).prod (fderiv ℝ (rawRegDist φ M) y))) y := by
      have h1 := (steinJoinCLM d).hasFDerivAt.comp y hpair
      have heq : (steinJoinCLM d ∘ fun x ↦ (tangentialCLM d x, rawRegDist φ M x)) =
          fun z ↦ euclideanJoin (tangentialCoord z) (rawRegDist φ M z) :=
        funext fun z ↦ by simp [steinJoinCLM_apply, tangentialCLM_apply]
      rwa [heq] at h1
    rw [hsplit.fderiv_eq, hsp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      steinJoinCLM_apply, tangentialCLM_apply, coordPartialDeriv_apply]
    refine Fin.lastCases ?_ ?_ j
    · simp only [↓reduceIte, zero_add]
      ext k
      refine Fin.lastCases ?_ ?_ k
      · simp
      · intro i; simp [tangentialCoord_single_last]
    · intro i
      have hne : i.castSucc ≠ Fin.last d := Fin.castSucc_ne_last i
      simp only [hne, ↓reduceIte]
      ext k
      refine Fin.lastCases ?_ ?_ k
      · simp [hne.symm]
      · intro m
        simp [tangentialCoord_apply]
  rw [hv_eq, map_add, map_smul, smul_eq_mul]
  by_cases hj : j = Fin.last d
  · subst hj; simp [mul_comm]
  · simp [hj, mul_comm]

private theorem coordPartialDeriv_rawRegDist_formula {d : ℕ} {φ : EuclidD d → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) (j : Fin (d + 1)) {y : EuclidD1 d} (hy : y ∈ hypograph φ) :
    coordPartialDeriv j (rawRegDist φ M) y =
      (if j = Fin.last d then (-1 : ℝ)
        else coordPartialDeriv j (steinRegProfile φ) (thetaInv φ M y)) /
        (slopeShift d M -
          coordPartialDeriv (Fin.last d) (steinRegProfile φ) (thetaInv φ M y)) := by
  have hφc := hφ.continuous
  have hhypOpen := isOpen_hypograph hφc
  have hspec := thetaInv_spec hφ hy
  have hdenom_pos : 0 < slopeShift d M -
      coordPartialDeriv (Fin.last d) (steinRegProfile φ) (thetaInv φ M y) := by
    have hbd := (abs_le.mp (coordPartialDeriv_last_steinRegProfile_le hφ hspec.1)).2
    unfold slopeShift; linarith [M.coe_nonneg]
  have hid :
      (fun z : EuclidD1 d ↦
        steinRegProfile φ (thetaInv φ M z) - slopeShift d M * rawRegDist φ M z) =ᶠ[𝓝 y]
      (fun z : EuclidD1 d ↦ z (Fin.last d)) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨hypograph φ, hhypOpen.mem_nhds hy, ?_⟩
    intro z hz
    have h := congrArg (fun v : EuclidD1 d ↦ v (Fin.last d)) (thetaInv_spec hφ hz).2
    simpa [thetaMap, rawRegDist] using h
  have hL := coordPartialDeriv_congr_of_eventuallyEq hid j
  have hcd1 : ContDiffOn ℝ ∞ (fun z ↦ steinRegProfile φ (thetaInv φ M z)) (hypograph φ) :=
    (contDiffOn_steinRegProfile hφc).comp (contDiffOn_thetaInv hφ)
      fun z hz ↦ (thetaInv_spec hφ hz).1
  have hsub_eq :
      (fun z : EuclidD1 d ↦
        steinRegProfile φ (thetaInv φ M z) - slopeShift d M * rawRegDist φ M z) =
      fun z ↦ steinRegProfile φ (thetaInv φ M z) + (-slopeShift d M) * rawRegDist φ M z := by
    ext z; ring
  rw [hsub_eq, coordPartialDeriv_add_on hhypOpen hcd1
    (contDiff_const.contDiffOn.mul (contDiffOn_rawRegDist hφ)) j hy,
    coordPartialDeriv_const_mul_on hhypOpen (contDiffOn_rawRegDist hφ) (-slopeShift d M) j hy,
    coordPartialDeriv_comp_thetaInv hφ (contDiffOn_steinRegProfile hφc) j hy] at hL
  have hR : coordPartialDeriv j (fun z : EuclidD1 d ↦ z (Fin.last d)) y =
      if j = Fin.last d then 1 else 0 := by
    have hfd : HasFDerivAt (fun z : EuclidD1 d ↦ z (Fin.last d))
        (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).hasFDerivAt
    rw [coordPartialDeriv_apply, hfd.fderiv]
    change (EuclideanSpace.single j (1 : ℝ)) (Fin.last d) = if j = Fin.last d then 1 else 0
    by_cases hj : j = Fin.last d
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  rw [hR] at hL
  rw [eq_div_iff hdenom_pos.ne']
  by_cases hj : j = Fin.last d
  · subst hj; simp at hL ⊢; linarith
  · simp [hj] at hL ⊢; linarith

/-- Uniform negative vertical slope `∂_d δ*(y) ≤ -2` on the hypograph of `φ`. -/
theorem coordPartialDeriv_last_steinRegDist_le {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ≥0} (hφ : LipschitzWith M φ) {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∈ hypograph φ) :
    coordPartialDeriv (Fin.last d) (steinRegDist φ M) y ≤ -2 := by
  have hφc := hφ.continuous
  have hspec := thetaInv_spec hφ hy
  have hbd := abs_le.mp (coordPartialDeriv_last_steinRegProfile_le hφ hspec.1)
  have hdenom_pos : 0 < slopeShift d M -
      coordPartialDeriv (Fin.last d) (steinRegProfile φ) (thetaInv φ M y) := by
    unfold slopeShift; linarith [hbd.2, M.coe_nonneg]
  have hdenom_le : slopeShift d M -
      coordPartialDeriv (Fin.last d) (steinRegProfile φ) (thetaInv φ M y) ≤
      slopeShift d M + cVertConst d * (M : ℝ) := by linarith [hbd.1]
  have hscale : 2 * (slopeShift d M + cVertConst d * (M : ℝ)) ≤ regDistScale d M := by
    unfold regDistScale slopeShift; nlinarith [cVertConst_nonneg d, M.coe_nonneg]
  have hderiv : coordPartialDeriv (Fin.last d) (steinRegDist φ M) y =
      regDistScale d M * ((-1 : ℝ) /
        (slopeShift d M -
          coordPartialDeriv (Fin.last d) (steinRegProfile φ) (thetaInv φ M y))) := by
    rw [show steinRegDist φ M = fun z ↦ regDistScale d M * rawRegDist φ M z from rfl,
      coordPartialDeriv_const_mul_on (isOpen_hypograph hφc) (contDiffOn_rawRegDist hφ) _
        (Fin.last d) hy,
      coordPartialDeriv_rawRegDist_formula hφ (Fin.last d) hy]
    simp
  rw [hderiv, mul_div_assoc', div_le_iff₀ hdenom_pos]
  nlinarith

private def HasWeightedBounds (d : ℕ) (M : ℝ≥0) (n : ℕ) (p : ℤ)
    (f : (EuclidD d → ℝ) → EuclidD1 d → ℝ) : Prop :=
  (∀ {φ : EuclidD d → ℝ}, LipschitzWith M φ → ContDiffOn ℝ ∞ (f φ) (hypograph φ)) ∧
    ∀ α : Fin (d + 1) → ℕ, multiIndexAbs α ≤ n →
      ∃ C ≥ 0, ∀ {φ : EuclidD d → ℝ}, LipschitzWith M φ → ∀ y ∈ hypograph φ,
        |multiIndexPartialDeriv α (f φ) y| ≤
          C * (rawRegDist φ M y) ^ (p - (multiIndexAbs α : ℤ))

private def HasUpperWeightedBounds (d : ℕ) (M : ℝ≥0) (n : ℕ) (p : ℤ)
    (F : (EuclidD d → ℝ) → EuclidD1 d → ℝ) : Prop :=
  (∀ {φ : EuclidD d → ℝ}, LipschitzWith M φ → ContDiffOn ℝ ∞ (F φ) (upperHalf d)) ∧
    ∀ α : Fin (d + 1) → ℕ, multiIndexAbs α ≤ n →
      ∃ C ≥ 0, ∀ {φ : EuclidD d → ℝ}, LipschitzWith M φ → ∀ x ∈ upperHalf d,
        |multiIndexPartialDeriv α (F φ) x| ≤
          C * (x (Fin.last d)) ^ (p - (multiIndexAbs α : ℤ))

private theorem HasWeightedBounds.mono {d : ℕ} {M : ℝ≥0} {m n : ℕ} {p : ℤ}
    {f : (EuclidD d → ℝ) → EuclidD1 d → ℝ} (hf : HasWeightedBounds d M n p f) (hmn : m ≤ n) :
    HasWeightedBounds d M m p f :=
  ⟨hf.1, fun α hα ↦ hf.2 α (hα.trans hmn)⟩

private theorem HasWeightedBounds.congr_on {d : ℕ} {M : ℝ≥0} {n : ℕ} {p : ℤ}
    {f g : (EuclidD d → ℝ) → EuclidD1 d → ℝ} (hf : HasWeightedBounds d M n p f)
    (heq : ∀ {φ : EuclidD d → ℝ}, LipschitzWith M φ → EqOn (f φ) (g φ) (hypograph φ)) :
    HasWeightedBounds d M n p g := by
  refine ⟨fun {φ} hφ ↦ (hf.1 hφ).congr fun y hy ↦ (heq hφ hy).symm, fun α hα ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hf.2 α hα
  refine ⟨C, hC, fun {φ} hφ y hy ↦ ?_⟩
  rw [← multiIndexPartialDeriv_eqOn_of_eqOn (isOpen_hypograph hφ.continuous) α (heq hφ) hy]
  exact hbd hφ y hy

private theorem hasWeightedBounds_const (d : ℕ) (M : ℝ≥0) (n : ℕ) (c : ℝ) :
    HasWeightedBounds d M n 0 (fun _ _ ↦ c) := by
  refine ⟨fun {_} _ ↦ contDiffOn_const, fun α _ ↦ ?_⟩
  by_cases h0 : multiIndexAbs α = 0
  · obtain rfl := eq_zero_of_multiIndexAbs_eq_zero h0
    exact ⟨|c|, abs_nonneg c, fun {_} _ _ _ ↦ by
      simp [multiIndexPartialDeriv_zero, multiIndexAbs_zero]⟩
  · refine ⟨0, le_rfl, fun {_} _ y _ ↦ ?_⟩
    rw [multiIndexPartialDeriv_const_eq_zero (Nat.one_le_iff_ne_zero.mpr h0) c y]
    simp

private theorem HasWeightedBounds.add {d : ℕ} {M : ℝ≥0} {n : ℕ} {p : ℤ}
    {f g : (EuclidD d → ℝ) → EuclidD1 d → ℝ} (hf : HasWeightedBounds d M n p f)
    (hg : HasWeightedBounds d M n p g) :
    HasWeightedBounds d M n p (fun φ y ↦ f φ y + g φ y) := by
  refine ⟨fun {φ} hφ ↦ (hf.1 hφ).add (hg.1 hφ), fun α hα ↦ ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := hf.2 α hα
  obtain ⟨C₂, hC₂, h2⟩ := hg.2 α hα
  refine ⟨C₁ + C₂, by linarith, fun {φ} hφ y hy ↦ ?_⟩
  rw [multiIndexPartialDeriv_add_fun_on (isOpen_hypograph hφ.continuous) α (hf.1 hφ) (hg.1 hφ) hy]
  calc |multiIndexPartialDeriv α (f φ) y + multiIndexPartialDeriv α (g φ) y|
      ≤ |multiIndexPartialDeriv α (f φ) y| + |multiIndexPartialDeriv α (g φ) y| := abs_add_le _ _
    _ ≤ C₁ * (rawRegDist φ M y) ^ (p - (multiIndexAbs α : ℤ)) +
          C₂ * (rawRegDist φ M y) ^ (p - (multiIndexAbs α : ℤ)) :=
        add_le_add (h1 hφ y hy) (h2 hφ y hy)
    _ = (C₁ + C₂) * (rawRegDist φ M y) ^ (p - (multiIndexAbs α : ℤ)) := by ring

private theorem HasWeightedBounds.const_mul {d : ℕ} {M : ℝ≥0} {n : ℕ} {p : ℤ}
    {f : (EuclidD d → ℝ) → EuclidD1 d → ℝ} (hf : HasWeightedBounds d M n p f) (c : ℝ) :
    HasWeightedBounds d M n p (fun φ y ↦ c * f φ y) := by
  refine ⟨fun {φ} hφ ↦ contDiffOn_const.mul (hf.1 hφ), fun α hα ↦ ?_⟩
  obtain ⟨C, hC, h1⟩ := hf.2 α hα
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun {φ} hφ y hy ↦ ?_⟩
  rw [multiIndexPartialDeriv_const_mul_on (isOpen_hypograph hφ.continuous) α c (hf.1 hφ) hy,
    abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 hφ y hy) (abs_nonneg c)

private theorem HasWeightedBounds.deriv {d : ℕ} {M : ℝ≥0} {n : ℕ} {p : ℤ}
    {f : (EuclidD d → ℝ) → EuclidD1 d → ℝ} (hf : HasWeightedBounds d M (n + 1) p f)
    (j : Fin (d + 1)) :
    HasWeightedBounds d M n (p - 1) (fun φ ↦ coordPartialDeriv j (f φ)) := by
  refine ⟨fun {φ} hφ ↦ contDiffOn_coordPartialDeriv (isOpen_hypograph hφ.continuous) (hf.1 hφ) j,
    fun α hα ↦ ?_⟩
  have hle : multiIndexAbs (α + unitMultiIndex j) ≤ n + 1 := by
    rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega
  obtain ⟨C, hC, hbd⟩ := hf.2 (α + unitMultiIndex j) hle
  refine ⟨C, hC, fun {φ} hφ y hy ↦ ?_⟩
  have hopen := isOpen_hypograph hφ.continuous
  have heq : multiIndexPartialDeriv α (coordPartialDeriv j (f φ)) y =
      multiIndexPartialDeriv (α + unitMultiIndex j) (f φ) y := by
    rw [multiIndexPartialDeriv_add_on hopen α (unitMultiIndex j) (hf.1 hφ) hy]
    simp [unitMultiIndex, multiIndexPartialDeriv_single]
  have hexp : p - 1 - (multiIndexAbs α : ℤ) =
      p - (multiIndexAbs (α + unitMultiIndex j) : ℤ) := by
    rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; push_cast; ring
  rw [heq, hexp]
  exact hbd hφ y hy

private theorem hasWeightedBounds_succ_of_coordPartialDeriv {d : ℕ} {M : ℝ≥0} {n : ℕ} {p : ℤ}
    {f : (EuclidD d → ℝ) → EuclidD1 d → ℝ} (hf0 : HasWeightedBounds d M 0 p f)
    (hfd : ∀ j : Fin (d + 1), HasWeightedBounds d M n (p - 1) (fun φ ↦ coordPartialDeriv j (f φ))) :
    HasWeightedBounds d M (n + 1) p f := by
  refine ⟨hf0.1, fun α hα ↦ ?_⟩
  by_cases h0 : multiIndexAbs α = 0
  · exact hf0.2 α (by omega)
  · have hex : ∃ j : Fin (d + 1), 1 ≤ α j := by
      by_contra hall
      push Not at hall
      apply h0
      exact Finset.sum_eq_zero fun j _ ↦ Nat.lt_one_iff.mp (hall j)
    obtain ⟨j, hj⟩ := hex
    let β : Fin (d + 1) → ℕ := fun i ↦ if i = j then α j - 1 else α i
    have hαeq : α = β + unitMultiIndex j := by
      ext i
      by_cases hi : i = j
      · subst hi; simp only [β, Pi.add_apply, ↓reduceIte, unitMultiIndex, Pi.single_eq_same]; omega
      · simp only [β, Pi.add_apply, hi, ↓reduceIte, unitMultiIndex, Pi.single_eq_of_ne hi, add_zero]
    have hβle : multiIndexAbs β ≤ n := by
      have := congrArg multiIndexAbs hαeq
      rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex] at this
      omega
    obtain ⟨C, hC, hbd⟩ := (hfd j).2 β hβle
    refine ⟨C, hC, fun {φ} hφ y hy ↦ ?_⟩
    have hopen := isOpen_hypograph hφ.continuous
    have heq : multiIndexPartialDeriv α (f φ) y =
        multiIndexPartialDeriv β (coordPartialDeriv j (f φ)) y := by
      rw [hαeq, multiIndexPartialDeriv_add_on hopen β (unitMultiIndex j) (hf0.1 hφ) hy]
      simp [unitMultiIndex, multiIndexPartialDeriv_single]
    have hexp : p - (multiIndexAbs α : ℤ) = p - 1 - (multiIndexAbs β : ℤ) := by
      rw [hαeq, multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; push_cast; ring
    rw [heq, hexp]
    exact hbd hφ y hy

private theorem HasWeightedBounds.mul {d : ℕ} {M : ℝ≥0} :
    ∀ (n : ℕ) {p q : ℤ} {f g : (EuclidD d → ℝ) → EuclidD1 d → ℝ},
      HasWeightedBounds d M n p f → HasWeightedBounds d M n q g →
      HasWeightedBounds d M n (p + q) (fun φ y ↦ f φ y * g φ y)
  | 0, p, q, f, g, hf, hg => by
      refine ⟨fun {φ} hφ ↦ (hf.1 hφ).mul (hg.1 hφ), fun α hα ↦ ?_⟩
      have h0 : multiIndexAbs α = 0 := by omega
      obtain rfl := eq_zero_of_multiIndexAbs_eq_zero h0
      obtain ⟨C₁, hC₁, h1⟩ := hf.2 0 (by simp [multiIndexAbs_zero])
      obtain ⟨C₂, hC₂, h2⟩ := hg.2 0 (by simp [multiIndexAbs_zero])
      refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun {φ} hφ y hy ↦ ?_⟩
      have hpos := rawRegDist_pos hφ hy
      simp only [multiIndexPartialDeriv_zero, multiIndexAbs_zero, Nat.cast_zero, sub_zero, abs_mul]
      calc |f φ y| * |g φ y|
          ≤ (C₁ * (rawRegDist φ M y) ^ p) * (C₂ * (rawRegDist φ M y) ^ q) :=
            mul_le_mul (by simpa [multiIndexPartialDeriv_zero, multiIndexAbs_zero] using h1 hφ y hy)
              (by simpa [multiIndexPartialDeriv_zero, multiIndexAbs_zero] using h2 hφ y hy)
              (abs_nonneg _) (mul_nonneg hC₁ (zpow_nonneg hpos.le _))
        _ = C₁ * C₂ * (rawRegDist φ M y) ^ (p + q) := by
            rw [zpow_add₀ hpos.ne']; ring
  | n + 1, p, q, f, g, hf, hg => by
      refine hasWeightedBounds_succ_of_coordPartialDeriv
        (HasWeightedBounds.mul 0 (hf.mono (Nat.zero_le _)) (hg.mono (Nat.zero_le _)))
        fun j ↦ ?_
      have hterm1 : HasWeightedBounds d M n (p + q - 1)
          (fun φ y ↦ coordPartialDeriv j (f φ) y * g φ y) := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
          HasWeightedBounds.mul n (hf.deriv j) (hg.mono (Nat.le_succ n))
      have hterm2 : HasWeightedBounds d M n (p + q - 1)
          (fun φ y ↦ f φ y * coordPartialDeriv j (g φ) y) := by
        simpa [sub_eq_add_neg, add_assoc] using
          HasWeightedBounds.mul n (hf.mono (Nat.le_succ n)) (hg.deriv j)
      exact (hterm1.add hterm2).congr_on fun {φ} hφ y hy ↦
        (coordPartialDeriv_mul_on (isOpen_hypograph hφ.continuous) (hf.1 hφ) (hg.1 hφ) j hy).symm

private theorem HasWeightedBounds.inv_of_ge {d : ℕ} {M : ℝ≥0} {cMin : ℝ} (hcMin : 0 < cMin) :
    ∀ (n : ℕ) {g : (EuclidD d → ℝ) → EuclidD1 d → ℝ},
      HasWeightedBounds d M n 0 g →
      (∀ {φ : EuclidD d → ℝ}, LipschitzWith M φ → ∀ y ∈ hypograph φ, cMin ≤ g φ y) →
      HasWeightedBounds d M n 0 (fun φ y ↦ (g φ y)⁻¹)
  | 0, g, hg, hge => by
      refine ⟨fun {φ} hφ ↦ (hg.1 hφ).inv fun y hy ↦ (lt_of_lt_of_le hcMin (hge hφ y hy)).ne',
        fun α hα ↦ ?_⟩
      have h0 : multiIndexAbs α = 0 := by omega
      obtain rfl := eq_zero_of_multiIndexAbs_eq_zero h0
      refine ⟨cMin⁻¹, inv_nonneg.mpr hcMin.le, fun {φ} hφ y hy ↦ ?_⟩
      simp only [multiIndexPartialDeriv_zero, multiIndexAbs_zero, Nat.cast_zero, sub_zero,
        zpow_zero, mul_one]
      rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hcMin (hge hφ y hy)))]
      exact inv_anti₀ hcMin (hge hφ y hy)
  | n + 1, g, hg, hge => by
      have hinv_n := HasWeightedBounds.inv_of_ge hcMin n (hg.mono (Nat.le_succ n)) hge
      have hinv0 := HasWeightedBounds.inv_of_ge hcMin 0 (hg.mono (Nat.zero_le _)) hge
      refine hasWeightedBounds_succ_of_coordPartialDeriv hinv0 fun j ↦ ?_
      have hsq : HasWeightedBounds d M n 0 (fun φ y ↦ (g φ y)⁻¹ * (g φ y)⁻¹) := by
        simpa using HasWeightedBounds.mul n hinv_n hinv_n
      have hprod : HasWeightedBounds d M n (-1)
          (fun φ y ↦ (-1 : ℝ) * (coordPartialDeriv j (g φ) y * ((g φ y)⁻¹ * (g φ y)⁻¹))) := by
        have h1 := HasWeightedBounds.mul n (hg.deriv j) hsq
        simpa using h1.const_mul (-1)
      refine (by simpa using hprod : HasWeightedBounds d M n (0 - 1) _).congr_on
        fun {φ} hφ y hy ↦ ?_
      have hopen := isOpen_hypograph hφ.continuous
      have hgy : g φ y ≠ 0 := (lt_of_lt_of_le hcMin (hge hφ y hy)).ne'
      have hgd : HasFDerivAt (g φ) (fderiv ℝ (g φ) y) y :=
        (((hg.1 hφ).contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      have hfd : HasFDerivAt (fun y ↦ (g φ y)⁻¹) (-(g φ y ^ 2)⁻¹ • fderiv ℝ (g φ) y) y :=
        (hasDerivAt_inv hgy).comp_hasFDerivAt y hgd
      rw [coordPartialDeriv_apply, hfd.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul, ← coordPartialDeriv_apply]
      field_simp [hgy]

private theorem HasUpperWeightedBounds.deriv {d : ℕ} {M : ℝ≥0} {n : ℕ} {p : ℤ}
    {F : (EuclidD d → ℝ) → EuclidD1 d → ℝ} (hF : HasUpperWeightedBounds d M (n + 1) p F)
    (j : Fin (d + 1)) :
    HasUpperWeightedBounds d M n (p - 1) (fun φ ↦ coordPartialDeriv j (F φ)) := by
  refine ⟨fun {φ} hφ ↦ contDiffOn_coordPartialDeriv (isOpen_upperHalf d) (hF.1 hφ) j,
    fun α hα ↦ ?_⟩
  have hle : multiIndexAbs (α + unitMultiIndex j) ≤ n + 1 := by
    rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega
  obtain ⟨C, hC, hbd⟩ := hF.2 (α + unitMultiIndex j) hle
  refine ⟨C, hC, fun {φ} hφ x hx ↦ ?_⟩
  have heq : multiIndexPartialDeriv α (coordPartialDeriv j (F φ)) x =
      multiIndexPartialDeriv (α + unitMultiIndex j) (F φ) x := by
    rw [multiIndexPartialDeriv_add_on (isOpen_upperHalf d) α (unitMultiIndex j) (hF.1 hφ) hx]
    simp [unitMultiIndex, multiIndexPartialDeriv_single]
  have hexp : p - 1 - (multiIndexAbs α : ℤ) =
      p - (multiIndexAbs (α + unitMultiIndex j) : ℤ) := by
    rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; push_cast; ring
  rw [heq, hexp]
  exact hbd hφ x hx

private theorem hasWeightedBounds_comp_thetaInv {d : ℕ} {M : ℝ≥0} {n : ℕ}
    (hδ : HasWeightedBounds d M n 1 (fun φ ↦ rawRegDist φ M)) :
    ∀ (m : ℕ), m ≤ n → ∀ (p : ℤ) (F : (EuclidD d → ℝ) → EuclidD1 d → ℝ),
      HasUpperWeightedBounds d M m p F →
      HasWeightedBounds d M m p (fun φ y ↦ F φ (thetaInv φ M y))
  | 0, _, p, F, hF => by
      refine ⟨fun {φ} hφ ↦ (hF.1 hφ).comp (contDiffOn_thetaInv hφ)
          fun y hy ↦ (thetaInv_spec hφ hy).1,
        fun α hα ↦ ?_⟩
      have h0 : multiIndexAbs α = 0 := by omega
      obtain rfl := eq_zero_of_multiIndexAbs_eq_zero h0
      obtain ⟨C, hC, hbd⟩ := hF.2 0 (by simp [multiIndexAbs_zero])
      refine ⟨C, hC, fun {φ} hφ y hy ↦ ?_⟩
      simpa [rawRegDist, multiIndexPartialDeriv_zero, multiIndexAbs_zero] using
        hbd hφ (thetaInv φ M y) (thetaInv_spec hφ hy).1
  | m + 1, hmn, p, F, hF => by
      have h0 : HasWeightedBounds d M 0 p (fun φ y ↦ F φ (thetaInv φ M y)) :=
        hasWeightedBounds_comp_thetaInv hδ 0 (Nat.zero_le n) p F
          ⟨hF.1, fun α hα ↦ hF.2 α (by omega)⟩
      refine hasWeightedBounds_succ_of_coordPartialDeriv h0 fun j ↦ ?_
      have hF_last := hasWeightedBounds_comp_thetaInv hδ m (by omega) (p - 1)
        (fun φ ↦ coordPartialDeriv (Fin.last d) (F φ)) (hF.deriv (Fin.last d))
      have hδj : HasWeightedBounds d M m 0 (fun φ ↦ coordPartialDeriv j (rawRegDist φ M)) := by
        have := (hδ.mono hmn).deriv j
        simpa using this
      have hprod : HasWeightedBounds d M m (p - 1)
          (fun φ y ↦ coordPartialDeriv (Fin.last d) (F φ) (thetaInv φ M y) *
            coordPartialDeriv j (rawRegDist φ M) y) := by
        simpa using HasWeightedBounds.mul m hF_last hδj
      by_cases hj : j = Fin.last d
      · subst hj
        refine hprod.congr_on fun {φ} hφ y hy ↦ ?_
        simpa using (coordPartialDeriv_comp_thetaInv hφ (hF.1 hφ) (Fin.last d) hy).symm
      · have hFj := hasWeightedBounds_comp_thetaInv hδ m (by omega) (p - 1)
          (fun φ ↦ coordPartialDeriv j (F φ)) (hF.deriv j)
        refine (hFj.add hprod).congr_on fun {φ} hφ y hy ↦ ?_
        simpa [hj] using (coordPartialDeriv_comp_thetaInv hφ (hF.1 hφ) j hy).symm

private theorem hasUpperWeightedBounds_coordPartialDeriv_steinRegProfile (d : ℕ) (M : ℝ≥0)
    (n : ℕ) (j : Fin (d + 1)) :
    HasUpperWeightedBounds d M n 0 (fun φ ↦ coordPartialDeriv j (steinRegProfile φ)) := by
  refine ⟨fun {φ} hφ ↦ contDiffOn_coordPartialDeriv (isOpen_upperHalf d)
    (contDiffOn_steinRegProfile hφ.continuous) j, fun α _ ↦ ?_⟩
  refine ⟨steinRegProfileDerivConst (α + unitMultiIndex j) * (M : ℝ),
    mul_nonneg (steinRegProfileDerivConst_nonneg _) M.coe_nonneg, fun {φ} hφ x hx ↦ ?_⟩
  have heq : multiIndexPartialDeriv α (coordPartialDeriv j (steinRegProfile φ)) x =
      multiIndexPartialDeriv (α + unitMultiIndex j) (steinRegProfile φ) x := by
    rw [multiIndexPartialDeriv_add_on (isOpen_upperHalf d) α (unitMultiIndex j)
      (contDiffOn_steinRegProfile hφ.continuous) hx]
    simp [unitMultiIndex, multiIndexPartialDeriv_single]
  have h1 : 1 ≤ ∑ i, (α + unitMultiIndex j) i := by
    change 1 ≤ multiIndexAbs (α + unitMultiIndex j)
    rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega
  have hexp : 0 - (multiIndexAbs α : ℤ) =
      1 - (∑ i, (α + unitMultiIndex j) i : ℤ) := by
    rw [← Nat.cast_sum]
    change 0 - (multiIndexAbs α : ℤ) = 1 - (multiIndexAbs (α + unitMultiIndex j) : ℤ)
    rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; push_cast; ring
  rw [heq, hexp]
  exact abs_multiIndexPartialDeriv_steinRegProfile_le hφ h1 hx

private theorem hasWeightedBounds_rawRegDist (d : ℕ) (M : ℝ≥0) :
    ∀ n : ℕ, HasWeightedBounds d M n 1 (fun φ ↦ rawRegDist φ M)
  | 0 => by
      refine ⟨fun {φ} hφ ↦ contDiffOn_rawRegDist hφ, fun α hα ↦ ?_⟩
      have h0 : multiIndexAbs α = 0 := by omega
      obtain rfl := eq_zero_of_multiIndexAbs_eq_zero h0
      refine ⟨1, zero_le_one, fun {φ} hφ y hy ↦ ?_⟩
      simp [multiIndexPartialDeriv_zero, multiIndexAbs_zero, abs_of_pos (rawRegDist_pos hφ hy)]
  | n + 1 => by
      have ih := hasWeightedBounds_rawRegDist d M n
      have h0 := hasWeightedBounds_rawRegDist d M 0
      have hcomp : ∀ k : Fin (d + 1), HasWeightedBounds d M n 0
          (fun φ y ↦ coordPartialDeriv k (steinRegProfile φ) (thetaInv φ M y)) := fun k ↦
        hasWeightedBounds_comp_thetaInv ih n le_rfl 0 _
          (hasUpperWeightedBounds_coordPartialDeriv_steinRegProfile d M n k)
      have hdenom : HasWeightedBounds d M n 0
          (fun φ y ↦ slopeShift d M -
            coordPartialDeriv (Fin.last d) (steinRegProfile φ) (thetaInv φ M y)) := by
        have hneg := (hcomp (Fin.last d)).const_mul (-1)
        have hsum := (hasWeightedBounds_const d M n (slopeShift d M)).add hneg
        exact hsum.congr_on fun {_} _ _ _ ↦ by ring
      have hdenom_ge : ∀ {φ : EuclidD d → ℝ}, LipschitzWith M φ → ∀ y ∈ hypograph φ,
          (1 : ℝ) ≤ slopeShift d M -
            coordPartialDeriv (Fin.last d) (steinRegProfile φ) (thetaInv φ M y) := by
        intro φ hφ y hy
        have hbd := (abs_le.mp (coordPartialDeriv_last_steinRegProfile_le hφ
          (thetaInv_spec hφ hy).1)).2
        unfold slopeShift; linarith [M.coe_nonneg]
      have hinv := hdenom.inv_of_ge zero_lt_one n hdenom_ge
      refine hasWeightedBounds_succ_of_coordPartialDeriv h0 fun j ↦ ?_
      by_cases hj : j = Fin.last d
      · subst hj
        have hneg := hinv.const_mul (-1)
        refine (by simpa using hneg : HasWeightedBounds d M n (1 - 1) _).congr_on
          fun {φ} hφ y hy ↦ ?_
        rw [coordPartialDeriv_rawRegDist_formula hφ (Fin.last d) hy]
        simp [div_eq_mul_inv]
      · have hprod := HasWeightedBounds.mul n (hcomp j) hinv
        refine (by simpa using hprod : HasWeightedBounds d M n (1 - 1) _).congr_on
          fun {φ} hφ y hy ↦ ?_
        rw [coordPartialDeriv_rawRegDist_formula hφ j hy]
        simp [hj, div_eq_mul_inv]

/-- Uniform weighted higher-order derivative bounds `|∂^α δ*(y)| ≤ C(d, M, α) · δ*(y)^(1 - |α|)`
on `hypograph φ`, with `C ≥ 0` independent of `φ`. -/
theorem exists_steinRegDist_deriv_bound (d : ℕ) (M : ℝ≥0) (α : Fin (d + 1) → ℕ) :
    ∃ C ≥ 0, ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, LipschitzWith M φ →
      ∀ y ∈ hypograph φ,
        |multiIndexPartialDeriv α (steinRegDist φ M) y| ≤
          C * (steinRegDist φ M y) ^ (1 - (∑ i, α i : ℤ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := (hasWeightedBounds_rawRegDist d M (multiIndexAbs α)).2 α le_rfl
  have hcpos := regDistScale_pos d M
  refine ⟨C₀ * (regDistScale d M) ^ (multiIndexAbs α : ℕ),
    mul_nonneg hC₀ (pow_nonneg hcpos.le _), fun {φ} hφ y hy ↦ ?_⟩
  rw [show steinRegDist φ M = fun z ↦ regDistScale d M * rawRegDist φ M z from rfl,
    multiIndexPartialDeriv_const_mul_on (isOpen_hypograph hφ.continuous) α _
      (contDiffOn_rawRegDist hφ) hy,
    abs_mul, abs_of_pos hcpos, ← Nat.cast_sum, show (∑ i, α i) = multiIndexAbs α from rfl]
  have hpow : regDistScale d M * C₀ =
      C₀ * (regDistScale d M) ^ (multiIndexAbs α : ℕ) *
        (regDistScale d M) ^ (1 - (multiIndexAbs α : ℤ)) := by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hcpos.ne']
    have hexp : (multiIndexAbs α : ℤ) + (1 - (multiIndexAbs α : ℤ)) = 1 := by ring
    rw [hexp, zpow_one, mul_comm]
  change regDistScale d M * |multiIndexPartialDeriv α (rawRegDist φ M) y| ≤
    C₀ * (regDistScale d M) ^ (multiIndexAbs α : ℕ) *
      (regDistScale d M * rawRegDist φ M y) ^ (1 - (multiIndexAbs α : ℤ))
  calc regDistScale d M * |multiIndexPartialDeriv α (rawRegDist φ M) y|
      ≤ regDistScale d M * (C₀ * (rawRegDist φ M y) ^ (1 - (multiIndexAbs α : ℤ))) :=
        mul_le_mul_of_nonneg_left (hbd hφ y hy) hcpos.le
    _ = (regDistScale d M * C₀) * (rawRegDist φ M y) ^ (1 - (multiIndexAbs α : ℤ)) := by ring
    _ = (C₀ * (regDistScale d M) ^ (multiIndexAbs α : ℕ) *
          (regDistScale d M) ^ (1 - (multiIndexAbs α : ℤ))) *
          (rawRegDist φ M y) ^ (1 - (multiIndexAbs α : ℤ)) := by rw [hpow]
    _ = C₀ * (regDistScale d M) ^ (multiIndexAbs α : ℕ) *
          (regDistScale d M * rawRegDist φ M y) ^ (1 - (multiIndexAbs α : ℤ)) := by
        rw [mul_zpow, ← mul_assoc]

/-! ### Unconditional non-vacuity witnesses -/

-- Witness 1: M = 0 in dimension d = 0 (constant profile on ℝ⁰, hypograph in ℝ¹).
private example :
    let φ : EuclideanSpace ℝ (Fin 0) → ℝ := fun _ ↦ (0 : ℝ)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    LipschitzWith 0 φ ∧ y ∈ hypograph φ ∧ 0 < steinRegDist φ 0 y ∧
      coordPartialDeriv (Fin.last 0) (steinRegDist φ 0) y ≤ -2 := by
  refine ⟨LipschitzWith.const 0, ?_, ?_, ?_⟩
  · change (-1 : ℝ) < 0; norm_num
  · exact steinRegDist_pos (LipschitzWith.const 0) (by change (-1 : ℝ) < 0; norm_num)
  · exact coordPartialDeriv_last_steinRegDist_le (LipschitzWith.const 0)
      (by change (-1 : ℝ) < 0; norm_num)

-- Witness 2: M = 1 in dimension d = 2 (non-constant norm profile φ(x') = ‖x'‖).
private example :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x' ↦ ‖x'‖
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -1]
    LipschitzWith 1 φ ∧ y ∈ hypograph φ ∧ 2 ≤ steinRegDist φ 1 y := by
  have hlip : LipschitzWith 1 (fun x' : EuclideanSpace ℝ (Fin 2) ↦ ‖x'‖) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le a b
  have hy : (WithLp.toLp 2 ![0, 0, -1] : EuclideanSpace ℝ (Fin 3)) ∈
      hypograph (fun x' : EuclideanSpace ℝ (Fin 2) ↦ ‖x'‖) := by
    change (-1 : ℝ) < ‖tangentialCoord (WithLp.toLp 2 ![0, 0, -1] : EuclideanSpace ℝ (Fin 3))‖
    have htan : tangentialCoord (WithLp.toLp 2 ![0, 0, -1] : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext i; fin_cases i <;> simp
    rw [htan, norm_zero]
    norm_num
  refine ⟨hlip, hy, ?_⟩
  have h2 := two_mul_sub_le_steinRegDist hlip hy
  have htan : tangentialCoord (WithLp.toLp 2 ![0, 0, -1] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i; fin_cases i <;> simp
  have hlast : (WithLp.toLp 2 ![0, 0, -1] : EuclideanSpace ℝ (Fin 3)) (Fin.last 2) = -1 := by
    simp [Fin.last]
  rw [htan, norm_zero, hlast] at h2
  linarith

end SteinRegularizedDistance

end PaperLib.Analysis.Sobolev
