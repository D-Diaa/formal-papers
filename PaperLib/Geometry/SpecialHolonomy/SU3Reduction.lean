/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SpecialHolonomy.SU3Structure

/-!
# Algebraic Reductions of $G_2$, $\mathrm{Spin}(7)$, and $\mathrm{SU}(4)$ to $\mathrm{SU}(3)$

Pointwise multilinear algebra for three geometric reductions to $\mathrm{SU}(3)$-structures:
1. Hypersurface induction and the Apostolov–Salamon weighted $G_2 \to \mathrm{SU}(3)$ ansatz on
   `EuclideanSpace ℝ (Fin 7)`, including weighted Hodge duality and volume scaling for all `H > 0`.
2. The $\mathbb{T}^2$-quotient of $\mathrm{Spin}(7)$ to $\mathrm{SU}(3)$ on
   `EuclideanSpace ℝ (Fin 8)`, including self-duality under the weighted Hodge star and the volume
   identity `(1 / 14) • (Φ ∧ Φ) = (s ^ (4 / 3) * H ^ 2) • vol₈` for all `s > 0, H > 0`.
3. The algebraic $\mathrm{SU}(4) \hookrightarrow \mathrm{Spin}(7)$ Calabi calibration identity
   `(1 / 2) • (ω̂ ∧ ω̂) + Re(Ω̂) = η ∧ φ + s ^ (4 / 3) • (⋆_φ φ)`, orthogonality/compatibility
   identities on general real seminormed spaces, and the Calabi metric on
   `EuclideanSpace ℝ (Fin 8)`.
4. Positive non-degeneracy witnesses and negative sharpness witnesses (`s = 0`, `H = 0`, distinct
   parameters).

## Main declarations

* `SpecialHolonomy.asStdOrientation7`, `SpecialHolonomy.su3Proj7To6`,
  `SpecialHolonomy.su3Incl6To7`, `SpecialHolonomy.asXi7`: standard orientation, projection,
  inclusion, and connection `1`-form on `EuclideanSpace ℝ (Fin 7)`.
* `SpecialHolonomy.asG2Form`, `SpecialHolonomy.asG2DualForm`, `SpecialHolonomy.asG2Scale`,
  `SpecialHolonomy.asG2Metric`, `SpecialHolonomy.asHodgeStar`: Apostolov–Salamon weighted
  $G_2 \to \mathrm{SU}(3)$ forms, metric, Hodge star, `asHodgeStar_asG2Form`,
  `asG2Form_wedge_asG2DualForm`, and hypersurface contractions `curryLeft_asG2Form_zero`,
  `asG2Form_restrict`, `neg_curryLeft_asG2DualForm_zero`.
* `SpecialHolonomy.torusStdOrientation8`, `SpecialHolonomy.su3Proj8To7`,
  `SpecialHolonomy.su3Proj8To6`, `SpecialHolonomy.torusEta8`, `SpecialHolonomy.torusXi8`:
  orientation, projections, and connection `1`-forms on `EuclideanSpace ℝ (Fin 8)`.
* `SpecialHolonomy.spin7TorusForm`, `SpecialHolonomy.spin7TorusScale`,
  `SpecialHolonomy.spin7TorusMetric`, `SpecialHolonomy.spin7TorusHodgeStar`:
  $\mathbb{T}^2$-quotient $\mathrm{Spin}(7)$ `4`-form, metric, self-duality
  (`spin7TorusHodgeStar_self`), and volume identity (`spin7TorusForm_wedge_self`).
* `SpecialHolonomy.calabiSU4Omega`, `SpecialHolonomy.calabiSU4ReOmega`,
  `SpecialHolonomy.calabiSU4ImOmega`, `SpecialHolonomy.calabiG2Form`,
  `SpecialHolonomy.calabiG2DualForm`, `SpecialHolonomy.calabiSU4Metric`,
  `SpecialHolonomy.calabiSU4_calibration_eq_spin7`: Calabi
  $\mathrm{SU}(4) \hookrightarrow \mathrm{Spin}(7)$ forms, calibration identity, compatibility
  relations, and metric comparison.
-/

public section

noncomputable section

open Module exteriorPower TauCeti
open scoped RealInnerProductSpace EuclideanSpace

namespace SpecialHolonomy

/-! ### 1. Hypersurface induction & Apostolov–Salamon weighted $G_2 \to \mathrm{SU}(3)$ -/

section ApostolovSalamon

/-- The standard positive orientation on `EuclideanSpace ℝ (Fin 7)`. -/
def asStdOrientation7 : Orientation ℝ (EuclideanSpace ℝ (Fin 7)) (Fin 7) :=
  (EuclideanSpace.basisFun (Fin 7) ℝ).toBasis.orientation

theorem asStdOrientation7_def :
    asStdOrientation7 = (EuclideanSpace.basisFun (Fin 7) ℝ).toBasis.orientation := by rfl

/-- The standard Euclidean volume form on `EuclideanSpace ℝ (Fin 7)` is nonzero. -/
theorem asStdOrientation7_volumeFormL_ne_zero : asStdOrientation7.volumeFormL ≠ 0 := by
  intro h
  have h1 := asStdOrientation7.volumeFormL_apply_orthonormal
    (EuclideanSpace.basisFun (Fin 7) ℝ) rfl
  rw [h] at h1; change (0 : ℝ) = 1 at h1; norm_num at h1

/-- Coordinate projection `EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 6)` dropping
coordinate `0`. -/
def su3Proj7To6 : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x i.succ)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

/-- Coordinatewise action of `su3Proj7To6`. -/
@[simp] theorem su3Proj7To6_apply (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 6) :
    su3Proj7To6 x i = x i.succ := by rfl

/-- Coordinate inclusion `EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 7)` inserting `0`
in slot `0`. -/
def su3Incl6To7 : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.cons 0 (fun i ↦ x i))
      map_add' := fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }

/-- Zeroth coordinate of `su3Incl6To7 x` is `0`. -/
@[simp] theorem su3Incl6To7_apply_zero (x : EuclideanSpace ℝ (Fin 6)) :
    su3Incl6To7 x 0 = 0 := by rfl

/-- Successor coordinates of `su3Incl6To7 x` recover `x`. -/
@[simp] theorem su3Incl6To7_apply_succ (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    su3Incl6To7 x i.succ = x i := by rfl

/-- `su3Proj7To6` is left-inverse to `su3Incl6To7`. -/
@[simp] theorem su3Proj7To6_comp_su3Incl6To7 :
    su3Proj7To6.comp su3Incl6To7 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 6)) := by
  ext x i; rfl

/-- Connection `1`-form `ξ = dx₀` on `EuclideanSpace ℝ (Fin 7)`. -/
def asXi7 : EuclideanSpace ℝ (Fin 7) [⋀^Fin 1]→L[ℝ] ℝ := su3Form ![0]

theorem asXi7_def : asXi7 = su3Form ![0] := by rfl

/-- Apostolov–Salamon weighted $G_2$ `3`-form
`φ_H = ξ ∧ π^* ω₀ + H^(3/2) • π^* Ω⁺₀` on `EuclideanSpace ℝ (Fin 7)`. -/
def asG2Form (H : ℝ) : EuclideanSpace ℝ (Fin 7) [⋀^Fin 3]→L[ℝ] ℝ :=
  asXi7.wedge (stdSU3Omega.compContinuousLinearMap su3Proj7To6) +
    (H ^ (3 / 2 : ℝ)) • stdSU3PsiPlus.compContinuousLinearMap su3Proj7To6

theorem asG2Form_def (H : ℝ) :
    asG2Form H =
      asXi7.wedge (stdSU3Omega.compContinuousLinearMap su3Proj7To6) +
        (H ^ (3 / 2 : ℝ)) • stdSU3PsiPlus.compContinuousLinearMap su3Proj7To6 := by rfl

/-- Apostolov–Salamon weighted dual $G_2$ `4`-form
`⋆_H φ_H = (1/2) H² • π^*(ω₀ ∧ ω₀) - H^(1/2) • (ξ ∧ π^* Ω⁻₀)`. -/
def asG2DualForm (H : ℝ) : EuclideanSpace ℝ (Fin 7) [⋀^Fin 4]→L[ℝ] ℝ :=
  ((1 / 2 : ℝ) * H ^ 2) • ((stdSU3Omega.wedge stdSU3Omega).compContinuousLinearMap su3Proj7To6) -
    (H ^ (1 / 2 : ℝ)) • (asXi7.wedge (stdSU3PsiMinus.compContinuousLinearMap su3Proj7To6))

theorem asG2DualForm_def (H : ℝ) :
    asG2DualForm H =
      ((1 / 2 : ℝ) * H ^ 2) •
        ((stdSU3Omega.wedge stdSU3Omega).compContinuousLinearMap su3Proj7To6) -
      (H ^ (1 / 2 : ℝ)) • (asXi7.wedge (stdSU3PsiMinus.compContinuousLinearMap su3Proj7To6)) := by
  rfl

private def asScaleWeights (H : ℝ) (i : Fin 7) : ℝ :=
  if i = 0 then H⁻¹ else H ^ (1 / 2 : ℝ)

private lemma asScaleWeights_ne_zero {H : ℝ} (hH : 0 < H) (i : Fin 7) :
    asScaleWeights H i ≠ 0 := by
  unfold asScaleWeights; split_ifs
  · exact inv_ne_zero hH.ne'
  · exact (Real.rpow_pos_of_pos hH _).ne'

/-- Diagonal scaling map `T_H : ℝ⁷ →L[ℝ] ℝ⁷` implementing `g_H = H⁻² ξ² + H g₆`. -/
def asG2Scale (H : ℝ) : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  diagCLM (asScaleWeights H)

/-- For `H > 0`, `asG2Scale H` as a continuous linear equivalence. -/
def asG2ScaleEquiv (H : ℝ) (hH : 0 < H) :
    EuclideanSpace ℝ (Fin 7) ≃L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  diagCLE (asScaleWeights H) (asScaleWeights_ne_zero hH)

/-- The Apostolov–Salamon weighted metric `g_H(u, v) = H⁻² u₀ v₀ + H ∑_{i=1}^6 uᵢ vᵢ`. -/
def asG2Metric (H : ℝ) (u v : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  H ^ (-2 : ℤ) * u 0 * v 0 + H * ∑ i : Fin 6, u i.succ * v i.succ

theorem asG2Metric_def (H : ℝ) (u v : EuclideanSpace ℝ (Fin 7)) :
    asG2Metric H u v =
      H ^ (-2 : ℤ) * u 0 * v 0 + H * ∑ i : Fin 6, u i.succ * v i.succ := by rfl

/-- `asG2Metric H` is the Euclidean inner product pulled back by `asG2Scale H`. -/
theorem asG2Metric_eq_inner_scale {H : ℝ} (hH : 0 < H) (u v : EuclideanSpace ℝ (Fin 7)) :
    asG2Metric H u v = ⟪asG2Scale H u, asG2Scale H v⟫ := by
  have hsq : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H := by rw [← Real.rpow_add hH]; norm_num
  have hinv : H⁻¹ * H⁻¹ = H ^ (-2 : ℤ) := by rw [zpow_neg, zpow_two, mul_inv]
  rw [asG2Metric, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Finset.mul_sum]
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · simp only [asG2Scale, diagCLM_apply, asScaleWeights, ↓reduceIte]
    rw [← hinv]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [asG2Scale, diagCLM_apply, asScaleWeights, Fin.succ_ne_zero, ↓reduceIte]
    calc H * (u i.succ * v i.succ)
        = (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) * (u i.succ * v i.succ) := by rw [hsq]
      _ = H ^ (1 / 2 : ℝ) * v i.succ * (H ^ (1 / 2 : ℝ) * u i.succ) := by ring

private lemma su3Form_comp_su3Proj7To6 {k : ℕ} (idx : Fin k → Fin 6) :
    (su3Form idx).compContinuousLinearMap su3Proj7To6 = su3Form (fun j ↦ (idx j).succ) := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, su3Form_apply, su3Form_apply]
  congr 1

private lemma asG2Form_eq_sum (H : ℝ) :
    asG2Form H =
      su3Form ![0, 1, 2] + su3Form ![0, 3, 4] + su3Form ![0, 5, 6] +
      (H ^ (3 / 2 : ℝ)) • (su3Form ![1, 3, 5] - su3Form ![1, 4, 6] -
        su3Form ![2, 3, 6] - su3Form ![2, 4, 5]) := by
  rw [asG2Form, stdSU3Omega_def, stdSU3PsiPlus_def, asXi7]
  simp only [su3_comp_add, su3_comp_sub, su3Form_comp_su3Proj7To6,
    ContinuousAlternatingMap.wedge_add_right, su3Form_wedge]
  have h2 (a b : Fin 6) : (fun j : Fin 2 ↦ (![a, b] j).succ) = ![a.succ, b.succ] := by
    ext j; fin_cases j <;> rfl
  have h3 (a b c : Fin 6) :
      (fun j : Fin 3 ↦ (![a, b, c] j).succ) = ![a.succ, b.succ, c.succ] := by
    ext j; fin_cases j <;> rfl
  have hf (a b : Fin 7) : Fin.append ![0] ![a, b] = ![0, a, b] := by ext j; fin_cases j <;> rfl
  simp only [h2, h3, hf]; rfl

private lemma asG2DualForm_eq_sum (H : ℝ) :
    asG2DualForm H =
      (H ^ 2) • (su3Form ![1, 2, 3, 4] + su3Form ![1, 2, 5, 6] + su3Form ![3, 4, 5, 6]) -
      (H ^ (1 / 2 : ℝ)) • (su3Form ![0, 1, 3, 6] + su3Form ![0, 1, 4, 5] +
        su3Form ![0, 2, 3, 5] - su3Form ![0, 2, 4, 6]) := by
  rw [asG2DualForm, stdSU3Omega_wedge_self, stdSU3PsiMinus_def, asXi7]
  simp only [su3_comp_smul, su3_comp_add, su3_comp_sub, su3Form_comp_su3Proj7To6,
    ContinuousAlternatingMap.wedge_add_right, su3_wedge_sub_right, su3Form_wedge, smul_smul]
  have h4 (a b c d : Fin 6) :
      (fun j : Fin 4 ↦ (![a, b, c, d] j).succ) = ![a.succ, b.succ, c.succ, d.succ] := by
    ext j; fin_cases j <;> rfl
  have h3 (a b c : Fin 6) :
      (fun j : Fin 3 ↦ (![a, b, c] j).succ) = ![a.succ, b.succ, c.succ] := by
    ext j; fin_cases j <;> rfl
  have hf (a b c : Fin 7) : Fin.append ![0] ![a, b, c] = ![0, a, b, c] := by
    ext j; fin_cases j <;> rfl
  simp only [h4, h3, hf]
  rw [show (1 / 2 : ℝ) * H ^ 2 * 2 = H ^ 2 by ring]; rfl

/-- At `H = 1`, the Euclidean Hodge star on `EuclideanSpace ℝ (Fin 7)` maps `asG2Form 1` to
`asG2DualForm 1`. -/
theorem formHodgeStar_asG2Form_one :
    asStdOrientation7.formHodgeStar (by rw [finrank_euclideanSpace_fin]) (asG2Form 1) =
      asG2DualForm 1 := by
  have h1 : asG2Form 1 = su3Form ![0, 1, 2] + su3Form ![0, 3, 4] + su3Form ![0, 5, 6] +
      (su3Form ![1, 3, 5] - su3Form ![1, 4, 6] - su3Form ![2, 3, 6] - su3Form ![2, 4, 5]) := by
    simpa using asG2Form_eq_sum 1
  have h2 : asG2DualForm 1 = (su3Form ![1, 2, 3, 4] + su3Form ![1, 2, 5, 6] +
      su3Form ![3, 4, 5, 6]) - (su3Form ![0, 1, 3, 6] + su3Form ![0, 1, 4, 5] +
        su3Form ![0, 2, 3, 5] - su3Form ![0, 2, 4, 6]) := by
    simpa using asG2DualForm_eq_sum 1
  rw [asStdOrientation7, h1, h2]; simp only [map_add, map_sub]
  have s012 := formHodgeStar_su3Form (n := 7) (u := ![0, 1, 2]) (w := ![3, 4, 5, 6]) rfl
    (by decide) (by decide) [] (by ext i; fin_cases i <;> decide) (by decide) (by decide)
  have s034 := formHodgeStar_su3Form (n := 7) (u := ![0, 3, 4]) (w := ![1, 2, 5, 6]) rfl
    (by decide) (by decide) [(1, 3), (2, 4)] (by ext i; fin_cases i <;> decide)
    (by decide) (by decide)
  have s056 := formHodgeStar_su3Form (n := 7) (u := ![0, 5, 6]) (w := ![1, 2, 3, 4]) rfl
    (by decide) (by decide) [(1, 3), (2, 4), (3, 5), (4, 6)] (by ext i; fin_cases i <;> decide)
    (by decide) (by decide)
  have s135 := formHodgeStar_su3Form (n := 7) (u := ![1, 3, 5]) (w := ![0, 2, 4, 6]) rfl
    (by decide) (by decide) [(0, 3), (1, 3), (2, 4), (4, 5)] (by ext i; fin_cases i <;> decide)
    (by decide) (by decide)
  have s146 := formHodgeStar_su3Form (n := 7) (u := ![1, 4, 6]) (w := ![0, 2, 3, 5]) rfl
    (by decide) (by decide) [(0, 3), (1, 3), (2, 4), (3, 5), (4, 5), (5, 6)]
    (by ext i; fin_cases i <;> decide) (by decide) (by decide)
  have s236 := formHodgeStar_su3Form (n := 7) (u := ![2, 3, 6]) (w := ![0, 1, 4, 5]) rfl
    (by decide) (by decide) [(0, 3), (1, 4), (2, 3), (3, 4), (4, 5), (5, 6)]
    (by ext i; fin_cases i <;> decide) (by decide) (by decide)
  have s245 := formHodgeStar_su3Form (n := 7) (u := ![2, 4, 5]) (w := ![0, 1, 3, 6]) rfl
    (by decide) (by decide) [(0, 3), (1, 4), (2, 3), (3, 5)]
    (by ext i; fin_cases i <;> decide) (by decide) (by decide)
  rw [s012, s034, s056, s135, s146, s236, s245]; abel

/-- Squared Gram norm `‖asG2Form 1‖² = 7` on `EuclideanSpace ℝ (Fin 7)`. -/
theorem alternatingFormInner_asG2Form_one_self :
    alternatingFormInner (EuclideanSpace ℝ (Fin 7)) 3 (asG2Form 1) (asG2Form 1) = 7 := by
  let S : Fin 7 → Fin 3 → Fin 7 :=
    ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 3, 5], ![1, 4, 6], ![2, 3, 6], ![2, 4, 5]]
  let c : Fin 7 → ℝ := ![1, 1, 1, 1, -1, -1, -1]
  have hrep : asG2Form 1 = alternatingFormEquiv _ 3 (∑ i : Fin 7, c i • su3Vec (S i)) := by
    rw [map_sum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, map_smul, S, c,
      Matrix.cons_val_zero, Matrix.cons_val_succ, one_smul, neg_one_smul ℝ]
    have h1 := asG2Form_eq_sum 1
    simp only [Real.one_rpow, one_smul] at h1
    rw [h1]; simp only [su3Form_def]; abel
  rw [hrep, alternatingFormInner_alternatingFormEquiv,
    inner_sum_su3Vec S c (fun i ↦ by fin_cases i <;> decide) (by decide)]
  norm_num [c, Fin.sum_univ_succ]

/-- At `H = 1`, `φ₁ ∧ (⋆ φ₁) = 7 • vol₇`. -/
theorem asG2Form_one_wedge_asG2DualForm_one :
    (asG2Form 1).wedge (asG2DualForm 1) = (7 : ℝ) • asStdOrientation7.volumeFormL := by
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hw := asStdOrientation7.wedge_formHodgeStar_apply
    (by rw [finrank_euclideanSpace_fin] : 3 + 4 = finrank ℝ (EuclideanSpace ℝ (Fin 7)))
    (asG2Form 1) (asG2Form 1) v
  rw [formHodgeStar_asG2Form_one, alternatingFormInner_asG2Form_one_self] at hw
  have hv : v ∘ finCongr (rfl : 7 = 3 + 4) = v := by ext i; rfl
  rw [hw, show v ∘ finCongr _ = v from hv, Orientation.volumeFormL_apply]

/-- For every `H > 0`, `asG2Form H` is the pullback of `asG2Form 1` by `asG2Scale H`. -/
theorem asG2Form_eq_pullback {H : ℝ} (hH : 0 < H) :
    asG2Form H = (asG2Form 1).compContinuousLinearMap (asG2Scale H) := by
  have h1 : asG2Form 1 = su3Form ![0, 1, 2] + su3Form ![0, 3, 4] + su3Form ![0, 5, 6] +
      (su3Form ![1, 3, 5] - su3Form ![1, 4, 6] - su3Form ![2, 3, 6] - su3Form ![2, 4, 5]) := by
    simpa using asG2Form_eq_sum 1
  have hsq : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H := by rw [← Real.rpow_add hH]; norm_num
  have c0 (i j : Fin 7) (hi : i ≠ 0) (hj : j ≠ 0) :
      ∏ k : Fin 3, asScaleWeights H (![0, i, j] k) = 1 := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      asScaleWeights, hi, hj, ↓reduceIte]
    rw [mul_assoc, hsq, inv_mul_cancel₀ hH.ne']
  have c3 (i j l : Fin 7) (hi : i ≠ 0) (hj : j ≠ 0) (hl : l ≠ 0) :
      ∏ k : Fin 3, asScaleWeights H (![i, j, l] k) = H ^ (3 / 2 : ℝ) := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      asScaleWeights, hi, hj, hl, ↓reduceIte]
    rw [← Real.rpow_add hH, ← Real.rpow_add hH]; norm_num
  rw [asG2Form_eq_sum H, h1, asG2Scale]
  simp only [su3_comp_add, su3_comp_sub, su3Form_comp_diagCLM,
    c0 1 2 (by decide) (by decide), c0 3 4 (by decide) (by decide), c0 5 6 (by decide) (by decide),
    c3 1 3 5 (by decide) (by decide) (by decide), c3 1 4 6 (by decide) (by decide) (by decide),
    c3 2 3 6 (by decide) (by decide) (by decide), c3 2 4 5 (by decide) (by decide) (by decide),
    one_smul, smul_sub]

/-- For every `H > 0`, `asG2DualForm H` is the pullback of `asG2DualForm 1` by `asG2Scale H`. -/
theorem asG2DualForm_eq_pullback {H : ℝ} (hH : 0 < H) :
    asG2DualForm H = (asG2DualForm 1).compContinuousLinearMap (asG2Scale H) := by
  have h1 : asG2DualForm 1 = (su3Form ![1, 2, 3, 4] + su3Form ![1, 2, 5, 6] +
      su3Form ![3, 4, 5, 6]) - (su3Form ![0, 1, 3, 6] + su3Form ![0, 1, 4, 5] +
        su3Form ![0, 2, 3, 5] - su3Form ![0, 2, 4, 6]) := by
    simpa using asG2DualForm_eq_sum 1
  have hsq : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H := by rw [← Real.rpow_add hH]; norm_num
  have c4 (a b c d : Fin 7) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
      ∏ k : Fin 4, asScaleWeights H (![a, b, c, d] k) = H ^ 2 := by
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      asScaleWeights, ha, hb, hc, hd, ↓reduceIte]
    calc _ = (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) * (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) := by ring
      _ = H ^ 2 := by rw [hsq, sq]
  have c1 (a b c : Fin 7) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
      ∏ k : Fin 4, asScaleWeights H (![0, a, b, c] k) = H ^ (1 / 2 : ℝ) := by
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      asScaleWeights, ha, hb, hc, ↓reduceIte]
    calc _ = (H⁻¹ * (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ))) * H ^ (1 / 2 : ℝ) := by ring
      _ = H ^ (1 / 2 : ℝ) := by rw [hsq, inv_mul_cancel₀ hH.ne', one_mul]
  rw [asG2DualForm_eq_sum H, h1, asG2Scale]
  simp only [su3_comp_add, su3_comp_sub, su3Form_comp_diagCLM,
    c4 1 2 3 4 (by decide) (by decide) (by decide) (by decide),
    c4 1 2 5 6 (by decide) (by decide) (by decide) (by decide),
    c4 3 4 5 6 (by decide) (by decide) (by decide) (by decide),
    c1 1 3 6 (by decide) (by decide) (by decide), c1 1 4 5 (by decide) (by decide) (by decide),
    c1 2 3 5 (by decide) (by decide) (by decide), c1 2 4 6 (by decide) (by decide) (by decide),
    smul_add, smul_sub]

/-- The Hodge star operator on `EuclideanSpace ℝ (Fin 7)` induced by the Apostolov–Salamon
weighted metric `g_H = H⁻² ξ² + H g₆`. -/
def asHodgeStar (H : ℝ) (hH : 0 < H) {k l : ℕ} (hkl : k + l = 7) :
    (EuclideanSpace ℝ (Fin 7) [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 7) [⋀^Fin l]→L[ℝ] ℝ) :=
  scaledHodgeStar (asScaleWeights H) (asScaleWeights_ne_zero hH) hkl

/-- Weighted Apostolov–Salamon Hodge duality for ALL `H > 0`:
`⋆_H (asG2Form H) = asG2DualForm H`. -/
theorem asHodgeStar_asG2Form {H : ℝ} (hH : 0 < H) :
    asHodgeStar H hH (by decide : 3 + 4 = 7) (asG2Form H) = asG2DualForm H := by
  rw [asG2Form_eq_pullback hH, asHodgeStar, asG2Scale, scaledHodgeStar_comp_diagCLM]
  change (asStdOrientation7.formHodgeStar _ (asG2Form 1)).compContinuousLinearMap (asG2Scale H) = _
  rw [formHodgeStar_asG2Form_one, ← asG2DualForm_eq_pullback hH]

/-- For ALL `H > 0`, `(asG2Form H) ∧ (asG2DualForm H) = (7 * H ^ 2) • vol₇`. -/
theorem asG2Form_wedge_asG2DualForm {H : ℝ} (hH : 0 < H) :
    (asG2Form H).wedge (asG2DualForm H) = (7 * H ^ 2) • asStdOrientation7.volumeFormL := by
  rw [asG2Form_eq_pullback hH, asG2DualForm_eq_pullback hH,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap, asG2Form_one_wedge_asG2DualForm_one,
    su3_comp_smul, asStdOrientation7, ← su3Form_id_eq_volumeFormL 7, asG2Scale,
    su3Form_comp_diagCLM, smul_smul]
  congr 1
  simp only [id_eq, Fin.prod_univ_seven, asScaleWeights, Fin.isValue, ↓reduceIte,
    show (1 : Fin 7) ≠ 0 by decide, show (2 : Fin 7) ≠ 0 by decide,
    show (3 : Fin 7) ≠ 0 by decide, show (4 : Fin 7) ≠ 0 by decide,
    show (5 : Fin 7) ≠ 0 by decide, show (6 : Fin 7) ≠ 0 by decide]
  have hsq : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H := by rw [← Real.rpow_add hH]; norm_num
  calc _ = 7 * (H⁻¹ * (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) *
          ((H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) * (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)))) := by ring
    _ = 7 * H ^ 2 := by rw [hsq, inv_mul_cancel₀ hH.ne']; ring

private lemma curryLeft_pullback_zero {k : ℕ}
    (α : EuclideanSpace ℝ (Fin 6) [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (α.compContinuousLinearMap su3Proj7To6).curryLeft (EuclideanSpace.single 0 1) = 0 := by
  ext v
  have hproj : su3Proj7To6 (EuclideanSpace.single 0 1) = 0 := by
    ext i; simp [su3Proj7To6_apply]
  change α (su3Proj7To6 ∘ Matrix.vecCons (EuclideanSpace.single 0 1) v) = 0
  exact α.toAlternatingMap.map_coord_zero 0 (by simp [hproj])

private lemma curryLeft_asXi7_wedge_pullback_apply {l : ℕ}
    (α : EuclideanSpace ℝ (Fin 6) [⋀^Fin (l + 1)]→L[ℝ] ℝ)
    (v : Fin (0 + 1 + l) → EuclideanSpace ℝ (Fin 6)) :
    ((asXi7.wedge (α.compContinuousLinearMap su3Proj7To6)).curryLeft
      (EuclideanSpace.single 0 1)) (su3Incl6To7 ∘ v) =
      α (v ∘ Fin.cast (by omega)) := by
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.curryLeft_pairedWedge,
    curryLeft_pullback_zero α, ContinuousAlternatingMap.pairedWedge_zero_right,
    ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  have hxi : asXi7.curryLeft (EuclideanSpace.single 0 1) 0 = 1 := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, asXi7, su3Form_apply_one]
    simp
  have hcomp : ∀ w : Fin (l + 1) → EuclideanSpace ℝ (Fin 6),
      (α.compContinuousLinearMap su3Proj7To6) (su3Incl6To7 ∘ w) = α w := fun w ↦ by
    change α (fun i ↦ su3Proj7To6 (su3Incl6To7 (w i))) = α w
    rfl
  simp only [ContinuousLinearMap.mul_apply', hxi, one_mul, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply, smul_zero, add_zero]
  exact hcomp (v ∘ Fin.cast (by omega))

/-- Hypersurface contraction recovers `ω₀`: `e₀ ⌟ (asG2Form H)|_{ℝ⁶} = ω₀` for all `H`. -/
theorem curryLeft_asG2Form_zero (H : ℝ) :
    ((asG2Form H).curryLeft (EuclideanSpace.single 0 1)).compContinuousLinearMap su3Incl6To7 =
      stdSU3Omega := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, asG2Form, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply]
  have h2 : (stdSU3PsiPlus.compContinuousLinearMap su3Proj7To6)
      (Matrix.vecCons (EuclideanSpace.single 0 1) (su3Incl6To7 ∘ v)) = 0 := by
    rw [← ContinuousAlternatingMap.curryLeft_apply_apply, curryLeft_pullback_zero]; rfl
  rw [h2, smul_zero, add_zero, ← ContinuousAlternatingMap.curryLeft_apply_apply]
  exact curryLeft_asXi7_wedge_pullback_apply (l := 1) stdSU3Omega v

/-- Hypersurface restriction recovers `H^(3/2) • Ω⁺₀`. -/
theorem asG2Form_restrict (H : ℝ) :
    (asG2Form H).compContinuousLinearMap su3Incl6To7 = (H ^ (3 / 2 : ℝ)) • stdSU3PsiPlus := by
  rw [asG2Form, su3_comp_add, su3_comp_smul,
    ← ContinuousAlternatingMap.wedge_compContinuousLinearMap]
  have hxi : asXi7.compContinuousLinearMap su3Incl6To7 = 0 := by
    ext v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, asXi7, su3Form_apply_one]
    exact su3Incl6To7_apply_zero (v 0)
  rw [hxi, su3_wedge_zero_left, zero_add, su3_comp_comp, su3Proj7To6_comp_su3Incl6To7, su3_comp_id]

/-- At `H = 1`, hypersurface restriction recovers `Ω⁺₀`. -/
theorem asG2Form_one_restrict :
    (asG2Form 1).compContinuousLinearMap su3Incl6To7 = stdSU3PsiPlus := by
  simpa using asG2Form_restrict 1

/-- Hypersurface contraction of `-⋆_H φ_H` recovers `H^(1/2) • Ω⁻₀`. -/
theorem neg_curryLeft_asG2DualForm_zero (H : ℝ) :
    -((asG2DualForm H).curryLeft (EuclideanSpace.single 0 1)).compContinuousLinearMap su3Incl6To7 =
      (H ^ (1 / 2 : ℝ)) • stdSU3PsiMinus := by
  ext v
  rw [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, asG2DualForm,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply]
  have h1 : ((stdSU3Omega.wedge stdSU3Omega).compContinuousLinearMap su3Proj7To6)
      (Matrix.vecCons (EuclideanSpace.single 0 1) (su3Incl6To7 ∘ v)) = 0 := by
    rw [← ContinuousAlternatingMap.curryLeft_apply_apply, curryLeft_pullback_zero]; rfl
  rw [h1, smul_zero, zero_sub, neg_neg, ← ContinuousAlternatingMap.curryLeft_apply_apply]
  have hterm := curryLeft_asXi7_wedge_pullback_apply (l := 2) stdSU3PsiMinus v
  rw [hterm]
  rfl

/-- At `H = 1`, `-e₀ ⌟ (⋆ φ₁)|_{ℝ⁶} = Ω⁻₀`. -/
theorem neg_curryLeft_asG2DualForm_one_zero :
    -((asG2DualForm 1).curryLeft (EuclideanSpace.single 0 1)).compContinuousLinearMap su3Incl6To7 =
      stdSU3PsiMinus := by
  simpa using neg_curryLeft_asG2DualForm_zero 1

/-- Hypersurface induction at `H = 1`: the triple `(e₀ ⌟ φ₁|_{ℝ⁶}, φ₁|_{ℝ⁶}, -e₀ ⌟ (⋆ φ₁)|_{ℝ⁶})`
satisfies `IsSU3Compatible`. -/
theorem isSU3Compatible_hypersurface_asG2Form_one :
    IsSU3Compatible
      (((asG2Form 1).curryLeft (EuclideanSpace.single 0 1)).compContinuousLinearMap su3Incl6To7)
      ((asG2Form 1).compContinuousLinearMap su3Incl6To7)
      (-((asG2DualForm 1).curryLeft
        (EuclideanSpace.single 0 1)).compContinuousLinearMap su3Incl6To7) := by
  rw [curryLeft_asG2Form_zero, asG2Form_one_restrict, neg_curryLeft_asG2DualForm_one_zero]
  exact isSU3Compatible_stdSU3

/-- For ALL `H > 0`, rescaling the hypersurface-induced triple of `asG2Form H` by `H` on the
contracted forms (matching the `g_H`-unit normal `H e₀`) yields the `SU(3)`-compatible triple
`(H • ω₀, H^(3/2) • Ω⁺₀, H^(3/2) • Ω⁻₀)`. -/
theorem isSU3Compatible_hypersurface_asG2Form {H : ℝ} (hH : 0 < H) :
    IsSU3Compatible
      (H • (((asG2Form H).curryLeft
        (EuclideanSpace.single 0 1)).compContinuousLinearMap su3Incl6To7))
      ((asG2Form H).compContinuousLinearMap su3Incl6To7)
      (H • (-((asG2DualForm H).curryLeft
        (EuclideanSpace.single 0 1)).compContinuousLinearMap su3Incl6To7)) := by
  rw [curryLeft_asG2Form_zero, asG2Form_restrict, neg_curryLeft_asG2DualForm_zero, smul_smul]
  have h1 : (H ^ (1 / 2 : ℝ)) ^ 2 = H := by
    rw [sq, ← Real.rpow_add hH]; norm_num
  have h3 : (H ^ (1 / 2 : ℝ)) ^ 3 = H ^ (3 / 2 : ℝ) := by
    rw [pow_three, ← Real.rpow_add hH, ← Real.rpow_add hH]; norm_num
  have hprod : H * H ^ (1 / 2 : ℝ) = H ^ (3 / 2 : ℝ) := by
    calc H * H ^ (1 / 2 : ℝ) = H ^ (1 : ℝ) * H ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = H ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hH]; norm_num
  simpa only [h1, h3, hprod] using isSU3Compatible_stdSU3.smul (H ^ (1 / 2 : ℝ))

end ApostolovSalamon

/-! ### 2. $\mathbb{T}^2$-quotient of $\mathrm{Spin}(7)$ to $\mathrm{SU}(3)$ on `ℝ⁸` -/

section Spin7Torus

/-- The standard positive orientation on `EuclideanSpace ℝ (Fin 8)`. -/
def torusStdOrientation8 : Orientation ℝ (EuclideanSpace ℝ (Fin 8)) (Fin 8) :=
  (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation

theorem torusStdOrientation8_def :
    torusStdOrientation8 = (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation := by rfl

/-- The standard Euclidean volume form on `EuclideanSpace ℝ (Fin 8)` is nonzero. -/
theorem torusStdOrientation8_volumeFormL_ne_zero : torusStdOrientation8.volumeFormL ≠ 0 := by
  intro h
  have h1 := torusStdOrientation8.volumeFormL_apply_orthonormal
    (EuclideanSpace.basisFun (Fin 8) ℝ) rfl
  rw [h] at h1; change (0 : ℝ) = 1 at h1; norm_num at h1

/-- Coordinate projection `EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 7)` dropping
coordinate `0`. -/
def su3Proj8To7 : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x i.succ)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

/-- Coordinatewise action of `su3Proj8To7`. -/
@[simp] theorem su3Proj8To7_apply (x : EuclideanSpace ℝ (Fin 8)) (i : Fin 7) :
    su3Proj8To7 x i = x i.succ := by rfl

/-- Coordinate projection `EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 6)` dropping
coordinates `0` and `1`. -/
def su3Proj8To6 : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  su3Proj7To6.comp su3Proj8To7

theorem su3Proj8To6_def : su3Proj8To6 = su3Proj7To6.comp su3Proj8To7 := by rfl

/-- Connection `1`-form `η = dx₀` on `EuclideanSpace ℝ (Fin 8)`. -/
def torusEta8 : EuclideanSpace ℝ (Fin 8) [⋀^Fin 1]→L[ℝ] ℝ := su3Form ![0]

theorem torusEta8_def : torusEta8 = su3Form ![0] := by rfl

/-- Connection `1`-form `ξ = dx₁` on `EuclideanSpace ℝ (Fin 8)`. -/
def torusXi8 : EuclideanSpace ℝ (Fin 8) [⋀^Fin 1]→L[ℝ] ℝ := su3Form ![1]

theorem torusXi8_def : torusXi8 = su3Form ![1] := by rfl

/-- The $\mathbb{T}^2$-quotient $\mathrm{Spin}(7)$ `4`-form on `EuclideanSpace ℝ (Fin 8)`. -/
def spin7TorusForm (s H : ℝ) : EuclideanSpace ℝ (Fin 8) [⋀^Fin 4]→L[ℝ] ℝ :=
  torusEta8.wedge (torusXi8.wedge (stdSU3Omega.compContinuousLinearMap su3Proj8To6)) +
    (H ^ (3 / 2 : ℝ)) • torusEta8.wedge (stdSU3PsiPlus.compContinuousLinearMap su3Proj8To6) +
    ((1 / 2 : ℝ) * s ^ (4 / 3 : ℝ) * H ^ 2) •
      ((stdSU3Omega.wedge stdSU3Omega).compContinuousLinearMap su3Proj8To6) -
    (s ^ (4 / 3 : ℝ) * H ^ (1 / 2 : ℝ)) •
      torusXi8.wedge (stdSU3PsiMinus.compContinuousLinearMap su3Proj8To6)

theorem spin7TorusForm_def (s H : ℝ) :
    spin7TorusForm s H =
      torusEta8.wedge (torusXi8.wedge (stdSU3Omega.compContinuousLinearMap su3Proj8To6)) +
        (H ^ (3 / 2 : ℝ)) •
          torusEta8.wedge (stdSU3PsiPlus.compContinuousLinearMap su3Proj8To6) +
        ((1 / 2 : ℝ) * s ^ (4 / 3 : ℝ) * H ^ 2) •
          ((stdSU3Omega.wedge stdSU3Omega).compContinuousLinearMap su3Proj8To6) -
        (s ^ (4 / 3 : ℝ) * H ^ (1 / 2 : ℝ)) •
          torusXi8.wedge (stdSU3PsiMinus.compContinuousLinearMap su3Proj8To6) := by rfl

private lemma asXi7_comp_su3Proj8To7 : asXi7.compContinuousLinearMap su3Proj8To7 = torusXi8 := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, asXi7, torusXi8,
    su3Form_apply_one, su3Form_apply_one]
  rfl

/-- Decomposition `Φ_{s,H} = η ∧ φ_H + s^(4/3) • (⋆_H φ_H)` for all real `s, H`. -/
theorem spin7TorusForm_eq_eta_wedge_asG2Form_add (s H : ℝ) :
    spin7TorusForm s H =
      torusEta8.wedge ((asG2Form H).compContinuousLinearMap su3Proj8To7) +
        (s ^ (4 / 3 : ℝ)) • (asG2DualForm H).compContinuousLinearMap su3Proj8To7 := by
  have hp : su3Proj7To6.comp su3Proj8To7 = su3Proj8To6 := rfl
  rw [spin7TorusForm, asG2Form, asG2DualForm]
  simp only [su3_comp_add, su3_comp_sub, su3_comp_smul,
    ← ContinuousAlternatingMap.wedge_compContinuousLinearMap, asXi7_comp_su3Proj8To7,
    su3_comp_comp, hp]
  rw [ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_right,
    smul_sub, smul_smul, smul_smul,
    show s ^ (4 / 3 : ℝ) * ((1 / 2 : ℝ) * H ^ 2) = (1 / 2 : ℝ) * s ^ (4 / 3 : ℝ) * H ^ 2 by ring]
  abel

private def torusScaleWeights (s H : ℝ) (i : Fin 8) : ℝ :=
  if i = 0 then s⁻¹ else if i = 1 then s ^ (1 / 3 : ℝ) * H⁻¹ else s ^ (1 / 3 : ℝ) * H ^ (1 / 2 : ℝ)

private lemma torusScaleWeights_ne_zero {s H : ℝ} (hs : 0 < s) (hH : 0 < H) (i : Fin 8) :
    torusScaleWeights s H i ≠ 0 := by
  unfold torusScaleWeights; split_ifs
  · exact inv_ne_zero hs.ne'
  · exact mul_ne_zero (Real.rpow_pos_of_pos hs _).ne' (inv_ne_zero hH.ne')
  · exact mul_ne_zero (Real.rpow_pos_of_pos hs _).ne' (Real.rpow_pos_of_pos hH _).ne'

/-- Diagonal scaling map `S_{s,H} : ℝ⁸ →L[ℝ] ℝ⁸` implementing
`g_{s,H} = s⁻² η² + s^(2/3) H⁻² ξ² + s^(2/3) H g₆`. -/
def spin7TorusScale (s H : ℝ) : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  diagCLM (torusScaleWeights s H)

/-- For `s > 0` and `H > 0`, `spin7TorusScale s H` as a continuous linear equivalence. -/
def spin7TorusScaleEquiv (s H : ℝ) (hs : 0 < s) (hH : 0 < H) :
    EuclideanSpace ℝ (Fin 8) ≃L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  diagCLE (torusScaleWeights s H) (torusScaleWeights_ne_zero hs hH)

/-- Weighted metric `g_{s,H} = s⁻² η² + s^(2/3) H⁻² ξ² + s^(2/3) H g₆` on `ℝ⁸`. -/
def spin7TorusMetric (s H : ℝ) (u v : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  s ^ (-2 : ℤ) * u 0 * v 0 + s ^ (2 / 3 : ℝ) * H ^ (-2 : ℤ) * u 1 * v 1 +
    s ^ (2 / 3 : ℝ) * H * ∑ i : Fin 6, u i.succ.succ * v i.succ.succ

theorem spin7TorusMetric_def (s H : ℝ) (u v : EuclideanSpace ℝ (Fin 8)) :
    spin7TorusMetric s H u v =
      s ^ (-2 : ℤ) * u 0 * v 0 + s ^ (2 / 3 : ℝ) * H ^ (-2 : ℤ) * u 1 * v 1 +
        s ^ (2 / 3 : ℝ) * H * ∑ i : Fin 6, u i.succ.succ * v i.succ.succ := by rfl

/-- `spin7TorusMetric s H` is the Euclidean inner product pulled back by `spin7TorusScale s H`. -/
theorem spin7TorusMetric_eq_inner_scale {s H : ℝ} (hs : 0 < s) (hH : 0 < H)
    (u v : EuclideanSpace ℝ (Fin 8)) :
    spin7TorusMetric s H u v = ⟪spin7TorusScale s H u, spin7TorusScale s H v⟫ := by
  have hs23 : s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) = s ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  have hH1 : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H := by rw [← Real.rpow_add hH]; norm_num
  have hs_inv : s⁻¹ * s⁻¹ = s ^ (-2 : ℤ) := by rw [zpow_neg, zpow_two, mul_inv]
  have hH_inv : H⁻¹ * H⁻¹ = H ^ (-2 : ℤ) := by rw [zpow_neg, zpow_two, mul_inv]
  rw [spin7TorusMetric, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Finset.mul_sum, add_assoc]
  conv_rhs => rw [Fin.sum_univ_succ]; arg 2; rw [Fin.sum_univ_succ]
  congr 1
  · simp only [spin7TorusScale, diagCLM_apply, torusScaleWeights, ↓reduceIte]
    rw [← hs_inv]; ring
  · congr 1
    · simp only [spin7TorusScale, diagCLM_apply, torusScaleWeights, Fin.succ_zero_eq_one,
        show (1 : Fin 8) ≠ 0 by decide, ↓reduceIte]
      calc s ^ (2 / 3 : ℝ) * H ^ (-2 : ℤ) * u 1 * v 1
          = (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) * (H⁻¹ * H⁻¹) * u 1 * v 1 := by
            rw [hs23, hH_inv]
        _ = (s ^ (1 / 3 : ℝ) * H⁻¹ * v 1) * (s ^ (1 / 3 : ℝ) * H⁻¹ * u 1) := by ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne0 : i.succ.succ ≠ (0 : Fin 8) := Fin.succ_ne_zero _
      have hne1 : i.succ.succ ≠ (1 : Fin 8) := fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)
      simp only [spin7TorusScale, diagCLM_apply, torusScaleWeights, hne0, hne1, ↓reduceIte]
      calc s ^ (2 / 3 : ℝ) * H * (u i.succ.succ * v i.succ.succ)
          = (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) * (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) *
              (u i.succ.succ * v i.succ.succ) := by rw [hs23, hH1]
        _ = (s ^ (1 / 3 : ℝ) * H ^ (1 / 2 : ℝ) * v i.succ.succ) *
              (s ^ (1 / 3 : ℝ) * H ^ (1 / 2 : ℝ) * u i.succ.succ) := by ring

private lemma su3Form_comp_su3Proj8To7 {k : ℕ} (idx : Fin k → Fin 7) :
    (su3Form idx).compContinuousLinearMap su3Proj8To7 = su3Form (fun j ↦ (idx j).succ) := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, su3Form_apply, su3Form_apply]
  congr 1

private lemma spin7TorusForm_eq_sum (s H : ℝ) :
    spin7TorusForm s H =
      (su3Form ![0, 1, 2, 3] + su3Form ![0, 1, 4, 5] + su3Form ![0, 1, 6, 7]) +
      (H ^ (3 / 2 : ℝ)) • (su3Form ![0, 2, 4, 6] - su3Form ![0, 2, 5, 7] -
        su3Form ![0, 3, 4, 7] - su3Form ![0, 3, 5, 6]) +
      (s ^ (4 / 3 : ℝ) * H ^ 2) • (su3Form ![2, 3, 4, 5] + su3Form ![2, 3, 6, 7] +
        su3Form ![4, 5, 6, 7]) -
      (s ^ (4 / 3 : ℝ) * H ^ (1 / 2 : ℝ)) • (su3Form ![1, 2, 4, 7] + su3Form ![1, 2, 5, 6] +
        su3Form ![1, 3, 4, 6] - su3Form ![1, 3, 5, 7]) := by
  rw [spin7TorusForm_eq_eta_wedge_asG2Form_add, asG2Form_eq_sum H, asG2DualForm_eq_sum H,
    torusEta8]
  simp only [su3_comp_add, su3_comp_sub, su3_comp_smul, su3Form_comp_su3Proj8To7,
    ContinuousAlternatingMap.wedge_add_right, su3_wedge_sub_right,
    ContinuousAlternatingMap.wedge_smul_right, su3Form_wedge, smul_sub, smul_smul]
  have h3 (a b c : Fin 7) :
      (fun j : Fin 3 ↦ (![a, b, c] j).succ) = ![a.succ, b.succ, c.succ] := by
    ext j; fin_cases j <;> rfl
  have h4 (a b c d : Fin 7) :
      (fun j : Fin 4 ↦ (![a, b, c, d] j).succ) = ![a.succ, b.succ, c.succ, d.succ] := by
    ext j; fin_cases j <;> rfl
  have hf (a b c : Fin 8) : Fin.append ![0] ![a, b, c] = ![0, a, b, c] := by
    ext j; fin_cases j <;> rfl
  simp only [h3, h4, hf]; abel

/-- At `(s, H) = (1, 1)`, `spin7TorusForm 1 1` is self-dual for the Euclidean Hodge star on `ℝ⁸`. -/
theorem formHodgeStar_spin7TorusForm_one :
    torusStdOrientation8.formHodgeStar (by rw [finrank_euclideanSpace_fin])
      (spin7TorusForm 1 1) = spin7TorusForm 1 1 := by
  have h1 : spin7TorusForm 1 1 =
      (su3Form ![0, 1, 2, 3] + su3Form ![0, 1, 4, 5] + su3Form ![0, 1, 6, 7]) +
      (su3Form ![0, 2, 4, 6] - su3Form ![0, 2, 5, 7] -
        su3Form ![0, 3, 4, 7] - su3Form ![0, 3, 5, 6]) +
      (su3Form ![2, 3, 4, 5] + su3Form ![2, 3, 6, 7] + su3Form ![4, 5, 6, 7]) -
      (su3Form ![1, 2, 4, 7] + su3Form ![1, 2, 5, 6] +
        su3Form ![1, 3, 4, 6] - su3Form ![1, 3, 5, 7]) := by
    simpa using spin7TorusForm_eq_sum 1 1
  rw [torusStdOrientation8, h1]; simp only [map_add, map_sub]
  set o := (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation
  have sym (u w : Fin 4 → Fin 8)
      (h : o.formHodgeStar (by rw [finrank_euclideanSpace_fin]) (su3Form u) = su3Form w) :
      o.formHodgeStar (by rw [finrank_euclideanSpace_fin]) (su3Form w) = su3Form u := by
    rw [← h, o.formHodgeStar_formHodgeStar_of_even (by decide)]
  have s1 := formHodgeStar_su3Form (n := 8) (u := ![0, 1, 2, 3]) (w := ![4, 5, 6, 7]) rfl
    (by decide) (by decide) [] (by ext i; fin_cases i <;> decide) (by decide) (by decide)
  have s2 := formHodgeStar_su3Form (n := 8) (u := ![0, 1, 4, 5]) (w := ![2, 3, 6, 7]) rfl
    (by decide) (by decide) [(2, 4), (3, 5)] (by ext i; fin_cases i <;> decide)
    (by decide) (by decide)
  have s3 := formHodgeStar_su3Form (n := 8) (u := ![0, 1, 6, 7]) (w := ![2, 3, 4, 5]) rfl
    (by decide) (by decide) [(2, 4), (3, 5), (4, 6), (5, 7)] (by ext i; fin_cases i <;> decide)
    (by decide) (by decide)
  have s4 := formHodgeStar_su3Form (n := 8) (u := ![0, 2, 4, 6]) (w := ![1, 3, 5, 7]) rfl
    (by decide) (by decide) [(1, 4), (2, 4), (3, 5), (5, 6)] (by ext i; fin_cases i <;> decide)
    (by decide) (by decide)
  have s5 := formHodgeStar_su3Form (n := 8) (u := ![0, 2, 5, 7]) (w := ![1, 3, 4, 6]) rfl
    (by decide) (by decide) [(1, 4), (2, 4), (3, 5), (4, 6), (5, 6), (6, 7)]
    (by ext i; fin_cases i <;> decide) (by decide) (by decide)
  have s6 := formHodgeStar_su3Form (n := 8) (u := ![0, 3, 4, 7]) (w := ![1, 2, 5, 6]) rfl
    (by decide) (by decide) [(1, 4), (2, 5), (3, 4), (4, 5), (5, 6), (6, 7)]
    (by ext i; fin_cases i <;> decide) (by decide) (by decide)
  have s7 := formHodgeStar_su3Form (n := 8) (u := ![0, 3, 5, 6]) (w := ![1, 2, 4, 7]) rfl
    (by decide) (by decide) [(1, 4), (2, 5), (3, 4), (4, 6)] (by ext i; fin_cases i <;> decide)
    (by decide) (by decide)
  rw [s1, s2, s3, s4, s5, s6, s7,
    sym _ _ s1, sym _ _ s2, sym _ _ s3, sym _ _ s4, sym _ _ s5, sym _ _ s6, sym _ _ s7]; abel

/-- Squared Gram norm `‖Φ_{1,1}‖² = 14`. -/
theorem alternatingFormInner_spin7TorusForm_one_self :
    alternatingFormInner (EuclideanSpace ℝ (Fin 8)) 4
      (spin7TorusForm 1 1) (spin7TorusForm 1 1) = 14 := by
  let S : Fin 14 → Fin 4 → Fin 8 :=
    ![![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 6, 7], ![0, 2, 4, 6], ![0, 2, 5, 7], ![0, 3, 4, 7],
      ![0, 3, 5, 6], ![2, 3, 4, 5], ![2, 3, 6, 7], ![4, 5, 6, 7], ![1, 2, 4, 7], ![1, 2, 5, 6],
      ![1, 3, 4, 6], ![1, 3, 5, 7]]
  let c : Fin 14 → ℝ := ![1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1]
  have hrep : spin7TorusForm 1 1 =
      alternatingFormEquiv _ 4 (∑ i : Fin 14, c i • su3Vec (S i)) := by
    rw [map_sum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, map_smul, S, c,
      Matrix.cons_val_zero, Matrix.cons_val_succ, one_smul, neg_one_smul ℝ]
    have h1 := spin7TorusForm_eq_sum 1 1
    simp only [Real.one_rpow, one_pow, mul_one, one_smul] at h1
    rw [h1]; simp only [su3Form_def]; abel
  rw [hrep, alternatingFormInner_alternatingFormEquiv,
    inner_sum_su3Vec S c (fun i ↦ by fin_cases i <;> decide) (by decide)]
  norm_num [c, Fin.sum_univ_succ]

/-- At `(s, H) = (1, 1)`, `(1 / 14) • (Φ_{1,1} ∧ Φ_{1,1}) = vol₈`. -/
theorem spin7TorusForm_one_wedge_self :
    (1 / 14 : ℝ) • (spin7TorusForm 1 1).wedge (spin7TorusForm 1 1) =
      torusStdOrientation8.volumeFormL := by
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hw := torusStdOrientation8.wedge_formHodgeStar_apply
    (by rw [finrank_euclideanSpace_fin] : 4 + 4 = finrank ℝ (EuclideanSpace ℝ (Fin 8)))
    (spin7TorusForm 1 1) (spin7TorusForm 1 1) v
  rw [formHodgeStar_spin7TorusForm_one, alternatingFormInner_spin7TorusForm_one_self] at hw
  have hv : v ∘ finCongr (rfl : 8 = 4 + 4) = v := by ext i; rfl
  rw [hw, show v ∘ finCongr _ = v from hv, Orientation.volumeFormL_apply]; ring

/-- For all `s > 0, H > 0`, `spin7TorusForm s H` is the pullback of `spin7TorusForm 1 1` by
`spin7TorusScale s H`. -/
theorem spin7TorusForm_eq_pullback {s H : ℝ} (hs : 0 < s) (hH : 0 < H) :
    spin7TorusForm s H = (spin7TorusForm 1 1).compContinuousLinearMap (spin7TorusScale s H) := by
  have h1 : spin7TorusForm 1 1 =
      (su3Form ![0, 1, 2, 3] + su3Form ![0, 1, 4, 5] + su3Form ![0, 1, 6, 7]) +
      (su3Form ![0, 2, 4, 6] - su3Form ![0, 2, 5, 7] -
        su3Form ![0, 3, 4, 7] - su3Form ![0, 3, 5, 6]) +
      (su3Form ![2, 3, 4, 5] + su3Form ![2, 3, 6, 7] + su3Form ![4, 5, 6, 7]) -
      (su3Form ![1, 2, 4, 7] + su3Form ![1, 2, 5, 6] +
        su3Form ![1, 3, 4, 6] - su3Form ![1, 3, 5, 7]) := by
    simpa using spin7TorusForm_eq_sum 1 1
  have hs1 : s⁻¹ * (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]; norm_num; exact inv_mul_cancel₀ hs.ne'
  have hs43 : s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) =
      s ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]; norm_num
  have hH1 : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H := by rw [← Real.rpow_add hH]; norm_num
  have hH32 : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hH, ← Real.rpow_add hH]; norm_num
  have cA (a b : Fin 8) (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1) :
      ∏ k : Fin 4, torusScaleWeights s H (![0, 1, a, b] k) = 1 := by
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      torusScaleWeights, ha.1, ha.2, hb.1, hb.2, show (1 : Fin 8) ≠ 0 by decide, ↓reduceIte]
    calc _ = (s⁻¹ * (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ))) *
          (H⁻¹ * (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ))) := by ring
      _ = 1 := by rw [hs1, hH1, inv_mul_cancel₀ hH.ne', mul_one]
  have cB (a b c : Fin 8) (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1) (hc : c ≠ 0 ∧ c ≠ 1) :
      ∏ k : Fin 4, torusScaleWeights s H (![0, a, b, c] k) = H ^ (3 / 2 : ℝ) := by
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      torusScaleWeights, ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, ↓reduceIte]
    calc _ = (s⁻¹ * (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ))) *
          (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) := by ring
      _ = H ^ (3 / 2 : ℝ) := by rw [hs1, hH32, one_mul]
  have cC (a b c d : Fin 8) (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1)
      (hc : c ≠ 0 ∧ c ≠ 1) (hd : d ≠ 0 ∧ d ≠ 1) :
      ∏ k : Fin 4, torusScaleWeights s H (![a, b, c, d] k) = s ^ (4 / 3 : ℝ) * H ^ 2 := by
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      torusScaleWeights, ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, ↓reduceIte]
    calc _ = (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) *
          ((H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) * (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ))) := by ring
      _ = s ^ (4 / 3 : ℝ) * H ^ 2 := by rw [hs43, hH1, sq]
  have cD (a b c : Fin 8) (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1) (hc : c ≠ 0 ∧ c ≠ 1) :
      ∏ k : Fin 4, torusScaleWeights s H (![1, a, b, c] k) = s ^ (4 / 3 : ℝ) * H ^ (1 / 2 : ℝ) := by
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      torusScaleWeights, ha.1, ha.2, hb.1, hb.2, hc.1, hc.2,
      show (1 : Fin 8) ≠ 0 by decide, ↓reduceIte]
    calc _ = (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) *
          (H⁻¹ * (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ))) * H ^ (1 / 2 : ℝ) := by ring
      _ = s ^ (4 / 3 : ℝ) * H ^ (1 / 2 : ℝ) := by rw [hs43, hH1, inv_mul_cancel₀ hH.ne', mul_one]
  rw [spin7TorusForm_eq_sum s H, h1, spin7TorusScale]
  simp only [su3_comp_add, su3_comp_sub, su3Form_comp_diagCLM,
    cA 2 3 (by decide) (by decide), cA 4 5 (by decide) (by decide), cA 6 7 (by decide) (by decide),
    cB 2 4 6 (by decide) (by decide) (by decide), cB 2 5 7 (by decide) (by decide) (by decide),
    cB 3 4 7 (by decide) (by decide) (by decide), cB 3 5 6 (by decide) (by decide) (by decide),
    cC 2 3 4 5 (by decide) (by decide) (by decide) (by decide),
    cC 2 3 6 7 (by decide) (by decide) (by decide) (by decide),
    cC 4 5 6 7 (by decide) (by decide) (by decide) (by decide),
    cD 2 4 7 (by decide) (by decide) (by decide), cD 2 5 6 (by decide) (by decide) (by decide),
    cD 3 4 6 (by decide) (by decide) (by decide), cD 3 5 7 (by decide) (by decide) (by decide),
    one_smul, smul_add, smul_sub]

/-- The Hodge star operator on `EuclideanSpace ℝ (Fin 8)` induced by the weighted metric
`g_{s,H} = s⁻² η² + s^(2/3) H⁻² ξ² + s^(2/3) H g₆`. -/
def spin7TorusHodgeStar (s H : ℝ) (hs : 0 < s) (hH : 0 < H) {k l : ℕ} (hkl : k + l = 8) :
    (EuclideanSpace ℝ (Fin 8) [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 8) [⋀^Fin l]→L[ℝ] ℝ) :=
  scaledHodgeStar (torusScaleWeights s H) (torusScaleWeights_ne_zero hs hH) hkl

/-- For ALL `s > 0, H > 0`, `spin7TorusForm s H` is self-dual for `spin7TorusHodgeStar s H`. -/
theorem spin7TorusHodgeStar_self {s H : ℝ} (hs : 0 < s) (hH : 0 < H) :
    spin7TorusHodgeStar s H hs hH (by decide : 4 + 4 = 8) (spin7TorusForm s H) =
      spin7TorusForm s H := by
  conv_lhs => rw [spin7TorusForm_eq_pullback hs hH, spin7TorusHodgeStar, spin7TorusScale,
    scaledHodgeStar_comp_diagCLM]
  change (torusStdOrientation8.formHodgeStar _ (spin7TorusForm 1 1)).compContinuousLinearMap
    (spin7TorusScale s H) = _
  rw [formHodgeStar_spin7TorusForm_one, ← spin7TorusForm_eq_pullback hs hH]

/-- For ALL `s > 0, H > 0`, `(1 / 14) • (Φ_{s,H} ∧ Φ_{s,H}) = (s^(4/3) * H^2) • vol₈`. -/
theorem spin7TorusForm_wedge_self {s H : ℝ} (hs : 0 < s) (hH : 0 < H) :
    (1 / 14 : ℝ) • (spin7TorusForm s H).wedge (spin7TorusForm s H) =
      (s ^ (4 / 3 : ℝ) * H ^ 2) • torusStdOrientation8.volumeFormL := by
  rw [spin7TorusForm_eq_pullback hs hH, ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    ← su3_comp_smul, spin7TorusForm_one_wedge_self]
  change (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation.volumeFormL.compContinuousLinearMap
    (spin7TorusScale s H) = _
  rw [← su3Form_id_eq_volumeFormL 8, spin7TorusScale, su3Form_comp_diagCLM,
    su3Form_id_eq_volumeFormL 8, torusStdOrientation8]
  congr 1
  simp only [id_eq, Fin.prod_univ_eight, torusScaleWeights, Fin.isValue, ↓reduceIte,
    show (1 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 1 by decide,
    show (3 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 1 by decide, show (4 : Fin 8) ≠ 0 by decide,
    show (4 : Fin 8) ≠ 1 by decide, show (5 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 1 by decide,
    show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 1 by decide, show (7 : Fin 8) ≠ 0 by decide,
    show (7 : Fin 8) ≠ 1 by decide]
  have hs1 : s⁻¹ * (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]; norm_num; exact inv_mul_cancel₀ hs.ne'
  have hs43 : s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) =
      s ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]; norm_num
  have hH1 : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H := by rw [← Real.rpow_add hH]; norm_num
  calc
    _ = (s⁻¹ * (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ))) *
          (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) *
          (H⁻¹ * (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ))) *
          ((H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) * (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ))) := by ring
    _ = s ^ (4 / 3 : ℝ) * H ^ 2 := by rw [hs1, hs43, hH1, inv_mul_cancel₀ hH.ne']; ring

/-- Unscaled volume identity: `Φ_{s,H} ∧ Φ_{s,H} = (14 * (s^(4/3) * H^2)) • vol₈` for `s, H > 0`. -/
theorem spin7TorusForm_wedge_self_eq {s H : ℝ} (hs : 0 < s) (hH : 0 < H) :
    (spin7TorusForm s H).wedge (spin7TorusForm s H) =
      (14 * (s ^ (4 / 3 : ℝ) * H ^ 2)) • torusStdOrientation8.volumeFormL := by
  have h := congrArg (fun x ↦ (14 : ℝ) • x) (spin7TorusForm_wedge_self hs hH)
  simp only [smul_smul] at h
  norm_num at h
  exact h

end Spin7Torus

/-! ### 3. $\mathrm{SU}(4) \hookrightarrow \mathrm{Spin}(7)$ Calabi calibration -/

section CalabiSU4

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The lifted Kähler `2`-form `ω̂ = s^(2/3) ω + (2/3) s^(-1/3) η ∧ σ` from the Calabi ansatz. -/
def calabiSU4Omega (s : ℝ) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ) (ω : V [⋀^Fin 2]→L[ℝ] ℝ) :
    V [⋀^Fin 2]→L[ℝ] ℝ :=
  (s ^ (2 / 3 : ℝ)) • ω + ((2 / 3 : ℝ) * s ^ (-1 / 3 : ℝ)) • (η.wedge σ)

theorem calabiSU4Omega_def (s : ℝ) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ) (ω : V [⋀^Fin 2]→L[ℝ] ℝ) :
    calabiSU4Omega s η σ ω =
      (s ^ (2 / 3 : ℝ)) • ω + ((2 / 3 : ℝ) * s ^ (-1 / 3 : ℝ)) • (η.wedge σ) := by rfl

/-- Real part `Re(Ω̂)` of `Ω̂ = (Ωp + i Ωm) ∧ (-η - i (2/3) s^(5/3) σ)`. -/
def calabiSU4ReOmega (s : ℝ) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ) (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    V [⋀^Fin 4]→L[ℝ] ℝ :=
  -(Ωp.wedge η) + ((2 / 3 : ℝ) * s ^ (5 / 3 : ℝ)) • (Ωm.wedge σ)

theorem calabiSU4ReOmega_def (s : ℝ) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ) (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    calabiSU4ReOmega s η σ Ωp Ωm =
      -(Ωp.wedge η) + ((2 / 3 : ℝ) * s ^ (5 / 3 : ℝ)) • (Ωm.wedge σ) := by rfl

/-- Imaginary part `Im(Ω̂)` of `Ω̂ = (Ωp + i Ωm) ∧ (-η - i (2/3) s^(5/3) σ)`. -/
def calabiSU4ImOmega (s : ℝ) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ) (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    V [⋀^Fin 4]→L[ℝ] ℝ :=
  -(Ωm.wedge η) - ((2 / 3 : ℝ) * s ^ (5 / 3 : ℝ)) • (Ωp.wedge σ)

theorem calabiSU4ImOmega_def (s : ℝ) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ) (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    calabiSU4ImOmega s η σ Ωp Ωm =
      -(Ωm.wedge η) - ((2 / 3 : ℝ) * s ^ (5 / 3 : ℝ)) • (Ωp.wedge σ) := by rfl

/-- Product $G_2$ `3`-form `φ = (2/3) s^(1/3) σ ∧ ω + Ωp`. -/
def calabiG2Form (s : ℝ) (σ : V [⋀^Fin 1]→L[ℝ] ℝ) (ω : V [⋀^Fin 2]→L[ℝ] ℝ)
    (Ωp : V [⋀^Fin 3]→L[ℝ] ℝ) : V [⋀^Fin 3]→L[ℝ] ℝ :=
  ((2 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) • (σ.wedge ω) + Ωp

theorem calabiG2Form_def (s : ℝ) (σ : V [⋀^Fin 1]→L[ℝ] ℝ) (ω : V [⋀^Fin 2]→L[ℝ] ℝ)
    (Ωp : V [⋀^Fin 3]→L[ℝ] ℝ) :
    calabiG2Form s σ ω Ωp = ((2 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) • (σ.wedge ω) + Ωp := by rfl

/-- Dual product $G_2$ `4`-form `⋆_φ φ = (1/2) ω² - (2/3) s^(1/3) σ ∧ Ωm`. -/
def calabiG2DualForm (s : ℝ) (σ : V [⋀^Fin 1]→L[ℝ] ℝ) (ω : V [⋀^Fin 2]→L[ℝ] ℝ)
    (Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) : V [⋀^Fin 4]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (ω.wedge ω) - ((2 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) • (σ.wedge Ωm)

theorem calabiG2DualForm_def (s : ℝ) (σ : V [⋀^Fin 1]→L[ℝ] ℝ) (ω : V [⋀^Fin 2]→L[ℝ] ℝ)
    (Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    calabiG2DualForm s σ ω Ωm =
      (1 / 2 : ℝ) • (ω.wedge ω) - ((2 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) • (σ.wedge Ωm) := by rfl

/-- **$\mathrm{SU}(4) \hookrightarrow \mathrm{Spin}(7)$ calibration identity**:
for all `s > 0`, arbitrary `1`-forms `η, σ`, `2`-form `ω`, and `3`-forms `Ωp, Ωm` on any real
seminormed space `V`,
`(1/2) • (ω̂ ∧ ω̂) + Re(Ω̂) = η ∧ φ + s^(4/3) • (⋆_φ φ)`. -/
theorem calabiSU4_calibration_eq_spin7 {s : ℝ} (hs : 0 < s) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ)
    (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    (1 / 2 : ℝ) • (calabiSU4Omega s η σ ω).wedge (calabiSU4Omega s η σ ω) +
        calabiSU4ReOmega s η σ Ωp Ωm =
      η.wedge (calabiG2Form s σ ω Ωp) + (s ^ (4 / 3 : ℝ)) • calabiG2DualForm s σ ω Ωm := by
  have assoc112 : (η.wedge σ).wedge ω = η.wedge (σ.wedge ω) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc η σ ω v
  rw [calabiSU4Omega, calabiSU4ReOmega, calabiG2Form, calabiG2DualForm]
  simp only [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_add_right,
    ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
    su3_wedge_one_wedge_one_self, smul_zero, add_zero, smul_add, smul_sub, smul_smul]
  rw [su3_wedge_comm_2_2 ω (η.wedge σ), assoc112, su3_wedge_comm_3_1 Ωp η, neg_neg,
    su3_wedge_comm_3_1 Ωm σ, smul_neg]
  have hs43 : s ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ) = s ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  have hs13 : s ^ (2 / 3 : ℝ) * s ^ (-1 / 3 : ℝ) = s ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  have hs53 : s ^ (4 / 3 : ℝ) * s ^ (1 / 3 : ℝ) = s ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  linear_combination
    (1 / 2 * (ω.wedge ω) v) * hs43 +
    (2 / 3 * (η.wedge (σ.wedge ω)) v) * hs13 +
    (2 / 3 * (σ.wedge Ωm) v) * hs53

private lemma su3_wedge_2_1_3_zero (ω : V [⋀^Fin 2]→L[ℝ] ℝ) (α : V [⋀^Fin 1]→L[ℝ] ℝ)
    (Ω : V [⋀^Fin 3]→L[ℝ] ℝ) (h : ω.wedge Ω = 0) : ω.wedge (α.wedge Ω) = 0 := by
  have a1 : (ω.wedge α).wedge Ω = ω.wedge (α.wedge Ω) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc ω α Ω v
  have a2 : (α.wedge ω).wedge Ω = α.wedge (ω.wedge Ω) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc α ω Ω v
  rw [← a1, su3_wedge_comm_2_1 ω α, a2, h, su3_wedge_zero_right]

private lemma su3_wedge_11_13_right (α β : V [⋀^Fin 1]→L[ℝ] ℝ) (Ω : V [⋀^Fin 3]→L[ℝ] ℝ) :
    (α.wedge β).wedge (β.wedge Ω) = 0 := by
  have a1 : (α.wedge β).wedge (β.wedge Ω) = α.wedge (β.wedge (β.wedge Ω)) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc α β (β.wedge Ω) v
  have a2 : (β.wedge β).wedge Ω = β.wedge (β.wedge Ω) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc β β Ω v
  rw [a1, ← a2, su3_wedge_self_one β, su3_wedge_zero_left, su3_wedge_zero_right]

private lemma su3_wedge_11_13_left (α β : V [⋀^Fin 1]→L[ℝ] ℝ) (Ω : V [⋀^Fin 3]→L[ℝ] ℝ) :
    (α.wedge β).wedge (α.wedge Ω) = 0 := by
  rw [su3_wedge_comm_1_1 α β, su3_wedge_neg_left, su3_wedge_11_13_right β α Ω, neg_zero]

private lemma su3_wedge_31_31_same_one (α β : V [⋀^Fin 3]→L[ℝ] ℝ) (η : V [⋀^Fin 1]→L[ℝ] ℝ) :
    (α.wedge η).wedge (β.wedge η) = 0 := by
  have a1 : (α.wedge η).wedge (β.wedge η) = α.wedge (η.wedge (β.wedge η)) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc α η (β.wedge η) v
  have a2 : (η.wedge β).wedge η = η.wedge (β.wedge η) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc η β η v
  have a3 : (β.wedge η).wedge η = β.wedge (η.wedge η) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc β η η v
  have hcomm : η.wedge β = -(β.wedge η) := by rw [su3_wedge_comm_3_1 β η, neg_neg]
  rw [a1, ← a2, hcomm, su3_wedge_neg_left, a3, su3_wedge_self_one η,
    su3_wedge_zero_right, neg_zero, su3_wedge_zero_right]

private lemma su3_wedge_31_31_same_three (α : V [⋀^Fin 3]→L[ℝ] ℝ) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ) :
    (α.wedge η).wedge (α.wedge σ) = 0 := by
  have a1 : (α.wedge η).wedge (α.wedge σ) = ((α.wedge η).wedge α).wedge σ := by
    ext v; simpa using (ContinuousAlternatingMap.wedge_assoc (α.wedge η) α σ v).symm
  have a2 : (α.wedge η).wedge α = α.wedge (η.wedge α) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc α η α v
  have a3 : (α.wedge α).wedge η = α.wedge (α.wedge η) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc α α η v
  have hcomm : η.wedge α = -(α.wedge η) := by rw [su3_wedge_comm_3_1 α η, neg_neg]
  rw [a1, a2, hcomm, su3_wedge_neg_right, ← a3, su3_wedge_self_three α,
    su3_wedge_zero_left, neg_zero, su3_wedge_zero_left]

/-- `SU(4)` compatibility: `ω̂ ∧ Re(Ω̂) = 0` whenever `ω ∧ Ωp = 0` and `ω ∧ Ωm = 0`. -/
theorem calabiSU4Omega_wedge_reOmega_eq_zero (s : ℝ) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ)
    {ω : V [⋀^Fin 2]→L[ℝ] ℝ} {Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ}
    (hp : ω.wedge Ωp = 0) (hm : ω.wedge Ωm = 0) :
    (calabiSU4Omega s η σ ω).wedge (calabiSU4ReOmega s η σ Ωp Ωm) = 0 := by
  rw [calabiSU4Omega, calabiSU4ReOmega, su3_wedge_comm_3_1 Ωp η, neg_neg,
    su3_wedge_comm_3_1 Ωm σ, smul_neg]
  simp only [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_add_right,
    ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
    su3_wedge_neg_right, su3_wedge_2_1_3_zero ω η Ωp hp, su3_wedge_2_1_3_zero ω σ Ωm hm,
    su3_wedge_11_13_left η σ Ωp, su3_wedge_11_13_right η σ Ωm, smul_zero, neg_zero, add_zero]

/-- `SU(4)` compatibility: `ω̂ ∧ Im(Ω̂) = 0` whenever `ω ∧ Ωp = 0` and `ω ∧ Ωm = 0`. -/
theorem calabiSU4Omega_wedge_imOmega_eq_zero (s : ℝ) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ)
    {ω : V [⋀^Fin 2]→L[ℝ] ℝ} {Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ}
    (hp : ω.wedge Ωp = 0) (hm : ω.wedge Ωm = 0) :
    (calabiSU4Omega s η σ ω).wedge (calabiSU4ImOmega s η σ Ωp Ωm) = 0 := by
  rw [calabiSU4Omega, calabiSU4ImOmega, su3_wedge_comm_3_1 Ωm η, neg_neg,
    su3_wedge_comm_3_1 Ωp σ, smul_neg, sub_neg_eq_add]
  simp only [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_add_right,
    ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
    su3_wedge_2_1_3_zero ω η Ωm hm, su3_wedge_2_1_3_zero ω σ Ωp hp,
    su3_wedge_11_13_left η σ Ωm, su3_wedge_11_13_right η σ Ωp, smul_zero, add_zero]

/-- `SU(4)` orthogonality: `Re(Ω̂) ∧ Im(Ω̂) = 0` for all `s`, `η, σ`, `Ωp, Ωm`. -/
theorem calabiSU4ReOmega_wedge_imOmega_eq_zero (s : ℝ) (η σ : V [⋀^Fin 1]→L[ℝ] ℝ)
    (Ωp Ωm : V [⋀^Fin 3]→L[ℝ] ℝ) :
    (calabiSU4ReOmega s η σ Ωp Ωm).wedge (calabiSU4ImOmega s η σ Ωp Ωm) = 0 := by
  rw [calabiSU4ReOmega, calabiSU4ImOmega]
  simp only [ContinuousAlternatingMap.wedge_add_left, su3_wedge_sub_right,
    su3_wedge_neg_left, su3_wedge_neg_right, ContinuousAlternatingMap.wedge_smul_left,
    ContinuousAlternatingMap.wedge_smul_right, su3_wedge_31_31_same_one,
    su3_wedge_31_31_same_three, neg_zero, smul_zero, sub_zero, add_zero]

/-- Specializing `calabiSU4` on `EuclideanSpace ℝ (Fin 8)` with `σ = (3/2) s^(-1/3) ξ` recovers
`spin7TorusForm s 1`. -/
theorem calabiSU4_eq_spin7TorusForm_one {s : ℝ} (hs : 0 < s) :
    (1 / 2 : ℝ) •
        (calabiSU4Omega s torusEta8 (((3 / 2 : ℝ) * s ^ (-1 / 3 : ℝ)) • torusXi8)
          (stdSU3Omega.compContinuousLinearMap su3Proj8To6)).wedge
        (calabiSU4Omega s torusEta8 (((3 / 2 : ℝ) * s ^ (-1 / 3 : ℝ)) • torusXi8)
          (stdSU3Omega.compContinuousLinearMap su3Proj8To6)) +
      calabiSU4ReOmega s torusEta8 (((3 / 2 : ℝ) * s ^ (-1 / 3 : ℝ)) • torusXi8)
        (stdSU3PsiPlus.compContinuousLinearMap su3Proj8To6)
        (stdSU3PsiMinus.compContinuousLinearMap su3Proj8To6) =
      spin7TorusForm s 1 := by
  rw [calabiSU4_calibration_eq_spin7 hs, spin7TorusForm, calabiG2Form, calabiG2DualForm]
  have hsc : ((2 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) * ((3 / 2 : ℝ) * s ^ (-1 / 3 : ℝ)) = 1 := by
    have h1 : s ^ (1 / 3 : ℝ) * s ^ (-1 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hs]; norm_num
    linear_combination h1
  simp only [ContinuousAlternatingMap.wedge_smul_left, smul_smul, hsc, one_smul,
    ContinuousAlternatingMap.wedge_add_right, smul_sub, Real.one_rpow, one_pow, mul_one,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap]
  rw [show s ^ (4 / 3 : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) * s ^ (4 / 3 : ℝ) by ring]; abel

private def calabiScaleWeights (s : ℝ) (i : Fin 8) : ℝ :=
  if i = 0 then s⁻¹ else if i = 1 then (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ) else s ^ (1 / 3 : ℝ)

/-- Diagonal scaling map implementing the Calabi metric
`ĥ = s⁻² η² + ((2/3) s^(2/3) ds)² + s^(2/3) h` on `EuclideanSpace ℝ (Fin 8)`. -/
def calabiSU4Scale (s : ℝ) : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  diagCLM (calabiScaleWeights s)

/-- The Calabi $\mathrm{SU}(4)$ metric
`ĥ = s⁻² u₀ v₀ + ((2/3) s^(2/3))² u₁ v₁ + s^(2/3) ∑ uᵢ vᵢ` on `EuclideanSpace ℝ (Fin 8)`. -/
def calabiSU4Metric (s : ℝ) (u v : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  s ^ (-2 : ℤ) * u 0 * v 0 + ((2 / 3 : ℝ) * s ^ (2 / 3 : ℝ)) ^ 2 * u 1 * v 1 +
    s ^ (2 / 3 : ℝ) * ∑ i : Fin 6, u i.succ.succ * v i.succ.succ

theorem calabiSU4Metric_def (s : ℝ) (u v : EuclideanSpace ℝ (Fin 8)) :
    calabiSU4Metric s u v =
      s ^ (-2 : ℤ) * u 0 * v 0 + ((2 / 3 : ℝ) * s ^ (2 / 3 : ℝ)) ^ 2 * u 1 * v 1 +
        s ^ (2 / 3 : ℝ) * ∑ i : Fin 6, u i.succ.succ * v i.succ.succ := by rfl

/-- `calabiSU4Metric s` is the Euclidean inner product pulled back by `calabiSU4Scale s`. -/
theorem calabiSU4Metric_eq_inner_scale {s : ℝ} (hs : 0 < s)
    (u v : EuclideanSpace ℝ (Fin 8)) :
    calabiSU4Metric s u v = ⟪calabiSU4Scale s u, calabiSU4Scale s v⟫ := by
  have hs23 : s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) = s ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  have hs_inv : s⁻¹ * s⁻¹ = s ^ (-2 : ℤ) := by rw [zpow_neg, zpow_two, mul_inv]
  rw [calabiSU4Metric, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Finset.mul_sum, add_assoc]
  conv_rhs => rw [Fin.sum_univ_succ]; arg 2; rw [Fin.sum_univ_succ]
  congr 1
  · simp only [calabiSU4Scale, diagCLM_apply, calabiScaleWeights, ↓reduceIte]
    rw [← hs_inv]; ring
  · congr 1
    · simp only [calabiSU4Scale, diagCLM_apply, calabiScaleWeights, Fin.succ_zero_eq_one,
        show (1 : Fin 8) ≠ 0 by decide, ↓reduceIte]
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne0 : i.succ.succ ≠ (0 : Fin 8) := Fin.succ_ne_zero _
      have hne1 : i.succ.succ ≠ (1 : Fin 8) := fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)
      simp only [calabiSU4Scale, diagCLM_apply, calabiScaleWeights, hne0, hne1, ↓reduceIte]
      calc s ^ (2 / 3 : ℝ) * (u i.succ.succ * v i.succ.succ)
          = (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) * (u i.succ.succ * v i.succ.succ) := by rw [hs23]
        _ = (s ^ (1 / 3 : ℝ) * v i.succ.succ) * (s ^ (1 / 3 : ℝ) * u i.succ.succ) := by ring

/-- Pulling back `spin7TorusMetric s 1` along `x₁ ↦ (2/3) s^(1/3) x₁` reproduces
`calabiSU4Metric s` for all `s > 0`. -/
theorem calabiSU4Metric_eq_spin7TorusMetric {s : ℝ} (hs : 0 < s)
    (u v : EuclideanSpace ℝ (Fin 8)) :
    calabiSU4Metric s u v =
      spin7TorusMetric s 1
        (diagCLM (fun i : Fin 8 ↦ if i = 1 then (2 / 3 : ℝ) * s ^ (1 / 3 : ℝ) else 1) u)
        (diagCLM (fun i : Fin 8 ↦ if i = 1 then (2 / 3 : ℝ) * s ^ (1 / 3 : ℝ) else 1) v) := by
  have hs43 : s ^ (2 / 3 : ℝ) * (s ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) =
      s ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  rw [calabiSU4Metric, spin7TorusMetric]
  simp only [diagCLM_apply, one_zpow, mul_one,
    show (0 : Fin 8) ≠ 1 by decide, ↓reduceIte, one_mul]
  have hsum : ∑ i : Fin 6,
      ((if i.succ.succ = (1 : Fin 8) then (2 / 3 : ℝ) * s ^ (1 / 3 : ℝ) else 1) * u i.succ.succ) *
      ((if i.succ.succ = (1 : Fin 8) then (2 / 3 : ℝ) * s ^ (1 / 3 : ℝ) else 1) * v i.succ.succ) =
      ∑ i : Fin 6, u i.succ.succ * v i.succ.succ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne1 : i.succ.succ ≠ (1 : Fin 8) := fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)
    simp only [hne1, ↓reduceIte, one_mul]
  rw [hsum]
  linear_combination (4 / 9 * u 1 * v 1) * hs43.symm

end CalabiSU4

/-! ### 4. Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

/-- For ALL `H > 0`, `asG2Form H ∧ asG2DualForm H ≠ 0` (non-degeneracy of the weighted $G_2$
structure). -/
theorem asG2Form_wedge_asG2DualForm_ne_zero {H : ℝ} (hH : 0 < H) :
    (asG2Form H).wedge (asG2DualForm H) ≠ 0 := by
  rw [asG2Form_wedge_asG2DualForm hH]
  exact smul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hH.ne'))
    asStdOrientation7_volumeFormL_ne_zero

/-- For ALL `H > 0`, `asG2Form H ≠ 0`. -/
theorem asG2Form_ne_zero_of_pos {H : ℝ} (hH : 0 < H) : asG2Form H ≠ 0 := by
  intro h
  exact asG2Form_wedge_asG2DualForm_ne_zero hH (by rw [h, su3_wedge_zero_left])

/-- Positive witness at `H = 1`: `asG2Form 1 ≠ 0`. -/
theorem asG2Form_one_ne_zero : asG2Form 1 ≠ 0 := asG2Form_ne_zero_of_pos one_pos

/-- Positive witness at `H = 2`: `asG2Form 2 ≠ 0`. -/
theorem asG2Form_two_ne_zero : asG2Form 2 ≠ 0 := asG2Form_ne_zero_of_pos (by norm_num)

/-- Non-constancy witness: `asG2Form 1 ≠ asG2Form 2`. -/
theorem asG2Form_one_ne_asG2Form_two : asG2Form 1 ≠ asG2Form 2 := by
  intro h
  have hres := congrArg (fun α ↦ α.compContinuousLinearMap su3Incl6To7) h
  rw [asG2Form_one_restrict, asG2Form_restrict 2] at hres
  have hw := congrArg (fun α ↦ α.wedge stdSU3PsiMinus) hres
  rw [ContinuousAlternatingMap.wedge_smul_left, stdSU3PsiPlus_wedge_stdSU3PsiMinus,
    smul_smul] at hw
  have hsub : ((4 : ℝ) - (2 : ℝ) ^ (3 / 2 : ℝ) * 4) • su3StdOrientation.volumeFormL = 0 := by
    rw [sub_smul]; exact sub_eq_zero.mpr hw
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hcoef : (4 : ℝ) - (2 : ℝ) ^ (3 / 2 : ℝ) * 4 ≠ 0 := by linarith
  exact smul_ne_zero hcoef su3StdOrientation_volumeFormL_ne_zero hsub

/-- Negative sharpness witness at `H = 0`: `asG2DualForm 0 = 0`, so `(asG2Form 0) ∧ (asG2DualForm 0)
= 0`, showing `0 < H` is necessary for non-degeneracy. -/
theorem asG2DualForm_zero : asG2DualForm 0 = 0 := by
  rw [asG2DualForm]; simp

/-- For ALL `s > 0, H > 0`, `spin7TorusForm s H ∧ spin7TorusForm s H ≠ 0`. -/
theorem spin7TorusForm_wedge_self_ne_zero {s H : ℝ} (hs : 0 < s) (hH : 0 < H) :
    (spin7TorusForm s H).wedge (spin7TorusForm s H) ≠ 0 := by
  rw [spin7TorusForm_wedge_self_eq hs hH]
  exact smul_ne_zero
    (mul_ne_zero (by norm_num) (mul_ne_zero (Real.rpow_pos_of_pos hs _).ne' (pow_ne_zero 2 hH.ne')))
    torusStdOrientation8_volumeFormL_ne_zero

/-- For ALL `s > 0, H > 0`, `spin7TorusForm s H ≠ 0`. -/
theorem spin7TorusForm_ne_zero_of_pos {s H : ℝ} (hs : 0 < s) (hH : 0 < H) :
    spin7TorusForm s H ≠ 0 := by
  intro h
  exact spin7TorusForm_wedge_self_ne_zero hs hH (by rw [h, su3_wedge_zero_left])

/-- Positive witness at `(s, H) = (1, 1)`: `spin7TorusForm 1 1 ≠ 0`. -/
theorem spin7TorusForm_one_one_ne_zero : spin7TorusForm 1 1 ≠ 0 :=
  spin7TorusForm_ne_zero_of_pos one_pos one_pos

/-- Positive witness at `(s, H) = (3, 2)`: `spin7TorusForm 3 2 ≠ 0`. -/
theorem spin7TorusForm_three_two_ne_zero : spin7TorusForm 3 2 ≠ 0 :=
  spin7TorusForm_ne_zero_of_pos (by norm_num) (by norm_num)

/-- Non-constancy witness: `spin7TorusForm 1 1 ≠ spin7TorusForm 3 2`. -/
theorem spin7TorusForm_one_one_ne_three_two : spin7TorusForm 1 1 ≠ spin7TorusForm 3 2 := by
  intro h
  have hw := congrArg (fun α ↦ α.wedge α) h
  rw [spin7TorusForm_wedge_self_eq one_pos one_pos,
    spin7TorusForm_wedge_self_eq (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)] at hw
  have hsub : ((14 * ((1 : ℝ) ^ (4 / 3 : ℝ) * 1 ^ 2)) -
      (14 * ((3 : ℝ) ^ (4 / 3 : ℝ) * 2 ^ 2))) • torusStdOrientation8.volumeFormL = 0 := by
    rw [sub_smul]; exact sub_eq_zero.mpr hw
  have hcoef : (14 * ((1 : ℝ) ^ (4 / 3 : ℝ) * 1 ^ 2)) -
      (14 * ((3 : ℝ) ^ (4 / 3 : ℝ) * 2 ^ 2)) ≠ 0 := by
    have hgt : (1 : ℝ) < (3 : ℝ) ^ (4 / 3 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    norm_num
    linarith
  exact smul_ne_zero hcoef torusStdOrientation8_volumeFormL_ne_zero hsub

/-- Negative sharpness witness at `s = 0`: `(spin7TorusForm 0 H) ∧ (spin7TorusForm 0 H) = 0`,
showing `0 < s` is strictly necessary for non-degeneracy of the $\mathbb{T}^2$-quotient form. -/
theorem spin7TorusForm_zero_wedge_self (H : ℝ) :
    (spin7TorusForm 0 H).wedge (spin7TorusForm 0 H) = 0 := by
  rw [spin7TorusForm_eq_eta_wedge_asG2Form_add]
  have h0 : (0 : ℝ) ^ (4 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  rw [h0, zero_smul, add_zero]
  set φ := (asG2Form H).compContinuousLinearMap su3Proj8To7
  have a1 : (torusEta8.wedge φ).wedge (torusEta8.wedge φ) =
      torusEta8.wedge (φ.wedge (torusEta8.wedge φ)) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc torusEta8 φ (torusEta8.wedge φ) v
  have a2 : (φ.wedge torusEta8).wedge φ = φ.wedge (torusEta8.wedge φ) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc φ torusEta8 φ v
  have a3 : torusEta8.wedge ((torusEta8.wedge φ).wedge φ) =
      (torusEta8.wedge (torusEta8.wedge φ)).wedge φ := by
    ext v; simpa using (ContinuousAlternatingMap.wedge_assoc torusEta8 (torusEta8.wedge φ) φ v).symm
  have a4 : (torusEta8.wedge torusEta8).wedge φ = torusEta8.wedge (torusEta8.wedge φ) := by
    ext v; simpa using ContinuousAlternatingMap.wedge_assoc torusEta8 torusEta8 φ v
  rw [a1, ← a2, su3_wedge_comm_3_1 φ torusEta8, su3_wedge_neg_left, su3_wedge_neg_right,
    a3, ← a4, su3_wedge_self_one torusEta8, su3_wedge_zero_left, su3_wedge_zero_left, neg_zero]

/-- Positive metric witness: `asG2Metric 2` is strictly positive on `su3E 7 0`. -/
theorem asG2Metric_two_su3E_zero : asG2Metric 2 (su3E 7 0) (su3E 7 0) = 1 / 4 := by
  rw [asG2Metric]
  have hz : su3E 7 0 0 = 1 := by simp [su3E_def, EuclideanSpace.basisFun_apply]
  have hs : ∀ i : Fin 6, su3E 7 0 i.succ = 0 := fun i ↦ by
    simp [su3E_def, EuclideanSpace.basisFun_apply, Fin.succ_ne_zero]
  simp only [hz, hs, mul_zero, Finset.sum_const_zero]
  norm_num

/-- Positive metric witness: `calabiSU4Metric 1` agrees with the weighted sum at `su3E 8 1`. -/
theorem calabiSU4Metric_one_su3E_one : calabiSU4Metric 1 (su3E 8 1) (su3E 8 1) = 4 / 9 := by
  rw [calabiSU4Metric]
  have h0 : su3E 8 1 0 = 0 := by simp [su3E_def, EuclideanSpace.basisFun_apply]
  have h1 : su3E 8 1 1 = 1 := by simp [su3E_def, EuclideanSpace.basisFun_apply]
  have hs : ∀ i : Fin 6, su3E 8 1 i.succ.succ = 0 := fun i ↦ by
    have hne : i.succ.succ ≠ (1 : Fin 8) := fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)
    simp [su3E_def, EuclideanSpace.basisFun_apply, hne]
  simp only [h0, h1, hs, mul_zero, Finset.sum_const_zero]
  norm_num

end Witnesses

end SpecialHolonomy

end
