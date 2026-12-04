/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.Parabolic.Holder.CompSpatial

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Parabolic Even Reflection Across the Normal Hyperplane

This module provides reflection and folding across `{x₁ = 0}` in `ℝⁿ` (`2 ≤ n`) on parabolic Hölder
spaces, together with even `C^{2+α, 1+α/2}` extension across `{x₁ = 0}` under a vanishing normal
derivative condition.

## Main declarations

* `TauCeti.PDE.reflectNormalLIE`, `TauCeti.PDE.reflectNormalCLE`, `TauCeti.PDE.reflectNormalCLM`:
  linear reflection across the Fermi normal hyperplane `{x₁ = 0}` in `ℝⁿ` (`2 ≤ n`).
* `TauCeti.PDE.absNormal`, `TauCeti.PDE.lipschitzWith_absNormal`: `1`-Lipschitz folding
  `x ↦ (x₀, |x₁|, x₂, ..., xₙ₋₁)` onto the half-space `{x₁ ≥ 0}`.
* `TauCeti.PDE.evenReflectHolderL`, `TauCeti.PDE.norm_evenReflectHolderL_le_one`: even reflection
  of bounded parabolic Hölder fields across `{x₁ = 0}` with operator norm `≤ 1`.
* `TauCeti.PDE.evenReflectParabolicC2`, `TauCeti.PDE.compSpatialL_reflect_evenReflectParabolicC2`,
  `TauCeti.PDE.norm_evenReflectParabolicC2_le`: even extension of a `ParabolicC2HolderSpace`
  function with vanishing `x₁`-derivative on `{x₁ = 0}`, with norm bound `≤ 2 ‖u‖`.
-/

public section
noncomputable section

open Filter Set Topology Metric InnerProductSpace TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction

namespace TauCeti.PDE

/-! ### Reflection and folding across the normal hyperplane `{x₁ = 0}` -/

section NormalReflection

variable {n : ℕ}

/-- Linear isometry reflecting coordinate `1` (the lifted Fermi normal coordinate) in `ℝⁿ`. -/
def reflectNormalLIE (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun x := WithLp.toLp 2 fun i : Fin n ↦ if i = ⟨1, by omega⟩ then -x i else x i
      map_add' x y := by
        ext i; by_cases hi : i = ⟨1, by omega⟩
        · simp only [hi, ↓reduceIte, PiLp.add_apply]; ring
        · simp [hi]
      map_smul' c x := by
        ext i; by_cases hi : i = ⟨1, by omega⟩ <;> simp [hi] }
  { toLinearEquiv := LinearEquiv.ofLinearMap f f
      (by ext x i; by_cases hi : i = ⟨1, by omega⟩ <;> simp [f, hi])
      (by ext x i; by_cases hi : i = ⟨1, by omega⟩ <;> simp [f, hi])
    norm_map' x := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = ⟨1, by omega⟩ <;> simp [f, hi] }

/-- Coordinate evaluation of `reflectNormalLIE`: negates coordinate `1` and fixes all others. -/
@[simp]
theorem reflectNormalLIE_apply (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reflectNormalLIE hn x i = if i = ⟨1, by omega⟩ then -x i else x i := by rfl

/-- Reflection across `{x₁ = 0}` is its own inverse. -/
@[simp]
theorem reflectNormalLIE_symm (hn : 2 ≤ n) :
    (reflectNormalLIE hn).symm = reflectNormalLIE hn := by
  ext x i; rfl

/-- Reflecting twice across `{x₁ = 0}` is the identity. -/
@[simp]
theorem reflectNormalLIE_involutive (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    reflectNormalLIE hn (reflectNormalLIE hn x) = x := by
  ext i; by_cases hi : i = ⟨1, by omega⟩ <;> simp [hi]

/-- Reflection across `{x₁ = 0}` fixes every point on the hyperplane `{x₁ = 0}`. -/
theorem reflectNormalLIE_eq_self_of_zero (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ⟨1, by omega⟩ = 0) : reflectNormalLIE hn x = x := by
  ext i; by_cases hi : i = ⟨1, by omega⟩ <;> simp [hi, hx]

/-- Reflection across `{x₁ = 0}` as a continuous linear equivalence. -/
def reflectNormalCLE (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (reflectNormalLIE hn).toContinuousLinearEquiv

/-- Applying `reflectNormalCLE` agrees with `reflectNormalLIE`. -/
@[simp]
theorem reflectNormalCLE_apply (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    reflectNormalCLE hn x = reflectNormalLIE hn x := by rfl

/-- `reflectNormalCLE` is its own inverse. -/
@[simp]
theorem reflectNormalCLE_symm (hn : 2 ≤ n) :
    (reflectNormalCLE hn).symm = reflectNormalCLE hn := by
  ext x; rfl

/-- Reflection across `{x₁ = 0}` as a continuous linear map. -/
def reflectNormalCLM (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (reflectNormalLIE hn).toContinuousLinearMap

/-- Applying `reflectNormalCLM` agrees with `reflectNormalLIE`. -/
@[simp]
theorem reflectNormalCLM_apply (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    reflectNormalCLM hn x = reflectNormalLIE hn x := by rfl

/-- The operator norm of `reflectNormalCLM` is at most `1`. -/
theorem norm_reflectNormalCLM_le (hn : 2 ≤ n) : ‖reflectNormalCLM hn‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [reflectNormalCLM_apply, (reflectNormalLIE hn).norm_map, one_mul]

/-- Folding `x ↦ (x₀, |x₁|, x₂, ..., xₙ₋₁)` onto the half-space `{x₁ ≥ 0}`. -/
def absNormal (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if i = ⟨1, by omega⟩ then |x i| else x i

/-- Coordinate evaluation of `absNormal`: takes `|x₁|` on coordinate `1` and fixes all others. -/
@[simp]
theorem absNormal_apply (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    absNormal hn x i = if i = ⟨1, by omega⟩ then |x i| else x i := by rfl

/-- Folding onto `{x₁ ≥ 0}` fixes every point with nonnegative coordinate `x₁`. -/
theorem absNormal_eq_self_of_nonneg (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : 0 ≤ x ⟨1, by omega⟩) : absNormal hn x = x := by
  ext i; by_cases hi : i = ⟨1, by omega⟩
  · subst hi; simp [abs_of_nonneg hx]
  · simp [hi]

/-- Folding onto `{x₁ ≥ 0}` agrees with `reflectNormalLIE` on `{x₁ ≤ 0}`. -/
theorem absNormal_eq_reflect_of_nonpos (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ⟨1, by omega⟩ ≤ 0) : absNormal hn x = reflectNormalLIE hn x := by
  ext i; by_cases hi : i = ⟨1, by omega⟩
  · subst hi; simp [abs_of_nonpos hx]
  · simp [hi]

/-- Folding onto `{x₁ ≥ 0}` is invariant under precomposition with `reflectNormalLIE`. -/
@[simp]
theorem absNormal_reflectNormal (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    absNormal hn (reflectNormalLIE hn x) = absNormal hn x := by
  ext i; by_cases hi : i = ⟨1, by omega⟩ <;> simp [hi]

/-- Folding onto `{x₁ ≥ 0}` is `1`-Lipschitz. -/
theorem lipschitzWith_absNormal (hn : 2 ≤ n) : LipschitzWith 1 (absNormal hn) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = ⟨1, by omega⟩
  · simp only [PiLp.sub_apply, absNormal_apply, hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    have h1 := abs_abs_sub_abs_le_abs_sub (x ⟨1, by omega⟩) (y ⟨1, by omega⟩)
    nlinarith [sq_abs (|x ⟨1, by omega⟩| - |y ⟨1, by omega⟩|),
      sq_abs (x ⟨1, by omega⟩ - y ⟨1, by omega⟩),
      abs_nonneg (|x ⟨1, by omega⟩| - |y ⟨1, by omega⟩|)]
  · simp [hi]

/-- Even reflection of a bounded parabolic Hölder field across `{x₁ = 0}`, with operator norm `≤ 1`.
-/
def evenReflectHolderL (hn : 2 ≤ n) {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ} :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) Y →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) Y :=
  HolderSpace.compLipschitzL (slabSpaceMap (absNormal hn))
    (by
      simpa using lipschitzWith_slabSpaceMap (a := a) (b := b) (lipschitzWith_absNormal hn))

/-- Pointwise evaluation of `evenReflectHolderL` folds the spatial coordinate via `absNormal`. -/
@[simp]
theorem evenReflectHolderL_apply (hn : 2 ≤ n) {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ}
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) Y)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    evenReflectHolderL hn f p = f (slabSpaceMap (absNormal hn) p) := by
  simp [evenReflectHolderL]

/-- The operator norm of `evenReflectHolderL` on parabolic Hölder spaces is at most `1`. -/
theorem norm_evenReflectHolderL_le_one (hn : 2 ≤ n) {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ} :
    ‖evenReflectHolderL (α := α) (Y := Y) (a := a) (b := b) hn‖ ≤ 1 := by
  rw [evenReflectHolderL]
  exact HolderSpace.norm_compLipschitzL_le_one (α := α) (Y := Y) _

/-- On the half-slab `{x₁ ≥ 0}`, `evenReflectHolderL` agrees with the original field. -/
theorem evenReflectHolderL_of_nonneg (hn : 2 ≤ n) {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ}
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) Y)
    (x : EuclideanSpace ℝ (Fin n)) (hx : 0 ≤ x ⟨1, by omega⟩) (t : Icc a b) :
    evenReflectHolderL hn f (slabMk x t) = f (slabMk x t) := by
  rw [evenReflectHolderL_apply, slabSpaceMap_slabMk, absNormal_eq_self_of_nonneg hn hx]

/-- `evenReflectHolderL f` is even with respect to spatial reflection across `{x₁ = 0}`. -/
theorem evenReflectHolderL_reflect (hn : 2 ≤ n) {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ}
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) Y)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    evenReflectHolderL hn f (slabSpaceMap (reflectNormalLIE hn) p) =
      evenReflectHolderL hn f p := by
  rw [evenReflectHolderL_apply, evenReflectHolderL_apply, slabSpaceMap_slabSpaceMap]
  congr 1
  rw [← slabMk_space_slabTime p, slabSpaceMap_slabMk, slabSpaceMap_slabMk]
  simp only [Function.comp_apply, absNormal_reflectNormal]

end NormalReflection

/-! ### Even reflection of `ParabolicC2HolderSpace` across `{x₁ = 0}` -/

section EvenReflectParabolicC2

variable {n : ℕ}

private lemma opNorm_comp_reflectNormal_le (hn : 2 ≤ n)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖L.comp (reflectNormalCLM hn)‖ ≤ ‖L‖ :=
  (ContinuousLinearMap.opNorm_comp_le L (reflectNormalCLM hn)).trans
    (mul_le_of_le_one_right (norm_nonneg L) (norm_reflectNormalCLM_le hn))

private lemma opNorm_bilinearComp_reflectNormal_le (hn : 2 ≤ n)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖B.bilinearComp (reflectNormalCLM hn) (reflectNormalCLM hn)‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [ContinuousLinearMap.bilinearComp_apply, reflectNormalCLM_apply]
  calc ‖B (reflectNormalLIE hn v) (reflectNormalLIE hn w)‖
      ≤ ‖B‖ * ‖reflectNormalLIE hn v‖ * ‖reflectNormalLIE hn w‖ := B.le_opNorm₂ _ _
    _ = ‖B‖ * ‖v‖ * ‖w‖ := by
        rw [(reflectNormalLIE hn).norm_map, (reflectNormalLIE hn).norm_map]

private lemma spatialFDeriv_comp_reflect_eq_self (hn : 2 ≤ n) {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0)
    (t : Icc a b) {x : EuclideanSpace ℝ (Fin n)} (hx : x ⟨1, by omega⟩ = 0) :
    (spatialFDerivL u (slabMk x t)).comp (reflectNormalCLM hn) = spatialFDerivL u (slabMk x t) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, reflectNormalCLM_apply]
  have hv : reflectNormalLIE hn v =
      v - (2 * v ⟨1, by omega⟩) • EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ) := by
    ext i; by_cases hi : i = ⟨1, by omega⟩
    · subst hi; simp [EuclideanSpace.single]; ring
    · simp [EuclideanSpace.single, hi]
  rw [hv, map_sub, map_smul, hu t x hx, smul_zero, sub_zero]

private lemma spatialSecondFDeriv_bilinearComp_reflect_eq_self (hn : 2 ≤ n) {α : ℝ≥0}
    {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0)
    (t : Icc a b) {x : EuclideanSpace ℝ (Fin n)} (hx : x ⟨1, by omega⟩ = 0) :
    (spatialSecondFDerivL u (slabMk x t)).bilinearComp (reflectNormalCLM hn) (reflectNormalCLM hn) =
      spatialSecondFDerivL u (slabMk x t) := by
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have hsymm : ∀ v w, spatialSecondFDerivL u (slabMk x t) v w =
      spatialSecondFDerivL u (slabMk x t) w v := fun v w ↦ by
    have hs := ((u.contDiff_spatialSlice t).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) v w
    simpa [u.fderiv_fderiv_eq t x] using hs
  have htan : ∀ w : EuclideanSpace ℝ (Fin n), w ⟨1, by omega⟩ = 0 →
      spatialSecondFDerivL u (slabMk x t) w e₁ = 0 := fun w hw ↦ by
    have hcomp : HasDerivAt (fun s : ℝ ↦ spatialFDerivL u (slabMk (x + s • w) t) e₁)
        (spatialSecondFDerivL u (slabMk x t) w e₁) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      have h0 : x + (0 : ℝ) • w = x := by simp
      have hEval := (ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp x
        (u.hasSpatialSecondFDerivAt t x)
      have hEval0 : HasFDerivAt (fun y ↦ spatialFDerivL u (slabMk y t) e₁)
          ((ContinuousLinearMap.apply ℝ ℝ e₁).comp (spatialSecondFDerivL u (slabMk x t)))
          (x + (0 : ℝ) • w) := h0.symm ▸ hEval
      exact hEval0.comp_hasDerivAt 0 hline
    have hzero : (fun s : ℝ ↦ spatialFDerivL u (slabMk (x + s • w) t) e₁) = fun _ ↦ 0 :=
      funext fun s ↦ hu t (x + s • w) (by simp [hx, hw])
    rw [hzero] at hcomp
    exact hcomp.unique (hasDerivAt_const 0 (0 : ℝ))
  have htan' : ∀ w : EuclideanSpace ℝ (Fin n), w ⟨1, by omega⟩ = 0 →
      spatialSecondFDerivL u (slabMk x t) e₁ w = 0 := fun w hw ↦ by
    rw [hsymm, htan w hw]
  ext v w
  simp only [ContinuousLinearMap.bilinearComp_apply, reflectNormalCLM_apply]
  let cv : ℝ := v ⟨1, by omega⟩
  let cw : ℝ := w ⟨1, by omega⟩
  let vt : EuclideanSpace ℝ (Fin n) := v - cv • e₁
  let wt : EuclideanSpace ℝ (Fin n) := w - cw • e₁
  have hvt : vt ⟨1, by omega⟩ = 0 := by simp [vt, cv, e₁, EuclideanSpace.single]
  have hwt : wt ⟨1, by omega⟩ = 0 := by simp [wt, cw, e₁, EuclideanSpace.single]
  have hv_eq : v = vt + cv • e₁ := by simp [vt]
  have hw_eq : w = wt + cw • e₁ := by simp [wt]
  have hRv : reflectNormalLIE hn v = vt - cv • e₁ := by
    ext i; by_cases hi : i = ⟨1, by omega⟩
    · subst hi; simp [vt, cv, e₁, EuclideanSpace.single]
    · simp [vt, cv, e₁, EuclideanSpace.single, hi]
  have hRw : reflectNormalLIE hn w = wt - cw • e₁ := by
    ext i; by_cases hi : i = ⟨1, by omega⟩
    · subst hi; simp [wt, cw, e₁, EuclideanSpace.single]
    · simp [wt, cw, e₁, EuclideanSpace.single, hi]
  conv_lhs => rw [hRv, hRw]
  conv_rhs => rw [hv_eq, hw_eq]
  simp only [map_sub, map_add, map_smul, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, htan vt hvt, htan' wt hwt]
  ring

private lemma continuous_if_nonneg_normal (hn : 2 ≤ n) {a b : ℝ} {G : Type*} [TopologicalSpace G]
    {f₁ f₂ : slab (E := EuclideanSpace ℝ (Fin n)) a b → G}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heq : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ = 0 →
      f₁ p = f₂ p) :
    Continuous fun p : slab (E := EuclideanSpace ℝ (Fin n)) a b ↦
      if 0 ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩
      then f₁ p else f₂ p := by
  let S₁ : Set (slab (E := EuclideanSpace ℝ (Fin n)) a b) :=
    {p | 0 ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩}
  let S₂ : Set (slab (E := EuclideanSpace ℝ (Fin n)) a b) :=
    {p | (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ ≤ 0}
  have hcoord : Continuous fun p : slab (E := EuclideanSpace ℝ (Fin n)) a b ↦
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ :=
    (EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)).continuous.comp lipschitzWith_slabSpace.continuous
  have hS₁ : IsClosed S₁ := isClosed_le continuous_const hcoord
  have hS₂ : IsClosed S₂ := isClosed_le hcoord continuous_const
  have huniv : S₁ ∪ S₂ = univ := by
    ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total 0 _
  rw [← continuousOn_univ, ← huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
  · refine hf₁.continuousOn.congr fun p hp ↦ ?_
    simp [S₁] at hp; simp [hp]
  · refine hf₂.continuousOn.congr fun p hp ↦ ?_
    simp only [S₂, mem_ofPred_eq] at hp
    by_cases h0 : 0 ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩
    · simp only [h0, ↓reduceIte]; exact heq p (le_antisymm hp h0)
    · simp [h0]

private lemma holderWith_evenReflectHessian (hn : 2 ≤ n) {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0) :
    HolderWith
      (2 * nnHolderNorm α (spatialSecondFDerivL u :
        slab (E := EuclideanSpace ℝ (Fin n)) a b → _)) α
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) a b ↦
        if 0 ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ then
          spatialSecondFDerivL u p
        else
          (spatialSecondFDerivL u (slabSpaceMap (reflectNormalLIE hn) p)).bilinearComp
            (reflectNormalCLM hn) (reflectNormalCLM hn)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let R := reflectNormalCLM hn
  let vxx_fun : slab (E := E) a b → (E →L[ℝ] E →L[ℝ] ℝ) := fun p ↦
    if 0 ≤ (p : ParabolicSpaceTime E).space ⟨1, by omega⟩ then
      spatialSecondFDerivL u p
    else
      (spatialSecondFDerivL u (slabSpaceMap (reflectNormalLIE hn) p)).bilinearComp R R
  let C := nnHolderNorm α (spatialSecondFDerivL u : slab (E := E) a b → _)
  have hHu : HolderWith C α (spatialSecondFDerivL u : slab (E := E) a b → _) :=
    (spatialSecondFDerivL u).holderWith
  have hbil_edist : ∀ H₁ H₂ : E →L[ℝ] E →L[ℝ] ℝ,
      edist (H₁.bilinearComp R R) (H₂.bilinearComp R R) ≤ edist H₁ H₂ := fun H₁ H₂ ↦ by
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : H₁.bilinearComp R R - H₂.bilinearComp R R = (H₁ - H₂).bilinearComp R R := by
      ext v w; simp
    rw [hsub]
    exact opNorm_bilinearComp_reflectNormal_le hn (H₁ - H₂)
  have hR_edist : ∀ p q : slab (E := E) a b,
      edist (slabSpaceMap (reflectNormalLIE hn) p) (slabSpaceMap (reflectNormalLIE hn) q) =
        edist p q := fun p q ↦ by
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    obtain ⟨y, s, rfl⟩ : ∃ y s, slabMk y s = q := ⟨_, _, slabMk_space_slabTime q⟩
    simp only [slabSpaceMap_slabMk, edist_slabMk, (reflectNormalLIE hn).isometry.edist_eq]
  have htwoC : (C : ℝ≥0∞) + (C : ℝ≥0∞) = ((2 * C : ℝ≥0) : ℝ≥0∞) := by
    rw [two_mul, ENNReal.coe_add]
  have hcross : ∀ (p q : slab (E := E) a b),
      0 ≤ (p : ParabolicSpaceTime E).space ⟨1, by omega⟩ →
      (q : ParabolicSpaceTime E).space ⟨1, by omega⟩ < 0 →
      edist (vxx_fun p) (vxx_fun q) ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) * edist p q ^ (α : ℝ) := by
    intro p q hp hq
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    obtain ⟨y, s, rfl⟩ : ∃ y s, slabMk y s = q := ⟨_, _, slabMk_space_slabTime q⟩
    simp only [space_slabMk] at hp hq
    let den : ℝ := x ⟨1, by omega⟩ - y ⟨1, by omega⟩
    have hden_pos : 0 < den := by dsimp only [den]; linarith
    let θ : ℝ := x ⟨1, by omega⟩ / den
    have hθ0 : 0 ≤ θ := div_nonneg hp hden_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by dsimp only [den]; linarith)
    let z : E := (1 - θ) • x + θ • y
    have hz1 : z ⟨1, by omega⟩ = 0 := by
      change (1 - θ) * x ⟨1, by omega⟩ + θ * y ⟨1, by omega⟩ = 0
      dsimp only [θ]
      field_simp [hden_pos.ne']
      dsimp only [den]; ring
    let r : slab (E := E) a b := slabMk z t
    have hpr : edist (slabMk x t) r ≤ edist (slabMk x t) (slabMk y s) := by
      dsimp only [r]
      rw [edist_slabMk, edist_slabMk, edist_self, ENNReal.zero_rpow_of_pos (by norm_num),
        add_zero]
      have hxz : x - z = θ • (x - y) := by dsimp only [z]; module
      have hdist : dist x z ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm, hxz, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ1
      calc edist x z ≤ edist x y := by
            rw [edist_dist, edist_dist]; exact ENNReal.ofReal_le_ofReal hdist
        _ ≤ edist x y + edist t s ^ (1 / 2 : ℝ) := le_self_add
    have hrq : edist r (slabSpaceMap (reflectNormalLIE hn) (slabMk y s)) ≤
        edist (slabMk x t) (slabMk y s) := by
      dsimp only [r]
      rw [slabSpaceMap_slabMk, edist_slabMk, edist_slabMk]
      have hRz : reflectNormalLIE hn z = z := reflectNormalLIE_eq_self_of_zero hn hz1
      have hzy : dist z (reflectNormalLIE hn y) = dist z y := by
        simpa only [hRz] using (reflectNormalLIE hn).isometry.dist_eq z y
      have hzy_sub : z - y = (1 - θ) • (x - y) := by dsimp only [z]; module
      have hdist : dist z y ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm, hzy_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      gcongr
      rw [edist_dist, edist_dist, hzy]
      exact ENNReal.ofReal_le_ofReal hdist
    have hvxx_r : vxx_fun r = spatialSecondFDerivL u r := by
      dsimp only [vxx_fun, r]; simp [hz1]
    have hvxx_r' : spatialSecondFDerivL u r =
        (spatialSecondFDerivL u r).bilinearComp R R :=
      (spatialSecondFDeriv_bilinearComp_reflect_eq_self hn u hu t hz1).symm
    have hvxx_p : vxx_fun (slabMk x t) = spatialSecondFDerivL u (slabMk x t) := by
      dsimp only [vxx_fun]; simp [hp]
    have hvxx_q : vxx_fun (slabMk y s) =
        (spatialSecondFDerivL u (slabSpaceMap (reflectNormalLIE hn) (slabMk y s))).bilinearComp
          R R := by
      dsimp only [vxx_fun]; simp [not_le.mpr hq]
    have h1 : edist (vxx_fun (slabMk x t)) (vxx_fun r) ≤ C * edist (slabMk x t) r ^ (α : ℝ) := by
      rw [hvxx_p, hvxx_r]; exact hHu _ _
    have h2 : edist (vxx_fun r) (vxx_fun (slabMk y s)) ≤
        C * edist r (slabSpaceMap (reflectNormalLIE hn) (slabMk y s)) ^ (α : ℝ) := by
      rw [hvxx_r, hvxx_r', hvxx_q]
      exact (hbil_edist _ _).trans (hHu _ _)
    calc edist (vxx_fun (slabMk x t)) (vxx_fun (slabMk y s))
        ≤ edist (vxx_fun (slabMk x t)) (vxx_fun r) +
            edist (vxx_fun r) (vxx_fun (slabMk y s)) := edist_triangle _ _ _
      _ ≤ C * edist (slabMk x t) r ^ (α : ℝ) +
            C * edist r (slabSpaceMap (reflectNormalLIE hn) (slabMk y s)) ^ (α : ℝ) :=
          add_le_add h1 h2
      _ ≤ C * edist (slabMk x t) (slabMk y s) ^ (α : ℝ) +
            C * edist (slabMk x t) (slabMk y s) ^ (α : ℝ) := by gcongr
      _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * edist (slabMk x t) (slabMk y s) ^ (α : ℝ) := by
          rw [← add_mul, htwoC]
  intro p q
  change edist (vxx_fun p) (vxx_fun q) ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) * edist p q ^ (α : ℝ)
  by_cases hp : 0 ≤ (p : ParabolicSpaceTime E).space ⟨1, by omega⟩
  · by_cases hq : 0 ≤ (q : ParabolicSpaceTime E).space ⟨1, by omega⟩
    · simp only [vxx_fun, hp, hq, ↓reduceIte]
      exact (hHu p q).trans (mul_le_mul_left (by
        exact_mod_cast (le_mul_of_one_le_left C.coe_nonneg one_le_two)) _)
    · exact hcross p q hp (lt_of_not_ge hq)
  · by_cases hq : 0 ≤ (q : ParabolicSpaceTime E).space ⟨1, by omega⟩
    · rw [edist_comm, edist_comm p q]
      exact hcross q p hq (lt_of_not_ge hp)
    · simp only [vxx_fun, hp, hq, ↓reduceIte]
      calc edist ((spatialSecondFDerivL u (slabSpaceMap (reflectNormalLIE hn) p)).bilinearComp R R)
            ((spatialSecondFDerivL u (slabSpaceMap (reflectNormalLIE hn) q)).bilinearComp R R)
          ≤ edist (spatialSecondFDerivL u (slabSpaceMap (reflectNormalLIE hn) p))
              (spatialSecondFDerivL u (slabSpaceMap (reflectNormalLIE hn) q)) := hbil_edist _ _
        _ ≤ C * edist (slabSpaceMap (reflectNormalLIE hn) p)
              (slabSpaceMap (reflectNormalLIE hn) q) ^ (α : ℝ) := hHu _ _
        _ = C * edist p q ^ (α : ℝ) := by rw [hR_edist]
        _ ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) * edist p q ^ (α : ℝ) :=
            mul_le_mul_left (by exact_mod_cast (le_mul_of_one_le_left C.coe_nonneg one_le_two)) _

private lemma hasFDerivAt_evenReflectValue (hn : 2 ≤ n) {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0)
    (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ u (slabMk (absNormal hn y) t))
      (if 0 ≤ x ⟨1, by omega⟩ then spatialFDerivL u (slabMk x t)
       else (spatialFDerivL u (slabMk (reflectNormalLIE hn x) t)).comp (reflectNormalCLM hn))
      x := by
  let R := reflectNormalCLM hn
  rcases lt_trichotomy (x ⟨1, by omega⟩) 0 with hneg | hzero | hpos
  · simp only [not_le.mpr hneg, ↓reduceIte]
    have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ u (slabMk (absNormal hn y) t)) =ᶠ[𝓝 x]
        fun y : EuclideanSpace ℝ (Fin n) ↦ u (slabMk (reflectNormalLIE hn y) t) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | y ⟨1, by omega⟩ < 0} :=
        isOpen_lt (EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)).continuous continuous_const
      filter_upwards [hopen.mem_nhds hneg] with y hy
      have hy' : y ⟨1, by omega⟩ < 0 := hy
      rw [absNormal_eq_reflect_of_nonpos hn hy'.le]
    have h1 := (u.hasSpatialFDerivAt t (reflectNormalLIE hn x)).comp x R.hasFDerivAt
    have h1' : HasFDerivAt (fun y ↦ u (slabMk (reflectNormalLIE hn y) t))
        ((spatialFDerivL u (slabMk (reflectNormalLIE hn x) t)).comp R) x := h1
    exact h1'.congr_of_eventuallyEq hev
  · simp only [hzero, le_refl, ↓reduceIte]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hu0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp (u.hasSpatialFDerivAt t x)
    have hR0 : (spatialFDerivL u (slabMk x t)).comp R = spatialFDerivL u (slabMk x t) :=
      spatialFDeriv_comp_reflect_eq_self hn u hu t hzero
    rw [Asymptotics.isLittleO_iff] at hu0 ⊢
    intro c hc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hu0 hc)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
    rw [absNormal_eq_self_of_nonneg hn hzero.ge]
    by_cases hh1 : 0 ≤ h ⟨1, by omega⟩
    · rw [absNormal_eq_self_of_nonneg hn (by simp [hzero, hh1])]
      exact hδ hh
    · have hle : (x + h) ⟨1, by omega⟩ ≤ 0 := by simp [hzero, (lt_of_not_ge hh1).le]
      rw [absNormal_eq_reflect_of_nonpos hn hle, map_add,
        reflectNormalLIE_eq_self_of_zero hn hzero]
      have hnorm : ‖reflectNormalLIE hn h‖ = ‖h‖ := (reflectNormalLIE hn).norm_map h
      have hlt : dist (reflectNormalLIE hn h) 0 < δ := by
        simpa [dist_zero_right, hnorm] using hh
      have hL : spatialFDerivL u (slabMk x t) h =
          spatialFDerivL u (slabMk x t) (reflectNormalLIE hn h) := by
        have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L h) hR0
        simpa [R] using this.symm
      rw [hL, ← hnorm]
      exact hδ hlt
  · simp only [hpos.le, ↓reduceIte]
    have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ u (slabMk (absNormal hn y) t)) =ᶠ[𝓝 x]
        fun y : EuclideanSpace ℝ (Fin n) ↦ u (slabMk y t) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨1, by omega⟩} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)).continuous
      filter_upwards [hopen.mem_nhds hpos] with y hy
      have hy' : 0 < y ⟨1, by omega⟩ := hy
      rw [absNormal_eq_self_of_nonneg hn hy'.le]
    exact (u.hasSpatialFDerivAt t x).congr_of_eventuallyEq hev

private lemma hasFDerivAt_evenReflectFDeriv (hn : 2 ≤ n) {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0)
    (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun y ↦ if 0 ≤ y ⟨1, by omega⟩ then spatialFDerivL u (slabMk y t)
        else (spatialFDerivL u (slabMk (reflectNormalLIE hn y) t)).comp (reflectNormalCLM hn))
      (if 0 ≤ x ⟨1, by omega⟩ then spatialSecondFDerivL u (slabMk x t)
       else (spatialSecondFDerivL u (slabMk (reflectNormalLIE hn x) t)).bilinearComp
         (reflectNormalCLM hn) (reflectNormalCLM hn)) x := by
  let R := reflectNormalCLM hn
  rcases lt_trichotomy (x ⟨1, by omega⟩) 0 with hneg | hzero | hpos
  · simp only [not_le.mpr hneg, ↓reduceIte]
    have hev :
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          if 0 ≤ y ⟨1, by omega⟩ then spatialFDerivL u (slabMk y t)
          else (spatialFDerivL u (slabMk (reflectNormalLIE hn y) t)).comp R) =ᶠ[𝓝 x]
        fun y : EuclideanSpace ℝ (Fin n) ↦
          (spatialFDerivL u (slabMk (reflectNormalLIE hn y) t)).comp R := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | y ⟨1, by omega⟩ < 0} :=
        isOpen_lt (EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)).continuous continuous_const
      filter_upwards [hopen.mem_nhds hneg] with y hy
      have hy' : y ⟨1, by omega⟩ < 0 := hy
      simp [not_le.mpr hy']
    have h1 := (R.precomp ℝ).hasFDerivAt.comp x
      ((u.hasSpatialSecondFDerivAt t (reflectNormalLIE hn x)).comp x R.hasFDerivAt)
    have hbil : (spatialSecondFDerivL u (slabMk (reflectNormalLIE hn x) t)).bilinearComp R R =
        (R.precomp ℝ).comp
          ((spatialSecondFDerivL u (slabMk (reflectNormalLIE hn x) t)).comp R) := by
      ext v w; rfl
    rw [hbil]
    exact (show HasFDerivAt
      (fun y ↦ (spatialFDerivL u (slabMk (reflectNormalLIE hn y) t)).comp R)
      ((R.precomp ℝ).comp ((spatialSecondFDerivL u (slabMk (reflectNormalLIE hn x) t)).comp R))
      x from h1).congr_of_eventuallyEq hev
  · simp only [hzero, le_refl, ↓reduceIte]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hu0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp (u.hasSpatialSecondFDerivAt t x)
    have hR1 : (spatialFDerivL u (slabMk x t)).comp R = spatialFDerivL u (slabMk x t) :=
      spatialFDeriv_comp_reflect_eq_self hn u hu t hzero
    have hR2 : (spatialSecondFDerivL u (slabMk x t)).bilinearComp R R =
        spatialSecondFDerivL u (slabMk x t) :=
      spatialSecondFDeriv_bilinearComp_reflect_eq_self hn u hu t hzero
    rw [Asymptotics.isLittleO_iff] at hu0 ⊢
    intro c hc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hu0 hc)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
    simp only [hzero, le_refl, ↓reduceIte]
    by_cases hh1 : 0 ≤ h ⟨1, by omega⟩
    · have hge : 0 ≤ (x + h) ⟨1, by omega⟩ := by simp [hzero, hh1]
      simp only [hge, ↓reduceIte]
      exact hδ hh
    · have hlt0 : (x + h) ⟨1, by omega⟩ < 0 := by simp [hzero, lt_of_not_ge hh1]
      simp only [not_le.mpr hlt0, ↓reduceIte, map_add, reflectNormalLIE_eq_self_of_zero hn hzero]
      have hcomp_eq :
          (spatialFDerivL u (slabMk (x + reflectNormalLIE hn h) t)).comp R -
            spatialFDerivL u (slabMk x t) - spatialSecondFDerivL u (slabMk x t) h =
          (spatialFDerivL u (slabMk (x + reflectNormalLIE hn h) t) -
            spatialFDerivL u (slabMk x t) -
            spatialSecondFDerivL u (slabMk x t) (reflectNormalLIE hn h)).comp R := by
        ext w
        have hw2 : spatialSecondFDerivL u (slabMk x t) (reflectNormalLIE hn h)
            (reflectNormalLIE hn w) = spatialSecondFDerivL u (slabMk x t) h w := by
          have := congrArg (fun H :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ H h w) hR2
          simpa [R] using this
        have hw1 : spatialFDerivL u (slabMk x t) (reflectNormalLIE hn w) =
            spatialFDerivL u (slabMk x t) w := by
          have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L w) hR1
          simpa [R] using this
        simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
          reflectNormalCLM_apply, R, hw1, hw2]
      rw [hcomp_eq]
      have hnorm : ‖reflectNormalLIE hn h‖ = ‖h‖ := (reflectNormalLIE hn).norm_map h
      have hlt : dist (reflectNormalLIE hn h) 0 < δ := by
        simpa [dist_zero_right, hnorm] using hh
      exact (opNorm_comp_reflectNormal_le hn _).trans (by rw [← hnorm]; exact hδ hlt)
  · simp only [hpos.le, ↓reduceIte]
    have hev :
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          if 0 ≤ y ⟨1, by omega⟩ then spatialFDerivL u (slabMk y t)
          else (spatialFDerivL u (slabMk (reflectNormalLIE hn y) t)).comp R) =ᶠ[𝓝 x]
        fun y : EuclideanSpace ℝ (Fin n) ↦ spatialFDerivL u (slabMk y t) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨1, by omega⟩} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (⟨1, by omega⟩ : Fin n)).continuous
      filter_upwards [hopen.mem_nhds hpos] with y hy
      have hy' : 0 < y ⟨1, by omega⟩ := hy
      simp [hy'.le]
    exact (u.hasSpatialSecondFDerivAt t x).congr_of_eventuallyEq hev

/-- Even reflection of a `ParabolicC2HolderSpace` function across the hyperplane `{x₁ = 0}` when
its normal derivative `∂_{x₁} u` vanishes on `{x₁ = 0}`. -/
def evenReflectParabolicC2 (hn : 2 ≤ n) {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab := by
  let R := reflectNormalCLM hn
  let v_bcf : slab (E := EuclideanSpace ℝ (Fin n)) a b →ᵇ ℝ :=
    (valueL u).compContinuous ⟨slabSpaceMap (absNormal hn),
      (lipschitzWith_slabSpaceMap (lipschitzWith_absNormal hn)).continuous⟩
  let vx_fun : slab (E := EuclideanSpace ℝ (Fin n)) a b → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun p ↦
      if 0 ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ then
        spatialFDerivL u p
      else
        (spatialFDerivL u (slabSpaceMap (reflectNormalLIE hn) p)).comp R
  have hvx_cont : Continuous vx_fun :=
    continuous_if_nonneg_normal hn (spatialFDerivL u).continuous
      (((R.precomp ℝ).continuous).comp ((spatialFDerivL u).continuous.comp
        (lipschitzWith_slabSpaceMap (reflectNormalLIE hn).isometry.lipschitzWith).continuous))
      fun p hp ↦ by
        obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
        simp only [space_slabMk] at hp
        rw [slabSpaceMap_slabMk, reflectNormalLIE_eq_self_of_zero hn hp]
        exact (spatialFDeriv_comp_reflect_eq_self hn u hu t hp).symm
  let vx_bcf : slab (E := EuclideanSpace ℝ (Fin n)) a b →ᵇ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup vx_fun hvx_cont ‖spatialFDerivL u‖ fun p ↦ by
      dsimp only [vx_fun]
      split_ifs
      · exact (spatialFDerivL u).norm_coe_le_norm p
      · exact (opNorm_comp_reflectNormal_le hn _).trans ((spatialFDerivL u).norm_coe_le_norm _)
  let vxx_fun : slab (E := EuclideanSpace ℝ (Fin n)) a b →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun p ↦
    if 0 ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ then
      spatialSecondFDerivL u p
    else
      (spatialSecondFDerivL u (slabSpaceMap (reflectNormalLIE hn) p)).bilinearComp R R
  have hvxx_cont : Continuous vxx_fun := by
    let bilR : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.postcomp (EuclideanSpace ℝ (Fin n)) (R.precomp ℝ)).comp
        (R.precomp (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    have hbil_eq : ∀ H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        bilR H = H.bilinearComp R R := fun H ↦ by
      ext v w; rfl
    refine continuous_if_nonneg_normal hn (spatialSecondFDerivL u).continuous ?_ fun p hp ↦ ?_
    · have h2 : Continuous (fun p : slab (E := EuclideanSpace ℝ (Fin n)) a b ↦
          bilR (spatialSecondFDerivL u (slabSpaceMap (reflectNormalLIE hn) p))) :=
        bilR.continuous.comp ((spatialSecondFDerivL u).continuous.comp
          (lipschitzWith_slabSpaceMap (reflectNormalLIE hn).isometry.lipschitzWith).continuous)
      exact h2.congr fun p ↦ hbil_eq _
    · obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
      simp only [space_slabMk] at hp
      rw [slabSpaceMap_slabMk, reflectNormalLIE_eq_self_of_zero hn hp]
      exact (spatialSecondFDeriv_bilinearComp_reflect_eq_self hn u hu t hp).symm
  let vxx_bcf : slab (E := EuclideanSpace ℝ (Fin n)) a b →ᵇ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup vxx_fun hvxx_cont
      ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ fun p ↦ by
        dsimp only [vxx_fun]
        split_ifs
        · rw [← HolderSpace.toBoundedContinuousFunction_apply]
          exact (spatialSecondFDerivL u).toBoundedContinuousFunction.norm_coe_le_norm p
        · refine (opNorm_bilinearComp_reflectNormal_le hn _).trans ?_
          rw [← HolderSpace.toBoundedContinuousFunction_apply]
          exact (spatialSecondFDerivL u).toBoundedContinuousFunction.norm_coe_le_norm _
  let vxx_h : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    HolderSpace.ofBoundedContinuousFunction vxx_bcf
      (holderWith_evenReflectHessian hn u hu).memHolder
  let vt_h : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
    evenReflectHolderL hn (timeDerivL u)
  refine ParabolicC2HolderSpace.mk v_bcf vx_bcf vxx_h vt_h ?_ ?_ ?_
  · intro t x
    have hv_eq : (fun y ↦ v_bcf (slabMk y t)) = fun y ↦ u (slabMk (absNormal hn y) t) := by
      funext y
      change valueL u (slabSpaceMap (absNormal hn) (slabMk y t)) = _
      rw [slabSpaceMap_slabMk]
    have hvx_eq : vx_bcf (slabMk x t) =
        if 0 ≤ x ⟨1, by omega⟩ then spatialFDerivL u (slabMk x t)
        else (spatialFDerivL u (slabMk (reflectNormalLIE hn x) t)).comp R := by
      change vx_fun (slabMk x t) = _
      simp only [vx_fun, space_slabMk, slabSpaceMap_slabMk]
    rw [hv_eq, hvx_eq]
    exact hasFDerivAt_evenReflectValue hn u hu t x
  · intro t x
    have hvx_fun : (fun y ↦ vx_bcf (slabMk y t)) = fun y ↦
        if 0 ≤ y ⟨1, by omega⟩ then spatialFDerivL u (slabMk y t)
        else (spatialFDerivL u (slabMk (reflectNormalLIE hn y) t)).comp R := by
      funext y
      change vx_fun (slabMk y t) = _
      simp only [vx_fun, space_slabMk, slabSpaceMap_slabMk]
    have hvxx_eq : vxx_h (slabMk x t) =
        if 0 ≤ x ⟨1, by omega⟩ then spatialSecondFDerivL u (slabMk x t)
        else (spatialSecondFDerivL u (slabMk (reflectNormalLIE hn x) t)).bilinearComp R R := by
      refine (HolderSpace.ofBoundedContinuousFunction_apply _ _ _).trans ?_
      change vxx_fun (slabMk x t) = _
      simp only [vxx_fun, space_slabMk, slabSpaceMap_slabMk]
    rw [hvx_fun, hvxx_eq]
    exact hasFDerivAt_evenReflectFDeriv hn u hu t x
  · intro x t
    simpa [timeExtension_def, v_bcf, vt_h] using u.hasTimeDerivWithinAt (absNormal hn x) t

/-- Pointwise evaluation of `evenReflectParabolicC2` folds the spatial coordinate via
`absNormal`. -/
@[simp]
theorem evenReflectParabolicC2_apply (hn : 2 ≤ n) {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    evenReflectParabolicC2 hn u hu p = u (slabSpaceMap (absNormal hn) p) := by
  simp [evenReflectParabolicC2]

/-- On the half-slab `{x₁ ≥ 0}`, `evenReflectParabolicC2` agrees with the original function. -/
theorem evenReflectParabolicC2_of_nonneg (hn : 2 ≤ n) {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0)
    (x : EuclideanSpace ℝ (Fin n)) (hx : 0 ≤ x ⟨1, by omega⟩) (t : Icc a b) :
    evenReflectParabolicC2 hn u hu (slabMk x t) = u (slabMk x t) := by
  rw [evenReflectParabolicC2_apply, slabSpaceMap_slabMk, absNormal_eq_self_of_nonneg hn hx]

/-- `evenReflectParabolicC2 u hu` is invariant under spatial pullback by `reflectNormalCLM`. -/
theorem compSpatialL_reflect_evenReflectParabolicC2 (hn : 2 ≤ n) {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0) :
    compSpatialL α ℝ hab (reflectNormalCLM hn) (evenReflectParabolicC2 hn u hu) =
      evenReflectParabolicC2 hn u hu := by
  ext p
  rw [compSpatialL_apply, evenReflectParabolicC2_apply, evenReflectParabolicC2_apply,
    slabSpaceMap_slabSpaceMap]
  congr 1
  rw [← slabMk_space_slabTime p, slabSpaceMap_slabMk, slabSpaceMap_slabMk]
  simp only [Function.comp_apply, reflectNormalCLM_apply, absNormal_reflectNormal]

/-- The `ParabolicC2HolderSpace` norm of `evenReflectParabolicC2 u hu` is at most `2 ‖u‖`. -/
theorem norm_evenReflectParabolicC2_le (hn : 2 ≤ n) {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hu : ∀ (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)), x ⟨1, by omega⟩ = 0 →
      spatialFDerivL u (slabMk x t) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0) :
    ‖evenReflectParabolicC2 hn u hu‖ ≤ 2 * ‖u‖ := by
  let v := evenReflectParabolicC2 hn u hu
  have h0 : ‖valueL v‖ ≤ ‖valueL u‖ := by
    dsimp only [v, evenReflectParabolicC2]
    rw [valueL_mk]
    exact BoundedContinuousFunction.norm_compContinuous_le _ _
  have h1 : ‖spatialFDerivL v‖ ≤ ‖spatialFDerivL u‖ := by
    dsimp only [v, evenReflectParabolicC2]
    rw [spatialFDerivL_mk]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
    change ‖if 0 ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ then
      spatialFDerivL u p else
      (spatialFDerivL u (slabSpaceMap (reflectNormalLIE hn) p)).comp (reflectNormalCLM hn)‖ ≤ _
    split_ifs
    · exact (spatialFDerivL u).norm_coe_le_norm p
    · exact (opNorm_comp_reflectNormal_le hn _).trans ((spatialFDerivL u).norm_coe_le_norm _)
  have hv_xx_eq : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      spatialSecondFDerivL v p =
        if 0 ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ⟨1, by omega⟩ then
          spatialSecondFDerivL u p else
          (spatialSecondFDerivL u (slabSpaceMap (reflectNormalLIE hn) p)).bilinearComp
            (reflectNormalCLM hn) (reflectNormalCLM hn) := fun p ↦ by
    dsimp only [v, evenReflectParabolicC2]
    rw [spatialSecondFDerivL_mk]
    exact HolderSpace.ofBoundedContinuousFunction_apply _ _ p
  have h2 : ‖spatialSecondFDerivL v‖ ≤ 2 * ‖spatialSecondFDerivL u‖ := by
    rw [HolderSpace.norm_def, HolderSpace.norm_def]
    have hsup : ‖(spatialSecondFDerivL v).toBoundedContinuousFunction‖ ≤
        ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ := by
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
      rw [HolderSpace.toBoundedContinuousFunction_apply, hv_xx_eq p]
      split_ifs
      · rw [← HolderSpace.toBoundedContinuousFunction_apply]
        exact (spatialSecondFDerivL u).toBoundedContinuousFunction.norm_coe_le_norm p
      · refine (opNorm_bilinearComp_reflectNormal_le hn _).trans ?_
        rw [← HolderSpace.toBoundedContinuousFunction_apply]
        exact (spatialSecondFDerivL u).toBoundedContinuousFunction.norm_coe_le_norm _
    have hhol :
        (nnHolderNorm α ((spatialSecondFDerivL v).toBoundedContinuousFunction : _ → _) : ℝ) ≤
        2 * nnHolderNorm α ((spatialSecondFDerivL u).toBoundedContinuousFunction : _ → _) := by
      rw [HolderSpace.coe_toBoundedContinuousFunction, HolderSpace.coe_toBoundedContinuousFunction]
      have hh : HolderWith
          (2 * nnHolderNorm α (spatialSecondFDerivL u :
            slab (E := EuclideanSpace ℝ (Fin n)) a b → _)) α
          (spatialSecondFDerivL v : slab (E := EuclideanSpace ℝ (Fin n)) a b → _) := by
        intro p q
        rw [hv_xx_eq p, hv_xx_eq q]
        exact holderWith_evenReflectHessian hn u hu p q
      exact_mod_cast hh.nnholderNorm_le
    linarith [norm_nonneg (spatialSecondFDerivL u).toBoundedContinuousFunction]
  have h3 : ‖timeDerivL v‖ ≤ ‖timeDerivL u‖ := by
    have hle := (evenReflectHolderL (α := α) (Y := ℝ) (a := a) (b := b) hn).le_of_opNorm_le
      (norm_evenReflectHolderL_le_one hn) (timeDerivL u)
    dsimp only [v, evenReflectParabolicC2]
    rw [timeDerivL_mk]
    simpa only [one_mul] using hle
  rw [norm_eq v, norm_eq u]
  linarith [norm_nonneg (valueL u), norm_nonneg (spatialFDerivL u),
    norm_nonneg (spatialSecondFDerivL u), norm_nonneg (timeDerivL u)]

end EvenReflectParabolicC2

end TauCeti.PDE

end
