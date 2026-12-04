/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Diffeomorphism.CubeReflection.BoxSwap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Calculus.UniformDiffeomorph
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Diffeomorphism.Group

/-!
# Cantor Reflection Homeomorphisms on Coordinate Boxes

This module constructs the thick-Cantor reflection homeomorphism on an arbitrary coordinate box
`box a b ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`), obtained as a uniform limit of `C^∞`
volume-preserving diffeomorphisms fixing a neighborhood of the complement by iterating the
box-swapping diffeomorphisms of `CubeReflection.BoxSwap` across dyadic Cantor scales.

## Main declarations

* `EuclideanSpace.lastCoordReflection`: the continuous linear involution negating the last
  coordinate `lastIdx n hn` (`det = -1`).
* `EuclideanSpace.reflectBoxLast`: the affine box reflection fixing all coordinates except
  `lastIdx n hn`, which is reflected across the midpoint `(a idx + b idx) / 2`.
* `EuclideanSpace.exists_cantor_reflection_on_box`: for `2 ≤ n`, a box `box a b`, and
  `ε ∈ (0, 1)`, constructs a compact subset `C ⊆ interior (box a b)` with
  `volume (box a b \ C) < ENNReal.ofReal ε * volume (box a b)`, a homeomorphism `Φ` fixing
  `(interior (box a b))ᶜ` that agrees with `reflectBoxLast` on `C` and is `C^∞` with
  `det DΦ ≡ 1` on `interior (box a b) \ C`, and a uniformly convergent sequence of `C^∞`
  volume-preserving diffeomorphisms `Φ_k` fixing compact subsets of `interior (box a b)`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace EuclideanSpace

/-! ### 1. Last-Coordinate Reflection and Box Reflection -/

section Reflection

/-- Continuous linear reflection on `EuclideanSpace ℝ (Fin n)` negating the last coordinate
`lastIdx n hn` and fixing all remaining coordinates. -/
def lastCoordReflection (n : ℕ) (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ if i = lastIdx n hn then -x i else x i
      invFun := fun x ↦ WithLp.toLp 2 fun i ↦ if i = lastIdx n hn then -x i else x i
      map_add' := fun x y ↦ by ext i; dsimp; split_ifs <;> ring
      map_smul' := fun c x ↦ by ext i; dsimp; split_ifs <;> ring
      left_inv := fun x ↦ by ext i; dsimp; split_ifs <;> simp
      right_inv := fun x ↦ by ext i; dsimp; split_ifs <;> simp }

theorem lastCoordReflection_def (n : ℕ) (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    lastCoordReflection n hn x =
      WithLp.toLp 2 fun i ↦ if i = lastIdx n hn then -x i else x i :=
  rfl

@[simp, grind =]
theorem lastCoordReflection_apply (n : ℕ) (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    lastCoordReflection n hn x i = if i = lastIdx n hn then -x i else x i :=
  rfl

@[simp]
theorem lastCoordReflection_symm (n : ℕ) (hn : 1 ≤ n) :
    (lastCoordReflection n hn).symm = lastCoordReflection n hn :=
  rfl

@[simp]
theorem lastCoordReflection_apply_lastCoordReflection (n : ℕ) (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    lastCoordReflection n hn (lastCoordReflection n hn x) = x :=
  (lastCoordReflection n hn).left_inv x

theorem det_lastCoordReflection (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.det
      (lastCoordReflection n hn :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = -1 := by
  let idx := lastIdx n hn
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix e]
  have hmat :
      LinearMap.toMatrix e e
          (lastCoordReflection n hn :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        Matrix.diagonal (fun i : Fin n ↦ if i = idx then (-1 : ℝ) else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hej : e j = EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    have hcoeff : ∀ (v : EuclideanSpace ℝ (Fin n)) (k : Fin n), e.repr v k = v k :=
      fun v k ↦ by simp [e, EuclideanSpace.basisFun_repr]
    rw [hcoeff, hej]
    change lastCoordReflection n hn (EuclideanSpace.single j 1) i = _
    rw [lastCoordReflection_apply]
    simp only [PiLp.single_apply]
    split_ifs <;> simp_all
  rw [hmat, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

theorem norm_lastCoordReflection (n : ℕ) (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖lastCoordReflection n hn x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lastCoordReflection_apply]
  split_ifs <;> simp

/-- Affine reflection on `EuclideanSpace ℝ (Fin n)` preserving `box a b` by reflecting the last
coordinate `lastIdx n hn` across `(a idx + b idx) / 2`. -/
def reflectBoxLast {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i = lastIdx n hn then a i + b i - x i else x i

theorem reflectBoxLast_def {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectBoxLast hn a b x =
      WithLp.toLp 2 fun i ↦ if i = lastIdx n hn then a i + b i - x i else x i :=
  rfl

@[simp, grind =]
theorem reflectBoxLast_apply {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reflectBoxLast hn a b x i = if i = lastIdx n hn then a i + b i - x i else x i :=
  rfl

@[simp]
theorem reflectBoxLast_involutive {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ) :
    Involutive (reflectBoxLast hn a b) := fun x ↦ by
  ext i; rw [reflectBoxLast_apply, reflectBoxLast_apply]; split_ifs <;> ring

theorem reflectBoxLast_eq_add_lastCoordReflection {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectBoxLast hn a b x =
      WithLp.toLp 2 (fun i ↦ if i = lastIdx n hn then a i + b i else 0) +
        lastCoordReflection n hn x := by
  ext i
  rw [reflectBoxLast_apply, PiLp.add_apply, lastCoordReflection_apply]
  change (if i = lastIdx n hn then a i + b i - x i else x i) =
    (if i = lastIdx n hn then a i + b i else 0) + if i = lastIdx n hn then -x i else x i
  split_ifs <;> ring

theorem hasFDerivAt_reflectBoxLast {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (reflectBoxLast hn a b)
      (lastCoordReflection n hn : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
  have heq : reflectBoxLast hn a b = fun y ↦
      WithLp.toLp 2 (fun i ↦ if i = lastIdx n hn then a i + b i else 0) +
        lastCoordReflection n hn y :=
    funext (reflectBoxLast_eq_add_lastCoordReflection hn a b)
  rw [heq]
  exact (lastCoordReflection n hn :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.const_add _

@[simp]
theorem fderiv_reflectBoxLast {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (reflectBoxLast hn a b) x =
      (lastCoordReflection n hn : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (hasFDerivAt_reflectBoxLast hn a b x).fderiv

theorem reflectBoxLast_mem_box_iff {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectBoxLast hn a b x ∈ box a b ↔ x ∈ box a b := by
  simp only [mem_box, reflectBoxLast_apply, mem_Icc]
  refine forall_congr' fun i ↦ ?_
  split_ifs <;> constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

end Reflection

/-! ### 2. Dyadic Cantor Intervals and Product Cantor Sets -/

section CantorGeometry

private def cantorBounds (a₀ b₀ : ℝ) (δ : ℕ → ℝ) : (k : ℕ) → (Fin k → Bool) → ℝ × ℝ
  | 0, _ => (a₀ + δ 0 * (b₀ - a₀), b₀ - δ 0 * (b₀ - a₀))
  | k + 1, w =>
    let p := cantorBounds a₀ b₀ δ k (fun j ↦ w j.castSucc)
    let len := p.2 - p.1
    let mid := (p.1 + p.2) / 2
    if w (Fin.last k) = false then
      (p.1 + δ (k + 1) * len, mid - δ (k + 1) * len)
    else
      (mid + δ (k + 1) * len, p.2 - δ (k + 1) * len)

private lemma cantorBounds_lt {a₀ b₀ : ℝ} (hab : a₀ < b₀) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 < δ k ∧ δ k < 1 / 4) :
    ∀ (k : ℕ) (w : Fin k → Bool), (cantorBounds a₀ b₀ δ k w).1 < (cantorBounds a₀ b₀ δ k w).2
  | 0, _ => by
    dsimp [cantorBounds]; have h0 := (hδ 0).2; nlinarith [sub_pos.mpr hab]
  | k + 1, w => by
    dsimp [cantorBounds]
    have hih := cantorBounds_lt hab hδ k (fun j ↦ w j.castSucc)
    have hδk := (hδ (k + 1)).2
    split_ifs <;> nlinarith

private lemma cantorBounds_sub_parent {a₀ b₀ : ℝ} (hab : a₀ < b₀) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 < δ k ∧ δ k < 1 / 4) (k : ℕ) (w : Fin (k + 1) → Bool) :
    Icc (cantorBounds a₀ b₀ δ (k + 1) w).1 (cantorBounds a₀ b₀ δ (k + 1) w).2 ⊆
      Ioo (cantorBounds a₀ b₀ δ k (fun j ↦ w j.castSucc)).1
        (cantorBounds a₀ b₀ δ k (fun j ↦ w j.castSucc)).2 := by
  intro x hx; dsimp [cantorBounds] at hx
  have hih := cantorBounds_lt hab hδ k (fun j ↦ w j.castSucc)
  have hδp := (hδ (k + 1)).1; have hδq := (hδ (k + 1)).2
  split_ifs at hx <;> exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

private lemma cantorBounds_sub_Ioo {a₀ b₀ : ℝ} (hab : a₀ < b₀) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 < δ k ∧ δ k < 1 / 4) :
    ∀ (k : ℕ) (w : Fin k → Bool),
      Icc (cantorBounds a₀ b₀ δ k w).1 (cantorBounds a₀ b₀ δ k w).2 ⊆ Ioo a₀ b₀
  | 0, _ => fun _ hx ↦ by
    dsimp [cantorBounds] at hx; have hδ0 := (hδ 0).1
    exact ⟨by nlinarith [hx.1, sub_pos.mpr hab], by nlinarith [hx.2, sub_pos.mpr hab]⟩
  | k + 1, w => (cantorBounds_sub_parent hab hδ k w).trans
      (Ioo_subset_Icc_self.trans (cantorBounds_sub_Ioo hab hδ k (fun j ↦ w j.castSucc)))

private lemma cantorBounds_disjoint {a₀ b₀ : ℝ} (hab : a₀ < b₀) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 < δ k ∧ δ k < 1 / 4) :
    ∀ (k : ℕ) {w₁ w₂ : Fin k → Bool}, w₁ ≠ w₂ →
      Disjoint (Icc (cantorBounds a₀ b₀ δ k w₁).1 (cantorBounds a₀ b₀ δ k w₁).2)
        (Icc (cantorBounds a₀ b₀ δ k w₂).1 (cantorBounds a₀ b₀ δ k w₂).2)
  | 0, w₁, w₂, hne => (hne (funext fun j ↦ Fin.elim0 j)).elim
  | k + 1, w₁, w₂, hne => by
    let p₁ : Fin k → Bool := fun j ↦ w₁ j.castSucc
    let p₂ : Fin k → Bool := fun j ↦ w₂ j.castSucc
    by_cases hp : p₁ = p₂
    · have hlast : w₁ (Fin.last k) ≠ w₂ (Fin.last k) := fun h ↦ by
        apply hne; ext j
        induction j using Fin.lastCases with
        | last => exact h
        | cast j => exact congrFun hp j
      have hlen : 0 < (cantorBounds a₀ b₀ δ k p₁).2 - (cantorBounds a₀ b₀ δ k p₁).1 :=
        sub_pos.mpr (cantorBounds_lt hab hδ k p₁)
      have hδp := (hδ (k + 1)).1
      rw [disjoint_left]; intro x hx₁ hx₂
      dsimp [cantorBounds] at hx₁ hx₂
      change _ at hx₁ hx₂
      rw [show (fun j : Fin k ↦ w₁ j.castSucc) = p₁ from rfl] at hx₁
      rw [show (fun j : Fin k ↦ w₂ j.castSucc) = p₂ from rfl, ← hp] at hx₂
      cases hb₁ : w₁ (Fin.last k) <;> cases hb₂ : w₂ (Fin.last k)
      · exact hlast (hb₁.trans hb₂.symm)
      · simp only [hb₁, ↓reduceIte] at hx₁
        simp only [hb₂, Bool.true_eq_false, ↓reduceIte] at hx₂
        nlinarith [hx₁.2, hx₂.1]
      · simp only [hb₁, Bool.true_eq_false, ↓reduceIte] at hx₁
        simp only [hb₂, ↓reduceIte] at hx₂
        nlinarith [hx₁.1, hx₂.2]
      · exact hlast (hb₁.trans hb₂.symm)
    · exact (cantorBounds_disjoint hab hδ k hp).mono
        ((cantorBounds_sub_parent hab hδ k w₁).trans Ioo_subset_Icc_self)
        ((cantorBounds_sub_parent hab hδ k w₂).trans Ioo_subset_Icc_self)

private lemma cantorBounds_length {a₀ b₀ : ℝ} (δ : ℕ → ℝ) :
    ∀ (k : ℕ) (w : Fin k → Bool),
      (cantorBounds a₀ b₀ δ k w).2 - (cantorBounds a₀ b₀ δ k w).1 =
        (b₀ - a₀) * (1 - 2 * δ 0) * ∏ j : Fin k, (1 / 2 - 2 * δ (j + 1))
  | 0, _ => by dsimp [cantorBounds]; simp; ring
  | k + 1, w => by
    dsimp [cantorBounds]
    have hih := cantorBounds_length (a₀ := a₀) (b₀ := b₀) δ k (fun j ↦ w j.castSucc)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    split_ifs <;>
    · simp only
      calc _ = (1 / 2 - 2 * δ (k + 1)) *
            ((cantorBounds a₀ b₀ δ k fun j ↦ w j.castSucc).2 -
              (cantorBounds a₀ b₀ δ k fun j ↦ w j.castSucc).1) := by ring
        _ = _ := by rw [hih]; ring

private lemma prod_le_pow_half :
    ∀ (m : ℕ) (f : Fin m → ℝ), (∀ j, 0 ≤ f j ∧ f j ≤ 1 / 2) → ∏ j, f j ≤ (1 / 2 : ℝ) ^ m
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    rw [Fin.prod_univ_castSucc, pow_succ]
    exact mul_le_mul (prod_le_pow_half m _ fun j ↦ hf _) (hf _).2 (hf _).1 (by positivity)

private lemma cantorBounds_length_le {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1 / 4) :
    ∀ (k : ℕ) (w : Fin k → Bool),
      (cantorBounds a₀ b₀ δ k w).2 - (cantorBounds a₀ b₀ δ k w).1 ≤
        (1 / 2 : ℝ) ^ k * (b₀ - a₀) := by
  intro k w
  rw [cantorBounds_length]
  have h0 : 1 - 2 * δ 0 ≤ 1 := by linarith [(hδ 0).1]
  have hprod : ∏ j : Fin k, (1 / 2 - 2 * δ (j + 1)) ≤ (1 / 2 : ℝ) ^ k :=
    prod_le_pow_half k _ fun j ↦
      ⟨by linarith [(hδ (j + 1)).2], by linarith [(hδ (j + 1)).1]⟩
  have h1 : (b₀ - a₀) * (1 - 2 * δ 0) ≤ b₀ - a₀ :=
    mul_le_of_le_one_right (sub_nonneg.mpr hab) h0
  have hprod_nn : 0 ≤ ∏ j : Fin k, (1 / 2 - 2 * δ (j + 1)) :=
    Finset.prod_nonneg fun j _ ↦ by linarith [(hδ (j + 1)).2]
  calc (b₀ - a₀) * (1 - 2 * δ 0) * ∏ j : Fin k, (1 / 2 - 2 * δ (j + 1))
      ≤ (b₀ - a₀) * (1 / 2 : ℝ) ^ k := mul_le_mul h1 hprod hprod_nn (sub_nonneg.mpr hab)
    _ = (1 / 2 : ℝ) ^ k * (b₀ - a₀) := mul_comm _ _

private lemma cantorBounds_symm (a₀ b₀ : ℝ) (δ : ℕ → ℝ) :
    ∀ (k : ℕ) (w : Fin k → Bool),
      cantorBounds a₀ b₀ δ k (fun j ↦ !w j) =
        (a₀ + b₀ - (cantorBounds a₀ b₀ δ k w).2, a₀ + b₀ - (cantorBounds a₀ b₀ δ k w).1)
  | 0, _ => by dsimp [cantorBounds]; ext <;> simp; ring
  | k + 1, w => by
    dsimp [cantorBounds]
    have hih := cantorBounds_symm a₀ b₀ δ k (fun j ↦ w j.castSucc)
    change cantorBounds a₀ b₀ δ k (fun j ↦ !w j.castSucc) = _ at hih
    rw [hih]
    by_cases hb : w (Fin.last k) = false
    · simp only [hb, Bool.not_false, Bool.true_eq_false, ↓reduceIte, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩
    · have hbt : w (Fin.last k) = true := Bool.eq_true_of_not_eq_false hb
      simp only [hbt, Bool.true_eq_false, Bool.not_true, ↓reduceIte, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩

private def cantorBox {n : ℕ} (a b : Fin n → ℝ) (δ : ℕ → ℝ) (k : ℕ)
    (W : Fin n → (Fin k → Bool)) : Set (EuclideanSpace ℝ (Fin n)) :=
  box (fun i ↦ (cantorBounds (a i) (b i) δ k (W i)).1)
    (fun i ↦ (cantorBounds (a i) (b i) δ k (W i)).2)

private def flipLastWord {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (W : Fin n → (Fin k → Bool)) :
    Fin n → (Fin k → Bool) :=
  fun i j ↦ if i = lastIdx n hn then !W i j else W i j

private lemma flipLastWord_involutive {n : ℕ} (hn : 1 ≤ n) {k : ℕ} :
    Involutive (flipLastWord (k := k) hn) := fun W ↦ by
  ext i j; dsimp [flipLastWord]; split_ifs <;> simp

private lemma cantorBox_flipLastWord_eq {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ) (δ : ℕ → ℝ)
    (k : ℕ) (W : Fin n → (Fin k → Bool)) :
    cantorBox a b δ k (flipLastWord hn W) = reflectBoxLast hn a b '' cantorBox a b δ k W := by
  have heq : ∀ i : Fin n,
      cantorBounds (a i) (b i) δ k (flipLastWord hn W i) =
        if i = lastIdx n hn then
          (a i + b i - (cantorBounds (a i) (b i) δ k (W i)).2,
           a i + b i - (cantorBounds (a i) (b i) δ k (W i)).1)
        else cantorBounds (a i) (b i) δ k (W i) := fun i ↦ by
    by_cases hi : i = lastIdx n hn
    · subst hi
      rw [show flipLastWord hn W (lastIdx n hn) = fun j ↦ !W (lastIdx n hn) j from
        funext fun j ↦ by simp [flipLastWord], cantorBounds_symm]
      simp
    · rw [show flipLastWord hn W i = W i from
        funext fun j ↦ by dsimp [flipLastWord]; split_ifs; rfl]
      simp only [hi, ↓reduceIte]
  ext x; constructor
  · intro hx
    refine ⟨reflectBoxLast hn a b x, fun i ↦ ?_, reflectBoxLast_involutive hn a b x⟩
    have hxi := hx i
    dsimp only [cantorBox, mem_box] at hxi ⊢
    rw [heq i] at hxi
    rw [reflectBoxLast_apply]
    by_cases hi : i = lastIdx n hn
    · simp only [hi, ↓reduceIte, mem_Icc] at hxi ⊢
      exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
    · simp only [hi, ↓reduceIte] at hxi ⊢; exact hxi
  · rintro ⟨y, hy, rfl⟩ i
    have hyi := hy i
    dsimp only [cantorBox, mem_box] at hyi ⊢
    rw [heq i, reflectBoxLast_apply]
    by_cases hi : i = lastIdx n hn
    · simp only [hi, ↓reduceIte, mem_Icc] at hyi ⊢
      exact ⟨by linarith [hyi.2], by linarith [hyi.1]⟩
    · simp only [hi, ↓reduceIte] at hyi ⊢; exact hyi

private lemma cantorBox_disjoint {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k ∧ δ k < 1 / 4) (k : ℕ)
    {W₁ W₂ : Fin n → (Fin k → Bool)} (hW : W₁ ≠ W₂) :
    Disjoint (cantorBox a b δ k W₁) (cantorBox a b δ k W₂) := by
  have hex : ∃ i : Fin n, W₁ i ≠ W₂ i := by
    by_contra h; push Not at h; exact hW (funext h)
  obtain ⟨i, hi⟩ := hex
  rw [disjoint_left]; intro x hx₁ hx₂
  exact (cantorBounds_disjoint (hab i) hδ k hi).notMem_of_mem_left (hx₁ i) (hx₂ i)

private lemma cantorBox_sub_interior {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k ∧ δ k < 1 / 4) (k : ℕ) (W : Fin n → (Fin k → Bool)) :
    cantorBox a b δ k W ⊆ interior (box a b) := fun _ hx ↦
  mem_interior_box.mpr fun i ↦ cantorBounds_sub_Ioo (hab i) hδ k (W i) (hx i)

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have ha := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := mul_le_mul_of_nonneg_left ih' (by linarith [ha.2] : 0 ≤ 1 - f a)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1
    nlinarith [mul_nonneg ha.1 hsum_nn]

private lemma one_sub_mul_le_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * t ≤ (1 - t) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_pow ht0 ht1 n
    calc 1 - ((n + 1 : ℕ) : ℝ) * t = 1 - ((n : ℝ) + 1) * t := by push_cast; rfl
      _ ≤ (1 - t) * (1 - (n : ℝ) * t) := by
          nlinarith [sq_nonneg t, mul_nonneg ht0 (Nat.cast_nonneg n)]
      _ ≤ (1 - t) * (1 - t) ^ n := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - t) ^ (n + 1) := (pow_succ' (1 - t) n).symm

end CantorGeometry

/-! ### 3. Disjoint Compactly Supported Diffeomorphism Composition -/

section DisjointComposition

private def composeDiffs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {m : ℕ}, (Fin m → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) → (E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
  | 0, _ => 1
  | _ + 1, Ψ => Ψ 0 * composeDiffs (fun j ↦ Ψ j.succ)

private lemma composeDiffs_eq_self_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {m : ℕ} (K : Fin m → Set E) (Ψ : Fin m → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E),
      (∀ i x, x ∉ K i → Ψ i x = x) →
      ∀ x, (∀ i, x ∉ K i) → composeDiffs Ψ x = x
  | 0, _, _, _, _, _ => rfl
  | _ + 1, K, Ψ, h_out, x, hx => by
    simp only [composeDiffs, Diffeomorph.coe_mul, comp_apply]
    rw [composeDiffs_eq_self_of_notMem (fun j ↦ K j.succ) (fun j ↦ Ψ j.succ)
      (fun j ↦ h_out j.succ) x (fun j ↦ hx j.succ)]
    exact h_out 0 x (hx 0)

private lemma composeDiffs_eq_apply_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {m : ℕ} (U K : Fin m → Set E) (Ψ : Fin m → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E),
      (∀ i, K i ⊆ U i) → Pairwise (Disjoint on U) →
      (∀ i x, x ∉ K i → Ψ i x = x) → (∀ i x, x ∈ U i → Ψ i x ∈ U i) →
      ∀ i x, x ∈ U i → composeDiffs Ψ x = Ψ i x
  | 0, _, _, _, _, _, _, _, i, _, _ => Fin.elim0 i
  | _ + 1, U, K, Ψ, hKU, hdisj, h_out, h_img, i, x, hx => by
    simp only [composeDiffs, Diffeomorph.coe_mul, comp_apply]
    induction i using Fin.cases with
    | zero =>
      have hrest : composeDiffs (fun j ↦ Ψ j.succ) x = x :=
        composeDiffs_eq_self_of_notMem (fun j ↦ K j.succ) (fun j ↦ Ψ j.succ)
          (fun j ↦ h_out j.succ) x fun j hj ↦
          (hdisj (Fin.succ_ne_zero j)).notMem_of_mem_left (hKU j.succ hj) hx
      rw [hrest]
    | succ i =>
      have ih := composeDiffs_eq_apply_of_mem (fun j ↦ U j.succ) (fun j ↦ K j.succ)
        (fun j ↦ Ψ j.succ) (fun j ↦ hKU j.succ)
        (fun j₁ j₂ hj ↦ hdisj (fun h ↦ hj (Fin.succ_inj.mp h)))
        (fun j ↦ h_out j.succ) (fun j ↦ h_img j.succ) i x hx
      rw [ih]
      have hyU : Ψ i.succ x ∈ U i.succ := h_img i.succ x hx
      exact h_out 0 _ fun hK ↦ (hdisj (Fin.succ_ne_zero i)).notMem_of_mem_left hyU (hKU 0 hK)

private lemma composeDiffs_mem_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (U K : Fin m → Set E) (Ψ : Fin m → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hKU : ∀ i, K i ⊆ U i) (hdisj : Pairwise (Disjoint on U))
    (h_out : ∀ i x, x ∉ K i → Ψ i x = x) (h_img : ∀ i x, x ∈ U i → Ψ i x ∈ U i)
    (i : Fin m) (x : E) (hx : x ∈ U i) : composeDiffs Ψ x ∈ U i := by
  rw [composeDiffs_eq_apply_of_mem U K Ψ hKU hdisj h_out h_img i x hx]
  exact h_img i x hx

private lemma composeDiffs_det_eq_one {n : ℕ} :
    ∀ {m : ℕ} (Ψ : Fin m →
        EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n)),
      (∀ i x, LinearMap.det (fderiv ℝ (Ψ i) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1) →
      ∀ x, LinearMap.det (fderiv ℝ (composeDiffs Ψ) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1
  | 0, _, _, x => by
    change LinearMap.det
      (ContinuousLinearMap.toLinearMap (fderiv ℝ (id : EuclideanSpace ℝ (Fin n) → _) x)) = 1
    simp
  | _ + 1, Ψ, hdet, x => by
    let tail := composeDiffs (fun j ↦ Ψ j.succ)
    have ih := composeDiffs_det_eq_one (fun j ↦ Ψ j.succ) (fun j ↦ hdet j.succ) x
    change LinearMap.det (ContinuousLinearMap.toLinearMap (fderiv ℝ (Ψ 0 ∘ tail) x)) = 1
    have h0_cd : ContDiff ℝ ∞ (Ψ 0) := contMDiff_iff_contDiff.mp (Ψ 0).contMDiff
    have ht_cd : ContDiff ℝ ∞ tail := contMDiff_iff_contDiff.mp tail.contMDiff
    have hfc := fderiv_comp x ((h0_cd.differentiable (by simp)) (tail x))
      ((ht_cd.differentiable (by simp)) x)
    rw [hfc, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hdet 0 (tail x), ih,
      mul_one]

end DisjointComposition

/-! ### 4. Cantor Reflection Homeomorphism Theorem -/

private structure CantorStage {n : ℕ} (hn : 2 ≤ n) (a b : Fin n → ℝ) (δ : ℕ → ℝ) (k : ℕ) where
  K : Set (EuclideanSpace ℝ (Fin n))
  K_sub : K ⊆ interior (box a b)
  K_cpt : IsCompact K
  map : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n)
  eq_id_out : ∀ x ∉ K, map x = x
  det_eq_one : ∀ x, LinearMap.det (fderiv ℝ map x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1
  box_img : ∀ W : Fin n → (Fin k → Bool),
    map '' cantorBox a b δ k W = cantorBox a b δ k (flipLastWord (by omega) W)
  box_transl : ∀ W : Fin n → (Fin k → Bool),
    ∃ t : EuclideanSpace ℝ (Fin n), ∀ x ∈ cantorBox a b δ k W, map x = x + t

private lemma translation_eq_of_image_box {n : ℕ} (a b a' b' : Fin n → ℝ)
    (hab : ∀ i, a i ≤ b i) (hab' : ∀ i, a' i ≤ b' i) (t : EuclideanSpace ℝ (Fin n))
    (him : (fun x : EuclideanSpace ℝ (Fin n) ↦ x + t) '' box a b = box a' b') :
    ∀ i : Fin n, t i = a' i - a i := by
  intro i
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  have hx₀ : x₀ ∈ box a b := fun j ↦ ⟨le_rfl, hab j⟩
  have h1 : x₀ + t ∈ box a' b' := him ▸ ⟨x₀, hx₀, rfl⟩
  have hle₁ : a' i ≤ a i + t i := by
    have := (h1 i).1; rwa [PiLp.add_apply] at this
  let y₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a'
  have hy₀ : y₀ ∈ box a' b' := fun j ↦ ⟨le_rfl, hab' j⟩
  obtain ⟨x, hx, hxt⟩ := him ▸ hy₀
  have hle₂ : a i + t i ≤ a' i := by
    have hxi := (hx i).1
    have hti := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hxt
    rw [PiLp.add_apply] at hti
    change a i + t i ≤ a' i
    linarith
  linarith

private lemma buildCantorStage_succ {n : ℕ} (hn : 2 ≤ n) (a b : Fin n → ℝ) (hab : ∀ i, a i < b i)
    (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m ∧ δ m < 1 / 4) (k : ℕ)
    (s : CantorStage hn a b δ k) :
    ∃ s' : CantorStage hn a b δ (k + 1),
      (∀ x ∉ ⋃ W : Fin n → (Fin k → Bool), cantorBox a b δ k W, s'.map x = s.map x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), s'.map x = s.map x ∨
        ∃ W : Fin n → (Fin k → Bool),
          s.map x ∈ cantorBox a b δ k (flipLastWord (by omega) W) ∧
          s'.map x ∈ cantorBox a b δ k (flipLastWord (by omega) W)) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), s'.map.symm y = s.map.symm y ∨
        ∃ W : Fin n → (Fin k → Bool),
          s.map.symm y ∈ cantorBox a b δ k W ∧
          s'.map.symm y ∈ cantorBox a b δ k W) := by
  classical
  let hn1 : 1 ≤ n := by omega
  let E := EuclideanSpace ℝ (Fin n)
  let idx := lastIdx n hn1
  let eLast : E := EuclideanSpace.single idx 1
  let HalfIdx := (Fin n → (Fin k → Bool)) × ({i : Fin n // i ≠ idx} → Bool)
  let eIdx : HalfIdx ≃ Fin (Fintype.card HalfIdx) := Fintype.equivFin HalfIdx
  let aHalf : HalfIdx → Fin n → ℝ := fun p i ↦
    if hi : i = idx then (cantorBounds (a i) (b i) δ k (flipLastWord hn1 p.1 i)).1
    else
      let q := cantorBounds (a i) (b i) δ k (p.1 i)
      if p.2 ⟨i, hi⟩ = false then q.1 else (q.1 + q.2) / 2
  let bHalf : HalfIdx → Fin n → ℝ := fun p i ↦
    if hi : i = idx then (cantorBounds (a i) (b i) δ k (flipLastWord hn1 p.1 i)).2
    else
      let q := cantorBounds (a i) (b i) δ k (p.1 i)
      if p.2 ⟨i, hi⟩ = false then (q.1 + q.2) / 2 else q.2
  have haHalf_lt : ∀ p i, aHalf p i < bHalf p i := fun p i ↦ by
    dsimp [aHalf, bHalf]
    split_ifs with hi hbit
    · exact cantorBounds_lt (hab i) hδ k _
    · have hlt := cantorBounds_lt (hab i) hδ k (p.1 i); linarith
    · have hlt := cantorBounds_lt (hab i) hδ k (p.1 i); linarith
  have hB_sub_Q : ∀ p : HalfIdx,
      box (aHalf p) (bHalf p) ⊆ cantorBox a b δ k (flipLastWord hn1 p.1) := by
    intro p x hx i
    have hxi := hx i
    dsimp [aHalf, bHalf] at hxi
    dsimp only [cantorBox, mem_box]
    split_ifs at hxi with hi hbit
    · exact hxi
    · rw [show flipLastWord hn1 p.1 i = p.1 i from
        funext fun j ↦ by dsimp [flipLastWord]; split_ifs with h <;> [exact absurd h hi; rfl]]
      have hlt := cantorBounds_lt (hab i) hδ k (p.1 i); exact ⟨hxi.1, by linarith [hxi.2]⟩
    · rw [show flipLastWord hn1 p.1 i = p.1 i from
        funext fun j ↦ by dsimp [flipLastWord]; split_ifs with h <;> [exact absurd h hi; rfl]]
      have hlt := cantorBounds_lt (hab i) hδ k (p.1 i); exact ⟨by linarith [hxi.1], hxi.2⟩
  have hU_disj : Pairwise (Disjoint on fun j : Fin (Fintype.card HalfIdx) ↦
      interior (box (aHalf (eIdx.symm j)) (bHalf (eIdx.symm j)))) := by
    intro j₁ j₂ hj
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    let p₁ := eIdx.symm j₁; let p₂ := eIdx.symm j₂
    have hp : p₁ ≠ p₂ := fun h ↦ hj (eIdx.symm.injective h)
    by_cases hW : p₁.1 = p₂.1
    · have hσ : p₁.2 ≠ p₂.2 := fun h ↦ hp (Prod.ext hW h)
      obtain ⟨⟨i, hi⟩, hne⟩ : ∃ r : {i : Fin n // i ≠ idx}, p₁.2 r ≠ p₂.2 r := by
        by_contra h; push Not at h; exact hσ (funext h)
      have hx₁i := mem_interior_box.mp hx₁ i; have hx₂i := mem_interior_box.mp hx₂ i
      dsimp [aHalf, bHalf] at hx₁i hx₂i
      simp only [hi, ↓reduceDIte] at hx₁i hx₂i
      rw [show (eIdx.symm j₂).1 = (eIdx.symm j₁).1 from hW.symm] at hx₂i
      cases h1 : p₁.2 ⟨i, hi⟩ <;> cases h2 : p₂.2 ⟨i, hi⟩
      · exact hne (h1.trans h2.symm)
      · simp only [p₁, p₂, h1, h2, ↓reduceIte, Bool.true_eq_false] at hx₁i hx₂i
        linarith [hx₁i.2, hx₂i.1]
      · simp only [p₁, p₂, h1, h2, Bool.true_eq_false, ↓reduceIte] at hx₁i hx₂i
        linarith [hx₁i.1, hx₂i.2]
      · exact hne (h1.trans h2.symm)
    · have hflip_ne : flipLastWord hn1 p₁.1 ≠ flipLastWord hn1 p₂.1 :=
        fun h ↦ hW ((flipLastWord_involutive hn1).injective h)
      exact (cantorBox_disjoint hab hδ k hflip_ne).notMem_of_mem_left
        (hB_sub_Q p₁ (interior_subset hx₁)) (hB_sub_Q p₂ (interior_subset hx₂))
  let swapData (j : Fin (Fintype.card HalfIdx)) :=
    exists_measurePreserving_diffeomorph_swap_box_halves hn
      (aHalf (eIdx.symm j)) (bHalf (eIdx.symm j)) (haHalf_lt (eIdx.symm j))
      (hδ (k + 1)).1 (hδ (k + 1)).2
  let K_j : Fin (Fintype.card HalfIdx) → Set E := fun j ↦ (swapData j).choose
  have hK_sub : ∀ j, K_j j ⊆ interior (box (aHalf (eIdx.symm j)) (bHalf (eIdx.symm j))) :=
    fun j ↦ (swapData j).choose_spec.1
  have hK_cpt : ∀ j, IsCompact (K_j j) := fun j ↦ (swapData j).choose_spec.2.1
  let ψ_j : Fin (Fintype.card HalfIdx) → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    fun j ↦ (swapData j).choose_spec.2.2.choose
  have hψ_out : ∀ j x, x ∉ K_j j → ψ_j j x = x :=
    fun j ↦ (swapData j).choose_spec.2.2.choose_spec.1
  have hψ_img_box : ∀ j, ψ_j j '' box (aHalf (eIdx.symm j)) (bHalf (eIdx.symm j)) =
      box (aHalf (eIdx.symm j)) (bHalf (eIdx.symm j)) :=
    fun j ↦ (swapData j).choose_spec.2.2.choose_spec.2.1
  have hψ_det : ∀ j x, LinearMap.det (fderiv ℝ (ψ_j j) x : E →ₗ[ℝ] E) = 1 :=
    fun j ↦ (swapData j).choose_spec.2.2.choose_spec.2.2.1
  have hψ_B₁ : ∀ j, ∀ x ∈ {x : E |
      (∀ i : Fin n, i ≠ idx → x i ∈ Icc (aHalf (eIdx.symm j) i +
          δ (k + 1) * (bHalf (eIdx.symm j) i - aHalf (eIdx.symm j) i))
        (bHalf (eIdx.symm j) i -
          δ (k + 1) * (bHalf (eIdx.symm j) i - aHalf (eIdx.symm j) i))) ∧
      x idx ∈ Icc (aHalf (eIdx.symm j) idx +
          δ (k + 1) * (bHalf (eIdx.symm j) idx - aHalf (eIdx.symm j) idx))
        ((aHalf (eIdx.symm j) idx + bHalf (eIdx.symm j) idx) / 2 -
          δ (k + 1) * (bHalf (eIdx.symm j) idx - aHalf (eIdx.symm j) idx))},
      ψ_j j x = x + ((bHalf (eIdx.symm j) idx - aHalf (eIdx.symm j) idx) / 2) • eLast :=
    fun j ↦ (swapData j).choose_spec.2.2.choose_spec.2.2.2.2.1
  have hψ_B₂ : ∀ j, ∀ x ∈ {x : E |
      (∀ i : Fin n, i ≠ idx → x i ∈ Icc (aHalf (eIdx.symm j) i +
          δ (k + 1) * (bHalf (eIdx.symm j) i - aHalf (eIdx.symm j) i))
        (bHalf (eIdx.symm j) i -
          δ (k + 1) * (bHalf (eIdx.symm j) i - aHalf (eIdx.symm j) i))) ∧
      x idx ∈ Icc ((aHalf (eIdx.symm j) idx + bHalf (eIdx.symm j) idx) / 2 +
          δ (k + 1) * (bHalf (eIdx.symm j) idx - aHalf (eIdx.symm j) idx))
        (bHalf (eIdx.symm j) idx -
          δ (k + 1) * (bHalf (eIdx.symm j) idx - aHalf (eIdx.symm j) idx))},
      ψ_j j x = x - ((bHalf (eIdx.symm j) idx - aHalf (eIdx.symm j) idx) / 2) • eLast :=
    fun j ↦ (swapData j).choose_spec.2.2.choose_spec.2.2.2.2.2
  let U_j : Fin (Fintype.card HalfIdx) → Set E :=
    fun j ↦ interior (box (aHalf (eIdx.symm j)) (bHalf (eIdx.symm j)))
  have hψ_img_U : ∀ j x, x ∈ U_j j → ψ_j j x ∈ U_j j := fun j x hx ↦ by
    have him : (ψ_j j).toHomeomorph '' U_j j = U_j j := by
      dsimp only [U_j]
      rw [(ψ_j j).toHomeomorph.image_interior]
      exact congrArg interior (hψ_img_box j)
    exact him ▸ ⟨x, hx, rfl⟩
  let Ψ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := composeDiffs ψ_j
  let K_Ψ : Set E := ⋃ j, K_j j
  have hK_Ψ_cpt : IsCompact K_Ψ := isCompact_iUnion hK_cpt
  have hK_Ψ_sub_Q : K_Ψ ⊆ ⋃ W : Fin n → (Fin k → Bool),
      interior (cantorBox a b δ k (flipLastWord hn1 W)) :=
    iUnion_subset fun j _ hx ↦
      mem_iUnion.mpr ⟨(eIdx.symm j).1, interior_mono (hB_sub_Q (eIdx.symm j)) (hK_sub j hx)⟩
  have hK_Ψ_sub_int : K_Ψ ⊆ interior (box a b) := hK_Ψ_sub_Q.trans
    (iUnion_subset fun _ ↦ interior_subset.trans (cantorBox_sub_interior hab hδ k _))
  have hΨ_out : ∀ x ∉ K_Ψ, Ψ x = x := fun x hx ↦
    composeDiffs_eq_self_of_notMem K_j ψ_j hψ_out x fun j hj ↦ hx (mem_iUnion.mpr ⟨j, hj⟩)
  have hΨ_inv_out : ∀ y ∉ K_Ψ, Ψ.symm y = y := fun y hy ↦ by
    by_cases hm : Ψ.symm y ∈ K_Ψ
    · exact Ψ.injective ((Ψ.apply_symm_apply y).trans (hΨ_out y hy).symm)
    · exact ((Ψ.apply_symm_apply y).symm.trans (hΨ_out (Ψ.symm y) hm)).symm
  have hΨ_det : ∀ x, LinearMap.det (fderiv ℝ Ψ x : E →ₗ[ℝ] E) = 1 :=
    composeDiffs_det_eq_one ψ_j hψ_det
  have hΨ_img_Q : ∀ W : Fin n → (Fin k → Bool),
      Ψ '' cantorBox a b δ k (flipLastWord hn1 W) =
        cantorBox a b δ k (flipLastWord hn1 W) := fun W ↦ by
    have hK_in_W : ∀ j : Fin (Fintype.card HalfIdx),
        (K_j j ∩ cantorBox a b δ k (flipLastWord hn1 W)).Nonempty →
          (eIdx.symm j).1 = W := fun j ⟨x, hxK, hxW⟩ ↦ by
      by_contra hne
      have hflip : flipLastWord hn1 (eIdx.symm j).1 ≠ flipLastWord hn1 W :=
        fun h ↦ hne ((flipLastWord_involutive hn1).injective h)
      exact (cantorBox_disjoint hab hδ k hflip).notMem_of_mem_left
        (hB_sub_Q (eIdx.symm j) (interior_subset (hK_sub j hxK))) hxW
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ K_Ψ
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hxK
        have hjW : (eIdx.symm j).1 = W := hK_in_W j ⟨x, hj, hx⟩
        have hxU : x ∈ U_j j := hK_sub j hj
        rw [composeDiffs_eq_apply_of_mem U_j K_j ψ_j hK_sub hU_disj hψ_out hψ_img_U j x hxU]
        exact hjW ▸ hB_sub_Q (eIdx.symm j) (interior_subset (hψ_img_U j x hxU))
      · rw [hΨ_out x hxK]; exact hx
    · intro hy
      refine ⟨Ψ.symm y, ?_, Ψ.apply_symm_apply y⟩
      by_cases hyK : y ∈ K_Ψ
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hyK
        have hjW : (eIdx.symm j).1 = W := hK_in_W j ⟨y, hj, hy⟩
        have hyU : y ∈ U_j j := hK_sub j hj
        have hsymm_U : Ψ.symm y ∈ U_j j := by
          by_contra hnot
          have hnot_K : Ψ.symm y ∉ K_Ψ := fun h ↦ by
            obtain ⟨j', hj'⟩ := mem_iUnion.mp h
            by_cases hj'j : j' = j
            · exact hnot (hj'j ▸ hK_sub j' hj')
            · have hy' := composeDiffs_mem_of_mem U_j K_j ψ_j hK_sub hU_disj hψ_out hψ_img_U
                j' (Ψ.symm y) (hK_sub j' hj')
              rw [Ψ.apply_symm_apply] at hy'
              exact (hU_disj hj'j).notMem_of_mem_left hy' hyU
          have hfix := hΨ_out (Ψ.symm y) hnot_K
          rw [Ψ.apply_symm_apply] at hfix
          exact hnot (hfix ▸ hyU)
        exact hjW ▸ hB_sub_Q (eIdx.symm j) (interior_subset hsymm_U)
      · rw [hΨ_inv_out y hyK]; exact hy
  let Φ' : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := Ψ * s.map
  let K' : Set E := s.K ∪ s.map.symm '' K_Ψ
  have hK'_cpt : IsCompact K' := s.K_cpt.union (hK_Ψ_cpt.image s.map.symm.continuous)
  have hK'_sub : K' ⊆ interior (box a b) := by
    refine union_subset s.K_sub ?_
    rintro x ⟨y, hyK, rfl⟩
    obtain ⟨W, hW⟩ := mem_iUnion.mp (hK_Ψ_sub_Q hyK)
    have hyQ : y ∈ cantorBox a b δ k (flipLastWord hn1 W) := interior_subset hW
    have hxP : s.map.symm y ∈ cantorBox a b δ k W := by
      rw [← s.box_img W] at hyQ
      obtain ⟨z, hz, hzy⟩ := hyQ
      rwa [← hzy, s.map.symm_apply_apply]
    exact cantorBox_sub_interior hab hδ k W hxP
  have hΦ'_out : ∀ x ∉ K', Φ' x = x := fun x hx ↦ by
    simp only [K', mem_union, not_or] at hx
    have h1 : s.map x = x := s.eq_id_out x hx.1
    have h2 : s.map x ∉ K_Ψ := fun h ↦ hx.2 ⟨s.map x, h, s.map.symm_apply_apply x⟩
    change Ψ (s.map x) = x
    rw [hΨ_out _ h2, h1]
  have hΦ'_det : ∀ x, LinearMap.det (fderiv ℝ Φ' x : E →ₗ[ℝ] E) = 1 := fun x ↦ by
    have hΨ_cd : ContDiff ℝ ∞ Ψ := contMDiff_iff_contDiff.mp Ψ.contMDiff
    have hs_cd : ContDiff ℝ ∞ s.map := contMDiff_iff_contDiff.mp s.map.contMDiff
    have hfc := fderiv_comp x ((hΨ_cd.differentiable (by simp)) (s.map x))
      ((hs_cd.differentiable (by simp)) x)
    change LinearMap.det (ContinuousLinearMap.toLinearMap (fderiv ℝ (Ψ ∘ s.map) x)) = 1
    rw [hfc, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hΨ_det (s.map x),
      s.det_eq_one x, mul_one]
  have hΦ'_transl_img : ∀ V : Fin n → (Fin (k + 1) → Bool),
      (∃ t' : E, ∀ x ∈ cantorBox a b δ (k + 1) V, Φ' x = x + t') ∧
      Φ' '' cantorBox a b δ (k + 1) V = cantorBox a b δ (k + 1) (flipLastWord hn1 V) := by
    intro V
    let W : Fin n → (Fin k → Bool) := fun i r ↦ V i r.castSucc
    let σ : {i : Fin n // i ≠ idx} → Bool := fun i ↦ V i.1 (Fin.last k)
    let j : Fin (Fintype.card HalfIdx) := eIdx (W, σ)
    obtain ⟨t, ht⟩ := s.box_transl W
    have ht_eq : ∀ i : Fin n, t i =
        (cantorBounds (a i) (b i) δ k (flipLastWord hn1 W i)).1 -
          (cantorBounds (a i) (b i) δ k (W i)).1 := fun i ↦ by
      refine translation_eq_of_image_box _ _ _ _
        (fun l ↦ (cantorBounds_lt (hab l) hδ k (W l)).le)
        (fun l ↦ (cantorBounds_lt (hab l) hδ k (flipLastWord hn1 W l)).le) t ?_ i
      change (fun x ↦ x + t) '' cantorBox a b δ k W =
        cantorBox a b δ k (flipLastWord hn1 W)
      rw [← s.box_img W]
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, ht x hx⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (ht x hx).symm⟩
    have ht_zero : ∀ i : Fin n, i ≠ idx → t i = 0 := fun i hi ↦ by
      rw [ht_eq i, show flipLastWord hn1 W i = W i from
        funext fun r ↦ by dsimp [flipLastWord]; split_ifs with h <;> [exact absurd h hi; rfl],
        sub_self]
    let lenIdx : ℝ := bHalf (W, σ) idx - aHalf (W, σ) idx
    have hmem_half : ∀ x ∈ cantorBox a b δ (k + 1) V, s.map x ∈ U_j j := fun x hx ↦ by
      have hxW : x ∈ cantorBox a b δ k W := fun i ↦
        Ioo_subset_Icc_self (cantorBounds_sub_parent (hab i) hδ k (V i) (hx i))
      rw [ht x hxW, mem_interior_box]; intro i
      have hxi := hx i
      dsimp [U_j, aHalf, bHalf]; simp only [j, Equiv.symm_apply_apply]
      split_ifs with hi hbit
      · subst hi
        have hsub := cantorBounds_sub_parent (hab idx) hδ k (V idx) hxi
        have hsym : flipLastWord hn1 W idx = fun r ↦ !W idx r := by
          ext r; simp [flipLastWord, idx]
        rw [ht_eq idx, hsym, cantorBounds_symm]
        dsimp only; exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩
      · have hlt := cantorBounds_lt (hab i) hδ k (W i)
        have hδp := (hδ (k + 1)).1; have hδq := (hδ (k + 1)).2
        rw [ht_zero i hi, add_zero]; dsimp [cantorBounds] at hxi
        have hVbit : V i (Fin.last k) = false := by simpa [σ] using hbit
        simp only [hVbit, ↓reduceIte, show (fun r : Fin k ↦ V i r.castSucc) = W i from rfl]
          at hxi
        exact ⟨by nlinarith [hxi.1], by nlinarith [hxi.2]⟩
      · have hlt := cantorBounds_lt (hab i) hδ k (W i)
        have hδp := (hδ (k + 1)).1; have hδq := (hδ (k + 1)).2
        rw [ht_zero i hi, add_zero]; dsimp [cantorBounds] at hxi
        have hVbit : V i (Fin.last k) = true := by
          cases hcb : V i (Fin.last k)
          · exfalso; apply hbit; simpa [σ] using hcb
          · rfl
        simp only [hVbit, Bool.true_eq_false, ↓reduceIte,
          show (fun r : Fin k ↦ V i r.castSucc) = W i from rfl] at hxi
        exact ⟨by nlinarith [hxi.1], by nlinarith [hxi.2]⟩
    have hmem_B : ∀ x ∈ cantorBox a b δ (k + 1) V,
        (∀ i : Fin n, i ≠ idx → s.map x i ∈ Icc (aHalf (W, σ) i +
            δ (k + 1) * (bHalf (W, σ) i - aHalf (W, σ) i))
          (bHalf (W, σ) i -
            δ (k + 1) * (bHalf (W, σ) i - aHalf (W, σ) i))) := fun x hx i hi ↦ by
      have hxW : x ∈ cantorBox a b δ k W := fun l ↦
        Ioo_subset_Icc_self (cantorBounds_sub_parent (hab l) hδ k (V l) (hx l))
      rw [ht x hxW, PiLp.add_apply, ht_zero i hi, add_zero]
      have hxi := hx i; dsimp [cantorBounds] at hxi
      have hlt := cantorBounds_lt (hab i) hδ k (W i)
      have hδp := (hδ (k + 1)).1
      dsimp [aHalf, bHalf]; simp only [hi, ↓reduceDIte]
      cases hbit : V i (Fin.last k)
      · have hσ : σ ⟨i, hi⟩ = false := hbit
        simp only [hbit, ↓reduceIte, show (fun r : Fin k ↦ V i r.castSucc) = W i from rfl]
          at hxi
        simp only [hσ, ↓reduceIte, mem_Icc]
        exact ⟨by nlinarith [hxi.1], by nlinarith [hxi.2]⟩
      · have hσ : σ ⟨i, hi⟩ = true := hbit
        simp only [hbit, Bool.true_eq_false, ↓reduceIte,
          show (fun r : Fin k ↦ V i r.castSucc) = W i from rfl] at hxi
        simp only [hσ, Bool.true_eq_false, ↓reduceIte, mem_Icc]
        exact ⟨by nlinarith [hxi.1], by nlinarith [hxi.2]⟩
    have hsym_W : flipLastWord hn1 W idx = fun r ↦ !W idx r := by
      ext r; simp [flipLastWord, idx]
    have hsym_V : flipLastWord hn1 V idx = fun r ↦ !V idx r := by
      ext r; simp [flipLastWord, idx]
    have hbox_of_transl : ∀ t' : E,
        (∀ x ∈ cantorBox a b δ (k + 1) V, Φ' x = x + t') →
        (∀ x, x ∈ cantorBox a b δ (k + 1) V ↔
          x + t' ∈ cantorBox a b δ (k + 1) (flipLastWord hn1 V)) →
        Φ' '' cantorBox a b δ (k + 1) V =
          cantorBox a b δ (k + 1) (flipLastWord hn1 V) := fun t' htr heq ↦ by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; rw [htr x hx]; exact (heq x).mp hx
      · intro hy
        refine ⟨y - t', (heq (y - t')).mpr (by simpa using hy), ?_⟩
        rw [htr _ ((heq (y - t')).mpr (by simpa using hy))]; abel
    cases hlast : V idx (Fin.last k)
    · let t' : E := t + (lenIdx / 2) • eLast
      have htr : ∀ x ∈ cantorBox a b δ (k + 1) V, Φ' x = x + t' := fun x hx ↦ by
        have hxW : x ∈ cantorBox a b δ k W := fun l ↦
          Ioo_subset_Icc_self (cantorBounds_sub_parent (hab l) hδ k (V l) (hx l))
        have hxidx : s.map x idx ∈ Icc
            (aHalf (W, σ) idx + δ (k + 1) * (bHalf (W, σ) idx - aHalf (W, σ) idx))
            ((aHalf (W, σ) idx + bHalf (W, σ) idx) / 2 -
              δ (k + 1) * (bHalf (W, σ) idx - aHalf (W, σ) idx)) := by
          rw [ht x hxW, PiLp.add_apply, ht_eq idx]
          have hxi := hx idx; dsimp [cantorBounds] at hxi
          simp only [hlast, ↓reduceIte,
            show (fun r : Fin k ↦ V idx r.castSucc) = W idx from rfl] at hxi
          dsimp [aHalf, bHalf]; simp only [↓reduceDIte]; rw [hsym_W, cantorBounds_symm]; dsimp only
          exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
        change Ψ (s.map x) = x + t'
        rw [composeDiffs_eq_apply_of_mem U_j K_j ψ_j hK_sub hU_disj hψ_out hψ_img_U j (s.map x)
          (hmem_half x hx)]
        rw [hψ_B₁ j (s.map x) (by
          simp only [j, Equiv.symm_apply_apply]; exact ⟨hmem_B x hx, hxidx⟩), ht x hxW]
        simp only [j, Equiv.symm_apply_apply, lenIdx, t']; abel
      refine ⟨⟨t', htr⟩, hbox_of_transl t' htr fun x ↦ ?_⟩
      refine forall_congr' fun i ↦ ?_
      dsimp only [cantorBox, mem_box]
      by_cases hi : i = idx
      · subst hi
        have ht'_idx : t' idx = (a idx + b idx -
            (cantorBounds (a idx) (b idx) δ k (W idx)).2) -
            (cantorBounds (a idx) (b idx) δ k (W idx)).1 +
            ((cantorBounds (a idx) (b idx) δ k (W idx)).2 -
              (cantorBounds (a idx) (b idx) δ k (W idx)).1) / 2 := by
          dsimp only [t', eLast, lenIdx, aHalf, bHalf]
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same,
            mul_one, ht_eq idx]
          simp only [↓reduceDIte, hsym_W, cantorBounds_symm]
          ring
        rw [PiLp.add_apply, ht'_idx, hsym_V]
        dsimp only [cantorBounds]
        have hV1 : (fun r : Fin k ↦ !(V idx r.castSucc)) = fun r ↦ !W idx r := rfl
        have hV2 : (fun r : Fin k ↦ V idx r.castSucc) = W idx := rfl
        simp only [hlast, Bool.not_false, Bool.true_eq_false, ↓reduceIte, hV1, hV2,
          cantorBounds_symm, mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      · have ht'_i : t' i = 0 := by
          dsimp only [t', eLast]
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ht_zero i hi, PiLp.single_apply]
          split_ifs; ring
        have hfl_i : flipLastWord hn1 V i = V i :=
          funext fun r ↦ by dsimp [flipLastWord]; split_ifs with h <;> [exact absurd h hi; rfl]
        rw [PiLp.add_apply, ht'_i, add_zero, hfl_i]
    · let t' : E := t - (lenIdx / 2) • eLast
      have htr : ∀ x ∈ cantorBox a b δ (k + 1) V, Φ' x = x + t' := fun x hx ↦ by
        have hxW : x ∈ cantorBox a b δ k W := fun l ↦
          Ioo_subset_Icc_self (cantorBounds_sub_parent (hab l) hδ k (V l) (hx l))
        have hxidx : s.map x idx ∈ Icc
            ((aHalf (W, σ) idx + bHalf (W, σ) idx) / 2 +
              δ (k + 1) * (bHalf (W, σ) idx - aHalf (W, σ) idx))
            (bHalf (W, σ) idx -
              δ (k + 1) * (bHalf (W, σ) idx - aHalf (W, σ) idx)) := by
          rw [ht x hxW, PiLp.add_apply, ht_eq idx]
          have hxi := hx idx; dsimp [cantorBounds] at hxi
          simp only [hlast, Bool.true_eq_false, ↓reduceIte,
            show (fun r : Fin k ↦ V idx r.castSucc) = W idx from rfl] at hxi
          dsimp [aHalf, bHalf]; simp only [↓reduceDIte]; rw [hsym_W, cantorBounds_symm]; dsimp only
          exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
        change Ψ (s.map x) = x + t'
        rw [composeDiffs_eq_apply_of_mem U_j K_j ψ_j hK_sub hU_disj hψ_out hψ_img_U j (s.map x)
          (hmem_half x hx)]
        rw [hψ_B₂ j (s.map x) (by
          simp only [j, Equiv.symm_apply_apply]; exact ⟨hmem_B x hx, hxidx⟩), ht x hxW]
        simp only [j, Equiv.symm_apply_apply, lenIdx, t']; abel
      refine ⟨⟨t', htr⟩, hbox_of_transl t' htr fun x ↦ ?_⟩
      refine forall_congr' fun i ↦ ?_
      dsimp only [cantorBox, mem_box]
      by_cases hi : i = idx
      · subst hi
        have ht'_idx : t' idx = (a idx + b idx -
            (cantorBounds (a idx) (b idx) δ k (W idx)).2) -
            (cantorBounds (a idx) (b idx) δ k (W idx)).1 -
            ((cantorBounds (a idx) (b idx) δ k (W idx)).2 -
              (cantorBounds (a idx) (b idx) δ k (W idx)).1) / 2 := by
          dsimp only [t', eLast, lenIdx, aHalf, bHalf]
          rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same,
            mul_one, ht_eq idx]
          simp only [↓reduceDIte, hsym_W, cantorBounds_symm]
          ring
        rw [PiLp.add_apply, ht'_idx, hsym_V]
        dsimp only [cantorBounds]
        have hV1 : (fun r : Fin k ↦ !(V idx r.castSucc)) = fun r ↦ !W idx r := rfl
        have hV2 : (fun r : Fin k ↦ V idx r.castSucc) = W idx := rfl
        simp only [hlast, Bool.not_true, Bool.true_eq_false, ↓reduceIte, hV1, hV2,
          cantorBounds_symm, mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      · have ht'_i : t' i = 0 := by
          dsimp only [t', eLast]
          rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ht_zero i hi, PiLp.single_apply]
          split_ifs; ring
        have hfl_i : flipLastWord hn1 V i = V i :=
          funext fun r ↦ by dsimp [flipLastWord]; split_ifs with h <;> [exact absurd h hi; rfl]
        rw [PiLp.add_apply, ht'_i, add_zero, hfl_i]
  refine ⟨⟨K', hK'_sub, hK'_cpt, Φ', hΦ'_out, hΦ'_det,
      fun V ↦ (hΦ'_transl_img V).2, fun V ↦ (hΦ'_transl_img V).1⟩,
    fun x hx ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · have h_not_K : s.map x ∉ K_Ψ := fun hK ↦ by
      obtain ⟨W, hW⟩ := mem_iUnion.mp (hK_Ψ_sub_Q hK)
      have hW' : s.map x ∈ cantorBox a b δ k (flipLastWord hn1 W) := interior_subset hW
      rw [← s.box_img W] at hW'
      obtain ⟨z, hz, hzx⟩ := hW'
      exact hx (mem_iUnion.mpr ⟨W, s.map.injective hzx ▸ hz⟩)
    change Ψ (s.map x) = s.map x
    exact hΨ_out _ h_not_K
  · by_cases hK : s.map x ∈ K_Ψ
    · obtain ⟨W, hW⟩ := mem_iUnion.mp (hK_Ψ_sub_Q hK)
      have hxW : s.map x ∈ cantorBox a b δ k (flipLastWord hn1 W) := interior_subset hW
      refine Or.inr ⟨W, hxW, ?_⟩
      change Ψ (s.map x) ∈ _
      rw [← hΨ_img_Q W]
      exact ⟨s.map x, hxW, rfl⟩
    · exact Or.inl (hΨ_out _ hK)
  · by_cases hK : y ∈ K_Ψ
    · obtain ⟨W, hW⟩ := mem_iUnion.mp (hK_Ψ_sub_Q hK)
      have hyW : y ∈ cantorBox a b δ k (flipLastWord hn1 W) := interior_subset hW
      have hyΨ : Ψ.symm y ∈ cantorBox a b δ k (flipLastWord hn1 W) := by
        rw [← hΨ_img_Q W] at hyW
        obtain ⟨z, hz, rfl⟩ := hyW
        rwa [Ψ.symm_apply_apply]
      have him_symm : ∀ z ∈ cantorBox a b δ k (flipLastWord hn1 W),
          s.map.symm z ∈ cantorBox a b δ k W := fun z hz ↦ by
        rw [← s.box_img W] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        rwa [s.map.symm_apply_apply]
      refine Or.inr ⟨W, him_symm y hyW, ?_⟩
      change s.map.symm (Ψ.symm y) ∈ _
      exact him_symm (Ψ.symm y) hyΨ
    · refine Or.inl ?_
      change s.map.symm (Ψ.symm y) = s.map.symm y
      rw [hΨ_inv_out y hK]

/-- **Cantor reflection homeomorphism on a coordinate box**: for `2 ≤ n`, `a b : Fin n → ℝ`
with `∀ i, a i < b i`, and `ε ∈ (0, 1)`, there exist a compact subset `C ⊆ interior (box a b)`,
a homeomorphism `Φ : E ≃ₜ E`, and a sequence of `C^∞` diffeomorphisms `Φ_k` (`k : ℕ`) such that:
1. `volume (box a b \ C) < ENNReal.ofReal ε * volume (box a b)`;
2. there is a compact set `K_all ⊆ interior (box a b)` outside which `Φ` and every `Φ_k` equal
   `id`, with `det DΦ_k ≡ 1` and `MeasurePreserving Φ_k volume volume`;
3. `Φ_k → Φ` and `Φ_k.symm → Φ.symm` uniformly on `EuclideanSpace ℝ (Fin n)`;
4. `Φ x = reflectBoxLast hn a b x` for all `x ∈ C`, and `Φ` is `C^∞` with `det DΦ ≡ 1` on `Cᶜ`;
5. for every compact `S ⊆ Cᶜ`, there exist an open set `U ⊇ S` and `N : ℕ`
   such that `Φ_k = Φ` identically on `U` for all `k ≥ N`. -/
theorem exists_cantor_reflection_on_box {n : ℕ} (hn : 2 ≤ n)
    (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    let E := EuclideanSpace ℝ (Fin n)
    ∃ C ⊆ interior (box a b), IsCompact C ∧
      volume (box a b \ C) < ENNReal.ofReal ε * volume (box a b) ∧
      ∃ K_all ⊆ interior (box a b), IsCompact K_all ∧
        ∃ Φ : E ≃ₜ E,
          (∀ x ∉ K_all, Φ x = x) ∧
          (∀ x ∈ C, Φ x = reflectBoxLast (by omega) a b x) ∧
          ContDiffOn ℝ ∞ Φ Cᶜ ∧
          (∀ x ∈ Cᶜ, LinearMap.det (fderiv ℝ Φ x : E →ₗ[ℝ] E) = 1) ∧
          ∃ Φ_seq : ℕ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
            (∀ k x, x ∉ K_all → Φ_seq k x = x) ∧
            (∀ k x, LinearMap.det (fderiv ℝ (Φ_seq k) x : E →ₗ[ℝ] E) = 1) ∧
            (∀ k, MeasurePreserving (Φ_seq k) volume volume) ∧
            (∀ η > 0, ∃ N : ℕ, ∀ k ≥ N,
              (∀ x : E, dist (Φ_seq k x) (Φ x) < η) ∧
              (∀ x : E, dist ((Φ_seq k).symm x) (Φ.symm x) < η)) ∧
            (∀ S ⊆ Cᶜ, IsCompact S →
              ∃ U, IsOpen U ∧ S ⊆ U ∧ ∃ N : ℕ, ∀ k ≥ N, EqOn (Φ_seq k) Φ U) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let δ : ℕ → ℝ := fun m ↦ (ε / (16 * n)) * (1 / 2 : ℝ) ^ m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ : ∀ m, 0 < δ m ∧ δ m < 1 / 4 := fun m ↦ by
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ m := pow_pos (by norm_num) m
    have h2 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨mul_pos (div_pos hε_pos (by positivity)) h1, ?_⟩
    have hε' : ε / (16 * n) < 1 / 4 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact (mul_le_of_le_one_right (div_pos hε_pos (by positivity)).le h2).trans_lt hε'
  let Ck : ℕ → Set E := fun k ↦ ⋃ W : Fin n → (Fin k → Bool), cantorBox a b δ k W
  let C : Set E := ⋂ k, Ck k
  have hCk_cpt : ∀ k, IsCompact (Ck k) := fun k ↦
    isCompact_iUnion fun _ ↦ isCompact_box _ _
  have hCk_anti : ∀ k, Ck (k + 1) ⊆ Ck k := fun k x hx ↦ by
    obtain ⟨V, hV⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨fun i r ↦ V i r.castSucc, fun i ↦ ?_⟩
    exact Ioo_subset_Icc_self (cantorBounds_sub_parent (hab i) hδ k (V i) (hV i))
  have hCk_sub_int : ∀ k, Ck k ⊆ interior (box a b) := fun k ↦
    iUnion_subset fun W ↦ cantorBox_sub_interior hab hδ k W
  have hC_sub : C ⊆ interior (box a b) := (iInter_subset Ck 0).trans (hCk_sub_int 0)
  have hC_cpt : IsCompact C := IsCompact.of_isClosed_subset (hCk_cpt 0)
    (isClosed_iInter fun k ↦ (hCk_cpt k).isClosed) (iInter_subset Ck 0)
  have hvol_box_pos : 0 < volume (box a b) := by
    rw [volume_box]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne')
  have hvol_box_lt_top : volume (box a b) < ⊤ := by
    rw [volume_box]
    exact ENNReal.prod_lt_top fun i _ ↦ ENNReal.ofReal_lt_top
  have hvol_Ck : ∀ k,
      ENNReal.ofReal (1 - ε / 2) * volume (box a b) ≤ volume (Ck k) := fun k ↦ by
    have hdisj : Pairwise (Disjoint on fun W : Fin n → (Fin k → Bool) ↦ cantorBox a b δ k W) :=
      fun W₁ W₂ hW ↦ cantorBox_disjoint hab hδ k hW
    have hmeas : ∀ W : Fin n → (Fin k → Bool), MeasurableSet (cantorBox a b δ k W) :=
      fun _ ↦ (isClosed_box _ _).measurableSet
    have hsum : volume (Ck k) = ∑ W : Fin n → (Fin k → Bool), volume (cantorBox a b δ k W) :=
      (measure_iUnion hdisj hmeas).trans (tsum_fintype _)
    let α_k : ℝ := (1 - 2 * δ 0) * ∏ j : Fin k, (1 - 4 * δ (j + 1))
    have hα_pos : 0 ≤ (1 - 2 * δ 0) * ∏ j : Fin k, (1 / 2 - 2 * δ (j + 1)) :=
      mul_nonneg (by linarith [(hδ 0).2])
        (Finset.prod_nonneg fun j _ ↦ by linarith [(hδ (j + 1)).2])
    have hW_vol : ∀ W : Fin n → (Fin k → Bool),
        volume (cantorBox a b δ k W) =
          volume (box a b) * ENNReal.ofReal
            (((1 - 2 * δ 0) * ∏ j : Fin k, (1 / 2 - 2 * δ (j + 1))) ^ n) := fun W ↦ by
      dsimp only [cantorBox]
      rw [volume_box, volume_box]
      have hfac : ∀ i : Fin n,
          ENNReal.ofReal ((cantorBounds (a i) (b i) δ k (W i)).2 -
            (cantorBounds (a i) (b i) δ k (W i)).1) =
          ENNReal.ofReal (b i - a i) *
            ENNReal.ofReal ((1 - 2 * δ 0) * ∏ j : Fin k, (1 / 2 - 2 * δ (j + 1))) := fun i ↦ by
        rw [cantorBounds_length, mul_assoc, ENNReal.ofReal_mul (sub_pos.mpr (hab i)).le]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      rw [ENNReal.ofReal_pow hα_pos]
    rw [hsum]
    simp_rw [hW_vol, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    have h2k : (2 : ℝ) ^ k * ((1 - 2 * δ 0) * ∏ j : Fin k, (1 / 2 - 2 * δ (j + 1))) = α_k := by
      have h2p : (2 : ℝ) ^ k = ∏ _j : Fin k, (2 : ℝ) := by simp
      have hp : (2 : ℝ) ^ k * ∏ j : Fin k, (1 / 2 - 2 * δ (j + 1)) =
          ∏ j : Fin k, (1 - 4 * δ (j + 1)) := by
        rw [h2p, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by ring
      dsimp [α_k]; rw [← hp]; ring
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    calc ENNReal.ofReal (1 - ε / 2) * volume (box a b)
        ≤ ENNReal.ofReal (α_k ^ n) * volume (box a b) := by
          gcongr
          have hprod_ge : 1 - ε / (4 * n) ≤ ∏ j : Fin k, (1 - 4 * δ (j + 1)) := by
            have h1 := prod_one_sub_ge_one_sub_sum Finset.univ (fun j : Fin k ↦ 4 * δ (j + 1))
              fun j _ ↦ ⟨by linarith [(hδ (j + 1)).1], by linarith [(hδ (j + 1)).2]⟩
            have hgeom : ∑ j : Fin k, 4 * δ (j + 1) ≤ ε / (4 * n) := by
              have hsum_k : ∀ m, ∑ x : Fin m, (1 / 2 : ℝ) ^ (x.1 + 1) =
                  1 - (1 / 2 : ℝ) ^ m := fun m ↦ by
                induction m with
                | zero => simp
                | succ m ihm =>
                  rw [Fin.sum_univ_castSucc]
                  simp only [Fin.val_castSucc, Fin.val_last]
                  rw [ihm]; ring
              have hterm : ∑ j : Fin k, (1 / 2 : ℝ) ^ (j.1 + 1) ≤ 1 := by
                rw [hsum_k]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
              calc ∑ j : Fin k, 4 * δ (j + 1)
                  = (ε / (4 * n)) * ∑ j : Fin k, (1 / 2 : ℝ) ^ (j.1 + 1) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    dsimp [δ]; rw [pow_succ']; ring
                _ ≤ (ε / (4 * n)) * 1 := mul_le_mul_of_nonneg_left hterm (by positivity)
                _ = ε / (4 * n) := mul_one _
            linarith
          have h0_ge : 1 - ε / (8 * n) ≤ 1 - 2 * δ 0 := by
            dsimp [δ]; rw [pow_zero, mul_one]
            linarith [show 2 * (ε / (16 * n)) = ε / (8 * n) from by ring]
          have hα_ge : 1 - ε / (2 * n) ≤ α_k := by
            have h0_nn : 0 ≤ 1 - ε / (8 * n) := by
              have : ε / (8 * n) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
              linarith
            have hp_nn : 0 ≤ 1 - ε / (4 * n) := by
              have : ε / (4 * n) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
              linarith
            have hmul := mul_le_mul h0_ge hprod_ge hp_nn (by linarith [(hδ 0).2])
            have hsq : 1 - ε / (2 * n) ≤ (1 - ε / (8 * n)) * (1 - ε / (4 * n)) := by
              have h1 : (1 - ε / (8 * n)) * (1 - ε / (4 * n)) =
                  1 - (3 * ε) / (8 * n) + ε ^ 2 / (32 * n ^ 2) := by ring
              have h2 : ε / (2 * n) - (3 * ε) / (8 * n) = ε / (8 * n) := by ring
              have h3 : 0 ≤ ε / (8 * n) := by positivity
              have h4 : 0 ≤ ε ^ 2 / (32 * n ^ 2) := by positivity
              linarith
            exact hsq.trans hmul
          have hpow : (1 - ε / (2 * n)) ^ n ≤ α_k ^ n :=
            pow_le_pow_left₀ (by
              have : ε / (2 * n) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
              linarith) hα_ge n
          have hbern : 1 - ε / 2 ≤ (1 - ε / (2 * n)) ^ n := by
            have hb := one_sub_mul_le_pow (t := ε / (2 * n)) (by positivity)
              (by rw [div_le_one (by positivity)]; nlinarith) n
            have hne : (n : ℝ) * (ε / (2 * n)) = ε / 2 := by field_simp [hn_pos.ne']
            linarith
          exact hbern.trans hpow
      _ = ((2 ^ k) ^ n : ℕ) * (volume (box a b) * ENNReal.ofReal
            (((1 - 2 * δ 0) * ∏ j : Fin k, (1 / 2 - 2 * δ (j + 1))) ^ n)) := by
          rw [mul_comm (volume (box a b)), ← mul_assoc, ← ENNReal.ofReal_natCast ((2 ^ k) ^ n),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            show (((2 ^ k) ^ n : ℕ) : ℝ) = ((2 : ℝ) ^ k) ^ n from by push_cast; rfl,
            ← mul_pow, h2k]
  have hvol_C : ENNReal.ofReal (1 - ε / 2) * volume (box a b) ≤ volume C := by
    have hanti : Antitone Ck := antitone_nat_of_succ_le hCk_anti
    have hm : ∀ k, NullMeasurableSet (Ck k) volume := fun k ↦
      (hCk_cpt k).isClosed.measurableSet.nullMeasurableSet
    have hne : volume (Ck 0) ≠ ⊤ :=
      ((measure_mono (hCk_sub_int 0 |>.trans interior_subset)).trans_lt hvol_box_lt_top).ne
    rw [show C = ⋂ k, Ck k from rfl, hanti.measure_iInter hm ⟨0, hne⟩]
    exact le_iInf hvol_Ck
  have hvol_diff : volume (box a b \ C) < ENNReal.ofReal ε * volume (box a b) := by
    have hC_sub_box : C ⊆ box a b := hC_sub.trans interior_subset
    rw [measure_sdiff hC_sub_box hC_cpt.isClosed.nullMeasurableSet
      (ne_top_of_le_ne_top hvol_box_lt_top.ne (measure_mono hC_sub_box))]
    have hle : volume (box a b) - volume C ≤ ENNReal.ofReal (ε / 2) * volume (box a b) := by
      have h1 : volume (box a b) - volume C ≤
          volume (box a b) - ENNReal.ofReal (1 - ε / 2) * volume (box a b) :=
        tsub_le_tsub_left hvol_C _
      have h2 : volume (box a b) = ENNReal.ofReal (1 - ε / 2) * volume (box a b) +
          ENNReal.ofReal (ε / 2) * volume (box a b) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        simp
      calc volume (box a b) - volume C
          ≤ (ENNReal.ofReal (1 - ε / 2) * volume (box a b) +
              ENNReal.ofReal (ε / 2) * volume (box a b)) -
              ENNReal.ofReal (1 - ε / 2) * volume (box a b) := by rw [← h2]; exact h1
        _ = ENNReal.ofReal (ε / 2) * volume (box a b) :=
            ENNReal.add_sub_cancel_left
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_box_lt_top.ne)
    refine hle.trans_lt ?_
    refine ENNReal.mul_lt_mul_left hvol_box_pos.ne' hvol_box_lt_top.ne ?_
    rw [ENNReal.ofReal_lt_ofReal_iff hε_pos]; linarith
  let s0 : CantorStage hn a b δ 0 :=
    { K := ∅, K_sub := empty_subset _, K_cpt := isCompact_empty, map := 1
      eq_id_out := fun _ _ ↦ rfl
      det_eq_one := fun x ↦ by
        change LinearMap.det (ContinuousLinearMap.toLinearMap (fderiv ℝ (id : E → E) x)) = 1
        simp
      box_img := fun W ↦ by
        simp only [Diffeomorph.coe_one, id_eq, image_id']
        congr 1; ext i r; exact Fin.elim0 r
      box_transl := fun _ ↦ ⟨0, fun x _ ↦ by simp⟩ }
  let stages : ∀ k, CantorStage hn a b δ k := fun k ↦ Nat.rec s0
    (fun k s ↦ (buildCantorStage_succ hn a b hab δ hδ k s).choose) k
  have hstages_spec : ∀ k,
      (∀ x ∉ Ck k, (stages (k + 1)).map x = (stages k).map x) ∧
      (∀ x : E, (stages (k + 1)).map x = (stages k).map x ∨
        ∃ W : Fin n → (Fin k → Bool),
          (stages k).map x ∈ cantorBox a b δ k (flipLastWord (by omega) W) ∧
          (stages (k + 1)).map x ∈ cantorBox a b δ k (flipLastWord (by omega) W)) ∧
      (∀ y : E, (stages (k + 1)).map.symm y = (stages k).map.symm y ∨
        ∃ W : Fin n → (Fin k → Bool),
          (stages k).map.symm y ∈ cantorBox a b δ k W ∧
          (stages (k + 1)).map.symm y ∈ cantorBox a b δ k W) := fun k ↦
    (buildCantorStage_succ hn a b hab δ hδ k (stages k)).choose_spec
  let Φ_seq : ℕ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun k ↦ (stages k).map
  have hΦ_out : ∀ k x, x ∉ (stages k).K → Φ_seq k x = x := fun k ↦ (stages k).eq_id_out
  have hΦ_det : ∀ k x, LinearMap.det (fderiv ℝ (Φ_seq k) x : E →ₗ[ℝ] E) = 1 :=
    fun k ↦ (stages k).det_eq_one
  have hΦ_mp : ∀ k, MeasurePreserving (Φ_seq k) volume volume := fun k ↦
    measurePreserving_of_contDiff_det_eq_one (Φ_seq k).toHomeomorph
      ((contMDiff_iff_contDiff.mp (Φ_seq k).contMDiff).differentiable (by simp)) (hΦ_det k)
  have hΦ_img_box : ∀ k, Φ_seq k '' box a b = box a b := fun k ↦ by
    ext y; refine ⟨?_, fun hy ↦ ⟨(Φ_seq k).symm y, ?_, (Φ_seq k).apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ (stages k).K
      · by_contra hy
        have hfix : Φ_seq k (Φ_seq k x) = Φ_seq k x :=
          hΦ_out k (Φ_seq k x) fun hK ↦ hy (interior_subset ((stages k).K_sub hK))
        exact hy (((Φ_seq k).injective hfix).symm ▸ hx)
      · rw [hΦ_out k x hxK]; exact hx
    · by_contra hx
      have hfix : Φ_seq k ((Φ_seq k).symm y) = (Φ_seq k).symm y :=
        hΦ_out k ((Φ_seq k).symm y) fun hK ↦ hx (interior_subset ((stages k).K_sub hK))
      rw [(Φ_seq k).apply_symm_apply] at hfix; exact hx (hfix ▸ hy)
  let D₀ : ℝ := Real.sqrt (∑ i : Fin n, (b i - a i) ^ 2)
  have hD₀_pos : 0 < D₀ := Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨⟨0, by omega⟩, Finset.mem_univ _, sq_pos_of_pos (sub_pos.mpr (hab _))⟩)
  have hdiam_box : ∀ k (W : Fin n → (Fin k → Bool)) (x y : E),
      x ∈ cantorBox a b δ k W → y ∈ cantorBox a b δ k W →
      dist x y ≤ (1 / 2 : ℝ) ^ k * D₀ := fun k W x y hx hy ↦ by
    have hcoord : ∀ i : Fin n, |x i - y i| ≤ (1 / 2 : ℝ) ^ k * (b i - a i) := fun i ↦ by
      have hlen := cantorBounds_length_le (hab i).le
        (fun m ↦ ⟨(hδ m).1.le, (hδ m).2.le⟩) k (W i)
      rw [abs_le]
      exact ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
    rw [EuclideanSpace.dist_eq]
    calc Real.sqrt (∑ i : Fin n, dist (x i) (y i) ^ 2)
        ≤ Real.sqrt (∑ i : Fin n, ((1 / 2 : ℝ) ^ k * (b i - a i)) ^ 2) := by
          apply Real.sqrt_le_sqrt; refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.dist_eq, sq_le_sq, abs_abs,
            abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) k) (sub_pos.mpr (hab i)).le)]
          exact hcoord i
      _ = Real.sqrt (((1 / 2 : ℝ) ^ k) ^ 2 * ∑ i : Fin n, (b i - a i) ^ 2) := by
          congr 1; simp_rw [mul_pow, ← Finset.mul_sum]
      _ = (1 / 2 : ℝ) ^ k * D₀ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (by norm_num) k)]
  have hstep_dist : ∀ k,
      (∀ x : E, dist (Φ_seq (k + 1) x) (Φ_seq k x) ≤ (1 / 2 : ℝ) ^ k * D₀) ∧
      (∀ y : E, dist ((Φ_seq (k + 1)).symm y) ((Φ_seq k).symm y) ≤ (1 / 2 : ℝ) ^ k * D₀) :=
    fun k ↦ by
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rcases (hstages_spec k).2.1 x with heq | ⟨W, h1, h2⟩
      · rw [heq, dist_self]; positivity
      · exact hdiam_box k (flipLastWord (by omega) W) _ _ h2 h1
    · rcases (hstages_spec k).2.2 y with heq | ⟨W, h1, h2⟩
      · rw [heq, dist_self]; positivity
      · exact hdiam_box k W _ _ h2 h1
  have hmulti_dist : ∀ m k, m ≤ k →
      (∀ x : E, dist (Φ_seq k x) (Φ_seq m x) ≤ 2 * (1 / 2 : ℝ) ^ m * D₀) ∧
      (∀ y : E, dist ((Φ_seq k).symm y) ((Φ_seq m).symm y) ≤ 2 * (1 / 2 : ℝ) ^ m * D₀) := by
    intro m k hmk
    have hdiff : ∀ d (x : E), dist (Φ_seq (m + d) x) (Φ_seq m x) ≤
        2 * (1 / 2 : ℝ) ^ m * D₀ * (1 - (1 / 2 : ℝ) ^ d) := fun d x ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        calc dist (Φ_seq (m + d + 1) x) (Φ_seq m x)
            ≤ dist (Φ_seq (m + d + 1) x) (Φ_seq (m + d) x) + dist (Φ_seq (m + d) x) (Φ_seq m x) :=
              dist_triangle _ _ _
          _ ≤ (1 / 2 : ℝ) ^ (m + d) * D₀ + 2 * (1 / 2 : ℝ) ^ m * D₀ * (1 - (1 / 2 : ℝ) ^ d) :=
              add_le_add ((hstep_dist (m + d)).1 x) ih
          _ = 2 * (1 / 2 : ℝ) ^ m * D₀ * (1 - (1 / 2 : ℝ) ^ (d + 1)) := by
              rw [pow_add, pow_succ']; ring
    have hdiff_inv : ∀ d (y : E), dist ((Φ_seq (m + d)).symm y) ((Φ_seq m).symm y) ≤
        2 * (1 / 2 : ℝ) ^ m * D₀ * (1 - (1 / 2 : ℝ) ^ d) := fun d y ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        calc dist ((Φ_seq (m + d + 1)).symm y) ((Φ_seq m).symm y)
            ≤ dist ((Φ_seq (m + d + 1)).symm y) ((Φ_seq (m + d)).symm y) +
                dist ((Φ_seq (m + d)).symm y) ((Φ_seq m).symm y) := dist_triangle _ _ _
          _ ≤ (1 / 2 : ℝ) ^ (m + d) * D₀ + 2 * (1 / 2 : ℝ) ^ m * D₀ * (1 - (1 / 2 : ℝ) ^ d) :=
              add_le_add ((hstep_dist (m + d)).2 y) ih
          _ = 2 * (1 / 2 : ℝ) ^ m * D₀ * (1 - (1 / 2 : ℝ) ^ (d + 1)) := by
              rw [pow_add, pow_succ']; ring
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    have hle1 : 1 - (1 / 2 : ℝ) ^ d ≤ 1 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d]
    have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ m * D₀ := by positivity
    exact ⟨fun x ↦ (hdiff d x).trans (mul_le_of_le_one_right hnn hle1),
      fun y ↦ (hdiff_inv d y).trans (mul_le_of_le_one_right hnn hle1)⟩
  have : CompactSpace (box a b) := isCompact_iff_compactSpace.mp (isCompact_box a b)
  let R_seq : ℕ → box a b ≃ₜ box a b := fun k ↦ (Φ_seq k).toHomeomorph.restrictSelf (hΦ_img_box k)
  have hR_cauchy : ∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, (R_seq m).unifDist (R_seq k) < η := by
    intro η hη
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hη (by positivity : 0 < 9 * D₀))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hlt : 8 * (1 / 2 : ℝ) ^ N * D₀ < η := by
      have h1 : (1 / 2 : ℝ) ^ N * (9 * D₀) < η := by rwa [← lt_div_iff₀ (by positivity)]
      have h0 : 0 < (1 / 2 : ℝ) ^ N * D₀ := mul_pos (pow_pos (by norm_num) N) hD₀_pos
      linarith
    have hRN : ∀ r ≥ N, (R_seq r).unifDist (R_seq N) ≤ 4 * (1 / 2 : ℝ) ^ N * D₀ := fun r hr ↦ by
      have hsum : 2 * (1 / 2 : ℝ) ^ N * D₀ + 2 * (1 / 2 : ℝ) ^ N * D₀ =
          4 * (1 / 2 : ℝ) ^ N * D₀ := by ring
      rw [← hsum]
      exact Homeomorph.unifDist_le_of_forall_dist_le (by positivity) (by positivity)
        (fun x ↦ (hmulti_dist N r hr).1 x) (fun x ↦ (hmulti_dist N r hr).2 x)
    have htri := (R_seq m).unifDist_triangle (R_seq N) (R_seq k)
    rw [Homeomorph.unifDist_comm (R_seq N) (R_seq k)] at htri; linarith [hRN m hm, hRN k hk]
  let A_bdry : Set (box a b) := {x | (x : E) ∉ interior (box a b)}
  have hA_bdry : ∀ k, EqOn (R_seq k) id A_bdry := fun k x hx ↦ Subtype.ext <| by
    change Φ_seq k x = x; exact hΦ_out k x fun hK ↦ hx ((stages k).K_sub hK)
  obtain ⟨R_lim, hR_lim, hR_bdry⟩ :=
    Homeomorph.exists_homeomorph_tendsto_unifDist_eqOn R_seq hR_cauchy hA_bdry
  let Φ_toFun : E → E := fun x ↦ if hx : x ∈ box a b then (R_lim ⟨x, hx⟩ : E) else x
  let Φ_invFun : E → E := fun y ↦ if hy : y ∈ box a b then (R_lim.symm ⟨y, hy⟩ : E) else y
  have hcont_glued : ∀ g : E → E, ContinuousOn g (box a b) →
      (∀ x ∉ interior (box a b), g x = x) → Continuous g := fun g hg hgid ↦ by
    rw [continuous_iff_isClosed]; intro s hs
    have heq : g ⁻¹' s = (box a b ∩ g ⁻¹' s) ∪ ((interior (box a b))ᶜ ∩ s) := by
      ext x; by_cases hx : x ∈ interior (box a b)
      · have hxB : x ∈ box a b := interior_subset hx
        simp [hx, hxB]
      · simp [hx, hgid x hx]
    rw [heq]; exact (hg.preimage_isClosed_of_isClosed (isClosed_box a b) hs).union
      (isOpen_interior.isClosed_compl.inter hs)
  have hΦ_out_int : ∀ x ∉ interior (box a b), Φ_toFun x = x := fun x hx ↦ by
    dsimp [Φ_toFun]; split_ifs with hxb; · exact congrArg Subtype.val (hR_bdry hx)
    · rfl
  have hΦ_inv_out_int : ∀ y ∉ interior (box a b), Φ_invFun y = y := fun y hy ↦ by
    dsimp [Φ_invFun]; split_ifs with hyb
    · have heq : R_lim ⟨y, hyb⟩ = ⟨y, hyb⟩ := hR_bdry hy
      exact congrArg Subtype.val (R_lim.symm_apply_eq.mpr heq.symm)
    · rfl
  let Φ : E ≃ₜ E :=
    { toFun := Φ_toFun, invFun := Φ_invFun
      left_inv := fun x ↦ by
        dsimp [Φ_toFun, Φ_invFun]; by_cases hx : x ∈ box a b
        · have h2 := (R_lim ⟨x, hx⟩).2; simp only [hx, h2, ↓reduceDIte]
          exact congrArg Subtype.val (R_lim.left_inv ⟨x, hx⟩)
        · simp only [hx, ↓reduceDIte]
      right_inv := fun y ↦ by
        dsimp [Φ_toFun, Φ_invFun]; by_cases hy : y ∈ box a b
        · have h2 := (R_lim.symm ⟨y, hy⟩).2; simp only [hy, h2, ↓reduceDIte]
          exact congrArg Subtype.val (R_lim.right_inv ⟨y, hy⟩)
        · simp only [hy, ↓reduceDIte]
      continuous_toFun := hcont_glued Φ_toFun (continuousOn_iff_continuous_domRestrict.mpr <|
        (continuous_subtype_val.comp R_lim.continuous).congr fun x ↦ by
          simp only [comp_apply, domRestrict_apply, Φ_toFun, x.2, ↓reduceDIte, Subtype.eta])
        hΦ_out_int
      continuous_invFun := hcont_glued Φ_invFun (continuousOn_iff_continuous_domRestrict.mpr <|
        (continuous_subtype_val.comp R_lim.symm.continuous).congr fun y ↦ by
          simp only [comp_apply, domRestrict_apply, Φ_invFun, y.2, ↓reduceDIte, Subtype.eta])
        hΦ_inv_out_int }
  have hΦ_unif : ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N,
      (∀ x : E, dist (Φ_seq k x) (Φ x) < η) ∧
      (∀ x : E, dist ((Φ_seq k).symm x) (Φ.symm x) < η) := fun η hη ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hR_lim η hη
    refine ⟨N, fun k hk ↦ ?_⟩
    have hkN : (R_seq k).unifDist R_lim < η := by
      simpa [Real.dist_eq, abs_of_nonneg (Homeomorph.unifDist_nonneg _ _)] using hN k hk
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : x ∈ box a b
      · have hle : dist (Φ_seq k x) (Φ x) ≤ (R_seq k).unifDist R_lim := by
          have h1 : Φ_seq k x = (R_seq k ⟨x, hx⟩ : E) := rfl
          have h2 : Φ x = (R_lim ⟨x, hx⟩ : E) := by
            change Φ_toFun x = _; simp only [Φ_toFun, hx, ↓reduceDIte]
          rw [h1, h2, ← Subtype.dist_eq]
          exact Homeomorph.dist_apply_le_unifDist (R_seq k) R_lim ⟨x, hx⟩
        exact hle.trans_lt hkN
      · have hxK : x ∉ (stages k).K := fun h ↦ hx (interior_subset ((stages k).K_sub h))
        rw [hΦ_out k x hxK, show Φ x = x from hΦ_out_int x fun h ↦ hx (interior_subset h),
          dist_self]; exact hη
    · by_cases hx : x ∈ box a b
      · have hle : dist ((Φ_seq k).symm x) (Φ.symm x) ≤ (R_seq k).unifDist R_lim := by
          have h1 : (Φ_seq k).symm x = ((R_seq k).symm ⟨x, hx⟩ : E) := rfl
          have h2 : Φ.symm x = (R_lim.symm ⟨x, hx⟩ : E) := by
            change Φ_invFun x = _; simp only [Φ_invFun, hx, ↓reduceDIte]
          rw [h1, h2, ← Subtype.dist_eq]
          exact Homeomorph.dist_symm_apply_le_unifDist (R_seq k) R_lim ⟨x, hx⟩
        exact hle.trans_lt hkN
      · have hx_inv : (Φ_seq k).symm x = x := by
          by_cases hmem : (Φ_seq k).symm x ∈ (stages k).K
          · exfalso; apply hx
            have him : x ∈ Φ_seq k '' box a b :=
              ⟨(Φ_seq k).symm x, interior_subset ((stages k).K_sub hmem),
                (Φ_seq k).apply_symm_apply x⟩
            rwa [hΦ_img_box k] at him
          · exact ((Φ_seq k).apply_symm_apply x).symm.trans (hΦ_out k _ hmem) |>.symm
        rw [hx_inv, show Φ.symm x = x from hΦ_inv_out_int x fun h ↦ hx (interior_subset h),
          dist_self]; exact hη
  have hΦ_refl : ∀ x ∈ C, Φ x = reflectBoxLast (by omega) a b x := fun x hxC ↦ by
    have hlim : Tendsto (fun k ↦ Φ_seq k x) atTop (𝓝 (Φ x)) :=
      Metric.tendsto_atTop.mpr fun η hη ↦
        let ⟨N, hN⟩ := hΦ_unif η hη; ⟨N, fun k hk ↦ (hN k hk).1 x⟩
    have hdist : ∀ k, dist (Φ_seq k x) (reflectBoxLast (by omega) a b x) ≤
        (1 / 2 : ℝ) ^ k * D₀ := fun k ↦ by
      obtain ⟨W, hW⟩ := mem_iUnion.mp (mem_iInter.mp hxC k)
      have h1 : Φ_seq k x ∈ cantorBox a b δ k (flipLastWord (by omega) W) :=
        (stages k).box_img W ▸ ⟨x, hW, rfl⟩
      have h2 : reflectBoxLast (by omega) a b x ∈ cantorBox a b δ k (flipLastWord (by omega) W) :=
        cantorBox_flipLastWord_eq (by omega) a b δ k W ▸ ⟨x, hW, rfl⟩
      exact hdiam_box k _ _ _ h1 h2
    have h0 : Tendsto (fun k ↦ dist (Φ_seq k x) (reflectBoxLast (by omega) a b x))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) hdist ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const D₀
    exact tendsto_nhds_unique hlim (tendsto_iff_dist_tendsto_zero.mpr h0)
  have hagree : ∀ N (x : E), x ∉ Ck N → ∀ k ≥ N, Φ_seq k x = Φ_seq N x := fun N x hxN k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
      have hx_d : x ∉ Ck (N + d) := fun h ↦
        hxN ((antitone_nat_of_succ_le hCk_anti (Nat.le_add_right N d)) h)
      exact ((hstages_spec (N + d)).1 x hx_d).trans (ih (Nat.le_add_right N d))
  have hagree_lim : ∀ N (x : E), x ∉ Ck N → Φ x = Φ_seq N x := fun N x hxN ↦ by
    have hlim : Tendsto (fun k ↦ Φ_seq k x) atTop (𝓝 (Φ x)) :=
      Metric.tendsto_atTop.mpr fun η hη ↦
        let ⟨M, hM⟩ := hΦ_unif η hη; ⟨M, fun k hk ↦ (hM k hk).1 x⟩
    have hconst : Tendsto (fun k ↦ Φ_seq k x) atTop (𝓝 (Φ_seq N x)) :=
      tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ hagree N x hxN k hk
    exact tendsto_nhds_unique hlim hconst
  have hΦ_cd : ContDiffOn ℝ ∞ Φ Cᶜ := fun x hx ↦ by
    have hxC : ∃ N, x ∉ Ck N := by
      by_contra h; push Not at h; exact hx (mem_iInter.mpr h)
    obtain ⟨N, hN⟩ := hxC
    have hev : Φ =ᶠ[𝓝 x] Φ_seq N :=
      eventually_of_mem ((hCk_cpt N).isClosed.isOpen_compl.mem_nhds hN) (hagree_lim N)
    exact ((contMDiff_iff_contDiff.mp (Φ_seq N).contMDiff).contDiffAt.congr_of_eventuallyEq
      hev).contDiffWithinAt
  have hΦ_det_diff : ∀ x ∈ Cᶜ,
      LinearMap.det (fderiv ℝ Φ x : E →ₗ[ℝ] E) = 1 := fun x hx ↦ by
    have hxC : ∃ N, x ∉ Ck N := by
      by_contra h; push Not at h; exact hx (mem_iInter.mpr h)
    obtain ⟨N, hN⟩ := hxC
    have hev : Φ =ᶠ[𝓝 x] Φ_seq N :=
      eventually_of_mem ((hCk_cpt N).isClosed.isOpen_compl.mem_nhds hN) (hagree_lim N)
    rw [hev.fderiv_eq]; exact hΦ_det N x
  refine ⟨C, hC_sub, hC_cpt, hvol_diff, Ck 0, hCk_sub_int 0, hCk_cpt 0, Φ,
    fun x hx ↦ hagree_lim 0 x hx, hΦ_refl, hΦ_cd, hΦ_det_diff, Φ_seq,
    fun k x hx ↦ by rw [hagree 0 x hx k (Nat.zero_le k)]; rfl,
    hΦ_det, hΦ_mp, hΦ_unif, fun S hS hS_cpt ↦ ?_⟩
  obtain ⟨t, ht⟩ := hS_cpt.elim_finite_subcover (fun k ↦ (Ck k)ᶜ)
    (fun k ↦ (hCk_cpt k).isClosed.isOpen_compl) fun x hx ↦ by
      have hxC : ∃ k, x ∉ Ck k := by
        by_contra h; push Not at h; exact hS hx (mem_iInter.mpr h)
      obtain ⟨k, hk⟩ := hxC; exact mem_iUnion.mpr ⟨k, hk⟩
  let N : ℕ := t.sup id
  refine ⟨(Ck N)ᶜ, (hCk_cpt N).isClosed.isOpen_compl, fun x hx ↦ ?_, N, fun k hk x hxU ↦ ?_⟩
  · obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp (ht hx)
    exact fun h ↦ hxm ((antitone_nat_of_succ_le hCk_anti (Finset.le_sup hm)) h)
  · rw [hagree N x hxU k hk, hagree_lim N x hxU]
end EuclideanSpace
end

