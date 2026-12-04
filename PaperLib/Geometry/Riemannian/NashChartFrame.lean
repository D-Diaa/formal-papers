/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.NashLocalSphere
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Adapted Charts, Spherical Cap Rotations, and Coordinate-Free Gradient Bounds

This file provides the geometric infrastructure for gluing local spherical isometric embeddings
(`exists_local_spherical_isometric_embedding`) into a global smooth isometric embedding of any
second-countable Hausdorff smooth Riemannian manifold `M`:

* `capRotation`, `capAngle`, `capRadius`, and `capRotation_cap_disjoint`: orthogonal 2D rotations
  in `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`) separating countable families of spherical caps around
  the last coordinate basis vector.
* `exists_nash_adapted_chart`: around every point `x₀ : M` of a positive-dimensional smooth
  Riemannian manifold, constructs a smooth chart `(W, φ, ψ)` and scale `r > 0` whose rescaled
  pullback metric `r⁻² φ*g` lies within `1 / (8 * n)` of `nashBaseMetric n` on `ball 0 1` and
  satisfies the uniform coercivity bound `(r / 2) * ‖u‖ ≤ ‖dφ_z u‖`.
* `exists_riemannian_dual_norm_bound`: for any smooth function `η : M → ℝ` with `tsupport η ⊆ W`,
  produces a global coordinate-free Riemannian gradient bound `|dη_x v| ≤ C * ‖v‖`.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

namespace TauCeti

/-! ### Orthogonal Cap Rotations and Separation -/

section CapRotations

/-- Angle `1 / (k + 1) ∈ (0, 1]` assigned to the `k`-th chart inside a color class. -/
@[expose] def capAngle (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1)

/-- Cap opening radius `1 / (8 * (k + 1) * (k + 2))` ensuring pairwise disjoint caps across all
indices `k : ℕ`. -/
@[expose] def capRadius (k : ℕ) : ℝ :=
  1 / (8 * ((k : ℝ) + 1) * ((k : ℝ) + 2))

theorem capAngle_def (k : ℕ) : capAngle k = 1 / ((k : ℝ) + 1) := rfl

theorem capRadius_def (k : ℕ) : capRadius k = 1 / (8 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := rfl

theorem capRadius_pos (k : ℕ) : 0 < capRadius k := by
  rw [capRadius_def]; positivity

private def capRotFun {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let i0 : Fin d := ⟨0, by omega⟩
  let iL : Fin d := ⟨d - 1, by omega⟩
  WithLp.toLp 2 fun k : Fin d ↦
    if k = i0 then Real.cos θ * x i0 - Real.sin θ * x iL
    else if k = iL then Real.sin θ * x i0 + Real.cos θ * x iL
    else x k

private theorem capRotFun_add {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    capRotFun hd θ (x + y) = capRotFun hd θ x + capRotFun hd θ y := by
  ext k
  simp only [capRotFun, PiLp.add_apply]
  split_ifs <;> ring

private theorem capRotFun_smul {d : ℕ} (hd : 2 ≤ d) (θ c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    capRotFun hd θ (c • x) = c • capRotFun hd θ x := by
  ext k
  simp only [capRotFun, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem capRotFun_apply_zero {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    capRotFun hd θ x ⟨0, by omega⟩ =
      Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨d - 1, by omega⟩ := by
  simp [capRotFun]

private theorem capRotFun_apply_last {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    capRotFun hd θ x ⟨d - 1, by omega⟩ =
      Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨d - 1, by omega⟩ := by
  have hne : (⟨d - 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [capRotFun, hne]

private theorem capRotFun_apply_other {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {k : Fin d}
    (hk0 : k ≠ ⟨0, by omega⟩) (hkL : k ≠ ⟨d - 1, by omega⟩) :
    capRotFun hd θ x k = x k := by
  simp [capRotFun, hk0, hkL]

private theorem capRotFun_comp_neg {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    capRotFun hd (-θ) (capRotFun hd θ x) = x := by
  ext k
  by_cases hk0 : k = ⟨0, by omega⟩
  · subst hk0
    rw [capRotFun_apply_zero, capRotFun_apply_zero, capRotFun_apply_last]
    simp only [Real.cos_neg, Real.sin_neg]
    linear_combination x ⟨0, by omega⟩ * Real.cos_sq_add_sin_sq θ
  · by_cases hkL : k = ⟨d - 1, by omega⟩
    · subst hkL
      rw [capRotFun_apply_last, capRotFun_apply_zero, capRotFun_apply_last]
      simp only [Real.cos_neg, Real.sin_neg]
      linear_combination x ⟨d - 1, by omega⟩ * Real.cos_sq_add_sin_sq θ
    · rw [capRotFun_apply_other hd (-θ) _ hk0 hkL, capRotFun_apply_other hd θ _ hk0 hkL]

private theorem capRotFun_norm {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖capRotFun hd θ x‖ = ‖x‖ := by
  let i0 : Fin d := ⟨0, by omega⟩
  let iL : Fin d := ⟨d - 1, by omega⟩
  have hne : i0 ≠ iL := by
    intro h; have := congrArg Fin.val h; dsimp [i0, iL] at this; omega
  have hsq : ‖capRotFun hd θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hmemL : iL ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ iL⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _ hmemL]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _ hmemL]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase iL, (capRotFun hd θ x k) ^ 2 =
        ∑ k ∈ (Finset.univ.erase i0).erase iL, (x k) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkL : k ≠ iL := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [capRotFun_apply_other hd θ x hk0 hkL]
    rw [hrest, capRotFun_apply_zero hd θ x, capRotFun_apply_last hd θ x]
    linear_combination ((x i0) ^ 2 + (x iL) ^ 2) * Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (capRotFun hd θ x), norm_nonneg x]

/-- Orthogonal rotation in the `(0, d - 1)` coordinate plane of `EuclideanSpace ℝ (Fin d)` by angle
`θ`. -/
def capRotation {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := capRotFun hd θ
  invFun := capRotFun hd (-θ)
  map_add' := capRotFun_add hd θ
  map_smul' := capRotFun_smul hd θ
  left_inv := capRotFun_comp_neg hd θ
  right_inv x := by simpa using capRotFun_comp_neg hd (-θ) x
  norm_map' := capRotFun_norm hd θ

@[simp]
theorem capRotation_zero_apply {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    capRotation hd 0 x = x := by
  ext k
  change capRotFun hd 0 x k = x k
  simp only [capRotFun, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

theorem capRotation_basisLast_zero {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    capRotation hd θ
        (EuclideanSpace.basisFun (Fin d) ℝ ⟨d - 1, by omega⟩) ⟨0, by omega⟩ =
      -Real.sin θ := by
  let i0 : Fin d := ⟨0, by omega⟩
  let iL : Fin d := ⟨d - 1, by omega⟩
  have hne : i0 ≠ iL := by
    intro h; have := congrArg Fin.val h; dsimp [i0, iL] at this; omega
  change (capRotFun hd θ (EuclideanSpace.basisFun (Fin d) ℝ iL)) i0 = -Real.sin θ
  simp [capRotFun, EuclideanSpace.basisFun_apply, PiLp.single_apply, i0, iL, hne]

private theorem abs_sin_sub_ge {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 / 2 : ℝ) * |a - b| ≤ |Real.sin a - Real.sin b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (Real.sin a) (Real.sin b)]
    exact this hb0 hb1 ha0 ha1 (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨c, ⟨hac, hcb⟩, hslope⟩ := exists_deriv_eq_slope Real.sin hlt
    Real.continuous_sin.continuousOn
    (fun x _ ↦ (Real.hasDerivAt_sin x).differentiableAt.differentiableWithinAt)
  rw [Real.deriv_sin] at hslope
  have hpi3 : (1 : ℝ) < π / 3 := by linarith [Real.pi_gt_three]
  have hcos_gt : (1 / 2 : ℝ) < Real.cos c := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith)
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hdiff : Real.sin b - Real.sin a = Real.cos c * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ hba.ne']
  rw [abs_sub_comm a b, abs_sub_comm (Real.sin a) (Real.sin b),
    abs_of_pos hba, hdiff, abs_of_pos (mul_pos (by linarith) hba)]
  nlinarith

private theorem capRadius_add_lt_half_angle_sub {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    capRadius k₁ + capRadius k₂ < (1 / 2 : ℝ) * |capAngle k₁ - capAngle k₂| := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · rw [add_comm, abs_sub_comm]
    exact this hne.symm (by omega)
  have hk12 : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast (by omega : k₁ + 2 ≤ k₂ + 1)
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
  have hk12_pos : (0 : ℝ) < (k₁ : ℝ) + 2 := by positivity
  have hk2_pos : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
  have hrad_le : capRadius k₂ ≤ capRadius k₁ := by
    rw [capRadius_def, capRadius_def]
    gcongr
  have hinv_le : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 2) := by
    gcongr
  have hang_ge : 1 / (((k₁ : ℝ) + 1) * ((k₁ : ℝ) + 2)) ≤ capAngle k₁ - capAngle k₂ := by
    rw [capAngle_def, capAngle_def]
    have hstep : 1 / ((k₁ : ℝ) + 1) - 1 / ((k₁ : ℝ) + 2) =
        1 / (((k₁ : ℝ) + 1) * ((k₁ : ℝ) + 2)) := by
      field_simp [hk1_pos.ne', hk12_pos.ne']; ring
    linarith
  have h8 : 8 * capRadius k₁ = 1 / (((k₁ : ℝ) + 1) * ((k₁ : ℝ) + 2)) := by
    rw [capRadius_def]; field_simp [hk1_pos.ne', hk12_pos.ne']
  have hang_pos : 0 < capAngle k₁ - capAngle k₂ := by linarith [capRadius_pos k₁]
  rw [abs_of_pos hang_pos]
  linarith [capRadius_pos k₁, capRadius_pos k₂]

/-- The open spherical caps `B(capRotation hd (capAngle k) e_last, capRadius k)` are pairwise
disjoint across all `k : ℕ`. -/
theorem capRotation_cap_disjoint {d : ℕ} (hd : 2 ≤ d) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂)
    {u : EuclideanSpace ℝ (Fin d)}
    (h1 : ‖u - capRotation hd (capAngle k₁)
      (EuclideanSpace.basisFun (Fin d) ℝ ⟨d - 1, by omega⟩)‖ < capRadius k₁)
    (h2 : ‖u - capRotation hd (capAngle k₂)
      (EuclideanSpace.basisFun (Fin d) ℝ ⟨d - 1, by omega⟩)‖ < capRadius k₂) : False := by
  set eL := EuclideanSpace.basisFun (Fin d) ℝ ⟨d - 1, by omega⟩
  set c₁ := capRotation hd (capAngle k₁) eL
  set c₂ := capRotation hd (capAngle k₂) eL
  have htri : ‖c₁ - c₂‖ < capRadius k₁ + capRadius k₂ := by
    calc ‖c₁ - c₂‖ = ‖(u - c₂) - (u - c₁)‖ := by congr 1; abel
      _ ≤ ‖u - c₂‖ + ‖u - c₁‖ := norm_sub_le _ _
      _ < capRadius k₂ + capRadius k₁ := add_lt_add h2 h1
      _ = capRadius k₁ + capRadius k₂ := add_comm _ _
  have hcoord : |Real.sin (capAngle k₁) - Real.sin (capAngle k₂)| ≤ ‖c₁ - c₂‖ := by
    have h0 := PiLp.norm_apply_le (c₁ - c₂) ⟨0, by omega⟩
    rw [PiLp.sub_apply, capRotation_basisLast_zero, capRotation_basisLast_zero,
      Real.norm_eq_abs] at h0
    have heq : |-Real.sin (capAngle k₁) - -Real.sin (capAngle k₂)| =
        |Real.sin (capAngle k₁) - Real.sin (capAngle k₂)| := by
      rw [← abs_neg]; congr 1; ring
    rwa [heq] at h0
  have ha1 : 0 ≤ capAngle k₁ ∧ capAngle k₁ ≤ 1 := by
    rw [capAngle_def]; refine ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k₁]) (by positivity)
  have ha2 : 0 ≤ capAngle k₂ ∧ capAngle k₂ ≤ 1 := by
    rw [capAngle_def]; refine ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k₂]) (by positivity)
  have hsin := abs_sin_sub_ge ha1.1 ha1.2 ha2.1 ha2.2
  have hang := capRadius_add_lt_half_angle_sub hne
  linarith

end CapRotations

/-! ### Explicit Symmetric Square Root of `nashBaseMetric n` -/

section BaseMetricSqrt

private def nashBaseSqrt (n : ℕ) (i j : Fin n) : ℝ :=
  (if i = j then Real.sqrt ((n : ℝ) - 1) else 0) +
    (Real.sqrt (2 * (n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 1)) / (n : ℝ)

private theorem nashBaseSqrt_symm (n : ℕ) (i j : Fin n) :
    nashBaseSqrt n i j = nashBaseSqrt n j i := by
  simp only [nashBaseSqrt, eq_comm]

private theorem sum_nashBaseSqrt_mul {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    ∑ k : Fin n, nashBaseSqrt n i k * nashBaseSqrt n k j = nashBaseMetric n i j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h2n1 : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
  let a : ℝ := Real.sqrt ((n : ℝ) - 1)
  let c : ℝ := (Real.sqrt (2 * (n : ℝ) - 1) - a) / (n : ℝ)
  have ha_sq : a ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hn1
  have hac_sq : (a + (n : ℝ) * c) ^ 2 = 2 * (n : ℝ) - 1 := by
    have heq : a + (n : ℝ) * c = Real.sqrt (2 * (n : ℝ) - 1) := by
      dsimp only [c]; field_simp [hn_pos.ne']; ring
    rw [heq, Real.sq_sqrt h2n1]
  have hbc : 2 * a * c + (n : ℝ) * c ^ 2 = 1 := by
    have hmul : (n : ℝ) * (2 * a * c + (n : ℝ) * c ^ 2) = (n : ℝ) := by nlinarith
    exact mul_left_cancel₀ hn_pos.ne' (by linarith)
  have hexp : ∀ k : Fin n, nashBaseSqrt n i k * nashBaseSqrt n k j =
      (if i = k then a else 0) * (if k = j then a else 0) +
      (if i = k then a * c else 0) + (if k = j then a * c else 0) + c ^ 2 := fun k ↦ by
    dsimp only [nashBaseSqrt]
    change ((if i = k then a else 0) + c) * ((if k = j then a else 0) + c) = _
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin n, (if i = k then a else 0) * (if k = j then a else 0) =
      if i = j then a ^ 2 else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij, sq]
    · intro k _ hki; simp [hki.symm]
    · simp
  have h2 : ∑ k : Fin n, (if i = k then a * c else 0) = a * c := by
    simp [Finset.sum_ite_eq]
  have h3 : ∑ k : Fin n, (if k = j then a * c else 0) = a * c := by
    simp [Finset.sum_ite_eq']
  have h4 : ∑ _k : Fin n, c ^ 2 = (n : ℝ) * c ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2, h3, h4, nashBaseMetric_apply]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]; linarith
  · simp only [hij, ↓reduceIte]; linarith

private theorem nashBaseMetric_quad_ge {n : ℕ} (hn : 1 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * nashBaseMetric n i j := by
  have hnorm : ‖u‖ ^ 2 = ∑ i : Fin n, (u i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  have hexp : ∑ i : Fin n, ∑ j : Fin n, u i * u j * nashBaseMetric n i j =
      ((n : ℝ) - 1) * (∑ i : Fin n, (u i) ^ 2) + (∑ i : Fin n, u i) ^ 2 := by
    have hterm : ∀ i j : Fin n, u i * u j * nashBaseMetric n i j =
        (if i = j then ((n : ℝ) - 1) * (u i) ^ 2 else 0) + u i * u j := fun i j ↦ by
      rw [nashBaseMetric_apply]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hdiag : ∑ i : Fin n, ∑ j : Fin n, (if i = j then ((n : ℝ) - 1) * (u i) ^ 2 else 0) =
        ((n : ℝ) - 1) * ∑ i : Fin n, (u i) ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hoff : ∑ i : Fin n, ∑ j : Fin n, u i * u j = (∑ i : Fin n, u i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    rw [hdiag, hoff]
  rw [hnorm, hexp]
  by_cases h1 : n = 1
  · subst h1
    simp
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hsum_nn : 0 ≤ ∑ i : Fin n, (u i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (∑ i : Fin n, u i)]

private theorem nashBaseSqrt_map_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun u : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (fun k : Fin n ↦ ∑ j : Fin n, nashBaseSqrt n k j * u j)) := by
  intro u₁ u₂ heq
  set u := u₁ - u₂
  have hzero : ∀ k : Fin n, ∑ j : Fin n, nashBaseSqrt n k j * u j = 0 := fun k ↦ by
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) heq
    dsimp only at hk
    have hsub : ∑ j : Fin n, nashBaseSqrt n k j * u j =
        (∑ j : Fin n, nashBaseSqrt n k j * u₁ j) - ∑ j : Fin n, nashBaseSqrt n k j * u₂ j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [u, mul_sub]
    linarith
  have hquad0 : ∑ i : Fin n, ∑ j : Fin n, u i * u j * nashBaseMetric n i j = 0 := by
    have hsq : ∑ k : Fin n, (∑ j : Fin n, nashBaseSqrt n k j * u j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hzero k]; norm_num
    have hrew : ∑ k : Fin n, (∑ j : Fin n, nashBaseSqrt n k j * u j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, u i * u j * nashBaseMetric n i j := by
      calc ∑ k : Fin n, (∑ j : Fin n, nashBaseSqrt n k j * u j) ^ 2
          = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (u i * u j) * (nashBaseSqrt n i k * nashBaseSqrt n k j) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [nashBaseSqrt_symm n k i]; ring
        _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
              (u i * u j) * (nashBaseSqrt n i k * nashBaseSqrt n k j) := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (u i * u j) * (nashBaseSqrt n i k * nashBaseSqrt n k j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, u i * u j * nashBaseMetric n i j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum, sum_nashBaseSqrt_mul hn i j]
    linarith
  have hnorm0 : ‖u‖ = 0 := by
    have hge := nashBaseMetric_quad_ge hn u
    nlinarith [norm_nonneg u]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end BaseMetricSqrt

/-! ### Adapted Riemannian Charts and Coordinate-Free Gradient Bounds -/

section AdaptedCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mfderiv_extChartAt_symm_self (x₀ : M) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ x₀) =
      ContinuousLinearMap.id ℝ _ := by
  have h := mfderivWithin_range_extChartAt_symm (I := I) (x := x₀)
  rwa [I.range_eq_univ, mfderivWithin_univ] at h

private theorem coercivity_of_close_to_nashBaseMetric {n : ℕ} (hn : 1 ≤ n)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] V) {r : ℝ} (hr : 0 < r)
    (hclose : ∀ i j : Fin n,
      |r⁻¹ ^ 2 * inner ℝ (L (EuclideanSpace.basisFun (Fin n) ℝ i))
        (L (EuclideanSpace.basisFun (Fin n) ℝ j)) - nashBaseMetric n i j| ≤ 1 / (8 * (n : ℝ)))
    (u : EuclideanSpace ℝ (Fin n)) :
    (r / 2) * ‖u‖ ≤ ‖L u‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hu_exp : u = ∑ i : Fin n, u i • b i := by
    ext j
    simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hLu : L u = ∑ i : Fin n, u i • L (b i) := by
    conv_lhs => rw [hu_exp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul L (u i) (b i)
  have hnorm_sq :
      ‖L u‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, u i * u j * inner ℝ (L (b i)) (L (b j)) := by
    rw [← real_inner_self_eq_norm_sq, hLu, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  let err : Fin n → Fin n → ℝ :=
    fun i j ↦ r⁻¹ ^ 2 * inner ℝ (L (b i)) (L (b j)) - nashBaseMetric n i j
  have hsplit : r⁻¹ ^ 2 * ‖L u‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, u i * u j * nashBaseMetric n i j) +
        ∑ i : Fin n, ∑ j : Fin n, u i * u j * err i j := by
    rw [hnorm_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [err]; ring
  have herr_bd : |∑ i : Fin n, ∑ j : Fin n, u i * u j * err i j| ≤ (1 / 8 : ℝ) * ‖u‖ ^ 2 := by
    have hcs : (∑ i : Fin n, |u i|) ^ 2 ≤ (n : ℝ) * ‖u‖ ^ 2 := by
      let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
      let absu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ |u i|)
      have hinner : inner ℝ ones absu = ∑ i : Fin n, |u i| := by
        rw [PiLp.inner_apply]; simp [ones, absu]
      have hones_sq : ‖ones‖ ^ 2 = (n : ℝ) := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [ones]
      have habsu_sq : ‖absu‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        simp [absu]
      have hle := abs_real_inner_le_norm ones absu
      rw [hinner, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hle
      have hsum_nn : 0 ≤ ∑ i : Fin n, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsq : (∑ i : Fin n, |u i|) ^ 2 ≤ (‖ones‖ * ‖absu‖) ^ 2 := by
        nlinarith [hsum_nn, mul_nonneg (norm_nonneg ones) (norm_nonneg absu)]
      rw [mul_pow, hones_sq, habsu_sq] at hsq
      exact hsq
    calc |∑ i : Fin n, ∑ j : Fin n, u i * u j * err i j|
        ≤ ∑ i : Fin n, |∑ j : Fin n, u i * u j * err i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |u i * u j * err i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |u i| * |u j| * (1 / (8 * (n : ℝ))) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hclose i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (1 / (8 * (n : ℝ))) * (∑ i : Fin n, |u i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (1 / (8 * (n : ℝ))) * ((n : ℝ) * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (1 / 8 : ℝ) * ‖u‖ ^ 2 := by field_simp [hn_pos.ne']
  have hge := nashBaseMetric_quad_ge hn u
  have habs_lo := (abs_le.mp herr_bd).1
  have hr_sq : (r / 2) ^ 2 * ‖u‖ ^ 2 ≤ ‖L u‖ ^ 2 := by
    have h78 : (1 / 4 : ℝ) * ‖u‖ ^ 2 ≤ r⁻¹ ^ 2 * ‖L u‖ ^ 2 := by linarith [sq_nonneg ‖u‖]
    have hmul := mul_le_mul_of_nonneg_left h78 (sq_nonneg r)
    have hcancel : r ^ 2 * (r⁻¹ ^ 2 * ‖L u‖ ^ 2) = ‖L u‖ ^ 2 := by
      field_simp [hr.ne']
    linarith
  have hr2_nn : (0 : ℝ) ≤ r / 2 := by positivity
  nlinarith [norm_nonneg (L u), mul_nonneg hr2_nn (norm_nonneg u)]

/-- **Existence of an adapted Nash chart**: around every point `x₀ : M` of a positive-dimensional
boundaryless smooth Riemannian manifold, there exists an open neighborhood `W` of `x₀`, smooth
inverse chart maps `φ : ℝⁿ → M` (on `ball 0 1`) and `ψ : M → ℝⁿ` (on `W`), and a scale `r > 0`
such that `r⁻² φ*g` lies within `1 / (8 * n)` of `nashBaseMetric n` throughout `ball 0 1` and
`‖dφ_z u‖ ≥ (r / 2) * ‖u‖` for all `z ∈ ball 0 1` and `u : ℝⁿ`. -/
theorem exists_nash_adapted_chart (hn : 1 ≤ Module.finrank ℝ E) (x₀ : M) :
    let n := Module.finrank ℝ E
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ (W : Set M) (φ : EuclideanSpace ℝ (Fin n) → M)
      (ψ : M → EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 < r ∧ IsOpen W ∧ x₀ ∈ W ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ φ (Metric.ball 0 1) ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ψ W ∧
      (∀ z ∈ Metric.ball 0 (1 / 2), φ z ∈ W) ∧
      (∀ x ∈ W, ψ x ∈ Metric.ball 0 (1 / 2)) ∧
      (∀ z ∈ Metric.ball 0 1, ψ (φ z) = z) ∧
      (∀ x ∈ W, φ (ψ x) = x) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun z ↦ inner ℝ
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j))) (Metric.ball 0 1)) ∧
      (∀ z ∈ Metric.ball 0 1, ∀ i j : Fin n,
        |r⁻¹ ^ 2 * inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j)) -
          nashBaseMetric n i j| ≤ 1 / (8 * (n : ℝ))) ∧
      (∀ z ∈ Metric.ball 0 1, ∀ u : EuclideanSpace ℝ (Fin n),
        (r / 2) * ‖u‖ ≤ ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z u‖) := by
  intro n b
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let : FiniteDimensional ℝ (TangentSpace I x₀) := inferInstanceAs (FiniteDimensional ℝ E)
  let e₀ : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀) :=
    stdOrthonormalBasis ℝ (TangentSpace I x₀)
  -- Build `L_A : ℝⁿ ≃L[ℝ] E` pulling back `g_{x₀}` to `nashBaseMetric n`
  let v₀ : Fin n → E := fun k ↦ e₀ k
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E :=
    { toFun := fun u ↦ ∑ k : Fin n, (∑ j : Fin n, nashBaseSqrt n k j * u j) • v₀ k
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hcoeff : ∀ k : Fin n, ∑ j : Fin n, nashBaseSqrt n k j * u j = 0 := fun k ↦ by
      have hli : LinearIndependent ℝ (fun k : Fin n ↦ (e₀ k : TangentSpace I x₀)) :=
        e₀.toBasis.linearIndependent
      exact Fintype.linearIndependent_iff.mp hli
        (fun k ↦ ∑ j : Fin n, nashBaseSqrt n k j * u j) hu k
    have hzero : WithLp.toLp 2 (fun k : Fin n ↦ ∑ j : Fin n, nashBaseSqrt n k j * u j) =
        WithLp.toLp 2 (fun k : Fin n ↦
          ∑ j : Fin n, nashBaseSqrt n k j * (0 : EuclideanSpace ℝ (Fin n)) j) := by
      ext k; simp [hcoeff k]
    exact nashBaseSqrt_map_injective hn hzero
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
  let eA : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective A
      ⟨hA_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hA_inj⟩
  let L_A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E :=
    { eA with
      continuous_toFun := eA.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := eA.symm.toLinearMap.continuous_of_finiteDimensional }
  have hLA_basis : ∀ i : Fin n, L_A (b i) = ∑ k : Fin n, nashBaseSqrt n k i • v₀ k :=
    fun i ↦ by
      change ∑ k : Fin n, (∑ j : Fin n, nashBaseSqrt n k j * (b i) j) • v₀ k = _
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp [b, EuclideanSpace.basisFun_apply]
  have hLA_inner : ∀ i j : Fin n,
      inner (𝕜 := ℝ) (E := TangentSpace I x₀) (L_A (b i)) (L_A (b j)) =
        nashBaseMetric n i j := fun i j ↦ by
    have hi : (L_A (b i) : TangentSpace I x₀) = ∑ k : Fin n, nashBaseSqrt n k i • e₀ k :=
      hLA_basis i
    have hj : (L_A (b j) : TangentSpace I x₀) = ∑ l : Fin n, nashBaseSqrt n l j • e₀ l :=
      hLA_basis j
    rw [hi, hj, sum_inner]
    have hrow : ∀ k : Fin n,
        inner ℝ (nashBaseSqrt n k i • e₀ k) (∑ l : Fin n, nashBaseSqrt n l j • e₀ l) =
          nashBaseSqrt n i k * nashBaseSqrt n k j := fun k ↦ by
      rw [inner_sum]
      rw [Finset.sum_eq_single k]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          e₀.orthonormal.1 k, one_pow, mul_one, nashBaseSqrt_symm n k i]
      · intro l _ hlk
        rw [real_inner_smul_left, real_inner_smul_right, e₀.orthonormal.2 hlk.symm, mul_zero,
          mul_zero]
      · simp
    simp_rw [hrow]
    exact sum_nashBaseSqrt_mul hn i j
  -- Continuity of pullback metric of `(extChartAt I x₀).symm` at `p₀ = extChartAt I x₀ x₀`
  let p₀ : E := extChartAt I x₀ x₀
  have hp₀_mem : p₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hopen_tgt : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hopen_tgt p₀ hp₀_mem
  let Gbase : Fin n → Fin n → E → ℝ := fun i j y ↦
    inner ℝ (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (L_A (b i)))
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (L_A (b j)))
  have hGbase_cd : ∀ i j, ContDiffOn ℝ ∞ (Gbase i j) (extChartAt I x₀).target := fun i j ↦
    (contMDiffOn_extChartAt_symm (I := I) (x := x₀) (n := ∞)).contDiffOn_inner_mfderiv (by simp)
      hopen_tgt (L_A (b i)) (L_A (b j))
  have hGbase_p₀ : ∀ i j, Gbase i j p₀ = nashBaseMetric n i j := fun i j ↦ by
    dsimp only [Gbase, p₀]
    rw [mfderiv_extChartAt_symm_self x₀]
    change inner (𝕜 := ℝ)
      (E := TangentSpace I ((extChartAt I x₀).symm (extChartAt I x₀ x₀)))
      (L_A (b i)) (L_A (b j)) = nashBaseMetric n i j
    have hinv : (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ :=
      (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)
    exact hinv.symm ▸ hLA_inner i j
  have hδ_pair : ∀ p : Fin n × Fin n, ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Metric.ball p₀ δ, |Gbase p.1 p.2 y - nashBaseMetric n p.1 p.2| ≤ 1 / (8 * (n : ℝ)) := by
    intro p
    have hcont : ContinuousAt (Gbase p.1 p.2) p₀ :=
      (hGbase_cd p.1 p.2).continuousOn.continuousAt (hopen_tgt.mem_nhds hp₀_mem)
    have hlt : ∀ᶠ y in 𝓝 p₀, dist (Gbase p.1 p.2 y) (Gbase p.1 p.2 p₀) < 1 / (8 * (n : ℝ)) :=
      Metric.tendsto_nhds.mp hcont.tendsto (1 / (8 * (n : ℝ))) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlt
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    rw [← hGbase_p₀ p.1 p.2, ← Real.dist_eq]
    exact (hδ hy).le
  choose δp hδp_pos hδp using hδ_pair
  have hne_pair : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let δ₀ : ℝ := min δ₁ (Finset.univ.inf' hne_pair δp)
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min hδ₁_pos ?_
    exact (Finset.lt_inf'_iff hne_pair).mpr fun p _ ↦ hδp_pos p
  let r : ℝ := δ₀ / (2 * (‖L_A.toContinuousLinearMap‖ + 1))
  have hr_pos : 0 < r := by positivity
  let aff : EuclideanSpace ℝ (Fin n) → E := fun z ↦ p₀ + r • L_A z
  have haff_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      aff z ∈ Metric.ball p₀ δ₀ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    simp only [sub_zero] at hz
    have hdiff : aff z - p₀ = r • L_A z := by simp [aff]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hr_pos.le]
    have hL : ‖L_A z‖ ≤ ‖L_A.toContinuousLinearMap‖ * ‖z‖ :=
      L_A.toContinuousLinearMap.le_opNorm z
    have hL1 : ‖L_A z‖ ≤ (‖L_A.toContinuousLinearMap‖ + 1) * 1 := by
      have : ‖L_A.toContinuousLinearMap‖ * ‖z‖ ≤ (‖L_A.toContinuousLinearMap‖ + 1) * 1 := by
        nlinarith [norm_nonneg L_A.toContinuousLinearMap, norm_nonneg z]
      linarith
    have hrmul : r * (‖L_A.toContinuousLinearMap‖ + 1) = δ₀ / 2 := by
      dsimp only [r]
      have hden : 0 < ‖L_A.toContinuousLinearMap‖ + 1 := by positivity
      field_simp [hden.ne']
    nlinarith
  have haff_tgt : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      aff z ∈ (extChartAt I x₀).target := fun z hz ↦
    hδ₁_sub (Metric.ball_subset_ball (min_le_left _ _) (haff_ball z hz))
  have haff_cd : ContDiff ℝ ∞ aff :=
    contDiff_const.add (contDiff_const.smul L_A.toContinuousLinearMap.contDiff)
  have haff_fderiv : ∀ z, fderiv ℝ aff z = r • L_A.toContinuousLinearMap := fun z ↦ by
    have hd : HasFDerivAt aff (r • L_A.toContinuousLinearMap) z := by
      simpa [aff] using (hasFDerivAt_const p₀ z).fun_add
        (L_A.toContinuousLinearMap.hasFDerivAt.const_smul r)
    exact hd.fderiv
  -- Chart maps `φ`, `ψ`, and open domain `W`
  let φ : EuclideanSpace ℝ (Fin n) → M := fun z ↦ (extChartAt I x₀).symm (aff z)
  let ψ : M → EuclideanSpace ℝ (Fin n) := fun x ↦ r⁻¹ • L_A.symm (extChartAt I x₀ x - p₀)
  let W : Set M := (extChartAt I x₀).source ∩ ψ ⁻¹' Metric.ball 0 (1 / 2)
  have hψ_contOn : ContinuousOn ψ (extChartAt I x₀).source := by
    have hcont_ext : ContinuousOn (extChartAt I x₀) (extChartAt I x₀).source :=
      continuousOn_extChartAt x₀
    exact (L_A.symm.continuous.comp_continuousOn
      (hcont_ext.sub continuousOn_const)).const_smul r⁻¹
  have hW_open : IsOpen W :=
    hψ_contOn.isOpen_inter_preimage (isOpen_extChartAt_source x₀) Metric.isOpen_ball
  have hx₀_W : x₀ ∈ W := by
    refine ⟨mem_extChartAt_source x₀, ?_⟩
    simp [ψ, p₀]
  have hφ_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ φ (Metric.ball 0 1) :=
    (contMDiffOn_extChartAt_symm (I := I) (x := x₀) (n := ∞)).comp haff_cd.contMDiff.contMDiffOn
      fun z hz ↦ haff_tgt z hz
  have hψ_cd : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ψ W := by
    have hlin : ContDiff ℝ ∞ (fun y : E ↦ r⁻¹ • L_A.symm (y - p₀)) :=
      (L_A.symm.toContinuousLinearMap.contDiff.comp
        (contDiff_id.sub contDiff_const)).const_smul r⁻¹
    have hW_sub : W ⊆ (chartAt H x₀).source := by
      rw [← extChartAt_source I x₀]
      exact Set.inter_subset_left
    exact hlin.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).mono hW_sub)
  have hψφ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ψ (φ z) = z := fun z hz ↦ by
    dsimp only [ψ, φ]
    rw [(extChartAt I x₀).right_inv (haff_tgt z hz)]
    simp [aff, inv_smul_smul₀ hr_pos.ne']
  have hφ_W : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), φ z ∈ W := fun z hz ↦ by
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Metric.ball_subset_ball (by norm_num) hz
    refine ⟨(extChartAt I x₀).map_target (haff_tgt z hz1), ?_⟩
    rw [mem_preimage, hψφ z hz1]
    exact hz
  have hψ_ball : ∀ x ∈ W, ψ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
    fun _ hx ↦ hx.2
  have hφψ : ∀ x ∈ W, φ (ψ x) = x := fun x hx ↦ by
    dsimp only [φ, ψ, aff]
    rw [map_smul, smul_inv_smul₀ hr_pos.ne', ContinuousLinearEquiv.apply_symm_apply,
      add_sub_cancel]
    exact (extChartAt I x₀).left_inv hx.1
  have hmfderiv_φ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ i : Fin n,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i) =
        r • mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (aff z) (L_A (b i)) := fun z hz i ↦ by
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (aff z) :=
      ((contMDiffOn_extChartAt_symm (I := I) (x := x₀) (n := ∞)).contMDiffAt
        (hopen_tgt.mem_nhds (haff_tgt z hz))).mdifferentiableAt (by simp)
    have hmd_aff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) aff z :=
      haff_cd.contMDiff.mdifferentiable (by simp) z
    have hcomp := mfderiv_comp z hmd_symm hmd_aff
    have hval := congrArg (fun L ↦ L (b i)) hcomp
    simp only [mfderiv_eq_fderiv, haff_fderiv z] at hval
    have hsmul : (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (aff z))
        (r • (L_A (b i) : TangentSpace 𝓘(ℝ, E) (aff z))) =
        r • (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (aff z)) (L_A (b i)) :=
      map_smul _ r (L_A (b i) : TangentSpace 𝓘(ℝ, E) (aff z))
    exact hval.trans hsmul
  have hg_cd : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ inner ℝ
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j))) (Metric.ball 0 1) := fun i j ↦
    hφ_cd.contDiffOn_inner_mfderiv (by simp) Metric.isOpen_ball (b i) (b j)
  have hg_close : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ i j : Fin n,
      |r⁻¹ ^ 2 * inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b i))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z (b j)) -
        nashBaseMetric n i j| ≤ 1 / (8 * (n : ℝ)) := fun z hz i j ↦ by
    rw [hmfderiv_φ z hz i, hmfderiv_φ z hz j, real_inner_smul_left, real_inner_smul_right]
    have hcancel : r⁻¹ ^ 2 * (r * (r * Gbase i j (aff z))) = Gbase i j (aff z) := by
      field_simp [hr_pos.ne']
    change |r⁻¹ ^ 2 * (r * (r * Gbase i j (aff z))) - nashBaseMetric n i j| ≤ 1 / (8 * (n : ℝ))
    rw [hcancel]
    have hmem : aff z ∈ Metric.ball p₀ (δp (i, j)) :=
      Metric.ball_subset_ball ((min_le_right _ _).trans
        (Finset.inf'_le δp (Finset.mem_univ (i, j)))) (haff_ball z hz)
    exact hδp (i, j) (aff z) hmem
  have hcoerc : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ u : EuclideanSpace ℝ (Fin n),
        (r / 2) * ‖u‖ ≤ ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z u‖ := fun z hz u ↦
    coercivity_of_close_to_nashBaseMetric hn (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z)
      hr_pos (hg_close z hz) u
  exact ⟨W, φ, ψ, r, hr_pos, hW_open, hx₀_W, hφ_cd, hψ_cd, hφ_W, hψ_ball, hψφ, hφψ,
    hg_cd, hg_close, hcoerc⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Coordinate-free Riemannian gradient bound** for any smooth function `η : M → ℝ` supported
inside an adapted chart domain `W`. -/
theorem exists_riemannian_dual_norm_bound {n : ℕ} {W : Set M}
    {φ : EuclideanSpace ℝ (Fin n) → M} {ψ : M → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hW_open : IsOpen W)
    (hφ_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ φ (Metric.ball 0 1))
    (hψ_cd : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ψ W)
    (hψ_ball : ∀ x ∈ W, ψ x ∈ Metric.ball 0 (1 / 2))
    (hψφ : ∀ z ∈ Metric.ball 0 1, ψ (φ z) = z)
    (hφψ : ∀ x ∈ W, φ (ψ x) = x)
    (hcoerc : ∀ z ∈ Metric.ball 0 1, ∀ u : EuclideanSpace ℝ (Fin n),
      (r / 2) * ‖u‖ ≤ ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z u‖)
    {η : M → ℝ} (hη_cd : ContMDiff I 𝓘(ℝ) ∞ η) (hη_supp : tsupport η ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (v : TangentSpace I x), |mvfderiv I η x v| ≤ C * ‖v‖ := by
  have hcomp_cd : ContDiffOn ℝ ∞ (η ∘ φ) (Metric.ball 0 1) :=
    (hη_cd.comp_contMDiffOn hφ_cd).contDiffOn
  have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ (η ∘ φ) z‖) (Metric.closedBall 0 (1 / 2)) := by
    have hfderiv_cont : ContinuousOn (fderiv ℝ (η ∘ φ)) (Metric.ball 0 1) := by
      have hsub : ContDiffOn ℝ 1 (η ∘ φ) (Metric.ball 0 1) := hcomp_cd.of_le (by simp)
      have hcw := hsub.continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn le_rfl
      refine hcw.congr fun z hz ↦ ?_
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
    exact hfderiv_cont.norm.mono (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).exists_bound_of_continuousOn hcont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  refine ⟨2 * M / r, by positivity, fun x v ↦ ?_⟩
  by_cases hx : x ∈ tsupport η
  · have hxW : x ∈ W := hη_supp hx
    obtain ⟨z, hz_half, rfl⟩ :
        ∃ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), φ z = x :=
      ⟨ψ x, hψ_ball x hxW, hφψ x hxW⟩
    have hz_cl : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
      Metric.ball_subset_closedBall hz_half
    have hz_one : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Metric.ball_subset_ball (by norm_num) hz_half
    have hψz : ψ (φ z) = z := hψφ z hz_one
    have hmd_φ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z :=
      (hφ_cd.contMDiffAt (Metric.isOpen_ball.mem_nhds hz_one)).mdifferentiableAt (by simp)
    have hmd_ψ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) :=
      (hψ_cd.contMDiffAt (hW_open.mem_nhds hxW)).mdifferentiableAt (by simp)
    have hmd_η : MDifferentiableAt I 𝓘(ℝ) η (φ z) := hη_cd.mdifferentiable (by simp) (φ z)
    let u : EuclideanSpace ℝ (Fin n) := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ (φ z) v
    have hφψ_ev : (φ ∘ ψ) =ᶠ[𝓝 (φ z)] id :=
      Filter.eventuallyEq_of_mem (hW_open.mem_nhds hxW) fun y hy ↦ hφψ y hy
    have hmf_id : mfderiv I I (φ ∘ ψ) (φ z) = ContinuousLinearMap.id ℝ (TangentSpace I (φ z)) :=
      ((hasMFDerivAt_id (I := I) (x := φ z)).congr_of_eventuallyEq hφψ_ev).mfderiv
    have hdu : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z u = v := by
      have hmd_φ' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ (ψ (φ z)) := by
        rwa [hψz]
      have hcomp := mfderiv_comp (φ z) hmd_φ' hmd_ψ
      revert hcomp
      rw [hψz, hmf_id]
      intro hcomp
      exact (congrArg (fun L ↦ L v) hcomp).symm
    have hchain : mvfderiv I η (φ z) v = fderiv ℝ (η ∘ φ) z u := by
      have hmv := mvfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I := I)
        (g := η) (f := φ) z hmd_η hmd_φ u
      rw [hdu, mvfderiv_eq_fderiv] at hmv
      exact hmv.symm
    rw [hchain]
    have hbd1 : |fderiv ℝ (η ∘ φ) z u| ≤ M * ‖u‖ := by
      have hMz : ‖fderiv ℝ (η ∘ φ) z‖ ≤ M := by
        have := hM₀ z hz_cl
        rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        exact this.trans (le_max_left M₀ 0)
      simpa [Real.norm_eq_abs] using
        (ContinuousLinearMap.le_opNorm (fderiv ℝ (η ∘ φ) z) u).trans
          (mul_le_mul_of_nonneg_right hMz (norm_nonneg u))
    have hco : (r / 2) * ‖u‖ ≤ ‖v‖ := by
      rw [← hdu]; exact hcoerc z hz_one u
    have hu_le : ‖u‖ ≤ (2 / r) * ‖v‖ := by
      have h2r : (0 : ℝ) ≤ 2 / r := by positivity
      have := mul_le_mul_of_nonneg_left hco h2r
      have hcancel : (2 / r) * ((r / 2) * ‖u‖) = ‖u‖ := by field_simp [hr.ne']
      linarith
    calc |fderiv ℝ (η ∘ φ) z u| ≤ M * ‖u‖ := hbd1
      _ ≤ M * ((2 / r) * ‖v‖) := mul_le_mul_of_nonneg_left hu_le hM_nn
      _ = (2 * M / r) * ‖v‖ := by ring
  · have hzero : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hmv0 : mvfderiv I η x = 0 :=
      ((hasMFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero).mfderiv
    rw [hmv0, zero_apply, abs_zero]
    positivity

end AdaptedCharts

end TauCeti

end
